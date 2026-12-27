import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2483662 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15301640199) (lf 286725) (lf 286725)) (lf 123705863954585) (lf 7896134315035445444742) (lf 7584161893)) (node (node (lf 112711552868493) (lf 13423247432) (lf 112711552868493) (lf 112711552868493)) (lf 15637815463) (lf 778319) (lf 110621361578709332567638062)) (node (node (lf 117108257235091) (lf 16107044931) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672337) (lf 119311307448473) (lf 69826371108926)) (node (lf 120407194837147) (lf 103915996946589) (lf 140202699579551) (lf 3277119))) (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (lf 1335331) (lf 119310502125705) (lf 7449976939)) (node (node (lf 1695889) (lf 13893025846) (lf 1695889) (lf 1695889)) (lf 129204361732267) (lf 123709085556937) (lf 62129722499121)) (node (node (lf 7822230220957683957892) (lf 14362992726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833297) (lf 14832853147) (lf 3195139)) (node (lf 121506572230797) (lf 69823216672799) (lf 141302345441489) (lf 3342673))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 10773348923200854310916) (lf 1695949) (lf 59930565189677)) (node (node (lf 10805715085) (lf 123157785346106) (lf 10805715085) (lf 10805715085)) (lf 103915728511147) (lf 1744981) (lf 9445818463007429755056)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 34638307680295) (lf 6241820701) (lf 3260687)) (node (lf 4228112407) (lf 140750441808032) (lf 59930162274341) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 13087637548) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137507) (lf 7315628109) (lf 132507057823917)) (node (node (lf 3025491222364862709779) (lf 139650862661696) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243495) (lf 47834259308566) (lf 8523833435)) (node (lf 119307817394327) (lf 549473243359494170) (lf 69825498701911) (lf 3178789)) (node (lf 18143888220177) (lf 97926681079912863791333380) (lf 495452590436827174) (lf 12886007872)))) (node (node (node (node (lf 548899) (lf 16107044871) (lf 548899) (lf 548899)) (lf 123705863938201) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 918828891648401540) (lf 14362771542) (lf 918828891648401540) (lf 918828891648401540)) (lf 127555161342116) (lf 1827023) (lf 140203907735783)) (node (node (lf 86321931657349) (lf 13422420040) (lf 86321931657349) (lf 86321931657349)) (lf 11216124826914795126800) (lf 977398781112287384) (lf 140754603065566)) (node (lf 120409073901723) (lf 35738356244527) (lf 53332690051105) (lf 3227973))) (node (node (node (lf 2483134469) (lf 117657945423896) (lf 2483134469) (lf 2483134469)) (lf 2886000675) (lf 128107668906121) (lf 8255299691)) (node (node (lf 927837191354318982) (lf 125356540198966) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082649251) (lf 132506252353737) (lf 508967238012370992)) (node (node (lf 30238650343447) (lf 15302516836) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607889) (lf 53332555817045) (lf 3285391)) (node (lf 8117288054694580748428) (lf 1581121) (lf 9445746397716005191840) (lf 3342685))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (lf 15369281699) (lf 1794255) (lf 62129722662957)) (node (node (lf 11879456905) (lf 139650460008506) (lf 11879456905) (lf 11879456905)) (lf 6936768500368374268044) (lf 51132995510293) (lf 811091)) (node (node (lf 6715326495144419672198) (lf 131955757547606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34088551858214) (lf 123709890977949) (lf 3227925)) (node (lf 10805829787) (lf 680003) (lf 486444291670442020) (lf 10201653272))) (node (node (node (lf 13490004101) (lf 116559775957036) (lf 13490004101) (lf 13490004101)) (lf 10847144912193109417990) (lf 15906513101) (lf 1067481769849749676)) (node (node (lf 84672462880915) (lf 1597519) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 999917878962077846) (lf 8255283293)) (node (lf 720660063086346376) (lf 103366643761306) (lf 69825364418591) (lf 3211559)) (node (lf 53330676293661) (lf 125907571875973) (lf 130857454854310) (lf 1597575)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (lf 106113677861009) (lf 44535120437257) (lf 16175145191)) (node (node (lf 647185) (lf 16107602032) (lf 647185) (lf 647185)) (lf 127555161325704) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 117108257235077) (lf 123158724870216) (lf 117108257235077) (lf 117108257235077)) (lf 12953460911) (lf 6241869907) (lf 141304358772929)) (node (lf 1286173) (lf 35738356211743) (lf 53332622835744) (lf 3162443))) (node (node (node (lf 10000343173) (lf 131951596797976) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 8560262138234951729288) (lf 15906726059)) (node (node (lf 2214731785) (lf 105565599039546) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 8265082710607389065360) (lf 132507191877809)) (node (node (lf 47832447049751) (lf 16107823216) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 6241869853) (lf 3178761)) (node (lf 8117414157133615890572) (lf 35738289045536) (lf 6913040483) (lf 3277151))) (node (node (node (lf 1237127) (lf 126454307012636) (lf 1237127) (lf 1237127)) (lf 15369347237) (lf 1925339) (lf 7315693613)) (node (node (lf 14027202705) (lf 12885549120) (lf 14027202705) (lf 14027202705)) (lf 8707709974640019669132) (lf 50583239688212) (lf 1876181)) (node (node (lf 18143619768341) (lf 131956428636256) (lf 18143619768341) (lf 18143619768341)) (lf 12282282134) (lf 123709890863261) (lf 3277079)) (node (lf 14966579355) (lf 1613893) (lf 61029942616135) (lf 11543830572))) (node (node (node (lf 13490135177) (lf 126455380754476) (lf 13490135177) (lf 13490135177)) (lf 12282355879) (lf 13758931085) (lf 62129856929839)) (node (node (lf 46731190509587) (lf 14362001475) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 123709622509781) (lf 8188166236)) (node (lf 972865490711134344) (lf 106115557187757) (lf 123710025195735) (lf 3195179)) (node (lf 53330676293649) (lf 8412634141899923931268) (lf 130857387475110) (lf 1105999)))) (node (node (node (node (lf 1335443) (lf 102264782405656) (lf 1335443) (lf 1335443)) (lf 7084274890716363292816) (lf 468414498119122952) (lf 15638241481)) (node (node (lf 9961593105864873607174) (lf 12214362166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736881380318609451) (lf 62128917192721) (lf 1974385)) (node (node (lf 117110136348821) (lf 139651399532616) (lf 117110136348821) (lf 117110136348821)) (lf 11879686289) (lf 8255168603) (lf 141304291655872)) (node (lf 88521223397525) (lf 34638576148527) (lf 141302345490649) (lf 3293515))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 745551) (lf 62129722712165)) (node (node (lf 5436088337) (lf 12482895930) (lf 5436088337) (lf 5436088337)) (lf 486415151055323172) (lf 5704933395) (lf 9445818464107210014896)) (node (node (lf 87421443301523) (lf 123159530176596) (lf 87421443301523) (lf 87421443301523)) (lf 12685058197) (lf 53332555702301) (lf 3326221)) (node (lf 4228128799) (lf 106115489988768) (lf 6913024035) (lf 3211631))) (node (node (node (lf 13745036271621) (lf 100067101294636) (lf 13745036271621) (lf 13745036271621)) (lf 99517413499013) (lf 6241787981) (lf 132507057873125)) (node (node (lf 3422724115) (lf 123158187999296) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 1761367) (lf 1040507)) (node (node (lf 17593863929864) (lf 139653278580836) (lf 17593863929864) (lf 17593863929864)) (lf 12282282134) (lf 1826911) (lf 3178785)) (node (lf 35736342749213) (lf 55530236715013) (lf 495453140528414790) (lf 12214919222))) (node (node (node (lf 86321394720901) (lf 12483723322) (lf 86321394720901) (lf 86321394720901)) (lf 127005875298467) (lf 8707854109071898083468) (lf 69826438324327)) (node (node (lf 10182728842672787832836) (lf 15301640259) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62125695688749) (lf 123709622509721) (lf 69826438225983)) (node (lf 50031738724379) (lf 103916399599773) (lf 140202833862815) (lf 3260721)) (node (lf 88521357631641) (lf 98530627489893313900199942) (lf 57731273498697) (lf 14362001415))))) (node (node (node (node (node (lf 548869) (lf 15301927012) (lf 548869) (lf 548869)) (lf 123708011454623) (lf 8486430125394151096454) (lf 62129454227529)) (node (node (lf 95118293049477) (lf 1474639) (lf 95118293049477) (lf 95118293049477)) (lf 15637733513) (lf 909391) (lf 110621361574202983892762670)) (node (node (lf 99516339626131) (lf 16107724912) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446929) (lf 123709622395033) (lf 140754603065566)) (node (lf 102814874558611) (lf 864795044787617948) (lf 9371954918371161129118) (lf 3350935))) (node (node (node (lf 2483101701) (lf 10201194520) (lf 2483101701) (lf 2483101701)) (lf 2617548835) (lf 128106595147913) (lf 7315742819)) (node (node (lf 1302663) (lf 116560447045686) (lf 1302663) (lf 1302663)) (lf 102815948431523) (lf 132506252353741) (lf 508967238281003088)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 14967070875) (lf 3227907)) (node (lf 88521223348365) (lf 96111964126363120197550110) (lf 141302345441441) (lf 3227987))) (node (node (node (lf 7231862348606289805445) (lf 109961632350236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1315106069726666756) (lf 1679555) (lf 7315742765)) (node (node (lf 11879456909) (lf 125356808634426) (lf 11879456909) (lf 11879456909)) (lf 130303739125925) (lf 51132995625029) (lf 1007715)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 34638307680279) (lf 6241755165) (lf 3293455)) (node (lf 6375596055) (lf 1153027620096835744) (lf 486445941139456068) (lf 3187075))) (node (node (node (lf 9731907717) (lf 109962706092076) (lf 9731907717) (lf 9731907717)) (lf 56628540203047) (lf 6241755149) (lf 132507057627309)) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 51682885550102) (lf 8523833403)) (node (lf 119307280507017) (lf 4501284809600976371738) (lf 53332690001951) (lf 3227941)) (node (lf 35736342732825) (lf 117111747322053) (lf 128108608413863) (lf 548871)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107233392) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893777) (lf 57729259987013) (lf 128108608659657)) (node (node (lf 918828892453707908) (lf 15033860192) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881714614408) (lf 1958095) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 13893173320) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 1008925627771322520) (lf 17114710238)) (node (lf 120409073868947) (lf 35738356244511) (lf 53332555735073) (lf 3211591))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 3422871587) (lf 8560262142083443769540) (lf 7449960491)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 123709085524113) (lf 508966138500743216)) (node (node (lf 47830836387863) (lf 15435874383) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827497320592) (lf 6510321755) (lf 3293443)) (node (lf 8117414157133615939732) (lf 35738356162593) (lf 9445746397716005126304) (lf 3162463))) (node (node (node (lf 319495) (lf 117658213859356) (lf 319495) (lf 319495)) (lf 99517413499043) (lf 1925327) (lf 7584194637)) (node (node (lf 14026940553) (lf 12885450816) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486564) (lf 50583239802948) (lf 811059)) (node (node (lf 7895918115861830975622) (lf 139652339056726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34088551858198) (lf 121510733455517) (lf 3277077)) (node (lf 10805829783) (lf 811075) (lf 486445941139210276) (lf 10469212167))) (node (node (node (lf 10268844169) (lf 117659287601196) (lf 10268844169) (lf 10268844169)) (lf 11745419427) (lf 14027432077) (lf 1957999)) (node (node (lf 1220629) (lf 1695939) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 122060287959190) (lf 8188166236)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 35736342700049) (lf 117111747289221) (lf 1071984270166769830) (lf 13422362631)))) (node (node (node (node (lf 1597573) (lf 94568200896536) (lf 1597573) (lf 1597573)) (lf 123705863905425) (lf 57729259970569) (lf 15638257865)) (node (node (lf 253959) (lf 17047126142) (lf 253959) (lf 253959)) (lf 1400875) (lf 53331750395921) (lf 8855513644349823500462)) (node (node (lf 117110136316053) (lf 125357748158536) (lf 117110136316053) (lf 117110136316053)) (lf 16174686383) (lf 8255152219) (lf 141303419248833)) (node (lf 144131132739452940) (lf 69823350956087) (lf 53332488618016) (lf 3195211))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 8560262142083443769480) (lf 16040943787)) (node (node (lf 3288473609) (lf 12482797626) (lf 3288473609) (lf 3288473609)) (lf 59926672416811) (lf 8855446076609906966672) (lf 141303419347177)) (node (node (lf 84022336846697872777953286) (lf 17046683727) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959840803) (lf 6510321749) (lf 3211529)) (node (lf 1302559) (lf 4362469408) (lf 7181475939) (lf 3318163))) (node (node (node (lf 1368199) (lf 131951865233436) (lf 1368199) (lf 1368199)) (lf 12148056197) (lf 1053962173398220994) (lf 59930162339885)) (node (node (lf 7674638256168252833928) (lf 13893107776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 14832804037) (lf 1876149)) (node (node (lf 17593863946260) (lf 139653010145376) (lf 17593863946260) (lf 17593863946260)) (lf 1499302) (lf 121510330736797) (lf 3244315)) (node (lf 14966579351) (lf 55530505183301) (lf 61029808365639) (lf 1474567))) (node (node (node (lf 7379382255801213173892) (lf 131952938975276) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15503581351) (lf 15906611405) (lf 69826572574823)) (node (node (lf 46731190542357) (lf 14362894422) (lf 46731190542357) (lf 46731190542357)) (lf 1071953480082866342) (lf 119311441764553) (lf 884828)) (node (lf 972865490711117960) (lf 106115557187741) (lf 140202833862875) (lf 3309867)) (node (lf 87045020344130017658339344) (lf 8412670172895966150788) (lf 1908841) (lf 1695879)))) (node (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (lf 8264866511433774596240) (lf 468418346611163144) (lf 16175145161)) (node (node (lf 1187975) (lf 13087719478) (lf 1187975) (lf 1187975)) (lf 10994736881380318601250) (lf 101553310987325458780586000) (lf 62129856946257)) (node (node (lf 117110136283269) (lf 14227767375) (lf 117110136283269) (lf 117110136283269)) (lf 16174686381) (lf 6107586587) (lf 141303352131776)) (node (lf 88521223397517) (lf 34638576148511) (lf 123710025179297) (lf 3342667))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (lf 55528357404707) (lf 876623) (lf 7584194667)) (node (node (lf 5436219409) (lf 13893058618) (lf 5436219409) (lf 5436219409)) (lf 486415151055323148) (lf 6107619411) (lf 8892402629997261095088)) (node (node (lf 100615582834835) (lf 125358553464916) (lf 100615582834835) (lf 100615582834835)) (lf 12148056213) (lf 6510321693) (lf 3162383)) (node (lf 6375612447) (lf 140750441906352) (lf 1876069) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 102266124582956) (lf 40133852209157) (lf 40133852209157)) (lf 125906229502117) (lf 7315529805) (lf 132507057873069)) (node (node (lf 5570207763) (lf 125357211287616) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 47834326425623) (lf 1007723)) (node (node (lf 88520954929301) (lf 131956831289446) (lf 88520954929301) (lf 88520954929301)) (lf 12282282134) (lf 53332690034775) (lf 3211553)) (node (lf 35736342749209) (lf 55531042086981) (lf 495453140528414758) (lf 12482723847))) (node (node (node (lf 95117487743109) (lf 12886376512) (lf 95117487743109) (lf 95117487743109)) (lf 8486322024707295297670) (lf 1695823) (lf 69826438324271)) (node (node (lf 10182981046450943836164) (lf 15302418532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 62126769446959) (lf 119311441666201) (lf 69827176546398)) (node (lf 10404368998033204142098) (lf 106115557138605) (lf 140202699612375) (lf 3309873)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 7584161895) (lf 14362402902))))) (node (node (node (node (node (lf 286739) (lf 15435874311) (lf 286739) (lf 286739)) (lf 88521223381137) (lf 8486466157489704943750) (lf 7047258185)) (node (node (lf 112711552966797) (lf 1695924) (lf 112711552966797) (lf 112711552966797)) (lf 11879620745) (lf 1712335) (lf 132507192090855)) (node (node (lf 117108525670547) (lf 17046683715) (lf 117108525670547) (lf 117108525670547)) (lf 11215908654132681342992) (lf 1008925627905638600) (lf 17181958382)) (node (lf 120409073885339) (lf 851282596235411612) (lf 1843297) (lf 3178821))) (node (node (node (lf 4630585349) (lf 13892780056) (lf 4630585349) (lf 4630585349)) (lf 2885984291) (lf 119311039013061) (lf 7315742763)) (node (node (lf 1433735) (lf 117659958689846) (lf 1433735) (lf 1433735)) (lf 129204227498147) (lf 123709085556881) (lf 508967238281003056)) (node (node (lf 30238247673875) (lf 15034081376) (lf 30238247673875) (lf 30238247673875)) (lf 16174817457) (lf 122060556427418) (lf 3252619)) (node (lf 121506572181645) (lf 96114251527134608856825886) (lf 9445746397716005191888) (lf 3277139))) (node (node (node (lf 1105927) (lf 10469629980) (lf 1105927) (lf 1105927)) (lf 11611185315) (lf 1794253) (lf 7584194661)) (node (node (lf 14026940557) (lf 126456320278586) (lf 14026940557) (lf 14026940557)) (lf 103915460059277) (lf 51132995624981) (lf 1007699)) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 105180088500219139439820828) (lf 3326223)) (node (lf 6375858207) (lf 565315) (lf 486445941139456036) (lf 3219847))) (node (node (node (lf 10268778629) (lf 11543371820) (lf 10268778629) (lf 10268778629)) (lf 10846928735012479320070) (lf 14027432133) (lf 130307497500845)) (node (node (lf 10403094675) (lf 13423370312) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 122610110881943) (lf 8255266875)) (node (lf 88520954912905) (lf 12617998506) (lf 69825498701855) (lf 3309861)) (node (lf 53328528777241) (lf 125907840344261) (lf 131407143297191) (lf 1597447)))) (node (node (node (node (lf 1106053) (lf 17046683655) (lf 1106053) (lf 1106053)) (lf 123705863938193) (lf 40136939708425) (lf 15638257893)) (node (node (lf 139271) (lf 15302295652) (lf 139271) (lf 139271)) (lf 127554490237064) (lf 1712209) (lf 140203907735727)) (node (node (lf 117108525703317) (lf 116561655005256) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 1794139) (lf 141304358904033)) (node (lf 981871590655615122) (lf 69823350956091) (lf 53332622934096) (lf 3227975))) (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 6644097059) (lf 7969930299079227113608) (lf 4501501009324950700074)) (node (node (lf 1140957193) (lf 131953610063926) (lf 1140957193) (lf 1140957193)) (lf 1053937981860438178) (lf 132505178546321) (lf 141303419363561)) (node (node (lf 47832447000599) (lf 15436734566) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 6241869909) (lf 3326211)) (node (lf 8117414157133615939724) (lf 4362584112) (lf 9445746397715736690848) (lf 3211615))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (lf 12148121765) (lf 1794243) (lf 7584194605)) (node (node (lf 11879587985) (lf 13087801408) (lf 11879587985) (lf 11879587985)) (lf 8707655931444491223180) (lf 50583239802900) (lf 679987)) (node (node (lf 7896026205551422750854) (lf 125359358771296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 30239925518358) (lf 123709890928845) (lf 3211543)) (node (lf 14966595743) (lf 1614019) (lf 1062977070777794724) (lf 10470088732))) (node (node (node (lf 110511187435657) (lf 123156845821996) (lf 110511187435657) (lf 110511187435657)) (lf 12282290339) (lf 14832738501) (lf 62129856929895)) (node (node (lf 15944596496403) (lf 14227767363) (lf 15944596496403) (lf 15944596496403)) (lf 11745452199) (lf 118761685827734) (lf 999532)) (node (lf 972865490711134356) (lf 12550750362) (lf 105785658228184424664121374) (lf 3309863)) (node (lf 53328528744465) (lf 8412670172896167502018) (lf 127558852591782) (lf 13422878792)))) (node (node (node (node (lf 1204359) (lf 12080840728) (lf 1204359) (lf 1204359)) (lf 123708011454617) (lf 468418346611163204) (lf 132506789388489)) (node (node (lf 647199) (lf 102266795671606) (lf 647199) (lf 647199)) (lf 58827831877675) (lf 62128917192777) (lf 9372026984762365821102)) (node (node (lf 99516339626117) (lf 126457259802696) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607919) (lf 6241869851) (lf 141304291786976)) (node (lf 3394345040695296950284) (lf 69823350956079) (lf 123710025212113) (lf 3244363))) (node (node (node (lf 13221568645) (lf 94568469331996) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 8560262142083443753096) (lf 130857723322538)) (node (node (lf 5435957257) (lf 13087752250) (lf 5435957257) (lf 5435957257)) (lf 59926403964965) (lf 5839167571) (lf 141303419314385)) (node (node (lf 84023517438318590189256710) (lf 17047347326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840787) (lf 53332555767837) (lf 3326217)) (node (lf 2214846491) (lf 141300197728433) (lf 6778806307) (lf 3342687))) (node (node (node (lf 1630343) (lf 139648446742556) (lf 1630343) (lf 1630343)) (lf 15369412773) (lf 1679437) (lf 7315497005)) (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 121510330671253) (lf 1745077)) (node (node (lf 13745371906056) (lf 126459138850916) (lf 13745371906056) (lf 13745371906056)) (lf 1499286) (lf 1008927827197329612) (lf 3277083)) (node (lf 1318945) (lf 55531042054213) (lf 56631493189671) (lf 1474695))) (node (node (node (lf 1155085) (lf 139649520484396) (lf 1155085) (lf 1155085)) (lf 15503646887) (lf 14832738445) (lf 62129856897071)) (node (node (lf 46730922074117) (lf 15033172035) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 119311441764505) (lf 2089087)) (node (lf 1269787) (lf 103916399665325) (lf 140202833862871) (lf 3326251)) (node (lf 87046200935750735069642768) (lf 1630279) (lf 62129454243941) (lf 14227767303)))) (node (node (node (node (lf 1597603) (lf 10201096216) (lf 1597603) (lf 1597603)) (lf 8265006124671624773776) (lf 468418346611146760) (lf 1080992019110461640)) (node (node (lf 1302673) (lf 109963377180726) (lf 1302673) (lf 1302673)) (lf 96218878664867) (lf 101553901283135817486237712) (lf 62129856946225)) (node (node (lf 7822122132367603810436) (lf 14228774996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766673) (lf 4501428942933745877018) (lf 3162371)) (node (lf 86322065875085) (lf 69823216705591) (lf 123710025113761) (lf 3178833))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (lf 55528357404677) (lf 876635) (lf 62129722712109)) (node (node (lf 2951695242168969035784) (lf 116560715481146) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 486413501586505740) (lf 5839151123) (lf 9445818464107209818288)) (node (node (lf 118207768879251) (lf 126458065109076) (lf 118207768879251) (lf 118207768879251)) (lf 103366241058964) (lf 6241820749) (lf 3211535)) (node (lf 2080595991) (lf 140750441906336) (lf 59930162520133) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 105564659515436) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113556504708) (lf 6241755205) (lf 130307900350637)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 51682885648454) (lf 1007707)) (node (node (lf 84122774184073) (lf 139653412798566) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 69825498701915) (lf 3244321)) (node (lf 53328528793625) (lf 55531042021381) (lf 468430992672604198) (lf 12483354682))) (node (node (node (lf 95118293082253) (lf 1474627) (lf 95118293082253) (lf 95118293082253)) (lf 11879637157) (lf 663631) (lf 69826438291503)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 123709622493385) (lf 69827176546366)) (node (lf 10404369013426501148690) (lf 106115557138589) (lf 122610245099679) (lf 3326257)) (node (lf 123705863954589) (lf 98531217821735768159698950) (lf 62129454243913) (lf 15033171975))))) (node (node (node (node (node (lf 548883) (lf 15436144742) (lf 548883) (lf 548883)) (lf 106113677893785) (lf 1646665) (lf 7584161865)) (node (node (lf 918820095555379332) (lf 14228553812) (lf 918820095555379332) (lf 918820095555379332)) (lf 96768164659336) (lf 1695943) (lf 140203907735787)) (node (node (lf 117110136283283) (lf 17047249022) (lf 117110136283283) (lf 117110136283283)) (lf 11216124835161333678124) (lf 1008925627905638552) (lf 17181958366)) (node (lf 102815008776339) (lf 35738356244535) (lf 53332690051153) (lf 3195205))) (node (node (node (lf 1409392645) (lf 116558433779736) (lf 1409392645) (lf 1409392645)) (lf 3422855203) (lf 128107668971721) (lf 7449960547)) (node (node (lf 1433759) (lf 123157516910646) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 132505178579089) (lf 508967238280806448)) (node (node (lf 47830433718291) (lf 15301640271) (lf 47830433718291) (lf 47830433718291)) (lf 16174686353) (lf 1810525) (lf 3260675)) (node (lf 6936696433977169445004) (lf 96114251522628260181950494) (lf 8302034753247350751392) (lf 3277149))) (node (node (node (lf 73735) (lf 13892812828) (lf 73735) (lf 73735)) (lf 12148056227) (lf 1925325) (lf 62129722662989)) (node (node (lf 10805715081) (lf 131953878499386) (lf 10805715081) (lf 10805715081)) (lf 130303739125901) (lf 46734814781461) (lf 1007667)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 123709890978005) (lf 3195157)) (node (lf 3468267126628559306774) (lf 581699) (lf 468429893160960036) (lf 10200743943))) (node (node (node (lf 110511187370117) (lf 13892943916) (lf 110511187370117) (lf 110511187370117)) (lf 10847144907794593103878) (lf 14832771277) (lf 1080994218402152652)) (node (node (lf 10403111059) (lf 1695811) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 122060287959238) (lf 8255135803)) (node (lf 119307817394313) (lf 12617998490) (lf 69825364451415) (lf 3326245)) (node (lf 35736342732817) (lf 117111478853765) (lf 130857454854342) (lf 1105987)))) (node (node (node (node (lf 1204357) (lf 17046757502) (lf 1204357) (lf 1204357)) (lf 123708011454621) (lf 57729796874309) (lf 132506789404873)) (node (node (lf 385041) (lf 15436513382) (lf 385041) (lf 385041)) (lf 127555161342088) (lf 53331750395977) (lf 140203773485287)) (node (node (lf 99516071190661) (lf 117661166649416) (lf 99516071190661) (lf 99516071190661)) (lf 132503030849709) (lf 6376104027) (lf 141304358904001)) (node (lf 981886983952621714) (lf 35738356211759) (lf 53332622934048) (lf 3342663))) (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 3615787041520735256611) (lf 8560226109437932765320) (lf 16040960235)) (node (node (lf 2214731789) (lf 139650191573046) (lf 2214731789) (lf 2214731789)) (lf 1053944579064422562) (lf 132506252353681) (lf 141303419363505)) (node (node (lf 47832446984211) (lf 16107044943) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 51133398294557) (lf 3350935)) (node (lf 8117414155484147122316) (lf 4362584096) (lf 9445746396616225063072) (lf 3244383))) (node (node (node (lf 1122439) (lf 125354795368476) (lf 1122439) (lf 1122439)) (lf 11611185285) (lf 1925315) (lf 7315693645)) (node (node (lf 14027071633) (lf 109964048269376) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486540) (lf 46734747664404) (lf 67076786634802)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 34088551759894) (lf 123709890928797) (lf 3227927)) (node (lf 10671579287) (lf 1630403) (lf 1892455) (lf 11543085063))) (node (node (node (lf 13490069641) (lf 125355869110316) (lf 13490069641) (lf 13490069641)) (lf 15503515811) (lf 15906480325) (lf 69826572574827)) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 122060220711062) (lf 999516)) (node (lf 972861642219094152) (lf 106115557187765) (lf 105785658223678075989245982) (lf 3326247)) (node (lf 53330676293657) (lf 7822338331541218279556) (lf 1071984270166769830) (lf 1695751)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 123708011454609) (lf 360328107062231048) (lf 16175145189)) (node (node (lf 647215) (lf 105565330604086) (lf 647215) (lf 647215)) (lf 10994736874783114616866) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 117108525670533) (lf 131954818023496) (lf 117108525670533) (lf 117108525670533)) (lf 12953460909) (lf 6376087635) (lf 141304291786944)) (node (lf 414348759850500116) (lf 69823350956063) (lf 141302345490653) (lf 3260747))) (node (node (node (lf 10000375941) (lf 12080873500) (lf 10000375941) (lf 10000375941)) (lf 93469629776035) (lf 647245) (lf 1941613)) (node (node (lf 3288604689) (lf 109963645616186) (lf 3288604689) (lf 3288604689)) (lf 59926672416805) (lf 6107603027) (lf 9445818464107210014928)) (node (node (lf 84023517546408279781031942) (lf 117661971955796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996881045) (lf 6510321741) (lf 3178765)) (node (lf 2214846487) (lf 141300197630113) (lf 7181492323) (lf 3309933))) (node (node (node (lf 1122313) (lf 12081004588) (lf 1122313) (lf 1122313)) (lf 15369281669) (lf 5436448837) (lf 110016382146554406048989228)) (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 990910679573102740) (lf 15302557876)) (node (node (lf 17593863946248) (lf 131956697071716) (lf 17593863946248) (lf 17593863946248)) (lf 12282282134) (lf 995415378645057692) (lf 3326235)) (node (lf 18144022470681) (lf 46734143692805) (lf 61029808136231) (lf 12214255623))) (node (node (node (lf 9887797112474236461060) (lf 12215287862) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100617059360931) (lf 15906480269) (lf 69826572574767)) (node (node (lf 46731190509573) (lf 15033983072) (lf 46731190509573) (lf 46731190509573)) (lf 35737416622125) (lf 123709622509769) (lf 69827243663423)) (node (lf 32437539397651) (lf 103916399665309) (lf 123710025162911) (lf 3178801)) (node (lf 87046201075363972919820304) (lf 56630687899719) (lf 7047274597) (lf 14228185172)))) (node (node (node (node (lf 873787397950718084) (lf 13087473688) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671624741008) (lf 128107668906183) (lf 1925227)) (node (node (lf 1433745) (lf 12214460470) (lf 1433745) (lf 1433745)) (lf 102816082665643) (lf 101553901350691461298487312) (lf 62129722695729)) (node (node (lf 7822230218758660702340) (lf 14362001487) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132504104607917) (lf 14967087323) (lf 3187075)) (node (lf 121506572230805) (lf 69823216672815) (lf 141302345490593) (lf 3211601))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 1315075282931302404) (lf 12175328519692063703106) (lf 7315742821)) (node (node (lf 9731940489) (lf 117660227125306) (lf 9731940489) (lf 9731940489)) (lf 486415151055273996) (lf 102157552558725185994768402) (lf 9445818464106941382832)) (node (node (lf 100615985504407) (lf 131955623329876) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 51132995575837) (lf 3244303)) (node (lf 6375596059) (lf 1153027620096835744) (lf 59930430971973) (lf 3342703))) (node (node (node (lf 9740205138888510980100) (lf 11543273516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1368103) (lf 7315497029) (lf 132507057823949)) (node (node (lf 5570224147) (lf 131954281152576) (lf 5570224147) (lf 5570224147)) (lf 4228243499) (lf 51682885648406) (lf 1007675)) (node (node (lf 119307280507029) (lf 139654083887216) (lf 119307280507029) (lf 119307280507029)) (lf 549473243359494186) (lf 53332690034719) (lf 3277089)) (node (lf 53330676293663) (lf 97926090784102505085681668) (lf 495453140528185382) (lf 12885426183))) (node (node (node (lf 112710479126669) (lf 1597620) (lf 112710479126669) (lf 112710479126669)) (lf 15637733541) (lf 647239) (lf 110620845065368920025317422)) (node (node (lf 99516071190675) (lf 15436636262) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446957) (lf 123709622493337) (lf 69827176415294)) (node (lf 102815008792731) (lf 106115557073053) (lf 140202699612319) (lf 3211583)) (node (lf 106113677910169) (lf 127008023060679) (lf 7047274569) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p2483662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bde1ff84e695eb19143794af38d8a1baa578c6c9098e171a577c13d09d52bb631b86f295d70f4456a4ae984a21732573c52715812b9623684730b992b8e24584870bdd2b8630b85cc8a3f147c27349af8cd626ba56fc12306b12b76038817293cb0c8c4f24adb828613aa56cc3f715a52b5e03580d28aaf111c2ab4ad58dde1b142654ad3896a1382568c6510c9a255a567c4510aa92b3624a86aa959709cc34885e895930d4c13880a9158f04fc1aa4ac58c9a1bca561c27506ad2b0636c86ee8fbb1f740544abf824615642754abd8c660ab255dc24505460b2255cc24504de0a8c11b4ab7830606aa55ac2730d1617a2559c4bb0ab61372558c6d90dfd2abe03e820503611c763e1871d00151e263e08788955b1914555c5330de52aa6038828e9547048c2704aa18d12179a10fcaa1123206cc0ea880d120a24cc55189531552238410f81f910aa14ec1d983af0dde164c16d86dd0db6123c24b89be955307fc10f4aa78dbe2a9629d86ee9547080410f4aa180e2087a3cdc79b087d2a763698958843f087c4494a338c5e1afa4b8c4970835087e0ea805710662a7410f86d30daa25644a0897110aa03cc0ac497180660cf41bb83811192108643a82838dbe27f210fca9d0506031c0ea80571066203c039815902ae048c4198355115e04b44a5821f101e241c49a86d5084225040798855152e083c5198970843f203c0638935024620cc1aa88af025a252c55080a905aa075440689051266238410f84f70da61b5421084ed140225644a0859f0b3a0fd44ae85b10bee03d42ec85dd0cd609841a3872507620bd418186bf12bd2a860e6842189d610842774a9f84e20d4a54ec1d500ae2a64419428383aa015c4198283153303ac0ac428390662a74211842903aa015c141815702460d5c2768a98953b203c063805700e600cc449833d03aa20cc0ac86d5128203cc42a8a9706ee0e0447088c910ea1b7c543895f0c2e27f44ac4a9b8daa142a54cc94b025a22ba54bc37d06792a560388430952714cc2664a9187fe179a547c6c509991c9609481250e492a3612f835694ef0f5453b4a8b825a0d2a4bbc3f70bb90c7618e830d01510c16182897701312a260f28592950f0bfc1d9473d8e7a0262542c5b10bb12a0e13a8352950307a41d94a7f896a133253ec4950b251e563ca843e94f7078c1d74a79896a132a53bc5b10b8529d60a184ec94e716240a949dd93ba171a538c3d513bd29be29a8a6d87aa1342535c0eb036129a604281b094cf050c1aa4a6585ea0ee2531c1d507651e9e13683528f2f1e9c394c43f0e521e5a530c08505a5297e1768235055d29763788a5b8d8617124d1c201134529660a183568c170ffc30585ec94af19344bf4a558092012c1a64a538b8a294636186ec949f0394290818c949b084419183c0949702641d38a498e821eec3c04a478c8a1bb2522c0cd0151290e1c983ac86270c4c0544a4180ce0f9c2184a3f8c361b02194c329062a02a23c8c0cd05d602a238fc71f0f2210fa51ec5b10b8928ee24c86aa947310143098400946f1b643764a358c42189c2e14a3383a2148c2c14a31896a137a517c419016a1052516c5b10bb528ae36386fe94531a3418986be944f0bc4175828e944b0e741a54a178a06285a511c6c70ddd266e510899b0151288614f8364943f0ffc2774a1d8f2610fa50dc37506cd28662ba8706942f08240b54a158ac21bfa509c1c906cd284614782310521283e2998592941b0a8c1654a0b86260a3a504c31b04a20a42503c24905192816126831b0521280e13a828c94030ffc27649ff8db227f632886ec93f71b7c37749f98d8a1bba4fbc31713eb093414849f38b6217dc2e349f1803e27be1e683cf086127b616482cb08ee021a4f5c27106a127a6136835093cf0c44138828e93cb0c4405449e385220a3c118825c92e325c419d80e893c310cc218846507e5277e25a84ce93bb1b2426749db862e093414349d993b20c5c18d88de93b32174192887293af094430c828a93ab14d426847718f8a1dc24e9c24d10dd23be477801e93a312a421949cf8fee247405448b5916a1f7400f49cd8a0608540b849cb864a1ae24dec9bd1225272630c82550519271e19286be938b07440c649c3873a1bfa4e0c6750cda26fe04c843f0e7a1f143c949bd8c2e245a4ddc13b06a926e629a81e90b1d26de30685e8936b073c07381489367158426f49b183c60eca4d7c5590df526b613a85ec935717dc48989a98da622024d3c5410ddd269611c82909347084c05449a1896a267e2a084cc933b026402f873b0f861cc24cdc17f06cd26662ed86cb0699265e31b89958a4e1bca3a2c07d05a51cbe04c872f0e89264e29d858e932308d413d498f84be0a2a4c6c203042e02a24c5c3d1099d2626193806b051d08ce16982cf04660aba4c3c1ef075d26160f483ae9307095430b83270522032c36047258016026439087c50e791c8e00587250e452606005843f0e461f043ca455788a2155a4bfc6df0dd91cb6005872f0e5925f618d86b892f702dc4bcc099061225de39d87c30eed25d6386870692e708340fe80a892e3091c129801e92df184413a828e92db0f54265444f889e007a4b5c12d09c125a613186750bb5259e26f86cd069525964b289550bf6255a4b2c6010bee256a4b1c8a90c0222b24b0c2ff0759) (q (ReplayFast.packedGroup 6 0x191c3cc4bd18f721a0a5e7c5590dfd233648e88cc979b24c400e80130036007a5e5c25f0bb52f2625485aa978f048c1aa4bc587420e7c39e4bc38206045445a4b718d562dc424c873c9783092c530801c977f040c08a881e977b2e6c1968898977714a42c74bb98092011c0ab4bb78abe163a5dac47d09061aa25d9c45908ae13425d8c78907c12ebe23e84810b212eb622f84d08a3b133422e84ce82f312dc0bc852f174614725d5cba30ad52ea61e483c5099d2e9e0ed838b075d2e963d6856a974712dc28784cc974306e40dd86fe973f1d640fb4b9d8906120437d4b9b87920f2c3674b718d561a942488b70973319dc37e4b978c72172c1ed8798972b0f440214b938cd617a25c8c2590679096e12d85cc971f0e3437f411f8022047a5c6c6730df52e2e24685908c7318e42d985c49713048c0a94b87896e14a426648cd802623325c2c66b0e092e0e2ac84de96ef2ddc4a34b6391a62d8a5bbc4b516ed2d660098b5897030124023815496ff127438f879c96fb1b8c1c68a1496cb22145b24b7b83de078c4264b7991420074009801b10c12dde079853509992dd61ea85c696e7125c2478b6896e319bc3cc4b6f8e562db63c683fa96d716c42ee4b5b80262d6a5b4c55d0aca26fa070c4b9024a03825aec01316b92d9e25c84cc96cb007400d80130fed2d8e00e801b002621025b0c11503612d7e24889be96bb006c00e87b296b7007400d88b496b3007400d87c2919b00744664b578ab2163a5aacb4916a7156438347538ea605ea1ebc3d709a12d4617f86aa95d312bc38685ae94730bec31d89be943b12bc38686c08e8b0de43a249ef8db22ac41d783ad0dde06ec287856b016e264639787b4920f0a8c122826d046d240e18b83b891ff2c2400d42c781ca0d9a161c2c70586010a47dc8e906cd23de03180d291e715742b0879b0e521cfc39685b50d9d23be09c818701d123ae37986ed0a62150c36d879491d3062c22648e5923a0a8c1538013119b006c3f2489b853e0a8c3d280a884831c7439187610f2a193c120401f9016007a43fc7ff1135207e3e4881e90c31f6443f48418fc221823fbc7d510811f963fb88ee8f9b1fec3f247c5900e1f123e1c7cd0f851f0640187c08f77203c3dd47b38fa21eca3d5c7ed0f551fce2438a3888a71fcc22947a38fe21e8a3c1c0450f050f3e02a83ce8fd3014c4c84405890e1012200c4870801100e24384028f4b1fcc3d243fd88fe0ff21fdc47f07f50fe623f83f887fb0f1c1fe43fb878e0fea1fcc3c707f1114e3f48452803b007422940138026114a00dc01b08a5007e481801e913723dc00f481f903e007a43fc89b003d2186466801e908321fc00f47e591e6007a3e2c8ff003d1f0e420801e8f8323ec00f47bb920e007a3d9c861003d1eae472801e8f4b23ac00f47a391d2007a3c1c7e5003d1136226801e879f0f3c00f44438886007a1e6c3cd003d1df63c1877c8eeb1e0c3ba476f8f061dba3b3c7830ecd1d5e3c187568e731e0c39c47358f061cd221fc7b3087d02663d9809880171ecc00547278f761c9a25fc7c1097d1dae3e0876a8ec71f043b1474f8f821d3a3a4c7c10e911e363e0878c8f331f1450e47218f8a1c823c3c7c50f0d1d1e3e287468e771f0c39d47438f861eaa25fc7a3097d1cfe3d284be887f1e6421f40998e86026239dc73b01311cae39f809880171cac00547278e4e002a392c0490e491e4e241879293c327bc4f0499d808e267255ec60d15d129062808a40947b17dc51e4a39879e28e2512c32d1449282630b8a08939301c44e4426580960992099c0490265099e025826684d3012c13444bf879212fa340c4830d01127623e849c87c30f141f0467f890619fa341c4830d0515be240856e8ad712042b5456d890215b21efc3c507bd017e023805e87fb01341fe43fb809a0fea1fcc04d07f1126e23e849a893f11f424f4137809204da09ac04902692ad63088ab48f23122c3c843ef879a0fba039c04f00e512c624284b089671214259414b80a2052a0a6c05102990526028814893230bb44c8469389161a4a13dc05304f5160e244858287db0f341f643f1879a0fc234ac48b0d2910161e7840488030f3c200469789161a5a201c3cf0805293e1778abc833f067c52749b580a226d25a7c70f07812d363398a2c96972a3c3774b49896a2d1e09684de952b0ffc54a47418e820262524c66b0e150e8e52483a2968b09cc17947218e42002a5a1c063050d2d0633986fc967f0a941654b3d8ab21c2a59dc5330dd52ce61ea8414966f05141aa4b358a662bcc5494b3383060d9a187c321061e02a2598c633055d2cbe1518364965b14cc4fd4793887e19fc3c987c50f712cae28184a90b4d1de63bc87bb0ebd022e0358ad702e611d401b808a965315642734b27828e0d52592c0a91647014402983508fbb22ec3ee4b2186f22c2258fc70d0e092c76343870496371b64378499b86f2266a58cc6610b992c5e0358168962b06341b34b138c2e1b02588c5690ace26fa587c70f0d121ae23acc75901312c363fd855909d107ce04c81f30eb31cec3e18758961719845744b09854e0d92583c12302d90e961d28a49949202623a0c7bb0e812c162b08ab088e711cc2aa4b038a420d9a580c6630d790fce1e683f295ff0dc41df4afd8c1e1a2435f4afb80de034a57cc1230699) (ReplayFast.packedGroup 6 0x5ba6b0c2a706d5087e10f821c988f04b46234d5f86361aea6aec72f0f6a15b26adc935003a006c3dd4ce5922633944a24d598b6217e42e248fb8032003c47d4d578bfa0fdc6294d55817202dc3534c5398a613826a7c2751a9d354e1918cec9687093c5a1441f89de107c2754d518c920be43524d4f8c1a17b2019c9e704e20c446a780330511100602a84009a9f027c03989e69a9b2c9c0544d4b8646018c1484d4987760ef41888cba99cb17f43398ce496d717e45b546af84ea17ac35782889a8f1b6437e4d45828a13ba5bac5f90b622dd26a1c49703e2164a6a0c379030606ba69fc5f912ef16c44bb4d3d99be320a69dc3d307b2260269cc6370d71343636c86fa8c5b213c08a8d0c852b19b414a862c9a6f15043784d3590960dfc4354d338a761bca698c6c30bb934be18c80631a5b093c1484d2b81c60d52604cc0909c134a618c87449a4f01a41f4842e9a4b193451b414b81ce052a67ec37306aa0d4c1388cfd064602a40e783669a4719cc32285f50d4934862d886d9137e1cac31f86790c5a1dac2f0822904c9347e1ca867d0df934760348d1b84ae0a4268cc46f0d81345e31b8a369a2b1b645a04d138a66158436c86eb0b1a1a6c61a4d11848e094c3dd4d0f949e1c2a4cfc0f3133d34363e08103109d342e527836c9a1310bc683c46f07e5341646b82ff10d5340e5a68d0184be0d4a67fc8d505fe21a267ec37319760ee267dc77d0f3533e62a086510de133de32285b10bea171267ac381067933ce24584890e0533c62d885f50bb533be038829099db01bc148414b839e052a675c10d0a02135a674c5730e0d178e2f1840299cf1b645524b5984ae09241e785ec908f211c5ac4ce587ee15842ec86c30df529161c986fe8393072452245ef8c260ffc2f74149803600741e787cd0aea13bc27384f902912cfe32d8b3e99c72a3c3754ce18e1e0eea66fc6db0c7e1bb266ec4cf0d92170a66dc13b06ad336624a858c99af08d41434c058b6630121acc13f06b132de3448cb699ab0f54669c54115a932262988c888e3b1c743c283de99a31a443824ccf827e05c2666c6890bd1332e0b981cb02dd33263b5872a998f0b7416c85da998b0f542674cbb841632ea661c685152133061928288997f1a142f44c1584ea305265ec31b14c130563038601182932ee0fd80a899731b5445e4cb78e1e1c1265ac4f309cd11d60d581a708ea0222659c0b3016a1aaa3c8c3bd077631e43c84c7b98f61bb2658c5750e1a1c0a657c6890e0906060c08524995b186c35f4af380de10ba51ccaf309951dde1c783910e5e1cec3bb8a390a5614dc638879b19570c24654c6db0c861bb251cc73b0eee1bbc37986db0dba28e44df86550611329e0f783b2994b191451b4ca390b6194446149f98a6627e45494ca1860628e63258a38993f0fdc2714c9d8f5a15b264dc52b0a6e1e6264cc12d07ee1384366834c992f14cc2c74c958d9a1382649c12d15b132460968156991f03bc07a8720991b115c4df4c8b8a56322636e86ee990f14dc642c64b0de5320e37786ed08c214ac3ca4c8183aa0ee263fc3ad076631041c781f1137d05360e9814c98fb158c2ad89be98f71b0c2e14c7983960d5263bcc650b8531d612f85e098e70e541cb89be98df18ec6374c7185f628e44df8c6f8db61bb233bc6770cde26fa636c031007a0a32635c1e5132531a612f85de8267035c0994c678bfa0fdc20d4b4d8bea2d32632c6c30de1318e2b08563149531862168c5f87a2170a62ec6890be1316e27684e703a6038c0a44c5988da0fca62bc4950b21315625a84dc98a71b242ec4c518dc21bea5afc5b11185126624c8b5e989f0fd42714c4d8c921a92625c0f314dd31264b48724988f07940a94c4584a6091c45a4c4384aa0cf2620c391187f077c1d74c3d85da08d41564313864e0c4a61dc3d1085930e60e58148960312a421a47878d8e1bf2399c32f06621c82253c3df0f0e1cca190c321094e2c0258ec70d163930de1be883a986b158437d4c33863e0dec1e14c318b861b2426540dd86c20374312c35f06c218940bd87570f3530be29686ee985b0dec1de4c2b906e0dfc42b4c1990a2045460c4c29907204544304c27893207b45074c258c4e1b3a4e0c6ab0d4a126424889c0984716ac21385a8984315045604c1f8a661bba5fcc92317f130764a98919129612a427b85ae983724441ff89429833214408187c4982f0b7c15d4c159186182c45b4c1380fa06c20dac38b036a0eba608c11502061f9219ac33509721b3a607c6df134d06d60da8360981b0b743c94c0b8b66170a1cdc32d02520e6a604c6c90bb9301e08181150f4530163ca85b50e45300e3e5883f137d2e663cc8bc5173226fa600c32d06c51ede1ce86fc86c70e741b146578cae10fc3db4bff896e132a33dc67b0df92ff64068905137d2fee4048901137d2fe63fe88f5137d2fde0f583b297eb214c1c0887297e721341c0886c97e3255c4a6870d12b12fbe0ee812902ad2fb61dc8b2706391e5e3cb854497d70df41bd883497d306f41b04be7909a040c08a887e97cb14f45f1c64b0dd52f8623e84810b192f7e1e483c509952f7623e84830d452f6e5c08ba9137d2f6643287cf10be26fa4c5c0eb13152f5e49388f9100226fa5eac23106a52f4e0ed83ae972f021423c439b87360d2a323c639172e))) (q (q (ReplayFast.packedGroup 6 0x18846064dbb8ae2356a694cd29124117c62f887f30bd1268e59189a29b73291c4a64db784ea33326d6cdad12ae181448b4db588ba10526d6c6070c02244a6cec271015133363088ccc9b2f004c00d801d0f99364600d8013003a21fa6c7c49d0b19363600d801d0799357e3448cb095ef13dc57b4aa18c1e2a826a6c3e709ad3526028805509d933f634680a899e7100c27347918e0a2c8c3c84cd7929a29dc4a74cbb8382055a5f6c12315192c960a5836695c725ac2b74ac98b26143c2b740a1814236324f2c0a113c9072605081c8829302840a449a3814233f24cdc0a11a9926360508d4892e7028465d431381420c4a373c0a10dcd24d60508bec80270284009401b8142006a47fc0a111fd0c76050831c803b028400e493181422b22496c0a116490c3e050830e8653028419449298142268a492c0a113192486050899a81530284054491d814225ca485c52b0f31239e127828b006a00c426b48d38196034414748a187ea1062442c3e90799219e2c784590b2120961c383ac8fdf07bc54347a983e21e9618183b28ecb10342ec45158c8a2cea005c00b0eca08fa1b0c361075a06d437785151769028644280a11251151603982868143365c52380a089170fdc26e4489822a020c0d744878c9612162a186f288f7081c1dc444b8ac228c2220c10b152d10f609184e28143112c412848b090a364449880a10d7610f449287a505ea329a21ec44b104a122c2428d911262028435b86bb05ea239c3f7847b0e261c3446989350db2121c433848915820ecc0f181eb03b60eb451b8ca9072a19544df872f0a5a1ea43df8585123a151422084fd087a1444287892112161bec26e83f70cfd112e24584851b2224c405086b70d76112c389870d11a624d466b84ff09f2140c490890b123a122c2428d9112621aec17a831b1142219a494c6d31251228636c88e70fde11ec56083b30a7a14b45d083ad148632a41ca88a1137e02c405c8ae3125a0fdc2ff841a99af24d446982f5091312142448ac10766149c0ea85a68f4b0c944694487926202846c884850916357a225cd971b1e2492224c3871309028605088848883121c24484f109cd02866ce8931124a364422480a10896110430b861b1252242c67989351b5a27fc433824d1b6a335c4238cd5123a044c08d810700e6021c3d28287046a0b3266bc24d0142042c0818115070201cc3d28cd7059536d6224844b08820cf41c086d5108e335448e4cf392621c346794db383e21cba6d8c5331b5f0f5456a4d9d9b2e1bbc2998d9c9b5b185c18d892913fe219a6d5c2390679363e60f8d8e9aef093c6bb4da9849e00dc1694d8f9b1e24726d3c24d0679369626d85dc9b4713d42734c818ac232042c74da187aa172a6cbc48909161b646cb4d9f847228f26cec6d51239366e06b834c9b330bf44df4d978e1624d26cac79905ee0bf439e4d918c6e36426c9c331024a0d326c8c48909161c2c6c84ae38c2209d45714d91946e24d26c7c6d511092b3e1968ace99cb2554672894c9b1b0dcc6a44d8b8382054a55fcabf0dfd36263228b1a9b0f0de45974c65859e0b2431b82390b892d9e32285ca959f0e741a44a65888e2b3a4b1c0ef16cd1f5e3eb86d511451f5e0cc88ad03221b4c45489630c8a3194453820f1b0e362445786eb17ca14b43eb833d01d6040c6148cdd07aa22746c588ab0ce629943524d8b84de184c11b82890bd20c4431986948faf227c3eb88990472091c12985c50c72172c43085b50f360f7406a872c9b131b4c454819912c622b43228c65114e083c38883bc9b0f1b4c454819912c622b43228c65114e1f6445086d9115e1c446a44c658a66319467185c501d635fe11c8a969af318dc3764d6f853a0b220ccc199112a35f410788a711421f6465d81911af222bc37188771ade35fc19e81190206228c61486d3053a22a442c8651167535fe43b8d7f049a21626bfc7d9114235e4457887704aa35fa6b7cd7d0fb222840fd8329041e229c44a8d79115e21dc3718d6f10b2361c6218d7e9b0f046460f88a29adf093419e81a3059106660cc836688d31afc23486b88333060c6be819910ee2a5c6b78247152d36163028d8387aa33726c0c53309a135fe4ff88a89afb0c941dc4d7b864a0efa6bcc70f07760ef40fd83289aef020c1694d758dfe0b9437d4d7381321ef26b8c6d510ed35be129886085570aac1b24d6d830a0d9a6b5c079036135a607f837704122ada09bc15702b2035c09b47518e821d4409b4d6792b20e4c4544d658c9e14dc3794d3b8db2337c51b86ef0c9e14ac4df47598eb207d25c9c25f1725349e153865b0d0a18d25cdc1850a4923ce5cd88f281c303bc07048fb802a23ea638c533158123ce24088f2976b0c0c6384b99973a2e624e0cbb5138131f61e28d3a96e712045b94c638902318a33bc4830ced126623e84989783120463e4b1189022c42373c381178105e6373817896d312045b4471d878a1c725fec93317f92fee4978bfa98072114601421f818e087a5acc60d16b132f63318cbc985f1b7461740e1866203825a1c319168529de2fc8a769a3b18646934cc38c323472615c60f198530465f58c2a977f04646084b5d82162efa5adc86716b922ee45d8b5a91df040447745e380a6178a3f9c0550fe5101602a8404880701542014d5b926a004c6ad4d6381d6) (ReplayFast.packedGroup 6 0xfa61f485cc9723043c5c84de58306358400d4db385b20b743c38348941b092c5064d9d85c60d226b1c1df1b65340e024804b069d339601d83f0993709643f247278e4e1d2c07c4be981721d62583c0b71bc91486335825f0bd511b604181b1034e010c290846c95b721bc1ea88628def1b3c37b85da86af0e4c1c68894843f0d5c10f89778daa224a3bdcca90dde326c39e421f86ae087c4a044238846100a10fc35711c2254c3bd897710aa07a429a8ce500e2087c48c8be90b1e156456d894b096a0fdc2668ad301d62c1a672c3570ef6254c4bb88550a6a299c4a584b519ca03ac2664ce586ae224c3bd8b7d1a22254c4bb88550a6a05cc665821d0da603344ac829119aa387448c497791260cfc0a7819114ce252c299897700e224640998be995062572099c4b507ee138426e84cd0996070c06b802d026603e43a3874c92ef042c40781731996388a1abcbe90daa2a0c1ab88d90ef623744bb8071119e100c7168e2892ef1dec5f4835711ba23643f08a67080a235c2b0843d119e25dc7158ce51a06237a1abc357193f01ac027893086af2fa436a8a8306ad27865be843113c2272450383e900a60f321abc3570ef62fa45918a67080a38ac4bb8c9f129a2544681894e993f327c6b1893d1a26256a6b1c56119ca31c4681893e99cb255c4b2867306a6097c2ed86c3171925de715861b12ee27841298290993f379c703435788061dec5f48b7d14ea0d5c4a789391222250c1fb8ad3024638540b743578ef6100c53a8b2317d20d5c3698ce51c3e158464f893d122a256c24a85330b19327e7168d03122d0d5e5be835712ee0a44508825304aa38243e287c11c5e1eaa5bec0ff027605ba4bbcac706250d5e30b835712aa251c49e89150ac20f5451889df0246358a1abc6170be6367470f856116fa0d5c42189b912190d5e71880ff06ae04fc69f8313193d0d5e1ab825f12ed38c6665816f062604ec69f8c9f84be0a1c11c8b751c152df60858c9f02de048c5be4e1f9c42379e0858c9f1bcd36764a28e2d12252fa64458be915063674673883c9b3b237436c87e10ef6299c20288d70ac2367421e813b027e233c63888d51c622e3446f4be9950638e4533877b16462fa41aa813f1c7601ac70f4e3b86aa04fc08681731c47081470fca9f01512fa671d85611c4637e421e8df51c7a01c45f4812309c611fc70f4be993d22fa271ecc7112192fa60b78c7117d138ee63889369c73339c41b4d9d8ac210f4467807102e208140fc8d9c887b17fc1fb843c96b309d43068b59140538c6038861b062629047184e37809e05ba716c5ff1c5938d651884e307ee2432719c61b1121389e30d8e269c6328444f84e2f8bee38b61fb8561087938ae0388619140e10c41f489bb13e1327e09d80fd02dd10f621e8c9e9c5329d446b4e27895a10ca712c1c109bd388e638893c9c43339c4254e1f8db2158456085370a56347c6868c3f0cf226fc0f883b31bcb02ec2c84bbb8aba2eea3bdc77b1126299c4a98de50a022504038880f06aa04ec09f8d110da625642998e1d05220c4c57a895e9c3b186c30c895f15ea256270dc7b90d01386611185dc9c2f0914143830b063202a2672cce512ad380613882868ef71dec3ff8e0106aa050c09d813f02c6384c36986d5129a141436c8a4712a2186c18982909c2b043c4f4887e9c27091c129887e9be30cf436983751be22532708ccd5129938063bd888a99570ebc1d680b705ee1d62390c7210ed209923bdc77b1c020d54091814311ae158465586d511a9383e12382531081383636988da9c031dec1aa8123028604ec0af8de50a022df4703844b1c01381e703893696fb379c2258e0b067a0ddc5be88bc9c17091c12987e49bcf382419e86d306ee0e046f34e09848e094c3e64e07909614d45604e0581fe043c3e64e0199ce2122655ca3111ad1dee3bd887a993f13743648a8d0bb92e2e03281091c011dee6388a830e322e2c1aa812300a2050c64f84810aba15942b089470ff223c436c86ed158211842c483b31a3e32843bd80ab12611dee2b2848101322da43bd8caa993f223c4408c9f11112e2e27d8501126e24f448d87f511da158436c8ac10a6e14ac6868b8d1a3e30fc51b866b0cf224fc31b89bf0c3607c45c586b69c0701ac10281689c0305a46e3c1f91b8d36765918d9d06a137be07e8dee971f1b8c5c74dff84be17726fec589075d37ee18782d29bf30f1c1e488f10ac213726fbc3f7108537d6024804d09c536f60278dbc9be70d6c11a83649be327fc4364de79bce27fc4a28b7d118537be08487f69bdb18044464c3f872e30fa5b7c47f16dd37ae024804d15a61fe26f4c0830fc9379e4358b7d10b5379636a85049bc709d430885ec9bc335d43c986fa9bbf2c8c4904ddd81fa04243e64be981fa04243f240dd97d203726edca4d1b81376613a86890be13736009801d1b99375e1e886bb091a105257ec4ad15f937562c087069ba715ec385446d88da15526e8c06b02e1373e10881ff015125f6308897c910b183427d83ff00e2182c500843104de04f44424dcd8036207a6e5c16d02e6050403580a89b930e3c17d83ac9b8f08140544dc58026006c00e87c08293004c0a44dc3862625ba524ca490d4d09e613c85ec9b832c8c4984a0784da281a6dfc66b0ab21c22030c06102e536f603680a8981b)) (q (ReplayFast.packedGroup 6 0x2e7453384051bd600c473a85ff13c2042c1bb8e73067a12d40998253048e2a342938d690f8127864258d211cd100c674385030c3600c44f04eb9809a012c2ee49078da620b436c881d10461f1c6f88aaf0dda25ec328838d1cce269c48388189d3f06c4041886087970f141e588f90c02171a3c3c78715153a6627b8402982724746094e938c8a25b429e8e9e9457397419e41bf836e2e84363834a837b06fc0de8a2b069536861d783ad016e3a624f0c07113c118f63028da0852b18f414a4a958c262a526c7cbe11b1d124e241849293c31b544f04935964624d25f4c47d17d130161bc8e928dcb0f2c60242958dca0a52357c6110d5d2e2e0068b8a9c2f005c70b4a9589f62a5275bc70f07793a461bc8e9096df01345b74e2780de389a506c375141937961bc8de489130e0424447d786fa1f5a58bc211162d37be0858dee9d6b0dec6d34ce588e23392759c06b050d305660a88c49d5301440a380a89d47079c1d94e838e660d2a6ccc5031d0527be5578891155e240449788091d4625ee36c86fd1be216144bd83ad05ba27ba4bdcac10a5a14f436c8ab10dfa0eb41d7856905ba36644bd4ea3955e37c41c688c71842214c1bb8ea310e627fc7284bc39026299c4354aaf9d2e0e346108d25155e0d5c43c883b10b60e04126833d0f4e2f0a6b3c12315a52abe5578d6710fa1f4c36c8be5173a0e5c5608c6f1d5214b4758c3b303d631ca757cb7901063a326b3c6d917ca34945ce8c21072e0e5437a8a47158214b47528ead0da6359a756c375049a0cf436987a70c593a9663787cf10be2f645da8bf6955f2abc74bc6d90dfa3a5c3764aaf87260e541cb8c21155d3a0e0388e84955f3a0c7528aae9ccf399c40a4ea58f8e299c6f549079c9e398c41b8857041235b44838b211bde3a92731ce631c85393e40a8811102609347274aaf8db2291c560852d18de1b645f28b9d1d5a2aba741c8171d0621da756c303176a2f5c369887c955f1b645ce8df10b0a0ecc557875901563704755c6d310293aa636c86ed194214b45604a698aa229a2751c38d118e361c6b68b091c962ccc510801f001a020c7514ea780be055a752cea51d252abe69286d90dda290c56083ad0c8a22a4293838d111a20b4427886f1186042c5574ea58aa22d92751c91d1d1d3a8629e864f0dd51996332865d16c92a361fb8aa315193a7e1ea860319ba170c07780f518093a765cd808516c9397e0ed8e5e9d370e4c43b4e9983761d62557c379155d3a5e34e83ac845308a41334e95878a0f2c2e14e939b0e06c40d5808303061fda2b5c7b50ad53a462a485511bc93a3e0098e8d8aa206c2745c64d10c53a2630d831319da09c41444ced8c360c4c67680a89d0f140c03889d102de050c2024e858412042c0b94e838db234944d388591cda20e2740c40513a105060a081709bbf01ac0b94c4d85fe3132546ca8d16d52abe5578dde9cff37c45338915080a140c0388b7d13a2256c36c89a71a4a21444388e5d19e939f636c8955134e21444ff8e6d10e139ee11c8e5d1c9a39e63248a3c9cef18dc51e4e759226210c4ff8e6d10c5274630d89d09ce725141ea89f313fe08e467a886a9a43213c41f884b07aa29dc1fb85670ad2193c5178d209ce31b4c737c84f10de39b61268cf49cd70f1c1e585d89cd312d42454b15887a17fc1fb86f90bbd2c062288b148a3719344294031806200fc580417d8a3612e40be4e6790320dd44094e6393763976126824704a61eca721c9bb16460cf4085810f06aa0d4c1b38365027e08d4226818c9be331c41d486f5043e20ac4458df11cc6397443688f50ffa248c721837711822b0429e852d075a2e9c732c2f71b31398e1c688c106ee390a6f8cdf118e2222c4ff8e498da625326f8cc710dea0ea4445886d043e20ac6f888f50ffa248c36c86fd1cc623045d38ac10dda0eb41d7852d194202dc7244e6398e2222c436824d1842390c6c38e6197ce0cf26f8c24d071a0e4c46088a71be230843d38be69cbf07ac39e4e5d8702390a5c9cb93159d396e01d83ee8ea301243a84e598cc21b0272bc14509d539561bb833c9ca71b4c4614e518da6255a727c33d1b0e2d72726c253048e007a725c103022a007a20bc417083a17fc1fe4e4985ba25e2723c2ef0d2d39161238253103d363e3978b690f42363a5d9c2e10bb51cd6268859302b202d45d98411093a017c39a87a09b3332a46cc4e4398422132720c78907bd38fe25a86ce9bcf19e41334d958dc2157437f4977988225da67ac10b19e925de6ca8c7e843f379c4bb821e93eb31046548d9918fd087e6f388e1043e22bc4a98933120a20344a0853311261b4c4ac8c1f15aa1bcc66f8db10dba0f6c3288645123231fc43a895f00e2186c17a89f49c7b03fc08787ba9c6338c45694e3b85fa0eca718c78b07f5379e6f38e311c731b544454e319bce236410f88a712721b641c987fd1246053c61086fd14860ebc05b82dd17421d62717c24504de0a2a6f3ce2f0daa21ec71786d5043e379c43b4e2f843e31c44518de711a92e4e5c986fc9c531b4c4544e238da621ba70fc0eb067938764488e158c06192424a8b50950b17dc5424e078446099a1d8c1f1076237f605d85928e03120c240870091430a342f68057114133662b08cd88927126433f87930f7e124c3974de78db20e4c5608dfd1489) (ReplayFast.packedGroup 6 0xd743cc879b0efe1eb43dc87750e5a0e9c3408299068e04b4197856f192e090c56a86ef0de61b0c32b85c1045d090e046879b0e5a08843b387990f1602ac26484c5082e0fe431186ed0d860d9c1b2822f0bc208e412185c30be61d6c14f87e302fe02a4027805305151f8e42a884d10a621446af884a8eb721d4436887310d6293c65846238cae1ba437286ce86af24c41ab83ad075e02dc0ed86d9158228dc31186fd0a5a14f431082dd0fa621f44df462386ae0ebc0ed83ad016e24c455786d9158228dc37e852d0a7a0b7431089d1061325e418487e319f50d5e3118931071a1f6c4598ac10a5a14f43ad835710f11d6e1cb8ca91cca3ac21abc623071a2b0429e852d11661f6c1ca839712620d5c49481eb137e337c72943578c460e341ab8ac10a7a14b436c88b30fb624c407780f50992131436988c319be1b943cd86cf0e5a089c54189f31189188e3ad8623075e076c0f181d5075a02dc49886d9158228dc37e85270a5a14f416e862117b62e743e98b968eb7188c1d781db03c607541d680b7126237c455786d9158228dc37e85270a5a14f431b82dd0c422f6c60180eb06ee06ac0bf81830eb627464ff8b2a8eb70ddc17a897917b239740228d770eb60b2a311cc2113a20e5c4988ac10a5a14f43118ca9178607ac3e9887d18e52f0e560853d0a5a24c41d98bb9172f21f47324623946e18dc560853d0a5a149c36c89d1072a0e5c49889ef1be22e5c0ea81eb173a2f6c3108ec310ae188c41b4b9d81d620dc6028856972f28dc31b89d107660bd441b8ec310ae361c6bb8b330fed27464e88395072e2b0465489ff0a5a14f45cb81eb16552e5e65483b305fa2cae3698bd693a330844988395072e27bc76189d103d62b0451b852d0a7a18dc595831b141a369c0758bdb19be1b4c3164b2b97b21b4c66f886e93a3308476189d101d6369c41a8b331455275e37285c693a324a4498c6d9173924a61d9815901662ee41ca8397155e25e244dc26b046d1de66a080851bc91d6e14f8c1311351a5e006808304b237ea311cd870faa0c6c37d8559164235b45b28551172e32f40428041059e1fdc14f8183123a3a4474e81ac8aaf11c472d40318aae00c464d85850db22abc61087788aaf00c436c8b9d1936161436c8c21158214b429e83ad075e32a417e82f7174207d43ac875b06a31f8c3cc403193de04cc380838d072600c41a888950c46216a1a8cc9b0e0227bc1c980310db204cc30b8aaf0dea2e741a887d910b21984128831b1632155c610883906f232f4169808307dd155e18d86610c2e140c25480710d7627444eb82f10bca24a413d8697080a1fa400c8d8708a2155c1b68b2b0aee06321a8cc75150616ec560852d0a7a28dc31183511785188e5918a0900d624c21a8c85f10c621c432b862306a100c61c987010266326c01886d310ed00c636c8b9d13de299c63a8a83072a0e4c560852d146e00c443e88891102223c75d8351162a1dbc11682648e033aac09946af87ca3af2099c6d90d5e04cc64d85850e023a5c3bc470192f6393a357c97b104e04cc49d8e4f110e21a474b893f1cc61c044518a670d5d398e30d8e628d5f3a5c49f86d90dda18dc37e866b126e0934451890d08021abc49e8e679a0234fa357c6af12f9393e4ff893a9b67291c49f4d69911e0ffc44447018e02340c1d683af03ce07646d9897897ff14b45ff4d2194ee0adc5ba497b9a42249c47c8801155e04cc4bd4d21984204cc64d8585155e1b644ff87798dfa0eb41d782dd016e2e84184877903e9241e00a800d103d00c60188a83120d04ce64d8ae70265326e37a83a9043e37c4413413387263484099882d127635a445441339936348409983931c9e228c36c86ed0c8a31d449f4e4f872621dc6b4cc7513dd326e36c8d2102660e4c1c68d69117a228c3768651193535a636c84070726393c1ab89ff10b20dd44d38d689cc701c45024e4f872600c45418e7e8267209c40a8393102e00c40994d218726348449d888d115200c454189549a43393c1c988771cce209c4868e6314ce2a0c49b893d0b620fdc690843c9ccf393c4ff838d1cce21e436c89a71d3d2e965ce8799174a378274fc857106e08246c38def1809399e72788149cc717dc3028a831229393e1c989ff1c9e205c451835710b20dd46108d69907208240858d691b0e3a7a727c9ff071a393c41388bd193721a41ba89bb1c86092c64d4e4f87260e3472780311cc62a0c4624e639cc630847604e4f871a20647338c211c9d3b2645f837710951c961a4834b04c609843924ec78a7a195a762c3811b4d3b0e760883706f2215a760c37706ea20d275fc05d08353af632f85cc981b28dc56084610a1e303275dc6550c861e6a743c25f069d32562db85d8809b04b464a4047809a011c20d4abf8dc62afc5124e8199ca135a64acc95151539f625d84de9ceb143c25d84dc972f128c3318b968a4304b43c38521069d35360888d4c9ce701041e64c758a0601c45338a831d010d461fb8ad31cd2048c37c8c7506a1348637c85d896bf044400f4061822201824f0c6d5104d241e3698e7c82672a0c4174031920e04cc3698df113de1b6461085cf14ce101401889e1151b17fc2fb891293c337c42c28b9d1a3e39d46f589e11ce639a41fb8da10df20e345af85d88267241c4f786d918421b4c6f885cf1a3e)))) (q (q (q (ReplayFast.packedGroup 6 0x165c0048895117e11cc5a4855912e9165e50c870d08e61b7c1c388ad148e38a2239c0090fb6231c45c88b3112a0e3c1c8841688db1a943228e52882f090c6178c6f07972ed415ccbf7137d09a63ec868d0d0e0c3c0548b7900fa198c119419786262bea004c009032e248c0f78bae832f0d5c499847f0902315448f843b087210dc04b80950122120c23e857514321c2c386892f04d22f6415c8a1b108a05d40f180f30a82065a15cc7f106ee35b4599836706ca05fc177863301522474597807d180e3a3c3d1426985fe193435341498a462712064c6630d2d01de075811514fe1f32014c64505bd00261ab800903aa078c0f780291d820d9403b8357001207540f181ef00523b041b381eb03b60d740a782690572292c16a80c909b2052c0a483551071052676083651ada2ccc0a48b2f054e0d544538c291d5e21820a4c36702fe2ccc1b2886d10b22c8c1ad8df301520af43da87b2819307540f181ef1d820d9426080c916f620d441c884b054e105a064cec106ca0d9c6b68b3302fe0f2c59782a702922c8c490807d0b2e2f9c43f81b104b211cc23680c90e89165e7608d6d16660d9c0bf8b2f06ca0a9c0a48b23124201f420b87cd1b2e045474644178aea2864385870d15061a4a0a4c8a7029230a453443cb90da21ac42c85750e160af41a942b99d820d9402287cf0f961ff459782a7124235b4599878300fa04547474269805200240f781eb03b60d5c19f838f185e09a426c8b491bd63572134c35703aa078c0f781eb03b609a415c883f0f96188c16fc6d3109d0ae67608365054e0d9c6b6817f057211540a48d9085733b041b3817f166635b41b282a7165e30bc15c88f50ffa2fe43118c6f082d0ae661781490aa202140d880eb022a2f6c3e68c6f14321c347254269985e0d5c1e582431d4900a600483ab03de07ac0ed81e306ba0d5c15c84d91bd630bc654840f04d2292c16a82df00520ddc41f88390a371e643d6856d074f2f1c5184029881e32a461781eb03c60d5c01489050e6d00a60a784d906ce052c1b2840f195230bc15881ef03d6078c1d38b7b107e20e43cd8df30e720ab40148b1d0a350e9e0a784d906ce052c1b282b103aa1304599817f074e1ffc45380a91be61d921d3c36702fe2ccc0a784d902960d9415881d5074e2c8c6f980a9149e0ab438587050b2e113a1d3c40f195230bc44c879b0e7200a43288e28857300241d581ef03d6076c0f1835d06ae0ae43ad8377074e20fc3e5864d14960b7c6178ca9081e1f8a3adc009075607ac0f1835706ca0a4c3ad8905185e32a420787378f361ce439b80288eb70d9414982b900120eac0f781eb03b6078c0ea83570eb62dec41f884b14321c344298c2f1952103c32687e38f361ce4014475b86ca0d9c158835d029e2ccc0bf875b114a1fe44a1814b1646292c6f982d5149e1f3405487b58e161c142cbc11500f2165c0d8475b86ca0a4c3ad88f5185e32a4207879b0e7200a43288e488ecb0ab45f3887f14ca35aa3adc36702fe35b41b28293056215d450c870b0e1a0bbc3198a4f002e007405484550aa201fc0d880eb175230bc654879b0e721dfc01442b9856200240f781eb03b6078c0ea8357067e0e3c6178ca9081e2fe46018bfd08260ddc6b6836706ca05fc15c441391e21fe44df440f8a7a08b215cc5750e160bbc3198a4f0292005c22a855101522f6c03f8a6a80ef254c43a8855165e0a9c6b68b331ab61eec2a8808516c100a615d82b9005201da1a8ca4f0e090af63198c3c856f023c17286a70d4a103c24d40098f020022134c35707222d24096856d15a61eb41e38798845f15b456987ad0f620f1c3cc853d011908b632a86f2812708b41a640098eb60ecc004835705fe0bf43da835d185e32a415e86ef0de61b0c32a8651056e0acc1a88ad5012607041e2815702a6258c21f8795004208bc3b687bd0f120f84134868108261d9215ecca9185e0d7429e8351012607040e28a3105791cde3288a9c857b054c29e8533185e03ac07780f519520ac41d383650e6e1e543918221149e0af43768651153a19443bf8b1f1c911dfe3698ad0857b1ba415e473791ea2414478829912010af638f873700ee0af21d3c35d06ee3b2442a88530532213215ec365052636ac15e4351874e292c1a8877e8f6b0e445dc8c2f19521ed456a8bdf0de6117c73247b585fa1cbc3da82ff06ae14cc29e8bf90ada2ff47328bfb16920a64478400980121e064d386c5133d1dd61d3808d0f010026004875b85b60eca311cc2f19be17044df45e18c9e1bca004c0091b1600241d98bb902b22ea461780b312f2090c5da422f985e288c1178980811b30bc37786f315aa2f7c36d845f0e5100260048093072207040e280f501de0d5c5188c970119105e369894512b22fc450c894c811b023420b85c18a7a0f6c56a441781d6023461784170b82191426486f2811b023471145c18dca191430085c2882f3b046d383cb90ea21b4439886b05331c3450c408d8da63ab44544009811a0ecc5dc8c2f0e761d8407a89790012090e29e8c8480132ed400486d3047e0f2a046c35707660bd418180b30176055c61782431d820a6456a8bdf0de6117c04642998156090c76085330a7a02343f388f5120220fc42f890514361c340bf870506ca0bbc054424381d63b0466f8da71c45023604680f501de) (ReplayFast.packedGroup 6 0x2ea43ca87990f1a1eb41fd856d18a90e9e31986d30ffd0d3e2cb834f05321ce41d388f512461ff43da8dd9129d1e965b687948e73165c1d38e490e711a5e4aa86d3111d0e9e386851b074e0d3a28dc2990ff2247c47888890da6251428d84171291146e14c88f1123e1fe43da89470b2e1e944a1434f8532146c2cb80031116250c47a89230ffa229c369812d129a1cc40ed81eb0c460d3c16c83ac8a370a642cb800306ae1cc428d81db03d61b4c15b8deb075a30bc3f186971152226420b87b5115a1e9445547e3853223c44a284170f6a25244a387a58e1a32ba17dc6e50f2a049c3c683fb15a50a6617d863305f60a6439c42fb8fc60bec2cb87a485f71f8c36984d90aea1ffc422884715ee36b44308a470c8a1b0c74a85c307aa0bea430c901125e127c48b484792b624ac40288fd082d211600185b10bee1cc40ed8eb9075a30bc422864504862f7474a8bb4908b17dc2d88eb9120224bc3da47ff92ae200447c8927082d1f8e36984d90d320a642cb88f512461ff44a687b5129e127c4888c1b1541127e2cb800307aa18146178ad50a7a0ebc66f81eb0f2a1c7c3c6879d07fa127c20a47b5800616c42fb873103b607ac1d68cc70c451e9647a89230ffa105c4a847a381e626823c1c4350fe610b23bac4ad147d1d463a884ee8ecb13bc20f84028eb7078c39847519d3213aa3a2c57f0e0d18ce44187d310fa224420bc0030c650bee00183af03b60eb448487eb122e0bec20b4737985e1b0c2d885b70dde3b1c376451b8e721cdc00183af03b6146a39cc5971115146e00183ad10ee000c681888310fa146c44847378b0a000c1ab829911120ebc1d68c2f03b607ac34b88768e63000c1d746a1838615b234fcbc90a1216a234bc4d91bd604b40268b49069e11fc2b682d9132118ce1d783ad03b6146a2cbc003130d146e1218c2f176912961d68473881e30bc732446d88fe120462a44558cd62cf21d3c7070ab20e9a209c0b313390f2e31982ef0d250c0e0f587a4800f12dc266400386ae000c4498003000e222c5968003000e222c4418303067e146a15bc4810e6d01fe0dc8d8a800f000c43e87d3110616141ab8007112201fc6178c6f04861e643cf87ad0796105c5da856d071226c41d98a3110f220dc0a88a7f13be0adc3748412879707040e28a3080ff000c003889110fa1f4c4418303111215d4385866b00fe0ecc6178c6f04861e6472f80030766078c41b82e1071221e420984550bf60f2a22ac6c30d4a176c31b86e90c8a19344478ad5111a215c1e88abc88271f5452386ed111a18dc326885704a234a21e5c6010c0e223c44688811ad2353a03fc00311221f5417a82db05fe215c3c0883700fe0e2c43c8ec312422c246c38d6d1666083403e8b650fee129447b407f800621f43e98883082d001e00187d50e1a165c6748a190e0e1c1404e84af11121564344868718aa28c44478b6503820fdc22a8881000e0ecc4d881d500fe20da003cc2f015621f43e9888305ea0b6c732800710ae198430a8a1c8607000c1818877071e0e4444187d310fa11cc4454303800621dc001838f0722220c3e9887d082e22443868a1916aa222215cc6dd0db60f2a134cc8f01271ccc04986ce8013247c209400791061f4c43e86231119000e0048357000623241c4838b06ae232436f89051266203420b8c0f185e1bbc42a853d057221d41c0800703d6188c54e400786ae21d4499880d076609344bc833d01662a62001c26908da0e241c580030dbe30bc37785330a7a248c47a8c0f0ffa0ae44368bf30f4e093473040038dbe1a5c00181e303d6001c5238c2f18de090c5954007925e202448088530e5e30bc3768ebb000d000e1d986970dbe000c6f58c0f185e1bbc376853d0d3e0c0c523863b16551a7e617892f1202214c732800790e62fd43d3824d1c960cf2001c6970dbe303c37786ed0a7a2ee4001892f148e1b4c493400389b20cfc39c8303082e1a7c350873b078e000c00383c50e621d4420a8ea68e7330bc48088531cca2fd43d383551c96051451546978dbe2c8c260814f0e1a165c50c87070e0a33a42ac86890d0e37ac60786ef0dda149c31b87370d2e0ecc0ea8ae90a121ce41d3884a8e7307542578b23074e02746cb807f80fe065a39bc47f18aa247a34bc4af0e1a0bd436080ab09821a5c10680c1107e212c42888470c4639a423c884f07ca210a34bcae90c361422236c269067e002445c846d1182146e0f78ca705b6146c0e28c968a3714cc1ab877488db09a400487370d2e0b9416d8585116622e41ab8b230e72231c23688bf185e31bc121851a88db11b42fd8c148e731c342cb8a190e0e1c14674809d095e22fc2ac86890d0e26c462a88c511760ecc41d83f700fe07540cb88b68e6f09a400481b9038207143c08a31107622fc50c85750e1a1c2c4638a830f4e0d5454f81451d521a4c62288b507662a1c317863300f20bd4166885a8d2f002445c87db04d20d5c591833f149602ac2cb88c7116622e43ed84168b2f1c3438387050af233f2134c2690b2e0e1c59688a68b2f09a400487db117222cc44a88c1071e0e44239c1ef0a66164c6538c2f0dde2b5405d86db191909a600485971bd611cc36f838907160e1c6078c2f0dde2ef444f88390a7a105c45682b910b20e0438687070e0a33a42bc8268857332a473282b888e7)) (q (ReplayFast.packedGroup 6 0x1b4c4aa499f84da26467598dc0930704ec7018dc092eb24ac40282298dbe0e1c1968825075e0d241af81b505b202dc664822892d70464085893d000620ba2bfc64d18de1bb437986ab0dba162c2bf49438c8a180c2e148a58bfe0fdc452492d80e2184c14644719952103c617879487d318641f442fb8b6616c417d43f3807611c41f9492984ae352a0e0c53b1589009e01380d70e4504d61a68349038204d23d4cdc9090e24841c887a8924331bc6448487137e2ed4751415b82b6038c61c491f87ce0f8c6c6491d90de27cc438490b873a2afa3dbc6e30f6d22ee29e84ca917301740f6815687af03d41eb42c186ce0b041b648a5825a314c6df84e2913f0ddc41e48998db618fc37548958a822d2a432c36507961c12430cbbf1091211e1c6869d8db22ac437e83ad146e1a7460648458ac2138a3ffc6d510291f8e3368c948f5332241d683af03b22ed23bdc60116cd1d060798c4684bb111422886688273003c00c813904ba03fc0b442c586da0b141b3456d84da385a06cc6171cb100860a98157004203ec06d80d90d9d0f1e0f7853b1582329c16d8bb9154e322437986ef18d6164c5d7845b0d8a1b6c0e280bb137e1d0452583c70f622b8a231c8db10ba0a0c458441380a238da1e4ccdf195221ba1b0c6ef0de61b7c65142d78dbe0d82159c6df0dda0d7c0da83ad05ae0acc4bc430384aa185c148421f8426373c10f42bf87ee17fc2ee42b9837232ea15bc0631ae20ae423183c910d604b443287cf0dea0afc39c85850e1a21cc1818dc918de1d043d882b70dda1bbc325841317b10f2623182b900c61bd41e485850e1a1b542b6446380c6118c319477788ba170a319c6d510ad118e03182b908c61b543bd888b17722ebc43e87a88903120c6b9868088c71c3427885750daa118c0ea88910c9a1bcc29385a7091a25841d58a4888c72a1c44842b980c60ae46b842bf8792118c3e7885f10ca21b415f898688c70f243e7886510d621b409681ef0c650f2639c822509020f24231473987222f4a1e4c1ef175e2ee43d483c7079225ac478446391ea1ff44a1812d08c512060f58e3a8573120439c87770fc60ae444547778eee1f8e3f1886c8eef1ddc4c3888a8eef1a6438287070cd61a242ac87770ef707bc4454777872208945dc83b30ef60bf44458baf10ce16443bb873b1cd61e742ff849c8fc7219442f87cf130e329c3bb8b53160d1dee4a788fd12561ea2240ca190e72120442b456d8ef615b2240c8770b0a1bd4240877b83b607ac444812d0ee208943e984628903161437a8889025a0ecc17e82f7075e2ee41c8877108c7118c23f848109c51dc61e383c909c11ce636a80628adb08941d983af05fe0bf41c88809120224bc2b689488c67055c1d983af01660e3c1c889788adb04b4231c7410e5e1ec415b86ef0dda3aec209c4bb0a1e137a15bc6c50dba15b426f4225871e0bdc1d640638dea000c1d4814f12361fd44768869056e0894451841312721c6c0f7888700c62a7c65489370a0e0ecc17e82f7130e2a0c1aa893d080a048c23186df174e1bb4377873d0caa242a231ca4b18c606cc71a8e271259018e0f7800316462a7c4cd8327013a0d545418b370f4e0d4c091893d1c161f9412f8e8900c6243414885ff0c2e24ec31981570b622dac20685c28827000c112886911da1fd448d86f507521614386893f19fe19344d88a87060625840ed8ca90dda1bcc36e86df0f2e292c2318c16844b000c43488ed0fea246c1d487a912721c34112893e856f000c4438003056e104c434814f0f4e1dec49c8771127e193437686df06aa1c1439c88bc8ef7000c43488ed0fea246c0a78987194e0b6c17e835502960d4445e86df174e1dea1a8c35106d90ade00182b7110d1ed632f86c0856f104c001886916462a7c4cd809d056e22f436f86ed0c9a1ed449f44138006104c44347b58c6e260c31942b78e0e1c1459b83530af60af415b4771953e000c434814f14321e9c3b888bd0dbe1bb436986328ee30d540a58b1d055a0db2209c00310d223b43fa891b0752228c3d48413044b33fc52b8a8703b625841c78e5f0ee20892209c003127e24e44518869029e286449b812d1952104c0ea86d30c661bcc37685270d8a2e0c34f4413800624dc096893f11da1fd448d86f507660ebc0a9815705fa0bdc1c880210e7a1cbc20987330f7e101c1a686810802097c62e893d07ee17fc62947a983de0ecc17e8777130d1d6e322893a8ea309d462e47398296342a398c7a70f6518ce328893a8b2f1e5436e8c828aff11643cb42bf994e1ea43bb42b98fde2242112cca90c9a1bcc37682b908c60aec15f82250535146e36a893e894b045408187ba846708cc03e80a8830315fc0c0449f80aa114e27787fa882f15d43a843a78aa21524229435799da199a1a7cd0f06c90bbe1b282ef0e1508be031824f0085000e1ab822f120a24cc4068003082e257a001c22f06ae224c11783570eb62154001834f10ea03ac762434f86ae08bc3698959120a24cc40687b512ba1a643ad88550b2e254c001873110ea076c1268381197a30bc66f86331296127c48c8af7185636ea001c357045e2414499880d00061cc40ed84a4856f0db41b2837703190a662858cf2845f0a6428d834f074e165c1ab88450e62076c15b8c2f19be18cc0a8822f146118ce25a851d14e2) (ReplayFast.packedGroup 6 0x200c32489dd0b8a1aac22b83dd0dc91d0e3f380450c2618640b288030c922702305c0530c0217ec401860b100d1d063ec816b06960d343a088ab0a151d0600b800d002a21fc48385070ff605ac27987e5165a07743f881ed008a0b840f78c710749141e0b584d91156141a304ca3d005e170a0b5c16b1a921fea0b5c16b0fa90d3e304880282d7026c05280a302d62142134c017001a00541b7837d116a2a9c3e1416b802e05ac48388c5001a005443f8017001a00543ec8b490ac21eec5aa80030fc21f6453f8017001a00545a485610f76156c2b185590e821f0c07780f5096a04b43f387f1008a1c3c4058c2704d22a2c363832f0dd62f943a1426980061f8400b800d002a1eec387880b0faa0df407780f50fb20294051809b0fce1fc402282690fba0e9417086d3069e0d3440182b10d960cbc322860111bb002c2e2426981ea1f643f387f1008a0e6436f82690e79231600b800d002a21fc05280a3013614cc4e788ab8daa1f52438cb49025a29ca209c12903ba054a0b5c017002a003443887e510fe013c028816b02e2104c0ea820701d61f0c29a805500a229fc586858e82d7005c00a800d10e21f9443f8055009e014442088ab02d603ac6f787c3137214d42ac8a7f09d21fea455c0170146026c10e8def082521c643887d4911f200c300880a90e3044c20947d996461f62428c6d5139d00c60018030905f1c4c5e442af803a0aba402c39117d11f1638287070f8a293c1b247c580321efe0a483668f0b02c420d47438c76260234bc5330cf5124e20f8c6f146e1bcc29b879917a105866e7816113d50c561b983bd062a25ca239c37308f50d460328d1a867712d44b64165911e124c239885106ee059446e896b067a1b5449e835108e6214419d894f04721b4c6cc8e6d12aa2454438867f8ca218f21a8c16506a22372239c6d5127a15045a586f301d611cc12a897a88e7124c19e8375128e1a5a19dc16511ba0d442398871049a124c1ba833b12b633d436a86d3067a214449e895501d614ec33dc64519c511ce19d895b02ca2374249864d13a221444b583770daa0cf436989c5127a08e44b2853314b90cee0b288dd067622ac49588fd100a19ec33f887114d63104239467f82ca237436986d512aa24f4001882f1b62398c48a467b82ca237419d88ab125623f440286d30daa255449e8533183e1b6c36e8ad507b631fa249c16511ba0cec45589751189107e36e852b0dd5105e37189c2876f19fc3df855d0aca124c3c985370b2607b4397417782ee038210dc12902a601fc0dd896683af04a40eb815282cb1a5c0b2837b10e219441b788c50dbe0df44288d3714d505960b28696816b14d4079815902a627545c38a8f0b1e105c20880b50252009422b83e10f0a1d0c39d871f0ade0e7c33d4165900e287410d83b7131a214436a893d13ca080c4a7853502ca20bc079831710e20c944ad864919c5086e0b2882f0daa24f450e81d5100e086c4b9892510a2253c0798535083e21c426883dd158a1cd220fca1d06763ad40ad8807043625cc42886d5127a24944a7853502ca20bc07981d516ee0564625858f00ae24542ac841f13ed086e1dd81650daa24f450e809f014e1f1419e89ed10e229a4428821b0e261c444ad895d0a823622534c191034635bc60c49ed8f8a0cf407581650daa24f450e89ed041e253c3288b348f8b059436a893d143a0934129824710e21f144f6820f1666253c59688c493db029c04f821b0e2227fc4ae41658daa24f450e833b100e081c10a8dcf10a2253c188853514d20844103824d1d6a043c0b289ed0fd2276a18ac3150775287636a8697127a0ee450e8541064a0c5c4ad8ac510e128761de83b9127a28744a787130e22256c652895c945702ac24d4a1d90a2201c50e86df118a0d9c0bf89e4943b0c9428a895a882f14d4544435787ba1c8a19dc33b082e23141b7835706ce0d4c1368355029604ec50e8e4293fb04ec07f807113d6373c0b444178dbe105c126825510e227f44aa44178f4e105c6078a6a92f709344aa89478ca221c21abcb37128e0d5a20bc33b10a2306454b43578f4e25ec075841718310a661aa8ea9164e27941dc82170f4e2cdc1b38365160206340a482ad088a0a641ab82d292f70cec36a893d14ce20bc54b885101e6105a4a3cbd51439105e36a889512790cee46e833b129e25ec36a893d000620bc4a38143082d251e46e86970daa24f4001882f0676253c4a384b51456140c48a860507aa132c2a088511cda21c4524c65118f528ae36a893d11ba1a5c001882f0676253c6e0806b14563a1448a8cd510a128ae001882f00d610146cc84ab10a210b42a08aea92f7257446e86d5127a000c369897a867723742c2833b1be229aa19dc95d11ba0cec1a8c82f000629aa19dc33b10a21b5449e8533021639b4515833d06ee1b4c1b0433b8a760cec12a824d14d2255219dc9bb03221e9c19d87c5021e0cf436a893d14920e0c1a881490e0d0cee19d8a6b8daa24f21e3c3c713090cee46e8003105e3704035833b0b0a14cc38d8327060625545248a6990e2299632886f2949314cc1ba89fb11890cee46e8003105e161438d833b10a2042c19e8a2b8216260c1238a1d84a61f1219dc697000620bc6e083270676369c4388a198ca234ca19dc33b021e03fc4cf87c493a314ec3798645138b))) (q (q (ReplayFast.packedGroup 6 0x1f9e00689e48eb71d6c49f4199912e20e40cc88ac8fc315945d0858e8fbb000c3f286d50fed1f6630d84ad15e51f563398adf1aad1f4634687088b9f173c72342998b9e0a621e5c5cf07951f262e7886482cb24b40b247bf9b6e05923d2cccd02c91e1e2e7891c8ecb173c3b247518ea205923aecb9302c9148629081648e97353c0b247439c5e05923a0c8a102c91a7e6f181648847173c211469596b20592349c88502c91a464db81648d1f2a0c0b2468b8b9e335a344cafd02c91a164be81648c3b370c0b2427984f20592309ca9502c9184656181648be317c40b2460f9a4e0592306ca1f02c9182e55c81648bdf17bc0b245ed99a205922f5ccb702c917a654881648bcf30ac0b245e5997e05922eaca0302c9166665781648a0f2c3c0b244e9956a0592250cb4502c9127e565816488a72af40b24425935a0592205ca0102c909ce1398164880b17940b2426f84de05921ffc3ff02c9100e345816487571a440b243a78d1e059213ac27502c90d3e3088164868318340b2427b8c260592134c60f02c9096e2e787e883ef173c349416b8b9e09ea0a8c5eb02c903e62f4816481af17b40b240a58bce0592051c5cf12c9026e3448164811b173c20240778b9e187202ac5cf0805014e4b7816480a30dbc1b3404f864a1af2022c3251625003600687d4802f0c5c1df40158a5a001a006c09b014a028c428808d0fb2015402880450ff6003400187c909f213a42ac8575101e0e4c558400d808a1fec0468017001a014400a87e1009e1f0c107837d093e35242cc83bc809f011405280a30136014400a8191181e1f741b787bf093d011600b800d002a014c02287e106de0df445a8c0f0f850116046804f002e0034028801500061f2406b808d008a1fb42a080f914f1014e00b8015001a014c42080030f920234027805100ee035e3e18b5d041205a203bc08d008a1fb42a080f915a9011600187c90fb2015402787e70fe2011400b800d002a140c03b87c30f5215044058ad5095230ea03bc7c9009e005c0288b5d142d014e25a84d9098202343ec8017001a00540a887c3041e141c483812d169213842ac816b03ee014c3dd87110b5216ac2848427080e096c03b4053811a003400a801702a21f0c3ec8507120e07dc0b58b49041e12d43f387f1008a159c13487131016014c74980d680a702340068015002e05443e187d90a0e241c09681f70db2083c0b582690e26202c5f28b490ace12d42708077069e014a134c7d9002e241c5a485670db2156425a812d09c21364260808d0b521a7c2d585091016109c2038be500a5096e3ec8b490a1e15643f6882f101612d400b800d002a14f402987bb0e2216a42d5848d084a096c351866b0e11096e00b800d002a18dc32686450f66096c401405390161f6409680a500aa014c3f387f10dea1b6413487870682201c1fd85eb0f161a5430f8798869f1f645a4850f0ab2003400a80170f86083c3f6882f101612d409684e118461c44407853d0db209a43c383410c26201a1a0c9990682175436742698fce1fc433786730f4901de04681f70fb2005c006801502a21f0c28389071692156410787ed09b201dc0d8826918461c44560880e84d3003453c83d10fda023404d8055009e10bc25089f7011107de0a88017001a00543e1852709b201dc0fb8c43100507de0468151002e003400a87c30a0e241c0b58527074e29e40fb880b09b201dc3228dab14b907de1e881f704d2186c3f642698fb2324c1ea834f100d07de3ec805500a607dc3f68c9304d2201a0fbc055009e12a4217416b802e003400a81510f86141c483816b01d607da134c6850bd507de2f98053009e0a3c1928c43111d05ae3ec8b490ab212d409684e1011a003400a80170f86083c1d4858504361334267851d02a60554293840b016200943f681f7105e1d7440587890c020f820a8c7a30f92035c046804f00a208540b489cd01d629c43f640f987aa035a046c7d5002e003400a887f11561f94046853502a205ac07c80eb14fe1fec27d87ed14de035a07cc017001a005443f80f904d205443a083d111561f94046853500aa013c3f8804500a205a419e81d504721b4c2c9858f1006123422b855907aa0f7424f87ed14fe156c21780f10dca17cc2e286511cb903e600b8015001a22ac3f2887f011a14d40c881510146026c0278051108208744dc855901f21334075816881f3015402884b508a5023600b8015001a05443e18507002e003400a887f11561f9429987d90fce1fc40228841011a0e3c1c88741183e30bc37986db08be31fc4df83ab1bf902363ec8017001a005443f88ab0fca14cc0a8814f0faa182c1a58741011a00b407c4741802e003400a887f11561f94393c53315a903e626883dd01af1b4c401408d8a662d2c0a787f101ae03e4046874a8c171f643f380450d9a0cbc19884cd099600b43934507840e013c00b80511bde05a20a8c151002e003400a85070ff605ac43f860b09e61f942998a228c17182c3ea4151802e003400a887f11561f940a8850700a2325c2ac849e82a31f540a8860b953605aa0a8c7d5002e241c3a081510fb20494006801510fe07bc3f081dd0a0e1fec0b584f30fca014c02780150c160a1c14782550c26186c4018e7b02c9182e027805313b61f445c387f1008a0bd4192880b0c161d0c146823904aa) (ReplayFast.packedGroup 6 0x1dc20383f90f1610e400a8ce309a2117c3cc443981d603cc54b8852886f14cc21b8af5128910de2998a67166e2ab441687c104a62d2c07580f3152e213a181ca9f0e1e0c946708b4f109a0dbc63c80a9018e0c0c04bc53306c1025654f85f30bfe17ec2fb8095121e25144a48255064a2d3c63c8850812b0d4c1368a9f10062cdc1918095169e031c181829104a61f0204ac9571252007a048c2030151002621d8439086e025c04a809112fa222c004447d8da604ca236c4ab042e0382004c973124e24cc498859911b2002438889308013220c4688911121223644bd892f0876024404b8095086e10e44b5891b08da0024001882308fa2f5c241847f0d2617ec2ef825f139123664b588d9123524464b5891b087610e421b8097012a0244488897d92e62f5a4bdc70d126125ce3698882926711f4497488b8bee222a23ec48308fa191430086a2926324c449945e7895213f42b883ff0bce2214215488b8b62222a4b7c4a30a9a16924b5c6d5110525961ff8cb492a716a406785a492a312a4360491188fe11f4488494d8b4a16bc0e68217127b02a419484030d7d24e628182150b5d02d60f280b48e4319144b741bf837206fa025c04b0e41065e04e81969183186c46047d18e1e1f4210fc09f043d1c6e30b8b0a8e2b14046a645858b0a1c5238cc5850e3114162c285048a171614285421d8b0a08722aac5850aa916b62c2871a8963161425844b38b0a12ca2c1c5850b0503862d680e08b4f169c07045ab8b5603822d4c5a901c116962d280e08b5f16bc07042138426038210bc21701c107f60fe80e0840308040704203840603822b8c57101c115262a480e08a8f151c0704215842a03822cdc59b01c113c627880e08b47168c07044f989f2038227bc4f701c1140e28180e0895f12bc070459d8b3a03822d0c5a101c112ae25580e0895312a407045958b2a03822bbc57701c1167e2cf80e08af315e407045738ae603822bac57501c1128e25180e08a9b153407045518aa20382386c70d01c1153e2a780e084130824070420d841a0382389c71301c113fe27f80e08e231c44070420f841e038227ec4fd01c124ae1ff80d69223181459c48d98a662f82460c3251551222e23f84830bb121b667f893e9057164c2c780bb17811d761ce875c8d170c7c670468986320c2c05440e19056230436f80e112a225946dc426b8eea39dc34440e18d1609ac46c870f01c2222c426c31706f60eea345c88b12a61a2c42686d5184224e2415c26b11b203841b88317077209ac46c80e1062e0dc4445824d1442058404e868b0da63ad406380c113ee0b4c16482a700a203941dd818d0d66111433347fd86e228821afc32d06920d7c12f829305e51a2e070826b11b20dfc0c883171116093475a8be707720dfc3f881a31add09ae445868b12a209ac41580e10daa39b449c884d0da6150457a894c8d1709ac41580e111161b547368e63127221343698e111221197630d8cee8673297c16642d1854e1974168426b84d6222a070c88b127a20ac07088d904d7000c49540e1911625cc4b2886d129a19441358d9f129a21b432880e11c7224e4660861b0d162442135c88b10da194419c896b01d638e449c80e10ffa21345f38a3704d6254c3f88eb68ffb19443fe497584be330219cc88b067225ae4b5888b12e721b4369894d0ca203842f58a3712a525ae445886d0da625343288e39127228f411c8a9712d525c6123826f069e33023d2c26f0f49248e273870900aa026a070c0e10472222c4a8886d0c9a09544a688f58c02296c52340e181c22544436864d127a20ac71c8939114f03cc3fec54119c50386070888b109a2f9c445892b111624f44158003152e2362070c88b12a239244458601044221b4326893d1056248c47a87fd146e1bb44a986c30dbe1b6c36e88c10b86171437986d5005e117449c80631302236402887a702ea0384453496f8c021bb436185c30b8a1bcc24388eb005e1504720496d8022006419e86d5023924f6445893d1c9125561378164927b21b4328888b127a25524b5c92d109925564368965129a19444aa49658da6222a108c2111bbd255644586f30dda1b7c460896506ee25544264965867a384c36a89390a822ccc426495d86de0eea4adc325077525562a0892a929f150c11649478db20cb41ce8c21144a28dc617840f01b924f60858113109a24e4496c5410de51d4636f8a468c3b1d4430e8071080117f62fe83f71a611a06172868092571b5449c492583fe0ca2381c09b0e0513ce1a78150881713cc20547458e8a02a248fc5f30bee141a48ec3590fcd1f5633985fb07ee31a43ea49158772241e1b3817f0fcd23f605580a891d32e2c462c13f015122d60968a24913701744b842a98552226a455c289050e01bc03b48a18daa22420b0c0a914260ee2006c00d02c10c560068314911f00344fe4299801a0a6210fc00d043d2216006891e90ff00346e34865801a39ca119c00d0465065e006819690a30034676482f801a3a22407c00d1c551a4e0068692901700346e74807801a372a30ec00d0c39028600680a0839300340e44803801a266a3fdc00d13191fc600689728627003418947ed801a23a218ec00d06390f3600683cc889b003422647e9801a27c2227c00d089d110e0068442861f00341874329801a0ca2054c00d0151)) (q (ReplayFast.packedGroup 6 0x4bc49b893b00ea21a432889ff0dda1bcc4a086df117a1c141a98779057a14ec1b28377109111160ba8940825f04bc733893a82eb24ec03a89ff10d104be49d88a300ea21a43fa817504c204ba11ac23d07b2171a097c3f70bee16c432885c30dda337c36286dd0f2e04bc27041759a7e24ea028c93b00ea21a449f864902ea22f411a8051146e25020e8c3bb077a284c3f34051927e228c235860100ea21a4324844511aa014438383bb03a21f9a222c93f00ea21a417f844488d71fd4476837706de21243d488d4888b2e14352430f86de080a11ac075046a05d445e893b10d20c3c4ff8940861f1f24347423582ea22f449d8377127e1a3c65289410e0a0d5438383cb06da039c0a4420387760ef410187e682eb24fc03a8a5710d101d642688d502ea0c3c03a8523018b093413a834f06360a2203ac1750c6e093422285230da61d6c18d82d31b4e36a411a890d00ea22f436f86ef0a4e25cc0a78667018a11ac258896a92e725cc695811c92e709345df807d04da151211ac4450a4605d431b8075049a1b4c3ad831b0c3620bc16586b90512029c11a8b30888b0e044248445127e25cc4bc84a9078e398c413497992e6111449f81750c6e25de18d8a3e92e7111449f852302ea18dc48685ff12e60c6c06c86bd127619ac2d88d010bb525ce03a88bd0dbe1bbc293838110922a9c222893f0a4625ae257896b029e2a7c40183550152142463c81d30b5125ae41384af1b81199e2ff831b104e036435e893b0cd616c46e0806b17960a1a222c44502e9148e4518175061e1a6403a88bd0fea213449e88d4888b1a64187c6d30eb5064e3a888bc831b1114228866682eb25ac03ac075109a235203ac18d128201d4369875b146d01d60c689410da604cc1ba824d06360c3c42481e31a2e0b4c03a82c502ea369c0758192861f2b9c063418d8e0e063450d4217861e1af20cfc203042e02a20c6c1d10a4606341ba8da6831b067c07280c7031925ae4bf88bc92a3194451e4947895210ca466c6630cb6233249ec32d070e20941d780b7056524ce30d89508ef315d4383448980de0a2a160c6890e160744160437986e20eea063cd8706f22efc6b689330ef21f9412c8489010605fc49e894705a60b24237829f0586031c05449479442072249ecb21119924ce6c381ab0362060c6f4493188c2188432b45e78e26085c101893c87ff0ffc65a82690bcd24be1ef84a78f12120a02fc4a700bd15fe1d981b90c9a1a942bf82e512411cbe36988868b2f0fdc24a8c6709c2138c02d84bd0ac61c8c21b40b181621cba004c0090b2d1c860048720925300244a343b780120eda3d4c0090f51124e0048492816b002405a4229801208a22bfc0090afd11c60048470924f00245bf42b380120aca490c00912410b5e00482d68e6f002439b491b80123aea488c00913010c2600483088c47002431149098012275a392c0090e4923ae0048c7291bb00246d048d980123992468c00912f1222e0048976910700244fa4841801232aa372c0090dc9208e0048d62874700241d141f3801207ca3acc0090eb10c1600483048f37002469d4799801234f23cbc00918f91e560048bb48ee3002463f40dd80120372312c0090c490e9600483a48e7b0024624473b80122dc2397c009173d1cae0048bc48e5300244df46578012195a38fc0090f2d191e0048646887f002421f470180121c7a373c0090e511aa600487988d2700243cd457d80121cba2adc0090e79026600480988a1b002439d448380121e5221bc0090e5509060048240868b002465042fb801223aa157c00914950a96004899c8467128c2d7419d8d960d142ee4181895610b2005c18102160c0c00582330c6e040c08a884104960e0436988db0c8a276446f8b3f0dce0b4c165819d00fa069414e85250afa02a2119c00b0302042c1818103022a21046c388b101d6235c36988db0f4e225c19684b5099e16f436f86ce8017042c0c0881b0606040c08a884101d638341198d8711621b7c11088cb0fbe180400582330c02361c458822104de002436f88cb0fbe005466e8d831d420f74467827b1256235c17d833511b908ce6c388b10dbe0e0412582211196276446f8b3f197a2d8c28686d311b60abc47082a50d1e225c59d8232854b088446587df05490abe36988db1b0e22c436f822111961f7c3d282a5854a002e2d88a3d19ba0cd4017800a854b17dc706423380120cb41ce8b1b0a7a0e6c5678a8b0f6e105c1718bab0f5e1eb43b58de70f3106060858303030218dc0858003022a040c40f8d8712fe20620c0c10b00060454081881f1b0e20640c086df063620c43698a47105906060858003022a040c40f8d8704961304380883307020b2c1698a61053a0a940d282af030208ca181c81300062172051c57509f2139a04ac0950606120a04ac303012a10dc00484b509b214cc1aa8a9f06a609b4369812304be028c6f58a310ee22a4c26585590ab603ac016833d04a609f438583b90cd607dc0ea85db0c3e113c2c985b901aa115c4c0430386de0dec18144838e1e256a23fc25513a510ee2998ac4887319d417c86a8812b025421bc7d710721b4c454853513f21bcc07586511d6a2162181c6d3012d02563698009060602541a9825f04da2a7c2998bdf086e255c4a485b11132299c4018b370bba20c400f8e4d1a96) (ReplayFast.packedGroup 6 0x31c444386d1111a1b64582839f07420e4c2b08c350fae149c29d852b0a6e20dc33b87c910ce054432286010e75054643e839f112205443c948678ac22c141a184dd0bee1bdc1a385d709c505461ce8879072621ec1b9866b0686187c33c826902a20d34096881519d635b444246778ac214342be86770e521e743c78679093a0fec2c88845025a07ca3ebc899163619bc322864f1b1d028605083b9064a1612337c7d70b1d054612f8347189e054229cc66f0cee1264433858d0a7207ca1a1c6cd0686137a37bc6f7069913762b086c90ba6137237bcda50ded174e36185d31869223e36a893a901b01c428081728faf02e42c6450b8e26142a3e4c561160d041e083811b08851e06192871307751a6e36c83a9167614cc689865113b232020aac65105bd02c60a980b102a91a5637387b08bab21dc3eb88388b931c4c4e5459b89460fba29fc6610d09129625482090a0616ba202c4050d75128620184a08843224c003c00710661084001859a884314fc47085c908422a5c3d384a48843238429f85c9134623243698959049a10822e4c8e10b9214fc347836f0da61b5400383670f4e0d4c13883550296039c68887bb053200dc19e45c991c221544648aa70dbe17244af8713109a175233fca9f10051756369887512b233e42cd45c98dbe1b4c52389588a7f166c29f8a9c85d30ba40b5453f800e20cc29f83d51232000c47085c910aa0df42ea897f1192241c33f8b331a2119fe0038833000623841be8a9701d6338c299820f07711756470837d0c6e1944322887513b2257c12682cb1d6a186c66084a504b609ba2e4c0070f0220ca29fc007106614fc2e485d510a91726003883300062384406837d17fe19fc07580f501de0cf475a823910ea19442e486c911761b9233fc4d113be149c299820f0bbe257c3898c1c8bbf18043228cdc8a7f001c41985d50a7e21522eac0f30eb514fe0038833000623841be853f01d60cf475a82390cfe21d229fc6051b06134432886450a6621d44af820f09031c4c619441587ee16c41ea8e6915a634fc2ec8a77145e10540e182e3146a1a6c2404435891a1a6c630421f8a6a1bca003c7c9123201c436a89410a7e001c03a88550a82087a03ac10b00e9087e3e48695123105be30d84a90869001e3e489190a7e175436a89410da625640b783dd07b601c42ef88550a6a22640038ccb02e61bcc10f8651043a3ad443a4007920a20340758e3d000e133411084b9122114fe3e489190a0614fc36a89410bbe215429a86958da6256437986510c8a21d4731895e8bbf1b544a086d312b2042c2ef8b3b0dbe296c46482391ca914fe3e489190a0605bc36a89410da625642df8aaa82df1f2448c86d5128205bc29f85d580e217cc36989590bee18044af85d50d2a09bc71e8ccb02e6087c05446958da62564300895f0bee17cc0388165051e344418980ff199517561398a0a8a7f140c27d853314f2252a0b7c7c9123205bc29f8855021601c436989590b86172c2d8823904f6110419e82910baa23841bb82f5115e2094464453f8f9224640b786d312b21b544a08905101a170c29f8cdc82df177c0b788548bbf1b4c4ac8e6d0ca221d20b7c0710da6256436a8941120a203444784cb09a212d425b84b901d62bc407b894b047213ec19e816f02861a5443a8e630bbe257a34ac6530c821a52447c6d50a822502396c60507aa170c6c1853f8b96302c36485b5005603c4265872d0a5e14fc34947c98daa250436989590c0a0f5456a854110aa39b452488748eb7150426845e5869e09d42f2470385c61202358c4cb09a212dc25c80f715e21a5611d89108ccf1aa470d45df915e24144068e6d06f621543d488e08b371b544a0457f86ee2ada291c67318a62fb42ef446d8c2204ec34a446b86261af2222c5ff07ee1762135c051110d05d62bf83ac825f0834054409189ee024203ac20902e5018e2b9870280a31b4c028806300ea21a4727859912810246254857508da1f4404880e080c7018c46a826b00a204bc486861b127617dc2d881750d821afc31b866b147a176c11c897482eb018c46a826b025e2434028893b00ea21a425483bb0ca20df4699884880c711140ba882700ea018a135c44502ea209c0288075064a018c46a4175825e2434028826b095a3704028812f121a09ac49d8175128211ac358870488d701c430d865d14220a3c11c816b147a1a3469c426b829e04bc486805104d6250409988d50c3601c419288c119de284435f8e0b144e223c0b5426b84d6029c097890d127617dc2d8805100ea186c038846b0a460a3412f8ac702d600442ed85dd0cd60fd468486b68a470c9446a82f500e2382c531813888d701c430d80a70cba28441478e0b137605aa135c12f121a24ec028861b00e20c4c2358291015208e4135446b8c3628a2097c0510a462354192812f08d6142e10a83c088d7014429188d5064a257445e86df07762a941be8848825f148c46a8407025e24dc2358055127601d443488270ca2356411c859b0a16139c62d8559152e31ac424459b80ea21a449d812f126e27fc3bc894082b70f0c19e8c5b02b6166c277452388d624ec03a86670a46209a333c93b0bee11ac451840700aa04bc49b807510d216c43fa88ed029e04cc4a08651044a1bb42e186dd07a6220c051452390d227fc15b894088d7))))) (q (q (q (ReplayFast.packedGroup 6 0x91c146427d80ca34b2118c5ff1355084613880a8801b327c1188a590462003466d827c801b0844260800d0492091c36b427f895e01da13ec23104221a3c006827d0fee09543e082391cf62dd446087aa84fb08c4108868f001a08e41298257007a093c444888d0886215c091813f15b21f9c440828f0c3639e444842318422130400682390d1e09c4136827d06aa04ec09f814310ca02a4046827f04620dfc1298257049e22444468e7910ad0dfe11c801f0fee095467b87c084ff003413883550d1e050c046826d02762194091827f04be10c41bf803d0f9a1adc3d542318a161f6428242118bae08c4225821113761f92108c5d70896279c405800d0d1e010401e803908860dfc09f81430fce02a404688f7149a168428287d90421112e118800d0d1e299c233844b04a600f42218123027e1f9c147825f11121adc4404231801a08c448e8a1088970034225827d1239112e233828f04be112c3478a670f9a1eac5e386b688cf1a3c533808d0896279c40585011482333c3f487e7142108460468253008200f444385010e2a1424108842d08ce12ca2ebc00d04fe0d4a045c08b0b5d148e604870318a5142610a84ff02e511ce1298880889704ec080844393d6202c0b444279c1222221dac9f91275058e36185da82bb01c4281817080f30c941e0400d9bb61a3c006816304e2202c213808d06fe09b403c815d076a252a213c1431ba219fa1dac0eb06aa1c4453a813b0f9a27e4088893682bb01e4006816304e20dfc075826d076a0d5409d815d0f562464088871113f224320aec00d02c609c41bf880b00f20d540ae813f0fce02a409d868f09b20234136880f0cba109c388844300c2043428487c10bfa1f0a221c0eb08861f0400f86970fc9110e08486270ced109e26c808d08e61eea1dac68f001a058c138880b04be1adc091842680f31a3c006816304e20dfc12f83b50a46048c09f815d0fce0a442f9807907ee302203cc16304e2148c09f80a9001a0dfc09d83b504da097c3478443022201e2221c4d9011a0f34227844d08861eac3ec8bcd101e2d343e04079801a058c138837f0a46057409f87e7052217cc40580a902761a3c1da84d9011a1bd4136825f00f224343f2865d08e501e609d812301d63024518844b14fe156429385a709561eac08480788a4700340b182711016109a239c03f085a161425543b5801a058c138880b076a109e64f8170876b00340b1827106fe03ac136813b02861f346ee81111096225449b437f90160844462816c82c724744c84079934237da006c00d06463702006c079001a0ee203cc68f001a0cfc1da816300e214042818cef084e197430c828704da16146e0835515ae04ec291847306fe01e42eb87e5155a007a291c677012a148a33bc93f127621242fec6451a65148e2918853155a213a291c53511222bd4446416394ce0ed4347816309821414388850b0bfa245c48c890f0bf61b6437785230a8237dc51b837f1d1517f6533868f0bfa28dc56085410cee25243268d348cef1a3c1fb8bc715a517f6617894b12be241473483f7048631bc3548ad30f5a1a820b1ca67076a1a3c00685fd06aa04ec09f8163050e0a4412f827104da19dc03b80a9169e1ad456b869b00f201ec37b8737122624644ff88628e6f34fc71689588def38844a5469b8f9a1eac71687ba8bfb0ed42fe8c9f052117f61aa861714ce0ed43478163050e097c368890d127e141449b87110bfa1a6c4a046b787ee0afc36484e08d372c545a046778a16140c03b462781d627e2309c2750be1175e461886f0ba72b444bf45d18bba184a29cc213040202a2286c7370d9d14260808b5e89bb16ac2d484a90a11136e27e84a90b5d12763898d7a88c3140c56e445b8daa11f205bc6d9106e053c41f8021158228dc23080b7107a085422d88530e2612741ce832d144a105c2b380dc893b20f424783bc88b720dc0dfca4705bd02de36c87cb107e0e4c34e8a43075e1bf433e81bf016e1d621a1c3930d3906260c4836882a312a435b40218ac200840a88c548043116c0108b05073a0e4c37a834313c204b40a888448687123c33b8cb90daa2354028847b0b0a0d9c0bf832882a315846868b05068613646fc86d90042054426e866f0a6e14ac24e84db0d9e174c31383fb0f1a120a24ec34d0bae0fec3c586a90c421bb222dc53b0ac2343458283a10ac200846fa839f0cde14343ce858f03ca163426c8df902a20e4c26e8ab30a72127422d8b1a89bb15841a1839f07422dbc26e85d10bae1bda19dc6d50fe905466738b05073a0e4c247833b02a21b4c427869b0cef1b5442441518daa0cec5828151073a0e4c24784070ac235f419282070fe232042998827025a38d4274433b960a0e4c36a86d311aa236c299833a892f158468641518dea1614582839d02a2231c37a858502a22c141c988df073a123c0e8415182a23362247c48f06de227a247cc371161054629980a18daa0142010cb05072621ec1ce887919ce20dc1b9887d0fa6054444086d9186a2c141d0839f19ce123c29985370a5620dc1ce88790726158437a86770b22125c39587290e8e189c0508815025a0082050c87b040e028233bcb0519ce20dc1c9887b073a21e437a81d50141123e582839f07420e4c2b08b1b0b1e19bc2c6862103e6123c0968e7d0e51054643e87d3080e) (q (ReplayFast.packedGroup 6 0x139a088c3c10776083c1c24101839e1492068c9891b81033e30d80ce81570c6c32e408b815236f4109818102e20fd46b3406180c202ac6e0808b0202044406841019b82022c030821300d602ac0808053110e12d44468503110204440b480eb19890446035809d0ada1a24109813b06b21fdc13a8d2f00f609fc069408b80c23704109806b013a0444055814f020204cc4498053110e12d444684d90402224430e8313095e023406983f30fb222041fb808b02be2a8c0b4415f80a6057c01b8d3f13d21fdc12f8cda8117084c03580d302e6022c0d285ae8403215c02984d900c202ac4468101110e370410086010c9213642e18c4d0b6219ac30941118156053c08081331126221c44680610e1a224430081111b82191402984d900d60c641008b670b8608e42d88275050d080603583d107aa220428184ab0f0504460558101029e04cc4498061111a1c344488601110e191443e885707920bfc3768c2f081e1aac36186a90b861e7c6e083d514550406100811102020dfa13fc4ab04fd08463b786928403018427f821100d62a7c054813f040205b2108c06109fe05cc1098dc0815702ac108835484f314745d1826d8d52327206bca5710f1033e0388503128d02ae368888680c30ce4368805306aa04fc09180611126033c054826d015609d406b83f5108909b60298061112615841aa812304d9033e0298061112615844468355027e04ec09180cf04db137c3628c350d1e38b43398e331101033e02984d9019e01c4032840111021fdc7168278819f09c402984d9144e0a34147823906261a2444888571cf217c2030cdc100c222340298355027e136405582750c3a0d6444888570c02313433580f8815701ac446805306720d5409d84d9011a02ac4408d3f04be0d641478857064e3872055c06b0a02290421987f704da234a030c88d00a60ce41aa813b09b21fcc055850104f63704067806106ff1e9c3fb40cf8a0201c406680cf085a0f441f389f30fee08e44cf40ab80a617cc37a888d06aa04fc09187d309b222041bf88910c3a0c4c69f83f704be314c27185631b8202ac0358523050e18846cf437f910222341aa86991c2a01dc42b82751b820d6609f813b00d62d0c2b687f6867337040a78355110e014c108813311262234091813b0f4e1fdc19c88910c0228c42ac870b0cd6313442b8b4304be33c413a43399b82027c0a78355110e014c10881331126223409f87d309b2187404685f7082a2204020c7d900822142195c5f908290a0654f80a8842304fc09d812300a6136414080710c3211b4503808d0fee095c1e5821105190a0626c840111022b643a54231910e00c444940d180d6084c0b8405394ce1e9c1a980d113760f3401d803f10ca014c158832b001a3704118837f0502222436a893707da119419c833d11ee08141c1433981a20f44721837719a6212a185c4af01a508c66e0809d01a226ec432832b128a09d42d8805307a220bc4a485f50c92170a029c9bb00a5050e223846f01020ce2029c86b01a2327c43283cd00a60a1c1ac868880a721ac64f805302862522061c36506ce0524061414384ea03441e8832b128a17d42d886450b85014e068803b07a20cac4a281430636014c32e8287046216c412f85db0b8619ac31b82d30616212c44486d506ea24dc60788be86170c6c148830b10fe23a406986b50e090346218894901a221ac21a88891b82109c4dd87cc884f043c2134435848a110a068c0d10862252430d890f069e0cac4a284250ca229da218c32b128a03443f985f3001a235c34c843110d63414324844b00ee01c46e083530156097c20385b111e21fe467885dd0b861aac336867507f210d422b878b0f1e140428186a90afa208c49b8529176d112e006843110d6235c195894501a217cc13a85f10cd63132218c68f0d320344195894500ee01c44448ac70ada19147028dc11b4e1b541ba8937117e1b7c59d842f84261182213c07b045d109644486d5126d03460688dc100d60dfc18c8291049a22221bfc4251b820cac435837f085e003c213442f9b8202744a2886b085e2524189806b0f9a278c09d8b7d01fe05a410986d50a0910be035890f001a235c2178e150f9a084c09d816901fe22221bfcdc100d60dfc444442780d60274487832b128a003446b842f12920c4c2138290885f19242178e15042605cc27f8a77126d10be0878888884b100421240d19b82112c4a4832b128a003446b80d104ea059466d842681a302ac038840711e21fe404685b10bea10c421785010a06123406888d3126e0a4412f82390bb6177433a83f90f161e3c323857d1046157c2c8444b9b820d4c3ec808d04e90f2e66180d11a390cae36988888287003446b894b029e116c4444007993e001c2258dc1121a04ec02a888116fa03fc0b4898303aa084c42185050a6a2d5c6a24007828626a4003430b86163802061c3cb0e15001e0068007122e119c64f823100ee244c146829104e2030c5638688818716c448b88630656192406188810b86043c5ca4467847211cc3d58249048a244c73c886288971b544404007800e2202221c443133d001e22586170d3226f42d8800682871e9c3d54007801a233c118814f0daa0d4c486813304be001c1aa81230286243c51884550bb5112e4408c9f06fe1eac129829108870c9c6e0437f84da) (ReplayFast.packedGroup 6 0xb9617283ac883b278440a42e585ca2eca170c2e104c9106632986410c0a0f545ef86b087e713c448543ed896e14bc265412f83fa04ba1efc4a90b3504d63a6813487b70c0451d43cb90ee008444443858dc61d72094c1dd074204a206ec0dd14490d8629d8a8883a30dbc0e843598c8a180463d43458176249a18ac5fb1381071e3148c24837b0e441a54129825206f42b281c686070f7c016802502b10b5e36f8387065a24f4376864b05ad019e42b86d500ce21a20e7c071039d0a16007818e82cf000c09941618d460b74182415b8c0a00845b4839f0aba1bf424182e30cfa1e346c9834907fa0cbc391879700b6106209ec8990dd6193c349406780ce215a074c6db0dba120a048c3311b35019e048806710b2217c3e780e910ba0c0c09e87a90a82269c4398c890de62b5436d845f07a2195c2dd8adb00e2056c281816e82b71b9c3d884c1006226144dc8a81188207a41c7882b0add04f6181885d01d620d409e86d3067a21bc11c8e5d02b62ccc1b0415b81d6019c42c87cf0a4e132429989f3041208a42bf885a827b019c42c885f0f9e3b0c617885b065a1b7c41281b504521bb43778345098a1432074c09101d61b4c43780e90c8a1bcc26485410ef635fc41a40e98da621bc1d4809101d6019c42c887313b203a441a8beb152e08e409e83150786216c3f8832d0dbe13a42d88787098e1b3a09ec7130e1e14cc1f640e987522764439809101d6019c42c80f31026056c43a83db06de257419e87131cba008447d886b027a2c5c0748161030e35f41b284e90b06096c3b28aef02ce0a3a0adc5410752276443986d30e1e25741b0409182b62cd404841398fce0a1409c43398d4a0d64351409190ae22540ad809110e60e1419c8c2f10be20d45f5833d020604543d982210da621bc1e482430dda18042ef848314b60f743b1823e870b08e447a847e86730244439815b00ce216442f87cf10ba0c0c3d4883504121bb442b86c50016133c23083388123024443a815b146d02460338859012221ac25a83850796067c10a87d1102615645a343cb870a0c9438683c0870b0244435870d02b60c0c67185270a82277c41a84a506730e1456d40918e1a056c2ba8091060613e467185270a8216a4104883481231c34048886302b636141e542778ab2169a0adc3f302b618fc1e5415b867213040ad806710b2005442f808b0cae16ec099885d0f9e120c13b874f10e6204c31b89d9083a0dfc46080211526097c25c8134883b0ce4260815b002a217c04586570b7604cc42e881313b221cc56d84d11b021504389821506af30441e14339867214cc43a887302b6204c42f87cf002a022c6c08a9314fe120c32b83d107aa0f742df85bd097221ac3c688630e460fe42e8806710b2097c130809b0bdd0ce619c86e9151d0ce63e7885f00ce216443a80150116120c32b827710e61c343bc859910d616c471f42778d9a0cbc1988357099d056e13b801502b509de30f863b0db6188419c887307a2107443a8d8110e6053c181870f13be1344435852704ed10760a7830300ce21643db86fb09a2360442d85590a4e15043898835041e2e6c2d584a316b5056e045814f0606000c31b885f07e621cc32b89d90b76056c389837f15b613442a088351822083c1e1415b98e221d40ad887307e719141e5c86f070b1b4c42b415b8116217c241814f060618dc34c83250cae056c1a7850682b7019c42c814f06060c9448f85bb0e1e0e1430d886315b601544528b7509a2360442b886b04721504608815a870b16c40338859029e0c0c19287630f1a1ae4360866b091a176c2ec8261070a0f545ba841d004608fa1c2c06710b2218c1fc84a910e229fa19cc63f10de18ec439863710ae11fc57042778aea0ce43e884af09461d145ad408b8a7a2eb2033c35504ee0e1443584b50116019c19f812310ae1a3c04a89b310e9022e0458385966e0e1472e8856811721ac1f98813011609dc03387a31821022e1f9886b1026019c3c088730796022c43a43cb84ee019c38883bd0f46083c41a408b90d6204c13b80670f4620d410783b910ae0bd4369886f1a461a3a036c4b50a06027c036808b131605ca1c2c3cb070a215c213cd2b06790e161c2885687970f2c42b43f3801a019a1e5c385067a0f2c41a81150e610f2e1c286d310de0cf407582770a820f2c1f6cac110e90f6e607885a879709dc03387910e1e19ec4394383867e02541c1438580ce0dbc42d86df04ee269c6084383953e065a1bfc71312650d6605d830486731c3c3e8819f0b550cae12f8a2d04e90a362ec85dd05c60992033c85700ce1b5443442778c6621a2109c38d075d01d6386877880cf215c1098303158e0d4c1aa813b00ea019c6de82770f6501d61818a6710d612d442e84c1006221d41aa812306a6097c203885f00ea14cc369886f15aa0f6c51884e1185e337c3798559090616fc2de870b0f1a19ac2ed83fa80eb21741818a6710d61304018887506aa048c1a98ac70a0601d441a85410a062b541e88a3101161564178870a8427215c431885d042609fe00184c108f9084e1818875158e014c3e78e2307aa0cac02984d90c3a21cc3228a51128507ce2ae86e1177635d433787e103e508061fb8e7509c2122c354812b1939037e06f812d097d073e30c8290832f1c4c0cf83c0830312b40cb415f89e2))) (q (q (ReplayFast.packedGroup 6 0x257c07f86d312ae04e436a893f047209340338ad10c7a294c48b85f308c2127c29c42ef912204e413d8071093e14e42308171066e255400f421f85de22420a4c89102da025c429836f02921b5449f8541043e141458d895e843f224436a893f0292025c10f88528273224404b885302721b54496893e827304e4418889105321dfc033429982da0dd41268b91067a03fc597801e829305b431b83a906de1b4c568806713b2144c5c88a0d003d04e644881490272237a0a4c16d08ea053c04b885306de109c19e82990daa03ac49f854114fe25241b28367058e096c4da8149023a1d946364427812e214c12686d500ce24fc56888a685330dbc19e84270daa04741aa8a9f06ce00dc14c814a8a2f2834033448b8b62111223dc3dd0e6905b60b688c685df1b4c36a8167127d05b6448809710a61b54607893e812f025c418847b02da22441be82ef0b0a1fea177c891041e0bbc1be891485df22441be83a9118e0bbc4ec83b885df224436985d282db22440b680971062228449f800311be0df448a88c7165a14120b6c89103aa05b446f87f1041e0df428d8c970ab20bbc59688c688f7237c220c0030a3905b604b88310273000c28d4097812e042c44840979122025c46f82071cda0df42208c431c9a04e423d4097920220244488e6d00ce05b404b822d1159025e44880971306393204bc16d112239b436a833d127e1b4c1bb809682db2244736806702da22b44c18e4d067a1b4c1bb8ad112fe231a0b6c16d09fe24fc27c8949096a08242308917112239b4033814f0322240440489ef044a30bc2078ca90a32122c11488c706ee2ccc28b451991ba0714136416d82da255c23ac6d3112105b628c820902e601ac032816d112239b4291833d08ea039c7264523920220241be837711be231c16b8dc11159146628c851d914224fa28cc5bb0a3205cc0388dad122e0f544488e6d00ce14cc3288c768a332404404820710fe237c4488e6d00ce2a7c23388ac8a2f393419e429f853e019a289c0ff1d691446143828900e201da164c2c900cd0f260298896845704b4283859307921ebc3d685370a66037c115417182e2038c0b9450d842a120624080668a1314e411945079592164224dc49b0afa1e82282c7110405140611c848889c3116c40d44c78ae216a2262c4a904d2179a190c32100cd12fe13485e8897b1b6468f83950d390ace17e82b288b7116c40a44bb8cc2019a16ec6ab05ba1a8a070c4a901c107c6443800303e112de03088768967098c333844484a318641288cee81bb037429b8ac081bb0e7419686df12fe322c06e44b1825a323c718431f863e2bfa256c4a912711296001882c890b20a4001893688d3094403340cb8d7e11a425888d3013e032c23fca1102d511ce32686a4852b16dc14a446f8c0e2b321b8c06706e221e20ddc2150e220f020dbc1bb036e259a236c3ad05fa32a4420857d1912246c2428692817302e43c2427783aa09da232c3af07660e4446c444b89521c342d240e18a720382118c87b10fa1f4c1188699089627bc449846508870bfc3268225075a0ecc6548243185e0e4438587290cd6355215bc88d0c0a2202118c89110f6110c11886d1111a27fc449870d056e1c1a118c44304620adc221889104621c34383444390fa1f4c23388870da222343288225083e110c3794467955619543218c8b111508b66458225110614dc11642b788ca22442ac833f056215d438688890b321c14046866b056e20540678881088a1b2424544658dea156443e87d30c9a0bfc2258003155615d444487a9076628c40db82251952103c6178be90d522d4435387b90bf61a0a225c2ff10fa1f4c44381750da237b2221c537110510de1e8852718ed10d629b8be28867005434a8baa885b2c6403340ef81ea03bc372442981de14f4372442587ee226c64c812d04c2098c2cb44098c8a2b321e9c00310290b9618f8066846b0dc4033412b885201ca03ac3f70916138c25d812b0e51012e03a860505ca102436a80750c0a16c411a8d3f10fa0f4c1d982fd009608ec4a843d381320ebc54383d311221c3403a83f70c0a16c45c285d8881318142d88eb901320ea415888ed13fe2504135870d127e21b40ba42e58b623ae42608031082901d603a8d21076509960f8887680eb026420383b3075e0bfc132807512920b944ff894a85cb0264302870d0b621c1433585db04be0ac41a982b680eb0bfc04c840700aa0b942ba815f00ea24fa172c9ff0841099602a82e504ca1024051842488130f4c4ff88ae87a70e4c2104265902e20a41328831072620cc2ba870d12450b96029841c84cb209c2788828846b181411a422b838e1aa20f8c06110290266302809905ee16c41724099885a0f4c1e285b10c0a3ae404c85d90bb610240f88769051a0f243288a53110608ec13241f18c0a10b42d880990bb210241e983c51d7208ac3b5876f19521a4c1e481df03e210da1e4c3c90b2508ae30285b11d7210b41e283d30132176420484330bb60f6411586cf086a32a4354443388661b6c35444358a2e14442c6422b84561ccc13244338a32144c2c644318aba314204cce15085a0f141e980988793143c2c8428d83be07c42ad4099856216ec32889ff083e0f24333404b87ee17641718eb9051a012c3b684bd013213840e1848a885b16c430286510b85) (ReplayFast.packedGroup 6 0xbfc617824318de0eb41d98aab0dce10fc0dc875f0f7a07d404786831aa905560688a571076193441b836f0b362aac38841319a4a0342095c0eb09920cf411c8b66824f1b6c31d8b3a81d315e418e40d1906e03a441e809510a609fc42a80d10e1a1662068c0e9107a000c408809510a60d3c41f87cb0f4a034441c822908ce20ec10f827d02da0a6408ec7c301fe0cf2068c34f04ea0342074c09510a603a42f5885481d331c44298325012a0d3c0748403032d03a63898d170d7102de10f893280db01b40544095823a2aac08e8095107a000c408883f0f9603a4425808d025620e405b81270de61bb4617853d0d8e1b6c098826d1462048c067815d10a607543ca83b2825703a4046884b012a20f40018811024e140c09585f7101e213a095c095107a13040188855023a1bb41a9835504be048c0b184551461049e04a883d098200c408e883f108637dc7348ad30de61bb461781c30a7a1b6c13640e9906e0474074884314ee0b7a074c837012a20f408e800310221364029883912fe20ec20384f9098220fc3e580310de61bb442a85270a7a1b0c074857508961e34577885307f217ec22185dd0bb2097c3358e5d05822724288411d906e047404a883d000620440aa86d30052213c4298daf0ac6210a08ec11d0ca2213c3698836823b20dc08e85b105bd0476374811d107620dc296853d066a049c3668333025605ec267802b13e60b7a0bdc3dd05bd04ae41b852d0a7a20fc3e589110c7e0b7a093c095107a000c408883f036a1b3c31284b5070e212c5338838823b18dc04a883d0006204441b8ec31ce205b419e86450bce03fc42987c3043e145a06ac7130959025606a8a370129035641b80d502aa04e206ac83701aa00a442940d5906e0b7c0938637106e194431f864f0abe025441b883f01d60054373875502da03ac00a82e50db2130416582d3052600dc08e80d501c603941aa878106ce20e429987e110760cb40bd8362824f18dc04a86d9106e0ea441f87cb029e1b4c42785b10ca218fc32785e705ca04ac07f87c30442092c28b82cb10760a7440584810a661c9c19a83dd024d04ae2af8836812b20dc42a81bb0a660254408812b070607cc326830e87070ea44fd848e861f214c75b892519c107ce42a8aab037504ae42a81bb0a6620dc60885d1003e02fe01486f2812b21540dd8837012a21540dd8533106e02fc0aa86f2817f21540dd833f029e14cc41b8c1105de05b42af896d01d629fc671884b0c6e0b2c169855d04b61f0c143828901c6108c05f812b09d906ee0dd88530e2220dc18785051076295c09c41bb906e06ec0f9883883770c940dd819710221f442ac85751692212a0f9c3250705049e0f9891081db049c07681528be7128c3da44d5864a185c019819680ff0b6c0ac807f00ba234225cc71309e2151c2b885a9033e139c02a84e8894b1e646b280e8837b0dbc4ad4131826206f223fc82100062432147c47f051d010604e87750fb2010468340db81b61cfa00ec68105c2176a009c01d002500fe26a803f18b109462fb8601018a007a078c4b901e2133200dc2511275004e00d80130fba207a128c4a511b5002e005883c80cf0944033431f863e019a13ec27d00cd0ac6332806682230ac408840ab8156019a0a1c14300cd0b061608066818f031c033453f8a7e019a10bc21700cd17c6466806686f30de403345ef92ee019a062c0c500cd0b4616880668bcf2e4403345d78d12019a2e8c68b00cd16fe426806688a7114c03345bd8e86019a2dbc60b00cd16be30780668b431a140334017802e019a2cdc2b10f89165e3fe806684bb0ac412e456d8ada019a162c2c500cd036606c806688c70ac423145919b4e019a117c22f00cd15fe38d80668adf358403345659cda019a064c0c900cd0af615882bc8ac7398c03345619b0e019a2afceb500cd15766d480668a6b239c033452f98ca019a294cb2f00cd148e5a180668a3b34bc033451b856230f2289cc2d00cd127e49a806685870b0c033447b91ca019a23ac8ff00cd11064818066863b0c7403344279576019a1c0caff00cd0dee584806686eb2c8403343379412019a18dca0500cd0c664ed806680fb01f4033407b80f6019a150c2a100cd0a7614e8066861b0c3403342a7854e019a18bc2b10cd1020e041806685470a8c03342ef862e019a044c2b101110ab615882ac859b0b3403342cf859e019a042c08500cd0206040806685970b2c03342d385a6019a15ac65b00cd0a6e331806685330dd4033424f849e019a122c24500cd092e125806684b30964033424d8632019a10fc31b00cd05b6126806682cb0e04033413986f6019a04bc2b512fe0a6a00fc901012e214c0b68139003e20c410f816511be1a3c45688a1127e03cc2a0889119c60dbc0eb89a10116005454786d30a0a255c4af88991749087e04b8853003e20c4448853b03ca1b4c36a8957127e03cc23d8d8082cb007c2208830829301341fa8520803f224409c89011012052446f88a1127e1a3c456801f08ce0a64033401f8292237c450893f0062257c0b289170a06087c00f41659122146c448809710a615046d78e50803f2244726813904f6059424f826f0a72007c0878460843f22443698957012e214c0a488df043e257c36a893f0a82003c07f8337067a0bbc6d78916866f052446f8891043e)) (q (ReplayFast.packedGroup 6 0x9961d3842084ab15ec210423787561082117c68d0841088634384208137026c210421d8e1e108203acdf500e907fe5d4843283e32ea413c40b1970202c2020c3270081025e04b829683d716c430441db9a063a0a0dcc00d09a906de0dc81b6839f0f1449741938c061022070c50301c1017e012805e82eb09540e74049864a0dfa013c049004d036610f80d880f701ec1174033801a00ca0b3c6150d5d053612b83e8828f059c01b4031806200da0a0c03711a904be09780288263153400940ff8cd62cf421040e58ae61082064c0950ddd031e0a3857709d502fe2a380128157128c68c40a38fce07fc0a0409f806e14cc37786db17be322c5558ad508be1a4c04f87d303e221dc620838f0ee2208c6fe857c813f14cc3778c8b15562b5436386db078a117c1d783ad0d52027c0018264813f29541a482d90519026612d82cc806f1cbc01b407f86ee00a201bc099013e007c01b807f084209ac110870c8133027c00f807f08421efc49d803711da17dc05180990ca229245298a65191600bc09840a3813e007c03f84210e1a09aa04fc93b006e180417f88ed0fea05d204ec29f06c900de49d80bf104e027406483a9003e17dc03f8421018e039445185b1006e0914055890d01fe00a40a682a3014624dc154809e814734fc12f8236813f01fc2108245043e027c33585db04be0a1c144806b0d5a3754054409f854601fc21080a300d6027a0a6c07f084222f413584490e1903fe2b288868147087c12282910022228c03f84210052028c09080510e1a1acc22485171179028e03f8421043e027c385814d0af603042f882cc813f02a42c0870a806f007c10f87e500ca093c13e82870156178c12f825b02d6243404f80a705e234fc49b80a31ba617c41668083006e08740a6870a81cb087c2d880530f4e1f94032824f050e02ac12f82bf1219032605f8827013a031c1d4869901ca228c3d387e5110e09ac08785ad1b8210bc03b851c818f23b43fa80c9003e26ec06388a2819303244dd88a2819301fc210888704d605b42b280ff0e1a00a419e844903d5027605f8827013a228c47687f503b60194064807f0842064c00f888704d605b42b280ff0e1a00a419e8aa703d70a6445e41db8326007c1a7831b110d064e04e88a301cb23b43fa80c681931f942db82d71179027613a8dc119b6027403585230ada1f92063c8870aca1ea401440c3849e010a05fc93b017e007c0c9826b075216b4443829906ca030c6b680c708f5030e00f888700fe108447687f500521ea4451829906ce164434780e50185031e2a880c6817f09ac443807f08421c341e38029017e22f42b080c702ca2ccc58183670fca15540bf80c8817f09ac03f84210e1a261c49d888704d601fc210870d078e00a40b281ef11da1fd41c58389194e337c6458d650e5202cc1ba815880ff01fc3978e4e80ff0ea437a826b0e2e1a6438c807f017d04ce1538634817f02fc1d4826b0dea1c5c34c88bd071a23b43fa83af097a07ac0ed88d1075902fe1d4826b117a1b8c37786f50e2e1a641c688ed026616ec05f407f803e09ac38684210db235e4443801f04d61c34210847d003e221c0a783630052078c14c826b0e1a10843fa8a7b07660e4c4518335121a01fc1bac0eb0b210cd600f826b0e1a108436c888709521b4c09983350ddd0d8e06385490aa20dd400943358532149c063802903c60ecc17a861b02da03141bd86bb0b9e0b2a199c70d08410c7e2ba8420801314cc56a8c6f190e00240168bb0861f24ec29d8b4a82270c3c089855f0daa24ec5688aaa82270c3c075811307690c3e44685050daa108449d86d9061e042c4d38028861f157c5688a3685cf31c449d422d845a24ec1be836f00520b7e60788c2858335b401441b1836200a2159c54b00510a961b7878085430a7c0cf8016853b16e470c42938ea221e213fc2a10c6909b654f819e84c303cc443424b9186251445a88a8848713fc284422d91b6059c49d41798b6619042e2417381e605e20b4c311077105360b9816909ca0532110c8a30fea23b4116420f846221da08cc119005103a632886f10a4e150c26d81d5098a03b42d880e88387070c1c883b31912253c46c420994ae0e1c19682b3104907d648884ef04c22be20f9c4190e59070e11283af14f60764236406380c610820dfc209005106ee17380a8836b149c29d84d7021b0434014418b99660a920c3c1ed196605620bdc561005101b62818071199e01b20b1c54f00510476107802980520474424415d85e20a1a0aac713033e0c7a098c45d195224ba08ec6d5106d03a62e285c3047a08ec38e40d188ba1c7a05fca370db21bf4558850f126102061b28367053e062c0c380a908ea175c04082d2812b39d438f84591b69023e200869e80cf0bbc033402981a200a441b8ca505bd00a642a808f005220f40018811017e20ec41b8299012a179c0b685b7023902fe41b80d10dbe06fa014c837011e02fc41d80290e22025428987110bda067a014c0d10dbe20dc0148b3a817f023c608883701a20d9414f80e90a6602fa074c711033e1c1c0748380811f20dc0688a571076023c001883d091e055409888550e22166a0aac0d114ae20dc0478003091e19342998b3b19c603ac41b80d1067a08e4369884f0c02296a047c0d1012a20fc0988855011e055441e408f8c9a) (ReplayFast.packedGroup 6 0x1f0408d83b4805300544548029007a0d545ea80e30f8100e610583b88053091c00a88a9006e053c00488db0abe002446d80dd06ea1b5449d8b2d11860d941a9835506ce146c176814b01ce0614223844f1006155401c820b0361005601482470029037600488db0a76339c562821d12ad005600a800911b60374461836f067a1b5407583b48053005400488db01ba230c1b788f9100200a409f833c8053005401488f9100204fe075862d188e02d44474029802a002446d80dd118600dc36a855f0012236c1b782e7043a255c1b381c10306094a00ac00911b60374461836f006e1c4c13c86d9002a047409f833d048e00a456886eb0a4e06c40d5803903061f02014c00911b60dbc2cb8259015a1f0403e8183005104fe06e88c30012236c1b78015023a18b408182530552041e0568323077102b61b3817f0151005600488db006e09e4389895701ba23e4400888f0db215040798b1b0c76192c0eb8015099a2e6434981e10eae05640be80ad0329037601b800911b6037413c81070daa308449d41078012236c01b80dd04f20d7408e81070012236c1ba844081bb00dc00488db11f22a9c06e800911b60dd436f895714ae05b42af82ef0daa24ec59d863705a6068c1dc40dd81ba0872045c12d069900de00488db006e0dbc46181390ba606ec09f800911b600dc1b78139011612b4083c33f1186074c49d83f30495022e00488db064a06ec09f803706ea0dbc09c808b0896186c083824705120bc40cb408b91860cfc4898a8d00aa022c49d8173128a092c0bbc12d07ee138c2048c5282e713c448584588117244c02a88c3065a1b7c47c880103a6150407987a307ae05dc0b986f101162514321831f03e9041e00488db064a230c36f844b0c3601243178637132e09746e280ab020e34dc49d410789fa041c26b41bb915206ec01b86d5045906ee09f800911b600dc1b788c30dbe04e41a98271033e122c1928ad10dd904fe01b800911b604ee1ba836f154e230a066cc71111d00de09d80370012236c1dd83bd019a04fc4618a1303760d9209fcaa712fe07ec1948ad0827700dc00488db07760ef4186831d039207ec55383671185043e10580a8806f002410188da80131b5401b851705be23e440080091152006e23385410dde070c11286dd0db6079c0ec840f0e5100261d486d5003600dc28b88f9153e0d54029868f1b821e9c1a98123027604fc3e0825f04a6043c35b891310a210bc4ab8009061d1526063882e8a2f0ea428b86d50035145e36a83a90a2e00dc2a488a900a60d54091813b1b820814129833d00fe1a3c1a988c304be1adc4898b2d08c1094e12982470f8115261d4851705be200410488c300fe0cf412982470f8214a60c1836689ab01fc16c8365057b0af41a942df8daa00dc26a816505320b7a26ac3a90036135401b854902da303c72188c289ab00dc1d4852909aa230c14c801b02da39bc19e80eb112914a61d4801b0a52230c7378c0f006d14a61d4801b0532152c45485e70a5226ec3e0454b91f220043d48549875239bc00d45178216046400d451380fa02a2288c8810bfe0fdc6298a85025a22340dc887688db21dc40a812d09c5013e2ff8713102a017420d848d009d02e65a0801f0fa621f428888810bfe0fdc5828d470dfe19ac33c867d0ab215a4236888d0b6204f451780b907aa221c27f83af10f608543898ae70b5111b60a787d310fa185c289887b08da15fc10f84bb1bad144e68b85c881db03b4488413d8ad2159c588857d0c9e1ddc09e451189b2023450a80cf1682007a284c3c10fce0a1c166450582160cf2277c2870fcd139618f82cc89ab200449e88a8899f25fc32288ad1202202416b44c987f22a12262c7d310fa0b5a052c0a508be1002256c09b043a0a5a245c27907810d46041810903610ba60088c6d05d20d42240ce81036111f61b983b888eb11d420c447b8726184443b445788ae073a23acce50361117e18f829088b30c7c0af4455823a0dd41e1444b8c3612a438989c6807f140c0388461007e05ba156c01316c5074e47c8929118504060e981008313114405382ad031111261928443840e0f0a219c9ff0b6d108e46d83d506b11086278831f09d506b603e81ac84d31564091860c82a309a40a84419821a058c26b44098cd61564148431b89da074c18d43e9830615ba1d5c55905990e9e106839180de12ac03e80d284030fdc3f182008717042c0b2859087133b0c0bf8366870f05041c1c6d510f50e061898cac842f0ad410b437f845e0a5a10cc66b0916026a0d3c4a909b6186c2d281cd01ca0c4c51988848323064410c412183220482043c191010d00a60d38028835b06b401441a9835200a20d7c1af005106ae0d5802882cb059401441fd83fa00a2106c20d00510df62a8802886ef152401441f983f200a20fdc1fb005101f603e8028834b06940144083810600a2084c1090051045e08b8028822b045401441a3834600a2105c20b005108161028028840f081c014437386e600a21bac37d005103f607e8028820b04140144103820600a2085c10b00510216042802886c7154c0144185830a00a20d0c1a1005105fe0bf80288337066c0144183830600a219ac6f50b090c9e37a871886371bd42c142d98e161082166c70708410a5e382842085231c2421042878af2108213cc7110841)))) (q (q (q (ReplayFast.packedGroup 6 0x4fe328800305fe180410781d7037e042c230813f113a1fac4b083b303032d441c78804827f18040d440e180fe0cf2035c4a901c2033c1c0808d0135010e0488141001201ac18f8043027e060400f833307a605b45938a9f10a202a423f84af1b5e149c2a0812f0b55060602180910282000c004806b027e1a641e9816d164e2a7c2eb80a903ae0594097807d0b220b4c164811502060634318881f1b9a05ec1be818f035904fe0a081810213007c19984e480870024048806b02821394199801f09b2014c18f84f915de075c3228601037e0e2c43b84c510f23b0c0bd87f70212020c032824f008610dc0d840f1895204fc49940ef81de21e2035c141000601ac199801f01e2207432281bb12fe11fc40c81d7071204ac2eb83a68303000c3e3881d102e1ea40c040f183ae0e2c078406b8282000c03587c7090a06440ca801f043e0f4c12880c5082a11fc30d84a906a61afc335832a832b180414b82cd0cd615641958adf146106460a080030f8e207440b81810a821ea46d786f3003e11fc31b80b68303000c40e87c7102e20540b68191003e24f410f88191d86069c106807d03020b4c23f863703750646001881d0d32191426781bb102a206423f81a7041a09341c8406b82820644035406d8a7201b40294191832215046d78af5003e2bb405b800703f106461c5806080d701ac2a08daf032205b40eb801f0ac61fac44e893d116e2d2c14c8e1e832301ac2a08af5003e087c6d786f3110218dc499406b871603c400f806b10fa1f4c43b82d710f204ae761819480d7087c0df807d00d60c2a078c6450c023a544bf887903762204077cec3037e0e2404e85d7015201f42558ad68123002407880910ca224b41c34091812203bc078812b0666007c0c8831f10f61354231419194ae118c43d848f02972c941aa413583fa0a1c26e412b81de0244078887b08c60d540c8813509a903be1c1800901e2024440d81410ca2229c00480f10ca2024440d8897028207cc46787df04060ccc4bf801f116221ec30086f30b8201fc293852d025603bc261814b11ae04b45a4821b03e2091c058414b80fe0c7c27b82430b4e07540fe820d06ce0564054818300ae383c0a542478ce23542121c31f091a1a8c120c66b05b108b62e0865112c630c452e88990dd60f7411d86dd1221080e048881b112e050427288d707562d220f9c7df07aa18143288bff0c7a361461885c3047a10a20aec601003d024643d86d50121052e16c82eb02b902460a081f30122014c00488cb0406101c281807102961c8443d88df16fa0384707882e8407136400487df119e1004302842311be105410c827509e507ce0788333003e108c467887b03cf079c055c5411589024644b814101e2232c3ef8009012215040f988cf0e42140c03888df0c3612a4070816f07020c4c0558221062e24ca048c091119e052e0f3887a8123002432887df0c0a108c1ea863d11be08e411e8c311b0a2ffc53b85c30a7a0d3c372874104be0242078c38301e104d618f814a819b002427f80cd0832007c1e8835881ef36bc46740f1828203c41998203003d03c643d814103ea1504004822d11be03c446784a9016e158c4cb82b50536206c5b180f301ca29fc2d284f711ad03c62a083d501e2206c07984d081e318142a083d514f2232c3ef814f079206ec26584d107da03c431f864f0d9a03dc57882410d52088c09a422d8282080e10181f4840b03cc33d420391960024211872081df180432285df01de170a0fcc09b0b4106ee1ea8bff037614f451c41f5828221ec005c165001616420f3c1bf02161182098c751103102fe27e84a9026225bc05f85a48263039409880c083c3150c2f0406380c616bc1bf8b650a9a090a0eccdaf1101075e2a08af483230a5c15e836c8183136c25481cd0322039406081d704420ab4442829b08f1040618f842109e225bc0ec82ad0a8e04042d4895303210766110845e83af085c19082ac83a70a6c15641c984420a1c2ca821681c3029c07041c390f23b0c04e8389015201f410681ad0362045c0d141bd81d606c20d4c3d51491033627f8419021a058c0df833309b608cc2d480cd19ca0fc414380e51d860a140d441bb87aa18146c285cb0b86302c01585b50e021d8411f41a782ca06520d1c17b03061fda0cac09d071202a20bec389013a144c0d840d58c6e012201fc03f01a905ce13c826d0a1104fe4cb85a4827702dc0388997034e05ba070c28701c104e613c811d0a11044e0968a8b07ee1a0462940e7840a07e40548ec30139037610581fb013a02a2066c16309fe043423a4015859a0efc143831c8013223400488db019a255c00a813906de037200ac00911b600544168113019b002446d80cd0e26039c08dc32508a9039e00488db019a0a9446186d5181e24ea066c0cd002a20b4073800911b608740de88c3154e03ee10e8375040e0ef2073c00911b600f6192850a806f0d8c04281b08053000400280fa802b002446d8037002a22a4014871312ae039c36a893b0a8200f432681390f462514136849e81cf039c00488db06ea00a408e844081cf002446d83750052047401b871312ae09e400a88a907720bd434780e38bf619cc23940dd94ae230a01ec00911b600dc0148b1b04f100a6014800911b600f409d833c807b005445487a7002a22a41aa80e301d6) (ReplayFast.packedGroup 6 0xebc66f8c8b094a2e9c66387490ed6359435487290f7202cc00e802902b101ee0bd8ec302560b04050837b06ce2d940d183eb00f5010e1a780428027000c0a0814f0daa1f4c00f821f067e24f443c817b1d8604ac050809d00fa03042d885f702d614bc29182a70025030603e8ec3069e16bc28e8013834606bc1b182b3002501be01280070012029c001814103de1a6432283c70c0216b436a887d12fe21e40bd8ec3071204ac04e85d700de0a5c1bd80c103ee2204048827504f61402037c699000e00240378cf702d608e4455406f90fa180432280c11102024413d806f1349030624a8c5708121a8a053c025000e002406080a6818716bc5b240a781c21ffc00f80cd0186193c31f80a7003607a41d9898505b614ec6208c8b1bfa0c22053c0c30c6e0e2c05340c38ffe34cc06140e9839e170a066c7ff01d218fc32780ed07160332076c53b03d22a044c289931a86322c16d81c5061103360748637003e029e3e984b710fa0b5c43c80a706c60acc0668b6481d3130420e8d33071625fc3798527014f0434053887881c3050404f80e70c6e18fc327816d003e087c5968db101c20e2c0b2881905a601f40d340e18a662f7c0f48a810b26322c1a240cd844204ca053cec3014d03060128007001203043ff864501cd030632280e7018217f4061c38b021a21f43e984b711020b5c0388879019a3b0c0bd836305662d9426983e90ade113c0d080c28183191434c85fd0716043443e87d300c2133c20f819310f203040ef80e081cf2aac0a040e1990e1e5205fc2d3059601f4041825b0a8900960048007017e0e0c012402f8c8a107c3008c7714ba226401781cf012e12440f681dd01a705843554025800e050406981f503ca03cc29981590e6a00946c040d38a66034657a8008817f206c05f8386819b3b0c08680a681833b0c53e8527014d02fe2998aad003e21ec2b180f6816f026c25f40a781ce05f2050c105022e1f7204bc41f0b26226422b8c768123107c52e85cb0b8a14dc2d984a70605022e0c28b6480db02a46de80d280d709e404b84ef00fd018e0ae800880a70bbc0294007800e018c136848b05de0c9405f801e80c7001c13c800900d6007c19284ad00c6065c28583c1014e08bc036811d05220c7c2ce86bd0c6e02dc08882910ab2002404580910f460282048c8bf0dbe1b54048408b90321b7c04540b784f20c9435e829101ca16fc10b829b16c9022e414881710420d7c1fb8d3f068e138a031c32500c612b413c81d100fe02dc0cb850b045e0a4440a88770fa609e42ac831f111204b4518846d09be09ac1fb86c501d22202035c00704f2002409c806b011602fc166821503aa1914300831f148e2bd452d86dd0dbe1b6c2a1823b047a22cc3ed881901da22fa05fc0090c02001c057c27907820bd43f38287052219ac239408b8b7e0a4a035c1390c8a180413c81d1015e0f0410a819f102a0b542728af500d6291c0f0887d10ee222429886c70d8a1b6c354820114b6022c3b48e06816f0bbc1bc40af8fce0a1c04b40ab92fe21e204bc2790599024669b893680ff04741b983be80db08bc22540638bee12b2029c11d06ad01062a6823280371b5425b400780c6010400380090122014c36a801b0ca2053c3e989b105fe0bdc17e801f0666040453d82830dda222415786c5038a389200dc6d5029e01b400f83330202006c444801f012e2202036c1e3076629ec16d8c8919be1f4c43e86450c02121c1ac892105f6294c21f802f00d60ae43b187bd0822103411f86a3053a1a0a031c0070daa01fc00480070982018c30085f7003e0adc27e806c80ff002400386d500fe18dc322801f066602dc0fc888100aa1164444809784320a5a03fc16312fe070a029c0910082002400380530daa08c2036c4a90666026c0a88381132e0a1c2d240638ca21bb436e8a6519523a540688a4880a7053c031840709fa014c035801f043e0ccc07880bf03920302035c359078a1c82031c05303c629ec39c83b3071e1b5402981e31772053c43e88810f52007c468833302020174648888880a7058c36a84c50385010600380410ffd010e04d827501f101060488043008212da021c6d5000d010619f820f0122002402080430666007c1ac83c50fa61ea2021c09100820024003887d0fa61ea400f893d008621e4440806303c216c402a845911120afc66f8c890965010e27f813a80830334003401b817e0ad405b40078122050400180090086001c40a818d08fe006c18f84f70082395c5938e45105e007c055800309aa0a0c40c4041800619443e3881d102e010400f8333095226542d240418ca2000c30089610f520604543401b8122001c00481410086000c0c6847f0ca22054242801b153e014c00f83330d1e023437980410a4e150409a80a880a7291c0eb86df103201fc0a5401b8006063432887c7103a205c00d85c1044a11c466f8c2f08ca10fc3c68519036e1dcc62a88d90c460fec0578951057608ec04b4007808605040038109001202440c6800700d6194426c805303ce180444e87eb11c6294c16b87a9047222dc08580e080d71364029820e800f0244004806b031a2a7c03680070d1d01ae09f801f0666083c035818d0006243c44e87eb11c6006c104810b116e170403f8225185e337c238833d0a321e3411c8c5512a20fea0c6c6050351)) (q (ReplayFast.packedGroup 6 0x100c6a386fb025e0e5423d83970ace26c40f081cb19be23f4184409589e2075402e8275005e03141a78007043e1b64004887b01e2030c2198ae70a6a0f3c03ac1451cae11ec5e7405d800e1384017821f0db2130402a8109018e1b5400485f7000e16c475c86d9111221ec43e88811a3e0fdc222866b0cf202ec04a8b1b0c6e193c35e848d0836017409e80748177078c05d40c7800e00bc2788041018e13b427385590ae21bec156866b056a085c257827f1d5104260038055005e087c36c80c30207040c00384e10daa22240ea8007001216c4017887b10fa22041fb8d3f088a097c3358679017604bc14f82f28177001c00485f70b623ae41d781e119120ecc47580bb1d7d040e0ea80070daa03c643d821310f1030e017800709e2031c27385590b3a15c437d866b0d7a085c0e9404f803e030c027403f842a00fa061c02f0e26085410f83c0809f007c389802f043e001c36c804f09fa112c4d780f0809f007c36a8815000e002401786d5110221f43e9821f0db2030c3c0868f182207843768cdf0c6e040c44483f71a7e144421e866b05c6013c588410380aa001c38984f109ce031c2ac86fb0cd6043a061c6d510ee001c44080c30206222409683f70a22138c37c804c8207001c01783f3020621e2061c713005e087c00380c3111222d443c823502aa0a8425040c3869e00bc00384f107e6042443c84b90185043e235859d07810426389854d09462532081c59702a903de01780d30282001c36c814f110e2a9408340d398e2001a04bc51f0636139a048c323062202b2037c06110f5018e3958ab080bf081c037402f805e002202bc7130235010e20b8269144900be3288025946e001a009c4e9100d001e02f8013008602440038009004a1b54084801f03ae0ea43fa802e804b001c009809100be010c004809700c6007c3228aab1d2a107c36a8af507521fd4069855f01d6040c08a87e50f4e17540ac818700ae0c6413785b10049025e10e809680bf001c02f80430122002400980f7021308742df41078716209c07dc1190abd0246003809101f61f4c0218013075200240838891005f079429d8a7d040a00ba083c013043a001c07d809102030eac63540918012001c009804301f6304405381010752024443c8af502f630442938533110e037407482c7022e1fda074c1b10356020c0d140d383ba034a048c8770c02191443e87d30dbe0cb41cd86eb01a60244237849505ba1a8c11588b9060902463e986010c8a21dc1cd86df0dd6034c28a8887086a0cb420f887d11020244074807b0696054c0ab83990056062a074c6010b6225a40f585c3067219b40e740d383da162c06940918c8a180420f809101d218e40f682dd0e5104060808890820b066c1b441019822087417283ba81f7010c00980070012017c29d82ef15ea007c10e8aa50dbe0de443c40f78bfa007a02fc0430026002402f821d003e03b41778131182203741dc40ed840e039e608844081bb304406e40a7888207ec105828080ef3044177844280bf304417783ba808700240218a19000d010e009805f008600240038097043a007c031864900ee2aac0738e950676029a03bc0090026010c04b821d003e19241ba85050012010c0098097043a018c11c8a52808701dc021800680f7048c096840b111101de003800900be004c03b889100c6194443e87d300f62054053c0a7092a1a8c16e8492814f029c328841f01da08f41ac8cdf190e073a076c0a70ca20f6c20f8a5b02f2024407484350d52077416e855a81d329742c58090819b07ec087407b840e295c43c837302d2041a03bc0090ca2004c06080aa80bf00240038a19000e0024009807b00ee033400f86490bee25441418239047608f41ed805f06ea0cf455585d5023200e445e405f801217dc00380e71d2a16c475c805e81cf2aac4f040cd843a286404bc375012e1f9c0fd83bc812f0dd41dd407780f6004c00380090bee1f4c43e88150ca2254450c8283047208ec11e88790182007c1ed803900be21da01cc373153e0d9c0bf80ad0fce00e202fc01f001217dc2d885c3000e004c1d489690e7a2ab404b81b303ba2fbc3f3805f00ae101c2068077131e2daa04bc3a503b6156a02fc09702ae14dc02f40c1864a08741b9837f077e0b340e6810e8033006408f407b800e033400f80090c9201ec50c801301820022066c013001201ec0038a1901f501ee03d8013000e00240668649110211bc52b8a1901c30bd443c820708f9033600f821d14320a0c224837310f101ee004800700262864103804b003e1924037807b01830dd46cf850480f72ab4443406f821a2032025c325043a0f02021ca190011004e0098007001201bc00f80c1019a01ec328809f098208c4025840710ee010c2d885f712a21bb4379823d0dba1b6c29b80e8809720540f7820f1102012c02140cd8012001c00980c100f60182060c013000e002443d807b8daa1944073406f8012004c003806f018201ec3f78814818301bc0038013103621ec36a88cb0fbe00243008141014f14cc116409d84f624aa037c00700260024037806100f71b540a0864915550186030820e80df0024556838680530954306402592d2104c1828314803b01743944013804a029c0018141000e07bc004806f003e0f1c36a87d310fa004c43b80430b6217dc03d8879194e) (ReplayFast.packedGroup 6 0x2c193802f0b420e2c335887b10ee0e4c6a340278c6e0004004863f0c9e009c0048605000e1b64005802f043e0d3c2d086c10cd612346a384970df610c402384830f1a0ff444d815b11d6225a013c637003b001c02880010282002c01785a10cd6125c68685590daa0072000c00100a223b4011c6d510f900865c48354803b22244b288808003000401780139822029a000c01d005e004c00085d4802703ec3e9400180260004010800500b9008666f8008800b002c29b852b001216c400380210db2014437384830d521e243c6800500561b3c19783310e46008c1ec805b004e27ca011c0090bee001c005802100a20fe4181819d13e6008c0ab40018752004c02080070016002436c802f00ba149c295853700da000430280250c6e18fc6f08589006e03ac08c815300f6220201bc0370abe21e201bc01f182216bc02f80370356157c045402b81be036c0a940058016001c0f6858900c50006020800b00ba14ac29b80070012008436c8051004a18fc6f084830b0e16243c4878d07fa0004181889b02b50006349877d0ede1d9c24180070db200246f0800500021b2c2e38023004f00ac0ac4001800e00041cf8d9d1a8d0006000800700160024094802f0f36099c1838059069a02f40138158800b001c00580090db201440178075047e001411388f280eb001c00485c712121b2c2da81251b26099c1cf834a80db001c00581290db2014419687b7144a01b431581c7024a300406f875280db001c00587b7159e105c17183b6803b002c003802f182201444518021126e0bbc03a88870abe05b4036801d117a2b3c512841704be048c2ac8765051101d6028802f008224fc443855f12e22182036c02f000e149c0d28b1b0c6e0b4a00ec051005e037400e405f982207ec105831d01520a7c08282ce8027014420e800d005e014400981071029004e0098075000e00bc028800b020e01b4010810d040e00bc608800b000e222402f84f500aa025c240406d805e30441d4800b00da001a03ac05100ea209a009c68f005e01440838815000e00bc60883a90016004c036c06d0331004e0178051020e002c003802100ea0434103800b005e001c444807709ea004c19a407581ee002a036c0770d320cd202ecac1000d015e169807d007d0146069800a807f30442cb80ac803b221c0bd8861028230440d881ab0106060c3f2400b803a002c01f8140809f020c3fb400b807e001c00e8147001621ea01fc03f023a00bc6088041003e0b9438983c28017001c00e8147009e00fc017800a809f00fc0208057003d00fe01f801d110e001c01f801d0db2013c00480510e2636ca01fc541007e013c003802f00122c6c322801f0e2616fa01fc04f007e017400f8541000e01b406a8b1a80db15040048815110203cc536403f807e013c017850d003e01760eb8008807f013c004854101a2007c01f81d8809f001c00e8c210281007600e804180123294003401d803a010400f84ff00e205bc1f3802f043e186c004804f019e0fd41e8805d0ac601d42de83cd07c612a425b87d3127a21e42d788ef16ca1fb42748539058a01b203ac5b10bee27cc11c8dff05150176017856310f50106020801d00ba1b5403a8085000e1b64046c4b711120e4c05c407580ea021600384b710fa0d0a03ac00700aa368c2ac8e9b1561017602783828083007436a833f009e12dc1c1401d800e013c017801f043e007420384a90c36010403a838300ba1b54270888910ee0e4c0a4405d8982017203ac61b0952101c017821f09820ffc1c1805d8daa001c00485f70b621b6443b8a450726351c33586790d7618dc37585c303d6143c22e81ce8083007c00e861b09fa12a4003804f09c200bc10f833f008201d436a888910fa017413a884710f22b9c2db85350fba02147618528810b21f400387d3005e078c53d89b1097a11ec1cb88d1024602cc0ab4075803e013c00e8041067e186c27e84a9005e087c46588d700ba031443d405d800e1b6400485b10bee023421583d113e6170c31b863f0c9e1aec3358d470bb61bec111856704220b82020c4fd005e01040b68548808300241ff85f70b62136430d84fd0952101c003802f043e21ec43e8ae700ba01040038009146e322466f81e10c6e120c35d878d0cd6132202ec87901e209dc5c740419d860dec02083f50bba097c1ad8535028a05ec1e7404189fa32d4215857111090076027801f003a01d402e86d50081017600384e10982017203ac6d500ea0d3c27880070db221ec43b8a45072615646a384eb0cd6048c74380f880eb1b54003805509e21b6443d887716522912020c34f0802001c270888910f621dc1c98520803b013c017801f043e010400e808f005e03141a7821f09e209d400386d9005e21ec43e884710f216dc573853500ea1fda00ec00709c2130400e805d8daa222400485f7000e16c436c887b10fa22041fb84450cf202ec064401d80ba001c02a86d909e213b427381230ab215c437d8ab11aea19e436a8095000e1384017800910f621f44408397003a3b0c1bd82ad010a00dc21380a0803b17dc2d88eb903c607840ab8c89003902560038879071a21ea02ec0550b46167c27381028083013c00f805d0bca025404784f100820ab42a384c6812b007c027800700ba09d401780c509c21b64004887b012a100444484f30cd6))) (q (q (ReplayFast.packedGroup 6 0x240038005110e20540f280f30041001e00284d9001221f43e98815110e001c43b40058046000c008811d075221f43e980050012221c005833f02721b64009801f0c9a038c5c68b4116360c0417c81c5074614b429e82950e51004e38980788017000c0088009110e00143e9840710ee002c00f85fb0c9a02ac03586d91a2a19cc0718be50d460e7c1d083010935002e004887d023a01242548713132e014401785ab16ca039401f80b8800b000c00d87d30752002c608801900ae0bbc04a801f10ee345433985fb073e0e741d08879067218dc036800501021fda008c01100260dd402e401380220314015853300260076562801e802700741b980128057019c008401d840e35f2008c02300210066608801b05de02541448271019a1102008c01100b6004e60f86df10f1004601c801300b60044020804706e614a43fb4011807e006c260803700360dcc2608533003a00441548019019a06c403a8d5301110076001853317be00fc00d837310ee1f4c40a8069003a029c03a802b003e075406686370bf60f6c09385930b1e0b5459d841f19c6126436380f5038a1c92034c373012201a203ac01d005618dc23b81bd19c501a6001801b06e62d94155816b091202b201fc0b3007e011c020844c807f0614059845100360dcc03a8189089a1f9c034803f051501d60c2845100360dcc15480ad0646122401fc51b06d5004e009803e80b7008c062403f8006006c17780950b2e00fc0bd816b0911000e3478002805305c409040038046000a00ac02700b5000e04780030012221c2a087d310fa21dc014807500f601f400f8c0f10f22b1400a87a910f500560cf801480f7023c3e9887d10ee000c014809310f6083c03d87a9003d024e256801f0012221c2a08ac5110e019c40a82611129023e00180091842221a042c17b1d8603a41a880fd0fed01f61a7807c80ef0ddc1be8b6480171c4c25482e5004e1b02001c0290006002c03b407d81360ccc052407b81360ccc042407790f6083c43b8095098a21e476183890256175c03e82d3011a03941bb81850a49005e0a083d310f5002e0148003095a007c00b8a570015005e014827900ea04bc60880168007000c0048043806221ea001c00300ee21dc1c28878800700a4001804306e6047424e80a880870dcc03d80b4800700a40218009028221ec10788770fa6000c40a822901dd010e0148043095a01ac00f80d700af09e402940438052010c004814100ee21ec107800308b627bc04a802700e212a4067821f080a0a2a021c02900ae21dc43c887d00120ea403b80430172019a021c6d90fa621f40048887080e205404980431111015e014808f00ad024e25a812d169205245698569073e0fec058878b01ea024c258408f9a2e0124054405780ae01ee0468373058100de03d85548053008c014802d8012027c43d4029804621dc06180c5006e030c0628029005a023a03ac23700e9023e444853314f229fc1e880eb011e18dc0468b3b0dbe21e42db82c106ce0d943d187ed0586019440a4029805200de04e802d90fa02dc2998471081e2b545a584070f1200b401b409d982208d45538878805300a404e80b7910214cc256801f0c9a181c24a86a301fe163204ec0b70876007a014c029016a18dc55540298fa621f426c807700ce17a404e881504ca097c00380c70c6e023459d80290d8e2be2063c09505de0b2c02b8a5e818b002444340c3804602f202ec10b00b902d6004809505de02d40474057982202541778056817b002405dcc71110d02e64438877125221e202dc05b016b155c169407584e601d200ac279046a0052012c025003d02ce1b988fa8153349400f400185d20002053c167000101160228000814317cc00040978372000204ac4690001019e0338000811f114c000408d85620002045c1750001021629f800081070b44000407b95ca000203bc341000101d63488000800f001c05a406d829a0002031c0d90001017e2bf800080bb310c000405b885a000202cc3370001014632c8000808f0924000404184ae000201bc00707c100be32f800080571734000402789760002012c6170001008e3698000803b0f94000401b8c320002005c06b10f100263688000800f16ec0004005854609141654001800e002c6738001000a01440118140800b00940158001000a0cfc0288141003600040048645003e00742fb85b1005618fc31b80070db2002c1938005067e01440a0802f08b607bc75c8d1f004e163c2c9848d16e61b542f78880804f0024005800703de193c31f852b0906329c61f879b0e9e02cc3e48136803b00ac0008005067e01440a0801b0012191400f8005005e0314005802b000e116c0f7800917720004322801f0c9e18fc31b8327005e168400e866b1a8e10c4475847b024622e2002c0370012009c2fb85b1000e000436c800b00a20504017802b000a13841c5808d09ea2c6c62f81b4800b009c01b802b0002001c028814116361b5443b87d30726001433c8d46806f001c000803709c20024327863f004e1b64005802f00560e2c43b87d30726365468f86a9051a0eba01bc009000218fc32280270bee16c400386d9001601440a0802f1d7200ac68f86d510ee0e4c0028129075a0ec4468402b800201441c34027804a0004003800b064e002431b8645003e009c2708001000e) (ReplayFast.packedGroup 5 0x1643d8001804600140058007001a00440018001110217fc10a80ae80230bbc10a848a801b00f4448400b800a001c40a800302e621dc00088810bfe09e400581771111002e13c84e4800f0014003800d1a4a002a006c03d003d002e10a800b0006006468a400b803e000c17280270e260094031800b001a025413e80a1095e0a240438098800f001c0098007003e001400880030002220440a887707ee013423686f90a21004e00186730002220440a8d57025a1f5443b40118002025a003c0051112001c00880050fa60052008c003000a004c44480070db2004410a8b410033003443b839d06e21102008c003000a1b640008055102a2e34008855902be221a009c889000e1f4c00980158006193436c80e316822e3458d82f906020714287857d0ad5004e08e80e6800f007c36c800700261bbc2a080c48027002444383250002004c04b887680271c4c43e892900fe21e2003c003003e00940008055004e017c2e483d10cd6002c009800d0012001a009c6d9102a1bec2ac815f110e09843ad400b8e26014a002c0050002002c0068881102a12541b0803910f2295c1778c110772075450780c480170014005800111021254009864d14ae0704070846e802703b429d89fb0b2621e40ea82350881002e00180050002220424a88770fa621f42fd80bd102a0d8421288890016000c40a8001110212543e9887d0bf6193421c86a307b6107c335866d05b2156462b858d03ba14dc394400b800602f40028001110212542fd800b0c6e023435182550481002e00182ef012a304400080be800b00140068005017a007c001821d00020094192804b019608bc4054005817a002c002801f017a08740008025064a0f0401980cc800b02f40058005017a21dc0018891043a000444085ff102a1f4c43e80c110f202ac196839b191632a431b86550d5201143d687b9091a044c28381ed0e520e641318348800b031426080048017224440a821d0201001e0018001003e0094192809500be009c144855701310016000801f004a0c9404a805f000a01641448035046a01cc0a183ee800b000400f8325012a007c01280148003008c0058009001a000c00382150a06001400d807108c20004014400b8046002a008c0030a821b645a08b8d1636071431d864b01e61e8c0ff400b800e002c0048005110e09e440a87a309ca2222005cac1001200142a08886800f008c003800d000a001c0338071003614ec00883cb001500460038009002213ec03880a301150046002853b003601c403380bb00170074001800d064a08741bf828e800f008c00280070012221c40a853b04c229fc44440078046)) (q (ReplayFast.packedGroup 2 0x1404f8003001e007c00883330012017c1ef80628023002401840038016007c0018007004a087c02f87a704fa0f32001c0010012007c0138025043e017c008800307be018c02183328007001c001809500ca00ec04c828a80230004016400d90fa1f4c3d484b7000d002e000806f000f008c0008009002d) (ReplayFast.packedGroup 1 0x230012000400387d310fa0014001809f00c212dc006809505ae06fc43c80851d8605ec03b808307d2013a001c00b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483662 : (runProg 6 (evenMask 217) (s2483662,get4 s2483662 0) p2483662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h60 h62 h64 h84 h92 h95 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2483662 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3927,(R u1 Z6 1),(R u1 Z6 1)⟩,Z791,Z1813,(R u60 Z2658 60)⟩,⟨⟨Z289,(R Z4022 u26 26),Z289,Z289⟩,(R u84 Z1003 84),(R u37 (R u7 Z1973 7) 37),Z2830⟩,⟨⟨Z470,Z4095,Z470,Z470⟩,Z1198,Z2264,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z629,Z1543,Z2427,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,Z811,Z1853,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z322 71),Z4040,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1053,Z2048,Z2875⟩,⟨⟨Z491,Z4117,Z491,Z491⟩,Z1224,(R u101 Z2311 101),Z3319⟩,⟨Z687,Z1572,Z2478,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3967,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z887 u20 20),(R u101 Z1889 101),Z2760⟩,⟨⟨(R u71 Z362 71),Z4058,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1104,Z2117,Z2911⟩,⟨⟨Z526,Z4139,Z526,Z526⟩,Z1352,(R u62 Z2348 62),Z3386⟩,⟨(R u7 Z722 7),(R (R Z1657 u92 92) u95 95),Z2560,Z3854⟩⟩,⟨⟨⟨Z178,Z4004,Z178,Z178⟩,Z932,(R u37 Z1913 37),Z2792⟩,⟨⟨(R Z410 u137 137),Z4078,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1146 7),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z579,(R (R Z1470 u30 30) u157 157),Z2388,Z3488⟩,⟨Z769,Z1735,(R (R Z2620 u59 59) u179 179),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3931,(R u1 Z17 1),(R u1 Z17 1)⟩,Z797,Z1819,Z2674⟩,⟨⟨(R Z296 u69 69),(R Z4026 u26 26),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z1999 71) 101),Z2837⟩,⟨⟨Z477,Z4103,Z477,Z477⟩,(R Z1205 u20 20),(R Z2273 u124 124),(R (R Z3262 u95 95) u123 123)⟩,⟨Z641,Z1555,Z2439,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3952,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z823 1),Z1864,(R u37 Z2714 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4044,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1060,Z2054,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z499,Z4121,Z499,Z499⟩,Z1228,Z2330,Z3324⟩,⟨Z700,Z1606,Z2484,Z3749⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3971,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z894 84),(R u101 Z1895 101),Z2766⟩,⟨⟨(R u71 Z366 71),Z4064,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1123,Z2135,(R u57 Z2926 57)⟩,⟨⟨Z540,Z4143,Z540,Z540⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2359,Z3415⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1677 1) 37),(R (R Z2566 u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4008,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z942 u20 20),(R u101 Z1934 101),(R Z2804 u126 126)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4083,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1161 71),(R Z2218 u105 105),(R u62 Z3166 62)⟩,⟨(R Z593 u92 92),(R (R Z1497 u95 95) u125 125),Z2401,Z3500⟩,⟨Z774,Z1754,(R (R Z2642 u113 113) u123 123),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3939,(R u65 Z22 65),(R u65 Z22 65)⟩,Z801,Z1831,(R u84 Z2680 84)⟩,⟨⟨(R u7 Z306 7),(R Z4030 u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u84 Z1022 84) u92 92),Z2025,Z2850⟩,⟨⟨Z481,Z4107,Z481,Z481⟩,(R u84 Z1213 84),(R u37 Z2281 37),Z3300⟩,⟨Z652,Z1559,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3956,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),Z1868,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z339 7),Z4050,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,Z2059,Z2895⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,(R u57 Z1251 57),(R u62 Z2339 62),Z3351⟩,⟨Z704,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z903 84),(R u101 Z1901 101),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z370 71),Z4068,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1127,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z547,Z4149,Z547,Z547⟩,(R (R (R Z1388 u89 89) u92 92) u95 95),Z2370,Z3427⟩,⟨(R u71 Z746 71),Z1712,Z2600,Z3902⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4012,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z948 84),(R u101 Z1938 101),Z2810⟩,⟨⟨Z447,Z4087,Z447,Z447⟩,(R u71 Z1174 71),Z2250,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R Z597 u92 92),Z1528,Z2409,Z3519⟩,⟨Z778,Z1761,(R (R Z2646 u113 113) u123 123),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,Z805,(R (R Z1842 u44 44) u164 164),(R u84 Z2689 84)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4036,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1047 u5 5),Z2031,Z2859⟩,⟨⟨Z485,Z4113,Z485,Z485⟩,(R u84 Z1220 84),(R u37 Z2290 37),(R (R Z3313 u124 124) u126 126)⟩,⟨Z679,Z1564,Z2467,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3963,(R u65 Z67 65),(R u65 Z67 65)⟩,Z864,(R u37 Z1879 37),Z2754⟩,⟨⟨(R u7 Z343 7),Z4054,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1098 u30 30) u150 150),(R u57 Z2074 57),Z2907⟩,⟨⟨Z520,Z4133,Z520,Z520⟩,(R u122 Z1333 122),Z2344,Z3380⟩,⟨(R u7 Z713 7),(R (R Z1653 u92 92) u95 95),(R u57 Z2503 57),Z3820⟩⟩,⟨⟨⟨Z152,Z4000,Z152,Z152⟩,Z907,(R u37 Z1907 37),Z2780⟩,⟨⟨(R u1 Z395 1),Z4072,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1135 7),Z2170,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4157,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2382,Z3469⟩,⟨Z761,Z1728,(R (R Z2615 u59 59) u179 179),Z3906⟩⟩,⟨⟨⟨Z284,(R Z4018 u26 26),Z284,Z284⟩,Z958,Z1957,Z2817⟩,⟨⟨(R Z461 u26 26),Z4091,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1186,Z2256,Z3231⟩,⟨Z609,Z1534,Z2418,Z3548⟩,⟨Z785,Z1787,Z2650,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3928,(R u1 Z7 1),(R u1 Z7 1)⟩,Z794,Z1814,Z2659⟩,⟨⟨Z290,(R Z4023 u26 26),Z290,Z290⟩,(R u84 Z1006 84),(R u37 (R u7 Z1974 7) 37),Z2832⟩,⟨⟨Z472,Z4096,Z472,Z472⟩,Z1202,Z2267,(R (R Z3258 u123 123) u125 125)⟩,⟨Z631,(R Z1550 u126 126),Z2432,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3949,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z814 1),Z1854,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z327 71),Z4041,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1054,Z2051,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,(R u84 Z1225 84),(R u101 Z2317 101),Z3321⟩,⟨Z689,Z1574,Z2480,Z3701⟩⟩,⟨⟨⟨Z87,Z3968,Z87,Z87⟩,(R (R Z890 u20 20) u26 26),(R u101 Z1890 101),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z363 71),Z4059,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1109,Z2122,(R u57 Z2923 57)⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,Z1353,(R u62 Z2349 62),Z3388⟩,⟨(R u7 Z723 7),(R Z1658 u92 92),(R (R Z2562 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4005,(R u84 Z179 84),(R u84 Z179 84)⟩,Z935,(R u37 Z1914 37),Z2795⟩,⟨⟨(R u65 Z415 65),Z4079,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z581,(R Z1473 u157 157),Z2389,Z3491⟩,⟨Z770,Z1749,Z2630,Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z798,Z1821,Z2676⟩,⟨⟨(R Z298 u69 69),(R Z4027 u26 26),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1019 84),(R u101 (R u71 Z2000 71) 101),Z2839⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,(R u84 Z1209 84),(R Z2275 u124 124),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z644,Z1556,Z2450,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3953,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z825 1),Z1865,(R u37 Z2716 37)⟩,⟨⟨Z334,Z4045,Z334,Z334⟩,Z1064,Z2055,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z500,Z4122,Z500,Z500⟩,Z1232,(R u62 Z2332 62),Z3325⟩,⟨Z701,Z1614,Z2485,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z895,(R u101 Z1896 101),(R u62 Z2767 62)⟩,⟨⟨(R u71 Z367 71),Z4065,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1124,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2362,Z3417⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),(R (R Z2567 u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4009,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z944 84),(R u101 Z1935 101),Z2806⟩,⟨⟨Z440,Z4084,Z440,Z440⟩,(R u71 Z1165 71),(R (R Z2219 u105 105) u123 123),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z594,(R (R Z1498 u89 89) u125 125),Z2404,Z3501⟩,⟨Z775,Z1756,(R Z2643 u113 113),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3941,(R u65 Z23 65),(R u65 Z23 65)⟩,Z802,Z1834,(R u84 Z2683 84)⟩,⟨⟨(R u7 Z311 7),(R Z4033 u26 26),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1023,Z2026,Z2855⟩,⟨⟨Z482,Z4108,Z482,Z482⟩,(R u84 Z1215 84),(R u37 Z2284 37),Z3310⟩,⟨(R (R Z673 u30 30) u142 142),Z1560,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3959,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),Z1869,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z340 7),Z4051,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1080,Z2061,Z2896⟩,⟨⟨Z514,Z4130,Z514,Z514⟩,(R u57 Z1253 57),(R u62 Z2341 62),Z3352⟩,⟨Z705,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z904 84),(R u101 (R Z1904 u69 69) 101),Z2772⟩,⟨⟨Z386,Z4069,Z386,Z386⟩,Z1128,(R u122 Z2160 122),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4152,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),Z2373,Z3445⟩,⟨(R u71 Z749 71),Z1724,Z2606,(R Z3903 u26 26)⟩⟩,⟨⟨⟨Z189,Z4013,Z189,Z189⟩,(R u84 Z950 84),(R u101 Z1939 101),Z2811⟩,⟨⟨Z453,Z4088,Z453,Z453⟩,(R Z1177 u95 95),Z2251,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z598 u92 92),Z1529,Z2411,Z3524⟩,⟨Z779,Z1763,Z2647,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3945,(R u65 Z32 65),(R u65 Z32 65)⟩,Z806,(R (R Z1843 u44 44) u164 164),(R u84 Z2692 84)⟩,⟨⟨(R u71 Z319 71),Z4037,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1049 u5 5),Z2033,Z2862⟩,⟨⟨Z486,Z4114,Z486,Z486⟩,(R u84 Z1221 84),(R u37 Z2294 37),(R (R Z3316 u124 124) u126 126)⟩,⟨Z680,Z1565,Z2468,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3964,(R u65 Z68 65),(R u65 Z68 65)⟩,Z871,(R u37 Z1880 37),(R u62 Z2755 62)⟩,⟨⟨(R u7 Z344 7),Z4055,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1100 u30 30) u150 150),(R u57 Z2076 57),Z2908⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,(R u122 Z1334 122),(R u62 Z2345 62),Z3382⟩,⟨(R u7 Z714 7),(R (R Z1654 u92 92) u95 95),Z2541,Z3823⟩⟩,⟨⟨⟨Z156,Z4001,Z156,Z156⟩,Z908,(R u37 Z1908 37),Z2783⟩,⟨⟨(R u1 Z396 1),Z4073,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1137 7),Z2185,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z573,Z4158,Z573,Z573⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2383,Z3470⟩,⟨Z764,Z1729,(R (R Z2616 u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨Z285,(R Z4019 u26 26),Z285,Z285⟩,Z969,Z1958,Z2821⟩,⟨⟨(R Z465 u26 26),Z4092,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1191,Z2258,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z621 u5 5),Z1537,Z2420,Z3550⟩,⟨Z787,Z1788,(R u60 Z2652 60),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3929,(R u1 Z15 1),(R u1 Z15 1)⟩,Z795,Z1817,(R u60 Z2661 60)⟩,⟨⟨Z293,(R Z4024 u26 26),Z293,Z293⟩,(R u84 Z1008 84),(R u101 (R u71 Z1988 71) 101),Z2833⟩,⟨⟨Z473,Z4101,Z473,Z473⟩,(R Z1203 u20 20),(R Z2270 u124 124),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z635,(R Z1551 u126 126),Z2435,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z817 1),Z1855,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1056,Z2052,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z496,Z4119,Z496,Z496⟩,(R u84 Z1226 84),(R (R Z2325 u105 105) u125 125),Z3322⟩,⟨Z696,Z1577,Z2482,Z3703⟩⟩,⟨⟨⟨Z88,Z3969,Z88,Z88⟩,(R u84 Z891 84),(R u101 Z1891 101),(R u62 Z2764 62)⟩,⟨⟨(R u71 Z364 71),Z4060,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1110,Z2124,(R u57 Z2924 57)⟩,⟨⟨Z535,Z4141,Z535,Z535⟩,Z1355,Z2351,Z3390⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2563 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4006,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z938 u20 20),(R u101 Z1932 101),Z2798⟩,⟨⟨(R u65 Z418 65),Z4080,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),Z2203,(R u57 Z3123 57)⟩,⟨Z583,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2392,Z3495⟩,⟨Z771,Z1750,Z2639,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3937,(R u65 Z19 65),(R u65 Z19 65)⟩,Z799,Z1822,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z303 7),(R Z4028 u26 26),(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R u84 Z1020 84) u92 92),Z2011,Z2841⟩,⟨⟨Z479,Z4105,Z479,Z479⟩,Z1210,Z2276,Z3298⟩,⟨(R Z647 u69 69),Z1557,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z827 1),Z1866,(R Z2722 u181 181)⟩,⟨⟨(R u7 Z335 7),Z4046,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1072 u69 69),Z2056,Z2890⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,(R u57 Z1248 57),(R u62 Z2335 62),Z3327⟩,⟨Z702,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2486,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z901 84),(R u101 Z1898 101),(R u62 Z2768 62)⟩,⟨⟨(R u71 Z368 71),Z4066,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1125,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z545,Z4147,Z545,Z545⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2366,Z3424⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),(R Z2590 u113 113),Z3898⟩⟩,⟨⟨⟨Z185,Z4010,Z185,Z185⟩,(R u84 Z945 84),(R u101 Z1936 101),Z2807⟩,⟨⟨Z441,Z4085,Z441,Z441⟩,(R u71 Z1167 71),(R (R Z2220 u105 105) u123 123),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z595 u92 92),(R (R (R Z1499 u89 89) u95 95) u125 125),Z2406,Z3505⟩,⟨Z776,Z1759,(R (R Z2644 u113 113) u123 123),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3942 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,Z803,(R (R Z1839 u44 44) u164 164),Z2685⟩,⟨⟨(R u7 Z315 7),Z4034,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1032,Z2028,Z2856⟩,⟨⟨Z483,Z4109,Z483,Z483⟩,Z1217,(R u37 Z2285 37),(R (R Z3311 u124 124) u126 126)⟩,⟨(R Z674 u142 142),Z1562,Z2463,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3961,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),Z1870,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z341 7),Z4052,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1083,(R u57 Z2067 57),Z2902⟩,⟨⟨Z515,Z4131,Z515,Z515⟩,(R u57 Z1254 57),Z2342,Z3359⟩,⟨(R u7 Z707 7),Z1647,(R u57 Z2497 57),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3979,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z905 84),Z1905,(R u62 Z2773 62)⟩,⟨⟨Z387,Z4070,Z387,Z387⟩,Z1129,Z2161,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4153,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),(R Z2376 u126 126),Z3446⟩,⟨Z758,Z1726,Z2610,(R Z3904 u26 26)⟩⟩,⟨⟨⟨Z247,Z4016,Z247,Z247⟩,(R u84 Z952 84),(R u101 Z1940 101),Z2813⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,Z1182,Z2253,Z3211⟩,⟨Z599,Z1531,Z2414,Z3525⟩,⟨Z780,Z1765,Z2648,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3946,(R u65 Z33 65),(R u65 Z33 65)⟩,Z808,(R (R Z1844 u44 44) u164 164),(R Z2694 u124 124)⟩,⟨⟨(R u71 Z320 71),Z4038,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1050,Z2034,Z2863⟩,⟨⟨Z488,Z4115,Z488,Z488⟩,Z1222,(R Z2299 u173 173),Z3317⟩,⟨Z683,Z1566,Z2470,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3965,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,(R u37 Z1885 37),Z2757⟩,⟨⟨(R Z360 u136 136),Z4056,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1101 u30 30) u150 150),(R u57 Z2080 57),Z2909⟩,⟨⟨Z523,Z4135,Z523,Z523⟩,(R (R Z1335 u89 89) u92 92),(R u62 Z2346 62),Z3384⟩,⟨(R u7 Z716 7),(R (R Z1655 u92 92) u95 95),Z2547,Z3824⟩⟩,⟨⟨⟨Z159,Z4002,Z159,Z159⟩,Z915,(R u37 Z1910 37),Z2786⟩,⟨⟨(R u1 Z398 1),Z4074,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1139 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z574,Z4161,Z574,Z574⟩,Z1447,Z2385,Z3471⟩,⟨Z765,Z1732,(R (R Z2618 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨Z287,(R Z4020 u26 26),Z287,Z287⟩,(R u84 Z997 84),(R u37 (R u7 Z1962 7) 37),Z2824⟩,⟨⟨Z467,Z4093,Z467,Z467⟩,Z1196,Z2260,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z625 u5 5),Z1538,Z2421,Z3551⟩,⟨Z788,Z1791,Z2653,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3930,(R u1 Z16 1),(R u1 Z16 1)⟩,Z796,Z1818,(R u60 Z2664 60)⟩,⟨⟨(R Z295 u69 69),(R Z4025 u26 26),(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1997 71) 101),Z2834⟩,⟨⟨Z476,Z4102,Z476,Z476⟩,(R Z1204 u20 20),(R Z2272 u124 124),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z637,Z1554,Z2437,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3951,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z819 1),Z1861,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z330 71),Z4043,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,Z2053,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,(R u84 Z1227 84),Z2329,Z3323⟩,⟨Z699,Z1579,Z2483,Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z892 84),(R u101 Z1892 101),Z2765⟩,⟨⟨(R u71 Z365 71),Z4061,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1112,Z2126,(R u57 Z2925 57)⟩,⟨⟨Z538,Z4142,Z538,Z538⟩,Z1358,Z2356,Z3413⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1672 1) 37),(R (R Z2565 u58 58) u178 178),Z3895⟩⟩,⟨⟨⟨Z182,Z4007,Z182,Z182⟩,(R Z940 u20 20),(R u101 Z1933 101),(R Z2800 u126 126)⟩,⟨⟨(R u65 Z424 65),Z4082,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R (R Z2217 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨Z590,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2394,Z3496⟩,⟨Z772,Z1753,(R (R Z2641 u113 113) u123 123),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3938,(R u65 Z21 65),(R u65 Z21 65)⟩,Z800,Z1830,Z2679⟩,⟨⟨(R u7 Z305 7),(R Z4029 u26 26),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R u84 Z1021 84) u92 92),Z2022,Z2843⟩,⟨⟨Z480,Z4106,Z480,Z480⟩,Z1212,(R u37 Z2278 37),Z3299⟩,⟨(R Z651 u69 69),Z1558,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z833 u145 145),Z1867,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z336 7),Z4049,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1075 u69 69),Z2057,Z2894⟩,⟨⟨Z509,Z4124,Z509,Z509⟩,(R u57 Z1250 57),Z2336,Z3328⟩,⟨Z703,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2487,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3974,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z902 84),(R u101 Z1899 101),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z369 71),Z4067,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1126,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2368,Z3425⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),Z2594,Z3901⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4011,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z947 84),(R u101 Z1937 101),Z2808⟩,⟨⟨Z444,Z4086,Z444,Z444⟩,(R u71 Z1171 71),(R (R Z2222 u105 105) u123 123),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z596 u92 92),Z1527,Z2408,Z3506⟩,⟨Z777,Z1760,(R Z2645 u123 123),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,Z804,(R (R Z1840 u44 44) u164 164),(R u84 Z2686 84)⟩,⟨⟨(R u7 Z316 7),Z4035,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1046 u5 5),Z2029,Z2858⟩,⟨⟨Z484,Z4110,Z484,Z484⟩,(R u84 Z1219 84),(R u37 Z2287 37),(R (R Z3312 u124 124) u126 126)⟩,⟨(R (R Z675 u30 30) u142 142),Z1563,Z2464,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3962 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z859 u89 89) u113 113),(R u37 Z1873 37),Z2753⟩,⟨⟨(R u7 Z342 7),Z4053,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1089,(R u57 Z2070 57),Z2906⟩,⟨⟨Z519,Z4132,Z519,Z519⟩,Z1331,(R u62 Z2343 62),Z3372⟩,⟨(R u7 Z710 7),Z1652,(R u57 Z2499 57),Z3816⟩⟩,⟨⟨⟨Z141,(R Z3999 u26 26),Z141,Z141⟩,(R u84 Z906 84),(R u37 Z1906 37),Z2776⟩,⟨⟨(R u1 Z389 1),Z4071,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1132 7),(R Z2165 u105 105),(R (R (R u122 Z2998 122) u124 124) u126 126)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4154,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2380 u126 126),Z3449⟩,⟨Z759,Z1727,Z2613,Z3905⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4017 u26 26),(R Z269 u5 5),(R Z269 u5 5)⟩,Z954,(R u101 Z1941 101),Z2815⟩,⟨⟨Z458,Z4090,Z458,Z458⟩,Z1184,Z2254,Z3226⟩,⟨Z605,Z1532,Z2415,Z3545⟩,⟨Z782,Z1773,(R u60 Z2649 60),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z809,Z1852,Z2700⟩,⟨⟨(R u71 Z321 71),Z4039,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1051,Z2035,Z2872⟩,⟨⟨Z490,Z4116,Z490,Z490⟩,Z1223,(R u101 Z2304 101),Z3318⟩,⟨Z685,Z1571,Z2471,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3966,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z885 u20 20) u26 26),(R u37 (R Z1888 u5 5) 37),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z361 71),Z4057,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1102 u30 30) u150 150),Z2086,Z2910⟩,⟨⟨Z525,Z4136,Z525,Z525⟩,Z1341,Z2347,Z3385⟩,⟨(R u7 Z720 7),(R Z1656 u95 95),Z2553,Z3825⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4003,(R Z164 u20 20),(R Z164 u20 20)⟩,Z917,(R u37 Z1911 37),Z2791⟩,⟨⟨(R u1 Z402 1),Z4075,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1143 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z576,Z4164,Z576,Z576⟩,(R (R Z1469 u30 30) u157 157),Z2386,Z3472⟩,⟨Z768,Z1734,(R (R Z2619 u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨Z288,(R Z4021 u26 26),Z288,Z288⟩,(R u84 Z1000 84),(R u37 (R u7 Z1971 7) 37),Z2829⟩,⟨⟨Z469,Z4094,Z469,Z469⟩,Z1197,Z2262,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z628,Z1540,Z2424,Z3608⟩,⟨Z790,Z1799,(R u60 Z2655 60),Z3926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483662 ok2483662)
