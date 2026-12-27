import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2468860 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15302516836) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 13758931085) (lf 1040503)) (node (lf 918828891648401540) (lf 1369129474381430800) (lf 123159866572952) (lf 1157564759124213952)) (node (lf 13745439023113) (lf 137451705614506) (lf 486445941139456068) (lf 3178845)) (node (lf 53330676293649) (lf 1613893) (lf 15906726061) (lf 13087604776))) (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 12396576851988690042896) (lf 8389615707)) (node (lf 1187857) (lf 12953460881) (lf 1826911) (lf 3211535)) (node (lf 87421711769747) (lf 69823216672815) (lf 61029808365607) (lf 10201653272)) (node (lf 123708011454609) (lf 12027736546106405347394) (lf 69826438291503) (lf 15302230116))) (node (node (lf 1630343) (lf 15772016811) (lf 1794259) (lf 8389501021)) (node (lf 1543675923) (lf 1499191) (lf 1843297) (lf 3326247)) (node (lf 10738704538) (lf 17114325167) (lf 57731273498697) (lf 17046757502)) (node (lf 6778298403) (lf 8560262142083443769540) (lf 15906709681) (lf 13893107776))) (node (node (lf 92919001391241) (lf 4228243495) (lf 4353854988144777674774) (lf 9445881521099734106334)) (node (lf 30238650343447) (lf 9076653869361651925158) (lf 6913040483) (lf 3211591)) (node (lf 14966595743) (lf 141300197630113) (lf 15638012073) (lf 105563585773596)) (node (lf 30239321546787) (lf 1925325) (lf 811091) (lf 15436636262)))) (node (node (node (node (lf 548883) (lf 16913129596) (lf 548883) (lf 548883)) (lf 8486322024707295297670) (lf 663631) (lf 8523800679)) (node (lf 647215) (lf 106114751783081) (lf 4501428942933745877018) (lf 3227907)) (node (lf 396334361072533512) (lf 1126004372394033306) (lf 486445941139210276) (lf 3277151)) (node (lf 106113677910173) (lf 11953940561512599404548) (lf 16980484325) (lf 11274993704))) (node (node (node (lf 2483200005) (lf 139653412798566) (lf 2483200005) (lf 2483200005)) (lf 128105521160357) (lf 15101206733) (lf 16980599019)) (node (lf 3288604689) (lf 417811) (lf 69825498701911) (lf 3326223)) (node (lf 120407060603027) (lf 12953575607) (lf 4353900032388126785574) (lf 12214919222)) (node (lf 1335331) (lf 1646665) (lf 17114718443) (lf 105565330604086))) (node (node (lf 40134925950981) (lf 130303739125925) (lf 14497235140) (lf 17181942010)) (node (lf 10403111059) (lf 279253416822489110) (lf 436900847076180000) (lf 3326257)) (node (lf 1302559) (lf 9371810785588483047582) (lf 57731273269289) (lf 100065759117336)) (node (lf 6778298373) (lf 8560262142083443769480) (lf 1153052362330144976) (lf 126456722931776))) (node (node (lf 6198790635083801870468) (lf 12819243183) (lf 53332287348761) (lf 9445881518900173848766)) (node (lf 47832447049751) (lf 9076653868811560468630) (lf 6913024035) (lf 3162443)) (node (lf 12819095703) (lf 1153027620231053472) (lf 7449960547) (lf 10469629980)) (node (lf 56628540137507) (lf 1925339) (lf 2056439) (lf 13422420040)))) (node (node (node (node (lf 1335429) (lf 15301640278) (lf 1335429) (lf 1335429)) (lf 468396903785332744) (lf 1712335) (lf 7986798647)) (node (lf 1433745) (lf 97318390276241) (lf 16846119067) (lf 3293443)) (node (lf 119309428072601) (lf 1024029) (lf 1062977070778040484) (lf 3211631)) (node (lf 88521223381137) (lf 13490495621) (lf 16980484269) (lf 12886310976))) (node (node (lf 13221568645) (lf 8560118005452542083208) (lf 14027399313) (lf 17114816731)) (node (lf 10805715085) (lf 12282388643) (lf 69825364418591) (lf 3227927)) (node (lf 14698111123) (lf 106115691372719) (lf 9076870068535266394310) (lf 13422878792)) (node (lf 15235063971) (lf 3837319128084159971396) (lf 17114718383) (lf 13893025846))) (node (node (lf 40134926082057) (lf 1062946280693907620) (lf 1769668) (lf 69827243663423)) (node (lf 1677893651) (lf 531458844581478422) (lf 123710025179297) (lf 3244351)) (node (lf 2080595991) (lf 35738356162593) (lf 15638257893) (lf 10201194520)) (node (lf 95119098552453) (lf 745551) (lf 1153052362061512880) (lf 1695811))) (node (node (lf 95117487743109) (lf 12819226791) (lf 6510288969) (lf 141304359002305)) (node (lf 87421443301523) (lf 106115288604825) (lf 15772475619) (lf 3293515)) (node (lf 35736342749209) (lf 565315) (lf 16040943787) (lf 125354795368476)) (node (lf 10847144912193109418018) (lf 6241787981) (lf 2056419) (lf 125357748158536)))) (node (node (node (node (lf 1335443) (lf 125359358771296) (lf 1335443) (lf 1335443)) (lf 128104447402149) (lf 1712209) (lf 16577781943)) (node (lf 1433759) (lf 11879686289) (lf 68725987057741) (lf 3211529)) (node (lf 972878684850667656) (lf 35738356211743) (lf 1892455) (lf 3342703)) (node (lf 123705863938193) (lf 8412634141899923931268) (lf 139104127393965) (lf 1409103))) (node (node (lf 882795696314450053) (lf 11745468587) (lf 6107619411) (lf 2072701)) (node (lf 14027071633) (lf 417829) (lf 140202833862815) (lf 3178785)) (node (lf 2214830101) (lf 140200686117023) (lf 9076870068535266164902) (lf 15033491552)) (node (lf 8338730055520019054755) (lf 119310502125765) (lf 16040960233) (lf 12885450816))) (node (node (lf 92918464454789) (lf 1062946280693858444) (lf 52232641372183) (lf 572024230804963390)) (node (lf 10182728842672787832836) (lf 100617327796375) (lf 1153045214564843680) (lf 3178821)) (node (lf 3468267126628559306774) (lf 141300197744801) (lf 128108608430249) (lf 138548666662936)) (node (lf 774711505958748292) (lf 12175328519692063703106) (lf 974899) (lf 1597526))) (node (node (lf 112710479093893) (lf 1450033) (lf 15101272265) (lf 17249050849)) (node (lf 711652314142883974) (lf 12819194011) (lf 57731139264549) (lf 3342673)) (node (lf 53330676293661) (lf 1614019) (lf 68726792429645) (lf 11544100904)) (node (lf 100617059377319) (lf 7315628109) (lf 1859763) (lf 704591))))) (node (node (node (node (node (lf 286725) (lf 15435874383) (lf 286725) (lf 286725)) (lf 6715398561535624495238) (lf 15906480269) (lf 974951)) (node (lf 253969) (lf 97318524526761) (lf 1794139) (lf 3162371)) (node (lf 396334361072549908) (lf 137451705614490) (lf 486445941139456036) (lf 3195229)) (node (lf 87045020344130017658339344) (lf 55530505183301) (lf 139104127639781) (lf 109962437656616))) (node (node (node (lf 1409359877) (lf 138553766936676) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 123709085556937) (lf 8523833451)) (node (lf 2214731785) (lf 1466419) (lf 53332690034775) (lf 3244303)) (node (lf 10671595675) (lf 69823216672799) (lf 61029808136231) (lf 10470088732)) (node (lf 8264866511433774596240) (lf 12027736550504854511682) (lf 13503516619794991923246) (lf 15436447846))) (node (node (lf 1122313) (lf 15771984035) (lf 1728659) (lf 68727664902236)) (node (lf 5570207763) (lf 34638307680295) (lf 53332690051105) (lf 3195179)) (node (lf 87971467575436) (lf 17114325151) (lf 57731273498665) (lf 85772107743256)) (node (lf 2751766533) (lf 7969930299079227113608) (lf 17248919729) (lf 12885606464))) (node (node (lf 110511187435657) (lf 7449468967) (lf 1777753) (lf 9445881521099734106302)) (node (lf 47830836387863) (lf 9076653869361651925142) (lf 7181475939) (lf 3227975)) (node (lf 10671579287) (lf 869299194036617376) (lf 1049465172316979368) (lf 10469531676)) (node (lf 56627600613411) (lf 1794255) (lf 811059) (lf 16912449603)))) (node (node (node (node (lf 1161964990027153412) (lf 17046683727) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1384489) (lf 647239) (lf 8523800663)) (node (lf 1216014783430770704) (lf 11879702697) (lf 14967070931) (lf 3252619)) (node (lf 88520954929289) (lf 532509) (lf 128108474179749) (lf 3318163)) (node (lf 123705863954589) (lf 13758963909) (lf 15906676941) (lf 126455112319016))) (node (node (node (lf 4630683653) (lf 139654889193596) (lf 4630683653) (lf 4630683653)) (lf 6789194545579406164104) (lf 14027432081) (lf 16980599003)) (node (lf 5436088337) (lf 3691405347) (lf 53332690001951) (lf 3178773)) (node (lf 14698127515) (lf 12953575599) (lf 4353927054535982366758) (lf 12886007872)) (node (lf 3615787041520735256611) (lf 44535120453701) (lf 16040943791) (lf 12214362166))) (node (node (lf 22541666230281) (lf 130303739125901) (lf 1769682) (lf 16980590828)) (node (lf 12013723795) (lf 531458844581576742) (lf 436900846807679008) (lf 3309885)) (node (lf 2214846487) (lf 1581121) (lf 7047258185) (lf 105563317338136)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 1153052362330144944) (lf 138551351017536))) (node (node (lf 7379382255801213173892) (lf 11745452199) (lf 5973401673) (lf 9408965512754617893054)) (node (lf 10256632915856673923090) (lf 106115288719529) (lf 15504023779) (lf 3195211)) (node (lf 14966841503) (lf 9445602264933327044768) (lf 7449960491) (lf 13892812828)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 2023651) (lf 13893173320)))) (node (node (node (node (lf 1597573) (lf 15435874390) (lf 1597573) (lf 1597573)) (lf 468400752277372936) (lf 1695943) (lf 7986667575)) (node (lf 1695889) (lf 11879686313) (lf 1126021967331868826) (lf 3326211)) (node (lf 828750302635278472) (lf 173731159212060) (lf 1044961022799544484) (lf 3244399)) (node (lf 106113677893785) (lf 15369609413) (lf 15906480301) (lf 1409091))) (node (node (lf 11074117765) (lf 8560118009301034123400) (lf 15101206673) (lf 2089211)) (node (lf 14026940557) (lf 12282388627) (lf 105785658223678075989245982) (lf 3277079)) (node (lf 981871590655615122) (lf 106115691372703) (lf 9076870068535266394278) (lf 1105999)) (node (lf 11476983971) (lf 3837319124235667931144) (lf 140203773485287) (lf 12214517814))) (node (node (lf 9740061028098951421956) (lf 8707655931444491223180) (lf 52232641470535) (lf 69826438225983)) (node (lf 15944596496389) (lf 101717107957927) (lf 123710025113761) (lf 3277119)) (node (lf 6375596059) (lf 35738289045536) (lf 128108608659625) (lf 13892780056)) (node (lf 125905692598437) (lf 876623) (lf 1153051262549885104) (lf 1597519))) (node (node (lf 95118293082253) (lf 16040452263) (lf 53332287234073) (lf 17249067233)) (node (lf 100615582834835) (lf 105565532897432) (lf 15504007331) (lf 3342667)) (node (lf 53328528793625) (lf 581699) (lf 9224444023324234498218) (lf 126454307012636)) (node (lf 96218610196643) (lf 7315529805) (lf 2056403) (lf 126457259802696)))) (node (node (node (node (lf 1597587) (lf 126458870415456) (lf 1597587) (lf 1597587)) (lf 101716705222823) (lf 53331750395977) (lf 2056315)) (node (lf 1695903) (lf 106114751733905) (lf 68725987057693) (lf 3227913)) (node (lf 7969822190145161576584) (lf 69823350956087) (lf 61029942616135) (lf 3252619)) (node (lf 123708011454621) (lf 1630279) (lf 9298226494919463764140) (lf 1695916))) (node (node (lf 1122439) (lf 11611234467) (lf 5839151123) (lf 68727732019293)) (node (lf 14027202705) (lf 417813) (lf 1008928926708908190) (lf 3211559)) (node (lf 6241361941) (lf 12819292335) (lf 9076870067985174806694) (lf 15301927012)) (node (lf 1351717) (lf 128107668906183) (lf 17248936145) (lf 13087801408))) (node (node (lf 92919001325701) (lf 3288719399) (lf 4353854988144777773126) (lf 572024230268092478)) (node (lf 1237015) (lf 105015642742935) (lf 9445746397715736690848) (lf 3227973)) (node (lf 10805829787) (lf 106115288670369) (lf 15638241481) (lf 92369446043676)) (node (lf 1026913085091496068) (lf 1695949) (lf 1007715) (lf 15033983072))) (node (node (lf 112711552835717) (lf 35737416622121) (lf 15101272217) (lf 17249050817)) (node (lf 819742003734659206) (lf 12013887643) (lf 59930162520101) (lf 3227987)) (node (lf 35736342700049) (lf 1630403) (lf 1639370194860933196) (lf 100066832859176)) (node (lf 127005338443943) (lf 14027432133) (lf 1728691) (lf 1695830))))) (node (node (node (node (node (lf 548869) (lf 15436734566) (lf 548869) (lf 548869)) (lf 8486285992611741450374) (lf 1062963875027648652) (lf 974935)) (node (lf 647185) (lf 106114751783085) (lf 6376104027) (lf 3187075)) (node (lf 396330512580509704) (lf 137451705548954) (lf 468429893160960036) (lf 3244381)) (node (lf 87046201075363972919820304) (lf 55530236715013) (lf 130307900350637) (lf 11274936360))) (node (node (node (lf 2483101701) (lf 139653278580836) (lf 2483101701) (lf 2483101701)) (lf 128104984289445) (lf 14027432137) (lf 8523833435)) (node (lf 3288473609) (lf 450611) (lf 69825498701915) (lf 3260687)) (node (lf 120407194837147) (lf 11732417495893667069982) (lf 4353927054535982596166) (lf 11275395112)) (node (lf 8265006124671624773776) (lf 927851487757353094) (lf 13503584176538449985582) (lf 16912842876))) (node (node (lf 22541666164741) (lf 1053937981860438178) (lf 14698569875) (lf 140754468946156)) (node (lf 5570224147) (lf 34638307680279) (lf 53332689952801) (lf 3178801)) (node (lf 10537353356) (lf 140200551833775) (lf 7047274569) (lf 92369177608216)) (node (lf 6778331173) (lf 8560226109437932765320) (lf 17248886961) (lf 123158187999296))) (node (node (lf 110512261177481) (lf 7449600047) (lf 53332287348809) (lf 9445881521099733975230)) (node (lf 47832447000599) (lf 9076626847213796245654) (lf 6778806307) (lf 3260743)) (node (lf 12819095707) (lf 1153027620231119024) (lf 7449976939) (lf 13087506460)) (node (lf 30239724216359) (lf 1925327) (lf 679987) (lf 16913031292)))) (node (node (node (node (lf 1106053) (lf 17047347326) (lf 1106053) (lf 1106053)) (lf 216195324652584968) (lf 778319) (lf 8523800631)) (node (lf 1187975) (lf 12953460911) (lf 14967070875) (lf 3260675)) (node (lf 119307817394327) (lf 1024065) (lf 130307497435301) (lf 3309933)) (node (lf 106113677910169) (lf 125907840344261) (lf 15906676909) (lf 138549740404776))) (node (node (lf 4630814725) (lf 8560118009301034123428) (lf 15101206729) (lf 2072827)) (node (lf 5436219409) (lf 3691405331) (lf 69825498701855) (lf 3195157)) (node (lf 10671579283) (lf 12953575583) (lf 4353927053985891008550) (lf 1105987)) (node (lf 11208532131) (lf 40136939708425) (lf 17114718439) (lf 13087719478))) (node (node (lf 40133852274697) (lf 130303739076749) (lf 14497235140) (lf 17181941996)) (node (lf 14161240211) (lf 531458844581576726) (lf 436899747296051232) (lf 3326269)) (node (lf 4228128799) (lf 4362592305) (lf 7047258153) (lf 13087473688)) (node (lf 125905424130211) (lf 647245) (lf 1071986469257216176) (lf 139650862661696))) (node (node (lf 7379454317793297612932) (lf 12819226795) (lf 48934106505241) (lf 17249067261)) (node (lf 10256777031044749778962) (lf 106115288719513) (lf 15772459235) (lf 3244363)) (node (lf 8191210140627843104918) (lf 1153027619828400288) (lf 16040960235) (lf 10469687324)) (node (lf 10846928735012546469922) (lf 1679437) (lf 2023635) (lf 13422477384)))) (node (node (node (node (lf 1204359) (lf 16912449622) (lf 1204359) (lf 1204359)) (lf 468400752277356552) (lf 1827023) (lf 17114783975)) (node (lf 1302663) (lf 106114751766673) (lf 68725987057755) (lf 3350935)) (node (lf 972865490711134344) (lf 1564735) (lf 1062975421309026468) (lf 3285391)) (node (lf 123705863938201) (lf 13758931077) (lf 139104127590573) (lf 1597612))) (node (node (lf 13221601413) (lf 8560118009301034107016) (lf 8265082710607389065360) (lf 2056427)) (node (lf 14026940553) (lf 1466531) (lf 140202833862875) (lf 3326231)) (node (lf 1286173) (lf 140200686117047) (lf 8781695141208057757862) (lf 1695879)) (node (lf 12013854883) (lf 3837319128084159971336) (lf 140203773452463) (lf 126456051843126))) (node (node (lf 9740205143287027277828) (lf 1062946280693907596) (lf 52232641470487) (lf 572024230805094494)) (node (lf 1946361877) (lf 105015777091735) (lf 1153045214564909264) (lf 3326271)) (node (lf 4228112407) (lf 106115691389089) (lf 15638257865) (lf 10201251864)) (node (lf 125905424130181) (lf 745539) (lf 1007735) (lf 1695939))) (node (node (lf 112711552868493) (lf 16040583343) (lf 6510288921) (lf 17249067201)) (node (lf 100615985504407) (lf 101717040758936) (lf 15772442787) (lf 3178833)) (node (lf 53328528777241) (lf 680003) (lf 1941613) (lf 138548935098396)) (node (lf 100616656707747) (lf 6241755205) (lf 2056371) (lf 138551887888456)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 97318121824393) (lf 53331750395921) (lf 8523849851)) (node (lf 1695919) (lf 12953460905) (lf 12839366271999406604316) (lf 3326217)) (node (lf 972878685320454280) (lf 69823350956079) (lf 57731273252903) (lf 3187075)) (node (lf 106113677861009) (lf 56630687899719) (lf 1957999) (lf 1409110))) (node (node (lf 1237127) (lf 129204227498147) (lf 6107586579) (lf 8389615725)) (node (lf 7674638256168252833928) (lf 303125) (lf 1144037465621381278) (lf 3227943)) (node (lf 88521223397517) (lf 12819292319) (lf 1908841) (lf 15436144742)) (node (lf 2751766563) (lf 114912455598217) (lf 16040730801) (lf 109964048269376))) (node (node (lf 110511187370117) (lf 4228259887) (lf 4353854988144777773078) (lf 572022031244836926)) (node (lf 30238247673875) (lf 135802505322647) (lf 1153045214162190496) (lf 3260741)) (node (lf 10805829783) (lf 141300197695665) (lf 15638241449) (lf 11544002588)) (node (lf 1026915284114751620) (lf 1679555) (lf 1007699) (lf 15302418532))) (node (node (lf 112711552966797) (lf 35737416572945) (lf 14564270233) (lf 141304224555201)) (node (lf 1253401) (lf 16845725851) (lf 59930430971941) (lf 3277139)) (node (lf 53328528744465) (lf 1728707) (lf 15906726117) (lf 105564391079976)) (node (lf 127005875314855) (lf 15906513101) (lf 1126035161941164210) (lf 15034081376))))) (node (node (node (node (node (lf 286739) (lf 16912449615) (lf 286739) (lf 286739)) (lf 8486322021408760414342) (lf 1695823) (lf 974903)) (node (lf 647199) (lf 11879702701) (lf 6241869907) (lf 3195139)) (node (lf 396334361072549896) (lf 137450900242586) (lf 486444291670442020) (lf 3277149)) (node (lf 88521357631641) (lf 11953832472922519257092) (lf 139104127639725) (lf 13892911144))) (node (node (node (lf 4630585349) (lf 138553901154406) (lf 4630585349) (lf 4630585349)) (lf 101716168319113) (lf 114912724066449) (lf 17114833147)) (node (lf 5435957257) (lf 417827) (lf 53332690034719) (lf 3293455)) (node (lf 10537361555) (lf 11732696719620923834398) (lf 4353927054535982596134) (lf 1409159)) (node (lf 8265006124671624741008) (lf 1035941177349128326) (lf 16040943847) (lf 17047060606))) (node (node (lf 40133852209157) (lf 130304007577771) (lf 14564352197) (lf 140754468946156)) (node (lf 3025491222364862709779) (lf 34638307581975) (lf 436900847076180048) (lf 3244337)) (node (lf 10738704524) (lf 140200551833759) (lf 7047274537) (lf 11543969816)) (node (lf 55528088969221) (lf 8560262138234951729288) (lf 15638077617) (lf 125357211287616))) (node (node (lf 110512261243017) (lf 11879702695) (lf 6510288983) (lf 9445881521099197104318)) (node (lf 47832446984211) (lf 9076653869361651826838) (lf 7181492323) (lf 3342663)) (node (lf 14966579355) (lf 1153027620231119008) (lf 7315742819) (lf 109961632350236)) (node (lf 56628540153895) (lf 1794243) (lf 549504032302579762) (lf 17047249022)))) (node (node (node (node (lf 1204357) (lf 15033172054) (lf 1204357) (lf 1204357)) (lf 468400752277372964) (lf 909391) (lf 7986798679)) (node (lf 1302673) (lf 106114751766697) (lf 14698569883) (lf 3285391)) (node (lf 119307280507017) (lf 8389140509) (lf 1062977070778040516) (lf 3162479)) (node (lf 123708011454623) (lf 15369576645) (lf 16980484301) (lf 12215222326))) (node (node (lf 11074084997) (lf 8560081976655523119240) (lf 123709085524113) (lf 17114816747)) (node (lf 9731940489) (lf 1499315) (lf 69825364451415) (lf 3211543)) (node (lf 14698143899) (lf 17114341567) (lf 135805726957799) (lf 1597575)) (node (lf 11476967587) (lf 44535120453641) (lf 16040911023) (lf 12214460470))) (node (node (lf 40134926016521) (lf 792728653582860428) (lf 1720516) (lf 2089087)) (node (lf 945853788618670227) (lf 531454995955236886) (lf 123710025179345) (lf 3211583)) (node (lf 6375612447) (lf 4362592289) (lf 7047028777) (lf 109961363914776)) (node (lf 125905692565667) (lf 630851) (lf 1153052362329948336) (lf 13423370312))) (node (node (lf 86321394720901) (lf 16040452267) (lf 5973401625) (lf 141304359002337)) (node (lf 10256777044239291965458) (lf 101717107875993) (lf 15369789603) (lf 3260747)) (node (lf 1318945) (lf 1597507) (lf 15906726059) (lf 123155772080156)) (node (lf 10847144907794660253730) (lf 5436448837) (lf 2023603) (lf 123158724870216)))) (node (node (node (node (lf 1335431) (lf 17046683734) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 1958095) (lf 17114783927)) (node (lf 1433735) (lf 12953460909) (lf 53332555816989) (lf 3178761)) (node (lf 972878685320454294) (lf 35738356211759) (lf 1062977070777794724) (lf 3309935)) (node (lf 106113677893777) (lf 15369543813) (lf 130307497500845) (lf 13423181896))) (node (node (lf 13221798021) (lf 163834346455083) (lf 1728595) (lf 2056411)) (node (lf 11879587985) (lf 1466515) (lf 123710025195679) (lf 3195163)) (node (lf 2214830107) (lf 140200686117039) (lf 9076843046387410583718) (lf 1106006)) (node (lf 15235080355) (lf 3837319128084159954952) (lf 9372022478413690945710) (lf 138550679928886))) (node (node (lf 9740205152083120300036) (lf 1062944631225090188) (lf 47834326425623) (lf 572024230805094462)) (node (lf 1677893637) (lf 135802102669463) (lf 1153045214564909216) (lf 3350935)) (node (lf 6375858207) (lf 141300197744817) (lf 15638257833) (lf 125354526933016)) (node (lf 125905692565637) (lf 876635) (lf 974947) (lf 704579))) (node (node (lf 95118293049477) (lf 8781505959783715651750) (lf 5973286937) (lf 141304358772929)) (node (lf 100615985488019) (lf 105565532782744) (lf 1876069) (lf 3211601)) (node (lf 53328528777233) (lf 811075) (lf 68726792478821) (lf 139648446742556)) (node (lf 127004935774371) (lf 7315497029) (lf 1859795) (lf 139651399532616)))) (node (node (node (node (lf 873787397950718084) (lf 139653010145376) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 53331750363153) (lf 8389615723)) (node (lf 927837191354318982) (lf 11879653521) (lf 12839492372788972978204) (lf 3162383)) (node (lf 1270064574955225115) (lf 69823350956063) (lf 61029808365639) (lf 3219847)) (node (lf 123708011454617) (lf 12027664488512367419458) (lf 69826438324327) (lf 15033794656))) (node (node (lf 1368199) (lf 15772000427) (lf 12470404365078690807826) (lf 8389615709)) (node (lf 1204243) (lf 3355738132) (lf 1144036915530023070) (lf 3309863)) (node (lf 87971467575436) (lf 17114325175) (lf 7047274597) (lf 16912539772)) (node (lf 55528088969251) (lf 128107668906181) (lf 17248919785) (lf 12885549120))) (node (node (lf 110512261111941) (lf 7449485359) (lf 4353827965996922093590) (lf 140204578824415)) (node (lf 47830433718291) (lf 7010591510958326464662) (lf 1859683) (lf 3342661)) (node (lf 12819112095) (lf 141300197695649) (lf 128108474212521) (lf 100066027552796)) (node (lf 1368103) (lf 1794253) (lf 1007667) (lf 15435874371))) (node (node (lf 918820095555379332) (lf 1369121227842846736) (lf 123709622395033) (lf 17248821441)) (node (lf 18143619768341) (lf 104465551409306) (lf 59930162274341) (lf 3342675)) (node (lf 53330676293657) (lf 1859779) (lf 16980484331) (lf 11274838056)) (node (lf 127005875298467) (lf 15906480325) (lf 2023543) (lf 15301640271))))))
set_option maxRecDepth 524288 in
private def p2468860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbbc45548f5855e23d2466c2af11990c6630983188dd7103c375465d86f2197245bc09b116d22661578898931f0a5c4c749958882124a02ec47d00b9234e29f88d291630dec45848c3855e230a45ac2af116922962ae88a491070bac441443f86ea10fa2d2c40f0b49108620484208b47103c2d144b3881a12ca1c4c37107110e1e1b88386928b105c4a2498d867e2632034c03b00d101ae01d806a886b104421a40f9807a03e207dc03d01f52136135884c840b00fc1024203807e080a104c03f04110e661bc8398897f105425f44bb882a12ea25ec41509790e9e1bd83a6874b0dec1d245b7882e16da103c03f040d01b601d806c917b1cd4397832912f222f24c9c3350cea0daa4c8c4e10a4d1a96352808a931f19d44a9498d8c2e18cc33548eb91d60c924c5c0e5059d26260fd82768d0f1a1c005498783ce08424c2c3770bcd222605b8888930713bc0dc49818bc6140a14cc5030bc60afa143c299050e027a4bfc23b06011c4631a8300847b08f40dc46eb87b2168c375871f0e2125f601e803f0e82185c174497b855e00f401f82de92f30abc4bbc635047e0c024bac61d0c8525ce2f8851492e3163428b45718ae2254a4b7c32f0ccd25b617a836c92d712c425788688ae318cc197828d0cea1ba409182ff060617bc15a85710cc51ae635c808a92d3167429d41838116060c35cc69f0e3a1ae24b3c58d03a6145a4b2c5b30cc5258e34286d892c30c9c475c8eb01151a9638a86a492bf116429448d785ea0d8a182c5ad11ae24d217fc3050bea0bfa427c297032e213a4aec1c50f41256e1528848909f10c44274959854a0b2a4abc31512761d044464955862a0da24a9c32f06d125462aa85ad0ba1253e0b7836891570b8c17080f51155220606d845c90ab0ccc198809e8cd319a42a785450f1519a642a8782868f0a6c4404345868a0d1c04f46678cd217a4333494d882e10442e8494b855e0c0a4a4c55b0a1d251e2758934928b13ac27685b68ae315c41224943839608ec1274941847606e249fc127028124f621c84a308b524ee30e8658927301cc0c881468d071c74341800a8db71c6c36d493780ce08ca34dc71b0d3524d630a85ad0a6122161758884926712042284931861a1f32379c6f307b124be0ef82e886130914184492d8aea192a495c2a5059d24a620f83b4910f0b941718271110d249e31a88ee924b038406e868a92470714421492181ca184c166491f873a14a248ec295050a027a488c47312211a86350808a9237138429249198be6113a48bc1fd05c124562a885108ddb1bb41ec49138986040a488c175121f0144084490d83760afa485c10b045524262b085d2920f0e4c28a46ef8e0e1a3e1ec868f0ddd24160ef8528920701f412c490183ce14a247fc05108ee041247ec5db0a052126308884891f7182c47cc61d117123de2a181e7041d23d617488f386020bfc31b8163026523c60f38549042123be1578329060523b60ce829b05e20daa475c6a50e2a1b4a355c00b01b21a0c38e86aa91d30e4c22448e78882113a472c1d5072e144a471c32f0cc523862d384f10a61237e07a809e91bb0a2c04f48db8afa13b4287405d80ba0e441e348d98b5a07f429948d78be2198a46ac38b08911ba6150828d013d1a1634286e907b1234e270850291630e9c2ac83a48cbb1934324857f0b1e22c232dc5650ad214022eac65d0baa196a468c5d90bbe1962467c5b105161742466c8c3013e232e091833d0605230e11c88c291930e3c28748c7824e21ba462c6eb07b1230e19d830082db048c0b6483b868220ea460c23b060d22fe0ca8114917b04ac1f548bb855e048c19e8898911b0cac44648b98952196245bc15b11430c0c183815f114122d60fc833b05bd22ce2fb844a916318ac1f548af846606b411a48ad86520b8a455c1f9013d22a61868758914f0c343d248a58526074c11a48a3862a0c0a450c26d013d227e275850e8dcb1c54372489d88860adc067489b8c4e192244cc2e3112f17a41814895871e144a0f9c1cb050607cc1174893866a185c331489189c214fc282488f803e0de41bd83c6911b0cb404f488583f2221419882e78bde0b9a445c1f505620b7a444c269110f057c04f488586620b7a441c28903f208ca440c289013d21fe11a8233035a077243ec441089521ee0cf81148d6f1c7c35b487985260a743c8487783a6157c11746c38e3e1b0a43ac42d079121ce2fb844890e310b426e486f8886033a436c66f0f8920663e3819f103121ae14e85d090d3022c1ec86a10e3e1baa433c2e105ca05a407c486587021132431c397089d218625484c890bf0594249485d83ce149a42dc58d0532096405985d290b311bc3f648578886112a42ac5470fe5214e04580570d3e1c7434b46a98c22149c2f182ce8d2b022c34a86a890a3126c264484f80e602f2426c1b30411212e14b83689093079c16548358c2220d2423c07304b121162ae829f046a02d42e9468b8016022c343871f0d411a26005868b0d11210e15282be9083002c1ec86890e361bb241fc433053e174241ec2f106d920ee1a1809e90730be412a48378332062c04f483583ce149c2f182ca9067184c072846908bd0c6607484ab063220c622e85e50599203e24b84a309911fbe3f7846708e21fb23f7c80f08d61fba417c46708ea1d52416c38f0891) (ReplayFast.packedGroup 6 0xa944904a83873a1182540c17d020d1a2e0f281e10d1529fe15586a094fb179422f4a239446041a53dc31b0c1a256253cc31502de0d8a53bca6b0a0129d60e2850894e70e3c2284a718702113a537c17510a129b620d886894d7176c3214a69856218640ff82e894cf0e742954a658c4618944344a638bc21492530c6250ca9297e1c8844c94bb039423489210bca1172488c0d5122127860e289e094b70e6c2304a59873a149252bc62b0c91295625484c68017002c1894901873a2402529c5890c8e19742f8850e94a31a1c370839e949f109420248dd84d62372526c1c9057d292e524879512ff0ad44bf4a49856e049c1814a478c1a291a46ec1b304890a7e14f88dc948f0a9418d82cc915b0abc45640fb873e1b8c37640cb819603ea069c04501a6042246fc2ed10aa0b84171820111bd291621c843b1081290e15882b306f10aae15582ad0d0d24062a489010bc62122480c611120129061c788730a2528fe0f38212947b187451dc31b0c1a196251cc60b0952195251bc29706d928d6139820294670a544234a3180e6051a517c315109528b6131825f041d28ae2f08528945316a43178660944f1bb42728688944b1d8c4344a23858e084a510c077028d1c3630c84f303fe14ca2bdc0ef020d0f662bd83d90e19287e1408212943b02a408446ef82e60384083449d8dde127250dc05107692866204840d098d285e0808210837f13940df4a158f321e4c4344a138c5a1922508c6c50501270616589c1059905ee0bd8690941f13bc28a4a0d808a071c10a4a0b80ee00e2504c1750205281e03e8404940b202400e801300361e524e3c62b0c521d4c00989c694070e0428a4a018b1e272a4e7c591139d27f62c889fc93ff10b426c49fd8b121e823e9c7d30f2127ee19183210d4127e60e28298837f06fc28149f782e627d60aa8102938f1d4c314862b138d27ce1078025042527c60288210840f081c13b44a7894e132240fc6710cfa207a436c86d0f9927be0bf89ec8d970df41bf85fc8017002c36549ed8812103426549eb8cf619b43e646b98b2a192a0a7c14d029e19620c2c6b9030927a6207840d0ca926161ba898492931e1c009801d00361c3a1c6c38d1291279e26f85028b0718a42c1864a92c7258c1c349e583be036c17449cb8f82272a4e2c0131389278e18e831f0d21278627085430a05277e21086850de927763d8801d0026006c3c048b98c1622e24edc6910dc60e824ecc61103ce150c4ebc4e10a51275625284ad10d1274e025817d021127460228210939f1e6c2c789c9802627224e5c01d0036004c3b247d38c9218ac32685990b0e1f044e5801d0fa5273604587170b45272e324864d0c5218ac2cc80129393006c00e870a938f007400d874c938b007400d871c938307944e049c381ca1f0a4e0c1e1124926fe0b180c901f526f6039824e937717cc225421f83be0b3c06d8115043e045a1b7c36f0dae1a2a4dcc0f301e2044c45a8061013d26de19482ed136a0d8c142891d01ea26ca4dac28f05e20d8a4d9c2af05be0b8c2f48619060208ec10249b184761c4400e49af856e25dc00d49ad8ffa11d43a949a5934a1ff24d5c7eb08e21ff24d4c74d08de1c8a4d3c6370925269623387fa93470be41ab825490b3268c42c874e934711ac23b8754934311d4238874e87cf0adc15a83e6933f04ac31b88ee933b0a9c1548688825f18dc09788ee9337266c12a8401089d266e1ff844e933318cc1804997850a0a544c748978bde225a4cac4a509521bcc34786a30d2613942f340f1856e110c078812d019d263e446809f02460bfa47cc2b5060d231607d8112916f17ec22748b18eb607143b84539854a0b3229ac5350bd614e2426c13107cd1f9e18a832f11f220323f2c5fb056a1f861bc844e8fbb08e411d86ff013d1f6e01a807e8fb3095412785810b1a007400981da8fab1f0411f80130f8208ec11f87d380361d922b8c6750ae11eb604a88b6803f1ce400f47958e7e1eb23a6c7210e991e0639487948ecb1cac3c047238e6e1d9238fc73d0e3d1c76391871c8e371cec38d47158e821c52387c7250e1d1c2e393870a8e071cc438147cf8c5626523ddc41311610fae39a83ea8daf1ccc36b437b80820dea1b7c72d06dd1cbe01f884c874f104c1d343a588260e9237fc7350dfd0e8e20583a28743102c1d0439f88160e7a1d1c37307450e861b983a0873f0dcc1cf43eb8e5e0faa00ec01d07d5004e00983ea8037006c1f5401f8fb6007a3d6c7e5003d1d363a6801e8f2b1eb400f47818f76007a3b2c7d9003d1c7e3f0801e8e3b1d9400f471b8fba007a38ac7e7003d1c3e3c0801e8e171e5400f47038f9e007a37fc7d5003d1b5e3e9801e87cf0f9c00f437b86f6007a1b7c36f003d0df61be801e87bb0f7400f437986f2007a1bfc37f003d1a4e36b86928dab1b5c36a46cd8dae1b32364c6d70d911b0636b86c08d6b1b5c35a469d8dae1a721ecc70b07b1022e385808a80171c2c005468d8e2a1a3236ec7150db910fe38d843e8d7b1c6c35e46b18e361ac2371c71b0dc51bf638f88c48d0f1c7c34346fb8e3e1c0a356c71f0d591a7e38e869e8de31c74387443f8df610fa353c6ff087d1a8e37e843e87b31bc41ec408b8d4e022a34fc69f01151a46351808a80171a44005468d8d1a002a349c693001515c64c785709157)) (q (ReplayFast.packedGroup 6 0x1d4c4d5810301ba039421f868d0d452cce3c3896f101a14f440084e10a32158c1d488d30a0206fc0e38b3292df105420b896e9667079c308861d0c860fd42ec89410ea61a0c55ac2ad01ba0b3a497c801061a1f0455e82eb13c21e1a46ec3e507b6201446e859b0496091c40088090aea105420b8ab5055e18644c6880d0c3a2ccc29e85550b7e155c3f587870c860c343e085d9065205bc4a0875308ee014408381c501b624bc1084b33882e18642098af50a6207f426f87870a9a2c4e0e2850291bb0f942c6855111ba2bd255ac7b1101220142ba83e507b613dc2cd8249048e092c55a87870aae105c20885d11656203430e8af503be0f8c1f283db0c862cc418d87c10cfe1ff424d82e7028e05bc1af8941046a1d4c4d6804316252cc63038958965719d45974ab587ca0f6c27b859b0496091c11d87b1100a20242ba809d0416080c57a85bf16562034319861515692cae4028af50aaa1fac30e864316562cbe18687c0965717640b789410ea6014423b8b13820e26c607287fa8bb30f8c1f28411082a0f6c1b484d905f21ff40a185d892830f8c1f283db033e064c3fe85d989360b9a168c2870b260952164c2d10bb20b222ebc5e30bae0b2a483c197028d230618687a88373005c00888c100fa06e44d841f783ee250247cc23b11f20bfc091897f002e00444608907136126f612a824f0aea06ec28149078be60a1c4cd48f98372051c00b8011118208ec0dc8889137a1f6241dc1cf0b2e241a1a4c585165509360728b12837308ec00b801111820ad403e8073003a223441d84f511f218d40b288cd069206e413a824d0ae526f611d80170022230415a81cb128626f403e801d09ea23e40dc8165013d2cb62cc858700391f6612a85930fb12cae2cb801c9253013c4944b298a92079c1ce861308d62124294852b0bc2194c22d4a8795f2041454386a0964f05040a280b101012306095863707ce23024ccc32f1331277619582fe90731ca43d88839032e22344ee4b258bea2aea4eec8390f621ca40c486e9152627743c74b23806a22da1fec5d107fa172a58dc44f1266156c57f49dd84720bfc095813d13ba095241cc78f10721ca40a3807d00ee05043f28b1a90731e3c14b87290f6222340398143107204ac4eec5930b02277258dc12b13ba18d458d4b2180ee096258fc65904ca195258ec32b04820c0258dca490602090c3c048f98c6a23e258cc57d0a212c5e11c824e962b18dc09583028e2315bc388406f832e01bc0a340ef8d4a1acc0774b1380a2041a588c1c3037a1a22587c2ed05c52c3607283a2961723444244941856a13cc0e5894096130a9430881e7059d2c1e2c9858114092c160958144960708fc2c085a70ae52c0609589a695ff17dc2874afd91920e3c23e88728c8b18b43224afb85e201840894995930a265257cc04b150126e600a89b881f70dcc07d4af7807e010429a4af58826105c29a4995881a265256ac37115a92b4e3058ad29063184c4184a5d8c2629724b5c40d12d527de23a89f693730bbc4dc49d5881a2752531c60f14c503ee20680fa82c70bac0b14ab3802a2aca548c55115211a0e1b88682948b0dd45224a258ed228924d8c2b51361221e56588869207164c48143058c2a0c123f2c2b70fc907562af81d4957719d455d491589d624521c6c58b07191eb604787ac90db11ec573481f903e21b24e4c79b139109c631a82708fb710043ed47bb80821eea1d3c041074d2bce0a3814100ee049c38a4ae9901a004c5744af18366081253fc04b008a29fa577c23f060d2bb6072846914112bae1c281c90a092ba6406801d00361c52573c5ed0895150627085410a052b96038803704921012531ca6308bd0a6e14d897295c70ca415782e081f712a425280fa95c30e041d848679596219a1d2c04107492b7e15781f906760b824ebc54113ad2b761cc844e95b7107c2654ad9824e051248fc54109c2247a56bc41f076d2b561c1838510812b4e25488b90bba116a568c2e502d20b82567c30d0e952b3630e865491cb0e5c4724acb807a00fc1724ac9845a00bc1194ac7852201640e8823491cb2394557c5f7089d263e515845e924f03245574163855e0ca417182e103f207d4560828f0536027c4c78163124e09120eac05f03aa08d2562c04304692b0e37a842095832a4c1b146c98d921bca55fc03b007e08ca55ec32906c92aee19b85b10cc52ae630689fb0d422ade256865895670acc42a8ab3013d2ad620b84150cc12ace07b82e29563019c11a497380ca08d232ec5890cba25cc3234aaf82c603e21ddc533077614ea556c47d08a1011e06b804702112aae158837a938b003c00c81da8ed70c4418587ca85cf1dac4e242df85ce0b7a554c39d0c1612a429285db0ca92a9e0288473021109c63168637140906e61368271037121c623c8870954b071415480d1057d125e24b84a509911a8e37686a30c46179a513c4e3144d2a8630a8aa091bf186446f4aa38b52224a341c6830db20e1a550c5b5066e198a54fc2ef01ea046a54ec11d02ba046254dc1c10d112a66313866d0c912a5e2c7864a9527065c5494a958b4e13c429949038526240a549c189013d2a46275858d03a614424a3c551128d05ae2d686150cc205ac3314a8f814e028c2654a8d9456116a545c39d08b52a2614985ca950f035c0688686950b) (q (ReplayFast.packedGroup 6 0x1182049c79b0126027420884170b9a06dc4048297165d093607982e4848f189c33686468127024c40481b7813a030e316864a80ab015434d869081270c34049409b83ce0b22049c53d013a104420b87c1036e1e1c2ae85570ac20a7440088050fd6173c33a867f0cf620343fe89ab101213843c387c107c60f941ed80c315d61e6c18882e70136024c10dc1d11641026e1ed83e307ca0c4417384e10c061f4420380bf024e227406d809b057e070434386890d1a086c24a84990d4612a4541421b8c3a101c4ba85790aee265449d8b1f0992131c0a680ab0d41026e30e82a5057226043d8864105d6091c3fd40938e6a026c04986ff0fba072c12840c38186190415e85408187187427086030fa2101c4ba85790aee2bac15d82bd0bce2244061899512762c7c26484c7029a02ac1d588dd13f614a40f48686836f1f0404e8411082e06dc20987fc836f1f0404e8411082e086c0db88088437130410d87b10c0e1f0429e8487101a187412684150ea626b44d887d1080e0b3c1648af906420c8c55c8a7f055608440148104882b086c3d887fb0f82121c406861d0a7a181c45c8321054a0b3c20a880516521fac2ad880109c2179c22bc4570a51105607e853d0c0e15442aa88010fd6187420382a5124624bc18882cf0092013c0608ab90d5a0362126c7c104361ec4260853d090e203430e86070fa207840f388050aa2155440087eb1356248c188824d0ff622e425482c708ba178421d8aeb0d55093649181e503ce07843e8840700a22a9406b86ef0d261a2c54386e7161a24a210dc7c1058209343a985c10b361ff43fd8605082a2034254821b0cf620244ac88fb159a2c7c3f380d1095214f43e886f70106012c0be832509961b440568b1104291bde25487d1080e23740b980e30992132c0838495093201443f584210aaa1bdc402859f0df9237620388ea8fcf101c4e989f711d5105620a84170cea23722e2c67b0c9906de33d81b68b8311bc3fd459b8822027420b8412849b02742088417049a104e33f81b6849b02742088417036e26943fe82ed0b8a19d433d880d10121fec30e88b9062a091c4a08362848f12a445c8a790991086e04e8411082e06de56285ce813b26343cd809d0f820f8c2c8830d160d02761f183e5139e02720dac4a91172117422d82c7075a084204ec575043602742df880110120f941ed859b036e06d44b7880c836b02742aa87eb0aea086c2df81b50f62187432182470ffa125404e85550fd615d410d853d037e17042df81b50f62181c3e88407038a140c28484e3070a0e0c4208843154a03043a9853912822552123c411082a135426c847b08c605bc3fd824d0ea506de0db8800836b06d40dbc9e1100906d629e8413082e155430c81b50a76137c58941b583fe1fac4ac81b512b20f8c1f28411082a0f6c32184d509b2118c0b7894103361d4c1738051027604220dac7eb080e0f8c1f283db0ffa07140df85030a12190c271849b092a2b5417380bf0dfe01dc0a38941154a1d4a04ec21b048e15d42098417131a20042a68abd165619d433f867b101a1ff44048b33100a071404e861913ce14c204ecaf50c02082c209809d082e080c0db81b50a6217a418087e70ff52cce40081c516652cae208841716552cce469880096571744562c2970f352af61f1879b0b222cbc583498d8b1a1e6a497c1c50421121e33a896e84371e1c3cd83e30b222c1c10d858d1002121c402853f0c0613842ba88d30a020e04497830d0f820ae44b7880d0c3a179c4a6c437089d24be3c381bb0f360a4c10d85bf045e010c116858d1002121c402853f0aea13841f18591160e1404016892f0f62180c3e88407061a070415e894d0f8207ac33f82f10ffa26b43a98105021205f4492492f890e20142c68801052615d449785bf11a606ec11682eb165d256620a84170c3a2634406492f85260c343e082eb1579086e3cd858d07c616445838787052615d42088417158a17442ab8805125e086a46ec3350ccd086e149821b11ba077c3d88959062a0c341b287c0958b1e1c56288dd8c06181c46e4ac583be1e6c2c6880107c6164458387870526091c1f283db061a0c443e082e7158a25343d84ac583fa0bac194880506c60bfc270853f027a26f24a6c57507c61e6c2c88b070b1a2004595880d0c3a190c18687c10cfe1ff424a83db07ca0c4417385bf0f0e0a4c12382a512b20b3c18a832105fe049c59984e30bce031459a81bb158a093c353813d01ca253259ac4130822234c2818507100a152c1c081f70fd60f1402f86fe96670f6c1f183e50f361644583858d100215d418882e7048e0bfc09382a50c3a190c24c8495061a1f043c382930fa2101c3798ac511a60afc40286eb018207dc32a86ff00422652562c7d1037607040e4824f0d2604f406e894d936a1d4a46ec80503fa1ec210dc221043625322ecc31511f5091e1f183e5139e091a243c55715e9091e3cd88dd101215d41f183e507b60924123824b0b1a2004243894d0bb219d433f880d0c3a190c18882e7028e05bc1af89410ea626b446982bd13c2042456287868bb32cbc4044487901223745978575048e16342df892f0f62184429e880109c2092c3e8840707c60f941ed896f101a187459985610fd60a942f388d30a022bac32181c1057a0e0c18885d9090e0b9c0b789410336) (ReplayFast.packedGroup 6 0x26de4bd89b705bd1b2625487630ed219642ea835309ca188c31285a104ff1b2413f4af18b1a0a1c12c4aa9855e0c04170866984d62bc2102c111040a19a43e687c50f960c443e5861d0f921ee43df8463058203f43e184a911f628e458f88030b3e126424a86fd0d9e11f41928b5d0f79200e58f84c9098e053c05581828cd308144ae8205167608143378111040a11f43348af3081e200c3fc8aa90fd12bce231811108fa1bfc1868af296c32a3c10a4af394da20543fa84a9073a2aa4569893d1252167c2d0831f10d20d3c2724a6d86e60dd43eb84a908b5081610287c50f9a1df423181110f92151c3dc87bf0f8612a423e87bd073a2aa4230893d08b624a42cf85a1086e177422788b90702055453683b0827f061c09f47cf8b12192a102c205007a1f3c596879f14a718b452947cf9642081408687cf0f4e277e4468af28f9f081407a84bd055e277a102c2050f9e2cb6185876e8f9f0abc3e7879e840b2cb41028b5f86161dda5aec1551505081659682af0f9e1e9a0d9c1b304092cb61578b2d16412d6e2548b3911722b4c2ea86230c4a09ec0bc8b598ee62d5e1ce876696ab0c2c3b64b2d8f9e1de44efc46300f11f3e23e8b53165a1f3c24340798c5a231c3258591152e15fc03c8315060604ac4e4407996721e7425488b915a61754311862504f605bc0a080790256007213dc40b06a613944ef827b073a1baa03cc141025601e25a9c5e9090d277e1a984e5099609f44ef4a8780762a1a03cc70b00f227220d9c2e903660c02102c2e9060209ac1024b518cae175430e8b4f895220525a3c7c3095222060fe8619168e177444082e4968f12a40fe86191172195418a859d05c217e43dd4adb82ee2b6a088c111168e2d3634d8b4b8c5a2d262438790968f044430c82af168e04345964b478f8a1f3430c811f0bb21b3208fc62d0282192c0958940818f047c0634b45861a2d0e40e8b418f3e2cfe316848693b7102c4ed4b3d8f360054006872296730dcc56987d68223044434d8111164318b45904b2b86161d72590c30b090e1d7248cc5d9114d044608889188bb3231c157888d127217643cd85f30c6a18dc2278379072a004a2ecc03d001a00fc39f87230bb20ba248cc2af0c32229c18688c7111a1e5403b8939028e043459047cf828e18a43158b39123226b42008398897b18b425e864b0afe163c4a4812b0f9d044631682af0c3204445958b3c822318b40888b3d8282192c09589cf8afe273a59dc30d0f192ce63158629002601e603c8146966f2c7c3758654965704345954b3588822c02599c127027d231e15780f3118d2cbe30c820106760ba2596c111165706443e04b2182221f02559c4f315652c4e01780370789219e00c88669583004c00e8ac0961b07443d34b03886225424b2c62f12c92bd63198a4895970e5c0eb8514958b06740c6809e9513155c5444ac180361d3255ec191013d2ae6009801b003a1c6a559c1ff0a6d0d1656583450fa12aae25086669527018c53c4a8780c6027a53cc1910239294e49c879a8f7714ec3dd85329403155c2d6853493fb16cc278853a848b1664122416385d6058c01f8ae292af17e40fe85371592255a4fbc44b0772113a449c12b1125279e1fa83b093730cfc15782e8931b263418149b783f2027a289c9ad0a2526c60a0814502ba02c40d3498d924e0ba24bec6371359255e1598aaa913719c444d49318026006c00e87229127006c009801d003d1ed649886330f691fc62a7854d0fe11ed6301898d0f6a224c1888772912726343da89310c0e0c44449875e8f6b24c4303860312ae18042ff89b10f6a0cd43d1867515760abc425897d10a926c6498860712ae20e4449c89312ad26be21084c6935b0e5c1c983eb1357006c00e8378934b212c3d148938cea16b4449499780360074009871e931b24c4302881512ae19c4324498194e20eda4b7c3930b2e145a433c1ff10cd2576186881c92af255c30287c30c0a2566186881492af2a6449849418afe2802498c6010c0a205a2b6c56d07d524762c387a691f3055408348df83be0c5416f4203835a080a46ec5ad0a6523363b6860f0ee523062208948915725743bc44b3872e1c72168c4cd090a12ca049c09305a10d1e04983469143024c596434981260d223ecc0930fb1223604988f88373024c0dc488981262b0232ec0930cb9058e0498162910f024c559485581262a4a41bc09314a5203604988de853f024c14f40138126004a00dc0930035202604989ae900b024c4dc4801812624723fec093132d0076049801c8ff7024c4db47eb812621523f3c09311110d1604983448ae3024c2b847dd8126255a3e8c09311550a1e04982868f83024c44346e981261ba23d8c09311411e6e04988cc8f0f024c446409f8126027a3a9c093106d1cd6275858d11911bfe413830d0f911bde46087b68d9b229c3c846ab872a114234dc76b0eea0c343b0466f926220aa323c38108a100c60e8822f0062114205dc0b5017608ca2e0c4f10c6a2c0a2cdc555085a0f022a0c9fd0b1a1e92272c4c907e2132a243c5910c950b9615782e486271b3418944178cfa192220ac0d101ae1a4a209c06b0455104605183b6880f06ec1c08508827718b435c4139827604e426443e5924e0b7a1f1c2ed03260d8a1edc66f0c910b2627281aa836f06cc101409d81b6)))) (q (q (ReplayFast.packedGroup 6 0x79c2a38b0b0136175c4af42d781520b5a156ca3b0baa188c20789cc855714142ed8a3a8233179c3288526821f049c52485f3019d03ae2a3831b03ce212404d88350bae14a415688d1081e16841b984ad01da1abc35982ab0d4a09f44f9406380c61e9c087857f0cdd018e03180eb022f207418687c481d7018c087831e80c703ac34d810f15ce018c177810f05ca045c07a811900c22bca08cc11701ea0bbc08e819115e5045e1778119022e2d7402d87c10bf6290c22640eb80c60bbc07582d90f86119c5a342d980c6043c3e483a70f860bbc25484670b2a1ef439582d901e603d42e140eb85c203ac5aa84670952018c177888085c3043c03180eb05de186417281fd0c320bbc22588b30bf61eec56882e104ea027c0308a788b87019c2b0829f00ba1f3a16cc06705b115be033831d871e157c1e342d985de0462075c0eb0bda15ba13fc03b023103ae087806305de170c36482e5074e0c743e6806705de082c5aa84a9055e2b7c13f80eb01ea158414f82d90f9f22bc447427f82361f04171816f01420c5413f46c980c6170c03382ef05ca043c5498a9d15e5170e03185c3021e205c087857f00c61fbc3ce84a908ba036c55f45c396aa0bbc15784a90fde1b2406d82e3062a170c56942e5807a00fc17245958a8a0e7404e887e823f10dc22d406380c61f1408f895c863f15fc3cf411f80c61f14185876f0b2a1e7a031c31f00c61df408f87610f9e1f4618887ca8f9f1f0c25484670bb21f1c0e2854d027218b449682988bb318b43e7411f8f921864087811f0bb21e4208fc2af0c321cac3168451023e192c4658649089606441ff809f0882272c10085bf15291ce65478212863f0c7c59d831f021e0b52187c30f10290c7e185831f067b1a6c59f875c863f0cf4031831f0dfe229c30c85d8863f119c18f433d8eda018c087833d102618643e8413f824604fa19ec62d067a15343e7881080c7018c3e2830b0ede1e7c186881d0b2b1ce4529407989ca203c434406380f2246403c877d00c61f0c23384a90a3218b43c885950cb20c545a98aa8834b0e3c2ad83c080f301e40d2869a80f3043c16a810f0a8e01e4233833d8c5a11443e7864b07022044102c57514e901e603182af021e01e45aa8a6d0c5a2cac46188df067a26ca031c063040a24663b587cb0c3a1ee43df82c101fa1f0c254846711f628e458f88030b3e126424a86850d1e1bd436983250106053c0aa84cb08c20e74210420580c6043c3e184a908ce081406d88ba840b018c3be85190f86119c25487910b2a22e418a82048b2b1ee43df85df0bba188c312845b073a1ef42ca87c7038a278444882bf00560fdc4b145958b2a156c57e48c187ee1a0a2bfc9bb090d15be087844a80c7018c08782d516750b5e05684ca85ab18b4228864b089615fc1ff88c080c7043c03182d505ae15bc3e688df81b62d5425488bb88ba205e21b844a8adf15bc48c47d18bb21e722b7c2af021e18b4181830102560c7c23387ef08a20e2c325845f8ade24c2031c0630d36018c595845f0f9b119c5aa445f8c5a230c28c810f16aa29b419e820596a6081219ec4a90a320c5419e8b5b11722b4c2ea8a870c46189413d816f0229018e03181a483730e4455641a5821e229c57385d880c7043c18f8467034a1fbc4638451022a0e441c5814700c61c8c0dc8080863f0abc03c42058c5a06ce15781b2834b06443ce862d111a2cf2088c2710f61043e0d287cd0222081440b831f08c620a423e87f7073a15143a082ef01b603cc07a810f08be178429481df11762c343e848bb8e820a7c115431f96be1d0418f47d18e2a1e9c0e5822b05060a4404f42d981ea019c177829f046608d416d82d9162610c43e8449783a2282a0d2c1a50f8a081417788bb021a043c3e2830b061a1dbc24b881c917722ec596488b867a222a45dc739063d06960d288bb09521f0a45dc1a502221f2423188bb01b61f0c23e8a830f7922ee0d281110f92081417784630f8611f43de8545073a21fe22d85dd0bc2196446f8528900b016c5ae8113030e027a18fc2ef16ba22d418f833d013d06960888463034a11f440280db10fe1bfc4ac8461073a0c343fa4805834a0814402887f89522562402c69b05de2d7445a831f062a0cf404f893b0e7d0c7e1778b5d117626da0d2c20505de04440d280db021a043c23e8463092e0c7c364cb5508c2170e1858b58892f18b432487cf0c9605042c8858f0afe170c2df812b002621fa0d2c47d034a2d9c18fc4a916a906961028111034a2afc18ec30b0ee506961028b6708c60bbc45a81a501d729b410582c101fa005405f880501e205bc04f89ed0142132c272827f063e0c7424b869513c61be4358842101d62a0a24bc4e513da1db45328695092e19542cf86f284ff0c2c364876c834b18b415782ef01fa09fc18a831f063a222c4bd82e30bda1f84010805b022605bc4f684cb09ca113c1c0803716aa2d8c3d681a496c7082c05080b70d3e08d434b86f50a7a014c5b1842084ff29b4177820b0cb217543118625081e16845b2811302de0d4c26584e5015a09fa5b2c2ef116a00ec02d8061013e0cf4445870316ca1c8a5b3c205157f0bbc5ae8abe96cb0e745694b63873a0eca3f0c37d0fc12afe45a862d0c9222ec325809f0b8616fc55f4b5d80c206440894abd830e2af2579cadf013d) (ReplayFast.packedGroup 6 0xe602c81d1007126ce24584be921310c4484491b8c26246a3cdc73d0f361e8a423c30302460c0411c809f162a09ac143842b108d0b8e17b82e2890f121c0a9c3eb0036054a4d8c167091a12ea4d7c5ad0cd5211e5728846930b05344fa4973962a004a3ebc7f90fae21a211bc237059125964f4861d100d258e402850492bf19e4509495d8c6a2bba12bc07704ad04460a2814100fa01cc0884959911a1e3a4abc015001a1d32430c2cb059a07ac0f4892488d311a443043c7895229721e0c4e51586132a034c38f078e0f0405a8069005e290246fc38b084a237a4a0c1e3042124e62c5850e925b18dc2fe491b81ca246a48fc1db006e113a48dca7d1241246621c845c922f00d40a34901890a23f621c845a91bf164c50348cb89da2c62453c39708a116462758551122a143c2c888a1806e0de2440c6350c6e26b4224418180920602433c8a10c951b2e30c81fd05d1054e009801d0d9505460a9815111a20b320c3c611030d0d1630b83448563186415848378cf620da2bfca190afd01e64f680788557103c15541b58c1e06d2075c60b01d520161bb8a268d4f00343534543801a20120c3c543030d0c3e309830e821f0adc087434585de0d12158c2b110cd21fe2f7895690eb1ed44954851855e232a41dc47d14bd2076307891e8e6b154439a480f833a2bea401c4ef107514e63da85388fe30abc59747ef8c2e26e23e7c61512c91f0630a89fc8b231864559454189ee1502135c591160d00d62008034836f09ac0db47bb93ca041a3d9c5990c9905ee56c807d06a505c60b8817a8f070144109435386a618d400d477b8ac20a7c3bd81f904591dee2b0829f12e6027a37cc61d0cad1bde2ba88d28d93158443a437386e60ddc29246af8c32245a222c12713622b64067807d0be611141a945698ad21baa353c1d715e11a662c685d28bbf01442a782148b9315dc321458f8b1e19322e1c9c70b321d1a2bfc69513aa1be44d7455384c2149a290ca8f020d125e4ce843f0bcd12260ef8043045d121e2cc864a888f1a1c34c8056882318b4243874685ab18942528658822f0fd42e1405b80b6045c33742ad8be618dc31a87ba8303013c345411780b6018e59f87a680b7016c031811681d7187418d80eb0a72115449d40eb854a0c6c2f38a7b0a42195a031cb4100b7018c0c087a901d60ab43e5861d0e561efc07e805b0f8612a423383110ec223ec4018315093212544dd845105aa0e443c8888d14920de216ac7cb08ce23ec19183150c3a12a458f8a3906221d843de83a505aa1f243c881f70821016e3e5861d0e561efc07e846308fa0c443e187bd074a1d84254880311f62b3458f8499092a0c5419182d50f22223402d844f08231f242ce87b90f7e0e0422387c70a960c6415588690822132a223c3970aa613ac3b285310bd2292202dc443088e0df402d84968633152c32d42d58a8a0e74230845b058e28aa156c1811695079634986a68303079403186f7061a0604233881483030c340c0881483cb079415684670d910ab6364818189520c6c59c8a7b09120b5418c8ad30baa060429182ac897b14fc48d4489881e10342ea431f83a208ba0bcc283162d03ae07587c512ba03ac0bc831e836b11942a4839d151904de15b876481d703ac03187a90f721efc0da8761097a1f2c30e849b0f8612a4233897511f628e458f84c9098e0c8c2b28177026e0fcc4348439091112f60758b4a836b018c075877d0f5205e425e86810f8611441c080fd0f7e1f2c30e84a908ce04d440181b5071e1f1c2a681c50c82142225ec44b0be611044a0864a883b22342fd85f30882110c1be83010d5608fc00943fb8fc618744c242d98c5a17ec220844302ca08fc325859905cd05961808165060d0b5623384a9063628ec2ef85dd0c461894165831908b6175426582630a460aae2d186eb0e32107434a41e580c61aba075c06305561fbc07e86f7063603ac18687e3102a12a42338a3b0a721774311862501d229ec22d81e516a10aae0bc82d502f20b642ec84510afe0e043d0879d1156153425482aa85b3018c2bf878e81d70c6c16c80ea82cb05940994353856e049c577801a830f079c4c84179830e05e459687c4855b098c1564179830e05e45a6430f83ce247a13dcb4b0f9505e623e818708c6018c1fd827b0f0a1dfc3bd87890f0612a418d81791476177c165831906a62b6c272825b14c909ee031818708fa0fec23184bd0f8209ec18744bd82f21ecc25488510d5e1eda1fdc4630ebe1d6c3b1876d0ece0c6c25489010f9d061e0c387c512ba2d040c3c47d08c6018c0c387a90efa1f0c25e8681036b1ef42a787cb01fa1efc25481350c3a200c56682a516521f243c8893907f61f1c0e286410a12140c2f081b487f71674275858d0aa2172428783fb086912f65a5818780c6061c25e87ef8ef61e243c684a914791f3e18c88b915a623442ea86230c4a079416544bd8dee256413dc463063612a451d85dd0c46189459c82d914f60c6422d85d503cb0794156818104f5061e3e084bd030e1f3609181408f83018c23e86af0d92176425487c10c3628ea3e0c4870c9622ac3d0857514761fc447e47bb935a113a364cb3f0f391ace01a88e7089e006c00e83eb00260df201ac03507311abe31684870f1d170e1fc850885cb04ac0a042e18a6e14c40d68a3485b3)) (q (ReplayFast.packedGroup 6 0x1ca404b803d007e1fbc4cf84bf03361864017897b05d61c942a387370bfe11bc12286bb0e611b3e33e8a128d7719fc4ff424583360e7402883b5083219fc26c40978bd20abc00b8015001a1d9404b830b0e39025e52e8097002e192c1808b150e2209141f545ff90da1c822c7c72912f617fc01e803f0fde163c39082ed00b5163e2f6844b01fa005c0068015003e12042c78a5d0d6f2cfc393458f8e521cdc01e803f0fde1d0425484670bd2005c00680150b1e1cfc537871d11de1c2c46f88bc8b1f17a42c4c67b0c91031e01e803f002e003400a87150fde1ca439683270da21b3c34486b701a20374063431f92421cda02cc059063d15be14e8368805f00bc40d887f0fa9121e31687fb11862b121adc2f705ea0d5619482af06010bf624385870c95081e562810d1109076e23e856e805f1cf437f87c9040e19ec41383110f461dcc14b888d005e15d42e38752805f1bfc3e482070b121aec3c581c5005e1fcc2a687b50cf6209c33a88290c3a1f7c53a850314820e0c2718a31166d00be37f87c9040e19ec41383110ee61e8c39e802f0b02164c4cb812b13ba0502017c5890d761bfc3e482070cf6209c18887730f46223414b84f705fa1cf42e3802f0f361e1c1b1835505e900be51981db005e213a1aac6ff0f92081c33d88270f461cf4188877308fa0bf433a8829102623ec18a897f1492107441d871e840f1bfc3e48207134a1bfc3e4873d0f22081c2b88829062a284c4a78826840f1cf437f87c90f221ecc35d835b03260d540cb8855040e163a3d9c241032e21543c3892884830d9c4e1836c840f18d458e85ab04820abc15a82068b1f1e4435d86ff0f920bd44cf89970b1e0bf43cd47918f661dca35dc6ff0f221aec3b947918f221eca35dc6bb0f451ece18887b3104d20861788a5e8f231bfc3d18a6b0ee61aee3e4829d0e7a1e442e389dd0b2616040958996868b0bac14e86751326185c4768ac5164a0d122c4c589104107d60fa89d48b131bfc3e486bb0b12209a35dc6ff0f921cf418887730f46223453c807300ee01f43c3871f0d76292253cc73d0f92163414b85c7111a09640eb8b330e3d171e42a89dd047204f412a44978f6a125a2e2c675052e171a2c4c5890b8929ae37f87c90cf60c4441346ff869621fc37f48c98ab62322520c621092a190a4a7c8fb1025171e1b488550b62172c2e78667094210642e3894f099528c625488128f671ecc3d149f5885a11e40d247b38f6619243158629132d270e19686e892530a341b2491f86da0d9c199834690ff2cfc3d147d5904e0c4437f87a30ee6066c3c8c88d0ea7288449f871e8d7718dc31a899685fb209c39e83110f461dcc31b863505fa265a2ebc38f15591196232841f098d0d261a48a0e815b05f402584cd015a085212bc38b155906d62a7860503ce0e740da88f9127a14ac25585e309d2139c2eb82cf04ca039c49441f18f221aec0f887c70f6a223412b81d70eca0adc0938443088a231c067805b0f52036c57a83150a71095e446872b14620ab412b83970fca1d9409389f48d771e440f887c70b1a1cac518887f055a062c3a982870472095403b813d0fca1ec212bc44f0bee11045208514840b28c436641f18f961e44102874b14621e44446872b03e21f943b2812715b225744dc87b100fa18dc4e541f182de15340e28791041601dc0a2815b04ae140c28485db0702190c228846303e1095e09580770e5615d414387d904b208e43ea809f08562b920f8c1c50a9a008455287b9022e19040df88d30a121a1c34186bb00a2177c108810704b6270c0f842058f6a15343c8888d0e5628c40ca8abd00b60d0411c863315ea0bfc1808765025617ec44684f7041622dc48f8381072a081412b4a31911a051c0a08077024e1d92118c0670ab208c243fc1991461095e44683530faa095c3b246af8aae21fc3574929925221a4350841b0d0e01241da4a5f86da0d940ce8786822304ac0a2811100ee0f9a076c2cf0596055407649ab87220e2c4d54a5d8e562476186873e87b718b41ed891c94a7077c598491d8c5a192c23c844b0bf61144316838b123a21f422585ed02a529062cb858513950bf603e814505fa048c0494a3d89422a0a51dc04d150128d606a8aec936706ec43c82349183230428247838a921e0a4bec0a30309240e3c888791205026e0f3809b030e0b3c1328a7e9207223422289030ec9187e31a897c8b93187c2e4443188621742438c42d0cf221c426a8161136528ae2548460882310443ac489787ca225a513c88d00fa01cc03b87870fc21f9458a880894331e1c3884a0b847e1ff412a49dd90aa08e44ee491788f2066c48b48dd8c2a23724a5c5970b0a006a46cc45d08b603a44ed46998aba1a62383c6170cc617d404e82e88d1f185c2ab88d88cb304d40bf84750c7218043cc87930c5a192c4e78483088204ac58084a10992139424f87070d1e188c51d86590f1e0c544a5427f807a09fa503c71f0a7e1c6a500c15d01f123e6302839d0a8a14a20a6c14d11f127f61fa850093eb26e43d849e98b16174a4f1c9e30ed9240e0e880770436240c58285810025111615b844492e315840e9838f12e124e64d6893893cb07f450049e396b211824eac1cd045927362f6844e938f072454d49b9828a02c40a0429f853e0a4c00a800d002e1c2a4dbca6b0a05) (q (ReplayFast.packedGroup 6 0x155c017427f8a32158a130c619005d091e2aa802e848b146439742098a3208220bfc535005d055e299802e827714dc01740c78a6200ba04bc5ad005d0256297802e811b13c4017404189d600ba01dc519074d009628c85b6802f15440174015862a0d92006c245004a005c00680150e5600ec38e8311008100ee00a8017001a0094395870b0336025c15283c30076255c18f8315012a0d8c147872504f20b0401e86770e820c8419181350982023439b847901ca1cc406382bd0bbd025604b82a5004a1cac00b803b12ae0c7c160819b002a00343858315007a0bd41ae8095048e18d411f8301116e245c0e9858504a1031e399810312fa041204ac0250e56025c00a8017001a1c2c01d82a512ae0c7c18a808d8336091c4dd844b047e17ec180403d86d20d9c14782f4807711ec01d803d117d0106367873e807f083c0528210804b00fc39f80c7004a11f4393800d07b60f7c473813b073100fe0ab80970c0e0f0c06380250e6e11f43988017001a005400f82c1012a0234020803f00761cb439983110e3a1c2c0c988c505e21c940da873d02fe091c3e0863509e208fc3a087dd0602187432a85ef12d1091e0a3814100fa04ac1f5417f808200fc00b800d002a128425487150f82051c59a807d07d5055e52e8025012e181c02d8017002a0034063847d0c4e192c38586b90b0e16641f5839911cd00960128736813701444c34025802e003400a80970c0e0f0c00f8957018e120413f80e505fa1174012810702fa12ac04b80e50c0e100404d8157059d026e1528096804b005c04b8957150a005c0068015003e025c30383c312ae0394063848105fa1174250817f04fe1c5418a80250e7a18544d74025802e003400a801f012e181c1e1895701ca031c24082fd08ba12ac250883302fe09fc38a872d0e660c641b7873b01360094495872509c20c541d480970e66098416188530bce05f405384cd0ac20eec1c085010aea18ec123873e8777010401d83c5139a19942dd866a86df005c4ab80970c0e0f0c07280c70902003400a801f04fe0bf4419831908ba12840bf804100760e3c1b781e70e4a157c1e28b1b089e15f4212841686df0e3c18a8017001a005438a80970d5216744e6866a8633025c303851d12550bf604b86070786005c0068015003e09fc38a83a901ca10dc2f2843b12420b3c18c84ab08a60dbc0be8103020e008c05384cd05fa00bc0f483bb140e0efe1c7844e8777178421b873314c6113c1c0838f0e76196c28083f914890bf617e80c686df098404b83c30e5a1ccc34f869702ae040c08380230d16015a0abc73304c2055a18cc0970c0e0f0c2f2892101ca0b3c130843b086e005c0068015003e09fc38a83a90632079c0f483ab07760dbc01280d70209009604b8023004a210a1ddc72d130a05340118446875705f4290431d91a600b42804319818e1cf417ec5ad15ee0efc227427f8752025c07284a9078e28ac22e8321064617942ee82cf1472148c2ce873d13b62bdc57c85590e4905fe04b80e5007e17c42f4861b0c661d0451c84a91456167422e83bb0bca00bc29182ce82af05fc4b040c78e6e0bf400b827f12ae003400a801f018e05fc2348017001a005438a830d15321cfa063c01704fe255c04b80e505fa181c1e1800d002a007c1528a85059e098418c83ab005e07a451a80c708760c740ab817309910c76396873312c20c9c0be86d10206041c0118688818f025c07282a5059e079c39281e9150a0984020803b106611741ce84ab09461cc4063831d0e76100e06b8a4c8757005c0068015003e09fc4ab82fd06321c542d68615008200fc459853a8633025c30383c3150a039415282cf04c21cb42548a2b064611a4263845d02fa177421c8a390b3a148c39e82ab13b62bdc1d583190aa21cea17ec01704fe255c4dd840315ce0bf2201c73708032a1404b42fd90fa005c0068015003e09fc4ab83c30e6e0bf404685830802108c0a3864b08060fac2c380808847005c006801501aa1c72200c017001a005400f809704fe255c30383c30e6e039404a84bb0b060c5439f849b08461c743b2845106361c5433585a9028e10041f54583812e181c00b827f12ae0f0c04a873701ca02340d3809509760c5439b8017001a0054211801e8adb19ec5094423802e003400a844b086e1174254871506bf19d433242fd812e181c0728103098622ea13fc017001a005404b8607007600f417e805b04fe1c740c9811484ff00ec01e83110e7e09fc08a835f14250f6e06185870b1d0bf601d8017001a00f400a811507b61c740c98a5d089621f4313870b0bf617b417e43db86160c44395889b0e7d0f0e00b800d002a1adc00b800d002a26a41e18a5d08c600ec01e887a87870f0c398846b0e6d0f0e35d846307861cec1ed85ff0a9a1c921e1c463008200ec1c7882d07861104211858307d50f6e35d846307b61cf406185750b360e041c5850109be112c020803f0bda11042b6853a8b3701042cd43db88c60f6c32784e1018615d4280838110e2112235dc017001a005435bc01f08ce1cda2ffc04100761b222c7c59907d5105e22083ea812f1ca404b84170d6e1cfa20bc2af007a00fc17483290c72297204bc729002e003400a809706521d94122c6b71239025e39485e9002e003400a858f012e091438e8311082e1cfa122c0950b1e) (ReplayFast.packedGroup 6 0x1624403840d081e187437b476f8cfa284a3a9c5450a5b183c206840b0a591cc621685d2899b1fe42a2846b0c1e1034266867a8def180432a461382d61fa2308c09f0b5e0e642e8460d8c2221822cac6090b29146630988d889e313c428c45498c1e107204dc54901350f7e1ef893882a318340a8468185e21bda198c2ed066119ee3078a8a8c17182c515447388e628ea2cdc5610b35057e0af8752801b0bac00642318cea08c226dc55d12cd016e33d805a8983130434041a38982068a240c4c1090110d626084348977130425d401f89b6007a26cc4d9003d135e26b801e89ab135400f44dd89ba007a0d0c1a1003d062e0c5801e831f063c00f419f833e007a268c4d1003d11fe23f801e899f133c00f44338866007a269c4d3003d10be217801e885b10b400f44b98972007a25bc4b7003d12d625a801e885310a400f46738ce6007a0cac195003d06660cc801e8cff19fc00f447b88f6007a33cc679003d19de33b801e8337066c00f467d8cfa007a23cc479003d15c62b8819b0cea196c1188633157617bc0cb89b10e55186e4dd86488b1316243da861b0c92016e336867900b516263da85890c371034207861b0c4e1954405470d803a006c00986d68b8f0a74386416b8e62007c2e3878507521114161876f1016025c339883f074a0e9c0bf85f103f605ac04f476f8e62007c3da895f12c91cc62e38785088a1cc42a587ff08a61e62398c731070211c4205840907611cd6206840b0f6a179422d87f88e6311c439845c7881610242a785c707620e04398c7b50d8f103420587f9129a116a2e3c46b0ff1109e2a784268a5b116c266c5e10729111622284df09c21ffc26687990b1a2322266c4450bc210343da87e9083a1fe2222c7b5088a1ffc29f8394888b11143c2855d081e102c3da83950a5a15140ef87e90b8e193c4b28837099a016a2e3c4cd003e171c3a884750cb21efc4058751003e103420484cb02de05d42b887688cb311d44f745c78b8e185614987988b8f019c43b87988b370a7439a44cd807627d2222c7b50a8e0e52213c477143510762358a8a872b102c2078524829b015c0a641a7883a112a05bc41b0932133202dc05b0b8e1f2c5a4805b0b8e18b43e54063930a2ada02dc05b16421a6a02dc5c700c61ed402d87a5088a22342ac8077160a0e54009823f00ee28840a28123034e02dc2c08254872b104403b8395144222dc49987ad034e109c2cd44118be609c41ca844e80c7018c59f801f0cb2171c3da805b0821171e18685c688ab11542f3459b8b26166a2e3c7b500b6171c31c81f112061df22e3c6390d35007e5a186150f3e1b1c31c8681052e0c443b7888d0b8e007a30ac6c70cea1852363c6150d8e1dbc1888b428d8f1e7c09a86c710961cc43cf46c78f3e0a5c2e3417181521b1c0b88280875b224447883ad13b118565a287c48b7716ec12742918312196c30a8b1685070a44141809e8def1a3c0fc890b1109147648486f70a391d4e0ae815b1131007e49f8a21003d171e3cf85c70dd2164c2c088928e83074c2c6855d04a209bc2e545ad937216b40a0473f8ac22ac2126c2b304991cf602088c88e77156c44a43eb84ce080a0cec19d07d51cde277837e8e6b0bc449b473385fa025c33147318ede169c039890686630cc40c685ae8e5f025c330472d858605fa395c5a706050cc6394836506621a3a1a2c33506891ca6176872786ce0db415085b48e4b036c29c435785e20d5c1a3872181ea0b7a38fc26115c51c4618a8a52805f0bbc0fe802e814b08e404f405583ce0a943da82cf12b6055447b892f04ba029402a46b9946e1ae40c6861482cb006411d888d02c91bfe13082e880df22dc03786fe801b003448f4487801a121a103c00d040d090600682408e1b00344104345801a0d122e3c00d0b8d171600685c48e0f003450546ff801a2862088c00d02211ba600689dc8d9f003451346cb801a26aa364c00d15791aee00688a08d73003452f46b7801a211a298c00d0a611abe006877a883b003420e468f801a2b12049c00d01250d1e00683468cd30034444465b801a215231dc00d14850fae00683ea8c33003442643e7801a0f9a30ac00d100117fe00687e486f300341bc437f801a0dfa2e0c00d111d0df6006837c8b7700343fe43dd801a0f722dbc00d0ff516d600687ea8b6700343f34571801a15c2143c00d050d16be00686e88b5b00343d845a7801a1e1a04fc00d013d166e1ca84048b2325643af458f8f52161e41c875e8b0712b40a784c88ac703545044559801a1f8209dc2c304c207f409d455795561c1a118c5b1066e199a017c231005d1556357802e8aa31a3c017453b91ba00ba29bc9e5005d146628c89e28a6b238401745338d9600ba298c591005d14be28c8aa8836714640d942e185c200ba290c7f1005d0ac6158802e8a3b2c0c01744f3951200ba278c519119913ae3e7802e8957146433444a38e6a00ba24dc5c1005d07de0fb802e88d32a840174453952200ba182c305005d111e44f802e884b29a40174423952a00ba20bc915005d05ae0b5802e8803251c01743eb901a00ba1edc70d005d0f0e4c4802e8777254401743a7926a00ba100c201005d07ee0fd802e83ff07fc01743998b5e00ba1b7c5b5005d0d762d9802e863f169c017431989e600ba0fec1fd005d0bf630a802e8587))))) (q (q (q (ReplayFast.packedGroup 6 0xd8a22dc481102d115e00b85cc8837014c1908323063612a4233860712ea13240e384c70aca060c20d80e512321022144c2890d1d108630384670952014c0c081770a7e0464163852308c10e8625483950776102437a86e70b3e10841d084cb0c1603940c141ab80a612a4233860703551076029831b0ada2d2a0e3c1c7099104e609c8842878f077c1638a5b02fd0b3e0208510858b12a423382d716c10aae1ca8a108357079c2a38177023206062f282c508b9046608c82ce82ef12a42f0817708b5046622b811882ef176c28f8a3881d318b402d864880a70f1c25484670c0e29b441888b90baa234407480e70bba1894311859d0596116c0ef82630736148c0bf82ab0a7a131c0bb83950116146429686970d7e0fd41db818100a6000c0f741778952181c23388b90c4a29b42ea8623106203a446882cb04c6177422d85230556131c26581df0b3a0e6c0bf853d11f606ac5478177076e0fd41e941c78156131a0d5c4a908ce22e42ea85dd0c46116c1d086e30e26168a024c4a908ce181c3b1854f036a012445c88310baa2344312862301d2039c165826303020aac26383b707ea1baa024c3a9074a119c3b181b50a9e12a4303831b06460c84024845d0bca177421d82cf1472077c0f081810b3a05fc0d5841f05ae11941db821507ea00b434986df038a0e220d5c76303020e5424586c50502005c10a81c70ee1012618d876106420c8c2338763036a153c25480e501ce0b1416387430e6a060c1ca808b0662139436287170a5a28e420e85a30bc215ac50f80490d122c440d5441d91720c8c18a8a390c0212a458f83a9074a11ac07e834b083a116c22e82c70e621d6c2a7873503060e5426586c5075e287a39ac4a905ae1ce2398c59d05e20a74161817f03f61a3c1b144f1895211ac1d4854909e217742f088b9058e23e2383c67f033e0daa16bc4a905ad1ba623d844a8daf09f451f465b85d60a7432d867f06c9196e33f86d68147040c051810486a70bac0fe871e80df0c443d3806f0eed070e0e180d71085024e29c80db101d01be446809307c20fa41a98715047e01dc2dd87070d7601ba049c9df0dd2056c32d813d025608e40498ae887cb071c4e843e3865223bc1f183e48e5f157c44a45678ace159438647298b3a1c321e5c561085a0f2a386c54514b11c060cc809e8dfb169c180460d896a1832196c189065a0da2379c561119d1bb618a86e5814214da2cac46b0952165236bc5b503420032363c315065a169c32b84330b3a1a8a352c1e70a8e039435446a3850e173a350c18f0342027a1e9c49f07a61c0234fc42d07911a5604884348d23066c1b4468b8ac21cc2342c065045d196651b83650342169a2d6c637025616b22bec041063e232c46d857d0c6a15cc24d816b0c2b06bc35d46118cfe06840c786108a27232c28946138dca1c22150c1a105420da2306c2fd0e5d16261ef801b02522c9a0c2c38702e31b6c1c640a381460612042c08502e101560428054836b02140da4551810a210229dc08512c514de042860c830302140c040ef810a03ba296c08514c913360428804893b02144754183810a060a248c0850d45123e0428ad4891702143454445810a2912207c08512c106160428184881b02144e0440b810a27ea204c08510d10f6604283d88803021424e43d3810a1a121e8c0850df90f3604286f28777021434a43b9810a1a921d3c0850d41022e042808a872b021434f438d810a1bb2198c0850d210c66042892485170214429421f885213720b5c00f0032076204ec01b003a004c2ac408986621ca2043c48f092217f2042c3d307a20f340448087010a1d4c145840b08120e343ff809d0fd211c42a58ae10d8d0276200839105161fe4233816b0bf21624403840d0816111418c808d0dae1b2c188876902520274437416b87a602140448087079a0f44145839507760e041c687ff0b12201c145840d081205ac3c2854d14ea1904263416b888a05ac3f4824705161624403840d081e2b344f6880b02de0e9c29d85510e6a0ee40ef87af059e1fe4072821f0ea110062008aad0ea110063c8880b051619643df8589100e103423a8a6f0ae21da21c6c38d07771b1c14583d307a20f340448087010a0e5623387d6871b0a2c205840907020e3c3f484710f22202c1d8838f0fd215141d2840085170a2c3b9867310150a2e1c687ff072a14f42a6854b0a7e1e143f4842d05160c7c30a85d0851710b423c84cd0916174414f828b096e0eec36583ca891710b423c839907760f2c43e86ca877711e42668065013e058426e43958f0e0e343ff8589081a102c3fc839508c611ec23c83a50ea21fa4296878b0f0a11844b280e5101614dc3d743958ff21e1c1ca877b0fd10e562668787071a1ffc2168791101612e41ca83bb050e1e621cac4e107290e36266861308f20e3c2ad88db09161c34439838c8917122c22447918b1225923c5c40b0812109a3c3c3d307a20f340448087010a1d4e30287d6899b1e2c3f487530f0e1dcc405887d0e1a28a426682fc8f171d4c21684d48f0f10a426a477b88d6103420584090f0d1d4e2c4840d08161024231847b08f21fe43a887e9074a18143a987ff0a9614b42308965076a039440580510f5e14dc3c2452d8a9614b23a9c7530c0a1624200877a8f0f116c1d8843710c91dee4b2880a8ee7) (ReplayFast.packedGroup 6 0x7ce2f986290c561b2c22741f1867e06ca0eec4ef0e5d076e22589bb08a2110c30a830083730314072843e82bb19dc0ae41ab8cfe0576350836a823b225c571411b85d60b7c1b58a0103420574007801903ba08ac357806a821b02342b940f58ac203d2085c2930e7d03d6033847f0d3d0176086810b0eda1e7402e88c7111a03d4391828300ee1aac0e8821b049e2c1422f410d82161db402e88c7021a1e744468a210e45042e006830b0f85017600687c316aa0bbc45a88c716ba150c04f888b0e450036006805d04460bbc08d810b0355017608e81f3001a0d4c177805d03e207440ed80db01ea0d1c11981df0f3a06e43cb41f3801a0bbc0d688af068e0ccc39041f1853a0174177823303be07cc1a987230e0606e406d81da80bb0d4c01d81f311061a3c177847d00ba2a7c2e08347115d04762b081f3023a07c410383450e29081e00681cb068a1e9a0f8c11d03e607c400682070e46072c3ce4207840e11ec0cf800d044a0bbc383867f0b6a083621984dc840f0d4c0fdc2ef0b2904760f882ef023a00341a281d10f4e0d4c00681d105de16543ce411d833e11ec08e41f381e6076a0f8c00d044a0bbc0f885ed03b6112c16e820706c507c6006821905de09340f8870303961e5a0f8c00d03a21e5a0edc2ef110a1a3c089411b801a0bbc10b80610b6a0b7a006c11b001a0a2434041b988d60e742a28603131d06ae03081f0823706e40d581f90d1e0bbc0ed811b00c208740f8c5b506c5076e0d581f90d1e0bbc07a82db068e0d8a0d5c2ef06ae08ac03085b5035506e610382ef03720d1c1ab80f5043a044a0dcc20705de0d8c2da806104560b6c08941ab8d020d8a0c0c3f707e60ec20bbc44306f904e6217809e823f112c228844307220df206cc479014710b426e409388f200d2029c64f0092066c02987cd0b5d014e33f819b065a0da42d3843309b20b9425f404b8092014c3a180e508de291c29c88750ec20c54191832103be028c06880d700961d6c0498107008619fc14e80d905420d940c7809f0eba08e417f82770b56047c2dc822904a1047e11c822f03e6074438e8619019a266c173411986260f3206cc67f0add012e3a18539062a21d43b182c10416122c17a804b020e05bc33f836681270124029874301ca14e452383150ec20b040b7875d0cfe00f2040c6791425014e02480530eb6020434d819f0eba26d418a80930b4d0206024847b0eba0b6422540538092014c3b88081033e1534303847b01b21dd43ae86470c3a29d42ba867f0d8e212a06cc67d0c3502063b0869b16560b6437440538eba012423d89bb114e215c43e85ff02ca1562024c11f01020c4406c811903261d7402980490eb606040dc405381020c44029811f01b204640c9860709522b343ae868f04720a342ce8315078600ec27884210ece076c3b8411980a60c6c303841d023e0204254831101b22b342ce83150c9e13043b081f10d9a1b243be82930e8208e43e384210785036620e80810622014c18d80d9040a1d8206cc053023e0c540bf8177037203643bc888d144224fc38740d98c0e119c42184a902720204152841d07f6047c07e8acd0622014c18d8323064206ac205839502321ab4362854f01b20a040118214835706ac303846709520204566859d00a62a3c16b82c5041a14f41e341b98c0e119c2548081159a1674188811f01fa0a9420e83fb00a601243ad81190ece06ac54782d7048e0f1c106417780a60c540408311023e05fc0bb875d00921d6c0c0c8b10ece06ac251417780a60c5408f817f028e050409586cf03761de445581ab0082005c28941398876039c22e408181021074029831b0f96047c3038467095205bc0c9868f09961dd420c813903760a340c081ab02ee1e34178873f0fea0e7447c82c70c15060614681bb073206043c681c51046150422b4181851a0bc416181fb0459020620e805306361f2c08f8467062a12a40c080810eea04e40dd817f0f1a07144118541082d060620e805306361f2c0c0811e8103047c23384a900a60c6c30382a501fa04d40a3841d0f960fec18a829101422a3c04087f5083e06e4163845d086e177451c859d078e14f44c041b988ce099a040c47d04ae06e44dd8a4b01010a46254831b06460c84148840b0116060c37d871709ca127c29683d70b4628e2148c1c703061322133c17f0f1a153c39a4181862a06ac3c6817f85e2119208fc51b0622181c2548acd023e0ea4240841a823f119c28d81810c0e12a4566861d054a1d3c08f81770842179c3ab8437077d047e3038467095206043a78053054a10741fd82c10a362b34188811906361d2c3a180a1023e0c5422d80db021e091c0bf411f8736047c4fb417f8b3a05fc14884cb02de0504091809f04ce07ec46b429188321d1c446874d1626288403b829082330c84191831b095204640c1893d09ca0e8222dc1810c0e119c254851b159a167443a846103be0e6c291817f08b6091c3a7445b8c0e119c254845a8303181c23384a90a362b3402980e50302116e22e83a908b5146e3038467083a014c254875901ca117421b85dd147206041d48481089514660f88760830312a407283ab08c20466254818106420c8c4ed81770a36148c08c404980921d6a20dc60708ce12a4029818114da1944190841b092a126422584370a9215a42f34465853a)) (q (ReplayFast.packedGroup 6 0xdcc0b5852b106a0554274803f062e013c0da80e708b2029413e8351072a0f02052c9f304261a245478330809f151c41a803f03ce1aa4303852b062e0c6c0aa81e70a8e0d3c02783b907761c2437380a5073e0ebc1a68212809f1b5c053804f014a184c1cf40a585a2132a01fc0a50a8e20d40f386a902aa00fc0dd80ff00b6197201fc20f007e097415540ff80a603fc052858d02d6137c0f385470d52036c1888519052e094409f823f04762b2c28a871d135a0adc098886e827f02942c6829704a2151c41a831503ce1aa406d80690c0e064c51985c500de2b34250823902d903fe052858d0a8e20d418a80690f960a5c12880ff06d219d4415810f8092205207fc2390d1d02960c383090f8e03fc4118547106a0c540f386a901b601a410583a10306028401f81bb062222ac3b8888d021e1c6c03b813f014a16ea1d0c321104a1f1c18885710ee1060e184818701fe208c0b584e70a8e20d40f386a902aa181c295837300d203f41dd83b90dce1b4c188832703060124115839f016e1022184c18701fe0c3441140ff9532061c412841d102103865018ad680d30c243528309076a079c2a3820b0c0e2ad4354837302d614ac41a84e907360384231806910b103862a381e70742097407080ff073e1b843738687077601140118a1c81ff097407081e70a8e026c05480ff05560d4448740a981520af448743b58612079c2a381870d52039440843a18f0627cc52840ff820203fc0118a2304ba0c62184c3a10612256c584831501b605ac26f87590622014c3a1810f0b1a2234565874c80d3156c03443a1830e1d5a184c18706110e4611f8052865b0cb43a5437d8ac214740dd868486af16d41b2432386ae19f4191874a86af19342e18648868f10b4123861084430e7416e415d873a0cd41d484f709c21ca41fe855704fe08840fc815c868b164c029432d80a60cb459f8758865b0d2c5674323810222a2189c59900a50c262ec8756860b216c02942e5819a113a16fc58d00a50b7630184bc85b71a8c02942d98946014a16bc67f0c22174c26c84b70b5d073e0e78052858f0074009801b06f50b160bb844a83a7074c02940b58ba20ff421a80bb012202d4150c8af041105b60b6809e8523080404f428f85e2067c33b836a851b25dc0294289879a1b54192428792f2014a141cb1f038e0e9a083c0a9020d0a0631988e284cf0a5c0294257850e1f62121c1c7163e15fa11bc985093902ae1478052809b01341da80ab020d08ae2528a6083bb09942a941cd83161c0204cc1cd03b9014e04c805284470af406889b70a061264266405380a61e72015c173064600aa0b3c48d02ce12ea09cc6a109ae137425c8138843b21e42b085ca8437120422841d987d2273a0a7c687029d056623c8a7282a30a9443a8b3102aa0e9c19886c30d0e271c11b409981321e3c50986790cda07643d3402b81c205442568158804f0e1c01580270211007e216801e82271c94089421582e6129a103c5c90c8615e41e641f58d7a0cc20ecc0490f3906fe0728a82835f11ec43e40538f4a02643c78311035e1b343ae80530f4d06be31c8311035e1d720d8c67305860e941824029873209da011c023005208420d7c5710d9906060dd811a82d7181c2a3885c829f102c206411b8a9e27c207cc67f06ce0d940c785ae8133026419482068133085411187a7040e1ed41a580f90132003443c82eb0aaa053c3cb85450f3a0e740c0859513ae13dc33f81df0235053e103834b10f20bac2aa800d0e8e15d43da856102c6053c3ce41638cfe1a2a0a7c46f0aea187451c84a90b3a15942d085cd0832131c26583f9092a05f40a78a14813303e42ba82230f4e187410387b50f261de40b180990f4222ac2bc857706221d740d7879702d619043ce8a3908ce0b1451685830afd06be10387b506960b040d786410f3a18742358a3911f60b145168583093906be103867f0d22022413c85df0e8d05ae33f819b01b102662ba8779055e06bc0df855b071e232446d8aff0a2e17ac2f881b102d6076441d8099036506fe27b857502c61ed43cb879d03031e4c235839d0ace06041ec84af11f906be39e841702d60e9429841638a9e15342a387970e7a1e8207cc0f9043a058c3d082af162a07d43bc85470435058e103854d0a7e08aa07cc2230f4e187410387b506221d7432182af162a03e40df859f02c617ac2f685e906aa29243ce81af0f42234c27081c903820ae428085e707ea11120d7c257048606bc4d689c90b1614520b1c20702c61de44f087a1055a0a020dfc3110eba06fc0fa8267055a081c140c8ef0a5e06cc176892684cf187410385e910a21e742d78a390cfe1a420fac2af040e0d2c43c82eb0aba058c33488e503ea17ac2f48b1d0b121c2a0dfc2070f6a0d2c3d088d3115621e41758163042e17a41f140f984461e9c30e82070c861ed4188879306a6086c3d088ab037e045c281865509c6121407c84008437005c020857d043506fe3bc82070f261e8445581bf022e140c51685e309c6168c37582bf0e32290420a867f01121d1a12bc8630e1508ae1a98778845319d432f84b90b5e173a112c6750c5e2a8a111c20715321e942b8821d86221d7210dc3df1391085e0ef899103f9085607487a483db0e7c292852904c607b207cca390f39026607c892701320c22103c0e90d99) (q (ReplayFast.packedGroup 6 0x144405986750799003e16f806f001d0066507823b056a187c37e81a50471003e05b823d0ece1d0c00780190ebe026c06880dd11fd00663a180510a9e02a40ef821304f208e411d80190e3902a615780190e3a08ec4c1401987860e5c557400f8e860cf405b823d0ece003c00c80bf01361d7c194814a813701442a784710ec6070c377809b037a03841098b3110ea0974054831881c3079c245804101c1026e04d8416816f0cf40e981b5039e1d6c38e8177056e02dc194815101de1d7a05bc0b700df18e403740ef83ba010413285fc816f08f43b381bb03a61d6c0e781b50e3a0cf405f854f08e213dc3b187430bbe046c028827901de035c0a5875f05ea07843778363082a122c0b786df15ae02dc1c4414b856e05dc143814b019212044408302829705dc44e8619135a120422640ef8236077c2ef825b08e20cf41a5884311fe2a9c4e9875f046e036c0a580ef0fde23ec3bb423d871e113c098c5f70882110c027871d078608f412882e6825b0adc180830301fe04c4096809f050a0a7c03a81d6874717643ba432b920210041f889e685ab03a43ba41dd84c20772149c2df082d0996319818c83bb07743af4253865e18cc33b86a10cca254c25c85ae845719cc04b873309d6199c31882e709720d1421482da80df01bc34d41dd85fa0636025877682a30c54194895b0ebd04be0de8318819b0c341888761025e1d0c347825306560332097c16f094a125423a84c8819b120c18683110ec21a3c0c680ff05fe04cc06682770509015e18884750af215dc31e86410ec61ed42c1808b0552034455282bf09f613f427f85e7087610f4062820707a2040c082869d0dc20a0c0be84c500ae28941d883a30b42077432b408b8f6a11d42c1812f05aa129411582650506071c0458687093a1c5c0a881e90b4504be1c6899d0f6a11d42c183d1132a0a0a02cc31103a20d141738637052e04bc02c861907ce0c0a097c31100de1d0c16f8771025e0f6420181d1068a0b9c241857505ea1d6c20d80f880b30c4420681d1068a0b9c31b80c100b21a8407f817916460c0202cc1d106220d14173806f0e8610340b7844105be1dc409783d908060d2c2c784830aea1d8c20e841f02c2068c050829300b1107e0e88311068a269c1734059862201bc1a5812f0b1e099c02c441d83a20c441a282e700de1d0c206816f05be1dc409783d908060d2c2c784830aea1d8c133815b03460284149805980b2077c0348874852711d43da853d0586088c46984e10a6e040c0e081dd063104be20681d106220d141738637052e120c16f87710aea01bc3a1826711de04bc12c86190d42027c010841b0eb60bac1b285bf052510360e88311068a0b9c31b829709060b7c3b8857500de1d0c133834b06d20d8c33f840d0b1e23bc17586190eb6008420dc54d044627e2206c311083501be20e8311069610340b6858f065e01ba20ec311069610340b6858f0837099c1b4867500df01bc025c04b0ed91036188834b033e1a3c0c680ff06560bfc20d8133056e03244cc830100de17a4587840c88371a3c07f832b05fe067c188834b091a18dc118825900de10362c780490ed906760b682af0339102e16a84a5163e12721fdc6950b990fe619480a4809f073c02743f580de03a441543e3885227a21ecc34b054a163a1ebc5a7034209021e6c9450b9907c61578303124e07c2150c2a1046509b62ae88ca84d305f4205425784da09a4073417b8b5a05ea029c25700a5042e0858052878f196402943c39596014a0bdc17b00a50f0635c805282cb059402943bf8e82014a02cc05900a507de0fb80528773121c02943b58936014a1d7c4f300a500f601e80528743288402941118222014a1cfc94b00a50e56433805282ab055402943738d32014a1a8c6b700a500e601c805282f305e4029434f89b6014a1a6c97100a50d264ae805286631a9c029431b92de014a18bc45300a50c264468052806300c4029426b84d6014a168c7d900a50aae4de8052852f25fc02942959006014a149cac700a50a16404805284fb268c02942779336014a131c94300a50966461805284ab2294029407180e2014a125c24b00a5094e142805284a3161402942498492014a03bc07700a508ee11d8052849f094c029423f84aa014a03ec07d00a501ee03d805280eb01d4029423d8b2e014a11cc25100a5075e12c805283a3160402941cb8396014a0dac1d700a5069e1498052834b0a540294183833e05b62db805282d70c5437285a682ab13d411e40bb83be02ea039c07300a504fe13b80ff8472014a076c26304ca2cc2011c1e70046248a075c1c51121039e127805281830744029405d8f5201743be406f8c7201bc33740a7834e014a052c84b00a501a63a180e50ed901561528955109100fe02a803b014a014c01f806912b60c5418687c3033e19fc42540a580a60294034803f0c0e151c0f38a67061a1ef40cf80a7145e256a053c67f0ce61ef407587f6814b00fc034847f085a06944ad8187062a0c343e3867f007e01a43e388191095015601d803f00d2079c2a3860700aa205453387f508fe10b40c381a51045015601f8080804707140118054809f0d24029403f83ce151c354803f08ce05ac2f1860700d203f4238852b073e1b9c35a80ed0182137c0c388110fda210c0dd873a807f079c2a386070d52) (ReplayFast.packedGroup 6 0xb5e16b8450866b21f41ca432f88f217cc46a8270864f043c3db4325824e050214fc1ab053d0c7e0db822a854307c41b442758f1a00fc3db406184ea0094150806104070814101809e863b1584216867f10d50c660d581e90461031e0db85f1036206b416380c686130d941b4868f05e90c1e1238430860b0bac14e855485fb02043e542f981021f2c1088213013e0c440cc42e780e6003a172c7cb103e1f4a171c47b08a2036416bc035028d0b560ee8286859f01cc0a342ad873a11b41d9429f83ba08aa147c23b02ca03bc183428d82460bfa141c39502ed0a06093876484ff08ec3b24265824e0d2212ec0ef0281095e0b382308397072c060876484a7074416d425183ce08aa0a1c479099e173c0a185d284431674110809683470d144e5414384fe025a09ac135034501fe09a807e826704d4099400f8286003a0a2c145001d062e0c5800e8333066400741898312003a039c073001d01de03b800e832f065c00741918322003a0c9c193001d0496092800e8247048c00741218242003a09ec13d001d04a6094800e824f049c00742498c9e1302012c64f004908f633583f4846f19841fa42318cca0fd2115c66307e908a633383f4844b12e41fa421f8cee0fd210cc35d07e9084e1a083f484230d0c1fa420586720fd2101c33707e908061b783f483e30cbc1fa41e9866a0fd20f3c5b107e907862d483f4812f025c1fa41dd867e0fd20edc67507e9073633683f4837b19c41fa41b785fa0fd20d8c63107e906b631783f48357185c1fa41a58c4e0fd20cdc58305050656270831c831b183c3864187840a1a6a00cc1cf003106161b88184823b0ca408e417b88ee243a086c6350219059615a816482c70a740b14071834e0dca01cc0710071033e27680ce822317b4267844a8187073400740b7896a0fd2037c30d0616003c05b862d0186044454b806e82b7044400740b78616003c184830d02f61e5403b83a1028a056c0c380b70319061e184817b0f2a104417d82f9030d0636185800f06120c340bd8795074201dc0a2815b160a014a0bdc2b702f5061e1a8828d12e505a61f083de80eb01d4202840703ad023e047829f00e203040eb41678c660fd20aec62d03b2192a086c391021905461f783f30a11052e33983f481730a7433f80b8828f051c00741418282003a07bc03b0789015e33f8056819f09441e140cb8cfe111c1cb82cf00820e6418f86a1135a110416b84330b7a027c25b84d708f60e9406582610c7614c407b8087019d032e17082f50bd2032c0d5414987d60fec1014139836e15ca098c6d1064901f603e800e82571104157892c8227187451c40f981021fd2077c12b001d038607e8858819b03fc350803c819712dc42f40c984c214cc17140b9833e20f205bc29f0182039a059c5190ef902c60608178814f12a43c440a38b4e0bfa04dc60d07e9024e0ca800e80f726fc18382ff02d2032a01bc69b0612029c225817700ee0e8422881cd006e095a037c1d9013901a60de81e11086285c43a405980c2044a02bc479068e028a025c19b001d00ce33f801f8d420292007c33d04ce007c16a800f0eb600cc025875f0cb60d4c175800d050e119408e815f03f2068c01280b1017201640eb82190b99012e00f818c8067007c3bb833d0652012a007c01f0eee012c105833d04ce003c3b881c500ae22441c08069139a00ca034c32906c601a42f4835504b212ac347811c80d30abc1948ae3115a12ac17f80c911e5015e0078771038a0cf4194854d04ce007c3bb82d50696077401980a90e3e22b41b181df0402036c0b7868f04221d0c02284750206015c066822280670cf410582ed0e8600cc034844b089e003c3b88aa5038a0cf4194854d04ce007c3bb82d50c3a0d2c3b183810a0a29d402c85e309c615e432081d70806022c0494069867a0ca414382670be61104221829705ce1c741a2807b03ad00ce19e82ed06520a1c157800f138a01a438e86bb0066076c22785f308820d6c1738249149e1014240842880d308ec0d688f4803f003c3b8806f012e14fc2ce876d0c0a138429381df067a0cbc319801f0ebe185c57182ed05d607c200fc00f0ee201bc04b853f0b3a1db430284e10a4e077c16e8b570b62007c233833d0cea193c1a58763054a061c0f581e90eb60a742cd874300d22484201837d013e0524207832702fa1b4408180d10d1101be00f833d0cea18cc19782810cce17bc0b38302803f0cf4197833d01361d6c14e806f0ebe181c1478743003e12843b6806908de11840598b57036102ce33a8479085a1bcc09c401f867a19d400787710462199c350859d012e0b743b68b5708f2007a04dc33d04ce082c037833d0cea0cbc07c8369033e0bd2037c33d044a026c25a82e70852185c0378abb068a08a2037c09b0eda181419e8225096a0b9c03783350cea003c3b886a1043e0364231876702ba08aa04dc617067a0cd4319835e80df099c19e400f87460cf4007867f04ce0b7c04d81d3077e01ba04dc09b001e0cf4054875b0cfe0544052819f0d42063c17a80ff04b20bfc31b861f05ca04ca054c67f07ae03e204dc2ad013617ec220844302620594259409b81361ddc02081dd0bfa0abc025c04b0ebd026e0ee800f067a19dc319846904a5003e16f833d001e1d6c05580b7047203fc037c0ab03ae0d3c2ae87db060a)))) (q (q (ReplayFast.packedGroup 6 0x2a1209bc1bd0059034e55289f9057e034c48885e3054e2302099c3150dca080a092c09704ce091a088c1f1005902ee0c483a2811f0d941b68197040501d60ed816703e209441b4823102c20e8a016c1cd0059019615b8264807300e408880130bfd017e0928140807303bc088814500ee0f9a017c2ef03fa09340e5802e805b01bc099801f00a621e410280fd0f960c44016853d0a961ef402f816700ea1ea4179823504661c440bc402d862203f443c847500721ef42b0805f005a125403a864100c901d60b382d5055e050c0cc89cb0d9601cc1a28a4e80cb03f43d482f3054a26cc20181dc805b1ef402f85610626059c43c802d0aea019416a82af028606644e586cb00e6293a032c7b50f520bcc1528235046602ec06082090eca0adc1a0402d8b921ef402f856102ce21e45208a77136e00b40dd89b3030a08bc17983ed05a60b540a1809c80bf0c4c032805f026e066201cc31102ce00e4320808f05aa0abc0a1819913960d142158074811f03f401c8641092a0bcc07e84750f6a1ea4152840307520c440b381dd0376023c108834503a2027422080ef092612840df87c283bb088c14c408f85860a9411681df07621f0a01cc3a906220c4c0b380390aea084c0ee82d5055e050c18181991396049c04783dc84270c4c0b380fd0f6a11d43dc87a905e60a9420180bb042203043b282b7024e066437683028423075c11c807300ee091420940bb82ce06dc16180970b9a106426384a1047a0c541088213059602ec04f42058f960c443a5820182220bec2ff41a5836e0d420a1c1dd028504ce0e6813282230444168419180de1f2a0b8c0510f76046a013c475148226dc28485030932138c0b88026831f0c44059414381de0c0a099c06f0fa202ca088c1910331016e100831e803f007c0d28111043e192200fc01f0222028c15c801f0222087c02d820505e2059c10f80cd007a0c040c785ef028604ca102c21f036302ac1834133843e059c066830105fe0adc099401f8222087c00f82b50222087c102801f8362007c088821f044a07c4114859d04ea095a112c7b701fa128411285af102a11bc0728831062a0be215ac167063108160d5820504a21a82102c21f03d20ad200fc111043e0ae4102822903ce007a12bc1b704ad081610f82250b5e081217cc21f02ce0f1c066835a840b0c4418341b1840a044410f82f90e9207a4185818f0d42079c1af82290be606c40d684d109a6112456083ff05b50c2e088821f03d20292183c04b06d10be608882e583e2067c10f82e4840b044410f82050316067c0f882e588f60da42d7822509ad0b8e0db81ad043208aa102c3110582081215cc1f102210a360f883690b5e089412b42058222012c10f828d05ea00f4102836c851b0444025821f08f60b5c22884dd02820ef4146422184ce25b20d1c2ed06ad0446037811083330df40cc411182220b920a1c0b704610446188805302220b8c3a5814b03461ef407087c3074a088415c81430f510ae63da82a512420ec4072831503be08a451e872c8287059c12c82af028505e612580c10bfe0cfc3b2403982ce092c3dc89b714ee190c2e481bb038207241c083830c42154405f876500ee22dc01c8179060d0a5e3da82b90c7e179a129c56b0b490446129830b0221094e088831105c90446088823780de1df2088c06f022106661a0809e83170c8c3ac414386fa027c0398199028d0446171874b00a607140d187bd068e15d42ef82790222062c0cc82f9052d04460b3814b0222050c1a484d90832109c1ce81b7046d04460a584dd09ae10cc112811104a2027a0d1c14b01b210b423c818b0332135404f80b703ce094c0d182da868f052c3a588d3036e025c0b3822b053e0c543d48a8506910b8e049814b05c50a7e0b3829e8627059c125430786fa027a168c37d06820e22146c9bf022909460b3821304a1098e17681db0781091e0ed8247060e0ff41a340a3843e0bac02dc0ab078d014e029805b0622208a02cc31500b2080a029c06f00a61f1c051835906c2065c0c4809f01fe0bfc0778127027a098c16840a38f8e0eec12e8267157218d41c881d102ca08fc1ca80730145014e3e3828d032e062404f85af0b4e03fc17f80ef024e04f402982638162098c38d428d8f8e0ecc3e38369062616bc11d828c879b065c0c48297813e059c14b80ff06820bfc15b813d116e1aec073436786ce081610285ae878b02ac175836287670b3c2d343138282051c09383b285af11ec16b42b586d208942d7405b80b60c4a147c073032e051a125c2b5051d003e07782e7001e169c12582fe862719140ec831314ae2ae20dec1bd14250efe30e8495094a090a01fc59d007e025a091c12302810eee03e8146876701dc38d43b18c0e262a1abc7270312065c2d783568747065c04f437d82ce08441be434182ce084c1a043a1843204321cac0ef024e2ae438d839100ee08fa1c4c2cf013d0df6091830286e712c4257896b077615e44fe82068487160c121436f88ce29521afc1e9035608aa1a3c1b7012e080c063834686bb2be41aac0e5102908de04b823685f701dc06081a701ce0bec0a24351812e08aa0e6c1cd14250d2603787c2868f025c0ed822a868701dc0a3434181fe0c0219fc12706050cf60fc889715bd0ce603980770b4e0a5c3ca82b7024e1caa19bc5e315d5) (ReplayFast.packedGroup 6 0x2ac1f481d10c6a0e440708239047e0304039874d056e1bf2066c085001600542c38049102a002c30e805303260eec30484e1054a179c21b834315ba064c23e80cc811302141a580530112163a042c085033a039e1948287012606240cb85af013e096407f85f30c6e09dc56040e58c5a2a5c32581d902b62b0201ac193028e0d0c072803511ce113c2f9828281cb11f40f98335023d024e1dd80e50281021604280930ea903960778ac0812702140c983bb028203bc1da8930810b005400580490e92064c0a08343024e039a03ec19302d9013603e804c80af167416d401580de04940918639010a00540498186802b02143dc812500160054029854d065a0714552813708c611e43e187bd00a2177c02b858f01ca041c016405780a6005404281c50246082c196813708f21ef408d81df0bbe09e43e18aa50266049417b82b100ae00ea09bc085024618e401b413380a2014c2a6800b09c2063440e82ad0b3e078c1c2848f070611142578548824b0c44091c08500de0bf2090c19f08f60332042c67f010a067c23d80a5814a08342d340f593760962070c63502c902e637f81210521021604283110172099c0704085810a02e41948033065e096205cc015041602a617a80a8810b062c0298015038a02e407c85df04f2021406a80e18096051c03985b50cfe0c1a042c053038a0afc029854d038a178c28283710bbe046c0bd8aeb04b6267404240b98316038402580b900cd039e2c8878081c3005402980d512461dbc3db40cd9376092c06640d9824616ba066c14708a2050403b812706f102e60ae814707761aca033c1470776013613883388077051c0a08077050100c607f85210676249c17f4015810200540188b3a802b00c43be803b002a0c4406c403b802a00ec01882370062099c33f804d05ea0f1a026c67f04ce00541888329060d00c60058053034e1804018847b009a158403380f507960e6c1c0838b01720ed443e82c68173138429f889103762414117404d8062005401dc31101260b5a018c031010200ec23c8036807700c400a804d0172002c196805309c201bc01d40b9874a0bcc1a4806f065a07dc16181a70f520a9418883b103be1cb456482330ab20e64035812701860b9a01dc0e10c021ef43e187a9073a0634072803a809b002c01880150c0202e4160800b065a0384300861d00a6138429f834900de1ee43de8311031a2bac1ce85a10b3e0cac4ba8579019a12bc1b9838d009a267422a40cd873a180449d867b08c210e40718288817309840fe83a502761cb42f885f90b3a1be418a898c80af0c440618399067604fa01dc4610ca6246a018c0150cfe0c44014c1b100960eca00ac08100de0bf43c680b9010219fc13387590cb61edc15280150062205449083b1062a077c01980cd005100c602980810eb21edc00586010fea038415284e1102a03941ce818d1242194c23040158102196c3db867f04ce002c21680d908f215840b1831d068a074402b84dd004a0684139826f102a00ec0188015079201fc11380e68233002c02982a508061804270853f0232125424c864111a6088c28081c1030a1a0c2cf80dd12262b3208cc2a500161874029860109c2179c4ba85c90af20efc121838d01f606e416e86530599044600586230231040604f80ff05fd036633f804b01b1035e062810280d30cf405d403d956a03740f7847303e900b630082a500d2070c0a7402386420a2a005c0230622002a011c023007a00b2047c13d05fd016606b81dc807b076c02c8189032e027c0f3829f04ce03f401e4023801600b4011831100eb076c133808e8047008c005820b005a01d417a8311011b0abc088407580160c4403a403f83e2059c10581db04ce00fc184822b0bde0d02044c1c50a9a050a011c00b062200b404481db0045022601680750e8a02ac175803d83e2076c01e4075805a016e0c9805983b6099c15040238046023c05587448047023c0c98366803f1334281400b805a007c0298137001601642a681c5004611d40ba80d501a5008e0ed8759004602243db40238046059c0f881a48047008c1878814804715340114059826e002c016801f00b207c40ed80d50f1a02ac1b282eb0f6e2bb440a4059826e1d6409b802d03b6171c3c6400b80a604dc016801f00b21d6403a81c5154a002c09984030202076c3db81e9035611d417181250236177c13c825b06d202340c4819702e2027c2fa805a824b04943fa41018eb2002c3db847503b60402099c2a302230a3c0cc41018eb20714448838103d206ac1ab81010bbe09e41b4816f116e05c2080c1c50eb2234c3da889107ee1384552854d0202044406b82bb070e1a0c36c81e30de2083c29382c904be094a088c2bf020a0a9c022868282031d6455281c50416036c0888403057e1a0c0808940822306ac15182e90956059c1ad400b8eb22a942a687e30696070c034800a80eb01d40ed802c811b1f8c0b7817d02e60eec0a38141074e281403b81290d0e06a43ca4075805a04dc3c6805900a602340db878d015601d2046c0ab011e0bac3db82a50eb21f8c2018133007b0f3401e4059805a076c02c405f836e023410c815680b3014c09b802d00b21e340b0811103260eec1718369140a017c2d7416183461edc0e2854d01fa050e1d6802280b3064c00682f102fe01643db4015802a)) (q (ReplayFast.packedGroup 6 0x674004c00904f60c4400040098ada000400483110f6d002600580150092001e00083111029000e0008003000e03a400a8001001211d40024009802a014c00083110eb205d406a80090f1a15340e280d280130004005801506220ca43ac80530c02158c0ba82eb06a60f1408e88150a7e057c09a82170952038c050859f0b4201e2003c0e90ed5000e07480010006001618887588007000418887b70002035400a817508ea040c188835480030004001806f0f71000e074800103220c34002800b0002064400182c1002a014c28c80b3000e234c0dd800900ba0bbc2ca810b0f790026005832d005625d2003c001002a02cc28c800b0322187400182c104c207f4003805d005e12a41d286f70b3a1cb2003c0030002005405981fd000a002c0c88053065a11d44ba8495055e07dc01d816f000e002401681dd044606ec081810901b6010c06485b3058608ba004c0530016005423a89750932125401381c103920af4047810301be1f0a003c0150002002c15780b303fa09840c8861d0a7a108c00383450f86027445c863701de228a002c06f00a6000c2ba80010322001c29f84e1002a02cc0d385190af215dc005861d04920b04002864115d6002419681fb00b900260008575002a002c029808b017e0aa406882bf0376075c11c807704fd001e00080150166002c12483af0b3a000400a81910016044c3e140038002000c0378b4a800b014c2bc85770aea002c30080150f7a08742ce82dd01f62b32001c00b0002064400a830d0f5201243e140018ada00041b880530fc6001400180eb0efd000e001800d003d001600087e30006014c1ea83cf06e2002400283530efe15340e2853a8007002c30e80010f56002c300837706ea0a942f340018ada005402980210a9a00d4001800708ea002c0e28001015a1804160834b007a008c3128215081500f6029854d002a002c0a8836f1029008e02980210a9a00d400181c500020d2c088803d09c6140c2ba8022807b0f4400a8475001618045a7819a8003000c0038021006a0b0401e8053001600540e2854d022e2a9423a849f07a61c1427186230d62140c2b286f7147212b42618001092d00f6001848304d6008e0268085028d008601a8003000e03f400f878c8007002c30e8035002a11d43008053000e0b041a580030a9a071455280210c8617242c180ad007a15e42058409141a096c1f2402180a6153400a81c5092a190402c89f880030004022857a8007002c30e8035002a11d4300800705820d2c010802b0b06008c00184a5038e102a001c0530016005401a86010a7e18741a5802b0c8615e42ba85c904ce11d4103838d07a21b04371819b0952000c01e899d017e034415f81bb00cd008e0118034800713840018aeb03d900ae029800b002a1384300853f0c3a11d424a84990c82234c0ca822303820a5c03180690dee24ec58f859f051100860058015006a187423a860100a6001c1a580210c8617242ba857904ce008c015854b005a00f405f80d100ce0aa4486406783ae08e403b823b0e1d00b619b840280570054005802b0485008e07e801e8043014c0058015006a187423a8601000e0b041a5849500460084033802d09c6140c0e081c9057a0a5c031806912762c7c24e817d151e0422034c01508ea002c25484c301ae0792016c00b002a126424a861d0c0200b2033c01509321254005861d0c02014c2bb802d80562cda010c0530016005401a8499092a187423a860105820d2c29e854b0c8200ac566893b163e2cdc2ce84e307b6008401683870a0e0af414b8063026212744e380c5075500b636f86db0d3a04c4041814c804300840e4817714e2141a015c015014e002a011c2eb06ae0c142da8359059d007e175832900d20f12003c035002a002c0298475000e1edc00f854d154a0d74016401f80a6001c3c6801f09c214fc0558053009a0aac07f80bb00cd007e003878d009a019c0a28189032e049c044809e800f007c01a834b0b1e002c00a861d08ea1804029804900560a94201800709c214fc08c85e70046125424c864111a6088c0e081e501ba2ad4081847303d6130c204859f0ded008e152800b0c3a014c300801509c2179c23a8119080600ac4ba85c9007a15e406e8ab5087a11cc0f58408800f00540038093092a126432080530a96002c00a82a5080600ac024861d08ea180405881c1057a13e42f3802303c902c6029800b002a0a9420180490c02210c06884cd092e141c24886dd070d024e029800b054a100c4ba803d09fa0344421400780a6002c00a82a5080600ac02486010126001c01e8495093219040ee84cd0382271c058403d80a6002c00a861d12ea17242bc808a800f0054005800701ba00f4190853881270a940058053002a100c01580c1092a1264320822301260772060c0530016005415284030c3a11d430089750b9215e404583bf01a203741e8810304d214e2049c1c10125007e005803500a600542a6847506960714552858f038600b405684950932190400f40b18d1a1242049c01508ea002c047802381ba040c29c810502fa008a047c053099a1a0c280408983ee02c42ac40858312065c2d785a7013e03fc047823e806b00d4073807d006b021431c80e5006a0216042805309c2033429f80890e8a02ac06080930312065c04f85a701fe0bfc09e82aa8183) (q (ReplayFast.packedGroup 6 0xdc09480b70925000e0058005065a003c008806f000a001c00180090a8a1df40288349055a0e040178015002d0046002832d001e0014003802d000600242a2802f011602e40d38381007a137c1a482ad091223e2007c0050c720924006806f000a18e40c7400d800e00b40178071011602e40d3808900b203042e5843501220092005c0e9000a0642004c00500de1ef2002c00500160b94008800d00160014004808101461e32006c0050016087c00681e903560944019400d80160c44006400b800a002c007801304ce19fc3b7819f0032060c3db401980aa001a009c00f000a0c44090400f8016004c004c005001203e4105867f04ce00640258307001e0ccc2da843300e602f4041806c8033062c33f820b01aa05ec0b783f9001d004e18880070016082c30e8603000a006433f826700260c1a00cc04b001d004e017867f062a0ccc2da86570866015a008c00b04160014054400b800a00440cf847b00150046002800910b2004c1888007010200243fa878d0a8a001c133802f0cfe00b404580710172172c05f8381083210cc1db804300c608bc175824504e60824127801100fd004e13380050cfe012c00983070652003a009c67f0051001600280190379001600c800504c60064002805b00260c443db803f0f19004e00381db00120bc4016829d002602d40f3868e8027001c0ed800905e200b414e836b016a078403040058012007c00c80130046076c010801d12220012011c3110fe90086017800905d600b405c8071004602b421a401f80320234009401d86221e32006c075001a0bd200cc0e9003a0064003800905da01f418887f50b2a205200cc009090200bc026801905890076074801d06220c9a00ec013003a064c1a5858f01be00bc00383bb0032007c4ad8315050a035a00fc949018a01943874013803a004c00483110fea1d64488878c80270bd401780850025007600e802d05e20a74003802f017208e4122822c803b00b4006800700122684188802f011602e43f187f50f6e1d6401e8049054a05d42f88001008e05ac096400d805a001c14e8009005e022c05c81d7009208e4039824500d608ba004c0e9000600340044015814e023a004c009003e1d6440a882f02ea035400a801d0ac6042406d80430652008400381ab02ce06ca010c007005612a4265841900ba03da00ac009146a00543db401f8622002200ec0070f6e11d43f1878d04ea2c2407688430386274c097400980560074053804f0012023a00ec02b002f113c2f6844f116e17dc2f9844102ee02c4062834502a500561758099004e02ac05c8067045a01a414d837f03f217ac4434013848203641b185a700e609f4173400f8cfe0882005c67f01490026077800f032e06242d38100800f03a40038009036e0104157812b02ce17f400b80c501620d140094007801200540058007036e007c0c840158012001c00e801b0017002400580950029007e0cf821f05190076188800703260eec01c81d1074100260048021000d005e220817700ee07fc05381550039001e07480cf002e001c1964017819e005c13080410062007c1a281d10256281200fc06f0f960d4c3c68261008202843fa801f01aa23fc06d82af02560ca414382e900f2077c0c08034806301bc067801700a6002c00b82f7062200c415880c30075014e188801e809b012410d401781d2005a022c9eb1425005e04f804d0012010400b80cb012e052c02280c701350136004809f01a600dc022804d0435011605d80a7017206dc02082e106f6024c0228079035a086409c805e806f120443e401b88f600da004c00900de1f2c188800b0165002606880dd0f6e043c0cf847b0012029c05d879502ee03c4064844d035e26ec2d7801b00a60a141c885a700f608fc05781148013043c02081af0012281403c80cc8013010404e81d1018a00d4070879503a20adc00440df83260972003c00b000d03760688017008200bc04f80b1008a029c1bc831103260c9206bc3430ab1034e05380bb02ee00ac22740d18016001c067c017008200bc0228095090221f41da8078819b0d1401a40018e6e0002065c169000103264748000818b033c000401980320002060c26d000102fe1f18000817706d400040b983a60002058c3c3000102b618d8000814f073c000409981320002050c73d0001027e1498000813b144c00040418082000204ac2d90001005e00b8000809f013c0004093873e0002038c0710001023e507800081170d3c0004089869a0002043c8cb0001020e198800080f326b40004077852a0002034c8950001019e0ea800080c70954000405d8ab6000202cc3930001014e2868000809b142c0004049872e0002022c50f000100f62888000806b1454000402f85be0002016c55d000100ae1c78000804f157c0004023908a0002010c00104c2010400b816905b20b7c28783a5078614c431d853501e621bc043801a803f012c0a08147124e01dc03985b5084a156415980b8802b00040db8041002e0b7c04b829302d205240ab400d8bae0002005c31700010026000804107860064086861f02ee02542fe40078002056433f801705be099c06585ca80070564000c06f0006000418880e90fc5000e00180e90ed60002001c009000600341dc82ed002a002c00080070b2a0c443fa847d02da03d4347400d8006) (ReplayFast.packedGroup 2 0x6020400080050036000e037800504f6000c03780050c721dac28c400380de0014001877d000a18e43b582010001000e0028639049201bc002800d0ef9000603780050002000c02287d08003001407480b3005e000c01680b901160224043803d009201e42f885f70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468860 : (runProg 6 (evenMask 217) (s2468860,get4 s2468860 0) p2468860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h3 h22 h26 h28 h30 h58 h60 h64 h74 h93 h94 h106 h107 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468860 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4121,(R u1 Z5 1),(R u1 Z5 1)⟩,Z961,(R u101 Z1938 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z296 u69 69),(R (R Z1206 u22 22) u56 56),(R (R Z2274 u107 107) u124 124),(R Z3313 u124 124)⟩,⟨Z548,(R (R u93 Z1495 93) u94 94),(R (R Z2562 u58 58) u178 178),Z3742⟩,⟨Z778,Z1712,(R u120 Z2783 120),Z3986⟩⟩,⟨⟨⟨Z35,Z4153,Z35,Z35⟩,Z1005,(R Z2034 u56 56),(R u57 Z3111 57)⟩,⟨Z334,(R u120 Z1228 120),Z2382,Z3384⟩,⟨Z626,Z1571,Z2607,Z3896⟩,⟨Z804,(R Z1788 u3 3),Z2824,(R Z4011 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u93 Z1064 93),(R u121 (R u106 Z2096 106) 121),(R u30 Z3178 30)⟩,⟨(R u1 Z389 1),Z1341,Z2435,Z3506⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R u93 Z1594 93),Z2650,Z3938⟩,⟨(R u26 Z873 26),Z1865,(R u120 Z2898 120),Z4069⟩⟩,⟨⟨Z184,(R u7 Z1146 7),(R Z2195 u171 171),Z3258⟩,⟨Z499,Z1389,(R u57 Z2490 57),Z3644⟩,⟨(R u71 Z740 71),Z1652,(R u120 Z2692 120),Z3965⟩,⟨Z919,(R u101 Z1892 101),(R u57 Z2926 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4129,(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,(R u37 (R u7 Z1962 7) 37),(R u57 Z3010 57)⟩,⟨(R u7 Z316 7),Z1213,(R Z2299 u173 173),Z3321⟩,⟨(R (R Z572 u28 28) u140 140),(R u93 Z1499 93),(R (R Z2567 u58 58) u178 178),Z3754⟩,⟨Z787,(R Z1737 u42 42),(R u120 Z2790 120),(R Z3991 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4161,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1011,(R u120 Z2051 120),(R u121 Z3136 121)⟩,⟨(R u7 Z342 7),(R u57 (R u26 Z1245 26) 57),Z2388,Z3390⟩,⟨Z632,(R u93 Z1580 93),(R Z2618 u179 179),Z3906⟩,⟨Z811,Z1818,(R u120 Z2834 120),Z4035⟩⟩,⟨⟨Z157,Z1109,(R (R (R u106 Z2164 106) u110 110) u122 122),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R u65 Z424 65),(R (R Z1362 u28 28) u155 155),(R (R Z2458 u64 64) u176 176),Z3551⟩,⟨Z705,Z1604,Z2657,Z3943⟩,⟨(R u26 Z884 26),Z1869,(R u120 Z2906 120),Z4074⟩⟩,⟨⟨Z188,(R u71 Z1163 71),Z2230,Z3262⟩,⟨Z512,Z1393,(R u57 Z2503 57),Z3661⟩,⟨(R u71 Z748 71),(R Z1656 u94 94),(R u37 Z2712 37),Z3969⟩,⟨Z932,(R u101 Z1901 101),(R u121 Z2935 121),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4141 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57)⟩,⟨(R u71 Z321 71),Z1220,(R u101 Z2322 101),Z3325⟩,⟨Z591,(R u30 (R u26 Z1519 26) 30),(R Z2589 u122 122),Z3820⟩,⟨Z795,(R u106 Z1753 106),(R u120 Z2794 120),(R Z4002 u22 22)⟩⟩,⟨⟨(R u65 Z65 65),Z1020,(R u120 Z2056 120),(R u121 Z3143 121)⟩,⟨(R u71 Z362 71),(R u121 Z1276 121),Z2401,Z3425⟩,⟨(R u93 Z644 93),Z1584,Z2641,Z3916⟩,⟨(R u65 Z847 65),(R Z1839 u164 164),(R u120 Z2841 120),Z4040⟩⟩,⟨⟨Z161,(R Z1124 u94 94),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3226⟩,⟨(R u26 Z443 26),(R (R Z1366 u28 28) u155 155),Z2468,Z3609⟩,⟨(R u7 Z716 7),Z1614,(R u120 Z2674 120),Z3949⟩,⟨Z902,(R u37 Z1879 37),(R u120 Z2910 120),Z4082⟩⟩,⟨⟨Z285,(R u71 Z1172 71),(R u60 Z2240 60),Z3294⟩,⟨Z520,Z1437,(R u121 Z2525 121),Z3668⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101),Z3974⟩,⟨(R Z943 u3 3),(R u37 Z1907 37),(R u121 Z2939 121),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,Z2011,(R u121 Z3040 121)⟩,⟨(R u71 Z330 71),(R u120 Z1224 120),Z2343,Z3352⟩,⟨(R Z596 u74 74),Z1559,Z2594,Z3825⟩,⟨Z799,Z1761,Z2799,(R Z4006 u22 22)⟩⟩,⟨⟨(R Z87 u74 74),(R u93 Z1051 93),(R u57 Z2076 57),Z3158⟩,⟨(R u71 Z369 71),(R u30 (R u26 Z1293 26) 30),Z2418,Z3469⟩,⟨(R u30 Z664 30),Z1589,Z2645,Z3926⟩,⟨Z859,Z1846,(R u120 Z2886 120),Z4065⟩⟩,⟨⟨Z179,(R Z1128 u94 94),Z2188,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z462 u42 42),Z1381,(R Z2485 u110 110),Z3632⟩,⟨(R Z728 u143 143),Z1642,Z2683,Z3958⟩,⟨(R Z911 u90 90),(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57),(R Z4088 u107 107)⟩⟩,⟨⟨Z291,Z1182,(R u106 Z2260 106),(R u120 Z3304 120)⟩,⟨(R Z541 u107 107),(R u93 Z1487 93),Z2545,Z3696⟩,⟨Z774,(R u101 (R u65 Z1692 65) 101),Z2770,(R Z3980 u22 22)⟩,⟨Z948,(R u37 Z1913 37),(R u121 Z2943 121),(R Z4116 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4122,(R u1 Z6 1),(R u1 Z6 1)⟩,Z964,(R u101 Z1941 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z304 7),Z1209,Z2276,Z3317⟩,⟨(R (R Z569 u28 28) u140 140),(R (R u93 Z1496 93) u94 94),(R (R Z2563 u58 58) u178 178),Z3743⟩,⟨Z779,Z1724,Z2784,Z3987⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4156,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1008,Z2048,(R u57 Z3116 57)⟩,⟨(R u7 Z339 7),Z1235,Z2383,Z3385⟩,⟨(R u93 Z628 93),Z1572,Z2613,Z3898⟩,⟨Z806,(R Z1791 u3 3),(R Z2829 u56 56),(R Z4012 u22 22)⟩⟩,⟨⟨Z141,(R u93 Z1067 93),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z396 1),Z1352,Z2439,Z3519⟩,⟨(R (R Z702 u94 94) u110 110),(R u93 Z1595 93),Z2651,Z3939⟩,⟨(R u26 Z878 26),Z1866,(R u120 Z2900 120),(R Z4071 u107 107)⟩⟩,⟨⟨Z185,(R u7 Z1148 7),Z2223,Z3259⟩,⟨Z500,Z1390,(R u57 Z2493 57),Z3645⟩,⟨(R u71 Z742 71),(R Z1653 u94 94),(R Z2697 u124 124),Z3966⟩,⟨Z921,(R u101 Z1895 101),(R u57 Z2927 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4130,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R u57 Z3011 57)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u120 Z1215 120),(R u101 Z2313 101),Z3322⟩,⟨Z577,(R u30 (R u26 Z1512 26) 30),Z2583,Z3756⟩,⟨Z788,(R u106 Z1749 106),(R u120 Z2791 120),Z3994⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1017,(R u120 Z2053 120),(R u121 Z3137 121)⟩,⟨(R u7 Z343 7),(R u57 Z1250 57),Z2389,Z3412⟩,⟨(R u93 Z635 93),(R u93 Z1581 93),(R Z2619 u179 179),Z3910⟩,⟨(R Z833 u145 145),Z1819,(R u120 Z2836 120),Z4036⟩⟩,⟨⟨Z158,Z1112,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R u65 Z427 65),(R (R Z1363 u28 28) u155 155),(R (R Z2460 u64 64) u176 176),Z3603⟩,⟨(R u7 Z710 7),Z1606,(R u60 Z2661 60),Z3945⟩,⟨Z891,Z1870,(R u120 Z2907 120),Z4077⟩⟩,⟨⟨Z189,(R u71 Z1167 71),(R u60 Z2231 60),Z3263⟩,⟨(R Z514 u3 3),Z1425,(R u121 Z2516 121),Z3663⟩,⟨(R u71 Z751 71),Z1657,(R u37 Z2716 37),Z3970⟩,⟨Z935,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4142 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57)⟩,⟨(R u71 Z322 71),(R u120 Z1221 120),(R Z2325 u110 110),Z3327⟩,⟨(R Z593 u74 74),(R u30 (R (R Z1524 u22 22) u29 29) 30),(R Z2591 u122 122),Z3821⟩,⟨Z796,(R u106 Z1755 106),(R u120 Z2795 120),(R Z4003 u22 22)⟩⟩,⟨⟨(R u65 Z67 65),Z1021,(R u120 Z2057 120),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u71 Z364 71),(R u121 Z1277 121),Z2408,Z3427⟩,⟨(R Z647 u69 69),Z1585,Z2642,Z3919⟩,⟨(R u65 Z849 65),(R Z1842 u164 164),Z2843,(R Z4042 u107 107)⟩⟩,⟨⟨(R Z162 u3 3),Z1125,Z2181,Z3231⟩,⟨Z451,Z1369,Z2470,Z3610⟩,⟨(R u7 Z720 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2677,Z3950⟩,⟨Z903,(R u37 Z1880 37),(R u120 Z2911 120),Z4083⟩⟩,⟨⟨Z287,(R u71 Z1174 71),Z2241,(R u120 Z3298 120)⟩,⟨Z522,(R (R Z1443 u90 90) u124 124),(R u121 Z2529 121),Z3670⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),Z2748,Z3975⟩,⟨Z944,(R u37 Z1908 37),(R u121 Z2940 121),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,Z2022,Z3105⟩,⟨(R u71 Z331 71),Z1225,Z2345,Z3353⟩,⟨Z597,Z1560,Z2600,Z3854⟩,⟨Z800,Z1765,Z2804,(R Z4007 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u93 Z1054 93),(R u57 Z2080 57),Z3166⟩,⟨(R u71 Z370 71),(R u30 (R u26 Z1294 26) 30),(R Z2430 u107 107),Z3500⟩,⟨(R u30 Z671 30),(R u93 Z1590 93),Z2646,Z3928⟩,⟨Z864,Z1852,(R u120 Z2893 120),Z4066⟩⟩,⟨⟨Z181,(R u7 Z1135 7),(R Z2191 u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨Z493,Z1384,Z2486,Z3635⟩,⟨(R u71 Z733 71),Z1649,(R u120 Z2685 120),Z3960⟩,⟨(R Z914 u90 90),(R u101 Z1889 101),(R u57 Z2923 57),Z4090⟩⟩,⟨⟨Z292,Z1187,(R u106 Z2262 106),(R u120 Z3305 120)⟩,⟨(R Z545 u107 107),(R u93 Z1490 93),Z2548,Z3701⟩,⟨Z775,(R u101 (R u65 Z1698 65) 101),(R (R Z2776 u22 22) u56 56),Z3982⟩,⟨Z950,(R u101 Z1932 101),(R u121 Z2944 121),(R Z4117 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4123,(R u1 Z7 1),(R u1 Z7 1)⟩,Z966,(R Z1957 u110 110),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z306 7),Z1210,(R u37 Z2278 37),Z3318⟩,⟨(R (R Z570 u28 28) u140 140),(R (R u93 Z1497 93) u94 94),(R (R Z2565 u58 58) u178 178),Z3745⟩,⟨Z782,Z1728,Z2786,Z3988⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4157,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1009,(R u120 Z2049 120),(R u57 Z3117 57)⟩,⟨(R u7 Z340 7),(R u57 (R u26 Z1239 26) 57),Z2385,Z3386⟩,⟨Z629,(R Z1574 u29 29),(R Z2615 u179 179),Z3900⟩,⟨Z808,(R Z1813 u107 107),(R Z2830 u56 56),(R Z4015 u22 22)⟩⟩,⟨⟨Z155,(R Z1072 u69 69),(R u121 Z2109 121),(R (R Z3205 u110 110) u122 122)⟩,⟨(R u1 Z402 1),Z1353,Z2444,Z3545⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1597,(R u60 Z2655 60),Z3940⟩,⟨(R u26 Z879 26),Z1867,(R u120 Z2903 120),Z4072⟩⟩,⟨⟨Z186,(R u7 Z1149 7),Z2228,Z3260⟩,⟨Z503,Z1391,(R u57 Z2497 57),Z3647⟩,⟨(R u71 Z745 71),(R Z1654 u94 94),(R u37 Z2703 37),Z3967⟩,⟨Z922,(R u101 Z1896 101),(R u57 Z2928 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4131,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u57 Z3012 57)⟩,⟨(R u71 Z319 71),(R u120 Z1217 120),(R u101 Z2317 101),Z3323⟩,⟨Z579,(R u30 (R u26 Z1513 26) 30),Z2586,Z3816⟩,⟨Z790,Z1750,(R u120 Z2792 120),Z3997⟩⟩,⟨⟨(R u1 Z45 1),Z1018,(R u120 Z2054 120),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u7 Z344 7),(R u57 Z1251 57),Z2392,Z3413⟩,⟨(R u93 Z637 93),(R u93 Z1582 93),(R Z2620 u179 179),Z3913⟩,⟨(R u65 Z840 65),Z1822,(R u120 Z2837 120),Z4037⟩⟩,⟨⟨Z159,Z1121,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R u65 Z431 65),(R (R Z1364 u28 28) u155 155),(R (R Z2461 u64 64) u176 176),Z3604⟩,⟨(R u7 Z713 7),(R u30 Z1608 30),(R u60 Z2662 60),Z3947⟩,⟨Z894,(R u37 Z1873 37),(R u120 Z2908 120),Z4078⟩⟩,⟨⟨Z191,(R u71 Z1169 71),Z2232,(R u120 Z3292 120)⟩,⟨(R Z515 u3 3),Z1426,(R u121 Z2519 121),Z3665⟩,⟨Z754,(R Z1658 u94 94),(R u101 Z2729 101),(R Z3972 u107 107)⟩,⟨(R Z938 u3 3),Z1905,(R u121 Z2937 121),(R Z4106 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4145 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u121 Z3036 121)⟩,⟨(R u71 Z327 71),Z1222,Z2332,Z3328⟩,⟨(R Z594 u74 74),Z1553,(R Z2592 u122 122),Z3823⟩,⟨Z797,(R u106 Z1756 106),Z2797,(R Z4004 u22 22)⟩⟩,⟨⟨(R u65 Z68 65),Z1022,Z2059,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z367 71),(R u121 (R u93 Z1279 93) 121),Z2411,Z3430⟩,⟨Z652,Z1586,Z2643,Z3920⟩,⟨(R u65 Z851 65),(R Z1843 u164 164),Z2850,Z4045⟩⟩,⟨⟨(R Z163 u3 3),(R Z1126 u94 94),Z2183,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u26 Z452 26),Z1373,(R Z2482 u110 110),Z3612⟩,⟨(R u7 Z722 7),Z1638,(R u120 Z2679 120),(R Z3952 u107 107)⟩,⟨Z906,(R u37 Z1882 37),(R u57 Z2919 57),Z4084⟩⟩,⟨⟨Z289,(R u71 Z1175 71),(R u60 Z2242 60),(R u120 Z3299 120)⟩,⟨Z525,(R (R Z1444 u90 90) u124 124),(R u121 Z2532 121),Z3689⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),Z2753,Z3978⟩,⟨Z945,(R u37 Z1910 37),(R u121 Z2941 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4151,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,Z2026,(R u57 Z3106 57)⟩,⟨(R u71 Z332 71),(R u120 Z1226 120),(R Z2351 u42 42),Z3359⟩,⟨(R Z598 u74 74),Z1562,Z2604,Z3866⟩,⟨Z801,Z1773,Z2806,(R (R Z4009 u22 22) u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1056,(R u57 Z2083 57),(R u30 Z3167 30)⟩,⟨Z386,(R u30 (R u26 Z1305 26) 30),(R Z2433 u107 107),Z3501⟩,⟨Z680,(R u93 Z1591 93),Z2647,Z3930⟩,⟨(R u26 Z866 26),Z1857,(R u120 Z2895 120),Z4067⟩⟩,⟨⟨Z182,(R u7 Z1137 7),(R Z2193 u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨Z496,Z1386,(R Z2487 u110 110),Z3637⟩,⟨(R u71 Z736 71),Z1650,(R u120 Z2686 120),(R Z3961 u22 22)⟩,⟨(R Z915 u90 90),(R u101 Z1890 101),(R u57 Z2924 57),Z4092⟩⟩,⟨⟨Z293,Z1199,(R u106 Z2264 106),Z3306⟩,⟨Z546,(R u93 Z1493 93),Z2554,Z3703⟩,⟨Z776,(R u101 (R u65 Z1703 65) 101),(R u120 Z2780 120),Z3984⟩,⟨Z952,(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4128,(R u1 Z15 1),(R u1 Z15 1)⟩,Z967,Z1958,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z315 7),(R u120 Z1212 120),(R u37 Z2281 37),Z3319⟩,⟨(R (R Z571 u28 28) u140 140),(R (R u93 Z1498 93) u94 94),(R (R Z2566 u58 58) u178 178),Z3746⟩,⟨Z785,(R Z1734 u42 42),Z2788,Z3989⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1010,Z2050,(R u121 Z3132 121)⟩,⟨(R u7 Z341 7),(R u57 (R u26 Z1244 26) 57),Z2386,Z3388⟩,⟨(R u93 Z631 93),(R Z1577 u29 29),(R Z2616 u179 179),(R Z3902 u22 22)⟩,⟨Z809,(R Z1817 u107 107),(R u120 Z2833 120),(R Z4016 u22 22)⟩⟩,⟨⟨Z156,Z1106,(R u106 Z2145 106),(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z410 u137 137),Z1358,(R (R Z2456 u64 64) u176 176),Z3547⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1598,(R u60 Z2656 60),(R Z3941 u22 22)⟩,⟨Z880,Z1868,(R u120 Z2904 120),Z4073⟩⟩,⟨⟨Z187,(R u71 Z1161 71),(R u60 Z2229 60),Z3261⟩,⟨Z509,Z1392,(R u57 Z2499 57),Z3651⟩,⟨(R u71 Z746 71),(R Z1655 u94 94),(R u37 Z2706 37),Z3968⟩,⟨Z926,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4140 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57)⟩,⟨(R u71 Z320 71),Z1219,(R u101 Z2320 101),Z3324⟩,⟨Z581,(R u30 Z1516 30),(R Z2588 u122 122),Z3818⟩,⟨Z794,(R u106 Z1752 106),(R u120 Z2793 120),(R Z4000 u22 22)⟩⟩,⟨⟨(R u65 Z64 65),Z1019,Z2055,(R u121 Z3142 121)⟩,⟨(R u71 Z361 71),(R u121 (R u93 Z1274 93) 121),Z2394,Z3424⟩,⟨(R u93 Z641 93),(R u93 Z1583 93),Z2625,Z3914⟩,⟨(R u65 Z843 65),Z1825,(R u120 Z2839 120),Z4039⟩⟩,⟨⟨Z160,(R Z1123 u94 94),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3211⟩,⟨(R Z436 u74 74),(R (R Z1365 u28 28) u155 155),Z2466,Z3608⟩,⟨(R u7 Z714 7),(R u30 Z1609 30),(R u60 Z2667 60),Z3948⟩,⟨Z897,(R u37 Z1874 37),(R u120 Z2909 120),Z4080⟩⟩,⟨⟨Z284,(R u71 Z1171 71),(R u60 Z2233 60),Z3293⟩,⟨(R Z519 u3 3),Z1428,(R u121 Z2523 121),Z3666⟩,⟨Z758,Z1659,(R u101 Z2736 101),Z3973⟩,⟨(R Z940 u3 3),(R u37 Z1906 37),(R u121 Z2938 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4146 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,(R u101 (R u71 Z2000 71) 101),(R u121 Z3038 121)⟩,⟨(R u71 Z328 71),(R u120 Z1223 120),Z2333,Z3351⟩,⟨(R Z595 u74 74),Z1558,(R Z2593 u122 122),Z3824⟩,⟨Z798,(R u106 Z1758 106),Z2798,(R Z4005 u22 22)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1047 u5 5) u22 22) u29 29),Z2064,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z368 71),(R u121 (R u93 Z1280 93) 121),Z2412,Z3443⟩,⟨(R u30 Z655 30),Z1588,Z2644,(R Z3924 u107 107)⟩,⟨(R u65 Z853 65),(R Z1844 u164 164),Z2858,Z4048⟩⟩,⟨⟨(R Z164 u3 3),(R Z1127 u94 94),Z2185,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u26 Z454 26),Z1377,(R Z2484 u110 110),Z3613⟩,⟨(R u7 Z725 7),Z1641,(R u120 Z2680 120),Z3954⟩,⟨Z909,(R u37 Z1885 37),(R u57 Z2920 57),(R Z4087 u107 107)⟩⟩,⟨⟨Z290,Z1177,(R u60 Z2243 60),Z3300⟩,⟨Z531,(R (R Z1446 u90 90) u124 124),Z2541,Z3690⟩,⟨Z773,(R u37 (R u1 Z1678 1) 37),Z2758,Z3979⟩,⟨Z947,(R u37 Z1911 37),(R u121 Z2942 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4152,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,Z2029,(R u57 Z3110 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u120 Z1227 120),(R Z2354 u42 42),Z3382⟩,⟨(R (R Z623 u5 5) u29 29),Z1563,Z2606,Z3868⟩,⟨Z803,(R Z1787 u3 3),Z2817,(R Z4010 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u93 Z1058 93),(R Z2086 u42 42),(R u30 Z3168 30)⟩,⟨Z387,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2434 u107 107),Z3505⟩,⟨(R (R Z699 u74 74) u94 94),(R u93 Z1592 93),(R u60 Z2649 60),Z3936⟩,⟨Z868,Z1858,(R u120 Z2896 120),Z4068⟩⟩,⟨⟨Z183,(R u7 Z1139 7),(R Z2194 u171 171),Z3251⟩,⟨Z497,Z1388,Z2488,Z3641⟩,⟨(R u71 Z739 71),Z1651,Z2689,Z3963⟩,⟨Z917,(R u101 Z1891 101),(R u57 Z2925 57),Z4093⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1205 u22 22) u56 56),Z2267,(R u120 Z3310 120)⟩,⟨Z547,(R (R u93 Z1494 93) u94 94),Z2560,Z3706⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),(R u120 Z2781 120),Z3985⟩,⟨Z958,(R u101 Z1937 101),Z2999,Z4120⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468860 ok2468860)
