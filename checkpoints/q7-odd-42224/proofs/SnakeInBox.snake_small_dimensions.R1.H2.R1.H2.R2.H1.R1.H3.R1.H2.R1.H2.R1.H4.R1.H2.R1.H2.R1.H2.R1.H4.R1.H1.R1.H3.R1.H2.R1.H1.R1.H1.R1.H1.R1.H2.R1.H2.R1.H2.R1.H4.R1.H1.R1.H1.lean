import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2292802 : Store4 := (node (node (node (node (node (lf 155653) (lf 6912532515) (lf 909391) (lf 16175079617)) (node (lf 5436088337) (lf 909359) (lf 119311441666201) (lf 3227975)) (node (lf 88520954929289) (lf 319511) (lf 8265145767599913156766) (lf 131951596797976)) (node (lf 18143888220177) (lf 13691846853) (lf 139104396091565) (lf 139650460008506))) (node (node (lf 1368199) (lf 26391030824968) (lf 123709085524113) (lf 3350935)) (node (lf 1220629) (lf 62125695672337) (lf 6107586587) (lf 3195229)) (node (lf 10404224882845128286226) (lf 106115557187757) (lf 1925351) (lf 16912711708)) (node (lf 123705863938201) (lf 44535120437257) (lf 110621361574202983892762670) (lf 139651399532616))) (node (node (lf 900803498022609030) (lf 129204361732267) (lf 50583239802900) (lf 3211543)) (node (lf 46732801122309) (lf 106114751766673) (lf 12839352759550854397980) (lf 3187075)) (node (lf 414347110381682700) (lf 139100905971869) (lf 1071984270166769830) (lf 102266124582956)) (node (lf 11476983971) (lf 1486246157188972620) (lf 16175177937) (lf 16913170516))) (node (node (lf 1302673) (lf 486413501586505740) (lf 51682885648406) (lf 3244331)) (node (lf 5838675991) (lf 29140480991253) (lf 9298167940976811278492) (lf 15436144742)) (node (lf 6375596059) (lf 1040431) (lf 1941739) (lf 117659824472116)) (node (lf 3557138469) (lf 6241755149) (lf 139104060407996) (lf 17047715966)))) (node (node (node (lf 1327238) (lf 127004935774371) (lf 1958095) (lf 139654084690112)) (node (lf 14026940553) (lf 1450033) (lf 123709622395033) (lf 3244363)) (node (lf 119309428072601) (lf 101716973658265) (lf 53332690051153) (lf 94568469331996)) (node (lf 53328528777233) (lf 56630687899719) (lf 1135037413930401964) (lf 116561118134336))) (node (node (lf 40133852209157) (lf 8560118009301034123428) (lf 5839167571) (lf 3326217)) (node (lf 29139004465171) (lf 62126769446929) (lf 14967070875) (lf 3211615)) (node (lf 120409073885339) (lf 139100906021045) (lf 7315431461) (lf 102265856147496)) (node (lf 123708011454617) (lf 43985364615176) (lf 9372026984762365821102) (lf 15034081376))) (node (node (lf 9887797112474236461060) (lf 102816082649251) (lf 121510330671253) (lf 3195163)) (node (lf 99516339658901) (lf 132503030800529) (lf 139103053766813) (lf 10470088732)) (node (lf 121506572230805) (lf 4362559519) (lf 132506789159081) (lf 116559775957036)) (node (lf 29139809902627) (lf 1794255) (lf 1007667) (lf 131955757547606))) (node (node (lf 1433759) (lf 6936768500368374268044) (lf 122609976533143) (lf 3244337)) (node (lf 118208171548823) (lf 29140413874196) (lf 53332690034719) (lf 85772107743256)) (node (lf 10805829787) (lf 4362477601) (lf 1941613) (lf 16912908340)) (node (lf 95119098552483) (lf 14027432077) (lf 8523735135) (lf 95119098552483)))) (node (node (node (lf 4630585349) (lf 26940786663461) (lf 53331750395921) (lf 3195139)) (node (lf 1543675923) (lf 35737416622121) (lf 1008925627771322520) (lf 3178833)) (node (lf 7969822186296669536392) (lf 105565532782744) (lf 53332622934048) (lf 109961632350236)) (node (lf 53330676293657) (lf 127008023060679) (lf 62129856929839) (lf 131954281152576))) (node (node (lf 40134926016521) (lf 8560118009301034107016) (lf 5839151123) (lf 3162383)) (node (lf 29139004497941) (lf 97318524526761) (lf 53332555816989) (lf 3342687)) (node (lf 18143888236565) (lf 106115557138605) (lf 557092) (lf 116559507521576)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 62129856716849) (lf 16107823216))) (node (node (lf 112711552966797) (lf 1053944579064422562) (lf 118761551593620) (lf 3277089)) (node (lf 98966516727957) (lf 3557187619) (lf 123709890863261) (lf 12483354682)) (node (lf 6936696433977169445004) (lf 1040449) (lf 1925227) (lf 131952938975276)) (node (lf 3557072931) (lf 1679437) (lf 8523833435) (lf 131956428636256))) (node (node (lf 1187857) (lf 8707709976289488437388) (lf 118761685827734) (lf 3244351)) (node (lf 18143619768341) (lf 846777897163456660) (lf 69825364418591) (lf 102264782405656)) (node (lf 14966579351) (lf 1613893) (lf 7584194637) (lf 12482895930)) (node (lf 94569275629730) (lf 15906611405) (lf 17114833121) (lf 94569275629730)))) (node (node (node (lf 4630683653) (lf 216195324652584968) (lf 101553310987325458780586000) (lf 3260675)) (node (lf 3422740499) (lf 26941055115281) (lf 8255152219) (lf 3227987)) (node (lf 17044376608787) (lf 12617998490) (lf 15101305049) (lf 117658213859356)) (node (lf 88521357631641) (lf 1646665) (lf 69826438324327) (lf 123158724870216))) (node (node (lf 9740205152083120300036) (lf 10994736874783114616866) (lf 51132995624981) (lf 3293455)) (node (lf 46732801155093) (lf 132504104607919) (lf 53332555702301) (lf 3285391)) (node (lf 144131132739452940) (lf 139101174472877) (lf 7382818886) (lf 131952670539816)) (node (lf 225203073663139875) (lf 8560262142083443753096) (lf 62129789599792) (lf 17047347326))) (node (node (lf 253969) (lf 59926672416805) (lf 52232641470535) (lf 3227943)) (node (lf 1677910035) (lf 417811) (lf 139103053717661) (lf 1695879)) (node (lf 8117414157133615890572) (lf 483359) (lf 8255299691) (lf 105565196386356)) (node (lf 29139809902597) (lf 5436448781) (lf 13946306040904549089338) (lf 16913317990))) (node (node (lf 2214731785) (lf 385067) (lf 119311441764553) (lf 3195205)) (node (lf 17593863946260) (lf 103366241058964) (lf 123710025195735) (lf 116558433779736)) (node (lf 53328528793629) (lf 5704884293) (lf 13429734148749316948012) (lf 123157785346106)) (node (lf 56627600613411) (lf 1695823) (lf 17114603713) (lf 56627600613411))))) (node (node (node (node (lf 286725) (lf 6912598055) (lf 1712335) (lf 139654890127584)) (node (lf 5436219409) (lf 11879702699) (lf 123709622493385) (lf 3342663)) (node (lf 88520954912905) (lf 3355754518) (lf 9371954918371161129118) (lf 16912678936)) (node (lf 35736342732825) (lf 14228717765) (lf 139104127393965) (lf 109964048269376))) (node (node (lf 1630343) (lf 101716705222821) (lf 132505178546321) (lf 3178761)) (node (lf 15944596496403) (lf 35737416572945) (lf 4501428942933745877018) (lf 3244381)) (node (lf 10404369013426501156891) (lf 139101174472891) (lf 1892515) (lf 139648446742556)) (node (lf 123705863938193) (lf 43985364631620) (lf 140203907735783) (lf 14228774996))) (node (node (lf 1155085) (lf 102815948431523) (lf 46734747664404) (lf 3227927)) (node (lf 83417800140907063963435012) (lf 132503030833297) (lf 123709890978005) (lf 3219847)) (node (lf 414348759850450956) (lf 139100905906333) (lf 132506789404873) (lf 105564659515436)) (node (lf 1400995) (lf 1695949) (lf 16175177905) (lf 139652204838996))) (node (node (lf 1433745) (lf 486415151055273996) (lf 47834259308566) (lf 3309867)) (node (lf 5838659603) (lf 3557179428) (lf 1826911) (lf 16107233392)) (node (lf 253975) (lf 1040415) (lf 15906726059) (lf 123157382692916)) (node (lf 3020201989) (lf 7315496973) (lf 2089087) (lf 3020201989)))) (node (node (node (lf 872488965) (lf 127005338443943) (lf 1712209) (lf 138554573062336)) (node (lf 11879587985) (lf 26941189365801) (lf 1008925627905638600) (lf 3260747)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 53332690051105) (lf 98966515908636)) (node (lf 53330676293661) (lf 1468220762757857351) (lf 1957999) (lf 117660629778496))) (node (node (lf 40134925950981) (lf 8560081976655523119240) (lf 6107603027) (lf 3178765)) (node (lf 46731190509587) (lf 91880723694654925561987088) (lf 122060556427418) (lf 3244383)) (node (lf 119857371906203) (lf 103916399599773) (lf 884804) (lf 105564391079976)) (node (lf 8264866511433774596240) (lf 110514274869385) (lf 1974385) (lf 15435874383))) (node (node (lf 9887797121270329483268) (lf 129205167055019) (lf 120960776315076) (lf 3244315)) (node (lf 117108525703317) (lf 8855301943827497287824) (lf 123709890928845) (lf 11275395112)) (node (lf 121506572230797) (lf 8523358267) (lf 131957033582792) (lf 117659287601196)) (node (lf 2751766563) (lf 1925327) (lf 679987) (lf 16913186902))) (node (node (lf 1695903) (lf 8707709976289488486564) (lf 122060287959238) (lf 3309873)) (node (lf 86871620378758) (lf 3557064724) (lf 69825498701911) (lf 92369177608216)) (node (lf 10805829783) (lf 4362469408) (lf 7584194667) (lf 139650057355316)) (node (lf 99517145063587) (lf 14832738501) (lf 69827176546398) (lf 99517145063587)))) (node (node (node (lf 1409392645) (lf 22542605918217) (lf 62128917192777) (lf 3219847)) (node (lf 1812111379) (lf 62125695688745) (lf 1794139) (lf 3211601)) (node (lf 7969822190145161576584) (lf 1531963) (lf 53332622835744) (lf 10469629980)) (node (lf 53330676293649) (lf 963883583378350214) (lf 69826572574823) (lf 16913006656))) (node (node (lf 40134926082057) (lf 1400875) (lf 6107586579) (lf 3211535)) (node (lf 46731190542357) (lf 106114751783085) (lf 51133398294557) (lf 3309933)) (node (lf 51129237069845) (lf 106115557138589) (lf 7248314404) (lf 117659019165736)) (node (lf 3422855203) (lf 8560226109437932765320) (lf 62129722499121) (lf 2064463))) (node (node (lf 112160656195725) (lf 1417261) (lf 120960574849172) (lf 3227941)) (node (lf 116558702772373) (lf 3557187603) (lf 139103322218653) (lf 12886007872)) (node (lf 8117414157133615939732) (lf 8523358255) (lf 7449976939) (lf 16912842796)) (node (lf 29140078370853) (lf 5436448837) (lf 8523833403) (lf 16913268832))) (node (node (lf 1140957193) (lf 3288719399) (lf 999917878962077846) (lf 3277119)) (node (lf 13745439023113) (lf 103366442524836) (lf 105784551419033653416149022) (lf 105563317338136)) (node (lf 1318945) (lf 5167980613) (lf 7584194605) (lf 13893058618)) (node (lf 1368103) (lf 14832738445) (lf 17114833089) (lf 1368103)))) (node (node (node (lf 4630814725) (lf 26391030841380) (lf 101553901283135817486237712) (lf 3285391)) (node (lf 5570224147) (lf 62125695672361) (lf 6376087635) (lf 3277139)) (node (lf 32437673631771) (lf 103366643761306) (lf 15101304993) (lf 123155772080156)) (node (lf 106113677910169) (lf 44535120453701) (lf 69826438291503) (lf 126457259802696))) (node (node (lf 92919001391241) (lf 10994736881380318609451) (lf 46734814781461) (lf 3326223)) (node (lf 29139004465157) (lf 106114751766697) (lf 51132995575837) (lf 3309935)) (node (lf 3394345040695296950284) (lf 139101174472861) (lf 7382818854) (lf 16912810024)) (node (lf 11208532131) (lf 745549) (lf 62129655382064) (lf 123159530176596))) (node (node (lf 385041) (lf 216197523944275980) (lf 47834326425623) (lf 3309863)) (node (lf 47830433718291) (lf 3959840803) (lf 139103053652125) (lf 14228185172)) (node (lf 2214846487) (lf 1040443) (lf 7449960491) (lf 109963242962996)) (node (lf 3557105701) (lf 6241755205) (lf 16980484317) (lf 139653412798566))) (node (node (lf 3288473609) (lf 7449468971) (lf 119311441764505) (lf 3227973)) (node (lf 13745371906056) (lf 846777897163456660) (lf 140202833862871) (lf 117657945423896)) (node (lf 35736342749209) (lf 5704818693) (lf 139104396091627) (lf 126456320278586)) (node (lf 3154452519) (lf 663631) (lf 16980517089) (lf 3154452519))))) (node (node (node (node (lf 141839281831940) (lf 10847144907794660253730) (lf 1695943) (lf 139654890127552)) (node (lf 2951695242168969035784) (lf 11745452199) (lf 123709622493337) (lf 3162443)) (node (lf 119309428007061) (lf 106115288703145) (lf 9371954918370892693662) (lf 139648178307096)) (node (lf 53328528777241) (lf 14228750533) (lf 1135039063399416012) (lf 12885549120))) (node (node (lf 1122313) (lf 128105521160357) (lf 8265082710607389065360) (lf 3211529)) (node (lf 29138736029715) (lf 62126769446953) (lf 14967087323) (lf 3277149)) (node (lf 10404369013426501148690) (lf 103916399665325) (lf 1925283) (lf 94569274638376)) (node (lf 123708011454621) (lf 40136872591368) (lf 140203773485287) (lf 14362992726))) (node (node (lf 24740957888517) (lf 129204227498147) (lf 50583239688212) (lf 3277079)) (node (lf 83418980732527781374738436) (lf 106114751733905) (lf 139103053766869) (lf 3277179)) (node (lf 88521223397525) (lf 532539) (lf 132506789404841) (lf 109962706092076)) (node (lf 1351717) (lf 1794253) (lf 8892402629997261095088) (lf 123159664394326))) (node (node (lf 1302663) (lf 130303739125901) (lf 51682885550102) (lf 3178801)) (node (lf 5838725143) (lf 3557179412) (lf 53332690034775) (lf 2064519)) (node (lf 6375596055) (lf 11732696719620588290078) (lf 16040943787) (lf 126455917625396)) (node (lf 3557072901) (lf 3984911095072614285324) (lf 8523833455) (lf 3557072901)))) (node (node (node (lf 1409359877) (lf 1035923583015338118) (lf 53331750395977) (lf 3162371)) (node (lf 14027071633) (lf 35737416622125) (lf 1008925627905638552) (lf 3293515)) (node (lf 7969714099905612644488) (lf 105565532881064) (lf 53332555735073) (lf 102265050841116)) (node (lf 35736342700049) (lf 1468229558850879559) (lf 62129856929895) (lf 123158187999296))) (node (node (lf 22541666230281) (lf 8560118005452542083208) (lf 5704933395) (lf 3195149)) (node (lf 46732801122323) (lf 91882494582086001678942224) (lf 1810525) (lf 3277151)) (node (lf 119859250970779) (lf 139100906021037) (lf 884772) (lf 109962437656616)) (node (lf 8265006124671624773776) (lf 128107668906181) (lf 62129856946257) (lf 15436734566))) (node (node (lf 95118293082253) (lf 129205167022243) (lf 990910679573102740) (lf 3277083)) (node (lf 117110136316053) (lf 434227) (lf 139103322218709) (lf 11543830572)) (node (lf 121508719763613) (lf 532527) (lf 131957033582760) (lf 123156845821996)) (node (lf 29140078338083) (lf 1925339) (lf 8187953202) (lf 139652339056726))) (node (node (lf 1695919) (lf 8707709976289488486540) (lf 999917878962077846) (lf 3326257)) (node (lf 117658348609670) (lf 103916265447573) (lf 53332690001951) (lf 94568200896536)) (node (lf 10671579287) (lf 12953559225) (lf 62129722712109) (lf 105565599039546)) (node (lf 99517413499043) (lf 15906480325) (lf 17114710238) (lf 99517413499043)))) (node (node (node (lf 2483134469) (lf 26940786663433) (lf 53331750363153) (lf 3227907)) (node (lf 5570207763) (lf 62126769446959) (lf 6376104027) (lf 3244369)) (node (lf 7969822190145161560200) (lf 549471593488007194) (lf 53332488618016) (lf 13892812828)) (node (lf 87045020344130017658339344) (lf 1035941177416278150) (lf 62129856897071) (lf 139650862661696))) (node (node (lf 9740061028098951421956) (lf 32438613270563) (lf 12470404365078758055954) (lf 3244303)) (node (lf 29138736029701) (lf 106114751783081) (lf 53332555767885) (lf 3211631)) (node (lf 51129237069837) (lf 139101174472885) (lf 1892455) (lf 123156577386536)) (node (lf 2886000675) (lf 8560262138234951729288) (lf 62129789829200) (lf 2064591))) (node (node (lf 112161729937549) (lf 26941055131685) (lf 990910679573102740) (lf 3309861)) (node (lf 1237015) (lf 483379) (lf 139103053717709) (lf 13422878792)) (node (lf 8117414157133615939724) (lf 8523358239) (lf 8255283307) (lf 139649520484396)) (node (lf 24741763391493) (lf 6241787981) (lf 8255266875) (lf 139653010145376))) (node (node (lf 2214731789) (lf 401455) (lf 122060220711062) (lf 3350935)) (node (lf 18143619768329) (lf 103366442524820) (lf 105785658228184424664121374) (lf 109961363914776)) (node (lf 18144022470681) (lf 5704851525) (lf 62129722466349) (lf 116560715481146)) (node (lf 25841275035683) (lf 15906480269) (lf 17114734817) (lf 25841275035683)))) (node (node (node (lf 1122439) (lf 22542538801160) (lf 101553901350691461298487312) (lf 3293443)) (node (lf 5570256915) (lf 35737416605713) (lf 8255168603) (lf 3342675)) (node (lf 32437539397651) (lf 103366643761306) (lf 15101272225) (lf 126454307012636)) (node (lf 88521223381137) (lf 40136939708425) (lf 110620845065368920025317422) (lf 131954818023496))) (node (node (lf 110512261177481) (lf 10994736881380318601250) (lf 51132995510293) (lf 3178773)) (node (lf 46731190509573) (lf 97318390276241) (lf 105180088500219139439820828) (lf 3342703)) (node (lf 414348759850500116) (lf 103915996946589) (lf 6912786470) (lf 139649252048936)) (node (lf 11476967587) (lf 876621) (lf 16175194349) (lf 126458065109076))) (node (node (lf 1216014783430770704) (lf 486415151055323172) (lf 52232641372183) (lf 3326247)) (node (lf 2080579607) (lf 3959840787) (lf 9298167940976811344076) (lf 14362402902)) (node (lf 270367) (lf 8523309103) (lf 549499634927362090) (lf 13893009460)) (node (lf 2751766533) (lf 7315497029) (lf 16980484285) (lf 16913399920))) (node (node (lf 5435957257) (lf 385063) (lf 123709622509769) (lf 3293509)) (node (lf 17593863946248) (lf 417831) (lf 140202833862815) (lf 123155503644696)) (node (lf 53328528793625) (lf 11953868503918762827780) (lf 139104127639725) (lf 131953878499386)) (node (lf 56628003282983) (lf 647239) (lf 16980517057) (lf 56628003282983))))) (node (node (node (node (lf 1335431) (lf 96218610196643) (lf 1827023) (lf 139654889996480)) (node (lf 14026940557) (lf 16040452267) (lf 119311307448473) (lf 3195211)) (node (lf 119307817394313) (lf 106115288703129) (lf 1843297) (lf 92369446043676)) (node (lf 35736342732817) (lf 1630279) (lf 1080994218401956012) (lf 13893107776))) (node (node (lf 22541666164741) (lf 6789194545579406164104) (lf 8855446076609906966672) (lf 3227913)) (node (lf 46730922074131) (lf 62125695639569) (lf 14832853147) (lf 3342685)) (node (lf 102815008792731) (lf 103916399665309) (lf 15705358498) (lf 98967321215016)) (node (lf 106113677861009) (lf 43985364631560) (lf 8855513644349823500462) (lf 15033172047))) (node (node (lf 42334217805837) (lf 129205167038635) (lf 121510599237829) (lf 3326231)) (node (lf 83418980840614172431630340) (lf 132504104607913) (lf 121510733455517) (lf 10201653272)) (node (lf 121506840682651) (lf 4362559535) (lf 128108608430249) (lf 13892943916)) (node (lf 24741763391523) (lf 1925325) (lf 1007699) (lf 126458199326806))) (node (node (lf 1433735) (lf 130303739076749) (lf 122610110881943) (lf 3211569)) (node (lf 10256777031044749778962) (lf 29140413874196) (lf 69825498701915) (lf 17046757502)) (node (lf 778271) (lf 1581121) (lf 1925291) (lf 131953475846196)) (node (lf 88253503491431971867082756) (lf 14832771277) (lf 8523833439) (lf 88253503491431971867082756)))) (node (node (node (lf 2483101701) (lf 1384489) (lf 62128917192781) (lf 3187075)) (node (lf 7674638256168252833928) (lf 62125695688749) (lf 1008925627905540248) (lf 3342667)) (node (lf 7969822190145161576596) (lf 101716906541208) (lf 53332622934096) (lf 105563585773596)) (node (lf 53328528744465) (lf 1468229559387799623) (lf 69826572574827) (lf 126456722931776))) (node (node (lf 40133852274697) (lf 8560118009301034123400) (lf 6107619411) (lf 3244301)) (node (lf 15944596496389) (lf 91882494649641645491191824) (lf 53332555817045) (lf 3318163)) (node (lf 1286173) (lf 139100906021021) (lf 7248314404) (lf 13892911144)) (node (lf 1335331) (lf 8560262142083443769540) (lf 62129856946225) (lf 16107044943))) (node (node (lf 112710479126669) (lf 1053937981860438178) (lf 120960776315028) (lf 3178785)) (node (lf 117110136348821) (lf 3959857203) (lf 123709890928797) (lf 12080701492)) (node (lf 121506572181645) (lf 532511) (lf 131957033337000) (lf 126455380754476)) (node (lf 3020202019) (lf 128657491869900) (lf 8523833451) (lf 126458870415456))) (node (node (lf 927837191354318982) (lf 8707709974640019669132) (lf 122060287959190) (lf 3211583)) (node (lf 1253401) (lf 101716973625493) (lf 69825498701855) (lf 98966247473176)) (node (lf 14966579355) (lf 869298094524989600) (lf 7315742765) (lf 109963645616186)) (node (lf 99517413531813) (lf 13758931085) (lf 17114833137) (lf 99517413531813)))) (node (node (node (lf 2483200005) (lf 26940786647049) (lf 62128917192721) (lf 3252619)) (node (lf 1812127763) (lf 35737416605737) (lf 6241869907) (lf 3342673)) (node (lf 1269787) (lf 12617998506) (lf 15101321437) (lf 116558702215196)) (node (lf 87046200935750735069642768) (lf 1035945575865442438) (lf 69826572574767) (lf 13893173320))) (node (node (lf 9740205143287027277828) (lf 10994520702001000833058) (lf 1744981) (lf 3260687)) (node (lf 46730922074117) (lf 132503030849705) (lf 53332555767837) (lf 3244399)) (node (lf 51129505521685) (lf 106115557073053) (lf 61029808136231) (lf 126455112319016)) (node (lf 3422904355) (lf 8560262142083443769480) (lf 62129789829168) (lf 17046683727))) (node (node (lf 112161730035853) (lf 26941055082509) (lf 1761367) (lf 3211559)) (node (lf 17044108140563) (lf 417827) (lf 121510330736797) (lf 1105999)) (node (lf 8117414155484147122316) (lf 483375) (lf 7315742763) (lf 102266661453876)) (node (lf 3020234789) (lf 7315529805) (lf 8255135803) (lf 131956831289446))) (node (node (lf 5435957261) (lf 7449485359) (lf 123709622509781) (lf 3178821)) (node (lf 18143619751945) (lf 101167217803412) (lf 105785658223678075989245982) (lf 13892780056)) (node (lf 35736342749213) (lf 4899512325) (lf 7315497005) (lf 117660227125306)) (node (lf 2751782947) (lf 8707854109071898083468) (lf 17114734785) (lf 2751782947)))) (node (node (node (lf 1237127) (lf 26391030841352) (lf 114912724066449) (lf 3326211)) (node (lf 3025491222364862709779) (lf 62126769446957) (lf 6376087579) (lf 3178845)) (node (lf 50031738724379) (lf 106115557187765) (lf 8302034753247350751392) (lf 131951865233436)) (node (lf 106113677893785) (lf 44535120453641) (lf 110621361578709332567638062) (lf 16913072200))) (node (node (lf 110512261243017) (lf 102816082665643) (lf 50583239802948) (lf 3277077)) (node (lf 46732801187861) (lf 132503030833321) (lf 12839366271999406604316) (lf 3252619)) (node (lf 414348759850500108) (lf 139100905971885) (lf 131407143297191) (lf 98967589650476)) (node (lf 1351843) (lf 876635) (lf 16175177961) (lf 131955623329876))) (node (node (lf 1187975) (lf 486415151055323148) (lf 51682885648454) (lf 3195179)) (node (lf 47830836387863) (lf 1482805) (lf 8265136760400524181660) (lf 15033491552)) (node (lf 253979) (lf 8523309087) (lf 16040960235) (lf 116560312827956)) (node (lf 29140078338053) (lf 7315628109) (lf 16980353213) (lf 139654083887216))) (node (node (lf 3288604689) (lf 7449468967) (lf 123709622509721) (lf 3211591)) (node (lf 17593863929864) (lf 417815) (lf 140202699612375) (lf 126454038577176)) (node (lf 53330676293663) (lf 117111747322053) (lf 139104396091597) (lf 16912957498)) (node (lf 6912548903) (lf 778319) (lf 16980385985) (lf 6912548903))))))
set_option maxRecDepth 524288 in
private def p2292802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d431443c18d5e0f0202ec6af00b9001635780048cfb1abc33e46198d72186221ac6bf0869196635f86588ca71afc32946438d7e190a340c6bf0d011a6636188768c231b0c308468d8d861a8233cc6c30cf118b6361862c8c631b0431845d98d8a176221ac699086918e634e84348c6b1a6c21a43c18d1a0f0202ec63900b918c6318805c8c3b18d402e40058c3a001230cc61900091a1e20086868abf10242af45a18afa22a22cfc4010b3d106e1fd841a8b3b10042ce44f78802168227ac3ff09ed13ce1ff84f2884b0ffc27a441987f6106220ec3fb0839010600e80408807100c21244278806109a076c01f01d903ae00f80ea90130a1440445a78812169a106c0210419140e20385028a03101c2804505880e1412445c407111505b600f816c92fb101c20284750f4925ee166896892f310a4070846092070e4448146378c6e01724bbc0b910051846308800492eb16d42dd858f054e208a4b9c0a105d125c627185ec92df1b4c195880e8c971b4c0df80088c2b001430a864a8d0f0f042ce86870d861ad24b6c3f107e609b2368c7730da125ae01f811492d302e41724967817223da4b2c12b0631258e06a847492c30714296495f928210fa4aec4e30a1d256e1c3847092b3138c4abc58b0bd9193e327805c92ab1b74271846c92a701740ca864f8c621b04327495186b61f7a4a7c5930a7511ce1c884728ce70d94339805c8c6f1ae431b430f861e0dba4a6c0b911f9252e2538318929302fc3fb4947859a20124a2c025076d250e1238316928310ec298493f881210142a0493d8dc2002249dc4a508d524e61f583e7075d24de01080230a8124d605f88d690af0b1442b49338076023a498c2cd101524be2148462925b104c2dd4219804a0862495c01f004611d2368c6d100dd24a606a84e308dd249e21784e508bd1836360860d000919ee35f867a924b02e405f8194924700fc117492181b203ea313c6bf0c4d247e1f98052923b02fc47ac8f505c9246e18282f08d1f1a3c1e04919864a0be248bc2cd0605245623c844e922713142554911882a0e9a487c5650b89243605080fe92170d143c0490986660bc2483c0b901fd24160e28226920700fc1da49018b8e110247fc0dd01b21ffa47ec1db05d123ee1ba852a91f3104c1d448f785ce23d62e5844091e7138c23a42c1871214f2159c2c1056601ba3f8c2ab0fe20172478c1850a2923be14f836a8c6718cc02e48ed853e236a475c3890a7123a614b836a91cf033417a48e5819e0bd2471c45306e20e92470c05104dd237e02e86910d8218c246ec583115d236e0c5836a91b303fc07c802d0c25235e214844091ab028422048d3860a0bca468c0b31171233e20985148d131a241e048cd885210fa465c50b01f123261ba8532918f064407c48c5817e230e25b88ba918315cc29648bf854a0daa45ec37510a122ee1ba84449173061445bc03301fd22d60288158916702e422148b183aa0882345c6a50c370f0430d868a915f0144138461381b2037400286110c2618cc1ab805c915b07fc29e48ab806603ea454c32d048e09ba453c2cf1019229620983a6914707fc10d48a183fe087244fc4c508a5227605c82ea9137129c0954899863e0bca339c6370d7219ca045c08b00dd031600280c50c1a1b0431e4897838a0b8a15bc2b700dd22562918008912715fc1e74685872211aa307c60f0d0a0f02448c2a90b53105c2dd455f8abe16a41438316911f164c3f6488d8aa614aa445c16f0952140a444c42908c1221e1d2807d074522162e584429107090c18b4881895a114a43fc5930b6921f6008800f0a6121ee2b485e090f30e4423a48778d0e0f02431c0cf10c521d618482f490e70d6c3ca48718196218a407c80f062d21be0b4831890db0c2406482f48aaf096c1318557047921ae03d836a90d31c6c39088678be21c8a0ddc22f037608c2432c32f0631218e26c844e90c30cfc42fc1ed05f120ee0f6883a90bb07bc15f823090b707bc41d4859872211c241ec1ef1079215e15a806e90ab07ac1794853866a0bca428c4290885213e0de81f08c931b0c324484d8dc60022425c6d30fdd212615d81ef060a089a423c84705760afc3c848478e860b1c3a848458d9e0022421c6cd0011210625b84448cbf1b0c32f483f86160aec113483d86620bca41dc33f05e520e6184830b0eb120de36d87a300dd20d6369800890671b4400448318be21e3222ac0cd08a920be3cc85ff0f3d20b60668487022120ae18383090e5520a60b7812a904f0fac1c048258b2a1634411c05d078218cc361868690430dc4228481f819a0cd417a481d896e062c288416d82da03aa40dc4eb0a2120660c1836a902f13642f0481580ba00e431886c10c45204e06782f890230c9c17c480f8486002217dc0cd06120bea31dc6830c430174310863a901b074c171480b83c20b8a404c1c10419201e167880583b60b8a401c2cf05c920060eb852c8237050c09e8045023a046c3ffc00500ba1844361863285d30b341744617800a185630b86148ffb078429647fb859e0b8a3fcc2cd05c51fde16682e48feb028417c47f3800a0f0430a86bf0d11187e00286210c3d0ab602e82ad0fe318c4360866487070e0c1fb47ef83d600223f6c1ff0a751fae07084628fd3080c2ca853a8fcf103c3f2c4b90a291f8e25884e50a21) (q (ReplayFast.packedGroup 6 0x27e44e0821b044200b434f85710d321a4c319841914711a7e2db8a0904fe18ca25fc2a5038a07740e582f90142293451f85710ad614a430784450d3e12fa51fc5b70b76290c51f89b904cd16163da83ce89fb16ac302860b0ad216dc2c585610b0a0f141fa8155025a13f42f6426384c61be43ba8a7106b61f0a538c5f30be217bc3c487bb14521efa537c299044129b64f5857f0f2129ae016818101fd29862c085830f620f3a52fc19106d5289e14d82a50e85098e13187710de2289c3b685f30bfe17f43c087790efa297c05080b90166029c05b87570e1a267c0ac804314262984534c61114cf0d8c1b0863294cb07dc16b830301e6087a52fc6f1144e1db452f875714ca279c2f04a65867222740e9874094c7072c2964a5f8eda0cd42ff877913ee270c2fe877d0ee228ec52f82930c66178414987710ad228240e581dd042e23fc07d4a5f8eda17cc3c083610eda0cd42fe877d0bfe1de42f987810ee2297a513c351144d29860d78832949b00b45264a278de21e042f885ef0ef228a43be426384c6289a069c12f01a5289e1ad8a2694bf21ec4e64a5d8312145252dc33510f527362dd89cd082e18ca513c7050be60d1437949f38436003c10f42678c22185c31985910d11098e51389f3014202cc05380b704c60d6c1334a59835e20d2133ca49149620c4152834910ce0d040ac85e105f2296413383f500e20152433c8670e3529662f082f90ad207142dd85b71382086c1fd827f0c6618c402e86910d7610641de861103f213da131c35b04c5294e019821c949f12bc2884263816602845278a25133e1784529829b04c5294e4cf8a590be6294c3aa4a598e1e0be43a18a5784ce0562131c0b3149e267c050826294ab071417c499f866a0d0438742638bc215a413185f30e4605640218a53133e1d52529c8610d81098e2b4870f05f205640e2804304ce098c3a14a5189d21442527c0a1016606441b5829714820be40e289d893e7289c1ad89f3005a270c5258831149b063407f49f393e6292c1a28830949717cc2ff87d4906320c43ca4a49948e1f7c2fd87d4948f17c42f787d0948b0fec20085b894870f541e9844494830cfc1a08708947f12fc35286370b22186a51ec191146128ce1498a3293e727cc51dc17d146f058c07c4a3585b617324f9c34513e528c61fd83ff0a2527ce4fb8a31144a28341498a3713e61a6420784b50b760f7422249f393e6171c51a4a3984fe16e251ac293088628ce14085b70a5209f410d49f38d520a4c4fb89f3085210b427a8a35143a009c5194a378b2216dc2b4856d0bc20cd419f8742946727dc519868e946b07ec10f4a338c3e07d40e5821a93e70a4c4fb844310a228cc51a85cd05b6185c344859113e528d6013801b044128ce16e85cc94631edc2f98784941b27dc3198a0d0b8e17544288698941b28343194a1d881e12d4287485188820f6c22144f3943a18c431b869f0d5a13cc214885108820f6c25f4a2f8bfe17f43e84a2d8856047c2598a1d094528ae144821a944f0d6c51380b90ed6287c2f885ef0ec61d9c514c191117d289e1a28803143d28965108a238f2a17bc3c84a218be617f43ef4a1f8ed617cc3ac4a1d885612542204a1b85ba282a508ca0d014e02dc5084a0d93ee2832509c18f142528465088610943310ac25784e70945285e19d85e0942b10041ff85ea942700b415384170109284616d81cb141f25042e649cd8b7616dc20789cc941b28342e582db05ba110c1bd8610941b2834503c9f9140e14c2506c1cb03ba1844505c42d0b9928264fc8533140f0de434c4a058e5e0f3a501c5710d1128060f2853093ff0dd422149fd8ea607b436c49fb8b2617aa4fcc56b0a5927de21584af088127d62c789f38ad616da1fbc37107ed0b2e03082ca93e3009407f49ef8466097a4f6c7090e9a27a43a549eb8f0e0f3a4f4c42913ad279e2b489e583b614b24f1c3430bc124a649480f893c30d4c1aa861c93bf106c3078690883b107430f869693bb1d741e749db8322060c38d49d990f614b24ebc0b3096e11024eac3710a61274e19d815893a315cc29949cf895e12d434749cd8b1e1a624e5c61d0d020e324e4c1db138f0dd429849c589ce13bc41149c3805a063c07f49c1806608824dfc0ff01f200b447f4235846a06e24dec027043926ee21680d9013d224e3a388930ea126e62168440936f0a6c2db49b581620b924d9c573119126c63ec85230db126be0f682f2935b06bc36c49ab907621324d4c40f1045269e2ad80050cc608e24d2c1c50fe9268e1a2877e925324a428849a1868a1dd2452c0331149267e0eb8262933707ec4cd499d86b61f824cdc1f711fd26662b98800932f0a6c2dd499583ee071c10e499387fa18ec1c74991853e16ea4c7c5690a5926361a2874093170d1437849898ae616ea4c3c1d7044126160e889838f4e1ffa350c6a10ffd260615d830b06dd25fe16882d30c2d22a61f7845290ef0fc41f684529013090c36446db8dbe002236cc6e500111b1e36380088d931b6c00446c58dba0022361c6c900111b0637380088d7f1b2c00446b98daa0022357c6d9079d1a8636b80088d3b008c004469b804220221cbc405072d0e4e2028392872b10141ca46758db200221c7c3fd071d0e361fe838c87170ff41c5466d8cea19b232ec6750cb9191e33a86468c53) (ReplayFast.packedGroup 6 0x29fa30acb390ef22cdc37880b1030a26d417580f9027a144416882d303ca056c24f8614968711ec2384b37966e2b843b6830b0efe2ce43bc82cd05c60b940e281e103a2079405487410c220aec2f985fd0f021df45a185350b2614ec0f98229044e00fc2a54b438cfe1dec5a18025007e1dbc209850f074e13ac1c74b438ee208c42a3876f14ce06244674b3d8ae61ff230ac61502492cde59e86f101622cda59ec7290efe2cf43b781db15c21db43b885ff0be617f43bc87810efa104c17182eb0a5a27e405d857112fe1a245a0c4b109ce143a59ecb390ef2076c59e84ad096e1dd424389d508952cf60ed8399167a0bac171852d0a6202a405d82d1167f0f7459d4b3d817e23da410c8210a612cee30686778cee0df259ccae10eda17fc3bf4b3791fa1ca259ac4b712392cc605887f6965f15240f9822a82d704540b5811095c32cc457082e305d614c416882d3014202fc05880bb06e2185c3ba86f10ee22cbc3bc818b11022cce13a85150a22020c0b3861c96632b8446d877905d614c405080bf01620dc43ba86f1165f121422684cd0efd2b860f281d115c21fdc054861704ea1dc41a8834f0f021874154877d165b17bc3bf4ae18efe236c3bc81e503a21dc41b58187059a0b94054861713c22b82442c88505c92cae0e881e512fe1844594c0a905c92c9e0e88616964b02fc45e4b2389b62c862bf85e0963f11e4235413b824a04ea58ec07b00fa16ea58dc07d00f2144a58cc0b311ad2c5e0d882e2962b07441714b1381ba057407e4b11831e03f23ffc1fb03ee1ffa587c21301f5256e181853d01aa256a586c0e10712118c2e58302961710a43f54b09952618ca583c0fb160b029c05b86109607029c07d4b018146185a57fc1ff11420e7429e4afd86d60d3c1a6819310452b561518ad495f713b4272882295f318cc30e861112fe02941724af783b6086a57ac37108a52bce2cb858f10452bc6209887e95df02844944aed87120e9a575c59311d52ba62ac85cc95cf033417b4ae586e214aa571c4130a252b862f8878095bb11c456e846a95bf160c2f04add82e203aa56dc5930a712b66318862b00912b4e2e78ad295af10a422f4a038ad6280a56ac19306d52b4e2e8882295a30dcc1d14acf92fe0b9a566c4c5089d2b2e2e885ea9353105c4d448c983c22322564c4130b712b1e2b985b6958b171c5454ac38166230a560c1db0a612afe0f082ea957b0fb41c04abb8afa0f3a55cc5610b0d2ade3f488fe956b061407c4ab383d620ca413c827089d2ac62438450955f004c0254aad860618640b1864501cd2aae214842d0a7a2aa630882c98cfe0e2a142c28505912a9e0f282e6954b220c36c42c98382093a15bc2c9056d2a8e0f7832505e5057e09e814302be012c316863295430e2c34086888c7714ec29c81fd0c752a7e2b587f28c7718ec1c54a9d8702112a54dc027015e03fa54cc56f10012a5e21784310fe5037e06f80db0ffd2a560eb829b11452a4e16b82d90c212a461be86790c492a3e0668918951b0ccc3864a8b89d617aa544c70b066e1cfa543c2a5103120962dd85b7082e103c4124a8583da20d2541c5b7042214ea540c35906ae187253fc5eb0b9a13ac31a4a7d885a110a53dc2d90b99056e0ad81650a2129e600c80170a6129de13f8277043529d60e2853094e729542984a718d32299a532c35306aa208a526c37b03ba14c251fc66b055d28e61e086b2942710ac21f4a1182fa037407e468b8d1612f2506c33306621c22504c3fb07fe143a4cec30312ef03cc10e48e187f610042da48d9887a14aa458c96105f1010e02188b10e5122d614f872491631cec1a2872b0be60d6c39e48af831e00bc07f47b38b1a14e234fc2a906d51a4e30286170c27009c4584605838e07dc10d44fd831a187225fc68107c70e2c29e42dd84ba096c1f1804884c70774110404384c61c0c3e0877f008612fc4bb876909fa1e4c19882dc89fb25dc3b482a510321c8419e82dc8087098c3bf8043097d10ee2e6843b0a5512fe3ee83450f2617dc4ce404384c61c0c3e0877f008625dc3b4404384c6010c16ec9990ea504b612e825f03aa0122021c2630e061f040968042859707f429d40438efe1e4c1ac87b305ba15440218293054e18dc31986ad133a0d643d985e30bf21f4c16585d714210b2e34c8a1d06f212d446684f480871e4c4ce87b30bf21f4c16585d7085627dc4eb80a1016e1c840ac804305aa29945098a110c2618cc13e830285bb1e4c3bf82dd097e0a9c14987b306b2188431984fd07a2181434785d5142113f63d9858509260a9c1498633140e0a4c153861d03ba072c30b80a714190b763c9877f09fa12fc3bf82dd0c0b10ac4fb89d7014222d439044fd8f26161424982dd097f1f4c2fc899c85bb0d64165c7b3059627e410d8221005a1a7c2b8869903f618ca165c7b303ba072c14185bb082e1ecc2db85bb081e099c21680a70882143446c42838ae215ac294868f0c3e10b40538442825b098c381877f0f820a9440c87210b560d9c30285e30c16141c1a487b50f6613f425f849308560b740e2812d0d260f3a096c051115e23840aa8283059604b216ec5d7077e0eec15289c104360884013802d05ba16e420c8691068e18c216ec27f00ba187435d84f703f2173416e861691bf237c20c46938a4a1b6225fc2a5097e))) (q (ReplayFast.packedGroup 6 0x1ac04542b780d60ada159c06b05650f3e03583ce80df01ac037477389921d3c2908ba48ebb2f2436c47478afa2e4a397cbc90d811c56291884c8def0dc41da46758a461b6a1eac51107aa144a204c7c10e42135c2638584880f136426284d502d10f2e19685e08793064447743c387122e5a035c06b17e109461b883b281d7064c34f406d882e2972035cbf90ee603ac39787b506460f24036806b0796300c095819f130219d418b40eb80d603ac20487b90f6a094439784070f5a2d3c49f85470bfe1e5c3d286f70f620f0c3d4848f082613ac2878979095a2a743d1440788121ee420387b10b262d3c3d287150f5213ac5ae47158bfe1ed2203c97d0ded101630f868287f3067c4c0425184a22fe43b9425190b61cbc3da832307960fe41428981033e1c542ff87a90e8e1d7416681f3080a101c18180d504a22f9423687a3090223143cb43f98f6a0c8c18b42518f4a1ed42f987b906c20d8c3d8832306ce1cbc12883f907960a1412989810bfe05cc0cf87a90e2a13ac5a28513082e26a43f889f490b707cc3da872f07961bdc5fc877306462f8c3d280e106060b3418b875d050a0c1442d4bf997f21ed2601c7b506460c62600c0a5016a187a3a3c31f0e8d2ffe01f88268cab001432a81e68e5f09443974be980f20ea25d1c38908bd2cce1bc852a92cb0dc429947878ffe0c0a3a3c3c900d60c1c599896484a3251c3ae83cb07920f0c6008ba30e8e09443c3806b06322fa437b8307166604aa5f4c74707960f241e18c0117460c64077816d17d22ffc4be830297ff0f2c1e483c318022e8c3a387b5063203bc0b682510f0e17cc3dc836106c61ec45ff87a907f207fc1808a45169e18743d2868109d61184232838d0862104c01988ab075200643ff497d81c225f25f4c2510f0e1ed42f987b917fe1ea417e82ff17d130063da82510f0e2fe61ad8bf897ff1ed412885ff0f0d2ff618388e697f71f9c59d474784a21e1c3da833506460ce43ae8773114e1d1a5fcc5f30f712f060cf836e84a31ed41e583c9078610243dc834b17462f041288316977f2efc1754bc187960f241e1834b17461ec415283f906520cbc196875d02d21d1c0e9836b05d620340c38bc093f7171c4fd4bf38c4e00da5f8c78706a22fc2484c0c912112fae21e85308f632fac3d88bf30f692fde19482f497e717bc5f94bf5806e189c30e4bf386a21ee25f8c7b90813101c20485ec9023033c4084bef832618825f6c1ef12352fae3c387b10bfa1ed25f4c3f9060629141b0836314ce2c24549821d002e03ea5f3c45b0a792f96202840708d711ec2354be3880a01ac20380eb08e92f860eb821a97bf166434c4bdd83e6086a5edc1db04390246048830297b31a64146829d0c65094603683cb04a219d60e1824e84a319d41284bd785b203641814675848619d2128c06d0796070c1284bd5860a21525e9c1c3062d2f4620985b4979f076c3b24bcd815a18425e5c735054a1f4255dc58315752d2e0f68b4a97930cac4414bc786fe135c2254bc5806224425e1c1ff05812f064f08bbf817625fa5dec0b105d52d1e05c8aa7168e0b9a5ddc0b908812ee605389b8976f0a9c14989c4976b174427385eb0b5a143a0aac12902a92ece18382f497630a042f54baf805a03f25d6c05d0d752eae167880a8497092c18b4269847e09a25d4c1290631158e2b1831696d3033c229480990120c5a5abc03301f92cce0648b6895f707640e486168c9f00dc3148682832f193c0cb4a7195fe14c2522c02d162127460eb89d09377029c4dd4a15942a29c24bac8e112e913ce1fd8b5687ff0ffc2794825948a2092133c40104cd2bce5188b32907b0c1441e4aa188022bca4d4c3fb13512a261ff8afa945b175c51649c587fe27124dac3ff15411c4e389882285b70b3c4da423585b608d24ddc2d9137528662e88a189127292c4494a0d941a2a225d3c0cf0d91298606486c6949715f45304831949620c25d2c747079d2e8e3b983ce872f008c1cb439580460e525d0c42b085a187c341868f173f0e2c3d94b9d854a086a584c02d004e2c225cdc16b01d90c76123831c9733038455a4b9788260e8a5cac1ed0d8128061bb8a0097271ee41e74b578b662d5a234c8550d81119e234846707612a8627584e715410a3e2b9828f0b6d2e46256887a971f15a42da4b8d803e008c2384b4783a22d1a1c9c02307252e2e19785e097130e042294b87882a064c28a4b85882a144a5c1c41507512e061b983770fe52dfe0f08b7d86861d0a5bdc381113d2de642a86d8904f209c2284b77838a0bda5bac02507652dce05082f696e3212c1794b6f90aa1b6a362c2f303d61b125b6c2f316d707ac4214b69864e0bd25b3c1eb0d812d96194831896c707ac4264b6183d61b625afc5b10a752d76562846096b70e141d74b59807e08c25abc9a90b6215725aac0cb090e11325a9c7a10f8623143b541698e2a0f3a045c16901152d462a383910a812d3e202840708e91a7600486c50d3a007c23a4b4d85f20bdc1988310961f2c3c1814b4b867a204a5a4c1db05a602941734b478a520a0c2158442968b12c4273851096731a2431a85cf0b992cde209850e95c317842b4852a94ff2bd429846158efe2ce43bc8615096e12e42588ae10eda1dc416682e505c602a405d81d10c32185c34485f30bfa1e043be858f0b9e) (q (ReplayFast.packedGroup 6 0x187c30886830cae0e2c29c8204992308046484ca988da11cc1c385390f1d329e0d88204994b03045534ca38612328642a86c892df25bc0618351193b20e43ac8b710652213a4b7cc9f193a0d44650878b126a25ba650c4810f0623144b7c70f06b625bc3b64a7d815a29f264ecc9d193f0d443c44c9d859a03bc64d83510f0a32743c584eb126a222407281e105ce0d845f58c56993b12043c181e1138d326e1a88742988b0cbc6224269856209a264cc97f039a0b8a061c0c31905324e05087f6909f0d6c3b6463f89d62cda061c3510f26030c1a8863f19261d64066844f098a13544f5835b0eda0ca417c8317048e213a64bc451192b0dc45394c9381860d44395863f0d0d323661d87428d0f0b343438ac181420b92343c45106e22b02208c9a90b3a1a1c35e84110c4128e61eb8a389877220c41a4c31885210b40734c2d815a26e24d5c9ab0ea12e460f686c28a672e442994bef8e7e179e5e48844818718fc1a8872b01860d8c1b085e709c613ac2f4878b0fda1e3c5f786850f052fbe0978c8d0f11179e1ad876d06c20d8c3c484b70f0a144428781890c62188430e86910d062fbc3ac8c2d1862179c5b287928bcf222c2f34c31986223341c68379111e106a2f3c7830f160e2c4568c9081870d443c4872b0f0a18fc077870f06b60d8c1b0876d1876315c27184eb0bd2179c3c58a0f01861e0c3f68c918d0a1e3a507c2cd03b6283c47e4c3b895a1e4c1978c3b10c92fe610f89f3006d28e651c85788c7f18fc6414bdf898a2fe231fcbdf08f6121c1c9863f06a21e14395870f0f161e0c2758b8506b60d8c1b0876d0c3a30dc3ac87930f160ca418b8bc30f1e32442f08c270c1216fc2bd85bd050a1502648c7850c421af427584ad098a13542878b3713d610342a88ad30b3a2a2a647c83b00112f7e641863f06a21cac3c4870f096e1e141b18361191e1e0c240878b09d610a44668c310a22143c22083d3031204c45698a67139628645ef85ea991f0d841b187890e1e32363c28c8f03123232647c7890e1e12dc3c28515082a32325f7c0bf11ee2fbc2204c8d985a18725f7c42d15f52df60bf8bee8c7f320c1a887930c7e0d4439584870f0611ec3c580cb18fa32143ac82cd16fa1364275878506b60d8c1b0876d187a05cc61385e10a260f545718743082a25f454c8493104532161a088e498fb1364065848702120c341a085e102b20fd45c44c2992ca227a31fc63f1905267e1a8872a8f471e8c392463f8c7e31f44cf80c9190a0bd24cfc63f0e5630a439387a30f5a1fe231fcc7d025e0d4431f87590192267a31fc36106c61e243c2812f01de18fc240878b09d6315c0ed8beb11f9315e2888c570a1d267e4cf82f48c7f1e244e48782880b10141c640c386ea257c45d843f0396077421686190c7e030a63ecc7d1905322e1bc88cd19130f7c2994c45825231120cbc081032d320e1a8878c98fb0c3463e853506a21cac3c48c8309161e2c1cc84eb111230c407283610602272c58d821f18bf01fc62f4c83820a12043c1812f0f12267c6418a858e862a1417c4c8783ae14c24cfc99f0f2532161a0873a9907075c4e34c8186f614c263fc3750e8931f663f8c7d09d60d44395878903fe10a444482ff0bcb17342f2853a98ff0d443c74c7d98fa0d443c184810f1531f6186810506a21e243c9834106ea29ca63dc61715e531e60f0853098ef0bac17185310a5a0b441698019167d1fbe3f7803f18e51fbe066811105ee007c3f749fb93f6118263ac01d02210ede2a483b698e703344134c71865a1cfa1dbc423076d1ed626287b498df058c2304c6d9636087a635c3250ea531a65e4893c9887310c3b242a3854630de5948c3685470d4c61c82a306d5319e14c8c5498cb27542264c6386520bca630c8030ed9278e26c89e298bf020c2894c5d8d6a167a62dc8f3103930460cc8c1098b310342874c578102254a62acb1b0441314e2e982cf0b9931462768464989f01e40cb4c4d89b62e4a625c3890e2131261a18c26988f0a741b54c458992054a49ac4b71269310e291884498830e6c4464b8583122e1261fc6a70d7a13041df859c987b13640a98c3b8c12178409485ab12f90a8e15189e0987305dc0c3861c986f2bec5df4b2985a62ca261acc1f0e9930ce28883d5095e1a62618c4eb15ad272e1fe89ca98571dd46158748977f2efc1714c2f852e236a616c4b71186257c05580bd0396185a60ec4c5183930ae5e486c898530d2c3944c278bc21604304495f86ea257c45d463d8c1a18f23aec75d0ea53096313803498470e9444380349843136c0278158983f2f2436d4c1d89aa14841e74b7d901a2df260dc173119d30660d3819b00dd305e1048008982b11ec4384c13821e0454074803b00dd30460ce806e981f13dc00286ba981b1d342be83ce98170a945644c098f1e148c41a4c0797921b1a602c58309b6178233ac6750f9d300e2c1824e97f313541e74bf1895a233a5f2c437080e1022570c37115c12f8e2be8bc78a562e5e1e78371113d2d7623c8bc6969f178455dc4d5098a2e4a536c41b0a1d29762f885f50fb925f63c8857b14d924fe3dd84d30e2d216e4b7874290af028407c47b984ea2be23dac4d513d51ec60ed873a8f5b07840ed87248f531ac427a47a58a2a125427a47a397921afa035c06b10ad1e5e0358aba8117) (ReplayFast.packedGroup 6 0x16da69bc1b911fd08ee11d81b89a6b01ec4834d33835e210a0afc4bb10a2128409e40978c6218ac31b864d02be012c2598139012e0492698c9e109fa311a697cb6105f134b666482f89a5714941e74d298682328a42ec3090a92217267ec3d30a5521b618488550d8621b40648cfc8d730c2435c4d278f3e152401f81bb0db134963ae87209a4702fc401488586ea221242ec03f10b9348619485e09a3f07bc1884d1d837e24f268dc29f0e7134661f685e09a2f114c43b83809a2b0d0417c4d1388ea34460b684aa9a1f114c0e289649a1b33d42294d0b99ea1132684c32711c9341e06788269a0b0ddc1d245058056141238ac7150fad340e2b483ca980f301c37848b58f2e17822b3c183150e22d41b5447388fa11ca293c5670386149a680c3410bc133fe0f7891899fb2acc178486d865e21b267dc30916dd33e60d88654979b2a4c2e64aa386122a8a5d0c32f065a1c225b7c8550d85077e0ef8b6e95e710a45d04a73865229ca46fc0c117990fee1fd88de9207151c4814a0984ea2bca47aca0911e910462008410986728c46194cdd841e33720cbc3fb032d28e61fd8a3880a70f1c0294043841e010a5b8c30916e1240e2408902980b0d0c6024155865e0552657c32d195d0ede01e83b699ef03244224bd5866a2f525f6c33117d92426183890899eb0fbc1c04a6194c22fda638c32918e133ce2b88b3299e309244224cef815a33b616982e499d70aa40c3836a99d3060c05980f899cf179c3ab4cd1921a0be2087c0c9021d2e461798b910e1105ee0bd8cd099cb0a5c0eb88a289fb05ec27e4ce3836a08122f3c5e70e7d3386019821e8b0b2ea42c248df805a00cc46f403b8076045266fc29f158d33760e28cc911822d8a35cc76f0652215435c4cdb80f60e9a66cc4291745335e35f81bd062d1286250842d02493356635877f067e1d02635c32918d533266648b6b83de2daa664ccc90e49334e0c683fe99a30634319426584ca0c6a667c73f11062112666c01b0889332e4fe82f2999307b435f4aa395462db2658c0b71961179e2f3870a998f15cc4b04cc5837a1b6a661c34b0e191e8e3d187069983154c29649f1814227c41154c61852e261a487c57b121d29861a0885514c129b618882f4913b0d4444e879291eb18844e2869714d9227606183510f121bcc05c8c6106a21e343c480c3113a1bcc47a84b70e1e0cbc0f08c8c91eb02e447a4cbf84fa14ea521c58313d522761a88789018622743794629888a145407f807d14860e8420d80390c521a5a65ec3750f0532ee1bd897e9973103c1334cb7963603f265ac1f3196700941154cb1804e03fa657c57d048e09aa656cc1f0e350556264815499570de42224ca9896a103c28a4c898c22189401c4c838dfa25ec3dd4bd980f6003c57c4b9587b632220ccc34f03312bf65ca82f283332f6457e40c3818606643f0429199061d520ccc0c303321dac3ca829118fa3216194890a98fb0c24234429181861e543ea81990ed61cf41488c7d0e46062c642833f193f23a43aa4c85831623a41b58755054a0d143ef87810b020c5c5b285e1048e129c26a8b9298fb0d0406684d9190a182463e8acd0bc22c8c557c57b17250a4606187950faa06643b587b70f862b541a78c9f0e4612dc0c588e906d61d541488345067e309c31987810c5a2d944a5811709be04fc09e83d1155d327e061879503321dac0648341068a1e0418b82f9037a1b02641c8830d812fa60e28918973b07fc5ce450580621ffa0ccc0c30f2a1f545f487c30332141439187b7068a0d341a7818b059a0b94594836b0142113c256851115e6126c60bc49d0b991416061879517d21f0c0cc8723068a1e041a6834f0faa062c16687b708f60b94594836b0f9a02ec3fc87e316de2bcc64f87548333030c5f487c30f2a032c26c83450f020cbc2f086090afe15ec5c98acd188a04a4489847b033214125f4c0c30f2a1f5416687b7166a1c8c172834f0ff20304056834d068a1e045b7872f8e5e1d525b7c1cd0c2218cc0c98c468f0b07a4104822a8187030c641453386122dba061c3510f26030c299878506a20c240668bf7109d1e161a887590f0a1e4a560cbe90a251e161a88ac10f1613ac29987851926305c1b1836110e2113c38784ad0a1e14440408b2a993f12b461ec32d184d305e5608533090e0e4c1a887830f1613ac3698785018630f40b98ae307aa144c3c8841506c60d8464f8ad30f1e2a2c2a2858b182e150261ec35115821e2c27587850a660d6c1b183610eda30f43878b85165530f61978c3c993f0e2423283010a792b061668ac106a214cc23d8871018611442278371098a13544f5835b0eda29d40298c790e8518e630f863880a715f419682470b4209ac15e8052993b11ec4134bbf88f61fbe18487ee965718cc30e8b2b177d2bce28a8af301062efc31b86310c9a18ac092813d027e02ec1ec8257009514ce2998c9186a21e4a62bcb6105e130ee41c8b710eb125be2b98413132114ce64f80c306a232741a88533166a1c3c197884e8a670d443c280ef06b60d8c1b0876d0a6613ac49a8c5718761d0c0f08beb05d114ce1a8896f06b61db46468b350186083c07781e105d2324421e8532992307843c5836106c60b343c28c5709c617a4648895f06061e0c06a8ca8992330b43c582cd194a07844af87831922)))) (q (q (ReplayFast.packedGroup 6 0x5e428848f1896e23c24b2c56912c9347668e82f29ad3062c45f4d678ef60d143c74d658f1e0aa414a87ab069e2caa414c82908dd1e5e3eb878f0bc235943cd84870ad2324c56687970ffa1d3a6b2c569082626443a785831ac60284401893d11061dea6b1c3991711274e06589d29ac3272c2324d5f882a143a627c21b0442057413e8c4e97b3060c05882e506d60d541a982d105d62f6407f440588c2117c06d840483d707ac4094bf397e61ada6aec18f005a145404182209ab7135c1bf8b5499db029467643ef807e151c116438587de0e12073c30302c6039a6acc9dd0a4a2112521ca430e8534ae225837f1a55329e1098ca69aaf005c57c4d5585c60bac16780b10eda0cbc3874d538cb608126a8c0311a9f0a9c10f4d4d83a6086a588c02f1621352e0588b98948715f45214d49838a07844238230967f03840ed88fd014a02d418181f70a5a2cfc2984d4781c210a42318979060607dc0ff81fb02ce272c1c6802d160e19fa3c3c2d506b21e1a42dc85b0e1d35160ff87ed06060a045844d43913a1e526a0c3270e1d34f60e28919183d34de153829310451a5633d86949a5b13ac2324c078dda301c3744d1f83a6228a68dc333019e05625c5c4d91715344e126831699d316bc4514cd7878a0f342c34589878a0f342c44cd388c2117c07289ca97c30a6c5f04ccf8bd609d45694cc587b60ea2658c0a301fd327e243844e98eb0c9c623c34510652e6e5cd8110986b007c63a4bcd819e2f3417b4c1f8e862f460eb872a979b2da41b88a74975b0a5c68d4b2d83ae2702593c4a508a52b9640889a295ab2b942294a4b87b614aa51ec401175a167a4f6c18d188d232604b87c0918f23cc571489395ca227a42ac1e5164d206600780388b0b0a342c247b788ea1b723d7ca4b112615ec3a84771839606e234ec0070d391b7e3a688c90f311a4627f8d1284bb16dc53185950c2e1fcc274861c84a302e4442415f90aa21320a4c02504a1025e0af8351012e1a4209ecb6718c5025e0a480b30306057c1a887e10f6e0d141a6834f06d61e045b2811719d203fc09c813d14ba01ec1f0800b149223bc04b414982be0d443f081490bba1c8c2b487b7068a0d341a7878117520c5c2b1823317260f442c1857f0eaa1f7c14f847304ba097c0f18ad88293057c1a881490d2325ec3b5414982be0d443f0836701de0d143c08b650652348408b84ad027a1c8c0a482f917ee2d9c188413d830602cc09e45a78b02327a2c2c07b052e20520afc97b02bd155625683ca89a317542e64425868a1de21ffc4170a290a1e2dc89590a25093e17c8d1f05e906f63ff821a82bf057c0de824f01c217c467485ef07fe1d9a127c5f109a2093c14343ff88e634f42148351069a038451e89790c66188435883ff032232a446388bf01fa2a2405b8bcd102a15542ac8bd087ff10a41ff8425016e12745e6428788ae276c45f836b053e27b41a280e119d203e43868707014233fa127c4d108e634f42f88429068a0d340708a3d12f218cc49784e30bda162c12787790322231c27288bf01fa32a405b8bcd102a0e7c34c85550b69093e1a083171752159414381c3049e13ce60283ce89a317bc214836701de291c0c889d701c203e438f80a106821ebc17a41bd82be06f43b44473831a1a7a1c1c5d70b9906f61a2877f01c20d3c1a683830a0e22246748721064e0c5c0de82f90142334c07c4383868a1dfc07080ef0fa606441b58ce9118e1c8405083271a6d057e1a2815e846f10ac220415f8d22057c3b487570be21d8c1e481ef98e2333a0afc69102be1dfc2f88779032222fc394877f0ee20d441a6834f01d60f2452f8741067e07bc3fa805d0cc618dc356861d0c4e03fc4fb84f309ea08dc57180030071057e348838308e62d94194831702be060c0c6819106d2276c3d38ba9069a05ec3168cc50dbe08cc19482f90012307c0a4824d079e1d3443d83d10091057e348847306520d9c077815f0622318c45f8cd682bf1a442398b65022e0e0c26880b314ba02cc3d3834d069e0dac14f82a90c6e193467480ff0272057c005809689a30ca418b823309a2083c1a8834d069e28f41b5829f055213cc0508d2c89e718dc35689f701fe13d42898ae3102a004422185c709e5134638d836b053e30d2239c3830b560d9c3054383870617c43e543838be20e0c6358327053e206439043838be213ec077831902da16ac2f683170aca0a1c2d384730b160c64372843715aa060c1b487210b6e16e409385850ad2102c03784d1009e0e0a56ac8ef154b2a943a94a5d896e04f20dec1bd0db11a4652e8ad50fba1d9c3be834d069e0ca43e8836701de1a440508bf70f5f0be45b183108d2306441b587af06a203fc4fb807b0c6e18c4356869109ea0f54289841b0066350a56acb2d14ba28f456a80a1016632c40778d41032217bc390832706d634de697836706221cec178829713f92b5652e8b2d1a8a2b54658c5ef0ed12b566a085ef03220d3439d836b15aa0a5c6358317118e03fc658823306020bfc10b8d369a8b083c1a7834d1a82350e6a18cab896a32aa6a1c19106a20dac07f89f700f618dc3188823055a1ab4348856f09ea144c47d841a9a8317bc3e94d3f97522e4a51bc15d146d34f60b18167111128f651e87a6905312a44144d3b91061b6a024c25f04ba00540244d398502) (q (ReplayFast.packedGroup 6 0x104462089ca894f017c03380650e3a20dc003810d0d8e03841b686db0eca1cdc37384eb06b634b41b183611036143c23086d1030a172c2e3842f06321b0c22783031516129c26b85370d5e15442084765866a1b9238ec007021a1b1c38e86da8e9f1b0439bc5f30dc90db600386db021a1b1c5c686dd06da0284256844f0d921c7604b89790da61b94275850b8be61b0202ac3f50d5e15f402a444980ca001c361812b01622d94367436d895a019c032805f000e03845cc8a3706da03ec07c86c3106e01e428584610b9610c4181827d089e2e9c36782e9001e06c4350436d92f20384465410d803a007c22486cf06da324c086436d800e0db436486db0046007400f81730e3a144428a84e3081611b436e88cd06e20ec41ba86d48e3b1124367800706da1b2436d84b70d861b940cf883501861c7421e80070d9214c406080ad000e07441a7834d0d4217bc07586e28e3b112437fc7f70d9d1126003836d0d921b6c00e801f08920c1c0898c3502e6067c05086c3096e008c00f88d712aa1442224c2df000e0db436486db0046007400f8835089204340508cf70d86207425b84e311ae11b436e44498186019402f8173035a001c16f8cf7186a0c2436588350dca17bc45f86e286db019c032805f003a001c00f8449019a0db461a810d0d960c1c0b98835035a113c26b814d098e051c37f86af068a0c7436846ff91d21b32279c007068213cc0f8881286bb1bfc1e5857d06b91bfe02f84d5123e168435744498d9e0b34172801d003e02840868c350d9e019402f8449035a0c2c2b1c9470d95112643886e486db03341848c3486bb160c357413780ce001c1978817062e2ea42b18c030d5d04b609687cf026e35d43c7424d989e0daa09bc1370fb108f61b585b70b7605741408196826f0934096c12d0eca04dc4a38736826f0d7437f8137095a08f43eb812d0eca1f641b687bd123a1c7459e8c690e9e0d0c1fc436d8fb204dc26c871d06da1e3c11e87d7025a1d946b288da86db1f6409b84c509aa0f3c096876506ba1bfc11e87d70dc20c2c59e874f06720aec2be836d0ef60b3c17181c504d6090460c836e888f111c224811486db0aec1b68cae86bb04dc4a5835d0fb11e6e23c846e8f2f105c1afc2a70b750d760968765016202e43de84d90e3904de09b87d906ba0d7c3de41378a5a1f641ae87bd025a1d9409b871d1a3a07140f08bcf0e9e1cdc1a18797057623745f188168f2f1f6409b871d025a1d940f0874f068607440f28bcf047a1f5c3d5878f11221e5c37f819114be33b413a861115f21894589816715c600e23cbc35d0f7a1f6411e812d0f2e1d92279c34309e615f440b435f826e1c7411e87d70ad215cc4f1874e86bb08f43eb8cf3025a1d9411e87d70fb21f6c4ec8acf03a207944fb87ab06ba14ac53e8a9e86bb04dc38e87d9086e04b43b285070bc6227419d81c503c21d3c5e787370576237411e8d1d0fae1eac1ba85290f360d7c2be83cf17521dec629835d08521bfc5da87c686bf04dc38e8437025a1d9428385e3142e22721aec5d306ba0d7c50d8d7b139a063c69a4bb5833e0c2c01f848102292b3e11e87d713ee14c41bc8ace93b304b43b287d9026e1c7421b87db0a0e178c44e833b01721bfc4ec812d0eca07845e7874f07f21cda3edc7db0be604b43b281370e3a2ed41a1832f0e9e2eac3bd4bb59ace04b45da87649acf04dc38e8c698e9e31a46b34137825a1d9409b8b350f7935ee30e8d7b104504de0968765026e1bfc058894a826f347440787c71afa121c09b879a9b03104c5a0863f09d612e42898b8502f22a8466785b8826f1eac0968765047a1f5c6bf878f08261f642f987db0c7e13ac2898b85026e05e459582e50b922ec26bfc18b11b603ac571829509da2caa6bec12d0eca08f43eb8d1d0fb21eac2268acd06e235f43c7818b165214c43f18855140614aa6bec12d0eca35f429781e10e9e0ce445a4d7d8ad215cc2f083390e9d08c601f830b04612b3e09687650f5627e4298868906f62b3a6bdc85513f135ae25b8d6a9af328746bbcaa1199e16da6b7c15d15c53476050894a976b17844f7c5690ff9252e09687f70ec924f60378865824e2192407c47b089d184e1678314847b184c11e878e8f730b9416882eb032203e407f836b02c601ec00787b88c270d443ed85ef0fb10db60f4893c825b1f640968329062e070c49e424d8f9e0d442f887da825b359c09687d7047b17f43ec412d849a34741b683070dfe35d43e783050e6e1eac3ec85f30fb60d840968569047a3484256894b176a0f3c1e884db09aa1c743de80b3138605d42b58822847b1f642f98d6f0fb504b63ec85f30fb635bc096823d0e9d04b60968d1d060a1cdc18386ff1aea1f3c3ec85f30fb60d841b687ab0536184c2dd85b7082e103c2c7835b138a1dec2888363062e061456c89ee825b347418287371aea1f3c3ec85f30fb60d843d5812d0e9e1f642f987db1ade08f668e836d101d04b614d86050b7616dc20b840f0a1a163c1ad8a670c5a197c34c823d168a04b2126c24d0fb617cc3ec424d9ade34741b68317049a24f2454c8a91a3535d62ff87d89ae70d5c30e8617023a26ea6b8c16708c12ebe0c08bae82eb03740ba80f8901f1b844074d6f86b61dea68ecd1d066a1f626b6c273132529a65268221043600b40fb8a689ad7) (ReplayFast.packedGroup 6 0x1c36d88350006053418486cb037a062c63a86c2837b019c032805f000e23a41a28843064a1b420d5c4c709ae1aba0a6c0cd00ca017c00e801f021606b40a68bcc826f1d945fe8003821a001c36d806700ca017c011801f0d8e04dc36e80030d8206ac41b847908ea1b5437284e3000e17cc41a819115c61d3a0d5c0970da606f4372400380ca017c033800305aa1b4416686cf05b20b5c2e585c9026e1b7400386c7021a1b6c0d58bb106c60bfc28086a108b202dc0578019106e1b0c53a881088b3019c032805f01f600a400886d5088611e441b41ab826e1242001c0070d8e06ac364800312d21b3a001c6e5000e1b1c0d586c9012e1b4c001845910651246271869c837b001c2854003800e1b6c36381ab0d92198c04b86d3021a124400181370dba1b5c0de8671095a12d42578d210be61b9c2fe86e30abe1a44289841706c635e2348c0210a1216d42dd887f0b1e2edc3708b510d9519c600386db0d8e06ac36480970da604342488003026e144428a85f30dce17f437184171952138c5dc8663012e1b4c36b84e709de2a8433880a1016e0be45fb81c5060a1b2c3ff899c8ce30e6436e86d7003e19c20dec663012e1b4c1cc86dd0dae007c2b48d210be612b437385fd0a2214545dc84ef0dc6138c20b85b30b5a06f4338c6710d9621e431d812c837b025c36986d7014202dc17c8bf7038a0c140de86ca8cc7025c369876512f61b3a0d5c0070d8e06ac367866305ca02c436186e5000e0cec1978c471069198e0d586cf026e1b7408684790daa000c00386db0dca198c34886e30b0215ec2bf86cd0d5e0e040f08973113d198e09b86dd000e1b6c011801f0cc61782348c023003e231a0d5c1ab026e1b7408684790daa000c00386db00ca008c00f847509c6140c57183ac8cc712b44798510894b00cc45041ab826e1b74011801f0356129423a41ab826e1b7400381ab106a008c00383510d221b020d5c3c5026e1b74086847900ca017c33181ab0e3b033c5c446ff806627044508d6d0439198e00386c70eca0f1409b86dd021a11e436a8003004200745c480a1116e1b2c42483050d9a234c0e288c10dc61046163836e8007001c363810d0db605cc0c881850da61b0c00180f508221b3c37f8491019e198c2638d0d1a35198e0b980070d8e1b6c0c886d3030a1b0c08684910e3a1d9433186cb0d5e204c0e288a10a421b8238ec0cf09ae22a237fc4110d9e001c363800301ea03c406c86db03221b4c0be818f026e1b7408686d708f21b2433886cb0dfe29340e587ff11fe09d410f46ff8dae0874526899a8ce3008400e83050ce2089c117854919b919c600e802110921b3418289f705120b1c3718671198e08b2338c547025a15cc4124411800e1b1c00180f10fed000e00386c7026e0434181827d0006124420886cf0ce203dc3fb4671800e1b6c3638303000604dc13e810d09221044367817d031e03ec05a80a5162e1a82208c6dd086e1b5400386db030a1b0c0c886d302fa063c0b980650046007c5d387650cc61b2c0ff8993114a11d437185f70821198e0038437174e197618282f480071b5c00386db0d8e063c0be827d030a1b0c0c886d302e604dc36e810d00ce019402f839908f21b24372833b08b21b4432e86cf16ca045c4dd800301f6028405b8bf70ffe0c1436540038dae017433186310c46000c01387fe8007008400e86cb007221241828003001e002c366836f0512155a32ec6d70c62188c31b8651124a03ec17481db10311166003817b86b6142a09bc0070d8e043436d8457091a10dc09b80a117321b0c5d386fe826f001c36d86c7021a115c247813701c205ec32e80fc86db0384181827d03fe272a0bdc0070db61b1c070810d08ae123c246836d08c2139427187eb026e1b0421b839902f61b841c6867f0d0217b433c858b0b461b8c1cc86d7140621f429585b507a60df20bdc0070db61b1c070810d08ae123c246836d08c213b43f581370d821b5c6a2887d08b20c0c29d82d705b20b5454982810d4219c40bd886a88b30e6436b827d0a6e205403d807d0b720eb637185ef0dc90db600386db026e1b041cc80e108ae172c2188303075a138c27684590e3a063c07e807b00fa0db409689570a710db6086836d0b16168c2dc86e28e3b09f436b86310c46197407c80fd001a1ffc01c465d800e1b040c887370da50eb62e580e1060609f42178431000e1b6c09b86c10732115c23283ad03fe0804280865d0d4221f453c80fa8cbb28dc589800d191114060c78cb6889314b400d852a875b09f41cc810d000e1b6c36b86e1071a1a0c340865d06da168c37183ad040a06c4501852c875b1a04341827d0dae29140fb861d0c3e009c589436d80ca17b449b8501075a2c9a09bc39901c213ac696846106c20d8c2e585c706062a2c29b858b0dc2272c49b8a450a8e1b2a086c13706da001c08686c70db6112438e86dd00462b7238ec0a1000e2e6446b8ba70d85112605086fe826f04dc5c686dc8823222c28184a502a504de003810d0d8e1b6c033806500be038438e88370822064407c806700ca017c1a286d10dca2b3409b84488e9f17bc37146718dae19cc1b2818f0ce203e407e800d0c2d129e05a8aa688231b4c00386db021a1b1c1b684a70d9e1d3c07082cd060609f42758d2d06c6206c2878461031e171c2178a8b0a6e))) (q (q (ReplayFast.packedGroup 6 0x2f2c0e9874d100a0b3c3bc832d12862f7c4f383ca83a7074c474880d056a0bac110827d02ba0b441698079001a260a151c2a30ad216043d6852c85471cd4151874d058a0e92151c73505460d1c1a443a58bde1f521a3c35d07950a8e3d383a508da0a8c1a3446d8b5629221d2c74d052e347a162c1d306ce178c061834b0dfa1de45de8b8b0e35041e1b381010fa6041c1d2874d08da1c6c2a187d501861bf44f782c5102d150e2d58a4688db0d9c23685ef018511b61d2874d0dfa02c455f43a58b020afc1a483cb17be07a665781e90db50d262d58779148e0d2c3ea434793c61c6a162c7a717b2073438d832f0ef1041e08087d3020e1f44162874d13c61c6c6758349065a0d1c3bc434993c617845ef83490ef21fe40e2805286931f444f1871b19d60d1e40187fb002e02a41a4834713090b1659e87d0820f1f44083856904a6160c606852b06e2324c44f4101928e040215ac29b1a99040639a8101190504b61b187f082031f4c2a1878d145e17cc41887bb02020d6c3bc8323025a1e34185836f033e252438d412d945e164c1ad877906461eec14482c5056a16dc2b485e1000612b448e871a82031e34080820b07e20d6c3bc83231302041e59e874c82031e3418587bb0a8a04b43cc835b0ef20c8c1d282bb044e041c0808980874b1d342b986de820f0dd41858227004a0e941c3836f0632067c083888b0e3611b459287c48a8b0b3444b45438fa61eec1a88a49167a1d34212894919591506066880e8a7f00bc488453583fe0b34181816311462f6c13a807b17e9149e16289328a47070c3be45218ea2142e441800889e70c1c40f41c383860c5a001c003127912460018c8e88b3000c608431d80060c721f8c00318310fbe0018c1280d7000c035408b8006022a15bc003056d0ace00182b280df000c03741c3838621320f8c1f100cd07364f682cf05c607341728349068e355a1e2c4ef02ba14421d6c0b1156900260018008872f14d4293412d87de04b21cac68502590e463c2812c86bb3074096431d912a04b2186c9030259099643c812c841b2164096420b841604b2104c53f025907c6104812c837b0e4409641ab8b4a04b20bdc523025905362a2812c8297151c09641478a8604b2086c5350d35041629a820c80cf150409640658b4604b202fc5210259015629a8396804714d42a640218a6a152a00fc535072900761f683f10895001e07d8a371a89000e003801d106a0d443728007000617c4360401d800617fc3724003800e01543648021000625243674003800e1b6c02a86c9004212dc001810d003a028446b86dd0902230c36a401d803a1d945d98002803b1b5c033800700aa1b2436d8021096e20d400180c3103a138c01184410032062c0868b350d9e0284032812f00be06b400e801f02160c2436581bd12561b7427280ab09160e6407782f9038a05342968a030759008e011801f08521eda033c00700aa1b2436d8021096e008c00f8067106a233462d86dc80cf001c02a86c90db6008400186e51082028405f86cf066a2eca010c6e5000e1b0c001802101421fdc67b40218042001c36d88350d8601543648003021a019c032805f0dae041408481470d9a0d141a6834f0da22fdc36782cd19de077c171414786860414003883500ce019402f83450da230140a386af099204a42f0826502ad051e1a1857d048e0f2c0a3831a820b000c00e801f021604140a58d150619052e001801d003e042c00386db106a015436486d706121b3c166814b0d9a33bc171834f069a077a0a5c10500ce019402f83430296056402884590da23114357857d0795052e1a1806700ca017c26484db0d5e116436885a102960c72082c003003a007c08580c3038a041418487f90d9d041600388350d960c340f88341038a17bc60286e3173a1b8429086af0992295c6804021800e1b0c02a86c90006043408280210dba120436a817b06162724365417b800604140cf801d003e324c0854105833e0074003801f0d9e33dc183810a80430b3444b8105000600842b14153843601ec10e414d8c4e185c0fb821b043a01ec01b40218042007441f41058d9a041409bc0a1157d04163668055000e1b0c001819f06ce1b2407786db003a1b5c00f810b06161b2c45381d305d203040568a9919162fac08288890a22319c07289530ffe0a2c10d41058dae13ac272861b0bb2283a02ac003000e041437281370d860cec02a4137826e1b3c16682e505c6071405086e5020a04340018487025e053440586cc829b001c0a6817b106505361ae83c516f50156033806500be032c0cf85f309b2274c373835b0da2205c6228054820b04dc36780070db620d41a781050dca019402f80670dae0b3417183450da20d34003832d065e1b343618b2903bd041609b86cf0ac61b9400180c3000e20d409b86cf021a11ec36e84870daa1b6c010801d029a17842f785690dc6104c2dd89910512210c2be85830d5e0e0444f80a1020a2414174414d869e1b5c00384ad09b21b0c0c588db0fc60d145948a08826f000c032805f003a001c00f80cd026e0534184810b035a2f3426c86d8829b053409b8003019a043423d86dd090e1b54033806500be1b2c5e186e10a42116436882f505f204240e281530a620dc4229889b0631054e0d58153025213cc3724459800e0d1441a414d826e) (ReplayFast.packedGroup 6 0x2cc22284b70fb320c43f047d78fa61c1404b87950fab0ccc182846882cb0e241ba8cd9125e0b0429c88fb110e0e8c0b2827f111a16b451e47d38fc21f4c63e8c850f291f3e2bb856f0f9d1f4e19a8c7c8fa310fc222842b085a02f44a087cf839e1b923e3c8090e911a7e29783490b7513f642a84fd0d3e18223e2c6e70a2919f654a829b03ae15cc3de85bb0b6e088453b8a990a5e104c207801109ee0df433e86ba823f0c14650411d823a047c37247bd8ae6075c14d82210a5e16ec58e801107420d223ddc1bd12751ee63e083351945140e42a897f05c512a625485028f6f34ac00447ab95762c845c945a78f561dac3d387c30fbe0d04512854b0322169c40b47ab81861f7a3d3c09714491e6619a83188f1f0cd448d478d86fa19ec3054787952200e23c2c0cd10bd1dee4078b9a87b3002c1ec804a884b0e242098aed08c61194014843109da185c30443fd87fa10921d2c3fd074906061fe81808a6b0ff429a477987fa29a23b2c3fd1b011d8e1fe8d728e9f0ff46bd474d87fa35fa126c3fd04991d1e1fe87b88e6f0ff4501473587fa34da38dc3fd0f0d1bf61fe8cce8dcf0ff44ef425d87fa09722c2c3fd0b091b961fe87f28dc70ff4532450587fa141227ec3fd09f91b861fe8b2a83bf0ff40ef42ad87fa0ab20ccc3fd03311b7e1fe8ad28dbb0ff45be46db87fa254a36bc3fd18711b561fe8af28da70ff45a346d187fa2c22367c3fd0fe11b361fe8b388d970ff45c046af87fa273a350c3fd0ffd1a761fe8af88d370ff456c469987fa2a5a339c3fd0ce5037e1fe80de8d2b0ff455b463b87fa18ea141c3fd05051a4e1fe89cc8d230ff4540468f87fa2782345c3fd14cd1a261fe868a8d0b0ff4503467587fa208a1e0c3fd0781183e1fe860e8c370ff430d467187fa1a62331c3fd0d1d18861fe86208c6f0ff431b463387fa18ca02ec3fd00b918c61fe86308c3b0ff44cd460b87fa1a22304c3fd0c39181e1fe89be8c070ff447f460187fa205208dc3fd023517fe05c82e68bf715a4578400787fa001a2fcc6ed012e1d0a2fac4f507fa1aac3548681173e1a622f8c30915cd17660de8b1e87fb0ff418e45c9854a27022d2c8e11aed168e13a8d388a4f067c4e941e98a9207a201dc30b0075069e0d385268b43133449f40c38bfa030a283c5070c05159e28386068917141c245448d8a0e12320d6c5070359138628384e089bf141c26f44dd8a0e1372247c507091d158e28386088a3f141c30544038a0e100a213c507084d140e28385028203147c08044f989f2040228dc51b0201130e2618100835306a4080447788ee040228ec51d020111fe23f810088fb11f4080448989120402210c421020113ee27d81008a2f145c08044cb899604022afc5f50201133e26781008343068408041a383460402269c4d30201153630081008a3314640804485890a0402266c4cd0201152e2fd81008a8f17c408045458bf204020d2c1a5020114ce2ff81008907120c08040c38bde17ec0614401864617820f4c2c703d10ff61fe84010a7111b601c8b1286ab278c6028746839b149400440c381860734379879316621c3c1aa82e316fe030c0e686f306aa0b8c3c98d4316621c3c26c81e1184e1d0a1aac355014207343c98d4301861bcc598870f05c2355430488170b5615a4614897c86ab07343c98d4301861bcc598870f09b20b9417582cf0eda30f40f08742839b04042368191146207341a8872301621ee20e6c10108da064451881cd0fc215141aa836b04ea14cc6984545839a1f841a585438eba1dfa0e6c46d012e0d443e184d9039a31243aa41cd88da025c1a887c309b204040c88a31079207343ef8781065e1784591857b1a7d14ce0c8836b053a28c43dc80b519322be2236c0c306a21c12212c07f0cd213f415740d1825e0342003c0e1000d0af615e82b100dd0fe619b83f887d715245ac43a58d26087c016861c872f0c1419988e486930f4c1be869508310d1e14d8b2c8077069c01d42c5890e1fba15ac3eb07ce0ee20f4c30b1245074e0eb89b28203074c39a81010f1a1f4c51788310db6223c0bd410183d21d343e981010ec60cfc36d834511061de20f4c1e906a21f520f4c1e90e361f4c0e9873503ae0a5c12985e3056a228c5248567058907a60e9873503ae0a5c45187d302021d8c1a2877906520d9c0e981e901860ad42f180ef0e6a0b160eb8297149216ec66f822104362a64297807d074209fc27b801117e50ad62b98a4683d30d9c37e8311012e23943dd41d383d204043b187d303a61e3415a832908490ad608085330ec507a60e9878d084a04043b187d303d21d3419f8d3a83d307a40e9878d0dfa0ad40e9878d0dfa025c3dd87d302021d8c1a081eb0db50ad64ed88ee854711e410641e98db61f4c080876303d21de41948bd284830e5c18b41e983a61e341a587d5148e1f4a0e9c1010ec61f4c5ea86da825b11e42254107837a2b72080c10112621d32080c1010fa6041c0f4878d0bfa074c418878d0bfa1f445ef82530f4e19d42c9835b0ef20f2c2b483610b6e16d4041812c830303fc07d818111fd07a63c685fd03a61cd415d81e90afa278c38d85fd03a61cd43bc857d06720aec16d87fb0dfa0714135824107e226020e9c7d113ce17cc3ea81d3111e017a0e9c33917be1782083c1010fa6041c39a82a30fa2)) (q (ReplayFast.packedGroup 6 0x1162c78aa113520f5428784b90db5005627587650db62b8a005c4eb0f1e0d841b180150a0a002c02e86bb008a2a2c2e386df19a60f7c62c40458aa6167200ac4eb00261e3c1b0836306b601143f88b1b060207dc444846108ca171c218842f1516005433f86b5071a16745c28d5f17060ef461f801b0c3d005658d86490d1a1844092801b002e00545c1838d0d021adc2ce83bd02820204288813909810506287851303121302022c4eb05fe0d841b1835b06a21a2c3188665008a0504230845f01c60c04015839f043d050602e86bb0c62199434686490c1213ac2e38429086210bc545802b024a16741de855b0d2606e410f86a10036005c00a8141075106e6218800f0fa905060a0850d027101161b183610c621994311868b06a213ac4e58cd31a5a10c41808bf90057085c15781d5132a1842005c4eb05fe004c3c7836106c60d44282868b0c62017431186650d760114181821d0436038c157802b19a600dc2e3800b151616742ad8260805713ac02e86bb00561844428845f0b8e2a2c0dc855b0b392146275845b073f0e7c28785130db612e43ffc6df0b9901161b0836309d6141402e86bb00261e3c180888908c211942e38431085e2a2c4e5859d077a156c022450589d61fbc62a404586c20d8c1a884eb0a0a08843f7868b0c621a843468665055e1a4c02282608d271b6c1f0c4c10a21004e3c7836106c60d4427580e105fe118423285010606171c218842f139618c402e8a8b0cca1aec1f080330d4222ac3ff801700261674110855b0aa6098415743e189d6038423282ff06061e3c23085c715160d841b1850100ba1aec32d89cb085e0d441028ce30362214431f8aa107be0f8434982610d9d2146660859c8f1f13ac3c780e105fe118423283030b8e14dc545478f89d61e3c41bc1ff10360bfe2e582ff08c1206e1818be70bc91e3e3c7842909d6222417f83010bc91e3e1ad835109d61e3c41b881b107f1db42fe877c9037178c40d82249047202c3a1481b864609023c7c35106b613ac3c788371046206c3ac4837929e0c044fd4823903e09023c7c7570e521dd43788309019a1e3a40fc329066a1db240dc5fd0ecd206643686e914c21bc240ac03f090e0452408cbd500111ee63dc86f88f1f2fdc394876d15661e3a406c79316c2202644c877e900b07ac00440778fba0d043b3407580ea01dc28947f38102143a131cbc309d60d441b183610fe6118444485cb0b8e10c42178303151607dc2828263082a1fbc6af83a904420f6c00d86e50c3e163c61f42638a0a18c402e86a10cca1aec3ff859d1532098a3ffc413166e33145504263855e098a3f9c35106c20d8c5e184eb01c20c043f886db0c422b8c28883d50dbe2a2c3f98429187d1fce275846105fe17323f8c4eb18da1fbe2758c5e8fd712b45c384cc8fb7186c35647d7863a1e8401981ff094a33841098293054a1f6c3eb801b16be0ea23edc0fb01fa005c0ff8bd70e36057433947d78526180c0d786c0897f038406e84bf0c111f5630b81cb0fa70b5c0fb81b88f570de437247358d42087234fca110d41170e0ee89bc8b7f2d2c00445bd95fa1d52234ca4d08d2086c0e58bd70c2e084c30485bd085612bc519843e8b7b0a0c2dd8cb90b6d11a62348293042e27e42bd89f7195628ec39a457b81e603dc5f583030a22059c36844698426293450882ed043e072c14983938c062c1c3194213805a353a108c1f7149a18741c983bf077a27e42b58211042616dc50880fb014e099a1c9c1fb03ee0e4c350861f02fa1abc2888ca909d21b921c9c42d014e21444fb8a3b0ce90bb65088221043a0a4c15381f70c062c0c35042858b56030c3b5813d0e7a0d0414287c309b20bb43d085a70e0a30543e6839317861784061876b027a1cf42d58a250b0216fc2de875500ce0a5c0eb8bdc85db030c3b580cf027a1cf41a085ab0b4e1c146ad8487102e2b34557428581861dac2d58a250682025c38280c914aa263c2d58a2501861dac1a085e1050a025c3b5813d0e7a0bb4672805e85db1dac38280c90eaa217c360428589923132112c0c30ac5088e3f081850162030c3ef856301f20b6c3f387810646088c2f084ad1576233c2a887a108f21f343f180db0c1621541754223816206143f080c30fbe03e43f380ff0ad22c7429681e503a207843aa857d0b062e4c2498d4b02ea03643e6826708f214ac2da83a10f41082610485c4827b1f842348795190a1f843ea87c30fa61c142348795027a060c39187db121504f63f087d50f86088c26687d30e0a11a43ca813d0f9a29241a287811a4215a407080f9014203f467f82f9163a00343aa81c5053e264429783a10d3d04f63ea87c30fc204f411184cd08ee113c22582ed15c1088e3e987050fc21f543e184690f2a04f40c88563190a1fac3c0834d062e0a1469084ad0fae2aec28a82f90aca102c11282230b890a1618b87d30e0a1f543e185690b7e170c2c0857b0eaa1eac1428ba916ce1c8c17c822b0a5a11240508025039e06023f5c469068a1e5209ec4690f2a04f44854469860a0cd423447db96ce20423ebc7d50f860bb400483450f021f846898aba8fab1f5c1ba87a106f20dc43e98705012e1e543f08533144a1f5439180b3173212dc0c288f102ea27dc3e680ff0a22102c2fa81bd004a052c1d947d78fa61c1404b87d70e46) (ReplayFast.packedGroup 6 0x187c37286af14250d4e1a984558ea217bc1a8875486a716ac3a485650ad2176c44a858709f20fb43a284550e7e22343848b550dda17fc1a9846c88ab1d242b285db112a16ac2c383ed10b20d143a087490aca176c44a84f90e8a16ac2c383ed0bba115444b87251546227437648a1835e180a44ec34d0b561d242b288950b0e0f442ed84f90ad20d441a787550a8e224433cc6330cf214ac44dc37d0032004407f4897869a16ac3a48565112a161c1e885db09f215a41528351069e1d542a388910c6619e4295837d03ba004411044558316060c24184550dd922562b08565868a1d045c58709111a1cfc69084c509aa2e94266818b0b560d9c2b184ad18e20c5c2b289710a212236675834d11170d3c3704815819a0c2440a4887895a257243ec7490e7e033c0e288208bff1d1410787ad05d2028416685ff0e922cfc3a5847918c912a65e1805e82df05bc25448798e4a0c145b6487189f21d4a014c029005e180a41fcca70cb2182227cc83f0dda21ac3a088510bc213e439f80c30ea2161c1f688790a8e11cc3aa88710e9521e641f86ed059a129c2b484130b6a16ec13b8877014223f41748a3b03a2215c45786ce90af0644448860301f113e6435883f0dda1d0442885e1073213e43a580e110e21d542f985ef0a8e1d0c2c3848f03220fb442b844c90e308642998c9a89f321ac3a0883f0dda21442f083991a2e21c427c847307da2e92438c2df107e1bb442885e10ad2028406787091086061445c81af0a5a03e422480d90ca921ae1a287430be60d6c3aa485996d21c2227cc47709f23444237485198e22cc45d0483f8e9a1d4a072c4130b6a09dc1d38b1d042e00d4311863101ca31423a6c83f0eaa1d34406c5f30e851d3642c886b107e1d54077874d06e21d441a685470c7e104c1a780eb0e7e0ea430489470ff20794612474d90b21d44406886b10a21d2c22684850c7e1cfc1a2874d17421d02435c5e10ad2203456a483f90a21d2c0098485107d21663a988510e96152c00a85ef0ea92146406880e907f113c406c0a1019a203241bc27d0409208e00680170439024616c80908fe316dc3f885b490370a2410f480d8fee1cfa3ffc2d914151fce2fb87508cef18c433b43d787ba0f5c1d447f181061b3a3f7c59315b614ac1cd85b488e711dc225446d99da14b423984fd03ca0744308862508d90d4e1a9829501861d421a9c36b06a606443d8c5470ea91e3e2668764837f06fc42147658906113a35dcbd510851a4e2098ac912b2143a21ac4c50895026e04d80e10869199662f86ce8c7f0ca41a0859d0ace0cfc194829f131916761a2877c8acf0d1446d870c8a43290439042cb806e189431186710c62154c165450d895e2942116c021045914060d484850229044e01f84890225122e26685e0882324c42084465853a0a3430444118fba0d143be8751065a1482200c1f307ab035448b42ff860a2dba105c20b0e42005429942b9891225aa131c0c30e3d082e1a8870e802b043c166801306b60d443c9877f002a098c190880b0ea5005600983510f260864077810f059a0d841b184eb02e6067c1f8851107aa144c39084b105c6071417f87dd0572082c00a873b06160fac3cf838905820c04696420b8fba07143d882b906160534105822885ff13ac20b80450dbe2a2a131c01306a21e4c10c810f059a178c17182ff0fba098c3d8436d824a1b6c28842ff8b56141a131c30b08210866087801306c20d8c27584570e0603844bc8d4b0a02245c23084650f8201742e3865b0d762a2c1b685370732123c10c844f01420ba465380fa843312b4204863f0aa21672087c4eb021e25e41ad839f06a2098c20080131112035418087930e421c0c484819f08be03241838b61038a042c14482190e75043e131839f021e004c1b1835b06a213ac17f43978d02182a1b6c4eb01c21404245846485ff1e4c3bf87210f8234241cb83070e761c0c070850108ca0bfc1b64263873e043c009836106c60d6c1a884eb04c61e4c3bf87c1063e143417a8307060a1c0c39d80e1002a14046b0450d814203345cc8702891713ac17f836106c6272c29b881a84c713ac17f836106c610a425b843f024a143c1e987fe821f122c087801306b60d4427587930efe0c7c13184b715ae2334282c39b0a1d122e087801306a21e4c18383050e061cec070818516ad098e00987c1021e004c1ad8351101a1cec17a80a1019a22e4381410f86b60d44200850d021e2dbc131410f8a1a0d6c1a8840111ca0e6422b848b0a1a141400984eb0f8225e4444870301aa067c087450d8a0a004c2758307060a098c286856712f21c0a131c2630e0d159e00987c08a1b0e6422b8505060e123c68345058026178c2b3445f860e2f02200c401063e3502200ca8d0ed90e7e0098768802b13ac41b401386a2002c00a8013071b1ce4157c5fd0e55004e275835106b6004c17f8015055e0e341cf8c3b01861e421cfc76d103e0cb44118758871b0d441ad8015107e17f41918522855f1bcc2fe8700802b004c3c7836106c60d6c1a884eb0bc616ac00a87ef024a105c25685130b7606242b18569080215a450b870c83732f5441941258fe61442005c0130f1e0d841b1835109d6002c00a87f1054e105c18085b90a1e16ec44484610aa60f7c217861b0d4a050200ac4eb002a272c6698927158a))))) (q (q (q (ReplayFast.packedGroup 6 0x310a005c5fd144a1d9c40284d90ece1c0439c80cf0066075c00583631382129452982730532264c4714137826e205c43b84d91ac504de09b80168497005c125875903c22eac3b6898f1715092e26c80cf08a60e6455e8816845b13641cc80170a66205c11683c713de1c743ac422d902e15a400b822d0ffa1d62116c54b102e1364067822d0b0d07ae0f58834845b0fb41fa844d0a3a05620dfc6d311f5058e29f86ce82871aac0c282cd0fce158457184b10d9a13d208bc6a1060502de3328824802f1d4c0b1874307a202dc39f89470e4a050c16680170e92058c3a185ab05c60b940e281e503a202b405c861f0c221bb434186250c820c2c29980150e96039c08b81f30e8a31fc20983a918460094116838e82870f343aa4117816e1cfc00b874902c61d0c05080bf01721c245da86ec816f1d4c00b874902c61d0c0df824b0be617f43aa8751016e12d42578143022e0d8c55085a50a1216d20a1c14302c6296c3a14117831e2c7446c80fe816f050c00b8749037e092c0b187430bfa1d442f9875501de0cd41ad87411a421e642b4811702da05bc50c80b7031e0ffa05bc455014202dc27c4455802a1d2c47d8cab088a110451d874506f62a84132853b04021b520a1c0170e9206fc12581630e8617f43a885f30eaa12b40a18709099211520a1c0b3030a158447887e7168a24040a184170ad6285222ac1630e860cd426d8ba508aa017c3f6887889f30be40e28cc905da0d84108857a88ab058c3a185fd0ea217cc3aa859300bd050e25b8185016621041bc837b01fe050c5dc8073009618bc29686270c2e072c01c424b82c614cc3a141bf8dda06fc1254115891206a408a424b82c61d0c1838852802f058c3a180170e7e092c3a284550ea60cd427c8503095a1364384850d0ac306144674503802e1cfc12587450ea6058c3a1833510e215842f044f982c61d0c1e8c5fd0ea1092e0b1874307a21d442a680170e7e13e41cc81630e86092c3a5856517fa1bb428187090b220c1439281070bf3061454d85dd83fe1fb44568bd7071619fc3088a930502072c1818153097d16460b1874317fa1bb40c282f505e6210c66480a1020e07140d781ff04361fb413b8a9b0c0d159639f81630e860cd43a9450d97fa1bb2281c73f086e21f440944f9890611e43a5824b802a1d5412583d1879a1d541e8848308f200543a543d187a20f3400b873f08aa1d4c3aa80150e96041c27c888f0e4913e60b186bb0e8511560b187430a661d4a1e8c0170e7e058c3a184f30ea50f360b187430be61d4a00bc0170ea5092e0b187f30e85005e00b875502c6203200bc753059a058c3a18017079a131426684d909aa2e9400a87090e961fdc058847901421bb417187ad06b60c2c01d803f0e8205ac037832304950f3600b87530fee028448a874b002a1e3a00bc753059a1d1417187f7002e0f343a6886b0dda1d0442885e0879b1eb4050875302c61d0c25684cd09b20054384874b01621bb423d8bff0bfa0c2c3a88c1b0229005e166874505c6076c3a981630ad2005c25684c5099a13643d784130e120d8446785bb06a706240bc86ce802f15a4166874505c607440ed87f7002e1d4c0b187430e9a13e437683cd014a140c60087af0cd21a0c1b08533002a104c57885bb071e14fc15542fd8c221a2a0b1c75306a60bf42b488fb0f620f442b282fd0ad2115444883450e820d4c2ee83670bf2058c1df852b06f614342db834f0ab216442ad86090ffe1f543a7872515461cfa286c35308aa0bf42b481630a560dec4fc83450e8217741b385f9054a1c94551873f03a2143467786108a1b115414a82fd0aca15a444885fe82c70bf43d883d10aca15a422a889106a60d143a085dd06ce17e40b182a5052a1c94551873f06d214342ffc34f0c6514361668671186610ac60b41638f620f442b282fd0ad21154448835306a20d142db850d0e7e0b34652834f069a18cc31085ff0d061af40b184f68bff09fc33889f7069e237c31085fe8a1b115417e85690b6e1ec41e8856511220d4c1a287410bba0d441b385f9012e2a8c392889703fe09fc27b86b50d7a19c431086dd0a19225e10d8bf9038a189417c8671014227da3d8c4550b560bf466b87b0912b2a2466947b18ac22e922b2c3510f610bf61a887550a8e0bf41a983450e822cd45d085650bc121663d986e482c7245c29e853b071616340718162850f0aa40c98417050d15961a982fd166a1c2426484db174a017c17e8353095a0d3c22a87730fd218cc699823b985a184446f8ccd05d1058e166891702c618cc304865f0c22215411d42fd8aca0e641a9845506a21d541b385f9068a1d0439f8c711546348439284ad0a8e1dcc17e8b9d03fe29340e281cb05f22aac46a477383260ffa17ec35308aa0d9c2fc83450e822a8c39282a5095a0e6404b82fd043627cc5fc81c50396189417c8611014226e217ec36706a617e41a2874115461c9417e870909b61dca17eca4d069e0c6417e83010d42045c21680ab013d15962b287448bff1af410084f68acb0d4c47d835306ea0d143a085dd08aa0d443aa85710aca1c942ff873f1a4212b42a3843f12be2e1c4678c0b085a10ac0ee81cb02fe099a2ffc9c906a5177663889491741159622a85710ad60d4c1ba83510eaa0d9c2fc83450e822a8c39f82cd194a29f42a389c703a2) (q (ReplayFast.packedGroup 6 0x15cc2b880170ce2199c155807f0aaa1452022c5030dea104c2d5801306ce011410783610a9e019c277815c80cf104c0338031077a15ac4ba40318826142c2098bc5054e00c42dd406787760efc0da81950b162f146a8838703e6019a022c5030826004c1b3836306c201141dd83bf09ce2d040ca850f0dd2317c25684af0016340c2dd4045882601ec2c785e902822b04022427f84fe0e3a0a0c37306ea0ddc338861b0cfe1894352838f028200d41d3407b8b6a16e439b86810c4e0e3c1d183a706ee01ec01a45658dd62f54363455786ea092c2954527867e005a28ec29b158d14362b98996832b104c31b89c50cea19445718b410329142e4c9862115a2198a282c50b002d140e2a385330e0a13e61a886f289d701240f08c76849f093c00b449d9076005a24dc4cd09162b7c2b4857d079e10ce29583710869088e24184870e0a088c391442f8c960bca13bc5bb04ee16d2164c5930826105c20781b50866253c2f581fd0b8e173c36f85390ce210bc16444338b26104c20b84eb09de18ea018c38f132619fc01883d70ce1041e23c81068377291434f410583760412192c3250a1505760ae8512885f13b463744258ae215ac2098033075214a44e085af176e0a9c571815d0df90fb65d881250c650f860fc894e873b0d8c1b4c6a106d20c0a101c3890a7e2c340708201040610921cdc1cb04390c86190801686d32a4c34543398672005a1a5c37506f21b521a3c72106b617cc391427f8d021cda12fc2db0c29096e2b4889284b30c8419c877e810300bc1d3808101f9095621785cd093a2e8a04ec56f0aee19c2024c25b051a01240c5825912de09541a7809c84ab06dc1f08254813b09641bb825b051a0a7430486330092062c12f8a930c421ac41b986750ade14b40e782570c2e10cc1a884f50a260e6c29c8ae9012a027409c425f84b60a7414686210d6201240c582590a7a0b0429d839b07da144c2f484f484b7236c0244255873614e2024c3f5009202141b5834f053a18ca0dbc27f0a29012612c837506e6097c0248539073606dc1ce8c6106ee25bc54985cd04b619c42b7855d0ffa14b412a81c514be140a0dbc68d036e19c42e784c10a2a143c0bf86dd0f51096e24d84970a1d06de24e84990a1d06d62738aca809309641bb837312de01240eb8a99052e086c4c3853703f200c41d083470a2605fc0428a3d0d36197c1a58556809325bc12c837304be0ddc1ba8049077e0fb40bf81930322021451e869b0cbe139c2e88369069606d40e281e10a0506d62ab825b036e06d42e6853d092e14121f6c96f07c30f841df834f06a228f21f0cb87082a09fe24a8512810b05fc0c9863280eb18843d4404992de09641b9837507da15bc4b7825906ea0dcc1f6855b0b32097c03a862d0d1a13045c38049010a05fc0b38510810b2e1c2cc86210d6213d41b4851080eb1aa41a784f50c6601d414e8193082a2c6c042425f85820e2429c827f124e09641bb837306ea097c14e8433036214b42b7861b0cc62a2435286dd07c110ce1c4853904fe249c1a781990c661844549843115d1097e16083890a7209fc493825906ee0dcc1ba896f07da15bc2ad825f069e0dac0c9869a87db19c430d86b50d4a167c2608b870dc509664b785310a5607140eb81e103c6073c12c856f0aee0fb40c5819109f219c43088433087e140c1c48926887f12bc21f45038a0614341a884548a1b1434390870b0e2e03341848bf70acd143628687c11a521d7a286c50d15ca1da2286cc150ec20d141a0886c8a071cec39986eb0e0e305439844f9832605fc1fa863288ab1c0438185ef0e090ffe21f842d08561b921fac281197d0fb6295853104b20daa1a3c53d0a7209fc4e2859f147a1ad42748670849715dc2b783750fa107ae58e8034823f177c00b811f0eb2207c0f5824b0ae62b520f5c11f0eb2207c05080cd106a07ac125c35b144907ae379800b0e1e005c2b9824b02f611240f5852a849715cc0d78831030a03fc07c8b1d02f6112434a41eb8ae616ac2f1859315b6158c2db85b505420e6c1a4411f802e030c087cb3d0f21002e00b810f023e002c00b81eb0f0617f43ce824b0eb620144cc872c849717f459e879c83d7047c00b81eb0a66120c40b886313de1d620f5c1eb07da1d64061811f04960d1a1f6c24b023e17f41a343cd854216a21a3cab9102d07ae08f84d9002e033c48a81eb0be617f44028347144a00543e44347868e00544cc873284331c1410c86fa83d7047c00b84d9019e24543c58015144a19f40f5872a8497047c00b837f04960f441e6875887a313645b443cd93de205a125c0170a660dfc5ae84d908a617f405080cf04960e7e3b0839f143d092e401824b13de2e2a125cb3d0ef9047e3c4811f0bfa1efa08fc0170f12047c4cc8730823f0cec59e811e845b164c1c586830d0208b443f85b701060d8c310422d8ada15d44da8acb0c15002e0058017045a1e2439885fd0a661efc14d8413131108b63c4833b045a047e08f875e845b17f459e87be826f15cc2da400b802e002c087c33b06821d641978bab0ed9002e125800b0732032c26c8d0d0a4d002e1258137045a005c2f9800b079a043c1a3c67d0e79043e26c8347019e043c1b1857308262bc42da85bb0b2e0a844c98af507450d1e37783470e4d0f3600585f3100a1dac2b983c795e2) (ReplayFast.packedGroup 6 0x2f5c3f681c3038e08740a98a77004e12fc1818a930431071e0e381ff17ae0754308828104320c0c06e860305320e9210cc2810cde19fc04b82d50a7a0e2c4bc85e902ce0d920e1c1ff00661294670899503aa0a641458617162618220afc47d15b904c652283688243029c49040778e2a01dc38081310fba04843b3832902bd04863ee84110f2204c419181c280ef1f7403b8131024210443b38329048104863ef85f30f2101de1a8879100ee1c7c0908b310ecd04c63ee877d12a217cc09841d98a661f720e4c37b0dc9057e184815e826316743c8407782621f7419d852312a21f7403b85e3144904c63c8807788221d9c0988701012e1efc402841100ed04c60988309061606563b384110f2104c609880c919261d9a098c1310f2206540cdc3f9002d06560ca89310ecd0656098879116c62422098c4110ece0d143be8327026104d6208876682632d8c178412197aa2132034c30b00d2066c1f7411b847e005a085c3f100120c8c1248316818f089c114803f0041024e0ff853511f901fe21584e70ba217ac2cb8a19078a0fb44fb843f024a14443048649003204c40498617146a048203dc0cd10c2002202ec0450e0500ae3f681ff068a0d5c1ac81c9005603bc03f807900ba01ec2f9810b0e420efc3b4811b095e12d42ff81ff05aa0d64181835b06ae163406385870cea144c1878d510be9046e1ac805d185a14542fb87dd0b62105c10d8afb0d21042e015807900f6042c0ff83bf0ed203bc0ca410b81de07fc16a830301aa1c5c0ca870b060e0334085871917861c44416802516ee0872085c47b08e2044422883ab003d01ee03f87ed0b1625c403c81c9068a1e4c0ff835706b200ac077805d06b61fb41b6851300f612bc51280c78b1a26a203dc2d5068a0d5c0ff835b06b2072401580ef00f201743c9870f06da01ec00588fd026901ee0ff830301aa1fb4050807b00161e2408d825313c6121c5668a4280f7144c257843915d230cc4d48c5c80f301fc01580ef03fe072416a835906060d6c1ab83450fda01ec25b831300f21e4c2c585ef0f2216344b884b70a22143c50e81311352161c2eb84a280f30d6c03d8d23068a01e450f876880f307fc1ab835b05aa0c0c1ac81c9005603bc03d84b70626028403f85f3060e01e419880170bfe07fc14d8b77043501e6015830706ae07fc1ad82d506060d640e480ef00f612dc18980a101aa0d143f680c705e2153c0e28173043601e4285407b80fe00ac403807b021617cc09ac25300fe00ac0ff81c905aa0c0c06a835906ae0d143f687590f12033419f85ef0f22163408d8487159a290c45685e1070e12b4238878b08b611742e682190a1d046e3c4801f0f062f0c5a1878a821700ac403807b06b20d6c1ab83450216005c0ff820f0236307c10d411b8fda2a640ec410b8be601fa03dc3450fda1da43c987c1060e03342b3801716ee03bc0ff82d5060603541ac835b06ae086c10e823503b20a64012807b0baa156c2a9810b062a09840b981350235159e19887850db101fe015835b0fc201fc403835b0f86159c2bd407f83fe0d6c03f87230fc20b542bd802b01de07241ac830306ae12dc691876b060e0cd457e8017018e0c4e46b89f7088230c432286430c6e1aac27a8124818f00ac18381ff03920b5418180d50142208c048854f05e205cc0e2821b046a31ea03fc1ff06b61f8416a857b005603bc0e4835906060d5c1a287ed025e0efc142805d0ed61f7c2c6807f1952161c063830f83fe0b541ac830306ae14f42c6845d0b9a144c10cc5d7135101fe09780ef0d8206bc10c88fc80570d6c01587e103fe0d6c015870505aa0c0c2d2872306ae169c10987d7073212fa015c34500561bcc2f9870280f316c428a405d8db601e403f821e80571fb42c58971039207fc5eb85a505aa0d64181835b06ae0d1418985c70f2617dc01582d5039207fc18183570b521f72015c7930fda07fc0b9818f01ea0174319821f043a19ac0158289041e0a6c2d880170a1e12b40218721066e16fc18745c783fe083c2f98a2506221c3c10986910b5203d410f821d144e071457d834305e61d622d4c1ff04262b8c25f45a583920b541ac81ff06060d6c1ab83450fda169437985a90f2516960e482d506b207fc18183570fda171c2ef87030b4a17fe2fb87dc8bbf17cc2e3c1c905aa0d640ff830306b60d5c1a287ed0e0a1f842d4ca250b4b06140ff858d04261f9c25f8675082606da0e4c35b039215ec29987e083b30a6c2d241c9868a0d6c41885450f25065640187fb03b207240ca45a5853228f22c8c6e901c21c622c3c42b1862191c331457b868a21ca063c2cd018e072417140c7859a0b8c3fb81d9018d15d667285310adb2fa400b456789e61daa29ac1db104614d22aac7a50a25153e085836f004a206a285c21b02a609d41de445f98961c621dfc3331212117c0e28a2a877b017451f422d99c227cc55442199046065604880c482bb10640a0c6210d2d031e0488aac80f7208c048863d018d01160a085fd0be61c04382807b0089050637885f306b61c1203dc39906a21bcc03d83510de6178c281821906b61bc4191831902da05bc132407b911e140c009836700cf164c56d87e9036a0e2c11686830d0219b439b85b50b6e105c15540458a060d9c37a8413008a223c2c98af1036a16e43f485690ad6))) (q (q (ReplayFast.packedGroup 6 0x14ac400809900261c5c12984870dd216440c880fd0a2a0f4c03e878684a71c3c02982630ffa1c2c29583710a5a073c0f1872100261c5c22680a1019a17bc12986e884c7151c39040998132093c14384ad00a60c7400987170a5a14ac22481cf06e20f6c13184730d1212f438c86a311d6185c2ac843114f50a1e029831d0e1e004c024852d0a56078c131c3db06fa19ec35184c0849f014c2b9824f0e3d026639080130e2e1c3c18e8053092612b404c854700921c4423c87b6849f17bc3904099892e126418e85cd092a0eec02980130e322e8c3908461013205a42b985ef0e3d05a6296852b03c6073c59d40538e42014c3878869049e08b40b48cc2849f014c00988690b421c3c19b8cc280a7014c00987170e4214840048525080e178402980130e2e093c06686e90e1e00240d780a10e4215a4116844904a7153c38f424f84a6014c290824e84a7014c290870f00261c5c18e8cfb0e0e0d1438682bb0aea0714538837115621c420b4c2290a8e094a029c70b0e42098c3908c930e1e16ac1a2870d0452094c2a380530dd21c841438399063a1c3c3f483c30b22117c0c6891701f2105c44881b7040230042b8856b0cc5014e64980130e2e0c7438783450e1a16ac11482530a8e0a1c1cc80ef1562121c049837106fe2b34383853102d20714029445f8e1e0b3438c834f00261ba42c88b3f0322129c30080fc87871c8414380130e2e24545f285250d850a1e2f1831d0e1e1fa416680130e2e1c4400f841307861c64143845f0dd2203c443846a88bf104c0c88ae3036e01d61a7807487871c4418e870f0fd2004c38b834f189609541e187b306e20dcc22987eb0e25094e38f80130e2e0c74391856304a62b6c23b848308bd154e19b896508a5153e1a688568027004c18e450b89ca293a009c0130e1e1c841a887230bde004c387871f0a161c1c1a2854e8a17004c387850b069e0d3407586090c4e18841a88723012e1fb40ff82a50b1a2fe435786928a9f1c34009870f0a160d3c1a680eb0c121c8404b86e90a9e1c2c67788550ff1153e18483291031142e39080130e1e0d44433401380261c821f8c3f10237046c18b4013802617f438f4249923e09221e0c57907821aca009c5f30e46164c3f685f30e4614cc4a781f30b560d9c383801300ce0e641ba89c711f6104c01081c50ae60ea41358cb285930c1463142158fda33a429641fd8b26253c16481b503fa16e443f82a7042a15ac2b88b130ce9139e1a887228997215430444bf95122b5c230815b13950bbe17784508897127441a40d78fc2035c1428723030a060c41840d78b56132c22584bf01ae0eec3f082850e4612e428a8a3919f912fe25f876b0896139c3e187e10aa2149c1168b4e89cf16ac3d387e0862b0c5436040d78b5612fc3b584cb0896139c1e086b30c361ab409e873d0fc215e414287231536298c37280a301b6270c45b80f90dce035c2aa44e78fc2112c26584bf0ed604f439e85ab050a1e9c39187c309621f8c3e684e701421172273c8b7125211e43d04471862211c20b0c5dd03fe170a09fc161027d112e3f082850e4612fc3b5813d0e7a2a6c27384bf0ed604f439e850b0fc20a143918a9b0b561e9c3e1857703ae1e8436081af0a9e1f3423c853106e2112c2928aba8a9f036c29acb3b0a61036e06d80a301f1143e23c88208a1712fc3b5813d10021cf2273c13d0e7a075c0e1803314a6187407e44cb8a961f8225fc0c30fc1128e4648702820b04141174095812a18d224dc0770e7102ae21680ab08810cf619e8bb31069124663582f288fb0dec1a54471874a002222ec2b1001110e613783ce87fb132c1e743f9848600220f6c033121901ee0f68008802f01ec00b43ef8ace005a1f6c5bf002d0c96192801684a7126c00b411f84a6047a005c2530015096612c8016879733fc00b43bf907a005a1decadf002d0eae5a6801686ab0d5400b42bd857a005a1d2c9af002d0e461c8801686d3237400b43658922005a1a1c2530b110cfe45a8016867b217c00b426984d2005a19dc85d002d0cde1e580168663301400b405380a6005a196c9e3002d0cae5e4801686472fb400b43159696005a189c883002d0c3e54780168597260400b42b38566005a161c96d002d0afe4a180168577246400b42b190c2005a145c849002d0136026801684eb0b0c00b42718562005a02bc25300ad091e1238016848b091400b426f8afa005a121c243002d09b61a1801684d70aec00b426184de005a124c26d002d014602880168483160c00b423f84d6005a11ac271002d08b62c0801684530cb400b41ed83da005a10cc2bf002d075619b8016838f0cac00b4153867a005a098c331002d001e3ee871500ee1ce400387010f7e04c452681c70f222894183833503fe00ac3be889905ea26ac0e280a11002321c57f821d02a627dc65583630595071e09880770e7200ac31f82410ef904c62998a4906a21e42003c7bf0fba1c5403b8739012e29340138131038a072c51280770e7207fc5eb8617002e22b43f6835b0b361df448c80a1000e181c1fe822c826301dc39c8a4d012e1e4419a85310a5a0dd41bc85690be6178409887df0a6612b421683631aba1de413a83bd153223d2098c0970f220cd403b87390be617843ef8533095a0d8c5dc84411aba1a844bb8130838700b4537402783fe) (ReplayFast.packedGroup 6 0x144c07e840b12890cae27d800a86530f54088407f895e01fa0acc15900250c560a0841a861b0c1c09883a485ff132400942ef800e0652176c4c700250a6e26183fc8523128c3c9428797a214b2142c4d3002612b458c850284e314c4295825b83c61f3a125c9310eb1090e2b7852c844b1cac04b8730844730cc31940cf819e004a108c1d5062e090c35f41df8a8e002a0eac1d503be0d44105c00b0a8e1cea0efc72b066a1cea0eac73b066a149c1a0872b00260d4400585ef175a236a0dfc0a10192230c00941a18abe002a0a1c3910db1042e0b38d6e81af068400940cb8196004a045c1d5002501e60ba85a303022c74300400b82161c1403c87e1012e002c418407980f21dac16682e505c601e43b581db0e7a1f0c3f080d70016042c38280a10162004c0458483159a0d5206bc10b0e0a035c3ef857300f21ff43b5400b80f21dac166800b05c9003e16682e7030a03fc00783ad01b2352c51d81d10336215430886190d56050c3128555082e00e20cdca3b059a0b9c25381bf0da607442d1819b0c06074e30080fa8337063c58e890682df063c58e80fe80171f8403c876b02161c1405880130172035c3ef816f0792002a0b7c0790ed6042c38280b90f8602c400980a104da205c12d8354821701e43b5810b128e1cf2085c7e10216292408586c102de14cc3ca416f80f21dac1a28781111a24c40abc32b002504f616682e3069e04ce1a681de82171f8403c876b02160892096c2cd194a29f429881d10c3e14ac2b585710d5e0ffa085c10b002601e43b5820f025a126c59e819a8217042c3e180790ed60b34107812d0936329405f84b7126a21045a982e908821f341b881d106960c32096c10b0f861f8403c876b050a2cd4009410b8fc201e43b582cd1016089418580790ed60b3413582e501420b8c0e2819b0216088c01f81110802089a085c0790ed60b343f0833914420b94171819b00261e842098b2910aa0b2c0b9810b119e06dc3f3878102661cdc30585b50baa156c309408b80f21dac0f0826d099a0714096805106d205640ab8271011504b65bd83548133133c0094079827a1cf403c87a10fc202643ca812d06ea074c0b787050f4e00cc47c853283a701e43d0812d06ea02643ca87e1027a1cf44e88a20825b1f8404c8795066a1f0c10880d70fbe04f439e80790f4200cc3f080990f2a14cc47c8371025a0f44009412d917206140508881119d02663f080790f4204f439e80990e0a035c04b87df0f8617240e281d70a4e0be405080cf116e060c0094099827a1cf43f080790f4202644858329025a1f7c0e98290825b1f8419480790f420a1400988fb0ad217842a584ad1186257c12580a10ad9026648587c3019a04f439e87e100f21e8419482f9038a04b42d58a49050a004c0c588e914e21f8419482f9038a02642a9412d8fc21f0c09e873d0fbe266400b40798fc204b403c8795027a1cf419a820b0e0a035c143420b84161f0c0968bfd0f29082e1058013027a1cf4096807903ae1e543f085fd0fbe15cc54a829b17c2181454c852f03f60dec17684b7136e02ac60742ed825a1f62143c9990fbd082e096820a84232ff4382420b80f20e643f0813d0e7a075c3ca800b050a1f7c2998573152a0a6c10d81fb0a1a14741108a990a5e105c27b801104222fca03cc7950fc205bc382807900261cbc3c0820b062a1f0a105c0d70fbe04f439e8533149a0d6423481f70422063c01682a7082e0bb42dd81b7050501e63ca820b0f0205bc38280d70fbe04f439e80790f8602cc526835706b229ac51687630c66072c34240798f2a082c3c087e102de1c1409e873d0a66061403c81070f9a2a6c07080db175e1c6a105c131052105be098816e834b0694009416f860e16f2096c12d068a0c943c0412d827a1cf414b81d702de1f0c1cc821b114608843f081fb041604b43ef420b9532075c04b857319be14bc58e84f706f62fca0b7c13d0e7a05bc38280d70fbe26640b7870501ae1f7c09e873d150e0fb4009416f890e05bc06683450f020c3c63582f5038a2754177416f827a1cf44cc87df052e1f84096c2850026236c2a5409980be2aea03ec8070c29014e1b3830b10561c9a009c72100261c8c2f980528027004c38b816f0e16026438f805300fa28345c8812d060e1c1c374888f04160d8438c8721050e0d8c0838711114a104c212835f132501f60b7870b00a601f419a872080fb026438f857302de1c2c096807c850f14cc029416f82de251c383416f80a60d1c386816f0dd224c4190826387e20b2a0b7c28702de098a143c099167a1c7a131c053068e1c34190831882df03bc0b6816f00261c5c131872304161c6423b882882df014c0b787230be61c820b7c0ef02da026438f8053068e1c34107836700261c5c2f1820b06c605bc38c847508de0e1c23c8adb0e22104c59e853f04a615a4390835d066d094e1b086cf0b75093e0e586e4825b0bfc029409980a617f4390407d90021c1a029c70f09ce093c00987170e1e014c04c8263063a012438887fd100214b4295870b0e0e078c1b8807d17ca154414382530e3211e4096428780261c5c0b98191102a1ba2129c5150a220f4c272878c825b004c38b8451014203343748191125101f618e870f04c614ac1b880130e2e014c0248711025a098c3878053063a0124388852d03c6)) (q (ReplayFast.packedGroup 6 0x1f9c0e888550dca1cdc1a041158ed22cf4088c3211549020618f8b7880d30ba4050830b007e045400a87cb0902044406a891703e607a413d403b86a200ec3fc82cd0f26078413581c50f3e0b9405080690f82020438180b106b604920d2c08b154902063cf820f0f2608c4185803f07d6052c28087dd002a019a034c0a104d625a405f8703033e0c2c1f5827b057100ee1a88793007609441ba88850e0614c405f830b03c2067c045826b06dd00ee16682e30076020422b81e507321f04034870319da074430f8683071e18440f083510f260b9405080b10116069429f868a81030e643e0803b00d21c0c10787cb19da0b343fc80e1094e07441b08917000a354a034c3510f260c2c16687f710160284135835b04b232743e5801503520dba01dc7c107320d443c982cd0fee202c17180a1038a0d6c3bf808104b21c0c1e187cb08f600ec034806f04d233d422843c395d600542a687dc81030b3417181d110161fdc50087c106a21e4c67680b110aa1864308808b07861f2c1c480e101021a2a1e1c0b101420b341cc84570d1600bc0d2818f082a2e0c0db83c2834b026423b81a51a1605621e1c3730d990d561e18354803b11dc00e43f78b560a521f8c22906250f6e1ed833687db0ccc067891487cb033c17a43e1819e343c17c43db845a0a521ecc77f13fa0c3a1eac9fd05f10f4622983c399ea0562014c0a1001203fc07c81af00510eee2bb889a875b0c9c69743a592722d6a1cac79f11f61f021c8c35b0efd0dfe3f68064866b24ec49c8334808f15dc25c804706e60f92043c08708050df625b8556813b18cc04e852a86d31e442a5879286bb120402a42859a320e020fac527138e1e0c4fc8a4d0bc212b45dc8d5d0a620de4142878b0852235c25f8293043608840fa80f70a161b92142c5270bc212b4142818501660bfe28880f909c6035413242858a4e00642f041a381de146428b8285072a1e2a00cc2ff05ba068a006c019001a23e2176c2ed089d0d56065809908990d1e0bb80fe84e709cc2dc43418b1a16d200ec01d15390bae16e834081830bac17180c105a21b920d1c05f13d5023e1f086d4807b068c01e8421009a023a1a0c2ff13d506b61c381bd16161e2a03cc0b100f104be09781ac866b04bc26f4151825e138202bc12f00ad004e0a8801282a7054c009426d84da004a0d1c1a3002501360268012829f053c0094145828a004a0cec19d0025067e0cf80128667136400943318682004a197c33300250326064801280a30144009432d89ae004a16ec4db002504a60948012824f049c00942958bc6158a13dc5e30a0d002e2f6800a84f3151400541ab8356002a124c4ff00150196032800a848f17dc005423b8bde002a0c9c5f30015047e21b811e831b10ac21f417f82622ff20bbc0110f0d057619a865c827b1ee4095407380e60f62095c3550f11037e2b9829f11de23ec29585bb02ee0de40ae40b584f6269a042c971001501860308abf01422cf420880850a962cc4009809706aa133c0f080b50f9611dc63240b580c22afc05a8b3d08220214405897f05a2172c06f836b031a1a3c0d040df853a0a3423280df1ae10216030880b05a22afc05a819119da0dac14b829d03c22cc4042860d1626059c31180390a260e8463c406180c22cc407141258a86004a030c09706aa03bc02dc06100b604ac092822d082215a4676852d03b60dac14a84fd02ce151c571846c825706442a3405b80c2049411684110ad2002c2968ced10aa1a3c02d805909f90496196812a80c301842628125045a1c041a2888d180d049619b898a80c30494030898b0257004c1ae80b10e8d01860928229025a0f3c13783370916004c0c5824704de08a41b5828904920c6c030812a825b13541de4125865a0cc421c40bb8b921e7a027c0bb01521b92001c13d06aa000c027812d0a2205fc6168125069a132a096c003013e04b43fb413d8ff2000a096c355068e0d9c21e85ef025a0bba099c9f705ce14c465d860a810b0b8c168897f0c2218bc232836b0326021413c82dc813f0d54001809f166a038e009875d1345027e677813c809f000c02783450efe0d5459a80130eba0d54677816702661fe2027c003068a0d9c197804f05de0d541a385e3059a059c59a812d194a0d3404f8773112210f429482e8813f0b3430486330c6e185c324823b0d5a10b405684af09ea048c071809e865f0b4458a404f8bde0d1a001c003068a1d5a001c76906ce000c00983510016013c46d829f0bde0bba0f7c20f035e14b4224865482ab29343508bf8809f07bc3b440038ed20cbc5f7836906aa025c3b486ef0006013c22c8155065e35641aa80970dde11643b4836709b6308405089f706fa15a42bf82ef053e0d3c412831c86fb0d44005876906ce17bc177857312de1d6c295841f07ed013e3b4837d10ca013a1bec32f06d333c418b404f80de013c3b4832f039a2ea44ee41c7838e004a193c32700250d561b3835506d20bba1aac7c106aa2cf43af837d0e620dfc1c880131a521be21c8c3550ae60d440058547032226442098417081e0d3c1a6867886ff0d541a8800b11de062c2a3437d93320d521b4c351001617bc3e0435f8d9212743e0435d86a2077a1aac7c1134208a43e3434b9856004a10bc1c5042e33421a3c3510015083623c81470bb206f410684e301aa) (ReplayFast.packedGroup 6 0x14c41b8895f0f0627e410a81010f1612040de805f0f7627ac28283e70eda0ec41ac80250e6904061bc84291466225201bc4b7149a02ac298837913f2257c0368a630c221b943128037043a1a842748d6a80f700f43ac81db020204ac03d8569022a08a403e411583b6178451287b5042a017a080c0bf096e23da042c013010a03a64008573144902163798013010a09b40648a84810b251c3ac407b93ca1d62009c73b007a1e4c03d8c2f00261e4c030876901de0a6c3c9407b80261e4c01e819111d21e4c077829100c21da4067815307a90146019832101f9004e39d879300261c0c156803d00a2062c1a288e907b10146066805103ae339421b805f081229fa028c05117ca01ec3bf802b00bd01460a980cd089e121c22988e7021201441c0407b80f60c3a009c0130e7501c60e8847c8027004c0b9812b007a1e4c04f807103ae339454c8085069a0d3c00584e318ce088a038c12b013e0a444d18c6b01d201c40ce84b7015620745268167069a0c5c31986a104662a4c3b8861081d331ac08d886f025d02162c580650a3a001a009c0e90f2600f428f873b025600f40808013052e075c54c8221043607ec526834f0016138c63386310c42188c357895f006d004e4d1803d0202004c042881c81d300f404f87928027054c08d815704ea004c06486c6807b09e401e40998c2a1d5a02bc31f062d00f60ef823d007a02640c180e9013208f402b803d00c21da406783ad0229060e11e8301007903a60c181a0807b00f438140d7868a301a01ec03d00ae121404c8309055100f60cb823d01321da401e888d01d100f611e80570132035c4d1803d038e069a154c0cd089e11445ff851b088d015e0ef805680df1d8429383090d89015e11e812b058601bc04c819706122d8402b82f6834323bc074419792621da2037c23d00de0b0c09540e9834201da037c099047a01bc195812b034201dc074888d0ed205c65b583090922268a074c09705661da467787f9069a21541a786090552002c1b5858b032e16e2037c12b034205c403b403d81d201bc15e803c8587025c12d41718f960b9421482cd111a1fe4677834d069e215430482a902e214a439b88cd09321732037c1c700dd0ace5b5830902a60d02126c84b05f1082e064882b05e1026604c820a832b09bc5024099813208f40ca825b03060934474829b850a11c429389a2850b31ac238424d84b601843b4854b150e1d9a0cac23d049a06540668485068a113c22884cd05360dc43bf857500bd065611e8099050a06542a582ad928e1da2142c1df054a1da461b8af706d609f436b424d849a08f40ef81a1000e2664156424d825602640ef80bb0ed10896188842e840f1e2c2548782825302c447e40bb817e23f204cc0990e56081c37580610e4e089406781d514d9026610380bb047a0a5c12d8061012e04ac04c81290a961da40678b2d0eca1e7a094c23d040e02ec12d809703be1ef43ee40bb8342081c11e824d03be04a412d812b01321f743b48153019e113c17c8483038a02ea12dc5030e0504a60ed841100c204a2126c437012e140c148423d83be1e4a021c85b0085081e10581a103be081c4cc87dc840f082c4a381df0ed2054c06483d482530a94126411b82a601be08d80e900dd004e0268159002604a426e83f90585049e0cf808b06de0acc09383f90635069e04c848501960d520b8c061047904de176889f090e0a12016c0f30059045e06482f4822719d437280d9148904062c5837e80a30cb40288158805b00b4368811681db038418140e9838e049c18c40df83fe024441183e30cfe1a0c549864701cd01ae0c2851080af015c12d87dc80af037c3c983090db203343e080c9014201ac02b87cb0852235c22184ad06e203a445e879e81d31f2c0d48489007e044c06a80ed125e05c41c38101076a102c13c814b0b2604da035c1af096e2104220847d02f5015e06f879316c2033436c80c904b6001c1c4847f03520c2401f811302f603a403580c7040e01bc21081a700ae0e141f984670201096e06f879306120b1c12d4389819a1f043cf81878ae623ea06fc0c9019a0d441b387c107120684177829f06d6061c1a680de84b72d8406687c1019202841f5879f0aae0dd42598531088610b412d88fa8713028406680c90f82062c25b834506d60d3c1a6829d0c6e2974220864d09410d0606482f086271c0c030876913460d3c1a6832503220dac04b829d08ca19ec18981cf03c6180c2c280fc862714b41dd8530843f012410f870306030184172c769055b0c944d1421f87ea0e6400f804906a203bc10f816505820e244d1834f0602080419284630ed210c43fc8a010fee2154062860911b6105466d421f8f96268c1a78325013e11ac27182ad0316071c10f86d8855b0dac5718c5f0559087e18989a283bb1cec07782e500660c840e281db03ae07740e587690c3a180c10f835719aa0eac10b8185019d0c8601980d901ba038410e86ff1a0a1a82172c0e10f9603543cf816105450ae639d80ef148a00b4180821d0e7607140eb83aa84d318dc522802d01b218640fb839a808f103402341e98eb6123c20984570aa907863c580610ec104563bf83450f2503ae01988f8801b1da4006879301d61fa4445400d8ed21e7c08a877f0ff60b34172800d165207840bc818906ae1b820f0c413036e)))) (q (q (ReplayFast.packedGroup 6 0xcfc124879a816b1d642938b6b057620d415f80a10f6a03e42f080d90ad207ba048c03d00e2302400b806b0256004c107826d066617842b48a430a56124c1b8889f014205bc3f48a3b0d9e209203dc8cf15c612b427185e10ad2290c03d8912801f02c4007407b882603bc0b68475070e0d642dd827702c501c60358017002600f4379807100f60c740428759041e0b343f480910eda1fec59481e503a2215433480b50a5602dc59d840f097216ec03682aa816f0954475858d0d95001616787f9165207940e88855000a1adc32d80b501521a440c48bfb0a5502d62b585710e6e1a641c140a98826168c2dd85b5040a039427b891708b62ba203dc6f300e2004c00b80850eb201ac095878b08f60b3418e87e912b6080405a876d0ff61fdc0f280a10152203c22888550f6a0dc433085510a5608e42b88737023a01ea05ac017012308a46464071802e01ac095826d0666032c2f085691126290a035c03d002e004c0388091030a12dc56180b3173205d4654806b046e1e0c07c878b0bea138c0d68962812302443ac8527041e216c3b682d506b202d44bc80e1085203b427184e5125e0d5c26889a9016e14dc3f885b90ad21b3c2f0818f095a145205bc00b0b1606ac3f882eb10f502d6048875910b61db41ac8527041e30243f480b50172028441a89f7195617d429282eb0bc215a405b40b98eb2149c5b582f8816b0dd447d818d11f215ac2b8802f0ce90246107808d8172066a038c03d002e004c379808500e21d62044c15b09da222202dcca519de0b8c0e8885500b502162938b7080e30c7404284b7017e1104222807105d1021618e820f059a3294011885b0eda33bc3fc81d10c3e021421484d10b9a1abc2eb87ab119902161668ca519de1fe40e8861f0d06215435587e9071614e43d980b50d5e0d641b684f5093e01ee2eb861280b71b9439b8b3280470dd44e38a7d031a23e40e888550c1a1cdc31181ea802f005c1808792802f1e4c009803d002e016c03b82190e0601ec4d883450efe02140118768810b01dc381820f059a1fe43fb81c503ca0744054834d043e185c30c879f0d6e191401f8549045607cc48b80e70a7a14ec22d8ae90b3d01ee10c84370e06083c1598769063a1fe43fb81c503ca074410f80c50f3e024401f8b2e80b71c0c071888d068a1da43bf802396d60c3a00bc03d0e06004c3c98171013d004e01e8013002e008c03d805b07921caa03dc0170e56008c030872703aa03bc2384023802e1cac009803d0046016c3758b3d0e4e07542b9829f11b603244584023802e004c011805b8476126a011c0170e5600f4375801300b6008c0c5888d0e4e075406683450e520c3c0e2852d0a6215a41b885e1156212b4467872c80471bac13683330196178409b802280b7005c395803d00060d141088728804709040ca4017802600f400b8023133228940c888e880ab075c059853106f212dc468818514d627dc12187c48047005c07780130046288c04280e88047005c01e8a29002e00f400980230086061402a852700b61e2c03d84ad0bc215a4521852d0a5607141b882f9086a028423c88b70f0501ee0c288cf0f0611e45778c9680b706143f38a9b086e1f8c06d805b0bc215a4531852d0a56071459d81ed05f1016e21b84ad0f6a233c2a886e50f1a072c298405582521d62021c26d066617842b489e507c21d62011c017007a04ac01181850fce02cc46889e9096e27dc07c87830f1601ac06a815b09c617d41324023802600f400b80ef0256012c3ac85ab04da015422b8c090046010c17585db00b6154403d81c505f220d40a7824504c101ee0be818f0a62271c29683790c7616bc2ca82210cea03dc4fb404384da010c2f08569148614b412481c50956051417c405b9952012c3ac8a4d095a0bac4678515177214442a88783082e016c0e5821707fe14a412e405b881614c429683710b5a16cc29c8221070e2dd202ac013002e00f409580ef0b5612343c5805b0046059402a878300f612b416e83a5119a109c04486f680f709b401e85ab00860ef45ad808d084d016e095804b0eb209b4077805b02e6010c25685db11ae26940fa405b80961d641368a4d1952142c02d85e10ad2298c03d82170a5901ee21485b70b76104c20b84050a1213b45dc826680b712b417585db1772154412781f48097076c4b380b913f212d4099403781de0c444a6844b0eb1005e01e8037002e30bc009804b002e075c198899900b60ccc06784550bc215a41f2852f06e21134243810907a1016e11d82ee8097005c01b8013007a03a400184370cf9005e0098037009604ac02d8017050a262a02dc013009604ac01b805b00f603a611d813480f735a401e405b80b600f41368333025a178411d856904de01ec09a405b80b61bba03dc2a5019624b403d81db13ba1d6c24382ec80f72e5c297404b806e004c01e843704760bbc15288db0096004c03d808586220d9203dc0130096032422e404b807a00dc21b8002806f004c07480850de6004c01e807b009600dc095404b8026149c066812d192a227c558845113d611ec103403784761e4425b80ab149a00dc0e586110c2e18940258529031a1cda025c62f096e01b452680ab11f614ac1bc804b020218241498154820312dc0bc813f1ad500de25b823b0f2201b452680ab0de6149c01b85690bc2) (q (ReplayFast.packedGroup 6 0x1f6a038c2cd094e0ba451d806501f6245c588827d107d01960e880e101b2215430886ab0cfe15541c780f5074d002e39d879f0296002c48b827d00ca03e40c7809680cb09ac052805901fa00940a14059831e05f431989ad0c21007e02480170ed2011c381803d059a129c00182470fba002439d826b086e0d9c3f480590732080c01087cb003e07140e88065014a01dc42a8b1101121a740b38ae280cb01940c7860301f632d448b401f8732007c20987e9059a129c29882e913f20294038891704021b2c30b8089036d01c606a80f1118d01663f482cd094e1fe40e88075014a2154308862500ee022403880fd00b200e2044c18f02fa1a44339407781ba03c4038407580ca063c301809680e30b3425381d100ca029460086170d3a1a9c20b81b70a2a1cdc52584c080cb03e406c86030c2e05bc20b81b70e6d012e53880928093012400b87c112921da2024c003007a005c3b487c1048e1f74023870300960232023c0030012005c3b48047128e1cea023c19f01160b2a009c307065e045a005c0d501c20a8c3e54009863a000c00b800b002e0024001803d048e126c00985730e0606140248413008e2b8c0db83cd0b6a09dc2c6806a8027000c009801700c70cbc030c73b00370c145bc4013802e065a004c003002e0024005c9990035002600b873b002e000c0048307001600f4009849b0ae6018c209852d038a23ec2dd8289018e07cc16087c100c21f2a031c01700161e7a030c47b18e500260058003002e002403081d714e21e7a030c2470935002e03085731002002c00b873a80c3000c0c9801b848e1f72005c399000600f4107800b0026126c00d806100c623040e285f10f81018e2b984b70a5a073c0f1852b0fd202ac1bc806d0c2219fc3198d6b011213a41c5885880c32044001401b841e004c24d8b3d0ed2005e0c980028027091c001400b841e0d9c123849b0ae6064c004832f12c2082a004cb3d0ed1000e01e80130012000c005801b002e0c743c184130ae62cf429681c5039e011c29588fb079a16d42dd82770256163412b80610de606140db86cb0cea028c08c813880c31d6441c8ae68037002c0018009002600f400b831d0732083c024801b0de501262b981850a5a073c29587e7079a01240b481771961012623e89d680372cf43ac883900c615cc25b852d038a073c295847d16e6110200bc00b002e1e4a005c003001200f44768061007a000c004801300ee006c00b879f00920194005406b82ce19d2005c18b11b60a3414e80470e060d3c00584e30a22144c2588199013a090c1bb80748037018401e801b000600240c5801300d6027c0a6806500e215a42bb856f06d60a242e28199081606da038c013003602bc038812a815f00f421b80130012006c030806b0729027e024879e80d70c7402483450d71018601e8003001223b40304063858a04aa030c03d002601ac03083990625018601e80130012000c00d806b00ee0e640c58063025612dc03085770a2a0dac1a7809e80c700fc1848549019a2054243816b0ef60ad415b812f02a208bc0318423076e0d0c082820880c300fc03b8549031612dc030831c813f0a3414e831480c314ac1b885150816018203ac1cf0742180c07e406187720d741d9401b8006002401e88ed00ea005e03580128007002400b800300361d6451283310ae60184095833307c1018600b8003144a01843798009002600f405788c1039e078c0c38573079a083c3c181ad016e180c04f40b782960a3c2c581f1106902d63008392815f15cc379820f0a5a23ec0e781e3079a1fa434a809f812e2c1431286330072284204bca3b03a5006e0018017001208ec0874003802e0024009820f007a000c11d849b0ae6006c19980cf15a9024633b852a8037083c11d849b053e15cc198812b069e0c742968825038a1fd44fb4003807a018400b80090026083c00184370476126c2b98b3d0dde06444c88413082e103c66f82810cf2006c5894061802e004c030809106622dc2048c0090496018600b801300c20cc4064887480c300f400b80090026083c00183330196018424d8b3d12de327c3ad40618476005e0098793002e1c0c25180610ed2033c1d689a2802f004c01e80090f26005c03ac09f086e1da4275831c80e314b40e285f0802f0c2406483450efe0c9c62b40098026005c004806b847601da014c16f003705dc295400980d6005c00480290a4e08a400d402980d600f4004818b002e004c107834d068a01c403a8437025a02445b581cd079e13142f0856911220c9437882f90fce028401483470a550246096888d068a062c1a686ef0eae0afc1e784c50bc215a4448852b06e2227c21a80a114762e6431081e10d6211e40f440758256000c04b84b716d6207403686f10576028446b823700e901c6446834500e201ec282875680f72dac17d407180060c241b2401b868a0262004c06b007a005c1368071012e06440958333025a17842b4826f11220f3c1a6852b0a5a0dc400d889f0142002445080f880e301ac06b801700e2004c159806b000600f2038c26d066617841378569025a032c5e3406b802e2894048803d00e230240c287e700d604ac00b8013041e003c3ac80b50eda0b5403d878b040603b45cc80db040202bc32a853480f7149c5b5820f00f61e0c23c82f9014203e449480d5095a) (ReplayFast.packedGroup 6 0x141288074800b2314007806506160012016c02d059a25a40618702805b000c1a880690616020401f85491a92030c01640818bfa1e7a034c00306a201960618792803316ac13d400581160012007c019001e0c72028c6330c12184432c820517ad003e00780030ae61fba00cc00f13320062024c1a910290066024873b00320224182800300a20d6c0e288088093020400cc0650032012418e4019801e000c00c806504b60d443c1857300d206b40af878b12f2038427885e9125e0d842db82a11395006600183510f260224395801916e1022604489310ed2000c1a887590a66003c2b983c700050126001800f0ae6164c29685b7009216d2049c5330ed10226498800306a21d643b4808180ca14ca034c00f000615cc2c9852d08921fa42db81cf05420d8c05a4065801e2664001801506a2003c02ec06706390146460800e809714cc39d40498a56078c1508348804f01940be8606801f003c001835106d20764001800f00230d442a68368801f01240078007086e126c0eb80030fba004438081c3004e0614034800309361c0400a80510f92041c3ce40278936001c0678333002a0d8c3e483ed012e1e72008c00f00060d443c887dd009213cc003400f804e003c025801100ba01dc18e806983ae06140018b45153601a203bc5fd0e7501ae2fe87c080bb0044007804b00060d44013812b17a21cac0e1805c80d32a6440085310aee182c3c68a53117207e4580405d8006061400a80510f1617e410687828023012400880030bfa0e4418280808023000c1a88793004e003c025804900320044126402594aa143a008c003030a2d1400a878b0256028407c80ff106a036401281af04e20044308805d0f0600bc345405d86e20e642a4847907722cec20587e480970124013804b00ba0c74001801500d201ac375406983ae07fc2988a71115a01a4451406b8e7613cc398405d8092009c001835102561e4c27c8055819a000c00a878b08f6024c228404b8092009c09e804b1022000c3818015177e1f2a025c00306a20124013813d0f2613e408f8b70804f009c007805500bd009e013805d004e003c024806b0bfa1cec0eb804b1532000c00a8089063901ae18382c710220df4693402780060d443c9800306a2003c013806b00aa1caa035c00f004e083c02fc0b310820dec03540278092000c21b8351001e0df43c184b709f2009c5b88bd10e56012c54c87d106e20054044878b028e06f41ad8481066a1db41d785c11a41009e001835100920066038881e8027032406786f8801f000c024801301de01dc19780190bfa1f0406780150f96009c0078363013a070c083805f0f3e2f9404bc0330dfe238a007c003002a1f2c298837108a211e417a879f094a003a00cc0190639009e0e281d7001e0bc200cc019012e004c0248077065e009c04ec00f05e9006604b8013009201dc1978019038a075c00782f280331b640d780a113ee000c02583630031025e2fe80778026000c1a880490f260cc40778225000601dc09580cf0666114c049c37114e6213a03bcc0900ee0cc412640778006012c1b18331014220d44fb81af0032078c1ad876d00ee173c18b856f0466015a03bc61b0dca193409189ba8033000c1218c810c361b9432689bb0ffe174c09140138032004c03ac5fd0e05004e02480130033000c1a880490f2613e41988b710e562f4400a878b048601d4095804b00ee15a4044835b0eda00646904089938e22b406f838b13ee0e5a03bc33116e20a1a03ac3330a8101c61ad800280d7061425b80b30c5101a610e838b053200443274059966213e202bc5990ab901264988048809715dc59940498ece000c3b483510bfa1d6201ec03b0e7500b600189c700d21e7a00bc5fd0935003e182873a8017076c025400985961cc2002c19f06dd000e0048003007a001400b800f0092083c0058185153601643e080610142028c15c802d03ba1dfc07e8057057600cc11981c50a6214b41ee87d31675018610789c303ba03e202cc185153612dc0598bb902ea270c350824708d21f72005c131048e1f7400580610f8100b610782b903ba1c6a005c12506b20d5c16a8a4d00b211a41348d4703ee1ab403280a7005a06ec35080f1001501964e18cab13ee19d43018b0f13f1018606783d480b329341ab8375138e00cc0e581211706180c38d40498012001400b8003008f1c0c00fc307003d003e00280170e760024007401f8262332a00dc13100c1003e001800d8262006a005c4170aa900160048003002e002c0028769022201f2002c01700161da4001803d000a091c00787dc800b000c0048049002e1cec135800b0ed210dc01e8703059a007c0e281e503a2091c3ee800d00b21e7c2098b2910aa184435b86410cae011c07380050152096439b82cb02e61f8a023c205050209ca006c049002e1da401e87dd00060c2c004826b0016011c0064059829608c2023c03f090e089c0f987f701420ca200fc0170ed2000c39d800b00121fec12c82630131002e00b87690012002c0ed82e3059e0492005c049002e1da401e80470e06000c12387dd00120b34253801f0016104c03880a500b20744308865700ca20dc48b406581ba019202cc41300e2029416684a713f201d448b8b1104fa01644678ae3036e2e5403540758826037407080f301e223e40db855506e6))) (q (q (ReplayFast.packedGroup 6 0xf400140198136025407c4013800e0072004c00f000600241ad8c0680130c7400c800f0116001c0cf802300261d7c005800880331c0c007808b033e0064165873a80330c7400c831d0196003c0458367001600ac19e80268033003c00386f90032002c015875f0eea0c1c09340238666003c045819f0196056468680cb0666327a00dc01108260e9c47c838f06e60e5a009c007001e004c15886c88033004400180190009001e0088023096e000c21b8351000e006c00280150f1600cc468818501661e0c2fc82fe8067000c21b8351000e004400a878b0036001401184b701761d6452680ab001e0bbc3c9822d09f20d6c52c876d0c3e348434180370f060e2c4568032806f000c21b8351000e004400d8005004602ec3ac84b7041e06fc69e895e806706f40a384810669008e0078003086e0d44003879304da004400d8005041e00dc27c80230eb2032419e4007802210dc00d8005008202ec0038437003600ca003c4370036004400280410176001c00180150f96011c4688185016623c42fc879f01fe210420581bd028e0522023c00f002210dc00d80050176011c3b44041803e10dc00d8023006717f40034023802210dc00d89470009007e0018391001e069200dc003002216ac14a801f0006004400d84b7030a02cc03689010fce0f14008800300fe008c1a8800f142a0d8436789f4803701c400d8023001e00cc01d81b90e5100ee3d18b6b059100ce0198027801e339a00dc0110046007c007808d00361da2011c0030022007c526807f06c60d8423481f70046029c16c8026804707dc00886a10c2e1cdc3cb401f8082000c008801500760044001801f096e01fc01180ab001e104c461804912be02f42c98cf90a7501060088003003e12dc03f8a4d00da02ac00a804105f901261ba88fb04fe0e8a01dc003002200541a8805c803f01c42d5800300220a54011801f001e00ec02240418082072c3428640808307dc16b80e6807700ec4198757060e127201dc157108a0c1c0648bf68047000c0088351007600541668ca500460172019c7f700660b840568003002201fc42a805b0e6e173c21d4033815a00ca01dc1db00660b4c05682e680670044001807f13f214c41bc80c0803f16ac008827b00050076007807106950046008801d0059001e0038766803b00744a38048803b000c1a8801d0022003c00f401d8096000c00e803b012500b6007802d0005007600e80030022003c016c351003f216c427401d8a66018c008c01d002201943e0401d805a0074008801f0a9a001a00fc01f04b602cc03c8a4d00662404055823719e601a2019c003003e096c0598079096612ec019856b00f900ce25d84b3000600cc1cc801f04b602cc03c8a6b008101f6535836102ea19d2019c01f04b602cc03c8a6b149a007441783750066271c45d88fb13fe0ea41eb81cb00fa10b420e407d803e096c03c8a4d003a12cc41789c711f6072c1414079803a14cc39d802d001e0074191801f0022034a034c00314d601a450a856b14c501060208aa10b6a16dc20c829302810196299801c803f0074007802d0a66007a016c01d1292024a00ec00300220d44095801d00ca00b44a4875880eb074400188550c221b9439b858f13ea16d4041868a805b1cac00782df00590196001835100ca000c4478c0880d3000c372861113ea0a9c345406580060d441b4401d800600441a8812b09f200743ac836900ca01a447d852d03ca074403c40698ae215ac36985cb05a20b4c5dd88b309660722032ca4d13ca076c5a485710ad61b4c4b382d109661b9200ec01100060d44007801d0e5601c43b680d30795010e00780030b261fa43f8401d800613e4008812b06a20da43c980b3149a00742568441088a33cc65e8399011e068a00ec00309f20044095835106d202cc5358a4d0f26003c00e83370ad2290c531852b09260de40208aa10b6a0d841fd8180808302cc51b401d8082000a008c011003a003c00183510f261334034875900ca010a034c01d00060d443c9800f0a4e13341b48011106a17840bd856900bd0196007807d13ce0cda00ec00f003a01940bf809280cb007400884850d0d017e0018593150614b2026c30305b20e7200ec01d0093024c001800f0a660d6c3bf813115490076008825b001e013429988fd01623492008c0030022267c02580118022017c001801d06a21e4c41a884f001e0fc200ec0490039017e001805f0022120c00783510f26133403287590a4e01a2032c01100be000c1a88793099a13e4241800f05be019412f826d00d317842b48433148501962668483066e290c56680d110b5013600185330721007602680928023000c1a8805f0f26000c42784cd0f06000c008800f066e00743c58aeb0639017e007804d077e024a026c003007714cc01d404186a2213a01fc3510005004624d80110005001624d80050f8217f409540058936000c1a88005007e0abc39d403f8936003c423803f0732019402f85fd0e061da447d8ac302622dac2b486d9046a08fc0e0804d00820a2a032c00f005a17f43b481bf064500fe007849b007e017c2fe83bf0ed1017e00788470936000c3c9875909f2149c1168b6b046a017c17c814f0bc100fe01685fd0f3e0cec3b4402d8f2602143ac400580060d44002838d0e750016007800306a2211c24d802d00ca) (ReplayFast.packedGroup 5 0x104c0018015001e16d400982528003003c00680190672002405888fd0012004412f80c3030a02c407f80f905b6001c24d87e7003e0004014401f802200240c280030fce2d14007841315c6233c01784ef095a2a845c783368003004400180090fce2d1400785690ad61cdc2f0861b0c1e189c256864d0c5601b428a815b007201cc000813a80331c0c00880030012061405882cd05ce03e45a284a701b200643f38074803300240588011030a000c07c80d9059a129c17381d10c32001c5a28d4b0c72185c2e686cd0b9e008c25c852b07a61452006c00d0022000c0048007003204ac37c875f030a01ac3df83630fce2d1400f873115360d84013858f0ad616d43cb84130121007e003881102550066006800f003e1d6400c820f0622112a00cc0030022007c27c800d001e1d64293872b16d600ac1fb8759001e1cac5b58003002200543c585270f22211c016822d0a5a1124295823f04660434012878306e600642e7805680330044004818500062d1400a8007001e182c30d86530032079c0d981b10bc900960078b6b002200240c2854913e20092015c003002200543c5810707ee00440078791108e08b40a68235047e00ac1f480868057003c0088003121e00aa016c0030022003c011855100571ed41ad83db0ed9008e0088009030a000c5a2800f078228e41ef8514803f00340228011003e003c006833900120614011831d03fe00ac670821714a500ae0088003002a0582013c675022607dc10940238022000c0048185168a17f400a83630ece1d841b081fd020e1d6c21280310826163c2da401f801a007c2b286ee803f003400880030012003c0118363063a007c40880770936010c2b0835b0ad212b419b8728804700440048003001e003418e801f0bfa126c2b0835b095a02642fd8336803f000c00880150bfa019c24d40138b1e004a006c01100060024003800f0f821c0c3c98769030a003439d83631536018405080a305721a840ee804c8013002401640179922000a009cb1d0035002600980710046005c4f280230022000c0048017001e022c00f83330bfa148c3cb805f004e1d5c00a836106c6033c2278777132611e4452876e804f003c1b3808b003e0ccc2fe8523004600240088017066e04b40ab826f004e114c1b880eb0a5e071415d89dd0eb60e7c23c8acc804f033c42240178026007c00b80270046002400883670a5a00ac0e881e5031e05f42d1804300a100ae0018009003e005c1b3852d06c6010c0f281d10006004400783630b4601443f884170bd2144a013c01f001e01c401387290eae033c0ae40278076179a011c01f0666003c045887a803b)) (q (ReplayFast.packedGroup 3 0x16e42b4835317e20cda006c001002200343ac8055002d00360008013001a0c7427980030bfa223c3b3400d801e004c19c80010022000c029800d0bfa1c9c00a876704d601bc23d8c4300ce253c1cc81f3004208bc1658103104d004e007800107de1da2006c30d026201ec35f40018012001c006800116621be2000c00d0012000c02c800d128e004400680030002006400780c30e02005419c80090026164c03387e908262bc42dc856906a62fc42f040138022003400180010032003c0618701002a1bec19c8009020e1bd4209810b1682004c2b4856b0e6e178400d86810c4e12b41c7806d07460ddc01a40138022) (ReplayFast.packedGroup 2 0xfc003800d02560004077801100060024007801500260c7400580050e62253c2d5859300ce09ac18581f3040206d457880c70ad615c40e2804f05d1004e003812b001e1d7c183835e801b0034009800101de002c18e4013801a007400880030012003c00a831d00e21854061849b0b261fa4033841315e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292802 : (runProg 6 (evenMask 217) (s2292802,get4 s2292802 0) p2292802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  intro h3 h27 h28 h30 h31 h33 h44 h50 h52 h58 h59 h60 h62 h64 h66 h73 h113 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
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
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292802 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u27 Z932 27),(R u37 (R u7 Z1974 7) 37),(R u128 Z3310 128)⟩,⟨(R u7 Z343 7),(R u31 (R u7 Z1149 7) 31),Z2258,Z3645⟩,⟨Z577,(R u31 (R u27 Z1358 27) 31),Z2430,Z3956⟩,⟨Z769,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2794,Z4064⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z996 u28 28) u52 52) u148 148),Z2055,Z3328⟩,⟨Z440,Z1198,(R u37 Z2294 37),Z3743⟩,⟨(R Z620 u5 5),Z1528,(R u121 (R u113 Z2525 113) 121),(R Z3978 u62 62)⟩,⟨Z797,Z1831,Z2832,Z4113⟩⟩,⟨⟨(R Z189 u66 66),Z1053,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3424⟩,⟨Z460,Z1222,(R Z2354 u62 62),Z3866⟩,⟨(R (R Z677 u30 30) u142 142),Z1545,(R Z2645 u123 123),Z4001⟩,⟨(R u65 Z849 65),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u128 Z2899 128),(R Z4138 u62 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1101 u30 30) u150 150),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3521⟩,⟨(R u27 Z503 27),Z1296,Z2379,Z3930⟩,⟨(R u7 Z720 7),(R u31 (R u27 Z1571 27) 31),(R u113 (R u101 Z2732 101) 113),Z4026⟩,⟨(R u50 Z882 50),(R u37 Z1914 37),(R (R Z3209 u122 122) u125 125),(R Z4167 u62 62)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z947,(R u101 (R u71 Z2000 71) 101),(R u128 (R Z3315 u124 124) 128)⟩,⟨(R u71 Z367 71),Z1182,Z2267,Z3665⟩,⟨Z591,Z1434,Z2437,Z3961⟩,⟨Z773,Z1773,(R Z2804 u114 114),Z4070⟩⟩,⟨⟨Z156,Z1018,(R u57 Z2067 57),Z3359⟩,⟨Z446,Z1202,(R u101 Z2317 101),Z3752⟩,⟨Z635,Z1533,(R u50 Z2560 50),Z3983⟩,⟨Z803,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2856,Z4119⟩⟩,⟨⟨(R Z269 u5 5),Z1060,Z2161,Z3443⟩,⟨Z478,Z1227,Z2365,Z3898⟩,⟨Z685,(R u31 Z1556 31),Z2692,Z4008⟩,⟨Z866,(R u101 Z1895 101),(R u57 Z2925 57),Z4143⟩⟩,⟨⟨(R u71 Z330 71),Z1123,Z2214,Z3547⟩,⟨Z526,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2386,Z3939⟩,⟨(R u71 Z733 71),(R u31 Z1614 31),Z2753,(R Z4032 u62 62)⟩,⟨Z891,(R u101 Z1935 101),(R u31 Z3231 31),Z891⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z971,Z2026,Z3319⟩,⟨(R u1 Z389 1),Z1187,(R Z2275 u124 124),Z3689⟩,⟨Z596,(R (R Z1445 u91 91) u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3968⟩,⟨Z777,Z1799,Z2810,Z4075⟩⟩,⟨⟨Z160,Z1022,(R u57 Z2080 57),Z3382⟩,⟨Z452,Z1209,Z2333,Z3757⟩,⟨Z653,Z1537,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3990⟩,⟨(R u1 Z814 1),Z1866,Z2869,Z4125⟩⟩,⟨⟨Z293,(R Z1075 u69 69),(R (R Z2167 u105 105) u122 122),Z3472⟩,⟨(R (R Z487 u66 66) u73 73),(R u57 Z1244 57),Z2370,Z3908⟩,⟨Z699,(R u31 (R u27 Z1560 27) 31),Z2700,Z4013⟩,⟨(R u50 Z873 50),Z1905,(R u57 Z3117 57),Z4149⟩⟩,⟨⟨Z334,Z1128,(R (R Z2220 u105 105) u123 123),Z3609⟩,⟨Z547,(R Z1335 u89 89),Z2401,Z3944⟩,⟨(R u71 Z749 71),Z1712,(R u50 Z2765 50),Z4054⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1939 101),(R u128 Z3293 128),(R (R Z913 u66 66) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z991 u28 28) u148 148),Z2033,Z3323⟩,⟨(R u1 Z401 1),Z1194,(R u37 Z2284 37),Z3701⟩,⟨Z600,(R (R (R Z1496 u89 89) u95 95) u125 125),(R u128 Z2473 128),Z3972⟩,⟨Z785,Z1818,Z2817,Z4107⟩⟩,⟨⟨(R Z164 u3 3),(R Z1046 u5 5),Z2124,Z3388⟩,⟨Z456,Z1217,Z2344,Z3823⟩,⟨(R (R Z673 u30 30) u142 142),Z1541,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3995⟩,⟨(R (R Z833 u49 49) u145 145),Z1870,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4131⟩⟩,⟨⟨(R u7 Z304 7),Z1089,Z2181,Z3501⟩,⟨(R u27 Z496 27),(R u57 (R u27 Z1251 27) 57),Z2374,Z3920⟩,⟨Z704,(R u31 (R u27 Z1565 27) 31),(R u37 Z2714 37),Z4019⟩,⟨Z878,(R u37 Z1909 37),(R Z3129 u62 62),(R Z4160 u62 62)⟩⟩,⟨⟨(R u7 Z339 7),(R u31 (R u7 Z1143 7) 31),Z2251,Z3633⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1339 u89 89) u122 122),Z2409,Z3951⟩,⟨Z762,(R u50 Z1729 50),(R Z2777 u62 62),Z4058⟩,⟨Z921,Z1958,(R u128 Z3300 128),Z921⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u27 Z935 27),(R u101 (R u71 Z1988 71) 101),(R u128 (R Z3311 u124 124) 128)⟩,⟨(R u7 Z344 7),(R u71 Z1158 71),Z2260,Z3651⟩,⟨Z583,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2432,(R Z3958 u62 62)⟩,⟨Z770,(R (R (R Z1762 u66 66) u97 97) u114 114),Z2799,Z4067⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1007,Z2056,Z3351⟩,⟨Z441,Z1199,(R Z2299 u173 173),Z3745⟩,⟨(R Z623 u5 5),Z1530,(R u121 (R u113 Z2529 113) 121),Z3979⟩,⟨Z799,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2837,Z4115⟩⟩,⟨⟨Z247,Z1054,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3425⟩,⟨Z461,Z1224,Z2356,Z3868⟩,⟨(R (R Z678 u30 30) u142 142),Z1546,Z2679,Z4002⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1889 101),(R u128 Z2900 128),Z4139⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1102 u30 30) u150 150),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3524⟩,⟨(R u27 Z509 27),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2382,Z3932⟩,⟨(R u31 (R u7 Z722 7) 31),(R u31 (R u27 Z1572 27) 31),(R u101 Z2736 101),Z4027⟩,⟨(R u50 Z883 50),(R u37 Z1915 37),Z3211,(R u50 Z883 50)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z950,Z2011,(R u128 (R Z3316 u124 124) 128)⟩,⟨(R u71 Z368 71),Z1183,(R Z2270 u124 124),Z3666⟩,⟨Z593,Z1437,Z2439,Z3962⟩,⟨Z774,(R (R Z1787 u3 3) u33 33),Z2806,Z4071⟩⟩,⟨⟨Z157,Z1019,(R u57 Z2070 57),Z3372⟩,⟨Z447,Z1203,(R (R Z2325 u105 105) u125 125),Z3753⟩,⟨(R (R Z647 u69 69) u73 73),Z1534,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3984⟩,⟨Z806,Z1848,Z2859,Z4122⟩⟩,⟨⟨(R Z270 u5 5),Z1064,(R (R Z2164 u105 105) u122 122),Z3445⟩,⟨Z479,Z1233,Z2366,Z3900⟩,⟨Z687,(R u31 Z1557 31),(R (R Z2694 u114 114) u124 124),Z4009⟩,⟨(R u50 Z868 50),(R u101 Z1896 101),(R u57 Z2928 57),(R Z4145 u62 62)⟩⟩,⟨⟨(R u71 Z331 71),Z1124,(R (R Z2217 u105 105) u123 123),Z3550⟩,⟨(R (R Z540 u73 73) u91 91),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2388,Z3940⟩,⟨(R u71 Z736 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u50 Z2754 50),Z4033⟩,⟨Z892,(R u101 Z1936 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z892⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z973,Z2028,Z3320⟩,⟨(R u1 Z392 1),Z1189,Z2276,Z3690⟩,⟨Z597,Z1447,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3969⟩,⟨Z778,(R Z1813 u97 97),Z2811,(R Z4077 u62 62)⟩⟩,⟨⟨Z161,Z1023,(R u57 Z2083 57),Z3384⟩,⟨Z453,Z1210,Z2336,Z3816⟩,⟨Z659,Z1538,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3991⟩,⟨(R u1 Z819 1),Z1867,Z2875,(R Z4128 u62 62)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1076,(R (R Z2168 u105 105) u122 122),Z3491⟩,⟨(R (R Z488 u66 66) u73 73),(R u57 Z1245 57),Z2371,Z3910⟩,⟨Z701,(R u31 Z1562 31),(R u37 Z2703 37),(R Z4015 u62 62)⟩,⟨Z875,(R u37 Z1906 37),(R u57 Z3118 57),(R Z4151 u62 62)⟩⟩,⟨⟨(R u7 Z335 7),(R u7 Z1135 7),(R Z2221 u123 123),Z3610⟩,⟨Z548,(R (R Z1336 u89 89) u122 122),Z2404,Z3945⟩,⟨Z758,(R u50 Z1724 50),(R u50 Z2766 50),Z4055⟩,⟨Z917,(R u101 Z1940 101),(R u128 Z3294 128),Z917⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z992 u28 28) u52 52) u148 148),Z2034,Z3324⟩,⟨(R u1 Z402 1),Z1195,(R u37 Z2287 37),Z3703⟩,⟨Z602,(R (R Z1497 u95 95) u125 125),(R u128 Z2477 128),Z3973⟩,⟨Z790,Z1819,Z2824,Z4109⟩⟩,⟨⟨Z184,(R Z1047 u5 5),Z2126,Z3390⟩,⟨Z457,Z1219,Z2347,Z3824⟩,⟨(R Z674 u142 142),Z1542,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R Z3997 u62 62)⟩,⟨(R u65 Z840 65),(R u37 Z1875 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4133⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1097 u30 30) u150 150),Z2185,Z3505⟩,⟨Z497,(R u57 Z1253 57),Z2375,Z3922⟩,⟨(R u7 Z710 7),(R u31 (R u27 Z1566 27) 31),(R u37 Z2716 37),Z4022⟩,⟨(R u50 Z879 50),(R u37 Z1910 37),(R u128 Z3198 128),Z4161⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1145 7),Z2253,Z3635⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1340 u122 122),Z2414,Z3952⟩,⟨Z764,(R u50 Z1732 50),Z2781,Z4060⟩,⟨(R u27 Z922 27),(R u37 (R u7 Z1962 7) 37),(R u128 Z3304 128),(R u27 Z922 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z940 u3 3),(R u101 (R u71 Z1997 71) 101),(R u128 (R Z3312 u124 124) 128)⟩,⟨(R Z360 u136 136),(R u71 Z1167 71),Z2262,Z3661⟩,⟨Z588,Z1431,Z2433,Z3959⟩,⟨Z771,(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2800 u114 114),Z4068⟩⟩,⟨⟨Z141,Z1011,Z2059,Z3352⟩,⟨Z443,Z1200,(R u101 Z2304 101),Z3746⟩,⟨(R Z625 u5 5),Z1531,(R u121 (R u113 Z2532 113) 121),Z3980⟩,⟨Z800,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2843,Z4117⟩⟩,⟨⟨Z264,Z1056,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3427⟩,⟨Z462,Z1225,Z2361,Z3870⟩,⟨Z679,(R u31 (R u27 Z1554 27) 31),Z2680,Z4005⟩,⟨Z864,(R u101 Z1891 101),Z2908,Z4140⟩⟩,⟨⟨(R u71 Z327 71),Z1112,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3545⟩,⟨(R u27 Z512 27),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2383,(R Z3936 u62 62)⟩,⟨(R u7 Z723 7),(R u31 Z1577 31),(R u101 Z2742 101),Z4029⟩,⟨(R u50 Z884 50),(R Z1931 u166 166),(R u31 Z3226 31),(R u50 Z884 50)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z969 u91 91),Z2022,Z3317⟩,⟨(R u71 Z369 71),Z1184,(R Z2272 u124 124),Z3668⟩,⟨Z594,(R (R Z1442 u91 91) u124 124),Z2450,Z3964⟩,⟨Z775,(R (R Z1788 u3 3) u33 33),Z2807,Z4072⟩⟩,⟨⟨Z158,Z1020,(R u57 Z2074 57),Z3373⟩,⟨Z450,Z1205,Z2329,Z3754⟩,⟨(R (R Z651 u69 69) u73 73),Z1535,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3987⟩,⟨Z808,Z1858,Z2862,Z4123⟩⟩,⟨⟨Z287,Z1067,(R Z2165 u105 105),Z3446⟩,⟨Z482,(R u57 (R u27 Z1239 27) 57),Z2367,Z3902⟩,⟨Z694,(R u31 (R u27 Z1558 27) 31),(R (R Z2695 u114 114) u124 124),Z4010⟩,⟨Z869,(R u101 Z1901 101),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4146⟩⟩,⟨⟨(R u71 Z332 71),Z1126,(R Z2218 u105 105),Z3551⟩,⟨(R (R Z545 u73 73) u91 91),Z1326,Z2389,Z3941⟩,⟨(R u71 Z742 71),(R u128 Z1645 128),Z2757,Z4050⟩,⟨Z895,(R u101 Z1937 101),(R (R (R Z3263 u95 95) u123 123) u125 125),Z895⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z976,Z2029,Z3321⟩,⟨(R u1 Z396 1),Z1191,(R u37 Z2278 37),Z3691⟩,⟨Z598,(R (R Z1472 u30 30) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3970⟩,⟨Z779,(R Z1814 u97 97),Z2813,Z4078⟩⟩,⟨⟨(R Z162 u3 3),Z1028,(R Z2086 u33 33),Z3385⟩,⟨Z454,Z1213,Z2340,Z3820⟩,⟨Z661,Z1539,Z2594,Z3992⟩,⟨(R u1 Z823 1),Z1868,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4129 u62 62)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1077,(R Z2169 u122 122),Z3495⟩,⟨Z493,(R u57 (R u27 Z1248 27) 57),Z2372,Z3916⟩,⟨Z702,(R u31 Z1563 31),(R u37 Z2708 37),Z4016⟩,⟨Z876,(R u37 Z1907 37),(R u57 Z3123 57),Z4152⟩⟩,⟨⟨(R u7 Z336 7),(R u31 (R u7 Z1137 7) 31),(R (R Z2222 u105 105) u123 123),Z3613⟩,⟨Z551,(R (R Z1337 u89 89) u122 122),Z2406,Z3948⟩,⟨Z759,(R u50 Z1726 50),Z2769,Z4056⟩,⟨Z918,(R u101 Z1941 101),(R u128 Z3298 128),Z918⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z994 u28 28) u52 52) u148 148),Z2035,Z3325⟩,⟨(R u1 Z405 1),Z1196,(R u37 Z2290 37),Z3706⟩,⟨Z605,(R (R Z1498 u89 89) u125 125),(R u128 Z2480 128),Z3975⟩,⟨Z795,Z1822,Z2829,Z4110⟩⟩,⟨⟨Z186,(R Z1049 u5 5),Z2135,Z3412⟩,⟨Z458,Z1220,Z2351,Z3825⟩,⟨(R (R Z675 u30 30) u142 142),Z1543,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3998⟩,⟨(R u65 Z843 65),(R u37 Z1876 37),(R u128 Z2887 128),Z4135⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z1098 u30 30) u150 150),Z2188,Z3506⟩,⟨(R u27 Z499 27),(R u57 Z1254 57),Z2376,Z3924⟩,⟨(R u31 (R u7 Z713 7) 31),(R u31 Z1568 31),(R (R Z2722 u49 49) u181 181),Z4024⟩,⟨(R u50 Z880 50),(R u37 Z1911 37),(R u128 Z3199 128),(R Z4163 u62 62)⟩⟩,⟨⟨(R u7 Z341 7),(R u31 (R u7 Z1146 7) 31),Z2254,Z3639⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u31 (R u27 Z1352 27) 31),Z2418,Z3953⟩,⟨Z765,(R Z1734 u33 33),Z2788,Z4061⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),(R u128 Z3305 128),Z924⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z944,(R u101 (R u71 Z1999 71) 101),(R u128 (R Z3313 u124 124) 128)⟩,⟨(R u71 Z364 71),(R u71 Z1171 71),Z2264,Z3663⟩,⟨Z590,Z1432,Z2435,Z3960⟩,⟨Z772,Z1765,(R Z2802 u114 114),Z4069⟩⟩,⟨⟨Z155,Z1017,Z2061,Z3353⟩,⟨Z444,Z1201,(R u101 Z2311 101),Z3749⟩,⟨Z628,Z1532,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3981⟩,⟨Z801,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2855,Z4118⟩⟩,⟨⟨Z267,Z1058,Z2154,Z3430⟩,⟨Z464,Z1226,Z2362,Z3896⟩,⟨Z682,(R u31 Z1555 31),Z2683,Z4007⟩,⟨Z865,(R u101 Z1892 101),(R u57 Z2924 57),Z4142⟩⟩,⟨⟨(R u71 Z328 71),Z1121,Z2203,Z3546⟩,⟨(R Z515 u3 3),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2385,Z3938⟩,⟨(R u31 (R u7 Z725 7) 31),Z1606,(R u113 (R u101 Z2745 101) 113),Z4030⟩,⟨Z885,(R u101 Z1933 101),(R u31 Z3227 31),Z885⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z970,Z2025,Z3318⟩,⟨Z386,Z1186,(R Z2274 u124 124),Z3670⟩,⟨Z595,(R (R Z1444 u91 91) u124 124),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3965⟩,⟨Z776,(R (R Z1791 u3 3) u33 33),Z2808,Z4074⟩⟩,⟨⟨Z159,Z1021,(R u57 Z2076 57),Z3375⟩,⟨Z451,Z1206,Z2330,Z3756⟩,⟨Z652,Z1536,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3989⟩,⟨Z811,Z1865,Z2863,Z4124⟩⟩,⟨⟨Z288,(R Z1072 u69 69),(R (R Z2166 u105 105) u122 122),Z3469⟩,⟨Z485,(R u57 Z1242 57),Z2368,Z3904⟩,⟨Z696,(R u31 (R u27 Z1559 27) 31),(R (R Z2699 u114 114) u124 124),Z4012⟩,⟨(R u50 Z871 50),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3116 57),Z4148⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1127,(R (R Z2219 u105 105) u123 123),Z3608⟩,⟨Z546,Z1328,Z2392,Z3942⟩,⟨(R u71 Z746 71),(R Z1653 u95 95),(R u50 Z2760 50),Z4053⟩,⟨Z901,(R u101 Z1938 101),(R u128 Z3292 128),Z901⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z982,Z2031,Z3322⟩,⟨(R u1 Z398 1),Z1193,(R u37 Z2281 37),Z3696⟩,⟨Z599,(R (R (R Z1495 u89 89) u95 95) u125 125),(R u128 Z2464 128),Z3971⟩,⟨Z780,(R Z1817 u97 97),Z2815,Z4104⟩⟩,⟨⟨(R Z163 u3 3),(R Z1044 u5 5),Z2117,Z3386⟩,⟨Z455,Z1215,Z2342,Z3821⟩,⟨Z665,Z1540,Z2613,Z3994⟩,⟨(R u1 Z828 1),Z1869,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4130⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1088,Z2170,Z3500⟩,⟨Z494,(R u57 (R u27 Z1250 27) 57),Z2373,Z3919⟩,⟨Z703,(R u31 (R u27 Z1564 27) 31),(R u37 Z2710 37),Z4018⟩,⟨(R u50 Z877 50),(R u37 Z1908 37),(R u57 Z3124 57),Z4158⟩⟩,⟨⟨(R u7 Z338 7),(R u7 Z1139 7),Z2250,Z3632⟩,⟨Z557,(R (R Z1338 u89 89) u122 122),Z2408,Z3950⟩,⟨Z761,(R u50 Z1728 50),(R u50 Z2772 50),Z4057⟩,⟨(R u27 Z919 27),Z1957,(R u128 Z3299 128),(R u27 Z919 27)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z995 u28 28) u52 52) u148 148),Z2050,Z3327⟩,⟨(R Z410 u137 137),Z1197,(R u37 Z2291 37),Z3742⟩,⟨Z609,Z1527,Z2483,Z3976⟩,⟨Z796,Z1825,Z2830,(R Z4112 u62 62)⟩⟩,⟨⟨Z187,Z1051,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3417⟩,⟨Z459,Z1221,(R Z2353 u62 62),Z3854⟩,⟨(R (R Z676 u30 30) u142 142),Z1544,Z2639,Z3999⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1885 37),(R u128 Z2896 128),Z4136⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1100 u30 30) u150 150),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3519⟩,⟨Z500,Z1288,Z2377,Z3926⟩,⟨(R u31 (R u7 Z719 7) 31),(R u31 Z1569 31),(R u101 Z2729 101),Z4025⟩,⟨Z881,(R u37 Z1913 37),(R u128 Z3200 128),Z4164⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1148 7),Z2256,Z3644⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u31 (R u27 Z1353 27) 31),Z2420,Z3955⟩,⟨Z768,Z1749,Z2793,(R Z4063 u62 62)⟩,⟨(R u27 Z926 27),(R u37 (R u7 Z1973 7) 37),(R u128 Z3306 128),(R u27 Z926 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292802 ok2292802)
