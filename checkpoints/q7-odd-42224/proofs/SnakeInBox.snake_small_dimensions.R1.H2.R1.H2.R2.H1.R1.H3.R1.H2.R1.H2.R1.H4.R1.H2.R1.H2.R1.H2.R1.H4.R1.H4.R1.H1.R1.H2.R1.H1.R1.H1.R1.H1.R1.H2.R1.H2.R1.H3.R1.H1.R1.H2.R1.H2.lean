import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14362869846) (lf 286739) (lf 286739)) (lf 3825606693) (lf 65426780905495) (lf 3178765)) (node (lf 1433745) (lf 3691421747) (lf 193522637193248) (lf 3375433)) (node (lf 1261038684137005078) (lf 33539064504349) (lf 7315497005) (lf 3375485)) (node (lf 18143888220177) (lf 125907840311429) (lf 8389615707) (lf 12886179868))) (node (node (node (lf 9463472261) (lf 2031811) (lf 9463472261) (lf 9463472261)) (lf 129205167022243) (lf 1794139) (lf 3473689)) (node (lf 10805715081) (lf 12550824083) (lf 1603340847750594628) (lf 3539285)) (node (lf 50031738724379) (lf 69823216705583) (lf 7449927727) (lf 10470088732)) (node (lf 11476967587) (lf 1695949) (lf 68726792364093) (lf 11543371820))) (node (node (node (lf 1237127) (lf 17047347326) (lf 1237127) (lf 1237127)) (lf 130303739076749) (lf 8389369947) (lf 3408169)) (node (lf 99516339626131) (lf 93694038668630720082395158) (lf 13208400242012120989734) (lf 3514795)) (node (lf 121506840682651) (lf 105015911309471) (lf 202318730330160) (lf 14362001415)) (node (lf 55528894341157) (lf 15906513101) (lf 115457138711704186634747966) (lf 125356405981236))) (node (node (lf 24740957888517) (lf 12819226791) (lf 1826911) (lf 3408183)) (node (lf 47832447049751) (lf 1531963) (lf 109412288176133265261609002) (lf 3244399)) (node (lf 6375858207) (lf 565315) (lf 1859763) (lf 102264782405656)) (node (lf 3691307043) (lf 14027440332) (lf 3195139) (lf 139650191573046)))) (node (node (node (node (lf 1335429) (lf 16913006716) (lf 1335429) (lf 1335429)) (lf 1333096278577676296) (lf 122610110882003) (lf 3244303)) (node (lf 1433759) (lf 3959873587) (lf 7181475939) (lf 3490121)) (node (lf 88520954929301) (lf 68723570860061) (lf 130307900350637) (lf 3473789)) (node (lf 10625473221738958618640) (lf 6912925767) (lf 8523833403) (lf 117658213859356))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (lf 59927477755949) (lf 14967087323) (lf 3244315)) (node (lf 1204243) (lf 1387141674337476658) (lf 130307766132963) (lf 3473751)) (node (lf 102815008792731) (lf 11732696719070832476190) (lf 140203773452463) (lf 12080701492)) (node (lf 15235080355) (lf 1794255) (lf 14020088513050138345532) (lf 126455380754476))) (node (node (node (lf 1677795333) (lf 138552827412566) (lf 1677795333) (lf 1677795333)) (lf 1062944631225090188) (lf 1024093) (lf 3522857)) (node (lf 99516339626117) (lf 93696104730989123407757334) (lf 128108608413863) (lf 3424613)) (node (lf 720662262378037388) (lf 140200551833775) (lf 974899) (lf 15435874311)) (node (lf 125905692565667) (lf 15906611405) (lf 140204578824383) (lf 139650057355316))) (node (node (lf 95117487743109) (lf 1450033) (lf 6376054815) (lf 3522871)) (node (lf 100615985504407) (lf 94905178124557991190806554) (lf 16846282987) (lf 3441009)) (node (lf 12819112095) (lf 1614019) (lf 8523800663) (lf 10201194520)) (node (lf 6912663591) (lf 679955) (lf 3293443) (lf 12482895930)))) (node (node (node (node (lf 1335443) (lf 1695939) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 999917878962176198) (lf 3457297)) (node (lf 1187857) (lf 12282405043) (lf 15504023779) (lf 3244363)) (node (lf 119307817394325) (lf 68723570745373) (lf 130307497500845) (lf 3383707)) (node (lf 88521223381137) (lf 22012280900) (lf 16980599003) (lf 138548935098396))) (node (node (node (lf 13221798021) (lf 15302516836) (lf 13221798021) (lf 13221798021)) (lf 90673421184014633310388236) (lf 14967070931) (lf 3178785)) (node (lf 10403094675) (lf 99517816152213) (lf 1062977070778040484) (lf 3244383)) (node (lf 120409073868947) (lf 106115691405471) (lf 1144045712428351662) (lf 12483354682)) (node (lf 3557072931) (lf 1925339) (lf 16980590812) (lf 100067638165556))) (node (node (node (lf 139273) (lf 138553766936676) (lf 139273) (lf 139273)) (lf 7449485359) (lf 8389369885) (lf 3457325)) (node (lf 810733704834072708) (lf 104465887019158) (lf 1044962122311188646) (lf 3359079)) (node (lf 1302559) (lf 9371806279240076607646) (lf 811091) (lf 16912449543)) (node (lf 125905692565637) (lf 1695823) (lf 140203706269886) (lf 13087719478))) (node (node (lf 95118293049477) (lf 3288702993) (lf 140202699612319) (lf 3277117)) (node (lf 118209782210711) (lf 102816351084699) (lf 7315742821) (lf 3539313)) (node (lf 14966579355) (lf 1613893) (lf 7986667575) (lf 126454038577176)) (node (lf 127005338427555) (lf 14430134419) (lf 3416479) (lf 126456320278586)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 999917328870719638) (lf 3326231)) (node (lf 3288604689) (lf 12550856883) (lf 15504007331) (lf 3391829)) (node (lf 972865490711134344) (lf 1564735) (lf 7449960551) (lf 3539327)) (node (lf 725166411895472272) (lf 647245) (lf 17114816699) (lf 102266124582956))) (node (node (node (lf 188423) (lf 2031823) (lf 188423) (lf 188423)) (lf 97318390292621) (lf 1810525) (lf 3457315)) (node (lf 14161240211) (lf 99517749035156) (lf 1892455) (lf 3408225)) (node (lf 10478164998020239958042) (lf 140200686117047) (lf 202318730346604) (lf 1597575)) (node (lf 6778363941) (lf 7315497029) (lf 70927023726655) (lf 13087703092))) (node (node (node (lf 1155085) (lf 139653412798566) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 138553297944780) (lf 3473717)) (node (lf 30238247673875) (lf 3825655861) (lf 15638249700) (lf 3506535)) (node (lf 2080595991) (lf 12953567392) (lf 2056419) (lf 85772107743256)) (node (lf 1026915284114751620) (lf 1712335) (lf 1056895) (lf 125356540198966))) (node (node (lf 647215) (lf 106114751783085) (lf 6376103969) (lf 3547567)) (node (lf 7896026205551422750854) (lf 1126004372998078618) (lf 7315693645) (lf 3252619)) (node (lf 8191210140627843104918) (lf 6778560517) (lf 16712007896) (lf 94568469331996)) (node (lf 1035923583015338118) (lf 22817767506) (lf 3490053) (lf 1572931))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302393956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3825508361) (lf 12618104422856248672326) (lf 3244301)) (node (lf 1695889) (lf 3959857203) (lf 193522637176864) (lf 3408201)) (node (lf 1261038683667218440) (lf 68723570860085) (lf 68726792429613) (lf 3391869)) (node (lf 2214830105) (lf 125358017388738) (lf 8389615675) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 16912449603) (lf 10000343173) (lf 10000343173)) (lf 1053937981860438178) (lf 6376104027) (lf 3490073)) (node (lf 11879456905) (lf 6863008549520194945170) (lf 1603340847750594596) (lf 3359063)) (node (lf 10404224882845128286226) (lf 69823216705567) (lf 8523735087) (lf 11543085063)) (node (lf 12013838499) (lf 1679555) (lf 14020102025499227553884) (lf 13892943916))) (node (node (node (lf 1368199) (lf 125358687682646) (lf 1368199) (lf 1368199)) (lf 792728653582860428) (lf 6241869853) (lf 3424553)) (node (lf 86321931657349) (lf 93696104730989123407855654) (lf 131407277777123) (lf 3539297)) (node (lf 86322065875085) (lf 140200551866551) (lf 1007735) (lf 14362402902)) (node (lf 55528894275589) (lf 14832738501) (lf 115457138711704186634616894) (lf 126455917625396))) (node (node (lf 42334217674757) (lf 16040452263) (lf 6376087639) (lf 3424567)) (node (lf 84023517438318590189256710) (lf 94905178124558541550665770) (lf 16040960235) (lf 3285391)) (node (lf 86441664369572614550798358) (lf 581699) (lf 1728691) (lf 12886147096)) (node (lf 6912532515) (lf 1728595) (lf 3227907) (lf 12886425658)))) (node (node (node (node (lf 1597573) (lf 17047224446) (lf 1597573) (lf 1597573)) (lf 1333096279248781320) (lf 119311441748119) (lf 3260687)) (node (lf 1695903) (lf 3691405347) (lf 6778806307) (lf 3539273)) (node (lf 119307280507029) (lf 33538661785629) (lf 139104127639725) (lf 3506557)) (node (lf 88521357631641) (lf 98531217821735768159698950) (lf 8255135803) (lf 125354795368476))) (node (node (node (lf 13221601413) (lf 14362001487) (lf 13221601413) (lf 13221601413)) (lf 59926403915789) (lf 14832853203) (lf 3277083)) (node (lf 1812127763) (lf 1387139475112869924) (lf 128108474425509) (lf 3490135)) (node (lf 102814874558611) (lf 11732696719070564040734) (lf 1144045712696983758) (lf 12214255623)) (node (lf 8338730055520019054755) (lf 1925327) (lf 14020102025498287898684) (lf 16644407340))) (node (node (node (lf 73733) (lf 139652339056726) (lf 73733) (lf 73733)) (lf 1062946280693858444) (lf 761885) (lf 3309867)) (node (lf 702645114753925252) (lf 93696104730988573316399126) (lf 131407143297191) (lf 3457381)) (node (lf 990879889489084564) (lf 140200551833759) (lf 1007715) (lf 15436144742)) (node (lf 125906229436579) (lf 14832738445) (lf 140204511707358) (lf 102266795671606))) (node (node (lf 95118293082253) (lf 3288719405) (lf 8523603999) (lf 3359035)) (node (lf 118208171548823) (lf 105015911276715) (lf 16040943787) (lf 3457393)) (node (lf 14966595743) (lf 1630403) (lf 8523800631) (lf 13892780056)) (node (lf 56628540137507) (lf 6107619411) (lf 3326211) (lf 13893058618)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 999917878962176150) (lf 3490067)) (node (lf 1140957193) (lf 12550840499) (lf 15772459235) (lf 3342667)) (node (lf 720660063086346376) (lf 11658617006051033448476) (lf 139104127393965) (lf 3408255)) (node (lf 106113677893785) (lf 180324605132808) (lf 16980598971) (lf 139648446742556))) (node (node (node (lf 7231862348606289805445) (lf 15435874383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 90673421238057828838834188) (lf 14967070875) (lf 3211553)) (node (lf 14161191059) (lf 12148162724) (lf 1044961022799544484) (lf 3318163)) (node (lf 981871590655615122) (lf 140200686117051) (lf 8657952877) (lf 1572871)) (node (lf 6778298403) (lf 1053962173398220994) (lf 139105000063196) (lf 102266661453876))) (node (node (node (lf 204809) (lf 139653278580836) (lf 204809) (lf 204809)) (lf 7449468971) (lf 68725718491165) (lf 3375413)) (node (lf 810733705035423876) (lf 100617260679318) (lf 1071984270166769830) (lf 3408231)) (node (lf 2214846487) (lf 106115691323553) (lf 811059) (lf 16912539772)) (node (lf 125906229436549) (lf 647239) (lf 1148555359906676926) (lf 12214460470))) (node (node (lf 112711552966797) (lf 401453) (lf 140202699579551) (lf 3277119)) (node (lf 6715326495144419672198) (lf 138001260044443) (lf 8389501035) (lf 3359091)) (node (lf 12819095703) (lf 630853) (lf 16712007896) (lf 16644243480)) (node (lf 127005875298467) (lf 14698569875) (lf 3424517) (lf 16644522042)))) (node (node (node (node (lf 872488965) (lf 15435874371) (lf 872488965) (lf 872488965)) (lf 102815948431523) (lf 136903762043033) (lf 3375385)) (node (lf 10035244966473436856328) (lf 12282388643) (lf 15772442787) (lf 3424597)) (node (lf 1269787) (lf 34638576148527) (lf 8523735147) (lf 10200743943)) (node (lf 6644080675) (lf 745551) (lf 16846250171) (lf 12886310956))) (node (node (node (lf 319495) (lf 16912449615) (lf 319495) (lf 319495)) (lf 130303739125925) (lf 761947) (lf 3178789)) (node (lf 7748434236364146507923) (lf 12148048020) (lf 13208400242012121219142) (lf 3440993)) (node (lf 10478164998020239958028) (lf 140200686117039) (lf 1657395038999380016) (lf 1695751)) (node (lf 3557072901) (lf 5167947789) (lf 69826975227999) (lf 12080242740))) (node (node (node (lf 24740152582149) (lf 16913465468) (lf 24740152582149) (lf 24740152582149)) (lf 11745452199) (lf 121510666272924) (lf 3506485)) (node (lf 30238650343447) (lf 31339772813337) (lf 16644907238) (lf 3539303)) (node (lf 6375596059) (lf 106115624206496) (lf 2056403) (lf 94568200896536)) (node (lf 1026919682631049348) (lf 1695943) (lf 1056893) (lf 126456051843126))) (node (node (lf 9961593105864873607174) (lf 106114751766673) (lf 193522637193308) (lf 3211591)) (node (lf 1253401) (lf 1126004372998013082) (lf 7315693613) (lf 3449251)) (node (lf 1318945) (lf 6778626117) (lf 2056315) (lf 98966515908636)) (node (lf 2617548809) (lf 22817685572) (lf 3514795) (lf 1597632))))) (node (node (node (node (node (lf 1106053) (lf 15436611686) (lf 1106053) (lf 1106053)) (lf 1333096279248781348) (lf 12618104422856248672278) (lf 3162383)) (node (lf 1302663) (lf 3557187619) (lf 1859683) (lf 3424585)) (node (lf 10330428900450345598984) (lf 33539064438813) (lf 59930162339885) (lf 3416479)) (node (lf 2214830097) (lf 112163408068740) (lf 8523833451) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 16913031292) (lf 11074084997) (lf 11074084997)) (lf 1053944579064422562) (lf 6376087579) (lf 3522841)) (node (lf 11879587985) (lf 1482805) (lf 1603336999258325028) (lf 3408215)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 110621361574202983892762670) (lf 11543830572)) (node (lf 15235063971) (lf 1794253) (lf 14020102025499227553852) (lf 117659287601196))) (node (node (node (lf 1630343) (lf 126458199326806) (lf 1630343) (lf 1630343)) (lf 1062946280693907620) (lf 68725718605853) (lf 3457321)) (node (lf 99516339658901) (lf 93696104730989123407855638) (lf 131407277777095) (lf 3375461)) (node (lf 121506572230805) (lf 140200551866543) (lf 974947) (lf 15301640199)) (node (lf 88255274414894044026257412) (lf 15906480325) (lf 115457138711704186097745982) (lf 16644472884))) (node (node (lf 42334217805837) (lf 16040583343) (lf 8523604059) (lf 3473719)) (node (lf 84023517546408279781031942) (lf 94905178124558541550665754) (lf 15906726115) (lf 3375473)) (node (lf 10805829787) (lf 680003) (lf 137454121795762) (lf 10201096216)) (node (lf 3691372583) (lf 712787) (lf 3252619) (lf 12482797626)))) (node (node (node (node (lf 1204359) (lf 1695811) (lf 1204359) (lf 1204359)) (lf 1333096279248764936) (lf 122610110881943) (lf 3293455)) (node (lf 1695919) (lf 3691405331) (lf 7181492323) (lf 3162443)) (node (lf 119307817394327) (lf 68723570810925) (lf 139104127590605) (lf 3539325)) (node (lf 106113677910173) (lf 963883583311200390) (lf 17114833147) (lf 126454307012636))) (node (node (node (lf 11074183301) (lf 14362992726) (lf 11074183301) (lf 11074183301)) (lf 90671650296583557193433100) (lf 16846135515) (lf 3391773)) (node (lf 10109185075051814371347) (lf 1387141674136125476) (lf 130307766132901) (lf 3539287)) (node (lf 120409073885339) (lf 106115691405495) (lf 1076488969238724782) (lf 12214919222)) (node (lf 1351717) (lf 1794243) (lf 139105000063196) (lf 138550008840236))) (node (node (node (lf 1677860873) (lf 126459138850916) (lf 1677860873) (lf 1677860873)) (lf 3288719399) (lf 8389369885) (lf 3391789)) (node (lf 810733705035423890) (lf 105015642841239) (lf 1071984270166999238) (lf 3506533)) (node (lf 990879889489084556) (lf 9371810785588751483038) (lf 1007699) (lf 2031623)) (node (lf 99517413499013) (lf 15906480269) (lf 140204511707326) (lf 12886392886))) (node (node (lf 112710479126669) (lf 3288719405) (lf 105785658223678075989245982) (lf 3391803)) (node (lf 118209782161559) (lf 105015911211163) (lf 9224444023324234498218) (lf 3482023)) (node (lf 10671579287) (lf 1728707) (lf 7986798679) (lf 117657945423896)) (node (lf 56628540203047) (lf 5839151123) (lf 3350935) (lf 117660227125306)))) (node (node (node (node (lf 1597603) (lf 14362894422) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 972895731106496662) (lf 3211543)) (node (lf 2214731789) (lf 12148170915) (lf 15369789603) (lf 3440973)) (node (lf 972865490711134356) (lf 11658900734477227884572) (lf 1067481769849749676) (lf 3441023)) (node (lf 106113677893777) (lf 22012280840) (lf 17114816747) (lf 98967589650476))) (node (node (node (lf 1105927) (lf 15436734566) (lf 1105927) (lf 1105927)) (lf 90673421238059478307602444) (lf 14698569883) (lf 3277089)) (node (lf 10403111059) (lf 12148162708) (lf 1062975421309026468) (lf 3342687)) (node (lf 981886983952621714) (lf 106115691372719) (lf 7449976881) (lf 1572999)) (node (lf 3557138469) (lf 1679437) (lf 16980476124) (lf 12886376500))) (node (node (node (lf 84122371432581) (lf 16644882534) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 139103053766813) (lf 3391797)) (node (lf 1237015) (lf 104465886920854) (lf 1071983720075411622) (lf 3424615)) (node (lf 4228128799) (lf 106115624206496) (lf 679987) (lf 17046683655)) (node (lf 810742502000967812) (lf 778319) (lf 8658083965) (lf 13893025846))) (node (node (lf 647185) (lf 3288702993) (lf 1004422578034032798) (lf 3309887)) (node (lf 7895918115861830975622) (lf 855786745484361882) (lf 7315742765) (lf 3424627)) (node (lf 14966579351) (lf 827461) (lf 2040040) (lf 138548666662936)) (node (lf 127005875364007) (lf 981902380672499858) (lf 3449251) (lf 138550948364346)))) (node (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 129205167038635) (lf 14564376728) (lf 3408153)) (node (lf 10805715085) (lf 12282388627) (lf 8634112179769926238370) (lf 3473749)) (node (lf 32437673631771) (lf 34638576148511) (lf 7449960495) (lf 10201653272)) (node (lf 87650737709102135901454371) (lf 876623) (lf 16846119099) (lf 11543273516))) (node (node (node (lf 581639) (lf 16913129596) (lf 581639) (lf 581639)) (lf 97318390243469) (lf 8389369947) (lf 3227943)) (node (lf 86321931657363) (lf 1499191) (lf 13208400242012121219110) (lf 3473761)) (node (lf 88521223397525) (lf 140200686117023) (lf 202317522370608) (lf 1105999)) (node (lf 6778429477) (lf 12249124504285601103884) (lf 69826438225983) (lf 13893009460))) (node (node (node (lf 24740957921293) (lf 17047683198) (lf 24740957921293) (lf 24740957921293)) (lf 12819226795) (lf 138553297944732) (lf 3522869)) (node (lf 47832447000599) (lf 3825655833) (lf 7449960547) (lf 3457387)) (node (lf 4228112407) (lf 106115624206496) (lf 2056371) (lf 98966247473176)) (node (lf 1368103) (lf 1827023) (lf 3162371) (lf 16644489270))) (node (node (lf 1187975) (lf 97318457409680) (lf 193520355475488) (lf 3227975)) (node (lf 18143619768329) (lf 1126002723126591642) (lf 8389501005) (lf 3187075)) (node (lf 2214846493) (lf 5167947781) (lf 8523849851) (lf 100066027552796)) (node (lf 3288653833) (lf 22817767492) (lf 3547567) (lf 1572943))))) (node (node (node (node (node (lf 1204357) (lf 2031808) (lf 1204357) (lf 1204357)) (lf 1333091880531165192) (lf 12618104419007622332438) (lf 3211535)) (node (lf 1433735) (lf 3557187603) (lf 6913040483) (lf 3457353)) (node (lf 1261038684137005064) (lf 68723570860077) (lf 139104127639781) (lf 3441021)) (node (lf 2214797329) (lf 1630279) (lf 8523833435) (lf 13892812828))) (node (node (node (lf 10000375941) (lf 17046683715) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 104576584825608357357961242) (lf 3195163)) (node (lf 7674638256168252833928) (lf 11363464596172608782372) (lf 1603340847750348836) (lf 3424599)) (node (lf 10404369013426366930962) (lf 69823216672799) (lf 140203773485287) (lf 12080021511)) (node (lf 11476983971) (lf 1925325) (lf 14020102025499227422780) (lf 125355869110316))) (node (node (node (lf 1122313) (lf 16644751446) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 761933) (lf 3506473)) (node (lf 99516071190661) (lf 93696104703966975552176150) (lf 131407277777063) (lf 3391845)) (node (lf 121506840682645) (lf 140200551866527) (lf 974931) (lf 15301927012)) (node (lf 99517413499043) (lf 13758931085) (lf 115457138711701987074490430) (lf 138550545711156))) (node (node (lf 9887797112474236461060) (lf 8781505959783715651750) (lf 8523604055) (lf 3506487)) (node (lf 100615582834835) (lf 94905178115550791936065562) (lf 15906726059) (lf 3408241)) (node (lf 10805829783) (lf 811075) (lf 8523800679) (lf 13087473688)) (node (lf 6912598055) (lf 745555) (lf 3260675) (lf 13087752250)))) (node (node (node (node (lf 1335431) (lf 1597519) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 119311441649815) (lf 3326223)) (node (lf 927837191354318982) (lf 3959840803) (lf 6913024035) (lf 3195211)) (node (lf 119307280507017) (lf 68723570810909) (lf 139104127590573) (lf 3359103)) (node (lf 106113677910169) (lf 1035941177349128326) (lf 16980599019) (lf 16644276252))) (node (node (node (lf 13221666949) (lf 15301640271) (lf 13221666949) (lf 13221666949)) (lf 90673421238059478307651620) (lf 14832853147) (lf 3440927)) (node (lf 10134659219) (lf 1387141674337476644) (lf 1062977070778040516) (lf 3359067)) (node (lf 102815008776339) (lf 106115691405487) (lf 1144045712696787118) (lf 12482723847)) (node (lf 3020202019) (lf 1925315) (lf 16980590828) (lf 139649520484396))) (node (node (node (lf 1677860873) (lf 16644866148) (lf 1677860873) (lf 1677860873)) (lf 4228259887) (lf 8389369933) (lf 3440941)) (node (lf 810731505810817156) (lf 104465887019174) (lf 1071984270166999206) (lf 3539301)) (node (lf 990879889489035404) (lf 9371810785588483047582) (lf 1007667) (lf 2031751)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 140204511576254) (lf 12214362166))) (node (node (lf 112711552868493) (lf 401455) (lf 140202699612375) (lf 3178813)) (node (lf 118209782145171) (lf 138001528610987) (lf 1941613) (lf 3506545)) (node (lf 12819095707) (lf 1859779) (lf 7986798647) (lf 125354526933016)) (node (lf 88859811120685952352403462) (lf 14698602707) (lf 3391749) (lf 125356808634426)))) (node (node (node (node (lf 873787397950718084) (lf 15301640259) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 999917878962077846) (lf 3277079)) (node (lf 2214731785) (lf 12148170899) (lf 15772475619) (lf 3375445)) (node (lf 972861642219094152) (lf 11658900734476825231388) (lf 1957999) (lf 3506559)) (node (lf 106113677861009) (lf 22012264456) (lf 17114816731) (lf 100067101294636))) (node (node (node (lf 73735) (lf 2031695) (lf 73735) (lf 73735)) (lf 97318390292645) (lf 9224371956933029675162) (lf 3359011)) (node (lf 12013723795) (lf 99517749035156) (lf 1062977070777794724) (lf 3375457)) (node (lf 1286173) (lf 106115691372703) (lf 8657952817) (lf 1105987)) (node (lf 3020201989) (lf 6241755205) (lf 2089087) (lf 12080144436))) (node (node (node (lf 83572078723204) (lf 138553901154406) (lf 83572078723204) (lf 83572078723204)) (lf 12819243183) (lf 139103053652125) (lf 3424565)) (node (lf 17044108140563) (lf 855784546461073558) (lf 136904835916005) (lf 3457383)) (node (lf 6375612447) (lf 12953567408) (lf 13651140118577370775602) (lf 17046757502)) (node (lf 1026919682631049378) (lf 909391) (lf 8658083965) (lf 117659958689846))) (node (node (lf 647199) (lf 401425) (lf 1144036915530023070) (lf 3350935)) (node (lf 7896026202252887867526) (lf 1126004372998078634) (lf 8389501029) (lf 3539315)) (node (lf 14966841503) (lf 565253) (lf 2040024) (lf 139648178307096)) (node (lf 819750800901554310) (lf 186923151409220) (lf 3482023) (lf 139650460008506)))) (node (node (node (node (lf 9592613182895642705925) (lf 2031683) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 129205167055019) (lf 16644776088) (lf 3424537)) (node (lf 11879456909) (lf 12550824099) (lf 1876069) (lf 3490133)) (node (lf 32437539397651) (lf 69823216705591) (lf 8523735143) (lf 10469212167)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 2072701) (lf 13087637548))) (node (node (node (lf 1122439) (lf 17046683727) (lf 1122439) (lf 1122439)) (lf 130304007577765) (lf 6241869853) (lf 3375401)) (node (lf 99516071190675) (lf 34638441930775) (lf 13208400238163494748198) (lf 3490145)) (node (lf 88521223397517) (lf 105015911309487) (lf 202318730346544) (lf 1695879)) (node (lf 6778298373) (lf 14832771277) (lf 115457138711704186634747998) (lf 117659824472116))) (node (node (node (lf 42334217707533) (lf 139654889193596) (lf 42334217707533) (lf 42334217707533)) (lf 16040452267) (lf 138553297830044) (lf 3359031)) (node (lf 47832446984211) (lf 3825639449) (lf 7449960491) (lf 3539307)) (node (lf 6375596055) (lf 12953452704) (lf 1859795) (lf 100065759117336)) (node (lf 3154436131) (lf 1958095) (lf 3187075) (lf 138550679928886))) (node (node (lf 1302673) (lf 1466419) (lf 1585337443887579168) (lf 3342663)) (node (lf 1261025489527685128) (lf 33539064504365) (lf 8389500973) (lf 3219847)) (node (lf 2214846489) (lf 6778560517) (lf 8389615723) (lf 102265050841116)) (node (lf 3825524745) (lf 1761367) (lf 3383707) (lf 1695936))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x223234cc69907261c1434149a383ba0b4a4d0c2ab133f15541fc48ed88c21062322c8ed0c8926762d4892b07f1266e0ee820a933316944cbc8bd0a81265606e85710589264e1c484be932309ec13c808e931f1b2c25048fd8306120a365c8fd0d95187e30f86fb0d76120a312c6fb0c3d17f62fe86248c0f181c03d498d90d61a0a4b3c31906b92456058813491c305c409a45f78bee1912441c55d002202bc44182d304c20b4246bc17b11630c641ac48958aba0aca321c6fb0c8517ee0e782b8878f0f1c25a45f18b1a21742c685f110a617ec41488410eae16442ae855b0aea135c1c7857710160acc15a8895083a22c40e780af083211dc452c07f011205dc13e8356912b1574470486381de0b4a2f8c58d0be22172348c691073d218632286ed0c411bce45286988d3f129c32ac8e70c8117c61ba85fb0b1a20a43ab855d0aee0ad415981ad005a19542da843912f61a6434e85f10bee1a0c36584a709f60e5c3d78053120a218c3bb465586ea13bc25386c70d9617c42fb86830d3a0fec1f2884b08360e5c02987768bf716343e486550bf60b7c3bb45fb912a16343e4885d0b1e164c3fb8829108224544b382830836212c1f285fb10b215d426b885306ea06f42ffc90b07f517ee2c687c910ba195444a841b10960e241f2858f0b261fdc4148841122a259c141857b0bfe214c28688610f26112c1fc86990d3e17c42fd86830cb60e5410182ac8bff15b41c48375090e235c37985ff0d020e4244ac58d0aee217220ac0ed082919562c687c91052210448a865509de1434289889510a61ebc32c81c10bee1b2c4c4498b88f204024c4c375094d257e05a895e930f121c27d84a2930b12944c1c55107f519562c6858f0b261fdc4148841122a1f244b3865510a621843c982830552260632d86c10d3e25f24bfc37511c525f6225897b86ea0ff24bcc0ed05a119562c688290b1e210432a879310c321842da497186320b3a32ac58d0f92164c3fb828312e20a9c42e865b0bf61a7c32a85f10c3a112c1fc83e5109625d43bb8977883615da4bac18312dd25ce1b883fc92e316344148841122a15640d688d092df014c08348958b2616343fb82831052210448a858f0a1a144c4b38853112a1eba4b6c06d029925ae134835492d3064c2da83cd029d259e420882906020bfc3c987af10c2144c2da4965836e08324b1c073049525860f2831b0585257e0b681348c471b0431145f58cae19642fa85f70e0e1b2c2d4895d8a96128a4adc2ff0506225a4acc0ed05a5255e2b781e9058525560de84a691270d5c1af833d1125254e0f4820492a3145c28f878d09ae133a4a7c2f705ea16740b68132929b07a4104494b8ada147c233853f08061b94351c7110d45076e14c832d05f1075e0eb800903b5252618682a6928f02c421781328ce7182c3718672928b03a40474943910a1c02346c0a504b2023a2efc5df0d1a0e7a4a0c487094524fe37f85e0927b15f42d2493b85060c0c15689399122169249bc6fb0e0d24d61f284048b8f15541fd45c58b8e150c2e249338b120b8a498c5490a9e170a497c87b054d24b63e281bd109d24ae383869b8df61a6a494c56b063e0b12493c54f0b4d0d06490808f02520d0417c492184322482492c51f0a71248e2ac85b28d1f1a3c1cf4921867e0bda0bcc12902f1247e3e582ff0f2d24761a28347011d246e10d82fc91ef0cbc47b491988ce170a48bc5f111f124562c785910765244e19d833d011d24462ed84490905243e19682d0921b22841fd490b91420ab2484c2a1053e005a483c1c7057124160e382b28c5b1c143164903892212ca480c58d0b5923fe2c185a691fb1bb438448fb8672173247cc6b9090523de198808e91eb1b2c376869c91e70cd416a48f184ae23be0b4808e91db17dc32c46518dda1942475c541094e23a637388e78e0a1b1a472c5f50d75238e1f283fa91c30acc15a80bf1161189e30a86ff0c4d1936382864c91bf120c45fc8bf0d31237614b80bf0569236e28785ae91b30a4c15948d787ca155a364c6fb0d911f9e3f38731002d15ce26b857291ab16fc38786b691a712b415948d1896a0f0c2da48cf852e0ad2466c8850c7d232e18f85c28cbf197c388861a919301ec1cf86070dfe1a3a463c58d0b5d231626b85748d7f1b0435f48c388fe230638188bf8e0a1ae245ec8890dcd22ee38786e48dab1bec36a46698bfa19a245cc6c50e1f1c4438748b785220b4245ac5930ac91b4636884bc9167147c29d48b18396074c00b48af8e2a198e37d8662915b1c54455c6fb0d4d22a60f484bc8cbb17f432e48a78caa2296382861c91470ce42e748a1911e196a44fc4510b4d22763798556913715bc25e8553058d2266035824a8c1f19fc2f6c07b0bda183a44bc1b5054d22560e082a691270654047489190de1c1a447c5fb0d3d223614182a89117092c12381a1044922263828702910f1c4436848858e22197a441c01703f202bc1694881800e00440ec4139827604e4030811f023a21fe001807b0bc21bfc30345e58006178e2f285e290fb128c43dc65910f31bb4365487787de106243ac281055121ce382869890e3000c1cf85e30df21a42437c5f50cad21b62c185a490d71c1432a486985da091a433c7ef10cb0dd41fb43af875e005a431c0bf002d218622a8457076507b60f685210979) (q (ReplayFast.packedGroup 6 0x292e0c1844b05ba1ccc3fc87fd00a604e64ba861b0c3a1884442866b0c5a17dc09d805d146604e418d88149493005400986de948f084443f4a4583c226aa521c4ef0b692906081865f125128fe1bb83fc947b014c0814a3b84e6150251cc541146f190c3744a3593560794135820a946707840d782088c1f0f4c307838a945306e44c34a1389c614ba49dc4d70922220e25984b1078b0f141c248298b620d641af858d104b095c410c351103b01fc13e48198ad60b0a40ac28903ca0844161854305c520460b680b501f1203e03582428ff70cb41aa899101d228c23e8c21b143e00523dcc2a11426004a3cfc2810dfa0aa44358660886f167421b478585420a7c1d64767825a16740ed473f85320d0c39cc59905ed1c8613c827b0e2323dc047812905e904c6217859d02621c1614f82fc8dff06f43c546fd85020b1237dc281058504c62ce83ad02620a8417e413182620eb237cc0130dad07ae2b781ea8def003444146f58b0624ea376c5711451005e3a980168dc71c7437146df8e9e1b7a36ec72d0db91b5e39a86d68d831ca436046b38e861aca357c74b0d5d1aae39086aa8d2b1d1c34a468f8eae1a3a344c7250d111bae017838487671cfc1d946778e7a19da1b5c04506d50e361ed838c871f0f6c1c746878e7e1a1a1c5c3d306c60e2a1d9c7390765005600a83b28017002c1d9401380260eca00bc825002d1b8e3b380168dbf208400b46dd8fa2005a36bc7fb002d1b063dc80168d67205400b46af903a005a355c785002d1a5640c80168d1f20a400b46898f3e005a343c811002d19de4078016875b0eb400b436b86d6005a1b6c36d002d0e8e1d1801686d30da400b436f86de005a2f5c6770bd5186633b861880f71acc03d40038d66000a2f3c6e30bcd18f637c863c8cfb1be433e46798dfe1a3a2f0c6ff0bc117e637e85f88c9319e4324460d8df6183200fc6fb003d1a1637d86848bd31c142f4466d8e0a19b2056c6c1015917be36085ee8c731b0435546378d821a22304c6ed0c111816376860481371bb404d462f8dda1baa309c6ed0dad18463768686884f1c44213419d8e2206722abc6f70aad183637a855689c31b7c27046098dba1382213c6af084d0ef634a83bc833b18dc0ce46058c7206720b1c62f02c502b630980ac8137184404d407b8c1a01ea2fcc60500f517ce304807a803f17cc00f45ef8bf2007a2f4c5ef003d000e2f480028bcf179c00145eb8bd6000a0f5c37303d504e61828138929717644a54909875a24224e3c56d138d220e0098882935700e44d5434185320d024d9c367136525a622b896894630a6416841ed8ade07b2490c2991241241e14a890692530a2449441ef807607ba292c3d70a4911b61ea846c871700f41c540e580720392071c03901c51a361ef868c87c30a54482438586d20e121ecc3d907c103d602080f481f3010407c40f3808203ca0fcc04303f114b61ef852c83ef010c0fb447787ba11da1fac36d07e90e0e1b483828a570f7c295452f87be14ba298c3df0a6112761b7849c88eb0f7423a438d86d60e321c7c36b071d03de02080f680af00fc02b49d184be27424a3c145128d28be28f8487097928b64d785a694570ce41ae4a2987ca0374202460b8c1601ea49fc0e30c2b000c49f861493a711444e94285850e0a140dd85e48bc317840014225844a090a513c5390a82146c13b88c88cd71c4433548f1814a23c2512c5530945288e07782d0913b1c4444e4a2184360bda50fc59b05ed178e09280030bc618a2176c2ed048500060928001042d287607882d0943715742e7442d885a10a42e7499f933e0aa250cc3c90796091a50bc55d059d24de3f58936942b0a64509c59b043a0bda508c1bd0edd283e2cd84e30b99283618783030efd282e19985d08d8f1c1436384a68c6301ec0c486050dfa18c2040c08100fe0d424e9c30f13a528260f4851f0981281e2be85a68ce709bc13b8329865219cc03d460b8dc6182a502c2770a7d0bee2d181ad09de092a17ac2fb0aba0bd2501c1bd0f4d28061e4845893ff0a044ab4909885e27fc0a48071121127fe216842f05f127f63fb84670fd927ee199835a8da31c4436849f99226023c13c835a93ef0aac4fac645040927ce1f283f88caf15f432b49f1832611724f7c0d5080927b606a82d493d70cdc19a808e93d30f7c1ee87d5106a17444f3c31912ad2796140889693c7156c2e5434986920d2c04749e187ca20024efc545094527762d3854d07ed276e2a383f893b30f9420349d78762116222fc4910999117622f83a508b927562a485471381274e32b82a8926f1cc404746578cae24dc2d3441381aa118420949d189d6088a4e7c28306060ab24e6c3eb08c6100a4e5c57d0bae170a0c8c06b0322053a2eec6fd0bba000a4e4c0d90205271e1c489178722100c351868091cb03740c1840508fe1a9e47286a68e07245c38149c5932a197c08249c3910e18fa4e0c2a90d2722841fc439f8d260e7a4dfc293057126f60de820c92a7121c4a986550945229e08388a7055126ee14082c691df0b4c168826111dd26e64d8892b0b4d26de18188fe936b157c26a45a98a9e154c2d486cb094507ae1bb89b3097e12ec0f5851910e126ce246848f10e126c622483f8935f15341fc49ad850225224d5c0db01b221fa4d4c1bd134f0a0415549a58606) (ReplayFast.packedGroup 6 0x98c29743178ec21d7c48c8316948710742bb48ad8b7e22b420149198ec6294c3ad81b512321dbc4c6c37511d709cc27d88ea9233294c3ad88c50ee209cc48c87770be20ce42d685cd06ba141c4c5c2590a5924662c4851f116314fc372870f1162007a469c3750949192e21d8447073d0c5e3af875d0aea0a4432583170ede234c2da49038dde19b635f8482862f290c18b854111d22622325c27314de1d6a18bc1ad056504ee24886110c5e150429f84ef0a2e12bc2668371070e0e42031c5691231007e2b3851f0b81000600f88090eea1fd442d800100c6217c3fa877505120b7418b813b109215c406e82c703d2215c1be82ab037a214420e857286fb03741f286530cb61a8c311888f06f904ee32583190cda06b40da81bd0f5a21443a9883d06b609a413c899108e6173c2e885950a2e14b429f813b104b1a14374466d87fe1d441dec2dd055619642fb8053129a0ef2325c31705ba20ec4118751132a255c42b8053131a214426b8491077a06b40d881bb027612c4345863709de17f437785390a82016c081825113550ef616e82ab0cb6196431186370bee0b7402d805312de08241ca817f03ca183a18bc2dd0cc21994333886b0bee184431182ab035a06c40dd81bd062e21421bec6ed13160fe218bc2dd00b620ec411813b10ae014c0f482dd0206082c13789aa8277135c24884b306e2014c1cb413986ea2612000c8090f8e000442f8753107a0af41af835912260cf413d809f0f5a04e40a7814d0192030400b8135052a165c21a82b3034a1592000c7f50b6e202415e8001044e046e1af882506b1000618f85890ad61f1c14482dd10761d443d6800112ae215c462885100a6240c1cb86810d061844387887314f2170c23c897a80c70b7441d88230ea2046c330806310d6256a08dc31f0b1215ac14482dd12ae0b0c42b81dd00a62634428849109ae133c2688517070e17041ca86850e29018e14482dd063e1624536856b0cc2199c442866310d619b4439862314d61c54155805b0b8617040d881bb08d6119428d811b00c611e453a400185120b7418f858914da15ac33388850cc6188c535871500b6170c23585f900f6182c337864b0c560c5c000401f857a007c527813a81fb002c526401f81fa29cc316801f0ee5085e0058a48813720e404d401f824a290c00f412590721eac04dca5f14b1018e03d860b0c9618ac10b812505d1017e232846b1191016e0268187020d007e14482dd0b1229b42b588370e9a207c54088850e1e0b0c2e185c103c2119428d82dd1252036402d8a55036e007a02dc273009a061c08386210136017c02d8870803f0b7449480db14aa17b4024839f088e018c1be801f07792a063728a3a94ff014c1064a6b8d6e2a1a4dac9b50831046e16e8107020201344d540fd94d603f4539811a833b084c247819c8237046c316495184e2017411a411b950216242b5828905ba2a0c329870f0b860f5423088850df6077449480d5132a170432c88790ca217dc32d86bf0c6e19ac2da85b109de15642ad8a8505fe06d413982e514fe08d408d8059029a2a1c4a8878a950f060c5224a858f4a10641c38a409507256c15587a3037a16d42d887a70b1e164428686278016189a540c5890ad60b7414485b509de142c289850f14fa06f415586530cb2221438785f710f2170c1ea8a7f85ba129c1b0837f14aa013413b820c94fb16c42c8883114be0054009869494f709cc1064a7587d20fe24c6c1bd06ea0aac4c6839681fb03f4539c31f0c5903f653980fd057a20a2115c0150026002c36040fd94e618b43cd80fd0b121ccc16e828904e629b411540fd8b6203f42f84425802a004c00586d6845729d44ca895700a6109453c85f70c5e026c106822b0a8129e6310896e94eb199c311896e81fb0a2416e858914da15ac13987fd0ff21ccc0bf81870bda29d44ca89571252295430780fd036e0e541068a778c921a2a53ac2730ffa1fe433286630c5e1c542e185c108ca146c1cf85010a8129ce5378a718f7a16d42d88a5f0a16144c2c8801500261b02537c5b50b62157437c835f047e0aca37cc5b10b2216d4289850b0ffe297c00a86f8884b014c16e892901b6183c53740018b121984331866d0e2a0b9449985c30b82109426f800094df041c532839494db15ac0f28523058622bc2e04a6b857a1d8c4148a538ed6294a534c0c901821b7a527c7eb149d299e27d898892070dc41ba885109ae073c4814a658c221882527ca5f149d294e52f8a5294c70a5c06082b494c311841c384168007000c325821694bf16c42da858f0b22144c00546278026005434440ab8156049431380e294bb22144ab4a5b8306112c30f897494b316c42da858f0b22144c5244a5792ae23341024a55863e15ac14482dd125220541614a538b6216d42c785910a26294600a80130dc5293e2d885b50b1e16442898a4d802a004c3f34a4b802a004c3554a458896120a520c053072917a60308377009606dc2f4481583ca291209cc13b02720c1440a87908273290409d81390f21290609d8139102b20a43c0413b8fc620a43fa413982761d44411883b00a60b742258183027118b62f885b08277292c029818308960b74083861b0c3a188431288850cd618b443985f70d7604ec1fe847f00ba01841b083d505ba16c41ac85f1063228cc52088151355))) (q (ReplayFast.packedGroup 6 0x40a582c375094215441fb4b03883203cc0b98358960313fc139899895ff18e43334afd84de137445d853e91ab235423d4afb839e074c0e58af695f30ad415d8297052a073c0e9868889570a4426b8a49155a074c25580cb0dee159257bc77914c61a2256fc78d01922b7a570c77d01921b7234cc44915c2168a1b1c36306ca0d8434c83fa95eb0b743e64aef95b223045774af3852e0a5436f4af1830e2442577c18312212bae27b805306ea2baa576c31f051229644578994815b168c38387090e161a1431786bf072a150429c847b04de09dc28f80ac95d71124574c5a3072e1a143834a858522292415a802d038e2a12573c2df11192b9634d86c91307260c2504ae385120c7c4ab88af14990fce1f982970ac927b609089ec95c31c1c34d83fc95bf1e3406086ae913309ec44c4add86b20d7c13d891295b7054c0af847e95b3160c184889e92c30a244b04ad78512036c18e4ad58aa212fa0e2c5dd03892ace15982bb052e0a545594985839e0aca0dfc8e710e60dfc0df898495a70c0c3da4ad18512255a567c31f0b810ba618f82e8959b05fc06d810495970ce41684ac9889e13f42d14ac787aa11ea55bc2970db92aa61b2836107ed25ce1eb85388917122c55b45a189de16844b984b495432a8455488c892cb20bc40b87451191012602489648c770b0c40a82c4838b18ec0e24ac5892a12d218ec31d05892b0e41e80150016004c00b4a518b22163c3b5800b14a12b06138820c957f08244d1c0d5134506060268181020d2af60ee84bc9577163c2c8822a82c72ae44d5860708d605fc0b14ab9864e0c943034ab78366128a55ac0c1156703243f34a518ed6163c2c88a50830b06142414ab181820324371451d8bc21794303851d0d212abe44e82890f9d2ab614882b495070db41b785648887111c23d43b787f20edc1fd442787ce04842218a83084d2aae18c801e95530d941b083fa953b143c2d94a8387ce108c1fc49ed87ce10ec23284268c2b0f941f4861501c925460aa81570b8522761b283671139248e2c4846b12a113762c483210a46170218bc923096904960e682ba815b11ac307400180020494056885a827306f409c40ad8fbe0c5c4048775015a137442f896d86720d62459c655040d137626e8851118a22cc42b87910a3e240e0c1844b1205137626e805306ea259e1cb8683123f21cc473813891670a4452482b503a6072c06080168c7b0c6445b44dd835a292218bc7df0fea1f1c404877505be18f432d86590c4617dc18b885f06720d741348053041627b4081417582ea03d218bc63d0ca61c3c18b826906ba0c645268857118a137218bc3170c7b0b7c3a9883d12b61be43d644dd89ba21422abc967003d137614182df11650c5e14182df1076208c3a886530cb6196432e870f0c4618dc447862f00b60c5c029896f072a2a744b6867f07150c5e537858907ca15a452c846707f2155c2df83230642111c26e88c883df18f40f7412580020c5c3f9891f0ee604945414aa78a3e159c2df4a838f8a0a0c16f809b0f562a0c0da80d6824b09cc0924a7d89e212242514a6f87ce10ec1fc496d82fe17b4291853e92a30c8c2e1491f8b62163c41c8591042e1f7414885b50136143440382b5056600b40ec891f0022032a48fc2910e9e20e4534819f059e0b4c4f5895f12d901be037888a922b22ec29d431780020c5c53745c7894a1b3c366865d111e171c15540ad84d20d7a030c1b505be0abc32c86510cb6254411a822f00ca018405645df846a08bc03382150bbe1802459c1bd14fa0aaa37cc35f06b20cdc4c84317862e0b7c37c88b31406245432d8659111e21e448f827302721e9a48fc31705be1be44598a0301ae245615782ab123e0a0c2da85b10fc61e642c78591061614541ac877f079a0cdc0a78915029922ce37c857505be135c459826904e61e6c3cc87970f520a0c541835d0ca60c6419c870f154d22ce2ba84d705be22cc0da879b0f321e5c3d4828300a62a0c329865b0cb21c3c31185f70206082c06a81dd05aa0c6419c8aa7949a1eba459c57509ae0b7c55387f114fe190c37488b2954f0b7c14180d7150522ce2da85b109de22cc2f84aa3855e035e32c85f714fd02b6141821304220854348839f0bca17b41f4811f01ae02b2212c7ff08491be616f8aa30df129f632d8659111e21e409c46f98b6a1be42d88a4f0a16144c2ac857b0b1a16442f8828314fa2a3c1d981bd05560d7c1ac865304d209e413d83190e1e27dc29789eb003e07741ed8aa589aa20d2551c50f0b69292e0058a4a940706d45014aa1807200dc0814a9f836a29fa4f6c1dd13d92a7632c862f0a3e14fa54cc44b153225d254dc8e70d052a6630e8a7190e625ea537c00114de29c43ca85b50b62164454b87c1131b06e44c64a6f953229bc2ba82910b6a16c452482b50b1e1644256802d0a2a07641e68011033e032c169895f02992a663d887cd14de20a254bc50d0a0e08ae3de822a952b06e42514a9389c614b2548c2cf05a605cc05780f4951f1f5400a800b00261b72546c2d304c2067c0fc4a8b8a7e1bc4544c5fd12dd23a6474853a9207240c29f4a738522072c0e986d701de29ca542c0c10dad2a0622583f894f309cc3cd4a7385a20b4c535c26103f129662c4806294ab124426b84b0949b162400f4a4985220aca48cc4cd09a2) (q (ReplayFast.packedGroup 6 0x9cc4cb4a25944a0a9a5cdc4f7167d2dc643383570d1a286e47d85d113fb165c23a486782ce05ac50d4715832a06344f587148d3312ac3fa87eb0e6215dc34c841b0ec20b7c02984490bb61a4c18687e30f321be40bd861f8c3e041a34cc7ed0d321fbc2bb84ab0fea107422485db118a1fc41c4886713fa2dc43f14997932e16aa5b8c56d09561fd43f5873116e20ce406a80e9021a27641ae86a5132222243cc84ff0b55219e25587f50fd61cc4506830d0fc6064c37c87988d3312ac3fa84f706ea176c433854d0d312e661f2886786ea13dc24f84490bb6219c34e869b10f21c1c2508b978a96168a349c6930e1a1c1c32e869b133d1a4e49385a7055215343494b9589561fd45c9c44907f9171e1ba85c69723175449e4b8f837a08125c6c5210a7d15fe279857f0b492e2e291851b11910a16157828505512e261f28b87889226e25c2c3e513612c9625587f509de13fc27b8799164a1fba5c1c3e313612e0633783fc96ff13dc1ba869896fb0e241ca49fd88921fdc4fe857d16f723042d34b798d7e11ea5bbc5a31183230423d4b758d4e100a5b9ca490f652dc64bb87ed071215b425587f508922d6c23089fd0672286e50d82d096df21cc4d84b6d853607cc16b4b1992da0ce40c6871593220d5a255c4ab0fc5198e33386630c721c5458c4b6b836a083245fc8bf08fd2ad655a82b492972954300c94b095d17e62fc860100cd111e20784d08887111c1b9844316d322fc1fb4b6587ca100a5b1c51f003e17142c2805e96a7031415a4b478aa212ea5a1c5870b7d2cfe0de8940963310142a68062949f15542a3863a929700c41c248e3949e1e62255c8e30956290a471c8e30fde12ac3f688c50fe20e241f28b190a1e2d0c28387990b2209cc2d8894b08521fdc2e585cf16470cec2964b1991c61fbc5a3877f089612ac3f688c50fe215b42d788c70af617c44fe85d90a3e2352471c4ab11c61a7434d88790d762c644c484ef09f61e6452784390b5e231c2f885d913fa11ea58cc1ad037a06e43d9879907c22d4c15d48e386ea12ac47187ec8dab2a342ba45dd8a2e172a29bc4bb0db21b5431c87150806153458944ab895625dc3b044ab8a6e177427784ab0fde0dd402985b5087224964bd866f8d3a18441cb44ab81f612ac2ba45dd8a6e03ec2ba85dd0cde1fbc255c2dd05be1f2c3d98b3f0956156c2d745dd8a6e15d42ee87ef0cdf0dd416e82df00a61f2c3d98a49035a2c8c25345dd968612a42c883ef05ba0b7c2b287cb05221eca069c5d912490336066800701a514de29b87cb0bba1dfc5a387ef06ea171c3d98a49163206b433787990b6217c42ec88ea968f2d1c2d885b50b222d0a5a3c7eb08aa115c5a18b46967f2924414cb3f0d8f072c55a45dd830625d422586250d76296c23e85d908c21fdc2f888a28a6f0af42ee87b300a61b1c3bf89751532112c30d861d0c421fbc44388730bee23141fc87f10a8e15440f48a5b097a14dc10546c78aea2acc0d6866f149e20a42da817b09de12b44b787ef0c3a0dd4363466f835a15d43f5843908aa115c07e858f0b5e13bc2568b3b0fdd17762ba8b630fe207a42b782810b3e1cbc3f287e900a62d8406c8b6505560aa44d481b5036206ec3f787990bba143c33785af062a17c45b3c5d914b52d9614081e90ade014c5b086530cb6196444286230bee255c02d894d041606c40dd824f13552d8e3f287e909ae1fbc4d481bd00a6196c32c86230c6e17dc081805b072e08241bc881496c30b1c32f810296bf112c5adc3e507f22d6c2014b5d8712100a5adc8730d492d661398a7e96af23d41fb4b558d9e192453f4b53818e02fc3f34b51852a072c15941ed83da26aa5a7c18302012cfe15a8297052a2cfc15d48af915e007a5a6c4e30b5d2d2e30886bc9693163c2d84b4781fa2d162c785ae96871fac283850d01f92d0624884d0967f074c3f34a858fc60c2456983070f022a143cd4b3d84c2098c2e64b3b86ea25ec47a84a6966b096c59a4a21853e288259cc2a102560be259bc99515fe1bb259ac1a704452cce01680ca921f0a44167490d8532243a2e3c2df037a171c2a98551121a0aaa546c4b909b1171e0de85c689d313a43ef82dd1532214426b88570ade07a452d805312ea186c30e8621110e21cc2fb820b0a6e12f42a88a8089d3112c0c18b33151213a245bca8d116d2cce225818305be1f1c404829100a613a435b86c30d721c3c2fe887301fe25ec06a885105a2135c18c8339065a215c42f87f50bb22932544ca890d8513a623e848308c21764404885f0672173c2e8855d09d20b3c26382630a592cc635085fd12e92cbe0b380f2965b07a44ab84c101f3184c33240b7816e03e24a2c54f0b810fb64f582cf05a207d44a243eb87d60fb44384b2b837209cc27d895296530a2c14685e0964f06e44a94b25930a073c15d8561052e0a5425a802f0fcd02b62be8449015a119c46a4aeb80a613dc57583750a961284591ca9b072d2c862df88bb0a712c7e49e88bd0a752c7649589f29637189435d4b198522292415a81c715692c5e44b81b50cb217dc4a64b15952a140c43c87090b492c4e2b484670b7d2c462d288bd0a712c3e27b81bd0b4a22441534b0d85ba2bb2585c3fd14de0dcc4644ae786062b9c584c891136d2a562818a9483ef1344266826303ed2c1e1fd86f38de6) (ReplayFast.packedGroup 6 0x1fb43414c17843a0bf25d2c50b0b5d2b562ed85aa880f03745a74379858e2e9433284070c262b5207cc2dd03d203e20e1c3790386129260ac841002a004c3474c138a6e1efa1e7c069000e00c4012823704760be405383cf028204ca111c32f05fa06841114b3788ce2cda5a3c3890d46221c5a38406815b02b46044c11853a1b7a607c37507f530361968299059d222e039888a98130b7c3e24b7f8b3e000457ec32d06b12af62c78a1d8a0e16ba4a5c4d90ae92466034824a90ff14dc40244cd8922133448c83a709c6252a1c6c045071920964f58a1d011d02b62ba8abd10fe2af416f805317fe135c3e180ad104a2bf414c801c815b09dc13780ac8cdf19bc1fb40ad8afa1c9c3db87bb0bb2159c28f8449015a235427984fd00bd2bf655e82df0f6a2ffc2ec8825003a0cb416781dd10fe135c3e185670a3e14fc37286e7110e21cc25e8551136121fe16f8b7f0f812096029887f0f8623143e084f7104921fe39387b70f76014c2ec85670a3e14fc57e86e50dd21bbc38786850d7e2fd41cb837315e221fc0564abd85be1ed40298bff0bb21f1c55e87c3118a1f04606855d0b1e2aec2c98c0f18220b3c0fa8c090a260d5c1ac80a504f930266058c0898231ef43948335066e27ac41284ef09f61e544c8806e981f1ef4394826904e6301c3ca833513d6144c0374c0d85be2ffc3da87c7157a1f0c46287c10f7a1ca402985d9049a209413987950df21c54604c8df0ef520962ec8824980b0a640ed8bbf05a12e6637486850e5d2af62ec84b90ace147c26c8b990af6152c2c48c05003a1b941968299110e2af41674b998a3e1764604859115762a5c605877b0306112c4818483180e1adc18c8b989817115c2da4c098a3e176460286e50e1e007c18c8c0712061dec2d885af08aa2a5a603c26906ad301612685389807158c20849878382261a600c7c505b61f725ffc2df05ba1ec25bfc5d90afa2dfa5fec7c105b21f6229bc51f0bb214da46fc1830896237c4be4bfb91ea26225fcc3f101de10624c9c48713252fde1698173059d2fd62be85d70b7d2f5e3c580c917ad2fce1af835706762c1a5f8c5db15dd24961ba8924969b16342e785cb04ca2d342964bef80822fb602182d48e07176c3814ae586ea2b925f5c5cd0b9605dc23a424d89de16ba04bc3890ada265c2d587010e0e1c2c44386850d7e12ec1268395090611ec28c809708c52776439888913b92fa60068005001e1b5a5f3c04100860b4a381c183089a1c0a5f2cad5080d2f465e889b897c70c0c1838794977f02d45df4be189ee112429d88bd917a168a5efc57d09ee2e7a5eec44908ce2f6e35d847a91cb0f944724bd9863e29625ebc69501821e2a5eac4390b612f4e43989f297a315545e849cf9612273a5e8cb6905592f3e3e482db0fc12f361aa8267160d2f2e18f8a4c97930cb41ab49ef88c227ba5e3c4f712810afe2b484670d461c3c49a82bf00c52f162b38a2e97870f7c1ee85ca91cb112c4724bc188920fda5dfc16d01e92ef608a802302312eee264838e97730b7c3b14bb785b21f325b4c65b10de223c3838a2c94970c3c404489f8afa227a431c29d10c51e1e3c38a4a915b2da423d4537871215a423385370a9615444564bb59072141c28682169767164c2ce8ac29763097413081aa93c7143c46343cd87b60f741ef89e308310f1e1e683c6975f0c1417242a3802a004c00583b305462a0a5d6c1eb058d2eae4d785a29753147c25e4b7581d20b52222c44516e92e9e21c85b4887f10fc232847a964714a419d85cc849b094412684bc960f06540c6808e95d7064c1af4ab386720d641ab88670d192996214842d1646172a3f9c01d0fe5100e56a84028e071c0c2d5487f89e6017a414ca6516f920961ba88248e5f0dd41cb44ab83ca078443f41eb83f6040a00ec575003a1fc40f584ab0fea135c3f786c78bb62baa34cc053049f0dd458341ed835a12ca00ec6990f9607ac16e81e901f2014c2b784ab0fea1cbc3f287e9003a176c5758a5b0fde1dfc12786c70f660ef40d881bb16c220a457881ed1356221c13786e5171920a616e86b70d86221c2fe805b03d91b1e4148ab2849f1a643e5827f05021ecc15a86c70565007624785530d321f2c0f582dd03d2014c2b784ab0fea1f943f48ba70cc2190434186b9058e255c1058209072e2bc4127801d13552e9e25587f50aa22dba07cc56f01ba0e245d284070aaa154416380f9097d2e962b786ad0d5219a430982c70aa612fa5d1c295052e1f9a527c2dd149d27662b780dd0712276248ac9150b8120962a08825072d2e8659482c6973f007c28f891497331c3c00f4a9b89422a6c1c84b258b02273459285a6972b112423d4b758b02169a3f6c87307ed07ae3b081eb12ee1fb25b9c5a30e6322f406941eb8d321cc41ff838d03d61fc444187ef09562e643fa488389ae124426881f70012067c441491786ea245a0f5c3e509561fd40f589b0964b22243524ab596ea11ea231c46908c623220f5c3e507121a643e585710e5e1f943f486970d3a1a8c4438611080e273406f81eb07211a6655a87ef164a1a643d98a49035a0dd44c488f517292ad634c87b316e6072c0e787990d321ecc1488b9f156a1dfa5cfc27309561fd41888b9f0956176c3fa4b738d322dca5cfcb2509561fd42288996964b1a6459287b2973b)))) (q (q (ReplayFast.packedGroup 6 0x86c164873f001e090429d83a70a561a7c59f85bf04d2002448d82491006201440587d10f6916fe10d8241059216fc18c829f0486067c16745bf8482086c164873f0a760e9c575800f0012246c124852b0d3e16fc0e38711048516fe32a85be8e2309a4401880517be202a34fc32d0e2116fe2df8804859314ec1d3800f04360a7c34f87210e7214ac16487118436090400787210486067c5e6470583d227da34fc29f120a003c004891b043609041248655001e002448d821b04820924575869f048e13bc40188050f9a1c144a0848703d215bc18c86c51442221c2cc84bd0a3e202a34fcc23001e002448d821b0482092457582690d3e1c445108599167e200c402880b0fa313dc474471186321c1661187108d3f1f043e187b109ee254a29dc29f120a090410d800f0012246c124853b0cab06b41218721100606f43da453b801e002448d87d106322bac10d8241049214ec3da81ab100a16fc39f8c230e0916fe59f891c8a77003c004891b04361f4439082c991ee06541af42c185921524160433f80a6082c4308102835707c400780091236086c1208249035606f440141ab83e2003c004891b043609041248803035609a429d82428357003c004891b0436090412481f110062bac27b833f176e126414f853b0356077432a8b8e8a77067c0f8869e867f086c007833f053e12640f981ab047e002448d8241049207c429d8802867f086c0f8800f0012246c120824904360a7c24c81f30356071c123833f10050cbe0f982ce84cf0b643ee41f183e2003c10d872106bd07c600780091236086c39082410486071c12481f1053e1ce45758193160e0cbc1338a210fa2145c2bd83b50bb6090c0d6824709de277c38d876f0eee1d942248b8b0b461c04383870f0d9229f44ca8b150a8a16fa4efc9df0d8e1f024efc2df122b11242d1870d0e0e197434d89a08d3f06b40d281c70a760cfc2778c4d0f690cfe10d829f0e7e30343da8bb112b20b3c1c6833f1426135229dc00f0012246c10d824115d6091c3908c4b04361cfc0d681a5038e092412382690b3e0a7c29d8c4509aa0e344ac83750d3d14ee39f8b3f09ee166c50a84ed0632145c405853b0afa1b9c48a88e713bd312e625821b15d606b40078241048e1c8427b8c4d8f9a2624367865d1351312e0e3821b001e090412387210f69308e5db87b4967f17544054aeb801e002448d821b048209246258c2310a2313412181c70f8e2cfc5758c4f8b8e1dd259fc00f0012246c6258c23101123a64748b3e989b0024007891b0436312c61187211011312e007821b0482091c3908c431011312645089a8988f166c2cc852e8827104c2e14c4584b214ba621c5930b5d2ec62e387628483003c004891b00e609043e84995848e090c27781ad09452476405857d003e1c4c4738bc71005203e16c875e8e232014382c7b510061f343888b9a849307241a78248893715f4031434f8a12203a1a0c2811329090610d800f0012246c14f807300d6005447b891d09361c142cd816f06820d3c5d88265048213b243fc80110fe202a611c5130a160052407c51100291c461408c2312ad1a7e3b187b51012200c5dc84f70d3e29fa0f8c19f034e07c440787109883106c1c64c3f8b1a30ee2d783c90b6130d6028839490330c7c40c49d7874e275a493c86b1112249c1544c2d85260ad248dc12d0b3a1e1448d49f9829a01ac4fc4b1584ee09bc02f4ae18a46120c23d818700bd0d4e09b8a63186a0d4c15a80c915c230b40d08b51162a30ec39cc3330e7130ee3ec8c3b0f2d30f619782f4962b04dc5318353056a2b845a887d9186a03246168797035a2c5461dc7e1187317644c648e98a3e23a258ac7cb09f62c5461c87de962b0c1c58a4c398b6e30de2f88bd516752c5627d85830bb6112458a855113390d4e09b8a63186a2adc0e6879703a61f644c6813714c630d455b81d30052073415882930aba1cb43ea85db0bb21f7c3f085af0b622fcc1e484550a2a138c2e68353067a04d40a44c3585760acc14a8ae0986711245734c3184421c1255bc295156d087e2cd832f043e0bda5d5c87311122eaa617c87313411c162cd8704985b03040e386dc9857051c1af4c298432090a613c59d025a0be250fc4e7143d0e0e2c8861680670e0c019461788aa16c2072c60b0c2e0392612c1bb0362179232ac6551311308e33486ce962f112c1f289c0886f04b421b4a658abe12ba513c2d9162d23ae0dc88ea91cb15c447246158b2e29921b2c3650c29230622485d70afa169c23388c0812f176c04b497392e6289a585caa916152f862ec854080c30c2c0304b638bb22d8a5d6c2dd175914761eb851c8c770b7431d43bd85020ef21bcc57106f12e2e2ed8be0962f0a0458b4a6587622992596c3d71715118e1ea8462895700ec2554a4f86ca293a58fc56f1659162e2ea8b1e884f162c213405f87aa017a1f5c36507d5185601c86148fa30a7c3e848ef97ce23ba5efc5d517bd2e361378b8c90cf0d2c43349a985b226a24f6c58b13d90676147819c8def001c37b460f807a183a558c0c51561189e3d1862681fb1fac07e42179072085a5ddc04317752ece2cd8bb297470a4c5d1438f808a0e3a610c14f029601c4095868e982b21040058c14983f069c0fc46458c8a0a9a60ec94d14ee0e5260dc6490409306636284a48fdb) (q (ReplayFast.packedGroup 6 0x296c37f860910a216ec21c85b116fe15745f387148b77014c2ec82df0ad2159c2a383f90b0a1a8434e869b0bfa184431786bb00b60e5423d8adb0c1e16ec137853e8c13014c16f844918661822331c5d903da15ac2a3865b0c46223c4d883f908720b7c07d86450b8e25bc3ec817b16fd19162e3885083db026c2b385b7100a07b42e3880283db135c24882df0a8e15242668053070e0e5434586830cba21cc0f646098b0a1fcc223c0d512190f1e22382d2862f0b7c2a482ab0cb6196431185f7157e040a17dc8a10555026e16f8549013618243d5409b81360bec42d856710aa0a9418b81ad125a124428784b5049600ae01583c707090c5e041880705f6216c2b587dd0ad2211c16f80fb0a8e1524155865b111e2a041fc83fb0f1e10e41b885d90b8e213c2878317153a07440e4855d0b261b7c00080ef032a23ba304c1b5055609cc0da82df01ad026e17d885b0ace215416f82a50a8e152430487f30c8a1eac04d83f90d42197415581ad125a124428784b506e2014c337409b90b610e404d464584d20b7c0da80d712b5182617d885b0ad61f7440382df0a8e152419682990c12285450f87ab036a0aac32d888f174e0fe2304c56b0fba201c17d885b05be151c304878f16622a02304c32d0532164c17b81db167204a42f58b35181917ae04180090c890bee2b587dd100e0b7c2f58303061e0c343f9878f0f560cb414c82fb04d2014c30446458dbe00144c8460985be151c4d886a10bfa192408180d513360b5a17dc56b0fba11241968a150ece085c03985470a8615244d885d70d421a6c32e870705f60aaa2f5c54905be0aa42a3865b111e26c22dfc5490c8a08322c2c5470de60fe2295c5930b6511e614c82d283db0fec155837103d9117e233866288a70e241c843eb8a3618221efc5eb0cfd0f76224857d0bb62dca1edc4490d250f4620d8416879b13f42d54083810620e21d5c4fd08a616aa1d4c4ff0b49088e11182f8874307a4517433f818a2ab2120c8af0a7503d627e8b14811b3094348408b818e0aea041c7ff067e1dac1e887d501ea1ef4046808b010620b2083c27d06bd022e04685d9067e1dac1e880f50f7a041c1ed83a901160eac1ee83a114b61e1c53180f30832158c15982b5005a1a7c34387a316a22634418408d867e1dac02983d10faa03d43de8107011621041208bc30fd615743e88289011a20b41e680f3015e0ad2046c57101ba2d82041c3a9011a020c1d583a10bb2119c58688e50dda1fcc3c388ab11b20a4c5318bdd056a1a7c41e8bb304fa30ac2d843d187a20e841d483ab01ea1ef42ba83df0f0e14ac42085d9020e296a1efc3db07be298c5568a4901921a1c0cf8b51034a135426c4107820e1f5416e87ff07a31dac19fc977105a03d43de83e5067e21041208bc30fd615742bd858d107a176c22483b9106226143d1830716010ee61ba84f707ee24ac2d1433f87ca0ea41d583a10bb2119c29b883508be20c44c683750f4622b422588dd0f0e1a7c0e1c0c50575041e07a87bd07b60f74083882d17f21ffc29588410bb2070c418898d0f461a7c52441c3955a29245a885be820f041c420852b0ffd041e1ff80f50f7a15dc20e8537106a117c41884670bb20a441d483ab07420f941ba88ad08962d4c3c340f587520eac1d087ff123a03d416f876b12ee20b42ec846707ca14dc41a845f10620dd44568439089611243c3883d032616d41af84ef04d2150457286e881eb24743ff83a907560e84083831901ea1dac4bb882d0bb2119c1f28537106a117c4188375115a112c3c3819306b103d6083891d01ea1f5419280530faa15ac140873b07b60f441ef833f01ba119c2c2883508be20c40de847903ba078426a8103090a186c30e86a311ce101453e84a3038612941dc83ea8b0b037414081e916c10cfe2ec856b0502203439d83d1077a171c0dd81b11062117c41a851f03d22d844d58277030e2a2a07ac107063224743ff80f5105a014c2e3883108be20d42c282d1059e03540ee8c07067d16162ec83db07ba15742b1829908321fac06a8c33020620f431085af0c5e13bc06940f581f6041c18c808d01160ffc2c2829b053a03d44ca82d48e3305ec1ac458581f60ffc046808b05a226fc1674479858e2334104410787b60f7445c87ff12ee1dac4a9891d00a6171c418845f106a277c081810701aa05ec20c83e308f21c64389866910e614ec4d883f90faa20f421c8b7e88f3147c406873b0b8a007c23c858507f219bc34e83730c5e2c5429f49df8a3e203439d861b0c421c3c308862f0b8a007c1cb853f0b0a0dcc58a48b992a62474416846707ca14dc41a845f10620dd44568439089220f42da85b109de15ec4aa88b900c526fe07a8011132b07e422f85c71061254e2ec891c928305ec4b7491d90822f0c2c6883d0bb61ffc42082410fd62f0c2c6883d060614ac3ea828105b215ec587883108be27a4330886b10e9117e26b845e9237060c4534905836a0aba474c1cf137d20660f482c08fa315641ed83df03ba07a455247118512206234fc1c7039a1a1a32aca4916662ab2295c3dd07be14aa2dfc02d0d0d14ee16c89fe8a570ce42e8445f87b60f7c22f42c985b22792120c3dd07be282a0f8c28d01b20b1a0d5c9890d921ba429c4009801206ac0f887b5053e2412004c2c90012071c524400995d6) (ReplayFast.packedGroup 6 0xd74047847503ae027c1d2803307591e8e462860901361dbc50888d306ea1b3444787a30eea151c5e047a38a8e16344f5460981362314304857708361dbc3d187750892219434e88791422234a3d1c09b118a18242bb841b0ede0dd43bb85471422234c2ec88eb0d9a1d6c44783f70872294a304ca85118a29842ed86090ad21e8a542c8c5151615a45424a8b8a8a214c2f88375037a1294366888f17aa2192542c5470a8a210c1ba81bd094a1b3444783fa8f471e8c4214a7d81da2432530c85f0ad2212252fc59708de172a517c92d0f1d288e3418390942714442848216941f1d7c2b787709417004c3714a038a0e189a484c00b0026005434a4437921210da4fdc4d7168126c62c685cc8b7f201c04d85bf136223924fcc76d0ada1dc24d8c9770ec516fe4d8857509ae200c4fc85bf101127e60de85470b1a0dd446986cd111e27ae5ea83f686932f9c1a482cf05a207d4074808e90cb151c43249e9901615ac3e649e58eee15ac3af49b19362201a469c54511a526c64d8897713a9277e4bb88f693ab20042b4880a91ef23dc2b38569108926fe3bb85670ee126c604d876293371d3c4c842598c8a288c36f409b84b2026c1528c08932b0e3426a44978a4e125c26a47b9854a1ee24c8c58d0b75254e06a8a60925b115422b82169257211c2b68854923b0fc42b2491b84c60b3a45cc3010f2122ae0058013002a1aca420c1ad0411161600581d48947004c00a800b0d5d10062a284a28137096404d80fb0a8e2174420841f00a6171c427847110b611244d885850d3a1a6c06a86110d76176c520847b070e10042308417108d21062a385490b1a166442d87f308920c0c4e0447188e216c446388db176a1eac22a830b0f1d195e24a85648c8b0a6c608460990be214c2dfc5db0f4516ee55988fa84b30b7c2dd82590c8a15dc2df865710821cec30488aa9083182440446578136182442f45bf8c8a224c04d88f711ca0964029865711720ce41ab82690b7e06d44508bef1081182622489d48b770b7c30486450b751ef619c85cf081a0b4416a873f85361c6659e81f88caf152448d4609813617c412c80fb177211c65ea89d484b3191404d86090e32244c16f809b0e3215dc32b873b01361c6432b88ab06061fcc199835906ae02942cc85cd04b209f429683a708e11cee19c896d06ae029439d855d17ce0b3c12a88248e770ce447d85cf156610345f646578e76195c3de829906861cfc16785cd04be307a489c8e50d6a0c0c18787f31172166419985cf0b9a0d5c1ac8259031a240629683b108e91c663ab880b10be216437f830f0ade1e4c3f087158e2a1be2304c2df0136191430485bb9296026c2f885b1087230ec2d788db0a0e1c6430a85bb0c4d1826304873a8e33026c3d785bb836a16ea322c5470a92231438c891305be270422486448e33231404d890112260b7c2a385c70c8a26c440183030d421fcc2fe83330e3225ba489c2df013617c42d884390b5e30ec4628901054a151c2e383f90b76200c3508a030bfa142c4b7897502f61e2c1ac896d08aa0ccc15149018b8e214a34fc75310121a7c19c8b7112d9180e21c8602820b057408248f790b215b4425487788de21da478c8ef0d3d180e277890083df07bc30148ef8b1a16c2455c8570ade1f7a449c89311552396400856d1009233627788c691731e242b6878c915f1f642b88842912715bc44948ab8fb615c442246b58d6a2122450c7a50ada1ea2449c56d0fad1ad62b6885688471ad423640838906108c2364009810600221a7c083069d21f60418bf28493020c12442a381060a8a412c08310491c5604187149083020c58c483d81062c1a41cc08315b90fb604183ec8df3020c37c400b8106002a009c083002520d60418a5e9063020c4c8472181061c8200ac08300291fee04187fa905b020c4f5480d810623c21a4c08306911ffe04189128fd7020c47747d58106224a3e8c08311ed023e041808e8f7b0a942c685990f731fcc569880887bf0f7c1c547a38a8e150c3b5c44907711cee3e6856f10091bfe3d7830d10bd1bce0a4814f085e04d2343c26f0c1d128e0de84f70945198e0398243143200b40a744719442198c2e78687086611bc216847105ea0be410c82a10d3e0c3c37986ff000a1cb42b886b28dff020c58389f88de71df42b887888d3f1f7c2b888488d0f020c2e68a210f721a1c18786f30d3e001439683b30ade149c35746f38efa1e1c2b785270f191a7e04187b90b9e288434f800b00e208745078721048d1a7e04186dd0ade15c435786b3164611cc583899113f51a1e3ef8ac30ade149c42b46638106288404d854710be1d5c3f0830f0ade1e4c42c8b390d1e01c43318c15025a0bd417c82190ac22c1c0a4802d005e26c4350865d1352214c26b84b28cc7020c04d8a2116721a3c0388757043a1c8412181d10d0e214a32bca85101112de28881d1070212da304c80b0b1a30fc2d885af0c12109428584e70f361cfc17f87f28c1310b422a83430f020c043f945c588c21712250c879094116ee2a482fb13b50c5e32b82a683db163c2c88216813715ac2b381ed01361f6c2e3884d0bb2014c2dd86090872215c2d885b50aba143c18b81b50f51026e04d88c50cc51a1e2a28549037a13dc43e82aa8cc7020c0f682df0ad603ec2a485d90cc60aac0de8a030fb2))) (q (ReplayFast.packedGroup 6 0x115c22a80549417115c28985b292e721ac6174287850e25ca2c3c58708ca170a15fc2bf101527fe0e982ba93f302fc063868e93d7014425542b7852e02fc15b487f90fe1e224efc5370fad276e21c89a0938718bc29f49bf89de2622201c3890805268623384cc933f1c042d3413385ee04cc17e48c38a3e230a15fc807057e15da4cdc3750fdb1fb41c8413382de04ca092c0c70249264e150812b182e004a4c8c0c5185925ce1f489c092db031415d8a6307f525ae225843b030a17ca4a2c1e90e21249e4a282c29227072c0e986de91e3072c0e986ae8b7f07a44c942bf857e1e04403841b10021764233844b0bfe1a6c5ed449b839a02fc0e3c1c70dad10ee4d083f907d230921fdc1cb11e10afe1fd8807083610ec5db87cd10021ed423380c5122620242eb857d08920afc35b847a8877201c620841b026e0fec07d87fd0e661f3440083e508ce10ec40485d70892126c23d85bf0d722014439888307ee0dd4401443b900e0fec20d88010f9a310407d843b0f6a0314489ca63056a0aec2ae8293052a1f8c36b831f03a6200c2ec89128877200439987fd026e10ec40285bf124d10ee21d8800926b10e4582492d8b5e16c4277843916ae2552495c4ad0b5d22d614988b48b7f0c94193846703d20e242df86a90d46184430986b7186a130431885b90901249e1c489ff15fe16fa24dc4670892132424d491386ea0f9423385b10b5e10e427784c907ee018c250c69d0a961282480c50f1885026604c848091e70dd43d348f183a61b72231cc3508c5234e10c8c1e9187221c38784bd0a962a9a457c00b0709224e4e184c089db124c27643fb900e0fec2bb487f8a6e1e32432c5370f4910d621a83f4831704a40c547eb889a249a08ac487152902860768117022a02843f547a388ce10120d3c299034d1cfe0de88508e33031c15b43fb87f6201c20d887e87e311441f84479853211e453582d08a3b0dcc28e46f590d621cc4cf46c585320bdc167825b84b6307a0c5c18b02911a7e22b8c14834f1a7c16b81a705ed1ad6379816f02911a7e16b82f704b607e2304c1d30dad17fe22589f28bd7030c36045bf88ce2d922aac4770831110e473887302710fee1fd8443100d152605f80c70dbd110e19f8c41083611c440588010f02200c23383e508960dd42ec88ac87f70fec2218806899b176423d444390161ed4620880107ca10ec40485d70afa112422144c996f21c5a221c4710772200a21dc3e508ce1ccc3fc85d9088611c440181bd06ea22b421c843b0b6a13bc0d589890a461b1436686c90d461afc37489350902054c4b9447189ae13321fdc41b100d0fc62be89d30aaa26e20ebc76f131a1d6a0bcc1d70b9d026e19c8bef132101560058015141500ce08781f511e5008604d85bf00661dcc010892b10aa159c2b7885d0fba0ce407682d105aa157439f4021813600cc3b9874f0b7e008442d805510ba05e40cb8193021e1ffc3c78529164617442cc87f308c211340bd85db11862b620bcc0330042216c2df805510ba05e419987f30e9e0cf41f888310f5606d427f85db0de90fc61af85be82f316fc1ae83fb0066015442e802110b6026c3b984490bb605e407583f087f700cc02a885d0b7e211c2b8896d0fb90fc63a7826910621eac18683498bb613fc4cb40558066008442d809b0ee616fc2a385430ad615a43ee884714fa1fcc18185d7170d00860198021109e01543ee83750a8e31241fd41f38f1e24b42d8402180aa0084019858d04ce11c20ebc473011d019628080650469015601985bf1336008604d80330ee61d3c2df85470a9221742b585690fba211c0768a7d0fe6015437c80210f56213c17f81c106ea17fa02ac74f032e20b41f881d6804300cc42e85d90066026c3b9885d0ad2211c2df856b0fba1d3c37c87ab04e606d40f9882d066e29f43f982ff01da151c2a482ad0cb61964447813b07f20154010864483e700cc04d877310ba16fc304834882f3112401985bf0a8e150c4dc8303061e1fcc3c7833303e61324239817889930c0c186830f06aa1fcc3d585eb0f1d0fc60cb818f021a023c0fa82d4865f191419786de83e7166459c4055892203b416984c903e601542b284190b2211da02ac74f07de0fc41b68bb500aa044c017802d09691826019809b0ee621742b587dd0ad2211c07685bf0e9e0b4416a85630c8a07d4264841908c2043c04d80330ee615ac3ee8569108e03b42a3802108f61ae4200c87307f10d262b587dd0ad2211c076874f05aa07d4087856b0fba15a442380ed05a2191401089db0d3a25ac09d40218872112c3c780c3029e008408941d78e9e0b4416a864503ea2ef4087c197031e023a019c5bf03ae026c019810f0aee106c1a489130d6a11242a385430bb626e21a4c5770066075c20d809b021e224c2c6834905360ce42c6896d021a1c6416a434986720b4447d82cf0b9e03b407482631201075e04d803313f2283c087873b0aed043e4ef89be80671e8c4bb86090f4623142a385750066043c457837508021b344478bc0821f0ce408788fb098e0b5402085ba821f15742cb8349059e01fc26384750ba100ce019869f0c1100ce3d18609118a0a942a3859f0aea15dc01988af06ea06f446986cd111e0fdc21c88f080671634591833911f6173c26382d5059e0104073810b021e0434074829b0df2) (q (ReplayFast.packedGroup 6 0x16c2567c77102160b7c3e14ac585060c0c15341798ffe05e2523c06b00e201cc3e886af13ab275459c4a3b907a23dc10c813f048d042e0858804944713fc51d404984e60122493c325124d287601280a69197162446543a9860e0ea23d1c0dd0f451ce6149873893d316d428689469297251c50e84a291e325dc422410b93d2252c478884d02161f6c0c18a23035a073c3d4827310c30b744b7886114fd288e4a582b30aba23c409b89e91446176c2ec885710b218b461d861508b523d647a8a669297252c42a497d97f625f251ac31116e5251e2c8858f09450cc61498c2d11b20cc44a38b35044527a63b8885513d2252e24f894a93d3213446e89e89447042c3ed89e185ba296a478c84d0f1a278453188f093d323c45a889e8926305f423f443d822215da085c85505220acc15a802d0aee042c4988137019602bc21e49318aea0a4415a8adf16a21362191c3231261042e14882b3056a042c21e49e98576031c35749e185760acc14a8ade93bb23dc0a649d58b3a166c25148e1946628d21a7c34f15890fae2c4821507d50b1e21988e083d7037414080210d2e1a84442865d0bfa0b1c0f582aa931f09bc13b860a928711342ed8bb091cb30d430385e100960e5245cc35f06ae065c3e848b78b120b94499811d023e291a38cc53b128626da071c2c70586057407140f7815e03da084c109015e2cba282c505141a22e2282c7c706121dea1ddc505046a0eec2534415883625642b184148d9714840f384c08c13014413b820a8b4b1624567449b836a08121bcc38906f110f614888b6867f25dc4f042bf95de1e0215bc46707ca1bb45b786a4838f1b2c08a40a1931e168a04bc0a1012e202419f81c713d20afa0e3c097014220240e3844b1699071e3c080c511ba2d4430482ba812f25dc22481c701421ccc3fe87f910020f942ba84d7100a23942ed8389087a2ad4190846906e20dcc04b84ef09fe1e6c0e782b7158a12d436b85610e31025e4cb8097091a0b8a190c9dd14450b8e13b826f11910286401849b06ea028440484490aee106c40083e507ee1a6c38384f70b49028605083750b1a15dc20d880107ca27545ea83f706420b8c34b49d587c2237415d81cd0dad028615f89d513d2106c14880a08937200c06280bf018e1e0436b897d08961a7430883e106ea15dc20d880107ca0c842298804838f2dfc46e849b0fc60c243c081c3039a071a2d2c5db0b4a2dfc24d87e30b062ede22485a28b4b16942d58583089a2edc3f14b7f8f36167c1888b7f176f26443c0449b85260ad424d82b2976313fc18885aa945b21cc4448a2c964b166417b825f0b9927d60da828105b207a44fa894882b70c8c172815b0b85146628c8b24975f0a0c0e082ff054d2d5e10e8721048d23de41e821918790cfe4bb833f11ee2d364628b4c91ef0e3415f847111ed0cfe15e833f08961e025a6cb4d100a11842bb841b10022afc5e986a486431e6c4628803170e0dd45ab8a6685c71a8c4028abf08c22d32129c32105c6094c2e04ba78b1a0afa5c7c3a50762145247ac8f512fd06be13981ae9717221c442851f03d2226a5c3c80303721e6a1b6c1d303960db25bfc8090f360c1c3f14b79833e068c167415f82be1bf2082c15502092dce27b8702934b26dc44889a496bf0324060868e967b11541154af781922bda541c4ef175525764ae85a2937f16bc0d689be93df0e3c20c43f586860fd23e5c1c1131113ae14082830f9506a61a185990532173c4f781a887eb0a641fa443196be16c20d4c5cf03520b5a1fac5cd0b6210b461d85af09c60fd212fc4eb04be14b21fac3b3150506a659e81f9002206a42b2843107e92dc61f383f896bf30ec216845a9507004c54141af837208120cec1af03c606725aec3d5089d1b3e08a81b918361b3a509ca130f55113e1e98b6510550f3622783cc95671604559428f851e084c4994b478b22004a59ac59b1669180630084b0968300243574b3f801a001437149318b1204742358931175d2cd627382fc966711041f389b891a70a6446982d0966316742b24b25891a12ea469cbbf11a500f601e80370729104e38788850b12104c494403180620da24f5c04b13d52abe42480ed0ee910d63f28589155d02e605c84349507002c00a8a829633054c4a8854f0589249e38788850a4607944934a6d8922247448945338a6629b21e7c3a5079d006e01b801a95c300845af4aa985262612536c51b15c110ee554843a879f01fc1e7443d887a2c92201c56d0805230e1928a6c8127159c461401b8126006a1f8c30f07e12c3e2b68b4692db0024610479f80421e7a19fc33f12d9227e2eb889e8b7f15c42df43a18ace0e82586c5d517b92afe2b68abe8dfb008437e46fb80421bea2f5c0c50bd52ade1488ab6960f2ca41624b05818e02fc00b4aeb8b262baa57fc50d0c4d2bae49588d895bb16d42898aba91a70a6416786c505ea166c4698b348bf31e4406085f895a7167459c4ac380a6082a449c03d006e00ec449820a9327264c2cd80128bd702f42f54abf87ca2d72559c4410b4d2a9645a88d9185a02cc016836c951713fc2c5c51f0b1517e62fc879094d329a43c74a858f562a143c740e580720392542c00914d117e606480168037006c2fc48e38b62164c471408d94de29d40464a6b8b2616c2530c64114fd294e37a86b8941f) (ReplayFast.packedGroup 6 0x16ae3ab8063010e021403e8045006a010416e85ab0e8e03e4029874308ee176420c8ae314b6157c1f1893718861d4c224866f06e212d40d683df077a190c39486e914462bea269c087074e14bc3ab83a500c60114021800f09a602c41e88b3f05ba16ac3a3806301f21d0c02982dd010a011402084770832157c53284b106e206b41cb8a7707bd0f463ab874f010a011402084770a6e0f443a145ab80c607a45e286d311ce1b6c3348087010a01f40028711126e310c3a98bc7173606b43948ba3056511062208b7089b30c0443a44a3808a010c02089b48803064c01f800f008217ac08943df80a62532031c72d001e00140068be90b560f7c200872909461cb4021800f000a0104006806305fe0c0434486ab05a610562ae8a0b0b622e9422a83b280c71004394800f09b2018c16f8b3e80c71cb402080430d0e0f7c16a831905a615742c484a3008a1d3c20a874308ce018c5ea84c889b31cb402080430d0e100439483df05aa0c6416985610b120084022888d0ca61c3c26c4687801e001400686d7001e0014006872d0bb216ae347833917dd128e1ef87530e6a1004394830309461d0c396804300820b5419c88c10ead13662e0851709aa293405844a38ea6003c002800d0dae1cb4022804309461c7420a874e8947100439680430082128c16a8339015a1d5a251c3df08021ca418180210e5a01140218041111a194c38782d305aa158c18c833908321d5c23089ca88031cb40028ab717cd0f7e3968087010a01f4021800f000a0104006893705320b5c19686d6875316642e641658b060ea2085c30d09fe2e42058c165159e042c3e1816501620b643ed40b1816221520c5c58d114502c605884390e9615dc20d88450316215c1ef869b0d76268442c88050be216ea1efc3e5016210e41fb85ff06ea1e34251884c8317201405885770b3e275c2ed841b108a10e44f8818b0d7211ec4d0846110b20ce41ae898b0ba1062e0588577083621141f28439080105960b2877110aa062c3ed84d90aee2014486832d021a0d620c5c80502161f0c14084d910aa05943b880b10316164c62188f107920ffc1ef418b82ca1dc426c818b016210e43a588570bb61a1c43787070b5613fc3d489f116991a1e0c5810b05521f0a26cc0b10872042c3e187f109b2215c2ed89a489b3042c3e187f1050621540c581650ee202c44788575162e13643c684a388aa115c4a543f58b261fec490810e831705943b8810b0f860fd44028857165e02c4187878d03260c0c3f8830d0f5223fc0a4842f0316002409586af14021d2c41888ff0162091c1258459043200941df80a7011d0fd60b2877110aa02c425183f51009128e08587c30b26251c3f8845706021e321fac8f107fe16bc61d83df87be216447884670bb202c421c83e5099a22b435c837510e621342ff85070f1a115425143df816218545f584e309450596058810b0f8605942ed85d9100a215c42c85f10c2a0f7c4638c3f09462e9427187a913620bfc19987f087bf05942ec85db10ae17c405888590872042c3e1881b0e921bd430e86410d060fd432d888f13e6016c029896f07be0e540bf868714fd0fd608587c310ea22343ed83f50fe12576196829905ed24c613b854091f31c2c366895c87bf06ec31b888f14ea0f7a0c8c88f135d05960c8878d0306042c3e18165016210e437a88f882cb042c3e181910f1a0c2c18087a90fe2059442b890111be21320c8c16510ae02c421c810b0f8606443d48273036a20ce4b98a60832302c422b84550946251c5d241658162042c3e1874b02ca20141878303061a1e343f887a9169a050447b416582160f6c3e140b1832220cc42b85db02161f0c56783db1066215c058810b0f861d2c402830f06060c343c687f10f5223fc4ee814f02ca065441887d106ad23fe004874b148d20ce08587c303221dc42e389e910990bb656b805b12c2183c520419190aa064442b880511e202c4176878d0bfe1a6c35d844b13422ce2176c969128e16c20c8c2ed0fb602c44028855032211242ed810b0f861d2c57787a907d61fc42c18b3287d73034486832d05321fec12d80e70326253a176c80502161f0c058819105b20bb20c8c10b0f861d2c1878303061a1e343f887a9032606440a587d1025220c41aa42ed82161f0c22485db04672da443a41a9889223fa058c0b110a9050e22589308163042c3e18021106606a43b880cd159e04dc058885714d627a45b987f1109a16c42da862d050622342c4894709de1764329865b0cb20ed4289866b0e1e188c44786510f52094c0ad8a6f0382050c00d88a7030e2a8424483ea828708d41198275042a2a82058c1a9100a2b3c08580cd0f861d2c2ed83db06060c343f887a901622774035807100e61f444ea80ce8163033409e80b10252050c0678831005a0bb41ad413d827a23da5a6c35f06b209ec3e841a982161f0c0108b4d10ae176c2248b2f11e20ffc1f288c1171228b45b488590a9e160c35282a90fe20b640d487da96e7042c3e185b114d616d44a387f10a260bfc3d44b4d8b6216d44a385750a1a13625a0c5d90c592ce64778858965f042c3e18303061a0c3c3f88b2f0f512cce2248a2d0d7211ec230838f171226e442283e308361042597c78d017a030c5a045818b022cca577c30d15bf13fc5ce43df83620f7c52049e993d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2364199873903430d5c2e681a1046e27423a3c1b914cd1cf616e873796aa2622390c28f00f91c5624c829b0ac90a9e1418301054d03ce079817302ce0d6a37cc08705f1126e139849a8d830dd4496468d86020ab2343c2d91655010e16f81b504e6035c021465f89062d2c52045eb809e0e522eec30f113d16fe351888717c916ee1968bc904ab0d6412a8167014a02121fac5ab0802063c1a441338022086c0048132800b00141fa43eb800a0faa09ec005027916ae0028b4c8973001438a4179800a05e2251c0051475125e00289dc886f00145ab436d800a0db220ac00511ed00c600280308803001445c43ed800a2a921e7c005086d043e002810e8067001401943b9800a16ea1d9c00510f90ebe0028824875b001441e43a3800a20e21c2c00507d90dbe00286f886d300143c24349800a20c2184c00506d10bce002836e85e300141d6424f800a0eba098c005026105060028720823300141d14117800a1fea083c00510590346002880c816300143ff40a1800a1a32047c0050fa9021e00287d0810b0014047407d860a22da031c2d910e9011624884d70965010e1858904808319242fe818100a62384081403f800a0efc1e48071025205044188663049621a410c82f305e20f3c047403588d6254423f400f81da1552006c4490bb60dd427b83b90a9a1544050400597d2003c002800d049e1b8c04283850e9e018c01f804100861a5405889770d66011436082d9050201f401a811303261aac58b830f06020c2c00b87f312021a2201ac063050207a416c837901be03841c487370e7a00d4088835f06b209a418c89f70df62c7c0d886650a421844472407d807e0014020800d0232034408b4045801e0014006874f07ca128c29b868f0aee00340078005054a1004355844b008a2e8c03e8af9057609cc18284ad118e0d2400b407d800a01145d18561001e003415284010d56112c043807d02220ac41af84b504fa13bc28780170b060c244ce4045810e01f415a89850222041a021c00f000a00343a785eb08361acc02280430d8101160318c4912fd010e3a7800f001a001420d86b307ca0dd40428063008a010c15284010d56112c1fb86970d3a1a6c44388790c5e1aec2df89a10d1e16ac24b83b3082a0d7c1ac826906661fcc34380170b5e16c427784290bba14f220ac00f000a00340bd811112220aec4df8016849f0014007800d0e9e018c20a83d10ade07a412786c100c60a04029800f001a001436b82dd097209a4105863f0c8e221431186fb11ae25ba25cc2dd06be0d5c0bd831912de197c161424f800a003c006824f0d661d3c20a805307a2018c0f4807d010e1b5c16e84b90d1209f4139820b0c8e188c363c94106bd12e60078005001a02141c280450082073c4c285610aba158c5d184b511b61064277801708c211242ed858316ed1056007800d000a1a54002800d001e018c16e8a990d56171c360837500a61b1c1cb80170d06247c0d681b90566105434443a584e627d2058c747074a02c21f5c4b907d51dae25c898a84bf12e412f475789722c923a9c4b915251d2e25c89ee8e9312e4469474394da02c239ac4b910fd11e625c84788d8b12e436241a78972069a238c47101611cb644180b08e5312e44504033806602c2392c4b90f790cbe19780b0892f125c058471d932a02c212dc4b904b50f1e1e380b08e332c8c05846f7927602c230ac4b90c291abe5b680b083ef07dc05843ed87da02c22b9c4b914e514c652a80b0827704ec058452f89721bda296c573016107d60fa80b08997132c05844c7898e02c2294c5290161149e29380b08933126405844c5898a02c226bc4d7016107e625c81f889b712e429644d589aa02c2267c4cf0161134626880b089a712e429844c3898602c224ec4b90939124624880b0871f12e41c744a18972136a1e8c8c50161093e1f2806301ba0b7402983d1049e1d1a1d2c74f008a010c4fd4085874a02141e484a109a61d4c5a08085074a128426987530a261c944c6874689a71b1c3a344a1874a02143a78063057a011428685110ea61c942ed888305ba09cc51180b10de207a43248ac287a31d3c03182bd008a03e4441874a874b0e943a78063057a011438e8be90bd6106c3a184a10e8e14bc44183d089430f9404283c909de0ee43a985130e4a2d044c643b986ea176c22483b909420fda1e8c3d10161128e2ba874e810b003c002800d0dae1d3c25184d30e3a14bc3a385eb08360212068c19301a102161d2808508ea1d0c0078005001a16dc2d585cf06661f9c3438c3f0ea51a1e1f285db0892160c1dc45ab87ca15ec2f887530bb61daa297c00f000a00343a785b7074e0e940318087010a23142bb80b10a5a106c5f584750aba15ec2f885990ba21d4c3f383190bb6112438c872908022614355872506122c02269c4a309a61d1c36388c70ea5134e03182dd0e9e128c1d382bd010e01140078005001a220c058852d07521f9c14484d312ae0c644d885cd0ba21d4c2ae857b08c2176c2248b77186613fc39489850d11134e03181e905ba0e9c043800f000a003433286670bee188c561897504d209cc355888b0d110ea619983a889470e9c1d280870a5e134c3a785ab0e96135c3a3874b0eae021423b85d909461d0c233837507ca22b421c84490b6a1d4a2f5c5770e9d16ae2d583d10e39) (q (ReplayFast.packedGroup 6 0x8241fc8a3f02a6078c1b24075801e004c2da85f10ab22aec60583c30ef612bc2ec84d7182625dc3ae80ad14b5001e00785f1002603f42c8858f0732001c3ca8c0b0ef615d426b827300ea1d74339c977182501d628f80318bb2240a003c58f0b2203f41cc80070026156433c8031095e003c26b85f10b26007400980fd035a15ec2ae8c0b00ea1a4414182ff0ce501f62ec853e80eb0a0c16f82ab0cb217dc32d86230ca61c3c4428053041207740f1807d00e919e607e819f001e17c42c9801d0506163c2c88399002606b42bd855d0cf2302c3bc8301055a194c32d88850e1e188c03a82df07a21a463ad897710c901d63bc807512ea1d6a03ac3d1128a01d233cc00f0be2164c00e82ff01fa0a0c0d683d10ce709cc28f82ad0cb2192e2ec89c280fb256c32c85f705060084329889d0e1e19ac442894500ea0a0c010827314fe147c449820d0eb21d7c028804b059e0c6403e407592ee277c16783190bb2007a007c00f100d010603a80408c7701d44c742e380ea0b8a03ec07500f918c603a88708c1701d44f5408d80ea0232072c07501c9006e03a801a8c0f01d431845f380ea25aa2f6c0750c9517a603a8b62895701d425545df80ea293a194c0750651161603a8b0a82c701d40b1455380ea18ea2a1c0751571018603a806089c301d4464441380ea177a1eac0750cf10e7e03a839e876b01d42f6439d80ea182a182c0750c0d01ee03a807a854f01d440a428f80ea1a420f6c0750be5075603a8672830301d44d940a980ea26aa007c0a9001e1f12036c385032601b409ac135029d003e00981ed030203f40d6858d0b22164c2ad855d0ab21fcc1418c0b0f1e0c0422582ad0cb6188c44787cb0bfe0ff43b9884706e225640078bbb095d04d603f81950002053405e8134830307b405487c5002603f40d685f10b2615ec13384eb0fe6207c3a687dd073a004618f8301054e112c58b86530cb61e7c14388850cd6188c447871105ca1f2c1fe81e1023a0ddc49f400f92f20cdc0074007800e00440ea40a981fa073c0e581ad0be2164c3f9891303da1eac46e83b50ee6014c05487dd05ba29ec46e877305ba164c3f9831f0512157415a80750c8e188c31f866b0c821d3440f8a69030217a420940a980ea23743b9805301521d3440f857b0aba2ab40578a6905a20b4c1828319020e07740488273040e18fc32086490cd621cc2f4828f0826154c2138871042a146c27a84e0802b0a2418f81e905ba295a009c58f0b2203f4256850d0026005454b85751225005607e85910b1e143400580150a1e0a940ea40fd8be216442c785930fe60f5414185430b0a14342878013002a002c07e8627061206d4139804501ae29444bb86398a6e22aa06bc2df01ae0ab22c2c5910b1e156425a85b5078622ba197c021174d039e16880e7065d150e0f685590b222ed446844bb8d2e1a74387861114b20f4a1ebc2a50bb2112c0568a53150d0f562c8858f0ab2225454b88d104550f4e26e892307220e5c028860e8773147c06982290a7d03f62c8858f0b2615640098015001603f418482ff096a143c3134089811220721cecc0b0f1d0e6600a858484db01ac04341fb8f4e23cc029896680f30304064879b07c21b5a03bc52104da14fa03ac83700f201dc03a883b07a6112456386b70d761a8c34281fb16b901e62a3807700ea20ec2248ac716de1ae203bc0750bb620ea03ac39900ee01d41e988370ffa15d44bb8769151a290434086850e1e1ba41ce85d9107e17c403c439d80ea0f541eb8aa70a72233441f439b8be216ba1ccc83700ea152c2a184bb0db218dc03b83d303f725dc520876880ef20ac03a856d03f620bc24384bb0db218e403b41fb905601d429b883f0be21ff403cc8c70b6230ec2838615077101de1ea83d316c901d641b81fb107e16341ce839b073201e403b807511de10e42d784ef0e420f444b2472186ea0f4c4cd8551153507ee39081fb0f760f541eb82b3149223642ae87d30fd216bc2b5858909de176459047218e4206b42ec83d707a60dd40d5839109de16d4341843914e11c861ce807500f20e641cd807712ca0f4441b4413860a1c8216dc56b082507ae16d81ea8fe313dc47c42538b12094a0adc58902b51f9e0aa8b188fb715ac493445f8ad2117a3e5c2df12e91e8627d87ca82cf05a40b345a58ad6169233bc56b11950d0616d83408a0b0b6c43a444f85c214121dcc0150026002c33b41fb906e07ec1e8882f0772171c3b443b983f60f541e980210aea135c417897710560f9448b41fb83f60ee416f876887731ff441b80210772113c41d43b983f620dc16c87d312ee20ac29b85f1077220fa227c57707aa0f4c20d882b07ca11242ed8ab483f70f541eb83d300421e8422786ad0d5219743088613072a130425d81fb0aa60aaa3d0c83707ae0f4c01087fd12ee1da402983950d021a2c443865d0bfa130425d896f0aa605ec15581e9036a1f4c1b787a08fab0c3449c44bb87a60f5c25d47d184fe0a0c2b2859d0fe51f0e1a483568487050412147bd831a0eb41a48c288beb08dc2518354846f08dc0a045a98b5217d20b3c16714611d5e14c83430ead1ea6431833503f11e360cb83848f0b09cc551452d8a5a310423847718922159239cc141069208e409484968beb17d415641a191b20ccc39c859903411d3e2bd85830fe6) (ReplayFast.packedGroup 6 0x46c0368a6308d20324344829503f60aca234c06d06ca1e5408d82bb03f706b40fd436582361e9c2e3806c82371eac1b28779000e01b4284879705ba16c41e885af0236185423445098f560d943bc800700da15d42bb83d100a605dc3ca82df0f9618843088b7d0f4a1c94234cb670f5d0d9600385af0b62115408d4177800e24ac524411b8a0e2bfa036c06d0f35026e0bb82ea80db1d6c3d5846912ee1e941f2806d0f5e15d42f8809b11e62a340a9811b055b23bc61f82ad118d046e3d3892d06b21e54199836481370f4404d88ef187e231c22a8a02813716c461f861508b501b603687ab08d21d6c3cd8977013621941e8409b8b6e026c3cb811b12ee1e9423385d906621e642648bd8866329ac62183c90559046e3d389770f4a0f942db819306b20d7c12b811b0b6216bc044835106621e54479892c8237064c1ac835f04ae16dc2c98820813710e42258a6b0ef2064c08d406d8f5611a42cf875b12ee1e941f2850907a223cc04d85d908ce1e6c4568439089629ac3bc85b10b6a15742c7859100da145204dc09b08d114264bb886501371ebc04d879a897f127c54644698f56154c3d3850909ae1eb422485db0eb61c8c4bb87a510ca1ca41f283890f5e2ad423084690f3616fc3cb81e90a9e0ddc1b984bf0d021a5c35b86e5186a17fc2418b8d0c0d17d61c4844906420ddc1b984bf133d16fe19c85cf0ba215742ca891b09b5154e00687ac897f15c435188870b7e273425f80df0301153e1c483e50fd914c64488ad48a1315d43d544a38c062a6a24bc339143510de29b8846882b11845bb43d98cb61964447887913050f3e48585fe878f28a40dc88b2878315f45e84337866e2dd21d3c71314b10d06141868c85f71cd43c942ef8a6e1a3a175c42908e90b0e2288a2c84db176442e424584ca1d4a121c491096108de1a9877c82a7043c0c785290e320cec2cb81530ba108761af835901620ccc13d8be30fe507861f28389133507562ed85408013167c181830f0dfe1fdc004879283230a5c48e413d8376269a097cb5114c62d7c4ff868e815f2ca458382c301b207842f0403f85421be40978084804709ec48c40098012008c1d383b113261a3c03884370a16116401f40a787b2029a01fc00900460e9c1d889930d1e08740388243039a1f2421b850b10be1424429802d12da064c0578776804700fc39c8191027a008c60a859d025a125c035807106d21be2011c00900e6053409581290d1e00b43318023049608641e080a70109064601f8739001225b40c98415094604fc3bb812b025a1ef43478c15039a074428987c910a6217c057c5db032100fe01f8415015e0f2460a842b085207541e7826d0291075605783c9182a1d9c277857910be10e400482e116be0f1c3bb85db1756198430e86410d722bc43e48bcf0bb60bec3f082810042209c3aa81bb175a154c06d82a70283075456140af8af2217c0578899010e091413484390bb605045d586e70a8102be01f8415001206b411b85f50632021c196806b0fc2091c0a482eb05de2d7c01687c90d1e02f405980af0eee2f3c4d386530cb622144478341109614c460a83bf00ae029a298c439085210641c7897b0ee2214a01fc12d182a0024095803f0d1d050600484ef04d208dc39c81410692087411c818d025215e40a4885f10ba2d7c27b84fd09e61f24429853104b630343f0828105b207a44fb854f078e1dda2a7c43905be202c4138755035a06f444c8853010e023429886a10c920914134814104b630343f081e915850916004896304960914038821d0d1e2b4c60a42fb889224542a782fb135d064616f8449037a13dc3f88191122918e616f8627861a0f6a2ddc021137515e622a869e845314fc11485388a5f1a6c4f943c7818602f43474399860e21b21bec5d901a622ec5264121823e04843184365832603140e183b306b202c404f88810d6902960528198865f30ec156c5150762116a015c491005612d2112c33910ce1f0a07ec24b048a027407e406f874e0d5c19a806f020d03f60b480fc81a30e8c19d80d10449059e19685ab06ae059c1a4425d8be2236a103c1e900a60f7c5618a33036e09ac13880a882a725dc23a40fd84ba021205dcc0d0b76243200ac37d134d004e1488564801f0a4c2c98b3504462362003c0fd000e073c0078013035a16342ae85590176025c53c876300a6005426b8471095e0e1c1c6837107261a2c3248a7f040e2bd40ee83c70af1005600785f101fa001c0e580bb012e1d8c0e78a7903a61b5c2c9801d035a157400a87cd0a5e0ad2066c3890aba221c58789a3098102ee07e80070396073c0e9800f002617c42c685910b1e15ec2ad855d056a0f442bb85b5071e02ec313827308b6147c0a385d9116102ee08c88dd015e107420c88a508ed01d60b5835c803f0b745714011865e1d8a003c0130b6a156400384af07861802003c0750b26003c00e8283000e004c2da80fd03a207240d685f10b1a16442c7857b0ab6157426b838f02a6007c4bb86e3141e1c6c3b280cd0eb202ec3af82d90021007e21c801f0e6a115c31c401f8506008418082ad0ca6196c443870f111e0fe42a8851f0bb212f42d2801f03ba25c44ef41538b260074141843905be0aac329865b0cb22214311888f0bee25140a940bb81de2fe405d817108ed054e029896f0206))) (q (ReplayFast.packedGroup 6 0x73409d412786b20d7c1a4816f07c211745318127019204ee08c82f108b1049e15d823d029102c627485748133000c3e2408f891e078c5d4407586de01b2001c0030eba01d43e48673011e0f4400687c0811f01d43e480030eba17643e389770f7e304c23383d10f820dd44c683e500da22b421c8add17a9000e03a87c9011e162405685d90f6e1c9c0298003089200343e08099070e11c42b3851f11aa02c41cb837306ee049c35c86e715e2034c5c68152824f176422485670a3e2354232846b10e6222453a85a309e60b8c31881e3020102c622485890bb21a0434186850e1e222435d84dd1592168c5788152813311242ec8a410cbe1a0c342817f11121aec3748ac90b461334279853308ca0b8c03e400381621dec3e380030f822af4003828518762cf2001c05300ea1f24047858901621dec05685d90f6a1edc3938375131a0e5c03686810d161a0c25c866b0e1e17f448f81bf0f62169451e8acd036619dc14487db0a36036400184650bc60ba2047c0b10ef601d43e485d90fe6023c3e38c4314d6164c22b845504562a5c5d283530f81023e3f980750f9202b409387b10bb21edc3938449001a1f04047810103d2135c09d86650d7a1a7404c80a995e228fc153408f88921fcc03a87c9015a049c3d880a9016217643db872704e609dc13781970132036c31d81ed0ce219f41898a070e021c1c342869b148228fc1c5851f011d065e224857d0bb2198433388890d7e2b242d184cd02a713cc02f412781761ed2080c4490afa014c2ec820b0c82191c32188890d7e1ba456485a30a6601f2058c0750f9202b45b340af83062a1c58d81008133014c51e86210c221cbc03a87c9147a189435d86210c2217dc30d88870f8202bc15e85eb070e1cb440c81e911362b0c2de85b9013102be51e861d10e61fcc0578377147e2e4c21c8a6b0f8d02be39387b700ea1f240588a3d0c42184430e88730c4a014c2b580af064a0c9c0a983b503e219fc0f4838b072902be2b582c50582177c057828d051607940b18a8114de1794314812682a715ac193854309562e82058c2bd07fe0f941c680b113b21cb434c87c081631ab42fe8a3c815301d43e48467056e1bb43e386a314d61adc4ed40758f6a01d43ae872702a60f444bb87bf07ca0e242b680a90af616642c687b30f8e176c2248ab508c216fc3d881e90bea113c0c9821c815301d43ae815307a225dc3df856d07120f9405487c70bb6112455a84610b9e02c419981970f66087458e81a8815301d43ae815307a225dc5ea8abd03c2136c19d80a883c31efc2b683890b9611845ad415380ea1d743e0857708361efc006837507ca1f1c2c681e102a62f541fb869d10f21d1c06ec3a300d901d603a8576815323bc61f842d045501d63da83a904d201d41d9877a811f07a42b78885110e22a444d848f015101d603a87c1075209cc03689e30f8e176c21986c30d7217f444483d115b225d43f9875717fd01d61d483fb00a609cc03a852700da00341b287c70ef616345058b3d0b6101d61d4827300da014c03a8a5f001a0d943e3877b0b1a2e94505822a80eb0ea43da805304d21efc23780750f622ffc06e849706320cec199808f0f661dec14481831389125e2e889fd0b990fee1fd83a880eb0cf403a85d088df28ac433849687f71ed400687c70b1a0fec139806c875311bc1d487c100a6128c3e3858d049a0dd41cb86830b6221cc4738934894713dc0ea446f87521f040298b9887530f4425186ef0d7e1b9444287b5075211bc3e385db0892244423d817b08c2198c2e785950ed60d6a331c31906720ccc3d88bff15a21eca237c6e90d0a29041c487bf0b1a231c54b875308de0cec2e744a38752145c29f853d0bb613bc46387c687530f443da80fb083a0ea43d984a30f622ffc14481e9158618fc32388850d7e255c18c89b10ba21f1c23085db1729128e47d85bf0aba1034565448789de310a1fdcba5187e16c430a822a865f17643d888dd065e0ad415980c707f61b743ec83e106a72634036432f86a6157455b8125018e0aec0e9832e83c30e24243837509460782301c5e501c207b22ddc4651685108e1da84228b430a9460487728aa730043b94535947229fa219c44d11f905c6219817108e911161b682b8875706b42d04285800e16c212ac25506ad07ee1d5830f088a0606142857f051d046e0f58b8480db1eac0fd855311e60f441b9837700da014c08d87ad0bb62be45a88181150e2bdc3bc418182361eb4224879b0bb601b43d5879d0e461adc36186b9110e19244398bab14ea27cc53783f909e61e940c085470c62078c2bb84bd0a6a147c10587af05ba1cec3cb455380da014c08d87ad072e1a0c4398b9283f701b4029811b0f5a11245c0806d02361eb42ed879505be1e6c0fd844904d21e7439183730aa621cc4b98bab09e602322a9c06d0c3a1b1a284c1e90b7507ee08d87ad0bb607ec29f851703aa13f4036879b0f3a1c8c61984490fe61424361853307521eba284c06d02361eb42ed8c330fe60b7c029879d0bfa192402d810314fe082c0dd81dd054e30343cb41fb80da0b7c029879b02361eb42ed87ab0de21ba43248685137a29fc10583970f4e06b40ee8371008a07a43cb8c0d18661e6208dc79b00da07ec3bc811b0f4e11a6029836588962492197c5af065e16c20fdc3650f2a) (q (ReplayFast.packedGroup 6 0x3ce21c84490b6210b2027c0f301fd00de07f83750aea03f407d831300da06b40e6810912f629c434e86b90e2621e425284a7090a15141b38489006e13dc216403787da1fcc2ec8925099a137427c8037009e017a084c0fb00f215dc20e857501fa16dc189806d087211242168a6b066216c42ec8001032e298c0c683830ab604241b5855481ff01b403c831303422f5c0c1844b01fa176407f87f302ce1f64112c2dd086103fe0d0806d06262f5c225818301fa176424186b910e60ff41b986c30bfa1adc3878137102e03ec2bb841d07fe15d44f68a8d0862014c32f82dd01fe0e1c1c587d901aa19ec148865505a20f545fc83190a3617120d0c0fb00f215dc20e857501fa0c4c03681cf069e05bc1d483d11492158c14b842d04f61fcc28f856701ee11242c1874b08c2235207ec0fb062601b42ba826101fa2d7c429879304ba0ea42168bf10fe503f613080790aea15dc07d831300da03740d082250fe6042420e80fd09ae08f45eb813717e221442f8817481fb03ec03c857700da0c4c2ba80dd044a1074084817b047e2a340e7834f04ba158c216827b0e961184239847f059e1ae41ab8a8301f90afe18c8a5c84f7176c216426180da0c4c07d857501e608fe21c84490c5a10b211eca5f098a21da079c053124901e6079880902a601b403c85db057e1fcc00683fa81e7054c036807902de200c234878080db0aec0e682b5052e09ec55b844f0dc60b7457c869500da2a64355406d887e08fc03682bb01e608f4167818d029d03ce21f827b056a0a5c15d81cd156e113c37182dd06d60bc42b1827f155a0d7c1ab83b301e6063418c83eb08ee2cdc20c86b2847f10fc15a82970576073413d844f0dc60dac1788ab70aba158461687f302ea16bc11f835f06ae0ecc1d683eb04c209942ec801f09a9113e21f827b0576073457c82b5052e1a54178855d089e05d42d78193047e0d7a227c00d002d10fe13d82bb039a233c36b44319512120a07cc7df0eea03e4424442d8eea13a42fc440f8baa2b8a1fdc3a910050cc619885b50b62032c10c8271168d0fae18982b505760a5c0e6868e848b163c1f5412791de30fc2d7845b044e10a421683d1048a172a07bc0f70212103c205840d160501b6093806c844f089c5c74225844a01b2007c227001d097612e806c8047008c036416782ce01b207ec0fd00d90226113808887eb0fd40364125824a01b2099c13300d90fae5d2806c800b001403643e187d601b21efc5ab00d90f4e1138880875f089c5c343a9955201b21d1c8e900d90e762fd806c86fb12dc036436f944201b2111c22704450926124806c869f26140364349844e29e2198c83500d90b3e1a4806c855b28640364117822e01b214eca1500d909f6490806c84f7241c036406b80d601b2034c06900d908f611e806c847308e4036427984f201b211fc23f00d909c6285806c84d7089c28a407180e201b210dc21b00d9076611381d88497089c13e4247848e01b2039c07300d908ee288806c8433144c0364207849601b20fdc50f00d907360e6806c83a3074403641d784f601b20dfc2dd153101360268ac0836f0cb4362410583d2014c1ef8207158628cc0db881904e209ac2f2810503d9066613284da82df05bc036418b843201b20b0c44b08ce06fa0afc16102bd0026004880a82f318641cf4169869e01b2041c083090104c64fc82ba81a322240fd409d8ee602060528c3b0b6215d4098808109ae2af430a8054810304c40d08577083a02943b783a90e3205e40b48175055a10c41d883e101020e8c04e80d082d302942d784ef0b622f545078ba500da06e459d4131814a16bc2d887770bb204c45078507174a075a098c57502d22bac098416980de1d7c3bb8761063e17644f280a50b5e13bc5ea837d07a21dbc1ba84bb07f902061f0857500de02942d884290c2e16bc1d881cd047e1b8c1ab835f07e605a424e84c30332172c04041758b6230ec22d413191b20cc46218a6b039a144c11d813108b50296003876f014a01b42c68c390eed0296037875f014a16343bb85d914a2144c2c987610eda2f6438b85b50d7e276a052c0070b1a1ddc52885130b261d8403789e5014a15d43b940a587fe1dbc2ec8a8d0b6a10e453883750d061c4c1e9406f8ee602943b185770aea0f443b7839d02ea1ddc2ec829d0aba164c528841d131a062c03684ef00de09e413d83ae853b1dcc05287630aee15d40ba87770bb20f441ce876f049a062e4c4898d0d9a01b435f84b906de1d640bd8a4482eb16340c5833911f6131c16782d5053a10340ba40a5871e0fec052876e859b098c0fc40f1883a1c941a087770cb2147c32540a58ee615d40038577050a2af461d85af083a283c02a84a9085610a420c85650ec603c41668357014a0d621fdc773075312fc2ba439d835a2844524875c871b0e7402f84e10c6a120421f818886cb041c1ab43538f4221ec5d7432589de13fc25a81cf839e01b2189c3e100d90ba654e806c858b060c33642518a82094429c42c1985a1fca153c3d110050a365078758851713fc3ea894883930724036427786162c5a115cb5111ba152448982ba83cb13fc18685311359078e5848ac483c328dc03e41bf917e17fa0d9c28306022c5a0d4c2731515065e25c806c82df001c46d4153812e1d8a093c12708ba0f8453181470576) (ReplayFast.packedGroup 6 0x3c643580f084db0a44487825584aa0b42130c44b00860c2c13981b500420a0c1a086530cb61964335870f0d7e1944317832304a62f840c2806509ea0e3212ec28104ce05660da82730e0902ae0ac80aa84270fbc109425b8042160c141889c847f309c07a4125862615240928af30569053e0a780f4847b15c4144860c81cb0a0c0108b4f0602094c072421d8bae0f6a0a5c14b01e9085622a80f484270a6459841fd863e0b6a0d5c213042a18c20b9cb6b0f8d05a610288088273110c3418375072e01441c887130d72198416c81390a46146c0b483b50c1e17b44d041698bb200840af87e7090104e616c84430d060dd41cb87130dce19840de85d9004206ac29f85bb09e213e40fe82e3064e1bea09ac4670ad2176415286a30e1e10145ec8a5901aa18f4197412f85061624233859f036a0bfc1e780f503260e0c1af835901120c6412b85c3010a132404f8439026903de329870102d102de29b8848816b204417e82f502e602da030c30d036a0c5a004c06101ee1f2416c800901690346386865d10e902d6068877710be202c42e80f70f9201841408977109604bc07a8277036602d2097c3e50be203dc3e485b10af22af409740d181ee1f24030828101a203d4004885f0be216bc2d884ef0af209c455e885306ea07041ec82aa81a304e4429800910be03440b7400981ee1f2400485db07b504e610e865b0cb221e444780f702721f2210ec0f70f9226a403041c3800e0ba2098c6e103da149450240b587ea1fda030c7e100c202d42ed885f02de04c2097c6c110a502d605a80f50bb6217c2f885af0b6204bc2bc850710a502d640580d10eee03dc3e4830b026e06d41368977109623d41e7885305060f4405a87f6832f0a0c2c1828a81e322240b4406180c21f8407a880b01e2065a0abcb770906055c30340f181e2070c42f420584e613fc0ea41c381ee1f24004817588922b7a078c80b032e17c42d78c3b07063054283898d10a5018603087e081a303dc02187c880c303dc3e4806110be034442981bd09ee0c3c22885a881a3018442f885d101604dc07b87c907a202d400e82830b06274c07b87c908a20c3c09b88270eaa0b7c3bb852d016a007451689cf0b02160c34186b90dce080c10081bb036226e40c28483072e14fc1f4817d0a3902fe187886b01a10186098800710ba03dc3e488270eaa16bc61d85b102de2af42778273036a0c2c60a8421085610bc40583d10aea15dc0ed84a9003a1f4403080f1079e02fa098c853025f217440580f70f9206f409785c70eed04be4bb812f0209019613981b500c903de42e80f70eee04c404b412f91ea212a07bc80b10ba00dc09780f702ea214c0dc81a389f625f20bac17510be15d42f8892b057505d60d0803681ef04bc42e817510a604dc07d803701ee217c0d0c4ff06221c0a07bc57507a20e3c2bb862d0be205dc0d085af08b61074254842b0852064407b841882eb04bc42e8037037213ec51a8c3710bd04be42e803701ea04bc42981b909f630dc006885e82db02241aa4131806e04c407a8a631322064c06281c3025e2d4c0d181d9005200940a486f302da044a098c137006e081442f85750be216bc0ba822716a212b40984205806e072613984ff12861c2431781d48343001c61d40f581ea1e3a05ac299065a3034486825b05ea02d44a74181852a195a0b4cab3079a0602093c88911ce2a542818b968223183c5208606816712440038a49155a004c059836c820b01d4087833504f20d5a07ac1110aea2a3407a87910aee15d409387930bb2044428f87830e3e05bc17d82730a7e106c37286f10eb222142fe8649020a1df40bb8003015a2a7a082c05305ba2724082412781ea1e442ba8111151a1634093816e822303d43c883d10f1605a400181110be20dd42e3875912ee1e241f2892c82d303d43c881110be21e4c093803682230f443c58111000630e401b411181ea1e441e8878b06ea171c3ac89770f1217641f2846711d622b421c8111125903d6006878b07a2176c07a8003006e09cc27f816903aa1b9c44487930f021d3c5db416981ea000c01b80ff89fe0f7207ac0f5001a1e2a07ac0f501fe25dc3c440ff87a203fc3c983ff0e69040627984fd0c6103fe07a85db07a2008438f89770f120e2422483e515de2ad4230878101fe0fd42df801d0efa160c0f485f481eb1e043ac82df054a03d402985db08920f6c30f817b043903d61e887930a3e17542be875905be00843c1871f022e11243bf81690efa07a41ee810111aa13cc07a4169981a0cb414c890d04b61d24077894e82cf28dc10241178bb630ca088c5910b6a09c410c87868213045c14c878c81ff0c341fa8a0c81fb07240b440f380de1dd206ec4470039031e1818307006e000a05fc977109502061448adb063901e60e781fb096900de0368081087a01b404080bf00f20c4c01b8ab1018e1aac22589770d660f941fc869b0d7603744d089f8810301e401b80f3010200343ba40f3806e01e4189806d01fa15842ae8563052e0a4c14885770aea1fcc07f80810ede03dc37180f30eea0f44017858304f6107419284150e9503fe03c80fd0aee01b415882970626031c4bb81110d2a1acc37b80dd05dd03f601b831300da0acc1a781cd0ede02fc34a404f84d21c3c5558356806f15d407d831300da00dc159855d009e)))) (q (q (ReplayFast.packedGroup 6 0x30ec1138909026e07c427284e307060dac0a4833d032a0bac1af81910812027c163856501ea0a545eb423b860e0d1c0e84229860e0d1411441f58b5e16c461d8271042a24220e8c12905f10586197836a80d301a41e483bf143a081a011c1d10476008a087c85b03ea05842ec810f131a0f4442841f5870a0a443e3824310b607d41e8873e83eb0a443e3827f12ee0f3c4244161870a064c083855d02c20dac1ae8333049505860c98074821f01d41c2856101f605ec0878193006607d455780ed050a17640b0428586661c72132c0710186053a121ca4b06160c0408487f48453062c17b421380d601c4043836f002e0a8409586f883ff21bc3648a2483e30a4c1988a1e83cf0cc41b64149867a0cec042413d865e0db2065c7f305fe0262016c2b3056a0f4c01680ca81730e442da40118022201a022c1bd125e2552009c21b026604b417e4011808a156405c80130f6a00843fc8733027a2ee46118977100214dc1218873111217fc00888090bb611244db8148802300444018045092615642ba84a90b5a0e441d4413d827a01142ac80111006004c3da8175101215d425485ae82eb0c342ed8174827b02e400987b500421fe43998213101204f43b1844912ee20045e98242811b21cc0468972827b014c00987b5042620240088803008a124c2ac8485017200843fc87330bb6112430f8187027a0664230847b0d7221cc4448973175629bc51f89af14ea0ba40d884f30c6104f622483dd0a3e15f446a84fd09e62c5402f807d03ce1b443724045808a0044401816f0022200c09e87cd00261ed40f88bb912ee200439987f9004202e412188730bfe19341c4853707ca01140038349036a08a42308abf138e1aa41b983770c22184c5be8c3503fe130428b836b06460d0c3f1847505d60bfc21085ad09de104a114c007157a06620f8c13d0f9a02e400980111006011400387b500421fe43998265069206d40f88a7f0ec625dc40085370452090e3528683157e114c1b98242845321ac4ad814982921f8a0f8c0130f6a099409e87cd008a004440180070c8221ac439895b0fc60a642b283e307f210e4142413d80261ed40228011100602e416c81e9027a126c0b7413d8452176405c81e900261ed416c80450022200c00380210ff21ccc31f8641110a1a8c443886b10e614ec18c836d06d6118428b8abf05b620042a8848f091a25dc3b181f1027a29bc1db8630845302e40f480130f6a0a0416c80450022200c0038265093618fc3208643110a21ac374853b112e08a418c82fb0a2e0daa132c045042700440b78802808b02e4008880300261ed401087f90e66202402287cd18460a042ed844903c2084c40083e50712153c1328ab506e605a412141e1889207a41ee851f0afa230c27e84f311aa017c58a81e10c11084e00987b5008a1f3405c87330ff200444018809184607a42ed82a70516035429d815d08920e3c10986410d721b9c304847b171a1184194841715ce106c3b142a788921984109c16901e103f626084610a2e0d2a022c8090172004440180130f6a176c2248aef008a25dc3b18bb900a630cc34987e3042605a430e868302060e5c06a837101fa11e20b4c87317560eac4b940459012112401087f90e6620041f28537071205a455a832108c20dcc12188890b4e26dc2bd80450fc5090e1c486d3048509961c4844906420dcc01083e5156a03dc078888704871a0c28c86cb08c505a63dc830705320c8c04bc0970ac9054e1f283f681730044153409781720be2008c0970ec6004c3da800d06ea2024008833f1259004600987b5012e00420a4c3230d89025e00985c70f690116191836c805f0b44206836c8027025c0a9803702d200bc1488a49008a200c0a4849916f2067c5fb80530e8e0dd43668637111e0e4c607838707c613540098265064e311c1a64149805a0762022c09707a100be04b82a7005e06b40a98af5006e13ec1a48736805f00dc01783af02a62bd401b8349029100be0b4809709ae090c022802f078905a615d8153155a2bd401b81ad0692233c15a82950dae074c0a4c80309f61cda04bc6d502a600dc04b814902d106661c1819906d905a602983490f9a2bd40f4820b0c8e190c31186e912ea0eb40b443b397561b9a04bc09714850eb6003828518762af41d4c215084905262b98a48826f04dc22d40cb826e032a07ac14901e905360a680f4831b063407a406b80d603d2038c07101e905160a280f48187030c07a40c9819203d20a3c14701e906560ca80f48327064c07a40bd817a03d2060c0c101e9031606280f480e701cc07a439188ae03d2096c12d01e904a609480f4827f04fc07a412b825603d21a6c5b706990d462db8350871b16dc26940098ba600221c1c5cb00110db62e7800886d71734004434b8ba200221a2c34500110d1e1a38008867b0cf4004433b867600221a1c34b00110ce62398008866714a4004433186660022197c33900110c9e2e4800886470d0c004431d8b2e002218bc59500110c1e2cc800880830b7402040d185b20342066c56d01990bee2ec83b885e30c3c3f542ef84e60f1a032c30b00c9023e2b3808e85d3176c56442db8ade22a2158c56308890aae2b38a08827b0b7c09e428b85b21422099c29f026509ee01b8a8484ef163c13b4125806e049213bc50709d909763ee825d0131) (q (ReplayFast.packedGroup 6 0x1140008099005a004402387f3019613ec139805b00ff176c2c1899880b709cc27d835315ca0b64374853d0fbe145c197810f02c20d2c03f855d063a25e423a40458132004400085f1008a0e6c2d8824309de058405c838306d6032c19e82eb12ee016c16f880e80b713ac11440458022000404c81c1103e13ec13980470fe6032c141809f0ee6168415781ff008a196c327837b06fe188c447805b14de104a04fc19306a60d641978266801b0034000402d800207c4016824f038e250a016c001002200b404f81f104e6069411b81e9022a0b74367824f8daa216a08ac77509f6176c08a80470d921fcc383839882930d5c1af8195029107c6008809f034a17c42d784ef005a000404e82730daa1f7416e8b2682d70304064824e81cb1fcc023c307066202e41b6835906ae05ac050402d800200b436a885b022a1b243748204805b004404f80010be216bc2d883c901ca09ac0f8802d008d03962f885b10486026a04fc001013203944c38273151a1b243748575013d03960008099002217c436a84fb130e09cc34386c90fba1ba4072409f8946216a023c1a50fba07a40c980c506b20d7c1778149013e011c13642858be200b2061c0c3017a1b7a13fc0710dbd026e1b5838312ee026a0a2c847013205143ee425780860262121c5af1876138c135423b98760a8a0fcc3170ed503a6074833703f20a6c1684239865e0d620f3c30703cd08a61ba8044825f0cc412140a3806e04943b94075847608a40424013860e004a000c0750146214400087c10472177438586bf0e1218bc383869b0e021c3c2be844d025e0c3c01088170e8a11041fe83f1078200d40c2837304022cb429f42398146214403a844d025e00043e082390ede092e0c182df086108e609780a310a201d422680010f822bbc401830f102e1d141fa87ef0b060b0c2c089b9139e2e2435c83e9184a120c23d86b102fa11b2066c461027a0d2c28b80cc844f0c3c228869280eb00043e080a310a205d403a41e5836a07920fac0f505f20f2c038836908b107ae096812908b202140c582ac825f028c2ed885080eb01d4427406980d6053c07a812d025611641568069025d04ee0c98355059e04a417a821b047203d40a680c3017a04ea097c21b027501d6051885100ea00043e0812f0fde0c0c460884312ee1dbc056821c825f200c0978195031a021c0a1c2cf06ad04be1ef880280eb200c0518851089200043e085db00ea1fbc18189b70e1a1974070876f0a0a067c3ec40e183260d7c1ac833d059d01d61838331017201d40c680a106ad01d61fa876f060e0cc41b680a310a200043e0807506b61f64167811b0672210a051c0a3100502ae2c380aa80270a7c00940b986620daa051c0010f8203843b782df017206d4051878481cb14f428b816081c3213c07087d90aee15d454680e5021a00ca072c84f01c21f644bb8843017200043e0802115fa0d643f7832f0bb204ba070c0b9109e09cc000897710861f040da80a3102e0a0416482d9079e194c32c8193110a17dc1ac83190df61bf406f80e10c16083205cc0010f8203943b782df017209c410c89090b22028c2d881f508721bd430e87ca81cb0004051810517fa00043e081050fb20a0405c8271043224242c8884f12ee07d458b8842816b17cc0af8142814700043e080a305be2ff43b781050176032a051c84f00021f0405189770ede02d406581b504e629ac21c8832816b213c05189770ede02e400087c1048a086448485910b6207d421483010fe6296c2ec81e6814702e400087c1108603940658227061629ac2c9843907222424273895d016a1f64051876f028b07ac4f940a3832610041ac82570496028c08980c3017a0514618824e81cb02e400087c1048a086448485910b6207d421783010bfe1fcc35081db0cba17f43ec89a7080e0fd450840b9968a0a1448482a1054e213c62187ef01721f6400080e5015a1dbc13f810481cb1764225858900021f04180828300422c5c15482870dea210c329861d0d721c4c4bb866b030a00d4072876e854f0a14153890885430a1448482a1054f17c461d42a1857a00043e080b918861fbc18082830b6a10e44278bfd0bb200043e08b1710ea210c32d8977058a1dba142c5910b5d09fe2ec80010f82205c3a2826084db064c0a7811301ea08544af40018002213a121c293045208ec1678085032a0d6a0d6c6f9025202120d2c32f04d9067e03a818d032a0b3c1b24147832a0212000c00110a200dc27f81358892176c01b83b304090226384862f040900b62d885af1876089c09b4001826a000401b8147044e00b42ae8088828f00dc2d7855d005904d60008243100600dc4bb884308960f941398147188616bc3f785f1134204d435b4147889613bc11385410dde1afc4d085f1011316c461d81368003090c4018037000215741488297052a16bc3ec8bd70d2a13bc15d81ad004a00a413980890ede25dc0c98113102203d2044c2dd0a6900061218803006e0ad415980c517ae067c0d28273000208541c88145028e24241ac835f0b1e30c404482570b5e1fbc27784e304fe0e0c2bb856508120baa13fc3190b120d445cf857715220b4c2058714800300dc40182b3056a09cc062876f035a090c2cf8a6b000205ec0c68195010a21843ec833504d9090e40180370bb217c42bb85b10b5e) (ReplayFast.packedGroup 6 0x256c3298261110a19ac387892905ca2f6405540278036005406587f3013217643ee856b0ee6154c57685050ca6196c44286230c6e0bb200ac01b0fba026414080090bb215ac40f8015036a0b64139802708960c2c4fb8973050e270432086b90e26153410680350c15009e403827301320b640da8193188602940878215004d005600d80990fba1d343b98553036a00541de402986160f5a013c007169216cc10b84ef025a008c0a58059004e0da44d382fd0cb2083c3288230803705bc004c80710b60024014801b0892176c10284ff0765006e15284490fba207c3a6814301460b742ed805314b600943f9858300561c3438387090e1617f432486850d3618bc35f8acd139229041cb8a3f15e20dc4255818d0412094400d804903360f9411e402b8b06014c2ed82dd035e11240a18bb7159213bc279818d00560dc410383970cde0b3c34086850a8e0f9c0a888850d760f544b08af1060901c6082808706e213bc57440298012216c3ee80290afa175c2248061840a13fc45e40298bae207c0a1812501460b7415b8847083e00a452d80250fe500a602982dd0afa175c2248029176e06341b883970cde1a041f181fc80530b7422487010e0e1c2c442869b0d7e24a40548710804b09ec093400990b611243ee809905b2079442d802500121f7404c82d90892176c0e7885b0bb60b640108449103e1d3400987f30606078c07b80f1050e221435c86e7184a2584040813103da13cc498401383260c1c1988013018600a4038811103e900263ee809905b211243b9814503ca1f743a6877302360b6422481430bb60f6c619830f0fe60c1c1988013083e10c40bd817f06aa075c1678075067205a460180090d061b9c262808a804b1f7404c82d90502216c22485d703a601843ee885b0bae0b64224802483a71f7404c885b0bae0b642248773186618e43f9843102f60f7a0e7c30f0465073615d80f5002d07160038147008e0392088c06903d5022e04584cb0389022e0a184d1099e0e1c28b8c350a7e09bc088407981ea022a036c1b9000e16cc0a1807907861bac03641978fe606d40cb40e78c8a039a0e5c5db089a26920e3c25b0fc907160a181f6838717740cf4025934a00920e0c1b516b1008e096814c8003008c000416982d200020dfc277000102ce059800083030604000407980f200020dec39d000106e60fd8000835f073c000416f82de00020d1ca13000106661158000832b0924000418d864a00020c5c1c3000105de1a780008037006c0e2417382ee00020a9c2b10001051e55e8000800f001c000402b805600020a1c491000104fe1e880008273180400041338e860002094c9130001049e1d18000822b0df4000411396a20002087cbb500010416259800081eb074c00040e18396000206fc381000102962868000813f12bc000408789620002042c4b50001020e24a800080ff124c000406789fe0c4449e40498716183c33e81870d62020a00dc49f000100360c68195059e021c042818b0092091a000c09f002201fc0528001020a01ba000c0a500fe037c01b80030036000400681bd00221dd403380c587c20422052c07f01be00dc001801b000206f4052806780ce1fca052c0df018a01fc01b80030036112c00081bd090e2cea00dc07f0022067c000807f01be00dc00185c70035027e000807f01be00dc2e380028037000403f80df006e000c0de80210036004406280e105c2027c1b08367086a306204fc09f003601fc00880df018a03842ec8037000600043af819312ee0d643eb831908860e9a04fc07f01be00dc001801b00220314070828305c209142ec802100020b64571831f01ca02944bb8139007200ec04f874081cb16c410a823a81c309143f988e307ea0a3202ac21500a9031603f80df006e000c0068751104603143ef40df8036176406f80e111be0002070c07f01c202641898a6900d9038600085c701bf01fc3b98011020a01fc0518099103e1f743a680c58036000422181390da60e82038c14f029601cc038812b025a085c06286de8193073406482b8816301cc05840c58b3604ca05cc0df0c0502c65d98212813f117c165407f800230e400d404d8ad61e8a024c13f05e900fe01f8359031a050a01fc33d059e0522014c1d7059e09e4094803f04fe03d2012c3f50fe5006e006801b005200dc42d85f10022006c0d280370002028c01281bf0fb900a600d80110002012402680290f8e0fd43f981bd00cf26041a0405b88520662026c049000202640de85f10896093459d40498036004400080990092038462740498132006c00085f100920e6c10c82710b6208542e380548093006c0708010804b09140f9401b8036176c0008449024e1b9c511401b80360094142802990b602c43ba401b8022006c0d28237004a09cc00084fb037200a439e87748053004400d81a5046e0094139800109f606e439e809c804b006c00084fb03720044012828510b625dc424898908960dd4366888f02a500960c980c5056a30b415d829503b200940148113029e03d4217895e808b06340a3402d860e02e200dc099003600040e081a2803700440728001005a0264022805b05fe13ec139807f04e613ec17f81c100421dd416f8baf03fe194c32c864f110a17dc43c848b046a08bc1dd8173035e012402682110036019c56b81ee80b7))) (q (q (ReplayFast.packedGroup 6 0x1b401c803b0e560a045b0406d8002147c58a808d0dce01f2035c0010afa0ba427e873080af00042ec851f110e1c3c04785bb0c61009e000830d0351004e1a581f90279002e0e087c6800b001404c801302de015c3f980cb0506009c0da800b079e211a028c001071206d414182d903d2307403a849b06f2012c028863f033a02e2005c001002600140b7800700160974197816101da25e4020c2d505360b32019c86b0081004e0058099000a000442d8033089a0c3c00985db103e1d3413382d900d21fcc1418ad90b061c0438687090e1619ac32e862f0d7e2e34241818502fa01ec0f6867506560b9408f8c25068100ce000885b002600cc27f830d0bb601ac3f981650b061c2c04289990d7e148413a80fb0e9a11240ab403384ce0cbc019401390b6004c03687dd039601a43f9406d8026000442d85db103e1d340f480bf0cc21904373828b0a7618245c6815d03960ca2009c85b0bb6004c197803300d2065a009c00110b61f741d287dd10b6176c009806d0fe501d6000831b0a422c7a036c30301a211244db406b8326176c198835504d211244cb400b81321dcc005816f0086009a02bc007188629ac026c05b021d002e3b98099000a216c2ed805705be189c00087730bb60b7c02684a1001601b43f940578002216c2ed80990ee600143ee8553009a014c045803e809b0bc435c8432808b064c11c40338002064c019400b80020cbc1838299009a069c13e829d06de30140e88075001603bc02282cf00d6015c08c80a680bf000444289e7000207a444286a3110e038c201838901f900a623081e6800b0004048874d103e02642ec8537108e00a4002805f14fa1fcc130802680bf000400285d90a3e017c3ee403d8bb21a0c35c86e70e2600f202fc00104e6099c0f4853f146e126a002c0010a6e211c2ec851f0ace0e3c0dc818b0872017c00280ed09421fcc03b85890abe23b446a405f8002017c0c581b90bb2147c40f874d0fba128403b848505b61b6c36986d9110e197433488730d7e1b945c68267016901de09c83c3013d00a604c80910ee602b403b8029004d01de2ec8a5b00bf00040c581b9145e0e4403f84a1027100f600085670a3e16ec069803d0a7e01dc28084f504ea17a4270805f02aa1202048c0010ace1d3440f885b013215f42eb84490a3e0f7404288d509fa13cc23584650122070c38482e31385024600085d7103e1d342b387dd0502099c0f0408b861a289a042c4ff061a2c42041c18f02d9016e00083b100b50206000851f0101009600087a904b10066000801f0fe60a4c0128019021e14ac517821f071a06fc110816b05810206139853e80e700040f488871716024c4a982aa80d3000419783070d89019622682f1134a18743f98447169d01763eb84490a5e2c3202cc0010afa0b6402c82410fe60c6409d4059881e0002024cbcb000100ce1aa827901d20b3a011c0230ac2020c06482f280330a4c1d8859d009100560b8825f05e9000609f800080130a5c06082b48003002400080b310b600240008291002a07240bb401594922ab406081288003201c04c8009002a06d4000881f0e9a09cc01980590fe6032c141801908960d04329865b0cb219ac4478651084e26bc53a83f907fa01942a88377035608bc11682e709ea017408e81210b0a077c3024033802a1dcc12b8019804e000200ac16f0003026442d8175000100362ed8aee8003201c000885b08920264004881f0e9a04243f985830606003419780e70032176c4e789a5145a16044dc820103621b9c1f4810103a9003642d80990002002408487f30606160c141844900421d342eb8a070e021c1c335870f0d36094c491800d0632041c2e089330122137c2c2400d8002002408487f310b6175c04c80210606112450387010e1e248c141866b04a61c2c35f87090c5e1c1c34d88c1108e03b4019874d033e0d740c2826917c213cc2c2400190b6112404c80090ee6201c2d0806d00a61fcc196829d001a0c1c2ed861f044e05ec0268001042d003604c88070012216c03687f3065a0a7414c877300a616842248143043a175c1f8804d0346085c006807302d21874320810301aa1abc16b81dd00d2037c1e18015061101a6420808480030cb414c827d03b607440d6812b059e01a400080ce80db045c3b94059800e050c14c8a7d065a025a005c1150015013614c832d047d0126096822311b101061858874806b23740898b05039900ae07a82ba80470a5c06081bc802b04ac0a6400f81620994011814f017a005c10d819480131f74004800f002a00ac003881f028605bc0cc82730b5e16c43b984ef021e10ac21483f303020e0c36f851700320104378853c80570024013c0070b62051c517401580121f7440f809905020b6400a844b02de06d4139830b13ee25cc14386610c821ae4106860b02be05f423e401b800e051c07240158012003c0e28806801f002400387dd0286176400a819900da1dcc16e8273083e014c52d800f0fe62bb442381910252006c277810f0a820fbc0fe86e48037001c2d9808507220dc4375839702a607f4340400f900e01b400d810f025a003a00dc1990ee614ac21c83910036211c1f289a10d4e013200dc293000e050c0c88133116a054c3758084802b17643ee856b103e1d3404c8281003600543f980cb063e162401380fb05b2) (ReplayFast.packedGroup 6 0xa009c00d0332000a006c003001a1f7411b875f006e004c0d087de8027001400385b1028e30ec02d8a8e801b00140068013001e15d400a80070b6230ec02d8136801f001400740138002004c00181e9000a09cc0a480470fe60a240048007013a051c16e8ac30ed618fc15f836a8013044c00480170bf200aa009c003006e05bc42d400f90b6001c2d7804d0b6100360018449001e176c4f0800d0145003e0008449000a176c007820500c21b942a58583110e0b6c3f985170059003e0008003000a00dc0d780a3025e008c25080530fe6160c038400580020014005c003033201e446e81130a6e25dc35940058002147c00180050fba08dc3af803704e600c2002c005000207a428f856700061764005800f006e09cc089853f0dca221c38784bd009212141f687f2801f000c2ec877313c20062005c00103d2216c3ba803705ba014c139820b146e14fa002c5d7000a1134005800d86222b7a005c005089a175c001803701461f740c18224800b000407f8001000600dc0d780230942021c27783dc8007002c007832f0006157412a8a1680070004005800f065e001400f80030106004c2bb813d02c211d41d884db0ed6098c1ae810d05a9000e00080050006006c00f8013001a05bc1fa8849003a17fc1c48283060206cc34e83cf0c22080c1ca401f80260014007800d0036000c00f816f008601ba00fc0010eea212402988290f95004e002800f0aea003400d89770026001c00ac4e90ee9004e0008005001615dc197813d02c200bc2068040801f000400d80050016000c009800f061606d400a87d707120f3c570802909d5005600082d903d2126c0198640801f004c002800f001a006c001816f07ea1f7c424801d05b206ca007c0010026003400d8005000603e40b780430eca1c6c3b6875f00a2003c00e401380020034002800312ee004c3ba875f02de0a0416c81588027000400680050016006c00182df0f96010c30d861d0c4205bc442886b0bee1d443ef853b051607a426c815d02810036000801b000a002c001844d0bb600841978015001a0fd400e8ad90e161afc241847b02f61184009835c802b0004002800b00420cbc00a800300360c3c2ed844d003e1db4007801d15b2160c38080cd16f5007e00280210bb6006c00f80028043005400285db003611340018021001a0fd400e8ad90e0e1a6c0e582d90bfe1f5a010c015000a000c00d85db001e007456c870d0bfa1f2c3af82d90395005600080050006006c18785db089a002c1ff8977002a1c6c16185810d721b9c0c2891108f62e340be8422802b001400d85db0006005400fc2df00c90056002800b12ee000c00d830f0bb6007c3b2871b0ebe0b6400a401f8006176c226824a8037002c0138045000a002c0138047003a25dc010801f0006006c3a888230fbe014442440278042007c002800b0006009c034801d01960a0c07981b504e6035a013c021004e1dd4003801b14d6051c61d8054804f007c002800b00060b7c0e0864110d6011c00f804b0009008600285db003e002c023801d0112059200fc00b007d003e000800b001d00562248281004203dc068828715660f342bf817900bd003e198802d002a079a005c001000a000c005800f003e25dc01385d9007200ec003853710261d0413081b70039009e000800b000a25dc0078003004e00ec003804e803f000400780050016000c00f830b12ee277c29b8813089600f416c86f4807300042ec806709fe1cc200fc001001e00140058003003e00e40038977009f14dc2d881471876085445540398002176428f87df0076106c13982d900e61b9403e401f8002007c007c001000a002c001802102de17640078977018a007414185890076031c01c889f089a1c04384870b0a3e19ac38781c70c5e1afc0ad85bb1626094c0c28741076a01ac06984f3073d00ee05b80008073067c007c001000a002c0b785d90006003c01c80b70ea21f7c225841b05b201cc0f4863f0ca61a5c35b86e50c1210ec2668b8d08d607b201cc001000a000c005800f0a3e00841c785dd0e021c1c387869b17ea118401c82d900ba106c5c18410807317641f8400f80020014005816f0bb2000c0c98039016e1f7c20d82d915c601cc00e86970276003c18c8439135e090201cc0010afa147c0058193000a000c0b785d900420e3c02c805d0e561f3c22483dd083601ac46a84f308c22c5420b807d01d61b94167870f0aad007e00280030afa175418684ff0216162c02787008017000400280030a3e176400f803900161dd4037875f04e606d40f482d902ce01f2005c01f015a001400185d9007200ec00586430dd20202025c003003a032c446403b800202b40028003000e16bc27780d30de219240e040398002147c2be8084803f00042ec851f000a000c010816f003e1d9438d87750afa01ac22483dd11aa13cc2358465162a0f54147807d0c661b9437386ef10e6222435f8a750bba244402b8c250312012c1bb80950bdd007e00285d9000602b400f803907ae02bc18080dc8073067c00fc0ad0bb200e452d8001000a000c0b787df0502208c3a880ad0a6e17640108053003e07a41de8b61037606c406d80d90bc2179c315867102460c5403188a70ca621bc0c387db02c500e600080ad000a000c2ec851f004215f4035805306c611241ee88d509e6)) (q (ReplayFast.packedGroup 2 0x13a40048002801b001400380bb0fe6031c0008003000a0a440d48176800f00040028003149210dc002800301c203d40128128800b000c0068013006a000400280150676004c007800d000e16bc2d88753013500560098003001a04940028083006a0d5c1ac800701420daa009c003001a049400984ff026a) (ReplayFast.packedGroup 0 0x88001000a069400140018002002c0018005000e00342ba81730eea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h20 h32 h36 h42 h44 h48 h56 h58 h60 h84 h92 h94 h100 h122 h123 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u106 := (R u42 Z2117 42)
  have u112 := (R u48 Z2435 48)
  have u52 := (R u56 (R u36 (R u20 Z2666 20) 36) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4071 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u20 Z981 20),Z2190,Z3372⟩,⟨(R u71 Z321 71),(R u57 Z1239 57),(R u48 (R (R Z2460 u40 40) u44 44) 48),Z3652⟩,⟨(R (R Z569 u10 10) u44 44),Z1506,(R u56 Z2769 56),Z3873⟩,⟨Z769,Z1757,(R u57 Z3111 57),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4098 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1067,Z2276,Z3436⟩,⟨(R u71 Z365 71),(R u121 Z1280 121),(R (R Z2562 u52 52) u58 58),Z3715⟩,⟨Z609,Z1568,(R u56 Z2813 56),Z3898⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),Z3178,Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4131,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1121,(R u42 Z2335 42),Z3509⟩,⟨Z472,Z1362,(R Z2619 u52 52),Z3763⟩,⟨Z682,Z1591,(R u56 (R (R Z2885 u40 40) u52 52) 56),Z3923⟩,⟨Z882,(R u101 Z1934 101),Z3233,Z4028⟩⟩,⟨⟨Z264,(R u71 Z1172 71),Z2382,Z3574⟩,⟨Z512,Z1447,Z2722,Z3821⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z3944⟩,⟨(R u20 Z919 20),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3319,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4077 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u20 Z994 20) u52 52),Z2197,Z3385⟩,⟨(R u71 Z330 71),(R u57 Z1248 57),(R u57 Z2493 57),Z3658⟩,⟨Z573,Z1510,Z2786,Z3877⟩,⟨(R Z779 u32 32),(R u36 Z1773 36),(R u57 Z3118 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4102,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1091,(R u101 Z2304 101),Z3445⟩,⟨Z387,(R (R Z1311 u10 10) u58 58),Z2568,Z3721⟩,⟨Z628,(R Z1577 u32 32),Z2850,Z3904⟩,⟨(R u65 Z853 65),(R u101 Z1895 101),(R Z3183 u58 58),Z4012⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4145,(R u20 Z155 20),(R u20 Z155 20)⟩,(R Z1127 u94 94),(R u48 (R u42 Z2341 42) 48),Z3515⟩,⟨Z483,Z1366,Z2630,Z3778⟩,⟨(R Z699 u94 94),Z1597,(R u57 Z2922 57),Z3929⟩,⟨Z897,(R u101 Z1939 101),Z3252,Z4033⟩⟩,⟨⟨Z285,Z1182,(R u48 Z2389 48),Z3579⟩,⟨Z525,Z1473,(R u101 Z2740 101),Z3828⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),(R u57 Z3011 57),Z3949⟩,⟨(R u20 Z926 20),(R u57 (R u42 Z2074 42) 57),Z3325,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R Z2217 u123 123),Z3395⟩,⟨Z334,(R u121 Z1265 121),(R u121 Z2516 121),Z3665⟩,⟨Z585,Z1520,Z2798,Z3881⟩,⟨Z795,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),(R u121 Z3137 121),Z3978⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4121,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1099,(R u101 Z2313 101),Z3469⟩,⟨(R u65 Z418 65),Z1322,(R Z2589 u122 122),Z3753⟩,⟨Z644,Z1582,(R Z2857 u120 120),Z3908⟩,⟨(R u20 Z866 20),(R u101 Z1901 101),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4017⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4156,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u7 Z1139 7),(R u42 Z2348 42),Z3531⟩,⟨(R Z491 u106 106),(R (R Z1390 u92 92) u123 123),(R Z2644 u123 123),Z3784⟩,⟨Z705,Z1605,(R u57 Z2926 57),Z3935⟩,⟨Z909,Z1958,(R (R Z3262 u123 123) u128 128),Z4037⟩⟩,⟨⟨Z290,(R u20 Z1194 20),Z2424,Z3602⟩,⟨Z538,Z1490,(R u56 Z2754 56),Z3832⟩,⟨(R u71 Z746 71),Z1712,(R u57 Z3015 57),Z3955⟩,⟨Z956,(R u121 Z2106 121),Z3331,Z4060⟩⟩⟩,⟨⟨⟨⟨Z35,Z4092,Z35,Z35⟩,Z1051,(R Z2222 u123 123),Z3430⟩,⟨(R u7 Z342 7),(R u121 Z1274 121),(R u121 Z2529 121),Z3708⟩,⟨(R Z597 u92 92),Z1553,(R u56 Z2807 56),Z3886⟩,⟨(R Z806 u112 112),(R u37 Z1873 37),(R u121 Z3144 121),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4127 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1105,Z2329,Z3483⟩,⟨(R u65 Z431 65),(R (R Z1339 u94 94) u122 122),Z2594,Z3759⟩,⟨(R Z675 u10 10),Z1586,(R u56 (R (R Z2880 u40 40) u52 52) 56),Z3914⟩,⟨(R u20 Z877 20),(R u37 Z1911 37),Z3220,Z4021⟩⟩,⟨⟨⟨Z247,Z4161,Z247,Z247⟩,(R u71 Z1165 71),(R (R Z2376 u106 106) u112 112),Z3568⟩,⟨Z496,(R u20 Z1396 20),(R (R (R Z2696 u84 84) u100 100) u120 120),Z3791⟩,⟨(R u7 Z716 7),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 Z2939 121),Z3939⟩,⟨(R Z913 u84 84),(R u101 (R u71 Z1988 71) 101),(R u56 (R u48 Z3272 48) 56),Z4044⟩⟩,⟨⟨(R u7 Z316 7),Z1210,(R u48 Z2439 48),Z3620⟩,⟨Z545,(R Z1496 u94 94),(R u56 Z2765 56),Z3854⟩,⟨Z754,(R u36 Z1728 36),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3961⟩,⟨(R Z966 u84 84),(R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58),Z3336,(R Z4065 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4073 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z984 20),(R Z2191 u44 44),Z3375⟩,⟨(R u71 Z322 71),(R u57 Z1242 57),(R u48 (R (R Z2461 u40 40) u44 44) 48),Z3653⟩,⟨(R (R Z570 u10 10) u44 44),Z1507,Z2771,Z3874⟩,⟨(R u48 Z771 48),(R (R Z1759 u100 100) u106 106),(R u57 Z3112 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1072 u69 69),(R u37 Z2278 37),Z3437⟩,⟨(R u71 Z366 71),Z1282,(R (R Z2563 u52 52) u58 58),Z3716⟩,⟨(R Z620 u5 5),Z1569,(R u56 Z2815 56),Z3901⟩,⟨(R u65 Z845 65),(R u101 Z1890 101),(R Z3179 u58 58),Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4141,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1123 u94 94),(R u42 Z2336 42),Z3510⟩,⟨Z477,Z1363,Z2621,Z3764⟩,⟨Z683,Z1592,(R u57 Z2919 57),Z3924⟩,⟨Z884,(R u101 Z1936 101),Z3234,Z4029⟩⟩,⟨⟨Z266,(R u71 Z1174 71),(R u48 Z2383 48),Z3575⟩,⟨Z515,Z1469,(R u101 Z2729 101),Z3823⟩,⟨Z728,(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),(R Z3945 u32 32)⟩,⟨(R u20 Z921 20),Z2064,Z3321,(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4078 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u20 Z995 20) u52 52),Z2200,Z3386⟩,⟨(R u71 Z331 71),(R u57 Z1250 57),(R u57 Z2497 57),Z3660⟩,⟨Z576,Z1517,Z2788,Z3878⟩,⟨Z785,Z1791,(R u57 Z3124 57),Z3974⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1095,(R u101 Z2307 101),Z3446⟩,⟨(R u1 Z398 1),(R (R Z1312 u10 10) u58 58),Z2571,Z3722⟩,⟨Z631,(R Z1578 u32 32),(R Z2853 u120 120),Z3905⟩,⟨Z859,(R u101 Z1896 101),(R Z3184 u58 58),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z4146,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R Z1128 u94 94),(R u48 (R u42 Z2342 42) 48),Z3524⟩,⟨(R Z488 u106 106),Z1367,Z2639,Z3780⟩,⟨(R Z701 u94 94),Z1598,(R u57 Z2923 57),Z3930⟩,⟨Z899,(R u101 Z1940 101),(R (R Z3258 u123 123) u128 128),Z4034⟩⟩,⟨⟨Z287,(R u20 Z1183 20),(R u48 Z2392 48),Z3589⟩,⟨Z526,Z1484,(R u101 Z2742 101),Z3829⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),(R u57 Z3012 57),Z3950⟩,⟨Z932,(R u57 Z2076 57),Z3327,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R Z2219 u123 123),Z3408⟩,⟨(R u7 Z335 7),(R u121 Z1268 121),(R u121 Z2519 121),Z3670⟩,⟨(R Z593 u92 92),(R Z1521 u32 32),Z2799,Z3882⟩,⟨Z796,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3138 121),Z3979⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,Z1101,(R u101 Z2317 101),Z3470⟩,⟨(R u65 Z422 65),(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2591 u122 122),Z3756⟩,⟨(R Z647 u69 69),Z1583,(R u56 Z2861 56),(R Z3909 u32 32)⟩,⟨(R u20 Z868 20),(R u101 (R Z1904 u69 69) 101),(R (R Z3209 u94 94) u122 122),Z4018⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4157,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u7 Z1145 7),Z2349,Z3563⟩,⟨(R Z492 u106 106),(R (R Z1391 u92 92) u123 123),(R Z2645 u123 123),Z3786⟩,⟨(R u7 Z710 7),Z1640,(R u57 Z2927 57),Z3936⟩,⟨Z910,(R u37 (R u7 Z1971 7) 37),(R Z3263 u123 123),Z4039⟩⟩,⟨⟨Z293,(R u56 (R u20 Z1195 20) 56),Z2427,Z3610⟩,⟨Z540,Z1493,(R u56 Z2755 56),Z3833⟩,⟨(R u71 Z748 71),(R u42 (R u36 Z1723 36) 42),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3957 u60 60)⟩,⟨Z958,(R u121 Z2109 121),Z3332,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4093,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1054,Z2259,Z3432⟩,⟨(R Z360 u40 40),(R u121 Z1276 121),(R u121 Z2532 121),Z3710⟩,⟨Z599,Z1564,(R u56 Z2808 56),Z3895⟩,⟨(R u1 Z821 1),(R u37 Z1879 37),(R u121 Z3149 121),(R Z4002 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4128,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1109,(R u48 (R u42 Z2330 42) 48),Z3488⟩,⟨Z436,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2615 u52 52),Z3760⟩,⟨(R Z678 u10 10),Z1588,(R u56 (R Z2881 u52 52) 56),Z3918⟩,⟨(R u20 Z878 20),(R u37 Z1912 37),Z3228,Z4023⟩⟩,⟨⟨⟨Z259,(R Z4165 u60 60),Z259,Z259⟩,(R u71 Z1167 71),(R (R Z2377 u106 106) u112 112),Z3569⟩,⟨Z499,Z1397,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3792⟩,⟨(R u7 Z720 7),(R (R Z1656 u94 94) u128 128),(R u121 Z2940 121),Z3941⟩,⟨(R Z916 u84 84),(R u101 (R u71 Z1997 71) 101),(R u56 (R u48 Z3278 48) 56),Z4045⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1222,(R u48 (R (R Z2456 u40 40) u44 44) 48),Z3644⟩,⟨Z546,(R Z1497 u94 94),(R u56 Z2766 56),Z3861⟩,⟨Z758,(R u42 Z1729 42),Z3105,Z3962⟩,⟨(R u20 Z973 20),(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3337,(R Z4066 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4074 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u20 Z992 20) u52 52),(R Z2193 u44 44),Z3382⟩,⟨(R u71 Z327 71),(R u57 Z1244 57),Z2488,Z3654⟩,⟨(R Z571 u44 44),Z1508,Z2772,Z3875⟩,⟨(R u48 Z773 48),(R (R Z1760 u100 100) u106 106),(R u57 Z3116 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1075 u69 69),(R u37 Z2291 37),Z3439⟩,⟨(R u71 Z368 71),Z1288,(R (R Z2565 u52 52) u58 58),Z3718⟩,⟨(R Z621 u5 5),Z1571,Z2832,Z3902⟩,⟨(R u65 Z847 65),(R u101 Z1891 101),(R Z3180 u58 58),Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4142,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1124 u94 94),Z2339,Z3512⟩,⟨Z478,Z1364,Z2626,Z3775⟩,⟨Z685,Z1594,(R u57 Z2920 57),Z3927⟩,⟨Z889,(R u101 Z1937 101),Z3235,(R Z4031 u60 60)⟩⟩,⟨⟨Z267,(R u71 Z1175 71),(R u48 Z2385 48),Z3577⟩,⟨Z519,Z1470,(R u101 Z2732 101),Z3826⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1677 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3946⟩,⟨(R u20 Z922 20),(R u57 (R u42 Z2067 42) 57),Z3322,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u20 Z996 20) u52 52),Z2203,Z3388⟩,⟨(R u71 Z332 71),(R u57 Z1251 57),(R u57 Z2499 57),Z3661⟩,⟨Z579,Z1518,Z2796,Z3879⟩,⟨Z787,(R Z1813 u100 100),(R u121 Z3132 121),Z3975⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1097,(R u101 Z2310 101),Z3452⟩,⟨(R Z410 u10 10),(R (R Z1313 u10 10) u58 58),Z2580,Z3724⟩,⟨Z635,Z1580,(R Z2855 u120 120),Z3906⟩,⟨Z864,(R u101 Z1898 101),(R (R Z3205 u122 122) u128 128),Z4015⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4153,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u7 Z1135 7),(R u48 Z2345 48),Z3528⟩,⟨(R Z489 u106 106),Z1379,(R Z2641 u123 123),Z3782⟩,⟨(R Z702 u94 94),Z1603,(R u57 Z2924 57),(R Z3933 u60 60)⟩,⟨Z907,(R u101 Z1941 101),(R (R Z3259 u123 123) u128 128),(R Z4035 u32 32)⟩⟩,⟨⟨Z288,(R u56 Z1186 56),Z2408,Z3591⟩,⟨Z529,Z1487,Z2748,Z3830⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1703 65) 101),(R u57 Z3013 57),Z3952⟩,⟨Z935,(R u57 Z2080 57),Z3328,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4088,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R Z2220 u123 123),Z3424⟩,⟨(R u7 Z336 7),(R u121 Z1270 121),(R u121 Z2523 121),Z3674⟩,⟨(R Z595 u92 92),(R Z1524 u32 32),(R Z2802 u120 120),Z3883⟩,⟨Z798,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R u121 Z3142 121),Z3999⟩⟩,⟨⟨⟨Z88,Z4123,Z88,Z88⟩,Z1102,(R u101 Z2320 101),Z3472⟩,⟨(R u65 Z424 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2592 u122 122),Z3757⟩,⟨(R Z651 u69 69),Z1584,(R u56 Z2863 56),(R Z3910 u32 32)⟩,⟨(R u20 Z875 20),Z1905,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4019 u32 32)⟩⟩,⟨⟨⟨Z178,(R Z4159 u60 60),Z178,Z178⟩,(R u71 Z1161 71),Z2365,Z3564⟩,⟨Z493,(R (R Z1392 u92 92) u123 123),(R Z2646 u123 123),Z3787⟩,⟨(R u7 Z713 7),(R (R Z1653 u92 92) u94 94),(R u57 Z2928 57),Z3937⟩,⟨(R Z911 u84 84),(R u37 (R u7 Z1973 7) 37),(R u56 Z3266 56),Z4040⟩⟩,⟨⟨(R u7 Z306 7),(R u56 Z1198 56),(R Z2430 u112 112),Z3611⟩,⟨Z541,(R Z1494 u94 94),(R u56 Z2757 56),Z3837⟩,⟨(R u71 Z749 71),(R u42 (R u36 Z1726 36) 42),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3958⟩,⟨Z961,(R Z2112 u106 106),Z3333,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1058,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3433⟩,⟨(R u71 Z362 71),(R u121 Z1277 121),Z2537,Z3712⟩,⟨Z602,Z1565,(R u56 Z2810 56),Z3896⟩,⟨Z833,(R u37 Z1880 37),(R u121 Z3150 121),Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4129,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1114,(R u48 Z2332 48),Z3501⟩,⟨Z467,Z1341,(R Z2616 u52 52),Z3761⟩,⟨Z679,Z1589,(R u56 (R (R Z2882 u40 40) u52 52) 56),Z3919⟩,⟨(R u20 Z879 20),(R Z1931 u40 40),Z3231,Z4024⟩⟩,⟨⟨⟨Z261,(R Z4166 u60 60),Z261,Z261⟩,(R u71 Z1169 71),(R (R Z2378 u106 106) u112 112),Z3570⟩,⟨Z503,(R u20 Z1402 20),(R u37 Z2712 37),Z3806⟩,⟨(R u7 Z722 7),(R (R Z1657 u92 92) u128 128),(R u121 Z2941 121),Z3942⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z3317,(R Z4047 u60 60)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1231 u84 84) u120 120),(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3645⟩,⟨Z551,(R Z1498 u94 94),(R u56 Z2767 56),Z3866⟩,⟨(R u48 Z762 48),(R u42 Z1730 42),(R u57 Z3106 57),Z3963⟩,⟨(R u20 Z976 20),(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3339,(R Z4068 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4076 u32 32) u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u20 Z993 20) u52 52),(R Z2194 u44 44),Z3384⟩,⟨(R u71 Z328 71),(R u57 Z1245 57),(R u57 Z2490 57),Z3656⟩,⟨(R (R Z572 u10 10) u44 44),Z1509,Z2784,Z3876⟩,⟨(R u48 Z776 48),Z1765,(R u57 Z3117 57),Z3970⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4101,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,Z2299,Z3443⟩,⟨Z386,(R Z1310 u58 58),(R (R Z2567 u52 52) u58 58),Z3719⟩,⟨(R Z624 u5 5),Z1572,Z2843,Z3903⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R Z3181 u58 58),Z4011⟩⟩,⟨⟨⟨Z141,(R Z4144 u60 60),Z141,Z141⟩,(R Z1126 u94 94),(R u48 (R u42 Z2340 42) 48),Z3514⟩,⟨Z480,Z1365,Z2627,Z3776⟩,⟨Z691,Z1595,(R u57 Z2921 57),Z3928⟩,⟨Z895,(R u101 Z1938 101),Z3236,Z4032⟩⟩,⟨⟨(R Z269 u5 5),Z1177,(R u48 Z2388 48),Z3578⟩,⟨Z522,Z1472,(R u101 Z2736 101),Z3827⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),(R u57 Z3010 57),Z3947⟩,⟨(R u20 Z924 20),(R u57 (R u42 Z2070 42) 57),Z3323,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,Z2205,Z3390⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1253 57),(R u57 Z2503 57),Z3663⟩,⟨Z581,Z1519,Z2797,Z3880⟩,⟨Z790,(R Z1814 u100 100),(R u121 Z3136 121),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1098,(R u101 Z2311 101),Z3463⟩,⟨(R u65 Z415 65),(R (R Z1314 u10 10) u58 58),(R Z2588 u122 122),Z3733⟩,⟨Z637,Z1581,(R Z2856 u120 120),Z3907⟩,⟨(R u20 Z865 20),(R u101 Z1899 101),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4016⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4155 u60 60),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u7 Z1137 7),(R u42 Z2346 42),Z3530⟩,⟨(R Z490 u106 106),(R (R Z1389 u92 92) u123 123),(R Z2642 u123 123),Z3783⟩,⟨(R Z704 u94 94),Z1604,(R u57 Z2925 57),(R Z3934 u60 60)⟩,⟨Z908,Z1957,(R (R Z3260 u123 123) u128 128),Z4036⟩⟩,⟨⟨Z289,(R u56 (R u20 Z1189 20) 56),Z2420,Z3598⟩,⟨Z535,Z1488,Z2753,Z3831⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1704 65) 101),(R u57 Z3014 57),Z3954⟩,⟨Z943,(R u121 Z2102 121),Z3330,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4091,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),(R Z2221 u123 123),Z3427⟩,⟨(R u7 Z339 7),(R u121 Z1271 121),(R u121 Z2525 121),Z3707⟩,⟨(R Z596 u92 92),(R Z1526 u32 32),Z2806,Z3885⟩,⟨Z801,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R u121 Z3143 121),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4126 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1103,Z2325,Z3477⟩,⟨(R u65 Z427 65),(R (R Z1338 u92 92) u122 122),(R Z2593 u122 122),Z3758⟩,⟨Z652,Z1585,(R u56 Z2868 56),Z3913⟩,⟨(R u20 Z876 20),(R u37 Z1910 37),Z3211,Z4020⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4160,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u71 Z1163 71),Z2375,Z3566⟩,⟨Z494,(R Z1393 u123 123),Z2675,Z3789⟩,⟨(R u7 Z714 7),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R u57 Z2929 57) u58 58),Z3938⟩,⟨(R Z912 u84 84),(R u37 (R u7 Z1974 7) 37),(R u48 Z3267 48),Z4042⟩⟩,⟨⟨(R u7 Z315 7),(R u56 (R u20 Z1201 20) 56),(R Z2432 u112 112),Z3613⟩,⟨Z543,(R Z1495 u94 94),(R u56 Z2764 56),Z3841⟩,⟨(R u71 Z751 71),(R u42 (R u36 Z1727 36) 42),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3959⟩,⟨(R Z964 u84 84),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3335,Z4064⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R Z4097 u60 60),(R Z61 u10 10),(R Z61 u10 10)⟩,Z1064,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3434⟩,⟨(R u71 Z363 71),(R u121 Z1279 121),Z2541,Z3713⟩,⟨Z605,Z1566,(R u56 Z2811 56),Z3897⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),Z3158,Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4130,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1115,(R u48 Z2333 48),Z3508⟩,⟨Z469,Z1347,(R Z2618 u52 52),Z3762⟩,⟨Z680,Z1590,(R u56 (R (R Z2884 u40 40) u52 52) 56),Z3920⟩,⟨(R u20 Z880 20),(R u101 Z1933 101),Z3232,Z4026⟩⟩,⟨⟨⟨Z263,Z4167,Z263,Z263⟩,(R u71 Z1171 71),(R (R Z2381 u106 106) u112 112),Z3572⟩,⟨Z509,(R u20 Z1408 20),(R u37 Z2716 37),Z3809⟩,⟨(R u7 Z723 7),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u121 Z2942 121),Z3943⟩,⟨(R u20 Z918 20),(R u101 (R u71 Z2000 71) 101),Z3318,Z4048⟩⟩,⟨⟨(R u71 Z320 71),Z1235,(R u48 (R Z2458 u44 44) 48),Z3651⟩,⟨(R (R Z568 u10 10) u44 44),Z1505,(R u56 Z2768 56),Z3868⟩,⟨(R u48 Z765 48),(R u42 Z1732 42),(R u57 Z3110 57),Z3964⟩,⟨(R u20 Z978 20),Z2170,Z3341,(R Z4069 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
