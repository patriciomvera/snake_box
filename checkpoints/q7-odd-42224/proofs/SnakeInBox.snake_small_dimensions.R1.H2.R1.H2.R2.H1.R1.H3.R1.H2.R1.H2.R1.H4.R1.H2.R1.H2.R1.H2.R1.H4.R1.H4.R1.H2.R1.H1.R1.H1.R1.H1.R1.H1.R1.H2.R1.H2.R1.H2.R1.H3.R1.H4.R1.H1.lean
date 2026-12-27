import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (lf 11476983971) (lf 9445602264933595480224) (lf 1135037413930401964)) (node (node (lf 42334217805837) (lf 102264782405656) (lf 42334217805837) (lf 42334217805837)) (lf 97318390292645) (lf 15906480269) (lf 16980599003)) (node (node (lf 83418980732527781374738436) (lf 139650460008506) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282388627) (lf 6376104027) (lf 3482023)) (node (lf 121506840682651) (lf 106115557073053) (lf 15504007331) (lf 3473717))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 11953868503918561476612) (lf 202317522370664)) (node (node (lf 1433735) (lf 13087506460) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 1745107) (lf 141304224768189)) (node (node (lf 30238650343447) (lf 16913031292) (lf 30238650343447) (lf 30238650343447)) (lf 11437512784544503578662) (lf 8389369947) (lf 3490065)) (node (lf 4228112411) (lf 34638576148527) (lf 61029808136231) (lf 3375425))) (node (node (node (lf 11074117765) (lf 10200743943) (lf 11074117765) (lf 11074117765)) (lf 57727112241189) (lf 1477237858288304136) (lf 13651140118577370775602)) (node (node (lf 14026940553) (lf 15435874344) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 121510330785941) (lf 14093884496544902529118)) (node (node (lf 10330573015638421454856) (lf 139654889193596) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12416639129) (lf 139103053717661) (lf 3195163)) (node (lf 2214846493) (lf 140200686117047) (lf 860201) (lf 3539273))) (node (node (node (lf 13745036271621) (lf 1597575) (lf 13745036271621) (lf 13745036271621)) (lf 102815948431523) (lf 1053962173398220994) (lf 17181769944)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 14966907031) (lf 17249067201)) (node (lf 10404369013426501148690) (lf 105015911211163) (lf 6376071201) (lf 3424553)) (node (lf 106113677910173) (lf 175926223028256) (lf 1941613) (lf 3342687)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 565315) (lf 8523735143)) (node (node (lf 95118293082253) (lf 10201194520) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 778319) (lf 17114816699)) (node (node (lf 86321931657349) (lf 13893107776) (lf 86321931657349) (lf 86321931657349)) (lf 3422855189) (lf 14967087323) (lf 3383707)) (node (lf 121508719730837) (lf 864795044787617948) (lf 15906660549) (lf 3408183))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (lf 56628540153895) (lf 14295801989) (lf 202317522337840)) (node (node (lf 927837191354318982) (lf 126454307012636) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 1728659) (lf 139104127525053)) (node (node (lf 10268893331) (lf 14228774996) (lf 10268893331) (lf 10268893331)) (lf 101717107957927) (lf 8389369941) (lf 3227925)) (node (lf 6375858207) (lf 69823216705567) (lf 108203214755541699262988326) (lf 3506497))) (node (node (node (lf 13221798021) (lf 327687) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929636) (lf 876611) (lf 1859795)) (node (node (lf 1543675923) (lf 102266124582956) (lf 1543675923) (lf 1543675923)) (lf 4362477615) (lf 121510330671253) (lf 14093884494345342271550)) (node (lf 7969714099905612644488) (lf 34638576050203) (lf 1135028616763703452) (lf 3391773)) (node (lf 18143888220177) (lf 105015911309471) (lf 7315742763) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 14227767303) (lf 22541666230281) (lf 22541666230281)) (lf 129205167055019) (lf 5167947789) (lf 2056315)) (node (node (lf 1677893651) (lf 116560447045686) (lf 1677893651) (lf 1677893651)) (lf 105564995944592) (lf 122060287819926) (lf 3187075)) (node (lf 120409073868947) (lf 7010609527555859234970) (lf 1585318752055656480) (lf 3195179)) (node (lf 106113677893777) (lf 141300197744829) (lf 8389501005) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (lf 3020234789) (lf 1614019) (lf 140203773485287)) (node (node (lf 112711552966797) (lf 138548666662936) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 1827023) (lf 2072701)) (node (node (lf 702645114753925252) (lf 139650862661696) (lf 702645114753925252) (lf 702645114753925252)) (lf 169328146415636) (lf 14967070931) (lf 3326221)) (node (lf 8117414157133615939724) (lf 35738356244527) (lf 129757943185604) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 100617059360931) (lf 1035941177349128326) (lf 974931)) (node (node (lf 3288473609) (lf 12214255656) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 51132995510293) (lf 1139548160517701820)) (node (node (lf 12282159251) (lf 16913129596) (lf 12282159251) (lf 12282159251)) (lf 105015642841239) (lf 68725718556749) (lf 3293463)) (node (lf 14966595743) (lf 96114251527134608588390430) (lf 1071984270166999206) (lf 3342661))) (node (node (node (lf 188423) (lf 12214255623) (lf 188423) (lf 188423)) (lf 1400875) (lf 1679555) (lf 8523800679)) (node (node (lf 1812127763) (lf 11543371820) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 990909030104334484) (lf 141304358756543)) (node (lf 7969822190145161560200) (lf 11585104751532957843482) (lf 8523604059) (lf 3522847)) (node (lf 2214830097) (lf 140200551833775) (lf 7181459499) (lf 3391829))) (node (node (node (lf 79790579942186610048679940) (lf 16912449543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1053944579064422562) (lf 12249124504285601103884) (lf 8389615675)) (node (node (lf 1946361877) (lf 105565599039546) (lf 1946361877) (lf 1946361877)) (lf 417827) (lf 5973385241) (lf 3260675)) (node (lf 18143888236565) (lf 9224218816401005428890) (lf 1859683) (lf 3375405)) (node (lf 1335331) (lf 141300197744817) (lf 13429788191944845393964) (lf 3342691)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (lf 10773096719422698307588) (lf 1613893) (lf 1076488969238724782)) (node (node (lf 1187975) (lf 100066027552796) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 6107603027) (lf 1711436586065690716)) (node (node (lf 954848893111279748) (lf 14228676692) (lf 954848893111279748) (lf 954848893111279748)) (lf 34638307680295) (lf 16846119067) (lf 3260687)) (node (lf 2214846487) (lf 35738356211743) (lf 129757942939812) (lf 3244351))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (lf 1035923583015338118) (lf 1477229060987322376) (lf 1007667)) (node (node (lf 10805715085) (lf 1597480) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 12544200348022960848916) (lf 69826975227999)) (node (node (lf 18143619768341) (lf 138552693194836) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 121510733455517) (lf 3424537)) (node (lf 14966579351) (lf 106115691405471) (lf 1908841) (lf 3408201))) (node (node (node (lf 1237127) (lf 12885426183) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 1925327) (lf 17248887001)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (lf 4362477609) (lf 14967054535) (lf 1153061708313116862)) (node (lf 50031738724379) (lf 105016045559979) (lf 17114587295) (lf 3227941)) (node (lf 4362346521) (lf 1581121) (lf 15906726059) (lf 3539285))) (node (node (node (lf 24740957921293) (lf 85772107743256) (lf 24740957921293) (lf 24740957921293)) (lf 11068262641749675245580) (lf 15906480325) (lf 8255266875)) (node (node (lf 5704458261) (lf 13893058618) (lf 5704458261) (lf 5704458261)) (lf 3691405331) (lf 14564368537) (lf 3350935)) (node (lf 10478164980977407000588) (lf 139101174472891) (lf 1892579) (lf 3522861)) (node (lf 2886000675) (lf 141300197695649) (lf 16980484301) (lf 3506535))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (lf 12013854883) (lf 9445602264933327044768) (lf 1957999)) (node (node (lf 9887797112474236461060) (lf 105563317338136) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318390292621) (lf 8707854109071898083468) (lf 16980598971)) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (lf 12550824099) (lf 6241869851) (lf 3490053)) (node (lf 121506572230805) (lf 139101174472877) (lf 15772442787) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 30239321546787) (lf 14295867589) (lf 1657385143260479536)) (node (node (lf 1433759) (lf 10469629980) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 14698586323) (lf 139105067180221)) (node (node (lf 10256524826167014998022) (lf 17046683715) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11437512784544503578646) (lf 68725718605909) (lf 3358995)) (node (lf 6375596059) (lf 34638576148511) (lf 65427854647335) (lf 3408193))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 630851) (lf 2056419)) (node (node (lf 11879587985) (lf 16912449576) (lf 11879587985) (lf 11879587985)) (lf 3288719405) (lf 117112149942421) (lf 14093884496544902529086)) (node (lf 10330573015638421438472) (lf 12953526425) (lf 139103053652125) (lf 3244315)) (node (lf 35736342749209) (lf 140200686117039) (lf 1908967) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 1695751) (lf 22541666164741) (lf 22541666164741)) (lf 129204227498147) (lf 1679437) (lf 17181769912)) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (lf 105564995961004) (lf 122060287918278) (lf 17249050817)) (node (lf 102815008792731) (lf 138001528610987) (lf 6241853473) (lf 3457321)) (node (lf 106113677910169) (lf 1441187619047604256) (lf 8389501035) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (lf 24741763391523) (lf 581699) (lf 7449927727)) (node (node (lf 112710479126669) (lf 13892780056) (lf 112710479126669) (lf 112710479126669)) (lf 130303739125901) (lf 909391) (lf 16846250171)) (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (lf 169328146415636) (lf 14832853203) (lf 3227913)) (node (lf 6936696433977169445004) (lf 1135012671898615964) (lf 15906709701) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (lf 56628540137507) (lf 954875284410613892) (lf 202317388120112)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 14698569875) (lf 1153060609606910172)) (node (node (lf 100615985504407) (lf 15435874383) (lf 100615985504407) (lf 100615985504407)) (lf 101717107957911) (lf 6241820701) (lf 3211543)) (node (lf 86441664369572614550798358) (lf 69823216672815) (lf 108203214782563847118569510) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 1105960) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940888539839889416) (lf 876635) (lf 1859763)) (node (node (lf 1812111379) (lf 105564659515436) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 990910679573217476) (lf 115457101795695841518534718)) (node (lf 7969822190145161576596) (lf 11584834533905444192282) (lf 1135028616763637916) (lf 3490077)) (node (lf 35736342732825) (lf 140200551866551) (lf 7449960547) (lf 3457357))) (node (node (node (lf 1677860873) (lf 14228185172) (lf 1677860873) (lf 1677860873)) (lf 129205167022243) (lf 7315628109) (lf 8523849851)) (node (node (lf 46730922074131) (lf 126456051843126) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 122059885166742) (lf 3195139)) (node (lf 981871590655615122) (lf 9224227824150620029098) (lf 193520355475488) (lf 3244331)) (node (lf 106113677861009) (lf 106115691389105) (lf 8389500973) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (lf 24741763391493) (lf 1630403) (lf 131407411994799)) (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (lf 8707709976289488486540) (lf 1958095) (lf 1711436586065690716)) (node (node (lf 954848893111279762) (lf 1695811) (lf 954848893111279762) (lf 954848893111279762)) (lf 169328146415636) (lf 16846151899) (lf 3162383)) (node (lf 8117414155484147122316) (lf 35738356244511) (lf 129757943185572) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (lf 127005875298467) (lf 4765294601) (lf 974899)) (node (node (lf 3288604689) (lf 12482723880) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 12544200349672429731908) (lf 1153060608667254972)) (node (node (lf 12282224791) (lf 17046683727) (lf 12282224791) (lf 12282224791)) (lf 855785096552530086) (lf 68725718556701) (lf 3326231)) (node (lf 10671579287) (lf 96114251522628260181950494) (lf 1044962122311188646) (lf 3227975))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 1794253) (lf 8523800631)) (node (node (lf 5570224147) (lf 13892943916) (lf 5570224147) (lf 5570224147)) (lf 4362477613) (lf 990910679573102740) (lf 1153061709118554334)) (node (lf 1269787) (lf 11585104749883086422042) (lf 8523603999) (lf 3178785)) (node (lf 4362346525) (lf 140200551833759) (lf 109412288176133265261609002) (lf 3424597))) (node (node (node (lf 84122371432581) (lf 16912539772) (lf 84122371432581) (lf 84122371432581)) (lf 1417261) (lf 14832771277) (lf 8523833451)) (node (node (lf 46731190542357) (lf 12482797626) (lf 46731190542357) (lf 46731190542357)) (lf 417811) (lf 5973385241) (lf 3293443)) (node (lf 18143888236557) (lf 9224227823600260169882) (lf 7181492323) (lf 3391789)) (node (lf 2617548835) (lf 141300197744801) (lf 16980484331) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3211639) (lf 1597603) (lf 1597603)) (lf 11611185315) (lf 5704884293) (lf 1144045712696787118)) (node (node (lf 1302673) (lf 102265050841116) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 5704933395) (lf 208915598770268)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 9224371956933029675162) (lf 3293455)) (node (lf 4228128799) (lf 69823350956087) (lf 1892455) (lf 3277119))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (lf 1035927981531652230) (lf 1477237857080344584) (lf 811091)) (node (node (lf 11879456909) (lf 647208) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 12544200349672429617172) (lf 69826975227967)) (node (node (lf 18143619768329) (lf 139652204838996) (lf 18143619768329) (lf 18143619768329)) (lf 855784546461073558) (lf 139103053766813) (lf 3473689)) (node (lf 14966841503) (lf 140200686117051) (lf 860263) (lf 3424585))) (node (node (node (lf 1368199) (lf 12886007872) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 1794243) (lf 17248886969)) (node (node (lf 10403094675) (lf 139649520484396) (lf 10403094675) (lf 10403094675)) (lf 3288670225) (lf 14967054487) (lf 1148555359906676926)) (node (lf 10404224882845128286226) (lf 103916399648923) (lf 1144036915530023070) (lf 3211559)) (node (lf 4362346513) (lf 35738356162593) (lf 16846282987) (lf 3359067))) (node (node (node (lf 42334217707533) (lf 10200875032) (lf 42334217707533) (lf 42334217707533)) (lf 11068532859376786292772) (lf 13758931085) (lf 8255135803)) (node (node (lf 1946329093) (lf 116560715481146) (lf 1946329093) (lf 1946329093)) (lf 3959840787) (lf 1777817) (lf 3416479)) (node (lf 10478164982626875768844) (lf 103916399599773) (lf 1925347) (lf 3375413)) (node (lf 11208532131) (lf 7121298999747529801888) (lf 16980484269) (lf 3539303))))) (node (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (lf 12013887651) (lf 9445602263833815416992) (lf 7449960551)) (node (node (lf 86321394720901) (lf 10201096216) (lf 86321394720901) (lf 86321394720901)) (lf 103915460059301) (lf 1695823) (lf 17114816747)) (node (node (lf 117108257235091) (lf 13087801408) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 6376087579) (lf 3514795)) (node (lf 121508719763613) (lf 139101174472861) (lf 15906709731) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 117111747289221) (lf 1657385143260479536)) (node (node (lf 1695903) (lf 13892812828) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 14295916691) (lf 141304224653533)) (node (node (lf 10256632915856606773254) (lf 17047249022) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11437512780695877238806) (lf 68725718605853) (lf 3490067)) (node (lf 4228112407) (lf 69823216705591) (lf 108203214782563847118798918) (lf 3440961))) (node (node (node (lf 11074183301) (lf 10469212167) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 745549) (lf 2056403)) (node (node (lf 7674638256168252833928) (lf 17046683688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 121510599237829) (lf 14093884496544902398014)) (node (lf 101715094462613) (lf 105565532897432) (lf 1135028616763703500) (lf 3277083)) (node (lf 2214846489) (lf 140200686117023) (lf 1925227) (lf 3195211))) (node (node (node (lf 1677795333) (lf 1105999) (lf 1677795333) (lf 1677795333)) (lf 129205167038635) (lf 6241755205) (lf 17181638840)) (node (node (lf 7748434236364146507923) (lf 12214460470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318457409680) (lf 122060287918230) (lf 141304291885248)) (node (lf 102814874558611) (lf 102816351084699) (lf 193520355475544) (lf 3506473)) (node (lf 88521223381137) (lf 175926222913568) (lf 7315742765) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (lf 2751766563) (lf 680003) (lf 8523735087)) (node (node (lf 95118293049477) (lf 116558433779736) (lf 95118293049477) (lf 95118293049477)) (lf 130303739076749) (lf 1712335) (lf 16846119099)) (node (node (lf 117108257235077) (lf 126456722931776) (lf 117108257235077) (lf 117108257235077)) (lf 20669939748) (lf 16846135515) (lf 3178765)) (node (lf 8117288054694580748428) (lf 1564735) (lf 15906709669) (lf 3473719))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (lf 56628540203047) (lf 1630279) (lf 1007735)) (node (node (lf 2214731789) (lf 139648446742556) (lf 2214731789) (lf 2214731789)) (lf 7449600047) (lf 1744981) (lf 1153060609606910140)) (node (node (lf 10671562903) (lf 15436734566) (lf 10671562903) (lf 10671562903)) (lf 105015777091735) (lf 8389369933) (lf 3227927)) (node (lf 10805829783) (lf 69823216672799) (lf 128108608413863) (lf 3547567))) (node (node (node (lf 1105927) (lf 11543085063) (lf 1105927) (lf 1105927)) (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 1728691)) (node (node (lf 3422724115) (lf 11543273516) (lf 3422724115) (lf 3422724115)) (lf 26941055115281) (lf 990910679573217428) (lf 141304358985951)) (node (lf 7969822186296669536392) (lf 11585104751532957909034) (lf 1135028616360984732) (lf 3522845)) (node (lf 2214830105) (lf 140200551866543) (lf 8255299691) (lf 3227987))) (node (node (node (lf 2751602697) (lf 15435874311) (lf 2751602697) (lf 2751602697)) (lf 837765199746654370) (lf 6241755149) (lf 8389615723)) (node (node (lf 1946329107) (lf 138550679928886) (lf 1946329107) (lf 1946329107)) (lf 450611) (lf 1777753) (lf 3227907)) (node (lf 981886983952621714) (lf 9224227824150620029082) (lf 193520355442720) (lf 3260715)) (node (lf 725166411895472272) (lf 106115691389089) (lf 7315497005) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (lf 2751766533) (lf 1728707) (lf 140203773485231)) (node (node (lf 385055) (lf 10469310492) (lf 385055) (lf 385055)) (lf 8707709974640019669132) (lf 14027440332) (lf 208915598884972)) (node (node (lf 954846693886673028) (lf 1597519) (lf 954846693886673028) (lf 954846693886673028)) (lf 20669825044) (lf 14967070875) (lf 3211535)) (node (lf 8117414157133615890572) (lf 69823350956091) (lf 127558517031076) (lf 3391803))) (node (node (node (lf 78582687194285503361908741) (lf 3383707) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875364007) (lf 5973270537) (lf 1007715)) (node (node (lf 10035244966473436856328) (lf 12885426216) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 12819226795) (lf 12544200349672429731860) (lf 2089087)) (node (node (lf 6715326495144419672198) (lf 17047347326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552530070) (lf 68725718491165) (lf 3375385)) (node (lf 12819095707) (lf 106115691405495) (lf 1071984270166769830) (lf 3342663))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (lf 32438613270563) (lf 1925325) (lf 7986798647)) (node (node (lf 5570256915) (lf 116559775957036) (lf 5570256915) (lf 5570256915)) (lf 3288702993) (lf 14967054547) (lf 1153061709118554302)) (node (lf 32437673631771) (lf 94905178124557991190806554) (lf 12913288357382577569822) (lf 3211553)) (node (lf 35736342700049) (lf 7084410014100092207262) (lf 16040960235) (lf 3473749))) (node (node (node (lf 79174032212100) (lf 17046683655) (lf 79174032212100) (lf 79174032212100)) (lf 26941055131685) (lf 15906513101) (lf 8523833435)) (node (node (lf 1677893637) (lf 13087752250) (lf 1677893637) (lf 1677893637)) (lf 3959873587) (lf 729113) (lf 3318163)) (node (lf 51129505521685) (lf 106115557187757) (lf 6913024035) (lf 3440941)) (node (lf 2885984291) (lf 106115557171361) (lf 15906726061) (lf 3424615)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185285) (lf 5167947781) (lf 7449976937)) (node (node (lf 1433745) (lf 105563585773596) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 6107586579) (lf 141304224768237)) (node (node (lf 17044108140563) (lf 15436636262) (lf 17044108140563) (lf 17044108140563)) (lf 65425170161703) (lf 1810525) (lf 3326223)) (node (lf 6375612447) (lf 69823350956079) (lf 61029808365639) (lf 3309887))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 12101532535097922191368) (lf 811059)) (node (node (lf 10805715081) (lf 1695784) (lf 10805715081) (lf 10805715081)) (lf 16040583343) (lf 119311307530437) (lf 69826975096895)) (node (node (lf 10330573015638421454868) (lf 138553901154406) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106115288719513) (lf 139103053717709) (lf 3490073)) (node (lf 1318945) (lf 106115691372719) (lf 7047274537) (lf 3457353))) (node (node (node (lf 1630343) (lf 1597447) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 1925315) (lf 17248755897)) (node (node (lf 12013707411) (lf 102266795671606) (lf 12013707411) (lf 12013707411)) (lf 4362477585) (lf 14564253847) (lf 17249067261)) (node (lf 10404368998033204142098) (lf 105015911276715) (lf 6376104025) (lf 3375401)) (node (lf 87045020344130017658339344) (lf 1441187619047604256) (lf 16040943787) (lf 3277151))) (node (node (node (lf 24740957888517) (lf 94568200896536) (lf 24740957888517) (lf 24740957888517)) (lf 11068532859376786292748) (lf 15906611405) (lf 17114833147)) (node (node (lf 5704491029) (lf 126456320278586) (lf 5704491029) (lf 5704491029)) (lf 12550856883) (lf 14564368537) (lf 3449251)) (node (lf 88521223397525) (lf 139100906021037) (lf 1859747) (lf 3391797)) (node (lf 11476967587) (lf 9445602264933595545776) (lf 15906480301) (lf 3391851))))) (node (node (node (node (node (lf 548899) (lf 3375473) (lf 548899) (lf 548899)) (lf 8338730055520019054755) (lf 1597507) (lf 8523735147)) (node (node (lf 95117487743109) (lf 13087473688) (lf 95117487743109) (lf 95117487743109)) (lf 95119232770189) (lf 647239) (lf 17114816731)) (node (node (lf 117108525670547) (lf 12885549120) (lf 117108525670547) (lf 117108525670547)) (lf 837769598262853778) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 121506572181645) (lf 139100905906333) (lf 15638225093) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 13758931077) (lf 202317522370608)) (node (node (lf 1695919) (lf 116558702215196) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 1794259) (lf 141304224653501)) (node (node (lf 100615582834835) (lf 14227767375) (lf 100615582834835) (lf 100615582834835)) (lf 11437512784544503480342) (lf 6241820749) (lf 3178773)) (node (lf 6375596055) (lf 69823216705583) (lf 108203214782563847118798886) (lf 3473729))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 13221666949) (lf 13221666949)) (lf 10920688686960707141640) (lf 876621) (lf 2056371)) (node (node (lf 1204243) (lf 100067101294636) (lf 1204243) (lf 1204243)) (lf 3288719401) (lf 119311307415701) (lf 14093884496544365527102)) (node (lf 119307817394327) (lf 1531963) (lf 995415378645057692) (lf 3326235)) (node (lf 4362346527) (lf 105015911309487) (lf 7449976939) (lf 3244363))) (node (node (node (lf 2751537157) (lf 1695879) (lf 2751537157) (lf 2751537157)) (lf 102816082649251) (lf 7315497029) (lf 15571026104)) (node (node (lf 1220629) (lf 13893025846) (lf 1220629) (lf 1220629)) (lf 105564995960976) (lf 118761350283414) (lf 3162371)) (node (lf 120409073885339) (lf 138001260044443) (lf 1585318752055656480) (lf 3522857)) (node (lf 106113677893785) (lf 106115691421881) (lf 68726792478765) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 3020202019) (lf 811075) (lf 110621361574202983892762670)) (node (node (lf 112710479093893) (lf 126454038577176) (lf 112710479093893) (lf 112710479093893)) (lf 6936768500368374268044) (lf 1695943) (lf 9372081034554964132026)) (node (node (lf 117108525670533) (lf 138551351017536) (lf 117108525670533) (lf 117108525670533)) (lf 20669939732) (lf 14832853147) (lf 3195149)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 15637979301) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 88859811084653856798556166) (lf 12027736546106338197510) (lf 974947)) (node (node (lf 2214731785) (lf 11543085096) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 51132995624981) (lf 1153060609606779068)) (node (node (lf 12282175639) (lf 16912449615) (lf 12282175639) (lf 12282175639)) (lf 101717107859607) (lf 8389369885) (lf 3277079)) (node (lf 12819112095) (lf 96114251527134608856825886) (lf 1071984270166999238) (lf 3227973))) (node (node (node (lf 73735) (lf 11543830572) (lf 73735) (lf 73735)) (lf 10920940892388331913224) (lf 1695949) (lf 137454121795762)) (node (node (lf 5570207763) (lf 13087637548) (lf 5570207763) (lf 5570207763)) (lf 3288703017) (lf 972894631594852500) (lf 141304358887647)) (node (lf 7969822190145161576584) (lf 11585104751532957909018) (lf 1826911) (lf 3440927)) (node (lf 35736342732817) (lf 140200551866527) (lf 7449960491) (lf 3375445))) (node (node (node (lf 2751668233) (lf 15436144742) (lf 2751668233) (lf 2751668233)) (lf 1053937981860438178) (lf 7315496973) (lf 8389615707)) (node (node (lf 5704425491) (lf 139650191573046) (lf 5704425491) (lf 5704425491)) (lf 483379) (lf 729173) (lf 3252619)) (node (lf 1286173) (lf 9224227824150619963546) (lf 193520221224992) (lf 3309867)) (node (lf 864779649745649808) (lf 141300197744825) (lf 68726792233005) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 3020201989) (lf 1859779) (lf 140203773452463)) (node (node (lf 9961593105864873607174) (lf 94568469331996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488437388) (lf 1728595) (lf 208915598884956)) (node (node (lf 954848892909928580) (lf 14227767363) (lf 954848892909928580) (lf 954848892909928580)) (lf 1499191) (lf 14698569883) (lf 3244303)) (node (lf 2214846491) (lf 35738356211759) (lf 129757540286628) (lf 3522875))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (lf 819750800901554310) (lf 1477237858288320580) (lf 1007699)) (node (node (lf 9731940489) (lf 548904) (lf 9731940489) (lf 9731940489)) (lf 16040452267) (lf 12544182333624451366932) (lf 69827243663455)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 139103053766869) (lf 3408153)) (node (lf 14966579355) (lf 106115691405487) (lf 1071983720075411622) (lf 3375433))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 1794255) (lf 1684415537855905846)) (node (node (lf 82814444134824463330082835) (lf 126455380754476) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416572945) (lf 14564352199) (lf 1153061709118423230)) (node (lf 32437539397651) (lf 105016045559987) (lf 17114587355) (lf 3178789)) (node (lf 2214797329) (lf 9371810785588483047582) (lf 16846266603) (lf 3490133))) (node (node (node (lf 83572078723204) (lf 17046757502) (lf 83572078723204) (lf 83572078723204)) (lf 59926403915789) (lf 14832738501) (lf 8523833403)) (node (node (lf 46730922074117) (lf 12482895930) (lf 46730922074117) (lf 46730922074117)) (lf 3691405347) (lf 1777877) (lf 3326211)) (node (lf 10478164982626875818004) (lf 106115557187741) (lf 13060772241828601151522) (lf 3457325)) (node (lf 6644080675) (lf 141300197728441) (lf 139104127639725) (lf 3457383)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (lf 94569074278532) (lf 5704818693) (lf 7449976881)) (node (node (lf 1302663) (lf 10469531676) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 12470404363979179180050) (lf 141304224768221)) (node (node (lf 30238247673875) (lf 16912449603) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579116744491030) (lf 6241869909) (lf 3457297)) (node (lf 2080595991) (lf 69823350956063) (lf 61029808365607) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 1477237858288320520) (lf 679987)) (node (node (lf 11879456905) (lf 14227767336) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 121510330785989) (lf 69826438225983)) (node (node (lf 10330573011789929414664) (lf 139653412798566) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953526455) (lf 121510330736797) (lf 3522841)) (node (lf 35736342749213) (lf 106115691372703) (lf 7047274537) (lf 3490121))) (node (node (node (lf 1122313) (lf 1105987) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 1925339) (lf 15638143161)) (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (lf 106114751783085) (lf 14967005383) (lf 141304359002305)) (node (lf 10404369013426501156891) (lf 105015911276699) (lf 6376103969) (lf 3408169)) (node (lf 88521357631641) (lf 175926223028272) (lf 9224444023324234498218) (lf 3318163))) (node (node (node (lf 42334217674757) (lf 100065759117336) (lf 42334217674757) (lf 42334217674757)) (lf 11068532859376786243596) (lf 14832738445) (lf 16980599019)) (node (node (lf 5704425477) (lf 138550948364346) (lf 5704425477) (lf 5704425477)) (lf 12282388643) (lf 1794139) (lf 3457285)) (node (lf 88521223397517) (lf 139100906021021) (lf 15772475619) (lf 3424565)) (node (lf 12013838499) (lf 9445602264933595545760) (lf 139104127393965) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9241c6838f044223bc552c34106652a8633e8925126a288c321859108f62a840de82d907c92a8633e89250cfe24d44a38683120219a40ca818d0d42054c331834f06820e3c47741b38cfa249433f8935155622b44a3868312020bbc54d830d0efa1bec3d1875f14461a043238643154a1a843718911118a0b6455083df141a16441c6838f037a076423d88ef032a064444980db03660d0419a4ab5825e0cd2552c67d124a19fc49a8aab115a251c341890105de2a6c18686b3070a0e1c48888db118a1df437d87a30ebe0b2c55086610efa1bec39b84ef09f6224c0ec8aa49543191c2dc85c31542092449f81d9044208a444988ef07be0d041c68332955719f4341890105de2a6c18680fd15562444371877d0df61cdc46284ef155a2ace4498ab186862abe27d8664955b07345524aab8cfa1a0c48082ef15360c343be86fb0f462a8c16c88c49553106425d4aa1918a0b645064a9b8cfa1a0c48082ef124a24d451186690c8608242cb847b08ee231410888db153e244416c8aa1061e1dec3be87090df61e4c3d18a9b154622b2553c4f3154b01bc0a14aa383a60f92550c0e701fa03e44568893070e0a5414b8195055e07941734a9f87061b8c3594a9d8cfa249449a85f914452a6e1c38091052a0a5c12882bf06a60f940a981bd03212a6607c84b6952f0e140f386b30902065254ac4230b2d2a4e04882969523089c1d08320836706cc0b64a8f8fda1cf2546c9610e712a2e27d89e295130df41328294950f0bbc4bf4a858b8210fa541c12f066d2a0632a8229064129fe16985eb14fb19c41c7869512de0f7a53dc05100a60c924f2c6390c66279253cc96507bd29d63278373094629d253bc36b06d21a3453ac1b302d529ce11485bf049529c60ec89cb0d2929be07c831494db0bf41da836c94d711f42ec846094d3025c1d9879b8e32200c3cd47278012040437388210e4d299e10e821b0039299632284cb0cfe1a04211846094c710a42ca4a61825602a252fc209061929761cd83de932326443c94a5b8946132a419c833106a1dea52cc9631049295e2bd859094ab043426747c381860ac405446e98dd21f0c2264a5385de0c32528c8230dd5293e3358694949b207c4154a4b8baa186c15e82b706d52926329839b0c1216f44a44a47836e14542ad46c981f213cc187863f096d1b1e364862d0d8d291633b834c948718cc31c86c4948320ac3e9c81f0fa528fe32983a5064528f631c869694770f1c05483c982c60f241b643c784ba0f1a51cc3431405273e30486208f8b1b7c4e7474b8f8a11321e3c3c706d51c16382874a946f1b743574a35879a0f3c0544a3384c20dc2518c10b145f1504509c4a1099927fe1db89fe835f0db41b881af142528b61bf86ae94570f2c19a4a2984f209fc2e4825a944f19f43574a258c921332511c67f0d021182510c541070a1aba50fc3c3078a02a250ec5290add275e37186628fe7275c3f94a1b876a0cd250cc6dd0cc1285e4c78312942b0c14181801c94270ad40544a118af21642507c5fb0b251d264148748941b0f94505c9ef062926fe3be86fb137d282623c84770d55281e33e86aa940b19c434b4a038dc61992500c7050f0527fe1dc80a893fb1c043c0474d8e0e1d324fdc7d1105220224fcc82d0eef203c3bb49f787760db2398c4a309991bd637a873093eb1ab4359867f12ad27a6324857d13d2133a3a0c8230e811dce414877293e71dfc40f8774938327043e849f18bf61ab24f7c94d0f451da641187689233246400e49ed8c92132a4f5c86b125202a24f4c1050039279e47a885700391db63a288030ed927964db83de93c7170c33049e18d8226cc3f149df8bf2165c23b86b293bb258c3ae49db836e05aa4ecc4f70cc9275e41a880693ab1e1c41a873493a7025c226871510461f124e8c5410d5d273e33e86ac939b170c33149cb92de0f924e4c7a90fd71fb43f549c78cb2163e2c784ce938b13f433349c38ad2209e41389c190521f924dfc7a307c926f625084e6937725b440449b99366201a4dbc6c31333266441947f5903e1fd23c8c7070f2126d629581d30ad126ce41a883293631fd440f8838935f1a0c32749ad8fe6169a4d5c1b301c204d24d4c1cb07c9269e2a786c0933f190c33f8681133d269625084e49347150435849a190721e2e40f878a933f1a7423084230b212676251864e933708a42d34999906a1e823c2c7070f09265e25084e2932b1df44c9c8290e6d20563208697102a264641a8824931f1f5c3c1498d820a1294266498b902a19024c4c2090b25261e32a85a70c7a0c924c2c089052d1c763da86f9812e1be438e4983811202a24c0c52f0ad125fe108830c92fb07641f0497b85de1a644bcc30f12ef1bf441547d78e0a1f5a4bac2ef061d25ce14b829303fa09c24b8c3e112df1e8c4b6c829104d25ae1a0896989fa1992255c4ab0c9d259e41a87f292cb1e844b1c8350f0d258640f87a492bf05ec0bb807d12bb055c0aa895b8012025c37588230e291bbe00486ed8dde1bb24acc2ed061d1eae38387aa92af14dc29e846092ab0f041e5838892a720a43e8495180121134376881d0f8d1bf637e877e929f19c434a494d90521df21b0c37b06c20a4a4a5c6850d0e118222ec45d0039252611485a70c7a0c824a3c53b0a8611824a2c22d0c16169a4a1c2d307bd) (ReplayFast.packedGroup 6 0x35a32bc81b0cad190640c86408e3f205c32045d38ffa174a2bbc7f10aed141e3ed8506893f1f3424f44718f9611c20d5c75103551c6e3a781aa81af1c8c06b47178e4a035a05ac71f01691c4e39080b4812f1c6c04b47038e26025a37fc717012d00d637f80348de71c0c01a40098de60022378c6f100111bde37b80088c0b106c3024a1588b6285238cc2d90e312a862e08aa095b3014456c4a3b85fa28ea570c40f15c12afe2778abe9497124c52549e9882e27a25bdc2fd0669251632a894496370ed458d4a898bee2a221e3c2fd078d28fe17a8a3e845f014c117449f881a127a2bbc40f0aed183e245860e8aab12242aa442188121082038c04f00e110be02a842e824b0144092412380a2048a3e1c3cb16f5125624987c288571044215407580ae01d2246c48d092904d602c81348477016c11d423980b608e230cc4930c3108de02d82368ab712442ad461b8926186a218c413086101de02b807696230adc5884a478922291a4d5c05913552dfe56e869686df0dbc04b4b7d824629460048a510e552c562998b1496f71a2436d4b7985e60bc410a86ee8dd71bac0044b7781ce063a5bac22904952dce08d84e696e31884315860705b6274a5b7c54f0db51e5e3d6879696db1dec3c9c8350f252dae0c880db03291d5e09883348dcf002410c86e710421d5a4c5c83513152da60ae835296cf03bc4ad4b6584c20daa5b1c68b06d52d8613182068ddb057400486ed0e852d7e099833496bb143428486d6959f2b3c187447f88fa11fc1494b5b92ee0c525acc12f09d1252e47c894a96af0bf41bd8b5296ab0bf45a9c68b04ca0daa5a8c68b0baa1b525a7c3bb0db12d362a785648ea7025c0ee871310421d4a5a5c6110da92c5607e8b149693180c3144b47845218242d54117822e05225a2c66b0d2d1e6e02f81488e330b1c16d83af875e1e6c04b436f90061c621b4c36f0c8e0da25a1c47d0a892d061768a80942b143c59f818b011a285259fc50d0a1e0db259ec08903152cee33582ed16292ce61c68400935b20d44d64b3782360c9259ac3110ec60922599c12909c92cc62f08598965f124c24785b4965b04bc0a5477f8cd61dfa595c1e70a912ca630186c2964f142c28484e2964b046c19c4b23877e0ef40544b218926124447388bd125a1b641c68a80963f0bb44bf43d387a20f4c0544b1d81ce0c3a58dc2fd06ee0db258cc6970c6e12ca2a6c5790b5d15262a684530a912c5e319863115fd2c563bf830e949b046c272494b90ae02a247ac68911ea252a3bfc77f149a1a5a589c11b0a9e1392588c5dd04dd2c3e1778312961b19ac3624b0b811207940ca47af903a1eba584c11f027d1c2e40e870a960f16043274a6b8c8a105435786ad0a1629aa582c4e709d2129c2ad49a589da13bc4d2893a960724fc32a88ee9603259c3ae4aff861e2bf64c784b495f71eac1f04af98ce22bde29786968f9303c4576444d8f92113257ac4f101f22bb2579c6e50cc92bc60a08aef951a0f92576c143132a0c3a575c5e10d612ba6371866095cf0d143334ae585da0c92520cadf14821a5a571c7e70add18162dd841f15c216a42d2822b0c0a2542570c5730aea254256fc52909692b7631b84b495b70bb41864ad98242047c4ad4ad785da0c423e8c7d1087a20a43dc4ad584420cda569c06f08812b461888acf8c7e12d24feca6f0ec727f43b14aad8d2a29964dd862a94470b8416f80a8933f07342b747398e72207c3f3895789ea15ba39fc4f515591cf640f87388e2b0b9433e89350cfe24940d9893b12ae267c32c8a648e0f1c1c39f42e58cfa0b9446246fb8e2a025a172c67d036624ec49289351446108c33e8925126a06cc49d86fb11260b9433f89570d06240432284cb09a213b4037873c959b25343dc4a67861628064ca81428e7b039c0a1873d05de2804187478789ee1982384c7870e121e841f046fb8cfa06cc49d86fb122227d61a189688df70f6433e89350cfe24940d9893b12ae288c43b86830c8a190c2fc842313ea13442cb810b020a299c1c442e58cfa06cc49d86fb11260b944b446fb8cfa19fc3408683124a24d451181b31276255c17281bd126a24940e681d9115a244437d838507fe12040c881b5032a036c0b642e58cfa0b94477833f0cfa0b9447783411126076448842e58cfa0c5c1728893159a22b40e9834312212b3633e8925126a06cc49d867f12ae1914565c10b159313f426642e58cfa24d433f8925026e0b943518ac9039a22b2564c6fb06890b9609b81bd0cfa24d433f8925036624ec4ab8a230d061a0432289f5090217fc23c84d1039a22b40838191068a05b404d80a3036a0b942004ac78f4a1e2c5404ac581220a52380c7010ec52b0e09480e4958306f41c683fe92c325841274761903e1d8255fc0f315592af64e4856e93bb0bd41c7822915022774126496192c21d8255dc9610f752ae621685ae955704c419b47c78f8e1132550c1d905b201bc1278143153b1d8c407873a9327264c3e84a9b825e139a0d9ca9d03652a5e07c894789e2076409e477d89f6199a37dc947070a1aca0d9ca9b0cfa1a0c48082ef124a24d4511867f061a1dec3be87090df61e4c3af87a3155622b44a381b301ce03e44498a971542244254bc6e3152d2a8633e8aa111892ade16983e495431a0c33e89010c8e2a842dc82d907be)) (q (ReplayFast.packedGroup 6 0x1bc5c5812104262a0440d890d044217ec2e185790b2616c41048603062220cc3614bad959a1102109c06f09e221643c6878b04261c8441c81d7150a1b0c304871c84ef1b8c36e89108277006c00c80110fb502d617a86e30dba242c42c8903120e232c2788911059e194c33b8bb30276084c5408a3f0642047c111806f0b822f3c5d687010e4a02d412782770c552eb627887e90e7620ec2b78aa70d86147c29380f70c0e2542109c78d0f1e1c845478bb682770bd433b8bb30ca60b3c483890310b207140eb86f917c62a0451f8bad0e3a04ec10985c1150a093c5f2c7670f812f8e167890712061e343c5872510721b1436185510c0e11342f68be18b8218aa5e7c06f147e04842788bad0e3a03dc5e74bdf9796050a5e7c14317962a125e4c5270add2ece32982270c1a0c844afc9a10d8505ce44186e3175221f444682f512fe1e043928173071a0e9444981b30d561b542f08603059e170431141738dc62ea443e82f5111a25fc3bd879312c6222c4448841110a27dc01f887901fa05cc29587058f061c143bd879302ee05ec0aa815900f2020437c895f089a095433c834c82e71b8c5d4887d04220bd40b9897e890301b44ad41738ef6258c17a87930dc62ea443e89f71112210444281d103820dbc37c872f090206cc35585e1059e1e043bb877b0f2609ec13f825702e602041a7867b0899120617a8677147e0d3c0ab8122807f0e1435986af0cd219fc340834f02a6063c0c8803f0902006408a4ba991160e0c5d4476d8eda24e444888ff01f20e3c5e789748edb1db447d888101f22f245d988c9059608440ec8a0c976723dc42a82ed174a0e1c5e2889b129a072c3d183e107ca0e6c1cc8718974b23e45d2476d85da0e3c3b68bdd17662f144bf88d497bb21f45edcbaf16ef1e8c4a6897e8edb0bb45bb876d17662f1445380f1061d2f1607c830e97670e3c5e7476d96ee09cc1c782ed02de0e1c5e286dd17b624ec5d986530cee1e844b18793136628fc40d8a45069e1b14361811f0242089c11185cf0a0a05743b6825897b70e3c5ecc2ed17af03e45eac30f17a725345e8c7a312f92dde1c782ed111a2ddc43c80fd061e2f3e4a687a3179b0b641ef4b7791160e3c176838717521b74449867705b229743d087a30f2625341a7830f02a62dda55dcabb08812f2e390873a974b2f045d24bc98dba24040ec839b05b22ef25d4cbc117512f1e2a7842d09d12f162fd86b29787173c004c0090ede09625e0c6af0d6619fc34085ff00212e4e44f8b92977f006400d87ba97771e943d481d917752ef61f187a50f522eee39e8bb98f2a2ede3f58bb589e201bc2e08aa709631104258856e976707645d8c2d907c52ebe16583de95c7073429584f115c62afa5d6c3a50ca60bd451f8bab971a0c825d4c6af0d6619fc34085ff174f006c00c87ec974b1abc359867f0d0217fc5d1c01b0032279a5d0c42d173f01bc5424b9d803600643e54b9b80de13d45424b998d5e1acc33f86810bfe203e00d880e971b089c5c64b97871a2e562a786d697270bd43298677148a0d3c36282550a0a1bb25c8c25312b52e3e034806305ea258c3c9832113ee2e361118ad8971704fc4ea8a3e9713107c25d4b8780de04fa5c2c0f30a56073439f8ae38e7a2b8a5c1c76110152e0611483248e3b121c38e842e96a714ac2b74b1b8b8615e4561c5950b262a8623c842a94772a340a14a158ca60c824fbc2f5044e094c190862d0699249645d88b712b5248632284cc923b0b242f189d292331be43f049158c2215fc2ef4905876a0dd419e83fb144604ac5bd48e384c22d8c00d48cf860a2d4c00c48b9860a2cfc29f816500321a2c1b643b98772156a450c2ed103a0c3c443c94d0f1121ae346851a90cf15ec3274861860a0c0c22d485d820a2b0a427c1670d1a2c6a423c2f105e61bba41ac68913ed20a61ba82df05c227fc054816306d12066287868d1032208e181837090431914267481f8c9a134240ec2ed0645206e176832090331a3422d8819060a0dc240cc16908b5205e494826104ca0044407c0190fe1203620884d08c0b1954302480386f628523fec4f515411fde1bd8a3a803b21cc00e47ed90861fb23efc8530fbd1f6e42d87da8fe321ac48c47cd90de1f323e5c8470f951efe43b87be8f7b212c3de47bb909e1eea230c86708c11ece43287b28f3f01343cf441380ba104a203c85f080d10c62478430885f121c205842e88c32184230401b80361182008c01108c1006600c8460803b248400e47ed910e00723efc8e300391f6e482801c8f9b247400e47cb914200723dfc92500391ef645c801c8f77233c00e47b3922a00723cfc85d0039116e22d801c8827104c00e4407880e007220ac41500391146228801c8823104400e4417882e007237bc79f0ded1d1e3cf87468e671e7c39947118f3e1c4204bc7df012d00263ef80088de3200c378449f903a127a3acc81d0eb11cb640e872c8e53207439447ad903a1eca3a5c8230e951bae41186ea8e1f208c387470390421c0a0d5c7ad03551d9e3d687668ef31eb43bc4641903e19023cac81f0f751c7e414871e8ba720a42e9475190521e5238bc7ed0e2d1c4e3f687128de71fb4379474f8fda1efa238c80f08e102d640780b4806b203c01a4725901e2032391c80f0fed1c8640787bc8a0f20d428340d7906a) (ReplayFast.packedGroup 6 0x196c2dc85c3121a01bc3048629100e204c4d987670e0e01e4126813f071a2c961108b24981713c407c8c0a96d713c43718b6b070e30325b5c4f10dc62dac606cb851139302e17782770dc60c3c3c08c07121a30262e080b4980f1e043928c058b7a18243144b6b921217ec35886430cfe1a042c885930092086c3ed801901222daa3fec6dd01f20b645fd87fd12012aa63d089b30d8d1ff60ec82d90ffa16e42e188fd0c122ee23fec0f905b2076460184f10ffa17ec1c38a0d07ca226c10487a30a5616644a98aa898072324600c21114192ffe2a9812497fb0e741cf86fe8ffb17ec35886430b2608243fe4bfb92ea2fe64a687a317ef07641f24bf58baa18625f9c8e70036004400c87de977b0b640ec8bbc977318a4409880b10221c1c5dc4bf18266156c2714349869218a25f7c7eb10212fb627880f30a5612d25f5c5790b86164a5eec67700f12eae29584ba975316bc2d982bb0c35283e4408a0f10fd2d9e3928baa941f283c5b38883067e198c2dc8ba910fa08444e6888f059e2f744498be983660f0435586d5080617cc158861897bb0bbc33b86090c52201c40989b30f0a01e4189838d01fa0ffc1c288789783147c293844c96cf283c5b34bb78bc22eaa5b3c2d905de2d9c44785bd171e224c0d986ab0bc217ec43e8bdd150e0e343c286d510262eae3018622971f19dc1ca899987be266403c4b6785b22224420888513c6170c27685c1016a1e9c3c083df07ca294c4ba83910726076c106821516cd283e17786e30dba220c4498677072a0b641ef8bdd0f421e8c4d9894d00f2294c447876d84120d562bc85c3141d0d2640887eb0add0b7e30686fe816b15e439087250c5618a42f086030b2216bc20c842d086d01e632886090d8500d63b680351272243c44888ff016a01e44a088ff112224e417a8355071a2e3c104821111b213c4439893115c61704455838108020afc16f8a230ab21b5c36c86850c061864314834917471e544054b8f90e227de07c83110f021c040378a7313ed0d561aa84f101f224bc48f8871150224f403785c10b8615e44fb8209041a08541a485930f821d3c2f08707102218843158213027e0a8456c49f781f20c443c18781151e1d3c38084f1042601bc2e08aa704962a140e282270e390d5627880f90f121e343c7894d0e021c8454783110412083410a8213125e247c1a4893d00de16f4114813f049a0b1c56c43498b8615e42ca81c9883201bc2e08440816b243c370894100f324bc48f8871016a1e2403c80d7929a2a1a05ac4f1074a19dc32982f515020c8449e822100de15e42e185b10b66180c21686c3150a1e5441c407981f20bd41d28677176613c432987890f1e258c3c5894d0ea2254c54780d710720c4410986c50d86083410a85530aa2181c05a83490abe2e2a01ac76d00f223c447d88810dc60d5446482ed01f2084418887830f022a3c38080350dc60d540e488c88a0b00445d141c9859e07242798b8683930c6c0378246806b1b8c1aa88c904220bb407c83110f021ddc3c1874f151e1dec4d9896311ee23cc01a81b30d5e1aac1c285e111360b3427881cd0a562bd409e8b1700c62eaa01aca8111fa1b8c1aa88c911ee23cc32983230642046c1108227044601bc2798aa70a0a1abc1c2889b03922b6403e80348a0b190c32286690d8a1b0c2a7860309d616c421685b9087d0d561c18ba48693025c1b7876f0e8a09640ae8354861715442a989d2842701a40eb814282e701bc5f340d78fc62f8a05ac143027a01a456c407985ea1db40b98079074a09dc17286af0d56178405a8869122e249c4858b9911aa0e1410888a701e20c2c3bd87810eee0b3416783a307421be437f82f504fe09ec040807d0692095412b844d0dde2b6424e80d6816b0e9413b82e50d561abc1c682f5178a1e0c3c087eb0e4a02d41c18385042617841d2838d059e2f8c282495d8936047c06b4505915a1b5430186268427236c44b86d70a9e13c40e6852b0ad102d62f08317068a244436a86630c0616e4310407985ea02d4109850505ca1abc3558383070a17845c78869122e249c46a88a7042203c45db830b0f121dec3c989f7059e0bd4078830b0f021ddc3bd879304fe09ec03c807d04aa2b6440e862d12ba0d3a5c7c2e50d561abc1c2838305ea2f143c18a8f171e2f02166c2cd00f209fa01ac41f00692e3e2f082f5178a1e0c3f58be309e20bd45e287810eee0844167827b04ae1dec4b1879313ee2a04392870101f2228c44f8b8f162e147c293874b1002183c3134b8f913e228c167821111422e3c5f3c5c1049d2f0655f88968a0b0bd432986770a0a2e6446a8211176e1e2439b87b9106e28fc362811b0a9e01bc5e086af070a229c5e7c0f10e7d2f0632284eb09ca10b42768a84976f24a44a68751061600fc07888a6973324a41c18b9397822e62282c67705ea2edc5e2877b1366258c3c187eb0f262ecc5e783850cee194c36282f5069e14142448a3f0242047c53d8be3112e05745c9874500c60dbc0eb8af4979f19dc32982f5178a1dec4d986c50a9e258c51f811b0f061d3c3578645179d2f8e27881cd16a52f3e27584e5085a13b45cf4bbf80222efa5dbc5fb153d084e05a82f5062e242c1a28bc50ef6258c54089cd121902d637180b504ee084c4854b8b893612d2109c2f50cee2ecc07c865309e2))) (q (q (ReplayFast.packedGroup 6 0x198a646c6930882322e3ca882a991313c456f4c8785ea0e9454089a117b90e8e1d183a10dfd321641587d30975320e41587d30965261617089849903126c25b41c398d6070a63fc54f161931f60cc81a70ad11c7e1c98c7d07c10bee17d849b0e3d31f60cb834e98f7066409f4b39857e2ce2548c2f51521312e17a8121189531e618d824c807f1d2c620803f13a5070e63b89d303860e7c1f04c77858a0e741ef4c758df631ce10686ea98e30bd45404c6f874a1b0a636c8751246274a635c2d703aa0f92634c1c502420502633c3fb16be288a632c19f069d318e2988c618bd21a4a62fc2db0c5531762068409096529ee53d885098b7122c3104c5991a2213446689d298af047434085f906913156253864e8417082c111824898a70c845c6832298a315f42cb4c4f849e07cc1264c4d986e16c2625c3a306452006400860e989324c400d801100320072623c3951799203e494880e974f1a0433f888b00222e9a622c67f0d0204ea56ac24b02362b52621c2cf05b2232a38dcc4115b21bec2a981c50e3531061d683ab0df530fe42387c6987b1bbc5fe4c3b80d207540a14ba7911619fc3408ba6987307442b74c37844208241244c3583a60f82575c64515d530ce1248025049930c61ca8bae985f147c2b44c2d891618a2615c7eb0ad930a620a84170c9d309e244856c984b018c019824e9847149c2b24c1d896a119425b4be9858a0e441ef4be391b62eee2fd86b08a0f126428f85510a0d2e5e24d8a5194a204925b6c19b033a1b125a9c48b09121b02382c40d081e262a1aac6770aa60d5213ac677074e00fe30686c2806b00d445988c304ea00fc1ec88bf10f60d143824349917a0d2201fc8b3117e09d44588b9705ea21ec45a803f01f206cc3578385061e22543c187eb17c500fe33b83a50ca622fc5cb82f510f603e401f8895061e22843bd8783023626cc3eb86c50a9e07345a984e5092e2fb25a9c0f9061e1e0c3f584ed16a500fe43d88bf01f222f41878b6d007d2e5e43d86e30dba22d446281d90ff92e1630185b08ffb03e45b5427584ea22ca201c5530e3909d645f827510f50d26008801b00321ef213ac0f904ea22d41a484f308051ed61ca8bdc8e0b03e41a4866509da100e07c8975129a1e8c3c187eb03b22dac1f0856d118a06cc5cb43498dba2e14462427585de0cfc3718665109622f43da88af09da03e445b884911760d2415f82c3080a100c1c2838d07822254462852b039a15bc38287e306261e4c13a8a4486930cfc3718c130cca13b42dc87fd100e26cc4e688c106922fa446243498cee182403c8349071a22541c283fe8ffb18ac31485e10d560b944e6860911811ed61c187fc81030e1444a4035806a02043da4b9d85b207645dd83e4869307342958348964b2fbc31447b591da23fc448893901f22e7460e889101f20cfc61087830f022a3c38087b512820f0420182bf182619942dc806f049a13b4592813e8f6b0cfc610877b13661ed415f8403071a2f744e6893c8f6b1ed4610c2ef17892e76448893901f223fc5ce89410dc230764878bfb85b22fea5cec891127203e447f8c1d121e0b644ba83951739307647f82ef112224e4476833f183a0afc16782c705b623645e284f10cee03e4438877b0f0626cc547874f00de2b8c5538a851156071438e8381183f01e41c683fa983b23fc1778891127203e43da830e97271c9431447b589e203e449788710f061e04547874f0e4a084c03785c1154e2a146038b930f6a10ba60dc72517c1305630486510d81304606d81149733126428f84b49727071437c860d0c510d561d486c4823b19fc2f986b08103020447d888d05de04741aa890b1732235410882cf04a60c321aac8fb06aa2232507c9ef0619203e008880e8e2f0e3430186d486ab0b641aa88d504221c5c0b940d781ae1e8a38bc0d70ebd0d564948b93070e229c166c0f103962f4a08ec6e30dba242c49d82d903b22e3c1f289370f462534529820904220d5446a4081806a1c5a03ec21114de1e043bb8783059a09fc13d808100fa04724c4c27f04f6020c12b86e90e191ff620283ff077e288a38bca0f13121ff46088c150b861c5c15f82cf1196232446388d705de0cfc5e284030ef60e341e089b318351c5e60a85c30b7203e438b82111196232446388d705de0cfc03784f3178a1dec3c1878113662a3c380813f049a046c1108339071a0f0460dcbdd11b530663af894d0629305e1298bc4982b305410882cf0e2f29bc129c7810e0205ca08ec0f905de095412982570f8e113437786f90936055c08e8716982b232c4638c13867e198a09dc909027530463fe85fb0d662a7c1c38ae31139303e5378995154d2dae4ba839516d52e764f783de95df00445ce49898ffa2bbc4c44c0d80a2013c09f4aef8b720b6407c8c1100de303c606889b03962bbc5534c1185b203e44ba8781129a1c943d183df072a06cc35585e117c1262616c87fd01f207644c44c0f919208445378763049d30361c38ba498172a6401684690105300e108817293132f4c60185fb0d562834321898897a726fc4ba4b85872a2f4c4ba4b6b93de0f823fec6e30ffa237c4788c0b059e232c5b5865909e21b8c42d86dd0b8617ec5c28431113a0e1c35886450d022fc65f884e696d71b8c60582cf16d6232a605c2770cee13c437180f91816) (ReplayFast.packedGroup 6 0x2ce4478839b0cce215c2188d3f0c12194c3fd87f50f2220e403c86c70c72153c1918d47823613a269fcd3f0c12194c2dc85a7045222ca69fc39b0c6a01e441f883b0f221c8c52488b29a7b2ce447881190dba240427686671a8e34f446e8d4b11fa182469f84ef11f6046436e89010ca626f4668811b0a9e1b1c41f87911039352e2768d498b86199a6a2c57f0c9d350608684cf007a053269ec1190dba13b43338d451a7a13d42778d41110223ec2d6812f09420cdc272830105fe06ec209855b021a14dc2664d4792020e341cd88dd1a7a351642b84311a81350e33a86c09a8313b427a84ef1987220466188fa9a7f215c2184d3d89da13d4277888111f604bc66185ad0671303e07c8c0e9a7716cc0fd8c9c9a7301242154119823222ca69bcabd07c134ae0e9856a9a47348c3144d2987c6259440e4d218da61b542a7838d19992b2e2a786d282332ce447882d91a56237408c8acb11f60bb4674889b070e23244bf87810dfa1c943d283df14ba0e3448087150daa180c677c5c10c5133a60e980fd07ca338e4f7830e9597046459c88f11a56237416c885511e62b2c1c3889b05da074c1f287a10f46258c4a6830d061e08340178d1901e203b447e86f10caa08a43978ce302460c92565c11916722b2c2a08388959734ac46e811915962ce447882d911f21aac32186450d0219fc1728ce90a0a297444084230f4a1e9c2c887610f2a1c9460dc5b91a512b2e59c88f105b217843548cef09462b2c1f28c1b0f4d33a627e84cd02160e22565c1d903a62204565889a8233046447d8ce919de1a0429b86ae823304642f08b3911e20b642e08bef1a42226a5d2cba51191046659c88f11a56237416c86b30d5a046428e81b311360e6c69ac1d307c61ea43f58d3389de15ba695c5c11a5534c64a984b49a5734ac4408d2f86822aba696c5c311f934ae59c88f105b207646798b3911e2076416c83e50f4a1e9c3b087951a52198427685a180de18a405a824d150a168447e4d298b8623f427a806f0c5209342d08a849a4f07641f14d25842233d2689c62b1a26204a691c7f30b49265618a89950e7d34461e1861896731b8c59c8ab111012ce659c88b2823323e435986ad0a76150c68841138226003408c4b398dc62ce446e8ccb09ee23ec3718ae311360e14690cd210d5e1acc3408cee9a4323e429d854319de141433f86ac96732ce468fc0e701e203e444d88fb09ee28ba59ccb390b8623f417685b911e623dc18782ed09ea08a432a806f1a3a1dec3c1878112c62a3c3808a81042629cc126820d042a0a7c56c4b398dc6215460988dd05da2ce447e86610cc60d0c44088b309ee23ec68c89f696731b8c59c878711f52ce64eb8343110222cc03786e31826237411484f50caa0bb468d80f91a3a347c5478abf0286226c0de8385178a1dec3c089630e022a0459c824c9a3f01bc11482ed11e623dc3c7876515020934539829f041a085416d8ad89a3b0c944ea813e9a3717044594d19841208445f585fb1191345e16781729a2b25345e24d138ece05ca563c2d907362b1c52e4d118cfe14125f7c52b09de074c5f74ce98d5a1acc33f8ce89a1f076416c806f0b82050c39d873d0e4a1e943f3862907c61afc2b64d0d8b7a08a43048325198e169a685c94515b13426250864e99d323e429b8ce89a0f19f43274d05839a04f2681c6430b213406540896507c533fe2de82d903b22ef45dc838d0c06182448081b319fb1b7436a4cfb934201e25f7c56f17de18aa67cc6dd0cc933de39087e899eb0b640b94cf399aa0f92678c21b043a1172677c8f90be617e42824ced8af216ca4b0c96107c933ae32684cc99d314f42824ce788521042672c9bb0c4d338e1cc8ce112ca206a670c39919bf071c1f04cdd864a0c8437881a50e5e048a66dc4f105da336607c8adf131f263c1874cd783b22bd266ac7250f4d334e1f089ef1841334627b899694770ae415d86d4804b03d450683e5004a28ea137c2b304dd2d961818b64999f0c140b2836c999b0f8c615cc2b0f5109be100826e99970cfc3324cc985da0e6c19146c9929a254c3644a1b85fa286a63ac21518e903ce29581cd09e203cc461856f0fde1c1c5534cc78e461e32662c82108ee2482530c6390d8508d619e8b2306660cd411a8a60998704bc4de4cc184d6081a65fc2ff0602104217bc2f705f21baa65ec595197719242674cb993961a6a65bc7d90f0a2f1265ac6c1196726e43104cb18c2a1b52657c8570cb21b84480866b09e214a403785c311fa10c4304865113c2153c27484e30236125c07c899315bd32b652789bb0c4532ae39e87e6995325fc10887810e0229ca653c69513761882652c69512ee0c32651c4ef09762e6420d89d29943308464fc977140932762d985af057608da4c9c993027d1d1e1a780d1069a0d3c2e4815d0e8e113264dc5c3154132662f582cf15592a862bc85b30b5e185c11b800f03f62fac5508594992f26e431449e193c215925dac5c10b362fac2f08bb4990b13c42948c850d251f46279840b081a10243e88a98992b1c843ea49a985b226a2649c4f103ae28725dac4f300de14a43498831105620b441787070f2a1c943f58bb5150a18ac62f81c5058e1c72648c4f3039a2872201c5c10d2620ac416882f0f2a1c943f58a850c5618842b282c705b618242014c8f8dc2)) (q (ReplayFast.packedGroup 6 0x1e43608cef07560b6c18542f789f6199c0a288dd0b8623f41148655023223fc68f85b910aa23cc47b82d914ca178c2f482f7147a1a5c31a866f18661e843d2896312ce1d841908325128a09340d2806d13a530ce1ef83e519c20e5c0ed89d285ef0b641148655104a20c441689630f561d9c39283e519c209346198d61037a076c02f86fb029e0bdc59b4d1f8a5223ec2508d1e9ae30b5c0ed83e49adf0e6c563860905b227926b6c6e112d135ae1678a649403280418a4d6981ce356e28e84cc9a7b0c5418680f5108d27ee37d86ff0dd6168642380e9061d05166b488f1028a22cc1a0888105b207641f287a50f2a1d843d384f513f616820a2cd6911e2356c47d81450cc625a469e49fb83b227ea6b4cd5b11f605146b3c33f13b1356e08c88ff1ab613b427d88811acb14a457e4a6594ca1a6a6b1c5eb0d352bf607c8afd106220ac3c287d3159d2bf607c8a3d0d2e2f1431b8afc9ab7358c1a08881067e356c4784d63828a19926b0c5bd0c1618a26aec5e31ab9357e164891d13a6357633686949a83183430389d29a6314a452049c393861a5a413c8270d2d26062dd89ce880707344c04145828a100c47d4b39992a11020a2cd4111e21b84480833f09ee199c2dc84a1023223fc335814511022ce442b88b300de170c47e84310c1219444cb8bf10a9e142436084cb107a10643a78440995f34c43f24403823223fc6a088f10a521b84480866b028a220459c86971166046447f882f0fd6324c415879510621d9c41685290dc22404335885511e623dc65785c100de159422084030836178c2d082c706152de61878b79062935066a0814511022ce40ec88b305b20f943d287a70ec21e542d0c7250b8216826adcb9d11653556413869a9a83051469ec88103b222cc16c89fb93f60f92368c3d90dc9051627d83410cce05142e1811910ae1b9421885ad825e2a6c274864d0da20cd20a2c12f068223e442b86e1037605142d6833706720c0417f83f31646279c039814e9a531a4c41385649a3f147429784cd0216226a59cc1191a3e0f6427a8881167213b437284ef11f604bc25084e51a821b4419a830105fe279a68fc8f109ea220459c84ed025e199c2e181449a33153c4cb4b39868213d44404a2f8dc21994665834311ba22cc44080f90cc223cc47b84f300de2ce451782db058e34b460dc06f05da19541148a731a3a08541068ad8967301bc27980f9023223fc42b875f0eca254c547813f0236170c21884e7092e3222517c24d045234b24fdc7a70e4a1e943ca876111660b6460d44b18a521a6a0a2c4fb067e23e442b8ccb0dc210c40dd411982321b744808b3911e2355446e839b0ca612c432d865d1a3e220445982d90b8227ec08d81451a5220740e9878d11361c94677860911fa28bc47d8b2589de02d24fdc119096222cc2e08b3911e20b646aa88dd05da1b74480839b0ca6196c32e885713f613bc47d84a1137a1394218854f0af2352c30185b104420c843c687011a3209224fdc1190962347c44088b30b822ce447882d90dba240469e8d5511ba0e6c32d865d164a071c0e981db11360e1c4fd878d0e4a33bc30480b511f927ee0de888105da2404329885710aa23dc40d881d1502088411388fd0dfe1cb409180c70192034c4fd8d4b0c0616c4324858109ca105c523808d0212062a4fdc54f0abe139432484a10b6223ec30184b513f633ba592c5c105b20bb4480839b1a022c9268fcd5511ba0bb408c86dd12022ce4478839b1a3e2f526acc4e709c606e46abc0d90269355659c88f102321b74258865d12020d04459888109ea343c07380f901e223ec517889a9aa7180c6a5c6c7137233ba69fc5271a9534f646482d3068222cc46e82ed12fe27bc52e4d3998560f920ddc4e909ce2c1432681bb16bd346e2bc84550be6330e5f58c979a7216423fac7030e1a020a258cd1b02321fd432c8d3d167223c436e89010962330c0ec84fb1101308e1ce860d0592325c36349c18a4e106c61189c1096533fe3398d3e998715b43f787e90ece1c9466186030c1223f467f822111660b64124862b1a9f0824693c5e117d533fe2bc85b0998715b43f487251aa512c608c87f50cb234f459c88f10dba240442a88f311ee13ec27b888111f6076467f8d271a9e106466188fd0af216442f08621096201bc4594cc39672330c4784d4f82321b744808d3d0fea13dc47d8b3911e213ec44081d90cb233fc66188f711e6215469385531a9e1e9c6a8871d086e1e544058d538c520b644594d51873a0b241f14d4f8e421c9421b862905921c72693c5530c121834303871d0616149c20d856f19ee10da67fc1d905ba01ac25886290c121afc592c8fd07c602d43d344b19026202c40887070f2a1fac25881428feb199c69681190dba240459c88f11a4e1fd446e86671a7a215c2cd8431164a153c66884e911f604bc4408cc399fe22ca592c8570b3610c43288609073a0e7c2dc885511e623dc6a786c10ce619d459289d311660b6467788110fd615b461181d919852c960ed82dd164a15b26a7c83d10761fac392856d07b618a2693cd271165353625084ca9a97182403c86c70ce60c2a693c7f511ba046436e8b3911e2199c480885705b2170c47e84310c1233bc403881313661eac3638d270a9e2d644404d3f8cea274a3fac6670b86046436e890111fa) (q (ReplayFast.packedGroup 6 0x46447f88550b8227dc10485790b2a2ed420c863716722a622cec2090b2912de0a288dd01a608a42df806f0caa046447f885511e623dc2ce84b709da13dc47d861f13ee03e410682151a3a18ec6498d0b15b2259c16388071ac118ee3f187ef12ce1c1c1098d0a8c3f051417688dc896f051446e80d3045216fc037859b10ae10c430f875d0f9e093412582db058e12dc176863a896f046c2738497041a12da31dc0d3028a23742df861f0fc616742cd8857086219540af88f1026e34344808a2f11f612844cb8d590a9e133428e84f50ac9187e2ce814511ba08a42df859b10ae10c432a815f11e2258c4b385a70c12240451788fb137a046c572459d8c3e051446e80d3045216fc037859b10ae10c432a815f11e218f431a859d0ff218ec126875d12c626cc192811b137a13a447d854f145e269a31dc8f710aa051446e80d30b36215c218806f0b7e08a431e86350c3e16743fc87fb12a615d431d85710caa04dc47c82db058e12dc192878b10721b2c4d088fb0942265c6ac854f0372133c09a842301c6193c47a89a78d8224024d0c14511ba18f411480d30caa0c943c588390ff215d431a85bf00de057c478885511e623dc2798a2f1a3a24046c08c4100f11b2e0a288dd0c7a08a406986550b36215c21885bf0c7615d43fc88f710aa01bc31a861f0b3a1fec4a982db058e12dc192878b1072057c47888f3137a13a447d854f09e628bc68e89011b02310436544b781a6051446e88f311ee046c56c89bd11f613cc07b841f096d1fee11486550f121d7c41b83251502093408d81210e32269c27447f98aea18f40a288dd01a608a42df806f0caa046447f88f311ee13b427b88fb0ff21e243af87b90fca0c94540824d04961104649829f00662b623fcc11911fe18ec069895301f2322230fc14511ba034c11485bf00de166c42b84310caa057c47887f90b5216ac31e86350c06187c126875d0eca258c3a783251502046c1c6860912021b8436a8645087e13b4273461f8542051446e80d30b7e01bc0af811911fe215447b82db0c12187c3fd87890f1a25b43908693087610fc28e841909da13cc6a688fa8ff708a432a8325150204841d747f9828a237417685bf01a6051446e82290ff61fe43a787910b36215c2188655064a046c4d084ed09e626f447d49a181a601bc21f431984520c6403c415f85b2057a4aec4a109ee10f666889bd1ab206e4266831b8a12156a0afc5c102bd0c664d0832682bf034c69683d9028a04dc0af84ed15cd057e0a280d3026e0f64696815f11f60d140eac4f70ccd057e0698bbd01a601bc0a288dd023223fc42a88f311ee0e5c1cc81d50fde057c64986fa82bf034c0378d2d02be09343b28a8f01f2034c0ec8aa682bf1d0447b88f310aa051446e80d300de07543ec87c1073624041cc84ad023223fc114822306360c6447e8d81027e1cd439d870102be1bac612843d085a2a820afc49b12ba12d4281853302bd07561cc83970e0e1d9c63c824d189e075418d86fb027e360607580f70dd534b66c08d2c974718ac5d1844098f31c1c3b38c7902813606069814511ba0b642dc822900de09343b087a517ee034a6bfccc510621a5a662c2ed0f561e143c88cc507bd257e32985b30b5e0884301895f1035034e06988b29afb079c085814a9af714a434b4d738a42349e337869688d714b417bc5e90d35090634b869508d614843e340d391020bdc1a188f101a6197432d82d9048133161908ac7847a0c323cdc6530cd60bb45638321047a0c343bd86fd136620ac3cd4ac78cd61e243c5896d10721e6e34b855f161909060a288dd05da046447f885511e623dc56383df07ca0e5c1cd839903b617046bc80970df217a42f18805089a14843378697106220b43c28725061a33bc120860f0caa1e6a563c14511ba0bb408c88ff0f461e9c4a6896d0e4a0c341878209042a08341208ac70c5a195434a8d2711f92b1e3d08963028a2374176885511e60c9456380c90dd50906104814511ba0884114824111fa15e45dbcbeb176e16c2563c7a50ec21e844b1814511ba215447b881b072e0e6437d806d0903170412640d3828a237444082f705da0d0c478885511e623dc54588fd0caa08a42df8d73042a083416c80d30f421e8c3d28963129a1d845408325061e09341cb839901921202069c14511ba0bdc440834311e22a2c47e82ed1aee2b1c48082d90cbe16fc6b9820d042a08a432a88f910aa23cc47b83df071a0e5c1cc80d3064a1e243c6894d0e021c94187824d01ce01b437f86ef01de23ec67786030daa331447a40d3828a237444082f7068623c408c88ff1aee0b641ef8399072e2a2c47e82ed0cbe16fc6b9820d042a08a442b843110aa23cc47b811b1af60c3c3c187810fae1c04126806d0dfe1bbc06989bd11f613bc56f4d7b91020bdc1a188f105b2051446e83df07322a2c47e85bf1ae6083410a885511e603245be479b85da209441889630f561e143b3832507ca0c3c126811b037a039c3cd4d798c56299455688130a4214b433687ab186535de27d86609ae7051446e82ed068623c418687810e0208a468fc2d904910bde44084fb0cca220408c88ff09f6347c33385b9028a237442a88f311ee170c47e82f711e21b846b989009aeb19ac34989bb139d35ce304866b0caa1a5c6538825105a178c2f489b30e4a) (ReplayFast.packedGroup 6 0x84413d4a6b8922124c5a748238a8614ec00d48198a8617e435843d78b020c0c00a800f0d060dfc32783d70dba38c430886af14d6206400d43d786fe1a0c1818a4b07ad184e2948cb887af160418186450d62142c2a1801b04d6208c2ef861306d6058c1eb4e47834a04f2722cbcd12cb25945a04a9584520bb46f28d1e864f26cc4b18b41152a23ba18fc3270c660c7a721c06f09e6093454e813e936f19ac4db8bcc946703e429484f10d2620c441587850fa62b42103c37b002a003c5198261040e38da720c33f1bb118be31e862f064138fe4b189b3199238f658986c49c770ac430d4b9397261e9a541c341150538e662e80ef0dd5238e4058628840f00540078a3306f6024410388e2890714fc2414e3784360a3414a4a958cd601e24c1c21b0bfa2a523fbc4a109ee260a146c5f51c6d081e1308015001e28cc1bd83030122022400d89ff146a160c411868b036a1fdc1eb8207057a0a342ef4e378bfa006a71ac4cb0306133a4c1c261002a003c519837b060638d410d857d040e38dc211801b0bea208c14a81b5130538de2be821b0996165c29f85f5003538d600a800f14660dec471853f0846132a719c0f103962832718c6dd0cfa38be356847d0d5d38b6036843e90ab382c09f88550df538ae1d28a148103230c29580809c5325344b68a3d061d389e29b853d17e5389607d88469c47156c04d81b100ea0522710c3870bf61a043584a3386f6059c34688611465387e07c84b49c3b03ac5c54e1b85b60b1c1854e198c1a15bc2b281d70615385e341811d0d6217e45f943b7876e0da270ac0e711e9384e2948ca09c2310a440f4e0f84d6208a706c5290975382e0eb8069028138264a9896d1849381e4a98ad090471a2c4114e05860a1f7a701c25d051d2d8e346816706d917662ec8b629c0314ec3574b3389522cca6ffc36f0e5e04926fec6fd0f4a37e26fdc52d0d3537e616c8bf69bef14844e94df59852117422d868e9be7085410686ee9be3290c5404def86f60db2664c653199137261108b849b1f059c0c9486b82ce21aa6afc6490b21343e17285370d5500fe329803e923b1a1c48e4b9789ea343a33ac40d172d0ba62c1867485c71a2434286870a090276171809d05d1316e16e8d5e807f2d4c01f4b7198b62dc2302c4ef0c09328e6c78ca2977317045dc49f785da27da654c2ed1951247622f891c9a83122c6a0415f80a6057a4a4c6551291270627789c09a1b194c686430b89120c2a6b0c6491b912e5e0288b9698db24cc636492590922492471c30311c533061638d608ceb0c0c66045078cea141a4c2c38113091c7602a871c90bb12a442e4d6d868635b248ac68512292efe4698bbe8a0b23e42824d278d16349a218c05d086137b61bd8195031e02340b287be9bd70f7c1f2839103b61bfa144c93500220a226f4c2010471347e2de8d1e9bcf09246f2c763061918163bd878312ce1d3c3028ddc9bc71d9c12440bd817a01d26f0c26506e1377e2fb86ac9bbb16ec21b47098e12206a6edc9770d35370e2f58dc2851324d400d80190f7d0a16043800d009200ec142828105120db40628483030205aa6ecc3b505fa0cca6ebc51d0ac932ce65986c69bab02444b94dd3997e267262bc6b318ae1aba6e8c691006a0ed41bc83fe9b9f19fc6e6c5f30d5926b64d687e29b971e143f74d81839a3602661c5790b5e2ea422a85d51985321620c85e11909372626584cd008e036420b4b39967212ca6e3c3850a861aca6e2c64d09c5370e4b6869a9b8312a409884ea9b7f076c2b74dbd86f605940c94dbb8cd61b026dcc38711952b2e3018aca9b6f03cc49c4db580b2016c19c4d5589ea35526d9c085031536c631686949633254c4b68b189b5f153c6684d55839a14bc6aa856e9b5b242c4eb89389b3b36745204d9989e20bbc6cc4dab841e1bba6d4c5eb149d366607c85291b31369e4dd8692995f074c2958cae9b4b368c1698277121d368e46c86dd11b5368648582d311a9367e48682d311ad367631f8d989b370bfc18087da9b33361c1894d9792161b8c49c4d958dba198a6c9c5530d8932be65785689b23124c24886d29b1f103420484b88537076c1ed834d03ea0a6c4ad4d8d83b234b2032c0f500ca050a0a7c075029d362e08588f49b13052c01c814e9b0f1e0c37e87d710562dfa6c2c2ff0825360e07e80f11119360629789c29ad319ac57b4aab86022aaa577c94d12da0c3431c8698914b22945774d2d80de13d40a14d278d061a346244207856a0ae41034d118bf61f1262ac68718a931e600d8c789a17231c10888b098f300640088461060e30a20a2c1450649309656e8692977b14742b74bb58c12169a57ec12f09f226f2573c7c70a4b14946934aa18aa215920d6c151035a0532517c3970dfd269e076830e934307a40f080a8923b14245ae8d110da5034e06988b291ef082456d48f5894213dc266461f8732187c290852d1abd23ce33685e70d29187e34b869b0cde187a42bc52909e22bf242ac0f501d21baa31dc2dd0c3f17a448e44b78a4214b43a5415f844e088c4ad4145847e04fa08cc1b90269034e25b88fd0b86034c037815f11e2187c0a28137023223fc27a863b094213dc33086e112022574335842d150a1fee3e087b90f0a1fe64b686cb861e35a434b463b91f6034c27a806f0c3e12dc47e814511ba))))) (q (q (q (ReplayFast.packedGroup 6 0x13d435d46bd8dca278a35dc1d90ca218b431986bd04122cbc35d82d9172e29c41f285e10f46253418780e717d62e4a5cbc6bb165e19446028b971725301635d8b2f0d7a194c10882090d6a170c2bc8beb0b2a11e460285fb0be623546858bbf175210a4340899d00ba32fa602c931172f039c5cb4b9391ea24da35dc2d901f21aec5c7c7a50e7a363235dc1d907c61aec5dc4b2f85b2076428e8abd957a0f92590c8ed11d2150444c46bd8d7a33d257dc633141f283c1f246bd83b20b643b287610fd61e941f186bd0ad92a9631983110f062a3c6c64a6797762352031c63300c603d453349b78d061ac24adc939115614fc29c8c48926b150429b853d114924c647a8938925b0e541f0459d95320c4420c859c92532e4c1f149138dc60de4356490983b60b741f248f981d203d437b48e78b7614a46ba48d385a617ac65648bd8a4218ea445cafb107d029605288bc90c713ec27447c383e6256a2a6c08d032512462f485350d35123e2f58694890b0cf40f383fa88af389418a41c39be6211c077830e814b029422b88e7038624c437186dd121224d46b78b2e83872cbc22b88e7014a121448486e1126a19ac0e1832799f62d020e1c327100e121448481c3014a115c47386e1126a321c06983770c1219ac11486550b7a0bb44898863091e0c94686878b0ae620e460a89cf0c5217a470d448f871a029448486e1126a115c24784910236153444588f909d115360e1834303ce0fec15f8cee864f029424289090dc224d422b88e704521954176848f0922258c1938325023613a427d88f911151216348845711ce02941ec86e51c92391222bc0a5090a2424371893108ae222c247849119a2215c494448588ae222c247849119a224a40528485126a124e07c8b96890b1b7442b893088b3076416c8d3888af123c248844f89f62d620e1c1c31262029424289090dc224d4227845708b222942978b4510621e1441289670cd6123c248854d125a16f4304865119a224a407e8b1512b225d431e88e701a6169c1108e40890b113c22b8459114a070c498891310c6121416c84930a5e074c1f28cb90f46178c2f4896d1c52149407685039be61f1a249c2d9089e115c22c88a509261e945514493889e115c22c88a5038624c416c8e3311161534496849109261d8437e8d1f14a62b6c186822101a6239c17586330f860d0449a83330c120e344db41c3965e113c22b8459114a0294371890903a60b641f287a70e4a1b746028934814f08244b040a5814e24240528ab11115029628181c3014a234c47cc8e7075601bc473865305da13b44898863091e12142488cd1125203e44fb8215041a153449686090452347456c82db03ae2ee2469c0a509da140c1c681c3014e2424247845708b21244227833f19a224a460980f90b722b8c03788a50a9a24b447c83350666046c1108e43057e0b3c1fe838111a523e607c848f0922191c32682fd09d623e408d8e13027e24c439d83850d5a1c942f089ce814b0294247849109c5029609b80a71212332c0524a6b840208da052c48f014a12447304503814e242424780a509222ac428184e309d2332c72f4503891e12446688929014e2424558888b01f2070c276806f0a9a24b4281813f0286046c0de84eb092e29ac41f88370f22254c5a08c89096a239c498851d067e3742535c6090b82244c43186c700f2157c33984b516721f5420d87251c3633ba281c6090b82244c43187350e7626cc39087250d8e01e42208cef0ce6106c70d43d5848203a46f941c3814e242449a8a6b11f2364433e89311c9a239c17686690922124c36c838d1226218c242854d16421e244a6875112da2564186834f0d2a1a5c6ae802f019608340e140a79226218c242849109260f5447380a7126a1b643e18d91071a23e4334867d05de24c45e687a10f461e4c4a6896d069e0d34529830f0d2a1a5c6ae81f5042a032c0e1c5e90a062542053cb2f014e0b6430480af11a619444db8931089e2e3c0698d27038502be4f28b7707bd029e59786090b7a166c1ea88e705b2115c0538459089e0e341ca80d305fa02bc4988d271c9e37a4199834111162a9431185e10d5a0df41bf88d3114a39961088e32954b0f54473838d072a034c17e80a7165e166c05789311c9e37a41998341111609442278d27073e0e742de82d910c6121440987790ece2a9403680630386234c10882791cc638cc3fa4e638bda2d3a552c2d9049e084446981c386fa27c2057c3d511ce0e5406982fd071a2cbc32886090b7a0b644898863090a32b42f485e3015e18a44098e630f561d9c0e1824d1116088455240af8c1232b42f185e9073e0e74328891310c6121405789d30c52398e3358807101226cc4b686c10a021a5a057c0af17260f92597c92d0a9b170c2a643d587b20c5c1ea8d6f125a170c59743d587aa24d2730c4e91cbf12a409a43d5814e029424884930db2364434483d49c93124422784931c91397610883149cb70e3c61a4e5985962fda72bc1db0df13956114831e9c570bd47154e539be60902728c96d0d29393624884931c99393e17e868308ae029c052836b06e60dfc0b580e1002e08e419d4b2f891e029c24985af165e160411b4e4d87821b62725c0c90649153624784930a992856176839b142939261c6838f05c61b6a168c74b05820b4437d4b4f8596) (ReplayFast.packedGroup 6 0x18cc0ec898910ae0b644938869122e29c45fb8afb0bc61e8c4a6896d07aa0c3a4c4c93905b226fa3a0c65b0cba018c37086dd0c661d0445a890f13120c3c1868dfd01ce0824415879500de13d42e08441083232f24c4c0630dc21b74487862d0cb619743c186fd0e9e20ac34a86970bc2147403784f50b8211044c9841913d91d060318c1d03b21b744618849116e22ec3708137068a0c5c32d865d0d7218b43198e59061e0c344c48dfd01ea03c407482dd05922094418882f0f261eac3f583e109ea15b42b781a90a0227ec37d8a6903ea1d045b44e5983b2212445b88bb0c5a1e0c37e87eb0f4a20ac1f283e10d2a1a5c2f4852118b606a427a856c9bfb18cc18682090c5a1b2c34a864919b717842c94c1d80c61b8409b8345062e018c32d865d0dba18cc6fe830f061a03d4074820d10460b644c4c633061a08243168a7117ee17843d1859312da1924365482383b221c448f86f105b201bc27a872f15e211640d3812480c71ae446286b900c6398441188db0c6625fc66d86fd11de1e9419f8e591221018e73086b905ca208c46d8933124618c431988c5042225fc3c18781151e1f5c3bb8e67127603e42788aff183a2e645f682130a3a22b435786ab070a0dfc2f0891101a60b2c0ec80631311399e35c882311b6398435c8e6912220cfc47786551cce24fa734c6b9118a08447344e618d72208c46d88c51cc208444888e698596076457d48238d72208c19f88ef1cc2336c1c182e513e1336e35c89410caa24fc3188cdb1cd1398635c833f11de195449f88c5026e18c432d86e31282336c49d857912ba10b403784f50b822a145b9c9930f7217844b68db090471ae446289111046398435c82e51282215c49d81d90c8a1e1c32f85c308620b6403784f516e62bc2730c8230d721c5437248238d7223147308941104639aa57bc62d15ed39ae35c89110d72215c49d8e6b09ee10c427a89970a9e1162735c6b910ae39a649d8e6789ee278a411ce610dc90296052882287af02941eb428d814a0a3271bc0a51c6d081e05282068fef02943fb4c79814a31e20ddc0a50375268605289a0846b029411a4c67814a319a008c0a50021006605280189173029445c48cf814a233a511c0a5144520a605288288037029400d4905814a2412591c0a516450f4e05283d2946b029451a4a1f814a287a582c0a5160906be05281ae93ff02944ff40a9814a02a2730c6b91222231472fc2730d7218cc0ec82d9165e0f9445687a3070e2f8c4a68541178a24ea727c8df0caa2432726c8990caa22a2724c18b032a143c0b64e4381220a3c23f8045032938d627b8e349c3f17f470f4e25821e10942694e1f843a109c2cc4b3f814a2cfc00c801108c230a26f2c0a516aa233c0088c289b5b38c42a188ac9a9f03e429484f1148134c609e8b130ad932de265804709991ae635c8d4e972f18c43168d308d73194435c8dac959b1474459c68306fa2eea35cc8b3159a13b435c86310c5a230c27b88bf01f234c2459c6b9159a13dc45f88b3116a0cfc2e189d691671ae431981d9196e1ff46e9851d0a5622cc45788950d060dfc5dd4acd8ca62b345cb4dd385a626fe4df8bc4959b19445668dad8d7223026c8c63301f2285c6c0c63109e6387a65bc4f10c62387c3e987e703b215ba566c5c30d722b3445f84f101f21ad43308667067e22d437281d916d622cc17e86830af2193c25388bf0c6218cc68d83490bf232dc6af4acd959a353e3298b978d7222c2566cacd09421ad45cb843119a214245f84b978d6a2b3425085c303aa198419f86e50a6e1a7c352857917e22fac508864f00ba2e5a566c6530d722b344584cfb81ba0c0c3ef4acd8ca21ae446085c30d7223d425084cb008e039c35a81d50cc20cfc37288b50af2076469c8b6b00ba22cc65f89ae8eff18cc1fcc77f06190fce1fc83f30669264e31985910b2610641048441159a0c3235dc70104951ae635d899300de1ae4328890d0ca6237c2bc85c309ee075469c842d13c6128435a86e509ea2e7c3e087950f0a1c1c3f38d4f09ca153c2b2851d19f5353e08d832b027e193c073869f124134e64de832f0b65264e35c84ad0ca6194435a862d132634e419f8ad5094213dc0ea843109ea26f46688bf100b2153c28985091b022e4c26588a9021e161c6e94d398ca2194c35c89930d6a04dc3168633094213dc4ae87fb885a13d43fd8b9e9327264c19f88eb11da170c574c4f715d1264e4c98ad58b8607524c9c93d0dc6276235cc6530ca236444c988eb126e0cfc07c84f100de170457186b91a7222a428e893d070a1b8c35786b30c8e17ec56a821111ad264e4c986b50ca623a46c8833f09ea1aec31985c3198636b42168b9f0f821ee43c2896d061a353c52749938af2170c278859d0d6a2e84661459d81f218c4319859c8d7301bc27880f90ca218c470f89930fb21f543e987070e421c943f38213150a159463e871d0d720b1c3144d918d76194435a890d0b8615e448580f90c6218cc2788cc300de10b4542859d8f821ee43c289530b3932de20c8cb69aeb08245f54d398a52384c037899301a6046c50d4ad58c660c443c18781151e1c0456a813e8f93072c3e44cfb8c66338e70a830e996f32dc54c4cad8b86330a602c6331bca093a5cbc049197d2cbe31980f119c626a24c9c63101f213cc4c98e1e8d77)) (q (ReplayFast.packedGroup 6 0x50435c82e51046018c33284ed0b4624641c28a3b1b02393407c852b162d28ee1e086d709b60cd419c82ff147608e256fc1410d720b9434883d500c6199427681370c6622d44ec890b01f22c5c037851d0a562bd4357889d037a0dfc01a49d182821ae441183d500c619942768911127e195447789d90d7224ec07c81370c6623140378b1715ea14740de8dd09233050435c82e50d5e147471786ad13e217cc4e8891d101e0d2448c8bbe93a31ae4462893b11b624661088d908e830b944e8459d8a76203a1eac063028216744ec83d50d222cbc3a0459d80c6050435c8875126627642ce893a90ab14ec2fb83489047018c0a089cc8e8322ec424859d117d168e031814113b116760ec84f101f21ae4318863319ae0c3c57f806b0f061bf428f8a8f0fd61e9454b856d17ee069c2aa82c9123105063a085a30dc2050442b859c8f93082466d459d8d2216720a0c5a30dc21d040a080630f9222c432a8ad511811f263e488df0caa07542e1890c8f930b64316863317ee1e8c4a6896d061e26fc34b45a38e82050403186b90c6223144778655127e13d42d1893b01f22b7c3ea85c319861c845d045a38d7223bc32a8ad5127d05063a088570f921b843a08063104619645cf890b120e240c45a885900de13d46a48431121a26f42d184a1023608343fc87371012050466081c510a92e7e34881d907aa13d42e1843119a212842a787f90fca15b2411c7c90dc2018c41181d51215208e03188230e81289e2148cbe90471a440ea83d48f931d0435c88c50f92215c49d47c989ea01bc03187c90b72196456a8431094233445f887f90a121ee46a6841908811f2603181d48e831d0436e86e1121e230c0ec82d900de13d422c854f07aa13dc25084e502362bc23a0c6b9118a250413b806f0b821c545fc8e5f1b4516761ea890a810324ec36e893880c7208c3a08063026e18c43198c1d09da1f241a2859d117e03e457f851d0a52230c0408a268b3b04dc3e48345183a13b4411874100c618c4319859d1b0203e457f851d16e614a473c4b738cfa2e7c2ab8e728b3b15e460e865f16e613b42ce87c91046018c5d08c9a973f19f435783e70dad2dce2bc81370f920d1460e865f09da208c3a08063193610b426c8bed127201bc5cf85c116e52fb627686330cfa1b5c1f38b9f13e21f0446a878512fd1f2619f8c1d09da208c3a086310c661f2445a88bf01f22f1457f87830dfa14743eb87a510ae2fb4461889518ae0e1c73b45a38b7e18cc18687830f021d3c380843f0b46092a5fcc211059630123e4c7c9067e307427688230c6218cc5fc8db119b2242a6d8cc1d067e1f245fc869110460f525fcc4ed10461d0403186310c662fe4485890f121a03e45e28aff0b7a1e0c3c0851d0e9e1c045038b9b00de17ec2d18c4304992fe6411874100c62cbe59782d90c662fe45e247c9983a197c27688230c6218cc2bc87c9117e2f143c186fd0fae1e944158a99083216442f08e7b1b62230a73dc33f116a17ec73bc8af154b0b4c5fb47c98af2307432f84ed0c6218cc3e48bc50f061f5c54c84190b222a943198bc50dfa20ac2f08db0954b15e432f863109da18cc5e287830fae2a6420c85910b2a08243c08701067e2a9448785fb1913310c0b94aa58af2197c31884ed0c662f143c187d7153210642ca820901f22a923e4c823183a0cfc4858e7709da208c3a0806300de1f247368211059617046024b2f83b20b645978afb042239b260ec7410cc2307464488b10caa170c4604c89983a04dc1a288230e82018c318863313c610c40378d8101f22f14279878315fe2a3c3eb851d027e046c2738645094e39cc6448e79927a19544764e73940e1abc2f985f906f231e26c0c8e90caa24da60ec33f183a22d43198823067e242c5e287830fae2a3c07c874100c604dc5538d81037a073428e8529006a22744878689145930763a0882300c639cc45f8633178a1bf43d287830fd613cc0ec885707c20e3460e4e73904639cc73bc69107a939d6037824c9ce71d0433085b905b201bc602821109ea01bc411874100c61f245ce8e6d92722354453867d1ac30e1c4f847c98c661f22411c4f7104639b46b088b511820cfc738c65511613586736882309421d043308063026e10c44de84e300de046c2a78d61094213d43fc87370fca04fc4df85649ac312842718557137a06e46b08d59026a133c07185870846341c32786851891358602c833f0656243c683857b0afa3584737c53d027539b63a089e29cd71c745cf49bf81ce26fa411c4f70e82208c4f184310942138c2a787f90fca13d40ec856c8ff318b4319894d0ff139a63c086fd0e4a1e94314871707bd399e08d89bc9cc301bc5764e5983b230ae61583e090470f6409b8823062e0d1265ec67d070e274260ec8c30cfa2e565ca856c90471d040318633183a0c3c18680e701ea03c4074820907b21d040318137068a32f432f88230cfa353c2a089350be637f42bd88670b2e0bfc18084290f9537f632484bf0b2d353e269858b0d5532f63a087869047230c1068822983b07643c186fd0fd61e941f283e105b20b4c1c681d9118622bc33e85fb0dae2da6355854f0a3a15aa4f6cd5911e9046608c84e2937f147447a49938fc215523a0c0630dc21b743a083d50c6218b44878d4f12150f561ea88c31313215c45f43d58c5a) (ReplayFast.packedGroup 6 0x18cc734830f12fe039c3078d8119d239346b088d70caa231a307c4fb1462353c6688e4d0a3a153c0e983e5139215aa038c31d065601c445a85c1046e3a34487862d0c66170c3078c9b121610b429484ef0d2e0b8c05a88310e421e1454282450619183e2bc85c30b8213ec316863309421fe43dc880908721a5c4188785061e0c340738209099e164c20c85e10c5618841228603157210ea21cc51d0a5e23d4085889c85c718c4316882d0faa2b543494071863a0cac747823709f624c445888c3109222dc45d859b00c618b431985c30af222f410485930b2a178420c84790d2a20c441587ab0f0a1e544848ce1061e00bc17182c905a61c7437f88af0e161d642fa807104320d2421c81f10aae129c62a84ef028213940718ce7117d0b8e3168695105a1c9441887ab109222ec35a8a7d07be189c171838d072e180c04b86db100a155c30785c5069122f63168633061a2bec37e87a51056338434a88bd0d2d24c618e832b1d1e24c24adc1d313962bda498c5790b860b6431686330b823a4410482110b261784556862b123e21c449788ed11b2204c2fa87ab0f0a0f7c4848ce107ca0c3c1cb81d301ce1bec639895b126121ae401886a9d2318cc1868e870f0137de29c8ba095f718b4319830d15f61bf40e381db0f4a20ac1ef86950d2e35741cb85e91bed3a3e11b8e8d8dba2a2a744c37d0d593a1e16c85c10e021c941248dc90f91215644a8855115d35ee3168d7a9cff19541cb886d123624ac63a4a2f8b8633b215ccdf3145d08de031862d10f6220c43f83450caa223c6a484f7111a08dc15c88910a521a5c41685c30af21c9467ec5b10c061f2215cc6dd139908de031887f068a19544478d4909ee2234276888310822214444887b0c5a003c11b82990c2e0ae452f88910a521a5c418882f0f561e143f58ce118e636fc37d4a5f8cfa33f2007c00f03f62c6a32bc68517410cae18e80630cae0cac52f88828b5b13ec1a085ad0cc90cae1958a5f868213ec33284310b590cae195806310f62244031888f10822214444862d14be13b427b888d0a52209c34b81c703b620c441687850e4a31cc7434a5f80c6223c2de82d910822214444862d0c6610c455685e90bc639fc18780e714be223429484ef18e61a5c413882d038e076c3928e8799821bea52fc4a119a205042678557085232fc729432b94be10c41954a5f868213ec67c432b8dba018c43d832b09ee223433e80630c660b647348ce912fe21e46b0887c8657018c36e867d0d6a18cc67c8e69061e25fc073887d0bf627c41c388791b0612844de8d0f099e0cac3bec86717411b662b2838d0c06153c36c465780c6195c441834109f6352232bc5c3063a1ad42cd83170cae3a1c52f83410ef9297e031887b1122018c4208885111218b431982d90b822ab42f085e30bd22fac73f8a5e9d0f018c36e867d1516198443d8885108213dc4468c731cd30b642e08e6898e718cc187830d005e03bc6394e7f85b218b43c086fd0e4a1e9441587c9179a24241f28697055a066c6fb4e7d821201cc0a8429b838e0a6a56ac4b30bc230123e4c2d919dd0c7656a8b03063a1f22581cb030ca2194c47547c99222194c46f431d8b861f240318e8509f6198437288c505b223bc2bc85c11cfe39f4110831d0b62180c6778b25102539fe104821117d617ec46d4e7d84921d7c4a68ada8f93170c74486531162194c16c80631d0a13ec33086e511ca238442886330af216c430185c10c521f2439280d30d063a1c327830506061f7c73e8e7f11d13a262e18e889d171474294852f11d2362c44c4e898ca622c42e082d900c63a1427d86610dca18cc2bc87c901a61a0c743864f060a0c0c11b87df05660ae473e88e91a3633a444c837f1ce60da40b38e169d0f128425388e91a362fcc67485f911320dfc73989b69d0b224c329887e9a73074c5b547c985b2311c3d187a7129a1c9452987c90c552c963d58bcc95ab2b5469c866509f62c9269cc341164b018c7408ad513c613dc5924c8399062d1256acd3900c63a146a48ad509f62c962e1806310f62224442884111262c944414e859d023a0e27d812f086206ea740c8930ca2223a69cc6e500c60d044498651111e220c4208885111221ec32d8d39164b223473f888305b217045924e7f8c661e9c3c08bcd12120c3c1868bfd01de37ca69cc0630682224c328888f0cb6197425085791a7239f460e864f0cfe1a0434e8ba1142139f665b84290d4a284273dc5570dad39de308857f0b6d39ce29d854317e52f1e08d8bc69ce317cc2cb4e5f9ab2133a729cba11c4b1a144334dd187960bf419d4db1895a24d44ad48278c5a209c2b74d918d0e2e842ca4d858412294a66dc37f06d9336629e85370511315e254864e983b0c046c24c05883228423e2c6df070a27c43e286af1c5e17cc29d84610032004400d821f082216525fcc011043d2fb66ae8e52974310a421184610032006c2084b9f8032006c5cbc0110f992cbe29e85f9140d28ae2be864e93a314fc712491985fa28aa411c0d902211ae634482fd0c9d168e2f082090b2d0f5673888c08283016402e84e680c7168c41183d500c6050433284ed13b21ae44e8891915bf0f0451d86470d0a0cd419984db0db20aec30c49199cf224646c049d1921e246448546b98d72250449d891981f22e5a2d1cadf13a2))) (q (q (ReplayFast.packedGroup 6 0x170466685651a96071c0ed8c230fc61f94303836f12c6254c3978cc9194603bc09149c38c121e2c41c86c683870b641cd8b4b11a221344668d6f0b8233346a588d7038e076c30686070b861be405a8bc10fd21592057c1bb11d2226427d89c30a9e06ec5998553015e23b4294866b11ca2384428869710621eac55c8c7701a63a3446382070fbe007c6b880cd8cd614a434b88310f5631dc3c286ff03862b52057c551015e1afc75588e511c2214476088c71a16033440987c8815f23944708851015e034c33b8a551572231c41f85fb0f6a30c46ba88ea815f23944708851068e02bc76088c6815f0b645d78e9b17b602bc3d180ff05e2211c30686070ee61dac3e3825b1cc5270e27781bb1aa6385c47685290cd60e741cf88e511c2214434b89c31056076c3e98bfd0df62b5410682151be6211c71c849b89362bfa70bceab06fe1a0c1c688e511c2214476088c71a160b2c06687ef1026159428e8e17023a1ac40b385e119b60da4315864b060609bc2dc85bd162216c44754d539aa623b42948b0d106e25b45a24d5391ca23844288b4b118e0e1c2fd8ec301a61a0c3588e730af6099416c8d530bbd3b0e33b86c5157220fa760c5fb070e1a0c10389310d621f7c739821d011a2a2275fc52b15a230e437f4ebd845238aa530ca6106412936175864d149a0c8a2a6c1090a9924c60818930999b0b646664ad181fa2b4425a849b1be52ec60e98bb09d7730d43d1894d1d7303f44ac4e57838e395a4b8c97116890c7e0288053063d3ade2e1800e9d6b331441f4eb389160b646a540cd8f561e146a7830d062a076c0664931860a04a44984eb1885a38b43a94d7f8cd614a46bf4eaf843a10aa6c0c1671b01003e2bc8c9d001e16ca756c5fb1d0137c64b189b31be13aae1cd839511b924c62548930896f12dc37d4ea985e20bcc3934c7597d231d2753c8db0a3a14a44a081b3070e2f8a752c9671366169c31a8c149d4704343ed4ea1802210aa580cb010b5506ee27d83411a9206ea74fc3e10f421e8c4d9894d14860c320ddc431068204bc0dd49cb93961334737c5371cdd3a766b48831134f1eac3c289a69d2b08441658d4f03b61bec3b48e95106236a274ac0010f0a1de474a83149d3708445058bae9d2324f47488e9a95730e5455c4e9b906235a2748c7850f5621b448d892b134d39a625689cb1d22133264dc1631cd1269e64d845788ae0bcc4d34c9b98ee31cc1f08c9b07c93a662978e289d2f25d44784e95805228a2749c43113793a4649a88a69d1f0b5c37f4d7b85fa35ea746c66b0a521a5c41887ab0422353c0ed8ad495730bbc3d587850f2e2ae41f04c2f8aa230ba744c52b1159377620c8ddc9d0b14ac741c56f159e1f92406c7b9088108de20a880c83bf077c11b46b78c6a1adc2d34af78a662bda740c6831d1139fe27e88a6959f25344a98ace96970b2c5a54e7b96e61ed273cc2fd06d60ccc6f4c2b31bd139a60ef818a9bcb150c1444d7b9bca35ea726c1d31a9d2cf60098165167a02a2594c6771651379619d820106d5360629d818e9af70cec1b582b30471353e16583e499cf0e1c3a04cc381921c9a657c0c91be5326e16b8bfc98e706fc0e786fe88af37cc22b4c65873e337a22bc45706192c5e0858b169573294c4ba83df042a2ae261ec543011e0652618cc4713de294a600c60717812dce41f87ab188d2d2e1ef87a10f4626cc4a68a4312fd2c5e08181090fe12c0e18686fd105636a2066c0cd05e203fc61e4afb8596300257bc0fd0cd62c5431f8a4094ab084452a4adf884e012a56ac66b0a521a5c4188785104a26cc1868315019a0bc407f86eb0dde1bec5fe855316192ae6077829a94ab294c4f78c308e8f31943a349cb8cfe35124adc43115f924c60b280e4917b03f465748278a7a0f52402c8d9070222aa3fcc38313e1022e045819487ab004400d83d48f8b17842fd8c430c551dfe2308de48e1710a452a46338d0e39ea318c6851695183e3448cce85c710a4038c21d0b2d018e038863300c613ec36c806380c60b8c307833f0c622b7c03182e31996183a318c631155e3a0236cc3430cc90b8e36c80630b8615e44e689e318260d0c276887b09ee326c446870b112214a421685790b820b8c3908725016a10dc167841910fa16542c8821d043617842fa85fd0826188400c86030c591c2e1a18063111a304c33e8b730f8a147443c8d83162d1b660318631139918ce03880630dc218c43198e811d062c0a319c63300e1195e0978a1a8c67018c37086310dc6170c6a484ed09f60754449889119862234216887b0b8214a41718721150a02d4122877e8c630d0c19f8e848c5b1a1c2ab86d289f313e4518460f90fe195444743d580321fb2195c39705920f7a18ecc550cae193a11bc1e5015101c6195831d046e01c472783d50862183c73c862d0b820b644ad8e4d0c6236046bd852909de20c4416882f0f561c943f58bcd0db218a2318c2d909f61284668810b0ff2155c26787a310122e845e686290d0a1c5a316c5c105b218c4316863312b6393455685e10e1636046bd852909de20c4415882d104e29043d587850fa61c940e381db01de2f341868c5d0c5230b473f82ad10a231d2385c4fb094233444de810b0282155c36686cf0252133c2148ba108ba15ec43382050bbd183e21883d505b213ec50c867d0dba) (ReplayFast.packedGroup 6 0x41467d8a2b0fbd106e341857b10ce0aac70243e390a22394518889911c2269c40981d307c21e8c3d4894d08ae0f8c47582d9083615442a98cef0b82181c306862b0f8e1bfc237806d0e25106e5a58e9f0eda231a1f1c59b0956153c2188cd085570c0c4d741d191721332057c1d30a5e25c2007c00f015e243c0dd890b09f61b9446f88b503a2153c2a882ed0a5219ac42c890713c62434218822909d2138c277811b092e0c94686878912a625b425a855d18c603fc57041d18a52278c330890d0b7208a420d40af801e02bc0dd88df074a0eac1d684fb03a2153c35f8b330a9e242c47888b511be2164481890709de17041f1890d0b863adc21682ab0fd21e043ea8ebf113a292c4658c43042233bc56b8813101603fc07787670f2a0924716815e87c713bc17688f110b2240c483859b045210c4274811b064a1e243c6878f129a254c39287eb19de3afc621889d040e2ae43ed41d1801e242c05781bb11be0e9447888b507560eb442c8903120e04dc23d890d09de17040e8851d0a56149c28f889d06fe26dc2f08b71101620443ca87eb0ada3ac475b41d1921622d427783e303a111ee114847a8abf1824752447b8b7a1a0c20d851d0a5622741bf89b717761f144658c43102608446f1441b89de18244f081d10c6a26b2057c00f015e13ec0dd86e5116a237c1eb89e312190f5e0e189c283a313bc2b240af801e242c057852b116a06ec46f8903120e03f41eb855303862434277841b03a2170c75b842d05561e343c087d510362b5c2ae821502bd106e486890b116a13bc2b783e38fd2170c75b842d05550f5e00781bb07ad02be007889d001e06ec27d80af07af242c27788b511be270c48685c30af23adc21682ab0f1a20ec40d8dc90d8d02be2a78b33121613bc2a788b511be070c48685c31d6e10b4155878d107602ba155c5c10e421c9421b87c5180902be2bc85c311be206c1eb822111e22ca42d8400f8376003c45888bf07363aec0dd800f117e04dc05788c30a5219ac458839b0d2e2094418882b12c626cc3d587d31992285458686c307c2319415581db0ac21872057c00f112a06ec27d80af0a9e2ccc2a983e30ac2157c0ed88b1117e0e6c20d847b0f12258c4a687a1128622bc65685c30af2292c2fd80d31b0a164a23dc8b107360bb442488b71176332450a811b044213a42728649092e1adc1eb883f106e034c3d587850f2e254c33b8a5314ba157425980330535106e1cd8849116e22ec46084310c1216ec27484e30236125c40e87890f16254c41c88e3096601e4164841a87c7153c59988b1117e0e6c2a785530aa2212445b88bb08f61c243c789630f161fac3d088391a660f8c6a8852705ba1eb66a08cff0d851c26458839b111622c4664811b09ca19242748a1504420e6c35bc8b10b860f5c2d88b2901a511ee2a7839b109222dc45d88c1086218242dd84e91252046c16e82c9103a1e3c3c587eb107234fc69940af801e22540dd88b1117e02bc38481c703b613bc460839b109222dc45d87ad107e20f43d587eb12861594457851d0f2211ec1108a1488f70e1c2e185790bf6047471085b10b220d2471d861b08f61ada3d6c6c70d8a183431b89c119fd1c2600788bf037613bc458839b185502be00788bf037622c41cd84fb0c121b1c41f87ab0f22250c66488af02360e1c057461d909222ec37f872d024615760778b8a815f1824363883d0fd6166c27785bb0862159465984e70a3a2baa007c00f015e15741cd8bb10f4e1c943d089631682285449b82210b8615e467e455d87363aea057c00f037623a405785510aa615720dac1b502d5171e30482d91251157629588e110a2074c07e8b6b05b233a450683e505e20bcc10a87a30de21d243a2816102ed02be0dd80ae89570b643048aa907c502be29588e511c221440e989a70fde15aa007c4fb015e003c45384ab0aba293445541c38386252431c8a808abb153c599839b05da2f6c44b8d6f115217ec5f5821d04361f2a255c00f015e0e6c17688a717b6225c451889f108a3b0c0698a4d11560df43418a49115210be2e185790bf62eec2c9859108ee3aba007c0af0736003c25589390cd626c458686c3127219ac493891710d20e6c6b78cc50f8220c45278b450b8e1574296855f04821c243d68227085e0c2c30e8e2c93630e6c75a44ab801e12ac05749498c1216f403c81c313622522255ca4d09f635bc37284aa949b0e6c6bf44ab93c624f2068c3050955003e057839b0012034405781bb12620e6c6b789370af2170c0078a4b11aa08445d78e870f4d1ade15b829283871e2c41c878d0e4608a42de86b700f103460e180af07362934004c0d30cee331441f86c30cee0e6c1768bdb188e30c45d986070f42083410a89630f261c1418f8a3f069e0d340688008949b35bc1cd82ed17b613ec0dd893105b2153c5b985c31d6e0f5c3c689630f420f8c2b08c089497081c55c841287af170c2bc868306fe206c52682210b620f5c52584130b2201245f54b7391ae081c55c87cc838702bc0e180d3073619dc5b986c48387070c0574a4987361824363883f10761e443918a488837106c67f472f860a05946f08018838704dc49884ef06fe1a0c0e182071776147455c879f0e5d270e4e18b408e5f0e6c759872e95731a0c1bf8bbb0a76150c046821d15120042397c39b05b2)) (q (ReplayFast.packedGroup 6 0x1c0e38188808e1b395c5e0470394aa21ea16fc04305bd1afe6c1852b186a1ade3d184ef159d0b7e277887d12861e8c4a682d31082221444482df159e0c3c18a82f105e6279410b86f718010b7e43e82df042221ea336c57b0b250b7e07f8841110a222433681c703b60b4c4a187a3129a0c3442382df13c919b63418347108222141f087a10f461ea44d98773129a1fac186863905e2211c361876b177a1ac42f082d30c0e183412d827a8c77150c30ec5ff0d6112ce341820717762ae42a1853b0e5e1fb223dc94d1c0d10e6092840d85e610e2105c8470619009e31f82f105e62a6401386eb0e562ffc2b641bb881a102448b8a99110906b60288869152e2102021c1bb001223bc488820b118a24cc491887505da010c41887ab0f0a3314670895909660e341cb838f01ce236c48081ad115a0ae60e9847a835b13f443b87090fee0dec26784cd117210a43df4043808600241058941037606b428e852f1b1622b20d6c91111de1a5c34d866d0cde178446285e9035905863a18160835b24cc49188750f8e06b43d087a312c625347148adb04120ae45f5893e835b3384499892310ea06b2259c97f1189097e670825e835b06b461942b985da37cc0648b808417002449d84ef041506b616b81ac841706ec00488ef0086250449d852905721e8c10542b985da10e4499892310ea25344b68b1915b61a5c34d84670cda19bc3e38df31189082e0048911037623bc02189411276082c1768529087224cc4918875096620c43c28adb118a33846b882b88967250467088db05da24ec29488771266248c43a8a050d2e1a6c48086370cda19bc57f80e701fa22b4103861d08c6119c58c84b30f121f943ec856f0f0a06f456d8ded016615141c6880285730ae4662461d99c218ec619420b9266248c43a820b11890b4620c82091661097e1688c3284170bb4294897f05961bf43d2882b0d2e1a6c479866f041502ce017881d019202ca105c5ef186506b61628c6c808706ec0048043118a13f4477891105da082c46d825f115a17ec16c81d307ca1e943b087a112c61e9c0d6820917d624fc21882291cce0c9212fc8db021615041c3892117c5082e46282d911de084427c88ad03a60f943d287a70ec206b6255893f0b8615e47434043801206ec27d893b11de244417688c50416010c45682d919d1010e4778911127606cc1c3816f177635842fd8dad0a760a242bd827312763a9c17688771266248c27784390c3a08242c985970cb610ac0218109007a0a5c14a8151035a030c12f80a88c3b170416c8adb0f061e0437e87eb0e021e946df8249049e3384033815e84172314477891105da236c165897f0f021bf438087770e4a1e941058ce91159082e0b788c511b6084448882cb11de24cc43a8909128633841958703012e0e3c386876f0b82082c127862b1452019c2f68082895708a468f449b80da057a059c3df07c2206c059829d0f8511ee3d5878507ca115c747446f8af639c221cc0ef09350f5e0778c808387122c24486c6815f0dfc6c0400f8736070c524400989f602bc35e8009015e003c27d84a1121e06ec46f84390636039c59d431f92ee256218dc8f50862334427381b906350aae0828ea2815f003c00481bb11be13ec25080af074a23c418f8105021a0aac3ed431f894223d429b853d02760f8c250870b08de1f6a057c009116a06ec27d800f0942237c05780e7020a04343ed847b11e219dc18f877b062a082410888cb0bf60f5a23dc4a1055715f415540af801222d40dd84fb001e128446f88f50a6e14f409d867f015e1c2c43385f308de0c1c0ff83d797d60f5c486446f8252388c599431f92c626cc71e881c815f23d429b853d027606ec25088df015e1dec1f182ed12fe0c7c46543e38b060aaa18fc4cf07ae24344e5830508de1f6a057c4a1099e06ec46f896308f62074486811b1396106c27283050ab61f6c0d8803d029100260dd831f11620e6c00488c307c602bc44a43e3863e0024007810b118619ac0dd88b109f6128447a851d07c6209434b431f801206ec2558713073606ec00484ab0e260bb400784ad09f604dc30e87a10f46258c4a6831f199228541118b410d6e1afc35e8e908c3b30d430e88aa8e27214447088e511da3a7444c47098fee0dec32686450946129420a836b13a2099400846bf85da0c344ac821519851ade48f866b0e0918761ef879b07c112ae007810b02de002425684fb037604dc25088f50282133c28e84ab07360e541cf839d1d5623b4498866b0d2e20c43d587850d6e23944708851118e342c4bf8e951d520c52255c00f021623d427d84a1001206ec255861d0d7e034c33b83e30f42311a35fc10b0942133c0a089310d6f1fdc38584108c3b0bb430e87a10f460f8c4a6866b12fe236230ecbaf07be0f843cd88d8895714744768b45164a20c2004c1bb001222c400784fb146212ac44a41b586d606d41b845618cee38f451f447b92c637c45898e5487c70e6c71f4009837613ec00783e305da0e6c5ed8d6f095611ec00444ab873612840e983e10f421e8c4b1894d1992256408d80e709ca23d426785090ab6026c0d88149007a01d223dca310942225c454841b08f6041408687ca88f7128420d88f5099e39a449a83050f9611be02180491511106e2c082aa87c70f8c755868309421c2c20d8e2711ea) (q (ReplayFast.packedGroup 6 0x1446ff43c78d5e1a0c5d242af860a315a045c68d02ce21841b64027804e242c04582ae873713c407c8b991c3a140a157c043110609462788d65121d029615485a6811709440528043004e022c45a88f105de242c44184f101f20abc44e81cd1cc10abe1048211119617ec5f5890d0b7a220c48584f101f20abc28e839f08de106425d87d50e422b4a045c883121613c407c808b113a073474242df8a56073427880f91d05022e341838d06fe333c45a885b04220abc465839f040e022a128c027116a010c013888312160944295889d0a3a029434882df006a06f460742df86fe04741c680431106216434189b70bf204ec0b3836d05fa27dc46f4251804e029448588b50086220c07c8a6f0f061f5c2788e1d08f620dc3af8737071a216448382130736227412888f1074a09d41d486ff0e5a0b7a128c37f04a10b7e0928b8684a31a0c667888309761064128839f17763222128c85b08de33c464440a58086009c05288831216094428e852b113a22d4157c2111b720aba128c4f101f221644818907159e1cdc3f2883705be1f643c28bc50c720bc452186c30aa6183445a821504a10abe10486910422232c5dd85fb023a3884341813b006a2b1454982af01860b9a1cfc5430a7604ea052c027014a242a1cec68314590e6e547873e814b22d4021888301f229bc3c187eb0ef626cc3eb82df0a562274293851d09e22e643c08777151e216448189070426029431b86770ce623c45e0837f136e1c442f08c0b0bf6232c621827e85bf13c442c8907096a18dc36286c30aa61834303856f03ae328a052c6c3014a1b12133c75f02e504561098e6a819b01646bd4027819a009c021888d127219ac493891710d2045445f82d9042a2fdc53887a30bc625344b682410b4237ca08ac66b124e245c434811505b222fa08acbf714e21e8c2f1894d12da34f412040cd804e04541cf839d019a03e442b84f1123e21c449788c303b20b645fb8a0d004a1e8c3d2820d129a1cf4128c21313f503360218889110a21044488529168a20c43d5887b12122b5410a80cc822b009c0218115112214a45a288310f562f3443d4027804e010c446826705be034c1288703114d094644681d9125a1e943b0838704a2235216fc37d06fe23546d088a71c66084445f4267804e010c13388a705be1c0c06942df914e22340ec868305be0e341cd88e905fa0db40a983c704e622fc07889a90f461d240bb851d14cd0b7e45380f103b230d43d1894d062a0f2445f876d05be24da1e4c8a7078f03c40ec88d515f622fa133c02704ce0f1c1c6839b072a23a424980d2878f099c0138043111a0f1c06988bf03b224b43d089b30f6a24dc3b68c30878f010c013888d12fa1e943b082670d0618ec45f842f05fa0f1c1e489eb01120f7467a442f91d20bb444681d9117e0b64680842f126d0f76341827304122a242ce8a6685bf16f42e342678086009c44688d5154a1e943b08251911a349445f41ad8596084450583dc81172ae422e40278086022c0ec87fd01a6099c013837d06fe0e741cf839b03b213c407c82510f461cdc3f28909154a06b44a38c2717fa225c39682de84a313c407c894d12a62b3c5e28a6f037614ac17888451146225c55282170f4a27ec39e86be804f099c1cf839b071a022c0ec87fd01a613c407c8043004e09443d187370fca2fdc48481ad128e309c16c8bfd0e5a225416fc52b0871094634184f101f225344a98acf178a29bc0dd8b990a3a14ac29382eb0c7218f431f86b1108a228c1b58a990bc2094401988470ba61f1a013c267073a0e7c1cd838d011607643fe80d30d0613c407c8ccf004e1e8c39b87e5154a251c0a18c2f023612cc395402784ce0e6c04581d909e203e4021894d12a60b7c5e281bb154a1e943d4873d0fd606b4013472b89e2231c17e833b06d609bc45785c500d22f2462c46bf89e2084c44a42df81160b7c13345d38c0e174a283c5f9177d0b7e0ec87fd01a60e343418ccf07360b7c259c20709262ae43ef44938d0618ec10382fd16ae336c0b3877e85bf124c45742678116010c08ac1d909e203e41f08bd50f421e8c3d286390c7e0bb417882f3136625344a9873d0d8a2a6453781bb035a251c2a9803314a1009e4a38027028502962a98d408117010c16f839501a6022c1bf88791b06074c29584ef1d05022e1cd887f072a034c17e8683071a0db40a9808b16aa029443c8d8303a614ac0bb87490fca34ca052c6830c76059c1ea408b872a034c341839b10fe0bf41c6836d02a621f404588791b06074c29581770e921e8c55b408b90fa0e54069887b0d060e6c43f82fd071a0db40b38ccf079205bc0a9836b04a2210444288890966007c07f81150fda2bec00a826b04ce06f405283d5011602a2259c21105a612cc48487a10f46141c3b9894d04f6398c18685e5187d12ce10882d3073a0e7c5fe884712fe1e043bb82791cc61fd216fc2df008612cc1c3837d10f21c0c44044b385be010c25986bf11011c0e6c18d388d7f1c0c35f47138a8614ec1ea4703841221ec73d85fb17d6223a35fcc3110f512ce0218841110a222425988791b06074c2958c350f421e8c4d98749129a254c0bd8315061e00ac31c863f05e20bcc52186c309721bdc2a8860708d21132259c04309660b7e021887d0d7e21e416f837f0e050b7e021887d05be) (ReplayFast.packedGroup 6 0x12b409b84f1037603e42788c0d184e0182012c32f071a03e401281b30126076436e82fd0fba1b5c2a784f107661eb42958acf0fca15a21d9c4f1004a0e3419781b30dba024c17e87dd06fe076436b854f01f22bec6e9863f117a2252049c4f30126034c1c8838f1842239447088510f062a3c0ec806081270094279832f071a06cc36e86d714be03e40ec80930aae1bd41bf837d1132231c2958acf0f462a92049c4f3012502c650485f91421024e38886fd0f4a0f943c187eb065e0e3401281b30dba1b5c2a789b50ad2147435782d30f59018607c814313b601846108bd301622a5a030c32f14d20ecc48480610f32024c3d1436f92120dba049c8471a29009642b81d9153213c455488ff0126215c48f887101f2025414f802507ca1e8c3d2894d0e7a1dbc5e2813d05e22942554c0f910ae2aa45e9409383b2215c1a380930e7a1e941f28aa985b2230a049c857065e24bc43880f913b629a416e809311852a6627887110dfa1e943c187eb0fae0bb41cc8397065e215c497887101f2076466b83e501620dba54bc1d90f061fac3eb80f9065e0dba546c60316dd1f7636a86af16ba38bc35685d50fb920ce31d87dc8bbb177415b86188fbb11843ee46f59c5e1bd23eec01910651bd635685d517e50dbe1b787dd17321bd2544ce290f4529ae4158c5a93b7066c72345318966254228ac63d178909f63c28710824b14544ed40838a620492015c27d04f600ac04141258bde1a6a049c32f012629ac03483b301d604945784a6b98762a3463546f58aaa15b217bc53105ed049609286f50f3912ce33784b294cf2d4c335892e94c31a2c6f04a5d9b7a02442ce4a57837a2a9a526cc970b25292e10387cc949326bc521c0ff042e0c524d7c6ef108e083c18649318026002c3f6422b86420c8c116822b15b124b625688991642251a494c8d7040e16743e6485591a20dec45146bd9ad203c45ad439585e21baa197c3950d7a003c09b86b507b224a442a88bf09ee12840ec84f513ca018c4d7814101a610c433b892d1cb2170c2bc8d490f42153c4d984e50d860cbc5c249298d7a003c09b86b507b224a427b89e5135e050406984311262311a4f2c4f713c928c66a48430945b131452b43298c8a19fc3408328942b08445004a0d8be6203a505c0f114010e5600786bd072a034c09b86b507b224a427b89af13cb0d146a489c3886225724d7c4a109ee0bf44d78579138526ae0788afa8a3713ac4d5851a939714842f3c5ef0bce11324e0c68b10cd148e29184991481269e05b818c92631e943d387610e4a269a35ec929001e04dc35a83d9138224c435a83d902821af42184141894205044de8cd117e204c428485131a9a32dc2088cbf1455270e250814105fa10c418d89bd19a22fc406c85090d1a353465b864f0afa10424e0c4f7125126de346864e93631a345d049ad8b76170446044398ca610e24d3c2d90af2170c03785c119ea09341048221176d266669e89839be603a45bc4947928e13324b8c7050ef515864d989630ac125261658960928f132c65b8107082124c61a28af292531ad41ec802780c6009a489c54f1a8d1e4641f87910efd234e21488d285af0b5c0e748d3821a134a35fc04908211a7638584cb197e126e26585870c9d103e322868b0d1a0ca65d084ca823b019c24d400f87b21ad400780cd80c6010a007c87b00c60f6449480cd112204741a28d49001d0476031842f111a0b6408e853d0a6e15041ea88790be6074c1f287a50f4e1d8439287c90b82180c30486bf111d0476031842f111a0b64469888f1a92278c20781d310f20ca46238bcd11020e3417e86830239103e4f18d4905b20f94194c5c10f4e1c943d287610af2170c67786030d7e16c434e85f90be60ca420748d385b2182473d888105fa1a0c67788130f562f341f2838d03a621e408ec37f023a2064489440f933a0f52066c92907b224c41a280cd0d221ad41ec86bc819b018c217888d0862210444288891d3a21e435a80cd0a7212845f840cd911e16fc3358889110a210420786091cf60e34469888110fa251c43c8207019a238c266494785b2269c4098628819b0dec32280cd0e1124c634889290d6a0f64579492980c610bc27b888c92272d8c1ea48e3820e043c3f642e984d60ba42ef82bb0475228629f85390b39222e097889090ab018c21748338022006c614481d8a5634d2306c19916da18e419142279366258c306822714c1067e4d989630346067c52183228f5b0dfc1be8896850b114c142445989ea11620e1c1c30f59181e3038e1890373174568428581360a1218cc6510631200e0318cc48ffb36d463347f787562eca2afc6510abd1f661bd8b3c8fab081c6f647c580c622823e1c47d10a9195e2e18d1a8c770e1c31d459d86f6167219ec33d0cad1ed62be89828f370e0c688479780c620723bfc06310351dce341891285670acc535476f81de1db6179830e839f073c1f247498b262b0c2fe85f500211cbe4198c208e5712bc4ac471185da2f12007c87f001e223a381c3410cc91afe2e18579189a2faa339c68d199d174e2f48cb88b8f097417345a196a626e4616405580aa013c0298b0104991676397868b0031103e16c89988817102c20785a48967148c34b44938932205221cc963136638ac6e486c2885f0f6435a84ad004d0f760738adc8793)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334194831713c90ca627b84a111be278c2bc85c302820ca4372864f183a32dc21486a50b2124661a0812f12312ae62fe85f502752ade4658c4312bb084412448218c8a190c3428687174204ec41084cb001211f42cb4329819a0ca44f184310d3f05044ae43298dca1a7c19442b58b0e2e842c586850c2a1b5415a85de8b1f1b7401344c78dca276401344c58a3a2d3436944bd9d5a232a18ec6dd12d6220c33e885b0b1e10a465f831d1432161c2c5864f097e281a18ec6dd098e131425e831d0b12281a07bc0f717112aa62df8e74804f009c48849b18d1626c2535c2db058e274a513c95312da2dfa504c68906d6177436a4a0183b22822362c20710f90ea610882ed0452379a0d1c3a9069e068c36248278a6e209a4cac52507be0f840df8c5a92ab09944148292876f0dec4d0825d076d163e4e084f50b1e1aac1ac8e6f0a8211bc44e8209039a22d40378a008b1f1aa42f985f90276128c27b84ca89a3190c322867f188a39bc2fc84d10012165a2c6c8cb1886300a135c26b06d513063db8b9a874f0cbc49d802511250d6607c80f11216150444e41fd922219f410486ad1a1e281c2a0853d113a04ec26088cb188607f448685bd074e09243af894d062a03c4441896b163e237a0fec9150c6207f4136c359056a09b21d3c57b0cfa088411488df0b1a1934252838912aa0e9c36a826b1621163635c83888983343c4888a070a7a04ec42d8cf1094a002427b858f0cc1002645a80e70412289c004891114d626540228105021613f43ed86610afa086c0ff858d09820e2a53ac6c303521b02004c8b501ce082451386b500c60022535c99500c60114535810502161f6c10d838b0dba002413b4a6b916a039c1048a2791060c543c18781151e1c04513873f1139130638a86dd1a0e130435543a79ba20f2c53a42a7874e0d3415386c2944f0114104810b020e220c3ed81730436310a4e0c6af0d5a38bc29b85f3027526564e08045132a1f6c2be81ff1a11265645a80e7041204140838883132a22724e0c9c1121e19a4073820916b6011434b86950a5e17ac44e88cb020e086c3ed49c18c8619fc3408ba1027614f42fc83290b22196435949b589ee35324b7c96712c618242de8229130d23761768b148d8f1b04363829f19fd1eb619786e3119515a61c78c70863b0c7426842c18d0a35120fac1a70f2d06b61cb82c107bd04d60d68135004a22fc0fa837d01a60bbc35a86dd19ce22540e580f109ee12844da830e83eb1b7433e8e310d5a1abc2fb8537069104d609a80d3118607d444a852f01e229c20fac7ad03b2230c27b8569094204d40698849116e22ec42581ad04e607d41c988dd01ce2a642678685144e219a2b4c13501a622c41c788c3109222dc53581ac826b230c09a83cb03b21eb425086b909ee0bf418b8347109222ec35a81ad138215f4554889501e214bc2b48e290f461f945fb896f035215aa554c37b0c1e2a6408787bc826b1eb41ec8137068a04dc25084f70d12352421889bd19a235642ab8559099e04d4182877c954b14e46c74a99899e37dc266466d8bea19b24dac783151e26d254bc7a50f521cf44dac7eb136929ae1398a6a8eaf0c043ab4a6b83b207d24b7c2c905ba29a246ec97514e22f4c37e852d0a4229aa0fac2ef0ce20f843d087a30f2625341a6834f12ea294c0fa80cb01ea1b9a1b7c38f15f225bc61a41ad86de237436e8895115e06b446148dd8f5a0dbc27b8661112a22bc2dc81cb11ba230c33e82d3154a1e9c3928a0891bb237445741ad8a5e06b2538ca0512ee25d2504c4f5169234824dfc47d0c0126d627a8d3091ff190c6c8436f804a23fc45f88af0a8219f436e86ab0bc20b4c0ec8aa509ea0dba47fc8ff115d25f63388e5091ff230c46ec849116e22ec3cc48bd8b7618aa120c7c70cde09023ccc5eb05a62a9453887a30c7219bc4a6896d061e03d43cc436f8f4e1c941b747ad804a22fa3ccc8f30d2a1a6c31c852d0f8e0c3c07489ae8deb25344b68959137e1a6a1d9c6710d9506b65528dc30f45064e14685968173064c05c818e8127129c2ab84e4804b024c197802503b213c41f087a3118a03e442b81ad07662b3c4a08acd11b51ac666a83de8127024c29584f10396009469b456995120f82049c0930dba0cbc04981b3004a15a40ec84f112fa0ecc3d483cb0fd62e52353c37f07960bf43ee4569812600942b48bd9113115a62b4851d01f200942798acf17a115a6012839d17ae146e17682ef11b90ece0128cd301a50dbe31386031a4106ee25385570a35024e42b8b9d1185018617b84b318b50096197885706de13c4012894101f2024c35381b3071a06ec030894d159e30845e2890105d617647448b6310320a220ddc0250375024e012832f01f2215c4a081b309e20ecc358851d159e1e8c39b87e500c2276c1cb87110f061f5c04943b3865e215c1b784f103b200944a080f907b20ecc456852b159e1e8c0308bf7071e36941be890086df0094197836f062e215c4a081b301f213c4030894d159e308428e852b12021abc1bf88ac80c313c40ec832f004a248c49988750f461cdc5fb829f00c10ece1bf83871202236c1698bd286df0cbc01288ef037703e41cc83970e221e0c37e87d70fd61e94049c4f103b20cbc499887506dd00960ec802501a630843c187eb0fae2a3c1c88093062e) (ReplayFast.packedGroup 6 0x1fac1edc5650a9e113a16ec3431c82286c1da82fd120a0dd46f4812703ce29da01bc2ed0a5202cc51380db16962d4c45480ff03ce0b741ed87890686079c27d814b0236054451f879711fa0e341bb83fb032a02fc01b807487b70d0c437893f0dc20f6c46b85eb0d3620c43c2897f11810f6e0f3838116160f1e50f83fe85bb14a406d894d12da18dc5a28a4b0d36065449f88fd0bd6022a059ca2700c624ac48d886d121a010c57088eb078e24f4294840d169622a45a980ff00c21bf43c58adb05ba02cc3d1896d1aba0bdc298820d118102ce06d80631256246c436890919c20cac05983e50dfe0e3c0de89af146e23f216ec86d123624ac03086fd15b61e2c07f852900c60b74418882f0f561fac67080b307b634ca16ec2dd00c21bf456d878b1aba0bdc30f853103e61dfa030c7a5105633840308b0c96a7361c4ac4b4b81fa361c75c43c795c223ac48680630086169c5a583c7070e23f44548b4d871e3aea5a5c06306aa2b8447582ed121a235c6cf8ce911520e7447e838f17b62302579c4fb02a12b86031804311822b8448c88fc95c3170448682d900c6010c495891b10da290440988310c561784525893d06aa281a525c5291409290617787ab0f0a2f343b7830d07262c4a51bc8d701160dec0ca4a2781b613bc5c949a3870e268a419c387106617dc4d14801884200c4019831287570eac6ae8a4f0d3614b43a58800896f0e4c1c884b7140922ce16c8aa28c6f24ac48d886d070a0e043b7893d11ae26bc04140db81b624dc31b888f0226009448688b30f9a24f2459c0db126e18dc42b888e82fb05f41db42e1880a0ffc17089fe8c6f18dc06d893701ce22cc49e8529155e289c2778d86944f0d044ac88ea9167230431b80db126e039c0318aaf09f60d0c1a08661121a010c47585b905b2281c2d382ed19d2178445488b3070e235a459c2d904223a6c18a838d0f022d9c52f463781b624dc45984ef00c60d5449e852901ce289c31c863715fd289e29484ef144e1f942b2854f0862290424b84fb09c5148e3378522935317ac6b548b381b624dc4478115804a243437188571279036e06d89a902290d5637186dd0085045627a888e81b7128427b80db11fa0bbc07388b3121a26a4187877b0f061e4c4d98a8f0e9e04543708ccb0862356208ac88f05de018c49f8677054e0d5408a88c09353036c47e88b3121a039c08589f511521b8c4d4893c9167039c197893f1166042c45489750dfa1e9461a895b071e23aa4d4c52f14e122ce4478bfb146d20d66fc8a448f9b0e143718af30d5d103e4868a45171e26a206dc7cd11d6036c46b8b4b127a22cc447892b123621b43cc890d067e286c06c840f06ee20d4088440f867e0ed473c84f7081d1f3606d88d7169624f42f588b3111e039c495891b10da25643cc8a4b0dfa2434454882b021e041c1bb8a4f0d2a1f3449f8ae106061b845044b4b9166223c06d88d701ce2d2448681d915f62912459c0db11ae039c08588a9116623ac525893d1182084418a86fd0f4a2d24726890c96931a0c1bc86e30d5d292e18f876a9167042c45480e711820b3c10883150dfa1e94415876b127a25ac3718aa31219036e525883501b6044427e87cd060621bc10d81930afa103c32743c784e60d1c1be8a83078d20d602389b481b7292c45480e7020a223c06d890d116624f42978a451c521e8c4d440db949622a406c80db060a09cc1a380e706ea20d449f8b49127a1b8c1e34b499ad220c43c2895911d60ed419f8b7a9497043c0838a4a967b081c1c0886f114214fc29c87cd173e02344aa4b3b86ee0ed42424b318112023404889ff0f9a2b446674b2993420edc12e817f05252b262508ac8964b31a417680631c1604fc19280f501d2057a58cc2ef06a52c4e6b88c748117235c1bd886f011a02240488929146a022a586cd5d05ee12cc61943ab8cde148434942278756089a580c03b01892bce35985f915d71a0433f8b9e95c319c433588fd077624fa0c9c4a30986064a4c8c34f13221a5256ac6e10dad2b4e1bd83b703212b46346868b173d2a0e37185a7008529161978135127d28de09a888e94330a3462841938c9212940c984149417081c1bd83cb05fa2d5c3078b63172d272e34b89cb0d2927ce0e68a0a93871c7411483c88edb03a43b645318ede14c2041c8f3010612cc3e349c180c6129c27185570085216e10882cf062627cc13f4821895204a4273476b8a5e358a3a8c677069e29140aa81571721053e6c4814e8b4f19f451b4123864a0c840d281228acf0a9c01783a5147e38ac52286c3019207cc5e141cf9aba149424889d318b6073a237c51b061910d63428cb087c70b3c59a438988c2006c008801908221054265431d89f62a0c3268a9a856b01b40fec2db049905c650c85c30862243445a85b913861ad44108cf90dba2cbc4e0831d1c9e2b440fe8d0f140e04ec28e85411bfa389423784e709c60ad42a7811b113a15ec2e288b511be08a442d8859120e240c1a282ed0e1604a409683250fb602a43c4878d0f1e07c41f18205015625343a887010e461fac47883890bbe09cc30185ab0b4e18d474b84570ed60e8c1a6834f04b205c41638567086a0932568c5f30b161aa452d813a938728642e18ad11385286650c89c306522b424e1c329019a270a568c43102812b3633b8c6e8653)) (q (ReplayFast.packedGroup 6 0x13400a800b00b2004c4f186650c3226f427387f10c8a27dc36a820904220eec1f583e704e21eea1aac45508a6028430d8355091e124c2e1886e8927124c1e38842892721dc16e80a1013e026402e804d002a002c02c801300de124c27684f70fe2156c2758c870c92125c4a5877310e614a459c84190b2e08244fb449385ba21dc114805d10be219400a800b00b2004c4de84e90fe2153c27980f90abe1d7455482b5058e306a247c0a108aa186c1aa8453013e017402d801500b216d401b83c712622c1416e806f013e017402c84ed0ab613ac3248d5f0b261064104844117ca0c721e3c09f00ba01642ad886286ab017402d85b90b7a16d4437433b8b72017402d85bf19da21ba191c18106d10c760378b7485bb214c00a800b00260cec1e3832305ba0cec42986e31acd0b7642982dd1086016c02e831c85bb214c02c805b06760b7400a801300161fc419f8339071a0cdc325867700c601741aa433b802a002c00987db065e0cea227c5fb0f750cee19180150016004c3df87db10a60cec1a080151262212c36e867d05b2103e2e08a0119aa2fda19dc00b002a004c3ed884b10a6016402d8339071a0c8c6ca85b90cfa1b7402e8bcd05b21e9c3928a0106750f1e3df83c1067e36d21aac72f0d86180c2db8bdd006d0c8e439885300ba016c00a800b00260b843f883230fb6009419d432390a6017402d832306770c744214323802a004c00582e10fe20b74031885300ba016c02c8c210ef626cc19f8337067219341c683c109d631fc43b42e180ba016427b89bc84e309c414842dd90a6028404f809900b6005400580590026252c17e8dd110ee0cec1da832f0fb5051e34486d4811714946ae8491129a022a092c369060a049206dc671091d02ce2998ace8117115c3e34037806e1474031892b123621bc43680db111e2304191808b11d60d04059893d135a26a446b82dd121a010c16c86890796299473c831b06f622a2059c0db111e022c47583410646018c1aa86650166243450d83b506f2051c1ff40b39182018c06d888f06aa0c8c04588eb0682199475688d7059e13b434180370a3a0f6455e804303a61a9c454408b8646230406d888f006e018c17680b3121a010c16c8689011624dc67488a905c224f41aa853b0a860dfc57042e1811624dc46080b3121a0b6417680370a3a018c495891b10da018437e876f061a37cc10682150dee0b842f485e3089a15dc337849285c31a6c65c883103b6071c3d5832b0dfd022e46080b3121a0b6401b851d1256246c43682e1127a022c45481d3063632e2045c0b3121a0b8449e80db111e13f4031804305da0c8c46080370a3a21bc29f853901161a6c4188785100625fc1c688d712521c24385408b973e17842f588d7011624a41bd8265043a0a5218dc5e30bd222cc3d1894d12da115c57342e181b6223c19180630166010c34488c1121a0b6401b851d06aa150445488b303a61e9c3d487250fd633bc565856a81670bb406d888f00c60d0c22780db111e0d0c19180370a3a21bc49e80b30dfa20ac34d8b450bd624fc46b8d6d0dc20dd459582e08167230406d888f12fe0c3418788d70412039c05984fd1ada128418d40b386460dd406d888f006e21bc2a48b2b0166062c64d850f14462d0c14b43239182036c44780370a3a018c48d886f10da23f41778323127a28143388a71104a20c44b1879313661eac3c2897f061a235c104840f0ace24fc30f890d068635b4370891d0a922cac5a18381130a0f1a30fc38f1799103e06d888f11d6256c06d888f06820c8c49e88fd118200dc28e8a05106229c4073892b123621b449b8a41121a2cac27d8b2c864723f406d888f00c60d541918ab112190c8e03180db111e0d5417788c1065e0b64172840f11d60e3c1ef87a112c60c8c08d861f115233a449b84fd1d25187e6b08bdb11ad103e03180db111e0d54697413d8cee159a08ac1b90ab5036e51384f5022a24dc06d80370a3a04f450f893d0dc224fc5a2882f0fd600dc28e84311b5e159209ec115126e036c01b851d0dc61b8449e893f1c5229c45a2873711fa20c43c2895911d60cfc1da8a1b023604f40e688a90a7e0ddc5688e78822b045406d40718c962184023807081b700dc28e840f127a036c45480f1039a38a439b8d2d1181036e27a8037081e24f442b89370c6e14fc06d88c1135a14744d488d70c3e20c4383882512c601bc218833f11d624ac48d84f7137a046c59240db826e24ac48d886d121a1e641978a45106a235c49f87a3068a036c50588fc943f03c407c8a36881f103c01b8a1f115214ec2a1838515d62b866e68b9e943f230401b851d039a255c6558bce8f9b0e0c6ef440f806e243401289370a8222a4078840e8c6f18dc3e688a9039a03c401b851d09e22b3c50f47cd8f9a24f401b85410a76150c49b8aeb173e009448683851b9928de49b85411151289e48681d9006e147452282d909ea2af250fc7e512ad1f3642b863793b224da30fc51d140a1a6c47e85e11679036e338894d12da1db45f68a528167081c4378b30806f02cc49e8037111e036c42b8b928167036c5c98037111e03e4012890d169223f46108783151e230439f87cd115100de06d8b93006e24f405985318686018c227c355155d00de460803711d602cc2948a2710de10c44d689a911ae0b7447e8a4b105e) (ReplayFast.packedGroup 6 0xb861ba82e1051d0a061ba81e108a21054701418f85020b82088c2ef0ce2018c5028a7107f220944b187931366159a05cc0b90222063a436c2650bea0a52435c34109f628c42d6486598aa2e82431c2710c9d218617084150506058c34e485f8256053a0a6c4fb0b6502f60a580bd0299114e229899d0369214e08680a09097114c17f864e908707bc57e41bf872606fc1f0482981520db23b1c5f3140d1c36167895c8e13084458f87630955094e10882cf04a6397235fc95719ee2e6a18fc06b087d06d600b8261040e06d2038c0f1063e35a2005c00b00e105f6005817c8d73002c59441938016064a34ec00b15a518b60058954876f002c1db41df8016077a2d1c00b0d7d14160058946892b002c496448380161a72230c00b0e111176005886a88b7002c6fa445180162682227c00b197d10ae0058cf0846b002c11a4425801630a220bc00b10c110560058a228823002c20843d38016116a1b3c00b08b90d86005841485c3002c41442dd80161142142c00b120908de0058b22835f002c1e94181801628d208cc00b0929044600581ae8153002c4ff40a1801627a204fc00b0151026613884310b29024e005837b08e611f404681630302288c721829706c209741b38365050a02a202ec4250905016e0288a5080b319642e1403781e2341200ac00b004a1fc401b801d026e105420b8411065e1efc02c87df0d7200542a0811109ee133a02cc00b004a1fc409b841508260c5c02bc4f7002500de01287f109ee00da026c5a3061900de005832f0f7e00943f88137082a105c228841108b6117420984cf0712039c28e8a710a0a1ae40094015801604dc3488415082e114422d845d1a0e1b7418380370fb6009409a87f1002a0e2411b84ed022232f403781d9142a1eea01bc6dd0cfa304c665833f0cae10c200ac00b08ba039c0788db1046d004e08c84e680170b84005801500261ef402b80a1013e02644f5844f085600dc3ed832f0f7e1b7400a801300161f6c16c801d0a5200943f6832f0f7e0b74277805700ba016c42f8865009a016427d809309d211842a785c50c6e159431687ef12da1eac5864037802a002c00986e10f7e1b8c00e866b0a520b7432984ef013e017402c80370c122784582854f0cb213ac6af85e10bbb369c4c0444f8132028404f89eb0026002c00a844f0fda17741a1805708560054009800b0fb60b74176806300861ef402b805d00b6016427d84e90126139c2a784610c92171431b862d129a25fc3dd85f511ee165a316c4ef10be219402687e5101215b42b28cc10e19177600a800b0026113c55787ec889f0264050809f13d6002c00a80130f7a0b7402680250fb6113c0308655045216fc03782ed13ee08443dd85dd07022bd40e687ca8bbb03e416e82ed00de0054009800b004a1f6c2ee82bf049a1d743b28963151e1dfc5608d2c8bbb10141fe81bd071a2a9c4ea8320889f004c00580150132028404f89eb0f7a0b7418b805700ba013402c86c30856113c32f84e9160a139c4fb85570c92082410884610b2e17d43dd444f802a002c009806f00ae10ac04c80a1013e27ac07c84f10bba113c00e45dd802a002c00980990142027c4f582dd0a5218b410482110bba1eea316ca7308f61d7a2eec0990142027c4f580150016004c29480570856017402c8599158619b42f087990c921184275862d0a9e34a433587be889f0054005801305ba01344fb82090422113c2cc4117859e0ea201bc117006d166e2cd85dc86530ca401b48358b362822160c2c1006d1e662cd8bf4816302c401b4439887200da174c59b05d1106e20d80368f1f166c73c47738b3635ea397cd3b006d1b0e75b80368c6318c401b46578b3628ea31bce77006d18662cd8de88c2f2c6c01b461192be00da2e1cba9006d16de50880368b6b195c01b45b39a9200da2d8cc9d006d08d611a80368b5f2fac01b4581922a00da05ac0b5006d15fe58380368af32a2c01b457793c600da119c233006d152630b803688f3184401b44538b0200da218c5c3006d08ee2cd823a8473166c11c43e78b3618621e3c5b1006d0cee2d98036863716bc01b42e78afe00da138c579006d07be2cd843080c3273401b405780ae11e423e80a1013e026403089b513d5045e02e805b145d018603084f500ae17e46b2887280c3114c421884b00c2124c1e34061802a002c00987db0676015c2f082d90c56204c3c282dd05da25fc2fe87ba80af212c00a8013001609c43ed80a1013e026402e805900ae00944f589bd0132028404f802509ee27aa02bc84309f6015c1f382dd062e017475b4057802a002c00982710fb60cbc3df809f0132015c02c80370a92018436e86ab0a8614f40f7811680c30054009800b04e21f6c01b80a10b820b6416e809905ce027c02e885f10ca013402c887307521eec722838f129626f46bc87f1063601843e5876106f612ac1048a928a9300540058013065e1efc16e868913ce0d561c789650c3d09c61aa82711086124e1a186e1155d123e1dd868915a90f9e2e18423142109c613882dd06aa1b8422a83170142017400a800b002613dc3f88eb7006e18640a389e705ea0f9c540838d14be384c43943e785ba08a422a80a1002a002c009878d0f1e1c045478aa9157e0afc16787cb0f760e046ea41478776051a138c3550dc2115416e80a100ba))) (q (q (ReplayFast.packedGroup 6 0x57a3e3c02713f51f1601387f48f67009c6194747804e1d1a1d7c027075d0e8e01383a28e37009c38d474b804e314a3a0c027188101f6013807c8e47009c4e946e9804e1ba238cc0270e951136013844c8df3009c37c46fb804e1bea04bc027012d1bfe0138b8c8d93009c3e346a3804e1bfa350c0270e311a7e0138ad88c1f009c5344155874a13bc52980fd0a561dec3c187c5081a258c3c98a8f0fae38ac1a78bcf0976088c0aa841f16f9005e0068017043d145e13386810cfe145a133c4d10e2a1a0433f8683065e034c177860f0b1e099c2fc85fb02760d245df8211059e305c5588ba684cf134438a832f0b1e099c340867f0c86165c35984771d41163e371858e8c1f099c38a832f09a21a0433f86430d22203c6cb89de84cf1c5419784d104ce16862d0890a84cf1a8438a832f04ce22d41c2860d912a16ae55882df10f5099e32186a30b2e10642d786a10d06034c38a832f0b56099c558860b8cfa0332133c2671106227436483870ebe1632133c385070621e444b86c904220b3c13345ab88320bbc07e85ab0c16263c27680fd1755182e07e82ef061e1dec3c18963151e3af430583831996231c129887e8c172f3c44145ab81fa13ec2d28959110e3af22d2c7030cca0d0c46f4561913203f44744519914e2f1443c44d18e2a0cbc268867f0d022e8428c867f0d022e8421885610b4a0d2429e89b48b4b19fc3408ba10e2a190c2d289351369169627a806f179e27cc39d82090e4a165c2f089808b43168409b86810cfe190c40788bf0bf21b8c6e388a700de360c12988d5153e11dc2cb84f5041227ca2d0c5610a6222322b0c6810cfe2e8437189f5104e26d228cc6810cfe190c2c885950a2f17e42fd851580362fe2288c08901510efe1ff8405077e1052249c5170a32193a161c60b058618a2160c4a1058209c4432448b8a12144426544899392396a243c6e300c104f6329813c84571954115442f8ca615821f0c671132101663708058864b121c4e142a78cee0a9a0d1c67703450c7e0cd860c863b16fc18e42278ca6089a0cfc653033d0ad627a831e84fb170415a40438d22010a11fc6531599009e11f8889085e0c9411f8889067e2394013892707c209f43e043e1917608fc1f08888804f12240138140891308fc44488bb0912122c2438063109624bc24986e1126636ec41e874f1735124e11f8889085f22ec2448459120d0c96013843100c608fc4448325109624bc45d8489091613d41f087b70f2a26cc3f38dbb184e24cc0ec8c8f120d0f862438b9a864b009c030423f847e009c0a6423f9176009c24583410686239448382ed065e24cc11f892f05b20c944ac897f061a039c46882090b5e178453e862701a6204c40487ab100625b41f288b3071a1a6c0de88a310aa1474103860f032a02343d9432591760b64013843104e20cbc499848b0f021bf439287a50c4e0f7c459861f0bc217ac1c688a301a6164c2db88d1040e0dec30785a2847f0d0c483832f1266009c0bac6dd0af1010e6ca89d707c1009e45d80271266010c33585bf00c605d441f883b0f0a1c8c2d285a082eb1a44533402780c6010c01389070b7e122c24382d902ea30b4691880710262024405863d0c6a259c3c2896d0f2a1a5c2d5830d0ac608fc21f40278926009a0bac2d919e630b2013c88902ea241c01381350b7a0b646fc8cd5185905d644480430912122c2438063117613d42df806f087e1edc4b389b30b5636ec110822912661a7c4724043808605d427a888882eb07bc02184ed125e122c2438063109613bc493896b0942139c4728661023622ec17682290b7216ac6638324808724bc0ba89271176121c03185bf085e1b8c558888900de10fc3db87c112ce1e1428a8042885f16fc0f7848b090e018c483842f004a24cc44485ad11ca08a42d58967100e1f22121c0e30ef905d6497884b02ea1f8c3f387e912ce1e54392806309ee122c24386610b7216ac45d8629048610fa0bac92f109612242b28c270a3a1d040ba82ef01a60e745a488a303a6241a3a0c4890aca147424387830e9e37744da417589121594613884b0a3a1224245806302ea228c419838514421d0435986690bc216ec65a417582ea0c3a419c84b004e32f441988d090971b8c36e8026906725fc45d469f8dc20cfc1e08ccb0666191c32b45a58916121c03180430b5618f45634043890e122c2d2402780c6010c01383a70d3e0f8434884f70dca15da352c2eb05de193c34680d28837059c6f743e18d3e009c0318043074e0504013832f12821a7c0318043074e224c20d88ad01e2128438a83e1065e0e9c27b8715094210c41388d0910661efc65b84290d4a16da419c3a70602279220dc027065e250434f806300860e9c449854111ea0cbc4a081d901ce1c5408781070f7e0f8432684a31066236c57d88c487c30cbc0ec841b1096034c477838f07c213dc54b4461840e1184282469f804e018c02181ef074e13dc34f44c78a5a15ba194c2111291050627b8576804f21bc263802700c6010c1a2832903de13dc0a044d18d0219fc5d084d090e713dc0b8486f804e13dc0b880268acf397445a450393b6364a21cc3a508710ae61a189c4837f13f41a081508117022c3d18be9037e0ae441881ce811725b40454451929a25b43b78adb09660bdc6ae850284172de46f980ff0415) (ReplayFast.packedGroup 6 0xd2c31c8350818319ac6ce4047808e113a041c4a506c101764b683130105012e1bd8429011a012c552886d002217f402e8ac5152603042e34145857a1e6206fc68906f6040c6678181079a0f3c0f287d881b337cc3514093910221e436288e280ef09c42c940458cb21974021403993de22ca019c21501ea2b5a005c2070016115422f859d0f7e02341ba85f50c59002e1ba800b10c200cc0be803905121a340b3869d0112023420b88288073081c048819102ca058c3df80451c8600e414b825d08ea031404f40338016081c3ea83b702fe0594140821d0f7d002e1ba8093076e002c23e82890a161424019845d0a22062a019c00b08fa0a2442785e1072624ec01989410a3a081c1a380e7030e0b1444984f11c120d643c487370ebe1f941048c9305c2097430d88c506b213c447782ed00c6248c43a8215028a1d2c15981210dfe1a8455483248017024c1db8393127600cc4a0820706ea002c4c280a904ca0da4141818b058a215c449400b81260edc1038375031e002c05480890526062c1ae8363008a1efc08180df01b20a1c144847300ee0312143c50909d607bc431400b81260dd41b482870015024e0b380930511002e1ba818f0d720fec200818b073e11dc00582888127081c0b280930f7d0e7e103818b008a1efc32d8d03199d002e346800b08350e4e29f8539051109961038a93052e0a4404682650f7e19cc144435989e214a407c8a330c72285c56e4325886209c41e341fd80c62b92034c06903f900ce29d8de4806300cc018831486271dbc52442c58212040c3df429d99c235c435182c5072e0f7a0ddc687164e06ea0f6c5e71bf505664e789b917b9055e0ab8159107d030e06181ec84ff0e4c66f42678ce225ea12ac52f07f102e634681670171094e04d885e848308441678172847f03c412941f183aa271c4ec417382e62f945cd41b785b6057a0ccc7af0d91055619782d905a604d446d406d80da044e439890a80f7180c18d406d80f601b4256858f0bf217cc09d811305be220a089c57909f603960f789c080f701ec256858f00da17cc2fd889d073e0e7406988b505de0c3c3c087011196310c10880e511be0d0460b888281cb0c5c1a285790b7a08a455b407b895a163c03685f90be604ec27f85fb11961784481885901de03f407f80f9113a220c1cf839d0682034c45a88df150e310c108877b0f02258c3bb827b04fe095412b86ef107e01ec1d18b410af101b602a88b500da242c2c786ab0d5a03942bb85bd02260d6407e8883113a0d041c388df11962c7c11487810e022ada089c8b500da163c07285770b7a01543568113113a0e1c1bf88cb1886034c10882ef150e2cd43c082290e02237c127834100de220a089c06d0b1e03942bb80550d56147448588b500c6044c3bd878312c62a3c3eb81ef09de2afc25a8883092e18fc2d284e704522cda072c05500da163c355851d121622d4276865f01ca0e7c44e80fd159e1cdc27d8abf1105044e72e84bd1d2d039622a857b149901b602a81710cba197c3558a2d1cdd015638a832f09a2168438a832f00aa01b445a8267043a1c54197821b0fb6031c2e084d10b1e1a0c06982ef0a2e082407286b3070e227407e860b1d2e220c3c1878100de13cc60b8c0f151e1d3c380813f04960a7416d8199064a10fa072c67f065e0e7c44e82df0c16220a036c5170d0219fc371806d0692371c306406d80aa145c54f84d10c8601b42c88477149901b634180d305de015428b8a9f0dc6099c10e821b0412134438a867d0d0219fc33486450c8e16e421881ef00da2ac43f6871310822214089887901ca055443f406d8d06034c177851d01f20c443bd87830f02258c54787d70e023af403640e58262370407281b70ab501b603784f3154e04fc12584b501ee0664112867480ab19fc34082670a2a005c38a832f0a2e190c03685a30b22015412088b480ab10c40f785b909a21c54197858f0d06034c28b8267041219a432286471b8e183402a8343067e197c009405585de015411f80fd06261dec0f8873e847f2ac443c41f185de26cc167860919de01e411f8813071a1e1418980fd0ac22ad443c405581f20bbc18887810e021e0c547806f04960884112805503e101b62688715065e163c33f868104ce145428b806d116a371c44a832f0b5622d2036c26709a21c54197858f0d06034c177867f0d02145428b820900da232c6e3889701fa0c4c3c18a8f03e11cfe558887c83e3225c07e832f11962ac439f887c80db099c33f86810a2a090428b84d10e2a0cbc2c78dc704ce07ec0f8868301a6082433486470c861a4402a848708620d0c2c884770d660fd401a4055950e1e0438082ef00c61dec382879312c63af455885bf05de018c16781730c120154127887910fe01b4033833f06660e343a842418e2a0cbc34180d305de099c104867d1886305c0668882804f009c120408b804e022a228c02708a121be01389ca8757009c1d544b7804e12da432c0271625020e013808290ab009c53546c7804e1b1a3a8c0270ea1073e01381ce9097009c4ca45e7804e179a41fc02712a108ae013822a823b009c08e425f804e097a1cdc02707350f2601383c8907b009c72b4753804e1d4a41dc0271d7d20ce0138c729007009c6f54605804e181214dc02705351fd60138bc08fd3009c6bc415f804e)) (q (ReplayFast.packedGroup 6 0x283212bc38b06c50686177844b04ae19e458c834d03421bb21c5c38510e50d8e1b185410dc607421b1c54103a201140b8435d8cee10e2135c68b060609aa189c1c5075a0c4a1acc52f133d0d464b38963128a08b41cb862e862704840cf8553035502be0578109082d0be62be83030c9d01ee2f0858b0b1201ec310413d827a294a174c2f91c95074602a86ae83930154431415588ce1102094c98314a5045617f8a2a814f124429284571aba1b22038c20900ed00e60e488c7014e04a446c803902aa1b8408a88db00e2225a0aac0390252236405388cd109a232c37281d902aa04d45fb87a3129a25b44cc8d5d004e14b42e941158392231c01c82ed014e04a446c88cd109a1b8446d866b022a196c32e88af0fee074446a84f10a5203e41688313085a27dc35f820d042a0ba40eb869e869716f45a3431393660c244b789131829074608a88af014e0fbc1fb865d0cb61b8446d81c903a20c2425081c9118e0bb401c812911b219ac3fd430984e20c6c2e1872f0baa16ba0e8c8af0392231c64380d3039200e409b81ef0942015c6ac81d0822b045445742d18a521dec3e7882515ae38341688c24822b029c37081c9118e0bb401c88db0252236433587f70612235427a806f09ee128418985b301ce07bc54c89bd19a2117c08a431385da018c27b85b3045207bc7338d1c86130724463803902522364466884d09e203e44fb820d042a0ba434f82131956324a174c06f0b820bb4031813f1a3a1cec114823d016b10c405a41c98252236401c88cd109a072446588af1bf21e8c4a6896d05d214b44cc8d5d004d0ba60e488cb007222bc15ecdf90f521fac0ec895683930af446a81c9067e029c37082e103de13dc25081d5137a3344099855b08be144c2458b271532011c24d42e1867e0b1621881d483930af446a812911b200e444b852f039a13d44ab8d550fc61f9c2f089b30f2a0b1421885b7039222ba162c12911b2029c37088db0cd607bc160cdaf18290af609488d910ae00e2053c8af007204a446c80a710ae235214fc22903f9029e14f87950fce050401c84f5014e232c09b81ef13b213dc2508cd1067e35642a78dd709990a7e2e0803900de13d405388cb026e2a14220842d08320992136c4310b6d09964ec84f709420cfc72f40a780720cbc01288db11aa22bc13685c100de0b640ec862b1402178432186850d0e2e840538596825300e409488cb115e1a44132832f05ca236c621840e84db204c3d58df8825309b434882650252225c45788c7057a00e407888cd00de13d45e787350e76258c3808721053e09c42e08a85088210b420c872f0b290a7e27a806f05da018c2df8229168229cc68e8aa9053e083410a80690d3d0af6176803901e2018c466884d0b7210c4114806f09ea2f3c68e87350e76048408f89630e022d04539806915520a7c06c426d915e1a441328129112e00e419f89d915c62352094c055070a1ab4357853b0be6141a01cc03904ca04a446a887d115e09b44658343029a232c37088db0cd614a4466884d0ca2182415e85e90bc607bc27784fb13c2153c70d84e916b233bc08d88c712de201a15ec66b0bb90ace4168725130109b643e803904ca1a441ec86e504da21ac463426d8072099434883d90dca22bc16c812911aa14a4466884d08a21e8c3f288090c3e2f34069838d0d1203962778cef151a159201cc2b3118e0bb409488d5115e1cfc465826d057a06cc46d80390b4e38c43568c4319d2225c29d85f3177d00e613682bd0252235439f88cb03660acc46388af01ca1aac160889700723ae2160c2b3118e22bc39f88cb057a236c136837f11920e3c2a1853b177e0b040c740e590fa13ec39f82bd11b609b40ba85f30bf203945df42c18ad2310c53c42bd90fa0cbc55888ca856734bc43e428183a634ca136c12911aa236443e88af119a2134294826d086213bc14083430682232c62188c7081a391455e8a95072e0e640ed80d885032abc43e426d9aee21f2100c53714b504a643e8129040227d4465420190fa04a44b588c709fa22bc466884d065e236c2bb822906aa391454a80d3071a1a2436a860303e31f24403881312c61eac3c281fd053a32bc5bc412990fa13f445788cd109a0994100828111b635b44658c43025227141a088c703e217043f484a10bc2133c3858077058207fc10f41f19ada232c34888af138a0d044638c4309fa233442685bd06aa391454a80d3071a082434487e90bc2164c2cc86490c9615f42bd8a2508462a641c58b3e825321f4132828111b635b446588af1886080427e84ad119a21342dc865b04da04a40f882870d2d07c655685e30bd2018c418882b105a1eac3c287670e4a2f34459890907ca1f2466081bd0336054439186a300be2de4126824f189e00bc39383090b3e127432041298502236c6b688af04ca09b40f7865b0b72310c10084fd0cd219c4069828714ca178457e89c1094226f40f88129099e1c2c2c387bb05d22e82143c51d159109b632d826c85030994100832f11961ad414084fd03de265c4de8ac903722c9c2ad4281868609b627e85b284cb23643d68da28403042c44b80e709fa22bc10088cb06861b8446d8d6910621e144ac88c7040b210c2d942018a5e2a24459418f8d5219fc31884790b021b4c13682050afe080426f8636830f32dc41184cc82fb) (q (ReplayFast.packedGroup 6 0x224418f88788bfb255c6558d2c8bf710b43db8a848bef23d427b854b08ee133a2f8c0190022005600a87ec8b4f026421885c7174223fc4ce45478cfe17c2146cc8701a502e605c85f684bb0a342c941458b4e38c435685470a122d7403081450da500e612e8038807b00f401c44b5896a00e2005c00b0071037e06f80388bf3187401c42e385c600e22fbca5d0071118623080388097012c01c445388a600e20dac1b50071106e20d80388beb268c01c427384e636821dfc3bf0071005e13980168327064c01c45f18f9a00e22f3c273137d177655c80388b1b09cc2c64421884200e22e9c8a10071171e33680388b87298401c45bf9d5a00e22dbc749007116ae31d80388a9b153401c45a19ac200e2103c2070071167e70f8038851b0a3401c459d96ca00e22ccc7b50071162671b8038813b09cc04e45878f3600e2137c27304dd10ae21580388b0b1ff401c457f930a00e22bac273188515b640b80388ac3233c01c4415882a00e223fc47f00710a1614280388a6f09cc588452596aa00e2044c0890071021e043803885170a2c01c4283850600e2131c2630071145e13986008a2b17dc01c45118bea00e2046c08d007109861308038870f0e1c01c421f84e6087a285c97300710a5614a803885270a4c01c4091812200e2283c5fd007113562ff803885230a4401c4297852e00e2268c5fb00710df61be8038843b087401c4381870200e21bdc37b007110fe1da878e81d703ac584407180e20c32210c58316c10f463408e00874314a4538433789a200e2198c4ef15ed097602a87f883eb097401c41a9835207d2147c28f00710cb637487ff0be1035e399844c80eb0bb403a820d061901d6176830d12b2085406b403d80ea00f465d82e285d3286401c418f99de09f470d81158ea62f22053c96d014d035e1748cdc8187045406180d7067e121a06bc883022a0cbc1728893018621ec196823910f6045419782e5112621e43538881031e035c2f9871281af1a442d38035070e06f401c80d71a9d063e17288930d5a1aac1c3818f0e250cb608a80c3028108e62e082d903a622cc3d387a90e4a1fac3e4862b0c0617845b486d2822b1b743718893065e220a061c0c3067e220c19782e5112621ec16c85bd03de045452f86030f92204c3d58785154621e43538d6111022a1c01c4115867e220c19782e5112621ec16c838d065a0f7c21087a70f52147439287eb19de180c369854f0aca13b427789bd1119030e43d85bd0cca07bc02a80c30662220c16c83a113b2223421f8a5f0da60e341e884d509b6207408a887904720e1c19b803905d62f6a21fc66510f6015430187c910261eac5e6838d0dae135426d811506720e0e15d8238866321ec1bc8383070a220401c887904220b3c4ec81d190f6360c32b8b0f180e224a061c66300aa21ec21f81d11b9e134471786ad111a1c4c1ea80390bc2161443c850b0a120b3c5f784eb0c9e220c099833107fa030c1ff42c9921209fc40182c90d45140611b83fc896f2eec01c443f83a2373c41343a1865e224a18fc87b0a5e220c0e982d90742223418f84ed15790e860e983e50f4625b42978a3d19d10c7e44181d305b20f943d1896d0a5e1a6c2f087a90fd61e9c39287a50ec21704677856b0c06153c4cb81ef087d0a86389839c82fb0e844b187930efe0a8c0be41ab8c560a84310419f9366258c2a983ad18fa067c18f81aa85e719fc2ea86ac848f095452981110a42091a12ac2ed04a9091e37e882b0ef61e4c4b182ed0cd60e94502894f147e14b43a3421b8bd632920f6c21b007106fe00d80110032104a0d6c5eb1bb62b6a011cc9f14a5008616587ab07ca071c6b883df0ece1e14543821100062c7c12380530c1d000e6b882110596008c0f680030eee294c52a89770041008e02f804f05960f940de8bf707be08440d682ad096e20b43c088f31cba0c34073802305e60bc451e85210a5a14a441f891711c206fc44244b78e4a33ba001c04f05960f940e38d7107be2a8c10881ed0df61a8c3bb8769000612dc423830d0dfa20ac197802083db35c416583e5038e013c10883df0f022b6c529832f0c1d00861ef83e5038e013c37d8769000620f455188f30042183c25b886f0cde07b43d944b78df61da400384430f8a28a2010c06314a619c41778971096d000e02780030002008c01083150f021bf43bb882b145223cc25b44df970633ba268c05513e112f609a887a896b128c55c8dfc893f0b741e98544893b14b463044758d12060436d42258aea08945da445d8a5213d45cd86bf0f721e540e2896d0fce202c63186930aca178c303855110aa33ba126c5290cd6170403784f5049a1d7c3b2876112da1fac4058c630c0e33ba227c5d50635112e27b84a11cbd0c262188308887f0c9461b85ae8333178c0cc41bb8dc2332c0dd84a1137a015c13280e31ca510e6114865512c6259c4cd89870aea1a7a15fc2bf059e10041bac3750071078e1198332829f14bc695409b8136078c0dc814e81ab035424f4421940e1784358862a881f3a0401c435186560d443d041af835e0cca1e6c3cd06d5102620c89b4879f0e0c01c419988120664210439f873e15ba1dbc5511a850e7e280856c8727071c0ed86fa87171be44c940a5855a029216ac2d50c55095e12b890b070a1a446cb836380aa074440c86ad0a76) (ReplayFast.packedGroup 6 0xab431440978bc617a42f588ef00c2248c43a891106ea034c1778671140a209441881d10f261e143a68b0f042a08340ab8b19069e05dc0bc82a5033602b41d880970f3908164778061124621d434d8831105a1eac3c2872503a208144888a711cba0dd4069420585b22f341f284570c460ab441941d191de03f4078893b112613f403ec3410409018603e8941124621d40e880611222038605387a3116501860b7892310ea0cfc03080e101a60bbc33880a7162a1cdc49d896b179e224a0e8c07d02de090c0e886d112220cfc16280e101a614744a08a7101e2210c449424380fa25040b7892310ea090c1d3808b014e0d040a680d30f460bf45e6838d066a0ccc093861914ed090e49d80fd0a662444538885701a60cf444941d1928205bc3688911067e0b1407080d30a5e385453840a7929a029a03ec06300aa01f40e8827703a6090c54184b71356224a121c8b30f521fac3d2873d03a614745e7856f112615ac2a7812f1349074602a86af1b9e336203ec055124621d449d80fd04321ab471786af066e373c2f082cf04220a2427f850f045e244419f8487140629b4069807d15620742117c1d315f5086649d80fd0b1e22cc29586b6841707bc462806f0b8204dc47789dd0486034a0d3c5eb1aa9038617e83b51bb2286c30c836901c229da02dc6a300b6382a0c3c6f90fc1040610c80050201029647986970d3618d433785ef014a1c8a0bec2e30105057e3b784b305ee357410586c882bb31f40af41458e3a2e6c3a940958f26258c1778063071e0c84117809502fa0a8c0ae867b069904961dd83fe80cb01944558187024a19940a288ad065e22740d38609112a00e41678cef09f6204c43c8767180505160928187028a27644534145824a0194455867d112a061c25682bf113a00e41678211028a0de406982ef182e0a1215fc125030e0094142caaf10f1069e0c3812500c1061e03288ab0dc61b74456832f113901960928895113e21140d38065030e22b4197889d09f607bc11a811b049a04bc44c424d8c1219ac03182ed045225bc14f8d0d06321d7440388250f1615cc1d6827d19de127441c8e1b0d8d08d627384e9094e026c2ad418780ca069c0c38235114e39fc370889d03de225457e89970942208444c86cd0e160d543e582f9113508d644a81870dc2227416c8065034e16f444f88450a5213bc2068abd03b6071c4358899152a0d4406c4187824a2abc032c1a7030e227444a88790b7a227c42280651bf222643d187a50452391454a8351129a1d841cc820d042a01a43e3418790f204940c386e113b2215c4534187915a19ac0d38235114e22b4304887900c607bc27a84f7132e12844de854f030e14744f0423590ae21e20d3c125029a069a0ddcb830491069e43c8431024a215c0ea88a6824b225409283430682227444c832f05b222b40d386dd115606ec069835514fa187c2f087a30b5e253447b41bb834e196c0928343113a225416c8341113208d42de83a9152a08242e3865d03de06ec2f085930afa270441088a50b3e1f2a11ac1250686227419788ad0d12069c36e88ab0cb60d0444c82ed112a09c42e081bb049e178413685af0e5e01240f682af082506ee0928343113a0cbc45681a70dba22ac44a82d90682226444f88450b821fa20d3c1250686227419788ad0682226444a889f108a15e41aa81470d12226a0a3c229152a391438b81f0824b049419f806590f2227418b88951bf21e943b0873d03b20b6444f85c100de13d422c8d8d15e2313c03280e9034e016a092c125046a21e40a385770282229c0dd842d004a227444a84d9050a123c4558e1301a506ee0a086c2828f08d43708344824b08d444c8345024a034c43c889503de051c0dd88a71c260b3c2c388aa828f22641768895045221e455481ef0ebe06ec4a68518824b1b8444a85bd0776123c0a3859b024a0fd41ba82bf075104960928834846b225411a88ad065e227419f8899190e226c43c84f500de07bc11485bd0c120bb4031889f108a090c45380f913ee347410a821102360dd41b6865d0cbe00e4455866b049a0b443fb82db08710db627384e90c9a19142538a4707720db2121c4f70942112c4cb89bd0026356426689b10a12090a1f4c20d0d3d08d6456832f113a0cfc43c8235114e22b4197889d112a227c4228309085a0a14455866b08b90a163718241007108d6456832f113a0cfc43c889905da22b4197889d112a10c4184842d0f0e2e6c27b84a10dc61f043dc88ab0f0a25b433586ca84671fcc4c041eb84e216cc0308059089e16ba0f1c4f50e72050a05bc31707b2169437083430d22253c06982fd1c82286c11a82330256049c0f58151050a01cc05b876b0f9502de0f38235017e01cc05b8b3b1c92116c1f481e285d307b4174461d862a25d4108800b1201183606188908c1708a42d745c9854a2d3a2a6c2ef00c619c4294881487a7059c06f837b040e15341e9429d9be60a7213fca5301ab19c417780630ef61bf43c987a5105609fc5f48d71140a253c35186f90a5a148422685730b92262c06a8352849f0844165830d0f021bf438087a50007000c12745f18a52292c538883101de1eac3c2886514a517460788e98837713dc0dd458385de018c3c9898b0ba22c6200dc01b0be1098e2c182630bbd181e38287cf18b918061aa88e88bff))))) (q (q (q (ReplayFast.packedGroup 6 0xf9428487a309f600444a689d102e225fc08e404d825e077c0de810905d6057c16983e50f462534026842902e225fc2f588c2809b0b4c1f287a3129a0bac325881f009a05c20afc37b011a07d410e83d3052a141c008412f82be077c13486470c9604bc2ef81e503ce06f408480790302049c564818f121e22d448585290b8226a4288418f8bc20bac288817185a60f943d1894d12fe230c30988be82bf04bc0f280790302297a097c1df0c2a01e2093c185064502e62e980b8823b17842f588c300aa1ab436e86e300160cbc45a40bd824e02f207dc09f046206ba03cc4fb00f1026e3bd882502bd01e600580790cd61a4404d832f0a52047448188590dca13bc2bb806303de18242d289e1116a153c07d84e8823b0d0c0a6809b00f2002c0f7860910421944294866b09de239c2f085eb13c2153c2718dc50c92125c32284a70a52320c20c859705d2087421240fb8236093203cc079147201e404d84ad00160cbc036858f0cc901e6005832f121e0d0c04d814d0c1207bc48f8871026e13bc11a88c30236222c476822905da25bc0fe8d0d0eba1dec3e787e3100e1e2c31a8573198220e403c8c15075a20ec0c7409b823a13f404d812f0686280c08e84fd01f6026c0978343001616cc0f784a119a226f44108a9b025a1c2c2ad8513003a23b417c828c825f002c1978171121d047604d800b065e365c197811c81f7026c005832f01f6365c08ecab1121503ee005832f116a0d0c27e8a031186026e27d809b01f615dc4b5800b065e25a41a188df116a0cbc42c890303de399c12640fb8136002c19786d91215026e34886e5068616cc04d88bf0016245c43486910dca0d0c0f78235023604bc12688e881371a443728343001619ac2d981ef19a2153c04d8c150ab620dc593896d01f635a403240fb8216284a076c51d0a5e134c074c10b00c9018604185048017002c2e088c4808b084428e854100ca2a8c0e9822f0f421e943d4896101da258c3b087eb0e1a15ac0d4811c807b19842c582008017018449d84f700c224ec0228317007a224c00583d9118a0b641a28667041610c2005c8c500c224ec01e80fb04ee25044888893008a0bb418b84f50942016c03280e9061210b45cd82410f821ee4005878512da0ecc48040e980c224ec01e80fb04ee250444984f500b601940378045062e24440f780e908961bd420c880c81f7011418b8661086207bc250843c807b2314030893b01f6019427c80611276231407d8065021601141768941007a2444372824f0aee0d547228a9512020e34104820706f6118445c804b0f7d00f608588c5008a0bb415c834303ce35f421881510236017c14f8ca90f12002c4a6896d12020c344a782090bc215fc01e40fb80c224ec022892310ea03ec4a080a70f461e243af88091166244415c843104522d0414f8cc104fa06941d786a303962be207dc06112760114176892310ea074445987a10f461e944b1894d0ec22564186897f01f603b4104820d09a21bac2d7822916820d4413e83990df50746488827713e9073e3d2882b065612440e783991095072e418878508ad03f628a801a819b0e040324061819a14a4348806111260114491887509de103446280fd12221b9422885790f460a7454a40fd819a14a40308893008a13bc5a980fd00ca23144d48063124621d41a1800b029a24041148a4b0367209441889630f0a01d2066c0611126250429880cc83331b8c5574061804a24440cc806510ae25040d986e3070a01820ccc025122203e402288c5033214cc38884f31b0d06664a086e3047e00e20bbcce10d45055e12b8064816f35542f4819880b70d642e887e4808b2314022805b016e224c0ab889300de17040ec832882af009449d8065124621d4095894102970b645fb87a3129a25b44cc8d5d08d6009a095c38700aa150425b412992da057a05bc05b07b2033203ec2cb04221eac3c28767179a0f944bf876f1486092415483950725016e488804500ca23bc03e8941016e224c477833f008a019442b893b058a016c06983771c820ed421f86190c8a26c471a836880b7011403288ef067e215c49d82c501d216f4491887505de253c418882d105e1e1438387250fd61db430e8a53025203d410686f70f6213d4315806f058e016c09581c5098d03a62de88571276248c43a85eb0bd2178c00580d301d2147429086c909ea01bc09487830e9e1024220412b906220ac3c28795025503a61778857124621d45028a71106220ac07a80e90f0a1e54529820d0dee1ec427a806f0257200422040b780ca01f44a08911067e02dc00580d3025624ec2948a4b105e1fac0a681ef09de0f6a095c38103ce0cfc08584fd0296049c09584151c9212140448236816f01f44a085eb12220cfc0ab869b129e1a5429480d30cd224ec1bb843f021613f405b4157905a1c9404bc2cf0bd62f82045c529135101f6488838504ee0b94030c6ad1c5e0f442f98288808b23bc030808b128201144888277079e08fc559404587b20b64022807d09da033444981cb157901f6022807d112603c40e585fc80fb25041a087030b66210c10c40459282147416c83d900aa01f402280cd0d56224c73284d080fb01f410c8703074d01f645987a50e7a2f3c03e8892811714bc2e0892310ea081404b82d90116029c3d1880905ae2f341f2819b0c1e) (ReplayFast.packedGroup 6 0x25345218b1f05da001c75c8065061a00ac3bf876f041e1bac197800b01a600b4026822d0726047436e839d0a3a34ca026c32f001605d408e402d804a00b2015c32f0016000c012838d071e034c015802d809a1b741bf8dcf054100ae197800b0022051c08e40018006001c1768943071e0e5c1cc8001129a00160c389090d4500061c6832f0016034c34482ed00060b4c674806500021b7452f837f028e38bc1e882f30022006a000c003000e0e5c176839912121a8c0c387810eee20240008005042e084408e400585da0e5c1cc89090d46061c3c087770f061f5c1698ce90df21bec387814b0ed228a400280ff00fe00b425c849904be179401585cf0c4d001637d8769145206343e2844704b500061cb83990d461cb417682d319d2018c0128001000a083c0c681f90245063613d82790bda1f120c3ca430ede36ac186414b85da018c29387f50bca189c2e785cd0b9600ac3b8877513161bf43954007865e002c0a587a312860e3c00380d28297253458f88b6800f0bb41698ce900ca009444280110892110c0038943065624241f2838d07261c3c3b4825b028e247c29485eb0d3627e401541478d121b741bf87dc81c3014402981fd10a1029e24c84af0aaa36fc0c34097871e0c82040c37b00c901c62f0807680070cbc005891710d2000c45f8081111a029c218827102ea24e40708065028e034c0388096828f1a2406f820706f600443f88b17031e087404681df0b6e124c0c5407185da0b6430f8a7d0f4617844a68070810322fc48b886902960202053c8bf0102029c1048a950395020645f8003065e002c49c8081035202ee33e8238814f22fc197800b014e1a24069886b0c01029e05d88bf065e002c48b88690396051c0538065000622fc2de82d9065e002c48b886904520d5454a87e901a607c42f080df040e0dec008818f0c06164c3f881df031a13ec32d8e7c817722fc001832f0016245c43486430c9615f40538065017606bc32d8659039608a41aa8a9501a607c406f837b031e180c3f881df1cfa06320e5c32f012e002a0d7c32f0c8622fc005891710d2051c04b40a7917e0cbc005891710d222cc3d180a71272020411c40bb865e002c04b8003065e05bc0d4857d0c96190c45f85bd05b2002c48b886906aa39143f480d3071a178406f837b0176106c3f8859f0ad906a600580811cd9000e45f832f0006020400589390cfa08e41978003010224e4032836306fe034c1778b77065e002c6fc8baf111a0e3c04bc86b11d1000e45f809710261eac3b385c107b209cc1088002831f07d41e6418d813e156423a418580c619c4177870482af03c407c815683032d8c03240bb8d120dac14a8291017606020b8c19500c9057e4b1809a829301b4021413d8cd60492097c51105c50496108821a815f14ec03240a585fa26da047c53900c90216176813d12e901761d2842e809b22442f582d3110a210401087a310120f7c1f2819b009a20c43c28a430ede26bc48486a3055a189a026c5eb096100864a6805c803f08442f582d30a521a6c57788310f461de401085c907bd00461828303002201343ed801f0f79013603c81e706ee0d0c3708124803f193418183050022017c17e87df0c8e013400f405f88221fc458b84fd099d013616c80790f3e101c22885290f461f944048bcd071a039200fc01106060c1403c82fd0fbe007436e801f0e1215e200fc0790dba16fa008c12f009a042417e8079015e00443708085011e029400f82eb0c960b4c08e821112fe1dec3c089630e02052402f8be6829301e43678af30cba196c0a4811b09c20c6c14f85bd049e23b208ec2d31162230c45f85eb0a52184c34d81ad03b6071c418820f0f561e14195876f1249023e0578085025e01e400886e1021201340af830305fa191c36d86030a6e0294169808f118622fc2f5852919ca1a6a047c2eb12fe1e0439286290c4e16e42de85e10b02023a052c90f11be047445a409d812e243a047c09d084e145c047409d8c9616542c880410bce06541ad818c811f192c2c8842714990216326808e80230424026807902be02bc097830305fa193432382eb0c960d1c36a8537010a02941b483770022023e27e870a8023042403c86d50022063428e809c802301e436b808f02e218cc008417180f210d42ac809e813b01e4084818d16ba151422a847d08ee09b4301806300f21ad41f382990139029604280790c8e0424026815f0daa180c05780630d6a04bc17e864d05d6192c1a3835b02c6059c04f8299086a0ac42a480110802023c0ca851d0bce11dc04ec4fb0cc216e40f784e70b2e046c104830d0ef61e0437e896312ce1c943d2882b14f6102c04e890f012e22d204ec06305a60f7c1f2819b03b6183c052829f11850216084804d025e01cc042817106b60654558809c82e30424026808500e604bc0c5818d06ee027604e80c508e612320afc18106ae057a057c079009a0424323837f015e30f436e80110d5a2d440c0815f86be36ca097c21d011a0dec026810903160d9414a81950a1e11f42888010824f023c56f404d809a0dfc09786471032004429d83d100c62a0a026c1e705fa04bc0f281df0212013446f890f116a01e40c0811d03ea049c0af411d842206b428e85291c22242a026c07903ca04bc0ef81bd05d606040268185024e07d415b82d308ea)) (q (ReplayFast.packedGroup 6 0x1fe370800a80fb1a1c00540798d0a002a03ac68900150046329819e801b003400840738606114a012c0250b19018621881ea80bf1944112404f83da0972026c65513350116328834a807b1a34068402b860606d2010c17500f1007e4358078802b13cc07b400f8af604ba003c3cf100900166b680788007000c4854001809e00040328005000e21c448f88ed11860b6445985c10f4e1c9431585e10002019445987a3129a1e844b182d905da074c0128063141e01d4104860a800f001c27d804f000201940028025001e002c00a8849116222dc1b7803d039e034c00186fd0d1212844ac870b05f2039c3de85f7060a05a442e401580020194297800709f6074c00283d905b222cc55e87a30f5213bc4b68e290fd6000c502869701ce053c25080d30cd217dc2a7870b05f2270459984128023041405e4001800e0094007800b009a24640268007004a003c00583d9000212b4085801101be081c015808300bd0046012800f0016001c02680110002008400280150ebe202402285bb003d011647688c3042212aa00fc2d30bd618aa00ac007004a003c000801f01c20b4c005804d002200844a6896d008a17ac34a863912fe22dc00a88b0808b00144768b1f118500863448020803f001c012800f00020134008800b0d1200143c4878d12c625344b687010e4a1e844a1801f11da230c10884ab004309c4684401f85a617ac34a863912fe18ac31388b70b760ab41d54001809a00140038025001e002c0018061003e22dc4618001109200843c4401f80060094007801f10e20114476406180221a241bd80df040e063c21281df043a02340848c9b0316065404f816700e6049c2a2400190920004458404d809e013406982ef00c2036c418878512fe29fc4584061800a230c002804d01a60bbc02788ed071e2f6a027c007004a003c435800a809b034c0038005004a003c005804d009e21ac476404f81a601340038025001e002c027800300c214a4525882f0fd634cc0e3882b0fa613bc2ae856510621eac41281850f2619c41778a71004617c407f829b0dce0f7c0fb8391014e1532030c86b10a1013e069804d000e0094007800b00c2209441887ab0f0a1d9c03e804f00a6212416c848080fb06143c9867105de025403e406189fa042c06986710d2a28142f0851d01da263439888d319d601844908a25174207b42d3842104c6185411d81df0682094c0a8816d134e03ea03ec007004a003c005886b116101360b7800700fe024c03e8003021621240268831050e281203ec52900fa292c538802300a607cc41280ff01de06143734093800a230a03fc38f05b22f343d087a30f4e258c4a687250ad21dfc11085c1064a180c31185e111ee16ba038c94d12da0c3434d820900e101f61768063012e2964525402d80c606ca003c025001e002c0038005112212f42e0824f0c72326200ac5bb0fd1001e0168003004a001444883d9063e17fc03e834706f6081c04980070056005203ec025000a2244442884101a60bbc338807d00fe209441887930f561e1404ac71f12120b245f4830f061a1bec6f9820d0ed2032c06783530b06096203fc02500fa001444880d30ce20bbc0168003110a21044a786970bc2147403f82090b5e0354671407f804a00b400288910ce21a5c2e082d905de2214420830d141e09fc3c08563016901f6012887a809b0bbc01287ab0f0a0b24187830d0e521d640178100805b009443d8025000a2244294800f0016221442082d900361e8c3f28809179a0f941c6819b0be2220434482d901c9006e4a68128800b0094007800b0cfa1b7400d8003000a210444280c310fe0bb401680010f12258c4a687a1030e24241958176805b16fc2d080d3169a0192002c025001e002c0ba81ef0b5a00b4012800f0016006c0ba86dd0b76212445b80030cfa22c41768351007a01942d082d300021e244b18a79129a1e841cc8004807b14ac75c8dcb050100b6012800f001605d40f785ad004a003c00586dd003605d4001867d005a1684169803c808b00044438b1e807b16ec012800f00161b7433e870911c22144277807d0fde204c3158cef0bc2180c26286aa805b0094007800b0dba02ec032401b804a003c00586dd0cfa006c09584d1005a16fc03286ab0af2034c28e80bb03a625ac45884890089006e012800f00161b7400d8d0f09ee00f200dc025001e002c00d86dd165e1d8c1ea84fd0711006e012800f0016006c16986dd0a3a150403281d315461ea43f5887b0af2011627e81ef1a3215aa00dc025001e002c00d84fd0dba15dc4b5804d165e12b433e86910e122fcc11c8b210ec5006e02682cb004a003c00586dd165e221406185c1003621fc0228762809b0094007800b0dba343c01e84fd018621fc38481408097020c3274025865e002c09a8025083201bc2e08df909ea2aea012c0250a3a0cbc00582bd0269009601289b5000500b6016832f0016134436e8d0e805b012c01680d300ca0cbc005804d0dba08e443d404d865e002c09a82d90599012e1be804b00361454207832f0dba002a025c53d0bf100b62fa85ab01f900ae10e804a800f0c1405c40018006001c17680010f421e8c3d48793129a1fac75c8a43163e1dbc186818700ca083c3a186eb0dee1d6c015877f005a068404a87f5045a0e4c699402d80021ea43f580030f46) (ReplayFast.packedGroup 6 0x57c0f78820804b003c2bd802503da012a012c00f004a020c43340258842098c15d823a8017039c036800300160aac0188107021e1f6a005c1ef00da000c005815f004a10642458cd0804b002c0368003094615f435281ef116a16f4073815f138222d444184f500de2eb4187400b80da000c073800b01be243c4818859004a171401480e9020e043c44187db011e10642dd88b509ea01bc22087c10f721e144b68b79004d023e44180df05d2027445a4029804a15ec03680030012039c0af80df005210a426184c9011e171c05081050fb6029446f89590dfa20ac06f890f0a5e058434b40a592d6120c07680788143039c01840958aea0ea2047c5bb01be243c29789a9116900a606f890f0b2e17842ee88b50aea22f44dd876a804b01b4001800901ce057c09d8ba1004a00a42ee859710a600c606f890f0a5e22d40458882805300940368003005200c408688828063037c0d3890e8053037c48785eb004a01b4001802902ca1f6a014c02500da000c00480df121e15f42ca88b50b720292012c06d000603a4083810f023a220c3ed8599116a00940bb400d811e1cc2005c8b501be243c2f4803108da16f4532869b10561e5416382db104a258c4188785016e00344168725139e20bc3f580a102be240c42c830d14a60c54178809511e200a433380750682002c441400d8b7a00340368003048a07bc22084f515fa220a05bc8b51206216446f82ed045207f43bf8959061a069406480d88063003406f890f0bd200c4238882d0d3500c645a85bd014200c406f890f0bd2118c0af806d0006147429a84d3099a24843988ceb0852020c09d85dd0056098c47886030ce2329a050c0df121e22d429680df121e16f44d4403181be243c0368003006222d42de80a101d2029629789a8814300c407388b50422220c18a80258f021c04012403181ce028404a897901be243c2f480310d35025645a85bd01be243c2f482eb0c720bbc17688f111be329c3018609014a044c03a80950cb61e3c19983350102186409881b9017205441b940a58c06182403a8095019d028607388b500da000c00480df121e118c0af890310b2171c235813b106220b441784a30f0a1c943f5895911be199c1a0830f12ea0c5444182f10d4a23c410a8643001716f42f4852d139e299431081ab012a0b6c301800b0f8e153c0e2856a8063037c296890e801b037c48785e9088a057c036800308321194234800d0ae218f431a803101ce00242cb88b5083a216c2ee84a30996143404780b7093a220c3278831021a1e146cd895911bd00c606f890f0bd2118c0af806d0006134c26784a3027600c434c88310f0a0c3410888b4806312940b7400d88ca106406f890f0bd2118c0af806d000600c444188b50b7a04d446f8341001a26a405084d3099e128c0a040a182be01b40018341001a037c48780e70012043413387db0142064c47880a505d1058606f890f0cd219c417c88f0826b037c48785e908ca22d409a869a828312d4215813a826b08a42de806302be01b4001882512c6259c14f85a9023610b44de403188d2119406f890f0bd211144818859026a03c4133803110621242018c0f10f0a1d343b68031061e05e40bd8847032e058209ac46501be243c2f48ddb0832057c036800302ee050409a817482ef057c036800309a6132c0738009021e159c0c941418832118c0af806d0006023c09d814102eb1284267416f885612d20a0c06d0006039c083810f028225d43ed8e0f11e10596082816480570204130802b02020dc20b2cd551105057e03684f70005027604e8b830049044e03a80950015037e0368112811707342fe407789ce06e406f406d916a057c0368165110501b60af88b500ee16f4256808b121e01b42c78aae82d703e44a9839b08f5057e256815f0b1e01b433288b5066e052c571816a82bf22d403b806312062164487816f11be0bb40af84ef0a5208a447386090cd61fdc2f485e313c20c2c70d84df04f9057e0b788df116a01dc42c8903121e08a4277815f053e046c5a081a50a5207bc00d875f0fca202413e85651982153c1d784e9194205aa0b7c90f10ae007c441416d82ce1cd44d98a7482cf13cc0378c7b154d052607b85c280ef05b42188149121e22d44818859003620240b3820900ee1784258885711060d0446f802d0b8208f4315416d886205240b6890e82cf10c40a4890f02ce05b642b814d1105059e0b688830862059a0b6c34111be05b437e882b0862052448782710a5212c45258697035a1784478866904da16bc0f682af0b4505b60b68a6f061a220c176834111bd05b62d98a6f02d713ec4414169866a136c0684167829209420b2c025042227f20b1c16f0a9505460b7816a80cb062c032414f832201920a5c38700c9051e0f0806481130224032408d811a01920a0c18300c904260848064821f043c032413583120192097c1e900c904ae0f3806482530ddc0324127870a0192081c10300c9041e083806481230244032411d8a7e0192085c54300c904060b3806481fb058c03240fb82fe019207bc16500c903b635a86e481cb1ad434740df8d6a156a06ac6b50c35002e36d800a81a31b5c00540cf8daa002a065c479001502f61e2800a81770f0c00540b98aae002a05ac5590015029e1dd800a812f0f0400540958796002a049c6df0015))) (q (q (ReplayFast.packedGroup 6 0x1e140418033005608742d785b7012a1474039402b801a2e6c3e0876700de170448b84310c2e006c10487f1049605cc06381b6803310c41388019060a0c0c20985b0803309c40158149007a0062015c43104e200ac345868d009e06fc2d8402b80561092067c5c1135102de17e83b502520602051c645095200ac1b0401b801a09c400d4029800e0334014811302e2040c00e82610b11024e02a8093024e373c06740958b2a164c20c85e1191902166458692803707b456140118b8213bc33588dd0a522d1404d801b005a20c43dc87e5101208840088a1d04e20cec1e3842d0c0638b467782c70289020e07088e9010a23ea039c101012a04bc0a380a901a1004e27380e30025003600680050005017628e80228093141c2888c48801b000c006843115d1003621880030146000c170805d10fe0bb4448866b001a178443d81250106141c28880d307aa1a34039400d80060b8402e889110fe0bb42d78209160609b421185af00920824218800305c201744488885108221fc0f687ed0f0e075412a82470cba0fdc1f7810701a600342b0405d800610c402e80a380fe1e1a02ec43100ba028c2f080dd0cd61a5441288310f0a03943c380b701a50396218827106ba2a1c45840dd8bc2230c06cc211059e03562e08d12816f10c40018271016e07541fb83ef04d61764175830516060d9c1048a62816f145c2f384231369028e02e843104e216bc1368049043e07ec0ff878703aa0c9432e84a11a1226c42ed80e501aa14342898731014602da02ec431000609c402e85070a22036403989b10d1a02640df872e81b3034c33b805d086209c406c88ed11860e9408740d98a36034c2f08063129e020c4128831105a214447088b10f2626cc3c287250b820a9c0d180d908dd01ce06e843104e20dd403985b1082600f40df40dd8852087404c4083886209c44a7835d1049017621882710b5e0b8c136820903da1cbc21185a3010610b43c381d50cba037468489b101a604d402e88ec826b1af401181071ab5037606e80e3060a33ac27280d30a3a14240b18023092a0176461805d0981047611086ba81b31db462f80d88233024c01c40038002000a08ac2111a2d044e0948101029d01e603c8ba080db1c8c036822300d104360868236821f18441ae84f500de17ea086c0890a15023614b8291011a09843de409f882a0a4a032c0cd028e04bc20a80a9013e07d40328292821723a4002887e821324e40028890819f1abc05780ce820b02bc1ea400b8016230a003c0911a4e001a023cceb008e353206fcb2700ef01dc27140bf89ea01ac0eb8bdf0569002e2a380df0d0202fc005834881fb01ac0eb814317961102068c09f03ea0da2021c8c311620cfc021407d80fa02e4068406581f60da2013c0cd071a029c04b802707da034c28d8089129e0f8441881530f0a2c7403240ed868621ea055c38d004e1dfc3cb80ab02b9012e0a3804a811f01d404740eb85ea0e8c11540e982521e3a073c075014e04a404780d107fe0ff40d88118817f135405f40df82961ab43e186ae801300246088170819f38bc63c407b80ea01ea065c05711d9032602b88e8817f14541a440bd80ea00aa040c0a702520daa017c081005e02fc5794057819a0cfc02b40b79aae1392017c08902e2019408080f70a8a11fc01780b6814b13c405240bb825603341fd841501fa0da4130828300ca053c0848103093d02de130849e814b01bc0b389f701d60362050c07f019a04ac1a1840507fe02f420a409d87b20e3411b80ab022a070a015c303005502560808009029e02a41458368811f029c067408782ae306203dc0a701a101b6391883f023e382a02bc3bf028e04bc20a8500809704bc04f4031812e033a017c08708fa11cc5808296805302340848170800f001c044808d0152167400e830501ee20a2013c0bd0176027a012c09701a1003e1378537078d002e093810b0d650026044814e800701b4001800b001e00940048098804b003c0af806d02ea000a007c00f0016037c487815f00da000c13884291742128c35280270e62009407385e1061e1bf44158a4f129e01f447884171339009e007806d00062e84005827109461a9421484310832037c487851d0a1a267420b807111e21ee44048023041216bc2f088b50b8201ec315842d048a10ea007c00b00da000c173800f0852009c25f864f05d61474005843101be243c0388029019617541fc82090b5d00a63f287891b36237c28e800b02be10c4173845f08aa037c487806d120621641e38221040607f43ed811b018e0c1427288f10a9e008c5388163041200bc2b285c709ea083c3934027801610c4173806d000600942ea83c71a1223d406e82030fb50096005806d000616bc00488f4801f1a2c2eb807911e20bbc06f890f0016057c03680030b5e082400483f90a3a2482005c0df121e057c0368003001600940078669124201e428e8b4503de20944d982c0804b002c0af80df121e01b4001802509a6133c65d851d094604ec23e85910b7222d44d4859902f90096005815f00da000c5d081ef0e621424668400f83de003c005815f00da000c25084e7099e219c07184291b36015a007c01f116a16f446f8095116a237c114813708be002c06f890f02be01b4001890310b2177400780250c9a33ac28e80270fb605840168696804f) (ReplayFast.packedGroup 6 0x3e433b816d019a13d401a85fd13c206f42a7804d0b8a01041de83f10219010600081ef07f6161420a864d026613aa01ac00105de03e4031851d0a3e00d419681bd009615cc5dc8aa705320b6c39b86a3129a0bec6f98310800f0004066833f0072390417e83b5016e001c30c8b5f0092027a01fc001006e00f419f84f50b76010c02d80cd131201bc01f80f90a52384c2fe80d3037a0bf41da8584807f000402d866b067e1824031891710d200fc06982ef194e178c02389671366017c1db86c104ea1134027830a807f033417e83b5016e14942c28045101d00f601c803d127203cc00080f9007223b4176891f10e213d403188c300de321c11489f71a3a08541068121023e1bac378874502b6256457a877b0dfa075c113871a807b000427a85bb0c12018c3358043007e01bc01e80410fa214a447389e10bc60134028805310a20bb468e404d800213d43048e1b02d6202467740418002010c01e866b09ea16ec48b886911d2093417687f7023e010439a875d0ef6084c18e803307d100f6000866b09ea16ec30480f9122e21a4474824d05da1fdc090803d0ae6178c119804c807f000433584f50c12018c4588849116e22fc07c852911ce27842f185530aa21c6402c830b007e1d04116879080b3075c03581e2808b141c0324037800207bc01b833f0089011e3bd882514a60834023404f83ae23e4576404792ea35cc6ae88f90899011666884a109ee075403b80df0a26011c24d4037800207bc01b40398dc600e2020c001045218241768967008215cc0264043800219ac24e85e905650106000855f00c600ec70d8215166900f608f806301ea04e401d87350eba1f8c1cf806c8077000430489671366017c1db883e806f128427b80df13d900ae08b8000804f0454461402386720bfc1c1401d8002025c00e4021800208a44b18122803b01d4074401b8bd6329a00cc0010c120b3c314401784220f8a008c001045216f44b3896f0abe2f1c022400f8002025c078852f0ba229c439b87e501a600dc20180750236153c50d877307ee0092004c0010cd6002419380d3071a02ea006c98910f50026643800180060034000802100aa10c413884870dc60cfc3308039016213b42da86c3091a10b426b81bf0032072435280091b0614ac18787830fae12ec20c8099002e07fc2098307001e010401d8b4906f2143c1b480a907da0fac0624009800210c402a86e3016200342da8487067e1b0c0df8127015e1aba000c0030862000419f866709f610c4000833f0cce13b4609807f062e00240068d830022006c4488ae30085006e2958d69018220ac10487d3013210647064011801200346c18939111a22fc005c52f0115000600d8011003a00240068d830a56000416f88908003006c21880010015004600d800d00121b0c2168027002222444618b9b17962afa008c43100360f640088022804f00240068939111a22fc29781cd0d7d002e03f866109da2d4c42b887e8013002c2188003067e199c27d8003001610c4609833f0cce0c5c006827100120074013889100860844167824101aa10b42f0805908aa2932013c52910ae033c43d401d801a24e444688bf0bd60362004c003001610c4609833f0cce13b403f8317019a002401580d305de009c33b8891008603e42e0806f007a08240f6821d062200743c0811d155500f603785c101f2018c04c85af0832178407e844117461edc3e087b9058e26cc38389530a0604fc1eb83c8804f10c4609833f0cce033401580d305de13b403f80630a5219ac013820903da08745028d990c0e209441788410fda1e4c4d987eb04ea1d5c0d18aa1013900ae218833f0cce304c13883b50a4a286c26e8058804f10c4609807f0cd614a419f866709da02642d784190bc21a4c41587d31c1a03e443d85c1004d002600180cd001610c4609800d067e24e445f85c1004e08240f6821d0fe20c04098875707e6286c11b80d301120174004402788620cfc33384ed001a09c404c85af00c216dc20c85e1085a02dc21b80d312fa1ee2005c0030016006e1a1814c8017000c218800d003601fc33086630d8610b426c807b01a6146c0058019004e224412088c2804f000c42b8671024a03b200cc00d111a090445f400b8006006c03f84310cc2003436184d900f6034c21680630032008c438891f11da224400580f90b822e6c05f87b70f82258c3838a910149008e03f84310cc2003436184d900f6146c069866309da018c13885290ce20e84011860701de03e407f8071041221fc07687890fca16dc055807c80330034001801b00fe1b0c21684310cc609c449c888d117e2e6c3e08785003208742d785b70bc2009c03e4019801a000c30b8019041211ba00dc00d003600ac00088910d86230c216824080030004218801190ae21fc4428841002221ea015c00d11d224e4176813d117d006e00680030d8610b4015801b112221fc442884110f61704294866b09de04440698019043a02642d784190bc2021421b401b801a1b0c21680f9003621c448f88ed118617045cd80bf0f6e1f0411387070149006e00180f90cd60e840698019043a026464285ae8033033421880190036141c04882dd04da019407b8477029d00ae00680030d8610b4066843104e2245c4748939111a22fc33585c109ea01bc5cd87b70f82258c3c989b30626)) (q (ReplayFast.packedGroup 5 0x34a41618a1d002a1574107819d12490046000800500fe2ac400485bb000e0034015887f10ae23a2004c001000a01fc02b80a1023216ec0318009118622440658871123e13d403782ed0452001c49c80f913ee347410a820d0242047c37580110df60b1c5548d150ebd00461098a9d00d10026008800500fe015c050800700120066442884110fe2234000852909de08a41768063013600b420684b305ee357406b80208013000400280a100fe015c00380110b76215c48b88690192006406980010452018c004877b0f021bf44b187011056312c5548d7308d6357442a4009800208a41768033061a1db40048df3104a20c44b1876700d203aa00cc001000a028403f8057000e03340538075017a023c03d859b016a02041b48415060a10043f880fb043a0a3a008c00500fe015c050887b10ae001c45f4009861a1db46b9846b1aba083441f40078002001403f81ef09ee334425082650172004c03c877c800b001c00f8005000e0d0c00481990002182447684fb11860b3c008880719dd002600080050bd60acc6d44005800e007c0008007007204dc0048005021221c447684ef0a5613ec461801104521d743bd87cf0fc6201c13e881b0aca33042a986a2800b001c00480050002018c3048d69104a26cc6dd8553105a1c94418878512ce258c07085bb0032102c22b862919820b6c3514019866222fa004c001000e0d0c01c8005026e04ac00488c3021223b427784fb190e004406987cf017602a4014838d005e14741ee832680130064000866b0c120334003812b000a00e41a1813700c607bc004810b10a2238474584ef11ce13ec02189e10bc6153c70d84e919de04b440384151366307a00cc0010cd6001c30480cd068600e4002806303de22fc4588849116e2ac427d84ef0a52239c410811113c21784069854f0176138c1f880a3043a0232003c0010c1216ec003801b00322244061887b10fe0b3c1088229037633ba00cc007006e006416f823f117d006600085bb003600d401388c30ec2202c00c40358002015437181270d5a1abc6e78e2f0bc202bc4c088130ece04541a4401b80021824335801a800f00042dd8609006e018c1ec8039000e22144208891111a19ac02184ef0a52239c4f085e310f6154c2a88e1b0e321b246778755100e2024408895312da1fac2ae8d69143a00ec6f981dd00ce107c07f80ad0de5001e01c8037007e24e416f8001006e00e401f893901f2247c438803d067e16ec3048063019a015c461800701a619dc01a898102b232d4409838d0a9e1c1c52b8040806b000403780f909ea16ec01a852708ce055464a84ba806b00042f080630c12) (q (ReplayFast.packedGroup 4 0x1403f8007067e002c0048ab113b2000402a8db711210006000800500fe332c04b833f004a00c40b484db0045001e000800b0012001403f8ab1000e360c00685bb00222244007887e8023002c002807f1562001c0068009179e08fc39b8119129a23b475c8938801f04641768229002d00360008009000a01fc55880071b0621ec42488b7116222fc0e684f505da14ac75c8783081a2bfc57a87d7093212ec219860480170004004852f000a01fc558800b067e332c4ec84ed1b0600340078841111a02cc29187e5101230e450e8565198207041c5400f800a01fc004800b199613b4007400d90f622fc64880b30fc9002e002807f156200240038d83001a002c00c4009800a01fc5588011002a0024002807f07b2004c19f801d13b2034c177860d04220b3c60b8115010e24e2009c011000a01fc009889100aa049c0498b491b9e38bc0824013800200440048015059e001403f85bb03de13d403781150ebe1d943b0894d0e9e202c2208419003601d404780e70c06166c31280810bc2192c32680130cbe164200dc009150e034a00ac00500fe230c02a81270d5e373c71780af06910046004800500fe2ac4008833f199600744ec84ed01a6036c4188785150e00042f585bb01b620b439282d5105e1fac41587d30ce221ec45f85291b32) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h48 h50 h56 h58 h64 h84 h90 h100 h107 h114 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),Z1656,(R Z2803 u120 120)⟩,⟨⟨Z267,Z3944,Z267,Z267⟩,Z1103,(R u101 Z1941 101),(R u121 Z3137 121)⟩,⟨⟨Z462,Z4064,Z462,Z462⟩,(R u121 Z1277 121),(R u37 Z2278 37),Z3335⟩,⟨Z682,Z1540,(R u121 Z2529 121),Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,(R Z1737 u50 50),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,⟨⟨(R u71 Z328 71),Z3967,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1139 7),(R u121 (R u107 Z2093 107) 121),Z3188⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,(R Z1363 u28 28),(R u48 Z2332 48),Z3397⟩,⟨(R u7 Z719 7),Z1564,Z2613,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,Z974,(R (R u36 Z1844 36) u40 40),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z367 71),(R Z3994 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,Z2150,(R Z3232 u64 64)⟩,⟨⟨(R Z571 u28 28),Z4167,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u124 Z1430 124),Z2374,Z3443⟩,⟨(R u48 Z762 48),Z1586,(R u56 (R u36 Z2666 36) 56),Z3660⟩⟩,⟨⟨⟨Z152,Z3914,Z152,Z152⟩,Z1054,(R u101 (R Z1904 u69 69) 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z424 65),Z4036,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1222,(R u107 Z2214 107),(R u124 Z3297 124)⟩,⟨(R Z625 u5 5),Z1487,(R u48 Z2442 48),Z3510⟩,⟨Z787,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2753,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3827,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,(R u37 (R u1 Z1666 1) 37),(R u56 Z2811 56)⟩,⟨⟨Z287,Z3949,Z287,Z287⟩,Z1109,(R u37 (R u7 Z1973 7) 37),(R u121 Z3144 121)⟩,⟨⟨Z477,Z4069,Z477,Z477⟩,(R u26 Z1296 26),(R u101 Z2304 101),Z3341⟩,⟨Z697,(R Z1547 u90 90),(R u114 Z2573 114),Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,Z926,(R u114 Z1758 114),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3975,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),(R u121 (R u107 Z2106 107) 121),Z3204⟩,⟨⟨(R u107 Z523 107),Z4115,(R u107 Z523 107),(R u107 Z523 107)⟩,Z1369,(R u48 Z2341 48),Z3415⟩,⟨(R u7 Z725 7),Z1569,Z2618,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3899 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z992 u28 28),(R u37 Z1883 37),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z389 1),Z4001,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u56 Z1191 56),Z2161,(R Z3236 u64 64)⟩,⟨Z594,Z1461,(R Z2378 u112 112),Z3452⟩,⟨Z769,Z1591,(R u37 Z2710 37),Z3670⟩⟩,⟨⟨⟨Z158,Z3921,Z158,Z158⟩,Z1064,(R u37 Z1912 37),Z3105⟩,⟨⟨(R u26 Z443 26),Z4041,(R u26 Z443 26),(R u26 Z443 26)⟩,(R (R Z1234 u84 84) u120 120),(R (R u107 Z2221 107) u123 123),Z3318⟩,⟨Z644,Z1494,(R (R u48 Z2458 48) u64 64),Z3519⟩,⟨Z798,Z1636,(R u56 Z2767 56),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z875 26),(R u101 (R u65 Z1692 65) 101),Z2843⟩,⟨⟨Z293,Z3958,Z293,Z293⟩,Z1124,(R u101 (R u71 Z1999 71) 101),Z3158⟩,⟨⟨(R Z487 u90 90),Z4078,(R Z487 u90 90),(R Z487 u90 90)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u101 Z2313 101),Z3380⟩,⟨Z702,Z1555,(R (R u114 Z2588 114) u122 122),Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,(R Z1814 u100 100),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z340 7),(R Z3982 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),Z2135,(R Z3209 u122 122)⟩,⟨⟨(R u107 Z535 107),Z4129,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1379,Z2346,Z3428⟩,⟨(R u71 Z740 71),Z1578,(R Z2642 u123 123),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,(R u101 Z1890 101),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z398 1),Z4006,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1196,(R Z2168 u122 122),Z3247⟩,⟨Z598,(R Z1471 u30 30),(R u48 Z2385 48),Z3467⟩,⟨(R u48 Z773 48),Z1597,(R u37 Z2719 37),Z3708⟩⟩,⟨⟨⟨Z162,Z3935,Z162,Z162⟩,(R Z1075 u69 69),(R Z1931 u40 40),(R u57 Z3112 57)⟩,⟨⟨(R u26 Z452 26),Z4050,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u57 (R u26 Z1244 26) 57),(R u48 Z2236 48),Z3323⟩,⟨Z653,Z1498,Z2488,Z3527⟩,⟨Z811,Z1641,(R Z2778 u50 50),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z887 u50 50),Z1712,(R Z2855 u120 120)⟩,⟨⟨(R u71 Z319 71),Z3963,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1129,(R u57 Z2070 57),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z492 u90 90),Z4086,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1352,(R u101 Z2322 101),Z3386⟩,⟨(R u7 Z710 7),Z1559,(R (R u114 Z2593 114) u122 122),Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z966 u84 84),(R (R u36 Z1840 36) u40 40),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z362 71),(R Z3986 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R Z2142 u58 58),Z3228⟩,⟨⟨Z547,Z4138,Z547,Z547⟩,(R Z1392 u123 123),Z2362,Z3434⟩,⟨(R u71 Z749 71),Z1582,Z2647,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),(R u101 Z1896 101),(R u124 Z3095 124)⟩,⟨⟨(R u65 Z415 65),Z4015,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u56 Z1200 56),(R u107 Z2201 107),(R Z3262 u123 123)⟩,⟨Z609,Z1475,(R u107 Z2427 107),Z3491⟩,⟨(R u48 Z777 48),Z1606,(R u101 Z2736 101),Z3715⟩⟩,⟨⟨⟨Z261,Z3939,Z261,Z261⟩,(R Z1097 u30 30),(R u101 Z1937 101),(R u57 Z3123 57)⟩,⟨⟨(R u26 Z456 26),Z4055,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u57 Z1251 57),(R u107 Z2253 107),Z3328⟩,⟨(R Z677 u30 30),Z1530,(R u121 (R u114 Z2516 114) 121),Z3534⟩,⟨(R u1 Z823 1),Z1651,(R u114 Z2796 114),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z851 65),Z1657,Z2806⟩,⟨⟨(R Z269 u5 5),Z3945,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1105,Z1957,(R u121 Z3138 121)⟩,⟨⟨Z467,Z4065,Z467,Z467⟩,(R u121 Z1279 121),(R u37 Z2285 37),Z3336⟩,⟨Z685,Z1541,(R u121 Z2532 121),Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,Z919,(R u114 Z1755 114),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 Z330 71),Z3969,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1141 7),(R u121 Z2096 121),Z3193⟩,⟨⟨(R Z515 u43 43),Z4101,(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1364 u28 28),Z2335,Z3401⟩,⟨(R u7 Z720 7),Z1565,Z2614,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,Z976,(R u37 Z1874 37),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z368 71),(R Z3997 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1186 56),Z2152,(R Z3233 u64 64)⟩,⟨(R Z572 u28 28),(R u124 Z1439 124),Z2375,Z3445⟩,⟨Z764,Z1588,(R u124 (R u114 Z2675 114) 124),Z3661⟩⟩,⟨⟨⟨Z155,Z3918,Z155,Z155⟩,Z1056,Z1905,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z427 65),Z4037,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1230 u84 84) u120 120),(R (R u107 Z2217 107) u123 123),(R u124 Z3303 124)⟩,⟨Z628,Z1488,(R u48 Z2448 48),Z3512⟩,⟨Z790,(R (R Z1631 u28 28) u64 64),(R u56 Z2755 56),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,Z865,(R u37 (R u1 Z1672 1) 37),(R u56 Z2813 56)⟩,⟨⟨Z288,Z3950,Z288,Z288⟩,Z1112,(R u37 (R u7 Z1974 7) 37),(R u121 Z3149 121)⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,(R (R (R u26 Z1309 26) u28 28) u30 30),(R u101 Z2307 101),Z3353⟩,⟨Z699,(R Z1552 u90 90),(R u114 Z2579 114),Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,Z932,(R Z1760 u100 100),(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩,⟨⟨Z334,Z3978,Z334,Z334⟩,(R u7 Z1148 7),(R u121 Z2109 121),(R Z3205 u122 122)⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,Z1370,(R u48 Z2342 48),Z3424⟩,⟨Z728,Z1571,Z2619,Z3619⟩⟩,⟨⟨⟨Z87,(R Z3900 u84 84),Z87,Z87⟩,(R Z994 u28 28),(R u37 Z1885 37),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z392 1),Z4002,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1193,(R Z2164 u122 122),Z3237⟩,⟨Z595,(R Z1468 u30 30),(R Z2379 u112 112),Z3456⟩,⟨Z770,Z1592,(R u37 Z2712 37),Z3675⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3922,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1067,(R u37 Z1913 37),(R u57 Z3106 57)⟩,⟨⟨Z444,Z4045,Z444,Z444⟩,Z1235,(R (R u107 Z2222 107) u123 123),Z3319⟩,⟨(R Z647 u69 69),Z1495,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3521⟩,⟨Z801,Z1637,(R u56 Z2768 56),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,Z876,(R u101 (R u65 Z1698 65) 101),Z2845⟩,⟨⟨(R u7 Z304 7),Z3959,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1126,(R u101 (R u71 Z2000 71) 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z489 u90 90),Z4082,(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),(R u101 Z2316 101),Z3382⟩,⟨Z703,Z1556,(R (R u114 Z2589 114) u122 122),Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,Z958,(R u36 Z1822 36),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z342 7),(R Z3983 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),(R Z2138 u58 58),(R Z3210 u122 122)⟩,⟨⟨(R u107 Z538 107),Z4130,(R u107 Z538 107),(R u107 Z538 107)⟩,(R Z1389 u123 123),Z2348,Z3430⟩,⟨(R u71 Z742 71),Z1579,(R Z2644 u123 123),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1025,(R u101 Z1891 101),(R u57 Z3012 57)⟩,⟨⟨(R u1 Z402 1),Z4007,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u56 Z1197 56),(R Z2169 u122 122),(R Z3258 u123 123)⟩,⟨Z599,(R Z1472 u30 30),(R u48 Z2392 48),Z3469⟩,⟨(R u48 Z774 48),Z1598,Z2722,Z3710⟩⟩,⟨⟨⟨Z178,Z3936,Z178,Z178⟩,Z1076,(R u101 Z1933 101),(R u57 Z3116 57)⟩,⟨⟨Z453,Z4051,Z453,Z453⟩,(R u57 (R u26 Z1245 26) 57),(R u36 Z2238 36),Z3325⟩,⟨Z654,Z1499,(R u57 Z2499 57),Z3528⟩,⟨(R u1 Z814 1),Z1642,(R u114 Z2784 114),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3852,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u114 Z897 114),(R u36 Z1723 36),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z320 71),Z3964,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),(R u57 Z2074 57),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z493,Z4093,Z493,Z493⟩,Z1358,Z2325,Z3388⟩,⟨(R u7 Z713 7),Z1560,Z2594,Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z968 u84 84),(R (R u36 Z1841 36) u40 40),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z363 71),(R Z3988 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),(R Z2143 u58 58),Z3229⟩,⟨⟨Z551,Z4139,Z551,Z551⟩,(R Z1393 u123 123),Z2365,Z3436⟩,⟨(R u71 Z751 71),Z1583,(R u56 (R u36 Z2653 36) 56),Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1049 u5 5),(R u101 Z1898 101),(R u124 Z3096 124)⟩,⟨⟨(R u65 Z418 65),Z4016,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u56 Z1201 56),(R u107 Z2203 107),(R Z3263 u123 123)⟩,⟨(R Z620 u5 5),Z1479,(R Z2432 u112 112),Z3500⟩,⟨(R u48 Z778 48),Z1614,(R u101 Z2740 101),Z3733⟩⟩,⟨⟨⟨Z263,(R Z3940 u84 84),Z263,Z263⟩,(R Z1098 u30 30),(R u101 Z1938 101),(R u57 Z3124 57)⟩,⟨⟨(R u26 Z457 26),Z4056,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u57 Z1254 57),(R u124 (R u107 Z2259 107) 124),Z3331⟩,⟨(R Z678 u30 30),Z1534,(R u121 (R u114 Z2519 114) 121),Z3563⟩,⟨(R u65 Z840 65),Z1653,(R u114 Z2797 114),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z854 65),Z1658,(R u56 Z2807 56)⟩,⟨⟨Z284,Z3946,Z284,Z284⟩,Z1107,Z1958,(R u121 Z3142 121)⟩,⟨⟨Z470,Z4066,Z470,Z470⟩,(R u121 Z1280 121),(R u37 Z2291 37),Z3337⟩,⟨Z694,Z1542,(R u114 Z2568 114),Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,Z1756,(R u56 (R Z2882 u40 40) 56)⟩,⟨⟨(R u71 Z331 71),Z3970,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1143 7),(R u121 Z2100 121),Z3198⟩,⟨⟨(R Z519 u43 43),Z4102,(R Z519 u43 43),(R Z519 u43 43)⟩,(R Z1365 u28 28),Z2339,Z3408⟩,⟨(R u7 Z722 7),Z1566,Z2615,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,(R u37 Z1875 37),(R u121 Z2940 121)⟩,⟨⟨Z386,(R Z3998 u84 84),Z386,Z386⟩,Z1187,Z2154,(R Z3234 u64 64)⟩,⟨Z575,(R (R Z1441 u84 84) u90 90),(R Z2376 u112 112),Z3446⟩,⟨(R u48 Z765 48),Z1589,Z2700,Z3663⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3919,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1058,(R u37 Z1910 37),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z436,Z4039,Z436,Z436⟩,(R (R Z1231 u84 84) u120 120),(R (R u107 Z2219 107) u123 123),(R (R Z3314 u112 112) u120 120)⟩,⟨Z631,Z1490,(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3514⟩,⟨Z795,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2757 56),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z866 26),(R u37 (R u1 Z1677 1) 37),(R u56 Z2815 56)⟩,⟨⟨Z290,Z3951,Z290,Z290⟩,Z1121,(R u101 (R u71 Z1988 71) 101),(R u121 Z3150 121)⟩,⟨⟨Z481,Z4074,Z481,Z481⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u101 Z2310 101),Z3372⟩,⟨Z700,Z1553,(R u114 Z2580 114),Z3577⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,Z935,Z1765,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z336 7),Z3979,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1149 7),Z2117,(R Z3206 u122 122)⟩,⟨⟨(R u107 Z526 107),Z4123,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1373,(R u48 Z2343 48),Z3425⟩,⟨(R u71 Z736 71),Z1572,Z2630,Z3620⟩⟩,⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R Z995 u28 28),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z395 1),Z4003,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1194,(R Z2166 u122 122),Z3240⟩,⟨Z596,(R Z1469 u30 30),(R Z2381 u112 112),Z3458⟩,⟨(R u48 Z771 48),Z1594,(R u37 Z2714 37),Z3701⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3929,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1070 u69 69),(R u37 Z1914 37),(R u57 Z3110 57)⟩,⟨⟨(R u26 Z446 26),Z4048,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u57 (R u26 Z1239 26) 57),Z2223,Z3321⟩,⟨(R Z651 u69 69),Z1496,(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3522⟩,⟨(R Z806 u112 112),Z1638,(R u56 Z2769 56),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z878 26),(R u101 (R u65 Z1703 65) 101),Z2847⟩,⟨⟨(R u7 Z314 7),(R Z3960 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1127,(R (R (R Z2058 u100 100) u112 112) u120 120),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z490 u90 90),Z4083,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u101 Z2317 101),Z3384⟩,⟨Z704,Z1557,(R (R u114 Z2591 114) u122 122),Z3591⟩⟩,⟨⟨⟨Z61,Z3881,Z61,Z61⟩,Z961,(R u36 Z1827 36),(R u57 Z2923 57)⟩,⟨⟨(R Z360 u40 40),(R Z3984 u84 84),(R Z360 u40 40),(R Z360 u40 40)⟩,(R u71 Z1169 71),(R Z2140 u58 58),Z3211⟩,⟨⟨Z540,Z4131,Z540,Z540⟩,(R Z1390 u123 123),Z2349,Z3432⟩,⟨(R u71 Z745 71),Z1580,(R Z2645 u123 123),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1028,(R u101 Z1892 101),(R u57 Z3014 57)⟩,⟨⟨(R u1 Z405 1),Z4008,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u56 Z1198 56),(R u107 Z2197 107),(R Z3259 u123 123)⟩,⟨Z602,Z1473,(R Z2408 u43 43),Z3470⟩,⟨Z775,Z1600,(R u101 Z2729 101),Z3712⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3937,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1077,(R u101 Z1934 101),(R u57 Z3117 57)⟩,⟨⟨(R u26 Z454 26),Z4052,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u57 Z1248 57),(R u48 (R u36 Z2241 36) 48),Z3326⟩,⟨Z665,Z1528,(R u57 Z2503 57),Z3530⟩,⟨(R u1 Z817 1),Z1644,(R u114 Z2786 114),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u114 Z909 114),(R u36 Z1725 36),(R u56 Z2860 56)⟩,⟨⟨(R u71 Z321 71),Z3965,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),(R u57 Z2083 57),Z3186⟩,⟨⟨Z494,Z4094,Z494,Z494⟩,Z1359,Z2329,Z3390⟩,⟨(R u7 Z714 7),Z1562,Z2606,Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u36 Z1842 36),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z365 71),(R Z3989 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1175 71),Z2145,Z3230⟩,⟨⟨(R Z569 u28 28),Z4160,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1426,Z2372,Z3437⟩,⟨Z758,Z1584,(R u56 Z2654 56),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3912,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,(R u101 Z1899 101),(R u124 Z3097 124)⟩,⟨⟨(R u65 Z421 65),Z4034,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u56 Z1202 56),(R u107 Z2205 107),(R u124 Z3291 124)⟩,⟨(R Z621 u5 5),Z1484,(R u48 Z2436 48),Z3508⟩,⟨Z779,(R (R Z1627 u28 28) u30 30),(R u101 Z2742 101),Z3754⟩⟩,⟨⟨⟨Z264,Z3941,Z264,Z264⟩,(R Z1100 u30 30),(R u101 Z1939 101),(R u121 Z3132 121)⟩,⟨⟨(R u26 Z459 26),Z4060,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u121 Z1274 121),(R u124 Z2265 124),Z3333⟩,⟨Z679,Z1535,(R u121 (R u114 Z2523 114) 121),Z3564⟩,⟨(R u65 Z843 65),Z1654,(R u114 Z2798 114),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R u1 Z17 1),(R u1 Z17 1)⟩,Z859,Z1659,(R u56 Z2808 56)⟩,⟨⟨Z285,Z3947,Z285,Z285⟩,Z1108,(R u37 (R u7 Z1971 7) 37),(R u121 Z3143 121)⟩,⟨⟨Z473,Z4068,Z473,Z473⟩,(R Z1282 u90 90),Z2299,Z3339⟩,⟨Z696,Z1546,(R u114 Z2570 114),Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R u114 Z1757 114),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨⟨(R u71 Z332 71),Z3971,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1145 7),(R u121 (R u107 Z2102 107) 121),Z3199⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,(R Z1366 u28 28),(R u48 Z2340 48),Z3412⟩,⟨(R u7 Z723 7),Z1568,Z2616,Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z991 u28 28),(R u37 Z1876 37),(R u121 Z2941 121)⟩,⟨⟨Z387,Z4000,Z387,Z387⟩,(R u56 Z1189 56),Z2158,(R Z3235 u64 64)⟩,⟨Z579,Z1447,(R Z2377 u112 112),Z3449⟩,⟨(R u48 Z768 48),Z1590,(R u37 Z2703 37),Z3665⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3920,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1060,(R u37 Z1911 37),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z440,Z4040,Z440,Z440⟩,(R (R Z1233 u84 84) u120 120),(R (R u107 Z2220 107) u123 123),Z3317⟩,⟨Z635,Z1493,(R u48 (R Z2457 u40 40) 48),Z3515⟩,⟨Z796,Z1633,Z2762,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z869 26),(R u37 (R u1 Z1678 1) 37),Z2832⟩,⟨⟨Z291,Z3955,Z291,Z291⟩,Z1123,(R u101 (R u71 Z1997 71) 101),Z3155⟩,⟨⟨Z484,Z4077,Z484,Z484⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u101 Z2311 101),Z3373⟩,⟨Z701,Z1554,(R u114 Z2583 114),Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,Z940,(R Z1791 u43 43),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z339 7),(R Z3980 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),Z2124,(R Z3207 u122 122)⟩,⟨⟨(R u107 Z529 107),Z4128,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1375,(R u48 Z2345 48),Z3427⟩,⟨(R u71 Z739 71),Z1577,(R Z2641 u123 123),Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3902,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z996 u28 28),(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u1 Z396 1),Z4004,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u56 Z1195 56),(R Z2167 u122 122),Z3245⟩,⟨Z597,(R Z1470 u30 30),Z2382,Z3463⟩,⟨Z772,Z1595,(R u37 Z2716 37),Z3707⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3930,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1072 u69 69),(R u37 Z1915 37),(R u57 Z3111 57)⟩,⟨⟨(R u26 Z450 26),Z4049,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u57 (R u26 Z1242 26) 57),(R u48 (R u36 Z2234 36) 48),Z3322⟩,⟨Z652,Z1497,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3524⟩,⟨(R Z808 u112 112),Z1639,Z2773,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z881 26),(R u101 (R u65 Z1704 65) 101),Z2850⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3961,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1128,Z2064,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z491 u90 90),Z4085,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1341,(R u101 Z2320 101),Z3385⟩,⟨(R u7 Z707 7),Z1558,(R (R u114 Z2592 114) u122 122),Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z964 u84 84),(R (R u36 Z1839 36) u40 40),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z361 71),(R Z3985 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1171 71),(R Z2141 u58 58),Z3225⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,(R Z1391 u123 123),Z2361,Z3433⟩,⟨(R u71 Z746 71),Z1581,(R Z2646 u123 123),Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,(R u101 Z1895 101),(R (R Z3024 u43 43) u60 60)⟩,⟨⟨Z410,Z4012,Z410,Z410⟩,Z1199,(R u107 Z2198 107),(R Z3260 u123 123)⟩,⟨Z605,Z1474,(R u107 Z2420 107),Z3488⟩,⟨(R u48 Z776 48),Z1604,(R u101 Z2734 101),Z3713⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3938,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1095,(R u101 Z1936 101),(R u57 Z3118 57)⟩,⟨⟨Z455,Z4054,Z455,Z455⟩,(R u57 Z1250 57),(R u124 (R u107 Z2252 107) 124),Z3327⟩,⟨(R Z675 u30 30),Z1529,(R Z2511 u50 50),Z3531⟩,⟨(R u1 Z821 1),Z1645,Z2788,Z3789⟩⟩⟩,⟨⟨⟨⟨Z35,Z3861,Z35,Z35⟩,(R (R Z911 u84 84) u90 90),(R u36 Z1727 36),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z327 71),Z3966,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1137 7),(R Z2086 u43 43),Z3187⟩,⟨⟨Z496,Z4099,Z496,Z496⟩,(R Z1362 u28 28),(R u48 Z2330 48),Z3395⟩,⟨(R u7 Z716 7),Z1563,Z2607,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,Z973,(R (R u36 Z1843 36) u40 40),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z366 71),(R Z3990 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,Z2148,Z3231⟩,⟨⟨(R Z570 u28 28),Z4161,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u124 Z1427 124),Z2373,Z3439⟩,⟨Z761,Z1585,(R u36 Z2657 36),Z3658⟩⟩,⟨⟨⟨Z141,Z3913,Z141,Z141⟩,Z1053,(R u101 Z1901 101),(R u124 Z3098 124)⟩,⟨⟨(R u65 Z422 65),Z4035,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1210,(R u107 Z2207 107),Z3294⟩,⟨(R Z623 u5 5),Z1485,(R u48 Z2439 48),Z3509⟩,⟨Z785,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2748,Z3756⟩⟩,⟨⟨⟨Z266,Z3943,Z266,Z266⟩,(R Z1102 u30 30),(R u101 Z1940 101),(R u121 Z3136 121)⟩,⟨⟨(R u26 Z460 26),Z4063,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u121 Z1276 121),Z2276,Z3334⟩,⟨Z680,Z1536,(R u121 Z2525 121),Z3566⟩,⟨(R u65 Z845 65),Z1655,Z2799,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
