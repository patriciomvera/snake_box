import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2480439 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (lf 1335331) (lf 46734143692805) (lf 486445941139456068)) (node (node (lf 918828892453707908) (lf 94568469331996) (lf 918828892453707908) (lf 918828892453707908)) (lf 127555161342116) (lf 5436448837) (lf 59930162339885)) (node (node (lf 83418980840614172431630340) (lf 116561118134336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 16174686383) (lf 121510599237843) (lf 1126035161941164210)) (node (node (lf 846764701413228684) (lf 139652339056726) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115557138589) (lf 12839352759550854397980) (lf 3178765))) (node (node (node (lf 2483101701) (lf 10470088732) (lf 2483101701) (lf 2483101701)) (lf 55528357404707) (lf 7822338331541218279556) (lf 1892455)) (node (node (lf 2214731785) (lf 98967589650476) (lf 2214731785) (lf 2214731785)) (lf 128654538793122) (lf 15906480269) (lf 130307497500845)) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 119311441649815) (lf 16980599003)) (node (lf 3468267126628559306774) (lf 8523358271) (lf 69825498701915) (lf 3178785))) (node (node (node (lf 188423) (lf 1695879) (lf 188423) (lf 188423)) (lf 12148056197) (lf 44535120437257) (lf 9076870067985174806694)) (node (node (lf 14027202705) (lf 105565196386356) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486564) (lf 12396644407632502259728) (lf 140203907735727)) (node (node (lf 119307817394327) (lf 125357748158536) (lf 119307817394327) (lf 119307817394327)) (lf 103915996995749) (lf 123709622493337) (lf 69826371108926)) (node (lf 53330676293663) (lf 140200686117039) (lf 8265145767599913156766) (lf 3244337))) (node (node (node (lf 10268844169) (lf 17046757502) (lf 10268844169) (lf 10268844169)) (lf 12282355879) (lf 8560262138234951729288) (lf 1080992019110461640)) (node (node (lf 46730922074131) (lf 109963377180726) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 102157552558725185994768402) (lf 1007699)) (node (node (lf 119857371906203) (lf 2064463) (lf 119857371906203) (lf 119857371906203)) (lf 135802505322663) (lf 14832853203) (lf 139654084690112)) (node (lf 123705863954585) (lf 12953460897) (lf 8302034753247350751392) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (lf 2886000675) (lf 97926090784102505085681668) (lf 486445941139210276)) (node (node (lf 1187975) (lf 10469531676) (lf 1187975) (lf 1187975)) (lf 127555161325704) (lf 6241755205) (lf 132507057873069)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (lf 16174686381) (lf 120960776315090) (lf 16577781975)) (node (node (lf 990895282853224588) (lf 16913268832) (lf 990895282853224588) (lf 990895282853224588)) (lf 139101174472861) (lf 139103053766813) (lf 3244303))) (node (node (node (lf 4630683653) (lf 12080701492) (lf 4630683653) (lf 4630683653)) (lf 55528357404677) (lf 1630279) (lf 495453140528414790)) (node (node (lf 5436088337) (lf 13087637548) (lf 5436088337) (lf 5436088337)) (lf 59926672416811) (lf 778319) (lf 9298226494919463764140)) (node (node (lf 118209782210711) (lf 15435874371) (lf 118209782210711) (lf 118209782210711)) (lf 12148170915) (lf 8191327264458147414166) (lf 16980598973)) (node (lf 14966595743) (lf 69823350956079) (lf 69825498701855) (lf 3227941))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (lf 125906229502117) (lf 468418346611163144) (lf 7047274569)) (node (node (lf 1812111379) (lf 13893009460) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 132505178546321) (lf 8855513644349823500462)) (node (node (lf 118757994471574) (lf 14227767375) (lf 118757994471574) (lf 118757994471574)) (lf 103366241173668) (lf 1008925627905638552) (lf 17114833137)) (node (lf 53328528777233) (lf 1144019871287591070) (lf 53332690051105) (lf 3178821))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875364007) (lf 12175328519692063703106) (lf 7449960547)) (node (node (lf 15944596496389) (lf 117659958689846) (lf 15944596496389) (lf 15944596496389)) (lf 11745452199) (lf 14698602707) (lf 679987)) (node (node (lf 18143888187405) (lf 117661971955796) (lf 18143888187405) (lf 18143888187405)) (lf 1107989974220161174) (lf 14698569883) (lf 3195139)) (node (lf 106113677893777) (lf 581699) (lf 6778806307) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (lf 11476967587) (lf 125907840344261) (lf 130307766132933)) (node (node (lf 1433735) (lf 116558702215196) (lf 1433735) (lf 1433735)) (lf 7181017131) (lf 14027432133) (lf 139104396091621)) (node (node (lf 47832447049751) (lf 13422362691) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827497320592) (lf 1761367) (lf 2056315)) (node (node (lf 4228128799) (lf 139653278580836) (lf 4228128799) (lf 4228128799)) (lf 139100905906333) (lf 139103322218653) (lf 3178773))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 11074084997) (lf 11074084997)) (lf 11611185315) (lf 98531217821735768159698950) (lf 128108608413863)) (node (node (lf 10805715085) (lf 116559775957036) (lf 10805715085) (lf 10805715085)) (lf 59926672416805) (lf 1827023) (lf 69826438291503)) (node (node (lf 1253401) (lf 2064451) (lf 1253401) (lf 1253401)) (lf 819754100241744018) (lf 9076798001593970114710) (lf 1139548160517701820)) (node (lf 12819095703) (lf 8523341879) (lf 105784551419033653416149022) (lf 3227943))) (node (node (node (lf 40133852209157) (lf 15301927012) (lf 40133852209157) (lf 40133852209157)) (lf 1368103) (lf 128107668906181) (lf 15638257893)) (node (node (lf 3422740499) (lf 125356405981236) (lf 3422740499) (lf 3422740499)) (lf 4228259887) (lf 8855446076609906966672) (lf 16175194321)) (node (node (lf 1269787) (lf 15033172047) (lf 1269787) (lf 1269787)) (lf 34088551858214) (lf 6376104027) (lf 17114734785)) (node (lf 53330676293657) (lf 4362584096) (lf 53332622934048) (lf 3260743))) (node (node (node (lf 9887797112474236461060) (lf 10201194520) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15637733541) (lf 1925325) (lf 16040960235)) (node (node (lf 46730922074117) (lf 16107618358) (lf 46730922074117) (lf 46730922074117)) (lf 16040583343) (lf 1744981) (lf 2023635)) (node (node (lf 414348759850500108) (lf 16107864148) (lf 414348759850500108) (lf 414348759850500108)) (lf 8254906395) (lf 53332555817045) (lf 3285391)) (node (lf 123705863905425) (lf 1630403) (lf 15504023779) (lf 3244381)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 12013854883) (lf 125908377247941) (lf 1062977070778040484)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 95669055742114) (lf 15906480325) (lf 139104396091565)) (node (node (lf 87421443301523) (lf 14227767363) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 51682885648406) (lf 1007723)) (node (node (lf 6375596059) (lf 2064624) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 139103053652125) (lf 3227927))) (node (node (node (lf 13221798021) (lf 13422362631) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 8486466157489704943750) (lf 9076870068535266394278)) (node (node (lf 11879456905) (lf 16107536428) (lf 11879456905) (lf 11879456905)) (lf 486415151055323148) (lf 53331750395921) (lf 140203907735787)) (node (node (lf 13745371906056) (lf 13893173320) (lf 13745371906056) (lf 13745371906056)) (lf 3557179412) (lf 123709622509769) (lf 69826438225983)) (node (lf 1318945) (lf 69823216672799) (lf 123710025162911) (lf 3195179))) (node (node (node (lf 9731907717) (lf 1966215) (lf 9731907717) (lf 9731907717)) (lf 10846928735012479320070) (lf 128107668906121) (lf 132506789388489)) (node (node (lf 12013723795) (lf 139650057355316) (lf 12013723795) (lf 12013723795)) (lf 7449468971) (lf 5704933395) (lf 16175145169)) (node (node (lf 87421711769747) (lf 15435874383) (lf 87421711769747) (lf 87421711769747)) (lf 279253416822489110) (lf 8255168603) (lf 16980385985)) (node (lf 88521357631641) (lf 12953575613) (lf 123709890961569) (lf 3244363))) (node (node (node (lf 95118293049477) (lf 126454038577176) (lf 95118293049477) (lf 95118293049477)) (lf 11879620745) (lf 1925315) (lf 16040943787)) (node (node (lf 46732801187861) (lf 13087801408) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605713) (lf 50583239802900) (lf 2056371)) (node (node (lf 121508719730843) (lf 125358687682646) (lf 121508719730843) (lf 121508719730843)) (lf 67074370387994) (lf 53332555767837) (lf 3178761)) (node (lf 8265006124671624773784) (lf 46734412161093) (lf 15504007331) (lf 3244383))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 286725) (lf 286725)) (lf 2617548835) (lf 55530236715013) (lf 486445941139456036)) (node (node (lf 253969) (lf 98966515908636) (lf 253969) (lf 253969)) (lf 1044931881714614408) (lf 6241787981) (lf 1639370194860736556)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 119311307530437) (lf 17114783975)) (node (node (lf 990879889489084556) (lf 125359358771296) (lf 990879889489084556) (lf 990879889489084556)) (lf 139101174472885) (lf 123709890978005) (lf 3195149))) (node (node (node (lf 4630585349) (lf 11543085063) (lf 4630585349) (lf 4630585349)) (lf 55528894275619) (lf 8412634141899923931268) (lf 61029942616103)) (node (node (lf 3288473609) (lf 100067101294636) (lf 3288473609) (lf 3288473609)) (lf 1417261) (lf 1695823) (lf 139104127393965)) (node (node (lf 118209782161559) (lf 15033983072) (lf 118209782161559) (lf 118209782161559)) (lf 417827) (lf 135804653068487) (lf 17114816747)) (node (lf 10805829787) (lf 35738356211759) (lf 53332690034719) (lf 3244321))) (node (node (node (lf 319495) (lf 14227767303) (lf 319495) (lf 319495)) (lf 15369412773) (lf 468418346611163204) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 123709085556937) (lf 140203773485287)) (node (node (lf 119307280507017) (lf 16107765832) (lf 119307280507017) (lf 119307280507017)) (lf 103366241173668) (lf 119311307448473) (lf 17114718399)) (node (lf 35736342732825) (lf 140200686117023) (lf 9371954918371161129118) (lf 3260721))) (node (node (node (lf 110511187435657) (lf 85772107743256) (lf 110511187435657) (lf 110511187435657)) (lf 15503581351) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 29139004465171) (lf 12214460470) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 14430150867) (lf 1007667)) (node (node (lf 119857371898002) (lf 2064591) (lf 119857371898002) (lf 119857371898002)) (lf 135801968320663) (lf 14832853147) (lf 138554573062336)) (node (lf 88521223381137) (lf 869299194305052832) (lf 1859683) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 3422871587) (lf 97926681079912863791333380) (lf 130307766132963)) (node (node (lf 1302673) (lf 13087506460) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 7315497029) (lf 139104127639781)) (node (node (lf 47830836387863) (lf 16107700288) (lf 47830836387863) (lf 47830836387863)) (lf 12953460881) (lf 118761551708356) (lf 16577781943)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (lf 103915996946589) (lf 123709890928845) (lf 3260687))) (node (node (node (lf 4630814725) (lf 12214255623) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 56630687899719) (lf 495453140528414758)) (node (node (lf 5436219409) (lf 109962706092076) (lf 5436219409) (lf 5436219409)) (lf 24741897609229) (lf 909391) (lf 1957999)) (node (node (lf 6715326495144419672198) (lf 15436636262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170899) (lf 9076798002144061571222) (lf 139105067180253)) (node (lf 10671579287) (lf 69823350956063) (lf 69825364451415) (lf 3260709))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (lf 125905692565637) (lf 468418346611146760) (lf 7047258185)) (node (node (lf 3422724115) (lf 116560312827956) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 132506252353681) (lf 9372026984762365821102)) (node (node (lf 118757524684936) (lf 14228774996) (lf 118757524684936) (lf 118757524684936)) (lf 12617949348) (lf 1008925627905540248) (lf 17114833121)) (node (lf 53330676293661) (lf 1581121) (lf 53332689952801) (lf 3227973))) (node (node (node (lf 24740957921293) (lf 105563317338136) (lf 24740957921293) (lf 24740957921293)) (lf 8486322024707295297670) (lf 1695949) (lf 8255299691)) (node (node (lf 29139004497941) (lf 123157516910646) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 14430134419) (lf 67076786634802)) (node (node (lf 51129505521685) (lf 123159530176596) (lf 51129505521685) (lf 51129505521685)) (lf 1107986125593821334) (lf 16846119067) (lf 3227907)) (node (lf 123705863938193) (lf 680003) (lf 7181492323) (lf 3293523)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (lf 12013838499) (lf 125908377215173) (lf 128108474179749)) (node (node (lf 1433759) (lf 117658213859356) (lf 1433759) (lf 1433759)) (lf 7181000739) (lf 14832771277) (lf 132507057823949)) (node (node (lf 84022336846697872777953286) (lf 13423370312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1466419) (lf 52232641470487) (lf 8523833451)) (node (node (lf 6375612447) (lf 16108011622) (lf 6375612447) (lf 6375612447)) (lf 864795044384964764) (lf 139103053717709) (lf 3195157))) (node (node (node (lf 13221568645) (lf 1597447) (lf 13221568645) (lf 13221568645)) (lf 12148056227) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 11879456909) (lf 117659287601196) (lf 11879456909) (lf 11879456909)) (lf 59926672416781) (lf 1958095) (lf 13503516619794991923246)) (node (node (lf 18143619768341) (lf 2064579) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 123709622509781) (lf 2089087)) (node (lf 14966579351) (lf 8523341871) (lf 105785658223678075989245982) (lf 3260711))) (node (node (node (lf 40133852274697) (lf 15435874311) (lf 40133852274697) (lf 40133852274697)) (lf 30239724199971) (lf 119310502109321) (lf 132506789404873)) (node (node (lf 5570224147) (lf 126455917625396) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 1728595) (lf 16175194289)) (node (node (lf 1946378259) (lf 15034081376) (lf 1946378259) (lf 1946378259)) (lf 34088551858198) (lf 6241869907) (lf 17114603713)) (node (lf 53330676293649) (lf 35738289045536) (lf 53332622835744) (lf 3342663))) (node (node (node (lf 86321394720901) (lf 116558433779736) (lf 86321394720901) (lf 86321394720901)) (lf 11879637129) (lf 1794255) (lf 15906726115)) (node (node (lf 46732801155093) (lf 16912924726) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 46734814781461) (lf 2023603)) (node (node (lf 414348759850450956) (lf 16913170516) (lf 414348759850450956) (lf 414348759850450956)) (lf 34088216248346) (lf 53332555816989) (lf 3293443)) (node (lf 123708011454617) (lf 1728707) (lf 15772459235) (lf 3277149)))) (node (node (node (node (lf 873787397950718084) (lf 10200743943) (lf 873787397950718084) (lf 873787397950718084)) (lf 8338730055520019054755) (lf 125907840311429) (lf 1044961022799544484)) (node (node (lf 2214731789) (lf 16107405340) (lf 2214731789) (lf 2214731789)) (lf 1053937981860438178) (lf 13758931085) (lf 132507057627309)) (node (node (lf 100615582834835) (lf 14228676692) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 47834259308566) (lf 1007707)) (node (node (lf 4228112407) (lf 17047617662) (lf 4228112407) (lf 4228112407)) (lf 4362592311) (lf 9298167940976811278492) (lf 3277079))) (node (node (node (lf 882795696314450053) (lf 13422878792) (lf 882795696314450053) (lf 882795696314450053)) (lf 12148121765) (lf 1646665) (lf 8781695141208057757862)) (node (node (lf 14026940553) (lf 16912842796) (lf 14026940553) (lf 14026940553)) (lf 103915460059301) (lf 53331750363153) (lf 132507192090799)) (node (node (lf 17593863946248) (lf 116561655005256) (lf 17593863946248) (lf 17593863946248)) (lf 29140413874196) (lf 123709622509721) (lf 69827176546398)) (node (lf 35736342749213) (lf 106115691372719) (lf 140202699612375) (lf 3244331))) (node (node (node (lf 10268778629) (lf 2064391) (lf 10268778629) (lf 10268778629)) (lf 10847144907794593103878) (lf 8560262142083443769540) (lf 16175145189)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 6107619411) (lf 16175145137)) (node (node (lf 120407194837147) (lf 15436734566) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841239) (lf 6376087579) (lf 16175079617)) (node (lf 106113677910173) (lf 12953575601) (lf 15101305041) (lf 3260747))) (node (node (node (lf 112711552966797) (lf 16107372568) (lf 112711552966797) (lf 112711552966797)) (lf 15637815461) (lf 1925339) (lf 9224444023324234498218)) (node (node (lf 46732801122309) (lf 109964048269376) (lf 46732801122309) (lf 46732801122309)) (lf 1369121227842879504) (lf 46734747664404) (lf 1859795)) (node (node (lf 121506840682637) (lf 126458199326806) (lf 121506840682637) (lf 121506840682637)) (lf 67073565081626) (lf 53332555702301) (lf 3211529)) (node (lf 8265006124671624773776) (lf 55530505183301) (lf 15772442787) (lf 3277151))))) (node (node (node (node (node (lf 286739) (lf 3244397) (lf 286739) (lf 286739)) (lf 2885984291) (lf 55531042086981) (lf 468429893160960036)) (node (node (lf 385055) (lf 100066027552796) (lf 385055) (lf 385055)) (lf 127554490237064) (lf 7315529805) (lf 132507057873125)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 12953460909) (lf 121510599237829) (lf 17114783959)) (node (node (lf 990895282853224602) (lf 126458870415456) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115557073053) (lf 139103053766869) (lf 3162383))) (node (node (node (lf 2483134469) (lf 11543830572) (lf 2483134469) (lf 2483134469)) (lf 29140078338053) (lf 8412670170696942895236) (lf 61029808365607)) (node (node (lf 5435957257) (lf 105564659515436) (lf 5435957257) (lf 5435957257)) (lf 26941055131685) (lf 663631) (lf 8855504637150434525356)) (node (node (lf 100615985488019) (lf 15301640259) (lf 100615985488019) (lf 100615985488019)) (lf 417811) (lf 135804116066455) (lf 17114816731)) (node (lf 10805829783) (lf 35738356211743) (lf 69825498701911) (lf 3277089))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (lf 15369281669) (lf 360328107062231048) (lf 7047274597)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 8707709976289488486540) (lf 132506252353737) (lf 140203773452463)) (node (node (lf 119307817394313) (lf 16913072200) (lf 119307817394313) (lf 119307817394313)) (lf 12617949362) (lf 123709622395033) (lf 17114587327)) (node (lf 53328528777241) (lf 140200551833775) (lf 1843297) (lf 3326257))) (node (node (node (lf 13490069641) (lf 94568200896536) (lf 13490069641) (lf 13490069641)) (lf 15503646887) (lf 8560262142083443753096) (lf 7449976939)) (node (node (lf 46731190509587) (lf 13893025846) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 14698586323) (lf 811091)) (node (node (lf 1286173) (lf 17046683727) (lf 1286173) (lf 1286173)) (lf 855784546461073558) (lf 16846151899) (lf 3162371)) (node (lf 106113677893785) (lf 1597507) (lf 6913040483) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (lf 6644097059) (lf 97926681115943859833552900) (lf 130307497681093)) (node (node (lf 1433745) (lf 109961632350236) (lf 1433745) (lf 1433745)) (lf 3154485291) (lf 7315628109) (lf 130307900350637)) (node (node (lf 47832447000599) (lf 16913006656) (lf 47832447000599) (lf 47832447000599)) (lf 16174817457) (lf 120960574963908) (lf 16577650871)) (node (node (lf 2214846491) (lf 16107995236) (lf 2214846491) (lf 2214846491)) (lf 139100905971885) (lf 139103322218709) (lf 3293455))) (node (node (node (lf 2508919334607006007301) (lf 12214919222) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10773132750418740527108) (lf 98530627489893313900199942) (lf 468430992672604198)) (node (node (lf 2951695242168969035784) (lf 11543371820) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 59926403964965) (lf 1712335) (lf 69826438324327)) (node (node (lf 7895918115861830975622) (lf 1966147) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388643) (lf 9076770979996205891734) (lf 16980484285)) (node (lf 12819095707) (lf 4228309039) (lf 52232909938719) (lf 3309861))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 125906229436549) (lf 119310502125705) (lf 132506789404901)) (node (node (lf 5570207763) (lf 117659824472116) (lf 5570207763) (lf 5570207763)) (lf 3288719403) (lf 8855446076609906966728) (lf 132507192107185)) (node (node (lf 972865490711134344) (lf 14362001487) (lf 972865490711134344) (lf 972865490711134344)) (lf 1499191) (lf 1008925627771322520) (lf 17114833089)) (node (lf 35736342700049) (lf 35738356162593) (lf 53332555735073) (lf 3211591))) (node (node (node (lf 24740957888517) (lf 10201096216) (lf 24740957888517) (lf 24740957888517)) (lf 11879637157) (lf 1679555) (lf 7449960491)) (node (node (lf 46731190542357) (lf 125356540198966) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 14698569875) (lf 2056439)) (node (node (lf 144131132739452940) (lf 125358553464916) (lf 144131132739452940) (lf 144131132739452940)) (lf 1107989974220062870) (lf 9224371956933029675162) (lf 3252619)) (node (lf 123708011454621) (lf 811075) (lf 6913024035) (lf 3178845)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 15235063971) (lf 117111478853765) (lf 130307497435301)) (node (node (lf 1695919) (lf 123155772080156) (lf 1695919) (lf 1695919)) (lf 10994736874783114616866) (lf 14027432077) (lf 132507057823917)) (node (node (lf 84023517438318590189256710) (lf 1695811) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691421747) (lf 52232641372183) (lf 8523833435)) (node (node (lf 2080595991) (lf 16913317990) (lf 2080595991) (lf 2080595991)) (lf 1135012671898615964) (lf 121510330736797) (lf 3326229))) (node (node (node (lf 11074117765) (lf 1105987) (lf 11074117765) (lf 11074117765)) (lf 15369281699) (lf 7896134315035445444742) (lf 135805189808295)) (node (node (lf 14026940557) (lf 123156845821996) (lf 14026940557) (lf 14026940557)) (lf 59926403915789) (lf 1712209) (lf 13503584176538449985582)) (node (node (lf 13745439023113) (lf 17046683715) (lf 13745439023113) (lf 13745439023113)) (lf 29140480991253) (lf 119311441764553) (lf 69827243663455)) (node (lf 14966841503) (lf 8523341855) (lf 123710025195735) (lf 3309863))) (node (node (node (lf 9739988966106397196292) (lf 15436144742) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 56628540137507) (lf 128106595131529) (lf 16175145191)) (node (node (lf 5570256915) (lf 16107601972) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 5839167571) (lf 16175177961)) (node (node (lf 6107144219) (lf 15301640271) (lf 6107144219) (lf 6107144219)) (lf 30239925518358) (lf 8255152219) (lf 16980517089)) (node (lf 87045020344130017658339344) (lf 35738289045536) (lf 53332488618016) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (lf 15637815463) (lf 1925327) (lf 15906726059)) (node (node (lf 29139004465157) (lf 139650191573046) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 51132995510293) (lf 2056419)) (node (node (lf 103914654638235) (lf 139652204838996) (lf 103914654638235) (lf 103914654638235)) (lf 67074370453546) (lf 51133398294557) (lf 3326211)) (node (lf 7084274890716363292816) (lf 1859779) (lf 15369789603) (lf 3162463)))) (node (node (node (node (lf 1089541) (lf 10201653272) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 125908377182341) (lf 1062975421309026468)) (node (node (lf 3288473613) (lf 16912711708) (lf 3288473613) (lf 3288473613)) (lf 128654538801323) (lf 15906611405) (lf 139104127590605)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 450611) (lf 51682885550102) (lf 17114833147)) (node (node (lf 6375596055) (lf 17047715966) (lf 6375596055) (lf 6375596055)) (lf 4362592303) (lf 1826911) (lf 3195163))) (node (node (node (lf 1105927) (lf 1695751) (lf 1105927) (lf 1105927)) (lf 11611185285) (lf 44535120453701) (lf 9076843046387410583718)) (node (node (lf 11879587985) (lf 139649520484396) (lf 11879587985) (lf 11879587985)) (lf 130304812916909) (lf 12396576851988690042896) (lf 140203907735783)) (node (node (lf 17593863929864) (lf 117661166649416) (lf 17593863929864) (lf 17593863929864)) (lf 29140413874196) (lf 119311441666201) (lf 69827176546366)) (node (lf 35736342749209) (lf 106115691372703) (lf 140202699612319) (lf 3309867))) (node (node (node (lf 110511187370117) (lf 2064519) (lf 110511187370117) (lf 110511187370117)) (lf 12282290339) (lf 7969930299079227113608) (lf 15638241481)) (node (node (lf 945853788618670227) (lf 12214362166) (lf 945853788618670227) (lf 945853788618670227)) (lf 7449468967) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 120407060603027) (lf 1966159) (lf 120407060603027) (lf 120407060603027)) (lf 100617327796375) (lf 4501428942933745877018) (lf 139654890127584)) (node (lf 123705863954589) (lf 12953575585) (lf 15101272273) (lf 3293515))) (node (node (node (lf 918820095555379332) (lf 16912678936) (lf 918820095555379332) (lf 918820095555379332)) (lf 15637717129) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 83417800140907063963435012) (lf 12885549120) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702701) (lf 414377900465750036) (lf 1859763)) (node (node (lf 121508719763613) (lf 16107880534) (lf 121508719763613) (lf 121508719763613)) (lf 549473242755448858) (lf 51132995575837) (lf 3227913)) (node (lf 8265006124671624741008) (lf 42336097181701) (lf 8634112179769926238370) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3422855203) (lf 55531042021381) (lf 486444291670442020)) (node (node (lf 9961593105864873607174) (lf 105563585773596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127555161342088) (lf 5436448781) (lf 139104396091627)) (node (node (lf 47830433718291) (lf 125357211287616) (lf 47830433718291) (lf 47830433718291)) (lf 11879686289) (lf 990910679573217476) (lf 17114783927)) (node (node (lf 990895282651873420) (lf 16107962464) (lf 990895282651873420) (lf 990895282651873420)) (lf 139101174472877) (lf 121510733455517) (lf 3211535))) (node (node (node (lf 2483200005) (lf 12080021511) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 8412670172895966150788) (lf 61029808136231)) (node (node (lf 3288604689) (lf 11543273516) (lf 3288604689) (lf 3288604689)) (lf 26941055131661) (lf 647239) (lf 9298240007368015970476)) (node (node (lf 118209782145171) (lf 15302418532) (lf 118209782145171) (lf 118209782145171)) (lf 12282405043) (lf 9076798002144061571270) (lf 16980599021)) (node (lf 12819112095) (lf 69823350956087) (lf 53332690001951) (lf 3178789))) (node (node (node (lf 1122439) (lf 14362001415) (lf 1122439) (lf 1122439)) (lf 99517413499013) (lf 468414498119122952) (lf 57731273498697)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 8707709974640019669132) (lf 123709085524113) (lf 9372026984762366017742)) (node (node (lf 87971199107208) (lf 139651399532616) (lf 87971199107208) (lf 87971199107208)) (lf 12148162724) (lf 1008925627905638600) (lf 9408965512754617893054)) (node (lf 35736342732817) (lf 140200551833759) (lf 53332690051153) (lf 3350935))) (node (node (node (lf 13490135177) (lf 98966247473176) (lf 13490135177) (lf 13490135177)) (lf 127005875298467) (lf 876635) (lf 8255283307)) (node (node (lf 46732801122323) (lf 116560447045686) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 14295916691) (lf 811059)) (node (node (lf 18143888236565) (lf 17047347326) (lf 18143888236565) (lf 18143888236565)) (lf 1107989974220161190) (lf 14967070875) (lf 3187075)) (node (lf 123705863938201) (lf 565315) (lf 7181475939) (lf 3227987)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 11208532131) (lf 117111747322053) (lf 125909316706469)) (node (node (lf 1302663) (lf 13892812828) (lf 1302663) (lf 1302663)) (lf 3020251171) (lf 3984911095072614285324) (lf 139104127639725)) (node (node (lf 47832446984211) (lf 139650862661696) (lf 47832446984211) (lf 47832446984211)) (lf 16174686353) (lf 120960776315076) (lf 1144050110474928310)) (node (node (lf 2214846487) (lf 16913301604) (lf 2214846487) (lf 2214846487)) (lf 139100905971869) (lf 123709890928797) (lf 3326223))) (node (node (node (lf 9463472261) (lf 12885426183) (lf 9463472261) (lf 9463472261)) (lf 10773348923200854310916) (lf 98531217785703672605851654) (lf 495453140528185382)) (node (node (lf 9731940489) (lf 13892943916) (lf 9731940489) (lf 9731940489)) (lf 26941055082509) (lf 1695943) (lf 69826438324271)) (node (node (lf 7896026205551422750854) (lf 1966275) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388627) (lf 9076798002144061472918) (lf 16980353213)) (node (lf 14966579355) (lf 4228309023) (lf 69825364418591) (lf 3211559))) (node (node (node (lf 1122313) (lf 15301640199) (lf 1122313) (lf 1122313)) (lf 8412526040113556504708) (lf 119311039013061) (lf 128108608659657)) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 8265082710607389065360) (lf 16175194345)) (node (node (lf 118757994471560) (lf 14362992726) (lf 118757994471560) (lf 118757994471560)) (lf 30239992635415) (lf 1794139) (lf 17114734817)) (node (lf 53328528744465) (lf 4362584112) (lf 53332622934096) (lf 3227975))) (node (node (node (lf 42334217805837) (lf 13087473688) (lf 42334217805837) (lf 42334217805837)) (lf 11208532105) (lf 1794253) (lf 4501501009324950700074)) (node (node (lf 29138736029701) (lf 126456051843126) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 8043744303020015894674) (lf 2023651)) (node (node (lf 414348759850500116) (lf 126458065109076) (lf 414348759850500116) (lf 414348759850500116)) (lf 9076653868811560468630) (lf 1810525) (lf 3260675)) (node (lf 106113677861009) (lf 1614019) (lf 106993846205060452603936802) (lf 3195229)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 125907571875973) (lf 1062977070778040516)) (node (node (lf 927837191354318982) (lf 125354795368476) (lf 927837191354318982) (lf 927837191354318982)) (lf 96218878664867) (lf 14832738501) (lf 139104396091597)) (node (node (lf 84023517546408279781031942) (lf 1695939) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 434227) (lf 51682885648454) (lf 1040507)) (node (node (lf 4228112411) (lf 139653412798566) (lf 4228112411) (lf 4228112411)) (lf 1135011022027194524) (lf 139103053717661) (lf 3211543))) (node (node (node (lf 13221601413) (lf 1597575) (lf 13221601413) (lf 13221601413)) (lf 99517413499043) (lf 8486430125394151096454) (lf 9076870068535266394310)) (node (node (lf 10805715081) (lf 125355869110316) (lf 10805715081) (lf 10805715081)) (lf 486415151055323172) (lf 53331750395977) (lf 132507192090855)) (node (node (lf 17593863946260) (lf 17047249022) (lf 17593863946260) (lf 17593863946260)) (lf 3557179428) (lf 119311441764505) (lf 69827243663423)) (node (lf 8191210140627843104918) (lf 69823216672815) (lf 140202833862871) (lf 3326247))) (node (node (node (lf 9740205138888510980100) (lf 1966087) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 56628540203047) (lf 128107668971721) (lf 15638257865)) (node (node (lf 10403111059) (lf 16912908340) (lf 10403111059) (lf 10403111059)) (lf 4228243499) (lf 6107603027) (lf 16175177905)) (node (node (lf 10404368998033204142098) (lf 15302516836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34088551759894) (lf 6376087635) (lf 16980517057)) (node (lf 87046200935750735069642768) (lf 4362469408) (lf 123710025212065) (lf 3195211))) (node (node (node (lf 112711552868493) (lf 123155503644696) (lf 112711552868493) (lf 112711552868493)) (lf 15637733513) (lf 1794243) (lf 16040943843)) (node (node (lf 46731190509573) (lf 12885450816) (lf 46731190509573) (lf 46731190509573)) (lf 35737416622125) (lf 50583239802948) (lf 2056403)) (node (node (lf 103914386186381) (lf 123159664394326) (lf 103914386186381) (lf 103914386186381)) (lf 67074370453530) (lf 53332555767885) (lf 3350935)) (node (lf 8264866511433774596240) (lf 1613893) (lf 15772475619) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 10469212167) (lf 1409359877) (lf 1409359877)) (lf 29140078338083) (lf 8412670172896167502018) (lf 1062977070777794724)) (node (node (lf 5435957261) (lf 139648446742556) (lf 5435957261) (lf 5435957261)) (lf 128654404575394) (lf 14832738445) (lf 139104127590573)) (node (node (lf 100615985504407) (lf 14362894422) (lf 100615985504407) (lf 100615985504407)) (lf 3691405347) (lf 135804653084887) (lf 16980599019)) (node (lf 6375858207) (lf 4362592287) (lf 53332690034775) (lf 3244315))) (node (node (node (lf 73735) (lf 1105999) (lf 73735) (lf 73735)) (lf 15369347237) (lf 40136939708425) (lf 9076870068535266164902)) (node (node (lf 14027071633) (lf 100067638165556) (lf 14027071633) (lf 14027071633)) (lf 6936768500368374268044) (lf 12396644407632502292496) (lf 132507192058031)) (node (node (lf 88520954929289) (lf 123158724870216) (lf 88520954929289) (lf 88520954929289)) (lf 3557064724) (lf 123709622493385) (lf 69827176415294)) (node (lf 53328528793625) (lf 140200686117047) (lf 140202699579551) (lf 3178801))) (node (node (node (lf 13490004101) (lf 17046683655) (lf 13490004101) (lf 13490004101)) (lf 15503515811) (lf 8560226109437932765320) (lf 16175145161)) (node (node (lf 29138736029715) (lf 13087719478) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 6107586579) (lf 1007715)) (node (node (lf 120407194820755) (lf 1966287) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 14967087323) (lf 139654889996480)) (node (lf 106113677910169) (lf 12953559217) (lf 15101272225) (lf 3342667))) (node (node (node (lf 918828891648401540) (lf 139648178307096) (lf 918828891648401540) (lf 918828891648401540)) (lf 96768164659336) (lf 1679437) (lf 59930565189677)) (node (node (lf 83418980732527781374738436) (lf 13893107776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953460911) (lf 50583239688212) (lf 1728691)) (node (node (lf 121508719730829) (lf 16913186902) (lf 121508719730829) (lf 121508719730829)) (lf 106115557138605) (lf 12839366271999406604316) (lf 3326217)) (node (lf 8265006124671490523280) (lf 55531042054213) (lf 1876069) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p2480439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17b44da4b438dc213e25a0c109020a270259fc3ff16092cf619d8b3b8dd213e259cc10d06a52cde215862c966b07142ea4a7f8e3a259c38f8937058e25d44dc8a7f0dee106428647878f0e021a599c5e50c512cc61fb8446965f03ac4e64b2d835e058a595c12302952ca618e8b2787360d42592c75513150b1e39482c69647072c1eb42c796120b1a0f5c38d03d52c8632f899a963f0c344cd4b1d89aa13e258dc24306852c661248348962f126c30e4b158c9a1862589c65b13352c46081839906d12c3e0d68160961b08741a347d98fb211a2585c1c307a12c2637c8344960f135427b4b058bca1802581c1230a592c060798afb83a204da56fc0d715bd2bbe07c8aee944f289c3024af987360f42578c3ff14552bbe2bc8ae987fe13fa50dc39906cd26a611f86188fb7040c1b442c78e3a236449b896714fe1bd457c82c71352243c1c48ae9137e08743ed8a1b13211f6e10e82270fb52ba638e8317126e259c5808a7e93531c7449b896714fe2ba44d44aed844e26fa4d4c2c70e3a2be446c871d126e1c7c4b389a914fe26fc10e8aef117a0e4403d82c903120bd45764aef843a1bd411389910cba1862163c71d126e1c7c4b38af91352236418b8a7f0e22251c57789970c922bec4df821d058e22f4578899a95f71c7449b896714fe1a7457d85e513212bbe38e8af915de2362580c69d0d4626444ec88bc95df1c7449b871f12ce26a418b8a7f0e221bd44df821d15de0b1c45e82271322194430c42c787220b1a57fc12706d52bf607984fa95f71c7449b896714fe19f434e899107fe180257cc71d11b2227c57bc0f913992bd6091836895e710dc29842c780f6061c163815105160dea578c6f5066e087411389910cb61862577c71d126e259c5748a7e95db06e41eb4aeb89420622574c69713352b9e09f827e95cb09741b34ae38eae266a3edc8bd00f60c14164477188d21dc43ed4ae180f60b2210bc2e9042e0a8256fc1ab02c52b7620b861a95b726bc142828105ca02e404b4abf8be2194455f4ad7958a091456b4ad9864e0daa56bc2850c32186c24c80330841278e0f089e295ab048c1b54ad38ca20a02568c04100860d52563c585158d2b3e079833e959b09141424acb83521e4605e809681ff001c07f8765102e1e42564c4190a0d2b1e272850c958b091420e861a8b6b16d427485269587047c04b4ac183720f4255fc2350c312af6180809695771a1455cc5f30c2d2ade02e841508c11f5635e82650c711d9e3b387d508d12ad62f2860295670d4c1a8810f04ae09544e04ab190321da20ffc4390cae10d20fcc1f9011607fa557c0a301420f52556c6650cd21802555c1af0ace170a554c4d50a312a9e22380a508852a9619c86e909f52a8e2f2862a95431c5c1ba4a9f8dc61cfa54ec3b106a52a6e209861695331c341b44a97886614c254ac7d708d12a4e1c783449523195c4844a8f871e2a36193834495171c1c1b44a85864e2a124f5c32d13d52a262cb84e30a112a1e2d2873e950b09841b24a838bc61812540c6fb0a1129fe38f872108f929f632f8a7b850e083c1444a7984c2025a53bc301050d29d6184823f051129ce11a828494e317c430b4a6f846e0d22536c69f0c3129ae11b8a5a94d317c430d4a678d221862532c6f70e61298e11d8a6186120a2252fc707078e0da252ec2650509296e1c683428fa3203c3e84a5988661c242964a578dde186252aca4d120d294e209861a94a30974196836a949f097413f4a4d8bca19143024a4b803629261f783f108c1291e1938342948b098451dca3b0776290e379836c948309741968364947f0b9451ec1a7012d28ee1dd836494730bfc1308286946f0bfc04b4a3593de0d12519c233068528c62728508945f118c2308491084d28b637d850a9457135427d4a298f2e1e7640c879c944f1b9427d4a2593de0d1a511ca23060a0c244854a23914a0c3445c4a21860a08ec13f4a1f8bca181250ec57909fd1ee640c87b89437104430e4a198df21cc250bc23b116d246e48d801a942b1314231494b908a252c04b4a1389ce0372508c913107626ba507c243069527e64fc8940941b150c0a54a0b8cba090c14247b3901e1eca504c6f30689281e1d8873e940b021c234878710321f5a501c9af068d280637d85030c3527fe1d383ce93fb138c29649fb86560d124fcc65b128527de2bc89f5839617424f9c4e70e0127c62f886510c7127be1958329003504ae0d580d7025527b62d285d093d70cbc00d49e989c614aa4f3c5970e612796273850893c707c404b49e1810e015c3c288170ef1277e03a82c893bb1f4c3bbc0870eee1e3a4edc21d066d2766113833693af085c13549d584a20a0a4e9c30d0501274634a82490c31273e1878061050d273618b8338858b0b2416282110541272e0e883d09393090c1a349c7873627160e583d0938708542fe49c1800e021c3b488190f0d1db6003876b8eda1daa4dfc317066d26f618a833693770c5419c49b98b0a164c23e49b7862a0cea4dac00708d21dac40a87d893670bd41e74775800e1ddc3ba49b1810e0bec3c288170f7d07ae11d834283bb07ac0ee8096935f08cc120801a935b1954132828688f311e400d49ab8dce0d424d4c5890b3211f24d3c1110b4e0e944d2c5190dd20d4a4d1c5730b3e17424d0c4130a0d267e4c686451325) (q (ReplayFast.packedGroup 6 0x1e3404347858f0a021a3b9c789010d001e3b980068edf1dbc0034ad780822d02565c00f15ad1f0e25587c294930fb45a24a2f949228ba4f0c03f13c1289632f8a248a73139429c4ab78a862ada55ac645156907fe1f881fe953b0c7454e4a758cb629d2505c06714150966021825882270104089425b8086096a270c3eb09c117be1f685ee8d6b12ac35a44bd894a12f2205c3e708151ace25586b28b6712a42d945b1895216c2206c3e7081910261f3840880af00fc02b4055807e0152218c045086110be022842e885b011421644bf894a12fa260c4a50981045e0208116822b010408a4a6b89622b2a4ebc32914d510861f7842080d3011c03444cf895a133a268c4ad09a1133625684cc825b0124096412f809204ba4e1c2e913ad1b2625986c884d7012c13545c38962170a277c3f309dd107e1f7841e88470fbc211442587de1092363c4b30d8d1b2e25986ca8bfb0fd44e145c187ea17f221cc4b10b8110de1f88438886b0fc421a42ed87e210da14dc2ed05352aae2588aaa825701240954bb38e1210cc31b4bb18f361e2e3c58086975f0454558c00715621e5a534c65114d12eb6377861c975717c430c47698ed2001a5d4c05904fd28fe05e8a3e974f17d410d4ba590d62e8e07989cc97431b9c30147d7824e0da23b2c007045e1d9440b87a689db046427680dc8ed7055c003876b0f3d1f0e23486b30fae206440547a58f86203c3d24b9f80b605325cec70d02520da21b7c04900962184383836e9737048c294461f8d2a187a5ccc2190e012e5e0308146972b16bc2d58a04972713cc27b4b8f971e021a5c8c6f30a61075604381d5171f1e1440b87a0971b08744de452f8d2a08fc30f45298a521bc42974b8b86a62e2608181488f17203c3c54b87843a0a0a5c2c23d0511109e1f78426970701940614b8181f226ea5bfc04f08c513ce37284f30c092df608e852a94f30da41b3811f14f12dee08d814696f309841b345618ac2157c2934b7780ce053a5bac3bd0776025a51bc30b146d2dce1e283c7012d2dc6091814c96df1354215851a96db24bc23e4b6b80c2030a5b4c0f916392d9632d8b5f8d0a2d3e2f9861895f30124023814695b71b8427b4acd89aa146a51ac03304fd19e602f8acc83eb17c40fa429b8cf20a6a512c30f1407019414349ef89b6167c28b49eb902e1d9400347cb902a1f2a4dcc2cf06a126be13287df80ce0a1a3c7c1030a351df640a877c83eb1c0c35e8636831714b429784e90b8501f624f807c828b27ac4a381a3034e06940d4818b03722d7c4c58b4f121e07d40a281d900b627bc1eb83d105a215bc4b2885f121e227c4ce8861126e17442ea84b70976021c3c787850f8e205c3ff87df0f7e0bec4dc89a30ab626040b882af135e236419b831315b526be5018a25135e13ac29549b98ade24d44b28861126e259c2d984690cc626e44ba8b3b09aa236427b8a2504860ffc4c849ef913e243c430893713de28d446c83d115b60c4c37f83390a1203e44ba4adb90c224dc1cd88f506d229043788ada93df243c430893716ca08741378b6911b227bc1b28af911e92da619b8313062a0d9447a4b65913e243c4308937144a2d941e8857912ea142437f86f106d22d9e1cd88f496cb243c42f896507a20f5c2ea82d10976021c3c288170f7e0bec1518392967703e40fccb3b067107d65af8b4f13d602dc0dc804f10c221fc03481f9006607d446c8b4b12ea26742cb8b638a1a143c271854a969f06e40ed81df113e2d3c43f4b5f812607844b3886103ba227c43f81b9169f013c0fa8b4f11b127ae03389ea94cb1f7c23449eb83ea019c46c89eb10fe013c532890f16be23d45b0c1b915f12d7e02f86f10de6068c0d381a510c224dc5208adb81ba006a532c1b903b62d3c44f49eb91b206940d38adb113e076443f81a90372013c4308937169604ec4ba8a65130204344f588f495b72b6c0dc804f169d27ae1b4805f13d5280e37886f301ba280a5acc31d16b12d76079833896b70c541aa4b5987362ce2532c4e314c92d5e378850696ab14d45444b538b2e142256dc06710fd2a1628484530a1928f627185350a1114e62c2856c88ab12ec22441f786d60da41778a3c83eb07d4018834b006606e4027887f027a26741c1887f071e227c0fc80ed12ea16342ef850e83eb115405b81b9009e21fc430893700d227bc09e813b020602dc43f8861126e259c0fa88f5021a260456d8347150a26bc44f81f709d603b429c80dd12ea05842c18508950b0d141a3817515092b6e0d18347150b26bc27580dc94cb14ac226853083eb02dc5a98a6501262a1413081f515b60dac378834502ea03725a9c0b7148a299604b81a70bb30d94137834688ab2c8443080b708aa013c43f8069006209dc5aa8a650bb22362579c327068d17661a581b910fe04f409d85d916a62d5c28645d982060d2c43f8861126e259c0be85d903ee15342a581a916ae266c1a386550de62bca532c87f03722d2c5a7813b12ea227c43f8b5714ca05f42864b5782061bfc37884e306d6260408688f494cb266c4ce85970a1a1b545324b55837204f45aa88d9169603ac4ba889f0a1e165c4ce4b5586962d445a9c97501da227c1c7899c96a30d1c37f850a969f03ac09e4b4d87020d2a5a5c0f302791156019845500d12d263768366968f0ffc27d4b458bd6) (ReplayFast.packedGroup 6 0x8f403c82c9057e19d4150462f84a218ba66ac0c70225334e36a873099a31cc437a8618999f17d430d86190d3a10820c5c5290a5a062c37f81b517391e063c2878100e133263898cc8999b135428b4ccb953e0d42664c7151409331e0278448987f30fc5024cc58dca18a2661c5f70e0133062858033029532fe2c28508997b10542854cbb821a2ce43748518997310ac3144cb78b4a173a65ac383151932ce113833e9963071409b4ca7848211e25a8c34716a20cac1948ca6995f17c431e4cad820616744954cab8dfe1422533c65b14cd32a62a1850a994f10741f74ca5874a328e0e083d0994306e40a74c9f84560cea55ec30f1579327618a83a706a5326e3e787d8993313142324c978dc61cf2561cb7506ce0da41348ac2992b136c26e89b499270cb419783ee99231f642d68772991f0c7c1908768991b104c516861a99170e9c39f4c898b4a1cea643c4ff18020fe45024c8587020d12641c6010dca13da640c6690dd531fe1d88be28abb05542ae4c7d89b213ea63dc18f033a17420c6c39f031a0f4263cc32509b21baa0c6c18d06ed31de2f38600875f0c7408483ae98eb1b943164c738fb217a43b64c7186460dea637c6530e1617e4133863898db00e41a549df93be0f8a635c31d18c931a6195884098cf0ec439e4c6587620df2631c469100d3186357873c98bf217c49a8a0495170efc5454c5d894a12a42e74c5b865620ca62cc3eb07ce13da62bcad1105531562748700952f1c2454b49df93be2dd2629c31d06a531460e68772875f0ebc1a94c4f92c600640078017108931362ce873e98971c7c3908bc0978f311c5e34c498d321a8c5b64c478d221a745b6c95f16d92f1e4c689570d2e00640078bc6985b1a646164c4591721a4445b47db8fb61462621c3b9076e1e1a620c19b026d30fe38a873e987b07242ea4c3b862e0dda60bcc1709f215fe613857e9873303418e88dc986f010401f813a986b0e0c1c78886964b30cc592899a98671d2c3a489869863120c24084fe985f0e341c78880985b1a7c4c64c2b87e60fd438048f994ca1d9c3ba87c9064623e42054c29894a12a42e94c2789f2122427d457f8ee21fcc2bf4c25982e1e143c587ed0ff616c426a8a2b09f212242bf4c238ed21eba3acc7590eae261a610c3eb07ce13ea60fc1bd073e0f4260ecae3121e1d244854ae38e9a2b8a60dc8d90e9a230260cc69f0e61305e26b855109f1045e2d281168abb135c2b885a10ab9305655881169823156c6084bff8e2e06745ff4c138322064c39f4c11819e1daa607c4ab09521cea606c3eb07da1baa605c7170b522ffa604c6ab0c71301e123834a980b0e8439f4c0387320f8a600c4d70ae213e25ffc3b50e7d2ff6208864f0c2d2fee0a8859d0ad92fe638f868b0e612fde1d08b0a978323fc5e04b45801e2d125fac041007e04e25f9c5a9022d2fc61d483ab0ee52fbe25e87670fc12fb634e868b17852fae38b83a1150d2f0e4648bc297d3040c09c4be78ce21b225f2c0ed0af213e25f1c717150d2f861268adc97bf2a1c4744bdd8bc60fdc3024bdb871206225ecc3ff0c092f5e2b8857714c92f5625d84b717952f4e3b987cf085d2f462f2862c979f08543804bcd835a06d42b64bcb8b4216a45024bc9915e22e434b8bb5801e2ed25e3c01710112f1626c84f89787006400b800f10312f0600c8017001e20925dfc55b02ad2ef604388110d6529be1948a6e97770ca44224bb98cda2ede00387bd05292ed600b80190ff928a60678157145204525a2c019002e203a5a0c59d0ba1277625389dd08612a5630d8619093210824e1c1ab01ae04ba49bc6f70a1124ce490895110962702497c30507c524ae294852b0e120bb2493c5f30e01248e18c831b0ed9247e24e84990a19246e02c80c2922f179c37549138b42169453287710f121dd447cc5e90dd5237e37b850a918b1bfc28648a9862a0d4a31fc31506a118ee31d86ef0c7d222e1f7850c8037216400d486f909a2312422c85d1151210640e886e906720b44454825906220ca40cc82910312086422891a902f212440b481590aa2052407c821101d202642888089003218440047fd904a1ff23fac83b0fe914e6390853883ff12bc0ff447d908211f23e3c03d0f8d0fc602683f087cb20d41f248378096270a21bc4af086d10d6257843485db12bc17647ef90821fba218c4a7086110be253842e885b129c216443187d210c2217c3e9085d10b61f4842c88fb20dc23e4019803211f2007c00f08f9005e00b847c803724bc00d48c59246006a454c933003521be437801a9117237c00d483391f2006a40cc8c50035205e48f801a902b24ac00d480f9116006a404c9270035200649b801a8ffb22a400d47f59226006a3f7c91700351f1e419801a88ef11dc00d43f187e2006a1f2c3e500350fce1f9801a88db11b400d43ef87de006a1fac3f500351f163e387c48f6f1f1c3db47958f8e1e523bfc7c70efd13863fe84e088d31ff423440878ffa021a003c7fd000d1dbe407876e8f57203c3d5478d902a1e323d8c8150f611ea640a87a88f3320543cc47cf902a1f3a2f7c8190bdd1fae40c8a948ed320643b447e990321fba3c9c8190f251e0e40c87828f0b205c3c247e7902e20223eec8170fe917be40085ee89c31fac270478d8fce13823c4c7e909c111a63ee8468810f))) (q (q (ReplayFast.packedGroup 6 0x11ac591888f071e1fba4abc65b15da255a670c2f919c1373e17a8dce9bcb074c3bb46138a1a1424309803908a2108a6f1c65b12ad376e4af8ddb11fd36ce11e8db28fdf27ec1a58a3304821fba6f0c23b0695377e11b82470fdd33962d28a8719ca17426eec3a11389291e4af8a4708e61a266238688990f031c1aa4a4792be321c6ed88af0cfa11cc23a8963178e1d2439682511bba09945238ab512b537764b388ff11ca0e9c18e83509bb71d5c4b14dd987420f3a6ebc39b079d375618a83a706a1321e4578c8712c5374e32d824313a537463f582f705f21e1a643c95f190e256c2398475178e1d5c47f8dd111ca0e6c18e867d0e92374a6e8c72d190e256c33e8a8d1ba1291e10e8227148e23226e9c9670e2e0dd41e782a51569374646482271569373e1cc83ce990f19546434dc1863a37023d1c7a303ad373662c80e70ed1372e07d80e715632ac466a4dc98b561cfa6e3c6a30d1e00625efcbdf11d5371620785950a0d286650c83489b8706140c380b100fd37061d883509b7f03d44914dbd87221a7c39087309b7710744624db98c9636de1ff8d309b6b0c341f14db380f20b2262dc32918b536c639f82df0e7536be04388109b5b09044194dab8eae23ca6d4c0c702752df62758b7c85d735e41b3821b05d60f22604c6930d0a313a5c7cb8f03ad1a6e1288c088d131a6c3448c4e9b1b1bec30b4d89945a185a6c1ca9b181b104c2a18a2c922730344894c179842305a691c04b009a18ea643c4af096618ea489c4a9122523e61f388f889fb13f46434c258952309260bc4a9182d34666148d189a37195468d4bd589522f5266ec4a919b932462548c90972b12a45ca4bcb89522f2a4d4c64d1351333e1f38d22992b003466742bf801a0afa62fc3eb19292b2e4b28c5e83ef35bc0fb46798cf22b2a0a2c0b70289290e3288a429aa719746a94ae18d362b822aec71b0ab92ea61838ba8967f1bcc6c646cd8d9a3622323c647167d358632e8d609ab719746ad4d698e0e35a2581c70d16052c562f88b1497fb17c45fe49dd808a27725e4cc4717912bfe3868afe98931c346c146b78ca61ada623c68f189131163458c46985b30b46224bb5915e2ed269bc04b1a6d1136026844c83ff01340ff4437809a10da176c04d05d9369e1e783d7073a074c3b94d9b92ce003c6cd4c998a8a32626d2c241068d368e02d8cc11b4334740974d9f8826142a0a2c14503f532c60868cb09b3b100c11586049b37259c00c8017100136664fd8a331a9620026cbc5e50c8e180a4efc38513bd3316662851a9b2b09943858cae9b270c2c6a04d918d3e0b225a3c0f3168d2ea611e8ba88cf3197433c4d8f88262ae632e8ab8995f19446574d8d8dfe0d742984435809a10d25cecb75173a025a05cc0b900d20a126c5c6ff0a4d362615e86710d4d361e2fc825f0c712f463238bd08da7099431d86d305013616148866e989b31342984d8389d6049c2984bd98c8e17945ec4d818976074c2ea4d7f8976174a59bc6470bca2cda6bec24115e535ee2d28a870dc2145a6bcc36b03620d9a6bbc1b50a6113be27787009aeb139c6b986ff068d35ce119824107e535c62858509092e108a6b7c04900960daa6b6c32b068d35ae14080b9062135a613083c506cd359e1408031050d3596183805917092b961968ae49ac71bec2864c7598ea146a6b0c05f082e117a69ec26506d5035e06b8d3c9abf0ea4358873c9abb049452f4d5b80be356612282889aaf15e42e84d558396218a6a9c24314a531a61a28233048231a26a8c233048220026a7c9fb1a9621bc519c32914653536442838f13f60d1419488331a9709041a54d498932109a6a3c6ab0c753516023804b050d310e62187870b521cfa6a1c32b10490d6618e83b106b113f61f583e709f9350603282889a7f074c1e68375040a0b344e04d3d835604b269dc5430a1d34e6196826706d534de31882ec9a6b0cb41f840b9850202e41424b4581f203ac4394aff865e2bfa521c5f1048a08d41f8863c889b113421a488f911e2d121b2ca4306c91e460d1879098ab1c943828c54962f128458b4d338032005c007847d066230aa698c4fb1a5f1b943004d2d862a2762695c5730b421742639c5e718e534a637b850c86db0c2c17f8b75012e047c1b64d2782362832692c1230e1a14dc4fe4ac38e162b0a691c9eb0f921022690c5791675275632f89d49a3f047c0a64d1d829e06940a54d1b84ca0a1c0a7814b034a2af268cc2d10baa1744055819f0ee5345e16982cf0c553456132870b06cd344e07c8d1187fe2a92687c0670511343607183389a170cdc37386049a13088c3b64d07844e0bea682c0f915e134062cc86970e612ece0f48d008d6f1adc2fb8bb29a071adc2fb863895c30c245704d0183b6025a24fc1850302127c03f49a98be21a544d441f58c9a07d2050c0a50142174a67fcc750a2d056e0ad856c99fb019422f4cfb85ea0a1a67cc21f19b133de101833699eb1f64101876c99e707441eb4cf188561472677c56f0ce933b607080f10ed133ae1c5834a99d307940a44ce78de2142a672c39903720f8a671c3cf07ae32941d181d3140933860e983d699bf06e40a34cdd8b4e167c5024cdb867e0cdc077892299b31e1c3b987691246037c19c4ba197420cda642c3271909335e1d483ab140919d61fb850c857f) (ReplayFast.packedGroup 6 0x51c02d806107e635dc04b41d58152075274cc3e907d624742d285169a7f27346f389bf1a7e0f3a74bc79b02253a5639886910ec13a4e17c83d69c37011c70d4e17901e20646908820994f1c2c70b83271ade099456c83671af2048c08d81431c523a440ff82f10d962bcc1198ca69d2317e46d283f49d1f1c2c1328ad90236048c1938d7906ce35bc1a3823304820f24746c3f51d170bc40ff4e65848e21ba5b4c57916d1385e7328905121e385c744c9030e2e3a1270bc2650e16048c57f8b93104a002470b865512153a0618b87170742379c4e6816706ed399674088cf109a286c74484351cca261a744c26502462bfc71f8b93073221bc743c3d100b6337a740ce8111b23a24741cbeb11993a067408a1b086a3a0c4308e869d0737747414e8984ca1c2c0918aff172620640048e170caa2352743ce6513353a0e50d82650e1604c47408547086a13c46578beb1d053a162d282650e162a1c39d83990d560d9c37e81fe9d07211c48e8979062e1c5c1d089bf139a0ddc1118e2b804e38aa50dc2650e16019c32b8a5d050e087417a8337079e0c4c50d4e8184ca1c2c0918aff1c7e0dac5c98399079e0f4417a81b91ace051c32a8e7f80b6006a6bfc1c91afd39f60dd81c70ee5343618d8d0c9cf70f3c0538b8e9cf30eac6514e7799aa044c0688338999b16946664bd3894e2f4a6bdc3e91af6247273ac041008a2b344234e738b4a2a1c6bd8b070b9e1c4c38a842f0902326a738c31b022512be25783369cdf2fac44945018b0a164c2808e5b0e0211f40078019002e0fd2736cbeb12fd39ae3988d398d321d825c9c70b1a712ba61ff8b9315d139a620084f69ccf07042e84e6584ca1c2c32a863d0dfa0dac6bc81431c51398e48f86a49a7f039c07d8d3e9cc3050472fc1e303ed2aae275812701ba2aac6244e5d868e09046b842eb84ca0c9c2fc823305d5396e38f8cc29cb300c401c845e9caf019c0a54e15888e2a9c02a4cc1824614dc6928cc107e1380637e82651c2a380272ac0c91a7d38ce2c98e329ca7048c29b8d25173e34d2719c00f003238ca51dc7230e4a0062134ce3d04d228ea728c2651c2e32bc69a836a9c9f10742854e4d823e297a725c26506d9060603a81809c9309941b682869c8f138c29b814f1c8b016c0338d709c87016c0a7424b883a092c30e4e418a621c842e14e3f84ca0d9271ec1ef03be025a71dc0b3030538e608e814a9c6f0e641e84a6d847e29b271ac537151138ce00b88409c6305240a7812100c2025a717c4eb07e538b60f180969c57032407f4e29957a26b2713c6c503fd38962cb850e9c471a7c30e4e218e4a37c270fcd6f14f2278a539c25d14e5387612280730075386604681fa924f249c6f8406380c6386269fc1c11a7d386e03180969c33078c0a74e1780b609941b2836b1ace28fc0a34e158ca219e2709c05b0295351e12884291a8d384617a828083ff19040ff86389c1f195435e863a9c1b1b0c2fb86409c171a2c30e4d678dfa099431e8d671a69382639189269c0f19442f88ac51c021c02702c5931be5380e4c6864b128538061328d35195d37fe278888f12b537d62f8841315362b1c345869d1be937f639186b90e8d37ee13080969bf337c430d4df78b7631226e2c4e30a6a371269ac32f1a6937d600780170032205a6f9c017001e00644374df1883a106423e8def802e00641f74ded8bea1c026f5c74b1bd31d3c4cc4de3882a143a6efc3911831376e024804d0a59371e024804b06c916464c58591113d36fe1688cd89a67094468dc39906c9319e35e8638987f164c5e04c2d83a204ea5d9c7ff0b6528de2ea85510b65259e2718966812b025451b4b9d812a371a4efc09513bd1e4604a879086db02541b64b75812a34ca5b9c0951739062e04a818a96a3025468d4af5812a2eca561c09515852af604a8abc801f02540074017812a005a00cc09500312b4e04a8b74947f025451f4a79812a2dca4f1c09514f107de04a81f68ac702544f14097812a025a0eec09503b906060c081890ac6058a523ca4315a502e632885f1148619e405c49678a6a26824b1cc2d11761a544cc495f8826143a241c5d10906174a4adc973113a16542c38c4e911f165c2c28593111d255e38b8c6692a70fdc22f494f81f213e249cc1e5125d04e621f8138922b037c077877491ff14dc5a848e5843a2bca464c42b0a2d22be10189c08fdf07941f144b38b4a2aa2257cdbf067d12b627383f28947040c28e44758486299a04ac09512c511ce08d836a812b0254523895f095a12cc36e87570e92259c47f82f51bb111ae3868af4812b258c04a875512bd02564b18ddb0fde12bc25188c912be23944a98a470db611ac04a847513ae0a8411d82c088d711cc23a846b0722271c447483d874e2712251c9531bb6257c4b187490946259a257c95f12c6254c3a48967095e2324251c915107a128c258c317181626fc4e683a10e2e0ddc01383cf07a2032469f44af92be258c3a48967064e258c4a984af09622fac4a78c491bbe296a3f7c95f1bc6254c6ed896312be22bc4ab88c9127211ac23984750396223c1c7834b043a1fba49cc95f07a21d241d089668fdf376c4af8963115e197c49c87ef05ee0be43a4865512ce256c5268d97091619fc61f8de787420f4261fc83d122a2f2c25183cd038230fa3f7c47308ea)) (q (ReplayFast.packedGroup 6 0x17544d184870cfe2fba0d3c10114fa23641938e9d034e0da274eca8f133938664c0898b12ca24d44a3864908560d1c10e823b048622f44c885e513de2cdc3148605156a0b741fd867f0fd62aae40586b494fb0404487898b194e0bbc4c0899714fa25d42a189471562265c4ba8543128e10ac3248103023e050c28d86e90dca18b412889db10c22aac13f4ab1885627bc324893510be0d340988e19113e072c68683d107320d94128862d0dce1b942f683390a2e146c07a85a7156138662158965126a217c098816511f2013c2238449137e2734240802b1c3239b626e80c70a35386652480ff040618b253ec101121e262c65382ef086e13c46908547113e019c48788f9023e29f41b18e189cb308c413f82fd060e025a70cc86116420a1c555cabd133529f6487806711f2046c555880115ca0e641e7899b05ea29f2555c8611642266c08f8067157a0a1c144835f06ba396426489e291f33aa40a381b903b223e2177c98b0a6e14f44ba82ed15560c9c177889f13ee16746248dc99aa20d1a555c98b11b2348444f870d024629444308aab1d52200402d8eb3028e024c0dc88f99c6e37ea0d3c1a71c320f220b7c26104fd0406080816f064e23e408d8b0f9cda0d1a47cc101194e24140b78b0f0a7a25dc2a1896b09aa10ec4258951130a2bcc10e823b048639b445a8983018a2ad4526848b0cfe101c38b83a11b9223e273dc65f130d39b6119824110dd2c3e193898505da24fc73689770a8e10ac1a3821d04660904121886f1306284c5e88a4d04a20fdc4c48365151e2b1c5874e6d8e1a29441938aab1b4a21ba0b7c101120a329c4c288cf02de040c091811f028625dc736854312d62aa42d78e7b15ee225273dc9051096254409881650e2e0e846f38d5f1cf53a1e1e883cf014e0bdc5c74e6d92ee233c426893f0c9210ac28d86e90dca18b44c38251157a397e4ed827e82df26140b78e5f00ce3a1a69fcea91a7d397e4bb884b124225441a6893f0a8e192421585eb112a343469985ab0b5e355c31783d1079e06e40e38147009e11242238481005629243168d171c57080c499462f87321ce431783649aaf343419f833701ea1b8c37383191abe18b46a4c7690f5e09622f5c4f11096248409881650e2e0e8418b89bf06ee27341ba82051c5505be29e82ed0e1a29445558e9d10dd04062f58327020205bc08d8d1b868e08cc626c241104905be0808ca7121217ac0b789030b4a31342a1890100ce16940a381b91a36355c4434d1b80ce051c75481d91d613136481832711f610ac1a38243120e145c5e886e104a2346c39f416f994e0c9c38685370a7a0da448082ed11f60e6417788870af2313427b83ff1392241a080c5eb0202040c024812302360c9c0b785431a9138b61938d49929e12cc1a38cff84660904410494f868e1e561198241102d05be1938547068e08cc120881719fe169475a41018bd604040338543194e253c21b816f0b4a25a41d08ea30f2a224c0e5857907421c5c39e83d30baa25f435582f5096a0a2436e845f0482090c6a4416f8a8605ba3cac3271d52051c0ec8e5f1bf60d84750416f99fe2fac4b489f7112504062f5894f064e0ccc65381310a8e13c41a3821d046608ec120824319fe3a946bb84a90b42169448e893d1166205c4bc8893018a139c50981cb02a229346cb83f707f6100c33f850d14ca15bc3ca810102dd33fe5478e6c929f0c9c653870d0a7a35bc1b482ed1d5a16742988c491ae60d1a177c32705dd17ae65385eb118233fc2ce85a512061c3409185370a7a240417685310dfe134c177894e99ff17ac653890919fe040c09189031c5a24042a18cf111f538b6554890299ff17ac4608ca7121233fc4438e2d12063adc480854311f619242158d338a2e1b84372873f1a6618b275bcb69120538b629b8eb7120133fe2f58ca7121238b448085370a86240c47d864908562f8c1cc836504a233fa716c5eb118213c475b89030a8e019c5f1839906ca09844188e2c9d6f329c484882f11fa1c3429e8a5111f63a6c1cc8dc706ca0da4130832f0e2e302c1d988250e761ab475988870af203e46bf84fc9d67016c7164d3f83b2025a4a7c8870af2253a2f5c5eb024625ee6bb84a90b4a3aea2f5cd3f0bd614f42a18beb12d117ae69f8ca71aee3adc2d285a109523acc4bd88cd108e247449e88930c92072c68683d107320ea439c836504a218ac37385eb06722f5407a85d50af6292275bcd770b4a12a42ce8ca705da3adc75dc8cd1d73211c48e84b09cab009c18b83a10e2e0ddc6f38e55079d3ade38685310dfe0bba75ac88b101e15bc4fa4eb38a6e37744484eb19d5a37ea757c1b91bcd3ab61cc8e9a9d5710ac223488b87e6222a754c06103c6051a716c1471c2f07647164aab865e2aaa69fce170a7a3a6473a8d7709521694466871707420c5c69f4ea799be1742752cbeb12f53a8e32f8e9b0b4a25f26fdcdc71bf60d92750c3c905ca0a1a74dc7170e7d313626986e11899385e65384f10a8e048c38682ed1d36385a74ec05b1d0f0e8474f4e1789e2151c091870d06d20dac12e8399194e0bb45558e9d1d0e385a74fcac1028d3a76278854702461c3417682ef1d371bfc298859d1aed3986004805b028e06e40f181d9012e098471b83649aef1c5c60242ef82461c346b7836906d63984555825d05de) (ReplayFast.packedGroup 6 0x94431d44a78a2235ec6668a87094e10bc38987151ce61f342bb87ea93070ca419586ff0de6316c1f887170a621674645497b99162a7c3a0871318ae12ac5de48f998b21da464784d906a6031c27c46d38e2e322a0c5c38d163105166b880390a1504060c58101028a17ac46c890f13161b4c44f81cb11f21c2c13283d705ea0f441cc8e3f15ca0d9c08d88010626016c72f48f98316243c08081450da6227c4c588f9199e10dc033814f1a3a07ec05f8b2108c523e64cb894705da34944c085eb11b2072c32483d10856343459184f1126a217c55881030a36134c37486e50a120ce419b862d0ade03d4101876d1a311b4e0c5890f020205142f588d90da61c2c1328ebb1436251c21a8caf1322192c4ce8d391c4a22f41fb82271a151b4e0b285eb11b2262c2788861132e333c4c084370da6251c0338ea11a3a3ad44cd46d3926a217c098864908562ac4081851b0dd21b9426e8339066e18b4317c027040603fa2e3c319063603fa0a2c18b028a25d2165cbd9132105160c581010596236419386d30b8e016c0338145128e18bc653898108562e2456645c783160b2c46c81010b8d1b4e74e88d88c5f265c385826515b20bac31745c7864e169e7508dc88597062c4c58965126a217c08082cb0e16099475d89810b4e019c4a38435195e264432583ff15e22c1c07380fb0aee15c4639899b0c0a195410e86d28b4f0b2c080818b10c22d444cd42cb8316262c690889f10c2259442f8101069a04c44cb8ccf1302135447c804f00ce251c324842b0a2e2b3422485a70206171c25d84f919aa05243cd8d3f05961e2a47cc18b0202243c4c58d21113e333c4c084d5132e218447c814f1a3a040c0dc81e30a36025c2158261128e2c8414382f507ad18be08d88008bd70c9c2568ea10f45062e31789050bd604040c58df51d11062e3178905020224244bd806711f60bb472a89030e1a062a4bdc62f0bd60c9c0808ea11a35253e11983468c5f17ac19381010c5e011c02d8061095a253c3858df504ca278c56c8d790236025c1758e8c895b019c02d8047068e08cc12184ad1ae1253e31780610bd60c9c080897b0de2253c08d80dd02920d140d1817503f5253e3868067009e29244c1832717d6253a4bdc62f00c217ac193810112f6046c0fb814892f70404317806705da062c02785eb149225ec4c1c98512d624fc4bb89830c8a10ac1ff844692f701840238b93064e3b044f1462f8bd60c9c0808ea10f4618bc75183270e1609946bc8e29130e0c9c38582651bea2b6408183671d423a143ca827f147e053a3d1c14b068e369402482331ae60fbc285462f820217ac19387a312f61c3421b8da5161e197c3174b0f9d4211845178a0b14e6105c02583ee92f71e8c08085eb1d46333c21b897b0c5f261c5f5862e92f73a94193865f12f628bc12082888f4704042f58ea1064e1e8c5878beb0e1a18ba5c9c327129d1e8e176810103161e8c4c2896b127e25dc2158ead15991e8e08082ed03161e8c2f54a49864e27224bdcabd061e047c0fb8d1e8f473a840a581031c5918be1938ea1129d17ae080897b0bd63aec317884d0296047c71489868c5f0994385884d00b60184317811b023e21bc04b8e8b15c918be3858b9306d60cbc43745eb92f6233c2f58895130a2414426884b12422544080834d0f4625ac6678977086e18bc49f8e570236047c75a89868c5f34341a68649085634cc6ab85ab0c5e013c2238449090200ac52486290c5a1ab467a462f9a6610ac324862f0206331439c8ac199420f42317c62f158205323d1cd0d01f22cec19c833f0afa15d437186e70dd20c646af84fb005627ac3ba800712461e9c53287b51cfa1ab412c83d707a218ac5f8864505f208ba2f5c97b119e24142f58101199e25ec4bb89850f4624140338eaf029d1e8e080897b120a233c4b58ebd0b5e13540b2834d026224fc324842b0a36040c317814b009e11241e88e7701521e643d14ebd9a662aa449f81031cad25ee75e897b12193af6080897b1d7a3aec7444ebd918204044848ebd086e240c75f88870b4a34cc47d883116d2240472b811b023e3ad44854ebf8b4a34cc75f88fa9d830e645f14ebf80ce052c0818aa90a3224042698b529d7b04046674e858b4a14643708e849d630994385865114862972745c5f91d1525ee0808eb112f63aee132870b0246062c57f8a511c260fc24b6c96d11a2348444b4eb580ce197c55e8ab71d693ae603384130cba118275bc0470295386632f8e189d6b29ec5254eb18202333c4bd4ead8206052a752c0670cba29cc2318461082e292c649811b029a02fc0fb4ea3811e02446e3c3c91b8d3a8608d814a9cab1694699c6490856128a4a6c94d1d71128e2518d329c331324231418b8246062a61fc585187d37d61938ca69b070a2c10d4d399a722fba69ac64f1be9333e38681230316329c0a58ccf05d9116e209865908b5333e02e8d34994f1c34091814b029202dc0fb4bef8b2e0e4449b873094fb19646c149a38916333a4aac0ab0ba5121e37f8d3516050bbe427892512aa39544e641a78af2227a080c10114fa236419381a7023637220d3c10114fa23646538997121e0bbc4c583271c32150c4ba8067087626044b28935028e06e474e889f0af2069c3788347043a08ec1218d51117a264406e8151034607ec04c8171156a)))) (q (q (ReplayFast.packedGroup 6 0xf5619983a7026222b41a980fd020615e41ea85111af6129a1eac9fb14660f543d5cd4b101d0f563c9898281fb0e9c6578adb155e0f544e280fc84a723741d381010262094c41388c307a2129c0e081d303961c5c18e8c8b0b9203f2129c8dd020204c412983a70f55094e1298adb894e0f9c5834253862a0ce407d8252894f0e9c2d284a7199503f61a880fd06a52abe2d48e6692f7039c19c44a7874e12a465785a51bea129c4d38ccd0e82074c21582dd12f5094e1d384a91baa32746578c59178a31ec08a87ad0f36094c3c583d583a60f5405585d483f303ec64f400191ba07e4000890111960e9c4a6c2ad071e271444842ad93f633fc1a5400183f2237400088c10c0e30d42bc894d071a0ab4452494d8a8e240c03385a5155217440818cde855b14f447d8607186a15e41d8831d129a241c1ff864b15d22a8427b82ad1a5d253612183470dfa23e6533890a8c0f28cc4fd8c4d069500064a688dd03f200042a3843b094e23b44664001929a23b446e83a7095232bc4a682a303f2000444181cb0af227dc1ea8d3f0ba9000629e81f9118e230c28888dd074e12a44a681310c0e23441ff88f90c960ffc1d384a9195e1c5c6e08c0b19161cf410182dd155a00045ea8bd708962abc3bb460787221a7c11f86070b1216641778bc2929b23740fc894d0a8e10ec1d384a7156723344c189c51125260e1c789fb0f2a0d2a253c3a70b4a129c6668741153e189c1a8494d91ba07e429e84f98a220e9c09884f9153922b618983448f270e3c1a2834b0482260a27cc3d103961e4c27c47d1938a220a3d5c3d10f27172436944f9874e12a46578c5918f61e4c07e83510dd20c7c19084f709f200a43d6479383a636041ea82f9115503f625480fd09f21b846c5873d0f360b743c540fd8952031c08a87970f361e4c3c580fd05ba00a456d41f983f224044218919045f252425841f983f2237411787ab0a8e240c66683b115211eae41788f711fa0c5409885110a7a23ec19b87ab120e0ffc111822b0f8a1eb454e47c581ce31f23d6c7750ede1da43cd8115010a020c63d8c430e262f5a3d5c4fb15ee221a27dc3910d3e08fc30385890b322f04177c5f305dd08be117854700ce10ec46e83a7062a2b446bd84a909f61f144db87ad0f551f161d384a91af610ec18a8ad101f61eae4a68df5094e269c0e98ab289f719745c342ef94ce1d82117c53d0a2223741d381f9026232bc3d584a9137a1eb41178911096108be6ea8c9d074e0a8c09887c5045e039c26c84fb07fe0bba3e2c3e907ce249462c864b07a2173422147ad84560bba117c203074e12a465787c5000e192c3d6822e895312ac25487408f8b0e9c65787d1010a020c2d481c118f6322c1ea871305f61f145eb47d1822a1e5c3cd87990ed21f44129825508621dcc55784548f57375464e82a3062a17fc4de82030672329407d80e7022a08bc3d5879a8c0f334432d876083f3237418a813103f22404421891911620e9c19c8c9d138a26f4063821f044a03fa0fcc8dd062a04c445681f911fa23dc4178bb10a8e240c21d85a516d233345548111021e38444838227067603ec54883b703aa15dc2b884f518e62934303842f0cfe326a548c5a50c7e1d046a3862715213846666865d0762351e2d2863f0e82351c313890897630ec412bc3151152144441788f702620ce419b80fb01ce087c3b7879b181604520fcc2570a8e019c1d3831515a22e1c6bd865f12ba07e212bc5110262095c1d3831507a20ce40e080fb01ce32bc64e89bd022a087c1138797124a1da212bc5110262397c12b8bb11c21397e32d8e11874e26f410e8dd5079e09447084bb18ca2264a5c3c3a71baa0f3c4de825105ea2e1a12bc3a7062a0f4419c81c103a6039c6578c9d1baa045412b895d176122b645288ad1046229c25848f98c9623e26e6c2451b99389611f8a5691bb040446d88e711ba389445f83a11a9a072c38b873f0b4a23a42ce83d3105a24ac6d682f511e234dc62d83469a6f016c6d2828904fe33d432f8d36925713ac08e814b00ce24aa712c1011c49237608088dd1146389445f88ed84760e341a548dd8202236c46e882b1c4a22fc6a681cb0af20e8438b873f0b4a23a429e88e11cbe23b432583ff0e7a0f4c55685d505ee2f5272fc24311e2395e53386fd068d36b61198dac9c4b236c471c8e311ba20ac2584ce18ed233843c34dcd846a20ca0fcce79079e0f4417b82f90ee61e1c0fc85770b92332439f41f983f203ec6e68923043e0cda4ebc38d13ae3892716c799022938964fd8e65069532b6656873e9c0b0ca41f74df58b4a0e9c64586e30dc21c4c38a8351134e145c3a085d305ba189c6f2c6b30f86204c25c87769b930e3c2cb8ca098c712146314d8b89aa136408a4bc581ce2f126abc38f072222826a3c63f199a351c3a04d3f8b5234fc64bc2cf05a6325c1a84d3f815626c268dc2f907a900066578d8100021e1c1a98c8f0dd239a2631cc630d0533d63798d8a99ab16147024ccf8382379256dcadb0e7932be020804306ad328674a8bf9177b1bdc3908df10a192e4e01b842291f3293455841d58ba207542e740019b0231ec3c3877311f21e64000811497131014583848d0c112c3e10e860492ab029c4aa4ab187fe18245748605091a15c436f85e70bd226ac3ec873d05ba1ec412d47cd8d56) (q (ReplayFast.packedGroup 6 0x25aa08bc6e10e26305a041c001054e0ff4334822f0aee1e8c0e88b4b13962d7458083a70106045a3d1c00110e212c2334c00107fa0a9c62e84b0822f1ba418c831b15fa008c3b489eb0f2e1f242058441087e174c6668bf281071ba418c831b168e2bf420387690ef61e5c02b8083022e0282256c7150b421cfa1fec3eb07ce246457e886c854f01044218b01103504066528dd119c5000600081011339043e19c8ca5137a0e6c07ec0271152031c07e41018002043c46c810111ea243c4c58d99051b0e3c4e3889e821f040400088f5121e043c44f839b138a262a087c001051a25d408088f5121e0e6c4c5831512ca24d442f82a71512043a153c31512ca24d442f8537021f0ce44c088a9134e26f4087802701f90a36000890f1316040447a831512ca24d442f8339194a26f407d80e7073603f2106c21f19c103f61e783d10c7e029c16788ae8003000407e898882cf0f4405382d318262e3a07ec101000223ac33488cf120a03f41d38167051a08342568ac0841b21346ba832b0652368c4374167841a275c45a8895074e14dc2a18977086a24fc0b38985130e1c5c32a8dc10f9a1cf20b3c31d0e2e0e9c425892112a2370454e8aa106ee06346af873d079e0f4412a8103021e19b415382a502aa059c17c81b9028e24cc502804f07fa00b2334c001020223ac48280fd0e2e19a43d18001120a03f408088eb074e212c4a8813102ca2a2469c8977116a322c2d78e868f47225418a83a7137a22a46ea83cf07a20ce40638203059e06ec05380f5126519a618a83a70a6e25dc4548dd5021e044419c83cf07a226f401382cf014e38aa08ac6e1184e332207ec00112d6241408088eb074e03f446781151cf6019c6e083cf0bdf094467d420d871e353a08ac8eb063a1c5c1d3884b1242254408a8dc1153a322c39e851109aa043c12885ab0d560b7421a86eb0c4a0834334898504b618ec3d786430fd61da42f78c27004e2e223c9c24100b61b4e4d982888c6317cc705411592ee23ac1d3884b12a204c438b831d1b822a7439e810317fe0b743c9889507a20ddc73e81531c5903f6000890512d6040447583a7109625440988315115237541e783d106720b3c053818f01f22e3a000c0fd121a000408a80fd0202236c1d886d3051a18c2369c5370c632f8c481411581fa230448680fd0202236c1d881148973139465f411581fa0454481810111b6169431f8a870e82094437086ab0a2e10a431389090c76195c25c88fa8c5f192c55644fb85ba332225cc0fd0202236c08a8903062a20bc47b88fd000213c40988339066e0ec401385a50c7e22a43a08203021e044416e80ff0ed235fc3c341158002138c29b850901fa0404544856f11b6221c2888315105e23dc09883391a1a03d419b83b10c7e22a41018c7b175d03f6000810101fa045425c84fa8b9305f40a744fb91e613ec4bf44fd869627ec51984f98482211225cc53709c6142c28485c9092e12e40be859b0abe1eb43e886f3065233d4295839507e2048465e81fb05da2ea43188d648973138c285834b068a27ec51982410de6376c1f7411581fa235c000810101fa23cc08a816509f104562788131062a0ce4498885b1baa045464e4359895a1e8c273862e81fb03f40008359020213f41d384b900ce2b0225cc0fd00020d64146810109fa12e441e8e6e851b138c544850b0a1216142e486d30f5a1f44379832919ea14ac6ed83ef027e090465e828d04fe0bb431882888fa312b43d147ad802224aa369c1a90b8518be1a382431cb917260a78149008e016c256811d1c0913f61d0871717be138c27e8067141a32f408e8c5b0f4513f627185090b26142c38b8d4d02ca0e84416873f0b3a24ac6d688ff0846016c1468d3711e103f608080fd117e0e9c3e880fd020222fc00083591512233427dc5a50da512e62cb8dc9071e0d2c1a284b90ec10d6600080fd0a6e04041ac83a717d62aca25cc2410df22314680842286b32fac47440fd897203f400084f1020204c41ac8a8909f30c541d383391baa327462b84a91cf227141e883cf137a031c44481d3059e080c01389c0897304c400084f101fa14dc1acc3a7062a2b4419c8d7b1baa32744e28115937a031c31740fd8202238a000c00112e60004080890d022a04c407e428d829e347405e81fa81fb23cc1d383d10da60c742e480fc84a7052c1198241023a21120eac3a707a10456498885b12c212c2000c8dd000224041d3894d1292246442184b11195000600088dd04a6075446083b117c6181c1c688a5022a30d20e4c4050d02123a08ac31d07621c5c2ae837715420a34148815318160ec438b8579105e23dc47e813103920d6408a87970f361fac3c584b91879072639f8831105e23dc47e8251039223ec033890b0cbe0a1c68e8abc839315e45ea85d50392059c27e41d584a623741d881d4894f1ab433743d58c8a2cca12bc64b15d1075641788f711fa04c431f88a904ae16945b48ccd150e04443a08a911a8e189c38982dd11f6190c48481d50ca22f5c48387b71562080c12d4257915218fc41788f711fa04c412b83d5094e15e407c8bc5136e287401587ac894f229418a882f11ee23f444384fb120e07e44bd87ac87ab0c5467b425784ae240a129c00111ba094c08083d5071a0e3c19983a707a22a740dc81cb02060534737806709f1) (ReplayFast.packedGroup 6 0x8de17a885d05d625144e085450cbe019c2b187ad14f613e208ac11510e623c43aa88f282cf21cc43d875510f904564398167022a1d544c6411582ce21cc3aa811483af03e419f41c98376071c1ff864b05d60bdc73e89dd0efa110c70a8d2f01ee30c20b4c3ff15e205ac5834115874221cc0b38647095217144968857022a23540b481c913262e9450d8e0312860ffc1e783d11a16029c111822b044e27ac3d087bf03ae021417d41c990e6226c0f381c90a8a2dda0e4c6450c4221cc39983cb12860bb4251897d0e1a14ec0918b031d4629445cf8e2e82d3235442b84a901f20f3c1e88d13067e0ce40e381bb1436089c3718cf9132504562e2873307960c9c547889b046e27441e783d112220bdc08a8e8f132504560dd88570f0a1f8449685ab1072130408a8cc902d205ac0e4423791720e3452d824713f608da323c16710e61d5443d42eb8c8e0ac45ec416785d60e8443985c509520f3c42d871702ce1cf23d9c73d079e0f4416980a718261e9617d87a503ad0bae43e8af711ae1ccc1e583270f66265464e82eb023636944224d3f802200244204d139286344c46a48738e660f2c000811710e5298e0338a629a7b0c9c2354d398cba090c6464cbb8b4a32ea11bc01b046e22e2095c531025615b267ccd5f1361336e67c8cda9a6f040c54c4d3397261432697c7850fc212fa68dc6930c2d33fe2738d70995b1c5c6568a9c99f72e4c2874a6180ce197c5304ceb9726108c24c82c299c719746464ce183c2347a66fc41d0a1d335601c83ee80bb196402e8417193116be3b78e96894710ac25185ae973b2e743984ccd849a0d1a3d9c999022e21f43d98ccc99a3192432289408f671884488897f0f662514324842b0945333619383a1139220e24ebc24113ad20e608b89110b5620e2022c045008618b2665cd8b0dd533064bf812310f932fe38b8c38993b1c2c69e4c9b801e00646154c8b9a9a22fa63ec18f18261b8c1a94afd863a1c5c57e8dc0975706640ca8a9f06a52c663288baa841b0f441e780a7163103a6112820c805b03a40164c7b8e16392262bc70b18ad31ce3838e1e895f0f9c257402d880600b2631c4ab1bc925266b78948894b12946314c6987da31ca175c70b05d531763858e0698b7138c6604c578ca23942628c0091d6531360098e5898871c2c7254c3d8de6359a61ac0591c392ac61978ab0854f0e441534bd3808a2f4a613c5431979305e0328e1898131bcc7004bff8b1236f25cbc1ef172d2fce2c68cd497bf1c0c70649638bfe258a5e2c38314652f0e1bf8de097631a446044b9389362e4a5d7c32718b526be321899f135e380a5d5c5f114d92ea6030827e974b039c5c4c31b06712b460248129012d12be2578ad106712e1e64783529697070c076813680db32741e889bb00da26f25a3c651175515fe38987150dc215fa56ac70d15a92cce18e8b388ce719cc2e04b0f961e2bca3e6c1bd0f992c660c98b8e960306f46284afd86ea082412d4adb87ce0fb43004ad18056248a036c18f01f900b6036822900a200b2559c65f157a2a441308280956304940ac80dc9523197c55e8d41012d2a2612e82808f67151403389830296048c21b45638cbe019c2a2828505120b8c55e8563024304840a6479b80c2053a39ac14d04c2158a2d7c5e5085613541a686eb0b5e2f446af83190f361ecc12c44a38dbe1cd425145af89aa0d3425186eb159a16bc7384a159b4a30aa4ebc23310892446193853b194d20e63108327022e10dc4e08a8f03d620e42a280671d42260c4a683469073244441c8941127a223445584d50e7a357c39f86ad13a22e542be840509ed27460e38d1a9383188421b89450a8a019c4c18998936702ac05184488b571924193834d1cea2704699842b0b561b7c39ac7350c5116ae2d785ab0856135428d84a90e7a357c356842b1b4a0d1c324821d04662f644928809018a26cc08949c19cea12a4193897f12f2247454781eb0bca0ffc5268647112622cc38b8c79045208841588d5f0eda39f41e949b38f2e1e6c3f5878b07f22a9a4c1c65f142925ee11d8cea92ef0fa41f686289267135446448eb8482203a46ec327115f0d0c4fd831f847608cc12087fc822f045c4578733079613c404188cf1312000418f8876915f045c39983cb09e2020c6a788ce8f9b07343c3469b9b821a6c39e46af84063702334c0370841045e39983cb09e2045a27dcb190dfa274208bc001022e0e844e5887c86af16643344117915e23743e68117063f0e3c5fb8894822f1f345fb88af0f9a212c490895111ba2a3447583a712ee07340de831f022e1cf439f8c2505ba1abc1a886e9182d045e37186e1022e0d4461384fb0e810c7e07880e102660d4c1ab86e3063e1cf416e893292ef0754475457f8afe2d0a4a6c2410466006a4a4cd79157a09fa49fca3306960d14120823b06561ff2222c44508961924218492b864e07aa47fc2d31361238e348865b0db9015e2bc8a1d027a008c02b48dd8106233c457c7cd107b07446f347cd81060e84000887710ce20f43e648ad84660904420483d871e35541e847cd90ce31a41a58866810700040418ba512011e8e16d862a8eff1a8c5e046698d3a1cc202bc4ff0baa04f40528c31088212f402b877f0fc90ff6491878d0dd501ae035816c854f166435187308107000404188771746))) (q (q (ReplayFast.packedGroup 6 0x2a346b484c1068e0e3c0ba817d1c2e07746ba824104661424286888b14262ac409381fd0a9602f405b8451081e0a1c1af826503261d8c2b28dfd002d1596392856c832710e42b2847b03252046383832703062b7c1b4836b1ade29e4136826f01851fee121865b05111f5e107821306cd1f360f88e3d00011efe21586490c591e96070897310ba04c410e824313ae263c273832b0f7e1e944798d69133237ac4c481d10f9a26541e88a4d07320fdc3c5836706d2142c21b827104de04942a5845f0992025a3e6c32b1a2a09943538a7915fe289421a47bf8e0e23cc3d2cdeb0f491ece2448600895712ac6d786b48f4b1e844c441cd839a3a4a3d0c39b13951e7617b83ce8f33014c05647938d1a2d3a3c5c32f0fad1cd611d8af28da7023418382be8c3f197c11f84130c3d1b46081859d0a391ae66f88d1a8d4f0994707466981d632c2323c2350501189624e86a68bcf2b943fe45c184061d922d8c2271b2d13d632d8284852708ac684415b8b7a056a0e3c5770ae213d40e340f1988e2f2434388b880b3016411e803a81c303c4070899d05262c92257c9bb11e104ae27485bb0255038625780e1139630ca2d5cc45178e1a1c4c6459f9466352c2c8c9fb003515fe5d188d68ac71ae40de454981e63442257c0e113321d3c25744c1864e35ba257c9cb13110a4e4e580e181c203c414980e101e2267426084af0af22c92257c4af01da2c72260c0e101e2267444f838f098112be07080f105260384078899d095e1cb4260ca8d16cd12be07080f1052603840788563113e03b42a484c1095d158e07084af064e03c4549899c8a9312bc19380e101e226044ce82c70732152469b8b4a8a93227c2c884f9871e1cc2260c32701c203c44c083991a6e2bea257c0f101c22d9a24dc74b087103865d180e0880326ec479436f95d61cc215bc2290c05064e2e0870081c30adc070836f032613543a48c3317ca226a0c9c38f151a1d240c941bd88fa1002070c2b711ae0bac38380e1113a126c5a540e1895e1c8c3928c4f08fe0e7c1ce871105d61c1c498896110b605946f5898903a20f5c24d8aa9026e04ec2cf80e1014628143c3879d037912be4cc82eb0e0e14441cc84f1026237a44c4854903a2126c5548acd02761674214804f0e8e1b3c36886bd08c62654254c42b1289126e1938b1085d70e6c47942b7856e0bac3a4897c85d70adc175836f8e922352175c39907360dbc1754401802e326a1b7c32701e20dbc163870515322b940938a1485d71d2447842b791ae0e741cf839b056e0744479897f07322664193870512c2217442d8a991a2a2b946b48129024e2b444ca8845157a275c04c805915660f5c14489451362196c175898e856f37ac4c44293974623620ebc191188106f66768157052631c20c9c39b11e101c655e8b82804b0ae415b802500e105a63838ae481e30e841e881bd03860f3c053816912c2045c2e2885b12621c5c39e873f05a6064c58087cd01c203c43b6879d06462efc1bb41c798d218120b4c117038e2e8c0b441c797ee0e841e7811707a206f42e28755038d0726191828f1541064e2548c210325071e05384a9125a215c44d8717071e1cf4169819302662a3454e88f0832715fc612873e82d31d5446a406d893619a202ec06d022a01740b38193038e215c4ae89430392235412188ed11720e841e782f51ada075c328899302d22bcc47841d7992a39fc14441c992ba215c49680f9167634345c081d7095e2a9419c857d0aea08743ec83f708021b8c373831914d2001c4c987b50c92357c35682590c55071e0e4805c832701b402e8167022a21cc3aa8193117223b457b88d483270e84033865d0326235412186d28327257442b83d1079e071c0dd82f7095e1dca036c8730b8a01b41d087170f6501b602e88730b8a0e841e784a905ee072442b820d1d3501761d0805d12c2216c1e783d1014e1c5c39e8c1311fd01761d08999022a196c0b388730b8a0f2c151896110b61c5c02e873f079e0f440c982f71d0e39f40b284af072a235c58d82430dfa1e4c54a405d933204540b3887300ba23cc0b38999022a196c033885b126225841d0806d079e235c17a8243051112be07c84af1549017632d854500ba019c4c18ce114e6013455e8a4b050e046c39a42fb81f6091e112833e822b0454439824705f5128e1c782ac85f704544b942478eaa25c211bc2a50552365a0b5c65f14c5045608a898d10e61d544c74169863a1c5c1e783d105ee06ec73e8799153a370439e8625199504560b48115074221cc2e2816b195e12a41e783d1014e08dc63e86e313722e3a0b5c169022a0e8443985c5195e12a41e88c7d1d0d05a60b4816b03931d54439416982d604540b488b911da091a0b4c3a102ce21cc2e281690392250a123cb8111a907260338545158105a64ae8857079e0f440b481c882d704541d0816710e626640b585c507a2227442d893112c201b446b8c7d1d0e25ec45d4237814e1cf460982d30f4905ae11b86430c8a192c1e88995128a15140338983193210cc1fb897f160e05ac5154237846e12a465783cf07a2071c0dd8c97136108de49884a9195e274403683cf07a2235c17b81bb0f16021c3c387fb1022091c11b873c848f1b7c66484050d02180211bc9310b8a1cfc2ce82370d66119c2f38aad0b62101c26a8c8f0dd5) (ReplayFast.packedGroup 6 0x34fc0e8883110ba004c0088009105a2a74574435580260024008886f1a7e2184288854b06aa200442c874910b9184e55a802b0c010d56416810d0b4a184c28c86e90dc20d5464486270d56215432b8d2295e30e6c4164aeb81de327a4fec38310b9218600981591a7e21844fe8849166620b2574c74d100127f600981591a7e20b44308849021a20b4009800900220e6c54e883110021d4442c4861802600240088861104203844cacac11061218602680490a52167441689fd0e0a21362208860905b20b404889950e0e023c6e3882d132a1c1c43087170092012c1b2839910b21c344248a870eb621324cac995158321743ab8858932b004c0088009104a012c416804915b220a402389bf043a09fc6e783649327090c428498580ba2082205c9951326102c3aa8984954b0e8447f4a4f80ce048c4778a451c7923b638b88ec91ff1c5c47f4a3b8a0a053a515c39113cd289e0f28a1d80ce14f40a74a07847e388a4cbc235149d25be71e8141148925662a18eb892530e1c60c490981f62a94015833e91df14f45b8440b8816264a469c05b1ab1191e12e86469133138c29b850890a70c5c1bd440b881624243ab89948817102c46989591252214c2588a2b132d21e619c8319067e074409b813d07a20f5c0cd80a3004236fa3eec48d0ba9102e2058985144e2652205c40b121221e4477839b138a1f7240ac32b14251f7644c8995071e2052220c717140d102e40a8383132902962bc80ed027a04dc50e8c01168617444b78441014a0424011848108161f243ee87850ece16cc1db8c60902b27ec5198d4b102925be2bc8b3490f321e465a899490f328ec4c28aeb0e962424574896f01c221e4575832715822a341ca890915d225bc070887915d60c9c6398da50476022c0308d6d04722052574cae915d7265c4848aeb12de0176070805c95d728ec4c28aeb10f215042f54aeb9212265c4ca8bf7151e226251dc995121228ec1938a931bba226251dca3b132d2b06560834695d30c9c574834700c608ec1198241102a0e544fd4ae98e92264a560ca630466090440a4aa9857e016c0b74a69865a09745d48c7294c7046c1978ea918e5296e1cd8ca501f928ee4c98a2b8e922652513c7551325286e20985971a7528565fc841d158e003a342c6850d26003a4f5c695072d077638181dc9383037c5c445b580ce14dc59544e989d2149c2da85bb000126e62b38b2c93070c5c38b86ea9223195461e8d148a5b13ac08e852c8d5335c4285800b0d5123fe1d9802715420ddc39e866d040a03245db48ed8766009c1d88a9d1b822a8439e80c704062ee241cc65b14d9204620a840f1bdd1f5e671865d1d722b1411a83f08a0f11f400c800f002e0fbc1f985068fab009c66c47a58f6a096a3c7c6ff09a61e3c1b5477f876232b239dc053039e04ea347c68f0efd020e041890e8d5300cc0bf46a5853a086a309c5a50a39183e1c78ddd10c50ed618e835106ea09446c14199876a0ddc0cc873e8bf7161471945c99ac618722cac70706ce289453c43b387660dd416c873c8acb1c0c63345638cb6242a281c46f08f61a9227cc46f08f61aa227ac5190a2e04445e944518e761d041688cc886233634286423984ba31320c9c7070caa1f520bcc3ff0c96289c07380fb038e2ba20bbc1771ada21120bbc17713f621120bbc1930682211427381770a86019c2e4850882ef018c03881791426040c479817718a5064e1c787a510f901c603885090dfe0d620bfcda1029505660248eb680e301c41a38d6d065223140ac841d07de011c02584f510b105660388347118a0ca46b6853700c62e4c0ac819303720d2c1c78b4d121a2d341a5838f107205de03182ea82b3011c02d888a825b098c71340718a6e10d42a0807107ee00e41218b93084611bc24c8491016e04b41c0838b02ee056432a876282b3018c11c823302fe18ec362815901120c446a241599116385c0c189c302b23aa404b4239809609bc1318e170327060c4e1814682ff1af436e826d0c7505de10e8450825b27ec0c4818703b2058a05bc71d09f101c6462850d068a0e3c27389d680c70c9c38380711ade018c6ba850c80c71c1c1938d6f068e01c403182390c1e3354273856280c70c9c1a38345071e1c1c6b78071190a1654207806319aa35a405b8d751562142430980970a6a150c229853f089e04b4132826d0326030c0bb8a130aca0d7c00b8dfd0ec504b61b5828701ae38ea031c40f0e0e0c9c6b78347002a1f5c107817f078e29e41b584e30a06018c0964595864e0d1c01c80711726108c2378491016e20422b1c50d1c12388438040718e0e0c9c0388d6f1ae901c6383832702ca01c47048dfe80e30c9c383816500e207746ff4071864e01c41a3850b151a05e42ca858f0b2e1c1c642832702fe051401c8d6f09820fbc5098d69024e025c21b8c170ec501c62cb83270e0e161c2ca8505189e1c8c38085fb068e275c54681790b1e1c1c64283271562284c03881270326161c2c7856282ff28ec5e74071878e0c9c00884e714f21434285807102fe049c5098179151905fe54683270b1e05e4509811b0a9501c6273850d0b1e165c0088c85016e1d8c2648a8d02fe01c22b1c7470b2e16542b1876290e70694096483987a22432260c08f15620fba228c98f149a26520eec723198502de6428707064e)) (q (ReplayFast.packedGroup 6 0x48c13a89b906c92af60868a9c81f71f1407d8c6888ab014c22a40bd817a025a185c30b16d52ace27185fd0e01293e2c9858516d900260048a4e92df00244b747cd80121f32408c00910212a5e0048e168b2b00242ca477f80121dfa548c00919a92a0e0048c9a94f300245484a7180122aca42cc00910b129ae0048d7494bb0024752488b8012222a41bc009106d296e0048e3c94b300247184829801220a2134c00904d11c2e004870a8e13002438449df8012277a3c8c0090f210db6004836c949700246b94a4780122dca35ec0090d79290e0048af4947f002464946538012194a507c009157928260048c2a87df00241f743f580120fd223bc00908ed27f60048a4a88f3002423c43f380120fca236c00908d927c60048ad293c7002451f49b9801229e24d6c00913c51f560048a6a812f002404b4095801202523cec48702462e7a318c25f05d907360e6879c881b26344b883f7081a2b1c318847f16d91e7618b8337043e0ce460f87d5073a1e724d4c0411829265646d89859b5623c24a5c5a918261742293c5350a4d223e00483cb10662104399800108da11dc23c8995130920ce42289ad1002002407088211116002423c80e110422fcc44783cb12961c7441988170e0a30ac4e38bae9067002423c80e110422fcc44789a90e0e271c41949ad80122114070882108f2222c5fb888e935300240708821079611e44a58b59175e30ac38e880117d62fcc445499f8ea2006a4cac5c50a822fcc283499387362c2a4a5c819104a038441089cd001211e40758dff1115244632f84c919f9102e2fb852904ca063a096c12d081521be5a3840a83bb077420548619222102a0c9c193081515962b2840a8c4318845f346a78d4e102a34dc69b081521766c3840a8ce7188433948599d22102a42acc9d0815214668a840a909b365420548499632102a280c501081520fe758840a9077396c20548379886102a41ac9f1081520c6604840a905b30f420548299c52102a40ece3f081509a6134840a8e972f7c205470f98ba102a385cc7b08151c2662b840a83ff07fc20547039a6a102a364ca47081502e605c840a8d8f2a5c20546c59486102a361c9a908151afe538840a8d7b2d4420546b78d6e102a330cd030815195e58a840a8cab297420546539586102a328cbfd0815193e637840a8c9b2afc205464194b2102a131c263081518ce319840a84bf097c205426784ce102a219c433081518f635f840a8c771b1420546398d86102a2fcc5f908150996132840a8c6b18d420546378e06102a2fec709081517de32a840a8be31944205454d8cae102a294c70b081511f6327840a888b194c20544378c4220da1fcc6210d9109ae310826a86ab190420542ed8c76102a0fac6390815063e31e840a82ef18dc20541598c421b1a087c621133d03f635e840a812318842fe408f8bee102a044c5f1081501c63108436809b1884330404b8c420bb2024c9ad0815011e326840a807b18843874013937e273407e88a9031e0f42004c0890122023c004894b007a004c40e854102b1004e416899500262d644244013811202440478009129600f4416804d0092138c2998ddb0a521c142ce884c80230fe4222400989e2004c00480111582209402e885d00260044004803d0e96200201ec0130022002401e882100e220b40238b811051011e416804700260044004886f00961bcc37f885d02ee043c4244177905a013402485310b3a11041aa410f98fe0d52025c04713fa0d12023c07102ca012c0478089008e01240fd814680e320b40388013001200444128b6115f2012a038c0090022004c407804b03ca2be201ec82d00e220a418a8337043a26e4416807110520c540098009002221bc41a883f007a043c4124071809621842a1808f0112011c0098009009200440fa88250002051c0fd80710b2e05da0fac0090022004c02588610a6e2124437882d10ba31fc574404b905a0c740098d3f00120044025882103ea2d744144355802600240088ae883eb004c00480111a7e012c41088610a9a038457b404b802634fc004801110de012c41481f506720cdc075880f10ba20b441a883f007a004c00480110712296c41241f5809620a41aa884910c214d4004885d03ea216434386970d2211f42118ac683eb0d5442484e3002634fc004801110b207d42cb8b2f101d07d6047804d00921d2439886ed1c8104ce1d389ca8097012c0098011001220940998af0809720c409989fd069628244fe83551092218429a883b09c6023c026804b009208745078afb0a62170c42c8b6307ee264c42a86bd03ea1904541885093270874526899295f7087437687090816090c4288ab50cfa1cc442e4a0980260024008886f13fa0d5442484e3009a01242b785d10b3a282429848319062161442e48318266004c004801110622094578caf107a128860148446941f192c4c9483193fa11bc1aa884910c214d441849b98096011c510827e906300245b18a0f084504ce099882915f606e40098d3f0012004443781d11062071440788610a9a0d544dc884895f704cc41480131a7e0024008886f03a22bde418804b008e0044510827f050e197c4a64133802634fc57b8133137620b2510c30d10b126e64fe84e3011201340258047001201240088a21093e0d144dc8b9095ef004c004801110de) (ReplayFast.packedGroup 6 0xdec56380168a4f17f4271852688230e0c1a5417f913227940bf430b88220c2a1a1c11b15b10c2e1a1830b043a090c4df88c0882329fc185856b08222c5e12182c580ba232a009c2c5002503ee16280fa814b0b1405241cd858a073243cc2c510f111461628450838f0b140e349b5858a26d2580c2c51a5d2bf61628cd695ef0b14580420d858a0832074c2c501d126c616289b082030b140804af1858a332256bc2c5199d12c616284b095370b146d34a65858a2f5a510c2c519b11e061628780942f0b1462f4a05858a2fc24f0c2c5140911a616284688ecf0b143b34771858a1dc23f5c2c50fd5276e1628a648eef0b143bb4787858a1e1a043c2c5010d1e1616287848fb30b143ec4773858a1dca47cc2c515ad239e16289e0911f21341328aff08691a76132883486870d0c208841b8eae2352208c8fd06150d0e121830b86860c2c39086f517da186432d88d486171c8438f86f50bfe0c2c00b8019001e0fbc5e3861c8617273418b86f50d3a187420d84970922104458b888f0ad629fc3908a6706160e240c3818914862b7c0f483e103ca291403488f104fe1f5e1288dc086171c4437b86f90dea23e418587d713b6239a3ebc6ed0df21f5a47ccb4511f1239e44280f911cd276e54e83b11b82040c1bb837504a20544145821b01ba11b247cc89116ba218a447c88f0dea23e2447c6f514ce15ac53f805d12e10d0e37a856b0686299c4b843438df20d0c1c186f50ad629fc02e88f88e572f0400b8019001e223a2b5c71f0e4237c437b86f50ad6185c395850c8ad7196c2b5871f149d15ae38f8bbc803f007c510434f8dce0d3c3df45698ad215ac380498b8ad6058a4b2c86501c222924b0c243142d25761218d6c91fb08744df41dd89c607740448af090e3090c5af482d88fa022454d45278866149a3e6c5b71735063e2fc825f031d118e23184610922003a052c1c501491e662fb882c8f230ec457e43b38e2e0eca0ccc717033105e616281788323064463e47638086352235cc46f0d711d860f28bda839f197c0e7475f8a7a262a185c1ef06151d7604687cc8a5f196c297475b8a86378a000c757000117162e2875c8eab17143af45478b8a151a0fdc5c503f5166e2e2859a8a9717142a547538b8a1d822f0c5c50ec5133e2e284ce89a3171426844cd8b8a13322e1c5c50b8510e62e28438822f178408b41f183e2045a0f0c1e1022d160e2c1811683e707cc08b45338a66045a2efc5df022d14ee29d81168a8b151408b45db8bb6045a265c4cb022d17762ee8116898f131c08b44c5898a045a2ebc5d7022d16e62dc81168b6f16dc08b458b8b16045a261c4c3022d1d3e3a781168b1f163c08b41e783ce045a34dc75b022d15062a081168b1b163408b468f8eaa045a328c753022d07b60f681168a7f14fc08b40018e921d54000437b8d162a6a177c69d0ca1063e2fe8433031d0b161628717181d0b164b289610e922572155c4e30a1907f62a18af6839f0c343ef408387621a6a000c001022e0b14435890f0106243447b882f11fa270459788870b2e27340778317066e08746058717076607f41c888a5044e087c4838cd9039e0bbc34741cf839e23dc417854f158e1dac209837b11f60a9415584bb0f311a3e5e08df10d3a276a0fec001058a21ac18b8337121a020c59788870b2e32844838227114a39ac38f872118961a3c03d81fd0312061c17e8790858b045c43881d1186e30a459a82c5113e24d40758878966b2cd4438899d107a045a59ac87101c2045c0e88001058a25d42cb8b35117a0e443b08e6b0d321c7c3908d9b07ae0bd40fe4b3590e20b1449a811703a230a461b81cc858b045c41e887083fb01ec1c88597058a023404981fd03112cb60e883d705f230a461b887901de336a438c117000221b440d8871096221fa1dac3b107692b9e18382fd012d2b4e52d826115ce291246ecad300910dfe151837f11b92cae32f8d0e842f085c1614473865e11ca58ec3991615274e119825f0bee274a4a7c329129d2c6e35583549633197456e479b83de1e6a1acc53706b12c5603082888bb30c9c5228b9714b627c42ec814696230c9c42a470b8a9a019c38546a78d4e20a40338434944b09941868a2513e2218257dc2df0d692be624b849308c92bde209895900e22bd6271850a95e331546f84ae18bea0fd22b2c04701121592500c413191a28042864ac381121c024c5c4330a5926263488656920b0c9c66648cf8a6e329a08bc11713122b0c6198000912b17dc17648778a6a190208bc117119e262456189051a9e0e3c44a8c3310ee2fdc4c54ac38eb226224edc50d16c619746c649878d1617c435f46c98a52099438784e70d91254639783e28faf27c44d6436d8a861f5a05dc25d15ca0db41dd89f114f6296c05780bb16d5248652d814c822f262408b8ac2909717e442548b59b822a7412d81051845212e294832d0e0116d62da804b1a49045e1e581171312261c49088b50e92000442588769243248444a8c3307960004597887692431a641c88a2b0e421c7c6f9831713b62b82425c84b124225440e64ae9873e06ec1e8482d84ca14a4416804906d6013c5f44ad390c201844f841179312045c561c75912090f6e1ed809512d7047c1b2411792d6262408b8b249583314455fc11f012d06065318d6918e62a5c045818084eb))))) (q (q (q (ReplayFast.packedGroup 6 0x186430e865d07ee108458386d31b6609d44be42c781c213c4163830b02290bee17d8ba511d726fc5a5821f0eda1f0c54d48cf89e20172414c7ad11e11fee0f880968f870be417b87728f5b24b442b8b4e8f0b040c454462389ce10541f945a784a2190c35586230bfa169a3bcc1fd021d1b9e3738abd10c51d06347889a8dcf31fc3738887074e04c440f8dc10882255c16e820c8de715042c689e48dcf1b24441889d070627ec5e288eb08211b8618687fa8d932274000889a86070c0c2fb8263050118c604485f1158a18c423b46b3848a2c62054c0a90ba11a4633286b28cab16042e8451794960d2227ac8cb10ce231c4ac88d08913019c2a1814e885f26641c788d4813f1a443984003997616942888caf1d3226945438741153e044437087150e261aac1a8851704a20b74214862705da318c32185cf013e1e1404384f515e21de43da848908960154001825a813f16945438715195e144474c87410e2626940888a9f06a20b7437085170c4e318c2e782510d5610a41768643085e028422584890f85026e04d809f0ba502a605485ce885f169454387410dc21c4c28b842f0f9e2d1231ac3a7002518ce53789fb180e203a2d3c08903e915f600087528a4b038c14983d71a322712291c6330db9007e01e88d9126a0d34294870d0c92260421583370dce0c6419f8b510c5a0b7400f876289e71974529439f8a520994387869d0be21b244188d7909ce0b9c5078ae70d8a35aa159c28d07961d52146c03d11b200044cd41558856013c598403d851a00f45248990807b13cc01e887f01c225d4146899d151e227c0e1892b117a148c5358af3043a0f5c55a8a4d16160bdc17c867f0d020acc1fb839f159614340aa856f02e1148e146832710a20e6401e887f09e60a344ce8a8f1616227a279c99d119e243a26cc70d13e22de4523428d933a00f443f88cf121e23d46cc838f1326227a072cc1d133900f649a885f16262644146897501ca1bcc01e894707fe192c4ce84d903d6227c45e85750d022aac33f85d6834f10ac2f283ff12662b3459b8629154e067416e8aad095500f6072828d12ea019c29185450a7a260426a81a700e200f42798b61113e243c2bc81cb09ee17541fb84b51642117a0d3c4f3113e039429488f50a4615140d3899c8a47019c07286f31b4a2c4c14685230a9a28bc31a828705ea34740a78095037215f2291c52300ce039437985a70079148e4cd80e500ce1bcc6d28b13051a197c51785230a4a1eb40a68d5103722cac17a830d0afb0f5c48740e58afa251c03380e507ee1954414899b0cbe13142324829933a0a344ba857d128e1954279889f0af203941fb8067119e243c0e585d5096a2c8423246558afa251c033854509e6227c4ce81a711ea0c9c5798d510236051c3ae81f6834f233c4e3890e81cb15f44a3828d12ea039432a85450a7a26044ce84d509b2069c27b465580ce190c58989910c8a266c27f8d1d029e1d7404b44ff84c629da07bc32704ca35e441440e58afa251c07b80e5113e019c58989910c0218242f2821d0a9a2d341448655121e0bd46eb88f481cb15f44a380f7162626441468975126a217c30080e51a6103de27980f7113d13ce4ce84d9871e366207bcb1313220a344ba893510be2aac27b84ff09ae136427980f7068222f40b5899a86831a0433f834095570a344ba8579164a26722bec28d12ea2c4c4c8893510be0ffc325899d1b320e341c788bd113e15d4340867f1336175c2bc868e8aeb192c1ff86011b6e03963048c770dca17a401380e509ee1dd42ba857d13b5233e1c18d988d5317dc13286608baf13dc27f84d709b203dc2798341844226d2146c5d7047622f46a88d99068208745898991126a0a342f588cf023615042a1898110aa251c32285e5085627bc59b8629156a0b7434086650fd62aaa146cb130bae366453588f50d52243c58f81450a820a344ce4b1f8d52175c6a88d9900ce28342a1811913ca053c0be875d03f616344ce46a99b320e0c4ce45d79ada0d1c5798313065223d4400805b0bae0a241428251164e2c7c48745d794d635b41a383291002309c02d8af311ea3664589899d07060e3c487889f0d52012c4e385d68d5317dc4cd45d78a821424354814f0bae33d2589c99b16262d8c4ae8243120a20041948346920b090c006805b11a62414142830104d52d8e12185f116c602244ae8a0b16ce2a5446982f504ca23d44cd8dd7061a243a5b3c08904be2c644004b6392ba090c1a386fd06522b144004b6196c235445794b6182361762558c11b1d522ac404b402b805600a419f4af781f213fa166c3b1063a2edc5504205862e0dd41e783d1137e27344e082cd040a2bdc013876c907f1c2408d883e96a3192465c4b4f8736004a429c11f028d0b5e38b8376831b0c5c0c686eb019a1dac3b4885306ee0b5c3c340bd811217c4121861b0066234c505814f1a3a0b8c05e49f5864e39322dbc59d13ea16da31ec229080618121e4c63d01fa0f225a5c39f194515862fe84330ac11fb62c087670fd90d0e2948342855b25cc1c182ac9417022412185f1141619e454a4b4788562cdc1288cc704fd1d0e3a186dc8d3b14a434e4b45901a1aca5a1c1f103ed2cee2b385c2966b2d7c6fc49a189ca160c4d04a7f870227ea2b5c3270a521c021abc30b17f20d5c00b437b8826) (q (ReplayFast.packedGroup 6 0x25c415fc89b16d2235203ec1ff07b211ac03e84f10a8e0a8634d82698eb2266203ec3df01ce04c415f807d028609fc1448251009a1d5c188407d857e07fc1ec846b06de01f42a3869b0eb209a203ec54107b20d940ff83690de22a2c5208a4508d60f7c073896f0bb2051c5cb804f00b60dac03e89510eae143408783f70f1e250a03ecab1072e01f4286842319d611c4150407d9562025c1ad807d08e2085a1b7c3d903fe0da43788a8b1482291415f846b07be039c39682690d361b542a3828900b6018404b891f084614341ad836b902e1fd472a880086b72ac406e815f0b350afe1ec83df03fe0afc14086470512234c13080610286025c4d685d90dde1bc452b861b0e5a13044f58268857f0f644b782bf06ca09dc0a342bf857e196c0ff83d908d60f7c4b780e70236047c0a1827f132e09841b189710a820d6c51d861d06d6254437a85f30b8a0fe43a3436b8abe10e21adc5c911150c460818cc1128a0bc621587bf0dca146a15fc65b03fe0f6423583df01ce1cb43058269023e050c13f826106c618844b885410b8a0afc37b87230e4a247c62742bf8e021d1c272843884d32a2c2e2854112e107fe0ff826904fe2b4c1ae814684eb1a6c2a2804c84d302540ef885303ff0c9c197832d00b620640ff8001108907fe197832d1cfd039e41b88dd0e16250c2948265106e09a44be80e710a2194c1b58399077e018408d899b04fe1c5c5f1894d0e7a2354355831703fe178c37584d512e215043cd40e7928609d41348435109a26344be883704ca0c4c37f8327065e0cb446a801b003a016c13f821d152200d419e899901ce25c40a288c512de25441ad814681cf215c26a83ff1a0a039c27b889b0ade071c1c481ed031109a61328ad502462bfc15f8327065a20c4522826912e2235400d898d0f3a314429d8aef11350afe56a812304d2394a13ace030c920816426883f0d3a1c244188851086a01841788ad0831b0f2c13a8971133202742c680c7062e1eb4478818d10f61504379820512fa0afc4a18509126e27644c68cdf06de006a15fc999013a09d44b8818d10f6031c163858d0a82257a102c09d04ea25c40c6887b1332066e2c68898831b266404e892d10ae2c940c0c71707420812063c999013a24b442b8317137e27345528b24813b266413a8971013a0c2c0c0837110f6063406388b90f5a258c4788a2b11362c8c4e282d110ae19742f889430b6a25f40cd842b136626c2063c37110f6031c59182bf1135031e13a897106e221ec0c0809d031a17c432e89430336012c4cc885705ee1f0c06385b5062225f2063c85704ea25c41b8887b030202740c685f10cba250c0cd87c305ee012c4cc892d11e212bc4de80e9018e038c4be8e351135066e65281c111e20f442da819b033e33c44be437193320274185827512e224b442b81d107a221e41eb82d101d6226c2cb8b4b1bbe22e459687c2831b06044cc809d061609d44b888570262063444d85971c6a286c6ef897d086a250c45c82bf05ee2d2c3e18311937e031e3d8877d0f9617fc4968857043a087c112876d1246103419c8e15018e10ac426825b16b623c215fc18113320274185827512e2165c6ef88b91c6a25f450d8943026217fc42b83d70382074c4df8a9b0efa1f2c4968857043a087c112876d1246103402a84dd0672112c06385cb0a3106364e2839916460bd404e899911fa063445c87ad12c629b44788a570dfa2c544d6418d937e34344968857044a23aa0c0c09d133209d44b886430302250c15f887b0ef2063215fc09d04ea25c40c089430826190c2ff8999125a215c43c80eb158e226c2d585970621063620985ff130e1afc5638bc683030604288809d0876192421a884d105106064cc809d061609d44b8897d09c606044a186490e1e20a20c0c97d0826259c527868b157102764c68aed131a02740c089c516460b4417a87ad11e209d44b8892d10ae2cbc2588ae9137e21ec4cd89b1043a26bc5348099015631cc37f832f0036316c613805b12fa250c13f8b4704c906063d688f11172266413a8971125a215c44d83910b2e12c44df899b043a08ac111871d13ce03c42728ac702b62b9c0c08a3f057e00cc0b7418184ea25c44cc87ad11e2226c4e688b907221c744f380f109ca153c3838317125a215c0c0870110f6178c0e889c10dd606341eb876f0f12028c4aa85130275027638886e3131a266413a8971125a215c4ec8337067222e4229867d0cce28ac44d81cb1646271407182d105261f044028d070d0602742bd837102e1114e4c686e313b21eb44788339066e088c115821d133209d44b883cb125a215c229889b01c614943ba85730af61c644ed445391721b7c388898d0722279c2cb80f10ea612e42728ac702b60fdc57386010c86043c701826508a60a0a292c98d125a215c0e585248f1f3aac4be46d38cba28022e4c245083a1722242cb2f10f51086245848508850e7e0f881e1012d0dbe378839f04ba10ac3c742fb89ce0fca13ac99901c221ec4968857119e266c5928d21113609d44c682fb11721eb41c888f1137e2d2c0c08ba5043a0a4c54d832f065a0bd4554801a85f709d4163caed13190a9e0de859906dd09d64678b25125a215c17d82c7119e2c94690889b1336038443d84f111721eb44b18bff0722377c15388f10ade2db44df85f3043a) (ReplayFast.packedGroup 6 0x4544a38c731276046c0258ea1028e298c0dc81f1111a151c2bc8b41189105d605d816f1282046c1978a13028e068c57688c713f605d41a3821d149a25141fb8ac702c105be08d832f001223ec0b7893b1426051c0dc81a307a20e641b48dfb0e0e1d720b7c00911f6257446384f100ba251c0acc317067203e4531888c82870bf40b7413f865a31ca05dc0bb1285039e1968a69061e31ca05dc0e70176231a073ca1115e5039612e8233050902ee0008944806b016c5c240318036002447d805b00c21fd44ae832f0236231c6398947006209bc1b28399006a284c0a8831705ad00c6030805b00361fd41978c73128e002447d803502360cbc0308a1300620da46fd86ef02be2cd2018c061006206b4140807d84c2025a01ac05d127500c608d832f141e09cc6bc81ad0de2037200dc32d04ba08d45d3864705c20c245af829c8013039c03e800900ce006c11a8cd101ce002403384570206048c03e827900c227c400d8213046a09bc13d80971ad209f405d86f102860514018821105e61aac10e803506e22f644bc4035998a10ac1ed403192d20afc4ba401b80fa002413c8457027e01844f883e30246046c081826f04f6025c018806701ce205c23c87f50c9210ac66286ab05e60aec14f40098012048c257400983e60024072801b0982046c03e814f03ca00d412182451032205c5b4880e806b006c0a781e503e6002407284c10236040c10780e700fa08740ac81cf0ea20dac120803482b3006c3cd814f03ca06e40ff807d0982046c0f98a91001203940738071041e09ec04a8287009a117425a84d108e211b411e81590e9a17542bc889c82b30eec0ac829f05e507ce107827b012a0a1c0f9865f0012039400d84c102060c441df899b096625f20f9c07d046a084400d820f04f6025414380e7009a1b3c0a78a5b07ba0bca01ac1f3119a224c07c803483e707cc72a82ca83e712cc4a340e5803607cc0a7401b81ca153c00d40e5841e09ec04a8287001213c403e80e7046a03940e7854704e9039603e8235041e09ec04a82870012039c026854506220e641df80e512f90c461b281030621006e107827b012a0a1c00484f101ce01f400d8245095e040c13a85470cbe0c464be84b315c6266200dc817041e09ec04a82870012039c1888103159a10ac3fa865f00350c4640b836507320efc4008be30ca5083e00484f100fa039c130825d095e046c08f81231522025c03883df041e0c4400d824111a90c4603e8261095e0d7c073812300e2047c04b825d02362a4400484f1041e0d8c13484f100fa09b412e8a9104c2025c0738071041e296c1f18311066601f4136826114b60f8c12e874d072e08f44224363801213c403e826d095e048c1af825d02362a44130811f012e039c038820f14b60f8c178c3891331083e34d89110a8d07be20d88d682d31d5c44d40358af22cf2004c009041e05a401a854f104100d600481691472296c03e80e7007200d425781ff023e048c04a809700e2246c2ee85471222172a0b4c20f1472296c03e80e70b6a153c0b48a9103de00d425785c90206047c04a8097050e246c128835f06c60bc43a884cd08de11c4249843907f234a43a342f186de0bc41edc2bf128d083e03e820f07b629ea13dc3bd12d507be2a781ef061a006a0f7c169050e09442a780e70b6a205c3fa82f1020612ba0b4c0e70b6a01c42a78a3914b6150c55b8d1f13fa025453d400981ce01f428c80090cbe01c42e585d90a86349c0b4845d03de1e6c4f884d108da124c5ab8ae483df039c00480710a86117469384c7098627c42ed8b5715ca11e423b850682d3349c32e807d04e209ec32183f7152208442e481ef077e05a20f7c00901ce01f410e848903de296c4f882f30d56287c4c889790e2e32222ecc5190cbe25c22e5c071007225c42a1875b0b921e6c22e849309a1146603e827101ce14642e585d90cce091402684af0ea2048c4ba860b12d1199e03e827101ce2084109823515aa01344b4875112ea182e72a869a8bb3039c197811b15fe2a2c4b489751caa1a6c4b845cb8a9e172c2ec860b133e2002305c0e700fa087411a8233009a1d444df88d88bb3172c2a780e70096349428c807d0bb2205c11a804d0eae25fa2ecc54f0bb2182c329c69b0035182e03e80e7046a1a6c02645d99caa039a2e5c519095e1724073807d048a01343a885cb15c626722e5c0e700fa091402681311caa1d5c66045c983e615ce2a0814e8a3301f42a785730fea091428c457380fa08d428c454f823612ba292cbe30a811466073804d0eae2512260ca45124112be5228a5b028d115e03e826f00c227c41b2445391aa196c468440d80ce15140a640e597c6266a03ec07d01ca0f7e13081fe86e3019c03084d912790dbe4bf875712f907fe52d879b157e0522072c07d03fe039c09883db05022b54569827f00ce018463989f1135a0d941e580e5068e1bc41f182bf198223341c487570eb22544396889b009a14245d6896907ee15e457b42bf857e25141adc75712850afe15f8e550d36266215fce550eb101f64b7807d012a0f6c08f8273028d01f603e896f07c627c4030827f06be051a03ec96f03fe0f7c1ec846b00fa019c2a185451a1e115c595827f04ba0c446398a8b16d6046c1ad82bf12f90d6e039801a857f25c41a382be862317141c1838912fa))) (q (q (ReplayFast.packedGroup 6 0x48c02d814b0a6e240429e88fb00ee14ec4608c51110e00ec3848aef120d00ee004812318a2221c02486ff00b6052c29b890100ee230407c853d028e1c34025853103521f5404b80b1017600ec1b240bb8e8a1d72024c0090246016c0a58537120201dc46080f90a7a051c3868ad508d607dc4f180b1007700ec2b188d280770c5c483833b043a089c01d88a50092107a03bc70d02462944004832710aa2b6454c8261194e14f402580731b4a2092039c12309d62ac406e8c49035a159c0b040599d52220a01bc1bb0e0e00dc00a832d04ba04fc4be826f129100de02c81bb0e0e00dc239813f152225f414286db04fd00de01b81f312f2084402c807307de0074132803700ee02ec6d288cc817707cc10f897880ef06ec639808b00b201cc54880ba80e701640f981bb00160cbc08d820d18e6297c030807308de058403b8a13084a02ee538897c80ef01640f981bb065e31cc030807309221264383811b06d209c4136874312f900de02c81f303761c1c4598037065e11cc6398061060e01cc024821d0476083a039c00b0846349c213404988e2126403b8216806f016454883ef116606ec09f897d00b200dc0dd800912060c240248b2b00e6224c071821280e70c241448143152e2b0436c80c280b306ec383819312fa17dc32f8073116608bc02c8271047a11cc40b4059837608bc02c88cd064e07ac4bf405983761ccc00489030176038c09f88171126050c03c8059158108be11880e680e706ec383819312fa17dc32f807308e609cc117881684e706ec383847301ce09be10e8795041d08be0c981f312f225f42fb865f003a35f4466821f844e08ba039c1bb0e660024481826104ba09dc1388af3119a02ec0718817112600ec0398ac084272bcc466420d94c606ea0c9c1bb0e6600244818193042631cc0458061043e08e46b2820c843f087c0dd8c7303e622cc1398275001609ba13ac1bb18e6022c4be8a0f00c21c1c40b811b1d420da4531814703e202fc2a38743142619cc2b4816084e706ec639806114f60c3c4be426f80c2022c00e897d141e0a2410e8795119a08be0f98979127a06ec0048903123a211c09880e319660cdc5ec85c6843f06ec639808b0d4e25f2109c32f065a205c10988b3006a0c244be421383e625e4108c327119a0c4c4ec419392fa06ec0c98c730b2a244403882648327019c0dd86fd06261bfc193832f065a064c466881700e2309c230891112d2151419b8d21043a224c144828505c62b020f9c1bb03e6019c32e883f14e601c44be8211122231cc37e832f0d66205a108c1bb0e0e019c41f807114ba19745398417147e113c40b8c731ad2046c045830f06d229e430a8742841f26fc46641f383761c1c0f98015065a097411a813f129225f20f9c1bb0e66002448181f3041b02ec40b41f3841a06ec6398d7d119a10d442680091206038c44981f30dfa234c33c82e306ba3142106c05b086a2134046820f041a224c54b814f086a2134106889300e6023454b8d7d119a002448185470422177448d4211861e0632107cd7d119a10d442681bb0012240c20e8c3501c6224a060cd5b01823582106cd7d119a06ec00480e3120507ce32d818c837706ec0048903130204c40f988cd123a211c0ffc31707421c5c258873f076608320f9c1bb11260c9c549897e837700244818981026206ec4668327149204544bc85eb068e150410e823b0f2a072c459811b142621540a8871707420de41e982a9156906ee00489031d022602089cd211232210c117897481c7012c07185b5022634840ba8972822714ec3e640e3862e1ccc05d833901f225a419b821d01c604fc2a08d1d0225038e39980bb037631cc19688170df21bf44dc833901f225a419b821d01c603d409f891d108e1c1c59188eb05ea25fc459827f0512050c1ae8097028e06a43a380010c42092c02641bb867203e44b48337043a038c07a891d108e0264045811315d223ac59189c505a226c20bac0010319044e2a08113031904fe02d8061027e205a089ca0f01ce205c02d827f029e09843fd401f869a24d40898175130210ac68681f31002007c081851b03fe1ba407a8338803f09741008d0d085624d442f8131069a29045288399003e0f441e7821d03760bd413f804f088e00ac2d781fe83e734342158935069a007402d81f303fe040c0a341ff98ea331428d82dd03fd07ce686842b126a0d340dc83d707a20e6416881f3020631d428d81ff8ec61ba467b41f38eba37ec15981e082eb16d4091870d12ea294407c8d2110020ce429d831316862e7a089c89f02262604091870d14a239844004113926a217c098834d085605d44e689bf1cda009c10f876901fe1e5c4998acd033a044a0bac131085624d442f89cd137e39b4013816f04061d940d380fe82df1efc59b85ed0ec902ee19780bb18e60566146899c8177018408d80bb0eba051a05dc06102360cbc38381f306d100c605d816f1156002447d8175118e046c197803102b2251c3838c7306d201840f9c3991d3d0566197811b1426054400488fb0e2e0e8461d4031801223ec098893b02b2251c08a85ff128627e40188a7482eb08ec6b6416f81760cbc00488fb026205bc0308c73128e05d4463895d022a16d42f5893d17d615020bac16f15da25044a189f9006105be05d832f001223ec0b7813102ea) (ReplayFast.packedGroup 6 0x1c0445280e501ce22f4455808f14922294450832702c208540964161914a228402688b10ce605842cb8bf7110105863988bf7185d023e19387010bc6023c5618501116e143432583f70c0a0874096cbf702c1039e19387070e02039c096808f031e152c619418f864e21641328342825b1c1c193812d10ca29244fa8347063e0244239412d81ce04c4619854b0e0e0c9c284850b0972249c0a2818e81cf22ac073832715e60c7c5248d5d01222bfa073c3270e0e1c042f1808f1586140445b850d0c960fdc58740e5914a228402688b101ca04b407341a78c46143a0c9c7491171063e193872f069105866178348829b2fac09fc68f117104b64328327151a30bc0e18af314d608744b0812d104629341fb850b0a1a14fc2b789c516462d2c2ea839d015626c2096cb1d10a1048e2a6818e823f17d427940e7914201344588a8d114a0394432839500c622f453583a11396163c29f850881cb228405dc5430bd5013645088a509e22594026805d117a27d407283c51372386c05d835f04ba35f43fe8d6d1d4229240a3821d0a7a22dc05f826504e201c402c845e81772294278805d117a1c1c4b2847313ea0c7c05d40e5914a13c402e88bd0e0e25941938369023636942f340bb94e222e2026c8a1115625942788327114a00742888435119e22f46b48c731b4a01840918d6d0ffa097407280e7017601345d3811f0539048e18f8ea10236151c1cf8146823f22f4383801d0a2213c4193882308f61c8c08f8649034e22dc2f9895d09dd047e132874a811f212c2948b530a1222042c98585176a023c41d856b065e22843fe850b00662cbc43286bd1171045e069810d0f19044e32e828881c71bfc37884e709c621cc1b440c3870e3642048c4e700c60c9c383871d0e02024423d867702c220541af812709361d1a01cc039146903061de89f1012a280a05dc5f90e961a92058c9c711350206617889c80fb10d41aa40778a821bcc2c68a910a1d01661fb8a4c80931d740fd4037898a045a00dc2650a5200742888c7313721bf41b2812d157d003600d8131001a045446c80370e9e2352006c0370a8200340308049012e047c0f081488093003402d8067006e150400d8059009201dc40c84e71c8901de0498ae704c20cb41188297043633ac516405980b6019c2a081e70b1e05242878b930846060c2378ade8093003400d803711ae016c03385410012163449b850f08460e4c24c8730801b00dc2a08009029634740a7811b03ce07c404b800d103208e403b88d70b1a24dc1c98cd311a9003601b85410296046c0068049152201642874049806e150468e814f03e2025c130827f13c6012428480598b1a235a024c6ff0de226b200dc01b001617fc01b88d508a601f408f81e1173e15043a78030803717fc00d811b023e2354229807c803701242ff803711aa114c00d8819065e0b142a084e71426052428481e703c2160c0b04049806e2364383804904ba2064197811b14be31cc1b4806103e201640b288d50996283c53a80b10102030a058c5ff11aa114c50786930e85012601b88d90e0e11cc40c832d14a231cc03081f1009215cc465407d941e006c469881880ef09841438a0f11a901ce488803914f1012608f811b02060074288804900ce197441f8a7300e2206412280c100fa0a12024c511086a231c5b7884c806f007c01b403b86e61b8c1bc4037803a2fac46c401f91aa1d2446b401d806e048c386803b0a7a0074025826514a22bfc02483f0803b00dc00e801f065e2bfc13080728063232c02e88d8803b007c01b81230e1a01dc29881b5007614dc0188a510162208423b801d0b86203c75489b8816300dc0918048803b00c42bc801d1a4200dc01d853700ba048c38680770a6202c42db88d8816316dc01e4077806e1bfc275870d0246294437b8a090093016c00f83991d3e007201dc01f007606e471b801c8077007c01b8123029a2e7c0338061090e2b5413082650092025a018c01f006e1c34091853b0062121c56a826104ca00ec0fb8097081a01260da804b173500ee03081f1029900c601b853b0246384a00fc0370e1a048c23586ff003e14ec243852b173e16e40f88dfa803f00dc091881d06ca0984128846b0e1a1e2c69e801d14a200ec2f286450c5a10a459f859d009227dc00f881918a2220a00fc03b006e048c40e86450bca0d94128801d0b6a17fc315846b0dfe18b42148b030a7a00c402483ff155a2f6459f859d07d2011409881150e1a1e2c00f8d9d0f8a088c2df87751bf629940308ea6809300dc23586ff0076048c40e86450bca0d94128801d1a7a16d42ff862d08522c0c29e8131022a0984386878b14a22084465897518a2038c448403b807600dc091881d0b6a0d94130846b0dfa34f403388ef0a7a2a5c24386b312d900ee00e80370246207469e85b506ca098423586fd0e1a1e2c528804b167e167401d88211196314444880e3022500ee01d8c5107ca1f1c40c83ef08f211dc2368809174a242462788eb140e1ff201dc9f71106203c44b8245113a299c0c6401d806e1c340918a5100120074412832f15fe1e2c653826104ca14f40258072803b002403b88c1105e1c34091801d00b6051c0a5853b0a7a14dc47d890100760234049826103ee37ec18982e504fe0a1c10e82450c86241c1ff8257067a1f140e3403b8012)) (q (ReplayFast.packedGroup 6 0x202c2d187ea827f1a0433f864b07fe31642eb41138a661dfa014c029120e083c394872f121630743478a4911b631fc48184e30a1a107408983290656222a089c4e308ea1bbc09f892680531ca4397820d118200bc443890b183a1a3c01488db11ca044c0c2864b0c8a23ec294808f150a03da0c2c02911b60c9c38b8193120616942ff8c0b150e32246d88399035206141fb841514aa181441285290bc627ca0d4c903064e20bc47d8d7f0eee204c0d483f70a1a134c37887da835317fc52a86910c11064e51e84e30e1a23ec28687010c962f72089c02911b6239408989030052236c38b85ff19121aac03e8a5507ee0616047850c80fb17e413385290c9e01f2089c32909c61c34380821515e500a647b882f18fe240c51e84e3113223ec286886b07ee00a40c9402f809a00540d4802f071223ec1c4838f1182165c57689bf0226241a017c015005e0d6c47d4063862e1c5c1d88376805f07c4017820f005e018c0d4804d0eae061416388d4830f1bdc38f8721102214320c2c4130309058e11a811e805f06a42cb802f0352058c54688da82c7165c51e890318fe3072031c1a90b2e371420781631206071c03188db18fe08340df8c1a80c7083c2cb80630a1a1d4c37b8d0082c7103c238846f0b2e143446286f10dee139c15389e703b612840b18186802b00540d4c90103431d5c4b840cf8e2e0c5454e837703921cfc6058337019e156c112876a816722fc63f88cc802b00541c4838f041d00561088015016504d628681a10a1d02ce3ab859711aa00be0ee81be802b08443a681f10b2e10ec199802f13ce1bdc376830b0e4224dc2868b930312061c3b081db148607a41f081af15be152c4c58531001600540258069049e02be131827e805f10ec2cb8727026a00bc5fc8a151b8606146f8861509ca057444580af1c6a1d8403f808d053a02cc4e18b96816706a419681ad06c22e9a057c597087604d40178a151b862fe40c28df102ba222c25c84e50c2a183430887270eae152c109818900fe02cc05782170e1a06b210bc2830432307447887170769084e2cb843b026a061450a86150c2207a41f08069051106162cb8a1517f22b1c286835700320fca09ac5970932128448f850f0ec20682017c43b0eae140c2cb81350a1a143c27184e70a961d840f28185005e01fc0458162805f07940c28503005e2b7c0a341358876165c09a42118c0e083e460820d8002242a041c717010507c63ac81c78d1e242a0dfc50d118a068e27385168343138c2a5418f84c61f7a014c1bf077200a209fc31d07621c5c1bb8bfb0881013645d804d114a1d5c45c41359726108c0c381890016063a097c4e709c604ba089c21d0da503c623d80f0821314fc4d040b78cd63202014c109175616a40d04023881200a4011813c809b013445d405180ce044a026c04d1146229c411813f138e22040f88b4f0b2e22846ab80b717f2014445582430da502de0e38865016e04d445940b79aae165c5aa84e31156143405b8b9308e211ec0c481870846068c0058162838f165c0e341f1809a228c09f89c7110207c41cd831d114e208c4588351059e083c45b820d07360c745d28337194a0f4414980a70ee5083e02688a3063a229c41185ff041a0cdc1018909174a1d92106c8a11aae24fa0f9c0e1022907c60268dd7114507ae31c874683c31e140a341af835e2cea0c9c4411b82064c4ab41dd94660d2c53f8a908257138c2998508816f013445181c710ca014445b843b114e208c1d7812b114204d445984e3016e22f46e0895708821dfc299867503270b74325862f17aa112c22180530c4e277205bc04d11461d34452839b1616220405b87491cc504d602688a3021a2d6454e88bd0e9a2292095c8b7038e219402688a3063a192c21d88a710462d3c452874d117a0ec46e08a9d12ae110459c82dd1166138c3bf8533025604d428683f7089618bc5ea412b9b820b7454e8105063a2bac4db8203059a1ab445a4051809a228c0e3886500a20c740c988bd076207740954193832622ea095c2ab116501466f888bb00a204ac45e81c710ca0134451831d07620774459871709ca10ec1bb81510a72147c3bf4051825622f427283f7038e219402688a311760c2c18e804d11460ec40ee88b30e2e229c1a98dc10e7a1cfc08185a705ba16742b6853102a210a46328aa7088e082402888f883bb013459c88a2825728c409581c710ca28c429988b3009a228c5ac8651114904ae39284e5083a01340e3843b0a9616ec382856d0256012c0ee80db0ffa08642b288b8838f22e445d889911660134451868f18fe1d2445e41bb91da26fa03bc321190d0136026807711422a341c188ba818309942a680c080ef01dc45d41b58a5209944188366835b0cb46f641a98b2e0e243b087ef0166285403f418f83b6058a0b7c251154609920b0c6b505be0b4c1e7414d8c5218b416e8258825b27043b1831919ed00ae19b8d0b17420c6418d802b1345039e2e0816e809b22ec0268077800222e2026c8bb009a22c445088a500ee1c7445e83a1151a30bc585886501cb17ac292801c80ef228402688b100ee023e273832714960d1a03bc8a51142013445880e501ce22f403b870d029a22ca03bc8a1009a22c407280e7117a22ac1938701011e21940c78347003a085472a8076811f2284193804d1162) (ReplayFast.packedGroup 6 0x59c43f874910f5030606081b4837f0924026419d849a11f456e416782ce06fc43e83a103ba06740f488630b2e2f8c1e888750372138c5aa8d33031107a61d089c5037d06760ee886d103606b4433887d037e059c39983cb10f6067423a85f30bf50776436881b035a219c43e860f037d072634386970e5506fe0d4887c835b3a040ff41a98d1e21ea0cfcc190099047e27184e705f610d4362811e833b0c2c04f8752832f1a54026403b875a18fc16a803a82f7003445f416d8cb63892089cd9f12be1bfc27384e5093a2a0a088c019001e005c1f8410b81fa0bb2083c23f0099035653d826a81a30c741d88aa0815336c405487868173223c13280b88197038443340c387de186a05bc45900d1026e14d829905d207d2043ca3313f61eaa02ac4e3022500be18b83cb00aa2d74017405586160c1411f869f1252030c0bd89de807b179401e85e50c961814215864b154e2cdc215864b0bca18a416e8221004a10ac2f2864b008a18a430084430c5e1a0450b81dd160100fe01285e50c960bdc04d822904420ac430085e50c96011459b842b07ce0fec043803f08922c0406584bf033e06745c387e2807f192c2f283e7166e021c2158629007e015406580d1016e0d3c28d40d18dd21374289876d06a60e943b940cb8856232428e84dd0eda04443b94055807e0fec1f3842b142e015464888c880ab00fc3be876d00aa041c28d409b81a2032c20183fb07ce0bdc21585e50c9601143148ab5089219fc06a805502162e540b084ab101616b404d410b8856232428e84db0216278206ac67f07f60f9c3bd877d0136324426d88c881a317943258604819700941fd84bf0fc21f9c3f183e705ee10ac2f2864b008a18a455a8b010cfe026c35a85ad0e2a0eac39f40a192e21a3c4b9409b8cfe1a043f5403d8c9618f2012c025138a034417b80250396192c01e840307f60f9c2f2809b01aa39e4652819f032e174c21e8bd10c52028455a867f0fd6202c57d40a184420abc12c876302da1ebc06580cd016e1faa04dc64b0bca02b4050809a81ab17943258045007a0f9c20180d105ee0be43b987b10f0e00940e581a904221ddc3ff83fb13c219fc55a8221055e09643b681e9074e16cc2e9843d0c5202dc06680d502d906a62f2864b008a034417c82f70eee1ffc01281cb007a2f4459b862b087a06a42e987390b6503465918024813710f431440258c96009417b85e50359009601e83fb07fe0f9c2f2864b008a0094314862b087a03443d7809b0baa02b42c087f30ee219fc55a822104b2026c1eb8ca505f21e1a068c64b007a17940128629087e10f431581c908060fec1ff83e7008a083410a87b50f621edc10986eb04161da418d80d1037e276c05681c103a61dca056c0ad0ba906fe2f2867f037e19ba109c5e5042613843f580cd01a619fc3378cb3037f2ad4152821d185a06fa10ac64b0bca011401e83e707fe0fec0e480250c5210f4106862b0806084437582130fd619fc33785b1156a0a9410e8cf3037d08363f4820d0fd61c4c2c085d50b9e070456b8bb28427155c2a985ce8423082c6478258841b15642aa85ce804b192c2f28045004a119c0d481c103a612ac0f8c5a10e2a30120d4c03d07a2028632581a908ce179402281f10f62028425587390e6e0e9c2e885d30aa610f43758bd104160532050c64b0bca168c05085d10ba615542a9843d0dd6082c5e841f1901a281435a41a99b0212ec056c5510ba502860cf83a50ba610f40a6409b8382074c3c340258c9600f41f383fb07fe179402281a90cfe192c2f28045007a0f9c1ff83fb035219b435681c908062ad4110809b0f061fa42c08d81004a02840e081f10ba102866c0804507ce1da435687770ee61ffc3d885b30ba2173c1e6843d029a323c5c380d3016d026e02287af0fee08342d9878701360be40e984bb014202b2106c1c1194a053421e85d303e3067c1e841a98fd61dc40d4880b0fe60be435a8581155e27820e4c64b166e1794215862905ba27bc01e840307f60ffc1f3804503920be40f48203156a19fc3b889db19ba1fcc56b865483d310ac31482dd13de011404389a702021e1c3b48c8f09ba02da043c42b0c520b74022814d0ec61ed426e808703bb146c0ce88c88393192c59b85e5085618a416e89ef007a100c1fd83ff07ce01140d4867f0cda2ad415c822103921d8c26e80b701a2146a0e4c9a707ae074c3c041a98fd61dc44ed880b0fe62b5c35a858107a6360457e403d8bca192c02286050c020874113822904420ac433f8681007a06a40e581d103921fac3b484df038e06fc21589ee838f15c427b41bf838e077443489ff037d07760ee8dd7110907760ee89730946232a0eec1dd1bae23ca0eece351bae23a20e4c1d3038201143c381ad835a0f3a0e3c01d15e6219a0dfc87b10fa1d2443f41af991623ca0d6c2df0f4506a62f2864b0c0218140c9c2b107ad061616d8258807b192c2f283e907ce24b449886050886089c15888c3030a17343a483d3074200f20c2c64b0bca0f9c302822711860874498867d030a31644448919071e165c50c41858c96360433f85e5008a072c2ea85d1030a0fa41f3897717a2181416e82b107a6067c39c84aa830b1a0433f85e50c9601140c2843d0c0a08a415a817102e6156c0648340830b17940228bd10c520b745e586b50956)))) (q (q (q (ReplayFast.packedGroup 6 0x207c012804910c6074401186030c2608840ab82f705f239e43c388e70ed236a409e4157910e012467988628047221c024886303a202040d68897010a00940ab868103e2008c0c98a4c83e306b444b80810cfe1a0444381b1113e22243e481f10ecd01260d68897010a221c0408157004a223444881b10a8612240338d1d009106c644d8749113902060d8808104f506c63648882835b095c44281b1110606b4083888702ae22442ff80851112207c44d8267032e196c5b28269111a012c30c8df1083a178c2fa83f5018a27344df8087004e227c3b282030f7e37dc449425783620a7444141b1835a226c32d808104ad06b6364888304860d2c1a380e30dfa11d444d4169832e195a042c0851135021e0c081ac810b021444180011139021644381571122021c040889b0bee038c04288850a520c9c428826510aa1aa407b81b1079237fc0fa82ed15021484226410b89c621da042c157112217dc042839b063a0d4412886611bfe05a453588990a12224c2a18525086a042c44f41698736218c1e881d10d1d048e2a6806702461d7c4fe415782d2227200dc5f704ca273c00d40858c6e17f444f86e7112500ee18b839b06a2096c042803b05aa055c38d837485371c6448b4169853605a4443429b89e2017414d889e853b221c444881f169d0a6e3a4889a8533019c37042978d0611a4403428d861a1e62029c2d1027a075c02989b0850b14a4354427f832e36220dfc87d01c225ca06ac0d5050d03360668788803319142f283cf07a2345c0538d06801f006400740b1837e02c430e400f802e003c0d3c833108105b60d38508809b05b40264035806a013204dc2a3013500a61518028802b0a8c00a427d94c2013213dc6330099092e125804c84f328ac026427786fe013213ac2a30c4909ce15184f884e320e4026426f973a0132136c735009909ae3c9804c84d314bc02642678c3e013212ec97b009905ae0b5804c84b32124026425789f601320c5c18b0099093e495804c84932fbc026423f8d86013211ecbc3009908ee344804c847324bc026423194ea013203ac075009908be15e804c843f1a34026407980f20132104c3910099079e182804c80ff0a8c03f41e18586013203dc07b009906ae350804c82871a8c026411b85820132087c2c90099038e1518394817f0a8c1cb40b78d320132058c69f00990246184804c80c708ec026402f870a0132008c38b0099000e008889b005e02c446a800311e20024242400381622354008889b165e2664031887b012202dc4cd83b1000625f427185370efe367c7228ead153902de3a6802e816302c4017406380c625c4017801111362e0446a80b1845e2662048c269005d018e008889b005e23c4004887b165e235465a8998805f242c008802f016e02fc03180b111e1018e4c680111136038c43d899900c61c1c0c688d5064e004444d8af3129a3574585839910a202441b340e3831a235419385eb15e6150c11d894d1286013408d802510a902fe05b898d1216004444d802f031a23544b880e10af2017443d899b016223c41938707003a31cc288806115e608744a68257023611cc4a18855028e09c4038810f0bca02fc4a98604816f242c0178011113602dc4e388f0816f063452488d480c737744cd402f9216063446a859f121600bc4b8805d164a2662019c6fd10b100be485818d11aa00cc43d802f071a2662019c90b031a23542a08a6b0a1216344cc402f80220e54592890b00222fdc44d401183c2004410f88d4802326643ac801110f606ac4cd8165125a215c01788f1076212b403189be805f0f2c008887b0356266c4cc802f131a2bb4511804d18160c5c4968857067227045d183b3066e25c410e88ff0526165c1cc877303ce038c04c8a430a1a14241308143050200cc05b4063862e0ce406f80ef0762018c5d586af0ed5079e1e5804d14460e141f1818900ea27c20d5c1ab03c3079c48541ab8e9a2662067c8d5031a242a008c1e7121626643ac899903ce242c3a6899b001223c41188165125a215c008804f8762033a008c1e71216002447881ab046226641c4874d133631fc4be8a27128614dc4b8831503ca04c40b2892d10ae013449c839903c222a431f84ad009e1c5c4ab8c0b08820b74514837d041219b45ea82950f761ef43e7801108d1079e0c682308357079c4c681ab11aa090c217834a8357063448581e50f3605240a7818d1216016c178818d12160024478810303ca22a41cc824907c6127c0d5809483cf08e40f38149020608f40c6890b001223c418a823f13b201344548399127108fe0c682f1121508f611c81e7029e016c11e42398bfe08e44b8823f11aa29ac28585091c8a28ec0be859e847f08e44b8823f11e206344858ce9020622a41cc82491a5a0132124c385127108fe00485eb1216027446a4239847205240a7810300b6019c4a1823f11e20024485809d047908fe42b823d031a242c0bc8227009a288c4548385180508f646a842f1466164211cc1e512160274118c8d5085e167a117c38313f62534208421f8702167a049c09303be296210dc2dd05be18fa10cc5fd0ebe10cc033854d02462adc4fe4217803a236a10aca370ba5084e3bb87e484230e0c4fd88ad082108366e0873d04a22c6a105c16710d507fe1c6804c83d321ec0da875710d507763ab887a836b) (ReplayFast.packedGroup 6 0x15bc347867d093a0b1415d885b126202ac627823b131e1a6c486809902ae045410581c301920a140ea88f281932ad41e883d7044208a41d483ab05f20abc3b9817102e603243b64115822a1a3c33e82c5057602ac4c7869b121a026432f853f098a019c23283f70586191458241158d1e127415d8c4f0ce202ac4c7823b058a19f42b781b502ae1a6c34789450c9624c442d890d053a094408a88f3058e0a1208ac3a7022a0f3c1e889d105ee06443c342c78c96179459b860112fe0fdc163429d8d1e2514325866310b60a742f28ab50286180411083f707f60b2c163897e8597179401f8a1711922d4439c83ce858f14cc57a429d8bee225414e86608587019c24480ad073d0aee162868f0b06017434d890c8143059c07080a0838f070c0ab41b5928a263c4b9864b07fe320a0bac1c7036a025a088c1890dea06040ba811102ed0ad600b815f09d906ce29a81b2840317e45cc410b82160804293406f8d0215ec03783fb091d02d605a84ce85630c3443042ad8d1e033a152c71706fa304439f429b81fa2252149c53d00e109e62ce81030d8d099e03a82bc84970aac51841df84de0bea0d9c10b0a4e06cc25c81de840306cc0ef416584020ac45e040e382ca038a0fdc16503f5060e0b2859a817f059405f40238306008a008c01100450826104802283b3076401141db83b6008a03ac075004505f60be802280f301e401141e383c6008a0f2c1e5004509262cb8022843f0e3c01142158702008a100c599004505760ae802283e71ccc3a941f18e6617120f5c7330ea9077e39985c283af1ccc36541598e8e05620e6c5bd02b1071e1e18158836b0f040ac41ad878a05620d5c3c702b106a62dd8158833b18ec0ac40fd81fa05620c6c75102b1062631b815883031c940ac41758e4605620b4c70502b10586383815882b714d44f440a9929602a20a1c5e50c25022e1db8c9680e7022c039403f85f200fa014c4f1005104f638c82ba8277135c0e341218cb62412078c1f10e0503be044819c80a3090c02840e7855a01ea063c65b10e102b62fb84fe815717fc15a404d832e0132051c70d0f1502761938850813307cc050405d80ba028203dc0a11201014e15b890c808730340d6403b85b22ee2010c0e1014204c4063824a801f003c0ba893110b60732007c02103a20f5c007818d02ea0f44168885b01c202844df8b4b043a26c40b4826704d202ac051894507ee0b2a010c00f031a05d44e0893110b6038405085ff054e251418b89bf139a0a9410e897f02d203bc073400f801e2bb4492884f039a003e01d81a9131e00ec0d48021004603840508043001e13942c3872502b6216c498887901de07441eb83d105a20e645a589bf0736088c4798a21013a1c1c04c8955012e16743608746801f06a442d893110f203bc0e883d707a20b441cc89c10e6603840988b4b062e26fc1cd8223052623cc51087f10ff2203468c87070156028c4aa8215015a04ec2ce85150a26160414d847f02c2003c1ea872303d5010e161803b8042008c07080a102620ccc1e5815900a6163c0788209008600ec390872b028601ec0c485df049103c642d89310301014e41e8158804303c4090884f038603ac1eb8b0b05a20cfc09e805303ae008405188e68353038405081310e3a010a090c0f1124a213c0e640f183860f5c0e180eb16160b44659813d03ae2fd416340c78356087c0074043836a010c05b80c6808709e45978022808302840708019035100ee38f80f113ce028400c805d164900c623886b8803f02540ef8120803701040218b5b1055006600f80a100ba05644e68909174a2d2c4df83171a42008c07080030e9221f442d893111d6024400c898f0eca196c1008203164e23cc53188d310890066498885b043a03841118293000e1e7c3e087b5003623cc1cd80190075006e498885b10fa0d3400e8dcb003609f426a84a90a35007e00f8030859b1a5c00140a181420b340ac425784ae05620f0c43703c10b560ac874f00050b3e3a48158806b02442fb8034832b065451442cd84ae25ca12ec25d00450ade3478002822b0d444d582b7191d02861d080a113960f2c3998973014215f44658753022a2c5c72b42cb8c92112a153c1090a7e104c262865908b62aec08886b90df60a9a164c53509c6111429384330c82167408185d3027612d45bf42c7814626c2162c74f02b10b0e1e583330e9e033a10cc54304310b0637c8b48802b03ac079801500450afe27285410b06142215ec1890045084e10984bc857719fc6c242b9824e152a15ac5ab17622662159c97f18fe23ca158c58900450aae2c38022841b1bc437d871704190aa60dd89cc854f162c56442a5867203ac0ab812a854706fc486402d864a0c8c016876c853f2e8c480428f851e0a444da429d8bfa10d213dc82f11ee17943228a550c0208a41a0425b8d0e000a12bc749000507c627185351b3d04fe09f8574824714f4033865f0d6e17f4219812309d2118a0f6c00911e506c602d83f0805f00bc011419f8616067a0d6c41306da139c65441938a7a048e2fe81228173213421a8511003a02e208fc84d0be2099404485290e1e2b1408f41578b1e008a042c39f029e05240308abe810307b4011404990fa2ccc4bf4023913622743ab80230e822272011c8870362227c04081ad112e02142f286451112)) (q (ReplayFast.packedGroup 6 0x3dc04e806501f501c6434800f117d00ce16a890d000600ac0c780e1006629ac07f8945018a01c40128435032223ca07fc067025a1224056809080e324340c782d50056000c070803314d625140628025086a0a6c1288b288067063c16a802b00062434070807b01fe23cc0b0801d064e1444019894500ce197c07b812f00e209044eb8141145d03fe07f894500ce197c6eb85ef165103fe498885b07fe04ec07f86810cfe040207fc3ff0276192c6418c770aee0402070caed11ad00f601e88fa818b14dc1ac81731ae100ae12b802a804f0ffc09d8c830aee009a01cc039118902460f181d9012d01f60ff860680ef1014641402b85aa2434015800f11ae018c3d081588057243416a818f10b621f40b584f1000601dc479801d04da235c03e864501222514015821d04f902462f2885b01c22d441e883cf05a6074c0e089b080fb0074288816101fa01f4132803508e6211203bc003138e0244278887d1262216c12e88d7018a26f44dd8013043a08ac11180e101fe251403b806713a9031618a84f110fa24c442d85f7067226f410e822b0446031407f416b90fa243416a818f00f6006403181a30af2000c0b5894507fe2c1c00e8198818b062407e885d018a01dc128829b03620a0a091ca331a860d2201ec1231205004600888ae806710ec1ff8435007a099423980330816000a0d1c011069505f60b0826102f90646132829a81f706ac04b402787fe192c6dc86090c0231dc01385e901f61d9c3d3822c831f26344c7818f0eae241a01dc03b0549063e4c78087059e26320a0c14116f505f60d6836682e709041a58e4302fa32aa0b8c0011219059e37e8be1016105060a081e303ed04be097815995e623ca097cb291bae094417a899905022cac32d8945004a263a096c067017612240218a0d0a8606944c7812f0a1632f41fb80b1161a2932092c945073221f40df8021001e235c17581250dde05846a98086824b35f41b3836915ca09844228af31492049c092821d131e01c404b8a4d07ee24444cc40e1804a038443e800f11ae018c57982ea81c317fc043839901c22cdc215825107aa1aac175816105820d94368815881c3007417540b186562eea037c4b700dd00de0c689988043059c193803702e6063c010817102cd008601b813102ce0ca419581a70796038403d86fd083a093430e80210b0a3112010c16702620ca419581a7049a1bf41e580e100f6107430e8021006e02c42c180aa81630ca419581a7049a1bf420e861d025a0aac342800280430f2c070807b02ce04c4194832b034e00dc19386fd0322107401080b10556160c0ccc9c711e506460b3817102ce0c9c175803707a205ce1e580e100f607440e3412d8dfe1bf420e824d0c3a186c48f818308f6196c13a403782ce0c9c1e580e100f604c4194832b034e1bfc2848dbb02e604b401b88f30f420b120c7c2eb07a104b61e585e10a6604b447941738796038403d813102ce0ca419581a71b7605c601b825682cf059c1e580cf0d1e07441e883a1059d059e00788d682af240c00788cc825b01241cd890c80f301e415e410b801203ae597887c81cb090c10a834a8103063c52d4007931e021c486885b000e020419b802b159e0c540f6887c81030c5c486822703ce088c10e893110b60ce4072887d01d624543e98227005e0ce40f3893110b60434040810b07c50436113802f03ce08744a281f10cbe0a04128810d03b60f8c1cc83bd0c7e23ca086c251128a29e4538826311e617943168c7f0859042e1cc88fe81cb25145958998800f263c043890d1262216c003854907fe344443e8d0b066a002411388ed11e5001e18b833701ca001c288893110b6263c115843b12e604b443e89c104461dd43e98431044e021c486833901d600bc085845507660664510400781ca04b443e898f010e2434498885b12fe001c4798b2f062e0ce419b8aed04ca079c01788ff073221441b283e3065e21ca003c9c1062a26f459c810d15d6088c1db8b5b000e1e92096c98f010e2434498885b001204b2072c98f1262216c072812d91e60c544dd89d90375042e0ab8533010233ec15e40e5931e17946ce8087121a24c442d834d001221f44e080e5062e0ecc0cc8337044626a451089990e761a6a072c5e5166e2d44358812c810f00dc07288d71262216c04340e5806e0264072810b0d1e3a0c3478ddd0257092444c883d02cd042e1e580ce81cb0f2c06bc001019d029e10484b904dd022e4668c7f02f500de01b808b014e026406b821f0492039437f81a281cb14342848b930bbe0af206bc099043e092406b8b090e61035e10f809904920f2c06b84e5039207ca06bc50d123e31b421140a7806e0e844e282b6811700dc15b809907420f2c1e889cb0372122410540598ac2042a01fc5350592016428540379bb20e8401b8945131e216c04c83d1014e00fc07288f3011606443b987870f621ee46e080d112ae1e4412a866d046e0a5201fc099131e00dc1e881b9128a21f44e581c302ae05cc095850d12fe2e4c01182bd01ae0044024803f162223ca01bc099006e05c46f341af84662a2201bc333006e150c2f58489035e06e40ea403790fa0e846bb83d1139616744cc81b90a7e055c01b4173811e138c47983a7009105c60dc81c3091221f208ac09d11e5002e0058cfe819303242ed86dc8193) (ReplayFast.packedGroup 6 0xe6002802503d600b2002c0bb12620012013ccbf0049001605d8025005a002c035806f12e600bc0c781e703e21c5c0408ce512fe1c34013807d000a198c356895b0e7a05bc1cc8aff06ce2b9401c8844800b063c035807d0bca00b4012800b005e07c4013871700de25cc0f3808119ca25fc3868079000a017c55a8601043a12041fd85cf128a16740ad812914e1017e00581e7005a063c017867d094a122c2ea8a4d0372087411c805f021d01f6016802503e201bc4b9807d050a37fa013c6450c9628944a24005801600bc0358025005a009c037827711ae020403c818f062e2bac0f8871703ce216c1a6876708d21f643f588030f6a1f3c05486831226001406f879906761794322810d130618040a680d302710206013818f001601ac037827711ae0094016831715d61c5c42d834d0ade01f42f286451306154c04085810fda1fc435687b10c561cf46448185000a0ff2040c48d0f6501f6012802d001600bc0f882b113e20f741334079805a002c01285a1095a17441cc81b9047101ae0c7807911ae009403580738c8a001a035c027031e01cc479807911ae0094016831515d631fc4bf84e310b601bc2fe87170762255c6e08a9d088201ac256821b020604142ce8945116a14c432585e9040610a430183fd084219943ec4079801608f203bc117019a04da039c06f12e5009e013807710fa0024013c07903ba01e40168073004d01e643e8065004a002c017802d03ca08f44c28c7f00f20c544bf82390a6e0e645c5407983ca391c4664077801207a2039c249001600bc0f282bd00f201cc5c98ac70a1a1bdc0ef40738492150c0c380a702d901be2788065804e00b202fc07513e1011602288f2805b00b400140278006009c4b9875700f5009e0128099004e00f6001800b007a1d5c02ac23d11ad00f6486807d1181009e01380250132000c0c78035007602340798995051a1914062403b82e2000a01ac171001236aa013c00b004a02645118003031e0d3400d8035004e19f40b8803b0a920232013c18f0c96002c56d8026807704c40c7834d004a006c0bc821d07fe04ec5778c7f001605c401781e507c6046c1cc828b1152065438b8c6a806b009404c8035062a05c45ae808c806b009463f8099001600ec01e8757006a25fc0c9894480770c540c7802503f20d3400d800b0bca1c5c5c08dc112ae0ec461c8c79153a302c12a803a8093364c26c404587620154024400b8016000a016c02d0049002e012800b005b021c34d80528017000c040813101aa01cc032807700be00b43ab89d312e623cc6be8a251622211415c800a805b017c0e28025031e179432280451a561d5c498897311e6302c037802d128901be0478d7d064e00940c7830d0cbe06bc42289fb07b20d1c051821d12fe293467789ec80bf0c340e28025031e31fc61b8d2b0eae24c44b98717063a0ec454e8dc101a20ddc08182510522054440a89d700be0a044a285f700de03ea01fc4e30a6a00fc65e821d0245020606a8073004a01940738077015e21f4056800911e602045358c7f012625fa057c383178a08446a589fb05f602bc1f7834b18fe142c29b8794815b0c34012887d001223cc5358c7f12fe226429b850b1c8a125c0a58183023a157c4eb87d11656012c67a4077804a021c06a807301ce2434014860680e7019402b807300ee02360ee887c80ef01cc03280d5004a063c186800900ee352c3ab885b126223cc0468c7f128a25fc32f80670a7a29ec71c89fc80ef00241868025031e0e0c42d893111e6023463f894512fe019c595853d04a501ce032807300af03b40e2805680e70094105806501aa00942788099031e23dc417808d11f6197c033807700e6240c63f88db0a5203da03bc0250e2e13c404c818f11ee20bc04688fb0af21794322855d00ee31e413d83f7080e038414784b501a232dc10b407380ce064c29e8a1d086602b468e807303f501ae21983b108822a74106827880cb03540328757042a13f2032c025010e0354032890c805b395403780ff004a1c5c0c787d90ee200b437583b30f1a03344f0815300d503fe356813c81f717943ec8771005a1bac3c480cd01a604da06ac0d5004a021c0f788c080ef15dc340807681ab2bb40c740c5818a1d5c00340c5804a021c0b840af975e0d1204ac10b11e5024e29b81451c8a024c0a78095015e296a040c54d0912296c17f808081771d5c00140b1831a000a02fc65f0512017c04ec0b1068d0096001818d004902362bc813e80670ca41f74025804a00ae12b890c804b023416a80c5006600ac0c78257128a009404e408d85aa03140198257011a02ec04ec09d138902ee0e5843b01f502360c782d5005600cc06282570006197c21d81cb00ce023403d857901fe1a0433f885b0202062407b88f30baa0f5c1e883a502290236033865f091202ec2a18d1d02fe2be450781fb03060a1c04684c9182e09cc06a852281ff019c12b80030cbe072c2bc80ff031203dc0cc411585ee0be410941018af21794322804518b217542eb84b507ee038207fc64519060fdc2ea84b501c31194149845e818b00ac0c7825701c1019610f86068067000c167802b05aa063c001890d006621f4007802103a2235c06289450f4223cc0be806501f704941e8406582c20192062c00f11ae074401283d1013b0e641cd811480cb))) (q (q (ReplayFast.packedGroup 6 0xf40238048802300440048011133223cc0e787d70319008e03c803f0a8602d407d88df19ce044a008c011004600de2bf887c8047008c4b940358dea1bf403181bc8047008c6ff82ab01560262011c12d007e0454286807d05f5002e01180d5004600e40058035006e0104460803703d2002c14f4037804600dc01cc13f00ce041201bc00b054600d601c802380460adc01182d50046002c15080588063032c460402380460184035402380d600dc01a8189004601cc0788089008e021c018800b0206043412f83ef01de02f402d81010a8e01fc1a580e3045d01fe0448087093202441a581470d9a14840bb407380160a8a035c03700d6002c00c820e80d700dc00580191219008e0c4819d004500de0588035806e00d4030c0890126000a01ac00b00c2006446d8c7f006a240a030c0bb006d016602e890c806f0acc4798035800617f404485f7010500c602380e6802b216c49888f31a42013a005c037006a00c400a800b005b0b3c06740278492226200ac0310016009c02c8073086a00542c6854101861a3c379808901e200b403080e701ca2a44035402d81e211ec23b811d04be02040164073802a066c0054027806a009a030c2cd04b61caa013c00b004e02cc01880d6804f002c00a8537004e138c018803500c200040f940618efe22fa018c0bb001500b60eb82e7050100961248209025d002e01b800a8047098c076400b8046002c00a8025066626640218189002a022407e85f7006205dc0fa8111086a14dc2718ab30402026c1988b7d0a1606a408b8b7500e619ea011c0250666002c0168189002a0224078808f020e079c0118289050213940c0806104c6097c3808175012e296c23b80db01b207340db4037806e0052005c015001600de09f80430029002e498800a802b00dc00a812301fa000a01bc015006e049408f4037802a00dc0128015001e00e4486407180de04d201bc0390415005600a825710fa0094007890d006e00560a58015056d01662c68129021214fc07b825b0a0d00560a5813700b201fc00a80bb04150056023821d014e22fc03888e1002a0cfa053c21d18fe26f40238089024a233455980210176230203fc0f701e2022403f810b016d01fe63f80a680b3052c079800280ab0154001400b804a002c479885b0c6a2432005c14b11e626640128b8d0015009e02c8a3c8017002c0124023810e034c054400b86660c3400580890bee023c0188027022e021c14082890606139412f806114b60fbc03f809702320ad40af81490df214145e68023017e36d20a5c99911e6052c0a08044829717dc0448c7f12fe17f40414005853200120a2cae10009050e0b38004806300c40024141854e0012055c0ab000904fe1028004827b2d94002413b9392001208fc11f0009010e0218004827309fc0024107820e001209bc2590009013602680048227044c002412f833e0012077c0ef000904b60b1800480a301440024129905a001205ec0bd00090496185800482430484002409f813e0012091c69d000904260848004823b18c40024117966a0012063c0c7000904563698004821b2574002410b86f60012003c00709e9041641f80048207282c002410191a6001207fc1fd000903ee55d800481ef0bbc00240f393120012078c5f1000903b641a800481cf21bc002408981120012072c64d0009029600380a481c3191c00240df84e2001206aca490009034e135800481a309a400240cd9a720012062cb5f0009030e66f80048183062c00240b991c6001205bcdcd000902d653e8004815f2a5400240ad9c9e0012054cdf10009029e07880048147258c002409d9ba6001204ccd8f0009024e23a8004811f2b14002408d84620012043c61b0009020611a800480fb091400240798cb2001203bc419000901ce30a800480df1074002406b8c2e0012032c6190009018e2f9800480bf065c00240558cb60012023c243000900fe2098004807b19740024039800a14a406080b8806b001404485f1158a090c4ae894f018500b6002823f019d009601288d6804f00140238b5e804b001404485f1158a090c04e401181ca0012005c23f0009001e2ff8005800e001400588f7002209dc46183ed07d6260c0124011800e009c0024007810e0092002c065000a001c1a68011005a230401a890a805b002c1364011800e00240024007807a001c417801111b5001e01e80050176001a008c025062a002c154400791e600940c78073004a00b463f897f004a063c10c89450c96001a002c011000a00e40f4400581d6001201ccb2f0009004600880391182002c127890c807302ec008800b04ee235a008c011007201bc0d0807a8073009401c820b0022002c46081ff00c6017c0c786450bca23040058063004a00b446d8c7f120607fc4858a2300aa02dc55a81430c02046c145803f11f60fec0358713094d01ae0c786450bca00b400281c5004a34ac63f806f00161f643b887a900ee08b410382030dd618ac39b8350807f063c0168005038a00fa02fc025005a236c63f8903036600b4005890b144602dc2fb810f00be125405a405f801602dc01286dd0d56255a02ac02500aa19944ab4055805a00140e280251a56002c14b84a50fb900e605d801180160154486400580de001403d802d0016009401c82090492021c0f98001016e230439886f90021) (ReplayFast.packedGroup 5 0x45c0548a2c8003007c00280cf0012000400280cf0012001c0108011138a0e9c1674009800e003401088d710b624c4686800911d5003600280cf002a0004002800f002a033c009800d009a034406f8077006a161444c80b3059d0056005800f000a033c01e804b0146251402a804d01a2041c0328077006a00544bf853709d1004e0028171118100460bd800e800f00140678007001e0084013800101160b3a003c005001e002c06780070042009446b885b1262015400888f3003a10ac4df89cd044a39b44754011801624c442d8635002626f44dd8ca500220e8c4bf80e9085639b2003c00f0016005c011804b09e225140008006804b001400780cf004600944a28055020e03146ff8015113225fa010c0050076230200fc00b001e000c0868121008e01540a2813b0066021a008c00b001e008c025816909c614dc056852d0496142c0a2801107dd005e098800f801e07a443e400f803e003c0238021068d003e0028017001e00b200ac00b0c92005200bc01710f9007e002802b001f000c002801f0142014c002801f0546028403d820b001e031c02b8005024a087c0b2809e803f007c0a0868f001e0354022401f800a003c105801f005e3774014402f81aa04cc479401f800a003c00f890c8053049410f8249013d007e0028125018e024c61f86fd013e00a4060400f800a082c007807b174600c2007c0050416005c347801f001e209c46181d1005e00dc0ab85a50ba6120c25a8e7907ae0bd417c84510d5602e201bc00504162fdc095402f97ee009200fc0050416005c00dc0011181005e00288d7001e243200ac00b01a205540464005800a0354001818d130a001400187d70139001600180050d3500460408116801303d41234005816202ec00b8011000a002400a88d6800b004400b800909e2002c002800300aa0c3408380d100be0a0403681e0802f00dc008c0bb12e6004400488d701d6002c00880050012235c0018055061a251472a80e112fe0c5c19b821d027a256c27180710a1a01dc51f83ef024e005c0ae80dc802302ec4b98011000a23cc15984e30a6e1dfa008c8d701d6235c0018055002224c400d804f11e50046005830d000a00bc02f80d1020e043c037811b00ea10dc0348282800b02ec001869b0072001400f897f0022235c01f8b6912e500fe00580ff007100f62a1803f007900160028002803f00e400f800911ae0044021897301f2100201ec0790271007e29e8067003e014201cc039007a011c0a18346807300e443e897f11ae00443348094807321f4020893110b61444008803911e6012429a80cc809302944b94041802203ac46b4039864e)) (q (ReplayFast.packedGroup 2 0x3c090800a800300040574005800200140048007000500260008009000a2432004c0190002017416a40078d1e006400d4001803e001c00280010559001e002800f0002033c15f854100aa001c10e808100fa235c17d85090a1602a44de88f3010a0c0435d80c8800f00140678055001e000415f8541027a) (ReplayFast.packedGroup 0 0x60014086804700aa001c0a2800100ca1b5c028800e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480439 : (runProg 6 (evenMask 217) (s2480439,get4 s2480439 0) p2480439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h30 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h93 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480439 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,Z811,Z1727,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z298 u69 69),Z3961,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1906 37),Z2772⟩,⟨⟨Z464,Z4070,Z464,Z464⟩,(R u84 Z1215 84),Z2144,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z699 u74 74),Z4146,(R Z699 u74 74),(R Z699 u74 74)⟩,Z1538,(R Z2354 u62 62),Z3372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3898,(R u1 Z38 1),(R u1 Z38 1)⟩,Z871,Z1760,Z2594⟩,⟨⟨(R u7 Z339 7),Z3999,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1075 u69 69) u93 93),(R u101 Z1941 101),Z2798⟩,⟨⟨Z526,Z4089,Z526,Z526⟩,(R u57 Z1251 57),Z2205,(R u121 Z3137 121)⟩,⟨(R Z728 u143 143),(R u29 Z1557 29),Z2385,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z904 84),Z1831,Z2646⟩,⟨⟨(R u71 Z370 71),Z4019,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1124,(R Z2036 u56 56),Z2841⟩,⟨⟨Z579,Z4108,Z579,Z579⟩,Z1319,Z2262,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z768,Z1588,Z2430,Z3547⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3938,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z948 84),Z1868,(R Z2694 u124 124)⟩,⟨⟨Z444,Z4038,Z444,Z444⟩,(R u71 Z1158 71),Z2086,(R u57 Z2924 57)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z4128 u62 62),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1385,(R u101 Z2307 101),(R u128 (R Z3315 u124 124) 128)⟩,⟨Z791,(R u128 Z1652 128),Z2483,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z823 1),Z1734,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z319 71),Z3966,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1910 37),Z2783⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,(R u84 Z1221 84),(R (R Z2166 u74 74) u122 122),(R u121 Z3039 121)⟩,⟨⟨(R Z704 u74 74),(R Z4151 u62 62),(R Z704 u74 74),(R Z704 u74 74)⟩,Z1542,Z2365,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3904,(R u1 Z44 1),(R u1 Z44 1)⟩,Z883,Z1765,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z343 7),Z4004,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1080,(R u37 (R u7 Z1973 7) 37),Z2804⟩,⟨⟨Z538,Z4093,Z538,Z538⟩,(R u121 Z1270 121),Z2218,(R u128 Z3188 128)⟩,⟨(R u71 Z740 71),Z1562,Z2392,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z908,(R (R Z1843 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨(R u1 Z392 1),Z4024,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1128,Z2056,Z2855⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z4114,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,(R (R Z1339 u74 74) u122 122),(R Z2272 u124 124),(R u128 Z3292 128)⟩,⟨Z773,(R Z1603 u93 93),Z2439,Z3632⟩⟩,⟨⟨⟨Z189,Z3943,Z189,Z189⟩,Z961,(R u37 (R Z1888 u5 5) 37),(R u37 Z2712 37)⟩,⟨⟨Z451,Z4042,Z451,Z451⟩,(R u71 Z1167 71),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨Z663,Z4132,Z663,Z663⟩,(R Z1390 u92 92),(R u101 Z2320 101),Z3319⟩,⟨Z798,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z843 65),Z1750,Z2579⟩,⟨⟨(R u71 Z328 71),Z3971,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u29 Z1032 29),(R u101 Z1932 101),Z2790⟩,⟨⟨Z512,Z4079,Z512,Z512⟩,Z1232,Z2170,Z3105⟩,⟨⟨(R u7 Z713 7),Z4157,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1546,Z2371,Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3910,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z891 84),Z1791,Z2630⟩,⟨⟨(R u71 Z362 71),Z4008,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1089,(R u101 (R u71 Z1999 71) 101),Z2824⟩,⟨⟨Z546,(R Z4099 u62 62),Z546,Z546⟩,(R Z1282 u93 93),Z2222,(R Z3209 u122 122)⟩,⟨(R u71 Z748 71),(R u29 Z1566 29),Z2404,Z3501⟩⟩,⟨⟨⟨Z156,Z3928,Z156,Z156⟩,Z917,Z1858,(R u84 Z2677 84)⟩,⟨⟨(R u1 Z401 1),Z4028,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1137 7),Z2061,(R u128 Z2893 128)⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R u128 Z3299 128)⟩,⟨Z777,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3647⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3949,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1000 84),(R u101 Z1892 101),(R u101 Z2729 101)⟩,⟨⟨Z455,(R Z4046 u56 56),Z455,Z455⟩,(R u71 Z1175 71),Z2117,(R u121 Z2937 121)⟩,⟨⟨(R (R Z676 u30 30) u142 142),(R Z4136 u56 56),(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R u29 Z1463 29),Z2330,Z3324⟩,⟨Z802,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z851 65),Z1755,(R Z2589 u122 122)⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,(R (R Z1070 u69 69) u93 93),(R u101 Z1937 101),Z2794⟩,⟨⟨Z520,Z4085,Z520,Z520⟩,(R u57 Z1244 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R u7 Z720 7),(R (R Z4163 u56 56) u62 62),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1553,Z2375,Z3425⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,Z1817,Z2642⟩,⟨⟨(R u71 Z366 71),(R Z4013 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1100 u30 30) u150 150),Z2026,Z2834⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4104,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2254,Z3231⟩,⟨Z758,Z1572,Z2415,Z3519⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3932 u56 56),(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z938 u20 20),Z1864,Z2685⟩,⟨⟨(R u65 Z427 65),Z4033,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1145 7),(R u57 Z2074 57),(R u128 Z2902 128)⟩,⟨⟨Z626,Z4122,Z626,Z626⟩,(R (R Z1367 u59 59) u155 155),(R u37 Z2290 37),(R u128 Z3306 128)⟩,⟨Z785,(R u128 Z1636 128),Z2474,Z3665⟩⟩,⟨⟨⟨Z290,Z3955,Z290,Z290⟩,(R u84 Z1008 84),(R u101 Z1899 101),(R u101 Z2742 101)⟩,⟨⟨Z459,Z4066,Z459,Z459⟩,Z1196,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨Z688,Z4141,Z688,Z688⟩,(R (R (R u29 Z1471 29) u30 30) u157 157),Z2342,Z3351⟩,⟨Z807,Z1723,(R u121 Z2529 121),Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z814 1),Z1728,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z304 7),Z3962,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1019 84),(R u37 Z1907 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z493,Z4071,Z493,Z493⟩,Z1217,Z2145,(R u121 Z3036 121)⟩,⟨⟨(R Z700 u74 74),Z4147,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1539,Z2356,Z3373⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3901,(R u1 Z39 1),(R u1 Z39 1)⟩,Z873,Z1761,Z2601⟩,⟨⟨(R u7 Z340 7),Z4000,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1076,Z1958,Z2799⟩,⟨⟨Z529,Z4090,Z529,Z529⟩,(R u57 (R u29 Z1253 29) 57),Z2213,(R u121 Z3142 121)⟩,⟨(R u71 Z733 71),Z1558,Z2386,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z905 84),(R (R Z1839 u44 44) u164 164),Z2647⟩,⟨⟨Z386,Z4020,Z386,Z386⟩,Z1125,Z2048,Z2843⟩,⟨⟨Z581,(R Z4110 u56 56),Z581,Z581⟩,(R (R Z1336 u92 92) u122 122),Z2264,(R u128 Z3246 128)⟩,⟨Z770,Z1589,Z2432,Z3548⟩⟩,⟨⟨⟨Z185,Z3939,Z185,Z185⟩,(R u84 Z950 84),Z1869,Z2700⟩,⟨⟨Z446,Z4039,Z446,Z446⟩,(R u71 Z1161 71),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z4129 u62 62),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1387,(R u101 Z2311 101),(R u128 (R Z3316 u124 124) 128)⟩,⟨Z795,(R Z1653 u92 92),Z2488,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z825 1),Z1735,Z2568⟩,⟨⟨(R u71 Z320 71),Z3967,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u37 Z1911 37),Z2784⟩,⟨⟨Z500,(R Z4075 u56 56),Z500,Z500⟩,(R u84 Z1225 84),(R (R Z2167 u74 74) u122 122),(R u121 Z3040 121)⟩,⟨⟨Z705,Z4152,Z705,Z705⟩,Z1543,Z2366,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3905,(R u1 Z45 1),(R u1 Z45 1)⟩,Z884,Z1773,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z344 7),Z4005,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1082,(R u37 (R u7 Z1974 7) 37),Z2806⟩,⟨⟨Z540,Z4094,Z540,Z540⟩,(R u121 Z1271 121),Z2219,Z3192⟩,⟨(R u71 Z742 71),Z1563,Z2394,Z3493⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z909,(R (R Z1844 u44 44) u164 164),(R u60 Z2661 60)⟩,⟨⟨(R u1 Z395 1),Z4025,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1129,Z2057,Z2856⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4115,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z2274 u124 124),(R u128 Z3293 128)⟩,⟨Z774,Z1606,Z2444,Z3635⟩⟩,⟨⟨⟨Z261,Z3945,Z261,Z261⟩,Z969,(R u101 Z1889 101),(R u37 Z2714 37)⟩,⟨⟨Z452,Z4043,Z452,Z452⟩,(R u71 Z1169 71),(R u121 Z2106 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z665,Z4133,Z665,Z665⟩,(R Z1391 u92 92),(R u101 Z2322 101),Z3321⟩,⟨Z799,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z845 65),Z1752,Z2583⟩,⟨⟨(R u71 Z330 71),Z3972,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u29 Z1041 29),(R u101 Z1933 101),Z2791⟩,⟨⟨Z514,Z4080,Z514,Z514⟩,Z1235,Z2183,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z714 7),(R Z4158 u56 56),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1547 u93 93),Z2372,Z3413⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3912,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z892 84),Z1799,Z2639⟩,⟨⟨(R u71 Z363 71),Z4009,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1092,(R u101 (R u71 Z2000 71) 101),(R Z2829 u56 56)⟩,⟨⟨Z547,(R Z4100 u62 62),Z547,Z547⟩,Z1288,Z2250,Z3211⟩,⟨(R u71 Z749 71),(R u29 Z1568 29),Z2408,Z3503⟩⟩,⟨⟨⟨Z159,Z3929,Z159,Z159⟩,Z928,Z1859,Z2679⟩,⟨⟨(R u1 Z402 1),Z4029,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1139 7),Z2064,(R u128 Z2894 128)⟩,⟨⟨(R u29 Z605 29),Z4119,(R u29 Z605 29),(R u29 Z605 29)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R u128 Z3300 128)⟩,⟨Z778,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨Z284,Z3951,Z284,Z284⟩,(R u84 Z1002 84),(R u101 Z1895 101),(R u101 Z2732 101)⟩,⟨⟨Z456,(R Z4048 u62 62),Z456,Z456⟩,Z1177,Z2126,(R u121 Z2938 121)⟩,⟨⟨(R (R Z678 u30 30) u142 142),(R Z4138 u62 62),(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R (R (R u29 Z1468 29) u30 30) u157 157),Z2333,Z3325⟩,⟨Z803,(R u101 (R u65 Z1703 65) 101),(R u121 Z2519 121),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z859,Z1757,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z336 7),(R Z3976 u56 56),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1072 u69 69),(R u101 Z1938 101),Z2795⟩,⟨⟨Z522,Z4086,Z522,Z522⟩,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R u7 Z722 7),(R Z4164 u56 56),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u29 Z1554 29),Z2379,Z3427⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3916,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z901 84),Z1818,Z2643⟩,⟨⟨(R u71 Z367 71),(R Z4015 u62 62),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1107,Z2029,Z2836⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4105,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2256,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z761,Z1584,Z2420,Z3521⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3935 u62 62),(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z940 u20 20),Z1865,(R u84 Z2686 84)⟩,⟨⟨(R u65 Z430 65),Z4035,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1146 7),(R u57 Z2076 57),(R u128 Z2903 128)⟩,⟨⟨Z629,Z4123,Z629,Z629⟩,Z1379,(R u37 Z2291 37),(R u128 Z3310 128)⟩,⟨Z787,(R u128 Z1641 128),(R u128 Z2475 128),Z3666⟩⟩,⟨⟨⟨Z293,(R Z3956 u56 56),Z293,Z293⟩,(R u84 Z1009 84),(R u101 Z1901 101),Z2748⟩,⟨⟨Z460,Z4067,Z460,Z460⟩,(R (R Z1205 u20 20) u56 56),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨⟨Z693,Z4142,Z693,Z693⟩,(R (R (R u29 Z1472 29) u30 30) u157 157),Z2344,Z3352⟩,⟨Z808,Z1724,(R u121 Z2532 121),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z817 1),Z1729,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z314 7),Z3963,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1908 37),Z2780⟩,⟨⟨Z496,Z4072,Z496,Z496⟩,(R u84 Z1219 84),Z2154,(R u121 Z3037 121)⟩,⟨⟨(R Z701 u74 74),Z4148,(R Z701 u74 74),(R Z701 u74 74)⟩,Z1540,Z2361,Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3902,(R u1 Z41 1),(R u1 Z41 1)⟩,Z881,Z1762,Z2607⟩,⟨⟨(R u7 Z341 7),Z4002,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1077,(R u37 (R u7 Z1962 7) 37),Z2802⟩,⟨⟨Z531,Z4091,Z531,Z531⟩,(R u57 (R u29 Z1254 29) 57),Z2216,(R u121 Z3143 121)⟩,⟨(R u71 Z736 71),Z1559,Z2388,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z906 84),(R (R Z1840 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨Z387,Z4021,Z387,Z387⟩,Z1126,Z2054,Z2850⟩,⟨⟨Z590,(R Z4112 u62 62),Z590,Z590⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2267,(R u128 Z3247 128)⟩,⟨Z771,Z1597,Z2435,Z3551⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3941,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z952 84),Z1870,(R u37 Z2703 37)⟩,⟨⟨Z447,Z4040,Z447,Z447⟩,(R u71 Z1163 71),(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨Z652,Z4130,Z652,Z652⟩,(R Z1388 u92 92),(R u101 Z2316 101),Z3317⟩,⟨Z796,Z1659,(R u57 Z2490 57),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z827 1),Z1737,Z2573⟩,⟨⟨(R u71 Z321 71),Z3968,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u29 Z1025 29),(R u37 Z1913 37),Z2786⟩,⟨⟨Z503,(R Z4077 u62 62),Z503,Z503⟩,(R u84 Z1226 84),(R (R Z2168 u74 74) u122 122),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z707 7),(R Z4154 u56 56),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1544,Z2367,Z3388⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3906,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z885 u20 20),Z1787,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z360 u136 136),Z4006,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1083,(R u101 (R u71 Z1988 71) 101),Z2817⟩,⟨⟨Z541,(R Z4095 u56 56),Z541,Z541⟩,(R u121 Z1276 121),Z2220,(R u128 Z3199 128)⟩,⟨(R u71 Z745 71),(R u29 Z1564 29),Z2395,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z910,Z1853,Z2674⟩,⟨⟨(R u1 Z396 1),Z4026,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1132 7),Z2058,Z2889⟩,⟨⟨(R Z597 u92 92),Z4116,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1341,(R Z2275 u124 124),(R u128 Z3294 128)⟩,⟨Z775,Z1614,Z2450,Z3644⟩⟩,⟨⟨⟨Z264,Z3946,Z264,Z264⟩,(R u84 Z997 84),(R u101 Z1890 101),(R u37 Z2716 37)⟩,⟨⟨Z453,Z4044,Z453,Z453⟩,(R u71 Z1171 71),(R u121 Z2109 121),(R u121 Z2935 121)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4134,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R Z1392 u92 92),Z2325,Z3322⟩,⟨Z800,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z847 65),Z1753,Z2586⟩,⟨⟨(R u71 Z332 71),Z3973,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1046 u5 5),(R u101 Z1935 101),Z2792⟩,⟨⟨Z515,Z4082,Z515,Z515⟩,(R u57 Z1239 57),Z2188,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z716 7),(R Z4160 u62 62),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1550 u93 93),Z2373,Z3420⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3913,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z894 84),Z1813,Z2640⟩,⟨⟨(R u71 Z364 71),Z4010,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1095,Z2011,(R Z2830 u56 56)⟩,⟨⟨Z548,Z4101,Z548,Z548⟩,Z1296,Z2251,Z3225⟩,⟨(R u71 Z751 71),(R u29 Z1569 29),Z2409,Z3505⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3930,(R Z162 u20 20),(R Z162 u20 20)⟩,Z932,Z1860,(R u84 Z2680 84)⟩,⟨⟨(R u1 Z405 1),(R Z4030 u56 56),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1141 7),(R u57 Z2067 57),(R u128 Z2896 128)⟩,⟨⟨(R u29 Z609 29),Z4120,(R u29 Z609 29),(R u29 Z609 29)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2284 37),(R u128 Z3304 128)⟩,⟨Z779,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,(R u84 Z1003 84),(R u101 Z1896 101),(R u101 Z2736 101)⟩,⟨⟨Z457,Z4049,Z457,Z457⟩,Z1182,Z2135,(R u121 Z2939 121)⟩,⟨⟨Z681,Z4139,Z681,Z681⟩,(R (R (R u29 Z1469 29) u30 30) u157 157),Z2336,Z3327⟩,⟨Z805,(R u101 (R u65 Z1704 65) 101),(R u121 Z2523 121),Z3750⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,Z864,Z1758,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z337 7),(R Z3978 u62 62),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1073 u69 69) u93 93),(R u101 Z1939 101),Z2796⟩,⟨⟨Z523,Z4087,Z523,Z523⟩,(R u57 (R u29 Z1248 29) 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z723 7),(R Z4167 u62 62),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u29 Z1555 29),Z2382,Z3443⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R u84 Z902 84),Z1819,Z2644⟩,⟨⟨(R u71 Z368 71),Z4016,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1117,(R Z2034 u56 56),Z2837⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4106,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2258,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z764,Z1585,Z2424,Z3524⟩⟩,⟨⟨⟨Z182,(R Z3936 u62 62),Z182,Z182⟩,(R u84 Z945 84),Z1866,(R u84 Z2689 84)⟩,⟨⟨(R Z436 u74 74),Z4036,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u7 Z1148 7),(R u57 Z2080 57),Z2908⟩,⟨⟨Z632,(R Z4124 u56 56),Z632,Z632⟩,Z1381,(R Z2299 u173 173),(R u128 (R Z3311 u124 124) 128)⟩,⟨Z788,(R u128 Z1642 128),(R u128 Z2478 128),Z3668⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3958 u62 62),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1012 84),(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨Z461,Z4068,Z461,Z461⟩,(R u84 Z1209 84),(R (R Z2142 u58 58) u170 170),(R u121 Z2943 121)⟩,⟨⟨Z694,(R Z4143 u56 56),Z694,Z694⟩,(R (R u29 Z1473 29) u157 157),Z2347,Z3353⟩,⟨Z809,Z1725,Z2537,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z819 1),Z1732,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3965,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1909 37),Z2781⟩,⟨⟨Z497,Z4073,Z497,Z497⟩,(R u84 Z1220 84),(R Z2164 u122 122),(R u121 Z3038 121)⟩,⟨⟨(R Z703 u74 74),(R Z4149 u56 56),(R Z703 u74 74),(R Z703 u74 74)⟩,Z1541,Z2362,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3903,(R u1 Z43 1),(R u1 Z43 1)⟩,Z882,Z1763,Z2613⟩,⟨⟨(R u7 Z342 7),Z4003,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1079,(R u37 (R u7 Z1971 7) 37),Z2803⟩,⟨⟨Z535,Z4092,Z535,Z535⟩,(R u121 Z1265 121),Z2217,(R u128 Z3186 128)⟩,⟨(R u71 Z739 71),Z1560,Z2389,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z907,(R (R Z1842 u44 44) u164 164),Z2650⟩,⟨⟨(R u1 Z389 1),Z4022,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1127,Z2055,Z2853⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4113,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z2270 u124 124),Z3263⟩,⟨Z772,Z1598,Z2437,Z3613⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3942,(R u84 Z187 84),(R u84 Z187 84)⟩,Z958,(R u37 Z1885 37),(R u37 Z2708 37)⟩,⟨⟨Z450,Z4041,Z450,Z450⟩,(R u71 Z1165 71),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨Z653,Z4131,Z653,Z653⟩,(R Z1389 u92 92),(R u101 Z2317 101),Z3318⟩,⟨Z797,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z840 65),Z1749,Z2577⟩,⟨⟨(R u71 Z327 71),Z3970,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u29 Z1028 29),(R Z1931 u166 166),Z2788⟩,⟨⟨Z509,Z4078,Z509,Z509⟩,(R u84 Z1227 84),(R (R Z2169 u74 74) u122 122),(R Z3050 u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z4156 u62 62),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1545,Z2368,Z3390⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z887 u20 20),Z1788,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z361 71),Z4007,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1088,(R u101 (R u71 Z1997 71) 101),Z2821⟩,⟨⟨Z545,(R Z4096 u56 56),Z545,Z545⟩,(R u121 Z1277 121),Z2221,(R u128 Z3200 128)⟩,⟨(R u71 Z746 71),(R u29 Z1565 29),Z2401,Z3500⟩⟩,⟨⟨⟨Z141,Z3927,Z141,Z141⟩,Z915,Z1855,Z2676⟩,⟨⟨(R u1 Z398 1),Z4027,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),Z2059,(R u128 Z2890 128)⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z4117,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,Z1355,Z2276,(R u128 Z3298 128)⟩,⟨Z776,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨Z267,Z3947,Z267,Z267⟩,(R u84 Z999 84),(R u101 Z1891 101),(R Z2722 u181 181)⟩,⟨⟨Z454,Z4045,Z454,Z454⟩,(R u71 Z1172 71),Z2112,(R u121 Z2936 121)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4135,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,Z1393,Z2329,Z3323⟩,⟨Z801,(R u101 (R u65 Z1692 65) 101),Z2511,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),Z1754,(R Z2588 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3974,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1050,(R u101 Z1936 101),Z2793⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,(R u57 (R u29 Z1242 29) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u7 Z719 7),Z4161,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1551 u93 93),Z2374,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3914,(R u65 Z68 65),(R u65 Z68 65)⟩,Z895,Z1814,Z2641⟩,⟨⟨(R u71 Z365 71),Z4011,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1098 u30 30) u150 150),Z2022,Z2833⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4102,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2253,Z3226⟩,⟨Z754,Z1571,Z2414,Z3506⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3931 u56 56),(R Z164 u20 20),(R Z164 u20 20)⟩,Z935,Z1861,(R u84 Z2683 84)⟩,⟨⟨(R u65 Z424 65),(R Z4032 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1143 7),(R u57 Z2070 57),(R u128 Z2900 128)⟩,⟨⟨(R Z621 u5 5),Z4121,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2287 37),(R u128 Z3305 128)⟩,⟨Z780,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2465,Z3663⟩⟩,⟨⟨⟨Z289,Z3953,Z289,Z289⟩,(R u84 Z1006 84),(R u101 Z1898 101),(R u101 Z2738 101)⟩,⟨⟨Z458,Z4065,Z458,Z458⟩,Z1184,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨Z686,Z4140,Z686,Z686⟩,(R (R (R u29 Z1470 29) u30 30) u157 157),Z2340,Z3328⟩,⟨Z806,Z1712,(R u121 Z2525 121),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3897,(R u1 Z37 1),(R u1 Z37 1)⟩,Z869,Z1759,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z338 7),Z3979,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1074 u69 69) u93 93),(R u101 Z1940 101),Z2797⟩,⟨⟨Z525,Z4088,Z525,Z525⟩,(R u57 Z1250 57),Z2202,(R u121 Z3136 121)⟩,⟨(R u7 Z725 7),(R u29 Z1556 29),Z2383,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z903 84),Z1822,Z2645⟩,⟨⟨(R u71 Z369 71),Z4017,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1123,(R Z2035 u56 56),Z2839⟩,⟨⟨Z577,Z4107,Z577,Z577⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2260,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z765,Z1586,Z2427,Z3545⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3937,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z947 84),Z1867,(R u84 Z2692 84)⟩,⟨⟨Z443,Z4037,Z443,Z443⟩,(R u7 Z1149 7),(R u57 Z2083 57),(R u57 Z2923 57)⟩,⟨⟨Z638,(R Z4125 u56 56),Z638,Z638⟩,Z1384,(R u101 Z2304 101),(R u128 (R Z3313 u124 124) 128)⟩,⟨Z790,(R u128 Z1647 128),(R u128 Z2480 128),Z3670⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3959,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1017 84) u92 92),Z1905,Z2760⟩,⟨⟨Z462,Z4069,Z462,Z462⟩,(R u84 Z1213 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨Z698,(R Z4145 u62 62),Z698,Z698⟩,Z1537,(R Z2353 u62 62),Z3359⟩,⟨Z810,Z1726,Z2541,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480439 ok2480439)
