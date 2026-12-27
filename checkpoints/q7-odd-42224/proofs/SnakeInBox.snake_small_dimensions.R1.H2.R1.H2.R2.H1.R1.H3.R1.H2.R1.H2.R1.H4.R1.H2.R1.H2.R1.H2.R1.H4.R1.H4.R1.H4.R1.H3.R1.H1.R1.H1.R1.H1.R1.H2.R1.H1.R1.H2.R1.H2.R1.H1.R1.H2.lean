import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 286725) (lf 16711688375) (lf 9445746397715736690848) (lf 3211591)) (node (lf 10805715081) (lf 125907840344261) (lf 16175145189) (lf 14228488276)) (node (lf 50579682525196) (lf 1695943) (lf 62129856946225) (lf 131954818023496)) (node (lf 1908901) (lf 123709622509721) (lf 141304358887647) (lf 1908901))) (node (node (lf 2483200005) (lf 855786745484361882) (lf 486445941139456068) (lf 3244397)) (node (lf 1677893651) (lf 7896134315035445444742) (lf 15772442795) (lf 14362787926)) (node (lf 2214846489) (lf 132505178546321) (lf 1007699) (lf 16643981391)) (node (lf 8707655931444491223180) (lf 122060489244826) (lf 141304224751841) (lf 8707655931444491223180))) (node (node (lf 1188989885118226436) (lf 140200686117051) (lf 495452590436827174) (lf 1695879)) (node (lf 17044108140563) (lf 8560262142083443753096) (lf 139104127639725) (lf 125356808634426)) (node (lf 864779649745617040) (lf 8043744303020015894674) (lf 17114783975) (lf 136353804124246)) (node (lf 1450033) (lf 53332690034775) (lf 3326211) (lf 1450033))) (node (node (lf 647199) (lf 12953559201) (lf 66527500755017) (lf 116558433779736)) (node (lf 88520954912905) (lf 6241787981) (lf 69826572574767) (lf 136352327729216)) (node (lf 15369281669) (lf 51682885648406) (lf 68727664902236) (lf 136355548954736)) (node (lf 483379) (lf 8265145767599913156766) (lf 3195163) (lf 483379)))) (node (node (node (lf 1335429) (lf 1581209) (lf 7181475939) (lf 3244363)) (node (lf 14027202705) (lf 125907571875973) (lf 136905372803273) (lf 15436447846)) (node (lf 6375612447) (lf 53331750395977) (lf 508967238281003056) (lf 14227767375)) (node (lf 1400875) (lf 136904298930389) (lf 1153061708313116862) (lf 1400875))) (node (node (lf 13221568645) (lf 139101174472877) (lf 130307497681093) (lf 3285391)) (node (lf 204821) (lf 57729796874309) (lf 68727060930667) (lf 16107618416)) (node (lf 4362346521) (lf 1728595) (lf 679987) (lf 17046683727)) (node (lf 3288719403) (lf 6241869909) (lf 141303956250849) (lf 3288719403))) (node (node (lf 13490004101) (lf 140200551866551) (lf 131407143297191) (lf 16107233392)) (node (lf 118207768879251) (lf 1486246157188972620) (lf 139104396091597) (lf 138550948364346)) (node (lf 6644080675) (lf 46734747664404) (lf 16577781943) (lf 131956428636256)) (node (lf 1369155862660497424) (lf 69825498701855) (lf 3326217) (lf 1369155862660497424))) (node (node (lf 1433745) (lf 1728707) (lf 132506789404901) (lf 126454038577176)) (node (lf 10404369013426501148690) (lf 7315497029) (lf 132507192090855) (lf 1695939)) (node (lf 11745419427) (lf 122609976533143) (lf 141304224653501) (lf 139654620758136)) (node (lf 12282388643) (lf 53332622934048) (lf 3211559) (lf 12282388643)))) (node (node (node (lf 1335443) (lf 1531963) (lf 15772459235) (lf 3244369)) (node (lf 5570207763) (lf 7822338331541218279556) (lf 1925227) (lf 17047060606)) (node (lf 6375858207) (lf 62127843385361) (lf 141303419314353) (lf 15033172047)) (node (lf 129205167038635) (lf 136904298930377) (lf 141304359002337) (lf 129205167038635))) (node (node (lf 13221798021) (lf 35738356244527) (lf 1062977070778040484) (lf 3219847)) (node (lf 172037) (lf 468418346611163144) (lf 68727060930637) (lf 105565599039546)) (node (lf 35736342700049) (lf 6107619411) (lf 2023603) (lf 125358553464916)) (node (lf 4228243495) (lf 68725987057741) (lf 9482770504547611443392) (lf 4228243495))) (node (node (lf 1207006482650996740) (lf 140200551833759) (lf 9076843046387410583718) (lf 11543969816)) (node (lf 6715326495144419672198) (lf 1925325) (lf 139104127590573) (lf 12885549120)) (node (lf 1351717) (lf 118761551708356) (lf 8523849851) (lf 126459138850916)) (node (lf 12953460909) (lf 105785658228184424664121374) (lf 3162383) (lf 12953460909))) (node (node (lf 1695903) (lf 55531042054213) (lf 136905372803303) (lf 139648178307096)) (node (lf 102265185853586) (lf 15906480325) (lf 140203773485287) (lf 16644595832)) (node (lf 15503581351) (lf 9076770979996205891734) (lf 16980476092) (lf 15503581351)) (node (lf 837769598262853778) (lf 141302345490649) (lf 3244337) (lf 837769598262853778)))) (node (node (node (lf 1089541) (lf 855787295844221098) (lf 15772442787) (lf 3244383)) (node (lf 10403111059) (lf 56630687899719) (lf 16040960235) (lf 13423263816)) (node (lf 12819095703) (lf 123709085556937) (lf 9445818464107209818288) (lf 15435874383)) (node (lf 1053937981860438178) (lf 6241869907) (lf 141304358904033) (lf 1053937981860438178))) (node (node (lf 1630343) (lf 69823350956063) (lf 1892455) (lf 12483354682)) (node (lf 117108257235077) (lf 8560262142083443769540) (lf 139104396091627) (lf 13893058618)) (node (lf 123705863954585) (lf 14295916691) (lf 17114800375) (lf 138552693194836)) (node (lf 11745452199) (lf 8389369941) (lf 3227907) (lf 11745452199))) (node (node (lf 112159850864772) (lf 4362584112) (lf 66527500755045) (lf 13087473688)) (node (lf 17593863946260) (lf 1925315) (lf 1957999) (lf 123158187999296)) (node (lf 11611185315) (lf 118761551593620) (lf 8523833451) (lf 131956831289446)) (node (lf 12953460881) (lf 123710025195679) (lf 3326223) (lf 12953460881))) (node (node (lf 3288473609) (lf 11953868503918762827780) (lf 16712016103) (lf 1597612)) (node (lf 17593931038732) (lf 647239) (lf 9372026984762365821102) (lf 13893173320)) (node (lf 1368229) (lf 136903762043093) (lf 69827176546398) (lf 1368229)) (node (lf 3355738132) (lf 1153045214564909264) (lf 3178821) (lf 3355738132))))) (node (node (node (node (lf 141839281831940) (lf 1499289) (lf 1153045214162190496) (lf 3342663)) (node (lf 14026940553) (lf 112713432342661) (lf 136904835899593) (lf 14362706006)) (node (lf 2214846491) (lf 1827023) (lf 62129856716849) (lf 136352864600136)) (node (lf 1450121) (lf 136903762043081) (lf 1153061708850118878) (lf 1450121))) (node (node (lf 4630683653) (lf 106115557187757) (lf 486445941139456036) (lf 3309933)) (node (lf 46730922074131) (lf 8486430125394151096454) (lf 1071986469458690218) (lf 15033876576)) (node (lf 4362346527) (lf 132506252353681) (lf 1007667) (lf 16644694136)) (node (lf 8707709974640019669132) (lf 68725987057755) (lf 141304224686305) (lf 8707709974640019669132))) (node (node (lf 9731907717) (lf 140200686117047) (lf 131407277777123) (lf 14228185172)) (node (lf 47830433718291) (lf 647245) (lf 139104396091621) (lf 126456320278586)) (node (lf 2617548835) (lf 1744981) (lf 17114783959) (lf 138552827412566)) (node (lf 62126769446959) (lf 69825498701915) (lf 3350935) (lf 62126769446959))) (node (node (lf 647215) (lf 9445602264933595480224) (lf 66528037642341) (lf 117657945423896)) (node (lf 10805780629) (lf 7315529805) (lf 69826438291503) (lf 138551351017536)) (node (lf 1026915284114751620) (lf 47834259308566) (lf 8389607532) (lf 138554572243056)) (node (lf 417827) (lf 9371954918371161129118) (lf 3244315) (lf 417827)))) (node (node (node (lf 1597573) (lf 2040001) (lf 7181492323) (lf 3260747)) (node (lf 7674638256168252833928) (lf 125908377247941) (lf 16712081641) (lf 16107536496)) (node (lf 4228112411) (lf 62127843418185) (lf 508967238280806448) (lf 14228774996)) (node (lf 102816082665643) (lf 123709622493337) (lf 1148553160883421374) (lf 102816082665643))) (node (node (lf 10000375941) (lf 105565801365676) (lf 125909316706469) (lf 3309935)) (node (lf 5704458261) (lf 44535120437257) (lf 68726792478821) (lf 16644489336)) (node (lf 6509830169) (lf 5839167571) (lf 67076786634802) (lf 17047347326)) (node (lf 3288719399) (lf 8389369947) (lf 141303419248833) (lf 3288719399))) (node (node (lf 13490069641) (lf 140200551866543) (lf 9076870068535266394310) (lf 16644104312)) (node (lf 118209782161559) (lf 1695949) (lf 139104396091565) (lf 139650460008506)) (node (lf 11476983971) (lf 50583239688212) (lf 16577650871) (lf 136354475212896)) (node (lf 11879702701) (lf 69825364451415) (lf 3178765) (lf 11879702701))) (node (node (lf 1302663) (lf 1859779) (lf 136904835916005) (lf 131951596797976)) (node (lf 102815008776339) (lf 7315628109) (lf 140203907735787) (lf 14228676692)) (node (lf 12282290339) (lf 9076798002144061571270) (lf 17181941996) (lf 139654889193596)) (node (lf 12282388627) (lf 436900847076114464) (lf 3227943) (lf 12282388627)))) (node (node (node (lf 1597587) (lf 279255615845777434) (lf 15369789603) (lf 3342673)) (node (lf 10134659219) (lf 8412634141899923931268) (lf 7449976939) (lf 12483739706)) (node (lf 14966595743) (lf 62128917192721) (lf 9445818464107210014928) (lf 15034081376)) (node (lf 102816082649251) (lf 123709622395033) (lf 141304359002305) (lf 102816082649251))) (node (node (lf 1122439) (lf 35738356244511) (lf 1044961022799544484) (lf 10201653272)) (node (lf 696341) (lf 468418346611146760) (lf 68726792429645) (lf 13087752250)) (node (lf 53328528744465) (lf 5839151123) (lf 1859795) (lf 126458065109076)) (node (lf 7449468967) (lf 6510321741) (lf 3162371) (lf 7449468967))) (node (node (lf 95117487743109) (lf 7084410014100092207262) (lf 9076870068535266164902) (lf 12215058456)) (node (lf 7895918115861830975622) (lf 1794255) (lf 130307497500845) (lf 13893107776)) (node (lf 6778298403) (lf 118761551708308) (lf 8389615723) (lf 131956697071716)) (node (lf 11879686289) (lf 105785658223678075989245982) (lf 3211535) (lf 11879686289))) (node (node (lf 927837191354318982) (lf 55530236715013) (lf 132506789404873) (lf 1491116)) (node (lf 119857371898002) (lf 13758931085) (lf 140203773485231) (lf 16913031292)) (node (lf 15503646887) (lf 9076798002144061472918) (lf 140754468831420) (lf 15503646887)) (node (lf 3422855189) (lf 141302345490593) (lf 3309873) (lf 3422855189)))) (node (node (node (lf 2483101701) (lf 855787295844221082) (lf 8634112179769926238370) (lf 3277151)) (node (lf 12013756563) (lf 1468220762757857351) (lf 15906726059) (lf 1491023)) (node (lf 14966579351) (lf 132506252353741) (lf 9445818464106941382832) (lf 15436734566)) (node (lf 130304007577771) (lf 6241869851) (lf 141304358904001) (lf 130304007577771))) (node (node (lf 1122313) (lf 69823216705567) (lf 495453140528414790) (lf 12886007872)) (node (lf 83572884127876) (lf 7969930299079227113608) (lf 132507057873069) (lf 116560715481146)) (node (lf 123708011454623) (lf 14698602707) (lf 16712130791) (lf 139652204838996)) (node (lf 16040452267) (lf 8389369933) (lf 3252619) (lf 16040452267))) (node (node (lf 253969) (lf 4362584096) (lf 57731273498697) (lf 109961363914776)) (node (lf 13745371906056) (lf 1925339) (lf 62129856929895) (lf 125357211287616)) (node (lf 15369281699) (lf 1761367) (lf 8523833435) (lf 136354877866086)) (node (lf 16174817457) (lf 140202833862871) (lf 3211543) (lf 16174817457))) (node (node (lf 5435957257) (lf 11953940561512800755716) (lf 15638257865) (lf 13423181896)) (node (lf 414348759649124364) (lf 778319) (lf 9372026984762097385646) (lf 116561655005256)) (node (lf 1450151) (lf 119311441764505) (lf 69827176546366) (lf 1450151)) (node (lf 294932) (lf 1013431976446263456) (lf 3195205) (lf 294932))))) (node (node (node (node (lf 1106053) (lf 2039991) (lf 1859683) (lf 3162443)) (node (lf 11879587985) (lf 125908377215173) (lf 16712016101) (lf 15033794656)) (node (lf 2214846487) (lf 1958095) (lf 62129722499121) (lf 138551887888456)) (node (lf 1908913) (lf 119311441666201) (lf 1153061708850118846) (lf 1908913))) (node (node (lf 4630814725) (lf 139101174472891) (lf 468429893160960036) (lf 3211631)) (node (lf 172051) (lf 8486466157489704943750) (lf 1941613) (lf 15302312036)) (node (lf 35736342749209) (lf 8265082710607389065360) (lf 811091) (lf 16912449615)) (node (lf 8707709976289488437388) (lf 6510321755) (lf 141304224686273) (lf 8707709976289488437388))) (node (node (lf 10268778629) (lf 140200686117023) (lf 131407277777095) (lf 15033491552)) (node (lf 47830836387863) (lf 745551) (lf 132507057823949) (lf 131953878499386)) (node (lf 2885984291) (lf 50583239802948) (lf 17114783927) (lf 125359358771296)) (node (lf 62126769446929) (lf 69825498701911) (lf 3211529) (lf 62126769446929))) (node (node (lf 1216014783430770704) (lf 1614019) (lf 66527500738633) (lf 123155503644696)) (node (lf 7969714099905612644488) (lf 5436448781) (lf 110620845065368920025317422) (lf 139650862661696)) (node (lf 1368103) (lf 51682885550102) (lf 8389607516) (lf 139654083887216)) (node (lf 417811) (lf 1843297) (lf 3277083) (lf 417811)))) (node (node (node (lf 1204359) (lf 2039961) (lf 6913024035) (lf 3293515)) (node (lf 1204243) (lf 117111747289221) (lf 16175145161) (lf 16644407416)) (node (lf 4228112407) (lf 62128917192781) (lf 508967238012370992) (lf 14362001487)) (node (lf 102815948431523) (lf 136903762026697) (lf 141304359002361) (lf 102815948431523))) (node (node (lf 13221601413) (lf 138551351550124) (lf 130307766132933) (lf 3252619)) (node (lf 1677893637) (lf 468418346611163204) (lf 68727060930661) (lf 16912924796)) (node (lf 4362346513) (lf 6107603027) (lf 2023651) (lf 117661971955796)) (node (lf 4228259887) (lf 68725987057749) (lf 9482770506747171700928) (lf 4228259887))) (node (node (lf 13490135177) (lf 140200551866527) (lf 9076870068535266394278) (lf 16912539772)) (node (lf 118209782145171) (lf 1679555) (lf 132507057627309) (lf 13087801408)) (node (lf 15235113123) (lf 119311307530437) (lf 2039929) (lf 138553498501216)) (node (lf 12953460911) (lf 69825364418591) (lf 3244301) (lf 12953460911))) (node (node (lf 1433735) (lf 1613893) (lf 128108608659657) (lf 136349643374616)) (node (lf 120409073901723) (lf 14027432133) (lf 140203907735783) (lf 15033983072)) (node (lf 15503515811) (lf 8191327264458147414166) (lf 140754468831420) (lf 15503515811)) (node (lf 12550824099) (lf 53332622835744) (lf 3309863) (lf 12550824099)))) (node (node (node (lf 1597603) (lf 549473243359494186) (lf 15772475619) (lf 3178845)) (node (lf 10403094675) (lf 8412670172895966150788) (lf 7315742819) (lf 12886392896)) (node (lf 10671579287) (lf 101553310987325458780586000) (lf 9445818464107210014896) (lf 15301640271)) (node (lf 129204361715875) (lf 1794139) (lf 141304358969585) (lf 129204361715875))) (node (node (lf 1237127) (lf 69823350956091) (lf 1062975421309026468) (lf 1409159)) (node (lf 5704425477) (lf 110514274869385) (lf 13429734148749317144652) (lf 109963645616186)) (node (lf 53330676293657) (lf 14430150867) (lf 1728691) (lf 131955623329876)) (node (lf 7449600047) (lf 8389402717) (lf 3187075) (lf 7449600047))) (node (node (lf 112711552868493) (lf 1581121) (lf 1908841) (lf 102264782405656)) (node (lf 1253401) (lf 1925327) (lf 139104127393965) (lf 116561118134336)) (node (lf 6778298373) (lf 972894631594852500) (lf 8389615707) (lf 136354743648356)) (node (lf 16174686381) (lf 123710025195735) (lf 3244303) (lf 16174686381))) (node (node (lf 3288473613) (lf 55531042086981) (lf 16175145191) (lf 12483657786)) (node (lf 2214813717) (lf 1695823) (lf 140203773452463) (lf 17047249022)) (node (lf 127005875298467) (lf 123709622509781) (lf 2089087) (lf 127005875298467)) (node (lf 409636) (lf 141302345441489) (lf 3277119) (lf 409636)))) (node (node (node (lf 4630585349) (lf 855787295844155546) (lf 1876069) (lf 3318163)) (node (lf 14161240211) (lf 1468229558850879559) (lf 16040943843) (lf 1695926)) (node (lf 14966841503) (lf 132506252353737) (lf 9445818463007429755056) (lf 16107044943)) (node (lf 130303739125925) (lf 14967070875) (lf 141304358772929) (lf 130303739125925))) (node (node (lf 40133852209157) (lf 11732417495893935505438) (lf 495453140528414758) (lf 1597575)) (node (lf 116558232961156) (lf 8560262138234951729288) (lf 139104127639781) (lf 117660227125306)) (node (lf 123705863905425) (lf 14430134419) (lf 16712130775) (lf 123159664394326)) (node (lf 16040452263) (lf 105181121531399715726983244) (lf 3285391) (lf 16040452263))) (node (node (lf 385041) (lf 35738289045536) (lf 66528037642343) (lf 10201194520)) (node (lf 17593863946248) (lf 1053962173398220994) (lf 69826572574827) (lf 126456722931776)) (node (lf 11611185285) (lf 52232641372183) (lf 8523833403) (lf 138553901154406)) (node (lf 16174686353) (lf 140202833862815) (lf 3227927) (lf 16174686353))) (node (node (lf 3288604689) (lf 11953940565911115702276) (lf 136905372803301) (lf 1409103)) (node (lf 50579682574356) (lf 909391) (lf 9372022478413690945710) (lf 117661166649416)) (node (lf 1908903) (lf 123709622509769) (lf 69827176415294) (lf 1908903)) (node (lf 9076653868811560468630) (lf 1153045214564909216) (lf 3227973) (lf 9076653868811560468630))))) (node (node (node (node (lf 1204357) (lf 16711606425) (lf 6913040483) (lf 3195211)) (node (lf 14027071633) (lf 117111478853765) (lf 15638241481) (lf 15302230116)) (node (lf 4228128799) (lf 1712209) (lf 508967238281003088) (lf 139651399532616)) (node (lf 1044931881714614408) (lf 123709622493385) (lf 1153061708849987774) (lf 1044931881714614408))) (node (node (lf 10000343173) (lf 139100906021037) (lf 486445941139210276) (lf 3244399)) (node (lf 5704425491) (lf 1646665) (lf 62129722712165) (lf 15436529766)) (node (lf 53330676293663) (lf 8855446076609906966672) (lf 811059) (lf 16913129596)) (node (lf 1433647) (lf 68725718605909) (lf 141304224555201) (lf 1433647))) (node (node (lf 110511187370117) (lf 105015911309487) (lf 131407143526567) (lf 15436144742)) (node (lf 1252047977422446610) (lf 876623) (lf 132507057823917) (lf 136351925076026)) (node (lf 3422855203) (lf 50583239802900) (lf 16577781975) (lf 126458870415456)) (node (lf 1369129474381430800) (lf 53332690001951) (lf 3227913) (lf 1369129474381430800))) (node (node (lf 1187975) (lf 1630403) (lf 66528037642313) (lf 125354526933016)) (node (lf 1269787) (lf 6241755205) (lf 110621361578709332567638062) (lf 1597519)) (node (lf 161631296610338) (lf 122610110881943) (lf 8389492828) (lf 138555109113976)) (node (lf 12550856883) (lf 53332622934096) (lf 3178789) (lf 12550856883)))) (node (node (node (lf 1335431) (lf 136352328237208) (lf 15504023779) (lf 3342667)) (node (lf 1812111379) (lf 125908377182341) (lf 16712016073) (lf 16912842876)) (node (lf 6375596055) (lf 62128917192777) (lf 508966138500743216) (lf 14362992726)) (node (lf 129204227498147) (lf 119311307448473) (lf 141304359002353) (lf 129204227498147))) (node (node (lf 13221666949) (lf 1564735) (lf 1062977070778040516) (lf 3187075)) (node (lf 5704458261) (lf 468414498119122952) (lf 62129722662989) (lf 17047142526)) (node (lf 6510092321) (lf 5704933395) (lf 2023635) (lf 123159530176596)) (node (lf 7449485359) (lf 6510321749) (lf 9482770506747171569856) (lf 7449485359))) (node (node (lf 7379382255801213173892) (lf 140200551833775) (lf 8781695141208057757862) (lf 17046757502)) (node (lf 118209782210711) (lf 1794253) (lf 139104127590605) (lf 109964048269376)) (node (lf 8338730055520019054755) (lf 117112149942421) (lf 1153058410315186392) (lf 139653010145376)) (node (lf 16174686383) (lf 105784551419033653416149022) (lf 3326221) (lf 16174686383))) (node (node (lf 1433759) (lf 55530505183301) (lf 15638257893) (lf 138548666662936)) (node (lf 120409073868947) (lf 15906513101) (lf 140203907735727) (lf 16107724912)) (node (lf 12282355879) (lf 9076798002144061571222) (lf 17181941948) (lf 12282355879)) (node (lf 12550824083) (lf 53332488618016) (lf 3178801) (lf 12550824083)))) (node (node (node (lf 873787397950718084) (lf 549473243359494170) (lf 15504007331) (lf 3211615)) (node (lf 12013707411) (lf 1630279) (lf 4501501009324950700074) (lf 1597622)) (node (lf 14966579355) (lf 101553901283135817486237712) (lf 8892402629997261095088) (lf 15302516836)) (node (lf 129205167022243) (lf 6376104027) (lf 141304358969569) (lf 129205167022243))) (node (node (lf 1368199) (lf 69823350956079) (lf 1062977070777794724) (lf 1491079)) (node (lf 117108257235091) (lf 119311039013061) (lf 132507057873125) (lf 12482895930)) (node (lf 53330676293649) (lf 14698586323) (lf 135255098540210) (lf 136353669906516)) (node (lf 12819243183) (lf 68725718556749) (lf 3195139) (lf 12819243183))) (node (node (lf 112711552835717) (lf 35738356162593) (lf 62129454243941) (lf 105563317338136)) (node (lf 144128933447761928) (lf 1794243) (lf 8855504637150434525356) (lf 117660629778496)) (node (lf 1315106069256880132) (lf 117112082825364) (lf 8389615675) (lf 139653278580836)) (node (lf 132504104607917) (lf 140202833862875) (lf 3260687) (lf 132504104607917))) (node (node (lf 2214731785) (lf 55531042021381) (lf 136904835915977) (lf 12886310976)) (node (lf 6241394709) (lf 663631) (lf 8855513644349823500462) (lf 13422420040)) (node (lf 8486322024707295297670) (lf 119311441764553) (lf 69826438225983) (lf 8486322024707295297670)) (node (lf 409620) (lf 141302345441441) (lf 3350935) (lf 409620)))) (node (node (node (lf 2483134469) (lf 846779546229620890) (lf 59930162274341) (lf 3342687)) (node (lf 1220629) (lf 127008023060679) (lf 16040943787) (lf 14228570196)) (node (lf 1318945) (lf 123709085524113) (lf 1007715) (lf 16107823216)) (node (lf 130303739125901) (lf 14698569883) (lf 141304224751857) (lf 130303739125901))) (node (node (lf 40133852274697) (lf 11732696719070832476190) (lf 468430992672604198) (lf 1105999)) (node (lf 1237015) (lf 8560262142083443769480) (lf 130307900350637) (lf 123157785346106)) (node (lf 123708011454609) (lf 14698569875) (lf 16712130743) (lf 126458199326806)) (node (lf 16040583343) (lf 1826911) (lf 3293443) (lf 16040583343))) (node (node (lf 647185) (lf 4362469408) (lf 62129454243913) (lf 13892780056)) (node (lf 17593863929864) (lf 5436448837) (lf 69826572574823) (lf 131954281152576)) (node (lf 15369347237) (lf 51682885648454) (lf 2072701) (lf 139653412798566)) (node (lf 1466419) (lf 140202699612375) (lf 3326231) (lf 1466419))) (node (node (lf 5436219409) (lf 117111747322053) (lf 132506789388489) (lf 1695916)) (node (lf 50579682574348) (lf 1712335) (lf 1974385) (lf 123158724870216)) (node (lf 1351817) (lf 136904298930391) (lf 69826371108926) (lf 1351817)) (node (lf 1581239) (lf 1153045214564843680) (lf 3342661) (lf 1581239))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x193c30e460d8c6a183216ec64105b917de31f85f684cf00e4133429186020a4231ec0370f190a9618082a485430c0415042a386020a8a2fdc6410bf50a7617c829c85370be414d42dd8c7a0b7200ac01505b9002e00582dc8027004c16e40178dde005a34bc6ed002d19e637980168cb3196400b46318de2005a317c697002d18b636680168c3b1bd400b460d8cf2005a2fdc6e9002d17de373801685af0b5c00b426784ce005a134c269002d0b36166801684cb099400b426b84d6005a2efc5f70bbd173e2fb85ce8b9317dc2e442c98c3a0b22001c61d000517ae31685ea8bbb18b42ee45d58c621fca2dbc6310b6d174631885fa80cb18bc03242c98c1a0b22032c5d100c916fe2ea8064800716fc00144e585fa13923d6c26b0f591efe3e287be90ef150443b48af866e0e82023c38f008d068e26081a290171164405424783ce091a273c2fd09cd0c5e17b831687a70bec1e943cf85f60f3a1e8c2fb07a10c5617b83148fa709242fa429184ce1f4a027c265052100ce019804e864b0bfc192432785fe0c9a069c03501a5034601a80d08f1b06e43c644f7860a13da0bbc03702ed0f8e18183e2868309a41a0429384ca0a4a27cc30509f113ee18284fa883709ac20d43e186060f82152c26705490a8613382a089fb0c1427e42a384ce0a8a437c1bb10dd228618182ff114122b618f80729157137c454c407087921364268564914f151c14f844a90a30a7c42845d78bae0192404c0031012176a2fac5450b1508f62fa823c8fc311bc3f048a5815e1e22451c40f086116de2db800291430fec3894561875a158244fc27105592276209814e9137149c21145b38006055c2d9862f0bcd22661018694912f108c29381f891170ee4445489587b60c741be83f88c4b063410c4607831e053a272c2c909ca181c318862490e71ae4439489383ce22460c88218911f13ac2c2484b815e212a446c4c7086d222e0598870879b0f341e587a49113082432948878a86162a442c4c702be10da314c4f10b090dce18182ff08010db61b6852f06e517d62fa80648baf18a42eb429584ca0a5228dc47309da146a441c04b011522060af87e083b307fc32b41cd83b2073243fc24f04a201ca43ec31f080121ee24084b7896e21e62088430868b1594290834490ef05c427a844c90eb15442b248738c7201ca438c7f703ed21be24f819890db06340a7486b8aa215f2434c62f0b66000a2fec62d0bf9171e31685c690cf13242b54865816617be2f781f690c7155c430c3b50ac9183e30782c890bf12942b8485d815e07da42dc0a903ed216611781fc90af02bc06f4855895a159a429c2710691214602682bc909f102c206877a909b14841a3484b83f217be2948346838f071c2f78064909311e42a745d38ba60192423c299108b101c21d447788ee153a421c12f04bd21061958346907f11a4218483d861e0fba304c609059120ee094825a8f7b09c43de48398ed220de10286ae906b057c2184833815e0d22418c1ff0d5d20be0598788905b02cc0fb482b8ce220a610186ae8c171e2436545bd859216f43054827851210ca0d1c2270322068a3c8c1390f2120962078547053e11b42284823815e07ea11fc065047e17d62eb86290be920862568562903f0a2c1a8481d866e0d5a40dc40f050a11b4219481982c20a3c219481787aa0cec1b54815866e0d420e7c1cf00e5204e25b8411085d204605c8354901f105c0b68450808f011c14382bc8c0b13b40b9844c8b6b16d430282c8901b137c1e2857e9017101c21148098c6216da403c1c50626143a402c21b073a162a401c5510ac5200619583608fff02bc3fec1f70ff714a41a447f989de073c28d47f78a461592123c18b048d1fd6142842e8fe7181c1644247848e0862126c58d0add092e125824d00e51fc62c887ef87b6150c2c347ed878a15f23f5c4890a9d1fa629983528fcf0c6420147e5881e10ba3f1c4d108611f8620784328fbf0754265851c8fbb01e412f411387f2100c08981408fb70bc42b547d989da16123ebc29f0a8e0dc23eac5570ac91f4e29d853d05491f4629684308f9f0a1421947cd82d2061a3e5c40708b210923e4c2430a8a16123e3c0170f8b099413382bc839b073403947c3899615b23e0c33706a51efe15f82bd05da0a523d6c53308261eb41aa47bd86560d223ddc3b90acd1ee62a1836e8f6f057c0c345e18c6217823dac3af06950f661ec83a08f6714cc21946eb8dd6005a3d8c31d057d1ebe18e84028f5b02dc00b46b38d6618e400b47ab8b221b623d4c53b08d6153a3d3c11701e51e9603282c90ba618c4303434d8a660d3421947a388fa153a3d0c33506e11e7e207846f08991e76094825e8f370cd41b74799866e14da3cbc33506d51e5605b833906a51e4e10186988f2304f403945d987720d1a2e1c0650b8617623c7c3b507d11e360a581768f1711f426384308f1307840fb4787826a096a3c2c12f04b51e0e19f85368b77000c03285b70c62174a2dcc0030b7616e23c0c1e103e91dfe10286988efb090c124822a8ef7000c16485b90c5a18223bcc4a50ac51dde19181dd0a35170600185c30b811dd62ab85628ee7075428a477180ca07242f7c5d10c5e17ba16cc2d9002d0c3618683b307dd0f061d283c107d11dbe14283508edb1db43a8845d0ea51db623184590eb1) (q (ReplayFast.packedGroup 6 0x7ec212842303c6079404f80b3015202c4136826f0b721aec32a84a50a461adc2e686bf025e096c31c83b5074a0d64364860906f6124c46e86bd0d8a245c36588538b1e15aa31cc1ad07de0fa403f81110b7d17b600189850d8e1ad4232899d10861afc0fd8425013e02cc054826d0d7619542e6c38b06b1000e4c286c70d6a11944ce863902a6216421c82a313421aec00188430d7e1adc12f8259024604a4096865507161a4c49286bd053210ec21f81b502ce17ac2df4003930a1b1c4d086bb02aa054c232899d0d6e173404f80a50152000c2db86550be617b448f807f00f20acc158826d05321af4429837b06a9247e4ce89850d8e11940d589a10d7605540a986b70ba6072409181af04720444365895102ce1afc21f891f128517360d5815502a607dc0f286e7000616dc2e685e30be217b40b3843d134609bc4d285d30392014409184db01f204041cd8608934b016c096807501f204041cd80e89347108428081c900fe01e415949a18166267e13887fc835f096c091812d035616fc2dc86e7131d06ae0d781ab08792166361899b03ee077c34981730a92265c32a812901b2096c05f885890a70ca419a86bb0166214a4cec52703ee266e05489998caa265e1018692932b163c3ecc5410fb1264e2d187de9323054c0aa86e70b6e263e05281f6931b07d42938424914f054c2dc44e989d210544534835881e131c41a498b80f201ec287427d803a09f24b9c9730ac526261ed85990b05261e27685410b0604742c2407780f601dc1f64985840a1a4a4c1c14303e91e3619a837906a514e629c85970a9d185e256880287a30714258878c8233185c1e840d187b60dac1b6833d01a204642c34581853e16024c0c33506f214f44bfc95306a524562d4891492fb0e8c4bdc5550ac925e61d889778962159a4bac5650ac60bac1d18608916314ec45849738a3e10824b8c0a903f525be0fd81f512db02b437347eb871a1faa4b5c5d30b7e16dc37380a103ed226e44d81f492d31fdc42e4967895618221e5c3cb11bd259611b82390f492586254896092c7070c3c687a512c3154c2b1495f838a070c062823e92bb138426e87a492b704ac3c7484588ae137c42248ab88ae22aa423c4df108d256612f850f02620c524abc3bf0f2d0f1e1e283c7047d2556136842092a70dc41b5811b012603424a4c8c9129210ba4a8c30f07d9253e0e2825e929b0cac1af425d846e070c12e4313862604dc1f6494b866a0d42408c28710212526018804e928f04bc1f54945853210ea45ec53d1179250e14c86bc9283168448a493f8256036249ec4c30ad924ee2d0856e909314ec4244939881e114249bc53506a524d61c7835492671a4c2ab86ac8373049c12d414b8372052a312c15503f112260f686248297052c0cc41cf83ba073a238c5a90a9e11c424482a292630814356492f863a0b02496c35112570d4c494c02f052522b61fe840307ba22b2493c3d707f90cce19883330ef524962a580cb0f41065e0cb814e9247031406185ba8ba309e42e885c492430a1448c8432923f150c1c5891d87b61e5a48dc5990492151444749198a660d5248bc3c50af1245629e837f0a9d244e1d385649223033419e87d6921f0ee443a410f875a1592082c105021e0fa2081c23304b6040c10b44e5835e1392486c4090841188e25a82c90c45242e098825e921307042844907829214aa482c4dd0af5240e17b82fb07cd240617b82fd0a0d23fe38a87a491fb04c42df40c18146030406c432f895e129c20f860f0b820cbc05183488c831c9c00a800b0026190232cc70b0cb123ee261856a802f132c26a871f002a002c009801691f304d412f48f7821a036247ac1e1042d23ce2c985a70e9d1eae3d586e491e323c43b285a30e9d23c62c8858f0e910b7e17082df069523be134826b0a6d23b617b82fb07d923ae39485930da123a61a382e70691239e47386e50b1e1b7a473c5930b4a1d92472c4d10ae1238e1e280c6901320240634109820e04242be48e185fa0bec2bc423b8aba0f2411d48c7846a231a46fc4df0af1237625384090845236e05f80d891b313742538508847708ec2be4281850211b421746598016196246bc2351075235605f81fc91771b4c45d48d38a7214fc35748d1846e08e42df48cf8aba08d43f648cd893213da465c69d002a002c009862e9193103c2358430918f157446048c5889611440de84f891870a5c15648c189be15ea45cc00b11711f0e11487c28c63002c31848bf865e0d1a45dc0150026002c316458186da0dc42c088ba917b0e0c2a748bb8a66112a23bc53b08ed22e600a80130d65196600a8658916f186c1e74631802a004c31848b5886610c4178804e916714ec2cf88b188e2153a448c54109e2112a3f9c74502a61f1638885ba8f1b070c25487a48deb0c8c2cc851c8de717dc2dd46f183de224400946ef81de0f541d046ed86da0dbc2a382a28823104429b46eb83ce092411046e983de07b416b46e783c607942dc46cd83ce092410c408b8086022a1ecc33701da0f6234bc5670ac60eac1dd85530c11113e227852d08a519e607782d68cb3004c31a464d8a6a07b4324c26506ad191643485b90bce18242598156802f192400b46438c8a1a5a320c64d0cf118ee31986588c63192c318462f8c6e18ba316c63b0c5918d632186ea8c3b) (ReplayFast.packedGroup 6 0x7ec34e85230a4e1b9c20f87d30c121cac26e849686030cac1a48271002e118c47487130df20bfc180826d00920aec1c9865f0032005c17a8303060a07dc0fd869d0dce107c3e986110e5625640e288d08a33005c17a8303060a07dc0fd82130d3a051c0f280250fa616e4468872a8a231cac0d4c1a90d39084e09b894e828b051410944bb865602cc1a344b18b82180a254c30105fe121c4ef43ff895a1582081c9db002e0ffc35c85570206208438b410382061c6c237895c820712a41ff86b90aae0c0c18285630aca040c11785f50d390e6e14c835e82070ffc35c81e10aae005c08182f5042e09641cd83d089530ffc35c8017118e1caa1ffc4bb0e56146411c82370d3a1cac288871b10061cac00b84b109520ffc2a8801705ea237c12f8565072e0f421ffc72b04aa0bd408f83ff0e2604dc3d283a310e90ffe1ff82050e45146625d872b0aa2005c460871b0d3a144600b830102e6152449c86170e2d0ffe2af801709fe0bfc181854d0b5a0ffa25dc30506062782139c4b10776159a11dc9c503f506a618183050be9024619c8268802f0c1417f80170e3e024428b81d50cfd024629580910e4e06a417f8017060a1c7c2d185110a3106a6048852b0cfe1a7439382d505a60b2c38f871304e61cac0d488b9044e005c2b841a985ea023e0f0823b0f021e2411a855d042e008412c825b011e06a2139c5450b750246295871f13d2024413984bb016207ea25dc1550b3509ce4e8872b10060bac38f83e504e607dc37386b50c32154417a84ba84e709cc059870a84e7274439588030d3a0f9435a82eb0aa21c7c17a827303ea1b9c30c84bb8c12124c4f3857b0af208e41e7427385d61c7c18082f50152197c364870f13ce188c05281530ef5024625d84550e3e1c4c4f4848108ea123438b871b0df2101c139809113c527a62b284bb89761a724f3c455092a124c255871708fe11a437c89450e35144617f83030382144412f811f07fd274600b871f05fe0c0c18285990a3216240e089d08b37120438b452b88aa005c38f82ff060a1b4c2408475091a076c38b871b0df214642cd85ab0b4a1cac38987270aa2101c295827313c70bd44d786e703ed14ae2a8887501230e8c20382f504e626bc43285630dce07d4295815301221912068c54301a112ee16982d506060b2c18285570aa222e43e9872a802f1c7c33f82d3002e278c25d49e5894a200a4f1c4a505a60b5418182cb060a200c2b1872b0aae22e44f0c7d30d39277e14282b88b77163c2dd495d92ba05cc34e49dd82e625724edc6d313b307fc34e49d593aa1c8a4ebc20504161a524eac2d305aa0b2c10288ca93a7081433949d1845e09624a4c38912910dfe1c8837f0541273e1d6856692ff05b44bf49cd8aa21fb24e4c4bf1391272e26a84c1002927262698014938f1da43a585990ec1271605886e6865f0e343b741f9815e189419781f8938702bc1a340a3814622fa15bc47d086e1f4428e854f05da0adc19249c188ca09c442c49bf8afa06d42bc49bd89660ec42b3496d83f607d44b689ae93770efc3e9497f83da105c0ac886c8c830cd44bf44bb899a12ec32049b98916153a4dbc49b04412686299842e9293234c2a744718a762522148c29108e1258e19a89a0832f10640cb495d86020c1422748ad838a258a1e3c2fb078d20d617e895c879b0bec1e6437386e622b22c0c4691069156e2a085808797156c1e5497b88de25ea423c457108d11c601c8470936b1554489498983c2216a326c1ef0c9923ce2a18988907f103c41f419783da065a140c40f05011bbe19e86ee89d311cc27440178982005a3d5c8f30f551f0e2d287c29123105444848b98d7222e2318c7230c610a4601c8290854b00e415242a380720a8a363c9850d8d1096395800b136909ce1398155084926d63958015002618724d9c1730a9224e6237893893631294283432f82a60cba4a4c40f08962314168849912910a8601c82a092cf12b435284a51192057c339445f88be137c4b349af90ca25d24d6c26f04e61dea4d5c2490b09269604c86ea89c70ce40498356813302644d24327846e138c2bd42ef85de0c9a14ac29505e214722ecc0ab0bb126a614f82bc934f0f242be45bb860a0c0c2c14215880e115c21e41a9826e095c10a8145035216ea4d2c11501a5268e056803d01bd26861ba8352933b0f5c2c3499b83d2099a4ccc0b3015219824cbc55110c125ee207816102b6099c228496785320f1421d851f0af1250e19a83751259249639184bd099e18c2229c54708f60a7c22941f1802a07c248fc33f012a0e8248bc013001602ea0f8c01300160b740f888ee8f5f0e1c3d748658aa612ac2b1485986921494210432f883e0cbc196834887870e941e183e88d93032c2a5837b0f41000e00186b103fe1a4a35ec3b5015221c235ac3ab12f518e60fd81f5014a02c429181e30fee16e42b183ab0776259a2e6c1f50a46158a2e2c8690bf209e20d7c3af10c9000e4cc80a903ee17340d786c30252096c12f81c1045e02a4001847b02a2077c34981730a9207f40c380bf0076035a0d7c5cd02aa054c00182a7133a261436386b708b206bc4cb8655015204a40fb825f03ca1b9c0d585b70bc617144d2804112d6043406b41af835e09622f6c079047d17364cd81fa800717b400189850d8e1ad4232899d03ea))) (q (q (ReplayFast.packedGroup 6 0x9541a182de941700b40274a09898e147203dc3af0f6a037c00e807a8c27123c45e45ef836210f22e4c4d511750c5e50386e085bf238c36c86d5075e18642f7865680f70d2c1f780df00f60b7c1558317008217243094a07840a1a52502c1650076061a501c5fd04f12806102869e93ff081435149e793ce1aa24fec2050ca527ee012841f0b6517be05785ee91c7186447186650e221cbc05781f703f614a441980250dce04a412d825f01be01e446848e38c3206e40d786610e1204d43c3825f046e238c05481f701be078c4b5c079003625aa471c13503ea07ec4b781e303ca02b446885b700f227242ed88e301b9178e2f180e88c331864414480f81721eb223cc479101d27e609180fe93ef05b413346198c3227d610186a28c33080c30c869493e7089c2354619840618644c8c9970d59186610689f28bcb1a9c35486a108be1a622ebc92b12950b9605c861881ff174c2df8991047501961f7807f0bae01942f285cb01d203f407f80b105ca01424f9c2030d36023c34989f108d619ca4f8c2270ce515fe17e82fb0afd27be0ae81868fa3057c3e849df816e277a4f6c1ef0a6d27ae20b89e983da14da45fc0a7117d1e0e0f7878293cf167c2b7493d8b3e24f2258c02d05250a76258829c93c7134447949c980fa27224f0c2350d25277e05c862c93bb013415ec285090e0af24edc68d13b3089c2b74321891a0c8415f49d5821a0d821a0c39f06812746142847f0571272e17485c4939301fc1f649c5828610fa4d4c5b70bd2059a157c299055d192613486489343233c36344bb8f121b1a10bc3af097501c60f0855d046a01c43c480f5042d263e00186c0900f07944c74513844e23920dcc239037111c626a8570847708ec0fa446b8ade15c426585b0821f154408741bf88d611c20bac41702e9032e1ed80cb07020db401c8591100e1fbc0df85130609266e10186a6922f002c00a891692bb0c1c156495985aa099a4a7c3210a3524a61ef858a8ee711d43b947e387be160a2adc15f0fc506a62378385053e0134412855b057a05b406481a8922f004c31d48f3844e15b245cc6850982190a289c30310f9022628980890a29228621a84d3097e2054318417582ea1142443c4110da521fe23c848f0545139624984e481a30df4068480b933a18c2403c5910b051e4623a84ed089d1cae26086308e4f07fc370472383fe1a9a38fc1ff0d451c6e0ff86aa8e2711bc20788190e2614da0b1c163030d1c5e12481e703f91c4e0b9870b12711c3e36984328e1707ac4cd46f986ea1b4c4a546f1870e1f9a200c37d0801034614f80d08c87004c00580150c851b4e147828b05ba1b26009801504c91ae6267856a8d3b0a2c26984368cff13b4479465f8b2216643b14619850e0d62301c1e70a6d17ee2c788fa8beb00d401c837089df13bc03945bb821a03722cdc1ad12d515de276844c8ac307bc321452b87de0e5c1e942cb850a268419741cd866a0b2a00bc0170399144600b89ca8953005c4e4447d802e245a0f8c01703e1073e00b81ce8017005c0054013802e004a1f4c0170de1005600b8014860b005c43f424b802e092a181c0170f2101ce00b807285ff012414189a8851b0a341ac42f582a61912170c40f0a6d0b561a8802f06a50b4e1a883530fb624a2165c3770edd0a2623e891483530a241324189850a0d62084c3e905c20fb2081c7670d1a1d84265857080e308d412d401793aa0b4c35c81030e4e0c14252807105a61ae429581030e4e276400b871709a219fa00bc22f002e1534081872709fe0b54165841d09ae089c0d4407180e214ac08489d90da6005c081872705ea0bfc181838709520fe438b859108c61cac11b869d0ac21c6c40584df02a608542848167038a17ac468407185a61ae4081872700e21c5c0c488e50cfd062608181890e4d01c616986b902061c9c03884a5060b19fc180c2270ae10b4e295822f13b21b4c11a851080e301c437c852b02061c9c4ec86d305fe0c0c2cd830507f2164439583010ae101c620e86f90a5608bc08489d90da6040c39382d300e20bfc18182cb0b360c141fc892d0ad2164429a83390e5603cc11a821b0d710c164ec86d3002e1be4233852b045e0bd418183050aed166e4ec86d3002e119c295822f02120bd418183050b3615de389812f100e210c187830d107a25440e18507074a04442bb87a50e56136c2c585410e35166e00b82f506ea0e2c387865f015204a43ce81f703f603644d181c50386051c49141a98ade06a42d8456188f62772295c10913b21b4c12d811f025204bc32f871307162282084c1030e4e1c2c084867f044e20bc35c4301846a1ae40c4c2270cfd042638589d90da606243878109045e0c04395823704721a74101865f015e005c17a851990ba208c2948147069200944b58497838a242a180c303060a221a084c70b105e1ae418087170166005c231830506061a743e9872b13b21b4c12c81f70212148c293857b0a021082180c4970cfd0626385818901660c0224bc10311ca1c9a180c32b105e1ae41a4810993b21b4c00b82f506060c140fb81fb04b2096c34e8523028e079401281c503861f4c2dc85bf02121caa0c4c70b0656040c41786b913b21b4c393801705ea0c0c182822f01660d1c47483490a3219fc24488e50e2e0c0413b85fb03de08640c483a903ee) (ReplayFast.packedGroup 6 0x1aac0248755024a0bb443e87610e42244c0f380490e061d54092874105da21f43b081bf01aa08bc10d80990682211c3ad42ed824a0124149c2270d1901260df80d5024a250414982ed040a01242fa42ed86f208144164293809206fc3d182930aea0a844a08049024a22c4462820505da14b436342ed840a0bb2149c049037e1e8c4a08049024a16841c48205109211e4363852d0526122c297854e8a5b157435484e591821a9a23cc205079716843de42d38936087a046c57505bd012609281bf01aa08d4363808d090a012429e8941066a0b4c29640498092280410282ed0d460f2c2cf88fa87970a8424285e5081e206423c42ed8b42278c33942d3866a0de429e81e70a6e103c1e5408d81aa0b4c29e894106f20cd414982050d4a190435182a3116627ac354869b12e205540a9821311a216e4046895885a71dfc169856f040a27c2169c59f1432168409482050d421a8c1e289508527168416941258526049435542e1900621d4175839709c904961498767121e049439b41318f0e1d2a092c2930ece06fc17681250a9626244cb86c70e96079c170412585260bb415089b30eb606fc37c87670aa21c8412d8259024a04c446083270ee11be617682930ece08d436381e70df2152c445873705c223264cb874a8df30a4c38181bf0e821c8409480a901be02a4094803d007e28740f181f6868f243c3b342e186ea0cd417086f8865b0cb41a342ed852606fc39087670eaa02a4176897085270a4c49848c5890a14ec207887f12722314225817911910a4e149853e8f4708142fac7870d4514b64c082a3081e206429685368a7f08144e6442f898a10ba1e5c53f066a17d40f382a30f1a1e84049894b05aa14dc20982648527250414981bf07961e8c4b6c9890d8d1e8e242840f103214ec1028479054227b4296c1ef03da099a23cc53b08f225b431743cb852625041c48205037e03541518a0d0796081435487a30a5a19cc3c5c15f0f150f2e1e58a150d4d0f2e0df869b0d4e0f2c3504a0d871228321e5c12904be08e41e549ed866a14da37cc335102e104437c43cb87960f44401496d867227b2149c931142e250414981bf01aa08144c0896d139b265c351496d8522289a176c15302aa287a149ca17128206fc10282930d320bb44e68a2485db288c2a886a3026a15941d883a312da05540a98a208527185c33986a9071216a424581d50a9e14bc1a882d505260bb4266851c944f185c3544a258f0e1cf2511c55111c12886432860912ca16e401f80a101bd25b62a8896c943f07dc40188650d6a07943224a1d846e248c06c49cd939a1a8a43fc38910fd283629e864086630e5c198835e92d3070c47e494180922802485c4b105260bc40d0480f850a121c3e7880f124123ce14780b906b10b8617082a2806300c413241bf92d206fa464c499119122c62d088fa90ff16a4458482d866a258c29e894110fe254a3d1c5a90f4514462888570868315240b981fc84bb20b4094825b105a02ac094825d047214640fb852311c10536250814d0835027604e834091df002c00a88ee905b13fc485857f141a13fc48588f3105a19cc35389130d4a156e237855a905b13fc485882c941b13fc506485188f62142032c1ad00c91c4e2a4871290fb168c2b740cb8a8a032a428c38510a10bfe23d82fe902304f443e4483871e2042190c04b06410b2e24182ca92531514301488188de220223cc53b08f11f8e2a189288e2f150c3f146298a8a1c5a1bfc5410c5105d62a4817485230dfc14844b185e612c250dc52303ed156e207855a941b242c101865d04b2096c0e281c302461fec2df40a7814e26160f281f6921723cc4858967046a1a4c34d8239046e03fc35285130ce5242e10189670cba23443fdc0b303ee242c3fd40cf806a033c03941bf837e19b24b3c1c5122b04b412f490b8476284c0fb48f3921e1d8c452883b0e4a08dc11c8519815e1462452c90f114520b626f857b0a4620b2451c66f0fff080c35647a98cd60a5610186a8851311bc45141bf84061aaa024ca0d009206fc5088a0d009206fc2d48205090a0a2429d840f0f520dfc49c81790ffe1ab2144c20505121a9a0dfc289009228342ba8343114a16841028295054e06fc35348a592620a2410286a70f631aa44b388028513012450687b11422083410286530d5a28343d88049040a0a2435085d9865617623ffc9e508611ec650680490f6216844e984d10ad51ec64b482050d521ab434d890a8dfb132c4794295941a168434c8391052901260248a0d040a1ec42d086fd0f7b276433947b1841a194a0c1c39108ed012650b8a1b009228344b4820503061a641c885a9052b11dc35340498916283448a8205087225a42458a0d0b520d0c15282950722012214ac2950d3202bc3de46fd914a261214ac6fd030709c43ff4049863a0ae43d8818300920a52485c90b1429286e5078a19840a1aa2507ca0f142f08143524a158aa22302507c617126127e60928a0e92d308344fe491384b2096c0e281c313f1232e26a88ca837f06fc3d448fd824a23f2379c00b0de506fe1bf81be9217154411c890b122625a4456490b921625a61db89689217242c2a8891312c22592509c0250dcd28462d188fa90fb0e4c43e47b1891a1ec2116c22d043124be04a8220804f009c017892e941f04c42e94a0d8aea)) (q (ReplayFast.packedGroup 6 0x144c180841b021606740cd817307e61f8c33c80cf0886010c0c3410b89aa1caa07ec12904b604a43b380fd0d7a1d2a07ec76702f61c842ba83e5138e042c3a080a90f1203f44af825e821702a43c486c705561cdc2ba833506ea0f6c3dc80bf04221d9c39080fd8152097c0fd81f701ae070c0e281e303ca006c11f88690216172c07e80f9077601420bdc53d02f615bc113896c82f704a429e86ab02f6096c094847901521e2406a86c70b52079c2a2822f0b0a13642c3876105561cdc266837f093e1d6c3758099055218a419c8165082208543aa45a983ce062c4d2816e899b1514054858509ee236c1f944798ece02a411787ef08f105ee41d8767045e14f4355812901521e24363817b08f314fc3a5417b83ce1514325834708f20c8c26688db02f511de23b87708b3f12340af82851119153e1528130885f1b4c217454b82e61e4229fc3b510e114f64e9868c8a7718242aa89748a5b15d44698595137114661ba891c8a170aac34f424f82aa229a0b7c54502de093c0fe44a9895210d2277c16d029d123e24287b6868f1514182834688f3151448d824910150aae09482aa8803078434943918b322252189c599063a0f6c20042ef8722123c29c42ab84b60aac177872902520c4a235c4d50ad50aae09482ab06260cae17c82fb12990aae09482ab0e1a0c4a155c2ab11da0c4a155c22f05561fc4388831282f707f40be817b0a390c4e05782ef09dd0aae155846b12610aae235876708f20aac057832b07b204a4235872505de07dc3ce81e1035a0c4a155c46b0e4a02bc17782ab0e9a04d4277c1f704be07840d683cb062717b442b42ab88d61d0c2a28725015e08bc1f287ef07b6197c2c581f709b214a40f181e5106623a441183cb0626009428c86110b6e21a40d6805d0bb617e420f80c704f6036c23382ab0a19139624f81bb09ed127616e801311dd11e623586ac88ef01e406f446b815e07dc29181e303ca208c3fe89fb0ac5117e17d838287e7079c1a043d98222275204ec49f093a1bac04e89288797041c47b438d8e1a1e921c1c2f906df253438643478b32161c2c283dd09dd0c5609a88ec85530e743d3405d80ba06d4285850905520c52197c4b30acd0c861db89768627284c41142f391c2154439242ef84ba04a4055825b04be037c11b807903921fec2f842ed82d2053a16fc2f314150b2e16f819f04ba0b2c14a42df833e243c3ff429384061a6a0cfc19f02060974149866a8597040c149ca1105250af600680050c75040e0818297811a1a7a081c10305260a5c352825d0d5202cc4cf8699063a12344c98672852f080c08182930cce266412e866b133e196c18e848d13261942149c57504aa238a148c2030d4906fe101869e824b080c092419f921e19ba0bfc6a50406199a081c1030d3e049644586ac82072294046c2030cc1012602580490d5501d60a889708093012c03a855f037e012405487890d8e023427f8103009606fc05487890d8e0a4c03a408d80ea012c2ba82550b62276a024c049009601d40468387037e192c06a80a90f121a3436381e7044e0c04123856f0982135431883370f820f6416a80bb00e6247c04a831f07e6087c0cf819b11050236025873704ba1d8403a80490aea095447185a3063a1a3424687de80eb012c3b388c90092012c0468075024a0a141c3868d02be2282092c387020314cc3b74075837e20ec02581bf0eaa1d9c11a8239046e04a412f804b037e1c8430b80a902521dc403a81fb03ee040407c815503ca0eac37385e2811b012c1a38736809701240258941039a06fc02480d5009614f44a0820505220bb44c08297053e1a9435388450d51012e024804b0a762504046881b02f225ec19c832e811b0494046893b040a06fc35186a50f0e0814024804b0a76250409282ed0d52023449d86a30d3606fc11b823911f2071407f4125840a1ab40bf804b1282081443f87b080970124247808d054a25041c6812512760b7c142893d057a0ae402582ef05950b7e0468125040a279c16f82050d421a94353880d040a1a841e283130d3608dc11c80fe85bf0234092893b13fd0496102812502ff26443514125809225041c682a5024a0af4142848f02fe1ecc1974125840a25041528a0f00920e340df80d504aa1aa42d48130811b01240df80d50aea0954092829105be14f41c1848f040a22f42b4808d05961e344a583351302027c143829f097602ec00881ef012a024c29b836f08360b6c25083e3023a0882176c59f0fd50b7e1488125040a1a8c35088cf13e21b1a148c9310a7e0496092829082630c7416f412580920e4409285a108ee08141e586c713c215742724125926204c40248125128104c610286ad02620a460248205072206fc06a82550d520c742d4829105bf0c840894131840a185c3524125900612941654049837e012409286c7046a04c416f845f12c6027c25d81258aea012412a81bf01aa049422f82ed05be11e4235868c88f30cd41ba89630ae20d4416a82f11286249437780ba85bf0bb402481250aea095439b82df04ba21f43b042ed85da11e222fc45f08f31b1c46b81be88bf0124092845f0a261a3222fc0490e8211e43a589a1009211e43a581bf026a096c0df812500921c0c3a084790e960a4c2af80d5045e1aac0f3821b01320d043ad845f020511e60df896d0092) (ReplayFast.packedGroup 6 0x2643ae83610e8e1c8c36e84990b461d443ac85910ebe19a438c818281330d1c39987190cd21c8c36e81dd0ea208ac39f83610e8e0bbc3ac8099053a1d7a115c0a90f3a07dc41d81ad0a520f6411541dd8cd202a417787590e461b74160820f14360772177c66901521c8c36e81f70a4619a42b1871910761ad417783cb07a10d1e33482ab07bd09fe05484ab096602840fb81fb03c605543bd83ab10e1077633483610e8e191c240827f0ebe0d1c0ee87790de9126e03886c289331a2424c89d90d8512664c48668858315341608668891f082430c44558b7e11543d2448b92aa2072242c1c304ae20f44a883a302221e9223bc38f13b911ae11488e488af02d43fe802503f5115612788dc889b093c3044449844a15ba222c1b50a19100e1c7880e87bf1c8c36e42c18582080435343618d4e0d840ff86dc86e30cd41bd835286c31c644cd8669069f02a418fc1f703c607ec09a80d901be096c12f810d00f2006c2cd4065876a201c35a806486330c741c389d085970aac16542bb866e0d3c15d4107820e1e12160c2c10db90bbe3ce86dc85830124015875e857714cc19c84a904d10a7609480a9107607dc12f8239046e078c0fd896b01bd09fe38c80a9025220ec11c823710ea097c1dd83ab04c322b423b422b815204a407f818f8fba037a0c1c4970142060c0c2c24f12dd060e468825b12d20962061c36106be030c14e40a181422612071c33b06d6205c1ef861881930cf4064837081c3258435a82730f4a22b448a4081850e09fc3644039901e121c4ee881902b6099a013c387004e00e43e0835306b214d4297827f05c202042c8856b0ade11ac24c858501c21df417786aa81c30e1c3f483530a5e0ce41ac8285050e09fc29a82e10b2215ac24c80e309360e1c1ac82850f8211ac143826d06a60ce429a87e901c1038e22a876d112227dc22640e1894a1a1c213842102a2101c30684ef0d1102061c3803906b209fc1a9853505c20a1c142826d06721fa401387650eae1874040856b0b421da4231898d02a21a440c78607094606f40b684fa81030e1c01c87e906a614d41ac826d050a09fc17080270eca0a1c19c861d094a126c3ab80810ebe101c22b8420810303843b4808102a213ba070c5a103050206231842680730e1c01384490072027c3c486cb0d220c0426a848480730e1c2c8856b0ade11ac0408795041208ac07182dd0fb61f9c18c8185129604f407082bb058200e4152844504961612071c59101c6126c20183fd063e0aa437582610c6e092a130c4990b0a14c44db40818b2215ac2b78081070e11ac13086f105ba12643e4867281030e1c2c8856b08d619dc1c385910ad611ac040802b0ca102061c385910ad611ac2b7854d041e15143be808088d71644235848589820b72098c1310ced02062c8856b070e161c2c283dd09320b743ed87e7063205040348081119a0b0422282ba8893027c1c383e5066e1dbc22488f10b4216443b4875708c60d4413687890d961a4418084a508f3108422dc52703ed11261c383370ede0b5416d82cf013e009c2b5856f09ae089c30583d7124e22bc48f80bb027203c2013c3870b4615ac43384b905ba009c3e042dd85ba0054005801304ca09a41a84027870e168c18e83f907ae1abc1c385a30ad6132c18e83f914220f541c385a3091a07fc10180270a9d0b863e083530a5e12720b1c4ed135504c626085c882271544435857b04b2200c28082e08123103c40d876f1032056c048408593e61942013c31d004e168c05d87af022604c4008808501021ddc2248162833f067c33043f3844a15b21bfc6b504b2096c09188ac86f312b42e642b78a8215da0c8c37512950616297835083031204504417d8a8a11d43024107826a0ed443a88f9035a218c4ad83ef11da044403f823e81fb0a64230843e819f041c2dd40998a8614641c8867f0545015e262851c805702641028099005614f402b80838802216a02bc58d13b100ae04c820500561b1c04180570d361ab435486a3126604d412d82330faa158c1d183d104bd015e04180fd0132033c2ba88d30a7a16543f580570d461a943508699026a096c11787d90d4e0a6422d84070b0a136421d40838056026406783890a7214b424286ad0d521a9449988208057033c04c802b07120de202bc1d50916057c3c584c70b02104c28e82b7010601a40bb848e80570264067853d00560de4296857511a6165c29c884902fa12140c081850d361aa4352835306720dfc3178057045e244a02bc005133a06442c3858500a6015c1ee800b09e601ca1bfc5350a6621b2015c02b06f31a8c0bdc6bd0d5900ae06780990a7a035401580bb002205ea015c099019e14e40c281810b2e21242ba88d30a5a14f40158191045e20ea0c8c007133a161c2c282a906f2002c0c8849903410de616884f705aa062c29a822082f714e42428185030203542ba88d305de02ec19c81ef0a6e05ec250890b06a1085625f887881fb026406a80cf01fa165c351878d0d5a067604f853e82f715d42cb894907122124242841a821707bc49740fd86f2184c42482a31301033e04c82050a150266054817b01fa14f4067858f01aa1aac25d82490a8a089c0f382471126086c04c830107e6042c27b8804819f02a415586ab0e6e12ec19a864b044e079c12482470d9a24a410d88930912)))) (q (q (q (ReplayFast.packedGroup 6 0x860108721041a0084390820b0cba00840abc6d1009200ac39440f786be016e292805a81bb03dc0fb40cf875e240a056c38f04d500860568407081a149c0fa81f70042055c2f380a510d102b6056871508b2016a056c0ad0e3a117402d40ad80b6118437b80ad0aea0bcc0678213091d033e32e80cf0da2037404240cf8986169406740ad8e520a4c05687090722117a149c2930cba001417d82f702560fb2109c481072609ac026831d057e01b41098729047a0824368423d85961c22109c31d0b321fe4181831281bb0aac0568708819f0fcc4c486b6815b0c640e6806c80b70be417e843a801f04d4476825f00b6159c2b283ef001e155417185050c45016e09a88ed063e02b4050825f0f0e06b41d883a3019e14ec2de82c90ef6213c4b7861b0be618ac0a181c909ce016c03c89c9088203741ae83d2819f084c1d183b1026a23b412f8787063e14ec24288ad015a171c02080ce810b021411e8049107107b60f6862c847b0c5c042c619000a021432b86e50da201de05082cd131202a409581f701be07ec29181e300360bb440483c50fda01dc4df823c85db0f2c4d34085800a0214047c13511da0d3a042c619000a1974338808f0caa0bb4337854d01090bd6226862285db186400286bd132e19c20e9c285071e0bd20e5c1d3039601ca130c447053e254a002c54705da001409480a90e220364438825f04b61ad41dd81ad021a098216dc0a903ee148c13f8562856f118c2b1851f0842108c2b382730d2e00941dc8a028547121c413428d836a139a135c285009a14d423b815b02c201b428c8335016e0d52129c41304d500de01b81d1056d09361428921069a0d5a0f4c1d10a6d032614f80c8836f0ddc2344039871e00e20a4c417081e07a429b4005800a151a0a2c545135500163a680050d0a132c18084cb0d7e214c12a861913121992002c53f049a1d3400281450d7e052427b8684829307843a487110e8a1e2448980a50162259c278848b03e905160028255036e16c40a282d105b61a1445c8300828b05141808684828b112c0db87490e2215a40a2874512261a1411784d5097e22e419b81490d46079c494880500870a8c2258537100a086c10c828d08a203b40cd804300e505262a0852d04350516267841b03a2206432185410f3103d61c78090800b094c3a587490d0a259c2b882270d7e07843c487811312027c01080a502a219941b8873d09e203d411887f30f8a00140a1814901fa1bfa07ac4f10042259c12c825b038603d40a287c489e308cc091825a891708c43f942538e96095412985b10ad21a14252874b0e92117426884d50e8a22e42038421066e09b440e809f0f121afc351814d8d9a05344944253894a1d2422e8253013e1a1426884d50e8a22e4203848a84a71e2435f81b793b21a1208ec1cf09e1022615284430b0a160c28a8089023a092c0db830504a514fe29f85478e3e1b622a0c1ed0ac114fe39782ab05db27d4332424d849a153402482ec849b1d342a6874f041a19944e9824d00561b62126c22904990bb610586d8832707b40c982ec88070cd4223853685b30b643544005800a100a15dc005057502460028090810300140404031800a00c201cc005007114e600288ee8a6b0014407452f800a19220d4c00503510dce0028372839f00140e7452d800a19e228ec0050dd1146e002864c84cb0014132426b800a09aa28cc0050f8d09a600282688a1b00143764305800a0c12125c00504950c0e002830285eb00143d64073800a01ca00bc005002d0b660ff86de85af0ddc1b542cd815224fa006c00504aa139431d85750c320b3416b82d90a1a0032007c86501421fdc2b2856703ea003c2aa82f489cb0954272450d87160b72272c62d055618d4272850d0f121aca286c0050c5a09a413585f7053a1874494862e89cb001404f86488873110c20781730581053621c814c813310e42724091812202620b1c16301310a26144809882fb05f404c42b7856e0262285c439119913f62a5809886830d0404c44fb9366026227bc55b013113d63f08098835306a404c44f38f3e0262068c0d1013113c64a7809889df1dcc04c44ed8e260262274c67f0131135e440809882eb05d404c44cd90a2026217fc2ff013112fe4bf809888a7114c04c44bb92720262254c97b0131128e3f28098894313a404c449f907e026224ec9950131126e4c380988933244404c42818502026223dc891013111d643b809888e7146c04c446f90360262236c825013111a63eb809882e305c404c416d82da026214fc29f0131114627a8098889f13c404c4417882e02620b9c1730131112e2a08098888f151c04c444388ea026220dc46f0131105623d8098881f152404c43df88da02621ecc47301310d8621c863c868f10e427b4177887205da177c44f01310b062288098857b112c04c42a589da0262151c44301310a362238098845710e420d41dd882a02620e8c40f013101b621c82a480d710e427e406788720a8a01bc469013100d60e88262801f02b43124005806a003c15e8989000900d61018636801b0b2c31a40058c6e01ac033806d10e607fc0ee8035006e18a4327800f001a0014316863f0539077610186328087010c4f7418381720a3204cc6a704060d843a387230dba02643ae84990b221d7c24d818301321d7428986888307) (ReplayFast.packedGroup 6 0xe2602f869e84c707fc34f425184a2098c2c3413f827604fc03943878e720e1c2658680870f15ac39c438582ea15ba1c1c283057d0e06125865886ff150c11e858686fb00ac106866080bf103c02f437585d6124c1624373896e1c3a16bc3370edd0ae619a8447053e0b5c1ec82b885f7111c19a82fa86df17f408f40418ba2010215ec4c1119501de26c82bc8097012c4eb4021804201da17ac02105e90b6e01082da856f008415b427f804209fa14ec02105390196010806486d7008422a431f80420c7a070c02101c10d7e010837e86bb00843bd43558042244a19ec02112c90cce01089f88657008447e40ff804203fa18ac0210ee107e601081f8838f00840e34313804226ba17fc02113590bf6010863885f3008419942f78042248a171c02111a10b1e01087a4858b008431142c3804216d2135c0210b7908fe01085d48427008430741a98042170a0abc0210ba5047e010860881230084322406380420f42030c021047d017e0b984f280b722ec00980150016003201bc39f0a6d009e32882ab0ced008601081570e42017c38a82fd00be1c540ab872100b61c2417c82f7004e09ac37b4027806e016c38480270e4a084c1414037804e018437b836f006e11cc24d81ce80c3017c38a81570e42016c1ae870880bf0d541ef82c7058a0b0c031806100be02441c68447053e11b40b6831305c60d7c394847b047a0dac19d833d04d20bfc08f409180b60cac3844037804e0c4c01b817106dd00de163805f00c60b0c162806102ae1c8418983150e3a024447f80370dee016c38480270da216b4155865d06560e3401081a8862b009c0f8836e8627009c392805b04261c2217ec0910e39016e17e890300b50bf602d8027076a1c9202dc05b06be1ca40f883728123009c39282fd05ee12b4231850680b7009c02d80370042024437b871d05060c4c239836e8627009c0e7826306dd0ae614180cb06260a7c25080810571016e1aa837300b60bce141831481ef0cd42eb40f5844a0c5202dc373004e03d418180cb0e421c3437b82a100b61c5407b82f30e5213f434d40f788ca03da02dc05b03a210e434d43738e3a024616382c50586018c030805f02ae00dc01087210dee032c1b9890108c6024447f4373806e1bdc01080270e4a0b1c16282c300c6018402f84a5095a23fc1ef81d10fe90dbe179872886bf009c17942fb853e0b5a043c319010e0c5207bc2fb05f203da02dc46105f6016c1cd435d85f20bdc1354355806e1bda068c41702da034215bc4ad056d01760d6805c859f0b3c217409188360242064c38501910d3e240888485cb0e3c17240858b4a02121a6c3e50b5d0c961f285b086470f94192431d87ca0f8a18dc3e507c100161fd800486330ff4002431587f2001209ec13d000904fe09f8004827304e4002413b82760012189c3d500090c0e1ba800485df0fdc00242ed87020012171c37d00090b261c9800485830c8c002429387ea0012141c31d0009098e1ee800484970f5c002423d87b60012112c31b000907c62cc800483bb0fc400241db8b5600120c8c38b000905e62d1800482eb164400241718b3a001207ac3890009038e2cb8004819f169c00240cb870e0012042c58f0b460212013c0370dee0084065802701c603d408f80cf0e120cdc276869a819f009c06780050b4e112441786b681eb074420a82fb05ee12f43fa856b0e12169c00283af07cd038e2678280804f00dc37b86d1004e001418a865d0042032c07181af0e11038e20a80f4804f008406580370dee105401385910e5208f41c38090804f008406580370dee105407180270e52024411e40278196008407181d1006e1bdc20a857508ea009c38482ab0cba0c0c1b9411f802a004c00585f681c700dc37b82fb05f20df41c3870d129a1c22065c69b03fe032c00286d1062a080c32e40cb804200dc37b841505f60be406588e10d3614842ae840f02e60d7c35b870d03ce0a7c1be80d10932205c0ba81dd0bee0bfc29c40d1888e0a7c16040cb806e1bdc013870905f60be4068836f006e1bdc01387090da20aac32e804d07261ca42c880210896105414f84cd07b61fc406580e308f61efc1418811049607c2068c0370dee009c38487290b22008417d8209070607fc068403782ae1c8401b846700420be417b8901094a19f406e8715095a1c9418086b70f02107c15640dd82be0a2201bc037000a0a9c010871d0886037439482a50b321ddc27482a105de05c424d807281bb1c7401b800500420bec17c80dd0da21a6c470857f0a421574117835f0d6e1c340f382030682197406682ab0e1206444b1802f0175037617987c30cf900de0ab872107ca00dc2ba808501ba1c740ed82f311c215fc47685a50aba08bc08f8263044a1ada06ec293094a0bcc470855d0d6e08942b8403782ae1c8417c82f7006e09b406e871d08ce0ab206ec72902ae1c84010817908ca037438a4179806e09b417c82f7055903760e8817d0d3500de39481570e42008406e87150836074421984a3094a0a4c38e8179006d0a4e233890081bb055c39082fb05fa0bdc23280dd0e3a254428384a5095a1c942b5812f11d5037639480dd00420a9417d82f90a5207841af86b70d361c340b984fd0fa60da431440dd91da0bec17b80dd07cd09ae232889e84270eb44814157841a19742a6820b02ad)) (q (ReplayFast.packedGroup 6 0x161a091c4cb10a503ee091866f01f61184173412386ae214a089c4d9071903ee2a281630caa03ec33785570ef2005a07dc2a701f60a8427e40fb854a1c5c00b84b90992245a070c0e10cde0094024854d0aea095417f83310add03862a88861004b009433780e101d31544193823702250386012866f009215442b283ab1006067c07d825b047203841e8866b10060bac25280110aa20d0c33382c506ea167c15880dd01d215e40338663038e255a07dc0250cde01242a885650756200c17584a50022067c091812d01c206a4163866b0c3e12ac24986670af20f3c074c59f01ba0e7c32d405181961dba012c0250cce0044289805081cf13440084025804a0d94335402580220094113805180e21952012c011033e09542b884710982016c01286550aba08d42be83bf115e039c0744025833e09540088571098211c402d8337094a15bc024846306ce009432d80cb068e0b54202851d0a6e103c3294025833e0cdc20e82a7004a24ac40a4025872a0124231819f068607740e380250a3e10241b785090a1e13841858311079a0cf42be4025833e22bc07383950092118c2af834308461084012826d04de207404f836f0a12236428784e1047e084c161831102ae173c30a812300a20ef407d436f838607141aa823901fd0d9e024819f06860954203845906ca19ac463865500220c6c1a380cb038e211c32d436582f20d8e2b58357899600421a3c57108e21294260805b084209b440a4295866a0ce413482a109520a52198c671025e096c11a86550637089c0084119898e0042011c9b50aca159c1a2884d0aa60ba40118118856312043e8427d856209f41564267802a002c009826685eb198c155872c82bf057c00841d783ae0042111c22300210b5e1da8946845308a4008427b9312263a116c1790ad508861818796838f19841818662836b0fbc1cb83ec826f049c09b8156836706d42f740898362059a00bc49b08960a942218089002e14520d3c28307a906660ff8698832f051c3554193815e270208bc39d022e0c6a0b7c4ad08c625ca008c0110ce505ae09e800482cb0cd4181835282c3032c16b41038556040a0a5c41313d101de252842d085201dc283411986de09ea085c55301af155408f40d38a12034c283401183fe0042069c07f038d0336067856e80df05d42b5402782ca22a40b94011840619dc32880110d0e009c0548129100e20ec0fb81fb01b2037c1e5825f03c60554404807905ed009e3ce81ad1075006621d843f0366059a008c6770022080c14e86508023080c01386810ca204640f386770d221514124822d002200640b084e5067224a4208842b00de052c19840198232080c01386810d2208b400882490a8a079c0b584ed08220064037814b033218a405f80cd01261a0c06981bb1375034e1b2829901ae19ea037c0070442042c296888706ad0066116868b0a7a04643488203004e1a04276845d125210142a281e70822004412486510c1a00640c987d300de0664154822080df01bc0b780d306ce0b520c9c4d9068e10f40d380a11352078c4c1416b8232080c01386810d2208b400881e70a660ca419c833507461834341867b05420a3c27d843505320e6c1df83630fa602fc0b7850a80230044209815b02d6065c49483a3032618a419a82a101a613ec08d83470fa508b63488203004e1a0408c8481045a104c0ad8929066e0dca116c2f504590cc6271862885eb021447d422d82321a442a2824903ce0bd40f889ab10de08b217ac6770d1e080c083865085b707d44c6889b03c607941c989ca82330b6c08c4231846203fa16dc9890ce9034620a80d0852b104c1d1411984061942062c29906620d8c1cd823f018a046213fc48701961a7410a82d708fa2482126c0cd06061e8208ac1150741053601b83a0828f080c3368727009200ac3b44101891a0402018c19107b600c41ac410d84da2572080c04d05920e0a07cc06d02e503a62ae823511e901961e58060803f0a5433580650d8a1a2c00f876301d2276414e88f081d3023c3d44043829a010a032c6a913120f8200fc01f076a04bc2b2825f0f0a155c03281110f1d035e243824c803f0a5433580a90252007c41d80a103f607dc11786a9028e077c29183410ac602fc13f80d7003616ca00fc2950cd60b6c3a980a905ea1cd40fd8151003e118438080cb02020e8a00fc0a903ee149c29181fb028e262405082db0252097c2b188710b6606ac41d86b506ea006c00f843d01ae03e40b3810d0bd21784074413d827a04e403942e785fa05540a982e684d30ce413443e3875a0e421f0c2030cd50bd615587a885cf0bd417343dd867212a21edc1910f290f661c7876e8547058415143d7810a1bf2135c26b116d0f56112804e87a702142b584cb0d210bfe0428324856f157c41882b70dc90b9e2b185230a3e154c2aa81f70842159c3dd80a505ce0bfc2e242b78ed61a4415b83d185fa0bd625984ab095a1ad440382f4856f1dac1e8815307aa1c1c15b83d30ec90f5623285630a46147c2a9855503ee108405282fe87a720ac155873b0b3e1d5c16d876b010a132c2b543d183f602a441543b1840619c21d1c4870f9d0e7e2a98563092a124c1c64393804a008c0fd4391814e26d42b283450ace1fdc2a982e905ea07d21c3c55f070d0e36230894487171aec3c481bf1331) (ReplayFast.packedGroup 6 0x1982015c017030a00f412485450002161c1df85fb0e72060418382d68003005c0c2803d07161a7c2a28249000212040f8888f04a2161c0e7824b00ae1962000c01f00561cdc02f87390052258422e869f04e61ad41af811f047e17ac0308001016202240fb82030a46149c3308563087a06cc199850104bd018637381f70406266202fc185007a0e2c00b869f049215140ba86b9028a0dfc2c3809d070100a6014806100be1962030c017030a00f422783888053005c01481c70501017e0c2803d0896005c02f84bb0052074415183df00c212a431a828908660ad40b6869f0e16066c44e4061802e07440c2803d08960cfc29b81eb0d3d017e0b9869e80531a7c00b86fb03a2061401e802b0e6e05f402f8173003e1364233841b03a2057c1738289116a00a42528909030d00ae0c2803d0a9a0df200bc297030a00f40158185007a005c39c80610b1e0e1a030c739071601840c2803d06360e12030c01f071604d412d81bf00c2070c42141bf81520f2a030c211030a125c0304017802e1cc20c2c29d037e03820b0c19f0ae103ae19d860281d307c401e4091858a12d42aa86210aca16e41cc890680fb05840658285050611fc4e8881304ce0b3c299881e802f0c1400b407981be0f2c0d680790629005e42d89710a46158c3fb81e310ca02840aa81f3030a02441cb8017007a03a443580eb05c5005e2918563094a0954410815710ca15d40f8807d002d089611e803c808f0e3c023413f866e06441a940d181a204fc01a4207881a27120d5c1ab0dc5081634f86a10bb2194a0c9c2050206064c36742058db6040c39841cd83220b720d2c6950d3e097435441338266262c06f4039850a00e405b83391269056e0ad87cc831f06f40c3416f840e051a07cc56f063609ea01ec8290ce200f435780a903fe073206bc4fb083605cc0e8840f09da206414a403d81ae00f407c80e70ad503e6414867101f2007c01e87ab092e02a44c4883b0f3a0f2c0d6806081df08140a340d78d5e0ec43ab88370ed2035c07c801f007a118c0fa889b03c2129411a86ca81af1d5c0aa8153014216dc2ed80f9003e02a441886e50252125c41d825f01b20f2c0d682f7018d00f63b588370ed220a433880f9003e03bc38380a112c200f43ab837902de2084127826f01ad00f6414867101f2007c3b580ef12c2028438380a90d6a09cc0fb8871023e148c29485dd0dce158c4d1803d094a037409080db018a031a077c829106e1da43b586af044a19c415b875705561cec03a827e80ef09b4461807681d70cac0c7405583de086410d80d101de03ac0398227039601540d242b98232127a0dbc335036d0a6e2c5850b0ae109462a2825081f31abc07c822583fe1b9207cc12901f105b60ad816d030d03e607c83d30d7a1daa0e6c31f0dc903e607c873b0556073202bc22500ad03e60e680f90e0e097c12d84ff015206b406f83cb007e0c520e6c8310dc903e61a1830b0ed20a9c0e68757091a03e41ad82b908b2101c05082db02a605542db86010bd20a6c00c42bf810a0d8a07cc0cb050602a435781fb01be054401d8195057e03e40c341cd81960a0c23f828513a205840e68813084a01b426282808617082c50381c983920c2a182c0a106090c2e2a68049106d0c160c28313137a042a146c2030d410726106820b140e153401589fc835719bc155873880fb054c0aa840708b2079437385b70be2189c2f4828d04b2096c0d5807d03910a3614680890879002e00a800a86030a1c065835085e30aac329400b8026002c272863a85630bc41a840118562004213fc27f00210af615e801085ff11c400842eb87ae00420e5c1cb0021037606e801085cf135c00842bb8576004216cc4bf00210a862778010806b00d4008429f8a2200420c0c181002109c64ec8010842b08540084247869e004211cc59f002108d61808010846313dc008422d89120042113c3e9002107663e1801083ab224c00841a3834600420e9c2470021014e02980108337066c008418d831a00420d0c1a10021015602a8010838f134c00841a5834a00420aec15d002105660ac8010832b0754008401f85b2286400f8760831709c41a2416984ee0d720abc01f0dbd053e20c8169032a053a064c37b019103460c5801081930cd44a5879505aa0992056c4870159011e22380c9053e013420a80d1008e14620a1c559120904b6299848303a5048e29583ec806f151401b40fb81c2195a067c037040a19b2021c46b002100de0ec80e10ce2033c32a824903ce048c00882270436224c24480fb060211c448b8337100a14b4021803681f703ec0124123819e195408ec5130021033e01280cf01f706bc33040cf83c203843388025025e033c12f825b03ee08bc0d68233016202943c0801101f6048c33540fb8022009409780e10ce2071407f81a90cce16cc27b840d028610f426c850309b6162c1df83eb074a0ecc10940cf819e19ac22e846708c605cc32d866708de0f7427640cf81c219c42c780cf0cce03ec22c865b093a126c08e8304819f03842fd8670804b04b40ba80cf0ce2009432b412d82ae04b20cfc4c1002104b632b812d0cd615ac2b7801109a2089c333865512ce0d540bcc4f10461058e26a8010825b04b433880250cae055e0ff8652825b05e42b7822d099212e448b824b02f2132c32985450efa))) (q (q (ReplayFast.packedGroup 6 0x7c1ab812d0ad5000e0058023004a000c0bf4013803a1082001c027006e04bc12f825b038a004c18d81790005004e231812f04be07140e1825b005206bc17f8161007a1e241198781016202940a98013072a0c341b54013802a004c379403d845e118c001822d0ae20324252828d113605540a98807061a0f042e083c706ba17fc4a88182804f018c05380b30ca5002e011802502fe0c5c005801f11ce0d5c04284591132195c34a80e104f60b340f38135012e02fc26c802703f9002e011802509fe034406a80d90d2a038413d831b0346060401e82ff001608ac07540d9804a034409586950152036405f827b03ce04d41a0403d81c20c6c0f38135022e00f2051c3af042e0b343da884b0146041413b81531011034644c8656813309dc0aa87ca8047026401140b582220c52011c17f00461b8a059c0e1019d020e114856e806b04e40bf4025804a07fc01a4061856224b201ac083004a00d4012820904f6194a01ac1710446034401a8219027614c408d8060810700940b68175010608240b6865280c305c411180d1043208740f780f2804b03e401280b3006e00ac2b58163033e09c403040b381f20266031817f0132008c337409981ea1ffa030c1cd00ca04dc457402580c203e403c82ab004a080c0bf80f900f201841b2801f06ca00ac05983550f1207dc117869303be0c6c04c857300ca0af2053c16f0281018607c8079055605fc05a818d014e02d407c8079055605fc030810b0319018603c82ab00c102d60bf80f904061ab405a8203041a1aac03c80e301d2042c00f40e384060bb4112807901c6007c17983b903161a62071c0ef00f102d603c82ab016a038c074801f024a03bc0c6412584061aac08586ac81df0ee442a40b580f20aac092818d05ea051407781b7014f0e441d383b7014e115c43280b502a60d720dbc0e10556118c25687750caa04d40f38097033613641df802711aa20020a2c2f100f104960928078821712b423180a711362084190824f0215050610686aa8273118c00f413783220f6c09c40f981ea1b8c015889901f2195a08dc065033503d6011817e810b04dc1504023810a0bf40a981550d6a21941ae80231309021e35a8022810b0eec1974041844a010419a830301ea046c00580850632021c0a0411b828a046a0d1c13504590636012866e812304bc1da883d100e159443883ef0a46154c058830903ea02442b34181826a075209cc319027203c20bfc1810db6018c0bf418183fe1a9204cc1810432066c04c8126830709e4486414980c61b5a07fc7ff01ef19bc038c18500c61b8a02fc6ad001a07fc371400d801a018c451400d80be003202dc30301ed00c617f805a801b0634006804904aa00c40ab82eb00e100c6024854d04aa13fc0f0827100e1003612a806301f6012404683650322055c0c6800d029201c2006c08d04aa018c07d83db0322003405c818306b224dc01882e10962068c038405f8092023412a805f01960d940ab80ff00c603ec1ed82e5029200320c6c25500c60a4407d4149863608d414f822d094a0cdc3e08815045e027c136818d03ee1a9429188c102910636231847881ff06dc038c0710005017e02f818d05220954024812f04be06e43c2823701fe07141758156836f01c4360418d840601c4349405b833e016a023c377008e06da0c2c1ff0d59000615580008237089408181be822b08940818220812f03840c2400b801622ea042c11b0229010619a830302060894020850c81030a1c04b82850db609b41698081012e087c153818d010a195c1c789df0f81021619b83a1077e025c10d822f010a1b8c35e886b00c9025e28d809703d9021650386e10ae215bc25280850dbe118c2138421026205540a984050a4a101c28e88af08060efc06186d6838f12940af8430830b04d40c2403d826a00f404c8218822f045c10d403d826a00f207bc335056203da0dbc335036e0bec130811b0f82071a05ac1fb03ea02d40f1835c83c315d419241cf8aea0d320e3c575063901ae2ba806a838315d427c403d8b1600f20dfc5830079066e2c3803c830b161401e41818b1200f20b8c1710079038e071803c82fb091401e4175848200f20b6c24300790516275803c826f0a9401e4135849200f2096c58f007904a62c9803c824f112c01e41038a8600f2070c545007901061bb879a8043018c010401d803a010204ec5510af5023e0ca818080230464008408d82060002044c2cb000101e600086d480df1b8c1b2801e807304b401c4065849600f2031c1290152097c41d8079025202a412f8497053a20ec0fb81c303c2019201bc06f006e018c073808902ea03e2044c08f006d01be01e829d006f018407080370079018e047806f053a00f2030c30b0cd9017e14e80e0806f00dc329405580020aac0148024805705d401e4023816202941ae40178002005c0114029835e0002011c2ab1145005e00083ad0aca25f44e783450fee154c1748017047e07d420f8023075a0f8c233883d061e095c2228136802f25f44e7825b04b2049c03183e28003000434f400f86c20682000c2030cc200044c486ba80030234014802b003e000400b8185007a015439c8961001d01560af824903ce1514073831b00aa086c0e982a9053500ae000802b0382080c47c86608057061401e80010056163c39c82030d7a) (ReplayFast.packedGroup 6 0x1af401d81f700a2149c1c680128023002407d801100f2222c0104011801203ec0088021857e01c2008c00901f600cc01080090092002400184ff004601f4009846100ce009402f801101a60654013826d007a00d41328405049a05241578a0501f900ce00480490abe15340e7800309fe008c012807300be034c0ca805d007e036428a832300d201aa010c0090149004e00480630d9d0026105871b041207fc0098021031a00240b889890d261124356402183fe000c010804300260024033888b04e6258413181150d32194c00180a90d4207dc4388529018900261048003008e002402184df03fe000c32986990152116c1c640098026011c1ad801f0012075c012801303b6010c011805f00e6034c0ff851505820814001803d01b200cc0c7806a808f0824023403b8006154426f809d11be1ad44b082730075011e02381ff0d41011e00980b1008e06142a880650ac9011e00980b10042061400180130086019c0018551066a0c0c26f8579077e0db40b282d5012602ea01dc11104d50026001801f06ca010c00487048043000c009801f00420026230800303ae00940ed802300be01cc069851500ae09b418382c1056600ec0c381ff06c206f40bb81a100120162010c0430331004e0ff82090042004c09480470ca5004e104801301fd009e0138159006900860ff82090041012e14c80c8808f262402340218042194a021c043030a0824025888b04c501961dc82628097012c028c0cb00a202042998339013202ea025c209030a07fc009c6bd0ca5000e009820300060194009840f00aa033c0258079015e262435881e7015a0ca41a4826d1046054403d40658026080c001804b00f2222c0d5404b83fe004e0668012808f112434940138d5a000c445869e801b00a434a4003819a004c356800d008e023c04a80030eea1a4a023c127011e025402580d3017e0b64023878304c90036006820301b900361858013019a003403a86528047008c00f400d80ee03741078171024e023c04a804b008e0cdc00680650a3a066c1d0817d013603c203bc0dd01a6022c34c86ab024e035c3548467061e030c03b80be80c319b403186e0808f011c030805281bb1ab44f280c28007071c001409184a6000a005c00b012101f603e800280ef01dc00140d990f6000a06bc2b9000500e601c800280af015c00140d582b6000a069c15f000503460738002819b08c400140c9801609f2008c0110005030e06e800281830474001405180a2000a021c043000502fe17380028167052c00140ad83d2000a053c3730005028e00585b281430f6400140998546000a04bc0ad0005025620d8002811f0744001408d8576000a045c46f000502060c4800280f713d40014073811e000a030c2150005017e123800280bb08e4001405b91e6000a029c6d30005012e40c8002808f10cc001403f8516000a01ec28f000500d62188002806310dc00140278826000a012c1190005008e2408002803b0a140014015890e000a009c0d70005003603283370299002e20e800380260034001800b0091004e006804b0d5500360098003001a265c00a4013803a080c009401d8d2a0824009c0150006004c0ff80248027005400180250ca600c4114801504f60bac01a812b0152037c0bf8023003e0c34013885f003a04cc2038012804f00540958003061a0f0c1878951007e0f2441a89b10469007600a812b04f60bac00f830d006a02a406f817f0046217c0998897003a054c0aa890d004d00c600a80030062265c337403182f60052013c0150006008c34c8047078a042417c80c2804700541a18023007a00540bf8027015e028a013c00306860234013889901f5009e0ff800309fe0d0c44481a48047000c2a88343002a05fc1ff8096802b000c00a808d004600c418b4023804e00541318022804f222c01180530452009a029c1850045009e06680238046000c00a808d1131008e0018015011a01e40bf80fb0156222c03786e309fe118c4c486b10636014c0c9889710b205540a982750d2a074c013817300ba0ea4011805a80bb22fc420832d06ba1b5c24881c108a5016e0bf801500f209d40018463011a217405086e706ba184426e814300ba034a013c01500f2000c04680fb1116009c0374053895e129c0fc852903c607944e18833075205a2013c17f000622ac04c885d0a46078c0f288c1036226a2011c0ab02420f2c060814306b90056013800302fe005430b80228093012418b40158006009c0bf8617002a00c4001800d0dc603ec13d80cb046a0c6c09883370f8220541808081012a02ea018c0a700bd0056013803100a605fc03d801480a70824018c027000605fc0188617001900c6053805f0dc6063413d86cf000605fc013831b04e208d4018805b066e1b5c030884705260bbc0ee82d9074214b407681cb0d2a074c03980530115017e001805f016308a406640a7804e01ec0bf40a581f6018c34a402781ea009a04bc03d021e000a01ec03d010b098c03c403d8006023400f8097014a00f404240a5800600f407d409784122262042c1d90cdd020e0dd806a80f7185c00140478d3e011c350404b8096000a01ec0ab025601ea013c003001a01bc00f83650309009601080fa8047082400ac003001a2262001c0f5002a000c0948082802b0614001400b8402051a001c0230006)) (q (ReplayFast.packedGroup 5 0x3a4008805f034e01ca001c01101110006000801f0022017c01780bc8003000c101800080070044004801f000600341b2400380060004008801f004a008c069819500be00540078265034e01cc28b80e9002e0134164810101aa01b409e80e506d2001200bc01100060b7c02781a105a2020a007c0010006034c022802d001e061a00ac0130012004401483e30dc5004e042801180220c2c0a3830b0d5600460008015013e00440fb80c104061002008c0010ffe000410180010006002c00b8015013e07ec0a880b9011a028422e80b703ee004c008819106a2099435a827312c2149c0f1878912ce1a4c08f835f016617ac0d9833d0206059c07e828c802f00043ff80010046005405b80b90122027c0fb85230ac607ec252815100690056001801508ba000c00080970026004409f81910f2a016c0b2835906a624dc297828d04da014c194815905320ab41cd814f060e0efc0b54015800200440c8801502b205741348352802b00240ab80230002004409f819101b2029c029891880230c2c0cb80150016004400080090006025c097825f038a096c0d680d109fe0c2c1868013061e25440da8111058e15ac0d4840b09b6078430f838d024500560048157057e0046000830b0ffe065c0ce80110002000c4be897912c211741a18017002a0b0c2fc879300060c3c02540178002080c1b886a0802b00e400040138f260002008c00b076a04bc3c2825f07de01fc0d680b50f1d002e0048899000300240108013001601e40008055002e222c0c6400b8022002c00a80f7003300ac00d40158006002c0108011004e005422e86b512c209cc08f85eb04760144033865b022a198c14c8207010e116c00c40158012000c0138021001600440ab807d01d2196c02084610cc60a64019400b8026002c01b80f68017004c1da81070016196c00e8567094a034c00a80308067017c0868072804f018c00940218012004c0e480608027002401086570022004c03c888b13121b8c35887ab04e1004e00480210022009c00986e2804f1eac00dc0d10ad5004e00480030cae02a450386e10042004c22e81f703c607940fd89610d6a09cc051821300a2006c1c985df0d9e037c06d82af0242031a010c0090cae002435e89890dc60304358401380121b7c32b805f04da004c03c80ab0f6a0d2c1dc806e8027002400186df032a034c01180250cae281c370801100ba00d403386cf080a004c37186bd01d2045428a81130dad004e00486df004a239c2b54011801203ec031800901f62624358801100f2222c0094011801203ec4c486b10022004e06080708023002400180fb0092004436f80a909be) (ReplayFast.packedGroup 1 0x1c00580050002000c00c400781fe222c0094005802200a2001c25d00250006008800b00520004003801f0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h26 h27 h30 h33 h44 h58 h59 h64 h84 h92 h110 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u92 Z1427 92),Z2486,Z3644⟩,⟨(R u71 Z365 71),Z1750,(R u84 Z2686 84),(R Z4008 u22 22)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R u101 (R u71 Z1997 71) 101),Z2863,Z4110⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2256,Z3245,(R u92 (R u84 Z1011 84) 92)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1499 u125 125),(R (R Z2562 u58 58) u178 178),Z3813⟩,⟨(R u26 Z443 26),Z1813,(R u101 Z2745 101),(R Z4042 u27 27)⟩,⟨(R u14 Z759 14),Z2056,(R u57 Z2924 57),Z4126⟩,⟨Z1125,(R (R Z2325 u110 110) u125 125),Z3302,Z1125⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1583,(R (R Z2620 u59 59) u179 179),Z3920⟩,⟨Z494,Z1870,Z2788,Z4059⟩,⟨(R Z805 u78 78),Z2112,(R u121 Z3036 121),Z4144⟩,⟨Z1182,Z2383,Z3327,Z1182⟩⟩,⟨⟨(R u7 Z315 7),(R u92 Z1644 92),Z2655,Z3951⟩,⟨Z583,(R u37 Z1907 37),Z2815,Z4076⟩,⟨(R u84 Z906 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4162⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2430,Z3443,(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 (R u84 Z1437 84) 92),(R u57 Z2493 57),Z3665⟩,⟨(R u71 Z370 71),Z1754,Z2690,(R Z4012 u22 22)⟩,⟨(R u7 Z714 7),Z2022,(R (R Z2881 u64 64) u184 184),Z4114⟩,⟨Z1023,Z2261,(R Z3261 u125 125),Z1023⟩⟩,⟨⟨(R u65 Z65 65),Z1541,Z2573,Z3823⟩,⟨(R u26 (R u14 Z452 14) 26),Z1830,Z2755,(R Z4046 u27 27)⟩,⟨(R u14 Z770 14),Z2064,(R u57 Z2928 57),Z4130⟩,⟨(R u7 Z1132 7),(R u14 Z2336 14),Z3307,(R u7 Z1132 7)⟩⟩,⟨⟨(R u84 Z183 84),Z1592,Z2639,Z3932⟩,⟨Z523,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2793,Z4063⟩,⟨(R u1 Z821 1),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3040 121),Z4149⟩,⟨(R (R Z1205 u20 20) u22 22),Z2392,Z3359,(R (R Z1205 u20 20) u22 22)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u65 Z1703 65) 101),Z2674,Z3955⟩,⟨(R Z625 u5 5),(R u37 Z1911 37),Z2833,Z4084⟩,⟨(R u84 Z944 84),Z2214,Z3199,Z4166⟩,⟨(R u121 Z1276 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,(R u121 Z2519 121),Z3691⟩,⟨(R u1 Z396 1),Z1760,Z2700,(R Z4016 u22 22)⟩,⟨(R u7 Z725 7),Z2030,Z2903,Z4118⟩,⟨Z1058,Z2266,Z3293,Z1058⟩⟩,⟨⟨(R u65 Z71 65),Z1555,(R Z2589 u122 122),Z3868⟩,⟨(R u26 (R u14 Z457 14) 26),(R (R Z1843 u44 44) u164 164),Z2767,Z4050⟩,⟨Z775,(R u57 Z2076 57),(R u121 Z2938 121),Z4134⟩,⟨(R u7 Z1146 7),Z2343,Z3315,(R u7 Z1146 7)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1598,Z2644,(R Z3941 u22 22)⟩,⟨Z540,(R u101 Z1892 101),Z2797,Z4068⟩,⟨Z864,(R (R Z2164 u110 110) u122 122),(R u57 Z3106 57),Z4153⟩,⟨(R u84 Z1219 84),Z2406,Z3382,(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z331 71),Z1726,Z2678,Z3959⟩,⟨(R (R Z646 u69 69) u78 78),(R u101 Z1937 101),Z2843,Z4098⟩,⟨(R u84 Z950 84),Z2220,(R (R (R Z3209 u110 110) u122 122) u125 125),(R u84 Z950 84)⟩,⟨(R Z1282 u90 90),Z2467,Z3547,(R Z1282 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R Z1495 u125 125),(R u121 Z2532 121),Z3753⟩,⟨(R u65 Z424 65),Z1773,(R u101 Z2729 101),(R Z4038 u27 27)⟩,⟨(R u71 Z748 71),Z2048,Z2909,Z4122⟩,⟨(R Z1072 u69 69),(R u37 Z2281 37),Z3298,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1563,Z2594,Z3908⟩,⟨Z481,Z1865,Z2781,Z4055⟩,⟨Z791,(R u121 Z2100 121),(R u121 Z3026 121),Z4138⟩,⟨(R u71 Z1167 71),(R u14 Z2348 14),Z3321,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2649,Z3947⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 Z1899 101),Z2806,Z4072⟩,⟨(R u84 Z891 84),(R (R Z2169 u110 110) u122 122),(R u57 Z3116 57),Z4158⟩,⟨(R u84 Z1225 84),Z2412,Z3390,(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1734 u33 33),(R u84 Z2682 84),(R Z4004 u22 22)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R u37 (R u7 Z1971 7) 37),Z2856,Z4104⟩,⟨(R u92 (R u84 Z998 84) 92),Z2252,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2482 u110 110),Z3632,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u92 (R u84 Z1428 84) 92),(R Z2487 u110 110),Z3651⟩,⟨(R u71 Z367 71),Z1751,Z2687,(R Z4009 u22 22)⟩,⟨(R u7 Z707 7),(R u101 (R u71 Z1999 71) 101),Z2869,Z4111⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2257,(R Z3258 u125 125),(R u92 (R u84 Z1013 84) 92)⟩⟩,⟨⟨(R u1 Z44 1),Z1528,(R (R Z2563 u58 58) u178 178),Z3816⟩,⟨Z444,Z1814,(R Z2748 u125 125),(R Z4043 u27 27)⟩,⟨(R u14 Z761 14),Z2057,(R u57 Z2925 57),Z4127⟩,⟨Z1127,Z2332,Z3304,Z1127⟩⟩,⟨⟨(R u84 Z179 84),Z1586,Z2621,Z3922⟩,⟨Z497,(R u37 Z1873 37),Z2790,Z4060⟩,⟨(R u1 Z814 1),Z2117,(R u121 Z3037 121),Z4145⟩,⟨Z1191,Z2385,Z3328,Z1191⟩⟩,⟨⟨(R u7 Z316 7),Z1656,Z2658,Z3952⟩,⟨(R u92 Z584 92),(R u37 Z1908 37),Z2824,Z4077⟩,⟨(R Z915 u90 90),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4163⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2432,Z3445,(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 (R u84 Z1438 84) 92),(R u57 Z2499 57),Z3666⟩,⟨Z386,Z1755,(R u84 Z2691 84),(R Z4013 u22 22)⟩,⟨(R u7 Z719 7),Z2023,(R (R Z2883 u64 64) u184 184),Z4115⟩,⟨Z1051,Z2262,(R Z3263 u125 125),Z1051⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1547 u78 78) u90 90),Z2577,Z3824⟩,⟨(R u14 Z453 14),Z1831,Z2758,(R Z4047 u27 27)⟩,⟨(R u14 Z771 14),(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4131⟩,⟨(R u7 Z1135 7),(R u14 Z2339 14),Z3310,(R u7 Z1135 7)⟩⟩,⟨⟨(R u84 Z186 84),Z1594,Z2641,Z3934⟩,⟨Z529,(R u101 Z1889 101),Z2794,Z4064⟩,⟨(R u65 Z849 65),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3041 121),Z4150⟩,⟨(R u84 Z1209 84),Z2394,Z3372,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 (R u65 Z1704 65) 101),Z2675,Z3956⟩,⟨Z637,(R u37 Z1913 37),Z2834,Z4086⟩,⟨(R u84 Z945 84),Z2217,(R (R (R Z3205 u110 110) u122 122) u125 125),Z4167⟩,⟨(R u121 Z1277 121),(R (R Z2459 u64 64) u176 176),Z3501,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1468 u30 30) u157 157),(R u121 Z2523 121),Z3696⟩,⟨(R u65 Z415 65),Z1761,(R u37 Z2703 37),(R Z4034 u27 27)⟩,⟨(R u71 Z740 71),Z2031,Z2906,Z4119⟩,⟨Z1060,Z2267,Z3294,Z1060⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1556,(R Z2591 u122 122),Z3896⟩,⟨(R u26 (R u14 Z459 14) 26),(R (R Z1844 u44 44) u164 164),Z2770,Z4052⟩,⟨Z776,(R u57 Z2080 57),(R u121 Z2942 121),Z4135⟩,⟨(R u7 Z1148 7),(R u14 Z2344 14),Z3317,(R u7 Z1148 7)⟩⟩,⟨⟨Z285,Z1600,Z2645,(R Z3943 u27 27)⟩,⟨Z541,(R u101 Z1895 101),Z2798,Z4069⟩,⟨(R u26 Z873 26),(R (R Z2166 u110 110) u122 122),(R u57 Z3110 57),Z4154⟩,⟨(R u84 Z1220 84),Z2408,Z3384,(R u84 Z1220 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1728,Z2679,(R (R Z4000 u22 22) u27 27)⟩,⟨(R (R Z647 u69 69) u78 78),(R u101 Z1938 101),Z2847,Z4100⟩,⟨(R u84 Z952 84),Z2221,(R (R Z3210 u110 110) u122 122),(R u84 Z952 84)⟩,⟨(R u26 Z1296 26),Z2471,Z3550,(R u26 Z1296 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1496 u125 125),Z2537,Z3754⟩,⟨(R u65 Z430 65),(R (R Z1787 u3 3) u33 33),(R u101 Z2736 101),(R Z4039 u27 27)⟩,⟨(R u71 Z749 71),Z2051,Z2910,Z4123⟩,⟨Z1106,(R u37 Z2285 37),Z3299,Z1106⟩⟩,⟨⟨Z141,Z1569,(R (R Z2615 u59 59) u179 179),Z3910⟩,⟨(R (R Z487 u78 78) u90 90),Z1866,Z2783,Z4056⟩,⟨Z794,(R u121 Z2102 121),(R u121 Z3027 121),Z4139⟩,⟨(R u71 Z1171 71),(R u14 Z2349 14),Z3322,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2650,Z3948⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u101 Z1901 101),Z2807,Z4073⟩,⟨(R u84 Z894 84),Z2170,(R u57 Z3117 57),Z4159⟩,⟨(R u84 Z1226 84),Z2414,Z3424,(R u84 Z1226 84)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1735 u33 33),(R u84 Z2683 84),(R Z4005 u22 22)⟩,⟨(R (R u14 Z674 14) u142 142),(R u37 (R u7 Z1973 7) 37),Z2857,Z4105⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2253,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z2483 u110 110),Z3633,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 (R u84 Z1429 84) 92),Z2488,Z3661⟩,⟨(R u71 Z368 71),Z1752,(R u84 Z2688 84),(R Z4010 u22 22)⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z2000 71) 101),Z2875,Z4112⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2258,(R Z3259 u125 125),(R u92 (R u84 Z1014 84) 92)⟩⟩,⟨⟨(R u1 Z45 1),Z1530,(R (R Z2565 u58 58) u178 178),Z3820⟩,⟨(R u26 (R u14 Z446 14) 26),Z1817,Z2753,(R Z4044 u27 27)⟩,⟨Z764,Z2059,(R u57 Z2926 57),Z4128⟩,⟨Z1128,(R u14 Z2333 14),Z3305,Z1128⟩⟩,⟨⟨(R u84 Z181 84),Z1589,Z2626,Z3926⟩,⟨Z500,(R u37 Z1879 37),Z2791,Z4061⟩,⟨(R u1 Z817 1),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3038 121),Z4147⟩,⟨Z1202,Z2388,Z3352,Z1202⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u101 (R u65 Z1692 65) 101),Z2661,Z3953⟩,⟨Z594,(R u37 Z1909 37),Z2829,Z4078⟩,⟨Z917,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4164⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2435,Z3446,(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 (R u84 Z1440 84) 92),(R u57 Z2503 57),Z3668⟩,⟨Z387,Z1756,(R u84 Z2692 84),(R Z4014 u22 22)⟩,⟨(R u7 Z722 7),Z2025,(R (R Z2884 u64 64) u184 184),Z4116⟩,⟨Z1054,Z2263,Z3291,Z1054⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1552 u78 78) u90 90),Z2579,Z3854⟩,⟨(R u26 Z454 26),(R (R Z1839 u44 44) u164 164),Z2764,(R Z4048 u27 27)⟩,⟨(R u14 Z772 14),(R u57 Z2070 57),(R u121 Z2936 121),Z4132⟩,⟨(R u7 Z1137 7),Z2341,Z3312,(R u7 Z1137 7)⟩⟩,⟨⟨(R u84 Z187 84),Z1595,Z2642,Z3936⟩,⟨Z535,(R u101 Z1890 101),Z2795,Z4066⟩,⟨(R u65 Z856 65),Z2145,Z3052,Z4151⟩,⟨(R u84 Z1213 84),Z2401,Z3375,(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 Z328 71),Z1712,Z2676,Z3957⟩,⟨Z641,(R u101 Z1932 101),Z2837,Z4090⟩,⟨(R u84 Z947 84),Z2218,(R (R Z3206 u122 122) u125 125),(R u84 Z947 84)⟩,⟨(R u121 Z1279 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1469 u30 30) u157 157),(R u121 Z2525 121),Z3742⟩,⟨(R u65 Z418 65),Z1763,(R u37 Z2706 37),(R Z4035 u27 27)⟩,⟨(R u71 Z742 71),Z2033,Z2907,Z4120⟩,⟨Z1062,Z2276,Z3295,Z1062⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1557,(R Z2592 u122 122),(R Z3902 u22 22)⟩,⟨(R u26 Z460 26),Z1848,(R Z2776 u22 22),Z4053⟩,⟨Z777,(R u121 Z2093 121),(R u121 Z2944 121),Z4136⟩,⟨(R u7 Z1149 7),(R u14 Z2345 14),Z3318,(R u7 Z1149 7)⟩⟩,⟨⟨Z289,Z1606,Z2647,Z3944⟩,⟨Z546,(R u101 Z1896 101),Z2799,Z4070⟩,⟨(R u26 Z884 26),(R Z2167 u122 122),(R u57 Z3111 57),Z4155⟩,⟨(R u84 Z1221 84),Z2409,Z3385,(R u84 Z1221 84)⟩⟩,⟨⟨(R u7 Z337 7),Z1729,(R u84 Z2680 84),(R Z4001 u22 22)⟩,⟨(R u14 Z653 14),Z1958,Z2850,Z4102⟩,⟨Z958,Z2250,Z3211,Z958⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2478,Z3610,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1497 u125 125),Z2541,Z3756⟩,⟨(R u65 Z431 65),(R (R Z1788 u3 3) u33 33),(R u101 Z2738 101),(R Z4040 u27 27)⟩,⟨(R u71 Z751 71),Z2054,Z2911,Z4124⟩,⟨Z1109,(R u101 Z2317 101),Z3300,Z1109⟩⟩,⟨⟨Z156,(R Z1574 u27 27),(R (R Z2616 u59 59) u179 179),Z3914⟩,⟨(R (R Z491 u78 78) u90 90),Z1868,Z2784,Z4057⟩,⟨Z802,(R u121 Z2106 121),(R u121 Z3028 121),Z4140⟩,⟨(R u71 Z1174 71),Z2350,Z3324,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2652,Z3949⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 (R Z1904 u69 69) 101),Z2808,Z4074⟩,⟨(R u84 Z902 84),Z2188,(R u57 Z3118 57),Z4160⟩,⟨(R u84 Z1227 84),Z2418,Z3425,(R u84 Z1227 84)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1737 u33 33),Z2684,(R Z4006 u22 22)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R u37 (R u7 Z1974 7) 37),Z2858,Z4106⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2254,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1393,(R Z2484 u110 110),Z3635,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1430 92),(R u57 Z2490 57),Z3663⟩,⟨(R u71 Z369 71),Z1753,(R u84 Z2689 84),(R Z4011 u22 22)⟩,⟨(R u7 Z713 7),Z2011,(R (R Z2880 u64 64) u184 184),Z4113⟩,⟨(R u84 Z1019 84),Z2260,(R Z3260 u125 125),(R u84 Z1019 84)⟩⟩,⟨⟨(R u65 Z63 65),Z1535,(R (R Z2567 u58 58) u178 178),Z3821⟩,⟨(R u26 Z450 26),Z1818,Z2754,(R Z4045 u27 27)⟩,⟨Z768,Z2061,(R u57 Z2927 57),Z4129⟩,⟨Z1129,Z2335,Z3306,Z1129⟩⟩,⟨⟨Z182,Z1590,Z2633,Z3930⟩,⟨(R (R Z519 u3 3) u27 27),(R u37 Z1880 37),Z2792,Z4062⟩,⟨(R u1 Z819 1),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3039 121),Z4148⟩,⟨(R (R Z1203 u20 20) u22 22),Z2389,Z3353,(R (R Z1203 u20 20) u22 22)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 (R u65 Z1698 65) 101),Z2664,Z3954⟩,⟨Z599,(R u37 Z1910 37),Z2830,Z4083⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z2203,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4165⟩,⟨(R u121 Z1274 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3488,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 (R Z1443 u90 90) 92),(R u121 Z2516 121),Z3670⟩,⟨(R u1 Z392 1),Z1758,(R u84 Z2693 84),(R Z4015 u22 22)⟩,⟨(R u7 Z723 7),Z2028,(R (R Z2885 u64 64) u184 184),Z4117⟩,⟨Z1056,Z2264,Z3292,Z1056⟩⟩,⟨⟨(R u65 Z70 65),Z1553,(R Z2588 u122 122),Z3866⟩,⟨(R u26 Z456 26),(R (R Z1842 u44 44) u164 164),Z2765,(R Z4049 u27 27)⟩,⟨(R u14 Z774 14),(R u57 Z2074 57),(R u121 Z2937 121),Z4133⟩,⟨(R u7 Z1139 7),(R u14 Z2342 14),Z3313,(R u7 Z1139 7)⟩⟩,⟨⟨Z189,Z1597,Z2643,Z3938⟩,⟨Z538,(R u101 Z1891 101),Z2796,Z4067⟩,⟨Z859,Z2152,(R Z3099 u122 122),Z4152⟩,⟨(R u84 Z1215 84),Z2404,Z3380,(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z330 71),Z1724,(R u84 Z2677 84),Z3958⟩,⟨Z644,(R u101 Z1934 101),Z2841,Z4096⟩,⟨(R u84 Z948 84),Z2219,(R (R (R Z3207 u110 110) u122 122) u125 125),(R u84 Z948 84)⟩,⟨(R u121 Z1280 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1470 u30 30) u157 157),(R u121 Z2529 121),Z3752⟩,⟨(R u65 Z421 65),Z1765,(R Z2722 u181 181),(R Z4037 u27 27)⟩,⟨(R u71 Z746 71),Z2034,Z2908,Z4121⟩,⟨Z1067,(R u37 Z2278 37),Z3296,Z1067⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1562,(R Z2593 u122 122),(R Z3906 u27 27)⟩,⟨Z470,Z1855,Z2780,Z4054⟩,⟨Z778,(R u121 Z2096 121),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4137⟩,⟨(R u71 Z1163 71),Z2346,Z3319,(R u71 Z1163 71)⟩⟩,⟨⟨Z292,Z1614,Z2648,Z3945⟩,⟨(R (R Z567 u28 28) u140 140),(R u101 Z1898 101),Z2802,Z4071⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z2168 u110 110) u122 122),(R u57 Z3112 57),Z4157⟩,⟨Z1223,Z2411,Z3386,Z1223⟩⟩,⟨⟨(R u7 Z339 7),Z1732,Z2681,(R Z4002 u22 22)⟩,⟨(R u14 Z665 14),(R u37 (R u7 Z1962 7) 37),Z2855,Z4103⟩,⟨Z969,Z2251,Z3231,Z969⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2480,Z3613,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1498 u125 125),Z2560,Z3757⟩,⟨Z440,Z1799,(R u101 Z2742 101),(R Z4041 u27 27)⟩,⟨Z758,Z2055,(R u57 Z2923 57),Z4125⟩,⟨Z1112,(R u101 Z2320 101),Z3301,Z1112⟩⟩,⟨⟨Z159,(R Z1579 u27 27),(R (R Z2618 u59 59) u179 179),Z3919⟩,⟨Z493,Z1869,Z2786,Z4058⟩,⟨Z804,(R u121 Z2109 121),(R u121 Z3029 121),Z4142⟩,⟨(R u71 Z1175 71),Z2382,Z3325,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2653,Z3950⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 Z1906 37),Z2811,Z4075⟩,⟨(R u84 Z903 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158,Z4161⟩,⟨Z1235,Z2420,Z3430,Z1235⟩⟩,⟨⟨(R u7 Z344 7),Z1749,Z2685,(R Z4007 u22 22)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R u101 (R u71 Z1988 71) 101),Z2859,Z4107⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2255,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z2485 u110 110),Z3641,(R u92 (R u84 Z1425 84) 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
