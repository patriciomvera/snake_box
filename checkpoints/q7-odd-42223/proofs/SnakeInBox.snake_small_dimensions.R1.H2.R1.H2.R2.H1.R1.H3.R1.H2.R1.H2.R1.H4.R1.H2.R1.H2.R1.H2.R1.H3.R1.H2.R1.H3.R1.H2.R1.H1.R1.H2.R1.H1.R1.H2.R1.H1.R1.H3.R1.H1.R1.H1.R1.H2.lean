import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125356540198966) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 128107668906181) (lf 17248919785)) (node (lf 112711552835717) (lf 130303739125901) (lf 12470404365078690807826) (lf 3187075)) (node (lf 100615985488019) (lf 12349513892) (lf 436900847076180048) (lf 3162443)) (node (lf 53330676293649) (lf 12819292319) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 1089541) (lf 1695939) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 1679555) (lf 67076786634802)) (node (lf 1433735) (lf 7449600047) (lf 396364601467912214) (lf 3260687)) (node (lf 119309428007063) (lf 855785096552431766) (lf 6778806307) (lf 3277149)) (node (lf 106113677861009) (lf 141300197630113) (lf 15638012073) (lf 16912711804))) (node (node (node (lf 1368199) (lf 126457259802696) (lf 1368199) (lf 1368199)) (lf 216195324652584968) (lf 14027432077) (lf 16980599019)) (node (lf 11879456905) (lf 97318524526761) (lf 14564270233) (lf 3260709)) (node (lf 981871590655615122) (lf 864792845495992488) (lf 486445941139456068) (lf 3219847)) (node (lf 15235063971) (lf 1613893) (lf 1639378441399517260) (lf 12215222326))) (node (node (node (lf 110510650499205) (lf 125359358771296) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034123400) (lf 53331750395921) (lf 17181942010)) (node (lf 1243006692703223812) (lf 3691421747) (lf 53332690034719) (lf 3162431)) (node (lf 3468267126628559306774) (lf 173731159187508) (lf 61029808136231) (lf 15436144742)) (node (lf 99517145063587) (lf 12027736546106405347394) (lf 139104127393965) (lf 109963242962996)))) (node (node (node (node (lf 548883) (lf 13087801408) (lf 548883) (lf 548883)) (lf 30239321546787) (lf 8560262138234951729288) (lf 1153052362330144976)) (node (lf 253969) (lf 8707655931444491223180) (lf 14564352197) (lf 3260675)) (node (lf 18143619768341) (lf 34638307680279) (lf 141302345441489) (lf 3342667)) (node (lf 88521357631641) (lf 35738356260897) (lf 7047258153) (lf 12080873524))) (node (node (node (lf 1409392645) (lf 15033983072) (lf 1409392645) (lf 1409392645)) (lf 100617059360931) (lf 1925327) (lf 2056419)) (node (lf 927837191354318982) (lf 12819226795) (lf 53332287348809) (lf 3195157)) (node (lf 972878685320454294) (lf 9076653869361651826838) (lf 15772459235) (lf 3318163)) (node (lf 8264866511433774596240) (lf 1153027620231053472) (lf 7315742819) (lf 105564391079976))) (node (node (node (lf 22541666164741) (lf 15033172047) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277356552) (lf 1062963875027648652) (lf 2056411)) (node (lf 14027202705) (lf 11879702697) (lf 6376104027) (lf 3309863)) (node (lf 10738704538) (lf 864792845361676440) (lf 486445941139210276) (lf 1409159)) (node (lf 1351717) (lf 11953940561512599404548) (lf 139104127639781) (lf 13423181896))) (node (node (node (lf 92919001391241) (lf 138553766936676) (lf 92919001391241) (lf 92919001391241)) (lf 11745468587) (lf 14027432137) (lf 8255299647)) (node (lf 47830433718291) (lf 3691405331) (lf 6376087639) (lf 3326271)) (node (lf 14966595743) (lf 4362592311) (lf 495453140528185382) (lf 11543969816)) (node (lf 125906229436579) (lf 1646665) (lf 7449960495) (lf 123157382692916)))) (node (node (node (node (lf 1335429) (lf 12885606464) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 630851) (lf 1153052362061512880)) (node (lf 647199) (lf 1433647) (lf 1720516) (lf 3350935)) (node (lf 396334361072549908) (lf 34088551858198) (lf 1013431976446263456) (lf 3342673)) (node (lf 123705863954585) (lf 35738289143840) (lf 128108608659657) (lf 1597596))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 1679437) (lf 16577781943)) (node (lf 5435957257) (lf 16040583343) (lf 48934106505241) (lf 3211543)) (node (lf 87421711769747) (lf 101717107974297) (lf 15772442787) (lf 3342701)) (node (lf 2617548835) (lf 565315) (lf 15906726115) (lf 11274936360))) (node (node (node (lf 40133852274697) (lf 15435874383) (lf 40133852274697) (lf 40133852274697)) (lf 128105521160359) (lf 778319) (lf 68727731888189)) (node (lf 5570207763) (lf 11879686313) (lf 1126021967331868826) (lf 3244337)) (node (lf 2214846487) (lf 12752076954) (lf 1062977070778040484) (lf 1105987)) (node (lf 29139809902597) (lf 13490495621) (lf 15906676941) (lf 15033794656))) (node (node (lf 6198790635083801870468) (lf 11745452195) (lf 15101206729) (lf 8188051518)) (node (lf 47832446984211) (lf 29140480991253) (lf 123160269373646) (lf 3227973)) (node (lf 8191210140627843104918) (lf 4228309023) (lf 8781695141208057757862) (lf 10201096216)) (node (lf 99517145063557) (lf 44535120437257) (lf 16040943791) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 138551351017536) (lf 1335443) (lf 1335443)) (lf 10847144907794660253730) (lf 745539) (lf 1007667)) (node (lf 1302673) (lf 4228243499) (lf 47834326425623) (lf 3178765)) (node (lf 88520954929289) (lf 135802505339063) (lf 1153045214162190496) (lf 3342675)) (node (lf 123705863938201) (lf 141300197744825) (lf 128108608430249) (lf 1278038))) (node (node (node (lf 13221798021) (lf 13893173320) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 6241755205) (lf 8389615723)) (node (lf 2951695242168969035784) (lf 35737416572945) (lf 6510288921) (lf 3178785)) (node (lf 14698127515) (lf 106115288703145) (lf 57731139264549) (lf 3309935)) (node (lf 3422871587) (lf 1614019) (lf 1941613) (lf 125355600674856))) (node (node (node (lf 9740205143287027277828) (lf 15033172054) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 6789194545579406164104) (lf 1827023) (lf 68727664771132)) (node (lf 14161240211) (lf 106114751733905) (lf 1567320846287716428) (lf 3195197)) (node (lf 6375596059) (lf 137451705548954) (lf 1892455) (lf 1695879)) (node (lf 10773132748219717271556) (lf 8412634141899923931268) (lf 15906480301) (lf 100067638165556))) (node (node (lf 95117487743109) (lf 97318390292645) (lf 1728595) (lf 141304224555201)) (node (lf 10256777044239291965458) (lf 29140413874196) (lf 53332690051153) (lf 3211591)) (node (lf 53330676293663) (lf 12953575583) (lf 1908841) (lf 13892780056)) (node (lf 125906229502117) (lf 3837319128084159971336) (lf 17248936169) (lf 12214460470))))) (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (lf 8412526037914533249156) (lf 8560262142083443769540) (lf 15906709681)) (node (lf 112711552966797) (lf 130303739076749) (lf 1794259) (lf 3195139)) (node (lf 711652314142883974) (lf 1482916) (lf 436900847076180000) (lf 3195211)) (node (lf 10625612834976808763408) (lf 864796144030826654) (lf 7047274537) (lf 138548666662936))) (node (node (node (lf 1409359877) (lf 704579) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 1794253) (lf 2056439)) (node (lf 1433759) (lf 11879702695) (lf 423386749323493398) (lf 3293455)) (node (lf 119309428072601) (lf 1107989974287311014) (lf 7181492323) (lf 3342685)) (node (lf 123705863905425) (lf 869299194036617376) (lf 1049465172316979368) (lf 11544100904))) (node (node (node (lf 1630343) (lf 138551887888456) (lf 1630343) (lf 1630343)) (lf 468400752277372964) (lf 15906480325) (lf 16980599003)) (node (lf 14026940553) (lf 106114751783085) (lf 123709622395033) (lf 3326245)) (node (lf 88521223397517) (lf 864792845495992472) (lf 486445941139456036) (lf 10201653272)) (node (lf 11476983971) (lf 55530505183301) (lf 15906726117) (lf 12886310976))) (node (node (node (lf 92919001325701) (lf 126458870415456) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034107016) (lf 53331750363153) (lf 16980590828)) (node (lf 1243022085866012676) (lf 3557187619) (lf 6510338135) (lf 3211583)) (node (lf 10805829787) (lf 1564735) (lf 495453140528414790) (lf 16912539772)) (node (lf 125905424130211) (lf 12027736550504854511682) (lf 9298226494919463764140) (lf 12080242740)))) (node (node (node (node (lf 1161964990027153412) (lf 109964048269376) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 56627600613411) (lf 8560262142083443769480) (lf 1153052362330144944)) (node (lf 385041) (lf 1062946280693907596) (lf 14497235140) (lf 3285391)) (node (lf 13745439023113) (lf 30239992635415) (lf 123709622460577) (lf 3178833)) (node (lf 106113677910173) (lf 35738356162593) (lf 57731139051561) (lf 12215091254))) (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 127005338427555) (lf 1794243) (lf 2056403)) (node (lf 1187857) (lf 16040452267) (lf 6510288983) (lf 3227925)) (node (lf 972878684850667656) (lf 1107989974220062870) (lf 15369789603) (lf 3178861)) (node (lf 8265006124671624773776) (lf 9445602264933327044768) (lf 7449960547) (lf 11274838056))) (node (node (node (lf 40133852209157) (lf 15034081376) (lf 40133852209157) (lf 40133852209157)) (lf 92919941079177) (lf 1695823) (lf 2072701)) (node (lf 7674638256168252833928) (lf 12953460911) (lf 6241869907) (lf 3326247)) (node (lf 87971467575436) (lf 12819194011) (lf 128108474179749) (lf 12080701492)) (node (lf 29139809902627) (lf 13758963909) (lf 130307900350637) (lf 1409103))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 11611234467) (lf 114912724066449) (lf 7449862207)) (node (lf 30238650343447) (lf 1482805) (lf 6376054815) (lf 3350935)) (node (lf 10671579287) (lf 4362592303) (lf 131407143526567) (lf 98966247473176)) (node (lf 99517413531813) (lf 44535120453701) (lf 7449927727) (lf 125356405981236)))) (node (node (node (node (lf 1597573) (lf 123158187999296) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 876621) (lf 1153051262549885104)) (node (lf 647215) (lf 3288719399) (lf 1769668) (lf 3178761)) (node (lf 396330512580509704) (lf 30239925518358) (lf 1153045214564909216) (lf 3195219)) (node (lf 123708011454623) (lf 35738289045536) (lf 128108608659625) (lf 13423050824))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 5436448837) (lf 16577773750)) (node (lf 3288604689) (lf 8781505959783715651750) (lf 5973401625) (lf 3227927)) (node (lf 10671595675) (lf 106115288719529) (lf 8634112179769926238370) (lf 3211631)) (node (lf 3422855203) (lf 581699) (lf 15906726059) (lf 13892911144))) (node (node (node (lf 40134926016521) (lf 15436734566) (lf 40134926016521) (lf 40134926016521)) (lf 97318121808009) (lf 909391) (lf 68726792364093)) (node (lf 3422740499) (lf 106114751766673) (lf 68725987057755) (lf 3309873)) (node (lf 4228128799) (lf 16778772650) (lf 1044961022799544484) (lf 1597575)) (node (lf 55528894308389) (lf 15369609413) (lf 15906676909) (lf 15302230116))) (node (node (lf 7379382255801213173892) (lf 15772016811) (lf 14027399313) (lf 7382745150)) (node (lf 47832447049751) (lf 33538661720085) (lf 123160269275294) (lf 3260741)) (node (lf 1318945) (lf 11732417495893667069982) (lf 9076843046387410583718) (lf 13087473688)) (node (lf 125906229469349) (lf 3837319128084159971396) (lf 16040911023) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (lf 10847144912193109418018) (lf 876635) (lf 811091)) (node (lf 1433745) (lf 7449468971) (lf 52232641372183) (lf 3162383)) (node (lf 101715631349911) (lf 135802102669463) (lf 1859683) (lf 3178845)) (node (lf 106113677893777) (lf 141300197744817) (lf 15638241481) (lf 15033663584))) (node (node (node (lf 882795696314450053) (lf 13422477384) (lf 882795696314450053) (lf 882795696314450053)) (lf 26940786663461) (lf 7315497029) (lf 8389615707)) (node (lf 10805715085) (lf 1369129474381430824) (lf 5973286937) (lf 3244321)) (node (lf 10671579283) (lf 106115288703129) (lf 59930162520101) (lf 3342703)) (node (lf 3615787041520735256611) (lf 1630403) (lf 68726792478821) (lf 126455112319016))) (node (node (node (lf 9740205152083120300036) (lf 15301640278) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8560118009301034123428) (lf 1958095) (lf 68726725247036)) (node (lf 115459056910483) (lf 12953460905) (lf 1826911) (lf 3244349)) (node (lf 4228112407) (lf 68723839311925) (lf 61029942616135) (lf 1106006)) (node (lf 10773348921001831055364) (lf 1630279) (lf 139104127590605) (lf 105565196386356))) (node (node (lf 95118293082253) (lf 130304007577771) (lf 6107619411) (lf 17248821441)) (node (lf 87421443301523) (lf 32988905898004) (lf 53332690051105) (lf 3227975)) (node (lf 35736342700049) (lf 106115691372719) (lf 7047274597) (lf 10201251864)) (node (lf 125905692565637) (lf 3837319128084159954952) (lf 16040927441) (lf 13893025846))))) (node (node (node (node (node (lf 548869) (lf 138550679928886) (lf 548869) (lf 548869)) (lf 8412526040113556504708) (lf 7969930299079227113608) (lf 17248919729)) (node (lf 918820095555379332) (lf 792728653582860428) (lf 1728659) (lf 3227907)) (node (lf 819742003734659206) (lf 12349513892) (lf 436900846807679008) (lf 3244363)) (node (lf 10625756950164884619280) (lf 1581121) (lf 57731273269289) (lf 11275567144))) (node (node (node (lf 2483101701) (lf 1597526) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 1925325) (lf 2023651)) (node (lf 1695903) (lf 12819243183) (lf 423386199232135190) (lf 3326223)) (node (lf 828750302635278472) (lf 1107989974287310998) (lf 6913024035) (lf 3211615)) (node (lf 123708011454617) (lf 1153027620231119024) (lf 1925227) (lf 98967321215016))) (node (node (node (lf 1122313) (lf 704591) (lf 1122313) (lf 1122313)) (lf 468396903785332744) (lf 13758931085) (lf 2072827)) (node (lf 11879587985) (lf 11879702701) (lf 123159866572952) (lf 3211559)) (node (lf 87971467575436) (lf 833265998702641304) (lf 468429893160960036) (lf 1278087)) (node (lf 15235080355) (lf 55530236715013) (lf 16980484331) (lf 1409091))) (node (node (node (lf 110511187370117) (lf 138553498501216) (lf 110511187370117) (lf 110511187370117)) (lf 163834346455083) (lf 12396576851988690042896) (lf 17181941996)) (node (lf 1237015) (lf 3557187603) (lf 53332690001951) (lf 3244351)) (node (lf 10805829783) (lf 35738356211759) (lf 495453140528414758) (lf 10470227992)) (node (lf 99517413499043) (lf 927851487757353094) (lf 1957999) (lf 13893009460)))) (node (node (node (node (lf 1106053) (lf 12885549120) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 8560262142083443753096) (lf 1071986469257216176)) (node (lf 647185) (lf 1062944631225090188) (lf 1769682) (lf 3293443)) (node (lf 48930482233367) (lf 34638307581975) (lf 141302345441441) (lf 3211601)) (node (lf 123705863954589) (lf 35738221944865) (lf 7047028777) (lf 12886179904))) (node (node (node (lf 4630683653) (lf 15302418532) (lf 4630683653) (lf 4630683653)) (lf 127005875298467) (lf 1925339) (lf 1859795)) (node (lf 2214731785) (lf 12819226791) (lf 53332287348761) (lf 3277077)) (node (lf 7969822190145161576584) (lf 106115288719541) (lf 15772475619) (lf 3195245)) (node (lf 8265006124671624741008) (lf 1153027619828400288) (lf 7449960491) (lf 13087604776))) (node (node (node (lf 40134925950981) (lf 15301640271) (lf 40134925950981) (lf 40134925950981)) (lf 128104447402149) (lf 663631) (lf 68727732019293)) (node (lf 1204243) (lf 106114751766697) (lf 14698569883) (lf 3195179)) (node (lf 10537353356) (lf 16845889691) (lf 130307497435301) (lf 12214919222)) (node (lf 55528088969251) (lf 125907840344261) (lf 139104127639725) (lf 1695916))) (node (node (lf 110512261177481) (lf 129204227498147) (lf 15101206733) (lf 8188182622)) (node (lf 47830836387863) (lf 33538661834789) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 12819095707) (lf 4362592287) (lf 9076870068535266394310) (lf 100065759117336)) (node (lf 95119098552453) (lf 40136939708425) (lf 13503516619794991923246) (lf 126455917625396)))) (node (node (node (node (lf 1204359) (lf 125357211287616) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 745551) (lf 1007715)) (node (lf 1216014783430770704) (lf 4228259887) (lf 52232641470535) (lf 3227913)) (node (lf 396334361072549896) (lf 34088551759894) (lf 1153045214564843680) (lf 3227987)) (node (lf 88521223381137) (lf 35738154827808) (lf 15638257865) (lf 1278031))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 8486322024707362447494) (lf 6241787981) (lf 2056315)) (node (lf 5436088337) (lf 1450033) (lf 6510288969) (lf 3277079)) (node (lf 10537361555) (lf 106115288719513) (lf 1876069) (lf 3244399)) (node (lf 6644080675) (lf 680003) (lf 16846250155) (lf 11274993704))) (node (node (node (lf 40134926082057) (lf 16912449615) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 1712335) (lf 68727664902236)) (node (lf 5570224147) (lf 12953460909) (lf 68725987057741) (lf 3326257)) (node (lf 6375612447) (lf 16778772634) (lf 1062975421309026468) (lf 13422878792)) (node (lf 55528088969221) (lf 13758931077) (lf 16980484301) (lf 15436447846))) (node (node (lf 7379454313395251101828) (lf 15771984035) (lf 15101206673) (lf 17249050849)) (node (lf 10256632915856673923090) (lf 32988906012708) (lf 122610177917086) (lf 3342661)) (node (lf 35736342749209) (lf 12953575607) (lf 9076870068535266164902) (lf 109961363914776)) (node (lf 125905424130181) (lf 3246987285079943315464) (lf 1076488969238724782) (lf 13087719478)))) (node (node (node (node (lf 1597603) (lf 13423370312) (lf 1597603) (lf 1597603)) (lf 96218610196643) (lf 12175328519692063703106) (lf 811059)) (node (lf 1695889) (lf 4228243495) (lf 423386749323591750) (lf 3211535)) (node (lf 119307817394327) (lf 105015642742935) (lf 6913040483) (lf 3195229)) (node (lf 123705863938193) (lf 141300197744801) (lf 15638241449) (lf 15302099044))) (node (node (node (lf 1122439) (lf 123158724870216) (lf 1122439) (lf 1122439)) (lf 22542605918217) (lf 7315628109) (lf 1007723)) (node (lf 14026940557) (lf 1369121227842846736) (lf 15101272265) (lf 3178789)) (node (lf 14698143899) (lf 101716973658265) (lf 59930430971941) (lf 3252619)) (node (lf 11208532131) (lf 1728707) (lf 68726792429645) (lf 138549740404776))) (node (node (node (lf 84122371432581) (lf 15435874390) (lf 84122371432581) (lf 84122371432581)) (lf 8560081976655523119240) (lf 1712209) (lf 140754468946156)) (node (lf 29138736029715) (lf 11879653521) (lf 53332690034775) (lf 3277117)) (node (lf 6375596055) (lf 173727132655668) (lf 61029808365639) (lf 15033491552)) (node (lf 10773348927598900822020) (lf 56630687899719) (lf 139104127590573) (lf 12080144436))) (node (node (lf 95118293049477) (lf 95119232770189) (lf 5839151123) (lf 141304157438144)) (node (lf 100615582834835) (lf 12349513892) (lf 53332690018337) (lf 3293511)) (node (lf 53328528744465) (lf 106115691372703) (lf 57731273498697) (lf 123155503644696)) (node (lf 125906229436549) (lf 119310502125765) (lf 16040927409) (lf 12214517814))))) (node (node (node (node (node (lf 286739) (lf 12885450816) (lf 286739) (lf 286739)) (lf 1368103) (lf 8560226109437932765320) (lf 17248886961)) (node (lf 918828891648401540) (lf 1062946280693907620) (lf 14698569875) (lf 3252619)) (node (lf 1253401) (lf 1499191) (lf 436899747296051232) (lf 3260747)) (node (lf 10625756967207516225552) (lf 35738356260913) (lf 7047258185) (lf 1409180))) (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 1794255) (lf 2023635)) (node (lf 1695919) (lf 11745452199) (lf 1777753) (lf 3178773)) (node (lf 972865490711134344) (lf 1107986675685179542) (lf 15504023779) (lf 3244383)) (node (lf 123708011454609) (lf 1153027620231119008) (lf 7449976939) (lf 100066832859176))) (node (node (node (lf 13745036271621) (lf 1695830) (lf 13745036271621) (lf 13745036271621)) (lf 468400752277372936) (lf 15906480269) (lf 2056427)) (node (lf 14027071633) (lf 106114751783081) (lf 1794139) (lf 3227943)) (node (lf 87971467575436) (lf 864792845495894168) (lf 486444291670442020) (lf 11275395112)) (node (lf 1017906985415508131) (lf 11953832472922519257092) (lf 15906726061) (lf 1597612))) (node (node (node (lf 110512261111941) (lf 126459138850916) (lf 110512261111941) (lf 110512261111941)) (lf 96218878664867) (lf 12396644407632502292496) (lf 8255299679)) (node (lf 30238247673875) (lf 3691405347) (lf 6510338079) (lf 3277119)) (node (lf 12819112095) (lf 35738356211743) (lf 468430992672604198) (lf 92369177608216)) (node (lf 125905692565667) (lf 1035941177349128326) (lf 7449960551) (lf 12080300084)))) (node (node (node (node (lf 1204357) (lf 13893107776) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 647245) (lf 1153052362329948336)) (node (lf 385055) (lf 1062946280693858444) (lf 14497235140) (lf 3326211)) (node (lf 18143619751945) (lf 34088551858214) (lf 1153045214564909264) (lf 3293521)) (node (lf 106113677910169) (lf 35738289143856) (lf 15638257893) (lf 1278019))) (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 1053962173398220994) (lf 137455464104146)) (node (lf 3288473609) (lf 16040452263) (lf 5973401673) (lf 3326229)) (node (lf 972878685320454280) (lf 101717107974313) (lf 15504007331) (lf 3244397)) (node (lf 1335331) (lf 1597507) (lf 4501501009324950700074) (lf 109962437656616))) (node (node (node (lf 22541666230281) (lf 15302516836) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222823) (lf 647239) (lf 68727732019261)) (node (lf 1543675923) (lf 97318390276241) (lf 16846119067) (lf 3178801)) (node (lf 10738704524) (lf 16845725851) (lf 1062977070778040516) (lf 12886007872)) (node (lf 55528894275619) (lf 15369576645) (lf 16980484325) (lf 1409110))) (node (node (lf 110512261243017) (lf 15772000427) (lf 14027432081) (lf 8188182590)) (node (lf 47832447000599) (lf 33538661834773) (lf 123710025195679) (lf 3195205)) (node (lf 12819095703) (lf 4228309039) (lf 9076870068535266394278) (lf 105563317338136)) (node (lf 125905692598437) (lf 44535120453641) (lf 16040943847) (lf 138550545711156)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 10846928735012546469922) (lf 876623) (lf 1007699)) (node (lf 1187975) (lf 7449485359) (lf 52232641470487) (lf 3326217)) (node (lf 396334361072533512) (lf 105015777091735) (lf 9445746397715736690848) (lf 3277139)) (node (lf 106113677893785) (lf 106115691389089) (lf 15638257833) (lf 1695900))) (node (node (node (lf 13221601413) (lf 13422420040) (lf 13221601413) (lf 13221601413)) (lf 8486322024707295297670) (lf 7315529805) (lf 1024123)) (node (lf 5436219409) (lf 35737416622121) (lf 53332287234073) (lf 3326231)) (node (lf 120407060603027) (lf 101717107875993) (lf 59930430972003) (lf 3285391)) (node (lf 2886000675) (lf 811075) (lf 9224444023324234498218) (lf 123156577386536))) (node (node (node (lf 9740061028098951421956) (lf 16913129596) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 128105521160357) (lf 1695943) (lf 68727664902204)) (node (lf 10403111059) (lf 11879686289) (lf 1567305453124927564) (lf 3178813)) (node (lf 2080595991) (lf 16778608794) (lf 1062977070777794724) (lf 1105999)) (node (lf 55528894275589) (lf 15369543813) (lf 16980484269) (lf 16912842876))) (node (node (lf 147339658502148) (lf 1053937981860438178) (lf 8265082710607389065360) (lf 17249050817)) (node (lf 10256777031044749778962) (lf 32988906012692) (lf 1843297) (lf 3162439)) (node (lf 53328528793625) (lf 12953575599) (lf 9076870067985174806694) (lf 10201194520)) (node (lf 99517413499013) (lf 3837319124235667931144) (lf 16040960233) (lf 109963377180726)))) (node (node (node (node (lf 873787397950718084) (lf 1695811) (lf 873787397950718084) (lf 873787397950718084)) (lf 100616656707747) (lf 1695949) (lf 679987)) (node (lf 1302663) (lf 7449468967) (lf 423386749323591702) (lf 3244303)) (node (lf 119307280507017) (lf 135802505322647) (lf 7181475939) (lf 3244381)) (node (lf 123708011454621) (lf 141300197695649) (lf 128108474212521) (lf 15436316774))) (node (node (node (lf 1237127) (lf 125357748158536) (lf 1237127) (lf 1237127)) (lf 26940786647049) (lf 14027432133) (lf 1007707)) (node (lf 10805715081) (lf 1369129474381430800) (lf 15101272217) (lf 3227941)) (node (lf 14698111123) (lf 106115288604825) (lf 59930162274341) (lf 3187075)) (node (lf 11476967587) (lf 1859779) (lf 1639370194860933196) (lf 12081004596))) (node (node (node (lf 92918464454789) (lf 16912449622) (lf 92918464454789) (lf 92918464454789)) (lf 8560118005452542083208) (lf 53331750395977) (lf 140754468946156)) (node (lf 29138736029701) (lf 12953460881) (lf 6510338139) (lf 3326269)) (node (lf 6375858207) (lf 173731159212093) (lf 61029808365607) (lf 15301927012)) (node (lf 95119098552483) (lf 12027664488512367419458) (lf 130307497500845) (lf 13087703092))) (node (node (lf 112710479093893) (lf 130303739125925) (lf 6107586579) (lf 3162371)) (node (lf 100615985504407) (lf 1507509) (lf 53332689952801) (lf 3342663)) (node (lf 53330676293657) (lf 12819292335) (lf 57731273498665) (lf 125354526933016)) (node (lf 6641602578041397330052) (lf 119311039013061) (lf 16040730801) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b63fe84ab0ffd 0x1dea437c3cf0915 0x20f2438c4ab0972 0x20ea439c859095e) (w 0x21cc43ac4ab096a 0x127c30f831090e7 0x3cc272836710ef 0x21ee30e830e90f3)) (q (w 0x98243ec2110aca 0x2a243fc597044e 0xa2a440c19d031a 0x1cfc36748838696) (w 0x221604a82bd0d36 0x1a3e00586910d1d 0x1c12443c2b5071d 0x2c20e86850e7a))) (q (q (w 0x222e17082f69113 0x1a1600586870d09 0x25434187410d39 0x6410046878016) (w 0x1ec147488d801e 0x22460bf8390911f 0x982449c1d305e9 0x154244ac2dd00d2)) (q (w 0xc3a44bc5d303f2 0xb541d448998422 0x22760e182369137 0x1a92065c07b0195) (w 0x1bfc348c0950d22 0x227e2ce883e8d4b 0x22862b2861d0625 0x16c34d873f0d25)))) (q (q (q (w 0x160c42048a3812a 0x229e242848c914b 0x1592454c4b31075 0x5b426848ab8422) (w 0x22be2718502915b 0x40a458c369071d 0x22ce191832702de 0x107434e87410e05)) (q (w 0xcf43d448b5812a 0x130409548b78676 0x227e44f87ae9173 0x218245dc59b0fd5) (w 0x36a45ec815034a 0x18b424548bf890a 0x230e238840a9183 0x231619e833f0fb5))) (q (q (w 0x1f0a366c7410d99 0x802463c2d105b6 0x120c24648c9837e 0x9840de82049197) (w 0xb1c05448cd84c6 0x115422b840a919f 0xb1c111826091a3 0x23561bd832091a7)) (q (w 0xa9446bc1670151 0x236e10f832091b3 0x2a246ac22311a9 0xb8417c48dd86f2) (w 0xee41dd840891bf 0x15ec2a248e1803e 0x87412e48e38a3a 0x154a472c1df0582))))) (q (q (q (q (w 0x188c1aa48e7879e 0x97a475c32511d3 0xda433748ed844e 0x23c60f2830291df) (w 0x97a479c5270a9d 0xaa405448f583c6 0x23e61b1835491ef 0x23ee16881ef04c5)) (q (w 0x1e0a47ec35b0fad 0x88c05448ff86b6 0x240e1ba83249203 0x241613081bd04c5) (w 0x1232483c643085d 0xdfc19049098c5a 0xb04054490b8446 0xd5c0b388f6921b))) (q (q (w 0x243e0b188f786aa 0x2372488c4e30ce1 0xe0447548dd86ee 0x4e421749138266) (w 0x245e0cc8126922b 0x205248cc26b06ad 0xb6c1d1491b8b9e 0x247e0998170923b)) (q (w 0x1072490c37f06a5 0x7ac18149238e06 0x249e09a88be924b 0x7bc494c5d30aad) (w 0x153a496c3cf1257 0x9a4490492f879e 0x4cc1c083549243 0x24ce49080a91263)))) (q (q (q (w 0x151249ac6190cb1 0x186433849378c2a 0xfdc05883f29273 0x169c2d585409277) (w 0x8f40d88216927b 0x2bc0568392927f 0x17142ea89069283 0x195a483c6650cc2)) (q (w 0x16641f249438c6e 0x1d04341494587ce 0x252628e8542928f 0x1a0634087010839) (w 0x252e16f82cb0151 0x19603283d10811 0x25362e185290a9d 0xe42164c2c90151))) (q (q (w 0x3fc054494f82e6 0x17bc296856c92a3 0x25562e7865c92a7 0x255e0fa83d70aa5) (w 0x149c1e785910aa5 0x256e241849092b3 0x38433f873f0d4d 0x31405446a78016)) (q (w 0x1b9a4afc16912bb 0xbf24b0c6a10e6e 0xdd41aa49638676 0x8442c2824492cb) (w 0x19240b5814092cf 0xcac4b4c35306a2 0x15fc108824292d7 0x150c30a865692db)))))) (q (q (q (q (q (w 0x25c630a854292df 0x25ce02a84bb0225 0xa3a4bac2110acd 0x81c2b349778106) (w 0x1074345870692f3 0x1552383c7210d17 0x87c191497b87a6 0x25fe2d0861292fb)) (q (w 0x53a4c0c11904b1 0x260e0cb8665088e 0xbe24c2c5930aa1 0x15408b49878392) (w 0x262e1b183229313 0x10724c6c4fb0221 0x163c2a847058e0a 0x26460fc8302931f))) (q (q (w 0xf361e6859b0a9d 0x1a6a4c9c2270645 0x119404a870b0e7e 0x265e3158490932b) (w 0x2524ccc51d0ac5 0xb0c054469d8d3a 0xf742b3499b85a6 0x267e0778310933b)) (q (w 0x1a1a4d0c1d311bd 0x25924d1c0eb01ce 0xab446b49a58c8e 0xfe246bc327064a) (w 0x189c24549a788c6 0x26ae17083129353 0xcaa1acc27706b1 0x1c2420e49ad840e)))) (q (q (q (w 0xc1619c83048e13 0x23524d7c4c50925 0x1cf434a48d58666 0x26c61b1830e8d2b) (w 0x2a378c73d0de1 0x53a4d9c73f0cfe 0x19c24dac07b032a 0x137424e49b78c6e)) (q (w 0x4d40a444dd88f6 0x26ee13581c69373 0x26f60ef826b0509 0x26fe29385290be9) (w 0x19624e0c5d3051d 0x115430849c38c6e 0x14a42a849c588b6 0x27262ce89c78b86))) (q (q (w 0xbd2467c2d9119d 0x16343aa49cb85c2 0x22943d749cd8e8e 0x16342c087ba914b) (w 0xdec05448a5914a 0x39419449cf86fa 0x39424f49d186c6 0x27562f2866e93a7)) (q (w 0xcd44ebc375074d 0xc8c07f890093b3 0xd8c1a94901864a 0x277639785be93b7) (w 0xea24efc2e11125 0xd8c4db49e186c6 0x2796170830e93c7 0x2262065c4730195))))) (q (q (q (q (w 0x138c4db49e785c2 0x27ae0e987d293d3 0x27b616a819b0195 0x159a4f7c3450745) (w 0x1cdc35049f18936 0x25864b080948d43 0x1ae634d873f0d71 0x6ea4f9c0950306)) (q (w 0x1ae404a49f58412 0x27064e088608d73 0x27de27584e91169 0xd4a4fcc3450759) (w 0x16da4fdc64704de 0xc824fec62d0c56 0x1a124ffc03f0082 0x3fc4894a018042))) (q (q (w 0x281621282769407 0x17b438187410e65 0x1ac0654703883a 0x281e32383528197) (w 0x155a504c26b06a5 0xb140544a0b8b1e 0x283e0998a0d85ae 0x28462a1861d05f1)) (q (w 0x1c0439f872b0b7d 0x1cfc35e441d883a 0x19fe00581db0cfe 0x1952380c07b029d) (w 0x18742a14a138c6e 0x285e2ec828a942b 0xcaa50cc52b038d 0x236208dc3230236)))) (q (q (q (w 0x17942b248d9818a 0x287610882449437 0x212a50fc67b0a29 0x19ec1d44a218a22) (w 0x1a0e341800a9447 0xc4a512c2250565 0x25841b94a2781de 0xb8c0e8868492c3)) (q (w 0x251c3584a2985ca 0x1a8404a49478016 0x28ae077849e8d43 0x2452516c51d0ac9) (w 0x1d643a9837513f6 0x116422a8a20922b 0x17d622d85f49443 0xf9a1f2c3bb07c9))) (q (q (w 0x116427843e78776 0x13ce22c84f289e3 0x14ca27ac45909e9 0xee41ec4533877e) (w 0x8de020823687b3 0x8ca118c0410461 0x10411a42338082 0x2276153889c846b)) (q (w 0x40a082c03f0209 0x115423b4103807e 0x1ce01e807288ef 0x1d2038c03d00e1) (w 0x11644af4075807a 0x26fe22d89be92bf 0xf1a233c44d08cd 0xec41e443c78762))))))) (q (q (q (q (q (q (w 0x13b622884ec8793 0x11922f6c4530bd9 0xed42404465889a 0x234e19988d28903) (w 0x251247dc59d11f5 0x15ec4a449458776 0x19626080649293 0x243a517c48309a1)) (q (w 0xee4483490f814a 0x1c0e2298702920f 0x2a480c3371201 0x1a3400546898d12) (w 0x1a3634f80948017 0x25234dc69b0129 0x1c4c24040958d46 0x1a8e38b84808d3f))) (q (q (w 0x1202389c7190901 0x1cfc37b44818e2a 0x1b8639f86e08def 0x1aa234dc73f0d35) (w 0x1d0436c46a98e82 0x1bbe3a086ee8db3 0x1cb238ac7410e39 0x1d0434147178e82)) (q (w 0x1c663a089228d07 0x1bea34fc7410d3d 0x1cf435546fb8e7a 0x1ace39e86b28d57) (w 0x1b1a35fc73d0d7d 0x1cf424046c78e7a 0x1b0639b86c08903 0x1a22379c7370de5)))) (q (q (q (w 0x1ca437e46898e6e 0x1c3e394870e8dfb 0x252005c7290015 0x1bac34b40958e52) (w 0x1abe37586ae8d2f 0x1b0a35bc6eb0d6d 0x1bac36546c38dd6 0x1b5637586d48d97)) (q (w 0x1ba236fc6eb0dbd 0xefc00f46e98dd6 0xee61dc801e877f 0x7a210c421003d) (w 0xebc00f43bd877a 0xeee1dd801e875f 0x7a215c42b003d 0x207400f46eb9042))) (q (q (w 0x1ca63e3801e8e3b 0x7a396c7ad003d 0x1e4400f4737905a 0x1cfe418801e8e7b) (w 0x7a3a0c825003d 0x202400f47918fbe 0x1f1e3fa801e8f5b 0x7a3b9c773003d)) (q (w 0x20a400f47df906a 0x6e00d842e803f 0x10ba009c013085d 0x1d4c217401d803a) (w 0xf7e1d983de885f 0xf8a1f0c3b307c1 0x113c1ef43e38766 0xf8622783e087bf))))) (q (q (q (q (w 0x1baa1f1c44f07c5 0x115c1f246eb8eb2 0xf9e22b83e687cb 0xeba3a9c0411139) (w 0x10c1dd43af8ea2 0x10be3ac842e8777 0x28ba3fac4571289 0x1d5438e48098c86)) (q (w 0x1ca63a487288e3b 0x1cda396c7470e59 0x1d1439e47378ebe 0x1cfe3b0873e8e7b) (w 0x1e423a0c75b0e81 0x1d3c3d647458e96 0x1eb63a687c68f23 0x1f7a3b9c7430ee5))) (q (q (w 0x1d7400f47c78ec6 0x1f7e04f890e803f 0x9bc40ec01b0f21 0x9bc009880f04d6) (w 0x4c1014821901e 0xa142e385d3003a 0x16f40ed48258516 0x26cc34286bd0e0a)) (q (w 0x21601b808483b7 0x9a413586eb0151 0x20b61dc84909053 0x10aa418c36313d1) (w 0x18942ba442b827e 0xb8418845718ae2 0x1e140e9879c8aeb 0x2a40998350906b)))) (q (q (q (w 0x4ec06d489d91ba 0x188207dc48501f6 0x1a2c351868f0a42 0x243e26f84e30e12) (w 0x248e16182d31139 0x2516099838106a1 0x28be324842b06a9 0x1242518c4430921)) (q (w 0x28c41458a33888a 0x192409e8964946b 0xb8c1728684827b 0x4e43248964946f) (w 0x28ee294862e9473 0x28f625c84b50ee9 0x28f43be84bb1079 0x12bc25d877a947b))) (q (q (w 0x28fc4548774947f 0xd2c1cd828a9153 0x28842558846947f 0x19242684a21894e) (w 0x2164259877c9483 0x12cc3a0487190e2 0x12d44254a438ee6 0x12e43bc4a459072)) (q (w 0x27ec00d4a479096 0x288e16a8a229493 0x292e1358a070039 0x18c41a9826b0465) (w 0x293619083250c46 0x293e166833f0745 0xb0c4cd80ff1499 0xdd419a8a4f0746)))))) (q (q (q (q (q (w 0x242c03480a88587 0x294607e80fb024a 0x2a403482cf04b1 0xc9c19180ff06fe) (w 0x77c10f81c70c4a 0x18ac2464a5384d6 0x295e03d828494ab 0x29660b580d70209)) (q (w 0x296e43085890f6d 0x204252ec2091345 0x83452e4a5f81de 0x7400d873c94bb) (w 0x6c00e872894c3 0x190c2f0801294c7 0x299633086650c82 0x299e04a87390bd9))) (q (q (w 0x203c532801d1039 0x190c33285e10b9a 0x4c3c8481d8cc2 0x1d12532c01d0036) (w 0x29a600e801b0026 0x1754531c01314c5 0x1241224a6b8f9a 0x13c0be811694db)) (q (w 0x137c27388b494df 0x29ce2dc866494e3 0x159a53ac5d70cc9 0x8442bf8a778a3a) (w 0x1a3437d83e094f3 0x118c22f8a7094f7 0x29fe1e0854494fb 0x74009801b0f59)))) (q (q (q (w 0x1f945344a818ff6 0x1194340870a94d3 0x14742bf85429507 0xdac1b6868c950b) (w 0x29860098a60950f 0x198a532c80f14c9 0x1b222e4c6410b92 0x6c396470f8e1e)) (q (w 0x2a263d98013003a 0x2a2e1da83b70c41 0x2a3622984510cd9 0x19c20c3c6b9030d) (w 0x3e2547c15302aa 0x5ec1c94947928e 0x1c942764a918572 0x2a4e33a88488e4b))) (q (q (w 0x2a56024802f0491 0x2a5e22684510a09 0x2a661de83bf0c5d 0xbfa270c4e10a05) (w 0x14942b34a9b865a 0x2a7e02a8244953b 0x2a863e881f910c1 0x2a8e1218025048d)) (q (w 0x2a96027817b022d 0x5dc553c15b0221 0x2aae19682fc9553 0x2842556c1cd0a85) (w 0xdbc34e4aaf83a6 0x17345344ab186e2 0xe52559c7bf0bc2 0x20743e14ab582fe))))) (q (q (q (q (w 0x2ade3228660903b 0x1f4a55cc5cf0f39 0x11c428a4abb8b9e 0x2afe2ea8a64957b) (w 0x1f1a560c3c10aa9 0x215c00e80130036 0x2b1604184489587 0x2b1e12481b1048d)) (q (w 0x92201dc07d0075 0x1552564c04903aa 0x5ec3464acb8a56 0x2b3e35e81dc959b) (w 0x29761878a5d0621 0x2b46426882b1169 0x2b4e3e587c51169 0x912556c5211559))) (q (q (w 0x11442804ad58216 0x1541fc4ad7889a 0x1c1e38384d695b3 0x2b6e0bb80eb0229) (w 0x2b7615c817b0729 0x91a56fc0b3022d 0x1b4c15f4ae1857e 0x2b8e07c81148da7)) (q (w 0x18c4297822d0add 0x53a573c59515cb 0xdac1c74ae980fa 0x91a576c2b715d7) (w 0x1e3c45a4aef861a 0x1c14290868495e3 0x2b3e4d98ace95e7 0x158a57ac61b0acd)))) (q (q (q (w 0x147c2a04af78bce 0x2bee14b870295f3 0x2bf614f82970485 0x288a57fc3631135) (w 0xb4c4474a2386c6 0x225e29388969603 0x8c2581c1fd0e51 0xb541d64b05855e)) (q (w 0x2c26271866c960f 0x18dc585c3690ce1 0x2c3e1088246961b 0x2c461e788c10aa5) (w 0x16144ba861d1131 0xb9c174868292eb 0x3b407486869627 0x2c5e13a81c6962b))) (q (q (w 0x2c6623d847d1111 0x254258dc331064d 0x273c1918325045e 0x18643374951866a) (w 0x83c35283de963b 0x1c12352c5650ac6 0xbf258fc3df0df6 0xda41884b2183d6)) (q (w 0xb741644b2385c2 0x2c960e182768593 0x1f1a593c13506a9 0xbe2594cb271412) (w 0xa9c5924b2b83ae 0x2cb62348448964b 0x2cbe34186f907bd 0x3da598c173025d)))))))) (q (q (q (q (q (q (q (w 0xc3c344815b0d6a 0x5e41c84b338626 0x12442a68662966b 0x2cde02a83fa8a9b) (w 0x197c48386290a9d 0xf744ba4b398b9e 0x2cee0bf839292eb 0x198259ec4e30a01)) (q (w 0xf742b14b3f8c86 0x2d0e1ed84a29683 0x127a542c1d31509 0x3bc256899f0c3e) (w 0x2d1e1e8848e968b 0x158a5a4c63f0cd9 0x18fc45a4b4b8c36 0x2d3e1e28a36969b))) (q (q (w 0xc0a5a6c63d1699 0xb43534b518392 0x2d5630a865496a7 0x3d25abc6b301e9) (w 0x117c45a4b59819e 0x2d76103856896b7 0x27461c889d10229 0x28a617d8a2905ed)) (q (w 0x22d25afc3c10921 0x124a5b0c36b06da 0x74c2a44b63879e 0x1016063840496cb) (w 0xbda5b3ca1505e9 0x1a343418a3701ba 0x37c51b4b698d3a 0x2db617d82f516d7)))) (q (q (q (w 0x2dbe15c81810729 0x2dc61b181730745 0x8ee187823b05e9 0x10f45b9c4d30e09) (w 0x19625bac6590cae 0xe3a5bbc4d30c76 0x279211dc2e10476 0x2c4c1894b7986d2)) (q (w 0x73415c89a30d3a 0xd94122824703aa 0x2bbc08a4b7b86ce 0x2df630f84a095df) (w 0x1a1a5bfcb130d39 0x128a5c0c20d0412 0x3743414b8387ba 0xb443054b8581be))) (q (q (w 0x2e261ee849c970f 0x14125c5caf50939 0x1542058c0b1015a 0x2e3629385d303de) (w 0x2a2477c63711dd 0x185c24f4b8f8316 0x2e4e16889769723 0x2e562f7852d0add)) (q (w 0x198a5c7c19b171d 0x163c44b4b978baa 0x2e660e78684912f 0x15125cdc1d30579) (w 0x224a5cec2f50c3a 0xa4c2b24b9f8c3a 0x1b1c3464ba1852e 0x2dc0af868c9747))))) (q (q (q (q (w 0x57e14a85070a06 0x4bc09581650591 0x2e9619b822704c2 0x2e9e09781650255) (w 0x23b25d4c33710fd 0x1bb41e348ed866e 0x18c44a84bab9366 0x22e607e88b892a3)) (q (w 0x273c05480ff0651 0xca619f82d9058e 0x1882579c51f15e5 0x2eb638286a30c7a) (w 0x2ebe31c85bb0cad 0x74c17280dd05f1 0x2ece19d82fe9763 0xab615482ad038d))) (q (q (w 0x2ed632286491585 0x2ede02a84b7022d 0x19b24aec16312b9 0xf7427185630c2a) (w 0x1e5e3cb8a609773 0x7d40f183bb0ae5 0x30412f4a618a4e 0x641014bbb84b6)) (q (w 0x12c08b4bbd801e 0x13042494bbf81be 0x2f0e0b581029783 0x15525e2c17f176d) (w 0x173c483865f0c52 0x1b60368262920f 0x19c25e3c06f04c5 0x2ac434e8bc989ce)))) (q (q (q (w 0x2f3626d89d29797 0x9825e7c3750749 0x9da5e8c03d0082 0x1b543844bd38552) (w 0x2f5e5c783a297ab 0xd525ecc04504c5 0x7d41314bdb8c8a 0xdac2f5866e97bb)) (q (w 0x5ac4d2827697bf 0xb3416c80a9113a 0xc8c111821f17ae 0x2f0a0b5c375064a) (w 0x2bd425042d981ae 0x26962428490913b 0x255c5e1c62d0921 0x17c0f6826297c3))) (q (q (w 0xc41304be3859e 0x1041934be584b6 0xf5c5f04be7807e 0x7840f883bc97c3) (w 0x2fae31b866c97d3 0x5be193816f0645 0x138c48886170939 0xf0c1e2888897db)) (q (w 0x2fc623183fa97df 0x26725f9cbaf16e9 0x5324cec57d0a3a 0x118c2824bf5826a) (w 0x118c0c0850697ef 0x2fee1ec849097f3 0xc8a53bc57d14ed 0xf925fec22306fe)))))) (q (q (q (q (q (w 0x2f9c45943e58086 0x138c26f8b1e9167 0x2ffe1ba8322963f 0x1282600c6250aa1) (w 0x2f4c1ab4b4b9696 0x64007842d145e 0x9fc2244a2f827e 0x150a03cc0790072)) (q (w 0x3822bec51d0afa 0x189c2464bd38056 0xf140eb85449807 0x301e1378356980b) (w 0x41205fc0bf00e9 0x7c41804c09974e 0x13c0248b7e9817 0x30360e1823296ff))) (q (q (w 0x1fd21f3c04307cd 0x111404247f58086 0x2ed63238bb4810b 0x29d2531c7cd14c5) (w 0x175c55d4c0f8cee 0x304625f8c029577 0x29aa3efc0990fbd 0x17441e64a6b8bae)) (q (w 0x263e293898e879b 0x2e4a517c649145d 0x164c5304b938bb2 0x235e5f388d694c3) (w 0x2bc2529c33714a5 0xed458c4af18f2a 0x2eae1d88baa9633 0x5aa5c6c58f1719)))) (q (q (q (w 0x114458f416b8666 0x29c62288a70963f 0x2aa2528c33714a1 0x11444fb4aa98972) (w 0x29f62288a7c93ef 0x2e925f7c3b117dd 0x2a5c0af4ba58b2e 0x243e228890e82bf)) (q (w 0x304e22b845b0ae1 0x305602080430ae1 0x28ba58bc531162d 0x5c5294a2f802a) (w 0x2c7e1d98b1e94a7 0x243a528c01514a1 0x1304460490f9516 0x30664978c17879e))) (q (q (w 0x153a60dc8c10a9d 0x4e45204c1d8c5a 0x171c2f785b6983f 0x4e40a64c2184de) (w 0x17642e38ac29847 0xae415b89a29587 0x259c12382e703aa 0x84402a8899062a)) (q (w 0xb841088312984b 0x1545bd8c24984f 0x77c4dd4b7b8422 0x24e444c49bb8a5e) (w 0x30a607783e2984b 0xc920c2c6b90309 0x72c34246b9866a 0x2dac5f94c2b83a2))))) (q (q (q (q (w 0x2dae1ad82fb05ea 0x22d2616c0550229 0x250c32c85bd09a6 0x196a617c637175e) (w 0x2db2618c5bd09aa 0xda44004b6d86b6 0x1a8435a80f89867 0x30de06780f8986b)) (q (w 0x197a61cc115022e 0x16cc5034c3b8b8a 0x30f609c8354940f 0x9a41424c3f8c92) (w 0x310e32383569883 0x2c9c1a982750f59 0xddc1398352988b 0x311e04a873884e7))) (q (q (w 0x31260be804f0229 0x312e33882a10cd9 0x522626c07d051d 0x7a41814c4f8266) (w 0x2a043238c4498a3 0x171c5404c458272 0x220c09c8a818bb2 0x1fec46e807b0296)) (q (w 0x220e3e082d50e9a 0x20c03e8c450291 0x220e3e08883029e 0x4e40a18a810515) (w 0x3072540c26906a2 0x311624889af0b36 0x252c5c78a810f81 0x220c3fd874d0316)))) (q (q (q (w 0x1fec441819b11ba 0xddc1a848838e9a 0x1a0c362821a9503 0x3156057811698a7) (w 0x246609c86491231 0x5240a680bb010d 0x44c5c2869c98af 0x19ac24e4b859892)) (q (w 0x22642b385690c36 0x161410883dd095e 0x316e02989a698b3 0x209262ec5df0039) (w 0x72412c28b0bb2 0x2a262fc5e10b9a 0x14c462182ad02da 0x26f452b8083003a))) (q (q (w 0x9ac00b891903be 0xac414185b694af 0x5b44998383055a 0x23742988c430c8e) (w 0x2464041807b003a 0x30b2141c26b002e 0x23fc3b542ad81de 0x267a1c1c17f071e)) (q (w 0xd6c1c74c2d85c2 0x31762e58c5c98c3 0x25ea1c1c3830725 0x20924bdc1e70bbe) (w 0x24645068a5794ae 0xd5c0b68283002e 0x2962631c26b06a6 0x304093812f062e))))))) (q (q (q (q (q (q (w 0x5b446c82a50152 0x1e944b687ec8183 0x319663087eb0fb2 0x319e0f38c5d0519) (w 0xa0c47888d914ad 0x295e00b891904d6 0x295c0a5834d18c5 0x150a52bc8f10506)) (q (w 0xa2c14285b90392 0x26f4167890c98c7 0x23c4412490d802e 0x9ac1a88133121a) (w 0x246452b8a4b0106 0xd440998a0d18d3 0x295e135801714ae 0x292a4ddc2211375))) (q (q (w 0xa0e48c80830506 0xd42525c35b0fe1 0x23640a24a0f941e 0xa2c506813306a2) (w 0x31ae00b826b0506 0x24646358c5f1585 0x219c0e987ec98bf 0x24642e3801c98d7)) (q (w 0x31b4506828a98db 0xa0c00e8c430266 0x310e00b891904d6 0x1fc2632c23918c9) (w 0x319440a881712da 0xa0c63381c903ca 0xd8c62f891904d6 0x17641464919856a)))) (q (q (q (w 0x310c13582831232 0x9ac00b8c69141e 0x283e5068a169233 0x9ac14183510266) (w 0x285a632cc43002e 0x31843d24c6784d6 0x1ea42ec828d03ca 0x246463382b506c6)) (q (w 0xa0c1358c5f1886 0x4cc0a5428d98ca 0x319c46c828d121a 0x310c00b828318ca) (w 0xa344918a16851b 0x310c00b826b0506 0x2574151811a851b 0xa344a28a0e8237))) (q (q (w 0x5c13582831886 0x5bc5fe80a8851b 0x107c0cb8796921b 0x1e5a48cc4270852) (w 0x107c1d4834b0296 0x211a0a5c4270852 0x257608a894581de 0x24643bc80550976)) (q (w 0x1f9250bc14b02e6 0x31861ad8c438606 0x18dc32b8a17101e 0x214c60985951072) (w 0x8e41188c130c02 0x214c42b85b9014e 0x9ec13f826b0ff6 0x107c29a85e30502))))) (q (q (q (q (w 0x27946214a178852 0x291c022895c98cb 0xe7c48c82630ef2 0x19ec3cb814f02e6) (w 0x107c6328369101e 0x304c10384270852 0x165c22d84550c22 0x9ec1408a170f66)) (q (w 0x107c29a85e304fe 0x25763fd88530852 0x174c2c78b251825 0x74c6214a178852) (w 0x1ecc2c48543164b 0x304c2b682270a36 0x310e22d863108ae 0x16e44a1827f18c1))) (q (q (w 0x3944d6824498cb 0x15408a87e503a6 0xe943bc832d0976 0x52c1ba81731232) (w 0x20e43d98c65101e 0x15e42ca86010b2e 0x16e44ae86311886 0x9ec13f884f10ae)) (q (w 0x214c50b85e30502 0x250a4aec429083e 0x2a143d949ad98c2 0x2f3c19683330fca) (w 0x285e42789ad101e 0x310e17480e70625 0x52c48c87791756 0x84431b86550872)))) (q (q (q (w 0x25242a08aad03aa 0x14742ac85a307d2 0x31963d98579109e 0x3bc24086891759) (w 0x1de4522811101ce 0x1e5c0b98919033e 0xbcc1e1814b0996 0x30144a18655039e)) (q (w 0xb8431089490a82 0x168418288390fca 0x10a420f863718ca 0xa0440f844b084e) (w 0x1fec2bc884f0a3a 0x9ec2e98601142e 0x203a0a5c5b904fe 0x16e40a58c65935a))) (q (q (w 0x52e42b827f12ba 0x215c13f85b918c9 0x45c5ec87b298cb 0x291c4a482f3150a) (w 0x5cc1cf89190ef2 0x1f944a18797029e 0x2714632867b0606 0xa042e9884f0296)) (q (w 0x10a420f827f04f6 0x257442b85b9084e 0x1e5c0cf85148297 0x10a422a8459083e) (w 0x52c3e6427b884e 0xe7e2cb8c128297 0x109c2148a6b0295 0x257619c82fe8297)))))) (q (q (q (q (q (w 0x27125ecc32f05fd 0xc4a127c251049e 0x293c3bc4251819e 0x1a3c0a180e7138b) (w 0x7240e781d7050a 0x844874a4f903e 0x33c4dd866d0dd6 0x252417c88530e06)) (q (w 0x207c2258709149e 0xd6c40787b305a2 0x18dc32a84d509a6 0x52c1a8813505c2) (w 0x213c2dc89430f2e 0x1f342eb8ac30ba6 0x319620f84270852 0x20e420380670dd5))) (q (q (w 0x214c2c383c11376 0x11544a485430a8e 0x3bc4e2406788ae 0x293c14287130286) (w 0x188406a80670392 0xd4409a8c650a3e 0x2794189836306de 0x1ecc168814b05c2)) (q (w 0x107c21487970c02 0x203c33d884b09a6 0x18dc32a894306b6 0x175c56185d3109e) (w 0x19e2dc84270f9a 0x14742bd814318c5 0xdd442983a306a2 0x1fea4e2c2270666)))) (q (q (q (w 0x203c3cb89c500ce 0x10a420f894306b6 0x1ecc168814b0b72 0x213c21385d71586) (w 0x19e10387cd0ba6 0x1f924e2c32f1641 0x1ecc3e68067124a 0x93412782fc80cf)) (q (w 0xb4422d84550c22 0x26b41d2880e85fb 0x81c3fd89e506c6 0x1154308824d049e) (w 0x1f9450b82d108b6 0x165c126885305fa 0x115422d80670c22 0x2b0c3d982d10b72))) (q (q (w 0x1f342e984270bae 0x203c1998bce80cf 0x27143f2424f86b6 0xb4431b8657049e) (w 0x203c1ad87e4849f 0x72412d8333065e 0x180431b86571292 0x213c16885b9049e)) (q (w 0x93e1cf88530ba6 0x18dc31084790921 0x203c18287e505da 0x7242a083c1135a) (w 0x15ec28e85b91292 0x174c427839f10a6 0x109c2eb8ac300ce 0x15d217ec7b30f9a))))) (q (q (q (q (w 0x222c34280cf13b6 0x2716017881f039e 0x84c4d8c9b106a5 0x1c1435e89c503b2) (w 0x196c01784390d02 0x18d431d86390a82 0x112c4a486570c32 0x15ec28e85b9103e)) (q (w 0x174c427839f10a6 0xbf43d9824f0ff6 0x175c561814b00ce 0x250a033c7cd084e) (w 0x74c122424f86b6 0xe7e2e987cc85fb 0x304c1038b510485 0x147c21c8afa938b))) (q (q (w 0x13245a885430a92 0x27141c386710cde 0x195c1ad87e5103e 0x213c2c4880f0caa) (w 0x1f342eb8ac30c6e 0x16e42138067073e 0x2d444a449c590a6 0xd6c3f289c513b7)) (q (w 0x213c2dc86370cae 0x1f342eb8ac3101e 0x2c924e2c427073e 0x293e4a48a178392) (w 0x1844590c2d50f99 0x2f3e4a4884e964b 0x2c9622a845b1649 0x2f3e4278a17179d)))) (q (q (q (w 0x1f9455588f10461 0x8e405381c903a6 0xd4c418884698cb 0x8c40e2856d0c46) (w 0x8e422b80a708b6 0x146c2a140a79826 0x319405386310ada 0x178c5e788531826)) (q (w 0x19ec33b884b10ae 0x213c2c489c5164a 0x10a420f845b073e 0x19c0a585b908ae) (w 0x1f945d88778814f 0xa140a781f71232 0x1e5c06686eb00fa 0x195428f84d317de))) (q (q (w 0x319455685430a92 0x109c214841f1096 0x18dc13d88390896 0x2aac3f241c5845a) (w 0x146c2a181c903a6 0x165431881c50aee 0x7162bc845708b6 0x25243f281c91555)) (q (w 0x7160e28853150a 0x9ee4278a4f10a5 0x5cc42382ad0ef1 0x143c28a84bf094e) (w 0x2782156c45508b2 0x33c3bc85751232 0x1b7c1ae88df1762 0xf141e188890e12))))))))) (q (q (q (q (q (q (q (q (w 0x285c2a185490a3e 0x1fec1c2881f0896 0x52c3018601038a 0x16e40338579155a) (w 0x134c05385951072 0x250c32a82ad1096 0x18040e287fb0c6e 0x16e40a580670c06)) (q (w 0x9ec05385951072 0x215c214841f0bc6 0x19e2dc8067109e 0x127418683ed0489) (w 0x52e2718911093e 0x109c2148a6b00cd 0x7dc24286ea80cf 0x1f94630849103ca))) (q (q (w 0x15244b783c106b6 0x7244d641c58af2 0x109c2eb8ac3038a 0x203c42780a70b72) (w 0x19e1cf87cd00ce 0x107c3cb819713ad 0x140a053c4270852 0x716271891116e2)) (q (w 0x24441b189190745 0xab6423827b8c6e 0xcd4303867710ae 0x24641d3439f9096) (w 0x212c19a89e906c6 0x178e322865e8a1f 0x143c423460380ce 0xe7e1cf860310ae)))) (q (q (q (w 0xcd41cf867b014d 0xe7e590860e814f 0x19c22d850f8cf6 0x12cc423460388aa) (w 0x246633b839e8cbf 0xe7a4d6c1f70dd5 0xe7e033845508b6 0x112c5378aa912c1)) (q (w 0x275e2258960938b 0x1c3442985e70e31 0x15441c84650b2a 0x141408a84d309aa) (w 0x275c0bb80ed0a06 0x1c36271881f0896 0x1b9405b8c2b0491 0x13c0be83730a0a))) (q (q (w 0x15e440f870d0112 0x312c4e280dd09c6 0x215c31b89e917d6 0x2a6c3f2839f0cee) (w 0x180c425884709c6 0xc1c05387790cbe 0xcec15640a7901e 0xe7e02a8779055b)) (q (w 0xc0c3cb81351359 0x1f34423883106aa 0x116c2bb86290a5e 0x115c2138429083e) (w 0x11f450083d88c07 0x312424f848f0d1a 0x211c26284e301de 0x1de456d86030c4e))))) (q (q (q (q (w 0x112c20f839f055a 0x291441c87fb103e 0x30a462d42ad89ee 0x1a3c5c08b850dfe) (w 0x1545d880df15b6 0x844104881f0896 0x1a9a1cfc9a1041a 0x127c30d847d180a)) (q (w 0x211c48884e3061a 0xab43f289a1073e 0x16544278839148a 0x84410688530b1e) (w 0x18dc40f82070412 0x1fec27b85791642 0x382156c80f014e 0x14c0678bcb0d52))) (q (q (w 0x268417e8313009a 0xe7e31b844b05c2 0x20e213dc33b04f5 0x163c2ca884f073e) (w 0x159a1cfc1070af2 0x147431086038932 0x316441c859b109e 0xb84189839f10a6)) (q (w 0x24441b7827b0fca 0x203c59086370af2 0x9ee05387fb108e 0x2c4c122802b0225) (w 0xdbc1b88bcb16fe 0x112c18983151892 0x1de45238945103e 0x15e431b82ad04f6)))) (q (q (q (w 0x29e27b80a70ff6 0x116c053891910ad 0x29e407806708aa 0x116c053850f1095) (w 0x29e407806708aa 0x1a0a13dc1eb0609 0x275c55885670426 0x14040a980b507d6)) (q (w 0x243c4db8c4b0a06 0xbcc31088e301a2 0x9ec3f28c0505de 0x19642de85bb0f9a) (w 0x203c40f844b1426 0x15f2156c6370a3a 0x76a177c65305e6 0xbd431081cf01a2))) (q (q (w 0x2fcc5d78657146e 0x207c2258c0505de 0x1f92177c4d30a3a 0x203c15682ef12ba) (w 0xa1a156c6370f66 0x274375882903be 0xbda182c759014a 0x207c2258bf3146e)) (q (w 0xccc0e28846873f 0xbb450a87fb0ca6 0x1a720e2c63705c2 0x140c2808153016a) (w 0x16ec48789b71896 0x18dc2258a130b7a 0x2eb42718b8287d7 0x1a241f584d309aa)))))) (q (q (q (q (q (w 0xbe40e786830d0a 0x4d445f80e5038a 0x147440f844b019a 0x107c21384290f2e) (w 0xfae0f68c4c838b 0x1e5c1cf81c5060a 0x25743f28c050f9a 0x109c214841f055a)) (q (w 0x18dc28e87b3101e 0x19dc4258a4510ae 0x214c41c860f0cf6 0x165c2d082db109e) (w 0x203c05387b30b3a 0x15e4033845508b6 0x71619882fe814f 0xd5a156c2110629))) (q (q (w 0x4d45fa830584fa 0xc0c0f281f70dd6 0xe420083d88a1f 0x152e248848d0a96) (w 0x152c315850f0f99 0x10a420f8797083e 0x1452287c303084e 0xad4303839502e6)) (q (w 0x214a2a5c45508b2 0x166c2c788391682 0x16a42d385bb109e 0x9f40a646078af2) (w 0x18ac18b80da8e1b 0x4d4386835706a2 0xbfc0fb81e50dd6 0x2a3c05988b48dd7)))) (q (q (q (w 0x169c14b843d0992 0x19bc4a189c30722 0x18dc1b488b10ce2 0x270a386c81f0896) (w 0x28dc17a47fb86b6 0x2fcc0e98b9f180a 0x163c2ca884f1072 0x15e4425881f0896)) (q (w 0x107430388469163 0x207c22585a30a6a 0xb451b49198472 0x74c17a82fb11c6) (w 0x24642cd884f17e6 0x207c22588b110a6 0x1fec32b84d509a6 0x143c3f2835b1096))) (q (q (w 0xbbc1cf48b1814e 0x214c41c851d180a 0x16742cb85a1109e 0x1fec1ad88b10f66) (w 0x15e428787e51096 0x1c1a177c637014e 0x112c1cfc8470c0e 0x13b2425c43d103e)) (q (w 0x181c337866d06da 0x211a276c7050b4e 0xf1c2b3860787ba 0x17b456e8545042e) (w 0x2a1c37686c90b7e 0x2c353872f0e6a 0xb8c1728a371366 0x207c22582f50c3a))))) (q (q (q (q (w 0x3343478730909f 0x6d429d88290b7e 0xa1c147862100fa 0x19b442781c905e2) (w 0x13243cb89b71896 0x107c425841b0996 0x109c052809d0852 0x15e4033881f0eb2)) (q (w 0x18dc386854b09ee 0x2961ad824f087a 0x18dc40f844b09d9 0x181c41c44ed8e4e) (w 0x1ecc10b85a10ace 0x312c33681d30bda 0x13b420d84c90b7e 0x2c39787350d92))) (q (q (w 0x187417182e5146e 0x207c05282f705f6 0x18dc38684f70af2 0x2e1ad824f087a) (w 0x37c08b802505f5 0x5cc0cc87790cbe 0x17b40bd8c46814b 0x1de441c83dd177e)) (q (w 0x288425f84bd093a 0xdb442380a50a22 0x1e5c4db8c4b0cda 0x107c20d84cb0992) (w 0x109c214845508b2 0xe7c31b835b0896 0x13dc127843d0016 0x207c22587fb05de)))) (q (q (q (w 0x1f34053850f0fca 0x16434a868c8017 0x19140338662814b 0x2e0058857014f) (w 0x1f34177c2d50cf9 0x13b607e8326873f 0x183430480a705dd 0x2c033845508b6)) (q (w 0x5cc28842ef8f9a 0x143e22a8459072a 0x107c3cb81990a21 0x109c214845508b2) (w 0x3182177c2ef097e 0x1e5c17f83470dd6 0x10a420f835b0fca 0xbbc0538857084e))) (q (q (w 0xb44304867b101e 0x115422d800b0c1a 0xf742f6441f80ce 0x211c41c866d093a) (w 0x12f420d84cb0992 0x1c8c39d84f709ae 0x2b7421e8a8f0d22 0x270c1ca8aed1286)) (q (w 0xad4225841f0a1e 0x19ec40782ef0ef2 0x29c42b86090c6e 0x2c30682d10f66) (w 0x107e033845508b6 0x2344201803300e1 0x107c25384bb1072 0x183422b809d05a2))))))) (q (q (q (q (q (q (w 0x19c22a845b0016 0xe7c3e682ef0ef2 0x19c00586090c1a 0x2e053845b08aa) (w 0x8c2033c0e50945 0x14840dd409d8386 0x8c624283bc814f 0x198a177c1e903fa)) (q (w 0x2e8c10d439f8c8a 0x109e0cb83a2883f 0xb641904429866a 0x115635680e28897) (w 0x6c434344578d12 0x116e05683fa88b3 0x143e06e80df0d1d 0x198a1afc6df06bd))) (q (q (w 0x10d4282454b9576 0x174c3eb46078a06 0xf041fd465f9576 0x14b43238c208d0f) (w 0x30c06482608d2b 0x97401984928193 0xf0424946eb83da 0x1e841ad878c8e1b)) (q (w 0x1cc61ea84928e4f 0x20123acc8fd0f85 0xd6c40b47799496 0x174c49747b390d6) (w 0x2c44047cd8a4e 0x2a600580a88fcb 0x24ca3fdc00b11b9 0x2c47b480f8016)))) (q (q (q (w 0x20a6005894a903f 0x283241cc00b11ad 0x2c48048478016 0x213e00588d89097) (w 0xb0a429c00b139d 0x2c00e42c38016 0x215e0058922803b 0x266a440c00b14a5)) (q (w 0x2c52848b18016 0x235e0058a4891a3 0x4a00dc00b0035 0x2c16440138016) (w 0x236600589508593 0x2e3a46ec00b1671 0x2c5d248f78016 0x5ae005816a9203))) (q (q (w 0xca2483c00b120d 0x2c5eb43298016 0xa0e00582829233 0x317a491c00b14ad) (w 0x2c06049338016 0x209600588248183 0x233a4a2c00b18b9 0x2c50748cf8016)) (q (w 0x46e005811a9297 0x2432146c00b0519 0xf5c39e400b8016 0x25464f587a2921b) (w 0xd524cdc4831511 0xd8c19049ad85b2 0xa545b449c5840e 0x275e0ad8114939f))))) (q (q (q (q (w 0x12424f0c5c5157d 0x7438e4a0187ae 0x283e0728114941b 0xbda2a5c5350a95) (w 0x8b44594a1586b6 0xf4c2ef8556942f 0x74009873e9443 0x226c3ea4a458036)) (q (w 0x6c00e83b8948f 0xf5c1e9842f1493 0x293e23285009497 0x20fa528c01303fd) (w 0x7a529c58d0b12 0x295e00d8013003a 0x4c00d801d0e81 0x2aae3248a4a9553))) (q (q (w 0x5340b280bb0359 0x292c2a94abf8292 0x2c8611180a88aa7 0x295a592c43907e5) (w 0x149c3174b398272 0x12341fe849096e3 0x2e1602283f687fb 0x2ffa441c8830f15)) (q (w 0x5ae199816b0082 0x2e3e00a800d0e7d 0x15be2bb87f50add 0x1dba3fac9b5101d) (w 0x169c57d48ff91fe 0xcdc11383269747 0x2f2e0ca812e974b 0x2f2a5e7c06b0151)))) (q (q (q (w 0x1740974bd780d6 0x304e51d8a4a80bb 0x15ca47ac21f11e9 0x6540654c21845a) (w 0x30a6164887e8197 0x4c00d801d0e6d 0x31360ca80a8988f 0x2e1a62ec01b0ee5)) (q (w 0x63c0544b878b2e 0x7ec2aa4c5f8342 0x89c1944c6187ae 0x183422e83f28653) (w 0x7462e4c658782 0x1a46144c5d8026 0x285e00c8a1698cf 0x101e0188039080d))) (q (q (w 0x20e2610c52f1841 0x65441c4c698246 0x53c637c12318db 0x8bc1bf832a98e3) (w 0x24c40544c738c62 0x3f44934c7598e6 0x31de09a8144924f 0x31b263cc483183d)) (q (w 0x1c0c3364c6d823a 0x47c6144c7b9896 0x5e42814c7d82de 0x1fe03f814e98ff) (w 0x320632186410026 0x320e3d2835b0f79 0x29aa47ec8fd0f7d 0x198c09c8a6b8b8a)))))) (q (q (q (q (q (w 0x19140918c858292 0x321c6368c84990f 0x198a636c6450c62 0x4e44044c858bae) (w 0x198c2e285d51512 0x150a279c64509e6 0x2aec52989eb173e 0x198c2dc85d70b9e)) (q (w 0x292c22283d89013 0x19043218c81132e 0x4746344997829e 0x1f1c03e89b5029e) (w 0x23f41ad89271266 0x169c63d49338c62 0x31a626984d513d7 0x270c12784e31612))) (q (q (w 0x1f5c3e287cf0c6e 0x1d04418832a9903 0xfc00680410ec6 0xee41ea80129063) (w 0x18ac32386490922 0x248c4da8831101e 0x24cc6408831924e 0x24ce63686310ab2)) (q (w 0x250a640c83111f9 0x32044e18c8998d2 0x18dc3f384e31612 0x156449987dd0fde) (w 0x1e1a499cc6d0c62 0x24cc636c645190a 0x13542d387029917 0x1e645848c8d89a6)))) (q (q (q (w 0x1e8431b89c3049e 0x1e142ac8aed0f1e 0x24cc64587890e4e 0xecc5f688229267) (w 0x5400687409917 0x113c53d4c8f901e 0x3d406982f694f7 0xdb459a4b5996b2)) (q (w 0x93c6468bea966b 0x32362718aed1386 0x321237ec6fd0d91 0x324e3e88c918c8a) (w 0x325e1ad8c9590ca 0x218264cc6451011 0x7240e983c11416 0x14c05a824907f6))) (q (q (w 0x2a3c2dc81850572 0x32644328637049e 0x2bb441e858d1092 0x7240e989c09933) (w 0x8403e8a3705ea 0x1f445438923003e 0xe541c882b50572 0x212408389271932)) (q (w 0x325c3cd87b7104e 0x129c49987e90982 0x198c09c89e09267 0x1d624e0c6450292) (w 0x204c31889c11062 0x20542938576992f 0x92412381d3040e 0x31ba64cc0b300a6))))) (q (q (q (q (w 0x325e3188c97023a 0x1cec26c841b0bd9 0x325c3ed47238e46 0x325e499878d1266) (w 0xbd424f80cf1855 0x186430b86bb05ee 0x22e0458c4b0306 0x2fac40a865f1415)) (q (w 0x17940e481d30782 0x118c64c824907f6 0x27ca0c1c0b300a6 0x2e44547408b8116) (w 0x20340c1808b02a2 0x22e2c684e3100e 0x18d431b88091031 0x7440e586a68307))) (q (q (w 0x187c23e82f705ea 0x18dc31f84d88d77 0x1ad438a86a11896 0x2442404cb590d62) (w 0x127c404815b0306 0x181c28284630d76 0x202c271808b0a06 0x41c26083e51022)) (q (w 0x201c4068631060e 0x204c3d487db094e 0x31f2045cc971266 0x89c318832717ce) (w 0x2442045c08b066e 0x60e11386311316 0x60c30b89d3064d 0x138c499c2270c62)))) (q (q (q (w 0x138c42f49d39022 0x19bc33986371417 0x22e0e2808a9723 0x31f63a081f70f9d) (w 0x325e0f481fd0f21 0x8ca158c2b10add 0x8ce1958353054e 0x70e19581c306a5)) (q (w 0x1fe394807f14c5 0x2a0a5e7c03d179d 0xe4c30385050572 0x326e3118c849933) (w 0x1fe0a4813900fd 0x326415b83dd0e05 0x326622783930c0e 0x52403f81390039))) (q (q (w 0x18f431f8c9902e6 0x138c4888bed0ce6 0x298a03fcc8b0f9e 0x1fc1b183550272) (w 0x198c2eb8b970b8a 0x321203fc645124e 0x130464d8c6f132e 0x31be253807e932f)) (q (w 0x1e4a64ec9970f46 0x32863cf8c9f87ba 0x32746364ca397da 0x70e0e18232993b) (w 0x1f42119c15b1705 0x265e64e879b132e 0x265c07f8c6f09e5 0x19143fa4c6f98da)))))))) (q (q (q (q (q (q (q (w 0x31bc3cd87d10feb 0x5124cbc997007e 0x2d6c1f94c6f8312 0x124448883c102b6) (w 0x179c2f584790c2e 0x128c26e849d18b6 0x130440583dd1772 0x201c406881109c6)) (q (w 0x129c04588170b06 0x265e4cb88130f52 0x1f2427186bb1711 0x138c24e4b5b8f9e) (w 0x32761d983b51046 0x2d6e47e87d516b6 0x1aec45a83890c0d 0x316c2f385eb06da))) (q (q (w 0x2ee45f684dd093a 0x217c42184e307ba 0x2c41244ca5993a 0x22d40e982b9194f) (w 0x32a65f585e7083a 0x34655c623101d 0x248c3a08831136a 0x134c65484e3124e)) (q (w 0x270c5768b3509aa 0x41c652835b049e 0x1ecc6464ca5993a 0x2d6c652885d10d6) (w 0x129c04584c1193a 0x2ee441b4b5b820e 0x114c42888451773 0x265c26088a516b6)))) (q (q (q (w 0x1acc5ac4b5b8116 0x179c2518c8d96ea 0x1ebc2718b0907ba 0x2cd431b84c10f6a) (w 0x1ec43d58c830f7a 0xc1c0838b5b0f76 0x2d6e4cb808b094e 0x2a1a652c3890a05)) (q (w 0x316c251847d16ae 0x13043f083dd093a 0x1f9c27189e906da 0x1fb43d287ef0b06) (w 0xc1c0838b5b0fc6 0x2d5e4cb808b094e 0x13542698ca90f3d 0x2cd43d089c31286))) (q (q (w 0x21425adc4e315da 0x1e645ad84531772 0x129c26088a5193a 0x2d5c3c487270f0a) (w 0x6125abc9970116 0x2d6e1c783910572 0x1f431180e518e1 0xf7400f880f0942)) (q (w 0x130441e8927136a 0x1f4414688590d76 0x218c3ae8827020e 0x1e6c253835b0f6e) (w 0x22c5ab87e910ca 0x2d44f94b57932e 0x312c2818501151e 0xdcc119880a9773))))) (q (q (q (q (w 0x134c38c86e30982 0x312c5dc85e709aa 0x204427189e91612 0x20342538307020e) (w 0x206431b8817100e 0x22c4cb8b571026 0x1b8e1538c0c8467 0x8ca191c3530646)) (q (w 0x13ec1c84233838a 0x18543338564932f 0x2d5e322854a8ccf 0x17ac5eacbd50579) (w 0xe4c303863d0c7e 0x1e3c3ca86710ce6 0x2c841904c0d89c6 0x6540924b2193fe))) (q (q (w 0x32b65fe80a898e3 0x3132657c9b70f41 0x1a46384c4d8312 0x18143008bd098e3) (w 0x198448986630152 0x20b25e8c90b0c8a 0xf741fb482d877a 0x32ce1ee8bec9963)) (q (w 0x2f4619b8c7117a1 0x32cc3a04cb58466 0x2a41c088db0e3a 0x242c01e806300d2) (w 0x2dc5ea4cb3866e 0x5cc1c985050c0e 0x114c2f58cb3024a 0x19c4339863d0c7e)))) (q (q (q (w 0x2f5664e83370472 0x15e402b8cb108c9 0x1a6c13186930e16 0x32ce11c80ab018a) (w 0x1e6465987df0355 0x181c24883c10072 0x4940b98a970a0a 0x189c39e802100c6)) (q (w 0xdb41b588db064a 0xcdc0838bd506c6 0x30343cc4cb38c8a 0x119407a8b82981b) (w 0x1a4454387110d66 0x30341b6836b0f32 0x2a5c05585050c0e 0x234407d81730152))) (q (q (w 0xc1c0838015019a 0x242c65980fb8472 0x8cc65a84a7066e 0x32cc5e8879e9967) (w 0x1e625e8c2330116 0x2f4465a8cb389c6 0x4c4664bd18982 0x171430286010272)) (q (w 0x198c0a485d70baa 0x181632286610a96 0x32863cc8ca10945 0x130425386051966) (w 0x2f44072811d023e 0x2f4611983370116 0xcdc63889131641 0x2a44db8762996b)))))) (q (q (q (q (q (w 0x242c65a83630702 0x2a1a65bc33718e2 0x2a5c2828395016e 0x1cf4031812502e6) (w 0xcdc5ea836311b6 0x1c9c59a8b590d66 0xc1c083878901f6 0x32843cf83371216)) (q (w 0xd8c65a4b59996e 0xd6c4e184fb0722 0x138c659885f0fce 0x8cc04584a716b2) (w 0x6045fb4bd597a2 0x135426985e7116a 0x270c5f58bdf166a 0x217c41d863706b6))) (q (q (w 0x1aac5e94bf7908a 0xd6c5ba82f505ee 0xf7433688430bce 0x187c30b847d089e) (w 0x32745fb849f0946 0x270c6448bea97a7 0x2f4c43587b30c6e 0x2e0c3f34bd3993a)) (q (w 0x2f4e5e987ed0fc2 0x2fde27384511109 0x2ac4258cab0f9d 0xe445ef836317ee) (w 0x270c27d8799072a 0x21743f3863706b6 0xfc5e984e310be 0x2f442608bd501ca)))) (q (q (q (w 0x8e404584a7020e 0xe040544bd18466 0xcdc638890b196a 0x4940c480a897ab) (w 0x18325fbc06318e2 0x32c46684730b9e 0x2fdc48982c90152 0x179440c890b0b42)) (q (w 0x1d3c19b8673136e 0x2f5411940cb80de 0x159a466cbd10e9e 0x185c30d8671138a) (w 0x23343c64913893a 0x2e0c40548cd97a2 0x233407288110982 0x2f440458817094e))) (q (q (w 0x23342718810919b 0xcdc17f48cd97a2 0x23360e288cc938b 0x85a5c1c75d17a9) (w 0x236a5e8c6830d8a 0x2d741904bd58702 0x1e6a5aec3630cd6 0x18144324c899706)) (q (w 0x72417a835b0f36 0x159c10382c904b2 0xf74250861f0c36 0x129c3ae883d0b02) (w 0x130442c88130fd2 0x39407f811d023e 0x218c11983371912 0x8cc4e288cd0116))))) (q (q (q (q (w 0x47e11182588117 0x212a01dc1ed0075 0x98c18e840708e6 0x1bc19b82c904c2) (w 0xb3c054423381fe 0x98e0ef82590582 0x1282302c1b10acd 0x207a466c47d019e)) (q (w 0xa346474c89976a 0x323e0ca87cf0c8a 0x13f633884fd0721 0x21a655c6450385) (w 0x53c03587410506 0x124c09383d10796 0x12ac6478873124e 0x32a2035c08b00fe))) (q (q (w 0x195c271843d09a6 0x1f2c3e786371386 0x2cd457685830fae 0x323e47e8283993a) (w 0x22c6478c031061 0x32ce1e88bc0991f 0x1f3c49389230e82 0x1ac64784ab10e6)) (q (w 0x49a035c3310ab2 0x18f431f8c9902e6 0x24445f68673179e 0x15641b183811946) (w 0x326c6554bcf89c6 0x22c3cc8c9d179e 0x326e32289210ab2 0x326c655c4ab0f31)))) (q (q (q (w 0x32a264dc06b0f0e 0x134c3cc84e30956 0x18dc32b89c3087a 0x2cd43c787950f42) (w 0x1ac64d872715da 0x16cc554406b8b06 0x124c1e586631937 0x4e403f84ab10e6)) (q (w 0x22c322835506a6 0xa0e41882829953 0x12ac65ac8310f9d 0xcc46548c810506) (w 0x32a623c848c8507 0x32e62718cb7893e 0x32ac65dc0e50f32 0x1ac18b831b0506))) (q (q (w 0x110c4cd406b8116 0x124c331848d0b8a 0x2dc28242838c8a 0x22d40c083950637) (w 0x2f7c5f58b350bce 0x12ac4e184d509a6 0x1ed44cdc63709c6 0x22c14187bd1906)) (q (w 0x1ac3d587b10662 0x12ac03f878880d7 0xcc403587a50fce 0x1d14006880e997b) (w 0xa344da892714aa 0x1f9c4cd88fd0f12 0x15640458cbd0fde 0xcc403587e30fba))))))) (q (q (q (q (q (q (w 0x32f621d8baa80d7 0x205260cc59b1831 0x198c2a585b9150a 0xcc465fc7db0c8a) (w 0x1192660c06b0f52 0x56c28284a307ba 0x1b9c1b98089151e 0x134c340868b0e16)) (q (w 0x312c5dc85e709aa 0x138c25589e91612 0x203418381071022 0x1b9e40c8637100e) (w 0x198a035c06b1982 0x2f3c5264cc194aa 0x19143c389211976 0x22c03f8799193a))) (q (q (w 0x16e45b24bcf80d6 0x152c33183c110b6 0x1f9c65dc6450926 0x22c2c18bcf0956) (w 0x22c141806b05fe 0x330e64787e6979f 0x1f8c4cd8c031901 0x32746618c8f0fde)) (q (w 0x29544074c818116 0x13f41b187cf13fe 0x1f9c5eb863706b6 0x3204255887310be) (w 0x1e544cd44fd8116 0x1e643c487270f42 0xbfc27e8cab193a 0x1ec4641899a89fb)))) (q (q (q (w 0x1ed417f87bd0f56 0x13f60358bcf09fa 0x2f3e1e7859b0805 0x1b9c27e8cbf0f51) (w 0x1ae03582ff09fa 0xa2a27ec75d0fe9 0x53c1a7834d0236 0x192452b8083029a)) (q (w 0x26d440786230c8e 0x46e3ae824f0b72 0x1f4408d84fd10c9 0x7143f446e78f36) (w 0x1ae03588130dce 0x32ec2c4854b10b5 0x4cc63746e78c8a 0x31be5cf85448feb))) (q (q (w 0x1b9c42e86311969 0x1e643f3806b0116 0x1fe255807e8dcf 0x1aec2d38c8d093d) (w 0x93c5f58b350d77 0x21ac3d98c818c6e 0x327427188510fda 0x1aec5f54c8d8956)) (q (w 0x1f5c3e58637049e 0x2cd42558c9d09c6 0x1aee183810711fa 0x93c5f58c691385) (w 0x18c44184c698c6e 0x41c1838c8d0d76 0x1aec41887be8d77 0x41c03f8c8d0c62))))) (q (q (q (q (w 0x1fe373806b060e 0x31b43938c810f41 0x327403f87890f2a 0x41c37384e30956) (w 0xa0a03fc1c5060e 0x31a235dc07f0116 0x138c35d87bd1906 0x1eac03587a50f6a)) (q (w 0x91a03fc1c500fe 0x18045ca46bb8162 0x2a42418a65045e 0x198424681950886) (w 0x124c4e086631262 0x1b9e318874f0c8a 0x22c37388310f85 0x1b9e3c688170c62))) (q (q (w 0x1b9a418c5d71981 0x1f42035c07f00d6 0x1fe035879b09fa 0x1f4227ec8310fa1) (w 0x1fc432879b0236 0x71403588130fd2 0x1fe23c849c80d7 0x16041ee80671225)) (q (w 0x46e07e812a80cf 0x19144988bd70151 0xd8c65146e797fa 0x21cc65080e5064a) (w 0x244e3cc833709c6 0x24c405480691795 0x2f9c19b8bfd0c8a 0x244c03583370116)))) (q (q (q (w 0xcdc373491380d6 0x244c19b8be70116 0xd8c60646e780d6 0x20e419281730156) (w 0x24144704bcb825a 0x1684164823311c3 0x2ff45e580fb01fe 0xcdc11c879909c6)) (q (w 0xf9c3cf8cab00de 0xcdc48986e717ce 0x123207dc08b00d6 0x3ee07d86270116) (w 0x1bc1e7859f0811 0x1b9e19b812a8467 0x1684164806511c1 0x5bc63348e180de))) (q (q (w 0x89c31883370016 0x3ec19b863117ce 0xcdc49940fb80d6 0xe42489c4e300d6) (w 0x12ac48949339316 0xac629782b09227 0x23b2489c9130f31 0x89c318859314c2)) (q (w 0x127c30b818291db 0x39465b418389c6 0x32a4c5c06f0dce 0x6540c48b2106c6) (w 0x19c405806f025a 0x32e19b84e30956 0x12ac033898b1015 0x205c408833709c6)))))) (q (q (q (q (q (w 0x274a4c5c06b0116 0x262c4e9c8110956 0x3ee035833701f6 0xcdc0948c711071) (w 0x4bc0ca8cac9073 0x262e41c80ff066e 0x3fc4c580691959 0xcdc0458be71072)) (q (w 0x262e0458c0300d6 0x141430380ab1329 0x113c09781730356 0x3fc65084a307d2) (w 0xdb419b86e701ca 0x1e642718caf06d6 0x2d640728bd28357 0x1e6427181ab00de))) (q (q (w 0x22c4c58cab020e 0x15ba0d5c0fb00d6 0x13ec4848beb0bca 0x1f9c1ad89c31266) (w 0x60c113863110be 0x21cc5eb8cac8307 0x20e407280ff0306 0x2f9c4898631066e)) (q (w 0xcdc04581ab0c62 0x202a07dc0fb00d6 0x19c07e80ff11c2 0x204427184ab0196) (w 0x1ac19b808b07ce 0x274c3c688170e9e 0x32e035833701f6 0x3ee065808b09f9)))) (q (q (q (w 0x4b65ae894f0259 0x2d2c3358b310721 0xf742c0812d01ca 0x16041ee8b8500ce) (w 0x4b4470883c825b 0x124c07e80ff0782 0xcdc5c1885907ce 0x1e6c1ad88630eba)) (q (w 0x4b6409806b0116 0x1bc08d8ba711c1 0x1d7419b83e710e6 0x22c07d8865025a) (w 0x3ee06587e900d6 0x25f208dc631064d 0x3fc00f80a90562 0x18c034811b01fa))) (q (q (w 0x89c318875d066e 0x46c3ae89008237 0x1ac04580cb01f6 0x123a035c06b138a) (w 0xfc0f08be90772 0x22e09583011816 0xc040f082310919 0x2d4a065c063007a)) (q (w 0xbd417d82e305ca 0xb8c17286a681f7 0xac0d886a68237 0x1a8415c8aa2825b) (w 0x3dc35886b51626 0x114c2f583b309ce 0x21ec2b382e91272 0x84444c82ad10fa))))) (q (q (q (w 0x6ae64b83028307 0x60e2c183690305 0x4d4593862b01b5 0x188433485648463) (w 0x13f65a885448563 0x2c2a2b7c6710c2a 0x299a35ac5450c2a 0x19cc31e86e788a6)) (q (w 0x81c2b848399616 0x7dc18148e18bca 0x51431583049203 0xc6a0a2c13501b6) (w 0x17742f143058166 0xab443d89f08637 0x17761088583184a 0x2c122f1c0b50309))) (w 0x244e2b9856d037a 0x1522499c1390291 0x51400f494f887a 0x262e0c0883892fb)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,74355727132370471042023558),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(29,7231902892548949082245),(46,7969822190145161535621),(50,1044945627757355141),(51,55617339674526364304334921),(53,123158188712089),(54,70125113957525223174865041),(56,756688309946753156),(57,900803498022609028),(58,900812294115631236),(60,62871706564247692854304901),(63,950311204327972934),(66,108312365498509),(69,65288783476253552104587400),(74,1824000733125787664),(78,819750801170038951),(82,193140408490507962174721302532),(83,3726467505962992566307),(84,95668115996806),(88,436900846807162889),(95,900812295256481924),(96,7969853724688536248454),(100,8560230603689764896913),(101,7969822201691107434633),(125,2545947952736230473752),(129,86871620378770),(130,100066162565266),(141,2435208936549068742660),(143,55617340003333672759754888),(150,2435145878457704161298),(158,120409476751519),(162,6383316631413488533651),(165,166075076988974809374762987416734709129252),(175,119687235224578136406892576),(181,1107991623487529117),(183,1107986675685179551),(193,31133418910772306674786328),(194,29017097570010325697363984),(195,29017097651082266016989200),(213,1031429879932010560),(225,75566940559930968700682390),(226,12282405017),(237,170159296342070071981092684342297813467140),(280,104464141959315),(281,8449581673792694198425),(282,1035927981531660455),(283,1035927981531652258),(285,2398355985748178935849),(295,68726725025845),(296,247725469846380563),(305,455614226734465457947457683590),(313,137454725636271),(317,106115020202153),(321,139102717804584),(326,126455448363165),(342,463904850170945558),(344,31435871780657390397308966),(353,7121267466302190198918),(356,97318121750662),(364,10403119255),(375,1031440325292630150),(382,3837377660033761067016),(386,436900846807425041),(397,140754468774061),(401,75566940559930968767914152),(404,609136321915757308587025834118),(428,75566497657920417745354906),(431,224858449903677),(449,76168968148188647481917488),(463,2072812),(471,89070240825411),(476,887298196832829572),(477,109412279795844),(478,950348591616016516),(479,1022406185653944452),(483,1459208065542299652),(484,1459221259950268420),(486,125909249663177),(492,1026932878649892996),(495,179226167279687),(496,179227241021511),(497,179227241136199),(498,1638599),(499,1884359),(501,8707655931444424056965),(510,14094508231),(514,65289410742128095838478472),(515,8560226109437932511365),(526,32947139744651717431099458),(527,252563344060155608334577418256),(528,923326993851793540),(531,7121298997547969519769),(532,7121298996998213705881),(533,986377389238960260),(535,128657491853447),(549,7010591510957521068184),(554,1801468439659954180),(555,2435204423603391184900),(556,1582191371074101901519837234069508),(557,31435318297265438351171601),(562,1513254010118275088),(563,1513262256791060496),(571,1008921229187940496),(576,1787978535861379090),(622,436899197540294726),(624,3579082731499056005151),(630,9076626847212990832787),(632,15034212570),(633,9335061399983145328680),(634,14967062686),(638,815208713937502276),(647,15089733919009159716885),(665,1053968771944571042),(677,16980590821),(678,1139548160047857829),(681,8634121187518869880996),(695,6678189784575750209598),(696,1071984270166769830),(698,34088551882774),(702,486445391383437348),(740,16980467941),(750,463918594536169513),(753,29017208394597103057485848),(758,1648378493627318318),(762,131407344877742),(769,31435871780660140518457367),(770,3837386691973973581859),(771,436900846807654432),(815,130307496837220),(819,553999935684206630),(831,30225580640747787370250244),(832,14352044320389790793794),(833,1769950939722170372),(834,1787965338231652356),(835,7268485587786690797576),(836,1805979736741134340),(837,14794766178158820032578),(838,1783468336479453200),(839,1842008533760098308),(840,1842015131635269648),(842,15772475565),(843,3350793),(845,1751943139087859728),(846,1765453937969971216),(847,1769964137351897106),(848,1805986334616305680),(849,1801489334743490578),(850,18278994567686642974711633671136460816),(851,2435123353312540377092),(852,3219733),(853,3252501),(855,3350805),(857,3252503),(858,31435797975659000602484772),(859,3350807),(860,9076667383459068715158),(861,257520848090868980952139612177),(863,3252517),(864,3285285),(865,3350821),(867,3252519),(869,3350823),(870,3219755),(873,1819489437118480400),(874,3350833),(876,3219773),(879,3350845),(880,3187007),(881,126455314186407),(883,4095654622002202001424),(884,3350847),(885,70125667323816988175024261),(887,3219781),(888,3252549),(889,3285317),(891,3187015),(893,3252551),(894,2679079),(896,95118494507153),(897,33551602663466231138893870),(898,14610298737421724516418),(899,32040076413534073967444034),(900,15053020595190753755202),(902,1769541),(903,2760999),(905,1837518131762454546),(906,3219805),(907,3219821),(908,14499618272979467206722),(910,900808995714924616),(913,123315008893178095761719342),(914,14462679751585358856222),(915,1135012669683114037),(916,94568872820868),(918,756693807639068712),(920,14497194117),(923,1026909785281298532),(926,89070912028804),(927,1035916984536039526),(928,89070240825430),(930,810737003167514676),(937,126456052408487),(940,1135012670756855861),(953,729666712316706840),(956,9298023804337721360437),(968,864780198695960640),(971,128657491853468),(982,819744202422255670),(985,9298194946623871098933),(995,1134996176338190460),(998,1044962122512539821),(1007,16778535071),(1010,1013405584475791494),(1018,87421711753356),(1021,106115691053190),(1028,127961623819939996015932811307763661725712),(1031,9224196290704877682822),(1038,140754468470848),(1039,1125988427864604806),(1040,8043699256026075586624),(1042,65893098789592479042961548),(1044,106114751643782),(1046,89070240841860),(1048,16980312237),(1050,1026913084486623269),(1052,252568180169334502863822635024),(1059,97318390186118),(1061,74355948493299354684227718),(1063,105015240040582),(1065,869299743725060230),(1067,7121240444705097097350),(1078,123157516853302),(1079,125908578615497),(1080,15033630809),(1081,15034024025),(1082,13422567513),(1083,3468384250457521315862),(1084,3579064714899979952159),(1085,54429986775078),(1086,4058752127206357917737),(1087,8523224525002375504008),(1088,824253850907336857),(1089,12953501750),(1090,2877912777171883245584),(1091,97311141642300),(1092,262470492037476332791580999684),(1093,32989040254996),(1094,1026915284316102803),(1095,8707655931444088512657),(1096,436884902144081945),(1097,454896551270432809),(1098,8560118005452541993105),(1099,127008962420909),(1100,463904850171019305),(1101,1153027620231028896),(1102,31435871735624143372337174),(1103,1049448671051579432),(1104,4058752127205888016406),(1105,193140408490553001469529890820),(1106,126457260343401),(1107,1769619),(1108,13423018073),(1109,4058752127208773836841),(1110,9224371956382669725855),(1111,436899747296108576),(1112,869292046472691846),(1113,9076626847212990824594),(1114,262470492037476332792386404368),(1115,833265447134036008),(1116,7416419880578258722952),(1117,1049449226176331828),(1118,8412440461270913384512),(1119,10335994003),(1120,15235481796),(1121,8560302678878136615048),(1122,833258850064269364),(1123,11879653440),(1124,8412490010766983078020),(1125,1794264),(1126,396364600662204435),(1127,869292046204256390),(1128,824251651280019603),(1129,8560158545546373832840),(1130,869295345141883030),(1131,981896881704902803),(1132,8523265057397478129798),(1133,7010591510957722460310),(1134,140754468798693),(1135,30240126828564),(1136,1044962120431427623),(1137,56631627382820),(1138,8560077475255120322696),(1139,1044961022799585444),(1140,16577446042),(1141,855785096552333462),(1142,69823915515782244624121992),(1143,68726859243575),(1144,12148121763),(1145,1062977070912282820),(1146,70126146975197199200444552),(1147,869290396399935622),(1148,16778477631),(1149,1031425481348817032),(1150,1135006073687121981),(1151,9298023787845046935576),(1152,12148121733),(1153,1107991623554752662),(1154,8560118009301034098824),(1155,140754468774052),(1156,1859800),(1157,828762948495548566),(1158,1031432627436093586),(1159,2474716445462788333843278983217156),(1160,67076719566910),(1161,609136625549358428175966994597),(1162,61662338067812389898903687),(1163,8302007697010741919880),(1164,58337681387912967446831238),(1165,1139541010738348096),(1166,869299194036560032),(1167,8191210140627843129494),(1168,137451235827885),(1169,11611168925),(1170,12148121769),(1171,100615851286675),(1172,1044961020786090148),(1173,1044961020786090153),(1174,1044961021121634473),(1175,1062977070778040521),(1176,137451235696797),(1177,14698152093),(1178,68725651243059),(1179,553999935549767716),(1180,6308741171),(1181,3837319124235667931153),(1182,499958389490360388),(1183,10846928735012479344649),(1184,35738288791561),(1185,8389492796),(1186,1067479020399337635),(1187,212945636025510547506212257796),(1188,59380540940324),(1189,7563944286425543966854),(1190,129208187396292),(1191,3837377682026409787428),(1192,1026915284315185189),(1193,1108014716520554694),(1194,140754468946149),(1195,1044961022799323269),(1196,127008962584740),(1197,1794244),(1198,12953493673),(1199,1004400035360940166),(1200,23576414949483170154922000),(1201,106115020128409),(1202,137451906982042),(1203,3800358072196287201288),(1204,855777398158975122),(1205,74355948493299905312555154),(1206,3800484172986323378212),(1207,4612172464368527048740),(1208,554002134774620196),(1209,328785314464317460),(1210,3800421132488084480041),(1211,8707786537483153735837),(1212,752158319288533062),(1213,1031448573240516771),(1214,4543688128345734441384896845873248),(1215,9445795929614049476777),(1216,455615133428830169469295992983),(1217,9445872489157910306969),(1218,8707903660214080315556),(1219,90713266470932),(1220,3246955742287815188500),(1221,2069045968352246863942734462591006),(1222,29319956425911907836411924),(1223,129757876101284),(1224,15369412781),(1225,9076838520244976148649),(1227,3579096243395906486332),(1228,495453140528439366),(1229,309516143240260351778647187516),(1230,463926292795432998),(1231,391847256133091353),(1232,454893802491289620),(1233,1582191373794443236556237485244420),(1234,1605779),(1235,31435650374687562276151304),(1236,16577659076),(1237,30240126844950),(1238,137451705401495),(1239,123158725689496),(1240,1125993369022382118),(1241,1751936541212688388),(1242,95118293147793),(1243,8389378110),(1244,10738704531),(1245,127005204226211),(1246,792728653515743372),(1247,131407009308846),(1248,1139516269579706432),(1249,8389361724),(1251,129208187396260),(1252,129207985578148),(1253,32989040255012),(1254,109962438172777),(1255,106179065888238400011368860220565504524292),(1256,40877493286889463046032985057843683336),(1258,16040017982),(1259,3246910701343672049672),(1260,1153027619761160345),(1261,99513050914917),(1262,1783485382936789068),(1263,454896551404675113),(1264,1139541012483932224),(1265,12818817118),(1266,34088551882790),(1267,463904850171043881),(1268,68725987008574),(1269,302090921298976719948745375810),(1270,7416460407477615337608),(1271,477902285856014068528362815640),(1273,23576414872910430543740944),(1274,29620711947609596695445539),(1275,32040039493016631397171216),(1276,633883637500336694137533497496),(1277,15772139693),(1278,1071986469458567338),(1279,104465954168967),(1280,15369650309),(1281,828762947421708441),(1282,923333592666693794),(1283,15906726078),(1284,137451705573539),(1285,138546787393631),(1286,70730204146716229030150216),(1287,680091924392255496),(1288,3984965149811403948052),(1289,8389492828),(1290,562985691106394132),(1291,9076838516946373992600),(1292,1031417784297619619),(1293,1076417492459208742),(1294,3837386668332527419400),(1295,1013431975909269664),(1296,1044961021390069924),(1297,1013416030641586239),(1298,71939609518613187676946601),(1299,391843407506751513),(1300,14647012065089696374804),(1301,3468384250458863493145),(1302,495453140528439334),(1303,14698250387),(1304,15906521293),(1305,14094540941),(1306,945868633502228650),(1307,1787965339506991108),(1308,120409476751517),(1309,1126035162545299666),(1310,123158725328985),(1311,77682191642742458437296268),(1312,122060489244826),(1313,729666712316706905),(1314,1053968771273293926),(1315,9445768899769209716838),(1316,8634058123378244501636),(1317,128658230165701),(1318,57430765657768411845165206),(1319,831925026319303464896424378384),(1320,579421832369809290518511001762),(1321,125357748199465),(1322,2056408),(1323,1053965472738410592),(1324,12215083159),(1325,1026943871617933408),(1326,1582191375910395534341555578077188),(1327,864726316518416407),(1328,74357461333478982599090322),(1329,128657491853484),(1330,1053962173263904832),(1332,1053962173263806516),(1333,16980484314),(1334,3837107435809445978117),(1335,3579064689608527872017),(1336,32040113316021723254341648),(1337,17181941869),(1338,17181941933),(1339,463926291855884326),(1340,463926291654434857),(1341,3763460089245669244944),(1342,32040113316024472503337006),(1343,887266307975430180),(1344,106114617524378),(1345,262470492148165809933201719312),(1346,486445391383273513),(1347,1783468337754791952),(1348,1053962173263708200),(1349,8187830322),(1350,999503),(1351,8187551775),(1352,292768063391211537),(1353,141304223498319),(1354,3837233542096906035205),(1355,53332220174368),(1356,9224480011433349791876),(1357,12953510069),(1358,468430990793293859),(1359,3837251552646923583513),(1360,1008905833407086688),(1361,468400752277372933),(1362,3246919713490326421521),(1363,3246910701343672049684),(1364,128657491853398),(1365,138004414636229),(1366,486445941138989091),(1367,3984965149811403989012),(1368,1765453939111026704),(1369,1139541012483833908),(1370,436884902009765913),(1371,2097405),(1372,139104126992484),(1373,16980484196),(1374,1153045214564786336),(1375,8265006122472333050007),(1376,1062975421308764229),(1377,1135037412856406140),(1378,8707800064226498027677),(1379,468400752277348360),(1380,3837377657284981891077),(1381,1062975419295498403),(1382,119686534126683053747322905),(1383,30225580694790982898696196),(1384,564532698138107373520033136656),(1385,51987721358538431929761808),(1386,31433584114150981452881941),(1387,53332488683599),(1388,31435318297265438485454873),(1389,3579064697305511960584),(1390,292766963879583761),(1391,3246847647099859902472),(1392,752698978318211617057430175752),(1393,5638727773255976118991888419274760),(1394,1071984270166646947),(1395,1071983718397567139),(1396,95118494507141),(1397,35738154827823),(1398,35738154819625),(1399,2109588495269298967992738181750792),(1400,47152018080079915230937104),(1401,250093812170447533426222448644),(1402,468430991665971238),(1403,481942341646303302),(1404,486447590608248900),(1405,33551602663466231138893873),(1406,499956736397221924),(1407,1153027619090071615),(1408,8707732492637753811089),(1409,8449424031860602978450),(1411,1153027619828375712),(1412,67077592064087),(1413,67076518060087),(1414,68725785501751),(1415,3837386668332997222408),(1416,1044961022128496804),(1417,1769950941131726852),(1418,1764762774112797123438590556241924),(1419,129203757678755),(1420,32039744327098153717481476),(1421,9076622342513851834518),(1422,7382482995),(1423,3911146645022183063623),(1425,35737819324438),(1426,31435502800738821360656454),(1427,137451705442451),(1428,76171550863537540275667068),(1429,454892702778163205),(1430,1062962225491771532),(1431,25994561772653001140486148),(1433,1744450650623804191919751550877700),(1434,53330676514847),(1435,31435318297265438351237145),(1436,8634085144973324542048),(1437,436884902143983641),(1438,436899747296108624),(1439,17181941979),(1440,4058752127208774099017),(1441,896268008799526934),(1442,3579091736497542848537),(1443,118761350307973),(1444,7382745179),(1445,33249297426088779860983830),(1446,37177346987535204463394832),(1447,119989614167855545297838131),(1448,1482789),(1450,68726725304412),(1451,2072805),(1453,1947304460244021115265953621590040),(1455,1720389),(1456,262470492037476332793661743120),(1457,15369699529),(1458,3984965149812410720297),(1459,3984965149811873849380),(1460,12961311746505595449669219843739615236),(1461,20771662138204163282675525980428468249),(1462,119990499580043686068912153),(1463,436884902009708561),(1464,1126035162276864210),(1465,980486293957030778804621639746),(1466,980486294547367123758996799548),(1467,68725987041340),(1468,35737819324454),(1469,17282053283480547152454367223877017625),(1470,396364600662450198),(1471,1582191373794627758048966672064521),(1472,1582191373794258791636246970105860),(1475,9445804952208480247977),(1476,3800452665933491224649),(1477,31435871762646292033486886),(1478,127008962355369),(1479,126454709936230),(1480,138545847869502),(1481,923333042709495965),(1482,1108014716520554662),(1483,16980590797),(1484,119989614136321549866778628),(1485,91882088771732427979923472),(1486,3837377668281373466660),(1487,454917992216961065),(1488,468430992672432175),(1489,33551713343930673396203569),(1490,9076838516395678572694),(1491,972878685253345416),(1492,8523220017553987543176),(1493,2804229396312455528452),(1494,66469431866112291410745402397034954770),(1495,68726658211900),(1496,454892702174224403),(1497,12953493657),(1498,16845996156),(1499,3578997135614587117588),(1500,302086689505160707239733362712),(1501,8560118005452542083217),(1502,1026919682362613907),(1503,3246955748884884955141),(1504,13490487449),(1505,1859780),(1506,3578997148809330630676),(1507,70125113957525223174865049),(1508,67076719362079),(1510,1004385735937810514),(1511,1031443075883933894),(1512,163424407381515613989675089924),(1514,6789226070776596390038),(1516,12282405033),(1517,16980099226),(1518,70126146975193350909526149),(1519,67077122039855),(1520,127558718136453),(1521,8560118007651766509701),(1522,8560118009301034123397),(1523,135252279746695),(1524,7785341243557791547526),(1525,8389509214),(1526,436897548205604926),(1527,262473817026211141840735059986),(1528,31435650374687562141933576),(1529,980486294547344605760859947068),(1530,10537296012),(1531,455614528965879823710009999493),(1532,3579082729848782200849),(1533,1026936177453236356),(1534,1107986675685253289),(1535,1107991623554752678),(1536,1112518865903722660),(1538,3837377684774920298501),(1539,137454725472410),(1540,65288783480748355504717960),(1543,16980123821),(1544,16577732761),(1545,9224480048271821783237),(1546,130857454854279),(1547,125909316739225),(1548,129757741654169),(1549,1062977070777958596),(1550,1062977070777917636),(1551,122060489244829),(1552,9076843046385531412643),(1553,14698127500),(1554,463922442826866729),(1555,463901001746030614),(1556,69822255308815611099938950),(1557,14647012061240600338450),(1558,391847256133115929),(1559,2535551293663723564809756053061648),(1560,563005485268705340),(1561,1026920777310019647),(1562,212949262803023434589264822288),(1563,10256777044239291965461),(1564,688321261383786147337877004296),(1565,140754468946155),(1566,137453651869853),(1567,14698397853),(1568,792729753295814796),(1569,30239120105491),(1570,1062975421174808728),(1571,1053967671761666148),(1572,3579064689608527888401),(1573,8188051503),(1574,783714856385847430),(1575,10738720925),(1576,15369412771),(1577,252559717282696764447053201412),(1578,3246847650948486168593),(1579,918828892520923268),(1580,3800421132487614677033),(1581,31435650374687562276347921),(1582,1053962173263577112),(1583,869290396399902854),(1584,1062975421308838021),(1585,53199119402182096639008866),(1586,4827797863492606607893446817030214),(1589,8486529193584326156325),(1590,2072732),(1591,31435797858561011438919716),(1592,6789163013784072274065),(1593,127005875363990),(1594,75566386945921430771073158),(1595,87971467518092),(1596,14899962013),(1597,36876148667408661332197442),(1598,815242253136183382),(1599,3579091739248066830367),(1600,11419063255750601018677922688261195631529707249688),(1601,9297969753445880012840),(1602,16980590765),(1603,1139530015152775321),(1604,7526996746285563822204),(1605,53332220076094),(1608,2072749),(1609,16980377696),(1610,15033401440),(1612,10140349680523839737973929577654507862107072307232),(1613,1067472972145844310),(1614,6510280771),(1615,900805694293991495),(1616,8486403079600083763222),(1618,29319919527920163474628669),(1619,257520848090868980952139595793),(1620,1769555),(1624,31435871735624143573909512),(1625,13490135173),(1627,972829202464825366),(1628,972830851732267030),(1630,4021714505177285935108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0211dc35b0475 0xf624cac645190a 0x32443e74037806e 0x274e5258490938b) (w 0x16e45858a5312e1 0x321433189510fa6 0x25c431a8b0a92e3 0x32143df497189c6)) (q (w 0x2d5c4b88b0b0c6a 0x13044ca89c509c6 0x624627497180d6 0x321c17f897109e6) (w 0x127c59a880889e7 0x3202404c9c309aa 0x1f6440284e30ef2 0x41c3f987f90ffa))) (q (q (w 0x8ec3f34971894e 0x32624f8c36910be 0x294e10688390302 0x2de443c849d0ce6) (w 0x18f431f8c8b0bba 0xda42718b0b0c2e 0x1fba533c9f1094e 0x27c42718a67161a)) (q (w 0x7dc3d6497192e2 0x48411887c11246 0x27a41b182ff0606 0x1d024f8c7fd100a) (w 0xc0c49181f7028a 0x1f3c17f81230242 0x18fc529830e828b 0x2fb449c86730c7a)))) (q (q (q (w 0x1774533c8791222 0x138c1b484a71916 0x5164b889f1028a 0x1ef44b8c4e31619) (w 0x5144f8c7a70f6a 0x1f0a0a2c06b09e6 0x51432284f3990a 0x153c21f8476960b)) (q (w 0x149c2e9858f0c12 0x186c0a54b0d8bca 0x74c32985490a86 0x26d4586881513be) (w 0xb8462c88170f86 0x138c31b8bb917d6 0x163440c8107101a 0x23c43e1414b9016))) (q (q (w 0x53c11880350f22 0xbfc18181230242 0x27a41b1814b0fb6 0x2044582867d1032) (w 0x1ac0a287f10f52 0x324c0a2c4c1094e 0x248c0fb897c936b 0xbfc09181210606)) (q (w 0x219411d87d10fd2 0x1edc4098369136a 0x51603581450ffe 0xda4271897514cd) (w 0x1e143c787990f26 0x51403584a70f16 0x8444ce49758982 0x5144ba878c92fb))))) (q (q (q (q (w 0x17020a2c1450f36 0xa7c18749758e56 0x2c0e0f48b02936b 0x1661238aa300b1) (w 0xa4c14b8b1d061d 0x2c361088a2c960b 0x2c8609a8c070035 0x502598c3690475)) (q (w 0x265c585416d82da 0x265e31b83691386 0x60e1b485dd0305 0x2d4e03588310f81) (w 0x25442c484e30d69 0x20c41e087d30f9e 0x5145a98b570926 0x202235ac1450506))) (q (q (w 0x21b45b7847909c6 0x1de4402848d0ffa 0x2e42404c1070ff2 0x3cc5bc849d14a6) (w 0x15d430b863d0c7e 0x217c27184ab1616 0xda40c18b311066 0x1ad44f881071012)) (q (w 0x15ba35ac14500d6 0x16243fe84e30e1a 0x202601c882c8adf 0x1d343c584930462) (w 0x29643228353037e 0x20042b7836317b6 0x1f64035830316ae 0x1ad40a2806b0f4e)))) (q (q (q (w 0x138c2558a668adf 0x21b61b487dd0fce 0x8042ea85c50039 0x20c424180390cc6) (w 0x1756322848d0926 0x20c627184ab0a05 0x21b45ab85d50605 0x1ad40a281070306)) (q (w 0x1184348456f8ade 0x11862f687030e76 0x19cc282829f0ac2 0x18fc1878879093a) (w 0x2c2c30c86170c7a 0x175625584e306d2 0xa0e0a2856f0505 0x7940fb88a70f59))) (q (q (w 0x15be3ec83030f82 0x21b63f789710fcd 0xc0c0f288a718f9 0x262c2ea49718f9e) (w 0xc3c42a8879041a 0x2c2c30c86371916 0x25c41b484e30956 0x15bc43681070306)) (q (w 0x1ac35a828313e2 0x5b41ab4183828a 0x17843cb416d86a6 0x12140b6826f0cc6) (w 0x2a2a141c6450906 0x1786419856f8c6e 0xd4c398826f0025 0x18ac2418485077a)))))) (q (q (q (q (q (w 0xe424946b59246 0x9bc1ab80c1050a 0xef4398807d0026 0x18ac24184850d6a) (w 0x278433140c19246 0x12344b8c62b0906 0x277c32985489317 0xf3c40a858903a6)) (q (w 0x138c2558bb90296 0x41c40688190c6e 0xe4464414b8782 0xc0c1a980c10356) (w 0x52c3ed848d164e 0x27a41b18a550926 0x262c33e88191022 0x1ea43a787f1028a))) (q (q (w 0x60c3c6806b0306 0x16141ee8b8a8297 0x30424641838952 0x52c3e8875d0f36) (w 0xcf417f40c1828a 0x31020a5c7d9028b 0x7bc600475d8582 0x27860f6825c9193)) (q (w 0x27c622984510ce5 0x1f9a529c1450f11 0xbfc3ed4a59828a 0x2dc28348c5918a) (w 0x20e2533c1810726 0x139c63f4839853e 0x26662bd89989663 0x265241cc5611071)))) (q (q (q (w 0x60441c499580d6 0x175443c8bed0ce6 0xda46458b7913e2 0x21e64e2883989c6) (w 0x2c8c4e580cf0259 0xb8417b8c8b16f2 0x12ac4e2412d86d2 0x29a243cc99510f2)) (q (w 0x198c5cb85c51266 0x175458581730c6a 0x296427187dd0fc6 0x30443c806b0296) (w 0x21e452980c1028a 0x229c045414b8182 0x27ac4a1408b8196 0x266c26a84d31612))) (q (q (w 0x1ff431b89c309c6 0x1fcc3fc88050ef2 0xd6c41c885e8197 0x175643687d88b8b) (w 0xd6c2e284ab10bd 0x12ac4cb885e8b8b 0x32c08385c5025a 0x5140a5806b0baa)) (q (w 0x1a3c38940cb8182 0x52e0658970825b 0x2bd22e2c9c10f19 0xf74251849d061a) (w 0x32c2e245d58b02 0x3cc14f8b4c8b8b 0x27942ba89110ce6 0x161c49e483989c6))))) (q (q (q (q (w 0x10ac4af84d090db 0x88411283d70c1a 0x15c440a891b1496 0x17b42f2886d0b4a) (w 0x191439d8b090b2e 0x17543488b4d102e 0xf0441c837106de 0x141422e84630922)) (q (w 0x3042e281730c0e 0x138c3a78807101a 0x1ac3f888110956 0x13041f280cb1016) (w 0x52e065898b0296 0x12241de80630075 0x188c593403b890a 0x164c29387910ada))) (q (q (w 0x116c282422187ae 0x161c4368461116a 0x20341e08221102a 0x88640b85e5100e) (w 0x1f0c491803b0922 0x134c1b183710baa 0x27a45f58c4b09aa 0xf943c684e31772)) (q (w 0x129c26088111016 0x18dc3a7880d020e 0x26ec110403b9032 0xf942ea88170f86) (w 0x312c584878d1016 0xdc41b1863709c6 0x88640c84ab13d2 0x1f0c4918b270771)))) (q (q (q (w 0x2954249822107a2 0x2ee41b184d509a6 0x138c255878d13d2 0x2034083803b1022) (w 0x52c40c86370e9e 0x32c3f880c10fb6 0xee060814500d6 0xa4c05981510309)) (q (w 0x1fa2065c38f0722 0xec649414b828a 0x15d40658b788443 0x41c0a5836906b6) (w 0x19ba065c8651092 0xda43108b790abe 0x32c060414b85c2 0x884409806b0ffe))) (q (q (w 0x125c4db403b8076 0x18dc1b4814b0aea 0x2cc149845880d7 0x3061c7839113ca) (w 0x123a065c0531701 0xf3c181814b85de 0xf3c0a589588443 0x15d406780c08297)) (q (w 0x191c4e940c18056 0x1232177c62b0c92 0x253a090c8bf0242 0x137c33844598872) (w 0x11412e445b8c7e 0xb5c44744d1840e 0x1204310455f901e 0x2c408a45c5946e))))))) (q (q (q (q (q (q (w 0x176e2ed86628bab 0x159241cc5e50c19 0x1c445274865853a 0x1c22436c69114e2) (w 0x18f431f83610dbe 0xfec2c083e286c3 0x8345bf487987ea 0x24f62dd86549237)) (q (w 0x253e02a858d0491 0x1ef24afc5d30c25 0x1c0a4b8c805065e 0x121c590498b8b56) (w 0x2fd406d80830c56 0x1cb2243c135157e 0x26563d181f703ca 0x7ac0f081f10e51))) (q (q (w 0x264a4cac995132f 0xedc2b149938c62 0x1684461499b8766 0x2706034812e9187) (w 0x1684164806d0151 0x40409880da80db 0x1b4111825a938b 0x2d6a036c5a10592)) (q (w 0x274e576839102aa 0x6a060c1510181 0x19244f5cb210c8e 0x524041807b103e) (w 0x7dc39f813517ea 0xa361468b8f0606 0x1d12527c055048d 0x53c0a4807d026a)))) (q (q (q (w 0x5d45664a539246 0x5560aa818494b3 0x6163cf828d0fa9 0xa365fa808313d5) (w 0x283600d80131419 0x14ca55fcb15093d 0x274c33845338b62 0x222c06089ca8b63)) (q (w 0xc42060cb230722 0xb9417b49d39626 0x276153809c959b 0x2b0a01bc445006d) (w 0x14d432f42a78bae 0x197e3188c20888b 0x1f324bdc52b12f5 0x13045a347cd8b1e))) (q (q (w 0xca631883289587 0x2c32131c01704c5 0x345fb4af58afe 0x2e5f3800a961b) (w 0x2bca58ac63116e1 0xcf40454af3876e 0x113622685e28117 0x11821b0c63706c1)) (q (w 0x162c5bd446188a6 0x178e56b886c8b17 0x285a436c67711b9 0x18c45d248dd8c62) (w 0xe3c0598154942f 0x24e418841558722 0x2a620abc15902ae 0x267a0acc013003a))))) (q (q (q (q (w 0xcbc4c94a99963a 0x18c4113832a95af 0x2c862de8540963b 0x8d25a3c9b90e7d) (w 0x9d458b85b7055e 0x27ec61f8c5c846b 0x32e02680ca855f 0x191c3248a4b0915)) (q (w 0x20225acc62b16a7 0x163c4c7854f0cbe 0xf5c2494b5b8a4e 0xf64221828896bb) (w 0x238418a4289806e 0x2b12221c0ef1532 0x2b1623688e18bb2 0x13245b8c47b0939))) (q (q (w 0x2dee23d849e96f3 0x28a25becb7d133d 0x28a65b68c2b01ba 0x158a5bec0ef16f9) (w 0x28a25bfc5a70a46 0x17442a74a2986b6 0x1a6c38584669707 0x28ee3238a3a970b)) (q (w 0x2e8a5c5c43d0e0d 0x250c4e1843d0992 0xf2c23488e0971f 0x1c40188b1091c3) (w 0xf3c20484030186 0x2c462718b4480e3 0x22ba0f5c1eb068d 0x84c4d144ad895a)))) (q (q (q (w 0x2d161878311042a 0x31ea5c8c1d318dd 0x1c9654687190e4a 0x74c5d1c0fb1721) (w 0x540068772974b 0x2f2e49187c09773 0x524041807b1911 0x191c6034bd3829a)) (q (w 0x2f6e5ec87a297af 0x2ada10ec21d038d 0x2bcc2a24bed8cea 0x2a3431b885497ef) (w 0x300e52987be90ab 0x29a603cc550729 0x208c45a40a784ca 0x302e0fe830284cb))) (q (q (w 0x7ae17f81eb0605 0x992606c17f152d 0x30fc0094265908a 0x2a9e0a98aa69843) (w 0x56262ac079111d 0xc920acc42f0036 0x11bc62a4c678692 0x2a461f82a7108e)) (q (w 0xd54099835304d2 0x2f9c197874698ab 0x17442cd860897cf 0x1a3451488848c13) (w 0x1d8440787d498d3 0x1006200861298df 0x150a63ec293071d 0x5c3944b5596aa)))))) (q (q (q (q (q (w 0xb4463fc015001a 0x2ec0a442c98592 0x7242af4c81829a 0x2e660eb8b98990b) (w 0x321e382863b16e9 0x96a644c6270921 0x292c5c14c8b83c6 0x24b62d0892c9707)) (q (w 0x4a646c48302b1 0xfac5c98c230b8e 0x2e2647c1ed00fa 0x320440f4c9380a2) (w 0x32660688620992f 0x4361c8810d0ae9 0x275a651c4390a81 0x74c124415382a6))) (q (q (w 0xf742c085669957 0x32be25f812e995b 0xee265ac4c50919 0x40a65dc09f138a) (w 0x12e43c04cbf82ca 0x330e01c83029983 0x32c2662c1e90779 0x17442aa4cb180aa)) (q (w 0x1724646854c8ba3 0x33122a6c3030bb6 0x302409545c983fa 0x18f447c86708bb7) (w 0x181c26c87210d16 0x4e460f84db0a06 0x198c53584c70906 0x192c3e587c50c8a)))) (q (q (q (w 0x257a604c17f0972 0x87c131495f8b3a 0x19cc14a8b4c84c7 0x3cc53d4c1f8cda) (w 0x3262646c49f093a 0x2fcc32b86850a76 0xbdc0eb81cf0c6e 0x32663b8877705ea)) (q (w 0x8449184870ee5 0x18645f98a370eca 0x1ddc3b887691932 0x2a0264cc77d070a) (w 0x241a540c8f704d2 0x30fc46b4cc58cee 0x1f43fd882d198f 0x3326491808300f6))) (q (q (w 0x196421e8b7f0839 0x112c4744b7f8cae 0x332e1b480c091d3 0x23fc666cc910ed1) (w 0x138c2514ccf870a 0x1dc466780c099a3 0xe3a667c3690eee 0x18dc4db866f171e)) (q (w 0x334e323862e971f 0x2aaa49ec6391279 0xb5c4074aab8c8e 0x208432385c70516) (w 0x1e4216bc74f14ca 0x323e4918487191e 0x23c448084870f21 0x1f0c4638c8e99ab))))) (q (q (q (q (w 0x293e2c28a4e991f 0x335e028817d0229 0x5341a781331295 0x172c5324cd98106) (w 0xd6c3b14cdb8bbe 0x292266ec74f0e96 0x3da524c3d10796 0x3de189830f02b6)) (q (w 0xa601480cf0d09 0x11ec58c8bef1641 0x18846028b2188fa 0xe940d087fa99bf) (w 0x1341fc4ce1875a 0x22d434e845f0d06 0x149c4c24ce398b6 0x33962658620930b))) (q (q (w 0x97a380c19d0e01 0x1e42673c06f0b32 0x53c0a4807d026a 0x66401d4ce99246) (w 0x204a675c7c319d2 0x1fc45f982d7158a 0x2e444ef8a370782 0x201c329864d05ea)) (q (w 0x74c2c487c3101a 0xa4c52f821a85af 0x1544a78245022a 0x15243418bab0d8a) (w 0x116416b8aad1292 0x4e40108bb1100e 0x16243e1807d029a 0x11bc03c421b83a6)))) (q (q (q (w 0xa3c13488210152 0x1d3c2dc8847104a 0x86a03cc13900fa 0xf0432a8493094e) (w 0x1e42a185490c2a 0x8e403e814d02c6 0x16240e987c305d6 0x1924532407982e6)) (q (w 0x2f5c640881f0106 0x1e43c8813517ea 0x33a43e189230e9e 0x20643e18ceb0ede) (w 0x86e674875880f3 0x2b3216bc3dd16f1 0x336c2aa482181ba 0x297e248862d0906))) (q (q (w 0x9a41458143103d 0xbbc0c687e5108e 0x174c3a78ce90e02 0x1f963e18079102a) (w 0x1e44562c135192d 0x33a41778a5f07ae 0x121a52fc9230e9e 0x297c0fd87910076)) (q (w 0x1f9403c88151246 0x3c467140798f86 0x148c43d83130542 0x15a4272861d0a4a) (w 0xf740c18cad09ba 0xea272c58d0422 0xf2c5e047e589ee 0x24be2cd892e90f7)))))))) (q (q (q (q (q (q (q (w 0x100252fcb5f0a91 0xffe246849107fe 0x1f6c3f28cd50f85 0x92203cc4f700f2) (w 0x5f40278507016e 0x30bc34887228803 0x12b41b58305183e 0x5fc44883950c0e)) (q (w 0x2daa3f2c4e3166a 0x2b3631b8bf31732 0x20bc42887e510b9 0x2dae5cc8b6c8fcb) (w 0x132433685ed0e6a 0x270c5d785bd0e0e 0x2fb44358637049e 0x214441787e510c6))) (q (q (w 0x157a3f2c36b1042 0x1f542ce892b1556 0x20bc3b08a290f76 0x135c20d85be983f) (w 0x307c38f872f0b7f 0x10f42dc85350392 0x2ac1778c6e983f 0x21444178b6d150e)) (q (w 0x307c64bc3691006 0x200c27b89c3049e 0x1e7c4178b8f06d2 0x12443158c6e983f) (w 0x2e443cf83c10e02 0x1ecc4e588030faa 0x192c1c287ed18d6 0x2b2a380c8670b12)))) (q (q (q (w 0x118c2804c6b928a 0x336452244a98952 0x1f543cf86490c8e 0x191c5224cd58ec2) (w 0xec6604cdb8c92 0x2ba45a34cc190c6 0x1e7c0cf8b479246 0x233a671c7b30faa)) (q (w 0xdf61d683a706fa 0x1e7a674c2cb0749 0x2cc0c34ceb833e 0x11c425e8bce99db) (w 0x33c633c8ab699df 0x33ce31d84d30ca9 0x315a0f9c1f30aad 0x108c6118139006a))) (q (q (w 0x21444178cca99eb 0x273a428c1850fda 0xe540ad80af004a 0x5fc08881170722) (w 0x273e17b82e305f6 0x16e464b8c850fa9 0x200c3b0824f19aa 0x1f94433879f10a2)) (q (w 0x330401d87811122 0x6143f684f7070a 0x21445ab886a90a3 0x1e0444887e510ce) (w 0xe1427b803b1982 0x1f523f2c1850fda 0x1fb43d988519922 0x1ece3f28385030a))))) (q (q (q (q (w 0x2a0413481430515 0x31dc39f47e591ee 0x1f94491828f03f6 0x1d8440b85d305aa) (w 0x1cfc66d8b2696af 0x1ec03e80830ff6 0x1e7c3ea892316ae 0x2d5e3d988170ec2)) (q (w 0x2f7263bc21f1915 0xdd42144bdd80c6 0x219e5ab8866990b 0x17642e381391489) (w 0x1d845a387e51502 0x1f543cf881705b6 0xcfc6704b578f66 0x325e16f87fa9917))) (q (q (w 0x6141a28cd518dd 0xeb2660c79f16ae 0x33a264bc3a7192e 0x325c0cd88f70ff6) (w 0x65c0cd8cc099d3 0x1ecc40b879f19d2 0x27a442e4cc18ec2 0x291c1b18ab710d6)) (q (w 0x330666087b3102e 0x2c9c35a8ac30e7d 0x21744f483631412 0x1d843cf84c119aa) (w 0x330433b886b0faa 0x27b267bc7b3102e 0xc658082030062 0x1fec1d18cf70689)))) (q (q (q (w 0x1d843f2803118de 0x248c16a853519aa 0x1ecc40b879f0faa 0xc60c2886716ae) (w 0x291409c8a810291 0x1d8401885c70bb2 0x1ecc40b879f0faa 0x31ec271885c8063)) (q (w 0x150c67983c30a3e 0x21ac31b882f16ca 0xc442085890cee 0x219c5ab87bb03a6) (w 0x205c66081850fda 0x1f945a340318f66 0x1e7c16a80310b72 0x1d843d988170faa))) (q (q (w 0x1ece5cc87048063 0x2352119c4c10465 0xd4a417cc5f023a 0xd241a2884186ea) (w 0x27b605683f890cf 0xc44318ce30cad 0x214443581850fda 0x2b140418cda948b)) (q (w 0x2d1c1f5873f17ea 0x1e7c39fc7611246 0x29142dc87d505a2 0x2916428886b0c6e) (w 0x205c33d8ce90f3d 0x21ac3dd87610e02 0xc44318a4510a2 0x1d846744701830a)))))) (q (q (q (q (q (w 0x1e7c01888630cf6 0x21ac60f87808f77 0x338c38087bb102e 0x1fb4018886310a2) (w 0xdd44014701830a 0x1e040c287ed185a 0x291a3c0c85d06c6 0x1e0401888630cf6)) (q (w 0x1eee16d83a88f03 0xc44318ceb0f01 0x176466d8c6e8f03 0xb445a3873f033a) (w 0x6143c083430692 0x1f5401888630e02 0x6645a341858f3e 0x1e7c0188863030a))) (q (q (w 0x17c4f040318faa 0x6164cf875a80bf 0x259439488e11229 0x5c00680150e7a) (w 0x53a380c74d0c46 0x31fc1a9830304fa 0x2a0c1828ab519ba 0x141430385e709a6)) (q (w 0x1d8c39e8beb095a 0x138c25587510eae 0x54006879102fe 0x281c217473f802e) (w 0x1e063318b97187e 0x1c040d6873f0e7a 0xc431184c507d2 0x7c04f80970c62)))) (q (q (q (w 0x1d6c00b800d002a 0x189c24681070e9a 0x1d0c19a803a8e03 0x1c063a689ff0e02) (w 0x2bda39fcc110e85 0xf745bc87070a46 0x1e7e3a887570b02 0x1e7c3aa84bd1185)) (q (w 0x337412789c3087a 0x10c01e87810ec6 0x343c8874b09ee 0x1cf42598017002a) (w 0x5400681070692 0x5439e4781802e 0x32c23cfc017001a 0x12f424887550782))) (q (q (w 0xcbc3a38583091a 0xc431186270f02 0x1cfc25989ff0c62 0x117450f432f8eb6) (w 0x67c1ee805507f2 0x1f5633d8abc8f03 0x1cfc25987810eaa 0xccc3a385830eb6)) (q (w 0x67c318803113fe 0x1d341978a3909ea 0x5439e809f0e02 0x1d22197c017001a) (w 0x179c5c547019922 0x19c4337824f09d2 0x1d443ab835b1386 0x1cfe27b86370eb6))))) (q (q (q (q (w 0xc439f82ff0e95 0x27a400f473f8ec6 0x1e4438087630e7e 0xcbc1b183750632) (w 0x3400a86310eb6 0x2522197c74d002e 0x7243af89f70b7a 0x2f9c18189911522)) (q (w 0xd8c3a88cdd18fe 0xcac1ba87910c96 0x54006803f0082 0x2e2c4a1473f802e) (w 0x1d443ab873f1386 0x2f7c33884e91222 0xdd43c8866f0bce 0x18dc00b8015001a))) (q (q (w 0xfc020832b06c6 0x1d7c0e48a7e8e7f 0x18b429383030922 0x15dc66e85790a36) (w 0x1cfc3b08b8f0ae2 0x1d445dc866f0bca 0x192c3ad83630086 0xcac1ba87910c6e)) (q (w 0x10400b8015001a 0x16c43a34043807e 0x2c6c19b84f719ba 0x18dc02181070076) (w 0xd8c19387570c96 0x3419583750f22 0xfc0208017002a 0x10438087628083)))) (q (q (q (w 0x1cf2020c74d065e 0x54021c1270332 0xf400b800d007e 0x3400a8a43094e) (w 0x12ac3ad4327802e 0x3400a8327003e 0x33c24f4327802e 0x1cf40cb8126865f)) (q (w 0x5401e803f0076 0x7a093c017001a 0x5c00680151972 0xc9c3ad80ef0eb6) (w 0x10400b81271772 0x10bc2e68086824f 0x37c5954447888e 0x17362b083128b63))) (q (q (w 0x305462485990e8d 0x15842f2876114f6 0x187c30b83131612 0x334424f836f06e2) (w 0x10407784e31622 0xbc2a0470187d2 0x5f42ea473f9292 0x1d361e784908bab)) (q (w 0x1043a887571235 0xf8437e82188eab 0xa741088a7a8dfb 0x1d7e077899f0626) (w 0x2ee409387010989 0x3400a8327003e 0xb6c1a24127802e 0x2872380c3a9074e))))))) (q (q (q (q (q (q (w 0x49c3ad476180aa 0x10ba3c0c03b024f 0x53c0a480830272 0x9bc4f183528fdb) (w 0x65c27187ed0c8e 0x5400f873d0e52 0x49c3ad8017001a 0x24cc22347ed8f02)) (q (w 0x65c0a786450cc6 0x1d8c39e8097001a 0x3400a87810fda 0x912093c127002e) (w 0x2732223c243015e 0xb5430747818faa 0x9dc33d846d0bb2 0xd542da8649085e))) (q (q (w 0x9de050801706a2 0x10bc0cf8a33029d 0x18ac26786470282 0x21a04fc09f002a) (w 0xc0c0a7827d140a 0x25c00b800d033e 0xd4c39e80978142 0x19b42f28277013e)) (q (w 0x3400a863713c6 0x32ba050c127002e 0x92213bc1a50676 0x2bf43aa811519da) (w 0x13ac4cf8a99062a 0xd4c3a3878106c6 0x25c04f81c90672 0xc9c3ab830305fe)))) (q (q (q (w 0x3bc050814909b6 0xf413b8bb90eb6 0x67c02084f7002e 0x25e093879f0e9e) (w 0x1d3c04b8cf10ec5 0x7ac3a44097824e 0x41c1c28041060e 0x12fc0214097812e)) (q (w 0xfc00a80970e86 0x49c01e8017001a 0xf401f89168087 0xb341a2403d897e) (w 0x61201fc3a9074e 0x1ca401e8bb91446 0x5c0068015033e 0x10c3a582e1024e))) (q (q (w 0x5439e874f0082 0x3372006c017001a 0x1d443ab8ccb17da 0x104021874b024e) (w 0x18ca006c00d070a 0x163c01840158ab2 0xf643f8030802f 0xf9a020c5590be9)) (q (w 0x149c01840438ab2 0x27e2968030812f 0xc2050c56b0061 0x15cc01841278ada) (w 0x9de2b88030830b 0x8da13ec5770061 0x15643a942378ab2 0xf9e2ca8030864f))))) (q (q (q (q (w 0xc2217c5910061 0x15642d145278c62 0x15ae2cc80308a5b 0xc22b6c5930061) (w 0x89c01845718b2e 0x14be2978030844f 0xc22b9c5ef0061 0x8b401845778be6)) (q (w 0x8961128030845b 0xc2117c22f0061 0x2564018422b8456 0x16462ac88a48b1f) (w 0xc22c9ca250061 0x2b9c018459595ca 0x166646c80308b2f 0xc22d1c98f0061))) (q (q (w 0x23cc01845b5972a 0x17ce5c680308bdf 0xc22fac8970061 0x26ec018463194c2) (w 0x1a5634a80308c67 0x1b8a3a1c7cd0061 0x285c01846e38ab2 0x197e32f80308e8f)) (q (w 0xc23a4cb150061 0x2e1c018474b9852 0x1d4646e80308e9f 0xc2194c3290061) (w 0x244c018475398e6 0x70e2ac81c28eab 0xc8a3abc8ed0061 0x31d401843238ab2)))) (q (q (q (w 0x52e0a580308eb7 0xc23b1c9930061 0x1564299478195ae 0x1e7e5ad80308a67) (w 0xc211ac5590469 0x110c01847cd963a 0x1f564a980308887 0x32823f6cba90061)) (q (w 0x339c01845598ab2 0xc64c280309007 0x15c429382270309 0x20b6006882c902f) (w 0x21462738a8f0a05 0x1e2a42ec8830fe1 0xf5422448639796 0x21fe1ef8a9c90d7))) (q (q (w 0x1fea054c00d0151 0x3440747fb801a 0x207e006881e901f 0x211a414c00d1051) (w 0x344254847801a 0x213e006884e9097 0xb0a429c00d10a5 0x3421042c3801a)) (q (w 0x215e00688568843 0xefa1dec00d0779 0x341dc43bf801a 0x225e00688b08773) (w 0x1662215c00d0855 0x3447b4599801a 0x22c60068be8914b 0x233a461c00d1231)))))) (q (q (q (q (q (w 0x344a548cf801a 0x1d2e006874a91b3 0xca246ec00d18bd 0x343ad4329801a) (w 0x88600682208eb7 0x1ad20a5c00d0295 0x342af46b5801a 0x1b6006806c8abf)) (q (w 0x2f4a3cfc00d0f3d 0x3462a48e1801a 0x23ce0068ce091db 0x3132404c00d1011) (w 0x3452448f7801a 0x24560068cc89227 0x172248bc00d1501 0x3456245c9801a))) (q (q (w 0x246e0068cd89233 0x322a3f2c00d0fc9 0x3464b494b801a 0x20be006882e92a7) (w 0xcaa006c00d06f9 0x1314245437d8a4e 0x175453d847907d2 0xdbc1b884a3093e)) (q (w 0x138c27b8b1101de 0x9ac491816c8917 0x9c410e416d8032 0x23cc0c78896843b) (w 0x2bc0524271960e 0x56c4b682fd052a 0x844170831313ce 0xbf602889a6814b)))) (q (q (q (w 0x2a2479c0ff0151 0x89c401495984d2 0xcdc3b14803866e 0x233c07f832092db) (w 0x214a1cdc33f0736 0x23724c2c76300d2 0xdee4ec83a506f6 0xd524c7c7fb06a9)) (q (w 0x149c31749938856 0x9da4ddc52f134f 0x172418149cd8ae2 0x27fe316855493c3) (w 0x28161bd818f1051 0x1fec03d819b029d 0x25c3174a078f36 0x12140f18808942f))) (q (q (w 0x14a451d89c70a9e 0x166250ec59d0b86 0x6844e045998342 0x27062cd88e68343) (w 0x2e3a50fc52717fd 0x25c4974a2386d2 0x16cc6118a56944b 0x1f4403e83eb050a)) (q (w 0x248c243801e8b67 0x2e4c2d98a3b8fa2 0x41c3cd87d105a2 0x7b451d45b3870a) (w 0x1f44083879b0b66 0x16845e345b3870a 0x16cc01d877c9487 0x207c0a445b3870a))))) (q (q (q (q (w 0x7c09a8a459902 0x182a523c7d11246 0x174c2ce82870556 0x171c59c42ab83de) (w 0x1f443f289170bb2 0x171c4998a56922f 0x7a524c7d10bb2 0x245c52483eb1372)) (q (w 0x1f444918813059a 0x58c47545b38b66 0x110423b48eb82ca 0x16ce2d9879a8883) (w 0x235201ec9850079 0x260646e82231302 0xb3e16782c10151 0x331a220c0bd0881))) (q (q (w 0x1f403d801f0ff6 0xb0a4c2c7d11246 0x29263e8803b032e 0x1f4414789771309) (w 0x9e613c8856930b 0x9e403e87e5029d 0x225c62042798fa2 0xa123f2c18b114a)) (q (w 0x5cc574485790ae 0xf6c0c24897872a 0x291c0fd87e4914b 0x1f4448a82ef029e) (w 0x187c335849e94c3 0x3bc15683131142 0x8442bf885910e2 0x1ffc3be85b30f6e)))) (q (q (q (w 0xb405242ad90c2 0x74c2bf88e311be 0x16cc3db83e91092 0x2ecc01d4a7f820e) (w 0x1ffc1568a7f0fd2 0xcd41bd42ad90c2 0xdee3e8803b05aa 0x2afa53fc70d11c5)) (q (w 0x238c0d989f703aa 0xf04310885910e2 0x16f4246849308f2 0x209c4a18baf15ba) (w 0x2f7c3be851d1092 0x16cc3db8c950c6e 0x1e6c4808a3a90e3 0x32541ad87e91503))) (q (q (w 0x2eaa54cc8130fa2 0xbd45c885bd05c6 0x1fa40e98bb1150a 0x1f4451d80211202) (w 0x1edc2bf8c950efa 0xfa454c879b0b66 0xea448b879a9477 0x28ec3e882d506ea)) (q (w 0xab643082ad06f6 0x1543ff8b5112cd 0xab441e85b30f6e 0x204c26288709477) (w 0x1df451d8a9b1532 0x2162438c2ad10c2 0x21c41bd87ff12fa 0x20f443085b30f6e))))))))) (q (q (q (q (q (q (q (q (w 0xfb453c4871855a 0xdec3be43ed92ce 0x15141f687ff00aa 0x1fa40e9857f0a3a) (w 0x2184156883d10e2 0x21621bdc5b30f6e 0x182c2f2856307ba 0x16e41bd8249056a)) (q (w 0x21c43f481d3150a 0x16cc3db857f0a5a 0xab441e88610a3a 0x1f44243879a855b) (w 0x1fec4c98a5686f7 0xb54309847308d2 0x7ec00f8c1706f6 0x24a44a686290a56))) (q (q (w 0x174c2cd83cf125e 0x3b45a5437b8fa2 0x2dc3078b850bca 0x253c12282b50526) (w 0x117402a83dd0b06 0x724460855488e7 0xfdc21983c108e6 0x1df4262805507f2)) (q (w 0x21cc3e885d31092 0x160c1bd883d07ba 0x11ce15685b30f6e 0x183c2bfc2d50075) (w 0x15541e083f308ba 0x32b42b4851b0bca 0xf7443987d10ba6 0x1edc2c1837b107a)))) (q (q (q (w 0x21c623982ad0b66 0x284a2bfc57f0fa1 0x2e1421b8929886a 0x2d2c30d8b8902ba) (w 0x183a4b3c3dd0ac6 0x11744b385e50afe 0x1f442e98c951092 0x160c1bd883d10e6)) (q (w 0x1edc1078473055a 0x110414749678b66 0x146c2b185e50c1e 0x1f442e985550afe) (w 0x160c1bd883d07ba 0x16cc3db8473055a 0xfcc49d89668883 0x21cc43884410782))) (q (q (w 0x160c1bd883d07ba 0x110615685b30f6e 0x8443ff8a490f35 0xbe22bfc5b30f6e) (w 0x1874292804d0d4e 0x3342bf8cad048a 0x7ec0f387e9003e 0x41c22081c91542)) (q (w 0x160c1bd883d08e6 0x16cc3db87d1104e 0x1e6a156c2ad0a6a 0xab442c437b94c2) (w 0xfb61f688e2855b 0x2240a98391057d 0x23e08a8947011e 0x2cc3688a59057d))))) (q (q (q (q (w 0x261413c82028883 0x2a143cd85b91246 0x16cc3db837b10c2 0x19f43e882d505d6) (w 0x80e1568c950c96 0x238c00f83c11349 0x1f4447881c903ee 0x1fa418182030fd2)) (q (w 0x264443042798406 0x1f4410187e904f2 0x17bc5558a468407 0x174c2d181fb002e) (w 0x9e63cd87d10406 0xab63e882d5122d 0xdee44d8a070fa1 0xab63cd87d1055a))) (q (q (w 0x121465a44738076 0x23c418181f7003e 0x11044e8457f8fa2 0x1ffc15b82070a4e) (w 0x272c5148cab048a 0x1fa41a481d306b6 0x1df451e80550afe 0x20f4156881308e6)) (q (w 0x80c3db8849104e 0x9e452d8c9510c2 0xb945d542038b66 0xbd417d802d05c6) (w 0xd6c4b785bd173a 0x21840e98a5b192a 0x9e62d987b704f2 0xb543cd891706f5)))) (q (q (q (w 0x1f441f482791026 0xec54042038406 0xab410187e90fa2 0x26e4574801e8407) (w 0xb543cd8923122e 0x1f44101864b0cfa 0x17e40c2401f992a 0xfdc28d83db04fa)) (q (w 0xdbc4fb42038a8a 0x257a13cc66f0cda 0x1e141e783d308ee 0x31a40558b6f188a) (w 0x208456687870f3a 0x16e415a889106d6 0x1d943ca8ab5166a 0x1e343c7824f003e))) (q (q (w 0x192c393867d0076 0x1e464787a8855b 0x10721bdc64b003e 0xdec15644738f66) (w 0x1764435437b8076 0x16ce24b86208aff 0xb8c358869f0c41 0x138c08a894701f2)) (q (w 0x107418280af0b52 0x2b3426984d518d2 0x270c1b4836d049e 0xa544e780df0c6e) (w 0xd6c41083951122 0x12e41bd817f152e 0x7c25c8c9d003e 0x203c15a888e8d3f)))))) (q (q (q (q (q (w 0x20b4177889703f6 0x93c49184870b72 0x3264667877f0eda 0xdec34f876906b6) (w 0x1e0a156c03b055a 0x3024156803b199a 0x12421bdcc91003e 0x1a7e3158bb507aa)) (q (w 0x1f7c0d6846b0afd 0x1f41ea8ae9135e 0x171c145446b8d3e 0x53409981ad018a) (w 0x4c137807d15d2 0x20b403e8c2308d6 0xec3eb84871246 0x1e8201dc2ad06f6))) (q (q (w 0xec15680c598da 0x6b65538bc88077 0x20621bdc4631925 0x191401d82ad09e6) (w 0xee01d82ad1032 0xab622f84d50a0d 0x54a235c6b50919 0xfac1d7448780b6)) (q (w 0x1f1449189eb0b8e 0xebe3c7842d084a 0x2a5c0af84d516e5 0x113c2298562885b) (w 0x15fe2578b8889e7 0x13ca35ac4bb15b1 0x10c677477d8b06 0x1e6e1b489f08f2b)))) (q (q (q (w 0xea3d9c4b91819 0x20dc42a886d0f2a 0x1ec42ce84f30b02 0x15ec279477d8efa) (w 0x21123bec77d109a 0x186c22888370afe 0x174c49747958efa 0x147442687950f96)) (q (w 0x13ca3bec77d0a36 0x1ad2279c49d0c36 0x12bc42246b58b1a 0x1ede32982f48f2b) (w 0x1f2a3e8c49d1089 0x185c3e847cb981e 0x1e54228844f151a 0xc60f780308f2b))) (q (q (w 0x19dc3e8c2db1295 0x114c31a866c8fbf 0x19d401d445388a2 0x1fa63e58ab70077) (w 0x7a3ffca550cc1 0x19e400f44bd897a 0x67e0cf801e8cf3 0x7a33ac675003d)) (q (w 0x19ec00f44bf897e 0x6760ce801e8cf7 0x7a0ccc199003d 0x13bc00f446d88da) (w 0x11c6238801e89df 0x7a284c509003d 0x142c00f447588ea 0x130e261801e8a17))))) (q (q (q (q (w 0x7a286c50d003d 0x64c00f41a5834a 0x6460c8801e8327 0x7a0c6c18d003d) (w 0x68c00f41a7834e 0x146628c801e8347 0x7a289c513003d 0x144400f45158a2a)) (q (w 0x7e28b801e8a23 0x11da278c4f709e1 0x13dc262447789ee 0x6a627b81a8898b) (w 0xea27bc4f70cf9 0x1674495403b8cee 0x11a623486088a2f 0x682006c3330019))) (q (q (w 0x59c47541a1867e 0x182625b8cd682cf 0x281217ec4b705f9 0xcfc01e467d866a) (w 0x204e19f8980807b 0x1d82211c4231705 0x69428c45858b0a 0x15dc30847618986)) (q (w 0x1982308c0a91052 0x1ecc3bb445388a6 0x12723d9c4c1097a 0x114422784b31952) (w 0xd8c1988324904f 0x1e6c4f880e50ff2 0x11442278479094a 0x1ecc4138777091a)))) (q (q (q (w 0x129642287cb101a 0x2034293879b0ff1 0x1f8a252c4a50f96 0x20da252c4a50fd2) (w 0x184a252c4a50f2a 0x113c279477788e2 0x2a4c229444f88a2 0x12ac22784a488a3)) (q (w 0x7ca227c451108a 0x20dc56883cf0b9e 0x160c2c0857b0f62 0x244046844f0af2) (w 0x105c20a840f0126 0x236252877d0fc6 0x2152048c4bd0295 0x133c317408d811a))) (q (q (w 0xc2c2b34093899a 0x19f44ec41f38c3a 0x103e00e8a508617 0x7420ac0131059) (w 0x640ff44178036 0x234451444f801e 0x114e04689a288a3 0x1a320edc08d03b5)) (q (w 0x23438244a5811a 0x133e046869a899b 0x1a7204ac08d0129 0x23435044f3811a) (w 0x19f604686908b9f 0x1c62346c08d0e11 0x2343454691811a 0x1a0604686808d17))))))) (q (q (q (q (q (q (w 0x107234dc08d0e0d 0x23445a441d811a 0x1a860468ab08d3b 0x2972382c08d150d) (w 0x2340c34707811a 0x1a9604686a4830f 0x2da2384c08d1631 0x2345c04719811a)) (q (w 0x1e560468b748efb 0x2eb23cdc08d17dd 0x2345f947b1811a 0x1f2e0468c2e8f67) (w 0x27ca2c5c08d0b15 0x2344b047e3811a 0x1fe60468af28fd3 0x30d2406c08d1699))) (q (q (w 0x2344424827811a 0xd860468360906f 0x29620aac08d02a9 0x234065483d811a) (w 0x21160468b608197 0x2fda424c08d1689 0x2345c2484d811a 0x2166046888890ab)) (q (w 0x2dfa430c08d1505 0x23466f486d811a 0x107e046841e90e3 0x1392439c08d1641) (w 0x2344e744e5811a 0x22260468acc910b 0x292447c08d18d1 0x23406040a5811a)))) (q (q (q (w 0x110604684408183 0x321a239c08d08e5 0x2b40c3408d811a 0x61e45385da815b) (w 0x1332377c6ef078d 0x228e1e388978de2 0x108c00d813718ad 0x315c519814c916b)) (q (w 0x69c16f83a891d7 0x103c241886e85bf 0x163c3a183cd129a 0x24604b83cf0122) (w 0x18421e6c9c70aa5 0x103e33d81a70326 0x20222a9c3cf1781 0x1a54227858f837e))) (q (q (w 0x25342e186470b6e 0x184604b8573138e 0x2912148c2910151 0x107248bc6490272) (w 0x17b2495c43d0b4e 0x34417b494b8e6a 0x2e6429d82e50c42 0xe940d387fa92c3)) (q (w 0x16843bb4967960e 0x26060cf83a88eef 0x1c6a4c2c4710815 0x4324d1c4d90d02) (w 0x19144aa410d86d2 0x64c0d380a892ab 0x1794423860e934b 0xde43fd866f08ea))))) (q (q (q (q (w 0xb444bf49af86c6 0xe9c0c988ce92ff 0x324e7c339074a 0x19a4e8c853034e) (w 0xea24ecc4af09c6 0xd4a1bcc18b06f2 0x67405449eb8ff6 0x27ce2c08b4093e3)) (q (w 0x1d1e3a380fd0ead 0x1d5e017802d05f5 0x10362d084710819 0x123424884bd07b1) (w 0x169c4f94a05801e 0x1a43a545a98b52 0x2594214844a940f 0x1a044ba442986ea))) (q (q (w 0x25d60ea8a6c8897 0x1fe40e682e713e9 0x82434149f58d0a 0x2c4c4e9830f01ce) (w 0x114c37d887e93a7 0x21fe07780eb094a 0x28ce0e880df11bd 0x28ee1998227143d)) (q (w 0xbd45ce8b4f0119 0x44a046c96f0b76 0x2742056c111015a 0x19ec1d249d18cf6) (w 0x274619982db13a2 0x2c3a51ecab90cc5 0xec18d4a458572 0x1c9c01d8a748637)))) (q (q (q (w 0x12fc2464a478f0e 0x1a1e34384909493 0xc12060c3690181 0xc346564a5189c6) (w 0x156430b861b1222 0x138c25783e90afe 0x89446e83a28ab3 0xcfc16d857104ee)) (q (w 0x294435d4a578bca 0xfbc57046bb89c6 0x1f8c26785050d9e 0x295c3c2858d0d76) (w 0x15fc24e849f061a 0xf942578107070a 0x2c242718c4b07d2 0x295e488837106c6))) (q (q (w 0x1a140dd8c2b06b9 0x1c8c32b8ae1009a 0x17b430d85a70b5a 0x1ce44068b0914ae) (w 0x140c30386dd0d9e 0x133c04a867d094a 0x1d9435d87e30b9e 0x3bc0788309061a)) (q (w 0x1e3c272858d09c6 0x1e341b783710956 0x7543ce4a5786d2 0x1b3c15f80170492) (w 0x1e3c06584cf0efa 0x195c0e9835c94b3 0x1b6c37a87230792 0x2164342868f0b4e)))))) (q (q (q (q (q (w 0xfec1248439005e 0x29642318a510952 0x82406585e504ee 0x11ec1898b09040e) (w 0x127c30f861708fa 0xda41b8836f14ae 0x1e3c272858d09c6 0x295e1f483e50956)) (q (w 0x29661fd84390e05 0xa7c06584610a02 0x18f407980f1061e 0x21dc33989390c7e) (w 0x16342728a571222 0x139627184ab0f1e 0x12741f086fb1295 0x244433986170c7a))) (q (q (w 0x14024a5c4e30956 0x2c452c4a57816a 0xf6c13b85791296 0x118428082070bca) (w 0xa7c30b849d0ac2 0x21dc0798939061e 0x18fc64e86730c7a 0x252e27184ab1222)) (q (w 0x32c02b80030431 0x1a4c364843907f6 0x133c04a8c8d101a 0x11842bc85011296) (w 0xa7c1ed856104ee 0x1794187849d040e 0x3c430b863f0c7a 0x2444339893901e6)))) (q (q (q (w 0x138c2558c9d10ee 0x130409740579622 0x8cc3f5487780de 0x24e63b587a50fc2) (w 0xbfc19c88b70edd 0x1dac3ef87da9297 0x2ecc3d4494b9296 0xda44a587a50ece)) (q (w 0xec55b494b80ae 0x296e33b8ab694b3 0x2c224a5ca591295 0xac22aec6150aba) (w 0x157424e42b18c06 0xc4a301c4e30c36 0xc2424f42b18562 0x180c15883098c3e))) (q (q (w 0x252c52ec2110b06 0x252e02b84e30956 0xc4c30b85611611 0x3bc184849f0946) (w 0x15c27184ab1296 0x5c2b887b89297 0x15e42f685a70a86 0x1b2430d82190362)) (q (w 0xdc42ea80950e72 0x2c242f2827706de 0x81c4a5849f0c2e 0xf6c02b83090626) (w 0x138c07784ab0946 0xac15f824894c3 0x298402a877d12e6 0x1b3c2f282770af2))))) (q (q (q (q (w 0x29ec26782071612 0xc4c30b847d07b6 0xc2424f84a30baa 0x138c25580ef193a) (w 0x15c1b7837106d2 0x136428149739296 0x1c54536c7e314c3 0x32c1248a510d42)) (q (w 0xdc41b484e30956 0x329a540c05706de 0x2a0e27184ab14a2 0x29ec2f684131501) (w 0x185c23e847b1612 0x192c186849f0946 0x1ce464e89731296 0x12ac2718a83012a))) (q (q (w 0x2a0602b836f06e2 0xfbe1f787e30a09 0x16b42f64a8789c6 0x185c30d8b090376) (w 0x1343418a87093a 0x138c04a8739193a 0x17b42098a6c8377 0x137430b85ad9612)) (q (w 0x6ec53d8c8d14db 0x2a04189824501e2 0x1a8404a87150e72 0xdbc1b883691506) (w 0xc244b9894b0c96 0x6ee25584e300ae 0x334418682bf00b1 0x1b3c349836914f6)))) (q (q (q (w 0x1661b8836f099e 0x138c30b847b0b59 0x16b604a87390e2a 0xc3415f83ef048d) (w 0x1642d6849f093a 0xda435084cf0d9e 0x166271836f06e2 0x29821f7c4d90a01)) (q (w 0x17b420983ef016a 0x2fc41f086fb0e6a 0x2c438a8683005e 0x1c8c017868e87df) (w 0x17b42548bf10826 0xfbc37c873307c2 0x185c23e847b1612 0xc34104849f0946))) (q (q (w 0xdbc02c86bb0162 0x25cc4a5864b00ae 0x16625584e3193a 0x6ea1f7c5a70bd9) (w 0x25c2a8405980b2 0x205460787d28377 0x2aec0dd85890827 0x12760e485890af2)) (q (w 0x81c1868b4304ed 0x9041b4849c8953 0x252c2bc85e50952 0x12ac0588a5100ae) (w 0x9022d6c05909c6 0x185c24f830d093a 0x294405885ad1612 0x252c02b836909c6)))))))) (q (q (q (q (q (q (q (w 0x29b224ec0590956 0x29ec64687150e72 0x163424e86a1012a 0xda427184ab00b2) (w 0x192c02b836f06e2 0x1f8a02cc9731296 0x12762818501016a 0x1d9a2d6ca570a05)) (q (w 0xce645b876f0672 0x1a4e3b78c0f0ed1 0x15c1b489730fbe 0x1c8c52c88c48e47) (w 0x15c1b489730d26 0x24cc61d8a888e47 0x19dc3c28983032e 0x1a4c39187a90c8a))) (q (q (w 0x15c1b4897300b2 0x2f04245876a80b3 0x2972245c3cf0956 0x19de02b84e30956) (w 0xc2425185cd1611 0x10c33b893901de 0x18dc02b84e30956 0xfa424580590fde)) (q (w 0x16f42f1448b8a6a 0x173649e8a130b5a 0x141466880ef0fc5 0x1bfc2f3846507c2) (w 0x133c33e869d0e16 0x245c489469389c6 0xc4c077876b1782 0x16942f383e70952)))) (q (q (q (w 0x128a385c5e50612 0x15ec158830d0ac2 0x138c02b83090c06 0x1c2c38147238956) (w 0x1e2439187dd06de 0x2c242e684d309aa 0xdbc1b884e30956 0x122c3f5863700ae)) (q (w 0x1f7402c87ef07d2 0xb1e16388dc8917 0x117c0778b7b0d39 0x16b428085a70fc6) (w 0x138c2558a130a06 0x15c1b7837106d2 0x169c1ae86568e17 0x1a8434e86d90e67))) (q (q (w 0x1e240b98c028fbf 0x141423187de918b 0x134c1b484e3118a 0xdc41b7870b09aa) (w 0x12ac31b8b0900ae 0x1fbc3ee848b0fc2 0xcec213448b80b2 0x109c5158782884f)) (q (w 0x1e841aa81331052 0x2fac31a86171032 0xd8c27184ab1612 0x109e02b836900b2) (w 0x13143efc0ef196d 0x1e417f88b70ede 0xda427184ab0f1a 0x22de02b83e900b2))))) (q (q (q (q (w 0x11e42bf898b0c41 0x1c2c26984d5091a 0xc2464e866906de 0x19a625584e300ae) (w 0x16433487df0f05 0x22dc19d84c5084e 0x109e25584e307d2 0xbfa272c4e50f09)) (q (w 0x15841584427884e 0xdc453d86030ab6 0x156e271830906de 0x175425183090ebd) (w 0xcec3de878301de 0x12ac40c82ff12ba 0x17542ad84a28e17 0x1a423afc4e301de))) (q (q (w 0xf8437c86d90e66 0x1332399c3130ac2 0x15742d583e10df6 0x134c39984990c42) (w 0xda42ad85ad09aa 0x327431b848b084e 0x12ac5f580570612 0x1e43c6430989c6)) (q (w 0x302c0f4877287c3 0x135435d86928933 0x12643bf85cd0b12 0xcec3b283030462) (w 0x394186833907c2 0x1d7c1848cd109ba 0xd8c2558c9d17d6 0x122c213870b06de)))) (q (q (q (w 0x15c1b4837100b2 0xc2624582ff09c6 0xfa4213c4c50919 0x11e430b8b090ebe) (w 0x138c3c180ef093e 0x122e255805900ae 0x127c1f48479084d 0x15c077875f0933)) (q (w 0x12ac271848b17d6 0x12ac27184988abb 0x12641f387748933 0x81c1ed856104ee) (w 0x2fac2f289ab0946 0x12ac18484e30916 0x181c34944998aba 0x138c2ad87e309ba))) (q (q (w 0x156e1b7837106d2 0x101c574807d0fc9 0x11743b489230ee6 0xa8c11289ee8ac3) (w 0x5cc0a481330152 0xbac13b85610a0a 0x1fc1fe42258bca 0xf9c112407f87b6)) (q (w 0xd8c24c80e50462 0x1dbc3b280ab00fe 0x122c5f5855b06d2 0xb8402c85e1060e) (w 0xc242ae877500ae 0x1d32112c4ab09c6 0x1c8c310877f08f2 0xb843ba82250c06)))))) (q (q (q (q (q (w 0x15742718beb0c6e 0x89618484ab0916 0x8941f484c50cd1 0x89624584e317d6) (w 0x1ef4151c33f1239 0x1aea245c3630cee 0x126615187bd0b1a 0x203420d85ed1611)) (q (w 0x1c5439c860709b2 0x127435080950fc6 0x138c1b4837106de 0x295459480868abb) (w 0x21e260887b1966 0x1a1a24cc4ab0931 0x2c242f284a90af2 0xc3424f84790c2e))) (q (q (w 0x21c42184630932 0xd8c2ae80ab0162 0x53c02c88190bc2 0xda418482e1020e) (w 0x89425584e300ae 0x20642458224810f 0xc3602c805706d2 0x16418680870f41)) (q (w 0x8940cb87a0810f 0x16402b83691032 0x3441974087810e 0x169c34686af01c2) (w 0xbd417b89430056 0x11f4078849e861b 0x25c00b83cc81e3 0xc243d189510cee)))) (q (q (q (w 0x52409c89150392 0xd8c11282a3029e 0x19dc3a1432f80ae 0x1e14245c8350f26) (w 0xa8c197878709ca 0x15c1b18309044a 0xf9c2548240865f 0x1e4c33b80b114a2)) (q (w 0x15c27287850ab6 0x41c17080590bc2 0x21c5f585e5044a 0x1266255830909c6) (w 0x2a0c12085790951 0x179402b80b114a2 0x12ac271808717d6 0x8c12442418cee))) (q (q (w 0x1b3c2c680e1057e 0x1a84267855b0d52 0xda41b8836f0482 0x8940838beb00ae) (w 0x21c17080590bc2 0x12ac46f84e301e2 0x26e439642418612 0x9043d1892315d2)) (q (w 0xd8c151832f0932 0x1e32120c057044a 0xc34120821b8436 0xdbc24e84d509a6) (w 0x2fac02b836906e2 0x17841128107010e 0x138c18482e100b2 0x1c8c2c942418956))))) (q (q (q (q (w 0xb441558269102a 0x1e43ac88f70f52 0x17941b184f70f1a 0x134c1208beb061a) (w 0x21c271849d09aa 0x1642f08225020e 0xdc41b7830905c2 0x1e6255805706d2)) (q (w 0x1c8c3c982330f39 0xd8c2c980430ab2 0x237413482cb0bca 0x65c2718beb0f0e) (w 0x15c112824100f2 0x122c24c4057810e 0x1e1c02b84e50f0a 0x8941208079032e))) (q (q (w 0x10bc04840578612 0x188c4d840798472 0x9dc0938207013a 0x8e41708307002e) (w 0x1e41f280970bca 0x1972043c057097e 0x2463228ab90076 0x1c9c3c382831491)) (q (w 0x49e33c87fe813b 0x16e433d89af1135 0x1e1c386863716ca 0x162425f81270f42) (w 0x1e744ef809d034a 0x21e02b8087013b 0x49e2618471179d 0x316428e87930f3a)))) (q (q (q (w 0x160c10888990562 0xb8402b80870086 0x185424d866c810f 0x8442b485651142) (w 0x19ec28942418b06 0xda426d878d034a 0x12fc043866f0cda 0x24213bc61500ae)) (q (w 0x19ec00f40918a6a 0x26ac06583f908ba 0x11f424a8497034a 0xdc431084db0f1a) (w 0x19bc13b866d06d2 0x163404887a10c6e 0x90403c8793095e 0x1e3c02b84bf013a))) (q (q (w 0x1e1a00fc08705c2 0x1fea03cc03b14ea 0xb341d184bf0342 0x21e19f81a50f0e) (w 0x21c3c687270181 0x15c00f878500f2 0x229c39e401f8f1e 0x1e1c25f890111e2)) (q (w 0x7e00f878900ae 0x1e641684bf114d 0x232a043c4bf0925 0x19d455b4091897e) (w 0x9e2065c057013b 0x16f42dd860f0bca 0x26443c9879d08e2 0x5cc08a804f00aa))))))) (q (q (q (q (w 0xb544e783a90f0a 0x1e3c2dc867b135e 0x906077878d0c6e 0x147c34584e9093d) (w 0x2d442a184590c36 0x9de25980ef0b12 0x1e7413b827b0f09 0x284c1ae86dd1322)) (q (w 0x1e3c02b82410cae 0x1e8431b82eb0966 0x7c3b2878d0196 0x1c62cd80708197) (w 0x1e1a065c0cb0f0d 0xc1c065838503d6 0x19ec01f40cb803e 0x1e3418381730f0e))) (q (q (w 0x1e242ba8b2306c6 0x7c3b280ef0196 0x10ec1e4403f80ae 0x19ec1d342418cae) (w 0xd14027811502e6 0x1e3c18382390efa 0x1d942ba83631356 0x19ec3dd42778f12)) (q (w 0x9ee1af868c84f3 0x10ac06c8a350f2d 0x97447281ed0e7a 0x95c143428384d2) (w 0xacc2f882830bee 0x2a43c3826906a2 0x9e416f83a50326 0x454022867b05b6)))) (q (w 0x37c13b8785007e 0xdbc10380ad01ba 0x26ac3c6836306e2 0x32c3c48b230aea) (w 0x7c3b280ef0966 0x1f80ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,9076626847213192265872),(6,1153027619761234080),(9,128657491853445),(10,16577380455),(11,15638241382),(13,128657491853459),(14,128657491853475),(15,10469695543),(20,14647012050794031783949),(24,1062975417752035430),(27,125357748953229),(29,17249050677),(30,7121267467952061620326),(32,131407344418919),(33,1630311),(43,6510272567),(44,139094731186231),(46,7969822190145161535621),(47,70124191570778093304029317),(50,1044945627757355141),(51,55617339674526364304334921),(53,4612149937022125400117),(54,7416419880579332604062),(56,8449581673792694190232),(57,900803498022609028),(58,900812294115631236),(60,89070710587488),(63,905332932817387607),(66,108312365498509),(67,13154590816),(69,118759403888793),(70,20771297054831297478852444382684422180),(71,27769512459143992362134584934504554777821560504324),(72,14698094688),(73,135255098613915),(74,222654191878160),(75,15369789542),(78,2072672),(79,15772442726),(80,131406874599526),(82,17282053283478733099583598636000542724),(83,737844303674773939675023573027),(84,11678236816),(88,436900846807162889),(95,900812295256481924),(96,297273313561337909),(98,1278076),(100,8560230603689764896913),(120,423386749323370515),(123,84023517550922875531362322),(125,2545947952736230473752),(129,86871620378770),(130,100066162565266),(134,3283813212085119524889),(141,2435208936549068742660),(143,55617340003333672759754888),(144,945857636909392019),(147,1031434828875243616),(150,27204004155144889711083524),(158,120409476751519),(162,12148088985),(165,1031443075414007910),(169,396351403905458184),(170,29017724844893169674207256),(171,34088551702555),(172,1126035162478100684),(175,119687235224578136406892576),(179,101167351996575),(181,1107991623487529117),(182,137453584621731),(183,1107986675685179551),(193,31133418946813199529615398),(194,9076843043636752203878),(195,972878686796849288),(198,88521357631584),(200,88521357598816),(201,106113677910112),(204,88521223381088),(206,88521223315552),(207,106113677893728),(208,972883633726759057),(209,88520954880096),(210,106113677860960),(211,106113677795424),(212,5940563246247708852321),(213,1031429879932010560),(214,4501442451529577734164),(221,1062977070777532518),(225,75566940379783134308384871),(226,12282405017),(237,20771398479256600140790525060318380036),(245,864791196161384600),(249,3837386676579804274711),(257,349851150322732643169124576812221304438792),(269,9298023792243294838837),(270,1017909734395904163),(272,125908578541749),(274,83569393983543),(275,100616656707686),(277,96218475946086),(278,100616522457190),(279,100617059360870),(280,104464141959315),(281,1031434828875374745),(282,5071186779644190955904848104808551),(283,819750800901554279),(285,4611978786491718869033),(288,97927603624297525290696708),(295,68726725025845),(296,247725469846380563),(305,55617339989819574940057736),(306,32039855021072293331976208),(312,1153027619828375705),(313,137454725636271),(317,37480611523162883175743549),(318,9076870065234516426854),(324,564561111473924030507882152068),(326,119858378547347),(328,10604380207),(337,869299193029853337),(339,130306759041148),(341,9445764386822726983849),(342,4612122915974922444832),(343,7527127361120990593048),(353,869295345007591577),(355,869292046204280985),(356,11879653534),(359,97318390276254),(363,3800448163983198445641),(364,10403119255),(367,1153027620230799456),(375,2056421),(382,3837359656632313913361),(386,436900846807425041),(388,53332152868916),(389,140750441865369),(397,139103590260789),(401,75566940379783685070979175),(403,100067035111527),(404,7121267468501817434214),(412,833265441161150488),(428,75566497657920417745354906),(432,553984540038111284),(444,1153027619291390109),(445,29319144566479895058849804),(446,855784545655636070),(449,76168968148188647481917488),(461,77680605177708426292412569),(463,2072812),(471,129204428808259),(476,108312768168068),(477,109412279795844),(478,116009349562500),(479,124805442584708),(483,1459208065542299652),(486,1044961022799724708),(492,1026932878649892996),(495,179226167279687),(496,1135012665723715625),(497,179227241136199),(498,1638599),(499,15638012006),(501,8707655931444424056965),(502,3800484182882397790244),(503,1648378493828644910),(510,14094508231),(511,1153051261073432752),(512,257520848017082000808675057681),(514,65289410742128095838478472),(515,8560226109437932511365),(518,7969898771131109802080),(519,8560226105037402456160),(521,139103522553920),(522,1053962173263659154),(523,15705260236),(526,4021867644610805334082),(527,30829600855720030204313616),(528,112710814679172),(529,1053969871523299533),(531,115462143934561),(532,75564984997889723868692637),(533,120407396147332),(534,8032143720095996117442864393625632),(544,1783452393560875033),(545,70125002907716676024197145),(546,15906676860),(547,468396903785332753),(549,4575283480919508877378),(550,3542139679013033197592),(551,810742502202318995),(552,21762362033678585266511876),(553,163424709612943488351884935172),(554,1801468439659954180),(555,2435204423603391184900),(556,468429892825489444),(557,6510305342),(560,2251609940124851391568268228935710),(562,1513254010118275088),(563,1513262256791060496),(564,1153052361860161737),(565,118760007901341),(566,14027432032),(568,14027399264),(569,269902968419188930727979032594),(570,14026940512),(571,941364485729419361),(576,1787978535861379090),(579,5354774034573944441828098336489476),(594,217706389553168),(598,436899747228549145),(606,14564270176),(607,14563876960),(609,119310501748832),(610,119310434631777),(614,1783483732595408962),(615,213858098855952),(616,8560081976655387877385),(622,436899197540294726),(624,3579082731499056005151),(630,9076626847212990832787),(631,122610244640864),(632,14967062625),(633,215507366297616),(634,14967062686),(635,141304157175905),(638,815208713937502276),(644,141301808504928),(645,119311038685280),(646,141301808111712),(647,15089733919009159716885),(648,999917878492004448),(649,1153043564894355552),(650,1153043564357484640),(651,125907236135081),(652,1153040265822601312),(659,16577388646),(662,1049464070926041191),(663,15235047526),(665,1067478471247413351),(677,16980590821),(678,1139548161188864181),(681,15369576601),(687,9224434986983760363677),(693,128106594902118),(694,128108473950310),(695,8389156914),(696,15637749862),(697,16040943718),(698,34088551882774),(699,16040452198),(702,486445391383437348),(703,463922444504809545),(706,3800358072196287201305),(709,255046176163255514090701135897),(711,108313372303506),(712,109962437927015),(714,1071984266945257574),(715,1071967224515027046),(716,869295344202227814),(721,129757741351014),(724,490951190168395849),(726,436900847076179985),(728,454892702778204165),(729,4501446958981254103063),(730,1108014716520022118),(735,110025089009753898154172492),(738,8052418699641302172931672040947716),(740,1031440325292630162),(743,220455168622608),(744,1031448573240705188),(746,3579091737044815364113),(749,7969822202239789449352),(750,463918594536169513),(752,16911982642),(753,17614238565689255928777453519365193744),(758,1648378493627318318),(759,1062977070777794662),(761,125905692598374),(762,125906229502054),(770,3837386691973973581859),(771,436900846807654432),(772,436889297707253777),(776,8671014675663201566822),(792,74357387276285060783947878),(793,95119098536038),(815,1044943977483362406),(819,553999935684206630),(826,17249050720),(828,141304224292960),(829,17248559200),(830,224853215133712),(831,30225580640747787370250244),(832,1751958535203815490),(833,1769950939722170372),(834,1787965338231652356),(836,1805979736741134340),(837,1806001730732261442),(838,1837526928123854914),(839,1842008533760098308),(840,1769972933713297474),(842,15772000358),(843,3350793),(845,3911142140323983622210),(846,32039854976030799500132368),(847,16845414524),(848,215508507353104),(849,1801489334743490578),(850,2231322579063310909995678104272912),(851,2435123353312540377092),(853,3252501),(855,3350805),(857,3252503),(858,360328107062009881),(859,3350807),(860,9076667383459068715158),(863,3252517),(864,3285285),(865,3350821),(867,3252519),(869,3350823),(870,3219755),(873,1819489437118480400),(874,3350833),(876,3219773),(879,3350845),(880,3187007),(881,94019519832167),(883,4095654622002202001424),(884,3350847),(885,70125667323816988175024261),(887,1769956439830863876),(888,3252549),(889,3285317),(891,3187015),(893,3252551),(894,30830265051100523125858338),(896,77378373754332715907547288),(897,33551602663466231138893870),(898,217707664891920),(899,163426825565241273669977767940),(900,3911101602428839280644),(902,1769541),(903,2760999),(905,1837518131762454546),(907,3219821),(908,1338787602665688857101006006255620),(910,900808995714924616),(914,2474716445764982872746290024300574),(915,1135012669683114037),(916,94568872820868),(918,756693807639068712),(920,14497194117),(923,1026909785281298532),(926,89070912028804),(927,3984965150914137309189),(928,89070240825430),(929,125907571679334),(930,810737003167514676),(931,8449433037409784758374),(932,1126025815018365030),(933,6789226070776260657254),(935,9445804952204587901030),(936,828762947690102886),(937,100617059221606),(938,609136625364764877852272533606),(939,37937178124293),(940,1135012670756855861),(941,9224196281908314898534),(942,788225053888381068),(944,9445669824975655346272),(945,855785096552456294),(953,729666712316706840),(955,9445795925764081000544),(956,9298023804337721360437),(958,163424709428498568361369796612),(960,855784546662424678),(968,864780198695960640),(970,119688268377364150849388604),(971,128657491853468),(973,32040260867454665727688722),(975,8707894635969509474406),(982,819744202422255670),(984,8113944319593785572599656945696786),(985,119688268377361402070319164),(987,4612176961917619159076),(995,1134996176338190460),(997,309515538777255958974937939984),(998,855784545856962662),(1000,140750441750681),(1002,1108014716520284262),(1009,2361390425161636970512),(1012,2361466997901248151568),(1014,6752301057431114416230),(1018,87421711753356),(1020,3726688208735562776580),(1021,12953575568),(1023,17181941976),(1025,7416415369282788204646),(1028,108312969625746),(1031,1126000523767685264),(1033,58337423097463289532391577),(1035,1017922379719188582),(1038,140754468470848),(1039,137449759260816),(1040,32988905807891),(1042,65893098789592479042961548),(1043,25993897577256564964868112),(1044,12953460894),(1046,10872832132),(1047,8006756223334684565657),(1048,53332488675360),(1050,1026913084486623269),(1051,220701673193193488),(1052,1062977069368344687),(1054,1783461189653897241),(1056,137451906982058),(1058,32039854976030800775471120),(1059,11879686302),(1060,255035597656455968619560566788),(1061,9076653868810956382352),(1062,257522056869060610790890029060),(1063,12819243169),(1064,549492487027884063),(1065,106115691372688),(1066,3542139695506580029456),(1067,7121222428656917520524),(1068,32039854976030798694727684),(1070,12214337590),(1072,32039854998554296940249104),(1073,12215148598),(1074,4058752127208773902383),(1075,9224205301753295732888),(1077,1062963875027189893),(1078,2535603289261916225449469965516860),(1079,125908578615497),(1080,170161456337597891742990409770278081413154),(1081,20771337627079354755444987540480999428),(1082,13422567513),(1083,905324691513933977),(1084,98530701312902803938115592),(1086,4058752127206357917737),(1087,141574579910053047765160705234469172412420),(1088,824253850907336857),(1089,12953501750),(1090,240186966424658279866619338772),(1091,97311141642300),(1092,2535551293663280838448387866173458),(1093,32989040254996),(1094,1026915284316102803),(1095,2535464628188644617500902918660112),(1096,436884902144081945),(1097,454896551270432809),(1098,8560118005452541993105),(1099,1463728159052103746),(1101,1153027620231028896),(1102,31435871735624143372337174),(1103,1049448671051579432),(1104,4058752127205888016406),(1105,32039854976034099578814468),(1106,9076843043634604195911),(1107,1769619),(1108,13423018073),(1109,4058752127208773836841),(1110,9224371956382669725855),(1111,436899747296108576),(1112,950359038520238226),(1113,9076626847212990824594),(1114,579426064532722310988220752004),(1116,7416419880578258722952),(1117,1049449226176331828),(1118,8412440461270913384512),(1119,10335994003),(1120,15235481796),(1121,7121298997547969659037),(1123,11879653440),(1124,9113754549483296104617),(1125,1794264),(1126,396364600662204435),(1127,106114751733918),(1128,824251651280019603),(1129,8560158545546373832840),(1130,869295345141883030),(1131,981896881704902803),(1132,923333042776555660),(1133,7010591510957722460310),(1134,106114550341785),(1135,30240126828564),(1136,95118293155964),(1137,56631627382820),(1139,1044961022799585444),(1140,9113547357509070930072),(1141,945850490285146244),(1142,75565427746763591828676732),(1143,68726859243575),(1144,12148121763),(1145,824254399589310608),(1146,70126146975197199200444552),(1148,16778477631),(1149,1031425481348817032),(1150,1135006073687121981),(1151,9298023787845046935576),(1152,12148121733),(1153,1107991623554752662),(1154,8560118009301034098824),(1155,140754468774052),(1156,1859800),(1157,828762948495548566),(1158,1031432627436093586),(1159,2474716445462788333843278983217156),(1160,67076719566910),(1161,128657491828933),(1163,1794205),(1164,137449759285395),(1165,138002468020381),(1166,869299194036560032),(1167,8191210140627843129494),(1168,137451235827885),(1169,11611168925),(1170,12148121769),(1171,100615851286675),(1172,68726725156941),(1173,4095668131704727093314),(1174,125907571679401),(1175,129757741859017),(1176,137451235696797),(1177,14698152093),(1178,68725651243059),(1179,553999935549767716),(1181,3837319124235667931153),(1182,68726658211932),(1183,10846928735012479344649),(1184,35738288791561),(1185,8389492796),(1186,1067479020399337635),(1187,212945636025510547506212257796),(1188,59380540940324),(1190,129208187396292),(1191,328789163828871193),(1192,1026915284315185189),(1193,140750441873568),(1194,17181941989),(1195,1044961022799323269),(1196,95119232712848),(1197,1794244),(1198,12953493673),(1199,9445764404414980137129),(1200,982961267451935292378690527269),(1201,106115020128409),(1202,137451906982042),(1203,9445602261634255265888),(1204,855777398158975122),(1205,74355948493299905312555154),(1206,855784545856987238),(1207,4612172464368527048740),(1208,9297992278594801811496),(1210,3837377653436489867269),(1211,8707786537483153735837),(1212,752158319288533062),(1213,125907840114851),(1214,3800484190580187258921),(1215,9445795929614049452201),(1216,9445602264932790018144),(1218,8560262138234951237728),(1219,90713266470932),(1220,3246955742287815188500),(1222,29319956425911907836411924),(1223,137451906744464),(1224,15369412781),(1225,1126020316117876868),(1226,99516876472360),(1227,99517145063570),(1228,60480052568134),(1229,60480119693379),(1230,463926292795432998),(1231,391847256133091353),(1232,454893802491289620),(1233,4575269962973801185346),(1234,106114550341728),(1235,1126024165750923366),(1236,16577659076),(1237,30240126844950),(1238,137451705401495),(1241,1751936541212688388),(1242,499933647189983279),(1243,8389378110),(1245,1126015367845797990),(1246,792728653515743372),(1247,131407009308846),(1248,125909249630372),(1249,8389361724),(1250,945856537733341331),(1251,129208187396260),(1252,129207985578148),(1253,32989040255012),(1254,1071965574308085862),(1256,106115154387040),(1257,118779397026608462294097924),(1258,16040017982),(1259,3246910701343672049672),(1260,6789226034488282898505),(1261,99513050914917),(1262,1783485382936789068),(1263,454896551404675113),(1264,125908242833554),(1265,12818817118),(1266,34088551882790),(1267,463904850171043881),(1268,68725987008574),(1269,137451906875536),(1270,31435318297265438485389329),(1272,783714856452989024),(1273,495452590436966473),(1274,65964988037048598108723310276615749636),(1275,32040039493016631397171216),(1276,633883637500336694137533497496),(1277,15772139693),(1278,1071986469458567338),(1279,1062975420302393508),(1280,15369650309),(1281,828762947421708441),(1282,1026936177452802144),(1283,55617339971799128445427814),(1284,137451705573539),(1285,138546787393631),(1286,1053962173263970376),(1287,680091924392255496),(1288,3984965149811403948052),(1289,8389492828),(1290,562985691106394132),(1291,1126035162142490726),(1292,1031417784297619619),(1293,1076417492459208742),(1294,135255702675625),(1295,869295895434543206),(1296,1044961021390069924),(1297,4612145421877625978935),(1298,129757741654118),(1299,391843407506751513),(1300,119990499580043686068953113),(1302,495453140528439334),(1303,14698250387),(1304,15906521293),(1305,247727119315181573),(1306,945868633502228650),(1307,1787965339506991108),(1308,120409476751517),(1309,106115154387046),(1310,139104999407716),(1311,77682191642742458437296268),(1312,122060489244826),(1313,7416419876731041906841),(1314,31435871632023757810442248),(1315,105563585749045),(1316,14094114912),(1317,128658230165701),(1318,57430765657768411845165206),(1319,3800358068347996520473),(1320,436897548205432849),(1321,810743051421196340),(1322,2056408),(1324,2072629),(1325,2072769),(1327,945815302355853348),(1329,128657491853484),(1330,1053962173263904832),(1331,3579082729848245305361),(1332,1053962173263806516),(1333,16980484314),(1335,3579064689608527872017),(1336,32040113316021723254341648),(1337,17181941869),(1339,463926291855884326),(1340,463926291654434857),(1342,32040113316024472503337006),(1343,118754168840228),(1345,3837359664326949240849),(1346,486445391383273513),(1348,1053962173263708200),(1349,8187830322),(1351,8187551775),(1352,292768063391211537),(1354,3837233542096906035205),(1357,12953510069),(1359,3837251552646923583513),(1361,468400752277372933),(1362,3246919713490326421521),(1363,396351403905458196),(1364,128657491853398),(1365,16846201029),(1366,486445941138989091),(1367,3984965149811403989012),(1369,1139541012483833908),(1370,436884902009765913),(1371,2097405),(1376,1062975421308764229),(1377,115462211051653),(1379,468400752277348360),(1380,3837377657284981891077),(1381,1062975419295498403),(1383,30225580694790982898696196),(1385,51987721358538431929761808),(1386,31433584114150981452881941),(1389,3579064697305511960584),(1390,292766963879583761),(1391,3246847647099859902472),(1393,5638727773255976118991888419274760),(1396,95118494507141),(1397,35738154827823),(1398,35738154819625),(1399,2109588495269298967992738181750792),(1400,47152018080079915230937104),(1402,495452590638030889),(1404,486447590608248900),(1405,33551602663466231138893873),(1406,499956736397221924),(1407,1153027619090071615),(1408,8707732492637753811089),(1409,1031423832014233746),(1410,34088551850031),(1412,67077592064087),(1413,67076518060087),(1414,55617007930405251917725829),(1417,1769950941131726852),(1419,129203757678755),(1423,3911146645022183063623),(1425,35737819324438),(1426,31435502800738821360656454),(1427,137451705442451),(1428,76171550863537540275667068),(1430,1062962225491771532),(1431,25994561772653001140486148),(1432,436899747295928351),(1433,1744450650623804191919751550877700),(1434,53330676514847),(1435,31435318297265438351237145),(1437,436884902143983641),(1438,436899747296108624),(1439,17181941979),(1444,7382745179),(1448,1482789),(1449,138004078985426),(1450,4612172464368527310884),(1452,16846201048),(1454,15369699461),(1455,1720389),(1457,15369699529),(1458,3984965149812410720297),(1459,3984965149811873849380),(1461,982962173850994471634034958354),(1462,119990499580043686068912153),(1463,436884902009708561),(1464,423388398658183238),(1467,68725987041340),(1468,418884799030812742),(1470,3247018808627530489881),(1476,3800452665933491224649),(1479,4612145421877625995324),(1480,3837377668281373466665),(1481,923333042709495965),(1484,14647169694375189192722),(1485,91882088771732427979923472),(1486,3837377668281373466660),(1487,454917992216961065),(1488,468430992672432175),(1489,257522055983544829412792107032),(1490,31435797849553812184178712),(1491,972878685253345416),(1493,2804229396312455528452),(1495,68726658211900),(1496,454892702174224403),(1497,12953493657),(1498,16845996156),(1499,3578997135614587117588),(1501,8560118005452542083217),(1502,1026919682362613907),(1503,3246955748884884955141),(1505,1859780),(1506,3578997148809330630676),(1510,1004385735937810514),(1511,1031443075883933894),(1512,163424407381515613989675089924),(1514,6789226070776596390038),(1515,15772000410),(1516,12282405033),(1517,100617462054952),(1518,70126146975193350909665413),(1519,67077122039855),(1520,127558718136453),(1521,8560118007651766509701),(1522,8560118009301034123397),(1525,8389509214),(1528,31435650374687562141933576),(1532,3579082729848782200849),(1533,1026936177453236356),(1534,1107986675685253289),(1535,1107991623554752678),(1536,1112518865903722660),(1538,3837377684774920298501),(1539,26598766378484995591405585),(1545,9224480048271821783237),(1548,129757741654169),(1549,1062977070777958596),(1550,1062977070777917636),(1552,1053954475742699653),(1553,14698127500),(1554,463922442826866729),(1555,463901001746030614),(1558,391847256133115929),(1560,563005485268705340),(1561,1026920777310019647),(1563,10256777044239291965461),(1564,688321261383786147337877004296),(1566,137453651869853),(1567,14698397853),(1569,30239120105491),(1571,1053967671761666148),(1572,3579064689608527888401),(1573,8188051503),(1575,10738720925),(1576,15369412771),(1577,252559717282696764447053201412),(1581,31435650374687562276347921),(1582,1053962173263577112),(1584,1062975421308838021),(1585,53199119402182096639008866),(1586,4827797863492606607893446817030214),(1587,609124534778335603159515463830),(1589,8449590678241492107427),(1592,6789163013784072274065),(1595,70126146975197199670255779),(1596,14899962013),(1597,36876148667408661332197442),(1598,292768064666460199),(1601,9297969753445880012840),(1602,869295345208893593),(1604,2023620),(1608,2072749),(1613,1067472972145844310),(1614,6510280771),(1615,900805694293991495),(1617,3984965149814424313933),(1618,29319919527920163474628669),(1621,3837377660034230853640),(1622,463924643527991334),(1629,63475874371180876157657220),(1630,4021714505177285935108),(1631,88520887820434),(1633,13221929093),(1634,139103590424740),(1641,135255702651090),(1650,549493036850831410),(1657,68726725288027),(1658,120408067317917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d428a893309e9 0x67c1bc83a90ff6 0x313c414403f8cf6 0x15c01fc19f007e) (w 0x32e25e8036815b 0x95e25e84710a31 0x20da13bc4750ff5 0x3944d5415182a2)) (q (w 0xa0e48b828c84f3 0x1d1a158c4850779 0x8ce03782330086 0xafe0d181910151) (w 0xb2e21d843707e5 0x16ec04689610f29 0x19642c384d50cae 0xf6194803c811b))) (q (q (w 0xc3641783750545 0xca603488530745 0xcdc1cd881304b2 0x6844798128865f) (w 0xcbc11188dd066e 0x160444e41a1861a 0x204a186c4af07ba 0x360d0800d058e)) (q (w 0xc820d0c59d0fd5 0xcdc125806910a6 0x2374092424b801a 0x1f22163c33711aa) (w 0x1f22197c00d03da 0x13b4197871d03be 0xcbe006824d066e 0x123418f882f0745)))) (q (q (q (w 0xcdc1978627058e 0xb1a12ac00d04aa 0x12fc097431f81fa 0x27643e7432f834a) (w 0xf400681ed066e 0xd7e12a8337065e 0xf41bcc33713b1 0x1f3a01ec337065e)) (q (w 0x3401e874103be 0x16841af831f04aa 0x98418e83a2807b 0xcdc16380ff119e) (w 0xf601e88d311ba 0xca212ac4750a31 0x94c19b824b0232 0xc82006c00d007a))) (q (q (w 0x31dc16480ff0702 0x47a01ec337043e 0x242c05441198582 0x189c192411f8276) (w 0x47c05480db0702 0x149433f411f9216 0x2a2125ccad133a 0xa7c5e842538702)) (q (w 0x2a45ea87408583 0x242c4938c71161a 0x1d02163c799066e 0x4743e7892315d2) (w 0x4763cc82c7124e 0xfac1428c231935 0xb3c03e873103da 0x249c49180ff0e82))))) (q (q (q (q (w 0x4743cc87cf058e 0xb1e6388788823b 0xdfc19b83810152 0x1d1424289c4863b) (w 0x1e241638b0d0152 0x236c1908223066e 0x32218ec337063a 0x1942058745043e)) (q (w 0xc7e03483370982 0x267410382dd04c1 0xcdc021831f0fc2 0x1fac08e831d01fa) (w 0xb2413042dd80d2 0x197a18fc223066e 0xf943f0874513b2 0xcdc18f806f00c6))) (q (q (w 0x16843f0431f823a 0xdfc192c96d13b2 0x3fc07e8337063e 0xc9218fc11d063a) (w 0x127c30b867106c6 0x12ac18e80e5066e 0x1d2a192c11d09c6 0x2a4034832505ba)) (q (w 0xc7407f8337063e 0xf45ee874485bb 0x167418fc3370592 0xc7407e80ff05ba) (w 0xb1e19b82c685bb 0xc7603784c31309 0x68401e811f0e89 0xf61638535066e)))) (q (q (q (w 0x3f407f81a1063d 0x49201ec535007a 0x68418f80ff0322 0x3c29a82dd066e) (w 0x96201ec03d00c6 0x68c05482230592 0xb7425f8ba7025e 0x26a45fe411f866e)) (q (w 0x3f4008811f1012 0x4bc0d180a90256 0xcdc16e84bf174e 0x1d1413187be8023) (w 0x4ac5d380fd0022 0x4616e84bf066e 0x99c0e382891181 0x28c167822303be))) (q (q (w 0x47c4538744823f 0xb7425f803d0f7e 0xf6008806300de 0x2a407f81910251) (w 0xcdc0088069007a 0x1a32008c2dd097e 0x19d4330403d8d96 0x47e1f2827c80c7)) (q (w 0x172092c2d11485 0x17626083d1080a 0x1ca097c5a10639 0x64102825900da) (w 0x32fc0d38165001e 0x1b619983210756 0xeaa0b2c8e917fd 0x12020c8c67b134a)))))) (q (q (q (q (q (w 0x144a0d0c0d501de 0x1f4a102c199097e 0x98e2c485830296 0x21b2144ca9b0f7d) (w 0xd4a163c4a10c2e 0x295424984850b1e 0x24dc48842cf891a 0x18544ea89fc85bb)) (q (w 0x98c2a485450b72 0x20244898995037e 0x123424984850782 0x33d40e4814b0fa6) (w 0x224430383608297 0xcb43e1817f1222 0x138c3b482638f82 0x129c25e84c100ae))) (q (q (w 0xbfc17587c50296 0x29fc3e9414b8f9e 0x52c0e48221063b 0x89427182628297) (w 0x12f426087690f9e 0xbac3e2814b094e 0x1d6c1a3414b85fe 0x6640cf819d197e)) (q (w 0xf0401b82dd029e 0x1f4c2c3831d0926 0x121445887cf0f92 0xbfc0e4848d0c56) (w 0x229c39442218296 0x88611081e903fa 0x188425080d30f35 0x238c1ee85e70416)))) (q (q (q (w 0x914103827d0a3a 0x13a43b485e500aa 0x18dc4db84bf0cde 0x8962c384a713d2) (w 0x1f5c131ca6b0cc5 0x18ac2428995044a 0x72431684790c4e 0x1f4c11087c919ea)) (q (w 0x8960a583e50f9e 0x2a44cf87530f81 0x4cc16c819d0ed2 0x23ac0a784bf0c3a) (w 0xdc16e88e30a8a 0x72424883c10072 0x1f243e985870f9e 0x52e0a58221044a))) (q (q (w 0x334a110cb5f11c5 0x4d4475409f813e 0x7a40fe8729090a 0x7143df414b8296) (w 0x1f3c4958b0883d3 0x12f43e5822589a6 0x2b744a189c3059e 0xb3a13ec6370f8a)) (q (w 0x2a0c42242dd897a 0x80218ec5830bce 0x165c531840708d2 0xc7423085a507ce) (w 0x1414269845d00fe 0x138c25685e50c0e 0x13dc25c87cf1612 0xdb413e838905ba))))) (q (q (q (q (w 0x52c67a836306d6 0x1f1418181c90c6e 0x1f5c0f487690f7e 0x2f643c387a30f86) (w 0x199c339407f8f7e 0x17ac107836b17be 0x9f618187be8403 0xb762a5888d1011)) (q (w 0x2f64322826312b6 0xc763df807f04fa 0x18bc131c48304c5 0x1fc13e831d0382) (w 0x190c4898490863b 0x124218fc62b0c82 0xc641a981bf05ba 0x9f418f831d0c4e))) (q (q (w 0x1efc03f8bd905fe 0x161c1e084fc80ff 0x146c50b87d30922 0x14cc331427d8c5e) (w 0xb740e0830285bb 0x1f2413e854d0f7e 0x9f63df862f00fe 0x1c242bf84e300c5)) (q (w 0xf144f9820b0bce 0x1f4a031c51d133a 0xfe421980630a96 0x2f643d1805507ee) (w 0x12bc1ee81c50ed2 0x9f429385810f9e 0x98c3df807f0f92 0x52c18140638c8a)))) (q (q (q (w 0x2c0a131c7870297 0x1efc3c38303164e 0xb763e982ef04fb 0x33c1be82d701f1) (w 0x39435984590d36 0x1f2c5d78989022a 0xe1c1c587051386 0x9144a782070572)) (q (w 0x1f1416e83030392 0xdb402a858d060e 0x1efc25d826306d6 0x1f0c3df826306c6) (w 0x7a43b480630fae 0x1efc5ed807f0f92 0x1a4443825880c7 0x89c4b6800b06c6))) (q (q (w 0x1e8c19b87c30a4e 0x27cc46682c080ff 0x1fc28e899d07ba 0xbd401581c9039e) (w 0x12bc18387c505ee 0x1fe03187a3023a 0x7a64ce82c113e5 0x89c005816f140d)) (q (w 0xb9460281e90a4e 0x1f1403f861d05c6 0x4742c38337060e 0x1d6203fc0630f46) (w 0x18c03f816f94b2 0x9660b7806280ff 0x87c39485a100c9 0x1bc19b88b90086))))))) (q (q (q (q (q (q (w 0x7241e08b9c80cb 0x32f212fc25f0812 0x2d9c17182e50eae 0x97a160c2f5173a) (w 0x10c26080650b42 0x1bc19b80630af6 0x9643d1807f0f92 0x15ac44a800a80cb)) (q (w 0x1f240328527044e 0x1963d1833700fe 0x13b400586311775 0xcdc293856d044e) (w 0x23d40fa872880ff 0x13b400580691776 0xcdc44a41f5866e 0x94c19042598f46))) (q (q (w 0x78c10e42539216 0x3fc07e80a90e52 0x18944ab825904a6 0x1f4c3d1833703ea) (w 0x1943e9859d00ca 0x16743e941e38f46 0x1ca20fac7a300ca 0x32b428d88d112ae)) (q (w 0x47419b89d9057e 0x81c03287d300fe 0x1e8c0f18223043e 0x8cc3e4407f83ea) (w 0x1943e987a300fe 0xb64051835880cb 0x2c243e7407f8206 0x18dc29a82248147)))) (q (q (q (w 0x93c3ac89c30f8a 0x1f0c0318a590fae 0x16a4263841c8207 0x12f424887c91826) (w 0x78e29a87c5091a 0x1f245b685a913b9 0x1894600892f0392 0x167429a874903c6)) (q (w 0x93c21e85b90f46 0x1d644e181030f9e 0x1f0c3b48a590fae 0x40e03280630f8a) (w 0x120c60e8a1d1495 0x153a0f1c59d0c4e 0x78c08186291556 0x1e8c2ce824f0b72))) (q (q (w 0x1f0c0318a590fae 0x159c14f82168207 0x7d61ef81e38ac6 0x208434186f90d8a) (w 0xd6c47181d7039e 0x14742bd84bb0966 0x1da425987ce843b 0xa7463e422580ca)) (q (w 0xa5c1c74233842e 0x11c430642538542 0x250c44482b50b72 0x1794129883d072a) (w 0x1a0c36282330aca 0x147416081d7039e 0x20845b583e90af6 0x283c195423386b6))))) (q (q (q (q (w 0xe4415e8363015e 0x1da43e1883d072a 0x966368822500ca 0x2bac3e28295171d) (w 0x8cc293822704b2 0xd6c2d0882116d6 0x1f0c03183070f8a 0x1f4c03287690f46)) (q (w 0x29643eb42338206 0x8ce031823304b3 0x23a12fca5900c5 0x2efc057862105c6) (w 0x1c1428e8b89072a 0x312c4db85ed107a 0x135c26484cb0cda 0x250c4e188890b7a))) (q (q (w 0x1c7c3688baf0c6e 0x1f144108b6b0e6a 0x81c5168226811f 0x1f5c3ac808e852f) (w 0x89411987c904be 0x1943b481030fa6 0x19618387c300c6 0x110438c89d70721)) (q (w 0x253c1718a37056e 0xbd43ab84bb00aa 0x5bc5c88add0582 0x1f0c2c481d30f8a) (w 0x2e8a047c06300ca 0x16240e987c502de 0x23e047806300ca 0xe3c51482b70881)))) (q (q (q (w 0x1c12081c7c50722 0x40c56e82259452 0x18c0b780650f8a 0x40e03182590f86) (w 0x16a41ee8b790839 0x1f142dc843d0f3e 0x250c257808f0fa6 0x1e1c49387cf07ca)) (q (w 0xfa4081816f0ed2 0x108c531423380c6 0x2534460848304bf 0x166c1e784c110de) (w 0xb5c11987c885af 0x40c3b4808f0fa6 0x12bc1ee82ca8467 0x10740e485a30f9e))) (q (q (w 0x18e431d82f50b72 0x163432c89350cb6 0x23c3e980650f8a 0x196119806302de) (w 0x1da403282d70f91 0x96404787d30206 0x20a41d4406380c6 0x23e51d87a280cb)) (q (w 0x143c33d830b0ed1 0x1c0c17c873b19e6 0x2bf430e851f0bda 0x254455684590a86) (w 0x1e8c03187c50fa6 0x25c308825e8207 0x28c34d416f802e 0x150c336851f0992)))))) (q (q (q (q (q (w 0x1f4c4a8810308b2 0xbac3e28a3b02de 0x28e31b80630caa 0x5ac14b86230851) (w 0x25244a888c70666 0x40e03183850fa6 0x188c13988b50e51 0x230c5f08c770c4a)) (q (w 0x231c199859d02d6 0x2602119c063070a 0x1f3c4148b090cf6 0x18dc03186231262) (w 0x70c19a82d884bf 0x18c139c9650646 0x40c119825f05de 0xbbc13941038f0e))) (q (q (w 0x5ac3d18a850fa6 0x1744531416b80c6 0x6fe13a81bf1496 0x6fe0df8a010e51) (w 0x150431084390e11 0x14740eb81cf05da 0x1f3c0df87d31292 0x189c3118841164e)) (q (w 0x40c2f3816b0c4a 0x1e1c32a8c3f0146 0x28e31b80631286 0x18c2c4857b011d) (w 0x1e8c2c1816e811f 0x23c3e98c3f0466 0x23e05182eb0f0e 0x160c3e48a250fa5)))) (q (q (q (w 0x1e7a051c58d0b12 0x28942d1844f07ca 0x13a45b8410385d6 0xf742d482cb083a) (w 0x1f3c0b5c7c5095e 0x14d42dc80a30f92 0x2b0c03f81c282df 0x18a40e0844f03fe)) (q (w 0x253460e85570c4a 0x5bc2cd83cf125e 0x16e43d182eb0206 0x19ec0cf825680ff) (w 0xad44a787688207 0x18c33d89810616 0x2bf442887e882df 0x12bc58489e91506))) (q (q (w 0x23432987cf0c6e 0xe1418387c502de 0x178a0b7c63700c6 0x12ac5418afd10a2) (w 0x40c32987cf1612 0x1e1c0b787c90582 0x1f4c4a885bd0b76 0x1f143d180a300fe)) (q (w 0x23c2dc863700c6 0x5f45478ad280ff 0x1404282843d09a6 0x169c2f5860d08ba) (w 0x18dc58484e30bca 0x1dda051c4b30b72 0x28c3e7416f8cf6 0x1da42dc85a102de))))) (q (q (q (q (w 0x231c1998763001a 0x1b2051c063070a 0x29dc29a867b040e 0x1f3c1ee816b13b2) (w 0x1d8c05187c90b02 0x1fc00688c70666 0x18c1758385011e 0xdd4031406d84b2)) (q (w 0x18e031828900da 0xe9c1d281931051 0x191450b406d8cf6 0x23e2c68a9e80ff) (w 0x1c1a051c67b0759 0x160c455416b8d42 0x6fe13b851482df 0xd8c0e0c9b709b6))) (q (q (w 0x8ce174825083ff 0x8e011802b0489 0x94631c863b0999 0xaca12bc6b301ed) (w 0x3c43e742598aee 0x41c10286a709b6 0x3c603187c10f8a 0x3c2102c4af0f9d)) (q (w 0x19ec394802b035e 0x1f0c5ae88a705ea 0x15c17b80c1097e 0x18c3e082e10f8a) (w 0x3c63e782050f0e 0x2b63ac80ad0f0d 0x1f3c03187c101e2 0x170c11a801681e3)))) (q (q (q (w 0xf4c53183cd0116 0x124c46587291606 0x2d744538a551212 0x18c3e08057097e) (w 0x3c63e780f10f7e 0x146211accc307b1 0x6f422e81a30406 0x72440483fb00ea)) (q (w 0x61c18080450066 0x124c1e08627114e 0x12fc1f4848d0116 0x61e1b482628067) (w 0x25f4019833b0f86 0x15c25f808b0f46 0x81403187c10f7e 0x3c43e985870f9e))) (q (q (w 0x18c05687c08067 0x2ebc29d88708117 0x73c2c386371286 0xcc170808b05ea) (w 0x1f043eb80f10fa6 0x1ffa019c7cf00c6 0xcc02c84bf0cea 0xce3e780630f82)) (q (w 0x18bc2958a2f0e51 0x22e1eb84831556 0x22e04586230a95 0x31e426d89e3187d) (w 0x1e1a056c7d70f0e 0x2b2078c7c3007e 0x1f3a045ca4b0116 0x2b603187c100ae)))))))) (q (q (q (q (q (q (q (w 0x1efc591803f0f85 0x1f043e780ef13c2 0x2b4248848500c6 0x22c01987690f0e) (w 0x124451882348067 0x18c0c387c0807f 0x188426586588117 0x68e36384a4830f)) (q (w 0x24f432a85bd0d19 0x8160bb84e08407 0x1a143cd804b07ed 0x310c18783e305ce) (w 0x133414f85eb0df6 0x29c41b784df0cde 0x8d625a858700ae 0x45a12fc0b710a9))) (q (q (w 0x98e1e3802d004e 0x3ac0ab84e702c1 0xec04587be82af 0x2e64053408b956e) (w 0x13cc25286cd0d06 0xb844d589e502b6 0x5861b38310814f 0x52a139c3651369)) (q (w 0x23f413bc27d06c6 0x1e1c04583850eb2 0xa2625e8b6284fb 0x1f140604297815a) (w 0x1f24019864704fa 0x9f603187c1052e 0x191c13e82770f7d 0x1e1c14b87c90066)))) (q (q (q (w 0xa4c05981508067 0x27942ba838f0722 0x52c3df88fd13be 0x22c3c380330fa6) (w 0x1f041b480630f82 0x3394266403380c6 0xbd44e189610a76 0x18dc4a185bb0b7a)) (q (w 0x22e4ff849080c7 0x21ca0a5c68302d5 0x3bc61341518c36 0x231c2d0860a82d7) (w 0xc4c223887e84ef 0x1a0c58982a1039a 0x310c1ef86f913a6 0x16241088af514f2))) (q (q (w 0x416242810484fb 0xce056803301e1 0x2b60bb837102ad 0x2d542a184d50ff1) (w 0x1df2078c2f301ba 0x131424941579592 0xa5e18487e682ef 0x165c08f42d78fb2)) (q (w 0x47e297822d0a4e 0x2fe09480bf0255 0x85a094c18d13e1 0xa84432412b853a) (w 0x34e06984a0853b 0x254250815d0afd 0x78c5e886c908fa 0x5761ee8563053e))))) (q (q (q (q (w 0x5e60bc818109e5 0x1ed216ec4df1691 0x3b434e4309823a 0xf745c484a308f6) (w 0xfe405a81148617 0x3942ea430f80a2 0x16b462585e28633 0xc864238824863b)) (q (w 0x452191c2d50065 0x16b427943258166 0x13ac33843299896 0x124c1e8882c865f) (w 0x248c5298a551232 0xcc25d87e1094e 0x1ba41b943478f12 0x2d44f643598d1a))) (q (q (w 0xd7e48f80a8816b 0x26c0618905046d 0xca061c4770192 0x6c1dd40c983de) (w 0xca009c01d0026 0x13bc414401d83ce 0x19ec20786130a2a 0x7be238876083cf)) (q (w 0x255211bc7430065 0xd6c06043618cea 0xe6e2ce88c886e3 0x12421d3c0110fb1) (w 0x174c01940d981b2 0xeb649280328757 0x18dc5ef836b171d 0xef60aa86708777)))) (q (q (q (w 0x53c398850b10d5 0x245c14680830ee6 0xef41b182af1246 0x250c2dc83bb0eca) (w 0x1e0c01986370ee2 0xa0c41643bd813a 0x1d943b589231202 0x2741c288ff0507)) (q (w 0x2faa1dec3bd0066 0x60427d88450b4e 0x60626a838f072a 0xf261c584fb0ce1) (w 0x53c43580c7101d 0xa3404184211236 0x1db44918c3f055e 0xf241c8836306d2))) (q (q (w 0x1d942dc80330302 0x1dc45bb86591286 0xca0c0c637077a 0x192c0c088ff0506) (w 0x32443c14181870a 0xca0c0c0330302 0x6043b741f983f2 0xabe4c880328507)) (q (w 0x2cca1decaf50efe 0x19f438842338466 0x248c6308772879b 0xcc3b282310ba6) (w 0xd8c072816f0a36 0xef43b589e7184e 0x8c29286a6877b 0x309c17b80cf02de)))))) (q (q (q (q (q (w 0x101617082110b06 0xef61de8af50efd 0x8c577829508a5 0x2cba203c10b0212) (w 0x216a204ca4f1546 0x160c57a88a101de 0x29ba205c3bd0422 0x1bfc341867d0046)) (q (w 0xd8442f440f8df2 0x25436943618816 0x7741798240883b 0x1a3c4d986f50d7a) (w 0x2dc4c483fb0046 0x26220eec0550166 0x774203841d0716 0x3ac10885830b0a))) (q (q (w 0x8c56f4241852a 0x1bfc341867d0092 0x3ac12083df0df2 0x160c1088409052a) (w 0x129c03888a88483 0x185429283db0482 0x266c0b7856910fa 0x160c11c8c431142)) (q (w 0xd8420585350422 0x3bc4504071877a 0x9021b0c2110b06 0x21f430a840b0a6a) (w 0x15a4621816f0a4a 0x266c1b080710972 0x8442c188a1077a 0x101c5e2841c8483)))) (q (q (q (w 0x2fc2203c29501d6 0x111420384219582 0x1542c281c90482 0x102414a840f07be) (w 0x21f4075851b0a4a 0x22844cd816f0ad2 0x102c10885831886 0xef41b080710972)) (q (w 0x30cc5d9881480e3 0x21f457a8071060e 0x29643f540eb8b06 0x3ae57a80eb0483) (w 0x1c4083835b0809 0x21f41838c3286c3 0x1a721decaf50b06 0x15c16e83df055a))) (q (q (w 0x41c33e86ff0fc6 0x56c2b4899b00e2 0x160c43e82111142 0x3ac434816f0a46) (w 0x215a075c3bd15ea 0x1cdc03e87f512b2 0x25443ce89230462 0x111c0e489630fd6)) (q (w 0x8e41b780eb0156 0x84445080e500e2 0x20542c1887d06c6 0x1292075caf5077a) (w 0x111c02c836f04ae 0x6ac06683030392 0x16608382110b06 0x25dc03e8bb51651))))) (q (q (q (q (w 0x206416a828f0f42 0x174c2c1887d06c6 0x9a41af41ab81d6 0x65c5808beb09b6) (w 0x84445080e500e2 0xa1c2c1887d06c6 0x8c607585d305aa 0x1cf4525813f117d)) (q (w 0x9bc1358c610aaa 0xf8416a82870462 0x8442c188a101ca 0x3ac2e9816f0a36) (w 0x10720d5c0330356 0x8c61218447052a 0x241c01d80590fb5 0x8c40e481ab198a))) (q (q (w 0x844450815b00e2 0x5bc30e858310fa 0x160c43e836901d6 0x216c4e0883a80b3) (w 0x7240b78af50a36 0x12ac10885830486 0x19f415c8059096a 0xf7c37f836706ca)) (q (w 0x15a402c84b50956 0x160c43e82110b06 0x6ae2c1887c81d7 0xcec18085c9091d) (w 0x237c0e489c08463 0x20ec1e782310fce 0x3ac253885b1022 0x33c066851b15ea)))) (q (q (q (w 0xf7c37f86b701ee 0x1c408384b50ad2 0x164255816f0c3a 0x16610885831142) (w 0x292075cc6b0065 0xca011c1d30046 0xf742b440a58bae 0x95e3f387e10463)) (q (w 0x21a2156c0590139 0x130c2388af5179e 0xab442f82311086 0x16403882110b06) (w 0x22f444d42ad8086 0x19ec02c8071102a 0x2bd41b18361102a 0x11c45e789e71336))) (q (q (w 0x16403885830986 0x19ec035880a85ab 0x8c440d836080d7 0x279a180c5830422) (w 0x202c0d2806b15fe 0x160c10882310602 0xcc16a807100b2 0x222c0e8823280d7)) (q (w 0x226a0e8c2e105ea 0xd6c40881a50cf6 0x5bc1b1852503a2 0x1c4083821113ce) (w 0x1ac019882300b2 0x1b2035c2ad0086 0x16443e83630676 0x216a0b7c58300e2))))))) (q (q (q (q (q (q (w 0x1ac3f382af15ea 0x2bd40f7883e83a3 0x160c10881d10462 0x74602c867b00e2) (w 0x5bc093c12704ad 0x1c4108858303a2 0x5be035804300b2 0x1c41088583024d)) (q (w 0xabc035804300b2 0x2bd4619881480b3 0xc1c0b780590356 0x1d94077879880b3) (w 0xecc1db856680d7 0x49e1a3876a80e3 0x1ea20b7c46b0065 0xca0d5c7f1023a))) (q (q (w 0x74c47141d1850a 0x84401189a08463 0x38635780e08047 0x8ce14f82a113c9) (w 0x110a12bc2690065 0xca134cb7d07b6 0xb44019428585a6 0x7ee0fd8032855b)) (q (w 0xca0fbc1f70065 0x77c01941e583ca 0x7b60f6803283bf 0xca168c5d90065) (w 0xa3c01942d38b8e 0xa1e1438032851f 0xca16ac5df0065 0x20c01940818102)))) (q (q (q (w 0xa2e14580328107 0xca166c2cd0065 0x1f4019426b84d6 0x9fe13f803280fb) (w 0xca180c5cb0065 0x9bc019426d84da 0xb16162803284df 0xca133c2670065)) (q (w 0x1ec01942818502 0xcee47d803280f7 0xca1afc8f10065 0x27ec01943619242) (w 0xd9e423803286cb 0xca1dec9bd0065 0x28d401942c38586 0x101e51f8032880b))) (q (q (w 0xca204c8810065 0x235c019440b949a 0x10a644d8032881f 0xca217cb930065) (w 0x25ec019444197c6 0x113e5048032888f 0xca230cc630065 0x25140194469904a)) (q (w 0xa9e153803288d7 0xca240c6eb0065 0x2364019448b9246 0x125e2f98032892b) (w 0xca24cca210065 0x2404019449b8abe 0xfae1f58032893b 0xca24fcbd70065))))) (q (q (q (q (w 0x24b401944a991c2 0x138628b80328987 0xca272c75d0065 0x7ac01944f591da) (w 0x13f64af803283d7 0xca280cae90065 0x17d4019450f8e9e 0x14ce34a80328a2f)) (q (w 0xca2a5c6330065 0xc4019405f80be 0xaae15580328063 0xca0b6c16d0065) (w 0xc6c019427184e2 0xa3614680328637 0xca2a6cc610065 0x259c019455992fe))) (q (q (w 0x49609280328ab7 0xca08cc1190065 0xe6c01943218642 0xe6e23585508067) (w 0x742146c9170519 0xac2152c2a9054a 0xac424642a983ee 0x17f42fb828688d7)) (q (w 0xd7c15483028abb 0x7dc0f282b08553 0x158615484908abf 0x16da2b1c17d0d41) (w 0x2e6a136c53104da 0xe3c1c88ba10166 0x1a8a298c57b0a3a 0x3cc0b040d181a2)))) (q (q (q (w 0x5861d58c1a81e7 0x2aac45f813f1825 0x159e4df860c827f 0x94209bc137028d) (w 0x254a2b4c7b31862 0x21720d3c7fb034e 0x22222b5c38505c2 0x14441b456d9042)) (q (w 0xa544c48117154e 0x164e12b82868b1f 0x162413e821112e9 0x165e052839e84fb) (w 0xf82075c01d01d5 0xc1420e459b8c96 0x137c62587e8883b 0x166416145ab88b6))) (q (q (w 0xa2c01a82868b33 0x217402b87988b87 0xe1432483610b8f 0x171a2e4c8dd034a) (w 0x35c1a986230d72 0xddc1a885c90282 0x69446e818f04ae 0x7c3cc418f870a)) (q (w 0x63c161885d003f 0x3c4557418f870a 0x1e1401083778b12 0x21744b283330856) (w 0xea41d1867b003e 0x63c3b28323070a 0x131c1d5879d0b72 0xb443cb8649089e)))))) (q (q (q (q (q (w 0x180422045c785a6 0xddc3c28333074a 0x10ac4d280a90042 0xc8c4b2813d06c2) (w 0x1e742dc818f0eca 0x192422784c70756 0x171c16982d10f2e 0x73c14e8452827b)) (q (w 0x252428e88490222 0x12e42bc857101e2 0x81c03589aa874b 0x2ac1d2805f80be) (w 0x1e3c19181630352 0xe1442e84c70b72 0x1e7409e856b0b62 0x1d942e381730756))) (q (q (w 0xb4c1688797031e 0x2174191805e80d7 0x17e0c78385027a 0xb4c1688a410f2d) (w 0x2ac1d2805e8883 0x1ac22081690352 0x217426385b90f1e 0x4f42b585b1070a)) (q (w 0x5cc24183ab0f3a 0x1e5c0c787650b8e 0xd4a02fc2d305a2 0x17c4d2806b84ae) (w 0xb4c16887970c92 0xddc036405f8b8e 0x16e417583450f0a 0xb4c1688797098e)))) (q (q (q (w 0x1e7409e856b0b62 0x4f60c787650756 0x113c09e805f1325 0xb4c16887970c92) (w 0x1a44487832880bf 0x133451b84b910a2 0x29c10985ec827b 0x25434187e90e72)) (q (w 0xb7415083290b5a 0x214409e845b09be 0xa7433740a78972 0x2bc41f983e30bd6) (w 0xca40be84ff00b6 0x44408986970df2 0x11fc06a82030d22 0x14f429f862108fa))) (q (q (w 0x3745d882f90a76 0x1e3c42880a705ca 0x16f42dd864f0ca6 0x63c3c6405b8972) (w 0x12e4281413d86b6 0x5a60b984df09a6 0x4f60b4813d0ec9 0xd8c1ba89e70f15)) (q (w 0x7be33d81ee82d3 0xa860e582e305e9 0xb0a0c7c18f0e4d 0x7c3c54377834a) (w 0x1ce42f6866c874b 0xdb442280950992 0x25631b83bb1386 0xc0c0e4896f0b7a))))) (q (q (q (q (w 0x16243c78baf15ba 0x612220c5170f3a 0xb641aa862907fa 0x81c3c9832b07ce) (w 0xaa40e48243129e 0x1d9422083870606 0x1e843c585270662 0xd8c28b879d0b12)) (q (w 0x6163c682ff06d2 0xd2c21584050f2d 0xe0418b8367117e 0x90e24e873d0552) (w 0x269c1f380a10c19 0x23c237834f0f26 0xd9c10380a9080a 0x35c09d832b0ea6))) (q (q (w 0x28c418181c90a4e 0x16ec34e40a18552 0x19bc52f84e915fa 0x18d43cc832f136e) (w 0x1e3c21880a106aa 0x2a4428b879d0b12 0x28618181c90552 0x2843cb86491325)) (q (w 0x14cc24e873d0486 0x7c3c583310eca 0x1e8417f878d030a 0x2841d687848143) (w 0x19b2050c35f0b2e 0xeac2d141858992 0x272c18bc8350487 0x1c9c0e3822d0f16)))) (q (q (q (w 0x152c297859704d6 0x22ca0e3c0a10f12 0x149c35381070692 0x2e7c172878b180a) (w 0x272c17d85890582 0x74393879d05ea 0x71c0e481bd0b2e 0x1e140d780190f1e)) (q (w 0x71e05087890a96 0xcae050831b0f11 0x2843c48239062d 0x149c1d243178392) (w 0x17b40c281da8663 0x18dc1dd824f1386 0x73c2cb87a1175e 0x20845cc873503ae))) (q (q (w 0xab412d83370eca 0x1e1411381c90ae2 0x90c3ce8a470f1e 0x7243c680a10f12) (w 0x1e3c5114317862e 0x29643d043e78f1a 0x2843c483e707fb 0x1e2452383170f16)) (q (w 0x153415843178142 0x195c17785b90c5e 0x1e8439382f50c32 0xcc40e380970656) (w 0xcae0508789062e 0x28dc224856908d9 0x1e5c01083d50102 0x16e43c784830562))))))))) (q (q (q (q (q (q (q (q (w 0x12f21eac6190cae 0x1e4c15683ff09ee 0x2e742c485870f0a 0xf5424684910782) (w 0x186432b85330b72 0x71c325835b05ea 0x2843c4878d062e 0x286062832b0f3a)) (q (w 0x2de434d84351649 0x4fc1098278838f 0x14ac1df80cd0cfe 0x15441eb802b0c5a) (w 0x138401989cb1116 0x1e3c1d58a470b3a 0x32411c85350142 0xb1a109c2af0f12))) (q (q (w 0x3f43cc88a9193e 0x296409f87a101ca 0x1e4c2c085350f1e 0x18b429583bf098e) (w 0xcc2a88a4b07ae 0x291c2ce89c909c2 0x32405084c30756 0x84c3c582af0f12)) (q (w 0xf2444781548067 0x18dc4e189b7151e 0x223a09fc38f0722 0xae409f415582ea) (w 0xcc3c2838f056e 0x21b209fc78f0f1a 0x12bc31b89c316f2 0x30643c98799193e)))) (q (q (q (w 0x84e1d585350f1e 0x1e143c782250ec9 0x2842c182130f1a 0xcc3c283fd027e) (w 0x327c25780b4827f 0x1d9460c87930f32 0x4fc15c8add072a 0xcc3c285830756)) (q (w 0x1282019c78d0142 0x2d63c98c9f095e 0x1e22019ca470065 0x24aa019c033055e) (w 0x18dc33789b70992 0x20f4603413f9286 0x14fc0e9821d0427 0x14c438283bb0cae))) (q (q (w 0x18641728b990da2 0x222c3c782fb05ee 0xcc3ce878d06b6 0x4bc05a421d8142) (w 0x8743b280f5023a 0x14c40f1836d07b6 0x1b443ca86b10d8a 0x74c0eb8b990d06)) (q (w 0x187c17182e5106a 0xbec5d7878b0c32 0x1e3c1ad888b05ee 0x1e74050851d0af6) (w 0x1e2207ac78d0066 0x15fc3cc41e387fa 0x132c31082f10582 0x15ec31d86590992))))) (q (q (q (q (w 0xcc3ce80a10a3a 0x87607a878d06b6 0x1e3c2de869b1385 0x1e743c6835b175e) (w 0x1e240f1821d0066 0x196c21c869a844b 0x1e3c10e82250a82 0x2ebc050851d0af6)) (q (w 0x1e343c481e306b6 0x1e6210ec0330f3a 0x185c06783e9016a 0x150432b8b991146) (w 0x15ec3c785430e7e 0x2ebc07a80a10a3a 0xcc3ce878d06b6 0x3d64b082c0816b))) (q (q (w 0x15ec05a864d011a 0x30c45bb85690142 0xd6c3c780330f3a 0xd6c10e89c30f1a) (w 0x2d63c6878903c6 0x157c11041e38606 0x1e7405081e30392 0x29c2019c0b50066)) (q (w 0x2a6c01940a18402 0x27c2118796816b 0x27e1988097002e 0x153416a83010f2d) (w 0x120c24280eb0e7a 0xf3c24880eb8c5a 0x292c262848e83c7 0x87615888bf0856)))) (q (q (q (w 0x35c2628b5306a9 0x8761588365043a 0x78c00e81fb0e7a 0x192c0c789ca8443) (w 0x102c3118360831f 0x1e2c19a80fd1206 0x1e240198221031e 0x740fd873d03f2)) (q (w 0xe920c7c1c90192 0xcc0c781f986ea 0x8862c285a2831f 0x8443be80970841) (w 0x114c31b81dc844b 0x91c4f289ab052a 0x2b6c11081cb044a 0x12d429a878f1466))) (q (q (w 0x8720eec0550b1a 0x3340ee878b06ea 0x78c3c9800f0032 0x3e3b28033031e) (w 0x662a683d71785 0x6439e826b1431 0x9ac00c873c83bb 0x81c12382b5050e)) (q (w 0x1d9402a858d03ba 0x63c0f18793001e 0x27ac1428286801f 0x66565826b1556) (w 0x9c446e83a10b25 0x7c3c583350586 0x3e0c78033001e 0xeac00783030f11)))))) (q (q (q (q (q (w 0x2f42b3400f831e 0x13842ce80850aa2 0x95c042c2cd051e 0x1e14166818f050e) (w 0x3e1d58033001e 0x27e3158649013d 0x2f604b83310c5d 0x1214075816d1219)) (q (w 0x27e04f80bd0906 0x1b633d81a700d9 0x192455580d90281 0xd1412b836106a2) (w 0x10a40d289a50326 0x1e1433d878902d2 0x3c157803300da 0xaac042409f813e))) (q (q (w 0xc8c1d5809f0192 0x3e019800f0cf6 0x1e8432285351479 0x2574019400f801e) (w 0x9ac0de896a810b 0x1124262846c813f 0x219c3cb827f165a 0xb3c248862b0906)) (q (w 0x27c39e8809006a 0xdd41b2800f177a 0xd60198335016a 0x1cf41688081051d) (w 0x120c242844f0f2e 0xdd41b283230c56 0x29c06540818066 0x16f4329828f0b62)))) (q (q (q (w 0x2d9402f861d0a3e 0x1e3c1e08b9d0a8a 0xc8c0628637070a 0x74c01983750b12) (w 0x1e7405a87891762 0x2042468491001e 0x8e419a8765006a 0x4f407840358066)) (q (w 0x12e408882c100b6 0x9143b280550092 0x8bc072817311ba 0x287c48183a3040e) (w 0xe14198803500da 0xdd42c48323018a 0x2d43c481d30066 0x25a202dc00f0f3a))) (q (q (w 0x240c371835101ae 0x592036c37517fe 0x21041b086e311ba 0xdd41d1806d0c46) (w 0x1b4644803480db 0x74c02d88e30782 0x3c3ce80b50f12 0xe9411c80330646)) (q (w 0xd60fc8032801f 0x16e147824d0c19 0x16c2dc805f1285 0x6a402080bb018e) (w 0x24740b281670446 0x28ec199800d06ca 0xd400f878b13a2 0x3c3c280850f12))))) (q (q (q (q (w 0x3e0198323018a 0x7e33d89a50851 0x412019c19f001d 0x2e4201ac0750132) (w 0x280c414405b8b12 0x17e19a800f190a 0x74c2c480fb1739 0x8a41338a1880db)) (q (w 0x2060cc800e80eb 0x82446f8ad51355 0xe415240858396 0x1f428084930252) (w 0x122c0b7848d0562 0xd4204cc7270073 0xa34007409f8ff6 0x139205ac303132a))) (q (q (w 0xf843d440bb83da 0xb240f681d0817b 0x31e3fd8428818b 0x3a065c129001d) (w 0x1f3463340d7831a 0x67400740d98a4e 0x574074830e81d7 0xf744ce858703d2)) (q (w 0x41627788ac81f7 0x184c307852d0aed 0x5062928604827b 0x57612b89a50e01) (w 0x432081c103001d 0x41c454410d86b6 0x59e0cb800e82cb 0xe625e8039001d)))) (q (q (q (w 0x2cb20b4c6371611 0x24ac127416f8106 0x1b941b9418d96ee 0x64e02b885a831f) (w 0x28e400741979002 0x67e32580bc8333 0xd1431181050321 0x24c06d41058eaa)) (q (w 0x414293879f0202 0x13bc28984bf07ca 0x79c23a85ff0152 0x15cc4d28a4b0906) (w 0x17bc0dd80970aee 0xc042a641018cf6 0x5be1e5816e820b 0x3a0c8c3cd08c9))) (q (q (w 0x30fc007414f829e 0x6a6154848c834f 0x1a6a0ddc67b05bd 0x195c2de853b19ca) (w 0xbd431b8baf0cb2 0x84c38241bd86b6 0x76c26483bb136e 0x74c0eb82f116d6)) (q (w 0x24d41718baf1042 0x72e1ad86190cae 0xb0408a80fb128d 0xfbc1ca857b015e) (w 0x2dac38c8735107a 0xeec17d80df1042 0x2b7438c40fb86b6 0x26dc336836d01f6))))))) (q (q (q (q (q (q (w 0xbec06f86570776 0x72c34d84c906b6 0xb8449a86570b7a 0x2ebc30c861d05c6) (w 0x15bc07dc1bd06b6 0x105c0b7881a837b 0x238c48b85870a66 0xec4178800f173a)) (q (w 0x10bc324841682df 0xab400783af0936 0xbec0e481d30f56 0x195c3f985b902de) (w 0x3ec0de861905c2 0x159439240fb86b6 0x19b41b68bd10992 0xeec086866f1386))) (q (q (w 0x168430685e50c6e 0x74c2598823055a 0x59423881cf03ae 0x16ec2de85b901f6) (w 0xd6c29e88210a76 0x74c07d84b30f6a 0x5be12985ec821b 0x15b20dec6370c41)) (q (w 0x5bc0c241cb86b6 0x1cd412884cd0af6 0x2dac17a82c1126a 0x16ec2de835b1042) (w 0x3ec25d824f021a 0x12cc411410d8396 0x3ee08680fb02df 0x3ec0c2c4b91939)))) (q (q (q (w 0x1c3c23340fb821a 0xfdc1f98253127e 0x160449d899b00e2 0xbec44581c90486) (w 0x10441d883b306b6 0x614144881b02de 0x97a086c0fb1056 0xe541c883f5052a)) (q (w 0x128407681090216 0xa2440d810d1046 0x1044415818502de 0xd6c1d983b50762) (w 0xf04045410d81f6 0x6c42d1824b10f2 0x1bec5b686850392 0xeac06e80df021a))) (q (q (w 0x122c2a6882c8117 0xeac248862d090a 0xda406c87a682df 0x6161b18385092e) (w 0x1ed43d783dd07e9 0x18b465d80a88397 0x15441a18223043e 0x1674064833b04ba)) (q (w 0xf5c03981850396 0x2dc1d5816f0782 0x42c44780ab15ba 0x3c08680e502b6) (w 0x22a41ca8295056a 0x41c1c282eb0512 0x223a085c35b0722 0x42c08a80af06da))))) (q (q (q (q (w 0xd6c1ca8391052a 0x41c14488a9021a 0x2db43828b8e8217 0x6161ad82430392) (w 0x1cbc32b843d0b7d 0x2db430c89350e3e 0x43407d835b05ea 0xd6c1dd883c8397)) (q (w 0x126c3fb41d1821a 0x1a6c21a808b03b7 0x196c31a863b0c72 0xeac007835b0cae) (w 0xa24454810d1452 0x18d40ed41dd820e 0x10f421b86590116 0x28a41d5800f06b6))) (q (q (w 0x32ec148408b821a 0x1ec39087f70b9e 0x171409b84d7061a 0x169431c8a4b0cb2) (w 0x26ac0da800f08e6 0x6bc1eb82b10362 0x18ec0c341378d0a 0x20b40ee808b026e)) (q (w 0x6c40da83d71356 0x744342816f035e 0x6140e581c905e2 0x5ec0ba810f0212) (w 0xa24454810b02e6 0x37c086835b020e 0x1522045c00f01ba 0x209a084c433086e)))) (q (q (q (w 0x1545db8115019e 0x92402781908217 0xe42087cb51129e 0x2b74514883d0e0a) (w 0x4fc32c41378776 0x1cac2df413f8c6e 0x4fc1b684cf0e36 0x18dc32b8659087a)) (q (w 0xbec08d82f482df 0x5d621284228237 0x61627a83651841 0x2a412b80bb0641) (w 0x53428081631846 0x122c14687c700fa 0x58c6118320830f 0x1404175807d029a))) (q (q (w 0x122c1ad828d0f8e 0xd2c0c241af801e 0x122c14687c70d3e 0x61406281ae830b) (w 0x1f4280814d02c6 0x122c1ad828d0f8e 0x198a062ca59001e 0xdb441b4163814a)) (q (w 0x31409b83bb027e 0x140405d8128827f 0x122c146873700fa 0x165c43481370f72) (w 0x6be415800f018a 0x1ee42dc83eb0e6d 0x21a409b8943051a 0xe5415a85970916)))))) (q (q (q (q (q (w 0x31441581af02fe 0x6141a941af801e 0x12a414687c70d3e 0xd8c2cb800f0916) (w 0x616062817f0722 0x6d60d780fb013a 0x2ec40289df0f79 0x140434f812906c2)) (q (w 0x122c14687c700fa 0x3ec0c280c5036a 0x59207dc00f035e 0x4a607d84b90512) (w 0x227a0d7c28901f5 0x14d40628551026e 0x81c50d822c836b 0xac413a8b170b6e))) (q (q (w 0xf4c1eb8a0d0af2 0x124c24688cb0aa2 0x187407d8b591212 0x222c3fb82fb0392) (w 0x186432b85b9035e 0x15520e5c0c5142a 0x29020e8c62d0912 0xee421588bf179a)) (q (w 0xf5c312852b1826 0x4341778491036a 0x7440d7883b0c3e 0x186432b85b90396) (w 0x31417d81c9142a 0x3ec04580fb0252 0x6bc2c78390835f 0x4a406280fb0116)))) (q (q (q (w 0x6d40bd8154836b 0x160430e810d1742 0x31417d81c90486 0x6bc07d808b142a) (w 0x5ec14e816e82ab 0x16040aa8395071e 0xbec30e81c90486 0x3140d7808b142a)) (q (w 0x22e08680fb0a6a 0x3ec55a8535027d 0x4fe062808b021a 0x19fc0d8866b0ac9) (w 0x14d409f82b9060a 0x7241218ab51122 0x43444280df01f6 0x31404581291042))) (q (q (w 0x148c3428794827f 0x90c09f86150a4a 0x221406f80fb0392 0x22c0948821021a) (w 0x4dc10b413f818a 0x18744e582950aca 0x57c30c86571256 0x2ddc4488ab516da)) (q (w 0x1a0c36280fb0a6a 0x37c09f82f505c6 0x22c086817f110a 0x4de06281291042) (w 0x7ec00e84c508d5 0x4dc09fc2370486 0x4de07d808b020e 0x3ec0458107027d))))) (q (q (q (q (w 0x4540b480f8827f 0x224057892b0d62 0xb8c15e86570d06 0xbd4368815f0c32) (w 0x3ec29a8b6d1396 0x37c55a8891052a 0x5fc5bb810d110a 0x31404581291042)) (q (w 0x43609b813f0b06 0x154452586291879 0x4340e48557138e 0x3ec1d581370af2) (w 0x22c4488363001e 0xa34416408b818a 0x3ea086c48b0a02 0x6740c340fb8636))) (q (q (w 0x3ec00782eb021a 0x22e04581850116 0x206207dc0531489 0x14a4082410d813a) (w 0x4a606289ca820b 0x1d209bc2ad09f9 0x18dc3374075803a 0x5562428a04827f)) (q (w 0x1720afc4ab14a1 0x741cd405d80c2 0x5be1d888a280c3 0x184200cc01d0031) (w 0xdbc5824185802e 0x19e2578066830f 0xca20cec51d0e7d 0x12dc08541af90a2)))) (q (q (q (w 0x4d609a800e8217 0x3a0a1c143001d 0x4cc00741318262 0x4e609c800e8267) (w 0x3a041c083001d 0x66c0074195832a 0x1f603e800e8337 0x3a03dc07b001d)) (q (w 0x624007418b8316 0x5260a4800e8313 0x3a0a6c14d001d 0x3ac40f400f828e) (w 0xe040998170828f 0x77c0f6879082e3 0x72e09c8148836b 0x1e420e8c135093d))) (q (q (w 0x4d43c841db84d6 0x77e099835083bb 0x9ac0b6813906ad 0xf7425883f683c7) (w 0x74c5398b6683cf 0xec4aa88150b12 0x16240e98b6683d3 0x7e60f483e083db)) (q (w 0x2992104c037029d 0x8e40ba8091030a 0x61604b801705d6 0x201c0c2806d1029) (w 0x1b60f483e1020e 0x16e40f683ab1029 0x4d40a38148830b 0x153417781e30f22)))))))) (q (q (q (q (q (q (w 0x51e0fc8185012e 0x23c602829318a5 0xa8430e82e51956 0x201c17a805513be) (w 0x74c2c4806d0ede 0x74c1608147102a 0x1b60a388150b12 0x2a40a3c07b029d)) (q (w 0x7a603d800e830b 0x21820f6c19b0151 0x7e628286070c7a 0x2012109c1350291) (w 0x85e1b183690f02 0xa7c37e84b316f9 0x18640dc866f10be 0x36c0728311062a))) (q (q (w 0x7c44cb82b1026a 0x25c43c1830303c2 0x1ef410b82ff067a 0x21a42bd85890b0e) (w 0x6e602b885e81b7 0x6a20f0c1c5100a 0x7860f081f1897e 0x10c430a832f10a9)) (q (w 0xf041ec854507f6 0xadc24883e902ca 0xc0c0e4894f10be 0x21a402a82a9093a) (w 0x1ef40f087831522 0x170210bc0db075a 0x79c2be83c30b52 0x45438b80e506fa)))) (q (q (q (w 0xae41c5820709e6 0xdb44a7808f10be 0x85c0e4836306d6 0x5941c281eb0606) (w 0x1e0c434805507d2 0xeb43de80db03c2 0x85c1548426842f 0x24420f0c3e903c2)) (q (w 0x217c22d84e303f2 0x5fc25c88331522 0x43c15c819083f3 0x217c27185050c0e) (w 0x5fc0fc836b06da 0x12f40d4410f8972 0x1e0c42187bd021e 0x36e0f080db075a))) (q (q (w 0x210c06d84c10351 0xc7c0b140db83c2 0x120c535410f81b6 0x646286814e82c7) (w 0x6420f0c62b007d 0x646248848d006e 0x43c1cf8163007d 0x26b43e640db81b6)) (q (w 0xd8c1b487d90022 0xda406c87d88023 0x124a087c38506c6 0x61c41b41638412) (w 0x1fb440282e101e6 0xe441c782b50166 0x210c42f806f018a 0x15ec04587830b0e))))) (q (q (q (q (w 0x3ce3f785890f7a 0xd8c1b4896d1009 0x15ec3de80f3030f 0x1fbc04587830b12) (w 0x7e630e8c0481e7 0x89c00580690fd9 0x3141c782b5066e 0x3014160400b8a4e)) (q (w 0x3145d240698236 0x13ac41b42178116 0x21dc421421d80ce 0x2c28e8ba1043a) (w 0xe441c781730166 0x85c3de8337023a 0x20cc07980c1100a 0x1fbc0458783018a))) (q (q (w 0x2e9c02e80a88017 0x22e408c84090f8e 0xb04260806f0392 0x27ca02ec3371086) (w 0x10c02e80670cd6 0xcdc00581870a3a 0x201410b87bd023a 0x22c3c180f30182)) (q (w 0x20cc43487ef018a 0x1fea005c0db0b2e 0x1760a783a300f6 0x263a059c1350f8d) (w 0x1fec22787c7026a 0x2ff206dc07b00fa 0x53a079c22311d2 0x22c3f3411980fa)))) (q (q (q (w 0x3bc42f41879022 0x82c0a08244843b 0x3e607c868507ba 0xc720a0c4ab1679) (w 0x1adc07b421f90a2 0x3de37c86ff1626 0x10c3d28911025d 0x136c04085108443)) (q (w 0x1f842388671044b 0x8a648884a7095e 0x19f42de8ca30405 0x8be27584e913ee) (w 0x2a4428880810ed5 0xcc28a424b897a 0x11c412587db0cf6 0x54406986208497))) (q (q (w 0x24ec10583c50f36 0x92c3f083dd133a 0x17ac26d84e9045e 0x1fbc09f86710bce) (w 0x24442c187dd013a 0x49a069c7eb0a3a 0x34e06982298452 0x12ac25782890fc1)) (q (w 0x244404e424b81a6 0xb2c21c8a12849b 0xfe41f9805313ee 0x27dc165892880a7) (w 0x14c22683930572 0x17ac2f389e907ba 0x160c33884eb027e 0x3fe07f817080a7)))))) (q (q (q (q (w 0x11c430683670102 0xeac02987e11176 0x179426d83770fb6 0x27a409f86710fb2) (w 0x41c12687ef0bba 0x92c06985350fba 0x2a5407480f880a7 0x133405b830f0d62)) (q (w 0x79c21989f70d22 0x1f841ee86b500aa 0x179c2f584e90512 0x17744f4813f0ce2) (w 0x34c2c187dd065e 0x14e029876b0496 0x14e029824d0fdd 0x138415683ab18c9))) (q (q (w 0xf0404340b78b3a 0x1fac28e822f1276 0x17942f385eb016e 0xf744f4813f0ce2) (w 0x1f7411087e10b02 0x1e94114824d0fde 0x4cc0a4405380a6 0x120c53440879052)) (q (w 0x34e0998354816f 0x3e61c0837f0309 0x311c39b826f0b85 0x4f20b8c139026a) (w 0x4c407580a906ce 0x10fc0c8814d029e 0x55425e80371462 0x20b415481a90ac2)))) (q (w 0x4c61af830303ee 0x38c355870513d1 0x4540888c490092 0x216c09a88bf01ca) (w 0x3343dc800b05d6 0xd7c18181f7105a 0x1dfc098817f0972 0x185838a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,15301836865),(6,106115154387097),(7,10738679948),(8,75564505314945275338940468),(9,128657491853511),(10,16577380455),(11,15638241382),(12,129757741588643),(13,128657491853459),(14,15369281699),(15,106115624190048),(17,257522661737780766182893494296),(20,14647012050794031783949),(24,129757741391974),(25,12953329760),(26,63778216502048674079121540),(27,125357748953229),(28,1646688),(29,17249050677),(30,1328620170230988866),(31,1067478470106874037),(32,131407344418919),(33,1630311),(41,54407307135840653211582516),(43,6510272567),(44,60480052191273),(45,454900949786730537),(46,106115221553312),(47,12953510041),(48,1044961022799724707),(49,4612140918277663006770),(50,1153027620230922398),(51,6789226034488081571913),(52,257522057164163475577063637016),(53,16778772655),(54,7084009126654858666025),(56,57181517406246),(57,900803498022609028),(58,125906363736227),(60,89070710587488),(61,1187981),(62,1155205),(63,1139545961024602214),(64,10805780576),(65,1679501),(66,3837170494450901999641),(67,12953460896),(69,4362510361),(70,309521885785522507104398049333),(71,328785315336847385),(72,14698094688),(73,135255098613915),(74,2535563674575199906157246594646032),(75,15369789542),(76,9298131896228685258805),(78,2072672),(79,106114281848976),(80,17614380569793883138837209314295619600),(81,869295894964732000),(82,2072813),(83,1360489753617413557862243647247913921307361284),(84,11678236816),(86,53330005188633),(88,436900846807162889),(89,1134996176942170236),(90,1482792),(91,1053958324973109300),(93,96218609975429),(94,1135012670488715328),(95,65289373785574159936569476),(96,297273313561337909),(97,38551851406509712621966464366888673377),(98,4362575925),(99,140750441676944),(100,15369314469),(101,11678261344),(104,1801489334743490581),(105,16778772639),(107,10805829728),(108,58035449928507908072587366),(109,1135044558004002940),(112,1841985443143499780),(117,10805715040),(120,170159130148033020083452690353982858764292),(121,7010591510958125162648),(122,8052418702966364753263259957035061),(123,809638780032978350912781303812),(124,12819292320),(125,31435871668058053327265809),(127,999899733328912537),(128,39715473597214220108377595729849139296),(129,13490462816),(130,15772459141),(132,468429892020183076),(133,16118633916873586934130557658840899600),(134,105561438552128),(135,54407270368452744126652468),(140,1310853),(141,2435240462846777294852),(142,100616656592982),(143,130854165962854),(144,945857636909392019),(146,905324691513966745),(147,98966247776308),(148,35737819324452),(149,10846969271807239315490),(150,27204004155144889711083524),(151,905332388095271008),(152,125356473647200),(153,1302683),(154,1269907),(155,140752857989289),(156,1794203),(158,633896635150124120166683238568),(159,8389509182),(160,53332488675408),(161,10805797005),(162,12148088985),(163,1310865),(164,1310874),(165,1338775222358417171143798789636100),(166,1261708),(167,1310860),(168,2535563675180585247753735109885956),(169,396351403905458184),(170,125358016979040),(171,141574247481332407117613531112983203299344),(172,1126035162478100684),(174,633883637795493608715365580896),(175,53332152819729),(176,127558718521540),(177,125358822719648),(178,13422501913),(179,12953329817),(180,68726859505751),(181,3800421122591875735577),(182,16779002019),(183,3911115109379162546180),(184,71335035991391824742932580),(186,127558718603469),(187,109964317360225),(188,1765464384605634593),(192,10201079832),(193,31133418946813199529615398),(194,8412539555860441759809),(195,105565196566553),(196,10805829785),(197,12953329823),(198,2535576053371904735001516628738101),(199,14610109571392357122078),(201,125351037247543),(202,10805780625),(203,125356540199009),(204,14698422455),(205,12953329809),(206,486445941273698309),(207,864783495821271104),(208,14647120164125271072791),(209,162181052350480),(210,106113677860960),(211,1794238),(212,1769653),(213,7084238822330750910504),(214,4501442451529577734164),(215,14462796846275450601560),(218,864784048261840960),(220,138546787393591),(221,106115623952480),(222,68726054076466),(223,9445732870972257861728),(224,77378373758824217215500350),(225,75566940379783134308384871),(226,12282405017),(227,2150192938532899585548998687637570),(229,1794208),(232,1925267),(237,864785146498285632),(238,864780199299940416),(239,12752076959),(240,1130533813900345525),(241,2048163),(242,12148056227),(243,31435871731112847029248008),(244,10738679953),(245,105565331562648),(246,106114550341790),(247,110513871855712),(248,12147957856),(249,3837386676579804274711),(250,54172004114181457039098139679637438498),(252,3837377671029682757637),(253,15369281669),(255,9445602265481471828064),(256,468430990457823273),(257,123315045836205289259089986),(258,3579082731499055996953),(260,125357748953248),(265,1310867),(267,3837377667182197383209),(269,9298023792243294838837),(270,1134975279509479447),(271,2474716444253751820260007484129346),(274,972891878989758559),(275,100616656707686),(277,96218475946086),(278,100616522457190),(279,170161456337597891742990445806772554154000),(280,463926291520200745),(281,61026586763311),(282,166075409377125679356675310207961535815696),(283,15369576550),(285,4611978786491718869033),(288,139103523209316),(289,15369273446),(295,68726725025845),(298,1153040262601252960),(299,1433771),(300,7010555477762724118630),(305,97926238358055094761816089),(306,32039855021072293331976208),(308,70121461069804129007099929),(309,1400995),(310,1126030764565946531),(311,1925291),(313,499935296457424943),(315,9445804952206466949184),(317,37480611523162883175743549),(318,255046176642897882154669514777),(320,15906201741),(321,12886147096),(323,129754184630436),(324,15369576544),(325,129754184630412),(327,129754184581260),(331,98962556510260),(337,869299193029853337),(339,15906586748),(340,1728693),(342,1450153),(343,1876149),(344,14161297540),(351,95668317397088),(352,3837377670480396722212),(354,1450159),(358,12953460905),(360,1941709),(361,1941739),(363,100067638517812),(364,10403119255),(366,7382769755),(375,2056421),(382,3837359656632313913361),(386,436900846807425041),(388,100615582302248),(389,144296839291688045787446527362842868523024),(391,31435318265738588806365201),(396,5571353611107091816465),(400,8043591157540055138444),(401,1581233),(402,3246847647099994120200),(403,100067035111527),(407,67076048273439),(412,833265441161150488),(413,125906430795912),(419,98962019614745),(428,2150158270166174264548588851150878),(431,1482915),(432,16778715311),(434,1925310),(435,1450142),(440,562986241667555381),(444,55314591935973572918042697),(445,29319144566479895058849804),(446,855784545655636070),(449,76168968148188647481917488),(467,810740851927334964),(469,1941733),(470,1482921),(476,108312768168068),(478,96768365977740),(483,1459208065542299652),(492,1026932878649892996),(495,179226167279687),(496,1135012665723715625),(497,179227241136199),(498,1638599),(502,3800484182882397790244),(512,257520848017082000808675057681),(514,115462479675562),(515,9482689409514460110988),(518,7969898771131109802080),(519,119860459192467),(521,139103522553920),(522,1053962173263659154),(523,15705260236),(526,29319919509892569751732254),(527,30829600855720030204313616),(534,8032143720095996117442864393625632),(545,70125002907716676024197145),(546,15906676860),(547,15369609379),(549,4575283480919508877378),(552,21762362033678585266511876),(553,163424709612943488351884935172),(554,1801468439659954180),(555,2435204423603391184900),(556,468429892825489444),(557,6510305342),(560,6494019602855209246818),(564,8043591160838724321420),(565,14496841860),(566,14027432032),(568,14027399264),(569,269902968419188930727979032594),(570,14026940512),(571,941364485729419361),(576,8560262124489109979269),(579,5354774034573944441828098336489476),(586,112711351648396),(587,15369314406),(588,127558718431396),(590,1482885),(594,217706389553168),(598,436899747228549145),(606,14564270176),(607,14563876960),(609,15369576617),(610,119310434631777),(614,1783483732595408962),(616,8560081976655387877385),(622,436899197540294726),(624,15369535657),(630,9076626847212990832787),(632,14967062625),(633,215507366297616),(635,141304157175905),(644,141301808504928),(645,119311038685280),(647,1153052362329628774),(648,999917878492004448),(651,15369412710),(652,1153040265822601312),(659,16577388646),(662,1049464070926041191),(665,1925222),(677,11342733414),(678,129757741858949),(681,15369576601),(684,1153051260939215017),(685,1153027619828400224),(686,131407277277348),(688,1605813),(689,14462684237590450937881),(696,15637749862),(698,34088551882774),(699,16040452198),(703,463922444504809545),(709,255046176163255514090701135897),(712,109962437927015),(714,1071984266945257574),(715,253),(716,106115154255974),(717,864759854441955369),(725,36875816576459243568480272),(726,436900847076179985),(728,454892702778204165),(729,4501446958981254103063),(730,1108014716520022118),(738,8052418699641302172931672040947716),(743,220455168622608),(746,3579091737044815364113),(749,7969822202239789449352),(752,16911982642),(753,17614238565689255928777453519365193744),(759,1062977070777794662),(771,436900846807654432),(772,436889297707253777),(815,1044943977483362406),(828,141304224292960),(829,17248559200),(832,1751958535203815490),(834,1787965338231652356),(836,1805979736741134340),(837,1806001730732261442),(838,1837526928123854914),(840,1769972933713297474),(843,3350793),(845,3911142140323983622210),(846,32039854976030799500132368),(848,215508507353104),(850,2231322579063310909995678104272912),(857,3252503),(858,360328107062009881),(859,3350807),(863,3252517),(864,3285285),(865,3350821),(869,3350823),(874,3350833),(876,3219773),(879,3350845),(880,3187007),(883,4095654622002202001424),(887,1769956439830863876),(888,3252549),(889,3285317),(891,3187015),(893,3252551),(897,33551602663466231138893870),(900,3911101602428839280644),(902,1769541),(905,1837518131762454546),(907,3219821),(918,756693807639068712),(923,1026909785281298532),(930,810737003167514676),(936,828762947690102886),(937,100617059221606),(953,729666712316706840),(956,9298023804337721360437),(968,864780198695960640),(973,32040260867454665727688722),(975,8707894635969509474406),(982,819744202422255670),(984,8113944319593785572599656945696786),(987,4612176961917619159076),(995,1134996176338190460),(997,309515538777255958974937939984),(1000,140750441750681),(1002,1108014716520284262),(1012,2361466997901248151568),(1020,3726688208735562776580),(1021,12953575568),(1025,7416415369282788204646),(1035,1017922379719188582),(1038,140754468470848),(1039,137449759260816),(1040,32988905807891),(1044,12953460894),(1046,10872832132),(1048,53332488675360),(1051,220701673193193488),(1052,1062977069368344687),(1058,32039854976030800775471120),(1061,9076653868810956382352),(1062,257522056869060610790890029060),(1063,12819243169),(1064,549492487027884063),(1065,106115691372688),(1066,3542139695506580029456),(1068,32039854976030798694727684),(1070,12214337590),(1073,12215148598),(1078,2535603289261916225449469965516860),(1082,13422567513),(1089,12953501750),(1097,454896551270432809),(1099,1463728159052103746),(1106,9076843043634604195911),(1107,1769619),(1111,436899747296108576),(1119,10335994003),(1125,1794264),(1126,396364600662204435),(1135,30240126828564),(1137,56631627382820),(1139,1044961022799585444),(1143,68726859243575),(1148,16778477631),(1156,1859800),(1159,2474716445462788333843278983217156),(1160,67076719566910),(1161,128657491828933),(1166,869299194036560032),(1173,4095668131704727093314),(1181,3837319124235667931153),(1182,68726658211932),(1184,35738288791561),(1185,8389492796),(1188,59380540940324),(1191,328789163828871193),(1193,140750441873568),(1198,12953493673),(1202,137451906982042),(1207,4612172464368527048740),(1210,3837377653436489867269),(1212,752158319288533062),(1219,90713266470932),(1222,29319956425911907836411924),(1228,60480052568134),(1230,463926292795432998),(1231,391847256133091353),(1233,4575269962973801185346),(1235,1126024165750923366),(1238,137451705401495),(1242,499933647189983279),(1243,8389378110),(1245,1126015367845797990),(1248,125909249630372),(1249,8389361724),(1251,129208187396260),(1252,129207985578148),(1254,1071965574308085862),(1256,106115154387040),(1260,6789226034488282898505),(1261,99513050914917),(1263,454896551404675113),(1266,34088551882790),(1267,463904850171043881),(1268,68725987008574),(1269,137451906875536),(1273,495452590436966473),(1274,65964988037048598108723310276615749636),(1276,633883637500336694137533497496),(1285,138546787393631),(1288,3984965149811403948052),(1289,8389492828),(1299,391843407506751513),(1305,247727119315181573),(1307,1787965339506991108),(1309,106115154387046),(1316,14094114912),(1317,128658230165701),(1322,2056408),(1324,2072629),(1325,2072769),(1327,945815302355853348),(1331,3579082729848245305361),(1332,1053962173263806516),(1335,3579064689608527872017),(1336,32040113316021723254341648),(1340,463926291654434857),(1342,32040113316024472503337006),(1346,486445391383273513),(1348,1053962173263708200),(1349,8187830322),(1352,292768063391211537),(1357,12953510069),(1361,468400752277372933),(1362,3246919713490326421521),(1364,128657491853398),(1366,486445941138989091),(1367,3984965149811403989012),(1369,1139541012483833908),(1370,436884902009765913),(1379,468400752277348360),(1380,3837377657284981891077),(1381,1062975419295498403),(1383,30225580694790982898696196),(1390,292766963879583761),(1393,5638727773255976118991888419274760),(1398,35738154819625),(1402,495452590638030889),(1404,486447590608248900),(1405,33551602663466231138893873),(1412,67077592064087),(1413,67076518060087),(1419,129203757678755),(1423,3911146645022183063623),(1432,436899747295928351),(1434,53330676514847),(1435,31435318297265438351237145),(1437,436884902143983641),(1439,17181941979),(1448,1482789),(1450,4612172464368527310884),(1454,15369699461),(1455,1720389),(1457,15369699529),(1459,3984965149811873849380),(1463,436884902009708561),(1467,68725987041340),(1470,3247018808627530489881),(1476,3800452665933491224649),(1479,4612145421877625995324),(1484,14647169694375189192722),(1486,3837377668281373466660),(1487,454917992216961065),(1493,2804229396312455528452),(1495,68726658211900),(1496,454892702174224403),(1497,12953493657),(1498,16845996156),(1506,3578997148809330630676),(1516,12282405033),(1519,67077122039855),(1522,8560118009301034123397),(1525,8389509214),(1532,3579082729848782200849),(1533,1026936177453236356),(1538,3837377684774920298501),(1554,463922442826866729),(1555,463901001746030614),(1558,391847256133115929),(1563,10256777044239291965461),(1564,688321261383786147337877004296),(1569,30239120105491),(1571,1053967671761666148),(1572,3579064689608527888401),(1573,8188051503),(1576,15369412771),(1581,31435650374687562276347921),(1582,1053962173263577112),(1597,36876148667408661332197442),(1601,9297969753445880012840),(1614,6510280771),(1618,29319919527920163474628669),(1622,463924643527991334),(1657,68726725288027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac090c1350241 0xe14154818505fe 0x61424e8736830b 0x20520c2c3ad06be) (w 0x1f439b41918cf6 0xc00380e283ef 0x886041814e81c7 0x6a42b084bd0411)) (q (w 0x8a601983a88413 0x18dc26984df043d 0x93633d82288497 0x64c0c288150646) (w 0x205417f832d1002 0xcb40cb4193830a 0x65e0c2881505fe 0x65c1cb8399037d))) (q (q (w 0x64c1b1867109b6 0x61440a82ff0c6e 0x21a40c284128327 0xa041a841858326) (w 0x4e40f4800f0ff6 0x65e0c282408327 0x3c1a6813300c9 0x19243238c470106)) (q (w 0x34c414400f8066 0x3c0a387fb0752 0x58a007c8150066 0x4d40fb4065897e) (w 0x78c069c149029e 0x1dfc04084bf14aa 0x1fac00781338116 0x51c3fd400f830a)))) (q (q (q (w 0x4cc0c8800e828f 0x77a007c1850fd6 0xea4069882904d6 0x34e40a8147102a) (w 0x4ce05d83bd0e6d 0x4e409a81430642 0x6143fd825706a2 0x66c0c580a91052)) (q (w 0x27a069c81501a6 0x5b4145817100f6 0x311c323826f05a6 0x205411081cb0646) (w 0x50c0998468813f 0x95c1a88139026a 0xe840cd818b0152 0x20540c2809f073a))) (q (q (w 0x63432c409f81a6 0x34e31b80c502d2 0x65c434882b10b6 0x6143f5809f001e) (w 0x2e7c3b88068801f 0x162406281d30116 0xbb4328862080d3 0x1960408064813f)) (q (w 0x27e2099cbd903d5 0xb3411441478646 0xec4070868c82db 0x2e745bb82e5005a) (w 0x16ec2de889305f6 0x162406281d312de 0x5c609c8a6881c3 0x1274091822107b1))))) (q (q (q (q (w 0x1304154849105fe 0x225c13141238352 0x15242a184d50a3e 0x61625c8cf316aa) (w 0x28420c6c0b50f49 0x2320c8cb6701e2 0x2a2c046c6530c9a 0x200a0cbc64d05c2)) (q (w 0xcdc11384ed036a 0x6540c480a8836b 0x1db404587d88313 0x6fe0c581ec832b) (w 0x8a0efc7f90a85 0x8e0e9858907da 0xd420f6c0df0321 0x1bbc57c41f78286))) (q (q (w 0xbfa120c69d09e6 0x1142128c3850672 0x6fc48e425386de 0x3ce199837501e6) (w 0xb840428a330295 0x97e2f385ae8297 0x39c10c86090345 0x5f41bd41a39886)) (q (w 0x9c606a811084cf 0x15ec108807104f9 0x9d635089b680e3 0x9e6054825706a1) (w 0xc4213dc63d04f5 0x2c7c0d089990cd6 0x16f4125821f099a 0x14743108a13127a)))) (q (q (q (w 0x9fe1708637001e 0x179c073898d17d5 0x15040e7816f1756 0x1354329894901e2) (w 0x15ec031827f09a6 0x3c17085b10a3a 0x267c33584a284ff 0x217c07783dd13e6)) (q (w 0x210c0b282e10a3a 0x2743f78783100a 0x57412c4281801e 0x289c1b18207003e) (w 0x40c140885f133e 0x1e0c4e8880505c2 0x25743f7867b0646 0x1ef433d87d1013a))) (q (q (w 0x57604e800b021a 0x19ec0b6803303fd 0x19ac5be425982ba 0x179c0a842818946) (w 0xdfc12b82b282a3 0xa360658577050b 0x1a2c08b83c508a9 0x11f423d80511276)) (q (w 0x26dc5c4830b0712 0xf7431b857b17be 0x3c28e89f30bce 0x3a4071879a80a3) (w 0xc3c49d86ad022e 0x8bc345817b1282 0x16f4028866b09d2 0x179c0e38a130cb2)))))) (q (q (q (q (q (w 0x1f845ef83dd13e6 0x59431b87db0fba 0x146007857b0a3a 0x128c23d80ed06b1) (w 0x38e1ee89b71712 0x13341878a370b65 0x16f407184e9045e 0x17ac2f381c71426)) (q (w 0x202c4f98c0507ba 0x61c028808b100e 0x3c28e857b17b2 0xc1c14181650c6e) (w 0xd8c4d6837c81c7 0x273431485e5027e 0x38c11383e5102e 0x18a071c25902ba))) (q (q (w 0xa02076c2e10132 0x1fc41ee89f301de 0x5ee0b2880b1022 0x1cc09a80cb03d1) (w 0x2f94130882d0aee 0xb845138207139a 0x15c415687db0fe2 0x110a0e3c2830a96)) (q (w 0x61c0e3819506d2 0x15c41f282830686 0x1460288186838f 0x14740bd808b0266) (w 0x71a0bdc283001e 0x574071817b075a 0x88c14240e384b2 0x179426d85110196)))) (q (q (q (w 0x5ee31b813f0ce2 0x6c4274803d0255 0x179409f85650cda 0x16e42dd85bd0c1a) (w 0x100c1e088e30a82 0x3c28e857b0086 0x29541aa403d8c6e 0xd8c3c881350087)) (q (w 0x89c2a5817b0902 0xab44038811007a 0xc1c2d084bd08e2 0x4ae0ae825901c6) (w 0x5ec09a83630085 0x89c2a58481105a 0x2f643f387dd007a 0x574183812b0116))) (q (q (w 0x11c412c8283055a 0xf607185a1097a 0x201c00784bd01d9 0x10e40b740438fe2) (w 0x19542a0819d0992 0x17942f3860d0b72 0x6545858369027e 0x3c2bd851d0c6e)) (q (w 0xeb43ed40ed8352 0x9a2021c0430257 0x61c0ca834706d2 0x6a40bdc2830116) (w 0x168401e804301da 0x38c1f48471097a 0x57412c82ad013a 0x14a021c065007b))))) (q (q (q (q (w 0x14e1d387e706d2 0x238c0e4897904b9 0x4a071c51d0af6 0xf2c07185331196) (w 0x4bc20683db0782 0x12fc02185a100de 0x4e00782ad007a 0x19ec19183750451)) (q (w 0x10e1a2855a807b 0x95c4f581e10279 0xea400f81bb0a16 0x70200fc67b0646) (w 0x156c00f8363072e 0x10c0d483230cf6 0x574191867b007a 0x6a43d2401f8026))) (q (q (w 0x10e009803d8116 0x1be30585090c19 0x82201fc2a9007d 0xfc037836701ae) (w 0x14b44f985e50086 0x22c3d287b50a3a 0x1ebc007801f0f52 0x157201fc0130ece)) (q (w 0x79432f811f04d6 0x4ec1a784948087 0x151428d89a7029a 0x5540e483c1006e) (w 0x10c39683030ac2 0xfc1f282a9093a 0x1ea404587a503d6 0x1ebc2c38767003e)))) (q (q (q (w 0x7e032800f0026 0xf43d4403f8206 0x12f40098767007e 0xfc3d4403d803e) (w 0xd94544403f8026 0x11cc1e580f9098e 0x16ec2de82e50f4e 0x30416084930102)) (q (w 0x1eac007894300c6 0x7c25e83e902ba 0x4c64187a5007a 0x244a009c09d007e) (w 0x12f424980810396 0x4c2bd8533007a 0x12f40d4801f001e 0xb641a84013803e))) (q (q (w 0x7e12b875306fe 0x53c0a4807d03b9 0x2cfc5598664807b 0x36a01fc7ef0cf2) (w 0x53c1108043976a 0x4d403e882c80df 0xee204ec149029e 0x124c0a4807d026a)) (q (w 0x35e52a81e3029e 0x28a06dc8630f59 0xc8c01982eb068a 0x932051c0130472) (w 0x28e19180a306ea 0x28c01f80330411 0x19ec0ff83a8807f 0xfc051c0330646))))))) (q (q (q (q (q (q (w 0xfc0f78064807f 0xfc005810c807f 0x38e0bd87da80cb 0x3b604e801f0195) (w 0xf0c38484e90afd 0x179c10583c50f36 0x14744f9899d03ce 0x3e602a800f0b12)) (q (w 0x40e00982390261 0x192c04c870d00b5 0x3c00981030fb6 0xf202dc03f00ca) (w 0x3e41a48751051a 0x253c15a88111762 0x12f4405808f040e 0x74c11c828300b6))) (q (q (w 0x4c01f81030fb6 0xc940a54099801e 0x253c04c885d01de 0x12f4408880b00aa) (w 0x74c5d8805b094e 0x162414181030fb6 0xfc4038013001e 0x86c471806c80b7)) (q (w 0x48c1e087db03a6 0x16c25f80810926 0x192c01f8013001e 0x2cdc3f0405b80ca) (w 0x11b422483c11226 0xd9442a84170106 0x13244db836306da 0x16e42de869b098e)))) (q (q (q (w 0x2bb44e18baf15ba 0xfc14185891286 0x16c03487dd024e 0x1b6007801300ca) (w 0xf4440f81351059 0x78c04e849301d6 0x4e4234409994aa 0x32c0a682c504ae)) (q (w 0x2642498163006e 0xde0d480130472 0x55a04cc75101d9 0xc5408a82e9071a) (w 0x3bc4cf8a91065e 0x1b404c87d906d2 0x1f9c02887e100aa 0x12f408183490fba))) (q (q (w 0xa0c0348037094e 0x16c11c8637007e 0x4c032800f0b12 0x20425f80d68027) (w 0x32c01e40138026 0xfe0418042806f 0x2172021c4df035d 0x146009838500ae)) (q (w 0x52409c85331551 0x1a2a02dc1670442 0x16f436e86d90086 0x1964509893d06ba) (w 0x10e31b8013001e 0x16a032c1230fcd 0x4e462e405b80a2 0x14402d877a80d3))))) (q (q (q (q (w 0x884034814880a3 0x19242028c5c80b7 0x2a41b082570c56 0x16c0c5819b1052) (w 0x1664034c37506ca 0x8c42e405180a2 0x192011c385001e 0x4c011888300ae)) (q (w 0x130406b406580a2 0x11e408c8bfb02ce 0x88428e82e10c42 0x217c31b800f02ce) (w 0x94444180570fce 0x196028801300ca 0x3341ef802701ed 0x1dcc47183ed048a))) (q (q (w 0xc0c1af8a790392 0x8c108876b093a 0x14402b800f0af6 0x8e032876d0026) (w 0x9bc145807b13d5 0x1b616682d30c8e 0x95c1a8814308c1 0x62c0cd80a90ff6)) (q (w 0x1d9c166806d00b6 0x1474032857b0046 0x8e52d8051001e 0x8e011806900be) (w 0x2a412b81f70515 0x62c0cd88290ff6 0x152c05d882c80a3 0x1fe45d5854080b7)))) (q (q (q (w 0x5f4129405f801e 0x39c08885750226 0x4c25c805f00cb 0x1b634487b080d3) (w 0x134c26a865303bd 0x277c519814b0802 0xe140e98bb110ba 0x3c00985890972)) (q (w 0xd7c41640818046 0x17403e8135068a 0x105202ec14f0292 0xacc09a81390456) (w 0xb4c2bb825706a2 0x14405487fb05a2 0xc8c02e818b0336 0x8c083823900bb))) (q (q (w 0x134c26a88588107 0x23c2f38043039a 0x2bd403889751886 0xe1402b80830422) (w 0x3c00985890972 0xe1442e80810046 0x1a60e7806880e3 0x1a4408885630ae9)) (q (w 0x29c12580dd01ce 0x12e4509893d0b7a 0x4c17085b10c6e 0x1a40c84081801e) (w 0x134c26a865301e2 0x4c2d880ad0102 0x1a6170800f00c6 0x39c0d1836f0ae9)))))) (q (q (q (q (q (w 0x29a040c013000e 0x18dc509893d0b7a 0x1b2041c00f0026 0x6443fc81cf1732) (w 0x20c26984d50ca6 0x15c03180690102 0x4c17085b1015a 0x37446f4069801e)) (q (w 0x16c450980830a7a 0xf1a036c00f05c2 0x17142a387b10de6 0x15c46f80dd0ff2) (w 0x3c00982e10b62 0x1884032812c8103 0x2040e782f30a72 0x15c31b84b91286))) (q (q (w 0x4c17085b1015a 0x1eda032c00f0b0e 0x134c26a80650a7a 0x4c007806900da) (w 0x85434e406585c2 0x39c621847f0c12 0x284c49e80830b7a 0x12e413f85b1015a)) (q (w 0x3c009851d0c42 0x19b2034c2e10c6e 0x85427d869d0bce 0x39c62181110c12) (w 0x252407881cf025a 0x1a426984d5032e 0x15ec13f862100c6 0xb842d880650a3a)))) (q (q (q (w 0x12e40078057015a 0x2174031c0130c6e 0x10a032c023070a 0xf1a034c0130972) (w 0x147c57c8543005e 0x1b6c36e86f10d16 0x17a409f402f801e 0xf8c17e85cf0d42)) (q (w 0x1b6401786fb0d16 0x250c1ae86db0dba 0x1b600980ad00ae 0x310c10c836f0621) (w 0x213430e852101ce 0x243a040c00f0a8a 0x2040ec80070366 0x206009800f0c6e))) (q (q (w 0xc4c05c8029022d 0x1f2c10c82bb008e 0x4c00780ad0972 0x26d409f40298006) (w 0x45a014c02906de 0x11e012802b8056 0x204014861d0a8a 0x18dc0078c7b0972)) (q (w 0x1b2c36184cd0026 0x8d2014c68d0daa 0xf8c014826305fa 0x13e427d86f10df6) (w 0x16ec3298c7b099a 0x15c31b84b900da 0x1a426984d5001e 0x1c4c31040298026))))) (q (q (q (q (w 0x151c0ec80070366 0x9d2003c00f078e 0x1b6009817d09f6 0x1b413180470a8d) (w 0x1afc345851f000e 0x1b7436c86df0de2 0x12e44a1835d0db6 0x134c26a80570c6e)) (q (w 0xa42c3801300d2 0x3440884007801e 0x25740b840298342 0x14402e82210292) (w 0x41c00385b90a66 0xe14011807100ca 0x238c0128114800f 0x12e41ef826303e6))) (q (q (w 0x3c2bd801300ae 0x12c01588e2804b 0xba43428025078a 0x1b4014862105ce) (w 0x133434886f10df6 0x15c31b84b90d16 0x1354269800f0a3a 0x1b0436e40258026)) (q (w 0x15940db81d906ba 0x179c12f8949033a 0x147431b85bb175e 0x10a014c00f0af6) (w 0xe140038029004a 0x8c03880650972 0x532003c8830026 0xfc24e87c7026a)))) (q (q (q (w 0x16c054402986be 0x5340c5819b026a 0x1c3de803f00de 0x95c0df806e8057) (w 0xb34007803f08c2 0x1ef4015851d0af6 0x3122015c00f000e 0x16245d8814b043a)) (q (w 0x201401487ef0056 0x4c00784b9000e 0x3cc3d240078046 0x1c54d8023020e) (w 0x138c06f85c48053 0x31ec26682fb1042 0x16ec329853d0a6e 0x4c26a84d30c6e))) (q (q (w 0x138c3da402b801e 0x2d7c2a340478026 0x8601081d70562 0x1a5c0c78089090d) (w 0x1752025c6f50de2 0x63c3f48b9901aa 0x151c179809f035a 0x1654010804b078e)) (q (w 0x312c63d85e50a3e 0x250c0238beb136e 0xe142bc85870056 0x134c31b84b9060e) (w 0x3c009802309aa 0xae0238c7a8043 0x134c31b800f0b76 0xaa025c01309aa)))))))) (q (q (q (q (q (q (q (w 0x4c26a84d30c6e 0x13ec138812c8057 0x16e00984b909c6 0x1fa40be80b1022d) (w 0x6b402d89b71896 0x73c0eb82f3013e 0x250c015851f0a86 0x134c51d80210096)) (q (w 0x12e40038307070a 0x4c01180290c6e 0x41c0794021801e 0x4c023821e8057) (w 0x1760fc85b0808f 0xa1c03e826b0e59 0xb944c34065851e 0x20c06680dd00ca))) (q (q (w 0xac023858700ba 0x24f42dc85bd0646 0x1c1c280210caa 0xa431b84b9001e) (w 0x1332010c0130046 0x16ec046865301ea 0x13542698637001e 0x179c1ac40478026)) (q (w 0x16c33689b71896 0x3c40e7809f035a 0x11c32b8949033a 0x18dc25c84d309aa) (w 0x3c009851d0af6 0xc60281f480b7 0xac01140038a3a 0xbe40e480648057)))) (q (q (q (w 0x20c51b80cd01ba 0x1bec0d784e30006 0x80c26686910d96 0x16e449e83230972) (w 0xe1402d86550b7a 0x4c011857b0c6e 0x16b42d54003801e 0x2144015800309be)) (q (w 0xe14014802100b6 0x4c25c8007060e 0x2b8a001c6370046 0x1f9a000c0010092) (w 0x31ec010c01309c6 0x4c26a84d30c6e 0x1540a983728053 0xd7436b802f0dc2))) (q (q (w 0x3c00985890972 0x844db8c4b0057 0x135401485bb175e 0x3c009863709a6) (w 0x312c2d686e68053 0x24f442880210cda 0x4c31b84b90052 0xa640154029801e)) (q (w 0x2ebc2f3825f027e 0x3c28e86370b76 0xae00984d509a6 0x12456481530839) (w 0x3c00985890972 0x1f41358744805f 0x3342dc828f050e 0x7240e688590a82))))) (q (q (q (q (w 0x3c28e858911c6 0x12600984d509a6 0x54c34e830504cd 0x1dc024816f00aa) (w 0x844db8c4b005e 0x135401586810d32 0xa4191863709a6 0x4c25c8385060e)) (q (w 0xe140218a9b0046 0xa601180130972 0x134c02381ed155d 0x3c2c4801303a6) (w 0x2b2414989748057 0x20c2de85ab0d3a 0x195449e88510802 0xa40e98bb10056))) (q (q (w 0xc1c1c280030b12 0x4c25c800f000e 0x29ba001c6370046 0x1a7435b8c49186e) (w 0x12e4428893d0406 0x4c31b86550b7a 0x3cc3de4029801e 0x8c0018007020e)) (q (w 0xfc028814e8057 0xc26382a7005f 0x13ec00085c4807f 0x169c3368b0909ce) (w 0x147c31e86b30a86 0x12e426c89a30e3e 0x74c2c484591762 0xc1c01f800f0026)))) (q (q (q (w 0x2a6c3f7802b0046 0x6ba000c003000e 0x1a4400984b91416 0x186413d8892807f) (w 0x16e40174043801e 0x10c01f851f0a86 0x1fbc0e98001070a 0x8c00180071536)) (q (w 0xbe007802b0b12 0x4c084814110bd 0x1b9a01fc00f0b12 0x137c16e82051896) (w 0xfc017841b0c7e 0x12e40e980010802 0xc0038a9b0fde 0x3c01585890046))) (q (q (w 0x174342402f8026 0x83c10586a5094a 0x112c2f385651612 0x2ec4009804310a2) (w 0xfe0078a850a3a 0x137c2e08717035d 0x10ec01f841b0c7e 0x10040178a8511c6)) (q (w 0xac2c481d30002 0x12e40018a9b0fde 0x8c1c28013001e 0x1f72000ca5b000e) (w 0xed431082e1075a 0x1f72001c7f3076e 0x1884170884d16a2 0x2400283b50b12)))))) (q (q (q (q (q (w 0x106420883b70762 0x1eaa003c7f3001e 0x18dc00080070006 0x16240e9884c8007) (w 0x240028a3b0f56 0x3c20c84110762 0x20cc0018a9b0fba 0x3407940058002)) (q (w 0x8c43d540098006 0x2a6c3ee80050012 0xec400788330006 0x1f9a000ca5b0002) (w 0x143c2f28169075a 0x7ac3d240038026 0x41c2dc8003000b 0x18c3f840098002))) (q (q (w 0x4004800d8116 0x8e00588188013 0x1f62015c1230f49 0x5142f287db11de) (w 0x4c27b802b0a1e 0x1ff2017c0010046 0x17940b488110252 0x8c00984f70a1e)) (q (w 0x1ea409487a6807f 0x3c2dc853d007e 0xf42bb8188807f 0x31405e854b0a1e) (w 0xbc01f80471386 0x13dc2dc80090506 0x2600080230026 0x14083857101c5)))) (q (q (q (w 0x8c083800d03d6 0x51416b40058002 0x2042017c0130056 0x93c3f8803f80ae) (w 0xbc01180130087 0x2400080050506 0x19bc22d8afa800b 0x7ac3ec83690706)) (q (w 0xf8431b81070116 0x16f42dd80050026 0x260008023001e 0xa6c1748aa313e9) (w 0x1c0c2668273041a 0xda409f845b15f6 0x16f42dd80130b12 0x48406d402f801e))) (q (q (w 0x1f6415482ff093a 0xa0c070802f0093 0xf84011800f0012 0x260098001000a) (w 0x4c08381eb05ad 0x48c16b402f8002 0x24127802f0506 0x8c009800507c2)) (q (w 0x4ac05e40058002 0x20da004c0010026 0x94056838314ce 0x2f7c0f587d906d2) (w 0x41c25c800d0012 0x16ec00286370026 0x3600780010046 0x194c3f084b514cd))))) (q (q (q (q (w 0x5e430583910b42 0x2f7c2f28a710d22 0xda409f89b708b6 0x240a282ad0fb2) (w 0x18dc00984f70056 0x16f42dd85b9000a 0x341418023001e 0x2c7c5f5400d8002)) (q (w 0x202c13b85e51332 0x16f42dd85b90026 0xfc3bc402f801e 0x3402389c3018a) (w 0x3c002857b0026 0x9f2006c0010046 0x7ac3ec80570b16 0x15ec0098217020e))) (q (q (w 0x2c7a01fc001001e 0x29e46128a7101f6 0x804009800f06d2 0xfc141804900c7) (w 0x16f400683e1042e 0x401180130b76 0x3600780050af6 0x3c00089db0fb5)) (q (w 0x942f3813e8093 0x284c0f587d906d2 0x1240008023020e 0x14a012c005001a) (w 0x94141802b028a 0x401186370092 0x4c021800d000a 0x9600680010046)))) (q (q (q (w 0x1f6457a85e700c5 0x93c26a82830246 0x941f08a13007e 0x8c002857b001a) (w 0x160098001001e 0xec3ed812303d5 0x14325800b103a 0xc3d240058002)) (q (w 0x401185b909ee 0xe9a006c0b50026 0xee015802597b2 0x2bb45b78b350f95) (w 0x2cea01fc00f0026 0x137c014836b056e 0xfc32984ad0a06 0xa600984b902fe))) (q (q (w 0x18dc00989110fcd 0x1f9c41880128087 0xfc32980430712 0x340148283038a) (w 0x40118005060e 0x57c61c400d8012 0x2cd43e586b3015e 0x134c32984cd156a)) (q (w 0x12e40bf85bd0b76 0x1f82024c00f0026 0x29f405a87a50ab2 0x124281850708ba) (w 0x60425c817f17be 0x4c27b8005060e 0x242dd85b90c6e 0x4011800f001a))))))) (q (q (q (q (q (q (w 0xee00283070076 0x2c7c533866b1331 0x2cc400785e3043e 0x32944db40498026) (w 0x18dc0248bf90142 0x194c10085bd0b76 0x4c007857b007e 0xfc25587e6807f)) (q (w 0xec0148283038a 0xc1c0098009001a 0x260008023000a 0x4c01181691021) (w 0x13dc28785e50002 0x360008013017a 0xa3c143807d03b5 0xb9406e82f90392))) (q (q (w 0x4c00780a7019a 0x6aa014c0010b72 0x3014014828306f2 0x13dc183802f008e) (w 0xf842de85bb0c6e 0x147400980bd055a 0x4011800d0af6 0x3c00285b90012)) (q (w 0x2ac425804a8053 0x2e3c1b180951386 0x38406285bd0b76 0x149c00780130116) (w 0x31402389c2805f 0xec2bd802e8077 0x24014808b0506 0x40118005001e)))) (q (q (q (w 0x2f45ec87da8013 0x2442014c0010026 0x105c0c386490022 0x13dc5ec800305a2) (w 0x4c00080230c6e 0x63429980290302 0xc641204003800a 0xdb41b5810f0042)) (q (w 0x134c0c2804303aa 0x5fc25c8a1309aa 0x60400780130b12 0xadc273810a8023) (w 0x24441c18a91136e 0x15408a80e5021e 0x5fc25c86370022 0x297a008c1810026))) (q (q (w 0x4415483030392 0xc1c00780030b12 0xa400480010046 0xc1c0124003800a) (w 0x35c1b081888023 0x107c123402194aa 0x141457c846307e2 0x1f843f384e318f6)) (q (w 0xe1c01084a70982 0x10c1b6836b0712 0x71450984d309aa 0x2ab431b83071286) (w 0xac004800f0b12 0xc00280290022 0xe00980010046 0x26640b486f707bd))))) (q (q (q (q (w 0x5bc13185e70dda 0x9600780130972 0x18dc0098911030d 0x61a017c1810046) (w 0x211201dc01309c6 0x19b428285e708c6 0x634099802f0076 0x14742a080250c6e)) (q (w 0x1354007857b033a 0x2425c8a1309a6 0xa40c0801302fe 0xc0008023000a) (w 0x4540678456805f 0xbc02a8bc5039a 0x13540ce8541004a 0x5fc4a48a1309a6))) (q (q (w 0x8c00981810972 0x1401480090002 0x3c001857b0a3a 0x5a40a8857e804b) (w 0x13043f087e709c6 0x7540e681c50042 0x94008802b1292 0x4c00780030af6)) (q (w 0x240008023000a 0x192409c88f88007 0xb4440884171222 0x18dc2bc85b5001a) (w 0x2f411385270046 0x2042006c0130002 0xbcc02f811101d2 0x134c0c281cf03ae)))) (q (q (q (w 0x250c25c8a1309aa 0x972008c00f0026 0x11406c884f0ae2 0x724088811701ca) (w 0x4402e819101e2 0x250c01e8173001a 0x12e450984d30a96 0x24011800f0506)) (q (w 0x2f4113800305d6 0x3600280010026 0xf9433685e51399 0x340d581b509c6) (w 0x141838527044e 0x2f41f080230c6e 0x284a006c0010026 0x202a008c28300b6))) (q (q (w 0x6ac19b89d9024a 0x344a481c90022 0x4c00783e1017a 0x40118005060e) (w 0xc12780030012 0x165c00080230012 0x7242c485448007 0x7ac5ec83030f56)) (q (w 0x3c0c0808b0fba 0xc40383b70762 0x1c3d540058002 0x2c31b81c5028a) (w 0x40028003100e 0x4742558c9c800f 0x6f43d582e10fe6 0x41c00387dd01c2)))))) (q (q (q (q (q (w 0xedc403800b000a 0x3c0008003076a 0xe29a80018026 0xeac01885170f49) (w 0xa5c05140058002 0x40430540078fb2 0x19ec00b83ab0646 0x2004c0010512)) (q (w 0xabc000400b8a2e 0x5ea003c007001b 0x408387db002e 0x2ca003c0070016) (w 0xcc0a4830303fa 0x462888050372 0x41c0f5400f8fde 0x1e00387ef001e))) (q (q (w 0x2007c2370001 0x154c0004011892e 0xf9400b87d48027 0x2d8c31383d314d2) (w 0x12fc52484931196 0x1dac3ec82970002 0x1e0008517000e 0x23c1fb82071149)) (q (w 0x72402a858d0782 0xeac12187e10bde 0x49c3b58097046e 0x6a010c001002e) (w 0x1f5407e88bf0126 0x8dc1d583e50f3e 0x149c04b801702ea 0x84002401b8002)))) (q (q (q (w 0x16003801b0a4e 0x2003c59f0001 0x16740004021879e 0x961d580008047) (w 0x2014c52b0001 0x1544000402b8aae 0xc62a78000805f 0x201dc3d70001)) (q (w 0xcec000403f87a6 0x11e47380008087 0x2024c4470001 0x292c000404b888a) (w 0x16e5ae800080a7 0x202ec9c70001 0x1384000405f8986 0x196565800080c7))) (q (q (w 0x21b2034c1370001 0xbbc000406d8006 0x5e00b800080df 0x2038c0970001) (w 0xc49540779382 0x1fe03f800080fb 0x2040c003159d 0x184000401d803a)) (q (w 0x20e24c800080c3 0x2044c54d0001 0x7ec000408d8192 0x1d603a8000811f) (w 0x2049c1610001 0x272400040958486 0x6600c8000812f 0x34a000c1050001))))) (q (q (q (q (w 0x2c00240038006 0x232c2998052800b 0x94018800f098a 0x24005c01700e2) (w 0x3e00282eb0022 0x84a04cc1191059 0xc400e83b902ce 0x1c401280950112)) (q (w 0x22007c00f002e 0x59c0e540098022 0x740478078802f 0x22c00880bc8063) (w 0x1ac0654079800a 0x78c616803d06c6 0x1fc4045806f1022 0xa0c03c82830116))) (q (q (w 0x204201ec005001e 0x3c02b800506e2 0x1fc400187fc80af 0x15e007800500ae) (w 0xf402b80310129 0x206406280c08063 0x140078031100a 0xc62cb803c801f)) (q (w 0x2201ec03b02ed 0x1d4401b400985d6 0xbac0188349003e 0x22c00580090022) (w 0x241414011800a 0x16002800b0022 0x22429382b100fd 0x26ea004c071014a)))) (q (q (q (w 0x8b400e8b17016e 0x3432280090092 0x16018800514b2 0x17841708bb30fb9) (w 0x1782004c0050fe6 0x140a287dd05c2 0x3411d87dc8017 0x201c1b4800b0f56)) (q (w 0x3c3f988330012 0x2e33d82548013 0x165c004801b0009 0x176c01a80be800b) (w 0x9e2004c05b091a 0x64c0cd818b0ff6 0x2c063400f8272 0x19ec0a3400b8cf6))) (q (q (w 0x1ec20381e88023 0x254c04383a30ff6 0x18a400781588037 0x20c02e802b0c4a) (w 0x1c010808d008e 0x41688158800f 0x18ac24182b10112 0x54007c4910c5a)) (q (w 0x3a00ac0050042 0x1da007c4910c4e 0x5400fc029003a 0xa6010800e802b) (w 0x144b282d90385 0xdd4248806f0c4e 0x7e00f80288057 0x1c00a80210055))))))))) (q (q (q (q (q (q (w 0x91c2f3842c800f 0x114c342804f02fa 0x279c6138c430466 0x28cc042821100b2) (w 0x20a200ac0050b06 0x66427883a301fe 0x8619a816706ea 0x192003c013000d)) (q (w 0x1cc12e401d803a 0xec143807b064e 0x94031808d051e 0xa600282db000e) (w 0x23412d402b8046 0xa8c1b189e5040e 0x59c19f838510ba 0xac16b82db0046))) (q (q (w 0x94028801a8057 0x1cb200dc02b068a 0x6544800103a2 0x279c1b1840f0131) (w 0x1411080190002 0xe1442e8017004a 0x6c01582d702ce 0xf400c846a8003)) (q (w 0x1e00384c5004a 0x143f089d90fcd 0x40108006802f 0x5b442980288003) (w 0x1a423a80230fa2 0xdd400840078cf6 0x19ec01980070452 0x2a003c3230002)))) (q (q (q (w 0x400381a5097e 0x10fc0614001801a 0x17c0348063055a 0x202a003c0050046) (w 0x2e00087e10116 0x201c3d480150fb5 0x4600084b90fe2 0x1c008808b05ad)) (q (w 0x192c1a1828309ee 0x1140f340078002 0x1403180430782 0x2c2c08343030e) (w 0x414180070072 0x5ac3ed4011800a 0x400287f10f52 0x6541b48b7c802b))) (q (q (w 0x440c383dd002a 0x1c01c81650016 0x1e00080050506 0x43f7808b1031) (w 0xa0c00380118b2e 0x26c02040078002 0xfc04b860b08ee 0x18c04682ad00be)) (q (w 0x14011802500d2 0x66000819e802b 0x64045801f002d 0xa0c27b80150692) (w 0x5e000864b000e 0x61c0f384d11959 0xab41e0802f0a36 0x16040128063011a))))) (q (q (q (q (w 0x1401180390016 0x414180170002 0x6e00e800e8033 0x61c0f383c1004a) (w 0x2c2c087a900aa 0x7600080050072 0xb41248ac70101 0x215455282b9119a)) (q (w 0x79c35a84eb0866 0x1540c383dd00ce 0x22c5ef87dd0f4a 0x160400c8349003a) (w 0x5c01c81650016 0x1400382830c6e 0x414180110002 0x2e0838007801a))) (q (q (w 0x4600080150f51 0xdc400183090f4d 0x1c00a87a50f56 0x432584f70022) (w 0x117441c89f28023 0xf0401783f30a36 0x8c1568063011a 0x141ee8581004a)) (q (w 0x1c0098874802b 0x66000859a802f 0x1f8440d80031075 0x7600380130032) (w 0xd8c00781a700a5 0x1694337806f03c6 0x10f464e826500fa 0x80412789c3166a)))) (q (q (q (w 0x2ddc5b785830c6e 0x643f38005018a 0x181c34e400f8022 0x1b42f3836d0712) (w 0x5a410089e909c6 0x142c184dd0c6e 0xf7462d80190fba 0x760028583003a)) (q (w 0x3c00e8c9d0005 0x3400b80110032 0x1f6c52c88188007 0x217a007c0010006) (w 0x165c42187bd002a 0x1c0098003002e 0x9c11f811a8023 0x5600583f307f2))) (q (q (w 0x128c390815b0b9d 0x22bc26e84f909b2 0xe4415b801508be 0x160c25a8b6f072a) (w 0x5600283dd018a 0x1340c1823d0235 0xf741f983f709fe 0x6a005c0050016)) (q (w 0x217c00a800b0782 0x20cc42180c5096a 0x160c00185970fde 0x4c02580050022) (w 0x34003800f0006 0x23404b80528007 0x1c00184bf0126 0x292424280088017)))))) (q (q (q (w 0x260038003097e 0xfcc2bf845d0449 0x124c24683c108f2 0xf742578003097e) (w 0x2a006c007000a 0x1c00180910046 0x261a080088017 0x16443d7800d0f69)) (q (w 0x1400180390016 0x60008008800b 0xafc2fc85fb0a31 0x12fc03a806104da) (w 0x400382d30006 0x124c484882d00a6 0x12fc453805b14aa 0xe400282390122))) (w 0x7c2000c0070006 0x380010006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h3 h14 h22 h28 h56 h58 h59 h60 h63 h64 h74 h89 h93 h94 h106 h107 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4044,(R u1 Z5 1),(R u1 Z5 1)⟩,Z913,Z1858,(R u120 Z2896 120)⟩,⟨Z292,Z1112,(R Z2086 u42 42),Z3318⟩,⟨Z531,(R (R (R Z1338 u74 74) u89 89) u122 122),(R (R Z2456 u64 64) u176 176),Z3661⟩,⟨Z778,(R u93 Z1591 93),(R u60 Z2655 60),Z3955⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,Z947,(R u101 Z1890 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z328 71),(R u7 Z1149 7),(R (R Z2194 u59 59) u171 171),Z3386⟩,⟨Z582,(R Z1388 u89 89),(R u57 Z2497 57),Z3746⟩,⟨Z801,Z1652,(R u120 Z2692 120),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4109,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1935 101),(R u121 Z3136 121)⟩,⟨(R u71 Z366 71),Z1209,(R u106 Z2264 106),Z3493⟩,⟨(R Z647 u69 69),(R Z1442 u124 124),(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨(R u65 Z847 65),Z1712,(R (R Z2777 u22 22) u56 56),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z180,Z4147,Z180,Z180⟩,Z1021,Z2026,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R (R Z462 u14 14) u42 42),(R u57 Z1239 57),Z2386,Z3606⟩,⟨(R Z728 u143 143),(R (R (R Z1525 u14 14) u22 22) u29 29),Z2613,Z3930⟩,⟨Z892,(R Z1788 u3 3),Z2799,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4066,(R u1 Z16 1),(R u1 Z16 1)⟩,Z919,Z1868,(R u120 Z2906 120)⟩,⟨(R u7 Z304 7),Z1125,(R u106 Z2145 106),Z3323⟩,⟨Z547,Z1353,Z2478,Z3670⟩,⟨Z785,Z1609,(R u60 Z2662 60),(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4090,(R u1 Z40 1),(R u1 Z40 1)⟩,Z954,(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1169 71),Z2228,Z3413⟩,⟨(R Z595 u74 74),Z1392,(R u121 Z2519 121),Z3756⟩,⟨Z806,(R Z1656 u94 94),(R u37 Z2706 37),Z3984⟩⟩,⟨⟨⟨Z155,Z4118,Z155,Z155⟩,(R (R Z996 u28 28) u148 148),(R Z1957 u110 110),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z370 71),(R u120 Z1215 120),(R u37 Z2278 37),Z3505⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z1446 u124 124),(R (R Z2567 u58 58) u178 178),(R Z3902 u22 22)⟩,⟨Z864,(R Z1737 u42 42),Z2784,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z184,Z4156,Z184,Z184⟩,(R u93 Z1051 93),(R u120 Z2049 120),(R u63 Z3226 63)⟩,⟨Z497,(R u57 Z1251 57),(R u63 Z2394 63),Z3612⟩,⟨(R u71 Z740 71),(R u63 Z1560 63),(R (R Z2619 u59 59) u179 179),(R Z3941 u22 22)⟩,⟨Z899,Z1818,(R u63 Z2821 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4071 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,(R u37 Z1874 37),(R u120 Z2910 120)⟩,⟨(R u7 Z315 7),Z1129,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3328⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2483 u110 110),Z3696⟩,⟨Z791,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2676,(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,Z964,Z1905,(R u121 Z3040 121)⟩,⟨(R u7 Z341 7),(R u71 Z1175 71),Z2232,Z3424⟩,⟨Z626,Z1423,(R u121 Z2532 121),Z3817⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),(R u101 Z2732 101),Z3988⟩⟩,⟨⟨⟨Z159,Z4122,Z159,Z159⟩,Z1005,(R u37 (R u7 Z1973 7) 37),Z3168⟩,⟨(R u1 Z396 1),(R u120 Z1221 120),(R Z2325 u110 110),Z3547⟩,⟨(R u7 Z710 7),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R Z2589 u122 122),Z3913⟩,⟨Z878,(R u106 Z1753 106),(R u120 Z2791 120),(R Z4010 u22 22)⟩⟩,⟨⟨Z188,(R u93 Z1060 93),(R u120 Z2054 120),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z509,Z1296,(R (R Z2429 u107 107) u127 127),Z3635⟩,⟨Z754,(R u63 Z1572 63),Z2643,Z3946⟩,⟨Z904,Z1831,(R u120 Z2836 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4077,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z940 u3 3),(R u37 Z1882 37),(R u57 Z2925 57)⟩,⟨(R u71 Z320 71),(R u7 Z1143 7),Z2185,Z3372⟩,⟨Z577,Z1374,(R Z2487 u110 110),Z3706⟩,⟨Z797,Z1639,Z2683,(R (R Z3972 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R u37 Z1910 37),(R u57 Z3110 57)⟩,⟨(R Z360 u136 136),Z1199,(R u60 Z2242 60),Z3469⟩,⟨(R u93 Z635 93),Z1431,Z2545,Z3824⟩,⟨(R u1 Z825 1),(R u101 (R u65 Z1692 65) 101),Z2753,Z3993⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4140 u107 107),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1017,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z431 65),Z1225,(R (R Z2354 u14 14) u42 42),Z3599⟩,⟨(R u7 Z720 7),(R u93 (R Z1499 u89 89) 93),Z2594,Z3920⟩,⟨(R Z885 u22 22),Z1761,(R u120 Z2795 120),Z4017⟩⟩,⟨⟨Z285,Z1103,Z2064,Z3306⟩,⟨(R Z519 u3 3),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2437,Z3644⟩,⟨Z768,(R u93 Z1582 93),Z2647,Z3950⟩,⟨Z908,(R Z1843 u164 164),(R u120 Z2890 120),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4045,(R u1 Z6 1),(R u1 Z6 1)⟩,Z914,Z1865,(R u120 Z2898 120)⟩,⟨Z293,Z1121,(R u121 (R u106 Z2096 106) 121),Z3319⟩,⟨(R Z541 u107 107),(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),(R (R Z2458 u64 64) u176 176),Z3663⟩,⟨(R Z779 u14 14),(R Z1604 u127 127),(R u60 Z2656 60),Z3958⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4087 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,Z948,(R u101 Z1891 101),(R u121 Z2935 121)⟩,⟨(R u71 Z330 71),(R u71 Z1161 71),(R (R Z2195 u59 59) u171 171),Z3388⟩,⟨Z591,(R Z1389 u89 89),(R u57 Z2499 57),Z3749⟩,⟨Z802,(R Z1653 u94 94),(R Z2697 u124 124),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4112,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨(R u71 Z367 71),Z1210,Z2267,Z3496⟩,⟨Z680,(R Z1443 u124 124),(R (R Z2563 u58 58) u178 178),Z3896⟩,⟨(R u65 Z849 65),Z1724,(R u120 Z2780 120),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z181,Z4148,Z181,Z181⟩,Z1022,Z2029,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R (R Z465 u14 14) u42 42),(R u57 Z1244 57),(R u63 Z2388 63),Z3608⟩,⟨(R u71 Z733 71),Z1553,(R (R Z2615 u59 59) u179 179),Z3936⟩,⟨Z894,(R Z1791 u3 3),Z2804,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4067,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z921,Z1869,(R u120 Z2907 120)⟩,⟨(R u7 Z305 7),(R Z1126 u94 94),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3324⟩,⟨Z548,Z1355,Z2479,Z3689⟩,⟨Z787,Z1614,Z2663,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨Z334,(R u71 Z1171 71),(R u60 Z2229 60),Z3415⟩,⟨(R Z596 u74 74),(R Z1393 u89 89),(R u121 Z2523 121),Z3810⟩,⟨Z808,Z1657,(R u37 Z2712 37),Z3985⟩⟩,⟨⟨⟨Z156,Z4119,Z156,Z156⟩,Z999,Z1958,Z3158⟩,⟨Z386,(R u120 Z1217 120),(R u37 Z2281 37),Z3506⟩,⟨(R (R Z702 u94 94) u110 110),(R u93 Z1487 93),Z2583,Z3904⟩,⟨Z866,(R u106 Z1749 106),Z2786,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z185,Z4160,Z185,Z185⟩,(R u93 Z1054 93),Z2050,(R u63 Z3231 63)⟩,⟨Z499,Z1288,(R u63 Z2401 63),Z3613⟩,⟨(R u71 Z742 71),(R u63 Z1562 63),Z2633,Z3942⟩,⟨Z901,Z1819,(R u63 Z2824 63),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,(R u37 Z1876 37),(R u120 Z2911 120)⟩,⟨(R u7 Z316 7),(R u7 Z1135 7),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3351⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2484 u110 110),Z3699⟩,⟨Z794,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2677,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,Z966,(R u37 Z1906 37),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨(R u7 Z342 7),Z1177,(R u60 Z2233 60),Z3425⟩,⟨(R u93 Z628 93),Z1425,Z2537,Z3820⟩,⟨(R u1 Z819 1),(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3989⟩⟩,⟨⟨⟨Z160,Z4123,Z160,Z160⟩,Z1008,(R u37 (R u7 Z1974 7) 37),Z3178⟩,⟨(R u1 Z401 1),Z1222,Z2332,Z3550⟩,⟨(R u7 Z713 7),(R (R u93 (R Z1495 u89 89) 93) u94 94),(R Z2591 u122 122),Z3914⟩,⟨Z879,(R u106 Z1755 106),(R u120 Z2792 120),(R Z4011 u22 22)⟩⟩,⟨⟨Z189,(R u93 Z1064 93),(R u120 Z2056 120),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z512,Z1305,(R (R Z2433 u107 107) u127 127),Z3637⟩,⟨Z758,(R Z1574 u29 29),Z2644,Z3947⟩,⟨Z905,(R Z1839 u164 164),(R u120 Z2839 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z943 u3 3),(R u37 Z1885 37),(R u57 Z2926 57)⟩,⟨(R u71 Z321 71),(R u7 Z1145 7),Z2188,Z3382⟩,⟨Z578,Z1377,Z2488,Z3742⟩,⟨Z798,Z1641,(R u120 Z2685 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4106 u107 107),(R Z87 u74 74),(R Z87 u74 74)⟩,Z971,(R u37 Z1911 37),(R u57 Z3111 57)⟩,⟨(R u71 Z362 71),(R (R Z1204 u22 22) u56 56),(R u60 Z2243 60),Z3471⟩,⟨(R u93 Z637 93),Z1432,Z2548,Z3825⟩,⟨(R Z833 u145 145),(R u101 (R u65 Z1698 65) 101),Z2758,Z3994⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4141 u107 107),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1018,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z436 u74 74) u89 89),(R u120 Z1226 120),Z2382,Z3601⟩,⟨(R u7 Z722 7),Z1513,Z2600,(R Z3924 u107 107)⟩,⟨(R Z887 u22 22),Z1765,Z2796,Z4019⟩⟩,⟨⟨Z287,Z1106,(R u57 Z2076 57),(R u120 Z3310 120)⟩,⟨Z520,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2439,Z3645⟩,⟨Z775,Z1584,(R u60 Z2649 60),(R Z3952 u107 107)⟩,⟨Z909,(R Z1844 u164 164),(R u120 Z2891 120),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4048,(R u1 Z7 1),(R u1 Z7 1)⟩,Z915,Z1866,(R u120 Z2900 120)⟩,⟨(R Z295 u69 69),(R Z1123 u94 94),(R u121 (R u106 Z2100 106) 121),Z3321⟩,⟨(R Z545 u107 107),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z2460 u64 64) u176 176),Z3665⟩,⟨(R Z780 u14 14),Z1606,Z2657,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4088 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,Z950,(R u101 Z1892 101),(R u121 Z2936 121)⟩,⟨(R u71 Z331 71),(R u71 Z1163 71),(R (R Z2196 u59 59) u171 171),Z3390⟩,⟨(R Z593 u74 74),(R Z1390 u89 89),(R u57 Z2503 57),Z3752⟩,⟨Z803,(R Z1654 u94 94),Z2700,Z3981⟩⟩,⟨⟨⟨Z141,(R Z4116 u107 107),Z141,Z141⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1938 101),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u71 Z368 71),(R u120 Z1212 120),(R (R Z2274 u107 107) u124 124),Z3500⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1444 u124 124),(R (R Z2565 u58 58) u178 178),(R Z3898 u14 14)⟩,⟨(R u65 Z853 65),Z1728,(R u120 Z2781 120),(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z182,Z4151,Z182,Z182⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R Z2034 u56 56),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z493,(R u57 Z1245 57),Z2389,Z3609⟩,⟨(R u71 Z736 71),Z1558,(R (R Z2616 u59 59) u179 179),(R Z3939 u14 14)⟩,⟨Z895,(R Z1813 u107 107),Z2806,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1870,(R u120 Z2908 120)⟩,⟨(R u7 Z306 7),(R Z1127 u94 94),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3325⟩,⟨Z553,Z1358,Z2480,Z3690⟩,⟨Z788,Z1620,(R u60 Z2667 60),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,Z958,(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨(R u7 Z339 7),(R u71 Z1172 71),Z2230,Z3417⟩,⟨Z597,Z1421,(R u121 Z2525 121),Z3811⟩,⟨Z809,(R Z1658 u94 94),(R u37 Z2716 37),Z3986⟩⟩,⟨⟨⟨Z157,Z4120,Z157,Z157⟩,Z1000,(R u37 (R u7 Z1962 7) 37),Z3166⟩,⟨Z387,Z1219,(R u101 Z2320 101),Z3519⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R u93 Z1489 93),Z2586,Z3906⟩,⟨Z868,Z1750,Z2788,(R Z4007 u22 22)⟩⟩,⟨⟨Z186,Z1056,(R u120 Z2051 120),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z500,Z1293,Z2404,Z3632⟩,⟨(R u71 Z745 71),(R u63 Z1563 63),Z2641,Z3943⟩,⟨Z902,Z1822,(R Z2829 u56 56),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u37 Z1879 37),(R u57 Z2923 57)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1137 7),Z2181,Z3353⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2485 u110 110),Z3701⟩,⟨Z795,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2679 120),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R u37 Z1907 37),Z3105⟩,⟨(R u7 Z343 7),Z1182,(R u60 Z2240 60),Z3427⟩,⟨(R u93 Z631 93),Z1426,Z2541,Z3821⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1677 1) 37),(R u101 Z2746 101),(R Z3991 u107 107)⟩⟩,⟨⟨⟨Z161,Z4128,Z161,Z161⟩,Z1009,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z402 1),(R u120 Z1223 120),Z2343,Z3551⟩,⟨(R u7 Z714 7),(R (R u93 (R Z1496 u89 89) 93) u94 94),(R Z2592 u122 122),Z3916⟩,⟨Z880,(R u106 Z1756 106),(R u120 Z2793 120),(R Z4012 u22 22)⟩⟩,⟨⟨Z190,(R u93 Z1067 93),(R u120 Z2057 120),(R u120 Z3304 120)⟩,⟨(R Z514 u3 3),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2434 u107 107) u127 127),Z3641⟩,⟨Z764,(R u93 Z1580 93),Z2645,Z3948⟩,⟨Z906,(R Z1840 u164 164),(R Z2858 u127 127),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4080,(R u65 Z33 65),(R u65 Z33 65)⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨(R u71 Z322 71),(R u7 Z1146 7),(R (R Z2191 u59 59) u171 171),Z3384⟩,⟨Z579,Z1384,(R u57 Z2490 57),Z3743⟩,⟨Z799,Z1642,(R u120 Z2686 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4107,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z973,(R u37 Z1913 37),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u71 Z364 71),(R (R Z1205 u22 22) u56 56),(R u106 Z2260 106),Z3488⟩,⟨(R u93 Z641 93),Z1434,Z2554,Z3854⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1703 65) 101),Z2770,Z3997⟩⟩,⟨⟨⟨Z178,(R Z4142 u107 107),Z178,Z178⟩,Z1019,Z2011,(R (R Z3205 u110 110) u122 122)⟩,⟨Z443,(R u120 Z1227 120),Z2383,Z3602⟩,⟨(R u7 Z723 7),(R (R (R Z1521 u14 14) u22 22) u29 29),Z2606,Z3926⟩,⟨(R Z889 u22 22),Z1773,Z2797,Z4020⟩⟩,⟨⟨Z290,Z1108,(R u57 Z2080 57),(R (R Z3313 u124 124) u127 127)⟩,⟨Z522,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2442,Z3649⟩,⟨Z776,Z1585,Z2650,Z3953⟩,⟨Z910,Z1846,(R u120 Z2892 120),(R Z4042 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4065,(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,Z1867,(R u120 Z2903 120)⟩,⟨(R Z296 u69 69),(R Z1124 u94 94),(R u121 Z2109 121),Z3322⟩,⟨Z546,Z1341,(R (R Z2461 u64 64) u176 176),Z3666⟩,⟨(R Z782 u14 14),Z1608,(R u60 Z2661 60),(R (R Z3961 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,Z952,(R u101 Z1895 101),(R u121 Z2937 121)⟩,⟨(R u71 Z332 71),(R u71 Z1167 71),Z2223,Z3412⟩,⟨(R Z594 u74 74),(R Z1391 u89 89),(R u121 Z2516 121),Z3753⟩,⟨Z804,(R Z1655 u94 94),(R u37 Z2703 37),Z3982⟩⟩,⟨⟨⟨Z152,(R Z4117 u107 107),Z152,Z152⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1941 101),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z369 71),Z1213,Z2276,Z3501⟩,⟨(R (R Z700 u74 74) u110 110),(R Z1445 u124 124),(R (R Z2566 u58 58) u178 178),Z3900⟩,⟨(R Z859 u89 89),(R Z1734 u42 42),(R u120 Z2783 120),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z183,Z4153,Z183,Z183⟩,Z1050,(R Z2035 u56 56),(R u63 Z3225 63)⟩,⟨Z496,(R u57 Z1250 57),(R u63 Z2392 63),Z3610⟩,⟨(R u71 Z739 71),Z1559,(R (R Z2618 u59 59) u179 179),Z3940⟩,⟨Z897,(R Z1817 u107 107),(R u63 Z2817 63),(R Z4026 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4069,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u37 Z1873 37),(R u120 Z2909 120)⟩,⟨(R u7 Z314 7),(R Z1128 u94 94),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3327⟩,⟨Z557,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2482 u110 110),Z3694⟩,⟨Z790,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2674 120),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,Z961,(R u101 (R Z1904 u69 69) 101),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨(R u7 Z340 7),(R u71 Z1174 71),(R u60 Z2231 60),Z3420⟩,⟨(R Z598 u74 74),Z1422,(R u121 Z2529 121),Z3813⟩,⟨Z811,Z1659,(R Z2722 u181 181),Z3987⟩⟩,⟨⟨⟨Z158,Z4121,Z158,Z158⟩,Z1001,(R u37 (R u7 Z1971 7) 37),Z3167⟩,⟨(R u1 Z389 1),Z1220,(R u101 Z2322 101),Z3545⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R u93 Z1493 93),(R Z2588 u122 122),Z3910⟩,⟨Z873,(R u106 Z1752 106),(R u120 Z2790 120),(R (R Z4009 u22 22) u107 107)⟩⟩,⟨⟨Z187,(R u93 Z1058 93),(R u120 Z2053 120),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z503,Z1294,Z2412,Z3633⟩,⟨(R u71 Z748 71),(R u63 Z1571 63),Z2642,Z3945⟩,⟨Z903,Z1825,(R u120 Z2833 120),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z938 u3 3),(R u37 Z1880 37),(R u57 Z2924 57)⟩,⟨(R u71 Z319 71),(R u7 Z1139 7),Z2183,Z3359⟩,⟨(R (R Z572 u28 28) u140 140),Z1373,Z2486,Z3703⟩,⟨Z796,Z1638,(R u120 Z2680 120),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,(R u37 Z1908 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u7 Z344 7),Z1187,Z2241,Z3430⟩,⟨Z632,Z1428,Z2542,Z3823⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1678 1) 37),Z2748,Z3992⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4129,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1011,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z424 65),(R u120 Z1224 120),(R (R Z2351 u14 14) u42 42),Z3598⟩,⟨(R u7 Z716 7),(R (R u93 (R Z1498 u89 89) 93) u94 94),(R Z2593 u122 122),Z3919⟩,⟨Z884,(R u106 Z1758 106),(R u120 Z2794 120),(R Z4015 u22 22)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R Z1072 u69 69),Z2059,(R u120 Z3305 120)⟩,⟨(R Z515 u3 3),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2435,Z3642⟩,⟨Z765,(R u93 Z1581 93),Z2646,Z3949⟩,⟨Z907,(R Z1842 u164 164),(R u120 Z2886 120),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4082,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨(R u71 Z327 71),(R u7 Z1148 7),(R (R Z2193 u59 59) u171 171),Z3385⟩,⟨Z581,Z1386,(R u57 Z2493 57),Z3745⟩,⟨Z800,Z1651,Z2689,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4108,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z982,(R u101 Z1932 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u71 Z365 71),(R (R Z1206 u22 22) u56 56),(R u106 Z2262 106),Z3491⟩,⟨(R u93 Z644 93),Z1437,Z2560,Z3866⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1704 65) 101),(R (R Z2776 u22 22) u56 56),(R Z3999 u22 22)⟩⟩,⟨⟨⟨Z179,(R Z4145 u107 107),Z179,Z179⟩,Z1020,Z2022,(R (R Z3206 u94 94) u122 122)⟩,⟨Z454,(R u120 Z1228 120),(R u63 Z2385 63),Z3604⟩,⟨(R u7 Z725 7),(R (R (R Z1524 u14 14) u22 22) u29 29),Z2607,Z3928⟩,⟨Z891,(R Z1787 u3 3),Z2798,Z4021⟩⟩,⟨⟨Z291,Z1109,(R u57 Z2083 57),Z3317⟩,⟨Z525,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),Z2444,Z3651⟩,⟨Z777,(R u93 Z1590 93),Z2651,Z3954⟩,⟨Z911,Z1855,(R u120 Z2895 120),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
