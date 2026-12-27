import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (lf 88859811084653856798556166) (lf 1679437) (lf 1135037413930598572)) (node (node (lf 1302673) (lf 102264782405656) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 1761367) (lf 208915598884924)) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (lf 9224227823600260169882) (lf 139103322218715) (lf 3178789)) (node (node (lf 123705863938201) (lf 2080963) (lf 123705863938201) (lf 123705863938201)) (lf 55530505183301) (lf 55531981545509) (lf 3260747))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 162730472685576) (lf 663631) (lf 24696963152)) (node (node (lf 10805715085) (lf 11544002604) (lf 10805715085) (lf 10805715085)) (lf 864788446778294416) (lf 123709622509781) (lf 3162371)) (node (node (lf 1270064576834289691) (lf 17047142454) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 11732417495893935505438) (lf 1826911) (lf 3309867)) (node (node (lf 3422871587) (lf 15034081376) (lf 3422871587) (lf 3422871587)) (lf 8412670172895966150788) (lf 1612349146651181126) (lf 3473751))) (node (node (node (lf 1237127) (lf 12482723847) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 101553310987325458780586000) (lf 1728691)) (node (node (lf 14161207443) (lf 2080924) (lf 14161207443) (lf 14161207443)) (lf 1458340) (lf 136903761928345) (lf 3178761)) (node (node (lf 4228128799) (lf 13087801408) (lf 4228128799) (lf 4228128799)) (lf 140200551866527) (lf 1843297) (lf 3244349)) (node (node (lf 55528357437477) (lf 17047388244) (lf 55528357437477) (lf 55528357437477)) (lf 1477220814650114056) (lf 136904835915977) (lf 3473761))) (node (node (node (lf 110512261243017) (lf 15033171975) (lf 110512261243017) (lf 110512261243017)) (lf 792728653582860428) (lf 14295916691) (lf 8389615675)) (node (node (lf 47830433718291) (lf 138549740404776) (lf 47830433718291) (lf 47830433718291)) (lf 855784546461073558) (lf 14967070931) (lf 3211543)) (node (node (lf 14966841503) (lf 1695939) (lf 14966841503) (lf 14966841503)) (lf 12953567408) (lf 1859683) (lf 3178821)) (node (node (lf 125905424130181) (lf 138553901154406) (lf 125905424130181) (lf 125905424130181)) (lf 876621) (lf 7181459499) (lf 3391851)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 6241755205) (lf 1957999)) (node (node (lf 1433735) (lf 109961363914776) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 1540282755446259734) (lf 139105067180253)) (node (node (lf 153933305790472) (lf 12214362166) (lf 153933305790472) (lf 153933305790472)) (lf 68723839311917) (lf 139103053766813) (lf 3211559)) (node (node (lf 106113677861009) (lf 117661166649416) (lf 106113677861009) (lf 106113677861009)) (lf 55531042086981) (lf 195719848296484) (lf 3211601))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957412) (lf 1712335) (lf 1007715)) (node (node (lf 11879456905) (lf 1278019) (lf 11879456905) (lf 11879456905)) (lf 3691405331) (lf 136904298930391) (lf 3227907)) (node (node (lf 120409073868947) (lf 109963645616186) (lf 120409073868947) (lf 120409073868947)) (lf 106115691405487) (lf 52232909938719) (lf 3440941)) (node (node (lf 12013838499) (lf 16643981391) (lf 12013838499) (lf 12013838499)) (lf 98531217785703672605851654) (lf 131407277777123) (lf 3178845))) (node (node (node (lf 22541666164741) (lf 1597447) (lf 22541666164741) (lf 22541666164741)) (lf 102816082649251) (lf 1008921229322191048) (lf 3080313)) (node (node (lf 1745043) (lf 105564391079976) (lf 1745043) (lf 1745043)) (lf 30239992635415) (lf 9150593986187708924056) (lf 3178765)) (node (node (lf 4228112407) (lf 116561118134336) (lf 4228112407) (lf 4228112407)) (lf 9371810785588751483038) (lf 1585320401457348688) (lf 3211583)) (node (node (lf 10773348921001831055364) (lf 138552827412566) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 119310502125765) (lf 136904835899561) (lf 3228003))) (node (node (node (lf 1207006484530069517) (lf 15435874311) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 1433647) (lf 8043744303020015894674) (lf 16980599019)) (node (node (lf 47832446984211) (lf 105564659515436) (lf 47832446984211) (lf 47832446984211)) (lf 33539064487979) (lf 9224371956933029675162) (lf 3424537)) (node (node (lf 53330676293663) (lf 14362894422) (lf 53330676293663) (lf 53330676293663)) (lf 12953452704) (lf 7181492323) (lf 3211591)) (node (node (lf 15369281669) (lf 17047715964) (lf 15369281669) (lf 15369281669)) (lf 876635) (lf 15906726059) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 14832771277) (lf 13503516619794991923246)) (node (node (lf 927837191354318982) (lf 117657945423896) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766697) (lf 122610110881943) (lf 139105000063196)) (node (node (lf 10805780617) (lf 13893025846) (lf 10805780617) (lf 10805780617)) (lf 1564735) (lf 123709890863261) (lf 3375401)) (node (node (lf 8264866511433774596240) (lf 136352864600136) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 117111747322053) (lf 130307766132901) (lf 3391829))) (node (node (node (lf 1351813) (lf 1277959) (lf 1351813) (lf 1351813)) (lf 1044931881915941000) (lf 1712209) (lf 811059)) (node (node (lf 1204243) (lf 1695900) (lf 1204243) (lf 1204243)) (lf 1532083) (lf 136903762043033) (lf 3350935)) (node (node (lf 10537361549) (lf 117660227125306) (lf 10537361549) (lf 10537361549)) (lf 106115691372703) (lf 12913148743045081579550) (lf 3408183)) (node (node (lf 15235080355) (lf 2080847) (lf 15235080355) (lf 15235080355)) (lf 8486430125394151096454) (lf 1071984270166999238) (lf 3211615))) (node (node (node (lf 40133852274697) (lf 13422878792) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 5839167571) (lf 16712007896)) (node (node (lf 1745049) (lf 11274936360) (lf 1745049) (lf 1745049)) (lf 1396149973036711958) (lf 8255152219) (lf 3162383)) (node (node (lf 10805829783) (lf 126456722931776) (lf 10805829783) (lf 10805829783)) (lf 35738356260897) (lf 123710025212121) (lf 3350935)) (node (node (lf 125905424130211) (lf 136354475212896) (lf 125905424130211) (lf 125905424130211)) (lf 8560262142083443769540) (lf 1117020816129425576) (lf 3457381))) (node (node (node (lf 253969) (lf 16912449543) (lf 253969) (lf 253969)) (lf 4228243495) (lf 186923151433810) (lf 17114816731)) (node (node (lf 100615582834835) (lf 11543371820) (lf 100615582834835) (lf 100615582834835)) (lf 94905178115550791936065562) (lf 68725718605909) (lf 3195163)) (node (node (lf 53330676293649) (lf 15302418532) (lf 53330676293649) (lf 53330676293649)) (lf 680003) (lf 15504023779) (lf 3408201)) (node (lf 30239321546787) (lf 1794253) (lf 9224444023324234498218) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 15906480325) (lf 1076488969238724782)) (node (node (lf 5435957261) (lf 136349643374616) (lf 5435957261) (lf 5435957261)) (lf 864788446912544936) (lf 999917878962176150) (lf 140204511707326)) (node (node (lf 50029859659795) (lf 125356540198966) (lf 50029859659795) (lf 50029859659795)) (lf 35738356211759) (lf 139103053717661) (lf 3506473)) (node (node (lf 1335331) (lf 14228774996) (lf 1335331) (lf 1335331)) (lf 125908377247941) (lf 1062975421309026468) (lf 3539285))) (node (node (node (lf 188423) (lf 11543085063) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 6510223433) (lf 2056403)) (node (node (lf 1237139) (lf 15302099044) (lf 1237139) (lf 1237139)) (lf 12282388643) (lf 136903762026649) (lf 3490053)) (node (node (lf 990879889489084556) (lf 136351925076026) (lf 990879889489084556) (lf 990879889489084556)) (lf 105015911309487) (lf 140202699612375) (lf 3522871)) (node (node (lf 24741763391523) (lf 125358553464916) (lf 24741763391523) (lf 24741763391523)) (lf 40136939708425) (lf 1071983720075411622) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 14227767303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390292645) (lf 5839151123) (lf 16712007896)) (node (node (lf 954848893111255172) (lf 123156577386536) (lf 954848893111255172) (lf 954848893111255172)) (lf 104465887019174) (lf 14967087323) (lf 3293455)) (node (node (lf 12819095707) (lf 13422362691) (lf 12819095707) (lf 12819095707)) (lf 1441187619047702560) (lf 1013431976714764448) (lf 3473729)) (node (node (lf 11611218085) (lf 136354743648356) (lf 11611218085) (lf 11611218085)) (lf 8560262142083443769480) (lf 1925227) (lf 3408231))) (node (node (node (lf 647199) (lf 10470227992) (lf 647199) (lf 647199)) (lf 11879702695) (lf 14295916741) (lf 9372081034554964132026)) (node (node (lf 118209782145171) (lf 123156845821996) (lf 118209782145171) (lf 118209782145171)) (lf 1126004372998078634) (lf 68725718556749) (lf 3211553)) (node (node (lf 123705863954589) (lf 16644595832) (lf 123705863954589) (lf 123705863954589)) (lf 1728707) (lf 15504007331) (lf 3539273)) (node (lf 56628540153895) (lf 1794243) (lf 139104127590605) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (lf 88859811120685952352403462) (lf 5436448837) (lf 1067481769849749676)) (node (node (lf 1433745) (lf 105563317338136) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 1540282755446358086) (lf 1711436586065559612)) (node (node (lf 18143619768329) (lf 17047060524) (lf 18143619768329) (lf 18143619768329)) (lf 35738222026797) (lf 123709890977949) (lf 3195173)) (node (node (lf 106113677893777) (lf 13422420040) (lf 106113677893777) (lf 106113677893777)) (lf 55531042054213) (lf 195719848542276) (lf 3293515))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 162730472669192) (lf 647239) (lf 24696963152)) (node (node (lf 11879456909) (lf 12215091254) (lf 11879456909) (lf 11879456909)) (lf 1466419) (lf 119311441764553) (lf 3187075)) (node (node (lf 102815008792731) (lf 105565599039546) (lf 102815008792731) (lf 102815008792731)) (lf 11732417495893667069982) (lf 53332690034775) (lf 3326251)) (node (node (lf 87650737709102135901454371) (lf 15301640271) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1630279) (lf 1612349146651181094) (lf 3490135))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 123709085556937) (lf 137454121795762)) (node (node (lf 14161240211) (lf 94569274638376) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 8265118743802991411352) (lf 3211529)) (node (node (lf 6375612447) (lf 109964048269376) (lf 6375612447) (lf 6375612447)) (lf 140200551833775) (lf 53332690051153) (lf 3277117)) (node (node (lf 55528088969221) (lf 123159664394326) (lf 55528088969221) (lf 55528088969221)) (lf 1477224663142154248) (lf 136904835915945) (lf 3490145))) (node (node (node (lf 7379382255801213173892) (lf 15033491552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693907620) (lf 14698602707) (lf 8255266875)) (node (node (lf 30238650343447) (lf 17047027752) (lf 30238650343447) (lf 30238650343447)) (lf 1531963) (lf 14967070875) (lf 3277079)) (node (node (lf 1318945) (lf 14227767363) (lf 1318945) (lf 1318945)) (lf 12953567392) (lf 6913040483) (lf 3195205)) (node (node (lf 11611185285) (lf 17047535718) (lf 11611185285) (lf 11611185285)) (lf 745551) (lf 13355992209000575549482) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 5167947789) (lf 7449960551)) (node (node (lf 1433759) (lf 10201194520) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 122610110882003) (lf 139105000063196)) (node (node (lf 1261025489527685128) (lf 13087719478) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1423172670715281452) (lf 139103322218709) (lf 3227943)) (node (node (lf 123705863905425) (lf 123158724870216) (lf 123705863905425) (lf 123705863905425)) (lf 55531042021381) (lf 130307766132963) (lf 3244369))) (node (node (node (lf 9592613182895642705925) (lf 3383707) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 8560081976655523119240) (lf 1695943) (lf 1007699)) (node (node (lf 11879587985) (lf 1597596) (lf 11879587985) (lf 11879587985)) (lf 3959840803) (lf 123709622509721) (lf 3252619)) (node (node (lf 981871590655615122) (lf 12482895930) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691405471) (lf 105784551419033653416149022) (lf 3457325)) (node (node (lf 15235063971) (lf 16644694136) (lf 15235063971) (lf 15235063971)) (lf 98531217821735768159698950) (lf 128108608643239) (lf 3244381))) (node (node (node (lf 40133852209157) (lf 1105987) (lf 40133852209157) (lf 40133852209157)) (lf 129205167022243) (lf 941365585509941392) (lf 3080313)) (node (node (lf 1286297) (lf 11274838056) (lf 1286297) (lf 1286297)) (lf 34638307581975) (lf 1794139) (lf 3195149)) (node (node (lf 6375596055) (lf 117660629778496) (lf 6375596055) (lf 6375596055)) (lf 9371810785588483047582) (lf 1585320401457348640) (lf 3277119)) (node (node (lf 10773348923200854310916) (lf 17047404630) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 128107668906183) (lf 128108474212521) (lf 3375461))) (node (node (node (lf 95118293082253) (lf 15436144742) (lf 95118293082253) (lf 95118293082253)) (lf 3154468903) (lf 1744981) (lf 16980599003)) (node (node (lf 47832447049751) (lf 11543273516) (lf 47832447049751) (lf 47832447049751)) (lf 94902964506261946789871642) (lf 1810525) (lf 3473689)) (node (node (lf 35736342700049) (lf 15033172035) (lf 35736342700049) (lf 35736342700049)) (lf 1597507) (lf 6913024035) (lf 3227975)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 16846282987) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 15906513101) (lf 140203773485287)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 119311441649815) (lf 16980476124)) (node (node (lf 14563942553) (lf 116560447045686) (lf 14563942553) (lf 14563942553)) (lf 35738356244535) (lf 139103322218653) (lf 3408169)) (node (node (lf 8265006124671624773784) (lf 138551887888456) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 125907840344261) (lf 1062977070778040516) (lf 3424597))) (node (node (node (lf 1613957) (lf 1278087) (lf 1613957) (lf 1613957)) (lf 1400875) (lf 53331750395977) (lf 679987)) (node (node (lf 1812127763) (lf 14228357204) (lf 1812127763) (lf 1812127763)) (lf 1466531) (lf 136904298930389) (lf 3416479)) (node (node (lf 14832345243) (lf 123157785346106) (lf 14832345243) (lf 14832345243)) (lf 140200686117047) (lf 140202833862875) (lf 3424567)) (node (node (lf 15235113123) (lf 2080975) (lf 15235113123) (lf 15235113123)) (lf 8486466157489704943750) (lf 1071984270166999206) (lf 3244383))) (node (node (node (lf 40134926016521) (lf 1695751) (lf 40134926016521) (lf 40134926016521)) (lf 1351112876580225060) (lf 6107603027) (lf 2040040)) (node (node (lf 1286277) (lf 13892911144) (lf 1286277) (lf 1286277)) (lf 1396146124410372118) (lf 6241869851) (lf 3211535)) (node (node (lf 12819112095) (lf 136352327729216) (lf 12819112095) (lf 12819112095)) (lf 1441187619047702560) (lf 123710025212065) (lf 3375425)) (node (node (lf 11611185315) (lf 138553498501216) (lf 11611185315) (lf 11611185315)) (lf 7969930299079227113608) (lf 1049465172316979368) (lf 3506533))) (node (node (node (lf 385041) (lf 16912539772) (lf 385041) (lf 385041)) (lf 7449468967) (lf 186922681647172) (lf 17114816699)) (node (node (lf 118207768879251) (lf 13892943916) (lf 118207768879251) (lf 118207768879251)) (lf 94905178124557991190806554) (lf 53332555767885) (lf 3277083)) (node (node (lf 10625756950164884619280) (lf 15435874371) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 811075) (lf 15772459235) (lf 3424585)) (node (lf 56627600613411) (lf 1925325) (lf 139104127639781) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 15906611405) (lf 1144045712696787118)) (node (node (lf 2214731785) (lf 138548666662936) (lf 2214731785) (lf 2214731785)) (lf 797232803100295312) (lf 972895731106496662) (lf 140204511576254)) (node (node (lf 50031738707987) (lf 126456051843126) (lf 50031738707987) (lf 50031738707987)) (lf 35738356211743) (lf 139103053652125) (lf 3522857)) (node (node (lf 2617548835) (lf 14362001487) (lf 2617548835) (lf 2617548835)) (lf 125908377182341) (lf 1892455) (lf 3359063))) (node (node (node (lf 319495) (lf 11543830572) (lf 319495) (lf 319495)) (lf 58827831861283) (lf 53331750363153) (lf 2056371)) (node (node (lf 1269907) (lf 15436316774) (lf 1269907) (lf 1269907)) (lf 12282388627) (lf 136904298930377) (lf 3514795)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 140202699579551) (lf 3359035)) (node (node (lf 55528088969251) (lf 126458065109076) (lf 55528088969251) (lf 55528088969251)) (lf 44535120453641) (lf 136904835916005) (lf 3375457))) (node (node (node (lf 110512261111941) (lf 14228185172) (lf 110512261111941) (lf 110512261111941)) (lf 130304007577771) (lf 102157552558725185994768402) (lf 2056315)) (node (node (lf 1237015) (lf 125355600674856) (lf 1237015) (lf 1237015)) (lf 104465887019158) (lf 14832853203) (lf 3326223)) (node (node (lf 14966579355) (lf 13423370312) (lf 14966579355) (lf 14966579355)) (lf 175926223028256) (lf 1013431976714698912) (lf 3506497)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443753096) (lf 7449960547) (lf 3457383))) (node (node (node (lf 647215) (lf 92369177608216) (lf 647215) (lf 647215)) (lf 12819243183) (lf 14832836821) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 125355869110316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1126004372998078618) (lf 12839366271999406669900) (lf 3277089)) (node (node (lf 106113677910169) (lf 16912449603) (lf 106113677910169) (lf 106113677910169)) (lf 1859779) (lf 15772442787) (lf 3162443)) (node (lf 56628540137507) (lf 1925315) (lf 139104127590573) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (lf 100616656707747) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 1695889) (lf 10201096216) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 1540282755446358038) (lf 1711436586065559612)) (node (node (lf 1261025489527685128) (lf 102266795671606) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723839311931) (lf 139103053766869) (lf 3227941)) (node (node (lf 123705863938193) (lf 13893173320) (lf 123705863938193) (lf 123705863938193)) (lf 46734143692805) (lf 195719848542244) (lf 3342667))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (lf 128104984289445) (lf 778319) (lf 24696963152)) (node (node (lf 14026940557) (lf 12483526714) (lf 14026940557) (lf 14026940557)) (lf 3959873587) (lf 136903762043093) (lf 3195139)) (node (node (lf 102814874558611) (lf 12482797626) (lf 102814874558611) (lf 102814874558611)) (lf 11732412989545260630046) (lf 53332690034719) (lf 3375405)) (node (node (lf 11208532131) (lf 15435874383) (lf 11208532131) (lf 11208532131)) (lf 56630687899719) (lf 1612345298024710182) (lf 3539287))) (node (node (node (lf 1630343) (lf 12885426183) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 123709085556881) (lf 2039929)) (node (node (lf 1253523) (lf 100066832859176) (lf 1253523) (lf 1253523)) (lf 34638307680295) (lf 9150593986187843240088) (lf 3227913)) (node (node (lf 2080595991) (lf 12885549120) (lf 2080595991) (lf 2080595991)) (lf 140200551833759) (lf 53332690051105) (lf 3309885)) (node (node (lf 55528357404677) (lf 125358687682646) (lf 55528357404677) (lf 55528357404677)) (lf 1477224663142137864) (lf 128108608430249) (lf 3514795))) (node (node (node (lf 7379454317793297612932) (lf 15301640199) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1062944631225090188) (lf 14430134419) (lf 8255135803)) (node (node (lf 47830836387863) (lf 100067101294636) (lf 47830836387863) (lf 47830836387863)) (lf 34638710399027) (lf 14698569883) (lf 3375385)) (node (node (lf 35736342749209) (lf 14228676692) (lf 35736342749209) (lf 35736342749209)) (lf 106115624206496) (lf 7181475939) (lf 3227973)) (node (node (lf 15369347237) (lf 138555109113976) (lf 15369347237) (lf 15369347237)) (lf 876623) (lf 16040960235) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 6241755149) (lf 7449960495)) (node (node (lf 1695903) (lf 13892780056) (lf 1695903) (lf 1695903)) (lf 106114751783085) (lf 119311441748119) (lf 16980590828)) (node (node (lf 153933775577096) (lf 109963377180726) (lf 153933775577096) (lf 153933775577096)) (lf 1423205656265465914) (lf 123709890928797) (lf 3309863)) (node (node (lf 123708011454617) (lf 125357748158536) (lf 123708011454617) (lf 123708011454617)) (lf 97926090784102505085681668) (lf 130307497681093) (lf 3342675))) (node (node (node (lf 1122437) (lf 10200743943) (lf 1122437) (lf 1122437)) (lf 1044928033423917192) (lf 1827023) (lf 1007667)) (node (node (lf 14027202705) (lf 13423050824) (lf 14027202705) (lf 14027202705)) (lf 3959840787) (lf 136903762043081) (lf 3285391)) (node (node (lf 981886983952621714) (lf 13893058618) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117051) (lf 12913153249393756454942) (lf 3522861)) (node (node (lf 11476983971) (lf 16912449615) (lf 11476983971) (lf 11476983971)) (lf 127008023060679) (lf 131407277777095) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 1597575) (lf 40134925950981) (lf 40134925950981)) (lf 1053937981860438178) (lf 1008921229322190992) (lf 3080313)) (node (node (lf 14295474329) (lf 13087604776) (lf 14295474329) (lf 14295474329)) (lf 11437260579116744491030) (lf 6376104027) (lf 3244301)) (node (node (lf 6375858207) (lf 123158187999296) (lf 6375858207) (lf 6375858207)) (lf 9371806279240076607646) (lf 1585320401457250336) (lf 3309887)) (node (node (lf 95119098552483) (lf 125359358771296) (lf 95119098552483) (lf 95119098552483)) (lf 119311039013061) (lf 136904835670185) (lf 3391845))) (node (node (node (lf 112711552966797) (lf 16643981319) (lf 112711552966797) (lf 112711552966797)) (lf 4228243499) (lf 51132995625029) (lf 16980598971)) (node (node (lf 84023517438318590189256710) (lf 13087637548) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94905178124558541550665770) (lf 53332555817045) (lf 3490073)) (node (node (lf 53328528744465) (lf 15033983072) (lf 53328528744465) (lf 53328528744465)) (lf 565315) (lf 7181459491) (lf 3342663)) (node (lf 1368103) (lf 1695949) (lf 16040943787) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 14027432077) (lf 140203773485231)) (node (node (lf 1140957193) (lf 125354526933016) (lf 1140957193) (lf 1140957193)) (lf 106114751766673) (lf 122609976631447) (lf 140204578824383)) (node (node (lf 972865490711134344) (lf 117659958689846) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356244527) (lf 139103053717709) (lf 3424553)) (node (node (lf 8265006124671624773776) (lf 17047289928) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125908377215173) (lf 1062977070778040484) (lf 3473749))) (node (node (node (lf 1105927) (lf 11274616839) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 5436448841) (lf 1666398938913718322)) (node (node (lf 3422740499) (lf 14362574934) (lf 3422740499) (lf 3422740499)) (lf 1466515) (lf 136903762026697) (lf 3449251)) (node (node (lf 14832378013) (lf 125356808634426) (lf 14832378013) (lf 14832378013)) (lf 140200686117039) (lf 140202833862871) (lf 3473719)) (node (node (lf 8338730055520019054755) (lf 117661971955796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1646665) (lf 1044962122311188646) (lf 3277151))) (node (node (node (lf 40134926082057) (lf 1105999) (lf 40134926082057) (lf 40134926082057)) (lf 1351112876580225036) (lf 5704933395) (lf 2040024)) (node (node (lf 1745053) (lf 116559507521576) (lf 1745053) (lf 1745053)) (lf 1396149973036613654) (lf 6376087579) (lf 3244303)) (node (node (lf 14966595743) (lf 138551351017536) (lf 14966595743) (lf 14966595743)) (lf 175926223028284) (lf 1013431976714764496) (lf 3408193)) (node (node (lf 125905692565667) (lf 17047486560) (lf 125905692565667) (lf 125905692565667)) (lf 8560226109437932765320) (lf 1117020816129196200) (lf 3539301))) (node (node (node (lf 647185) (lf 2080775) (lf 647185) (lf 647185)) (lf 7449600047) (lf 1531274456545771588) (lf 16846250171)) (node (node (lf 100615985504407) (lf 116559775957036) (lf 100615985504407) (lf 100615985504407)) (lf 105015911211163) (lf 68725987057749) (lf 3326235)) (node (node (lf 10625756967207516225552) (lf 15436636262) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1614019) (lf 15369789603) (lf 3457353)) (node (lf 30239724216359) (lf 1794255) (lf 130307900350637) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 162730472685604) (lf 15906480269) (lf 24696963152)) (node (node (lf 5435957257) (lf 17046896664) (lf 5435957257) (lf 5435957257)) (lf 864788446912544912) (lf 999917878962077846) (lf 140203706269886)) (node (node (lf 1270046982769172498) (lf 136351656640566) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 34638576148527) (lf 8265136760400524181660) (lf 3195179)) (node (node (lf 2885984291) (lf 14362992726) (lf 2885984291) (lf 2885984291)) (lf 7822338331541218279556) (lf 61029808365607) (lf 3408215))) (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 5436416017) (lf 1859795)) (node (node (lf 1728659) (lf 16644276344) (lf 1728659) (lf 1728659)) (lf 12550824099) (lf 123709622395033) (lf 3547567)) (node (node (lf 2214846491) (lf 17047175226) (lf 2214846491) (lf 2214846491)) (lf 140200551866551) (lf 8265145767599913156766) (lf 3391803)) (node (node (lf 55528357404707) (lf 136353669906516) (lf 55528357404707) (lf 55528357404707)) (lf 44535120437257) (lf 128108608659657) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 14362001415) (lf 110511187435657) (lf 110511187435657)) (lf 130303739125901) (lf 14430150867) (lf 8389615723)) (node (node (lf 17044108140563) (lf 126455112319016) (lf 17044108140563) (lf 17044108140563)) (lf 100617260679318) (lf 16846135515) (lf 3358995)) (node (node (lf 12819095703) (lf 1695811) (lf 12819095703) (lf 12819095703)) (lf 175926223011872) (lf 1013431976446263456) (lf 3522881)) (node (node (lf 11342749829) (lf 17047519332) (lf 11342749829) (lf 11342749829)) (lf 647245) (lf 8255299691) (lf 3539303))) (node (node (node (lf 9961593105864873607174) (lf 94568200896536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 14832804037) (lf 68727731888189)) (node (node (lf 7895918115861830975622) (lf 126455380754476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1126004372998013082) (lf 12839492374438441861196) (lf 3359011)) (node (node (lf 123705863954585) (lf 16913031292) (lf 123705863954585) (lf 123705863954585)) (lf 1613893) (lf 8634112179769926238370) (lf 3195211)) (node (lf 56628540203047) (lf 1925339) (lf 130307497500845) (lf 3506545))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774371) (lf 5436448781) (lf 1135037413527748780)) (node (node (lf 1302663) (lf 13087473688) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 1540278906820018198) (lf 208915598639164)) (node (node (lf 153933775577110) (lf 105565330604086) (lf 153933775577110) (lf 153933775577110)) (lf 68723570860077) (lf 121510733455517) (lf 3162407)) (node (node (lf 123708011454621) (lf 116561655005256) (lf 123708011454621) (lf 123708011454621)) (lf 55530236715013) (lf 1603336999258325028) (lf 3178833))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (lf 792726454291169416) (lf 909391) (lf 3014736)) (node (node (lf 10805715081) (lf 12886179904) (lf 10805715081) (lf 10805715081)) (lf 3691405347) (lf 123709622509769) (lf 3219847)) (node (node (lf 120409073885339) (lf 13087752250) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405495) (lf 53332690001951) (lf 3391789)) (node (node (lf 11476967587) (lf 15436734566) (lf 11476967587) (lf 11476967587)) (lf 98530627489893313900199942) (lf 1612349146650951718) (lf 3490139))) (node (node (node (lf 1122313) (lf 12886007872) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 123709085524113) (lf 3080313)) (node (node (lf 1286291) (lf 102265856147496) (lf 1286291) (lf 1286291)) (lf 34638307680279) (lf 9150562459341049888920) (lf 3326217)) (node (node (lf 6375596059) (lf 13893107776) (lf 6375596059) (lf 6375596059)) (lf 7084410014100092207262) (lf 53332555735073) (lf 3326269)) (node (node (lf 10773348923201055662114) (lf 136353804124246) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 114912455614661) (lf 136904835899593) (lf 3539297))) (node (node (node (lf 1207006482650996740) (lf 15301927012) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1062946280693858444) (lf 14698569875) (lf 17114833147)) (node (node (lf 47832447000599) (lf 102266124582956) (lf 47832447000599) (lf 47832447000599)) (lf 67624193466427) (lf 16846119067) (lf 3408153)) (node (node (lf 53328528793625) (lf 14362001475) (lf 53328528793625) (lf 53328528793625)) (lf 106115624206496) (lf 6778806307) (lf 3293509)) (node (node (lf 125905692565637) (lf 17047683192) (lf 125905692565637) (lf 125905692565637)) (lf 876611) (lf 15906726115) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 14027432133) (lf 7449927727)) (node (node (lf 1695919) (lf 116558433779736) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 122610110881991) (lf 16980590812)) (node (node (lf 10805780631) (lf 12214460470) (lf 10805780631) (lf 10805780631)) (lf 1423205656265465900) (lf 139103322218701) (lf 3326247)) (node (node (lf 123708011454609) (lf 126457259802696) (lf 123708011454609) (lf 123708011454609)) (lf 97926681079912863791333380) (lf 130307766132933) (lf 3375445))) (node (node (node (lf 13221568645) (lf 10201653272) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957384) (lf 1958095) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 1278031) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499315) (lf 119311441666201) (lf 3326211)) (node (node (lf 10805813403) (lf 116560715481146) (lf 10805813403) (lf 10805813403)) (lf 106115691372719) (lf 12913153249393488019486) (lf 3359031)) (node (node (lf 12013854883) (lf 16913129596) (lf 12013854883) (lf 12013854883)) (lf 7896134315035445444742) (lf 131407277777063) (lf 3162463))) (node (node (node (lf 22541666230281) (lf 13422362631) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064422562) (lf 1728595) (lf 3080313)) (node (node (lf 1253509) (lf 109962437656616) (lf 1253509) (lf 1253509)) (lf 1396149973036711974) (lf 6241869907) (lf 3326221)) (node (node (lf 10805829787) (lf 125357211287616) (lf 10805829787) (lf 10805829787)) (lf 1581121) (lf 1585320401323032608) (lf 3326271)) (node (node (lf 11342749859) (lf 126458870415456) (lf 11342749859) (lf 11342749859)) (lf 128107668971721) (lf 1117020816129425608) (lf 3424613))) (node (node (node (lf 918828891648401540) (lf 16644104312) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468971) (lf 1531274456545771588) (lf 17114816747)) (node (node (lf 84023517546408279781031942) (lf 109962706092076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 94905178124558541550665754) (lf 68725987057755) (lf 3522841)) (node (node (lf 53330676293657) (lf 15301640259) (lf 53330676293657) (lf 53330676293657)) (lf 581699) (lf 106993846205060452603936802) (lf 3375433)) (node (lf 25841275035683) (lf 1679555) (lf 15772442795) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 14832738501) (lf 140203773452463)) (node (node (lf 2214731789) (lf 126454038577176) (lf 2214731789) (lf 2214731789)) (lf 106114751733905) (lf 999917878962176198) (lf 140204511707358)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (lf 35738356244511) (lf 121510330736797) (lf 3457321)) (node (node (lf 8265006124671490523280) (lf 14227767375) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 125907571875973) (lf 1044961022799544484) (lf 3490133))) (node (node (node (lf 73735) (lf 11275395112) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 6510223437) (lf 2056419)) (node (node (lf 10109185075051814371347) (lf 15033663584) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 12550856883) (lf 119311307448473) (lf 3482023)) (node (node (lf 14832345229) (lf 126456320278586) (lf 14832345229) (lf 14832345229)) (lf 140200686117023) (lf 140202833862815) (lf 3506487)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 44535120453701) (lf 1071984270166769830) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 1695879) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1351112876580175884) (lf 6107619411) (lf 16712007896)) (node (node (lf 1745029) (lf 117659019165736) (lf 1745029) (lf 1745029)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 3260687)) (node (node (lf 10671579287) (lf 17047224384) (lf 10671579287) (lf 10671579287)) (lf 1441187619047702560) (lf 8302034753247350751392) (lf 3440961)) (node (node (lf 15369281699) (lf 126459138850916) (lf 15369281699) (lf 15369281699)) (lf 8560262138234951729288) (lf 1117020815994978472) (lf 3359079))) (node (node (node (lf 385055) (lf 2080903) (lf 385055) (lf 385055)) (lf 11879702699) (lf 186923151433796) (lf 16846119099)) (node (node (lf 118209782161559) (lf 117659287601196) (lf 118209782161559) (lf 118209782161559)) (lf 855786745484361882) (lf 68725987057741) (lf 3178785)) (node (node (lf 106113677910173) (lf 16643981379) (lf 106113677910173) (lf 106113677910173)) (lf 1630403) (lf 15772475619) (lf 3490121)) (node (lf 56628003282983) (lf 1925327) (lf 139104127639725) (lf 3441009)))) (node (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (lf 1333088032240467976) (lf 1695823) (lf 3014766)) (node (node (lf 5436088337) (lf 11275567144) (lf 5436088337) (lf 5436088337)) (lf 864788446912512144) (lf 999917328870719638) (lf 1148555359906676926)) (node (node (lf 1270064574955216914) (lf 138550679928886) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 34638576148511) (lf 9298154428528259072156) (lf 3244331)) (node (node (lf 6644080675) (lf 15033172047) (lf 6644080675) (lf 6644080675)) (lf 8412670170696942895236) (lf 61029808136231) (lf 3424599))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 10994736881380318601250) (lf 6510223377) (lf 1859763)) (node (node (lf 10403111059) (lf 16912711804) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 136904298930329) (lf 3383707)) (node (node (lf 2214846487) (lf 12885450816) (lf 2214846487) (lf 2214846487)) (lf 140200551866543) (lf 9371954918371161129118) (lf 3178813)) (node (node (lf 24741763391493) (lf 138552693194836) (lf 24741763391493) (lf 24741763391493)) (lf 1477224663142154308) (lf 128108608659625) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 14362402902) (lf 110512261177481) (lf 110512261177481)) (lf 130304007577765) (lf 14698586323) (lf 8389615707)) (node (node (lf 30238247673875) (lf 136350717116456) (lf 30238247673875) (lf 30238247673875)) (lf 104465886920854) (lf 14832853147) (lf 3391763)) (node (node (lf 14966579351) (lf 1597519) (lf 14966579351) (lf 14966579351)) (lf 106115624206496) (lf 1013430876934635680) (lf 3547567)) (node (node (lf 15369314469) (lf 136354877866086) (lf 15369314469) (lf 15369314469)) (lf 745549) (lf 7449960491) (lf 3359083))) (node (node (node (lf 1187975) (lf 100065759117336) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 990910679573217476) (lf 208915598884956)) (node (node (lf 7896026205551422750854) (lf 136350985551916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1126002723126591642) (lf 12839492372788973043788) (lf 3391779)) (node (node (lf 123708011454623) (lf 2080835) (lf 123708011454623) (lf 123708011454623)) (lf 46734412161093) (lf 1876069) (lf 3244363)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 139104127393965) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bdc50b89dd0bf227da5d5ca7b0a9d28a65148714975310e42a74ba38d660e0c5d14ba781f20b725c0c6671403260443b863b1402230250bc3831702285a3bfc77f07d5285e33389e7142e2e9631d82c0942f06dc50b8ba38f221f345c24ba1913a2e7e06588c0973b0154111810d0e2e1fec3754b9b821a297652e879097332adc3894b97836e0b025cac5630b0527de334869313ee23025c0c6670c76195416081b717012e4e5be879517231adc3e8858897030e0c43b89810b121f343e886b30d6e1dc43ca8473170211444ea89cb087212c41e288c1113a280402a88e2971f17345c6c4c10cad15162a28106970f17045c3858497170e0c2c44b8982de041a5c3c56313c52e162c38b838c5e11ca5c0c4bb095226544e58b7f87062aaa5bec38308ed2dee4fb869296f303dc16d4b7786220b625bac4b10ca92dce1be847696e312ec5b7c5c70ca12db602a810c96d716fc2ca4b69840a0b625b3c3990b312d960df822296c70c0c1aa47818f5a1ab61f586ad0f012d8603682668d4f0a9406f80e3000e1a9435386d300fa07d418e82ce96bf09fc0d6824e96b701543278b5b02112d76327810716b720545acc7c50dd92d5e1cb859696ab0b7416c80db0622041c1a98b5394521ba2594c6850c521612017cb2903c208b42ca8597083200bc1ce4b5188720f0a5a7c0f705b92d362b883ad0b7a16d20cbc5c1032d2d2e0fc82ce969319841898681168f29041aa4b45807200ec1694b438b0a2d063148680967f07e410e4b3d82de29fc340479b90561e6a59dc2b7064e0bea59cc0bb09be04aa59bc2b105812cd604f821d044609c403e86d10d461bdc3c3817300aa1102599c07d064a1d2e36b87ed0e952cc60f0822c965f05540558090965b034443c4b2b8ae20e542de8596965307841cd8596964f03444594a5b94b61cea592ca3110392c8e055827d01212c86351877b07d52c7e2b18584963b206c3524b1b887e189a0cbc3ad15b618f42da4193832602040cb4b1981360d6a58bc15b09c614fa58ac45109092c4e2b185a29623208c3c9c8110f252c3e31686828677048c19d82fa88eb114c2788474961b0eb424f4b0b911e2c2606a8878960f2ae4313477d8efa0faa582c30312752c0e4e9830911f12c0619f834101212bfe29a869a95e319b433989e8958f0ca4563414f829e0bec17f815315e12bf619e82da95f7227c065887a94030b040638a0095f3110c2af4af78cd219ac1ff4af586c62bce19a833701212a3627a854e8faf2a343eb4af185020242577c5710b252bb60f28aeb8bf61652574c1d305810a760ec829c95cf18943fb8ae58d6a203c3234ae3868a0b6a570c1df05810f6656083d707b20e4c2264adf8c922b7635b8812860319cc1804adb875a126a51bca370b492b663ae835c95af19843414acf8c561a0a557cacf155d2afe12b8abf0d012b563fd882495a70e542cb4ad1840a0ae416e4acf87b20f5c1c8844c959b063425f811495970ccc34c4ac986ea0ddc1eb4ac786560242562c7d10ff61e52561c27b02a60242560c42908560f6255fc8250e571fec3954a0b94161f3255ec28f01212aee313858915731fd455bc8210f992ad60e782c095670cb417d4ab185660b02557c3d907ae103c1d04aad8d6a1efa555c45108e5292e3248a2b06b51d763ae8a4b0c911bc640d86f0955320843934a7794ee1e42553c29103b2089a522ca450f992a962fd868c8e3b206c38e4aa388e62a8650f880c92cb259400d44b7898212dc4de4a9f90b6266404847cf90221f3a54ec9271086006a54dc5cb03be08b254cc5bb0ca12a5e31f8596952b28c43884a9382b604aa548c4a50ca92a3e3978a8d90561fca545c60f0c162a2603e83eb0da6206c3be4a8785b20b740ae80fc950b14643474a838cce1a32540c5bb0ca529fe520835c94fb152c53dc75b0f871f143e14a798a96207e40f8a7790421ef253ac45d093529ce51f87f48e731af439c4a71855e0b6a537c66d0c8529b6408880e94d715c42df85b294d3168c51a880a94cf055c05f80fa94cb075c0f4801a8e6720443994a6383f2168a530c16f06b5297e22e849694bb208437348018c6a1a0c4008a5b9056207252cc6bf089e295e400863494ab058c023810a8d8301f402c86d110321b02529c0e7020d29462d1863105a5293e275867e8db71db4358c07d0d621b6a526c17f031e0242525c6bd102d29261be84728f2f1aec3cb4a4382de290a523ca4106ad2916410875494870d5c3418a418eaa28fe410881e947b12e432a4a3b9462202a51cc0e7021128de3e58a3590561f5a519c753146320ac3974a2f81720b72005c00b002a07aa516c64d06ae28ae4078a2990221d5a355c00700fa1a9440d86d28d53001c35586a8944f1fec3e84a2588c6127a511c6bd0eb9288624f80db05a1287e4108790943b001c1f586a910121dfa50dc4510c9a2034359879108e128661fe851e942f1acc50ac80d0c95284e33086808d5f001c35886ae94231a04507c649141b207c505c8211019282639782d0940f07641604a058cde19c41ff4a03830a05e40484a01839e077400d49ff925224d4497838308dd0fee1fd801a93fb07e42d189fb8c620b3a4fcc0e7090d27de284851b07fd27d60fe860f0b4527ce0758527063627c6242863305a127be1ca847e93db0c0c4f5c31306a9) (ReplayFast.packedGroup 6 0x1e3422d43eb8f060faa0d1c6fd03451b6637f81a2816f1b7405b46d58dbe02da03ec6d900f91b46368807c8d731b5403e402b8d7200aa59ac37f17852b262108b34955f2b245574bbb80722eea017c00f005d2d261848b48829f02340a746c1806e1b02620c2b705b5065e25681969537018454d42038076080a0ffc03b03fd080601d820088b70dc422d456f86e615ba1c7c36d071d184621386108a631094298452b884a14aa296c4250a590e361b6838c80b300dc02c4057806e015a1d5c03d07550ea601e83a8874f00f41d3444188421102297c4250a5d03be01c80ee81db00e40764c3f867a304a591c42f16452cbe2168b2e987b0acc574439d86ea0e72031c03f00c5112e214844a889b10a422644498852112207ec04101f903fe02080fe81f7010407d42158086085230cc42f0c31084e0218212842f010c10b453f885a14fa234c37908d10e7e1ba839e8c3710bc30d457d86f615f229ec42d0a790ece1bb83b2875f0ddc1d743b186ee0ec2032c03f00c92fa61418be8822300fc0884b3982662ce258bc42d162d299e0208a6698172bcc29b869d1816156a61dcbbd0d0530e629a8558986f0eb42d84c3588a2039c2424b1d8dc60bf617e807c800f001c58e86e0986700a410f46a58d4a001a127c24f04c130c61c183c0985f148434f4c2d89ea28325c8cb9110251cee415873a958702ac5614a579056295a615c11f05e130a612182f8984f19d417c4c2586fa11ba611c4470aad308631d869a89bb137426c869a983f010402182e0983b14d434f4c1b81ee1272502c92d140930662f28696982f0adc33a824705f128363248a0d0cfd3056196869c9823304403e4c138ce61a7a608c6d110321bda607c08301020d32606c6130d31302e2188c098c1218923f6c42d08521572381c81b0e051d2e1d6849c8daf0c843a5807c85fb1fb436b42f785fa18ec17b4c0789ba137c17d43a186ea0e82602c32d06c9300e5798091051a0d925eec45117ba192a079c0f309313006228847097ff136c26c849697fb0cc4197809097f718e434b4bf9852e2af22f5c69d0d3610bc31d85eb05b2083430c4bf786860d140484bf5888e15725f9c79b1015283e507868694330fcc50c4bf18c5611ba5f7c451090d2cc621c862680b7016c5984bed941e1a0a502c8430121249e339892714092fae06d852109312fa62f6824c97cf090c0da4be580be08ba5f1c4570a46120a350c8190d42001a3b2c8090ec9203e40788110fed2f8606d848697bf037c08446c590121b125eecaa108dd2f6e2bc864297b30e945ebc3bf09062ab63cd876e8f3f2ab43cf4bd585220d82088c0a7005a04440314bd3895212625e8c5a5146a1c423c2c78507d52f3e5a9835c979b158c59f8b990b092f2e21d83c297932f045888682978f0c145094bc588a20e0c2398ac50b052f0e1c28bc30b4a16840fd860b14392f0e2b4856b14392f0627a8470977f0c4c1528353146628225dec62b08e12eee07180df0d552ee61828b48976b07b416e4ba586aa0d74110814102d607dc0fc8b32972b0e0c5ca4b878a42127a5c0c79b0e212dee3428b1108e12bde254865495bb083c5434ad58d0229965398626945f08145434a0981ce0b423e8c295051a02423bdc77b0b051f3633f877b95aa1f42374c8110dd11bbe08686bd8d7a1bba369c6d300f91c9e05d812c8e2f199c013871593821c1e06a88c08d7f056c09646b58d7e039c50446b38b821942013c02717491a8e036826482272b7438b402796f606dc3338b8111c6044c4ab898113662bdc200866d127a21dc4bf88751362031c06580d314ca006c44e89dd0332074c0d2890306061a8c013866702260d544ab46a38c760c441898a2e804f1d4c3aa87570d7e1acc35a86dd0e4e1f3438a825304ae16142c48223043a08d411c8095004e18bc318856300ce1b2435186a10e0e1dec003820307d6037c08d80b696f7199c4604adf8982195235bc6b70e2d28be16c8920940301f43c388190da127de167879194761932376c80b0c991aee10682d88227199c0898a0111c517463238a0b163d12be0d28a86822718ec08982c087b70434083804f0d4d044e333898113662bdc39781b7170e279c5da89dd15be08740f68223008e27dc4ca88770cd218dc01885d1095e10641ea83db0dda1aec1d981130b660da413e861a8ddb18ec1d6849313c60b7459f8920895f199c4c089b315ee1cbc4fb899508d619a45bd869309d6105c1ea83db1436272c25783ad0dd91cbe20984110d25174633381b7170e2ed44ee8adf043a2e7c33389e703da2ed410c89f7132a26cc2e886ba8ddb278c51780d88ba319a433386370ba20eb42dc861b04fa0a241b046bb8cce227431d8031036e2ed44ee8219130226cc57b887713961144326880b101a205435f86b30d761cbc3c887cd0dda11c427586930bfe16140f58631002a2a1c49080e7020e0b440b18bb786220d8a5c3c667176a277456f821d03da27dc4ca88770c76194c32a85c1095a13044f18a2f167e2a1c4904adf8cce27dc4ca87130d661f3456f89e7170e194a5dac66713ee26544c089b315ee21dc31b85f90726164c2cc85c70b7a06dc53289e713c628bc5d9c21d15bf2b7c38b4a2f8c7607b40fc8a2f12412ec65148222975f204438a4bad8eae2d8a50bc055044527de33389811366)) (q (ReplayFast.packedGroup 6 0x328a65bc16f196e0d725aacb550706274c2548aab1391342e25d8d0a9a2327a4687c33306c5343610a801501f9342e4e98b5592aa317c0b7835d0eae2ebc1578b5503da32d410e4d0989761aca62fc3031966240445f81e303a6317a661c4391985341e1d685b89a0b15942c24d0381b6041a680c45309da11c267fc3930b7a164a67ec585043a15840f685b299f7020414f4cf98cd217cc3484cf798fe22f267ac78501ca1ac2410c00f104133ce1b4836306621f42678c5c10ac624da677c919163e246a676c1ed01b60b82641c947190533ae4a185c112a1269e2dc89a69897003c6254ce9807200dc0844ce7956e1dc2672c6e719c7287c5be4ce1874a1fcc3fb879b0ee6328e2418ca30785337e38d86bd19b512be32982af1086313c34984af196533760e0858499b70abc11081ed05ba036c0844cd98bca186266bc2d905ba057466ac0b901f9334e0b788b699a3244400c800f002e200a667c16f196e0d6a666c79b0dc9332e16e82851993069410a4cc79572187a662c2af03ae07a43fd80f91981330e1e28771143e2adc5c24cc185b60b7465fc285042932f62b885bb0b2932ee0f48b569973085400a800d01b132de3ab86e918b531a645b80d318d132d60db8cb3855e0b02658c1e5058132be2d885b5050e186a656c3ad0ae22d342d882870c36084c2f281a50b2932ae3d38ca4957710e455d4ca984fa1862653c4ed09e61e12652c6090c3d12be018859103d600542574ca38a423286218855a993f1e9c3134c7587460efa621cc75188a310a64ec0e708a21cc439b8a1f16b21e8c2388109020e30d4266804f028605d4296875f0ded326e35c876b075132660fc8c94992f1dcc3fb4c958ac616925b7c4ad16dd310e4aa89e910e626bc161836906c62bcc19b82950146310c09c80d3018e202409682b30ce213941608c938356190a626c00f18993246335868e9787003c5e14c8f80fa0bf439086f3047a047c1794c8d809e05b40864c8b821a041c0278bba991308dc2b581a2843f012410f40b788aa037c05b4c39895230e262cc00f18b1321e22a8470990b009c3474c838032005c00787fa98eb31d4640cc4513c931fe06980c7100931f661a893098eb311449d8c751202226c18982a516c61d4c5188a0913921d5c3748c7d095a12a44c98c5b13a531f618982a516c61d4c5188b4b13c21d5455b89bf153219444ed85c103822e2c4c94c7b8b8231e6256865098ef01540844c75917e034c0638c3d101131ce159880898e31dd43754c6f94c2274a62fc0c71011313e4968c5f189d31b61c283c498d7031c3e44c69987a031c00d4c67987a3196063881098c710dc5444c618746127262fc68f0d2619a433585ff001d317609c80c70259316e0b78b6c98b3005c00c87da973301545c58b990445315e5188b4a98ab1cdc5ac810898a707e45a58a950439314656482ce989f1a3c34986690cd617fc626c019002e2a72625c019002e1f92624c37d188f113c2394c458e2e1a3a5a8c05516a1208600c8820959307d45644c43917e2594453495b863a256a5e1c019002e2012564c1f117752ace0e08bcc955f189c4c0cbaf0fed1b6e21186db075525f60e08b1e92f322844bac303114925c62dd857112db165c2ca896988320e724b2c68f06c60da4333827b069a2586040829a92bf0704111495b854a25060fa82ce9217184c2bb85f091db19dc27448cd8ae6190a180c2b7067a0c02455c2b7067a221e33982f8909b19cc55948498aca295a419c56714ad20ae15e82fe825304a41fc4821802e204240dc24104861f14048481982822b22353c0390d4d0f661ec8aae829f021c0a7401b90c6006a404c8731011201e4178806900b21bc4024803907e200a3fdc8470ff5204642d89648ff3217c3fc47e790d61f9a3f2c8330fc91f8e43387e28fc321dc3f047df906e1f7a3edc83b0fb51f2642887c887ff215c1ff47b790aa1eda3a8c0350ea10dde022837686d7212c1b543b388560eca1d7c42b075d0ec621583b08f8b215c3e243ab88460eaa1d4c42307510e9e21183a687570dbc1d543a986de0ea21d3c36f074d0ffe42683fe803300641ff400f801e0ffa00bc01707fd006e4b6801a901325f400d4807910e006a402c9790035200e485801a8ff7250400d47f992d2006a3f3c97500351f96455801a8fc725c400d47e19302006a3efc8cd00351f6e476801a8f93256c00d47c592c2006a3dbc95f00351d46424801a87f30fe400d437786ee006a1b5c36b00350de61bc801a87df0fbc00d437586ea006a1bdc37b00351d3e3a8874e8e8f1d443a347238ea21c8a387c7510e1d1bd63a886f48d9f1d4436746c78ea21b1a1f5c7b707d501f63db807c8ecf1edc3b3456f901215ba385c8090e151c1640487048ed720243b5477d90361df2352c81b0d491d8e40d87628d97206c36546d190321b423d7c8190fcd1d7e40c87ae8e371d7c38d472d8ebe1cb23b9c8110ee51bfe41086fe8dbb208436e46d990421b6236ac8210da91cf6410873c89af1f1426b402b8f8a00aa3d1c7c50f451dde3e287768dbf1fec36f47a78ff61fe23c6c7fb0fb51dd63fd87748dfb20ac37e41a39056068a05bc82b016d18d640286348f07201c31a46ff900618d22f1c7e30bc51bf63ef85e28dbf1f942f146dd8fc2178a2b7c7c90add135e3d384d688b7) (ReplayFast.packedGroup 6 0x3172002c89b0c9e205c35e8d4f127622fc69d834f10261e9c4068a1f0e3626b44bd887113d203bc08d89db000a24040f280d3018e1a8a08dc0ef0c9e205c38d82eb02360c3e02481c30445046e69d864f101a287c40b871b023601545ad8a17070608840dd847303ea001a08dc64f102e1af46a78d3b10261e9c4068ab7143e1c6c511880b0e76046c67d821c823706ec69883df0c4e187c6b3811b04410bae077864f102e1af46a78d3b10261e9c4068ab7143e1c6c511880b0d620c3c6b982eb08a6070c6b5430f8c56198c3328d330f090bae32788170d7a353c69d86d30d7203bc40987a7101a2adc50f871b1446202c6b98d1716c103be32788170d7a353c69d88130f4e203455b8a1f1446202c175816f1ab60c3c6808a4b021a03bc17286b10da60b9c0248a570f0a344c2b68d1c9aef034c4044d758446066c110430f82de0c3a6b4c2030441345e4068a1f101606ec6b48d168d4f0a9435c86a703ea0b4a002c64f102e288c4d6897b10e22d8c189891f055e193c40b872d06062b640b58a231a5a34ec36886c91aea203455b88130f4e01f43f780050ec21ac45b183111ab6287c38d880b1a721e142298d6b08e606fc1c7805516b633b667682209aeb0f8411c825304aa06fc03340058382187c58f8d050c2100064d6897b000a205c35e8c8d000135ce68986d29ae30c7c1684d6f81b6038c6b2891e8003203450f80009adb0abc19982d89acb0abc624c33305b51a8e4048199056615d46b286a31ac619bc2fa864318921662351c5fd0d45359626586710c86113c2398c331a6133ee6b28b6188a635aa08dc66507be015402784410f161e1c35486d1055a046c18a826f05e51a8e0368b610d4604e413b8cfb025935ae33283e907be285c10e82230092013c6b5862508821e2c3c386d1062a07bc1ad86a902060ab408d86d49ad709cc03e86b90fde18442ce81f314ae35a615686a89acf187c3138273140328042204d658c3e345413986d29a63187c3138b1d1a62321c6a14d63935e006400780171011358606980c715d22022633c1e318cd357e6598912904326644104d5d8a66156a6adc16f15b1356618886989aaf031c6aac0d31539354e0b38d5182922d726a7c04f02d604326a6c19b0405352e69284710f5334cc3d44d49843a00841104d478332351606380d3100d350e35286a90da618343bf4d1b9a360a944844d418ad6169269fc039006e042a69ec421084e189269dc31702ca292a69cc627163b1014201847681df193c40b86bd19d2202c5188107021a292c0248315163a03ba69bc7ef0c2134c627e87ad05fa18343564d238da21e1c628c4410c4d20ce1bc837b0c851d3613a861e8dc706ec2c2456f8f0a2c843578761055620cc1c7430f862a0d6a178c421084a1532077c63308a21154077831318a100162c080050efa0bae21b8626800b192c17888130f4e1da4002862d0c560baa178c8130f4e205c38d805508720884139862485d7187c6808d2f1a662c843b084730c96205c38d8c33071e1e143a3847110261e9c35e880b0f361cec51882750c1e09bc13982cf075208740e08627061e150c2a382eb090634c408340058f621b8432588170d7a33a440a87c30e36202c39d8d01000a114422a85310ade34e40248d011a5e0bc43c2456f8d7a1c6c084822103ea03ba178c7470dea340469786af03de087408f82f0800b205c35e8ce910261e9c38d880b1a0234bc2398d33000a30cc2b78a5705561aa43bf85818c1a187a2b7c8130f4e205c38d856f03de067e0cf821c800b204c3d3880b000a0ab452b856f9a6a204c3d388170e361dfc30f860f04e615bc2c0821c8003192c40b86bd19d2340469786d3000218ac33183239a661df2000c64b102e1af467482fd0dc61ed4369807d0e9a1b4439f880d156e1c6c4058d2f1a4600041918633055611cc3528c338052012411143238c96202c40b86bd1a5e1bc440987a7102a1f0c38d873b1a0234dc31784510a6234e43be83230092042408680ef023e34ec11c85df061e18741778547059630cc23b4d3b902e1c6c405873b05e61b66165822086471bc440b86bd19d2340469786a50476202c39d880d023e0bc417986d903e20c8a69cc43709e6152269bcd011a5e295c699877d1a6b176c30f4001800a00041568d1c9a6711c420484728f531ab43d684fc8a57349436882fd0f521ed42958451155611c420484fc9a63340405980ef0dc21bc408f4d2f86e20db42394cad8b7a32b2696c31506a934ae2fd86909a3b192c4068a1f1a02202c68d88170d7a33a440a87770da61ae469086a50ed601545ad8439078a0f0c22a80e106fe0eac68e8a569a5305ac1ad4d2782ca052c0834d2588a613342384d239a02344a178c2ab0372067418782f0800f114422a800701dd348636886d30ec21a9422a847108e610241c74d1f982205d268ec5690ef9346e1b8837314ad344e689863305560ab468cc47307161a92689cd171a0a344c5c24d178376070c352845514ae16042394d159a0a1624689c3890ef92d565aa8d1191aa32144704c4391a6310a651c8c3187a328c15a8d0b81a61f7a651c2c103c6031c3ef4c43801e006400b87de96ab310c62289e5123e24ec44d89bf0caa34444aa8c5f1a16264c02a8cdf0ef21e643d28b5513b62a044f08cb713a612a44e48451074a))) (q (q (ReplayFast.packedGroup 6 0x2e0c2c147ad89ea290a391c661060a05bc37aca7f0d051bce2ad83cf0ab11a9e3308305167919f60eb8d5688cf119c15a864288b7208c3c9847687c3031c45d41458cc213d45f640ef9176031c3f340b38166220468880ef07c224bc327880b0f36203451f88130f4e051434343e18166344444080ef125e193c40b8a231246204c3d3880d147e24ac4928841033f36cc30f40ef816624bc327880d143e3444077867d1102067c49742f38aca33720cfc64f10261e9c4068a3f10161e6c33f81458c4e13d421889330ab624f42908d0f0a6a31f4482413d8552295a077c0b31a22248c18488e7114a24bc327880d143e19f4059892f0c9e204c3d389230c4e10c44068a3f102e288c405879b125624946888d910cfe13d427889330ab6157c09e877d0e921e242908933110224bc49688430c8a24f429a80ef1262131c1348c35162a0ed40728441064a34a209ec92d0bb224f429b8533128a313206ec36306d20a5457940b39a2203746b78d730166223a08fc13f0296152a059c661111a20bc183887d19e621fc324880d147e36444058a3112b6204c3d38ab7143e1cec15288791116221433f8d47185a13c4449813d05a20b3c0f6811f0f0a1bd4391823d05e60514059411f911a20bc679887f027a1cec152819f023e024c5b0889c833f0a940a280eb0bbe2274448861d0a6a328208fc73b10f2222c416888505fa1b4c3798d13112a07946d68d45056606d411982f3016702cc08f413d911a20bc1888365113a0a545b040dd9a220374632864f101628c44cc885b101a28fc3308681060e23d4679891302ea0a94459867f10261e9c40b86bd0e360d3c4cb896310b2116c4db8d7d027a189c21884050ab61e0426786ff033e347c13480ef1381067e08681070092037c3538ac9033d04f66be83e907c2160427d813d0f5935f60278d7d021904f617e813d01c63596024810888b7266442d864f101a28fc3308681060e23d467989130cfe265c4b188591aca193c40b86bd191a204c3d3880b0c4e151c22d89c098cb03746888d7912911b560698c6481bb344406e86d49b830ab422a86fe98a309cc10e43e78aca160a0bac2a501c635c209ec3e707ca0a946e040dd869e04f432788130f4e34f44068a3f0cc219fc27c84f109ea287c69780dd0efa35f437c878902ea04fc5ad8c509b8718bc2d241cb84461a840e54dc1863e1c0209ec3e70c9e204c3d3880d147e198433f84f909e213d41a780dd1afa04f26dfc0c701a61eda6deca1f0d7a34ea6ddc77f0ace1aa26dcc83111522a22615c63308aa30aa36ac6d51a2125160368c5c8dab193c4068a3f0cc21a04182867f09f213c427a88a7108a24fc4a280dd018e034c3fd81990da936de5de867e9b6b05bc1ae4db39b4e1a04343835d06aa197432f84f902ca09d4544467d8c5619f4238438f80aa0e3a6d8c2c11aab0ad41598d549b5f2adc50f838b03862e126d6c5751a8935be3278883060a19846b74dab854a2d2a6d4c87512fe2a226d3c16b06b936960b380e3021536860fa82209acb19244068a3f0cc219fc40987a7102e1af44058a31054a13dc2778da11b46043222dc3e914620a944cb896310b22d740868d6501be039c07180490ada1c0452b831d0d62116a3c0c78109f5359632788170d7a04340248d649b47151c3134d658c9e205c35e880b1462265c4b1885916ba0f6c06d8d651225368602780490e020c7c18e8a889b3f23046cec0c71b37034c3f04d99916e365e06380d30035365602a83c29b27013c08440dd8c9e203451f86610cfe13c440987a71a7a287c6978d9101b91a9e1528701063e1aa43534d9189f219fa6bec09f0c4d04f632788130f4e34f440b86bd19d2202c39d861f0daa35f42ef82ab028204f41794d8f855e36361608d8b83d207940eb8d898fb6031c4504d878c9e203451f8d3f8cc2348e27a867e8dbf108421285488c1b0ad4401423b86e20db423740dd8c9e205c35e810d009e2db440987a701ba1df43c48c5081bb193c40b86bd021a013c5ae8b6d1a7e204c3d3880b0e760374155856d04761b7c3068d23028b05240a282f281bb193c40b86bd021a013c0248b5d16da34fc40987a701b93616619838e9b072d1441e4d8188a611c26bfc78708811b8e2b386e28dab193c40987a7102e1af440686270c3e027c6be813f027a2d6c084844100921e2c35482ad08aa1b526bec1751a3e1be4306877c81bb189c30f84410f161e243c386a90efa037430686d09af715c42de85949af30c146b9c661142135be4068d6b947e1a0269dcce91a5e2a2269cc8f1107223ac5444d31934625bc4328a889a2300046884d1d8c9628ac1aa4d1788c6190a605c1a505b12d5630585a0800b1e9c58d400196aa311449d80050001300e4a086a916cb01245b24941837207c410e4701859e2b2416841cb8e02072a000c89b12aa27a4000864f101628c46b78d0f16ba247c0a082a505a100064df889b13d2193c40987a7101a287c40b86bd101600044e989551462226c4d68871137e343c48f82a51816300c5db8940981721cc4d78093009e302c579810901220d94073827d139233ee29a869c98071b443c38d1f1a722db46284b619816300a000c64f101a287c68088130f4e0002351c16b0d7100165aa8c45000a26fa175c5350ab5046e2ba859881df14dc299809100d6) (ReplayFast.packedGroup 6 0x1bbe0b7843900aa189c37787fe99e32e944998e03125210e431387ff0fea1c6c55b8cf11c61380e2578923174a24cc2e385c1126a24dc2b18cdd0faa1f3c51187f70c3e182449e87170d320c445308adf110133c60e08b8b125e259650b8a3d110112be4b284af1c2a2e9449e87170d1e141470185e50d2e1a6419b853c8faf1f5c2d044af92ca2e946788653095e231c3ecc5cd1c6d12be70f89350ca62e944b28cf11c7224a42e089370ac624c449784af120a07e455988e7189e13ac71d85a30fb2287c6004e3b989e24b4304893d004e2a0c34b85f70bfe136462644af926a194c5d2896519e238e449485c1126e158c10c892f126212bc15784eb18021e545138abc9c730ed471bc4c30ca938d619a861899e333c4718c9351c3f38ac4524cf19c62231c32a84b9125e194c71a8795144e33c40e088e7187a387a71ac655097224bc26089290706259455589309c67166c2e94e3192ca24c432a84b9125e114426089290ca62e9449985c90b8624d449b8563070610e41d28bd9877e2f643b78521127a28d43338dce95eb182434b4abd972e16124b2c96516ea22024b2c92d1086259446388a51c5e24f457a8af31579388649686930d1a142428d8e20957b05dc55e83609c5f060c716c29706d125964b289050caa12b42528929125e2e9449988a51c5624d41c18cb3036e2aea715ce2b0d1e1a4c3358e069c5724b4284851b1c0e3134334868c92cb0b0c32a8a91095a24bc49488a50432194c6d881b71c56313c4b2869302c616445b6893517461b9a715c1b70ca624b427585090a363134334868d0b222e4c49a4c5598aa0b4a714ca1f1c49389e50f879c9c4714246264ba5974a194a704c2890c312e9657b89311c4624bc7048935174a24dc5e28de312512e96704893515ee24c422885c10b86195449488c7097e0e0c4408e2700aa12bc5d24e239c4612cc2858e2899e32e2c2c28cf1125138a6347892d0c7219ac334847f0832313252ec47114ba041a713c51311493896228846b13fd388e496868d0d2619ac334850f189938863348c4c9c3f033c0628a9c9c3b355c4524e1b8192035c54e4e19896619526fccdf90c3d385e70a8c4f0bee380a70ac68d0d2619a47014b9d972e2e72666c485199a041a709c9f5177528be1598a2e9c0724b42828e029c23199c3214e0f925e383606a88a494672d2c519835a997f32fc5384e0b8eae0d4a704c92d1c1219ac3348e07189a143c3494e098d1e1a342808e069b9f373c34b4e07925a17cc2fc8c4c945328a41104e058ae216d25d8cbb106b9380e28a8c4c9c032414330891e9bff0c6c6fec16906ad37461828dd09bf7173432b435986b2189c6fcc7a70eb1290652086809bef28c41674df5850a0a1c34c4df388a211542d286a50ed20e9a5c9c383172537b613f8dec9be337bc4048c29857a30a26f7c2bf024a0bea65eca09197a30d26f6c1ad04992f162b18bc4998f331c2c14deb83b22cda6f4c03101b1379e0fc86e50dd628c451a86b713ea08840278bbb05a60b54547831b0da52dde0f68b7697d72d643e1810717d6152a665cccb14e1379614386189bb7054407d4d598f1a1cd267ac45708b22872294c48709121164354877f0a521ae2670c0e501c21aaa547c2a705521a923b1c38d0ec61b0a3c8c0e70f220b52493c67f0cba197c3c2437f927a24bc440837f1246249c4948a8f126630e44988cf5126a16ec49b8933187224c4228805519c224b44218627114a10c41b483630ab62bcc19b85330146317267ac055070611446878ba5920a2d860738dc4951f24a4497888115f224d42dd893716c218b421c83631a1e0c444828627151e2d2a5b0c92f125210e427a8a650cfd2be621c805516c20e0c314858319ce0f12493cba509ea24cc37984bb0abe2be4223893d125a210c29b8533124e2bcc5028c4d0c2b185434c4ba58b8e24d42e089370ac624f45d287cb144e28c451a88250cfe18b432d8cf51a1e241267ac1f90b4618246ac82ce974b24b44218cdd01ba239a1bfc92f1bb60dfc49947dd94e6187a1bfcdd1125624944208de5126a171c2dd8929126e015467a86290cbe24f461c893106fe288c38d8ba486ff0e9402a87790f4a1f741e083c317de16942d0838506fe10f407080e503e6350a67ac92b124a210457b8cf5126137966e8892b124a21046f1892914860e0c31485830faa289c55b8a23104a1fd40cf4de3897619526f0c0551bbf07e41104ddd8dd21efa6edc92f1ba237660b78dd789ea37561ae8dd38eaa28fc3434dd18612239c4528db103a6355a6e7c6090b41319e6338cb29b9b33746b7ca27104a1a0267ac3a515aa1a046b78431086a10f440e862f08ae156c3cd8a350b4a168429081f70c1633d42444b8390461e4c5c14dcb8b6a16c46e4c2870425371e25486509b8b11cc52e81089b670e0c6d6c5830c5e11ba6becc6911f135be56a8681086220742ad879b0a42120a65ec7a30e6d25a62b885b50b62185c109800d034a32f44b485969a8f113c5e04a9783ca2a5c6584d13917603be06980ee9943228c069880298fb034c3e4445b89ea116c33f4c65856a0acc4024bed887e05b454645db8bb6295a545c6270c3e10fc21b8a8a8e4713d43914b6180aa0e0c5b04b8388a22f025b0c4f5087219fc1e287731045290e1c18681104625163c987cf10b7)) (q (ReplayFast.packedGroup 6 0x379c3cc8779127a0c6c23583b5043207e40f882cb058a24dc08486e50dd61adc50b81210d4a070c619893507820e8c4b4412188aa02dc23884d302410dfe56f8add120a12bc49d8841124a24ac1dd89370b8216ec494893500aa0dfc18c831b114a03544978383167a10d421e8bd11bcf1af438d8221059604225e8c3830f321f546d983e709e22a2259ec627192e0f1236cc05502de10e431387ff0b471af438d86d902150dfe1dd89370b7624d456f85c11252015456e8905124a24ac2d18221061e2cf43aa87570eb2287c55b86e90f4e189c21e8ac91c1e12bc49d8adf00aa04042358db3021613ac0b1837e967b2b7c1dd89370b8224a402a8add120a168c11081f50b7624d41878d75108224944958d2906b62b240b288a50da638fc35280d5125e11546e245a3895e24ec5d7875717a10eee56e890503f2166c56f8843077624a41d8805504421c445d78a310eae1fdc49e85a30c622d2c169831101b6039c4988b3d0c1225944998cfb8a6a12a424e45a395be2b7448281f9077624a402a82210e2228d449e8baf0eae12bc49d85a30b4a18241d28931167a0c445e8cdd106a92cf656f8b3d06ba05bc67d8932967b12bc6e8893a87772b7448281f915be12bc49d8841124a24ac1da85c7126a158c5e681c30376379c1dd831906362cf439a882517a20b4c3168a8f0d021b4c1a88105809e04125e8c1f901be039c5dd86a5009e1da411083a717a12cf656e890507760c6c18c85c7126a158c257893b03f22b7c420892512561adc51387a7167a08842c186270cba197c027840315110eee2e389350ac62b7448281f915be38943168b4b14661cc439a816f156e1adc3c687a7126608842d283bb0c4d3896257893b15ba24140fc8adf127a2cf43ac8735104a0d6c53082d50cfe058c49980e709d630e44984b3d8b8e24d42b184af12762b7448281f915be1adc513878d0f4e08842d28627077624cc6e88b3c966b17045c64adf91022cd456f8928966b220459a8e25118d339e2c18ce7077d38961da8653147a170c2e4892f1c4a24dc49a8ac51729398627a86868caf172432b4e258caa3974257893b096212fc25c8931126638944974e5f943e11ba59ac881166a2dd44984e5586aa0d746ff831902e22a2259ac219076a2b744218481075e2cd449b8e550caa24d4257893b097e12e4499892f08a227fa72ac5bb0ae22a642da8dcb097200340d2896c9c3705c41ae4bd787062f5a59ac655097e24cc25c892f08a212bc49d8b351781385e51f879c8f3f1e7c2a44dcf8a4e148c5444b3588a224cc1d28add120a2104492892b0f1e1e543cd8a350eea121c5f180e908722cd41df4cb58a42373a56ec6530caa12bc49d8add125212ec25a85c70b8212b4499892f126a24dc49884f50ac630043ca8a2719692b7672f8653076a398449a85d31c2e195465981b715ba24bc1c18b8b158a395256ec2af10862a440648add1c35398e31485829cc332cc0eb8e1c9c4b13d47124e5f9c2a24dc32985cd1252397449a8e5f125e2e543e987970706395432a4e5f947a2a444218e1b019228ba610c15102aa308271ec18302ee2ff471e4e5d8b92194a72dca650d0d27fe1c183b50afe11ac27a89ff0f2a1e4c51388231cb3160c72bc6290cfd3956257893b155611dc49884f5095224ca728c5cd1ca1394e32e86809ca312d432b4a7994f21a0a727c02d006208b2726ca9d01a62292725c49f1c93113c2384dfb895a37ea723c053087a391464b86249793114427a8bc89c8b0e941e1481f8cfe207c2a4479f8f3e120a506c6291419390e22884f503f2039c5e0878f0f2628c441182d30c5a19fa1ddc3a3008e10c41dd89290b8e12ec49a83d306fa160a610cc2105b5390618483549c7f0e0c06a892e9c7b1f441b04e3b8936125c0af8e37817203ea718ca7b0a9938ae36886c900cd38a621c854c94ef29dc2374bb585462ed2711c451090538861df85a1146a1dba70fc45d08fd385e06588a49c1315dc3214c63887e318a703c62f0b412f660738a090c6612125d2ca350b411f0631987008ddf36c445244af9c0e24a437788c71c2a2e944998439095e248c5ec888102de1f0431287fd0f8615342a7852109d624f438b86970d361a2c2f28e088f8312bc4918ba512662f64440816f1c0e24a421c8609127a1c5c34b85210a9a327c3e04bd98dde231c70a89370ca6172449a85630caa381c4948ba5126610e451e84b1125e24c41c183a508a22f6270ac5c30ca51f5e3eb86249c0f1bbc4638e038b9a194a5c0c5210d2d259621c86248ddf1bbc4828ba512662e044978e171c2a259449a8e0719e319ac282868e92cb239c0e08ab3126e313c49484390c4e1ffc38d8964989f12d43594b81914a380c4948cf11c5624d45c08e1f125a313c2ff8e229c3f33c47018929126a2e04301841b19092e0637789050bca17dc2f388e703822acc49b85c118f619442d885b3126213041d181ed08a2220410e8b8113f1380e5d289330872189c45287f51c56287c55b89351b662e2c27581c1189e239a678ce2111491bbe3298ba5126633c447386ef1102195451e84c1096224bc4948931087222943138c4f0fea38ac2758e288ddf12bc4918ba512661bbc49485c70b8224d449b85631c3e187c304893d0e2e1a641888a611c061d5270fc7f51c072adc65accb50b09) (ReplayFast.packedGroup 6 0x31c06987f9156b0acc55a4e99958a300274bc3fd0a393a565f4869e98cf319c4594e938fc6031c45c4e918cda39b2747c2b319413a3645180c70582073c6504e8b9a8a21e2744c4eb0d1d3a1e58f87d30f9e1e5c4118db69d0b11fc06483749d071fec06388a69d03114445a4e7f902239f606388b29cf719845e44e79885e10b434b4e77929203544534e7580be08c20abc15701f939ce15c820f05b939c615c8376815308a4054822c974f0aec5d34e6f8ae207840e883770b6939b615882fa989722c46254a7794ee1522735c9ab0be617e45e14e698c962034733ca3f143e13d46db4e6585020a140da4e63801a0054335868f0a0a142406c434d811a023c1a64d178ce2345a5fdc42b085a10bc5fd849e9563075c5584a2587f21fe41bb80411449390e55e82d29c4f18c4713864c9b7715946dd4e3f8c5a1a0271ac6a10ec20e32713ca0b0b09389630b8e1d866a1a62115c1ed0455383e090864f127138360c181770121327e2b88b4d1b9230da56fc09d0c4d2b76199836306c230845914acf89b2137471a8696949b398c34046ef9b86120a088c6530b9a385414880dd03b20b041b082b302220cd410b822682431bbc09088c7039e38724ffc297051e2bcc1b18b2f0d361a743378e150c311f1e01680628cfb28fc50f84f5159e2f02257c18706d10eee1d2848882432b7c4ff867d126e194c2e0892900aa2b7448280e7077619f449b86530b8224a464f84350f8e12bc49d85bb126a2b7c4ff8add120a039c420892512561e943ea87ff10521b8c0908a4d070e0edc70684870b0233d2526c58307ce18a4317867f090a13343be88438f6214b2090c7d50242248c3e389330cfa24dc32985bb126a24b44218077027638342c481c111ce1f441b08369127a0cd45264e0d8cfa24dc32985bb126a12bc49d87d50dc620a43d285c11252327c21e843508621f1c4998adf13fe2b7448280e7108224944958387076e0e0c2448529125e148432e84b3149e15526d8c0e70d7a1ce408581411411327e3e389330cfa24dc32985bb126a17044948adf13fe015456e890501ce327c3ba83c5070638644974c9f8dd604223e3c67d126e194c56f89ff0b8224a402a8add120a039c3e38121108224ac21c8db11c1a059c64f873514120b4c0fa86d6993f194c33e89370b8224a421c8c9e9c1b039c02a84391b62042c37286eb0dd228c43d387bf141238a43a685270dad36c60b6810b167b189c3d386ea8d5707d40f886aa957b086c08449ff926219f449b8af7126631ec49489ff094a24bc329867d126e2b7c257893b0b762be449a49ff95be19f449b893118f624a457b8933095e24ec54c893515f2383a3e3c67d126e18cc3e3893115ee24cc257893b150231ec5488935125227fc49747c795ba2414319867d126e2b7c07387c71a122a0432a8929126a12cc02a892f124f0e0c6e247c795ba241456f80e70f8e24bc31882a30cfa24dc56f8a81189e24d4494805502121b9c55b8abc8f8f2b7c240867d126e040423586530caa1704261467d895e24ec56e890515be195433e84bb126612d449784ad1c8624c233ecadd120a2b7c0fc892907a224c4257893b0caa1294254892f12662be449a88a50cfa36c21e8c0e7074a0f4424386330c5e0b4c6ac85a487a31e943d087390f1a0b4c31885a481f714d424b849d0c72119407d815d0d3504860908e0e86ff0acc15a8a9c824321044958add120a0f4418d83190f8e1ac43b68925095e24ec56f837f024224a45e8893302de1b4c59e892709ea383407382d303f20ea45f78e27180138361bf8121125231e44984b9b9a0214c23e3cadf15ba0dfc0908929120a0f445e8893302de12bc49d804f17da168c3e3492795be2b741bf8121125224141e88bd112660c6c18c84af12762104492892b0e6e1f0c5f6816f09ea1cdc3e1854f0e6228fc3588437124d2cf63198a8f00922e6c5e043d19c1a24bc1e883a3024224a41bf8adf15ba24145e8893314c22cf43a984ad0f3624c46a3c45113f12cf656f8a610eaa287c706892f095e24ec6a38e0d125e2b7c257893b02de13d453087550eb6287c5f58c0112612a360b78cc687a32cf4498837f15be048449484ad095e24ec5e8893302de0d6c3aa875b143e1f0c712892f09ea2a3466384310a420f4424b837d089e11ba712cadd15be04042568de788ba38ea663c4f50a952cf6090892906fe2b7c59e8a310ea62f44530893297a312ec3284b3d95ba241456f80e706fe2104492892b14120b540f681f903ea24dc2da85b70ae2182449a861f0ffe288c38d8d2906b60c3c0b28a8f0da52a56142821292d318cc24346d988ba129471d42c581ce0e945f7412195be2b744828121125e0b144b484b30db125a61bf86508db31b6449942c5824224bc1bf82c509a7129432842c595ba2b7c482837f00aa0ed44218931075e039c16284d303da07e43ff8937194a16da269c05507771af4084412195be0dfc0908ccf126624f42358adf00aa0ed456e89050432210c32884a912620ebc07382c503da07e449b89690b6a16dc49a85610c120e0c66342c584422a5416a412195be015456e8905108224ac18c831b1bce1ffc09086d3087a189a090cadf00aa0dfc09082210e322d6456f805515ba24140848b6d01ce05bc4988dc712650486378892510822b744828adf00aa)))) (q (q (q (ReplayFast.packedGroup 6 0xb0459b863b06990b364d08f25111a0b344c280551e66244404689b3182a39e44968f37054a2c944ce8e3717f52c960738c54859b3c944468f33122210b42178655096a12b44cc899d01ce26cc34e8c151cf20c44496865b0cce3cdc15289af059a13d45924f339e661954329821907ea0fdc1f6810118960abc215842f018e32cc06987c5034a2ac40d583390b7212b42e94f45870611bc7a1cb110cfd3d060d682129e7f058c68843479366023c046842d085e1a7473c8673068d28ae3258a2b14c13cf6069881a9e7705c43584f3983f20b5279bc637085610bc0f681f9134d3cd60e981e30f893cce4468f2587ea0fdc1f68f249e6307042e84b9187062e443264f0d8cc23c3251bc563074a28dc5ca47cd89ea1f345ca4f2f87ea0fdc21683ed085e19846268f2d987e26ca795c64b13553ca60b78a2c869b39e41a64c15885a10bc60a4f278552037c1694f258196312a791c51b0a120062790c5130d1d2c1e21c8b069baf0c246eb4f1f8b8230da78ec149020d2ba615e8ae89e3707b45d94f1990461f3c2c24f178aa21a5a78ac2d51e27040c1104f118f2e1c62787c1c307161622785c20f05b13c164e483a31a8d186e13e861a9aff2c846bf4be7840e2f9a5b3c1d50bfa2d9a77ec5f51df93c0e2ff85f700313bf62fe80189d1f12c426080a89d1b199c6e6c68d08361a3a6aec4270da635243524cef80a62f2a62ec5050a2a33425f9c0e501c2350a485c64f0226285a051cefd018e3c2c7478ca1034e028c4908887865a221a051c0c71d1e328455889191d1a231478580d31e0623940d581b70146061c48b8dcd124109ee5f986468147031c78581b71d1e3a3446280d31e0623946508ab1123224140d581a706d20d8c13d829b010202b40518c0f1b9a245c731891f1c020a841838c5d09d63c14342890b10461f3c6774c5d9aba3172731c5131909373606589051942373448f80271d12398c48e864f101a287c72486429b9b0c1c6e64e638caa11ac0138e631c223a242348b93095a24326e6c66109ea37343178b7a9e1b0c1c5084e8f818e3a3a55dc38315753c2e74782c0805b02bc01680649057092c4154f09824e04e2783c4f508ed2afe0e08abe8c1b0acc306410582da04126dbca1f147e36da782c5030a223342415c67510553c0e06381d310053c0633b812705f5309e2f48c269dff14243474d078c12341a079c46501e53bf606a89129df713dc3434ef990660fec1fc8678982330440b94ef7834a202277ac521187d382e5d78e0a9cdf031c55a8d769c6b249c4ed4df386220c4c34d867312712f9e15e8579039a2f9a6e7cdf505c123b609388ec9acf00ec6b34a19810628626a5cd2f1a950dc61b88dce998b077c6624c2b88a630aa55dc1c115752b3e3388ace800f0dc400346078ce619bc3388c4c8c03010c02285b6854318041f9860685330a6404182a08adf0db42b74d219a5e34826b3cd3d1acd14ae212852a9433011450c4a8b9a7a2a2a6a5c4251a95373e3178df29a87109c6a14c2b8c5630aa1c0c36d07012b3e1fe8ace98c710846314ce1884a373a355c03b0d551f061b887c0958300e467043d995820f626dcc36d1c69001e01c80069b5326c46d4405b915e36e2000c219000100be02d802e993f16fc7374a2f802628ba610c345184132262de8c9e85570aac64440b7855202da67fc57119fd317e1828c5e8db700f436d414f8102053a36ac0d50da935160658d44921719bc4854c5991e63162626c92d18992f0e4d58bc286ff0ac41bf43b3808a0eca1d8c045076124e609089389de70d541ae831502e21ae276ec9b3001e3b725aac45308aa1abc5aa4ef1835a08525aac76d0f0a0e9c5aa4eef94123bb639c87829dd702e408a4ee996221a1a773c71b0439397e72f877098e331c40854cf5874a1f2c3e9879b1dae1ddc243860b077e10d467a4ee58bee1a32771c439077d3b865a981069dbf07e41e84edd9366006400b87e094bb11440738a5c9db71d5c1ad4ed9818e2ad46cd4a198c320ec4223855d0aaa061450c453f82c2138429f432986520bfc0d3824c9daf0e947034ed5813e188a703c79b146a381c2434ed3841a381273ac2971ce93b461c184729c9f0c9c15b82d88797127c1e5849880b7172c02d4e058b7e3812543c5f30d190ebe2b0862f1492165a19cceaf150d02a602283ae80c702a4031822c84130adc104833905b10a3e28d869284630d841b1828f1c19085e006802d1c9e00cc118859704f215c410b4ecf8af2081c2d94ecd8706216a517c015145d1f1e05487c6887710ec0b8854e87030e041c38a1c858b158c1c182c51d6a161a3e3c7c70459057616e815d05b13b2e019839c9d93385c3404ec791723b160698e929d87035c3f247a38ce60cf434c40ef91762ad40774635890e1e8c31a45e38c1608e42f14ec1956a031c06987c49d7f0da41b083351c193af6333869b1d771a5c14486190bca1a3274bc3f31d2d3ae623486429d6f17ac0afc15f19a93ad63d187d286b305bc21c83589d67032406b88069d631a6434b81610a793abe020804305b90c0605f83009d5b08241a182d89d5735bc58f4ea985722da26e1cdc3090d2c96592867e82af083416e40bf817e055a539ca730cfd3a9e55a8e8a9d4b2cdc6e84ea3839e07743f04ea18b9a2f4274fc0d50fc93a7636a88b29d37) (ReplayFast.packedGroup 6 0x65408a4349962a12241d28986853b01040218087011227fc14e83489ee713942344f7182e22b6229fc53f05f53d2615b8f48839b0734113828b052602427b7c1cf03ba006a7b6c0c5019e006a7b5c1cf03ba20427b4c0cb11753d9e06280cf10213d9655a8f3c9ec709ec58a4f618196229a7afc1e903ae006a7aec0cb116d3d6e06588b2964f032c5934f59819622fa7abc0cb11693d5645e84b911653bc616c827f1de13d4e04d8c109ea3146c76e4f499e963d227a7c3a511593d3601c803d091133ce01f8cf29e970b840d682f89e930b8417c827f04293d1e06280cf0ff53d0e0e981e300353cf606284ed819e1f920a2c30502890fb62a583ed09da1df264dc42319353cde01c803d17de217279ac0cb11793cce336868c9e5f06dc1114f25956a3c941604e098cd23822561c0151585305606480d7106514ee29d869a857718fc1068c1505753cb601985969d7f10bc00c8ebe9e5719bc3388018984b13ac6124ae381ea2b8a606c66f18193c9601888048a7714ec0484f238ce214e434f4f118ce637ba1cdc39b03cf079c2cc4189831205ec0484f038ce214e434b4efd97b622f2575c1db15d53b062fe85f517853afe16688069cf30c641aa4e71885e0b3400c87e29c7b23e42fb8b009c63199c34c4e0d86221824290869c9bf317646704cf380ba024264fc53d0d3d31563ee8680982b16fc0174bfd8b8617341d846798d1e373434688c10cf2240a5fdc6670d2d2fe630985770b71280e3338a0297ef142428d8cd097b7142428d8bc2973b17cc2cc48cd8cde23321a6c33d056e0b8215dc20d0576381217ac46b05ea0d3215dc2bb1ce12bce3378af2964b10bc16680190ff12c06166842f0032006a57ec3ff059a00641ba4af38c262b2a56ec5750c852b1e15b8afc9587083c19c4a1b8ce6286a55cc0190f91286e15b86428a2b13d428a449b8082011424d4a1994320242501cadd159527fe020804305bd23ce47988b093df26542e688e293671c5c54249af939a2e544e749ab936e144c45949a793aa144c46049a1817e0bea4cec26b151126660b78e3106ad26162a784cd0a61141e22e8506810b0214791495d810a2fe24a3c0851e0524b60428efc9223021475f4231810a08c2088c085022123ce0428e3c91db02144ff48d3810a383206ec08501b922c60428cf28fa302143e84019810a0062446c08517f9215e0428ac290a702145fb481b810a2c023f6c08515e51f160428ac681230214048476d810a280a393c4f51e8919e628485f71db9005e33982bd17b5003e0428c07002e003c1ff883280c716fc0314607806611fa28bca270b05018e2b88c9f005e018a28acf431781141e25189ee8a0b140c257c46311d910b63048df8883f19b434843f7937a22f428c89e487eb27840cb899287db152c202854c869b26fc45f85170a0e358a17ac5190a0a1454625429d856e0b72117cb95157218720cfc22f053a08b20c0c6af0ed902164588ec1010a234a047c64d102e288c4f5408d874a120a042c41f11e6023c2168947033e0d3404284af07ea02341fb83ed03020c146258c4d05ea0ac417b82ff0ce60d2a0c0c42d128e06044d5819f1222192440b8a23010a0fd41fb83ed06aa0c4418989b3189a181c736441f885a251c25781811356067c488864910261e9c4068a3f102e288c4ae8853083e0c2472086870c4e0d74729868106320c6c202809f0cbe2a22216c085085a0ac442689b2885f034c625442d895e06044d58649101a28fc10c83f507ee0fb44968661189619fc27580d5133230b439389a0833f10bc2168f2d033e251c3f6863b069a12bc33d83f507ee0fb433c8333189632cc16c80d3034a1f120cfc4af10ae1fb425783ed060a067a3f6c34d010a12bc1fa83f707da206c4a3888d060a0c246258c4d11e60ac43f6488d9036251c0c089ab085a10bc324881714460d54188869f1365206e40d84af10af3cbc0c08a111355206e1a68085095e2cec496830711e63cd465947ed85ea0bfa393c187019602ca1a6c3f507ee0fb4166408587ee0fd41f68c4b01960fd404680850e4d0a7e35582d2810b0b8c44683ed053e02140cfc607136502161fa83f707da312c0cf82b105f2086442b808f011a02146f780d3025e206c14d8364833f0ac417c83f507ee0fb46258def128e0d3440987a7101a28fc40b872d144608cc257895d10a6107c1fa808d02560bd447983091ca6095431386870d0236d40cf84070cbe1e0217ac857011a021479e429f830226ac10c808f010a0c4417a87ed128e0a7c3ae84af07ea0fdc1f68e4111e6312c0928f35026209823f6c32d13650ca619482fa895f26bc2578667136512be73c89b2885713ac600442989d6286a1a6c1811e550d1e3628056859b031c625418187ea0fdc1f68c4b0caa0b341a380cb0ca606044d082cd128e10b4217888d069a17044d98c3f1d7a24b435389ae869b06044d0834d01aa130a1a6c2cd128e10b42178655095a12c44c2888d199e0c4434e89b2830310a42168af7133a10ac0c0888d069a261425d81350aa90d361a68163173910ae57b899d085210b43f6855b097612cc25f8985133222341a684eb058206dc50b8f1118010d3610c842b011e10bc31f82af056624441098edf134d0b3610c83f5011e02141fb83ed1e660b346258187095e031c1b1829b1e6a)) (q (ReplayFast.packedGroup 6 0x17dc817506da0b62352835c8b511463b7c45d4e0b9c16257a676c6bd0e3633b40844bb183822ec2834c9bd01aa22f2833c5a50ad61aa282fd05f137d41962b485a092d3039c4b450178ae216ec02a822103da405a831c0d5114125a6518879b12d1418602a8cdaa0bf035445f496992d2282282ec2b11fa93a163038e849f13035406480d71f113b0e0648ec2a0b7035444f505981aa22ea82bc0d5116d41560ec905385820acc36a505195d21b52827c2b7182e3c0475f4eed8ac63bb45a54b7783821d543ab8759156e2ebc3d3858904460ef4313403d96ee087201dc03d00761692387c70f0fe11d2e253874a93ff0b6c1608ab513fe03e4826c0311065412e33682b105f23a4482582c1156a27fc01880bb07f5412e5038ded05bd412646f9047956a31fa792c8bd018e3c92822c0ef11b93dce0e08b988187030c7b95001885e00644194f9b9e5a25b27c0cccf1219135e22984d695d716fc5754bab9f0225e25aac45116a928062108a00806f05c45d5401f806e007a7a5c66715090a76157829c87db0bc41f64a01806e28026ddc2b1200130462108c10803f025400f42b985723d2a2f1c3731b75085e33185e283c3078410b40b3843202ca09bc2af026d073600981cc95870ae45614f418ae23e6a64dc03d19350cee15b833a9e170ae47854b678aea2d9a13fc27f1e811836157860c9f03032c7c04aeb8ae22baa7c2cf85118903d606580f4988300dc01d8221106903d615b866d1d220be406289ff166e033c0d383f9025603d46205043951e0b42820c047021140fe6938d251a7540f606d8beea07705ac56c5039819637ac45047a98c561ea281bd007126d3d4e01b8f529eb33d6444d4f899f12228263ecc7d115940d62ca896d0bfa17d421747c78b92077c3e34f699ed2225a819c2a51ddd2f862f3857c976b11445bf878f074a1e6c5f08bb49fd305947f450318e1607fa817c6030bd20ac417f80bb02b140b62fc8c58a05319b4811902895730b342178ab8a057282445a4f7d91de251c7be45ff92f217fc81590278d1e409c346502b8cd219ac62545ff8a1e17fc3495021a0420d52813c5f7204d40a6346868f1b9a17cc813c501189540967c384a91531408e2898faa8ef3337c3bc4b6188a22d82803d00711f9408666d875698fb031c63e501f818e2ba480ec0d30ff11a8e0b286a29ad335d46b44d779aee22fa7e7cfcf1201406e3188700a0331d643d38757175e1d5455b81c10c3e182467e4cdb8dd22ebc66d5017994a16ca80ac8291046209438d87930f4e0884809d00f0c4d3f467e888faa0230db41b98582a01f00dc58e8a00a01b0154110500b8882188a804c4f108a62dea500c04f00aa2802651cca3113d275e4eb8ab11a25401e5748d12a00b0ac46584a439faa290a801c8cf1486236a79acf3511312ed651a8563192a2ed452b50018cda29bc0ac84e505fd385e70b84869fff34243e44ffd83c6074c4024ffb870635bc2c44ff989f21df27fbc45101193fd627886829fe729bc59b80bd00620de27f8c89f03ba1f927bcc1df1ef13fbe7f781d9039e07743ed4fef9186078c0e987de9fdb0e0c4e64feb9f8a23627f4c16b0da509967e08932826f32cc53882d9006202e40d2801a810b04dc2848085128e09141324fe78dd22e227f2c64b102e1af45c44fe391ca3f8645180c715d232827efcdbf115d3f2e18483051f953f760db8b369fb739bc45f4ef98582031c01881d31df13bde0188ef69fab0c246e882c11a1600c47ea4fd9895a19527ebc0bb1cd93f566f58ab51b113a4e47d8ae91d253f4e5748fba9fa32ba47634fc790f20c247e38dd09f9b3f3447f4fcf95d235de0638d769f9b3f2445e4fcb917a23fc49c8fc995d231fa7e3c87d15d235126cbcab51b2d3ebe28d8fae9dc33b841ad4fc5956a36623d4c7a917793f0e0b5852a9f832ba46cc4fbf818e0ce214ec0bb05393ef66148ca0853b32cc14e8031034e20ca76dc16f191a1ba476d4fbb9152031c069836a9a17227c4618ae9018e342a5d5c43f17560d6a7dcc0d30ea117be2f78dec9f6f2a3c380401f803e38aa7dac2b105f1281e1578a069f6716243e9879708ed29ee53d8356895f14242574cbf817232fc5d34fb1956a35127d7c5f90d213eb650b89429f5719b43474fa9886e350a7d3c04902193e963478dcd1f493c262848f089f4b301c28e44f389e610dc2a74fa38a36142475f4fa18ae616527cfc51b0bfe1a427cec6af0f712e762b98b9c9f3716fc2cb4f99818a20227cbc0cb11413e564568dfb11693e4e0678f9181961f9253bc52114ed08060cd82009f1f2ad47b34f47956a3d1a7c6c0c50fc92c1e5838b8a9f0b2ad47c246ef874a1bba0acc2f902b20bfa7c5c901060a239a72fc2a90d550efe1c18e5f077d05660ac812a9f13074c3f24f87815225c2589c1f916253e1606280cf100501be040806e8b0f070c2c34f8383ae07a44024b179a92015a56dc273059d14fe3a58adb162e190429f4aed8b7a15c45764f3b82d23cea01cc03900760b527c0c0c5019e30f43f249718b7625c20c0c181075137262da85b1034a3722608c09f18213dfe2c8868c94df0ac45374f7d8bee0b3421787c88a2f1e54314851692e315c46e585b5001a06944b845878716161a7bdc8fb070623ba7bcc1e903ae1f7a3bac77510253dde50f8b7e9eeb) (ReplayFast.packedGroup 6 0x1e3c3cc80b70d7a3e9c35241a3856237bc17c830904922e6a036c07106120c440d1867300da21dc4ea890311821db4120812f05ed068e0388309062207241888071069e04040d18557053a228a2abcdef05620c24080874f05620bec2ab8481017e366a2abc2b10aae0be21f4c6091681068e188807106a2068c0738b5d01ce11446f985211999068e18481a2864b14d4652869e80e30c44192816302de01c403683e902d6059417187250e522ccc13a8b409b7b040c6764d9b9bde239415c8b9b81a61f6a5a0c64b0fbb204c3d3861e8ebf0ac46f7874f98521cae6508c1f0ad9155e15888f911ee239429a869f179e0b62032c557015e129c0324729907220c46148def1f711c961f483250632192c4068a3f1fea287c40b86bd02d60594847470585623c0417c823304a214d434f85ed17d20064200864f102e20343968a1f147e34bc7fa8e530f0a1b3c012440792ce217454443e9864a05bc0b182b106220d3c080807100da0bec14e83e911ca02ec7de43e986220c940b1816f00e201b40e4832502c605bc038806d062211ac0d18481071e0fa418c816b02ca37cc2908c350f4a1ce47fa86810d0e18b432e84f9168a3f4c544438f8562188c450429d85620be417d82c3026e0a7457f826d817e29c2036c6730cea19dc4ea890311823b74574851100da04e405d8d9a8347068c0e4c903118230a46f78d9a8347425461481a3116a37bc80e41a398522bfc6cc4071864a05bc0b581650392068c203831102021204158872b05f602fc5cd82e308d609443828b3304da09c4228838f1fea394c34384f90efa01c43d887250e5214b43cd8baf1e2612121c7c4511052208c35e872d0f26095412981c1037e06e41c786cd89f2102c237438f80ce1b343b286a901c22aac1c781088e0b0ac4382440786221cac171908b080e2cca395c2b10ce6248446082d9018e32cc01881a50fc1101e13682750622425c3ee8ff51ca6421c3a741a383920944192816f02d6059415882e3062211ac18c81a309020fa42038705906221d4311c6731e0237bc34c82f908d22fa40d98642880f3fd407382fd00fa1b443da87210d9214b461a87a50e721cb472986810d0e18b427c82d3004a07c411f41a3a1161b4435c86d30d92068c32d86730cea19dc4bf8edd08021a0440e88290e5a1c6c012823305ee045c05b8c028347422c158909705f60be408b82331bae0a9c0dc81f104a61c9439581a3104a2d020e4c32502de05ac0b282e3062204048508dbd039212043118b330e0a3fd47299087080e22a44848b9b1bde41ea203c26d080d1d3e3c286cf004a2aa43fa861e8e0b20943d3874c8c4742841588035106220f441a8def1d5215b6069883283930c4485082b105c6422c84b8b3305f609b408b81c91fea394c843840796421b240128aa90fea1d32012c25504a6009403341c984da09d440e882910462094413872d0f261f3c3d3825504a6188c012840700ce1b3436486cb0e0a1d7c3c4852f0e9e135c7668b21039219742b686fc9b7b0c940b7816b02ca0c4418c8ff907d23fd47299087213e1e946de879c87d3120418c816f02d6059440e879b186a3cdc17e87b50a5a0f7c1f4831902d6207441488230f361af43c9903f18693fe6850816f02d6059484586a31ff23fa2850c67311c6402e76c88c09ff3422c158909705f60be408b82331bae3fe4001882910461cb43c982551c5613e420584769baf375c7fccff51ca63fe43434dd7903a20a405b872d0d5209540128252979f17b46f6474f80e609d48054325979e040456c835d0ea61d543cd8aa9147e3fd472983251bae1a0432d874f0902427c038c2b105c60c4417d82f9017e08cc5cd825504a61e140128070a13f0c6c61a80e70a5a2fbc3d8836f0ef9425e4b5909712fd1d3e1ae875515520ac418882f904660954129802505c6427c09b90a10f0a01c6367874f00e2019a850c97715ee259a84fc35d0eaa2aa418887570dd20c6418d909e983b274460e89c6a13f0ac417c823304aa007c086432589f23752038c07300e20c925cdca7112110a7614e8920826f04dc48b47b98d621ee45cd509d9b2e236284ac8f915fe23da7ffd08d1a152f3e1588311179e09a418c835d0eaa1d5c55b8a3f0dd22b648468d0b1f9a19f45b6909514e232cc16c8137017200c40d28fff0429425684e88e4979f42540a48bcea13b3f840db81e516863f425e7cbcf020d3f866598fe0a13719f43de8cc6a1333fd472990871511425e57f896689af197c27884d6a12b42348488d0aa12740246998a88a1232d4c1ae87550eae287c51f86e91fea423e72990871a7542366f58ab51b4f362406988a096a7353c5a98da6a11721d4430885d211319cc57f508789f21a1a7fac65f1fe9177e12b82550372177c11f4e659cca0d2a838c67520e13e2e05d80d8960b3e2c1848b04a10b058c5b64fc79f8e226a7f8c0c5156a032c4528ff1166d420e0088009100d2de61578b78974b2e9440541fb859e0b440fe81fb177542060d28cd6a0ff167c16a4fbfa09222f265fc2af1f7d2bf600a8cbe8c0f181c23f839115f941f61d68e3aa0f70cec07e50799b4e2a22664ccb3055e342466b8cc920ef0abc66b808b050a33545384e0b80aa382a4ccc439133141d623d868ea0e722cc06980c7156a2042838c5e905fd382e1818e0aa0df))) (q (q (ReplayFast.packedGroup 6 0x22f4013849115fe27446da87570dd2243446f8cb7132205bc3ad87c3175e1d5450f8d0315fe12444e882af05c207b423283fd0a723c8c2318b0d1bc9119646f84f3135211944ec89a1044223fc0278f9f178617646808d3a88cb3ebc7358bc30d2215cc275864308ca3e0c500cb73173926860e0821c921b0abc792483d804e38c434d85391d1a1a342f28cd0855706e40f982aa81f3003c189806d139203e448f44af917e14444e940f9855e01b41888a7105b203e425747dd94e2036c3decdb51fce1d5a257cef7196509b64e48aff13a5065e29c84ae801f01b43918311001e24c449c8aff1ab624ca007c06d062204040cb800f139209b4748400f856201b43918311001e01b418882b105f229c465980f90062069c4044197856201b43918311032e272417c8e311d1a1a3c2f68c071649065e158806d0e460c4400787bd00da1c8c03689d302de247c18d831912f626b443882b10622040417c82fb022e299c3ee8fdb04fe238465b8b53132636d435c81970ea61d5c3b589e1146a02dc37483a703f23e9c83347dd95b227923dec06d0e460c443ee82b113923734346868f05f217a43de47dd862201b43918afe801f0be434d86991b9a1a3c29c85ed0032003a3dec50116491c8e333867312751b3615b81010d07268416d4325884a0c922abc1411e3910ee0a4814d1ec5101e32f865d20f105164cd840680db0c4403681450c76196c2ab893d062a0c5c189892108761f744f3443b927a0c1421d82d903da24f4182897f10ee26c443a86cc8aaf1a0c0a2865b0aae1c8a3c9c16315b11c8e0368dd1028a196c391827518a91c8e03689251256210470788170f26288c0a0835c81f712a407d46f59d5a17aa351c97d03823b9c3ea468380da24e418983110e461bd40a283110d0601b449c8317062a0c1432d85410d4620f453880db0caa12ec4868a010cde19c432d863b085e3cac16687b70f7928062008a0119be20a43404a0194022b52486c8d7119e400c2288a8111ba0e947648486907b0c44036814512720c5418b86830dea1504182865b0c7626a43de88de8ebf3b0447f46a380da24e40a28af712ee21b44d486f511be19c43378bc30802196c2a08315060a1a044148a2306ba1a8c3858313062e1d7a37ac1450c760c44341806d12720c1475482db01b61bd46cc867d0dce2e2237ac3110d06051431d82db0dea3ab408085eb8bd614dc66a46f586221a0c7548af719ed1a0e03689390626247437a81450cde0c4c3388cd1080220f4484890f062e0c54182865b0c76150434188c5121a05ac5218ff51ca62a22521c3150d461c2c1898317060a1d7e3af88290e36315456a90150c16353440c490d918a243c84846838432397432989190b9a290c486414580da1a0c0a2893d062a0c5c3eec64b127a0c144bf89b110ea1e4a0a2c6831af205122abc30514210c962118e23133505160368311028a24cc2ab8e0e828b01b4192814504ea1f74707482781b60b6a192c683028235420a2c06d125621040a282af0622307c16186831666024c70788130f4e0c94498869b0a4214dc7b1809101b6373a0a2c683104e29741898145122d2976413868300da0c44499864b0aaf20543e18557151927e6218864508d60404262893108a2039c5ee89f902160df41db83a3008e0f4c49448278d06209c325880b0f363cdc52e83050cc20c5418b83131a36243c3c94a5d8d06209c325880b0f363cdc40b86bd00da24ac492890512620c6418d80e70f260d4408348278d060c4429a87b987d21a7a3c9c817101a288c51f8ff51ca6421c83c468380da0c4449c8315062e0c4c52e89e7127219841828a93087727540b784f50d0629e441188270f261f0c21d8bc9139510ee4ea84f5136221d42408fd9132a10ec3dc4a9392420abc4f382d903da25fc43b89b110ea24e433083050d9b19ec54989cb08a2230477c86cd12052a4e2a089b11b8e2a4c80a86809527238c4f785c91486277252ec06d14ba24e2391c723026d29fe655869e892329c434d84910ca929761888a5c8deb1984182891702de13d437a4a5d8d321824330830518a91ef6340882910461e4c56a900f19d91d7e5a9900915111b363408a7f0cc20c1434088230f2620a4396816b1fd21b2c3af82550d9a00923afc6610472424a394c481194a3072036c31100da22bc394899f136219cc42a83e507c60f7403d807900ea0ac46f7875f1a7230a42b6475f82de1094184909a8e5326c4339846b15fe22bc33982b10e52188a3a7c42708422b9a394cc291b7d1c9613d8e2280e3138c549406d80e20c240368673048f240c46081c995d23672036c07106120c4403681c883473f840f18f8a80db0ac4188807100da0bec05d830911420c4461487e503c63a92036c31103461d7c038831100da0d44123864b102a1f0c66385578a421a6a14ec0d318021fe2123c2b1062201c417d82c305f2068c1208247185237bc036830906a2423413f8fff02020b0c53384f501a63f2414e855714ba1fe22abc0d3200a3a4c2ab87c919ca316a2abc1970c310a7627a869f0a422a34124cdb70f79068e158831100e20be418481a311ca09240d38cb2849337bc5cd41a385620c4403882fb024637bc08b82f900da0c241a883190636068c5cd8839002606640d9809101261b4c475883905623ffc321844f1782) (ReplayFast.packedGroup 6 0x14ae3a98354892b198421dc681001e2d1a036c06d07db0b944f2406d80da003c5dc843a80db003c036867307d901b6036800f07db347449c406d80da003c1f68d1d13c90fb600783ed0877347448e43ed801e3474007886f135225dc436881b01263f341aa87530eaa28c45548a3f1fea421c72986810f0a18b436782d1059e0094173c0e313390b960078d1c857305bc07cc4f51ba60d5a036c06d001e347445e406d801e01b448f8915123a3ca441f890f05620bec0918def05f2245c29a869f050602440498ca104861c14472406d85620bec0918def05f2003c0368c2901a63474402406d801e0d5400787530eaa1d5c3ad8a31155228fc53687c30c9627944d4897711fe421c7fa8e530efa1e143d886cf00da13d45468b0f0a62047c168406d90de08cc60e82830122024c012402193ca19f44e8400f80421204036800f118227a4013831101f227a40138877062211ac4908313127a37bc74882b101860be453781b301a60dea0d8c2af018e3a8c16040f985860abc65982d9018e06943954021801e01b44f4802708d60c4415c8021127a0d4407c82af13960b9c4f386550ca629c424682d90c8616ac0d882e50b162f821a8c3030cf10b9e00782b91ab62752172c00f00da27a4013868c8573003c036826d93d2398c46041278c9a282c76640f9801e2484189893d00da27a4013831108d603e4010c2b11d223e940938dcd00421a3207cc00f12420c4c49e806d13d2408c4604021984e3b72007c2b905620abc52182b9055e0ac407c80271cc60084007831112720c4c24a402192660c4c48b400f801e0d44010864b102a1f0c27982f10902202c3cd8f3710261e9c21d845104da0b9c17283151a36295c58d86d31a6a0fb2136c9050042003c32588130f4e20543e188170d7a202c3cd80f91cc612040138351062209b461a852b0a8627e21face911e02048c1fa46f589d61f742f7c43f0a9d17ae486868e8a5718942a684e98c1230ba010c02105720ac41578a42857303e41888b52804303e4010831305720acc15a82af194112562958e308573009c1888ae682bf31fc0e980850d223444274894680430c4407c815f00420b0c15c8939126624ac420864f10261e9c58d84950e9a2cca24acd5312710ae601082af062203e40af802708d63c0419d82b907eb1bd464f42b9801e008407c802706a20c4415c430f8fee187a15ccf11055e0b0c39582b9055e3c44161872b020e0fd453f86ea8573036c15c40218622003c07c815f06a209b4498890512660c6418d8d55120a24e432588150f8613cc40987a7101a2adc50f88170d7a24ac49280271aae2d740868d0103322c6c5dd8d3b061e00846828d170aea24d2187c92b124a2eec69d80210bb234143dc8faf126909b607c8311004e0ac4573415f804e2bfc73188b481f3003c036849502be003c136806d117e01b42408351062211ac080830f055e03e46b08b0481f30abc17c82fb01f202fc06182e10bde286a187c06d13ca192c40b86bd14a6247a136c15f090201b4007831108d60c3c136893b117e0ac417c8f1105f63c0407c84690246190c29e81b31d290c3e240806d062204042a0830f0bd6247a0afc06d001e057c24ac63b0ce62c14232cd61117d0fd617c82b903661254321415f82be0c441f4869882bf003c036815f0e4609b662f8313123d057e03689e513920c44080826d117e0c440af82af1966302c6bb415f8622247c189893b05620be47888e6f05f6238413f8a6701f224040af89db15662aec1fa415f81a62ac4404400f801e1194188815f055e2d4e0138b0d8d321a3c26e8a939b9a2a4c34643ed99c20fb2573c6990d1e37343468509152717943dc46f585623a4417c8f01018617b41418a6f036609347cf87b882bf057c01383110d361a6429086f514f3039c7b146f5804e1bd252ec5ed05061862521c8a3062622923eec86d12ee13ac5ed8df90a95057e3ee8101062212040af483d8fee1882413c68f0d1a17945ed47dd804e0c4434d86990fba24e418986f48fbb0ac474882f909c637342f687b987fe20f237ac8a30a571a3c34685e517ed1196007831108ca1bd4325880d08761f747b18d5b207614840368871062214ac39187b88a5701b418a8a1f0a551f7615788268f7b06c400a8eb88deb01b448f80e706360c6443886f50a82192c40b880d1ec61af450f8fc3020d1bd6036891f01ce3f944e9446580da003c24089e508ca1ef433986710cde358c37a83110fb91bd6036831109020abc16c81ed14e2036c235810113a6195425d8993117e144437a88e100aa088438c8b591e7e042a37aca71055e1bd23dec06d13ca0c4453880db02021ef42f5c2af05b229c44e9869b0d32194c6fa85370b5e17ac686446580da247c187c06d062624ec158872309020c4423588bf0c4603e60698df0801f003c189831101f20c3c48a810102bf009c538815f0d350c3e07c800f0622009c57f8313062e0c54171806d08d604042328a43055e307c56c816302de334c4b588610c96267c7f4880b102e20344ff873b0e36287c55b88d91a2213ac6438a5d11f229e44e6830f0d4a06ec6c08d1494f3079406380850ad9297664386f116ca1a9411b8c2b08e113a629c846309d1290e0138aff1ab6245a486caff1b9a137428e44e9825e13a241ec2cd20011196013883d0922)) (q (ReplayFast.packedGroup 6 0x17dc30f86e30f72132c7e4810702be2fcc4e34705810a31fa379c2af004e1a3c3468dcd161a13ac28483450f722a4c2f386970c86148429e848b0caa1ea44e8435988760d622f0d01b19b90d6601080270d1e1a346e684eb0a121c14379874d06b217843d68e3d02de36d42d5c7590eb61e9c3e1861f0c1216aa3d6c57f004e094430185e51c621a5c0b085210a7a1eb463d87a9122e2acc4e747ad93161ea60b78a7d1b691786275802711b2310c0b785e50bc236d21acc00f06b232dc7b98e3c86b30d6446c474d801e365c3298e15156a034c06385cd1d7a1f2429089988de7009c347850909d63734346800f0e7a1d344e68e7102de1794379474d804e1a3c2848dcd0d1a17cc5fb87b91602006421782cd18860dfc0b78cb7177e1f245b78b248e7b397455a8ec48e0b009c34784eb001e2744413816f0de70d5c2f0c75b0f8616ae5c0854a887700840078e6305ca22f40728655097622b42d5843b113d16ae32a84bb115a397470a88b90de622ea072c0271cc60d4c23588a301ca227c13788b91ee62acc4568d0911750d4e4508e8d204d09be44f810116e216ac81288ad01f641aa072ce5d1c2a2bdc75088b9117622d45e288ac80db014402581fa8043003c080802100da22fc13782af092a358449d89010bc21c144e9816f06a61d5c374810d00aa264c0728c7b158635da072c00f02de0d4c3ab86e9021a01544c987590f4e1d5455b8a1f12f621c44f0897d13b62dbc4e480e50e5705bc0078ee081cb0394394cd0115151c1600786550976264c02a8cdb17591bce5ca86cf948a0d52137c06d117e25ec4d688710042003c48f826f13a605bc2f08ccf06ae264c3a9875714621e6c51a86e9175e3e9c33e86cd93c217040828c79139104160738a0913e60b540828e5e8cfb003c0fc8b4b1e7227f433e82a9054e038c307804f1ab919f651483528bc301b42efcfdb11c109be48f800f1cde238407c893b054a090c4e480e7177e32f450481630a421cc439b8a1f16b231dc4c98bd108561bca121c8e1123e11ac0808dc70a6a03ec1d185ab13b61b344f08c7b0b5a264c781869700aa0e0c31c866f17a6358c06d85110bc2058c61c40f9923e39bc470846b02020fb44e480f917a22dc42e089db13c22acc7e740f9923e039c22888e108d6264c76f805513c2409471a406d8042003c121826f00da177c45b8cd301f1177e036800f0caa12ec21d88ac80db1914007806d092a24e433087ad1afa29045b14495855e3abc339833d05f237bc65981a70ad91246339833d092101b61578eaf0c8a11ac57b806d092914c600783548877015481042e7a0ee0852036c33d00d909be121800f05ce09bc4548831115e228c07383550ea61d543ab8a31147e1ba450482d51ca6421c7fa82a9054e07d43bf877d0d523fa47d3426f85ce1204121800f08d610ec484890f06aa1d543ab8759155228fc5d787a71fea394c84383eb16421fbc36485310b36177c41f82b11fc60944311861f10361844049826f004914c68438ff5121e24247298b210d920fac390848108d6246c29885df9c021a02298c83f05c60ac47f1825116ca188c30f881b0c1e024c03385de85cf0084235810105ce22d429888a30c8a0fb45dc893885cf090c01082e70d9e003c38289170cfa0d52382c00f1bb225ac4cf870506aa166c3aa87570eb228fc5d787730f4e394c8438ff50efe1dac1d5872918f6262a394c055202e3fb41e0470592d6267c43089cf06aa07e43a987550eae28c451f8baf1696394c8438ff51a920aa41538a1c8d9f37644e142e78042003c23586cf122a0d543a9875514622aa451f90871fea284c4b3899b1ca62c84364885f10ba0484158901f0c4623dc40d80930d02009431682cf05ce0b42367c0210c8a11ac08083ed09291b365a58d591931178663883c08b572dc481283b0848700840078243113e16ac2f084810d9e22dc3d6865b0cc2048419e86cc8d9f385445d82af1d42397445688b9176a198451b812103da1ad619e82d88bc3003c45a8f9515ee22dc66984f514f62ea22d5c243001e228c39185aa8647198419145ab848622d42f085319bb222da121c021020214c42d5848104860abc65980c7197e06dc7bc80d3034a20cc3f187df0cb6083475590448b57003c2d58af705723faa298c0210a621b3a191c45101ce0a941688cbd1dde1cc42128373064514c6322800f0e5224e43308705118a0a9435a85308e0b114470a8653156a034c2e48705018e1f9c40187e30546158c7774729801e0ac438288c50e470d543a98755146228fc71f8a088e0b38543298ab501a617242e680c705821f9c40187e30f9206dc16246cf8b56003c2f082b9213919f633e87548bc32bdc01045ab9d36235a1f6c67315fe371c254853501f60d0419f8697008a16b450c402187da0b940104243855e3aba036c2af0ce622ac6f78623048615b2010c06d117a11ac08080210b5612042f08495892a24e22f0d04904320abc33988ab067a3f2417d80bf01860b847a48a1b0aee37b2010c00f13a205bc1ab80210ea916ae4e3806d001e15041aa87550eb228fc3d385ab142624e22d5c673067a1ca2036c06d07d914ae33186650f510c8e39e8a1f05de0bb426a81470bc214b419187b080db003c68e806d123a10ee007843b0c5a2824518852a8a8719cc34d4531801e) (q (ReplayFast.packedGroup 6 0x22d20afc2b10d1a1a3c7468b710a0240bc2fb87b881cb31ec0af851d09b23af2016c0f9004e00dc1588b0d01621a343478e8d048611ac1a78101005a039428e84c309b2136c328869714de162c2d485d281cb03e4013803705622c3419e80e4805b0cf419f82b10d1a1a3c746848102be064c28e83fd09b2137c68b82ff06b206cc40d824d04ba096c224802c82bf16b43d440b181f2009c010868f0a123c8434684eb1d1a003c0588939060638f40b785ab06b502c607c80270d1e14243468e8d05621ee40999070806f22f412188df12ee26a443680f9004e0084007846b1cc627440b7835b0ea61d543ab87590eb628c43cd8ab70dd22ebc3d387c31f4e13cc01b89c7020a2474157815f12720c0c47f8b1b032e13ac3828bdb0dea152c0db8ffd0bb2148c10e80b103dd065e695874d13b1057e157833d07e900de07c80210cf6009c121846b020200dc49c830302be23fa01bcfcd01f2065c1588e6313a205bc12188df004e003c1ad87570dd23e9c3ad87c30eb21e9c5d78755156e287c3a98a31199e264417287b905e213ac01b854b0a420fb445585ed187d0fb646f89a9123a1f0423842f1856225dc4d4886f083e33e42f48c2713b222ac40d891d01261782172cfaf13b225f44d08cdd13be07b430f85611a0d090e07c81a3004211ac080824305ca0bc432985ff0fb10bc6701802708d604046f5868d0d1e3a3472e86550c06130c2f28f1685cb009c010868d1d1a0b944bc85f71c2a312c29c8ebc85cb009c346868f1d1a11ac55a8e151cba0ac457b8be11a2e1472121c1a31c0603e4013868f0a123c8434684eb1d1a090c1288aa50bee38f47be8e7102de2ea41c189450f7d090e07c8021004e068c79080d3156a090c6c483031271090e0698ab50e7a365c15882c1018e1f240db8b068347411c45e40f9804211ac08080f918be32cc49c8ac7006202e424a80d881f3068c4f2800f123e03e449c82a5117e3f6c4708243139211440738a09197a1cd439b8a310a421e345ac875318ee264c6378b711a12276c4f08eed1626196c57a424391c2247c007824313a605bc6678a33132631ec4f040f9923e25ec4d6800f01f2274c0b78fdb11c2333c53089930ea61d5c518879b146a1ba45d78fa70d9a09be0fc8a331e7227ec11082a7009e384a07cc0f9117d068e010846b02020c2418289390ce60ac413782c3092a0cf445081a305f509be1378021060a24e415888030612342c7f183ed001e3f040b784f5006e29843a987550eae1d6c5188a1f0dd21f0c7d382f105c90fb60108309001e2c0c478816f09ea00dc53087530eaa1d5c5188a1f0dd23e9c172c7c1178109be0108305127204047e5826f0562200c3398309001e11ac7f183ed1a162dc46848fd1200e0b944548831115e22d43d880e70a423ce434b8cab0e690b96010830512720ac41848fcb16e23f444018d0b1a12401c25d800f018e034c1728ae9203e3eec6df875101ce1ec479c8ee10a421cc40b18559071f13ac6db42e580420c1449c830908d623dc41c88eb071e23c43ed87b1067e0d0400985210eda2fd4048426f85ca09bc007885d0e5614c47c089168e57242445b453180420c24395882684df00841588803060a0c242358fe31a1614c445a88ad04de11440738055121914c67f18d0b0a6211ac57480d3018e407c3e4845101ce3b7c02a90371f0e24364938fd08a6311ac47b88ef0a6211440738055206e3e1c7bd8dc485cb0084184800f08d604041f6885d104e3f0448482e51f0124260078ccf11590b9657480d305c9217682e8020904f00840078b03199e23ba401c2191fa91cae57480d31f820b961728c6a8a6323dc4778edf11850ebe073872a85cb13d40b7800f1db62db437286e70dd228c450f87bf178211dc17883850f810ae6326880d143e2adc766402185ca0082136c1c912050086010826d13aa0ebc4718cb7132a05bc00783570eaa2adc4f3887702020ae44f480270a6219f446086cf855e031c6598cbf034a413233ec2af11c62dbc63d89dd13c625f44818c3d0582078c57e87e08a63008415c89e9004e09b44ea83af11c632dc4ca816f001e0d5c3ab86e91f4e2ebc3a98a350f3628c44f3897f136221d408089210cfa04144f189cb195a17041d684ad13ba406448188c120fa18f46578dc91b9617dc042869085730084007826d057227521d7c021201509b6010826d00420ebc47188271396279c4bf89b1001e04041aa87530eaa1d5c51f86e9175e3fd48438e530efa14c4490906119922652298c7691462003c073896910063ce41d443af8042279c41389cb0d9e385475089e3132a0e941d78b9513b90ebe01089e702021f1c0ef85c903da14c43a98755146a287c1d785a4900726c443a805510060882413c02115ee279a401c1f51fd22db23eec92713b91ec60738451001e30d465e8ccd0f4a1e7415482a70e72287c68c82d503fa3fa23d6c3830b0618a43408b111d991b3e00786ce85bb0abc53882dd068632e22d6c53501f6371c2d68bfa8f5314d475d8afe8de7113c24f43cb893e0f2c1d8443b894e308a1acc0110012004c51283fe804310ec1ac800f19a628b445e8021004e11ac32983570eb61f0c45b868f1b9a13ac28e8ba909b222b42e08ebc86b30b94010843b0de60d620f7c1ef14391d367cf821910da25dc33d81010d22) (ReplayFast.packedGroup 6 0x13843d5855d098e1d941da8d84806f00040e48001005a003c01b80659456275201bc001000627a4578802d056226c4007834f0a82144c3258817101a204c511871b143e1e9c1ad8d2902c6059401b88e30582189c30f81b71e5e3144807403792420ac44bf887501a6031c6ce80e51d4627747d78cf90aea00647808f0900de3992001c00100060082016c00110ee003c08089e7005a009c76c8f2111c627540b78ccf06b626543aa8ab7006e19f43674037800227540b788e3001e0d6c3ab86e91f4e2ebc3a98a350f3628c4667899512fe26c4080892104de04144f189cb0b820eb4256907d0a7e18f45338dcb105632ba016c001004227a4001c30904d900060108003006e000401685ff19a60192034cab501a6362201bc0030002008473180b102de24cc1818d7c800700040138003056e0cf4586402b856e0bec4ff80bf2095000e000802d001e000c058816502d605bc66988a3205222e441888a901c9000e000802d001e02c40b2816b02de009c73189171dfe000c430896b01ca27347d78cf91601000e431851b02662c02000c021000218ec3398b0508ca000433981b2800300840008003117e001e18288a48007000445f802d001e000c0038cd31495001e2a0802d0042192c40b82b1067a0c244508deb113e003c5258dbd144634a440987a7101a287c45788a919da2d6c0038db70b02189c27c84f11afd001e0b29012800700b4010864b102e288c18488a1001e001c0018cd306b5001e451864b102e1c6c511880b1462203445788a9001e227c8028d29117236bc07c82a906b605943558f148007228c058816b02ca00b4325880d147e287c40b86bd101628c4457883111520b8c007800305aa0b44084862d0c6218cc15482a71b2211c423984f1004628748218d431fd209ac37e4003804205ac0b283091142076410c8541005a192c40987a7101a202c5188815106222a4007846b01b6039c08188b50a6a00dc001861f01ca183c45c88bb0e96001a001c02102d6059432588130f4e203450f8815115e20c44548309001e3fa436886cb0e061e1c001862701ca2c7422081c700d20e14015403781be05ac0b28ab7106222a40078037143e187c3138db704e62c7427882cf054e350a01bc02101ce22d406f80db02d6059418488a103b2150445788311152003c2358fe905fa2eec3788a8f0f6a047416781fb0a5e135c0cd88bb1a2a1d2c45c80078ae216fc7cd4001839a00b4007824d006e073449d8021032e0b0c582802d001e11ac080820511c2292c0b1864f0002203427585110a06287c6b185d9180200b40078a4b02d6059412889c90a6a193c4068a1f190e205c38d880b146a1cec43889ad08e211dc5de844f0c6618bc2298c33000e2d6c4c984a7092e0e8c1d689e10b4a07dc0f98c8e800f040c6ba8006840b008401b8197140e2c120e6c021060a00dc0168b05032e193c40b86bd039a231c406846b020202c40b1838f016507361578d57040a2b440ae80db208207320cbc037005a003c0d98197049b28ac4e942438c9a28ec5044197806e06cc0cb88e11276247c152802d12f626b423581010c9603e440b880d00921af438d8a1f021a058c00084eb186611da0cbc021006e2c140ec8541036624ec48f82a5005a25ec4d6800f0c96202c40688131462287c3d3817514120b3c16889c901b614d4058816b020614ac126893b054a192c4058a3105a2036c06380d30c9620543bb880d143e20240cb82b30485093629a89930c3e1d2c25389e10932167452c424390e225ec07289db0aea345c496419790120acc1da81970236276c1c183c108e60e8c37941b39ba20082072c64b10261e9c313880d156e287c4058a31024e216c58e80e4826324b42cc40f9801e192c40588171462288c694870081cb359c1c58441059e2a3c3c44037806e00b407282b101a62ba4063864b1066006c1bb8809101a2054020816f09ea287c3e18471053a331c2278b8681cb0084581816f016300b4032c00f149500de15880f9006e2ba406980c706d61edc419802d0042094468582b1001e0104021834d01ca4014160864b10ce06dc4058817101a28c435e8daf1a9e389c3804037804200dc1588243004200dc158846b01a6031c41980650582069c0d580b105fd0196010803701a60ac40638833005a0d3c080853503de1db4032881b08760b0455881b70356190c22780210c96205c406871b143e11cc7bd83091326285c47040658a6a07bc3b6850505f20bec125812302620a643dc8091088a019207cc0f90365090e28885030f7204ce15880d3018e04cc415883281f31504158802d001e09445748a0703b2034c0638fe30ea20dac404856d0c96202c40b880d14621af450f8243203e0a740738a7914122aac27881091a4e03e2121c04101a6031c574837704a214d4282849f093a18f422784a708e621441be83831fa216642fe85f507fd06ce0108037036507be19f82f905061a7a0d9c2b101a6031c55a8832832f11ac1be839f08e615d40afc44f0c8503e615482a700463e7429640e59fc60c2448f40b18186190a01bc0110012004c43983090fb500b601680b101f2009c010868d0d1e3a34007893912f20c0c2fb83531896334c26c835b085a1a5a016c0b101f2009c01b868f1d1a11ac08082b1161a0cf401680e502be22dc05888a3075e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138e0ba8c8d12b61b6c5a844e189ea2b5a26fc36906c60a543e24473857a0c9c5b4446d8fda14ea230c6c70fe103be45d80ef08c1119632f84ef0cfd118e0b380e316b9114e158832d05c91126158888685330cb4844424d896a1952077c0ef13ad04be160863f1f3503be2bf829913be04bc4e786530caa12ec07785d2833b09345c5412f833a27842a0829913be15fc09780ef08923f644f18337080e3af4567853c8893174c329419d889223f414c89df1ed204bc1888465123626944b9886b0a0a278c19686530fda24dc04983070d022074414882314621c6c3e7832b11ba06742e689bb0f5a263a195cb650bc10a6614c8453188a278214cc4eb08a62784323880d143e2adc45d84630a3206dc14c89ba86530ac459b832b167241c4194445389be3da4232891b025e19344068a1f156e114c239846d10b511ce27884f90c9a203450f880b1462141418889a512e621a427086ff05a2159c2b280df143a0e2c23944e1854a1382229c465123622ec097864d101a287c643886b08e211dc22983890716138c46e89e31c5e1fb2271c80b14620c4431982cf101a28fc4d2897310d207c427145058cc2138649b832d13c50f8632a86530982174a13ec2b115c104be2318505025e112447e412f84a20d8c097836101560a6c13e869913c509a63238a0b085906760648ab509c104be1b1812f126e0d840ce871713c106767b480ab10d603bc46e852b0fa223f40ce818711750676183886b012209a40808163139e064406a8d131376066427a83e1033a1b9a295c17711750f86232891b134a25cc7d38c8a825f0f8431d82c100621f9c0d382f7117604bc1b1402b855e03d433682f900563bc2293c36906c60cc44ae4505839e344a27ec3070d01138e1788a1c88cb344c232846303360ccc4f144e181ae1f9a23cc309149904c622f84790261137e82c89ba89af10cc50a40f1855e00540788cc088cb11944a844d3867a03d2232c8bb01aa032c4dd8001112d118e16082b31a25118623080cb112d11864a8800101aa26ea224cc3d1a250de61778a5b0d01003e32488130f4e203451f8e5314221a1c313865f0a8e003a08dc92d023504c631e846102620de221dc71b14460d5410e8223028209c47a94433947e2adc0e08b428303121424180e103010d1e55b8a3f1651065e4aa80d51cd22522074c3470fd501360fc83a50dde065c5f185a70a4e18c42b5856913f60b4c13a80e9009910b65068584883f15c45b5440d9ca6421c7fa877e8817138c35f404d99de2a2436984330d4a01341e1438188b2115c1c08582880f199c347410f821e02e46ed44058cde18521fac64f101e189a1f6c63d0af6181a10dc25708161622100c21b04010d662b181f906b10ebe1578cca873f123c054436b81ce1144405879b090e30d440b86bd14620b4c50481f903ea05346c98c9a853f0a940ba829e86b31e0c39c82d286af056c17d435381ce1e6c4b48e071c1a12221a8cbf9152a303217fc77b0cfd0bc632e867e85cf1d943c5419d943e28fc61d41598562032c06282c1006205640d387e482b30ac41608031018a032c33982ff02b20fc4272819d0fc90b9633982f914ba1a6214ec60b20c90a66238862f0b090a0e15782e719ad09be7b088828497092c17c426d9382000444e414988de1e3c51882cf05a60c440a4869f18c629da135c3f107fa180a12dc4a51c3d09365628b7e840b114458a848301d206020f9c485090603ac64d41cd8cda19ac09641c992aa284c49141c7929e23a40e088c883670c4c6d541b183d2075c1bc41a9960a25544748307124506767958c92833706940d482d8832f0e942d24133855e0b62072c4cd0909019618c8e40804300840018001137e23d418480651ae624ba032c2af0ce60cf434c82d9179e0be2010c003000226fc47a830912c621644cb891300ca26dc5a4892f15b2059407289b50e46192c18c8817101a3fa4511872d147e1c7401040e58ce60c2457f806f86223472032c3091ab5000e03280e50006416c037411d81ce272205fc5f51f41000e032806f0006000408080bf152228bc82a8ec281f3198449c40bf800602fc07c410581ce22d207cc00120aa22fa05fc06500de000c00080bf127203e470c905519a637444518313054a0d5c3a98a31205503e608084a509a62ff46f340bf9bd6000a037c001137e23540328003000207646f58ea5127201bc633891280df19840008313054a01bc4da8a091ad61cc2037c3130cc21204000865515ee01bc340816f148d019600090688007000c44f80bf00ca039600180011166199c83a8654817f000c03280bf000222cc45f88a1061236d43ac87a71ca22cc445640bf800202c64598e19116d01be4db84a51385019600188bc806f0dbc1b68ee312b100b633382b7067a3ebc67c8f011bde4002007c4050f01000e000800f0005008672986870d02101c206825504ae067411f400f8002031c82980d51ed5000e06a88d4800300040108003127a0c144f4802706a1000e00088c1000209b4000802d001e01940008003006e06c4471802d0a82193c40987a70c4e10c430f88170e362d944068a1f001e292c0b5816502c619146ce8b1d00de3dcc6b389a080df06644f485410a2606c44718af112fe21d4235810113ba3ebc67c85751dba132c6a18455190e29bc23984fd08c6) (ReplayFast.packedGroup 6 0x6c03687fb0fc20e4c417819f0b8617242e680ef0c32219c428814910e6033401a8810819b040c437808700fe00fc02084b9019a3dd20a4c6670caa12c47584035870610e42b18539109600d427a87cd19ce08bc316865b0c56197c32e860f0b3e05220cfc08900fe010c01f819e8727004c00480110206000c3f0406d81f620dc081886f00da21442e683918206194c437406d85d601b442f80fb106e004c0048011003610e41c8908310ee0a3c07783a506a70a3c077853906a61fcc313439190ee01b407d8837020621bc1c98e5d10cd01b607d8837020621bc175828f07222144036882f0962112a1c8c10310de01fc022803f0012173425683d8851f040c70a886e80db040c43780fb106e3974433801300220024548881101de2e5429c801300120044081886f10ee02241f9861909362a7415280ef01f620dc72e8867152220441c182eb003610e442588550f961f4c5188777078a01b43f28311051e1a64439865b0f990bae1c882eb10ed0e4607d883710be0e440818e1910dd0e46081886f002600240088811072212ec25f9083058b0004423853901ce2144081886f008600fc4258855006a385472e8aa701de219c41d82c5070607140de8cf517290e46009801100122044081886f1d42196442885c30b9203bc5e28866832b040c4378013002200243fd8391105e1304043807f007e01040ca4391820621bc009800900221f841f983f10a720224043807f008a00fc0208001153e0e4425a83d307ae29d420884430b82217c23f801b0a7a1864073863902de1a7c1888ee081f7004c008800901f614ba1ccc0010ad5065608a8d45032903ee07d84c48727040c4378041007e2b341f880870a7a217c00980090022006c51e881107261a6c1968a9d093a114427a86611e890e4e228865b004e1c9c43940fb820621bc43b83f307e2022407d88510732219c67f8b710b8e0e4c5b786190b2618dc758439981f62144081886f0112021c03f8399049a2a7a1ccc0fb10a2040c4378de307e621dc29c80fb10a20e6442f845101ce040c43783f10112004c00480110ca6170407786191d62114c32d8a9d054a0d621ccc1031fb221ba07dc101020621bc43b853905860114009800900220e64433842901f61b6400d881115f21276541887288530e6443380550a72004c004801110be039c24e84291021127642f844b10ee0fc4081886f0a720224043807f0026002400884b3003614f424e82a5140a0cb42a1449d887214e4073805502121b943758a310f4e0b441888c090d390e661da8219020621bc29c82c3093a217c76f886b1f0e16ec1cc8aee893b112c1da85390202040c437887704320fcc1618089008a004c004801101f6129400d881112e210e4077861909362a74152849d16960c4471886990d3a21cc32d852109ea207a24ec53903f21cd435b900c89370cb433986988897040c32a886e88530e0c2288dc485d7040c4378045008233ea14cc2b1109904b62788d80820701fc04480870a56040c02280410852217c0968001105e12ac24e853510ed04b642380090022004c3f28103030e192c4068a1f0852217c043807f008a01043f085350532127424d8a25094e11c409684eb0272105417544298026004400484290ff600046a287e4882b105422544c58026002400884878fca004c6a2442988a2120423581030a72191400980090022192c40588130f361e9c3f281870196420c0738c35090e148421485590ab6131c1e785390f3630d429080e71462004c00480110fc2156c218861d0c12180434e80ef062241fa24dc0450082113c228849f10bd040e004801100261f94065808700fe022408180130012004400d864b101a287c3198531045b11c45e084eb190a21ca081c0130012004400d864b101a14144088103098a217c40a87c3143e0114020822d10e613d466385211c9508b600980090022006c32585051022040c26288150f8608b42758c84845b152c290885f008a004c004804100221f840138a25093e1a5c3208a928207004c24d8009002219143f2810301aa1322081c013210615b4081853901be0024008801b02ce05b4262885f0c96204c3d3880d156e287c40b871b0936010c42588550946204411688370b3a21ac5a688671b5e1aac110459d9bbe14e2116c03f0086340442a80350b3a08b40db81df10ce2e142c2862708060e2c2f1459d909600d42e28a8b01dd162e2328a8a8adb14e4325880b14620b4400980090022006c841831102de211c0b18362898b004c24d8009002219142408e9f0989159e2e880290b05126e24d853f0c96203450f856710be14e4161804500260024020801114ea38ec72488108acf004c0048011180215aa2a2c855006a1b5c0b681068937004c29f90830c960024008801b0936151442f449b89d6004c0048011003615b440884f510e6159c24d456d808a010453a4545902e1af4405879b0a72004c00480110a8a15ae36a87e48acf18e43474545986a039c2a2453f802600440048f908a773e7c3478ee50a120ffa29cc83f0012183475745319d3e2a7a297c7fb0026002400887e50026032c84180010da914ae54f850581aa004c00480110fc90bde05d840a857f1c3c30840718ce61a6434d850517d20be417b82bf00e1141600a82bd00e20bea27ec66109f913be33383330d35)) (q (ReplayFast.packedGroup 6 0x1b1c00d808501b11b1e06988b68ca3194447c8c3d1ed9194632889d30d76415c4db825113aa009c5418dcd0c06032c74b46bf9562366235dd057136e32144e946b3936e000433ecf5d112519465588f6c8c572a8c326403d8c92205c511871b007a2d8a306c8b70196224c00080d5136d167e18c835a8b37128c70f454581220bea29fc43d0db514ee3e787f71b3213240d28ca507e114e616082b31b31149e1d28bef1d6a2e52282c051179509e63cd8a351b8505461b1827902a202ac04443f987f204e2004c0090a4d137e00484de894b0024479446d801211b2098c009026106c600481b0805b0024016449d80123a1224dc0091fe5121e0048a02831300240c4444d80123052225c00912b90ffe0048910846300241184111801204421fdc00911d90fe600488d281bb002406e43ef801222c2094c00902510f6600487d086eb00241ba437b80120dea1eac00907f10e8600483fa872700241f743918012223217fc00910ad0b160048852845f002440d410380121fb207dc009164503360048b2e812300243e2408980120242043c279042501fe27a8a0e80db07045c84045851e13142cb4041874e350201fc20707b100d6004860d1065004e3f2880700020354408401189ea0e0c036862b0c5e0bfa004c59b0caa0e442cd80130022002401f853f100e033400d85cd0f92011401a804101f61fe201ac013001200443f08035007e166c1c885cd019a01fc0448087153e006c3e484390b921f8c1178044806b004c0048011007e166c1c885cd0f9217243f1807f0112021c54f8383019a14fc2618219100e0e4c3fd801b087201142b18539006a040c3048f0309360ffc49c866f054a1a641888b9519ce1f2c2cf8df6808b00fc2cd849d072101062cd80450082129453a403f8a0a004c0088009090e002400980110fbe00fc3fc859b058a2dbc3e48055008614e40fc807f0112021c54f80010ff60e8414d82210e322d6484283688743004c0048011019a006c2cd8b6f0f9210e403f8089010e2a7c0228041196218ec320837f154a127c404852109ea198440f42c580260044004807f0112021c54f80350fc60e8416287c90012004400980cd00361f941c1805508722be41e288090ee22e8c0db81c105821f6c31d853a858b166c256844a807f004c0048011058a1f242cd803f045b171c329403f8026002400882c50f9201fc0448087153e1f7c0668035008a00fc3f183a1045a11341ea422d8b3600440048013019a006c29c845101ce000422981f90ac608b43c78799146228d435e82d305aa27d415285570a89112e066803500fe011401f844d07a50b162408101019a38e42cd40cd8b3614e4044808700fe004c0048011089612a425984bb097e1fe454f87c9100e039c22882c50fbe033402a89270fc50b162cd80130022002422584bf100e01fc044808709662a7c25d84a9058a1fe22cdc10310dd0f862cd8ca886a3166c1f0402b8b3600aa078c59b01e103be1a880ee875f166c1d7463d966a03ba20fc41f01dd0a0e2cd828285cb166c17246198b3633621e5c59b07950b762cd82dc8c2f166c83546159d9e03ba309c6b301dd055e0ab80ee8c0f1aec07746019da603ba2ffcaeb01dd17b67a080ee8bc7372407745e19f0e03ba2eacaed01dd174e73980ee8b9f382407745c5958603ba2e1ca6b01dd0aee15d80ee8b83166c4d745bf981a03ba2decaf301dd16ee78f80ee8b733c2c0774017802e03ba031c06301dd16de5f380ee8b6b381407745b39c4a03ba2d8c59b159d16be61b80ee8b5b322407745ab989e03ba2d4ce1501dd16766e580ee8b27166c662457d99fe03ba2bccd7b01dd15de67e80ee8ae331ec077456d965603ba2b5cb4d01dd14c654c80ee84230844077420b841603ba103c20701dd083e10780ee875b0eb4077452f8b5e03ba295c61701dd145e30980ee899315e4077420d841a03ba262c5bb01dd12e62df80ee893b170c077447f8b8a03ba229c5c101dd10a62de80ee842b166c10a44118b3618621f8c5b901dd0f662db80ee87af16cc07743b38b6a03ba1d8c5b101dd0d4e2d480ee85d7166c2be42a18aee03ba147c57101dd096e2cd83b2833f166c2e741958b360ec20a4c59b0ba9010e54080ee806b00d4021810310de004c0048011089612fc25984a92106204442f8149058a20da0a4c0130086040c43784bf2106004400484b3102212a442f84510a72039c01a885100aa03344938866806b010c01a84130832040c4378045007e12ec1e94043806a104c20c83f307e2040c43785390112021c022803f0026002400884c5008621441e983d5096a12b42e085c71022217c29e819501de186443384510ac61f8422986970d3a2a7432d83112065010e00980090022006c21c84c50a72040c437807f0112021c0218a9f006a106c20c825b10be039c07d886b051e20dc02a8b3d021103ee21c8539002600240088edf074a20dc1a987e0808700d400980090022006c26280fb008621cc74688768087219c0008847008600fc33d8af905422a9c41b40fb80260024008801b087211ac26283b50202040c43785390586011402187c7106e25c431380ef0ffe07e438d900c819b0ed4081886f0a720b0c02282191dbe25c4435406d870613d47a2851708dd00d61f983f1020621bc04480130012004407d883705d6) (ReplayFast.packedGroup 6 0x28e03d80c701a62ad43fd407b819601e4065800101a6031c61e880680f321f400088e880eb028c451405b888e063c00a401b877e006c4c18265132e016c4d68423084209ec468807509ea1b7c3dd87bf0f361dcc19283c316ea015444540758036260c13d88d107ca0f8c1ee807b00f201d414e85590036260c1f283e307ba01ec03c80750caa04dc2348144853b006c4c183e507c60f7403d807900ea0a7406681448037194c2e3801b08a50a76132829f132d09ee13289970b52397414e413784ca265c02d89ad026e222c13d865484cb035445740cd88d2195202dc05b156a3f7a02dc74f11a226a421384210c4a325c02d842308423f645ba89831b2a222a02dc05b019a006e4d18563003628d43f98d3c819b0f6c2a989a904ca266c02d84270b8e260c06687f312c90f6e2a98653135109964cd8425084609944d483db0e4a265a132c99b04ca222c2adc4730ca9099602d83e507c60f7403d807900ea195417483f91306265c09b826511a2397469843db89060f6c347455380b6266c37680cd884a108c066429f884a108c210829e80b7016c1dfc74f1351016e4d8855313060f941f183dd00f601e403a840709d6016c4cb83bf0ab3010c69843bf8706108c21083bf0c5e339a02dc3e507c60f7403d807900ea146402d45558a16306a2a9c74f1352154622986528a83142c34b43798c4601c20e4c66106f106a60d481c88a7b0c246da453b84323fc229cc483135506462a081908a3b150428e44c38a82130a0c9c541032514de2a0853c802b157400a45358ab60052299c559002914be2aa80148a27157c00a418b831600520c7c18f002905e60bc801482fb05f400a417f82fe0052281c503002914062808014831b063400a44a189420052255c4ab0029129e2538014897b12f400a4445888a0052223c447002914462a980148a1f14dc00a450d8a660052285c535002912fe28880148977143c00a444388860052259c50d002906160c280148963144c00a44a98aa20052241c50b002911ce25f801488d312a400a43f9896600520c3c18700290f6e33389b0875f17e42be432f875a0eca186c05507861dd432642e989760052173c52f05b10a7e2288bd684f710942118421096212fc13d429d84ca268a13dc99b002a13d4228879e84cb109c21184210ac60e0c7104137884a108c210805507861dbc066c79b146a120c317801a805309ec046401b8846109c2d04015a0ae005413289d5019a27440148137003619844db8fc511b219244068a3f1b222adc4058a35133e25ac430857f0ac63c3c34085c10dc619fc6e0858316aa13c452b856f05d2182c36e4029916e032c00d80cd13a226dc7e288d90052245c324880d147e2adc40b86bd101628c44cf896b10c2224c09b866105c63c3c371867f09d602cc0b183da80531acc4a680291b310a2e149828b0111045e2b1829d192a16843bf8273206102de6018221009e1ae2014c20f1ad90086201838d05ce110200acd99019a274415980151316008446c88b70c9e203450f8ab701aa26dc5708ecd139900860cc88f9019a27447ae88930c9e204c3d38627087a187c02a88170e360884139890b037e06dc4cf896b1966245c5dd8b5a802b0acc00a801b019a274447c867b00423d7c7b781a7139a236426b8307160624cc4a6888713a900861da802111b23d7444980cd116e25ac4cf801b11f2274406a89b70c92204c3d3861f0c4e205c38d8b65101a287c35e880b146206644308cb3122e2c7409680291916041c039807701be350a014cb65013e11043c5878918063edc54780df1c862062010c8b7056600a40108ae1139900a647c801b060e2cdc4994021803603344e88649101a28fc55b880b043206647ae88930cf6267c4b588611422275431486610cba197c49985830b0a1a1c06a8029081226dc0108a1d129a0a642398117016e245a0aec2b70d69033633e80cd026f1afc4e640cd8036415c4db8001129a275412c8feb02ba073409080cd06220ccc48b82a51dda2d2c228873113862adc7ec8b951315033609b836106c607e435188f9051a033434d869d0cde0f820e6cb37065a112433981cc84b3191432d866112722cdc1968449039b0d8434c81a704b22fa20aed057136e14e40db8feb0ca6114c4c5838300aa2e2c3e9877707820e8c29d401b803625344e98651112600044db89b3116d000e10c8002810b07045c5401b916e006c4e889d3213a031c29c8c69036e23e4042868f0d2618ec33586690ca6032c06a8b010b22224c6cc89b7083a27340d2829f122e04dc0ae832f039a0fe214fcab308a62e644c5408593a631a447c909d0a36142458086690d1a17cc4e68085122e2acc4e98519136e146c2848b0100362744334868d0be6273484e84eb0a7206dc329865508a6262c1c18b8b0faa1f4c38d879708de11444e184b1142e224a042c9d30a361424580801b13a219a434685e70a3214e40638d970caa0abc3218d9908d212341d785d2803722dc4e9860d129a006c48b848713a9006e35d89d30a36142458085d91f8a236400d86511126415c4db84eb0c1a21844b5899f0c9a202c40b880d14621cb438d8a1f12822d9464386a90e3e1d0404281b7038228044e6408596ca25045d9822303ea013c564829f061a08fc129401b916e031c47c8f4311f2194435d905713a6))) (q (q (ReplayFast.packedGroup 6 0x194c0f581a511ea23544dc8e331fb232fc11b416b810226f404c80cb0caa1bbc239416582320c4483988d5013226fc04089bd13721b7c31f82a30c760ad415782b30caa1a346e689131022180c00e85e502ca223c1a88e8f152a0fc20b2c6530dbe23d40e0896318a6114c4c38a170e221c645188777141226d42be82cf019a14140adc1ed07460fc208cd0730dbe02544a48099137e0d841b1832501f638c44e040e5812a252404c89bf0dbe0ac4799866d02b63734613860281c3173417486588133270404a8949013207344974099810226f404a89490ca609644dc86df11ea0c1c04c85cd08a623540e08eaa81331b7c47a8307010226f404a894904b2261c04c843915a9026604a8949010226f406689b50caa11cc447865304b226e436f88f5013223542d480e1036e07140de80e512260abc7568c4906663ada072c987074a158c42c8963054a0f4407381fd03da18d422b84590d521ecc072811907b614b421e8349155a391208cc2a50ac605d46d887330faa085c1c040e5808e014411383db0276112a070c3071d5502664c389b910b2258c10c81c11c66285c0e083070e221c4c5d7879b15522adc1a387f704a6095c10d858919ba0bcc3718235070e18bc04c86210c221fac3f486a9084e0384072409981320edc3068528812b02044de89b90dbe23d44e08095125e0c0c14c888f000623540e08119137e1a9c21982390d76261a08cc299111e02044e089bd000623544dc86df11ea070404a892f060621644b181190472261c50b871315522adc12982570436162411a8387055a382c0b581650ca10ab64dc86df11ea02044de8095125e270414c888f000623544b18859023208e418883131c62244c15786531c660b9a11cc2e90ca908de559891282330704181816f1b6a2ec43a987550eb22ddc02780490e762aa455b87a704a6086c2c4861f046e08e411a8db9071a182415687611c62139c1f283110cca046417742999372020404a892f137a270436f88f50caa11cc25b8987166210e43fa87fd147e1f0c27e89bf0e2e101c3468dcd09d6180c2a485e5170102564e08673056226f436f88f5053223547ad888f116612544898095061226fc2038539161a14240b7831106822a4c1ad8b7715661a5c4c385710a6d025636f88b3092a244c33982b111ea0254188837905ca15c41ab8db516ee261a04ac85912c60d540e087530eaa1d5c5188aa9156e2ebc12b821b0b1225045b28223142e36e404a82a90af90a664e080031f1e223a040c9b9065624bc37a80811381056e36f89bf0cda3ccc194868e8103244c37e88d50102252414c832d0a860d840ad844a810319cc32688171026288c3d3861f0dfe0c441178355010222ca37fc6090d311bf636f88f500432acc0e0864d15ca008440b880d0fee1c6c55b86270c3e088c62882f30b1210e421b80230c220e343b387ee8deb0cac4978ae50fee187c30487a313811bce19b81030896063c1b446f18722063c00440218c922b9440b880d0fee1c6c55b8020877b0d841b1817f089500860e082230b12189c56f8023077a0082195c32b0dbe23d4572882309fa26fc38b853886573d6c19546ef93821b7c37489be865726e436f88f5111e22cc37789490c8e202c40b880d102a28c438d8ab7147e1f0c27e89bf0de2270438b84071506373427586030a96153c2f28521087e2b2c34e89130206060c19546f18dbe23d444786ef1292191c4068a3f09fa26fc55b88170e36202c518816d02c626e436f89c10e2e343c5418dcd1226180c2f2869906571b7c47a896306220cdc19588d508960da2377c3031ab51ba638b84071506373430186e787fa14720f2c1e50af1147e20b851e8dcb0c5c6fe4345868a143c34d449782fe063c1ec810306c10a06285849684cf0ccc61083d906c10446503811084c7099c13180a102a60a02127c0dd066a0bfc12746df987a39f440881e320a622ca36ec3ad0bad1b661d68bfe8daf3d9c44746d582fe063c044434b8e2e2a92040c08101060d3c1a580cb0ce60c44447905111ea0c244df8a2b0a7100be14781df09722a6c017896c8da72ac440846d1830e0d92140c28101110d5e285869a85170a2c1a083570d3d14e629c868e8d9f0abc32146cd871a1b1e3b283dc8d831d8c02c415f86fa057c23746bf8612003c1ae46bb901a1c4c50b888f0c9e156c4de41f783ee33822c8c6090761045e04d85908037006c08b40b7803602da21dc01b08750cae00d832a801f006c007404d803601321c0c01b0701103600d840c8d73006c50e46b3803642620fdc01b03f5007e00d801e8d63006c79d46ad80362d52355c01b1de51a8e00d8ca68cfb006c3554651803638aa312c01b1ca914a600d85288c47006c36b460d80362b022e0c01b1c25164600d8d1e8afb006c380456f803634822afc01b1511157600d87808ab3006c68a4553803634ea1f5c01b07d5139e00d8b2089cb006c356442780361df2212c01b0f09108e00d86b085fb006c17e442180361b4a03ec01b00f90f9600d86d087c7006c56443dd80361dfa1edc01b0d710f4e00d8bba8787006c36043bf8c0208345d380a8871f3c6c09943258116258214fc6310592169214ec44707a509ee47d8f7b11de01546614265818e034c065807900f630f43fd414588d6193c059838f101904de27284e70c85) (ReplayFast.packedGroup 6 0x8c44618daf01be0c442df8902846308c418885ee80d31aec47d854900d2230a1bcc18b11ca039c47b80e3049a23ac41c83ad0b5e0fc423f81ed06f2230a30eca1f024d150e2a18201880e240a06fc0df05a20b543848e2703ea080408445ef8c9a202c51882d105462e5c7134549849a062c472864d101628d43cd8a31101a23ac41c8daf1626152430480e7186a3ce429083110d3a240a163c79114621e6c16382d28a9307e464c8f27074e1da435281bb1765012648080490a91176e2ee85da8bc30c6456d45a382d20c6c52541f399c207ca0feca35146227d40fe831913f5164618d82d08b1f05c42f7458d962e08822c0c38d004604322b6c1df0ad901e603c88a08a8712c4450407981aa0d3c47a80cb00f10fee258868e87bb05bc58d83d316b90b7e2ba82bd0c8505162c7858d0b221872051c58307ce158c308409f8cba197c1ee4049849a39a4024809f12060ef40818e2f1141027e02480a311410126126818b11ca230c47588390c92202c40b880d102628c435e8a3f1b6e1e9c27a88a11f2e21f403c8001030e051417182df1ca6160418587430e7e027c071855702120b4402482a705521a8204fc2fd0c4e2b7c04f810c85bf0934324880d1b6e13d427c8a1f025a28fc405879b11d60fac3a282e30002062c472830b0d02240c32d832d0a860d5c2908c3511ed062e0c58cb307f60b7c0d28da687f7062c659819b006202e43ed418b8d5e0ccc481408388a212f40418a49031505460a883608663083423f83308723128470f41ff8b42169413981fe86b315d41944285897a0a1213dcc8d1bba2fb2126c3fb11de23fc12688fb0b8e1782126c24d07f623bc7ec88fe849b0fec47788ff04f6093447a427b91ee168c46183fb11de0e4447488ff0bc2114c1ac827b11c90d664508665020232cc6d381a5197d09ee228827b1202199447f80e7120609640e68359054a239a2f0c65311fd168e1c888e9114208c4717810312050fee1c888e911fe168c461890307f60ffc45045a38b460ed42a48f7b1562369a2d1c66500aa178421c827b12020f143b88a1f1e0e15221c8c5e10cca0e4446186a700aa2cc43328391118617840b787ff0fee288c66d8a610b462392353c66511fe000447a824d11dd09ee45086d70bc21994063806911861a9c06a80d311ea1f6c15982c1036e09ea353c8ff1fb2178448187170d4d1b5e45086bb8e2e1a3434785090d751b4e38b8f7f19651aee2f9902c8bc323fc32a88ff0cca11a417488f711de178402186bb11863b7c6c788e48d7723fc72e85e191f6178446188ff08d223dc1fc88f505d223bc5e285a88bc323fc17488ef07f223d47bd846911ee1994080821900aa2d8447286531c6617146d34531843212041da8edf0a620fe42f046af8cca040403c8549a0c623d2274c43912ca13a42a446a7880e3a34346850918b21794718869702c214a2332cf9710f90e46001890286030c04563433186620e442258be48cb310c441e46518c9e205c51189eb114918362fc85f305990b5e28685010a69062e0448cf303160a7408a83a320790a1616b8285011233cc306463581b22e7a310cd331a4a186e213884281ef03147ab80f715a23e4a0abc2af02ad18360c581148ba7158c3308d6f0b05155625585548b9f13d474345cd8c8e18a4534455380c212f408a452d874a09e4376452989b214da140c4a108ba0a020bec18b02fa0222162c50b0a520b141ab45298316149622380148a0b0a2430c44ed818a227c55a84ec89e7034c0eb8806832f065c45344e3851e1652163c633058e121225bc53b1d4d125611a855e892730f4761400980121bc40bf844b06c1123624b80dc822f041c08b810888af083472744558c221882020c0e701c60f6c1e9876b008111365588d9c81bf2a3c82182cf01be07c435243e585e21b8c33f86290b06161c1c486b8865727a438b83b507ca1a3c275832b120609344e086531fb2171c22989cb13ba3a644be43e593de194a195c9e90e2e1a3c772832b11810ede0fa821c843f070c10f43878e0e09b21c0c0c5019e30f43f043798c8e20346d78bb30376202c5188f27102e1c6c1a488130f4e287c68086271f52187a1a4c04f04410d1e327880d1b5e2adc40b86bd07c60d1c55e8d04868f193c40a87c303ea07c41a3867d0d5e059c351854b09e6149435c43478c9e203450f88170d7a11546998d0108c6154a195c5091ea10ca62e58ad285df000438a42e78c7e1132172c80d055b287c55b8dac853319341d28ba4846f155c311422d830a0222007c309001d086e21c83f483f71c5c543408183f60202007c00f15b107ee45980d3018e1b4a0b5c28f0972077c796411982d61b5c08c891303f6235404089bd008607e410d89871dbe40344da8baf019a1fdc598421b937a08b404041fb937a3974040416b9562020208cc081023232ca0b2c4eb0a69024604882f8823307a40eb8e7e81cb15841f840d9855e2b8a04cc09303f5025625d868a810326e436f8081137a02544a48099137e41cc46a80e5125e046418881650582002c01881eb034a06ac32a865302d6223c06c821b08a6261c11b8913090e17142e98391092612340c183f10b9e186c1b442378dbe23d40e082a5142e1c4438c8a3116b21ddc50489b509c6033210dd0730dbe02044de81650582002c018816b01b2)) (q (ReplayFast.packedGroup 6 0x272c0fc84b3043e2774283900d1329064640581f9054a28c41698b4b062206cc4068a3f0c1213f40248191049e220a0c8c4fd0092036c073824f1292252c22e84a10a161262096c66110160a945188b4b063e0c440fc82d312b606cc4068a3f102e2d0430481911b2213f4024812d049e097e13288a6825b2d043058a1f0e3607e444e8349025a36a2127c69d0a16143c1ec86d1020b041443c4191901a28fc5cf8189031a037427e80488313202c51881b31ec105ee1838661054a2d2c3988a3f0d09057e189895680370c4400d411b823601220a9c9850a9904ae1588fab1b9a1a346038c271ce104a6333836306c206240bd80fb1c3903f6094812a80f7054c07e807b032217e40af419182a603f403d8ebf0be6057e541889c82a703f4284887881fb101c44e407b80f6226432a847b02a501ee44a807b1b9a3afc77280490d1a179400b887f0cea191444e807901fa2ad443d81c115662ecc0f6866481fb01ec6e68ebf1dca012400b887f0cea351410a846b01fa008443d415380f637343478653113a054c26281fb0b623afa0a9c89d039a195433a825f0986194c03d888f112a057c2d9846d0322085437485eb07fa30f40a980dd0142093a0c8c5a910f601ec3478e891f463b9402481c10321097e32984530b8e22540afc57f0cea097c43d8fb102be227212fc6530afe005c43f807b0d1e19d410c8e331fb2097c0db8b1f0f9628d4589889d0c1216c403c425f80f61a3c33a82c10566351410a85b1113906465c988891fb2114c4488e99163d054e61e8653002e01ec34784d91dfe1a341fe867503c6097c403836106d2119c0a982eb06a6064434b8c0e842b1a3c6e6851c82bf044437440fd956a3aca03dc6671139005e00b889901fa01ec329845311123a9c021889510f62c2c33a8abb0092129443c407b9106005c44c80fd1d4e21ec33a8653098a114c44a888910f203544478abb00f500ae19e802a81fb03f40af8894835b0e94718869b0c1214843eb862f011905760ae87a306020a1c0d6821482bf31140fd86a081fb005c44c86550ca63a9c2bf8e33095a037e15782c121020a0a016ca070091005e00b802d11050306193866d185232cc015849b03c63f5c297402d890e227200bcea710f62274333867510f2192c4068813002e2adc3d3831101822204455833b1e22057c02480df1f4637b4016834d0c3e2cc444a80fd0c1222247988cdd01cb0eb407240df81be35120afcf9f209d030643c80d5111e0d3c03d867510f2227406a888f0c96005c18a831705c60c4440987a7102a1f0c4068a1f102e1c6c5118ea710f60abc333867b105a0c0c1ae8f710d56058c35886c51a221fc42758fa309d217642c681ed05c21abc44a8573119a057c06084f317391abe7988611168119d638b867486631bcc1de42bb86620aea353c75d16c51a867d18878801b0034403467587f621e20f4c1e908522d5a006c00d1d15005e43c8817101a204c51187a70cea005c4404689947e287c1c48bf11b21005e50f80d5111e34046a2889d105a22141ad81691516005c2278da308e119d640b8a2310f20d3c584888f16c601ea2d3cc3d009107de2d381f70b41199615085e507e21b741eb45ef8a0612ba2a4c0011e6907960f2804883ab07540244377803210bc16683768a8736dc3fa453f80022252297c4c906f513b644880011369087e0fc821f06921b8c1e9860f0c3d062e0e084390315076e0ed8048895f13b425d84ae89db358c2588c4a842f15a410b42bb8576181a0a1c143027e27c2007c64b102e288c03288130f4e0c2456c8355001e189c18d800118211236184835c87f30c2440b880d1026288c51f87a700ca39041ae8e53210e3fd4188831b0d3e157c3048ed4878f155c08b43bf8906387c2858a5f078e14ba117c673045e1a7a0f3c1e70091018e1df820d00c50f963f98b3086f30e943cd8a35196a3fda0fbc56903ed0b2602a8c310a7e0f12051c0a30c3d068673c81fd0ea5046627a8a1f156e28fc643846507c9040e1968bd500e1006e0c6836280130b8c10c88a91172040c45e8009117e198408c80e1019a16a445688b50ac60e9416788b3146e0e0c5ca84510f96339c2938f4514ae28d421a84f10592068400d411985c6040c00488bf0cc222f408c82cf956a3b0a08cc8b9116613d4008867f17063e52004c8bd156a3b0c08c800915062302004c21909da21e42d488b9059e03840668009115a22d445180e70a4d0b3e167840711810b3e55a8ec308361a2428e826b1b9a1a3c10c84ed0522281c5ea8ee502220da40a98c0f1896064428042bd874a158c1c18ce6849b0fe432a4103820622fc3308a11060e012424988b3185a123446041038496228c325880b14620a944608667156a101c5418dcd1d86093415e83610622040c167818f014e07b428e8aa704d50af6148844b04d614740bf424d86c60da419b844a8497121c460422d8942297a0b8c16902e210820bcc179045907460e883588463035404042018e362adc2bb418b955e285a06fc675057a092a03cc6970d320cdc29b40698c6e0a843468dcd0c05012602490630cca22842a1824d11ea1aec47d820109d6142428d8c590c8e203450f806916fa23ba034c24d0316239403c88e90d7623ec323880d102e1af44058a310cd21a342f385e511d620e41da806906f2) (ReplayFast.packedGroup 6 0x1f5438d8a1710f1057651e8879021e09342d588ad008622e4001818b113d02c605888b9008602c445c864502ba194c32a85c7115a2cc43fa825910f2399c7aa42598006227c087815d016222e432985c7115a2cc43fb87730fea28fc3ff8a230872230402a853d1c8a229c45a82591522348c459415d816222e40878003113e23042ad86530caa09342e38469116622b425988b508a20e940ae82dd0242036c70b84fc8163000c44f810f0162230415e88ad03822c7c3e788230faa288c2bf865506a20ba443c853d09fa229c0e688a4857b000c058857f076a38cc32940b18006227c087865308a622b415e887900aa257c001889f021e1c4c5d78ab70fee021459880b0857b1954322855b00223d52081c3090865000e2d48103114e1914460800310f2034472e88b90206229c1ff86451182000c43c88b3057a2e3c45642bd88722dd415e88b487ff040c45386451182000c2ad88788207397400488a502062302167c2cf11650f2e78c86808703192c45e411b83aa046a166c92111c63b7c4ca426787ce2382075c0eb0b210996183810e82bb12440ae4249966e002c6f44245913600044df42119136223c27a84511dd211ba0e9c8890002261a0b1c019059904a62bd82450be1047e152811f1ae104466c582950b31043e2d3810f1a8a3cf42d38e8b021f169c6cf82650ca6169c08784c51d8d043e108810109ae074c32a80810b4e194c088826501ba099c1c084c3021e058c1ff8e331b1a04a43208d7707961484124854a89bf0c4462b43818b8e3b1a132c3810422135c04085a707fe044413243ff89d613d46228d768703074c2d384d7042219146cf80dd039a24e41c083ff02ee0c5a1c0c081020219542618d9f0ca6114c26f81898e2e0622088c1d30222402a132cfd90b4e31f465184d701022df43cc86bd03a6169c5b6816301ba367a0e9c4d70102099445384d70102000413288790702074c45f43818702031406784d70422169c746840707aa14720e9c4d70102084427a8645000221e406780c516ea1f9445a81d308a23a9459b80f916f513ce4838913000221fa26fcd770cc23a0428a44dd87162e1226bcf8908d6414c24942cd859a10bc00943e7923e0f9c44d44b3915a185c43c447588ea034475941e383c61f9223ac0d701920e621f3c9c91dbe264a19dc38300aa1c4c38c8a1f156e338c6d78b5908ea1b8c1f384f917be1ae2108c65508e60934108808104ca0cec43c44ad8a7e253a19dc001114d0846108826d892e0372108c23904da402c4ab88e3132a093432a80cd138211cc4e585a7113a12b4157833b0506084466b44ad80aa1144490853101ce1f72136c24d0caa11cc1364353875a252a164c383059109ae1a985948183101c746868d0a3a094426c84dd0086141434b404981820122128c25104d501a6128806885170a2c0244497892e0122133c2670091044608880488927124c0244381870201221cdc39b0091098e1318048864b094419244a597aa0122098c131009111ee2db804888db175402443fd89be0122038c25100e1002e128800a835309440d441c784a2071a05fc0bf00910fbe1288bce87b340d402443738bfe01221b7d00500910d5e574804886a724b4024434d985201221a5cb6700910cee1f7804881bb03740244321952e012218bc3d900910c561288be88607305c0244301954e0122035c06b0091097612e8048851b0a340244245848a012217ec2510c090bae2fb804885c317d402442a784a2180a148c291009107ae12881ea8537094414d429f8bfa012214ac5fb0091074e0e9804883c7078c0244293852601220ecc1d900910a1e14a804884eb0abc1998d6d02a23122130cb4b1e72036c630829e849f0eb436c851f053908fe27e823e84830c2426b4229943e2adc238862f19b9013e02782228423084436a421583f23c9c16982a7042a3594352421f83f219344058a31102e1c6c51a879b168237845d980e383f23c9c0df81b90d4a1da407189fb05aa169407383a681c706e40fc8f27037e1a9413a821505a6038c05b421584ea1d243b480010c620a942d283a7186a05341904191851210420c4c68f0b6208520afc355029a186a096c66b1dfd04a61a58048823b09040244061844e08a4030819e820b098402440418c9e0a944058a3116960c4400d8041020a0474094812d0196361c45f412d964e010208ec189008104165cf8041803607e44058a31020a227415282d301ce28d45a5831f0586360c4ad88150f86205c38d834905fa1ed40af81f9069204b421c8040820b202c00d8a3103660414441811d00f6226a08ec661161230b4447409b81360882082c1f9101628d400d82a514622d2c18882c31b060b4c4ad88150f86205c38d8b410c121a74290811d03f204b438d810482bf3c4c0a9412d86de0dcc2d2411d83f23c4a082c1f9069238a4020cd490081006e152880b14622d2c18881f905a606cc1718b410c120864096801b020a0c44441815f12aa039c3338357129504160c8869d0a16041410f811d1135087e0c384b11e9634420c8c9e911821c5c4d38187150a344200dc80b146206cc1528b4b025a006c0af88a712aa12c4203401b901628c4152801b169504b60968b27025a0b0c330880b1a360a9451881f905a6204c3d3880d156e205c38d8b41032222744e088c101ce)))) (q (q (q (ReplayFast.packedGroup 6 0xc45e864b101a28fc00488bf09fa229401e8001114e00a4460403d800622f432588130f4e203451f88171446002445f800711522304024803d114d01261848ff5210e394c720835d00fe13941f581410df61fbc0b980730c223b5201ec009117e28fc27e8029114900b62878316805728fc55b8e5719b90026003802b1146003c003802b11460024235803d114e115c016403d8056228c004800110f2134c460402d864e012407a8248805700ac00188bd0c96203455b8a1f101628c4004866d0cf6001c23582b11f56373401684eb0a3a36cc26d84d9180e22b41888c0108e222d431983ad144100ae01588b8806b01f469b402b800e0a3c0048a6f0cda3eac0fd8dcd09b6312a014c32d00e1006e33188488013006c45388a500122302007c28f0e2e32cc36780bd036100263338a830d1e373400386670b6619ec00188bd0052140425781fb0bca16f417585bf117200242a088a306220cdc44f88b5054a01b4121864b115a003c43c40298cce11ac00188bd0a3a13641f486968037009c00d8003117a1944003800110f2000c45e88a3018a033c01a806f0b71006e0008bab10f1001e00d88a7000221e47b280290036229c00388bf000221e401e88a3009a00ac460404d9756229a01ec003117a006c453889f0c9620543bb88170e36288c4058a350f3628c44548831007a07e46a4822116962a3c37c86e10d860aa479c800106b62c6409f817300ae0134076403d800622f45a08609000e22fc01383110d322302014c01b114e000c45e80290c96205c511803d113e27ac030403d800622f400d88a70052192c40b8a23007a37fc0d088311c360f6c362842310261e9c40a87c30e36230400388bf004e00044548b4103f23474305858d06221a8c27440618036229c00084b6807b006c4538029000200f425b8003011e22f201ec007117e006c4538003117a00a4325880b1462009c44f81b3114a00b645f8fab0d1a373428084af03f641ba014c01b114e230400388bf004e000443c8003117a228c016864b1016203450f8061115a06542aa88b508a200a41bc85691a9500b600188bd1146001c45f801b114e2304000887900562294454864b101a29b450f8083007a00b407b84511a66340410b8426807b006c4538003117a228c00388bf1182000443c802b114a192c40b8a230dca0abc44f80f11ee234b401e82c10b4e078a01ec003117a192c4068a1f0036229c0008879055e20c4353803d062207040df81b916f20b6c16c88b501b607b4296856e8107000c45e864b102e288c37288311ee234b421040618036229c00388bf004e23041a2800110f212f416288b504b611440308083011233cc223829d184a144a041c343080a1a6c28684af1896110c289406180061e4c45e400f901a287c405879b01060222003c003117a39a400188bd0036229c0008879115220c400788b5000e228c325880b102e2034518879b0e3628fc06e80610d0e1a047fa84f90c5a197407584270c362c5406d809b113e1e4c2a9409b968207e42f0842101362b6206ec01b114e0c2400188bd0c96203451f8bc7114a0dbc45c8fdd0ba1001e00788b50036229c0008879055e0374184800701b2230206ec01b114e230400188bd0c8e202c406879b147e2f1c34088a50d6a2b1c0f680db0b9a2c543048ef480c3000c45e88a9115a3d3c323880b101a1e6c51f8ff717de1a1c3408ff5029613e432e861a801f006c453800110f201840ca800f11461554460400f800622f400d88a70c8e203451f8bc7114a000443c84ab115220c408f80f3113e003c81c40618036229c00088790956000c45e80fd1146192c4068a3f178e22940308309023e03cc06e411f8a162302079c003117a2d04304864b101628d451882610622304c4604061800622f400d88a7000221e424080fd1146192c4068a3f178e2294158880b146a0ed425588a910621a1c34088c109f2196c314809f0a161dac07983a707f216942d081ed03f2182444f8fef05162a6c03040fd855e18d45bc8285169d036619e86731cda03141a680cf01b203f206ed039113d02c618587470849006e05888bf000622f44608e69003609d4451401b80360cc444f401b800622f406e88790c9622a4418801b043e229424b83fc81bb000c45e80b1117e063406e8f0d114a0cb41b140b182ba22940588717000622f44548831188a07ec6e684eb1896132c28084d90c8e202c40a881314621f0c3d381891146047c545418989de23020aec0b105621c5c7d581fb1b9a312c603832d118102c645c8003117a02c444f80090c96203455b8b1f1fba2292058c8b90ac6000c45e88310496228c0fc864b1182202c40b880d146a1c6c50f8ab70b0e2cfc0dd840709d62e541b88470800723040ae80b1117e000c44f86530caa0624174847308d238cc36984b2831302c445f865502ba062c45684c1096a21e445980010311062e32a8003113e057432283b50872062c4598f55152221e445a84b300aa1de4722418b816222fc0ae846b031606260c488a6831711ac21c83b5016222fc3338003113e0574454883107ca00043cd8a3510f22dd445a8f4f1fee06b429086970c120a2472381f70c32104420086e70d15057605888bf02ba22cc01388c1021e062c060855a8317000c44f80431172043c0e0815d1166194c22988ad1716) (ReplayFast.packedGroup 6 0x73449c806f11aa13f441287a7103a1e6c39d8661060e195441a88cb019a11cc17488d710f6233c2288003030e343c1b1861f0c4e2314188843d086a0a9461a81c905da176c0a384d5092902d606980028147031c001409b874a09e2047c8df0002156c43d408d800241b2041c6090c2901f613b808880a70f0c084402d800611340298715004e19e480588e313ba07040298715004e00b44ca83830d1e13ac7d940539742014c177895680a7014c80588e313d200b44ca89dd00de2704036802d132a014c4e089dd0c96203455b8a1f1b66000c27580cb00f901761e98b5a805b000c4ee808300a6402c471805d058600b202ec05d13ba020c490808d00a6402c01088e2811b402c471805301060ed404689e90c96203455b8cdd0c5218c40e085890dc6205c38d86bd101628c4490897f10ea0e2c61680cb113a013c1db857d07a60f1a046c0532016238c49081c112fe21d4118802707f62acc3238bb315ca205c40681f50fee1c6c55b86270c3e088c1798589087e1844011834701d1020e00185a71b3901f64e080532016238c325880d12fe21d408c824700a6402c47180b300e3061c001405d80de27040008ba080a72e844f3810100ba01c44ee83872016255c06686550ca6010c12689cb05d20b344e086d313d2014c001407180ba279c087900b11c607040668655049a272c17489c1033a2652037c0d5000501764f3810f2016238c001844d13ba070406a89c10ca601bc4f480110b9e0172037c67b188a0cac2758b9313290176229899480a70abc06580c7058211346ce81b713ba06947278339024209943308eab1ff615c44ca40518196000a016c1c115ca17443fb861f0013193c003c1c1102e203438d8ab71342314417986e3057e080a001c003117a001c459802d1172014444f8009114600842494009918200b445c8003117a192c40b871b0012001c4598d6d03da26842494051800e0b3a025c37d10261e9c40a877718ea051201ec2b315b900b655880071d8622ca004c8c1000e22cc453803d1172012c0168003117a01bc028880d147e018440a87c3156e002410d88ad0ac622a42c28583038a014c17a85d900fa01c445a84a300b901f600388b302de2cb2038c54f0a96100c29186cc80bb001c459845d01a221e40b78bea80a7000c45e803d117200242b1806f00a2203455b858306fa001c459821b115a166c453804b007a22e40048051101a2adc4be889f000e22cc029805d1145014e4538003117a012c01e88b9001201bc2b18051101a2adc2c281bd038a204c3d388171446001c45988a901a2014c43c406f805a012c453800700a2203451f8061117e199c29c406186121a1a016c02d00de13ac0258003117a00f445c80090ac6229c00388b3115220c4028880b101a28d455b8a3f12fa16142c18567037a0df420480610722157427d83b5116a1eac7a782990e161aa40ff85dd08b204f2037c04b000622f401e88b90012158c45380071152086c028880d156e28fc2c28583038a0186204838d0d9a1d943d584ff0612394a02ec0d1145e11d2028c003070100b600188bd0dda00b445f8667000e22cc01e88b90012000c45e84cf09a2132c275856314ae0a8c028845d0c86017410d88ad09460fb424e405d850212841df8194805b229c00188bd005a012a028c4cf09a2002401e88b90ac6000c45e8a570f3613341ef804b000e20c445a808d0c8e121440680b5156e16142c181c5037a36e2025c007092622ca01ec003117a00f40258295117e001c459829f05c2312c22f88a708ea192c4068a3f178e229433b82de809700f4025836f1149012e4608003117a229c02888a3007a0024020889f03b6001c45980d708ea04c4159857500950146460803d114e001c45980510aea11d2028c00711660e6c6c58475055e04c4025c34b1e56190a01ec0611146000c45e88a70c96205c35e880b007a002400388b31152034423a805d10f206640eb889f02de0d640868107115a012c02881fd07a5018600188bd114e192c40b86bd007a001c45980d108ea21e40b7810701b60174568889e80bb000c45e803d000e22cc0688879114e11d40eb85750326192c40987a7102e1af451180090a7a298462d88bf0aae22b41ca805d0b3100f64538061007a22fa030c717000e14e202ec8a9106217cc2fc861f0c4e312c307860b0862132c4608c6305ad014e0b7859f07b9013603980531ad100f600188bd005b192c40b8a23000e22a435f402990261e9c4068ab70145002600388b30926229c01488a512ea0024188831311460abc16c88a7000e22cc10784748053000c45e864b000e22cc45482b101a20324160887901ae0e6429781a7005236ec45f4029902e288c35f400980121d5c1aa400980062b9445e4007800622f4325880d001222fc73388c1005200b4453800110f200f445280d9000622f4325800706de033c45c804d113e11ec7c6404d800221e400188bd101a002430e88ad097a228c33982b1000e204c3d38ab710161e6c23586e31e1e187c3138609086201340f7869f045e05f41a0805d0a260454775824f01fd013600388a91062148408f8205116900f601688a7000622f40048d79117d00b6014802d114a09b400488bf0006361c45e402d8052000c45e864b101a002445f8449023a399c19686730daa1a6c0168c048053)) (q (ReplayFast.packedGroup 6 0x6040df4139869207c40e540e383060d7a055c54502460222048c3110912381c290813880fb089400589d90196253c071836106c602ac7868935056206040a7807d01210896065894f044a0694143818306d10896065894f06c20d8c07a8316826b0d841b1828d0da9038e00589d90196253c0cb8f0d1269037e0c78e2c8063002c32489d88017043c0d580df019a014432a865305d238cc0718cb30b8a00c400587e281c7032c4a780df00a2225448c80cd138a04d44ed810f049a26e407181d580e20d8a071c311032e24d4183832281bf01bc09a89db021e06ac46d896f10ca26e427a8653039e263402884531fb222544e280df08a224640718470839f13d42a18b3083572ad4763413584720894065894f021e0b040518ec7039e06ac62280ed03aa04d473883690cd20c9434685e5046f073432a8643091614a2112c0cb129e19ec0288237038e01c4060868f1f5618ec3298d11044a0b0211ec41d00e2028c29a840b000508e61598ec6846f120c62241dd83160b6a0e7c1dd039e1f8a118c181031600b417c83ef05b108be0c081af045d04760c081b1023908be09182fa845b18fc65d82b518e5085606a81c881530a3c27182fd0366061c1d881fd0151044e02a864d0226257a107c64715ca001c187410d8326043208ec11d05f10816470899313b6081454d828f11c2264c2e5832f1392226c2b689bf01ae0aec48f80e70c9e202c3cd8bef07460eca102c8e1040e35da0a3c403028d080e23e8eca83fb03540e641f781aa08b20f7c2b1032e309a0f5c2a50485071e0388368834b06b40d38088831b02d41d0415982c6320a05bca311e4e346c4ad80b681e303c44f2415788ba128406a849880d701ac001402d8302062c0164033806639da09cc6090375030e0618642815f0a840d981cd010b0fc406a80a880bf27d411b404580be111c03580ae80670564137810f1ec200cc6598045129e02e455a84c9033606942e288c90ae2250c02a808507061f4c3bb879707823b441d1844f07e2063436740b9806207ac3fd80b902ad01160198139196500ce0198045129e04e60eb81e8808b00cc0db81ef008900ce0f7810f0066253c0e3804582b209bc464810f1732250c2298139008a13240f4404587660ec40f686091342260430f403382b211ac26284e3008a00cc20c839d051e1314087861307920ec42f281f705f904e61378b991286241c0ac81fd03ce187c3d08609027107f648387f30ffe1e6c38d81e71f5905660ac88c903df2ad40f4c0b51d05056613781e902b20ed40878f61127e211410c81ef1296037c48381f901ce07fc10e81c703ee255427a81fc83ff07e4388871914621e6c51a8b5905aa085452841fd9802038e0fc878f0f321e54518879b146a1c6c3d3821d01c6187a0f7cfd902b107a611c815983de07a40ac8e5d119107a60f7826f08d607fc0f481fd055e164c1604191839a06440e441fd9286015448381f904422ebc0fe41ff9ec2252c26181ff0cae23220ffc943074a09bc5a8877303fb1fdc0474159843207bc4a1826f1ec203344a58159120e2ac414141f78e2e31146e681fb01da320a0f4c1ef08d607a446441ef9286253c1c18b95178a1f4c4a58797019a11dc00884eb188a25520f4c5c903be04ba0f3c3a3075a351c4a541398d6e289c50b8ceb0aed000e09c8002830b061400141e3897e000a035c06b000504d609a80028307060c00141db8a32000a0eac51b0005048e0918002824b0494001402d8d3e00b20e6c6970059072634d802c837f1a6401641bb8d3a00b20dcc50f005906ce28b802c83630cfc01641af868200b20d6c3370059069e19a802c834314ac0164197865a00b20c9c3330059063634a802c83170cf401641898ce200b20c3c66f00590606339802c82fb3d340c041799a5e188208bcce9022d05de0008c9c82df08fc11e415d8ac6159a0acc2c30a6100e601c9042828705040a141518be6199207bc4f90d11018e07b8062829706bc3de414786da1b320a2c1d504d504fe18285d28047008c360410583b2041209ec28f03d104ce17f82628263043c7e6412d8a023242090c2af0c0d02960528414823f039c16340f781ee180424080a882333fd477d8e530c490456286802c821b0abc099815105b5042620c82fc8187030c17d41078806162206ac50b0059032e1a7800301aa032c25640d581aa26e2082c291020903fe08187551c8103f618284e081eb05dc00140f384fe17c2078c307127103be281800281db142400140eb8bde000a074c30105222d7c08240dd80de020206cc39703cd035e122895481a7232400088d4819305e400140c783a6250a060c4b1000502f628084bb1649023e5988942811b065c4a94079811a2322013c06f11aa043c3228835119601e44648001011e00b443d802711c20c2427a8687103a208c4128a350f9e1e9c59888cf0c7a2e342e3815911b6396c49c8b1f0ac610dc33081b7038a06f416086ad05462002013c06f11aa01e4464800110f61914016808f021e009c06580c080f301bc087802d0caa194c05e88e10e2e2a0c7468407090e031c060812d188617cc2f385e500f21a5c2458fd9073e384471982b301dd031e28084a91832310a05ec645005a073449c8661021e0c1c03788d509fa20943d380bd1792235c7ec8b31119d02f60878645005a) (ReplayFast.packedGroup 6 0x20344e48a31143e2adc2be82d10386137406d8157137d01b648f85210372035418b89c901ce19344058a310f3627c4188823880b7015c00d804500b601b404d810d1189026e022809b0c8e203451f84fd004e231a04dc52101aa235c53c906c80db006c02b805b001601141a78ae510461fdc27e861f0c1201b40df8181124a2104122810d00422412036cae5104613f41a78197032624944208905048a008202dc057003601b4022809b001601140588311032e064c0d288c7118a0a9412188d700de020415c88cf094e016a058c5210372035418b88d70c8e202c518879b04720c440c98bd9118901b600d806d008a026e11c83170372022632781bb1956204a036c01b00ae040450a800b156e404402281a5031e065c1a7806f010202cc27580b080af015c0228051021a21fa02bc23d15f6002c044801b00a201bc44281c1111e01b45e681c10c9209a45728817101a13c43fb871b156e156411182f31e1e015a04bc187036606fa044c04500e7025c09a405d83023ed2027c197023a1b541b2812b03e1009e0c0805c803701bc022801b021a01d200dc073008a002c040802711be014444c8089002a02044e3845101ce27940e0886d12ee0d3c559809b127203c43308323063a0c7c00d8d050b120e245bd811709e21bac2af86b7009d006e15284510f961f4c3cd801b0f2e05e461a409b8302065c15881ab01820c5426480c28113002c4f281c110da25dc4c880550676088a013c08100e2009c02880cd044a0d8c0e0865512720c44174808903362e644c9408983820c1c0448b9906462622044c891033a2222039c06f008a01cc087810d123901ce0328045021e02040448939054a01cc04d801581aa01c4253805b002a14cc0d2844301de072404ec1871785026e08788df0016279403280450102022449c82a500e60354240886d12ee01c44c880550676026c1b281c903760c5c1468189030e1824208822102762f0c0fa81e3059214d43b986588137011404bc1ad062e071a039c8df008a01c400589c700e601c404b831106ca0c5c0dc81c90312061c5e181e3088614d204bc177141102260cb81ca80e7271c0808991098e01541c18f770f3a1dc461a83c50a4201ca032c10f1e69011603780890102058c005804500a2026c03280d5012e0abc000819b04623c3444040978002066c416887f0612000468e8ad906320c6c60883f480cb0224028800b01020114000819b02c6026c18484ed00ca0abc508865b0cc222040c5868280cb00040cd809d061220b4442887f0c96202c40b880d14621e6c511872d147e03dc032840d1ca63fd424683eb0ed6057c0a187210e4a1acc1d480970ba209540de816e813700040cd88990b52380c32a81d308d22e5427687d5013628dc2938a2310fe0b2c720409d8706091c32340458112002c0b180510089026e000819b04323efc07081d30b520e0c5ca813f0f96026c49c40458102092c000819b0c96203451f8bc70c3a22040e9809d030a0a4c0224089806201440448259035e0354124864f101a0abc51f8231035106be1248647101a28fc0d482b703160604341408980de02220b2c0f7147e2adc50f8c87055a10b4178867f071606f432f86b8811300c4005825900a2220c4838081045e250c4aa81dd129609243238f0d14f220344918521147e07c418881b1035e090c044862d030a111c0b2867e83bb092406a84a7049e07747868922849f0614292422f857209220eec0d5030207f40ee81c8813b0ac411740738862005202bc6c30fd2015c039809d08a9090601388de847b01440cd416380a2058c03c887a82c7093c028800b02c608f4120819b04b7000406e424f80a2002c11e8163049e220a100c64d102e0804406424f927e211406e824583822b943fb861f0ba2193c713880b102e20340038a310d7a1c6c6d7804f043a31442be83e3078d08f60288249006208f411fc06f048908f6124816301ba002c000823c833719d444d416380160144127825901ba11ac000867501ae191c4068a3f178e2204158822f030a058c1ab806b0176004e05a801282c70004235867501ae191c4068a3f178e220440987a7156e205c38d880b146213ac07781e302c6096c1da819b047e13ca12dc88907060b94327417d8ba21b8c0be425984be0372058ca3f01621a1a127c05101ba0924125c001021e2262057c187015d09260198952848f203455b8a3f08f108f618481c1047a1f544148b42847f189c30f90111cb20bc433f83890c5a197c2f084270f121fa4220861115be377a117c11d045e0222058ca3f156e396433f82f10712197c33080b0847b288c21d835c83bb0a240d7808881370adc0c581dd05b2036c0f6809a844b01c40cb83628357065c17c419b83160c0a095c1b9062d032e2f385e50b5d03060cb81be80fb06940e4405d832e0722005c22500fa276c065894f001601743478fab0d2619a4153872f0479017603e89db00160302018c71701821a3a005c0cb129e002c48c8cb31d8e064c0cd400b801627640d588db12de21940188817101a1af438d8a1f00a201bc7638895137206642318c8d025601745b28224825706ac46d8031101628c44ad812a80bb01742b7412b80fa276c38b89350196253c0cb812a847301c41b241f18302072208ec2b10239072e158811d045e0c5c0718088829f))) (q (q (ReplayFast.packedGroup 6 0x264a011c029001600840028051004600ac161820e8047008c040402b876a07044df889b123e192c5728e27176620343fb836b03da2adc65289c901ca1612014c06f003600a4005802103820014003808109ea00ac3fa86271636187c6528437002224e4183866109fa0f2c55f88291046159439687cf04a63c3c11a80670c221ebc36440298052037200bc717002d00a601480510042002c0e0803913262e6444d40398052001c08680510042002c0e08219000a006c38b868d00d201ec044868f04a206fc0e68b99035a264429b8655046e123c01f82b3010e0fc2014c005005211ac2d583f7190100a60028081004615444f24023800e008400581c10432001400d87170d1a1a3c6e6808904a213ac15381bf039a06b429b857102a207b410e82290e25008600d80210052008c01d88e08047001c0028047001600a4010834f0036014403a80391cd2036c325880d10262adc3d3901100b22cc4011405980de216201cd05f0c96203401c861d1325011e0c98120807311fc32588130f4e35dc041861e805302e40034021800a001c00d87170d1a1a3c20d810d01120a9c0df8011039a0c440d6852900ba191402c88c5118e054415281ed13ed00260e08ae504d21fdc27a861f00420022011c64f101a034440987a7163628fc23284fd101628c45a08047037a07143138437004601dc1398f271a85008e40987a70c4e10dc40b86bd101628c41e980391b4a008c01440478c9e203406888130f4e189c327880d156e10b42a3809a804b060465280c080230604060400580160194798801b00ca002c0038051000a177c32485d11e1a204c0db81bd038a1e9c58d8011004a00ee734906c804b39a403a806f008e24ba008c00b0036036c324880d156e40442b1880b146a00ec40a87c3147e205c35e8a310022009483640db9cd22c2a068c4f502c9019600580070172043403240b9848202c601f8297089602ae0d280f506c500fe1b080b106d1001600580ab1e621c5c0038dcd0d1a002c00d805101560a9c38b868d03de043402c88cb106a21ec46288c70ba2191c0de8813000a00fa058c183034902ae003810d00160174032cab300e9017638b82411b9a1a341538059956a014e051818c808f065c0c0820916760adc09180ab0896038a012c00b0ac6160c00d8645000e0d3c4fa85c1002200e409d81671b4a112c0128047076a0ee40cf822b192900e6311803908410096058810b09ee008a008c5630022009201fc64d101a2adc0ae880b146a158c4fa8a1f14621c5c0ba84210d4a1a3c27581db190e020201ac939006706040cb80c103920d8c1b0815501f5005e0ed868e800f037400b8051110600cc01a80070036002c029803f120e32cc55a80b8807f192c4068a1f024e192c40987a710161e6c4a181e708fe187c304803f03d1014e441893f0432158c324880b102e20344098a350d7a2adc3d38585172a06dc0de81c5163632cc483802593ea17042318052802f01440198025000e006c03780810002005c442882d10fe191c2d183f5101a204c21c8a1f0f4e074c30f86090e5211fc30a8012805300a423080588067001c1248051156a004a012c025006a006c0288033047e01bc184807f0101009612480070432006c00580251f7e0144037808109e6035c00881d31bf628bc009402580de092401a800b0036001c040800100a2226c44c882d06123984008882903a637ec511872d09da39e470d835506ba2ee41088171062224e41c486cb00ba08cc0124035806a014438b806480f30d5c00940659b9a1a3434782eb01da056201ac25904b63d6400d806500de39a4040401f81ce0eea003c00700f22bec003c01b0016036c00f81c115ca00d4798864f0fee187c0688006803f007c12d825881b7092412d801f8016036c137801b003e00d657287f7163607042e88b410c9e389c405880d000e28c455b8b450b4617846828034803f01bc137801b003e036c005808115761c5c00d800b0d1e37343468089054e179c0288899002e074c43f81bf039a2acc0b085bb0a51036e13780510b4e004e051801281a30084124864d101a204c55b87a70c4e25f45c58cdd020e15843178943049219344068ab705e6204c3d388170e36202c3cd893f108a2684313861f03da07d421f860903e60d4c1f8401f803e096c01940b188ca153c17881471cb1026e327880d147e119455b88170d7a10b42c4858509ee15943638580803f007c58480d1003d00ce019801a803f002c00d8afb0066020400f806180a2035a00fc4f5003e0044032864f102e203440a88130e36287c51f80f70f861e9c620823b05e2348c232858f0c3e027c21386c50b1a09cc2af81710a960534525401f83820c2427a810301fe01846ea8e5b0e2620a40b484371342088c3968271003e095a019c0330119011606f81a50e2e0d8c02281bb0a221a3a044c68d1b9a1794153401b8062006a02dc2f700d501161b1836102fe03ea00dc01b03aa011200dc01b008a015e0d6844b038d006e022801b00ae016c058800b013602240c988e103820e3a044c8e10112247a058c09b00ae006c02d88e1001625ec29080d5139219344068ab7102e1c6c405879b03822d9408985850c5e05f204dc045021a015c00d805b11c2002c022891f00da0226044897b0622065c0d2893b01260a9432682431016) (ReplayFast.packedGroup 6 0x19f4049843d034a0c341b283a3053606841f8403980de044c0c082b1032e0854061402f80de26fc48f864d101a287c405879b0226040c04480a71e0a178a011c06f01520182010c06f004a0184012891f000a00bc470804f127601bc4df8021033619344058a3112b605d440a8777102e1c6c35e806d004625ec438807101d601ac29a80cb132610c42638055061a12045ef83c50db60e1401c402f828601bc10c811d02a20ed4085402580a2001401780250027038400980f6804b01bc038807d0c9e205c40688130d7a1c6c51f87a700e613f40128929120a231c4928841110202cc313894100aa2d94275843517be1aa404f867e80fb01c40378081026a01ac053864b1e1a20341bf8a1f011e231c498842b016501ae08180710226026c159813b026e062408a80ef00d601f204dc1210136040c0898143014202fc09a815306ea0ddc0c48466805f01bc089811d00ce028401780050152045c08e811300ce028420c80af05fa06cc30a8052815f02bc0648117023a044c03380a1083202fc0ac818901de119c06780b507a9033e08b806702260acc10381388153045c08e811300ce028420c8007015239d406782fc81ef03840f440f38146038a067c1a5012d008e08981b3030e02ac01140cb80e214cc02dc0710372016c18b81a50471008e079801a800b008c00280c58e2e1a3c0958efc8047001403789bd004601662a48952804700144f28023132201bc0e789bc804701bc00289bd0046279402c80a7138e04d4632808f127203c473d40a78206044c08085af020e02740d981090141023e03781130302065c0d580c304fe03fa02cc00500de26f402c8991087204c449c8a651a7d0166002814300de26f40898103026a0484050813d06fa0624233880508b60d5c07c404b94e62cc201dc09d19ed008e0d1800580de0014011805109e5008e037802302220204089803b0002192c40b8a2313da014444080e1093500ee00280230076192c40588130f361e9c0478051020601bc040888301c2079c0a9403b80de086401d8f8509e500ee037811300ce0474050837d022e029c04c813f0e2e0204325880b102e20343cd8a23143e012c01d800113da14ec4408c4714dd00ee0898f471906250c441846700de020409a81e70ff6081c082402380de0014040808d0076008c48f830900fd00ee002808d00de0204327880d147e008c48f8fe301fa2412011c023000a0234037864f102e1c6c620880d147e288c02880810002035c7e388850231008e002811d00ce033c011402f805e0314103812706e9008e03780810226035c3258aa100750016002871701ee1a3c0958dcd023603b410d8ab8800b03dc0378005122639a448f4005800a008c3258817102a204c38d87770f4e39a447080591eb100ee050837d0289008e03788d5130e3d6c327888f102e205402a86bd0e361ddc3e18a39007500160898103026a008c325880b101a1e6c50f80051cd2022404e85e3020220241d189c917de0314073889a8113040c089808901420df420c82fd1556032c4e440058c96203450f81030226050c09080a106fa051400281550312190c227862a828b13d45f88c2c804701bc09a8103022626fc32688130f4e008c786861f125e0dfc3048181032e047e2d780c2804701bc09a81030226050c09080bf013620840c484670045037605c80e1056a03741ba411b823e040c38b812b0d1e03b41bb801902a500ee21c805516a236946d0803a815f06840574111828a051c38b86910226044420b820281ef047405c8ab500ce0ad406e837501ed033e08e806f022600bc0628067040e02840678374822f019c08b41078226040c1d685e3020d02be105811a803702bc081801a82ab026c0558d6282a7044c2ce4139836a04dc12e8002809710e408e8113022e012c0504039807204e2002c22d0009054601c8204815302a400240d981b20012025c04b0009053613e8004801f003c002403d807a0012088c1110009051e2368004828b0a5400241439b16001209fc373000904f63af800482770514002406380c6001209ac13d000904ce3068004825f0744002412b83f60012093c16b0009048e194800482430794002402f805e001208fc3af0009010e0218004823b12e4002411b8b86001208bc41f0009044e1478004821704bc00241078af20012082c5b50009040e2148004820316b400240ff8ad6001207dc11b000903de2f68004817f02fc00240f587b20012074cf9b000903967c1800481c73de400240e19562001206fce6b000903760f0800481b7397400240d186420012060cd8f000902e6570800481570b8400240a78be60012050c597000902760eb800481370a7c00240998bf20012044c5950009021e2cc8004810715d400240778ae60012034c5c90009019e0ef800480cb172c002405d8b8e001202cc005051e264c30f805516a218240ad8220808f148408f403b87561b6c3b5816d0f66054a01cc57f000900ae31b82e68053062404e40238b4e2042010c0cf0b4e3e62003c1d9052212941b48197034a04cc05080a7020a17a40744005800a0024003401b854206cc1eb400b862202640d24009807e0a1c0558316800b0084014800b00360014004806f003600840058023007200ac4df40398052191401082190bae002c0e080050e2e0224100402b9576)) (q (ReplayFast.packedGroup 6 0x13ac27884f90e221c645d7853514620aac3bb821708623c9c63686b88023000c0a1801b00c203d2004c0090021002e003800a80230004003800f048207e400a803f006624e415280290e2e01ec095900d07c21c4426f81be801f001c06d800b818a2792004c00100de020427a8009000e002c598804b0fe618a43308a3514c6004449c400b80de020427a8009000e000c42788891322043c01d80348013001c120814d004224e2003c051000e002448f87170d1e04ac6e680ed19a1002600480310002000c00582190c8a001c004819b02922d04304819510e225ec1f381f703fa020431b8189043e050c07a400b8012002c38b812b1b9a04b400c8c42801700040038009002e066c001819512f62384033814d12760a9400781f701aa193c4058a31003e00b410a8191001601dc1f985e5003a0e74043402d8002000c0ca8639030e127c208808b1c6d007e00080d5000606540fe81bb0c7206b471b849e801f00040a6893b000627241d280e707a207b40f58311003e182400786ec803f019c0dd85210372122422587a5044e0d9c35e8a548033015c1de40178006264c02288ce801300040038003001207e4020864f10261e9c00b87170d1e04ac6e68627087224a455c82b1032e301a00bc0030c9e205c38d8993201a226a004c0030c9e20543bb80370032002400b80b111a9006600385de80231824008400780ea00040038b410c9207e402086091016205c38d8019003e00bc6f08000803f000c4448929032e06040f881fd0085006632488130f4e2cc400c4007800219140018195008e1924405880d147e00b400f8f0d0286001c43d8149007a02fc46b81f701aa064431b80e8803f011c00f887b029a220200fc649101a28fc016880b0f36007c05888c6803f00040a68197030207c410a8521003e235a016c003119e00b427e8006808f008405180e101c62cdc7264043808e262201ec0010f360e940f580e70121008633080208073000400189e5019a099a011c0031326008c096812b157100b600188cf029a24a2015cfbf01b60902012c0010e263782010c00301460384071806f016a014c0858e9d0fbe0e4c1ea8069185a2f0a00cc00300de39a44c340158006264c38b80030d1e04ac6e680ed1571003e00089931dae2722001c00f00a2000c06280030e2e1a3c27580150102191c4068a1f04760026000812b0e2e3734086868f0d1a002405880ed19a2310c0998ebf003210bc01040158002000c09587171b9a04343478009002a33c462e8c430032010462682b10302065c17c8315029d0056097802b00ce048a001c003001f01743294005816a1fe2001c0510002000c1da806f001e26f44368977000a22647df807503f200544e380e703fe0d240168939054a0092016c00101ce07e41a782e3032e07c42908c3502ee1e943d082d31e721af43c6863100bd00960bb82d2801f00a4086800f00de0094324880d102628fc3d384fd0c3e1824040802d005f0044440402d800200444928841043e2412012c00f0c92203451f801b0146050c027802d09d6078c07780251c0219fa012c001168201043048c4d0156061c04380d902520dd2007c02f004a003c470402f81e632ca007c00f00de01d4012887b11aa3c34463819703e2148406a8a7911ad003e0a1800f0036342c46386610c9a203451f8a4f005b01c402d80cb0a6a0f3c1e680a080070144001802d10da00144f288991f7e01d427a802f007624e41588038807700040fc866109fa05ec40e8829063e1c6c05b4039832e060417d812501ca2cda017c899000204c449c82a503f225dc67b827b033200bc3c7879914621c6c4ad82d31a920f4a017cf0717820df422780fb031200f2016ce69005303846bb402580ca019c06e80b90c7e0282010c751043d006e0518083016a0dea007c0c1001d000e03780031379003e03280dd01a1000e44789bf0c9e20344098a3f0f4e3a7404e8d5f10b2258c231858b0003010c0018001000b00ec65940018006003c0288003058601bc010810d0102035c00280250052031c01680011f8e221400d402d800600840378005018e193c40987a7101a28fc40b871b0226220c12c80550c3e13f41108609124607b4042802c805301bc001810d01ae020401480011f8e221450886490cc2205c40688131102288c51f87a7009201e2014c10300de000c15781130c9e20344098a3f0f4e096427e89230c3e062c0c08609023d0096001810d00de035c040808d00023f1c03f4021855e083403180ff19ad006e327880d147e205c38d8a2306aa2b647298ff5210e050427383eb0dee1c340268172800b034c43d4003800a0084012802100de26f402c80510042226400280a900de0184035800303c600a45e181b30036025c0fe814b034e084a001c005007201c4037802f01aa131c28980a505ee000a017c113000a018403880210a6a00bc05280290006104c20780bb01ca021a035c005004200e449c8071015224744f2806f137a005403589c701e22edc191406180e2062408a80ef039214d40d280ad038d00be0028021039a072429a81b3034a11145e140258e2e04b406f868c80430014018802080471c5c04c8094804300140378025004201847ac802311c2247c32688170e362d9435e880b146225ec0898071005e264c02a8bdf044207b401c893b02ea) (q (ReplayFast.packedGroup 2 0x1c00480030336003c0058023048200e40668edf0e2e1a3c09580bc8007002400380710006033412680a3006603841b1808112720c44132800d06460012001c0010012001c01581f9016201c433d8003032a22644c8886d12ee015476f89c703ee03540408027127219840a4801101e2009451f8685201a) (ReplayFast.packedGroup 0 0x510026043402880750002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h14 h24 h28 h44 h52 h54 h56 h58 h59 h63 h64 h74 h90 h92 h94 h122 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,Z940,Z1905,(R Z2801 u120 120)⟩,⟨⟨(R u71 Z320 71),Z3944,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),Z2170,(R (R (R Z3180 u54 54) u58 58) u64 64)⟩,⟨⟨Z546,Z4015,Z546,Z546⟩,Z1499,Z2358,Z3488⟩,⟨⟨Z797,(R Z4102 u63 63),Z797,Z797⟩,Z1724,Z2551,Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z995 u24 24) u28 28) u52 52),(R u37 (R u7 Z1962 7) 37),(R u56 (R (R (R Z2882 u24 24) u52 52) u54 54) 56)⟩,⟨⟨(R u71 Z362 71),(R Z3961 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1234 u120 120),Z2250,Z3317⟩,⟨⟨(R (R Z623 u5 5) u14 14),(R Z4049 u63 63),(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,(R Z1577 u63 63),Z2382,Z3524⟩,⟨⟨(R u1 Z825 1),Z4119,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1763,(R (R Z2615 u52 52) u59 59),Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3907,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,Z2033,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z3979 u14 14) u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z2269,Z3351⟩,⟨⟨(R u7 Z713 7),Z4066,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1595,Z2435,Z3601⟩,⟨⟨Z877,(R Z4139 u63 63),Z877,Z877⟩,(R (R Z1842 u44 44) u52 52),Z2681,Z3761⟩⟩,⟨⟨⟨Z187,Z3925,Z187,Z187⟩,(R Z1123 u94 94),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨Z497,Z3997,Z497,Z497⟩,(R Z1393 u123 123),(R u101 Z2313 101),Z3424⟩,⟨⟨(R u71 Z751 71),Z4084,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2488,Z3632⟩,⟨⟨Z906,Z4160,Z906,Z906⟩,(R u37 Z1876 37),(R u37 Z2719 37),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z948,(R u37 Z1910 37),Z2806⟩,⟨⟨(R u71 Z328 71),Z3948,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1175 71),(R (R Z2195 u44 44) u59 59),Z3192⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4036,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1515,Z2365,Z3500⟩,⟨⟨Z801,Z4106,Z801,Z801⟩,Z1729,(R (R (R Z2567 u52 52) u54 54) u58 58),Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1018 u92 92),(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z366 71),(R Z3966 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1251 57),Z2255,Z3321⟩,⟨⟨Z644,Z4053,Z644,Z644⟩,Z1581,Z2395,Z3530⟩,⟨⟨(R u65 Z845 65),Z4126,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1788,Z2621,Z3742⟩⟩,⟨⟨⟨Z155,Z3912,Z155,Z155⟩,Z1060,(R Z2058 u120 120),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3984,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1355,Z2275,Z3372⟩,⟨⟨(R u7 Z722 7),Z4070,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1603,(R (R Z2456 u44 44) u64 64),Z3608⟩,⟨⟨(R Z888 u26 26),Z4145,(R Z888 u26 26),(R Z888 u26 26)⟩,Z1846,Z2688,Z3769⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z3929,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1129,Z2112,(R u121 Z3136 121)⟩,⟨⟨Z509,Z4002,Z509,Z509⟩,Z1452,Z2325,Z3434⟩,⟨⟨Z768,Z4088,Z768,Z768⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u57 Z2499 57),Z3644⟩,⟨⟨(R u90 Z910 90),(R Z4167 u63 63),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u37 Z1885 37),(R u101 Z2736 101),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u101 Z1933 101),(R Z2832 u63 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3952,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1219,Z2203,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u74 Z583 74),Z4040,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1553,Z2370,Z3508⟩,⟨⟨Z806,Z4111,Z806,Z806⟩,Z1749,Z2580,Z3708⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3897 u14 14),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z1022 u92 92),Z2011,(R u57 Z2927 57)⟩,⟨⟨Z387,(R Z3970 u14 14),Z387,Z387⟩,(R u121 (R u90 Z1268 90) 121),Z2259,Z3328⟩,⟨⟨(R u74 Z683 74),Z4057,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1585,(R Z2408 u63 63),Z3574⟩,⟨⟨(R u65 Z853 65),(R Z4130 u63 63),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1814,(R Z2641 u123 123),Z3752⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,Z1076,(R u57 Z2067 57),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3988,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2284 37),Z3382⟩,⟨⟨(R u71 Z736 71),Z4074,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1609,Z2462,Z3613⟩,⟨⟨Z894,Z4150,Z894,Z894⟩,Z1865,(R Z2695 u120 120),Z3780⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3935,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z522,Z4006,Z522,Z522⟩,Z1472,Z2335,Z3443⟩,⟨⟨Z778,Z4092,Z778,Z778⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3653⟩,⟨Z919,(R u101 Z1891 101),Z2748,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,Z970,(R u101 Z1937 101),(R Z2855 u120 120)⟩,⟨⟨(R u7 Z338 7),Z3957,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1230 u120 120),(R Z2219 u123 123),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z612,Z4044,Z612,Z612⟩,Z1558,Z2374,Z3514⟩,⟨⟨Z811,Z4115,Z811,Z811⟩,Z1755,(R Z2592 u122 122),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,(R u56 Z2028 56),(R u121 Z2940 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z3974 u14 14),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u121 Z1276 121),Z2265,Z3336⟩,⟨⟨(R Z702 u94 94),Z4062,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1590,Z2420,Z3579⟩,⟨⟨Z865,Z4134,Z865,Z865⟩,Z1822,(R Z2646 u123 123),Z3757⟩⟩,⟨⟨⟨Z164,Z3921,Z164,Z164⟩,Z1103,(R u57 Z2080 57),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u74 Z488 74),Z3992,(R u74 Z488 74),(R u74 Z488 74)⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2304 101),Z3388⟩,⟨⟨(R u71 Z745 71),Z4079,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1630 u24 24) u64 64),(R Z2484 u128 128),Z3617⟩,⟨⟨(R u90 Z901 90),Z4155,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1869,Z2700,Z3786⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3939 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1161 71),(R u74 Z2152 74),Z3155⟩,⟨⟨Z535,Z4010,Z535,Z535⟩,(R Z1495 u94 94),Z2346,Z3470⟩,⟨⟨Z788,Z4098,Z788,Z788⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2529 121),Z3660⟩,⟨Z926,(R u101 Z1898 101),Z2796,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,Z943,(R u37 Z1906 37),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z321 71),Z3945,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),(R (R Z2191 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z551,(R Z4016 u63 63),Z551,Z551⟩,Z1502,Z2359,Z3489⟩,⟨⟨Z798,Z4103,Z798,Z798⟩,Z1726,(R (R (R Z2562 u52 52) u54 54) u58 58),Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z996 u24 24) u28 28) u52 52),(R u37 (R u7 Z1971 7) 37),(R (R u56 (R (R Z2883 u24 24) u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z3963 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1235,Z2251,Z3318⟩,⟨⟨Z628,Z4050,Z628,Z628⟩,(R Z1578 u63 63),Z2383,Z3525⟩,⟨⟨Z833,Z4120,Z833,Z833⟩,Z1765,(R (R Z2616 u52 52) u59 59),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3908,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,Z2048,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z431 65),Z3980,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1341,Z2271,Z3352⟩,⟨⟨(R u7 Z714 7),Z4067,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1597,Z2437,Z3602⟩,⟨⟨Z880,Z4140,Z880,Z880⟩,(R (R Z1843 u44 44) u52 52),Z2682,Z3762⟩⟩,⟨⟨⟨Z189,Z3926,Z189,Z189⟩,(R Z1124 u94 94),(R u121 Z2102 121),(R u57 Z3123 57)⟩,⟨⟨Z499,(R Z3998 u63 63),Z499,Z499⟩,Z1447,(R u101 Z2317 101),Z3427⟩,⟨⟨Z758,Z4085,Z758,Z758⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u57 Z2490 57),Z3633⟩,⟨⟨(R u90 Z907 90),(R Z4161 u63 63),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u37 Z1879 37),(R Z2722 u54 54),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,Z950,(R u37 Z1912 37),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z330 71),Z3949,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1209,Z2197,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4037,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1521 u14 14) u26 26),Z2367,Z3501⟩,⟨⟨Z802,Z4107,Z802,Z802⟩,Z1732,Z2568,Z3691⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3881,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1019,(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z368 71),(R Z3967 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1253 57),Z2256,Z3322⟩,⟨⟨(R Z647 u69 69),Z4054,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1582,Z2404,Z3531⟩,⟨⟨(R u65 Z847 65),Z4127,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1791,Z2624,Z3745⟩⟩,⟨⟨⟨Z156,Z3913,Z156,Z156⟩,Z1067,(R Z2060 u120 120),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3985,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1358,Z2276,Z3373⟩,⟨⟨(R u7 Z723 7),Z4071,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1604,(R (R Z2458 u44 44) u64 64),Z3610⟩,⟨⟨(R Z889 u26 26),(R Z4146 u63 63),(R Z889 u26 26),(R Z889 u26 26)⟩,Z1852,Z2689,Z3775⟩⟩,⟨⟨⟨Z287,Z3930,Z287,Z287⟩,(R u7 Z1141 7),Z2117,(R u121 Z3137 121)⟩,⟨⟨Z512,Z4003,Z512,Z512⟩,Z1468,Z2329,Z3436⟩,⟨⟨Z775,Z4089,Z775,Z775⟩,Z1659,(R u57 Z2503 57),Z3645⟩,⟨Z913,(R u37 (R Z1888 u5 5) 37),(R u101 Z2740 101),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u101 Z1934 101),Z2843⟩,⟨⟨Z334,Z3953,Z334,Z334⟩,Z1220,Z2205,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u74 Z585 74),Z4041,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1554,Z2371,Z3509⟩,⟨⟨Z807,Z4112,Z807,Z807⟩,Z1750,(R Z2588 u122 122),Z3710⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3898 u14 14),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1023,Z2022,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z398 1),(R Z3971 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 (R u90 Z1270 90) 121),Z2261,Z3331⟩,⟨⟨(R u74 Z685 74),Z4058,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1586,Z2411,Z3575⟩,⟨⟨(R u65 Z856 65),(R Z4131 u63 63),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1817,(R Z2642 u123 123),Z3753⟩⟩,⟨⟨⟨Z160,Z3918,Z160,Z160⟩,(R (R Z1098 u24 24) u54 54),(R u57 Z2070 57),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3989,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2285 37),Z3384⟩,⟨⟨(R u71 Z739 71),Z4076,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1627 u24 24) u28 28),Z2465,Z3614⟩,⟨⟨(R u90 Z895 90),Z4151,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1866,(R Z2696 u120 120),Z3782⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3936,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z523,Z4007,Z523,Z523⟩,Z1473,Z2340,Z3446⟩,⟨⟨(R Z780 u14 14),Z4093,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2519 121),Z3654⟩,⟨Z921,(R u101 Z1892 101),Z2784,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z973,(R u101 Z1939 101),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z339 7),Z3958,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1231 u120 120),(R Z2220 u123 123),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,Z1559,Z2375,Z3515⟩,⟨⟨(R u1 Z814 1),Z4116,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1758,Z2594,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3902,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1041,Z2029,(R u121 Z2941 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z3975 u14 14),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u121 Z1277 121),Z2266,Z3337⟩,⟨⟨Z705,Z4063,Z705,Z705⟩,Z1591,Z2427,Z3589⟩,⟨⟨Z868,Z4135,Z868,Z868⟩,Z1825,Z2675,Z3758⟩⟩,⟨⟨⟨Z183,Z3922,Z183,Z183⟩,Z1106,Z2086,Z3105⟩,⟨⟨Z493,Z3993,Z493,Z493⟩,(R (R Z1390 u92 92) u123 123),(R u101 Z2307 101),Z3390⟩,⟨⟨(R u71 Z746 71),Z4080,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1631 u24 24) u28 28) u64 64),(R Z2485 u128 128),Z3618⟩,⟨⟨Z903,Z4156,Z903,Z903⟩,Z1870,(R u37 Z2712 37),Z3789⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3940,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),(R u74 Z2156 74),Z3158⟩,⟨⟨Z540,Z4011,Z540,Z540⟩,(R Z1496 u94 94),(R Z2351 u14 14),Z3472⟩,⟨⟨Z790,Z4099,Z790,Z790⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2532 121),Z3661⟩,⟨Z932,(R u101 Z1899 101),Z2797,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,(R u37 Z1907 37),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z322 71),Z3946,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1172 71),(R (R Z2193 u44 44) u59 59),(R (R Z3183 u54 54) u58 58)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4034,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1504,Z2361,Z3491⟩,⟨⟨Z799,Z4104,Z799,Z799⟩,Z1727,(R (R (R Z2563 u52 52) u54 54) u58 58),Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1009,(R u37 (R u7 Z1973 7) 37),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z364 71),(R Z3964 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1248 57),Z2252,Z3319⟩,⟨⟨Z631,Z4051,Z631,Z631⟩,(R Z1579 u63 63),Z2386,Z3527⟩,⟨⟨(R u65 Z840 65),Z4122,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1773,(R (R Z2618 u52 52) u59 59),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3909,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1056,Z2052,Z3052⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3982,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1352,Z2272,Z3353⟩,⟨⟨(R u7 Z716 7),Z4068,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1598,Z2439,Z3603⟩,⟨⟨Z883,Z4141,Z883,Z883⟩,(R (R Z1844 u44 44) u52 52),Z2683,Z3763⟩⟩,⟨⟨⟨Z191,Z3927,Z191,Z191⟩,(R Z1127 u94 94),(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨⟨Z500,Z4000,Z500,Z500⟩,Z1448,(R u101 Z2320 101),Z3432⟩,⟨⟨Z764,Z4086,Z764,Z764⟩,(R (R Z1656 u94 94) u128 128),(R u57 Z2493 57),Z3635⟩,⟨⟨(R u90 Z908 90),Z4165,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u37 Z1880 37),(R u101 Z2729 101),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,(R u37 Z1914 37),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z331 71),Z3950,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1210,Z2200,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4038,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R (R Z1523 u14 14) u26 26),Z2368,Z3505⟩,⟨⟨Z803,Z4108,Z803,Z803⟩,Z1734,Z2573,Z3706⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3895,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1020 u92 92),(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z370 71),(R Z3968 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1254 57),Z2257,Z3324⟩,⟨⟨(R Z651 u69 69),Z4055,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1583,(R Z2406 u63 63),Z3534⟩,⟨⟨(R u65 Z849 65),Z4128,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1799,Z2626,Z3746⟩⟩,⟨⟨⟨Z157,Z3914,Z157,Z157⟩,(R Z1072 u69 69),(R Z2061 u120 120),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u74 Z479 74),Z3986,(R u74 Z479 74),(R u74 Z479 74)⟩,(R Z1362 u28 28),(R u37 Z2278 37),Z3375⟩,⟨⟨(R u7 Z725 7),Z4072,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1605,(R (R Z2460 u44 44) u64 64),Z3611⟩,⟨⟨Z891,Z4147,Z891,Z891⟩,Z1855,Z2693,Z3776⟩⟩,⟨⟨⟨Z293,Z3933,Z293,Z293⟩,(R u7 Z1143 7),Z2122,(R u121 Z3138 121)⟩,⟨⟨Z515,Z4004,Z515,Z515⟩,Z1469,Z2330,Z3437⟩,⟨⟨Z776,Z4090,Z776,Z776⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2506 57),Z3651⟩,⟨Z917,(R u101 Z1889 101),(R u101 Z2742 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,(R u101 Z1935 101),Z2847⟩,⟨⟨(R u7 Z335 7),Z3954,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1222,Z2209,Z3252⟩,⟨⟨(R Z597 u92 92),Z4042,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1555,Z2372,Z3510⟩,⟨⟨Z808,(R Z4113 u63 63),Z808,Z808⟩,Z1752,(R Z2589 u122 122),Z3712⟩⟩,⟨⟨⟨Z88,Z3899,Z88,Z88⟩,Z1025,(R u56 Z2023 56),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z401 1),(R Z3972 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u121 (R u90 Z1271 90) 121),Z2263,Z3333⟩,⟨⟨(R u74 Z691 74),Z4059,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1588,Z2414,Z3577⟩,⟨⟨Z859,Z4132,Z859,Z859⟩,Z1818,(R Z2644 u123 123),Z3754⟩⟩,⟨⟨⟨Z161,Z3919,Z161,Z161⟩,(R (R Z1100 u24 24) u54 54),(R u57 Z2074 57),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3990,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2291 37),Z3385⟩,⟨⟨(R u71 Z740 71),Z4077,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z2482 u128 128),Z3615⟩,⟨⟨Z897,(R Z4152 u63 63),Z897,Z897⟩,Z1867,(R Z2698 u120 120),Z3783⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3937 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),(R (R Z2142 u10 10) u58 58),(R u121 Z3149 121)⟩,⟨⟨Z525,Z4008,Z525,Z525⟩,Z1487,Z2341,Z3449⟩,⟨⟨(R Z782 u14 14),Z4094,(R Z782 u14 14),(R Z782 u14 14)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2523 121),Z3656⟩,⟨Z922,(R u101 Z1895 101),Z2786,Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,(R (R (R Z992 u24 24) u28 28) u52 52),(R u101 Z1941 101),(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z3959 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1232 u120 120),(R Z2221 u123 123),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4047,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1564,Z2377,Z3519⟩,⟨⟨(R u1 Z817 1),Z4117,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1760,Z2607,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3905,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1046 u5 5),(R u56 Z2030 56),(R u121 Z2942 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z3977 u14 14),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u121 Z1279 121),Z2267,Z3339⟩,⟨⟨(R u7 Z707 7),(R Z4064 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1592,Z2430,Z3591⟩,⟨⟨Z871,Z4137,Z871,Z871⟩,Z1831,Z2676,Z3759⟩⟩,⟨⟨⟨Z185,Z3923,Z185,Z185⟩,Z1112,(R u121 Z2093 121),(R u57 Z3110 57)⟩,⟨⟨Z494,Z3994,Z494,Z494⟩,(R (R Z1391 u92 92) u123 123),(R u101 Z2310 101),Z3401⟩,⟨⟨(R u71 Z748 71),Z4082,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1632 u24 24) u28 28) u64 64),(R Z2486 u128 128),Z3619⟩,⟨⟨(R u90 Z904 90),(R Z4157 u63 63),(R u90 Z904 90),(R u90 Z904 90)⟩,(R u37 Z1873 37),(R u37 Z2714 37),Z3792⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3941,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),(R u74 Z2161 74),Z3168⟩,⟨⟨Z541,Z4012,Z541,Z541⟩,(R Z1497 u94 94),(R Z2353 u14 14),Z3477⟩,⟨⟨Z791,Z4100,Z791,Z791⟩,Z1712,Z2537,Z3663⟩,⟨Z935,(R u101 Z1901 101),Z2798,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z947,(R u37 Z1909 37),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z327 71),Z3947,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),(R (R Z2194 u44 44) u59 59),(R (R (R Z3184 u54 54) u58 58) u64 64)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4035,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1509,Z2362,Z3498⟩,⟨⟨Z800,Z4105,Z800,Z800⟩,Z1728,(R (R Z2565 u52 52) u58 58),Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1017 u92 92),(R u37 (R u7 Z1974 7) 37),(R (R u56 (R (R (R Z2885 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z3965 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1250 57),Z2254,Z3320⟩,⟨⟨Z635,Z4052,Z635,Z635⟩,Z1580,Z2389,Z3528⟩,⟨⟨(R u65 Z843 65),Z4123,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1787,(R (R Z2619 u52 52) u59 59),Z3739⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,Z1058,Z2055,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3983,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1353,Z2273,Z3359⟩,⟨⟨(R u7 Z720 7),Z4069,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1600,Z2450,Z3604⟩,⟨⟨(R Z886 u26 26),Z4144,(R Z886 u26 26),(R Z886 u26 26)⟩,Z1845,Z2687,Z3764⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3928,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1128 u94 94),(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨⟨Z503,Z4001,Z503,Z503⟩,Z1451,(R u101 Z2322 101),Z3433⟩,⟨⟨Z765,Z4087,Z765,Z765⟩,(R (R Z1657 u92 92) u128 128),(R u57 Z2497 57),Z3639⟩,⟨⟨Z909,(R Z4166 u63 63),Z909,Z909⟩,(R u37 Z1883 37),(R u101 Z2732 101),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R u101 Z1932 101),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z332 71),Z3951,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1213,Z2201,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u74 Z573 74),Z4039,(R u74 Z573 74),(R u74 Z573 74)⟩,(R (R Z1526 u14 14) u26 26),Z2369,Z3506⟩,⟨⟨Z804,Z4109,Z804,Z804⟩,Z1735,Z2579,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3896,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1021 u92 92),(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z386,(R Z3969 u14 14),Z386,Z386⟩,(R u121 (R u90 Z1265 90) 121),Z2258,Z3327⟩,⟨⟨(R u74 Z679 74),Z4056,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1584,(R Z2407 u63 63),Z3572⟩,⟨⟨(R u65 Z851 65),Z4129,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1813,Z2627,Z3750⟩⟩,⟨⟨⟨Z158,Z3915,Z158,Z158⟩,(R Z1075 u69 69),Z2064,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3987,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2281 37),Z3380⟩,⟨⟨(R u71 Z733 71),Z4073,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1606,(R (R Z2461 u44 44) u64 64),Z3612⟩,⟨⟨(R u90 Z892 90),Z4148,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1861,(R Z2694 u120 120),Z3778⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3934,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1145 7),(R (R Z2138 u44 44) u58 58),(R u121 Z3142 121)⟩,⟨⟨Z519,Z4005,Z519,Z519⟩,Z1470,Z2332,Z3439⟩,⟨⟨Z777,Z4091,Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),Z2511,Z3652⟩,⟨Z918,(R u101 Z1890 101),(R u101 Z2745 101),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,(R u101 Z1936 101),Z2850⟩,⟨⟨(R u7 Z336 7),Z3955,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1225,(R Z2217 u123 123),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z599,Z4043,Z599,Z599⟩,Z1556,Z2373,Z3512⟩,⟨⟨Z810,Z4114,Z810,Z810⟩,Z1754,(R Z2591 u122 122),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3900,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1028,(R u56 Z2025 56),(R u121 Z2939 121)⟩,⟨⟨(R Z410 u10 10),(R Z3973 u14 14),(R Z410 u10 10),(R Z410 u10 10)⟩,(R u121 Z1274 121),Z2264,Z3335⟩,⟨⟨(R u74 Z696 74),Z4060,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1589,Z2418,Z3578⟩,⟨⟨Z864,Z4133,Z864,Z864⟩,Z1819,(R Z2645 u123 123),Z3756⟩⟩,⟨⟨⟨Z163,Z3920,Z163,Z163⟩,(R (R Z1102 u24 24) u54 54),(R u57 Z2076 57),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3991,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1384,Z2299,Z3386⟩,⟨⟨(R u71 Z742 71),(R Z4078 u63 63),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1629 u28 28) u64 64),Z2483,Z3616⟩,⟨⟨(R u90 Z899 90),Z4153,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1868,(R Z2699 u120 120),Z3784⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3938 u63 63),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1158 71),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z529,Z4009,Z529,Z529⟩,(R Z1494 u94 94),Z2343,Z3469⟩,⟨⟨Z787,Z4097,Z787,Z787⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2525 121),Z3658⟩,⟨Z924,(R u101 Z1896 101),Z2788,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z994 u28 28) u52 52),Z1958,(R (R u56 (R (R (R Z2881 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z3960 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1233 u120 120),(R Z2222 u123 123),(R Z3263 u123 123)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4048,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1565,Z2380,Z3521⟩,⟨⟨(R u1 Z821 1),Z4118,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1762,Z2613,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3906,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1049 u5 5),(R u56 Z2031 56),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z424 65),(R Z3978 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1280 121),Z2268,Z3341⟩,⟨⟨(R u7 Z710 7),Z4065,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1594,Z2432,Z3598⟩,⟨⟨Z876,Z4138,Z876,Z876⟩,(R (R Z1839 u44 44) u52 52),Z2677,Z3760⟩⟩,⟨⟨⟨Z186,Z3924,Z186,Z186⟩,Z1115,(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,(R (R Z1392 u92 92) u123 123),(R u101 Z2311 101),Z3403⟩,⟨⟨(R u71 Z749 71),Z4083,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1653 u92 92) u94 94),(R Z2487 u128 128),Z3620⟩,⟨⟨(R u90 Z905 90),Z4159,(R u90 Z905 90),(R u90 Z905 90)⟩,(R u37 Z1875 37),(R u37 Z2716 37),Z3801⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3943,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),(R Z2164 u122 122),(R (R (R Z3179 u54 54) u58 58) u64 64)⟩,⟨⟨Z545,Z4014,Z545,Z545⟩,(R Z1498 u94 94),(R Z2354 u14 14),Z3479⟩,⟨⟨Z794,(R Z4101 u63 63),Z794,Z794⟩,Z1723,Z2541,Z3665⟩,⟨Z938,(R u101 (R Z1904 u69 69) 101),Z2799,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
