import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2287668 : Store4 := (node (node (node (node (node (lf 286725) (lf 140200551833775) (lf 1657386792662171696) (lf 117659019165736)) (node (lf 1252017190694215698) (lf 14832738445) (lf 3547567) (lf 109964048269376)) (node (lf 3422855203) (lf 136903762043033) (lf 3424597) (lf 3422855203)) (node (lf 62126769446953) (lf 1013431976714698912) (lf 3473791) (lf 62126769446953))) (node (node (lf 40133852274697) (lf 680003) (lf 3080313) (lf 14362706006)) (node (lf 119307280507029) (lf 62128917192721) (lf 3522841) (lf 17046683715)) (node (lf 56627600613411) (lf 6241869907) (lf 3440993) (lf 56627600613411)) (node (lf 12148048020) (lf 131407277777095) (lf 16912539772) (lf 12148048020))) (node (node (lf 1302673) (lf 1035941177416278150) (lf 2072701) (lf 15033860192)) (node (lf 6375612447) (lf 51132995624981) (lf 3178801) (lf 16912449615)) (node (lf 1333088032240467976) (lf 121510733455517) (lf 3211631) (lf 1333088032240467976)) (node (lf 16980074677) (lf 7449960491) (lf 126454038577176) (lf 16980074677))) (node (node (lf 5570207763) (lf 1925325) (lf 17114710238) (lf 16107618416)) (node (lf 53330676293649) (lf 1540282755446259734) (lf 3408201) (lf 131956428636256)) (node (lf 8707655931444491223180) (lf 105785658228184424664121374) (lf 3473785) (lf 8707655931444491223180)) (node (lf 35738356244511) (lf 69826572574767) (lf 14362574934) (lf 35738356244511)))) (node (node (node (lf 1335431) (lf 1581121) (lf 1085498367919587536) (lf 136350717116456)) (node (lf 118209782210711) (lf 909391) (lf 3211535) (lf 123158187999296)) (node (lf 11208532131) (lf 136903762026697) (lf 3408215) (lf 11208532131)) (node (lf 132503030849709) (lf 1892515) (lf 11275395112) (lf 132503030849709))) (node (node (lf 9740205152083120300036) (lf 5704851525) (lf 2040040) (lf 16644407416)) (node (lf 720660063086346376) (lf 132506252353741) (lf 3178785) (lf 123158724870216)) (node (lf 100616656707747) (lf 122060556427418) (lf 3539297) (lf 100616656707747)) (node (lf 12752183446) (lf 132506789404873) (lf 11543969816) (lf 12752183446))) (node (node (lf 1187857) (lf 1477224663142154308) (lf 208915598884956) (lf 16912908412)) (node (lf 12819112095) (lf 1531274456545771540) (lf 3277119) (lf 126458065109076)) (node (lf 97318121824393) (lf 121510330736797) (lf 3375473) (lf 97318121824393)) (node (lf 12953493677) (lf 1941613) (lf 139648178307096) (lf 12953493677))) (node (node (lf 46730922074117) (lf 128657491869900) (lf 140203706269886) (lf 105565599039546)) (node (lf 106113677910173) (lf 122060287959190) (lf 3539273) (lf 138553901154406)) (node (lf 7449468971) (lf 8265145767599913156766) (lf 3219847) (lf 7449468971)) (node (lf 69823216705583) (lf 110621361578709332567638062) (lf 16644276344) (lf 69823216705583)))) (node (node (node (lf 4630683653) (lf 175926223028256) (lf 1085498367650955440) (lf 1491116)) (node (lf 18143619768341) (lf 1958095) (lf 3326223) (lf 138551351017536)) (node (lf 2751766563) (lf 123709622395033) (lf 3178845) (lf 2751766563)) (node (lf 132503030833321) (lf 23891640356) (lf 12886007872) (lf 132503030833321))) (node (node (lf 110512261243017) (lf 13691846853) (lf 16712007896) (lf 12483723322)) (node (lf 972865490711134344) (lf 132506252353681) (lf 3326247) (lf 138551887888456)) (node (lf 127005875364007) (lf 68725718605909) (lf 3457381) (lf 127005875364007)) (node (lf 1531963) (lf 136905372803273) (lf 105563317338136) (lf 1531963))) (node (node (lf 3288604689) (lf 114912455614661) (lf 2089087) (lf 1491011)) (node (lf 14966579351) (lf 990910679573102740) (lf 3440961) (lf 139652204838996)) (node (lf 1044931881915957412) (lf 1826911) (lf 3482023) (lf 1044931881915957412)) (node (lf 16980123805) (lf 8389533805) (lf 1491100) (lf 16980123805))) (node (node (lf 117110136316053) (lf 6241755205) (lf 3252619) (lf 116560715481146)) (node (lf 88521223381137) (lf 119311441764553) (lf 3260747) (lf 138555109113976)) (node (lf 12819243183) (lf 53332690051105) (lf 3441021) (lf 12819243183)) (node (lf 106115691372719) (lf 8855513644349823500462) (lf 12080971816) (lf 106115691372719)))) (node (node (node (lf 1630343) (lf 12953575601) (lf 203417839091762) (lf 13423181896)) (node (lf 1261021641035644936) (lf 62128917192781) (lf 3277079) (lf 15033172035)) (node (lf 99517413499043) (lf 8265118743802991411352) (lf 3318163) (lf 99517413499043)) (node (lf 132503030800529) (lf 196819964190790) (lf 15033491552) (lf 132503030800529))) (node (node (lf 112710479126669) (lf 12027736546106405347394) (lf 8389615675) (lf 1474639)) (node (lf 14832345237) (lf 6107619411) (lf 3522857) (lf 14362001487)) (node (lf 22542605918217) (lf 68725718556749) (lf 3424615) (lf 22542605918217)) (node (lf 11585104749883086422042) (lf 1117024664621465800) (lf 13892780056) (lf 11585104749883086422042))) (node (node (lf 11879456905) (lf 8560262142083443769480) (lf 1720444884832075838) (lf 14228570196)) (node (lf 53330676293663) (lf 1761367) (lf 3547567) (lf 136353804124246)) (node (lf 1342104577880973346) (lf 69825498701855) (lf 3375481) (lf 1342104577880973346)) (node (lf 16979959965) (lf 139104396091565) (lf 13423050824) (lf 16979959965))) (node (node (lf 1237015) (lf 14832738501) (lf 3416479) (lf 131953878499386)) (node (lf 106113677861009) (lf 136904298930391) (lf 3211601) (lf 106113677861009)) (node (lf 1450033) (lf 1585320401323032608) (lf 3359103) (lf 1450033)) (node (lf 105015911309471) (lf 62129856946257) (lf 11274838056) (lf 105015911309471))))) (node (node (node (node (lf 286739) (lf 140200551833759) (lf 1657386792661942320) (lf 123156577386536)) (node (lf 1252047977422446610) (lf 663631) (lf 3178761) (lf 12885549120)) (node (lf 2886000675) (lf 123709622493385) (lf 3473749) (lf 2886000675)) (node (lf 62126769446929) (lf 1013431976446263456) (lf 3506559) (lf 62126769446929))) (node (node (lf 40134926016521) (lf 1613893) (lf 3080313) (lf 15033794656)) (node (lf 88520954929289) (lf 101553310987325458780586000) (lf 3195163) (lf 13422420040)) (node (lf 56628003282983) (lf 6241869851) (lf 3473761) (lf 56628003282983)) (node (lf 105015642742935) (lf 131407277777063) (lf 17046757502) (lf 105015642742935))) (node (node (lf 1433745) (lf 1035945575865442438) (lf 68727732019293) (lf 15436513382)) (node (lf 4228112407) (lf 46734814781461) (lf 3260721) (lf 17046683727)) (node (lf 1333091880732508168) (lf 139103322218709) (lf 3285391) (lf 1333091880732508168)) (node (lf 12550774941) (lf 13355992209000642732074) (lf 131951596797976) (lf 12550774941))) (node (node (lf 3422740499) (lf 1794255) (lf 17114710206) (lf 16644489336)) (node (lf 10625612834976808763408) (lf 122610110881943) (lf 3424585) (lf 136354475212896)) (node (lf 3288719403) (lf 140202833862875) (lf 3506553) (lf 3288719403)) (node (lf 69823350956091) (lf 69826438324327) (lf 15033663584) (lf 69823350956091)))) (node (node (node (lf 1327238) (lf 35738356162593) (lf 1085498367919587504) (lf 138549740404776)) (node (lf 819742003801809030) (lf 1712335) (lf 3244303) (lf 126456722931776)) (node (lf 1351843) (lf 119311307448473) (lf 3424599) (lf 1351843)) (node (lf 106114751783081) (lf 15705358498) (lf 1409159) (lf 106114751783081))) (node (node (lf 92919001391241) (lf 4899512325) (lf 2040024) (lf 16912842876)) (node (lf 7969714099905612644488) (lf 132506252353737) (lf 3277089) (lf 126457259802696)) (node (lf 100617059377319) (lf 1810525) (lf 3375461) (lf 100617059377319)) (node (lf 12282282134) (lf 132506789404841) (lf 12080840728) (lf 12282282134))) (node (node (lf 2214731785) (lf 1477220814650114056) (lf 1711436586065690716) (lf 17047126142)) (node (lf 14966595743) (lf 1531270608053633044) (lf 3350935) (lf 131955623329876)) (node (lf 128104447402121) (lf 139103053717661) (lf 3408241) (lf 128104447402121)) (node (lf 12953493661) (lf 7584194667) (lf 11275567144) (lf 12953493661))) (node (node (lf 1243039678052057092) (lf 5436448837) (lf 3187075) (lf 12482797626)) (node (lf 123705863954589) (lf 118761685827734) (lf 3162443) (lf 136355548954736)) (node (lf 4228243495) (lf 9371954918371161129118) (lf 3375485) (lf 4228243495)) (node (lf 69823216705567) (lf 140203907735787) (lf 16912711804) (lf 69823216705567)))) (node (node (node (lf 1122439) (lf 1441187619047604256) (lf 1085497268139327664) (lf 12483657786)) (node (lf 13745439023113) (lf 1712209) (lf 3227925) (lf 139650862661696)) (node (lf 2751766533) (lf 136904298930329) (lf 3277149) (lf 2751766533)) (node (lf 132503030833297) (lf 23891312676) (lf 13422878792) (lf 132503030833297))) (node (node (lf 756688309946753158) (lf 14228750533) (lf 8523849851) (lf 12886376512)) (node (lf 972865490711117960) (lf 5839167571) (lf 3375401) (lf 139651399532616)) (node (lf 6715398561535624495238) (lf 53332555767885) (lf 3506533) (lf 6715398561535624495238)) (node (lf 11585104751532957909034) (lf 136905372803241) (lf 10201096216) (lf 11585104751532957909034))) (node (node (lf 5436088337) (lf 110514274869385) (lf 69827243663455) (lf 13423263816)) (node (lf 14966841503) (lf 120960776315028) (lf 3473729) (lf 123159664394326)) (node (lf 1044928033423917192) (lf 53332690034775) (lf 3359091) (lf 1044928033423917192)) (node (lf 12148121757) (lf 68727060930637) (lf 12483526714) (lf 12148121757))) (node (node (lf 117110136348821) (lf 7315497029) (lf 3285391) (lf 117660227125306)) (node (lf 123705863938201) (lf 136903762043093) (lf 3293515) (lf 139654620758136)) (node (lf 12819226791) (lf 1585320401457348688) (lf 3473789) (lf 12819226791)) (node (lf 106115691372703) (lf 9372026984762365821102) (lf 12215189544) (lf 106115691372703)))) (node (node (node (lf 1122313) (lf 106115624206496) (lf 2039929) (lf 1409103)) (node (lf 1261025489527685128) (lf 62128917192777) (lf 3375385) (lf 16107044931)) (node (lf 99517413531813) (lf 9150562459341049888920) (lf 3342687) (lf 99517413531813)) (node (lf 3959840803) (lf 196819964190758) (lf 15436144742) (lf 3959840803))) (node (node (lf 112161730035853) (lf 12027736550504854511682) (lf 8523833451) (lf 1695924)) (node (lf 2214846491) (lf 5839151123) (lf 3195179) (lf 15033172047)) (node (lf 26940786663433) (lf 12839366271999406669900) (lf 3457383) (lf 26940786663433)) (node (lf 12953542813) (lf 1925227) (lf 116558433779736) (lf 12953542813))) (node (node (lf 7674638256168252833928) (lf 876621) (lf 1720444884831944766) (lf 14362787926)) (node (lf 35736342700049) (lf 1540282755446358086) (lf 3227975) (lf 138552827412566)) (node (lf 1342130966160039970) (lf 69825364451415) (lf 3408249) (lf 1342130966160039970)) (node (lf 1135012671697289372) (lf 1957999) (lf 1278031) (lf 1135012671697289372))) (node (node (lf 17044108140563) (lf 15906480325) (lf 3449251) (lf 138550948364346)) (node (lf 123705863905425) (lf 123709622509721) (lf 3342673) (lf 123705863905425)) (node (lf 35737416622121) (lf 123709622460577) (lf 3383707) (lf 35737416622121)) (node (lf 140200551866551) (lf 62129856946225) (lf 109962437656616) (lf 140200551866551))))) (node (node (node (node (lf 548883) (lf 7084410014100092207262) (lf 1657386792527724592) (lf 126455112319016)) (node (lf 100615985504407) (lf 647239) (lf 3227913) (lf 116561118134336)) (node (lf 3422871587) (lf 136904298930389) (lf 3490133) (lf 3422871587)) (node (lf 11216124826914795094032) (lf 1013430876934635680) (lf 10201653272) (lf 11216124826914795094032))) (node (node (lf 40134926082057) (lf 46734412161093) (lf 3080313) (lf 15436447846)) (node (lf 119307817394327) (lf 101553901283135817486237712) (lf 3244315) (lf 116561655005256)) (node (lf 1324083581899038754) (lf 6376087579) (lf 3490145) (lf 1324083581899038754)) (node (lf 104465886920854) (lf 1071984270166769830) (lf 10470227992) (lf 104465886920854))) (node (node (lf 1433759) (lf 1646665) (lf 1711436586065690716) (lf 16107602032)) (node (lf 6375596055) (lf 51132995510293) (lf 3309873) (lf 117661971955796)) (node (lf 1333091880732491784) (lf 123709890928797) (lf 3309935) (lf 1333091880732491784)) (node (lf 16980074669) (lf 16040960235) (lf 136349643374616) (lf 16980074669))) (node (node (lf 1220629) (lf 1925327) (lf 17114579134) (lf 16912924796)) (node (lf 10625756950164884619280) (lf 122060287959238) (lf 3457353) (lf 131956831289446)) (node (lf 3288719399) (lf 140202833862871) (lf 3539321) (lf 3288719399)) (node (lf 69823350956079) (lf 69826438291503) (lf 15436316774) (lf 69823350956079)))) (node (node (node (lf 1409359877) (lf 1441187619047604256) (lf 8892402629997261095088) (lf 139649252048936)) (node (lf 963857191877664902) (lf 1695943) (lf 3260687) (lf 131954281152576)) (node (lf 1368227) (lf 136903762026649) (lf 3473751) (lf 1368227)) (node (lf 132503030849705) (lf 7315431461) (lf 1474695) (lf 132503030849705))) (node (node (lf 110511187435657) (lf 5704884293) (lf 16712007896) (lf 17047060606)) (node (lf 972865490711134356) (lf 123709085524113) (lf 3457315) (lf 131954818023496)) (node (lf 127005875314855) (lf 53332555817045) (lf 3391845) (lf 127005875314855)) (node (lf 104465886920854) (lf 136904835915977) (lf 12215058456) (lf 104465886920854))) (node (node (lf 3288473609) (lf 1477224663142154248) (lf 208915598770268) (lf 12483739706)) (node (lf 12819095707) (lf 12544200348022960848916) (lf 3375425) (lf 136353669906516)) (node (lf 128104984289445) (lf 9298167940976811278492) (lf 3441009) (lf 128104984289445)) (node (lf 12953428125) (lf 68727060930667) (lf 1409180) (lf 12953428125))) (node (node (lf 99516339658901) (lf 6241787981) (lf 3195139) (lf 109963645616186)) (node (lf 106113677910169) (lf 122060220711062) (lf 3195211) (lf 138554572243056)) (node (lf 7449468967) (lf 1843297) (lf 3391869) (lf 7449468967)) (node (lf 11732417495893935505438) (lf 140203907735783) (lf 17046929534) (lf 11732417495893935505438)))) (node (node (node (lf 1237127) (lf 1441187619047604256) (lf 1007699) (lf 12886310976)) (node (lf 18143619751945) (lf 53331750395977) (lf 3211543) (lf 14227767363)) (node (lf 95119098552483) (lf 136903761928345) (lf 3211615) (lf 95119098552483)) (node (lf 106114751733905) (lf 195720318058532) (lf 14228185172) (lf 106114751733905))) (node (node (lf 900812294115631238) (lf 1630279) (lf 8389615723) (lf 1474627)) (node (lf 1270064574955216914) (lf 6107603027) (lf 3408169) (lf 14227767375)) (node (lf 8486285992611741450374) (lf 68725987057749) (lf 3359079) (lf 8486285992611741450374)) (node (lf 11585104751532957909018) (lf 132506789159081) (lf 109961363914776) (lf 11585104751532957909018))) (node (node (lf 5436219409) (lf 128107668906181) (lf 69826438225983) (lf 1491023)) (node (lf 1318945) (lf 118761551593620) (lf 3506497) (lf 126458199326806)) (node (lf 1044931881915957384) (lf 69825498701915) (lf 3391859) (lf 1044931881915957384)) (node (lf 16980025517) (lf 8389501005) (lf 12886179904) (lf 16980025517))) (node (node (lf 116558702772373) (lf 7315628109) (lf 3326211) (lf 123157785346106)) (node (lf 106113677893777) (lf 119311441764505) (lf 3342667) (lf 139654889193596)) (node (lf 16040452263) (lf 1585320401457348640) (lf 3506557) (lf 16040452263)) (node (lf 140200686117047) (lf 9372022478413690945710) (lf 102265856147496) (lf 140200686117047)))) (node (node (node (lf 22541666164741) (lf 565315) (lf 3080313) (lf 1695916)) (node (lf 1261025489527668744) (lf 53331750363153) (lf 3408153) (lf 16643981379)) (node (lf 98967590576290) (lf 1794139) (lf 3375457) (lf 98967590576290)) (node (lf 3959840787) (lf 196819494158374) (lf 16107233392) (lf 3959840787))) (node (node (lf 253969) (lf 127008023060679) (lf 8523833435) (lf 14228553812)) (node (lf 2214846487) (lf 1744981) (lf 3309867) (lf 16107044943)) (node (lf 26940786647049) (lf 12839492374438441861196) (lf 3506535) (lf 26940786647049)) (node (lf 12550840493) (lf 7449976939) (lf 117657945423896) (lf 12550840493))) (node (node (lf 1543675923) (lf 12175328519692063703106) (lf 1720444884026638398) (lf 15033876576)) (node (lf 53328528744465) (lf 1540282755446358038) (lf 3342663) (lf 139652339056726)) (node (lf 1342130966965370923) (lf 69825364418591) (lf 3424633) (lf 1342130966965370923)) (node (lf 1564735) (lf 69826572574827) (lf 1695900) (lf 1564735))) (node (node (lf 47830433718291) (lf 13758931085) (lf 3482023) (lf 139650460008506)) (node (lf 1335331) (lf 136903762043081) (lf 3375445) (lf 1335331)) (node (lf 62126769446959) (lf 1013431976714764496) (lf 3408255) (lf 62126769446959)) (node (lf 140200551866543) (lf 62129856716849) (lf 11274936360) (lf 140200551866543))))) (node (node (node (node (lf 1161964990027153412) (lf 9371810785588751483038) (lf 132507192074417) (lf 131952670539816)) (node (lf 118209782161559) (lf 778319) (lf 3162383) (lf 117660629778496)) (node (lf 10699336765825203077155) (lf 123709622493337) (lf 3359063) (lf 10699336765825203077155)) (node (lf 97318524526761) (lf 1925351) (lf 1278087) (lf 97318524526761))) (node (node (lf 9740205143287027277828) (lf 5167980613) (lf 16712007896) (lf 16107536496)) (node (lf 119307280507017) (lf 101553901350691461298487312) (lf 3326235) (lf 117661166649416)) (node (lf 1324114368627269666) (lf 14967087323) (lf 3514795) (lf 1324114368627269666)) (node (lf 12752183462) (lf 136905372803303) (lf 92369177608216) (lf 12752183462))) (node (node (lf 927837191354318982) (lf 44535120453701) (lf 208915598884972) (lf 16644472952)) (node (lf 10805829783) (lf 1531274456545771588) (lf 3359035) (lf 123159530176596)) (node (lf 92919941079177) (lf 123709890863261) (lf 3342703) (lf 92919941079177)) (node (lf 16980074653) (lf 1941739) (lf 138548666662936) (lf 16980074653))) (node (node (lf 46730922074131) (lf 1925339) (lf 140203706269886) (lf 17047142526)) (node (lf 88521357631641) (lf 999917878962077846) (lf 3490121) (lf 136354877866086)) (node (lf 7449485359) (lf 140202833862815) (lf 3187075) (lf 7449485359)) (node (lf 69823350956063) (lf 110620845065368920025317422) (lf 16107405424) (lf 69823350956063)))) (node (node (node (lf 2483200005) (lf 175926223028272) (lf 1085498367919390896) (lf 1474732)) (node (lf 1253401) (lf 1827023) (lf 3293455) (lf 136352327729216)) (node (lf 1351717) (lf 136904298930377) (lf 3490135) (lf 1351717)) (node (lf 97318390276241) (lf 23891640388) (lf 1491079) (lf 97318390276241))) (node (node (lf 110512261177481) (lf 5704818693) (lf 16712007896) (lf 1491124)) (node (lf 972861642219094152) (lf 132505178546321) (lf 3227943) (lf 136352864600136)) (node (lf 127005875298467) (lf 68725987057755) (lf 3424613) (lf 127005875298467)) (node (lf 104465886920854) (lf 136904835915945) (lf 102264782405656) (lf 104465886920854))) (node (node (lf 5435957257) (lf 1477224663142137864) (lf 16980476124) (lf 12886392896)) (node (lf 12819095703) (lf 1531274456545656852) (lf 3408193) (lf 138552693194836)) (node (lf 792726454291169416) (lf 9298154428528259072156) (lf 3457393) (lf 792726454291169416)) (node (lf 16980123821) (lf 8389501035) (lf 1474716) (lf 16980123821))) (node (node (lf 117108525703317) (lf 7315529805) (lf 3227907) (lf 12482895930)) (node (lf 123705863954585) (lf 123709622509781) (lf 3244363) (lf 139654083887216)) (node (lf 7449600047) (lf 53332690051153) (lf 3416479) (lf 7449600047)) (node (lf 106115691405495) (lf 140203907735727) (lf 11544100904) (lf 106115691405495)))) (node (node (node (lf 1368199) (lf 175926222913568) (lf 679987) (lf 1409091)) (node (lf 1261025489527685140) (lf 62127843418185) (lf 3227927) (lf 14362001475)) (node (lf 99517145063587) (lf 9150593986187843240136) (lf 3277151) (lf 99517145063587)) (node (lf 132504104607913) (lf 1892455) (lf 14362402902) (lf 132504104607913))) (node (node (lf 95118293082253) (lf 56630687899719) (lf 8389615707) (lf 13423247432)) (node (lf 10537312397) (lf 5704933395) (lf 3424553) (lf 14228774996)) (node (lf 1384489) (lf 68725987057741) (lf 3408231) (lf 1384489)) (node (lf 11585104751532957843482) (lf 136904835670185) (lf 10201194520) (lf 11585104751532957843482))) (node (node (lf 10805715081) (lf 8560262138234951729288) (lf 1720444884832075870) (lf 1695926)) (node (lf 35736342749209) (lf 120960574849172) (lf 3522881) (lf 131955757547606)) (node (lf 1044931881915941000) (lf 69825498701911) (lf 3252619) (lf 1044931881915941000)) (node (lf 16980025501) (lf 132507057873069) (lf 1278019) (lf 16980025501))) (node (node (lf 116560313417877) (lf 14027432133) (lf 3350935) (lf 126456320278586)) (node (lf 123705863938193) (lf 123709622509769) (lf 3178833) (lf 123705863938193)) (node (lf 16040583343) (lf 1585320401457250336) (lf 3539325) (lf 16040583343)) (node (lf 105015911309487) (lf 1974385) (lf 105564391079976) (lf 105015911309487)))) (node (node (node (lf 22541666230281) (lf 581699) (lf 3080313) (lf 14228488276)) (node (lf 84122774184073) (lf 62127843385361) (lf 3424537) (lf 16912449603)) (node (lf 1368103) (lf 6376104027) (lf 3408225) (lf 1368103)) (node (lf 12148056213) (lf 1612349146650951718) (lf 16644104312) (lf 12148056213))) (node (node (lf 1216014783430770704) (lf 963883583378350214) (lf 8523833403) (lf 14362771542)) (node (lf 4228128799) (lf 51132995625029) (lf 3326251) (lf 16643981391)) (node (lf 1333091880732508196) (lf 123709890977949) (lf 3359083) (lf 1333091880732508196)) (node (lf 12550840477) (lf 7315742763) (lf 123155503644696) (lf 12550840477))) (node (node (lf 3422724115) (lf 1695949) (lf 140203773386943) (lf 15436529766)) (node (lf 53330676293657) (lf 1540278906820018198) (lf 3375433) (lf 126458870415456)) (node (lf 96218878664867) (lf 105784551419033653416149022) (lf 3449251) (lf 96218878664867)) (node (lf 35738356244527) (lf 69826572574823) (lf 14228357204) (lf 35738356244527))) (node (node (lf 47830836387863) (lf 15906611405) (lf 3514795) (lf 12885450816)) (node (lf 2617548835) (lf 119311441666201) (lf 3391829) (lf 2617548835)) (node (lf 35737416572945) (lf 1013431976714764448) (lf 3441023) (lf 35737416572945)) (node (lf 140200551866527) (lf 1657386792662171728) (lf 116559507521576) (lf 140200551866527))))))
set_option maxRecDepth 524288 in
private def p2287668 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf0a12ec4f304b9041e2568106807f123c01f4487890e00fa245c48b007d0a2e145882e88d30a2427643f1876a20321f4c28907d10a9614182a487cf0a241f3435f850e0d7a1b0c28706c10a8e14182a2854f0a0c153436b83f611a201ac013006900ce0098032811b0054046408b802a022a09ac01702690a4614883f08267005c099428f851e0daa1b4c28f06d10fd614883f489ff15742ad855f0ade15c427f87f90891206e0fa821a891b123401f472d884215742af857108db0cd4224400788da001a393c2290495131e2ae872d08b1112e19a844a86c715ec263419386c611920c4c1930312011a241c57b0905150e0168726894b0cd440d446f816a001c23784a489db09741f384ed0ad21502261c72f0ab112ae261854309551e7e3cf84488a6b15ec29a839885cf021c1734847802a005c0d2484588721ec2421c3eb08c52106219844b88461bf4225483f86ba0d6c3a144a9895200fa123c373048e0b6a071c03f01c612a62438567095120f61ed840290770f7c1cd483988661122246c54309191c9e157872687530ea41f684108e5315ec394475785661d5c21042c385860e4a41bc2b3059120d62cd800a90671084418c229104100ee01d8822905f1044209827f078a09a2416c07905b907ce03c81ac83e307cc0f8804690570d94172452d832a14b2414c2010406011a413c0870161209628385588dff1bfc22648238056016a1a7c261069d205e101881685170a441458410904315742ad855f0ade15c427f881f88921054163481d85660b7a40dc6ff0ef520660d3812b008e205e04281a8902b04b40d548138866204637f8448901f0d44174480d833200bc0aa435385720d4c16d480b8866116a404c07905bd12162ab84848eaf1d5c163480784920b6c28384de89671c642594431876610c2402c70b042113d627a825c9007047c0d74801853a09323b5c1ab035205cc3b547ff8b461dfa23dc29b084a11ec2ae47fd866a0b223fdc3b1085f0c3c21747f9882a0b223fbc229071d1fd61a882ec8f3f1e7c16447f385f210aa3f8c4470e6210123a0c1290e811fbe11b839c8fdb111c3bbc38f0a631ddc29844a187a2111a24fc55f093d120624084a08913122401f47eb846e0e623f4c3ad084d1f9e187842a8fcb0c5421547e3807e13dc2b384868fc3156421147df825a069a3eec2b308461d5c16447db8e22051225bc55f096d1f6639c83788e231c4425b47d78e22138a3eac29b06f113be277825c8fa709dc25a47d1810e0baa3e7c22907291f3606f80968f9708a43b147c984520b3a3e3c1dd034d1f16180842a8f87009404e47c1862610aa3dfc0870351028e051814e8f7b0ed420947bb8252069a278c51308e7097423984f08f73047c1ce420d812e08343dbc711093d1ed604381aa8a0f15ec28347b381f2065410d47b187a21c020c6c18d008d1ebe2c387ad8712002a275c23d05c911ae23584eb04b91eae1ef835708b91ea621984468f4f0ef41c747a585660b723d1c24b009e09223d0c43f03651e7e2b885018abe14023cec4ed04b91e6e0fe81ff008d1e661b284648f2f04540a7478980de1e223cac1f903511e4e1ab845a8f2304ac0fb81a48f1f07740d4478d82aa04240ab47458e8a14d23c5c1fb03511e261a582d28f0f0f24195844e8f0b0fbc023478387da118a3c0c38907711dfe37b81a088fb11f42b0477d89ae085a3bdc43908911de620a84488e8f05543a381568eef15442b94775861210b23b9c1f508c51dc6094800a8edf14c42a885028ecb04ac3b2476d825206923b5c0c9008d1da60058767825206aa3b2c1f1034914b60c5804684ef15bc296411d82ae0554084811c84af0c543aa423384b2095c13b823288f70de423d85208ec70acc165476188f6157420f4725842a135e39284d6894715a4251459d8b3a002a3afc5910ded1d762cf800a8e671ccc27f475b86560b4a3acc58d001511f623e8531072511e61c984790a59162e2c5800a897715a425d47578e12156a3aac3b708611d4e18a84308ea30c5418586cc8d6f165435b80468e9f1644005452f8abe14ba3a6c31505fe1b623a5c72f0a3909e613c82308e930bcc21547478212002a3a2c57b0a911d0e01f825d091215a42764741834e06ac067808c8e7f088c16a473d868a0b4a39dc35108c91c8639082168e731354292c5270a491cde186842c8e6b0dd42b6c56d0e6715bc28f47318e3e152a2bcc72f0a910a0614085788a73157c29c472f8af615e2396c55f0afd1cae2af855c8e5314d41cd43f387360e1e38c855882ef04b40d383a5070e05dc1f9455385ba142e2bf84dd8abe142a140c57b099900ee140803a8907154c20c4029807e00a424385670905124626e8477807e11dc248447988f2156c20f4727806e016a392c42309021592282c0df042111fe23f85048e47037c10884490e43133c38fc56f0ad91c76186842a8e370ac41c047198af614d238bc1d50c310e2e085838a8e2b0ecc2144713884608442ae87118abe1342387c007007e11b42b4848888e3001c237c47108dd1c362a885308e17120426b47098ade13fa383c00704ba11bc2ab84ee869f099c1a747058872111a381c2b10332104223ac00708ee11d2380c4470dff107c37ec56d0ade156a37dc051098300fc0c284870ace130237cc0f701d6011a37bc1170015) (q (ReplayFast.packedGroup 6 0xddc39c821491ff152c13b87f691fb037c10a47458e8a0e6247dc2db11f314242868277091e12b41c9824b02720e7247bc3990a7a14e4276857f05b623ce20a85b891db1c24284476f8ede0b1a466c30508552246276853c8a47123c2914595830216523c2c785042d09e613c82d290df1c641ce47db8fb6085a3f6c64d087219923e4c0d904211e1627284d28e630bcc172417582e605d4231418d83320632213c427074e0ec4120472385f220aa387c07f00fa1c3a390c72108991c363d48731080117260ee88788b7f1c342b984468b730d5c22b44a7888e1cc41ff4467859e21bc112874285870cd422485710a5e14042b582290f921fdc23382c707aa0f3c20b82b7058613d4448811308e90efe155830f070902d60d981b5077e02d425384f488cf0ad41988467089116c61e8858584521fb228ac3350e4512fe38f844888cf15c428082c68023004431880110113174c0e986128023004404485aa8647187c0e685de8113221c008808902b7173c0e6860e811318f421c84250aca156c385871f0892111c31a86390c660cc419c88df113622741e787428023221c008815b01110726261845a82b707242d440bb817a03141ba40898b7616c421c84250ab61c7c224833906620cd4223856509721c2c2ac850706c621142e183cf113616dc2d984f5097e02240f081b90422066c0ad80bb036d02262db85b309b214542df889b0e8601240bf8217041e012c0ee81e3028617241b0811f0b5a16e42c281af00f21e942de846701121e120dcc1e111e60842008c8cd0022072430f4011919a221c34284250aca1c2c44e88df113610e42ad871f088e112424084b90ab20d8c35a803f097a122c249827504ee1a5421c83cf0e860c84191841902b623b40dc819d00d60044007c00f072523b60ad81b703720674238801d11da2322466c1cb119923d60b68167027d10660cd841891e702ec0da48eb82ce11a2466c4250ab61c7c44384390892221c47588cd11e317540e9861491df043c1c948cd86720cc421285650e16237c44d889d119a074c2ed83cf11dd233619c8331079e2332477c5d70e8523b6105809c91d710942ad871f0e0a221a474c17b03ca083a473c277045e044c1c948e5866a204a471c3cf088d238615a82c691bf05fc06d821691bb18b40e985ec91b7179c46cc1d30c4d235e2f181d30c4513c638f84a0867713c419d41cb839607242e648d586720f4c22248d385060a1c1b948d18442087416348cf91461d0a466c61b0c2e1d0a465c0db0915119e1b2871b1052119a464c01d02260512463c14501fe050a462c0df042d230e00f812702851f8e3f182a29183075430f48bf8302083a45ec7d90b55217e42f863091770aa41c048b980f206a245bc35108c122d60c08614916704441c8480383ba200a458c01f01b60272457c19d056e1062456c1811157107c2b2870b041d0cf6164833c915300940a048a7865a0dd2452c1d70ba9100e14182890805225e136826b059d1c960c087248a270a0c143837685330a64199837285930b2413882ca867b11cc289833c8a23225c243848d0a22145c1af82b30ec60b24138833c9147088410e82ca914306043be489f83ba06a4317489d81ae0784108489b82f6077c107489981ae031404b4897856a0c7c1644895817e030422d489385120a1c22b41eb887e0d640f5489182220b0c24141e9887e07a41f08458911f07542f7488d83c6116a424c1e31091222e11482ca9113172c0ec85ee910f2174440488590b60a041084883876210a2440c87d0c9121fe0e9862a90fb18ac0e985ea90f704642a74879823e069a3f4c30f0fd121de257812690eb0f7c22b487385260dda438c37707fa1172437c2b5065a0b221e5c3dd079610020f5c1eb08b521b60ea862890d715e4200486987121d72433c079035521960f281e70915218e152846b09ed2136426824a90c309dc270485f83ae174a42ec85710a5216e21f81e30f2521660ec860e90af07540eb85cc813305140a1810f023e06840d5806500f2026242ac1a70356033c04648538c1e07642e7485181be178a427c1d50c21195e32b8268909b138413b8392909710fc3c94849887e2032417c43f03c6083c140880c8fb307542d442138fb2084a406c3df08b1161e1d885868a9b138c2a6479d84520e4a2d1c4e30afd165e1aa83590e85165601281448b270adc1644325864a02d22c4c2f9084d161e17e84268af70e242a7456f901e116a29fc5c1071214fa2b4c2990e8512461d3842884770a14248823a8acf0e9c213455f85620e122aec17d079a1d0a2abc4330ab215942ad872f0e161c7c4058211041e1124060831f06be014423b851a8aab0f4430345518b32002a2a7c5a1001514fe2c2800a8a77165400545278b2e002a28cc5870015143e2d1800a89e7162400544cb8b26002a146c0190015090e1468242847f0a3411f4241851a090211dc285047508e614282388477087c11d4239843e08e225fc4cb097d12c626584b0894f132c253425d8a32097201fc519007d12be2ab84ae892f155c24b44938aae124a26dc55709b513662b4879c800f15a400344878ace121a25cc4d90971138e2af84e2883315bc20c44ed8a4e143a273c52709cd041e2a8810689cb15442a744ad8aa214ea247c55109c90f0e2bd83c28833155420c43c38a7e) (ReplayFast.packedGroup 6 0xbdc27549b9825e21524dbc3ef008d091e1238046936b076430849b383b2187a39cc0df0e7208424c7c8e30e85097e12f898e8a5b097c29640e984be03a20c6c25f031909a612f826883e3097c0f8482984be20a23cdc25f0f35206612f88188313097c0c4476b84be1daa0bbc25f02ed011e12f80468df3097c37c49b1871214ea4d7c9450cbd26b64a285f2935717a44d4c1c3126d269e1c4859c934b1b342f4834b0de123fe1ba826d06ed0ffe47f83fe9347089416349a1895e21924cfc3df07e70fcc20f499d846e0b6a4cdc22d071d23ee1ab87a48ef31de4093463b87be0604386461d84520acc1ab823711f5099603c82e084c711541cc425f8c76098c132825f0bba074c30e42d781c211da12ac2d705a609541184831866a20c24ccc10d0269265e0f18210932b037c3894991838e26424c9c6230c4225e430c4991838618aa4c7c96f12f6011a11fc30f05f208fa1cac113045e0e524c6c4b9028521de43b886493170f7c38649898dd60f4437849878e5e20024c2c645030217c24c1c6ef0dda200621987928d271a2434686810d2625e4345439587a20e52011c023100121be212886f0ab1164e033859288af116c0b78456869300fc2a2434186920d0432b405d8136027402e80829303123424c8082925f0f5419b844c8fa710cc47187a908920f5419787428f9f005c3d644a9895203921b5c35106d5136e3e987ce87fb00ac05442ad85060ff2123c043055908e619a8433089215ac39785b90a0e0acc1ab82db0ae2140416385750a4a091c3c9816f0f4a030c144837506e6014c24584db047209ac24384f707be0a92233c183125d0b3616684668a230a1c28842ad80320ab2495c289125520fe143883e8b2f0a1c2cb476b802e1daa3a0c0090e8100ce1d88032884f0064213493d8396056a121c0190485090600c824092730acc11b8229073a14ce49c82ca88ff08dc1598229072614ac299850709ce11fc16f824b059601e400d837d80ca02ba1a7c93d09c10ab61488241055a0e0c1be80f7069d14d611b853492ff1eec3ae486990d21b9a4bec1290eb908fe00c823e8b37166c3a0883492f704ac0fb81a68b931c64397839b0b921eaa4bcc3df11ed25de14e80e106f125d614e837692e7238c49f497186ae1e4c20a82da92df06ac06781a681a7034c176496d8866115a3b8c771035525ae2768532916f141c38c839905c20f6c45b4329867e0ca23a2c74507fd207e384871f103d09e613c82d4802f005400b81aa912307743dd45bf91220b7a1c8c3d10b7e0e4249dc7bb0eb124161fa81aa8ee3005c3b8440187be0f4449d840103ba24142a441038e3210cc3a1848b079e0f8c1e184af073e040c092496983ca0f9422c493b886624ea4b3c33506ae10cc2b885210afe11141b983f90b71259621c8936885f0edc217470d87a21c324aec95d034d258e08b852692c3045c2c548f391e6069a2a9c1170aa114e615983570a720f7c08f85528a630f44298839092bf1e343a7453987be0e6c29e853900f215fc0d481dd0f550e461e8839092bb04a429348f38252153a1fac1290eb10f161e283f48a7b0d5c1ef839b0a7a14e4276857f11e60b724adc03102ad0b36110821d05992566017815692af04bc0d549558a5e0e422eec5dd04d11cce3998372924f10cc1e8886b07ba0f8422389270ad60a5c14f872f107e116a47bc23706ae23da471c43511c506b604281ac92a7021c17a82ea8e7f1cfc1c9491b87a21bf620f86fd0f511e0e04280b0818f02cc06380ae8ef312bc245416582ce05941cd40f587da1de2074c0f501d2011a178c2f105c91de61b2846088170644205472185e60b4a298c5310f51157638f8709066a1de43fe428190160a04282440d83060f4c2ae43bf846e0b82045c08f011504ce1d38132874b0f44390428b9236133a128c251081909661e8838e80b3037c19a837480670c3c15582590066015c02c83bf07060c9c145413387da1e0c1d2838902e604ca3a5c45b0e960dd24a8c2f30115253e1e781110e0d253611b881c90d721ac22c494b84ee0e3a003c06700d2001a2a6c4050a9a093a4a4c3d10fed1cf6039873c928f1344107493b901a0f7c1e8886a896b1c7c25a4861871e21841244353886e0d4c49d84488eef0f4411483350eee11324a2c3af0859246e38f891a92870cbc21b844892830f4c226493f8892111c13a832f09dd14de29b893d8e120b1a485c17f1215201e114880692771c7c2844939895a140a49bc0890c61101e2038772926b02340d449338e321ee63dc81aa926307940f38742925b088c16b4775876e1dd21e6c3cd125924be0be855d0e8624b621a844692570f841ee87428e6b1cd422447b784221edc04d456d8ada1122494c0650341249e1e887f0924b0bf43aa492380ba0202490c4970101247e17481ab02e6034c10347eb87be1faa48ec71f05a60cac224491b87a21ea248cc0710341245e09781ae922b2244170408b85d60b94068808a8ad30f7c1cc43fd87fa15a421d84588e731ce41bb4553834e06ac0ee80790aa61172399c733058d242621d890892270acc16d491184920e64487c71909bd24360f2817d0429242e070821682b322cc0ac4909887a1d0a483c43d08ad241638c88788ad30a842b4487990f20e6a3a9c3b10ea5240e1d7842892031184231835103ba))) (q (q (ReplayFast.packedGroup 6 0xd443e7824105da18fa4cbc7cf132e07240e385e4932f265c2e74a11823e1fba4cbc299021217dc18b81c7132d283e22d843f0cda281433949a38c62248c31f499780de1d3421085590aca141c397870b134602a406a80e7132e23fc336867303ba281611b89709347004c3b4474d805603c405445f785ea1d9c29d42998f9e17dc14c869d0dce1bc42198335047220e436c874d0ad615c42ba808704821abc39785010a4a25dc502880b0c3a268c2cb4a0583ba1efa4ddc8e50db517de2fb89bb00f20a643a683570f4a17a4500c4dd0afe216c0e38936853304242fb89bb002a02143e782ff00f20a6436a89d586ae27ea14cc4210532274e1ab863e8533156439785070532011c3d2897b057619ca14cc0490ab2158c283872f0a4a08843d286b913a61b5c1ef88750532117421d843d1261274e01883b5031a1e3429349bb8ee2042247fc8471376069230ec4151401165e22c896907c6165a2fbc109057a0c5c246c0870ee107263738677087e078c0e48420857710fc44640d3810e005c0d481ab13a605cc054802b01a6011a084c10911ba23fa084c7cf021217dc344868b05761a3c1808315061a1a1c340861d0d090aee3e781090d161a242fb88ff13aa1a1417a830b0d0e1a0415d8669037e175215dc8f707ca0d5c11b87610d06023c0f5841f0ab2158c28384e705b60b8401182bb09192756084868911fe10742ad871f114a1a44236c43308d91dbe03685e28bff068408782c384521dbc1c941098212235c47f410991fe1f3c0848605058618241808315061a18042fd85ff06ae0acc11b82db09ba15fc42d893703822752161c10911fe0b0c2ff82f50c021d8442d85f5111f06fc2e542c382120b0c472860a8587042444788fe821323fc3e78109061a0b0c164c5df03a6187a161c31505920b0c4ec81bf126e216c11c85830dd21ac4276823713d50b0e164831506021b6c35c869705861a9a164c31503ae070449b82c910b6160c276879313d50b26180813583aa1882084c8ff0f9e042409a82c9141e276c5024a0f86ae0b6420f85590aca158c283872f0e16139c11088e913da283c1858a1306ae17ac2f285db0bb225b4409823707c60cdc5084a1385b206fc0e989e294230cbc0118742941f1b2436786b512da204c1f18337065e1d0c460c17f01c21df2164c109059223fc0848135083e15642b2872f0e162304506c5e113d3074c31048c1810e0bd40d486cf03ba204c4058371042104d609a82d910da07540e0887f93fa1092166c4250986279a164c6d905ea1b3209ac1d70bc20bd446041098f9e2834084813504721bc209ac357011e107c2ac850713d61e9403c878f0ab21cbc40082c90dd1042650688ff0f9e21fc35f86e70de21b643a68433066a021c35781ab035205cc0ee8839026a15ac2b8857502121cbc280852512d2202c22c897703420d641f18065059921fe15e88ff11ca21fc4f44a0d90ae23fe47f864093df27bc2f148ff91fe1f3c323864b0c8617c41808315061a18fc31b863d06ae0acc11b82db141718f41b9c22911f10a56219835710721cd41a9857501b203842928743052a0dca504c2390dd1281e4c885ea940b17a418685de94071b6418686c494031fd422d48ff91fe18ca071c45706ea0dcc44a805301c523fe47f86409243083c108817f095123fe47f87cf011e18e432586430be2192420f85590ac6141c39784e7140218fc1ab880103ce1f7431e830b0c6e08dc16d802305c20aec49088648fbb0cd43ee4a018c920bd4472863c8443087c110869706ae0b6a47fc8ff14021752246c48d09320202500c8ff03b218524ccc24105d923fe32088ff0bda266404380790f9e280247fc8ff0c952806321863f06ae10942ac850705c21e9411b863d061618da47fc999010e071c47f404b809612a247fc4210ab21cbc0ec89e28f27179411b85d885930a1410f82b306ae156c38485590e5e1eac3c9845d087610f41f282c9050a158c29285650e16085447f8a0102f608dc23449238ec2216a164c0d901c2242424682c90932248a500c21511fe0ddc0bf8862938f004c4e347dd8ac6149446981e70ab2141c1ab87dd0f4a0dd449180e1092e21924ccc1ab0f9e06a40b9899891f71b6c47d86ce93d327a42ef49d593aa182a4ffc43310021cb436249fd8ab21cbc4f149f58fc21a1c1ab812d13e91d863b0857e93f71e9428387e0930f261c2ac49f987121d624fbc41d0ab227d6283872f13e210544f9c82d0355219e1ab850710ce1e924f8c12d0f8e1e4a4f7c1c30c450cb61ba88ff065a13624f6c1e70f9127ae1ab891293d323942f549e78bc2216c2e949e58db6216c33d49e38c42216c30949e180de14ea4efc0d906e92776472854e806b010406480350151276e0e98628858710cc16149d9847217aa4ebc3571096142c3d249d58c0208e42ff49d3814a2746078876a939f07d43d989c4939b0a344a949cb8c52070c2f440ed81f203b4023440b8756102a4e4c06f04f125f64be81aa8f2f063c3cb875c8a8703c42a149c5802e20a440c482b85f2109c4154131802e20a40d381a902620214023402d805a27124e3c02d008d271607880b29387021c175842d075e0edc12048eb877a23aa4e0c32b05a626fe03785e8937b1a2c1c4874e84e309c412449bb8256011a4d2c9a505a513ae07e800a85ef) (ReplayFast.packedGroup 6 0x17842f585db0afd143621185590a0e034c07182210c7e1924175c6390afd07b6069859903da0bac36689370de2078c19a823910721b642b580870e5e203c40542eb85d614320f6c59903da1a4c1758327864e268a175c0d3010e0bac043828d021a06aa2ccc1ed0b321a4e323806d0bd116660e081ed01a6166434a808f0d2601b44ec89ba8b33021c17581ab046a047c43744c98b96070c2f741ed81a607b42cc86970d9a1bc407184c88d2f034c071850d8a1a1b1449186708a1b10842ac872f13ca08e428689fe8b33038c2cc80e30d2e1a5635a86950d8a15fc367469781c6023c34980e3137606fc4ec46938c7e192421087dd130d166636686f1099308e436c41ed838207b422bc86d0c8d07b606981ed01c60c9e0ea887e83db034c318892301c618fa0e0c1c10363071c2e740e3810e015e05780ad00ae1daa01ec691086606c433f8683072e034c04780ab0d0e0d5c40085b908ae21d407183e3066e0cbc235847309ee13240f6803d112a030c1bb82e105d308dc152428f838e1752129c6cd08822692065c57d0e3e270441c40ab810e0bac12082e905a60b541938253051e032c055457f88660d5c21088130ab215942b18337065e1cbc385852512d225b44f683e30e86038410b856980aa0dda299c43f0add14360f1867287ff0d544534109921e092a069c0d30c96042403685ec8213042406987ff0c9507e608a814f030e063c02340d381a607e408487cf0dbe0ffc14c44ad856608a429987ea87ff0c0436983150d5208dc18686c70b3201e404280a7103a143425683ff0afe06342b486e08aff1e342a843ff87661fac37041f981a604243e781f901421d9c41a831507fe131626589790e2a16721ffc3010a4d07e60698315060204243e781f9002a021405383ff0d0e1a4c1d9818d12bd0ffe06981090f9e0ffc2f28315098a10a426ec3b30bb225e42f344c5860217821ffc1f900f2034c18683010f9e0ffc36486d5056628241ab8a0105b90ffe0fc80a7010a0054069830d062a04241ff84dd0d4a25e436583b3098913761ab8079062a1e9428684ad09ba069c08f8429076614e41ce82370d591376042801500f20d5c3d284dd0afe216c49b80a703ba068c3d586b702aa063434b46b787661a5e0e3898287ff029c04283150602106c50183ff12ba05c600a81a302aa05c40c68047031e10221ffc6a70766102436b829b07be0ffc1e881d90db507e6084876703f21d3a336c9790d9507e608487670a3204243b387cf106a034c08481f9126e1d9c18683150602149c29d84cb0b43216c11b858309da27aa2a1c9790b3910264c986d683f31d343c881a903f2005c02340d38212034c20485a10142150a2d0c0d3053204222a1c553034110260698640877f1cbc20442998ece1542069c10905320efc06980a10ebe0682069c3bf0f9e1a2c14c810901a61a1c1ab85430b4117de03685d48a87175401885428b431a1c3478681046e1d8420e84090ab1034e3e7810905fe090406985d4877f0a6408483bf002a02843bf4581881a27540d08509822e14ea206c96303410efe084897d053210340848031077e14241ab85430bc11426018830b0a1210822a1c06d13a202a2284c5590e5e14244f3806d03ae1d3405489e501ce202c0ee88fe8a1306fc2f081c113b2177a206c299077e04243e7831700e2068408b811b0c4a10341ab8526881b107414c83bf0ab2141c38c872f081a283c0ee81e3034a19cc508866c881b0a641df855903821e3c397850710161ac450286da877f04243e782ff0352090406987f503ba1d8422d843f077e07042e943bf901617aa069c06d01a50a663e78299077e0d441ab8687010e0bfc4cc43bf85321a3c3e7868b077e01e40438687081a1a1418585f70d01103634389fb0d1d1026283871905b6105422d880307390efe14c83be823b00c42c8884b0f5619a43468791076a1e540c680470a8604721dfc10905db1d9c3a742998f9e0a6417686bf0d3a1b9c366875105ea1abc501823706ae0efc03c82e10a12141c26e871f0a3a15fc42d89370bd2071c37884330f5220e4405896d12d209d419781e70b410efe36682f514061f3c37387510d5e0efc2c084ad046e1ee21dfc78f046e25c428684ad0f710bb614c8109026e1f3c1768409077e01e400a80870d6e0a1c1aa835906ae1b6c36a869708661c0421088130ab215941b8872f0e161df41088969081a07743b6804910311db61ac828709811ade32186370c7e17de11b841d104a0b822d0c3e30e8603844ba440985fe0c2c36286c90d6a1a5436783570866108440985590aca156c2b18337065e1cbc385871f0a4a25b443a896913da1ea41ed83e30d960f243a183b501c221cc20443bf85da0a6408485f7062e0efc1ab86db0842204c2b283710e161e3c10843bf9346173c037874d0f2206a40ee81f9008e16843b0880a85db0a6408487cf05da01e400a8087010a029c1df830b0d8a1b241ab84210ab2141c39782dd082a21d436583b5098b06343c6853a877f07240e383bf06ae17821f8c4c503090efe21085590a0e17843c982e08393274c0e484210ab2141c39783f108b6078c33683bf0ce50fc620a843f05ba19ca176c29902121f3c17682ff06161b1436484210ab21cbc42d86710f221e5435b853b02521db41f881dd0f561b2a176c99706ae)) (q (ReplayFast.packedGroup 6 0x63c311414b8196072437386c90dca052c21041c983921b34365842303da15620e4c3570a721bac20e85590a0e1e9403c877082e30ed4119414b8e56259c0a5411d80da1762078c24101a600f43e880f10dc61b7c36386a90da608dc20e85590a0e207403c829881e3034c01e82410fa2005c02b80f101960d5c08e86c90d561b94159822905361ccc19a814b8bca075c374411d823a1a9429c86ac823b0d5c4bc832d0dd503c607886e70daa1b243558357045210742ac855b0a0e1c243d2876300f20df2078c0cb06ae03c42ec814b00ca05c403c808504a6063408e417183561d9c08f89390a75052e06380af031a01e4129811d823e053c087847f0a1103c603680c7016602bc0788079008e25ec2c0832681971784036840c80af18cc069803d01962514320803d0196034c08e803100ae1cdc0a581ab013e09e202bc0d3019600f408e803104821f440158057002e05c403c80850a32011c3dd897b03ba24dc21685e109ba275c36441718ece146208ec057007a032c00b811d0e6e1dd407383b302e201e404281c9040e20d409481f90c49081e2f389790a7a264c265811f03f1072636a84090a4e04a40fc41718ece149c26585431069047601e80cb01a6270c121811d076e08ca08ec03d0196034c02b89c3085a178426e85e480af00f40698057003600ac018811d0062272208ec0d3007a0efc0658017023a01e4042804712f624dc0f1843102e21b5436286a70dae08a414d88490b46093a08ec7670a4e131441a405781961c74069803d01961d54069803d0196005c1df8769010a01e40e4811d00ae20d436487bb047226441034057898a04a40fc81b100ad0726095897b126e078c0d881c902e30d5c42d89d70b061b24276817083931b5420481f90a4d06c61d9853282e31e94286411d810a1b5429381290f7607e40b883b30811032e065864081cf021c3b389cc819700f4069811d01961a3c17686910baa1a2c2198591007a034c1df868706ae039c19680850d0215bc346841d098621d2065c11d007a034c0d886f1086607241df86d9047227c406586cc83931b9c1df86d90bd21bc40e4807904721b3403783570b3e0fd4059802b00621abc40c823703ba0b84285880087eb1bc411c86cd06ae10cc06a89c10e69072611c857f0d9906c608e803d01a606c41df81c90af617820e4c3f500de15fc03c81c90db616863ad881287eb172440a8079039316843f041b18b9e04741fa803d01a6005c0d8857f00f20214334802b0062011c4bd81c88cd315fc042806f016603c4023812b12f610744fe81f90eb115fe03780ad0e9a1daa0d8c5c906ae06c420f85590a0e0884334807911f60b84142857e8cd31d9c4ee853a8b9326ec36243f5807a034c1df411d807a034c1fa868f023a0bb61df89f4823b00f4345848d0d0e0d5c19686810b2210742ac85070e5e0bb403c808505ba15bc20a88750d19039e1ab832d0d0200c420f80b10ab203c4073872f11fe077408e432d846e0cb22d0c3570a0e1cbc16e841513e115ee1ab803d025a27da1fac7cf07e915be018856e8a6706340aa450d85c208dc3524495876a19121fac0d3007a12541fa850d002e17a42f284230ab200c42f081ed0a66179c042856f876a06343a34533816206a406a81dd0e250e1e1c3841c8a1b0fd404380d30356047c3e882350bd221bc2f243f5807a034c1df87890c8e18fc31e841d0ab20fd4433449581a609043e886470c8618dc31f8401846e0d5c196c32d08390efe04387d1051b1d9c146432d84ca1562193c6af0d9a168449b405780ae1892175c1a9034e01e408f8252859b01c413c42658a0e09941df428f8fa21a1a129c7ef046e24520f6c3df0b9102060c08400807b034c215803c80af188430c89790c4d00f601e80570f9e1b7a02bc057007a26f202bc057007a21a202bc081007a015c03687cf0bc9015e040805704a6173c037863c83631b2447286e880af107c02b81b10ab21cbc1474057807a173c4fc80568363021c01e80d3083e156439781b10eb2190c48b81dd0a6618c2040c4210102034c2ac872f03da038c16685590e5e27942ad871f11ca20e419582d313fe078c33842cd83aa278a0f6c5590e5e02040f6828f8c62216c31f425391ca19220f6c5590102021c39780d30c6210fc0f1856e810302ac04041eb837a18aa055c1bf037a1732040c4210b9e00f40e3855b0e3e034c02b857b11ca20e419582d31361015e0e18624807b034c01e86890dc6015c3b7864080af180c07186d313de19d404786bb03c610fc20f85590aca1cbc385896908b60d74490403d815600f42fb8632807b02ac347867f0d06034c01e866901c61a1c02b86850c660684087841f0ab609dc39f405786ae10fc047841d0ab2156c2b185070e5e14940f587a50b7201e41f188af015a020406a832d092900f605580d30d1e038c343835700ae1a1421285590ac6141c3978525007a02ac147405781c61a1c20e85590a0e1e9403c8056815707b428682cd137e24dc069839701561b6442d82bd04a6032c37842cd8a1a07b406982eb00de0b34043891f03510bae28681ed072e034c19380ab05d62834491866f0cd615fc33d42eb8c7e192431a82ea864f14340f6839701a602ac193450d8a1a07b42ccc07100de173a286c9cb0382034c071850d037e108c2ac85070442) (ReplayFast.packedGroup 6 0x161098451041200fc31781dd034e00140f685ab00aa17c40968643023e037c19a843310721cd42b584550e5101560f381e50c72037c19a8239107215dc2b8870b0902140446f88c50b2604f44c0809a807f0014087803f0866015201fc03f066a082422881ed1026171201fc433000a043c01f80558a2a037c19a843303ca079c12e81a10a2601641bc806506ae15743cf84cf093a0adc46287cd00aa260201fc335000a043c228820903da16cc11c88390b7a15ac137872f0b6a0684032803f126e078c4058335107215ac397843303c611641aa85750a4a25dc2b8850106c61ff41678417044a1e8410f859702d20f04234403f837a16a2002c4510412217401f887d08a20824078845104120af4002821310ba00fc12e81e3126e077413581bd0bde18443dd858a84f30464279426b80b20d5c06f81dd066a10cc13586210c2206a403c826f0c32009404d84bf093909be17e842a84d7078c0de893684bb147c38f846c84b7078c4d4421388a2082410980f0803b01a400e40f190ba00fc0f680638b4a074c2d4403f807e18bc0ee81ed0b5624ec3248335086615b42f88649066a20e42bb8571090214042c980630e16237a031c05906ae07940f386390c6a16344328489092e020c3e684eb000d00fe0f68649086614542d540298386173a002c1ed10ba001401481dd007e23944bf80f0807f23cc3324029851e084c12d400583da217401f828f03c6001426485f4800b0014472862903c626aa002c0df03ca079c34f86c10de200a420f83330ab215942ad8563090209dc292825d11821df4450886508ee125c27d800506ee0d5c1c982c5057e1f3424180630105001619980050f860a9212ec8c1121100fe0f6885d007e0a3a109c4330a2900fe06f803f0425096e4ca86f08427182c30485f90bfa10cc19a84210e9615642b2856306aa1cbc3858525042500fe01f80df0a0a133426784d109aa1cbc384871f096e1cac292825f083e0ffc34e86f10dd610cc19a8459088a164c1bc83db077a0f24149826f081e097427a81790a8a232447a813f07ce048423a403f81be00fc30586090bf217f421983350842112c3a585590aca158c1e983550e5e1c2c29282f4807f037c39281810d3a1bc447e8433066a1334267874b007e1cbc38f835511aa087a109c2ad04f1057619e87f882771844083c1c30ba100fe0c182a10425001616084210ac6149428984890aca12e424085590a0e0ccc1ac809b028200140038105090500a606f84210ac614941bc802900aa1df2014c0df0842158c292837506ae0de4289855b0e12164c4688565090215840f281e703c6219401f8489092e12f404187cd01361df4003802909820d6409d825b04d605741638417020d00a606f88a100510d6623b84fb09820094152402983ce037c20f85650e1624342b185250ab61c24240837506f2164c23d83570542219424b80830136025c006802885eb08540c182f4864f0ef4234429982d60e6a10fc4590532116a00ec01d0139001610f800513d6020a17ac90d042a0c9c1ac887085330d6449541c5838a16a2147c5c511ca171a13cc27908b1081e0e185a883db015c33381ed00ae193c14c817100ae0a3c10382f50e3a0fd217ac2f5002900b6036802d018e011a1a0c5d9124a1782156c35913bd09e610a837902ce0ab212fc289050e1172128c84f0c5d05c602b865d00ae193c02b85f300ae174402b827904a20a6403783bf02e2015c332865b0866200448e857c84a3015c13c829900de0fc4390817105aa0efc02b832b0caa19941a0843310720eec2b585770e5e1c2c4058459117e23a4107821106a20f6c330861104be05e439883d70a8e0f9c1cb824107620942204c7af0bc90fd633186650cb618bc21085590ba21cbc40081bf01a50fc602b829902e20efc33186650ba201bc2d043bf80ae0a640b887890ba10df61ef8728869f08a41a78248864f24ac484845885db201429442e183aa173216bc1c30c4d0b360eb885885330a640b8842a855b015401f82ad07e10a6602b80f1051f015c2e881d7040d097e06c82d682e305c402b85d082e3015c32e80570c9e097c02b82f5061a198c32d892302e2193212fc0570cba097c02b83010cb2196c4da82390cc909e60b880d284bf015c10381d701e1094e21988d51255081e02b862e83db015c32e405380a612a20e4c0510ad105c60e18610829704643ae411d84521862078c6630cb2239433240d383c61932057c423045211f202bc013007b2374325401381a600f402b80150856004a00ac11d0029004e00986890d1e00f406982ed00261a3c344803d01a61a2c05780310d020904200828e815f034c01e80130d161a3c3448685077e090c3438357065a1a040b885390d19004e02b803d01a602bc009811d0f5a03c208ec031059903c6069803d015e00c412087d10036015c07886e30dbe1b1c35486d3046e08a420e824b091e1582078c0310056004c078811d0dce0c9c3ae812904bd04761ab811d0d920cb4352411d9032077408e883502521d9c12f807913ae19da08ec357065a132c08e876700f21602078c5270ece027c20640af80ae00f406980150f9e03c200ac071015e068400a86f681e303c4069803d00ae005c1df824302e2052c37086e30dbe154c1ef841d0ab21c64397839b1092047c33a814f04be)))) (q (q (q (ReplayFast.packedGroup 6 0x60444442d78056053a084c1e3003e217c0e0801e812b024c22d88990129007e00f81090c910a5e15a835e8213007c43e40c1803e1bb433286c100661bc41ca80550dd2171c002836d083e15642b285070e16083c108818302fa042436d84a9018202f43d24109810e255c2a74055800a0db41ef841f0ab21594397870b08ba083c10880c1030605f425440538622042200fc03300aa1bac35e801f026e014c147c421051710cc2ac872f08b21594385800506da0a2c10781670aad0a2e21984210ab21594397870b10161164107821106ba059c37d405380aa014c2f3405580aa05640ae423b826e084a0bbc0db030608520aec03302690566219841f098e107c2b2870b052e1c0209ac629024f17a40e9864680ab246c02a410980620bd2083c8471031024e21d843d0125025622c845b07c21442049c41502b901560f18033139624da00fc033003e182c37886ed0302107c2b2870b072a083a00fc093006610cc00f86070d361bac21085e70ab215942ad872f0e161c7c40988e90f520ce41988053064e1162029c1e305ae19e2027c5590aca1cbc38583c108b5007e00f843300661ec4304401f80a6024c0c08433003e107c2b2855b0ac20efc25c82770e3e1394456843311aa0604027401f830210cc019800506da1a7435f8989012a015400f40958d7e0252029c03300a6182421985550e010416014863080a7246c029404f879607940c0843307a2210411d88b3080a0cc427a84b1024e050c027815880a700cc002836d13121afc0c084330e1a1ea43f883e10aee1c2c107821703ce014a049c03301261bc43768649083e1564397884903d5024e0198433075e1ec431d860880670424049800500660414047828f0066240c0ea8624820b240c3e085c0812704241458177000a1fcc0198005020a024c21786528127041409a884f012504160028033085e041c09a82bf012708dc15982290c8a04143f584ad012616fa15fc2b304520d6415f80650a5623bc0d04135826a18fa1acc2b30f960afc27e410982ee042215fc2370a0e202449941778e2a00ca084c1090c8a042415f81770c910afe3248033026e001407f85ab0c860c4c4a240f181ae03c20bbc1770866023c01980050b62190c3f4825d0ca50a3e321825d0c5d05de019813701ff0f7c1e884330f5214c44c584a70ad6060c0be82830e321cbc41d845901fe0d62084c8db015600cc002845102ee042449b843f006600142d8842f057e1aaa0bbc937087e21242be871f094221f2084c6e902ee1992083c7170c6d00ce42e80328133060404c41058c8a18fc3f58237021100ce4408033011717c4040c3d30b9500ce04084910516023c002808101160c3c213803281170a2c0828107000a0be4120808a820f194c32d865f045200941598433046e1954328861106e6092c083881d09be13a427089370e5e1c2c473841912d20fd2082c28b051e18dc3218005020a1fcc31f41058452009431c863508660af415982371416092c40e84df09d2138438c872f09061c2c47387ef12d204141fac8df0e1d0a3e00287f3141a0f5c14780250452074c312823706e6092c1fa881c87af17942ec879307ae0094114824b07eb01e449984de87af0acc2f285d90f260dcc16f43c3818212a2145c005051600143e0806285171f042d5425381ae232a040c253000a0204305828b0c920e5433286ed03021fa435880250133251c24f84b701310e5632481e303d707ac49b428b84a6171c3e0800484a702044d380810516094a14bc3fb041d094e00284330fd20cca00fc86b042a0f8406b80db003e094c198844480ab060426984e5080a133c13b88b3072a134425b843310d60f8400f8445066223541ee800506da015427a84d9096213e446182a2803f0604002836d0aee15c42b9870b0972140429784e5042a22cc20280d701b6007c3bc8142847708741c740558866060443583e107ba009411483c30a9a044414b829f0476111419884ef0e8611c406b8054847715ac2bb85710e5e1c2c271880b042a092c41f80d704750f0e26d8594812b0f440c08433088e15dc385821711be15c429785010972079c0f288b30fe2007c43b8142803f025444b801e85170f5c14540298052183a145c1810516083a0acc1e503ce122425d81e3030224c449583cb0a92152c1e1827702b10f5e1eb83f18c5e0f9e0f18937037e17421ebc7cf0101007e00f80250fc50efe449857908050206040866501020efc2f943d383a617ba1dfc081077e19821e0c8e90422030449043bf8c76197a040c0810c16181430383df08661554223856b0e321cbc40681dd10f1020604083bb859e190a040c081075f236c3224081830220bc49b8081140d0dd603c8087129a1b6a1acc9a102490cf61da818d067a04ac0a8433d876a06344ac8046866717ec2aa858485eb03cc03680b2854b1c641528264859f17940e98624857f0e2426542ad8ec22032146c087051a0bec3e842a588a60e62150c5d9051f074c30c41038bae178411487f7046e0d6c1ae83d50f46040a13cc9db0bd109be159899c84d708a420e894b0ab50976096894505f221520bbc3af128a08fc0bb421f86621122109c1a102d305a4106c11b12c105a613c85ee800b001409ec8d70c8103c606d848880f7214c324405580ce01ec1064005800a221a01fc7d90b8d) (ReplayFast.packedGroup 6 0x1ad4019815d06da013c21f81c70ce105660098053083e057435a803306da1b3c219804e8113056400940538066014c0ae82510111025619888e08113004c20f85590e5e097c1b681bd0cc9014e42e81c10066004c0ae836d084206140448053059e05a404a41858ab21cbc12f81bd0c91039622c820f0422059c0288895030a12ac07241c18b8e16dc009803302ba0db420f81bd8866004c003804f051500ce01981e310be0704019417d838a16ba0aec451041207b400285ba8113022400940338066078c082403387e2078c0198671037a187a019c01303c607740298089015619dc3ef85f4802b19cc0df85e08027004c32382790027004c0f5801480270574215801505fa07a400980330d8e1b140be81f9815624da0f5c309085507a63f380148387060410784f1099d06ae055802882fb078c0be418385361ce200ac85d002905f606f888482ef1ea441c8275063e23aa00ec7c3003a019c23a417186620ad43cf4015802a191c00a82788297121c27b82a6825f005c3a0800a81ff180c067c7bb0aa1005600a888080af0ddc291824c802b052c009801500ae033c047895104820bcc4d640cf80ae00540a580cf01fe17cc18289ae819f033c07fc62f00260f9c32d817d0cb9033e18280ff0be610c4330405782961d2406780570c6d033e00a814b0026033c09783bb02e218fc32085f106ae04b43e3828082e3240c040412f811e04bc12e89b909e504be047859b0c09033e2198013119a05c409786350c7e190411b835711ee037c067873504ca0a041f18337099a147449881c9118904be09e8a0d06ae0bac0ee828081a71c542f84015802a18dc0a5874900af1a9c02b81c30bb1015e182873d0bb10056009814b002a1d2402b865b0c5e19743088357037a034c1404057860a18bc39e85d0802b00543a4814a802b00540a5805700c718d42eb81d30c2d015e0098177004a04bc2e7864300ae04443078063035619041ab825b0501018e31c8137086619144c283d1124e1fc43d4829f0aee018c4c640578c72009421980570c8a06ac32080df06ae1f6c140873502f605fc0f38337065e1f4c4988571079e2552097c013011e060c08781a100e6215428c812f0bc9060e00988cd0386176c0c141c3802606fc49b81e302fa235a0c1c02510a2178c3ed818306ae05ec0bf80790502026c0f3849d0e3e1f4a0d5c3050acd060e0d481ab03ba047c1088711028100560e1814b0e92004c0a588cd02e205dc09e823706ae0a040c1801483870a8431b4183843a23e4110417d86ae0a020bbca0d0c7d05c614486b911ee1aea0b0c31f05720b6a0aec0330c79052e019863d00660b2209ac2c90c79040e0e985de80af0f4402b8594818309f4118827b02c1018e0f288768027004c0318646817b1eec2ce406380c6114410487c103d9018e00985aa8047078c0114057896a1ea200ac1e5046e23dc00a83e3066e0a52011c1c30b5d005611b88f7019e0f8c49880230fae242a009c0130cc6018c38e815d0cb2004e0ae8451041202f403180570d9a182400a83070025015e031820908a21f0402b40bd826e05741048063017a11443e08170817b1b3431480710296068204ac1a100da1eba029c15d000a018c04480950c1617ac146806d01e6014c36d86b1046e108c2ac85630a0e139c1ba80a900361c9a04ac15d00c604d40448005018202f41cb8177051a090c04a800506da107c2ac85650ab6158c28387190e5e1c2c13b84e7112625a4150810313d209bc11b826306a505de00385fd0bea078c147413582ba018c0448005018202f40ae8005072e10842ac872f12d2224c2b184e70ab609dc447828d0486025415081bf0207141c2f0810304dd02f61cb84330c160a3412186db0842156404a86b1046e0a9204ac311076a07e2044c089087e10cc0f54089884600141b680ab0ab21cbc449804f03c6022202ac3d5071d007e36d80870b8d001e0be8095026a015431a86390c6210fc1ca8421000a15642b2855b06da1cbc38581e908b605dc00f80bd01ae03c423b80070a3610641598296817b015409a809502fa0e5421085650e160014318843f0ab21cbc22c83dd02ee116c0f4855b04ee0ab4321821507f61fdc31b835105ee02f20bec095026a078c3184095826a00a200fc4210ab61c2445180550842159438581770ab21cbc12f855b0e121204002836d003e110404a413590ae007e1fb801e821316c4329405587ee007c02a84d10e5604d202ac03307ee0424002836d00aa05f43318655083e19342ac843f0e5e0d720bec13b00ab0154268872b07ee007c09ac0330842115a05ec6350c7e266c41f405580aa00141b683f70212007c01981350ec2083c0be825f06be0754318843f06b1015601989cb09ae0fdc08480050066081c17a89cb06da107c2ac85070e5e097c02a84090386083c0be8183042218940968353095206ac05e80870f4a188202ac3f70212107c2ac872f04be015217ac39509ae0fdc08482f5003d0e561fb801f0066115a1afc613109218941c4858a840f00141b683f7021200cc2e28207083e16bc21f85b70ab21594397870b06bb07a41acc45b06a708441078051078507e601881f8812710cc04941f9802a08ca067c32f06a500d60678034801300240fc432781f20ff211fc23f084d09f613e8230840f081c2d242f5841e)) (q (ReplayFast.packedGroup 6 0x23c06a80f5063618fc21082290ab61d5c384832b0ec60dfc048835113f5010601786470c8610842ac85650ab61c64385871f0422083c06b80db02ca022200cc02f0c7218d43238645084615942ad870b0e3e059a00ac62f002321f4008802f003200540208109008200bc3f9842b061e176401280690132179a034c5e109220f5a020c02f008206fc49b84390a2a235a020c02f0fe606fc49b84390082070c46c404193d210ac187849103a6023201cc0d5056608dc13782df049a0d440488293106e0cac1c040158ba2005400c8039008200bc1fb86510caa163c32e80df066a14541088435086e1fb426684cf09aa1c64384871f0aba207c2928593089a01a4139805906f21c1c235835109ee118423283db07da1e6c32f804902420ba41cf4039802a0064008802f0072198445f84cf0e3e04ec3f684a0807308243fd858f0ca600e40ba858f08c211941f583ef019900e609b823f0266197c11b835106e6244a00ac0190022005432d80390083198432e818101be0cd41d240398b0e00bc32a865d0ca6037c19a802504221edc26784d50e12019c2928593093202ec0414015802200e432d801100320af400a8937087200bc0e18660807308fc391865a8033004401780190b9600e402080e50213178c28a8439035624da072c9030bca10bc15f85d8812707ec0d340418e2a179c01785e106821fcc2f18851066a0bb43ea40398ba20066008802f003206fc49b84390a2a235c02082d9037e24dc21c803908560c3c19981d31206023631282bf0c3100e61fb871508520ec401c4041805e06fc49b84390a2a235c20d87f30126180436b842f0b621a9a00cc011005e06fc49b84390a2a19742f98439085e042402040158f32162417c83650e4607fc0fe846100320e84123401181ca21f401782bd011e09e400a85d70bb610942ac85650ab60d8c38587090e3e0844107800701aa035c06d80ff035617342e9843908920cac00885cb0982046c0b181a1036606dc0328417033a066c0ac82ca802b09e4017808f037e005404684210aca1c2c46f8211041e035406b817b030902360e98621005e22b40bf88d70326236a00ac1d3011e005416c80810e82162a00ac1d3037e09e400a861308721ec446d401584f205fc00a843911ae005c046820302ba20a41b2845f056218040b8818d0d4e103c1e48584802b06fc0bf8675002a064e1b2815d08c90566117846e819b081437c80cd02b20ca432b41858842156c38f80070e120af4008832b0eae112422688d104e610d421c866f0e8505fe017899482bb005c100815d105105d623281fd0f36057637c871b067e05720b8c3b50e05059e108820f01ae03fa0aec46107d609a40acc347117503fe028800708cd034649c86ac812b1fa431b402f910e0014017864b012a00bc0ee864101be0cd4068843902b1034649b802f0051033e1438166817b1f2c476826e812b077404a808d88ca0d9c3cc808d03510256017862e811318e431a80888083198438a85f28073181c30085fb09220afc302402f8156077400280d1005e19f40ef81e10cce1094002808f0aca156c385871f0cfa10e4224832b057a00e410b80d50022010430640398d421b0c02080390c1901063dd850e805f034405581dd01ca07e40ef81e1005e10e415e808f084a15942ad870b0e3e112419583350082085c06a801101fd010634c86bb019e00e4301402f808203540178439011e1ec415e84210ab61c7c224832b002202f430340418efa00bc21c84210ab61c7c3d886bd0d3602f4303803982fe0222017c439108e106c15e808f02ba1e64232846303260d441f584210ab215942ad85070e161c7c224832b02ce025410b80d50022157c18d802f00721782017c0d50562211c0178039917227ea017c04104d2180401c802e82cf0a1448986b8812b012415e809501ee175c044409580920fdc04a415d88ca118c1b389b68203074c2e840d181a2001446e408d811e0232068c0ab126e07740ae82790202059c04782bd034e06a42328463085210ac0ba80d107460c641b483b104ce0a420b3c1a908ca0b8c215415d83ba040421c865d01be0cd40acc73b0e690406047879908ca0d9c49a80e58ba2074c308402f831a00ba049c6d90e2a1802044c00711c61d0c19c83d50899019e38f80070e121124226881f11a210d4139847280a708b440f405186722502003c437043d001600380130842159438580890422035c107805103561564397885d0126156c3848363000a0db433d869f087e116422d816700a6094c078806700d211c4251819b064a06d2003c0130842159438580890422035c06a820f00a206ac2ac872f10ba024c00382bd011e10cc40984590656059c04ac0110981022642e81ab03c619ec009881306720cc433581e503ce10842ac872f0126156c38f80950112036c4c740958356078c009885d0cf6204c19c8331086619ac21085590e5e024c2ad871f04ee019c03482c50582238c27a848308ea04041c94093912610cc36040898026204c19c84210ab61c7c2b2870b042e120404e804d0e12228c0f281e7000a0db4049817111c6233a029c25f1146024c288845a805f00bc02d404f812a0e4c4a7838e8067014c2ef89b300a61b3c219804f002600cc0ae836d011210842ac85650e5e1c2c072404f82b2004c029841f0bbe) (ReplayFast.packedGroup 6 0xac19380b102ae01940ff83b301a2025212ec259035106560ca81ac84b306b4095825c835b09640ae82190359065638e81290329097604281a30f66011a0cac75d05b2273c12e813a829f097c3ae4107939e04ec083871d04ae053c36886b30eee033e06786f4829f25e429c86a4820f028c4e7813b020e096410d811f025205640c5814e820f065410c8106831710742ac837d0a1d028e0c580a284d309a410d414f8276273c37989790d5e00c407c81950f66053c0d180b10a721d42134c78302b90996015826382b2041a12fc0d712a6097629384cb0802143a12cc14f014600ac0b8420583d60812124c2bd013107260d881d703e106f603880328317062c076418186ae07220b6c1810f09031613b825880b308dc11485590ab6158c283871904ee139c137881d0fde0e643fb87a3049203140b687a707f201620a8c1bd089d046e25987ee81ff046c08080ff032205420f0c1e10f91096e0ec80f1081d094e0a0840e840b071417241df83b2077c0b841cf876a0812067c1cf0c59004606780108097033c0254251819e218a01cc0cf0071013e067804e848f033c383414b819e052a121c0cf126109060678352847f033c260423d819e1f4a116c0cf12e502d606780b4844b033c3874221819e1d0a10fc0cf0675087606784d8842b033c27a4209819e12220dac0cf09dd0676067848a8327070c0f8418f80da074c0c4418d800a16b20c4c5a9000a185207ac33509fe1072067c0cf03121afa067c0f50d46082435a818d0d820a14141818f0bfa064c19a88d30a3a148428384e3019e09343e280250b6d064e07a86a3085606d40ce86b881eb10a41d880f503261af20cec209033a1ad20c7c2090d6a063c08542098c72176c0338654832706343608289050a0a0c0c9410982120bc2103c1b7085508160eb84128313062409d419d850e0a14141819c840707141734051861a0142021c0f9008507fe1b6831683fb0db41a6413d870604f20fcc37f027907c61c2813c81f703ec09e40eb81d604f2077c0ef027907b619f813c83d70bbc09e41e985f604f20f3c3110279077e1bd813c83b30ac409e41d7855604f20e3c367027907161b2813c83870aa409e41c1868a04f2079c0f3027903de07b813c837f0c1c09e41bd868604f20dbc313027906d617c813c83670c1409e41b1860604f20cec2b3100d064e1e88744831f0a241428283045224420c6c5db03b2186a0c4c387050a0a241cc4187884614d42ac4185831e061c02340a381da04ac0518764830700ac4e2417f876a256a0bbc16f07d105d609b801882e3056410d4043832a208a00bc0170085029600b80a482cf005c19e402d802e00b20b1c017036104ee00b813a81db005c076415d802e14b2074c01701d1056600b81f08287005c4144141802e0622023c017008d002e00b800a827f07442a7402f872e00ba09dc7ad077504ce24883ba8263255c1dd412f82620eea096c7df0775049e20583ba8217240c1dd4109847a0eea081c3890775040609683ba81ff0eac1dd40f5875a0eea078c3ed077503961cb838a81bb0e5c12140db872e0ee206bc397048103361d383ba802f005c2c7404b883e1594385804b042d010e018808700861d9407640bf866a1dea052c0ed014a1d92021c2ff104d00be1578043076a10441e2802e81770cd437f4099800a00ca04bc12905ae2712025c4b90e16083c09f8145017e05ac02540958e3a0c8a010c02101ba026a048c8f10c6502363f784b302810226044871d0d0902263f285f70f821a0434488a50d2202243e2868681130cd415985fe810710d41e784448083037c020406983c6018621985590aca156c397870b0e3e202c22c820f0f520fec0bb400982520022006c09701360034035806100be120a033c017001601cc08581a080b30a241a483e8803300642f8808100330164033808f00321d24097401980320404317406780320014081863c80b3049c00c4051821a215200cc0190b99010614d883d12010066314804103ae17c40028715120610a41db861f0c4e189430c834b119a1d2422786230c420f2414d82370e8a0f6c231846103ba0062020c62b000a18a42f7861f0e2a189c30781bf00e6068449b810f08720e42008c4ef086e24fa002c0050022192c002801111b900e6463814302461c3a017c2af0f7900562128646802300542e782cd002100761e3826880330d440c1401590ae004600886490022005400c802f0c82037c28a82110872135449b852503f61cec02c40198022006401c802f0c8a007432189030be222fc26782771292025200ec6450c6a18e41b68041099e134426982770e3e127c25b84e5000e01441e684d909ea13e403385f1130a00741e8844d071e101416288b10545007601288c70286007409180f080cf10bc4a486368083191431a8639005e084410780d7130a03fc21785710c6e14bc4a44039803208fc24887230e2a17c431f864305661fec31b80250c720db40028041046e133426784d10a0e1c2438f849f09c609bc16f80070072092c03f87c306c20b14033851680831fec31b80250c720fdc1b6802f000a084410788df01ae05ec23b851b105618fc11b804109be1384283871f04de001c1b0404184960934112814a80330064020802f0c8e01a415583a902f222aa034c647005e1c4c31b8647057a))) (q (q (ReplayFast.packedGroup 6 0x12201cc057007202344268121024608ac1124039804a044408982250072048c08d4057813622dc24d403980fa11c401c404980920a740a1873b00ad00e603f819d02f600e2052c2f30602028e31e80a1800a16aa04ac42b040e0c5418683010c6e18f431f8133056608a411b8094813f0f6400f40418be2037c322898502da0102047c355120d021e06c80e10411021616382b7056a091a033c16f053101560b5812480a3109426185b8802f005c331404b886e0cbc408402f805e107a022c435086e06d201ac2b700aa013a00fc01f0c2100be062855a803f24f400f402b823e0e6c080401f803e187c30780670b99007e307801f10ae00aa016c1e7006900ae0c48615057a02643168817005608044e381fb0c26014431581db087200b439681e68057069c086858a803f014430781890056067c04284250ab61c7c0d58613003e02fc0228620803f183c0d5861300a2021425280510c1e18540c4801f0bde00ac15e80990c5a021430c84250ab61c7c08780050356012c3098179116a10e431384470792016412d812e805706840c785cc803f062430a8051083604dc124862d138a00ac0b4858b003e00bc3c040518c1e0144043808f03960622028c61f0c521844215874900a2002a04bc1b30855021e04382cd0b9902561b9826f06a211841ed891107320dbc29b40878b5218a404381b7012d021e31485a9010e18ac04a861f0eee186418a8096810f025430f862b0b52021c2f786290c4e025c0db8301062a0cd431086190566047416384fd0a061c642478429019a08dc3f782c302721c9a04bc42b0c5102562d4871d0c51021e314810b04ae186438e861f023a1c543e2842b0c4e18840db8777046e0acc14d862b069e1e1c430401983d60b9200bc0170c5207342f440178d1e005c2e2801300321bca00bc6290c121d7400b868f00261bcc0c181290f2e2712042c8570c5501de0ea887a80df215c2f5404583d2038a01ac1a302e6011c4e3806e8063242c110401b810a06a400d808f037a032400d8085011e00d4056830b0065006e40b88dc8013025400d860f0062002403b40318036183c04a80fb0056002405480a11209006e047808700361d64051801b012a06fc03b876b0161006e022875901fa18d40218137003600c4015809f0c6e2714098864b046e004c20e832d0ab2158c1ad871909ce0e741cc824b07ca0f8c113812509620852022c095037e025c0158045008e021407780ac808b025c0188095037e183c3ac8045030a04540af80c105a9025e04a81bf018e025a04ac905010a02540538046812b010c052864b06ae02543238905010a01e4059841d0ab2141c39782dd10b6105431885b903ee04b420083df092a18da059c043016600c431b87590802040a059c12b02aa061430740a7920a00243074097812e1d62052c9050c1e2714004c085005600243ac40958e3a1d6404a802b120a028e04280978012183a04ac08f010f00cc32581431275010e246804280ef00ac037c0fb0161010e065863e807707a4101402f812e06644e2401f8252045c0a94017817a005c00f802f0996045430c4017827600c400b83b70eea0c5406e8232803f007c043876501461d9c07680950161007e01780b90086021400f80a5014e01bc09d815d103606dc1868079005e043c01d80b7046e20744b5879c80df05740b181a3043500ee00f81b7005e043c5018229072614bc2b885e10376074449b80bf0db5007e132801f01f2098a00fc01f02b209a200fc043010a0574122813b019e007c3ae80db0f19007e01d80cf005e02cc0328043010a0574087813b011e206c03b806f03a2007c36e847f0da1007e068801f06ae1b5a03bc02f041a1c7403b40d192f214c436d40cf886202f601780b98eba0454314403b8166010c042815d04d2068c0aa80bd076607643cb81f1017200ea05ec245027610ac06d401f803e14c436b80bd0d95007e00f80bd0d9d010e3b280ed014602c44be8043036d028e0178147005605640d240438e2a00bc3b280ed0146010a05bc66d0da1028e40d814d0851010e3b3813b0a1e150c293402f835a04a4017852704b2028c06880b1008606b4094809586021d72021c02f035a04a4293813b012a010c051825901a202a403280b1035a04a408f80e703d2033c07a813f016d033e4cf86ca816f267c2f34095835a04a44e7850e808700bc051825901a202a403280b1035a04a44e7819702ae0ecc3ae80430dba039c0f486d101ea033a021c13b139e028c0d6812904b2034405880a9032e05fc10d815707661d740ee8065012a053c02186a501ea04fc2ec4095814606b4094825901a202c401781e90a4d010e06b8065029e07fc20e85590ab61cbc384861d111604d2017c04302920344051813b035a0964054802f012a019408f89390bb1010e08380a3035a096406880a9016200bc0d4821902b204a405b804303be16720a4c0d1014606b412c80a9016200bc0df812913c2177a083c0d1014606b412c80b1005e06dc094875d0276273c0d68129023e062a068c1ad014600ac0a48170812b00c40f380b0805f04ec12c81ad0252028c4e78107012a00c412b80b1061600bc10d81970dde1b2c11c813f0bcd00be0ee815903de086401786ef0dd619e420e84c31095025608382d904b206b408f80a30276065412e81590432) (ReplayFast.packedGroup 6 0x34048802705b2010c332802705b2010c1038663026a00ac03681e9004600740fc832b106500761d782d900860074329402b805e01aa013c135000a002402580410076013c01e83af004e02841068061083a01642ac806502ce1c641da81d712de10441ed802a807b001421083d10ab2156c28387190e3e1c142d78087013200f41ed8351005607cc3d2404f800a01ba01dc18d0269002601d802f00110076011801c807718bc017c20d007500960468052803f01c400f81a08037226c110400d811600bc001809110ba013c007864907ee00dc09a801b0b5618d421285590aca156c2b185070e1612e438f84e70356237c471863108721c1444d889d0c5e20441e483d5043e052c18f8321004a18dc0e481d7001a019c02d4025804a093c126838d046a22a400c811f13e618fa02dc09b00fd013e42e807b1101012e45e85c6808f156c38f8705020900de0028035801e16aa017c887000600d409a81bf00b600441118037005e191201bc1bf00b6006c01180a4806b00d4016c5f1005a084a01ac003004601ec01a801d83ce075c0f8813d003a0254025807f0126271c01b8046806b003c05183cf07aa029c1c68113022218d431b84250ab2156c3848277006a013c042888b00be110c24140a7815e18da051c26b0c6d01ee0078003075e01ae0d588450c61000e03d803880030004001806a807700b40d040118022028a00ec03b003900660368018803b09fc00e40a58326072411840a380360b4a04cc0870131016e2cc801b05a100de01b805a813f0f6c0c3808c8137024c023400d81d6003201bc037001900f6232803c8133118c01e4095838e00f2049c3ef00790236078803c810f07ec01e408591a2021203ec43308b101ee01f827880ef026409a406f80de1712003c07b0c5e04d400285ab017600242f883d1026a0cd4210855b0e12234400340318e0a0f541e7889b03c200c2039c37100f901b60e2803c80a310cc028406781ee003201dc1ed001900e601c8646806701c4109402d80da0032011c0f30019006e0e0800c802301cc006400f8022003649e806f0bd204ec2ea800f0bbe175c2e784250ab215942ad85070e321cbc385871f001a006c2f580ab11c6174c382843907920f441ea85d10892179c195821f063e0c8418e888d0bda00b406a82110efa07740bc88430bba070c20783db07320e6c11a811f040a008a016c00f0bbe00cc0e4803b0bc1008e2f0882d035d0036016806f0bd2173c00785df00ee0cac00685a500e2008c087892d08f1008e2e7800f1232177a006c5d700ee175403785e90b9e10942ad871f11c6021c221804509260f442b284810e16156438c800f0276037c4ca88c5001a019c0618023047e172c026820d12520272043c06f0bd2173c0438700811301c411d4087887202ac2e9408382c2087c1368270807726742ec4031928600c2003c005000d003e09d800f005b17ac00dc2e10b9d003e03785e90036003c05d401b8ba2006c2f0893d0baa0af404c85ed00de17a4007841d0ab2156c283871f0e0a174c049878b023e01e41f987a507b60daa00dc93d0baa00142d282bd0036035c2e8803b013217b200dc5cf127a175400285a505b21744021801b0f7e00b43da400f801e01de03785e9102210e40d585d2801f01bc2f484210ab609dc38485650e16156422181ab0ba60cc419c88af00ee105c0cd8083045e003c165408386620ce42eb83cf048d01de1b1893d0baa00142d285d70372120c05a82b303ba17843df85d080eb009c0e74045845a24bc022406f807e00e2032c5b5000a1a9202ac17700aa0e6a01fc1cb01060b24032803f031e022403a406581060b2401f818f00de020c164803f031e020c1648077066a001401f80650b4a1f142f082b3015625943cf403f807e020c164403f80ee0684055803f126e007c0d0810f017e10e42b8852f010e1e74265408791060e4446d408390ae020c09d80770022068421480e504c2099c0fe82548107002c08680730e3a1d2442a85d080ef025c0e588f1040e004416480050b49007e03b801e80ff094c00f406181fe007a029c127003d012e0a0801e806f00dc00f403f8232007a013c191003d00460e9801e800f0cd42ad871f0106014c2b185250aca12e43858831089a20844858007002209441c6822f043a12141bc8087004e05ec0a2403383d607140fc40238e02012c224890b04ea0882009c5ab007e004c20f855b0e3e159438585590e5e10cc01985b3009620443d485a5003e018403f8023042101fe105837108b5018619b820f042e03841b88243077a25b2019c0130066171c20f85650e161564397801f086616cc03085a50046090422d40618ab21cbc219896903ca0182019c53f002610742ac872f0066170c424817c806700cc04f815080fb0c7c10f40158072005202bc0090c5d01260098090808316f400286c4807300e432585cf0836004c31981cd003d00d6384827711ce00d201cc0410b56012401c864508560c340db863d0eee01ea024c7e50c6d01060ad8039083618cc00281750c7a10ac0d98309008218da01cc42b007218cc02484290c5e101c10d877307de03a42e74049807218cc0fa862e807304cc02486370072034a024c3090ea6028a01cc0a50c7e08dc04a85ab000a18f431781b30092037c01282370c6a00e2024c02501be)) (q (ReplayFast.packedGroup 4 0x1409a800700a60f6c028896d06a2003c31f81090c6d001615e8004800f0004007800700ee24f43194007800224f402488870002000c20f82bd001207ac0d8800f0c6a001c03481048013221c00182bd083e156c38f85590e5e004431a81ab11c618c4000870503c60aec40983d500e61c4a003c63f000210742ac856309ce141c21986350c6e08dc0c383e301062042002c00100ee000e49e8090800324f442e8007001a00040488649007e1bc400180df084a159438586650016224410840018122001c002800d01be000c09b8009001e005431a85590aca156c38c870b09021c7c09d80290c62231410888e31286011444e8165092612bc497821d04421504026805500020272004c3d1001e008a003c0910006002401a400390ba022c440800701220034001800f084a15942ad871f0e1618d40d5863111be250c471892f113a006a003c007002e169c01985f1002f001c00b85c7003e192200bc00f0122003401c8635084a15942ad870b0e3e06ac0188630800f003c0068633000e00e2006c93d10ba220400b801d057a003400786350c5e008c00a83c907a20f3c2ac855b0ac60ebc283871f09ce01d4012863701ae006431f8237013e020c04c877b0c61008e0238014802f00740068137012e005a00ec85d003a024401b8134803b) (ReplayFast.packedGroup 3 0x224f40248063110e000437e8887000600340018005026a002c4438009000600042198013084215642ad872f0e3e25a441c8007000210842b185250ab61c7c2b284810e16037c1ea83cf065e06d446289ed047a125c026818100b90026001888700120036000841f0aca001c2ad871f0e1623a446089ed047900260018005026a0024005c02d0112015a004c88707a20ebc005800900c20202004c0070006000400984210aca12042ac872f110e0f441d783d5079e0f242f8805300120f6c03e808f0486227c03c80208017003c31740098002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287668 : (runProg 6 (evenMask 217) (s2287668,get4 s2287668 0) p2287668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h26 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h92 h94 h113 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2287668 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1597,(R (R Z2881 u52 52) u64 64),Z3991⟩,⟨(R (R Z514 u3 3) u27 27),(R u101 Z1940 101),Z3339,Z4067⟩,⟨(R u1 Z819 1),Z2259,Z3710,(R u1 Z819 1)⟩,⟨Z1200,(R Z2485 u128 128),Z3884,Z1200⟩⟩,⟨⟨Z159,(R u37 (R u1 Z1677 1) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4009 u22 22)⟩,⟨Z576,Z2031,Z3439,Z4101⟩,⟨Z921,(R u37 Z2281 37),Z3760,Z921⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2626,Z3936,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1814 u97 97),Z3158,(R Z4027 u26 26)⟩,⟨(R u7 Z714 7),Z2124,Z3545,Z4128⟩,⟨(R (R Z994 u28 28) u52 52),Z2362,Z3820,(R (R Z994 u28 28) u52 52)⟩,⟨(R u94 Z1533 94),(R u37 Z2716 37),Z3955,(R u94 Z1533 94)⟩⟩,⟨⟨(R u1 Z396 1),(R u101 Z1892 101),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4046 u27 27)⟩,⟨Z778,(R (R Z2195 u44 44) u59 59),Z3653,Z4149⟩,⟨Z1125,Z2406,Z3862,Z1125⟩,⟨Z1556,Z2815,(R Z3972 u14 14),Z1556⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1606,(R Z2906 u128 128),Z3996⟩,⟨Z538,(R u37 (R u7 Z1974 7) 37),Z3384,Z4072⟩,⟨(R u65 Z840 65),Z2263,Z3718,(R u65 Z840 65)⟩,⟨Z1212,(R u121 (R u113 Z2529 113) 121),Z3900,Z1212⟩⟩,⟨⟨(R Z164 u3 3),(R u50 Z1726 50),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4014 u22 22)⟩,⟨(R Z593 u92 92),Z2051,Z3469,Z4107⟩,⟨Z945,(R (R Z2325 u105 105) u125 125),Z3764,Z945⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2679,(R Z3941 u22 22),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z334,(R (R Z1839 u44 44) u52 52),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4032 u26 26)⟩,⟨(R u71 Z739 71),(R (R Z2140 u44 44) u58 58),Z3610,Z4135⟩,⟨Z1002,Z2373,Z3826,Z1002⟩,⟨(R u94 Z1537 94),Z2753,Z3959,(R u94 Z1537 94)⟩⟩,⟨⟨Z455,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z3263 u123 123) u125 125),Z4050⟩,⟨Z787,(R (R Z2219 u105 105) u123 123),Z3660,Z4160⟩,⟨(R u7 Z1145 7),Z2430,Z3868,(R u7 Z1145 7)⟩,⟨Z1568,Z2830,(R Z3977 u14 14),Z1568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2910 u128 128),(R (R Z4000 u22 22) u27 27)⟩,⟨Z547,(R u101 (R u71 Z2000 71) 101),Z3390,Z4077⟩,⟨(R u50 Z868 50),Z2267,Z3742,(R u50 Z868 50)⟩,⟨Z1221,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3910,Z1221⟩⟩,⟨⟨Z187,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4018 u26 26)⟩,⟨(R Z597 u92 92),Z2057,Z3506,Z4112⟩,⟨Z961,Z2335,Z3780,Z961⟩,⟨Z1447,Z2690,Z3945,Z1447⟩⟩,⟨⟨(R u7 Z342 7),Z1845,Z3211,(R Z4036 u27 27)⟩,⟨(R u71 Z749 71),(R Z2165 u105 105),Z3616,Z4139⟩,⟨(R Z1018 u92 92),Z2382,Z3830,(R Z1018 u92 92)⟩,⟨(R u94 Z1542 94),(R u50 Z2764 50),(R (R Z3963 u14 14) u27 27),(R u94 Z1542 94)⟩⟩,⟨⟨Z482,(R u37 Z1910 37),Z3322,Z4056⟩,⟨Z795,Z2251,Z3666,Z4165⟩,⟨(R u71 Z1163 71),Z2439,Z3876,(R u71 Z1163 71)⟩,⟨Z1584,Z2855,(R Z3981 u26 26),Z1584⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u94 Z1634 94),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R Z4005 u22 22)⟩,⟨(R (R Z570 u28 28) u44 44),Z2025,Z3427,Z4089⟩,⟨Z895,Z2271,Z3756,Z895⟩,⟨Z1227,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3926,Z1227⟩⟩,⟨⟨Z288,(R Z1788 u3 3),(R u57 Z3112 57),(R Z4023 u26 26)⟩,⟨(R u94 Z697 94),(R u57 Z2076 57),Z3515,Z4116⟩,⟨Z973,Z2346,Z3787,Z973⟩,⟨(R Z1472 u30 30),(R Z2694 u114 114),Z3950,(R Z1472 u30 30)⟩⟩,⟨⟨(R u71 Z366 71),Z1869,(R (R Z3233 u59 59) u64 64),(R Z4041 u27 27)⟩,⟨Z768,Z2170,Z3620,Z4144⟩,⟨(R (R Z1044 u5 5) u22 22),Z2392,Z3858,(R (R Z1044 u5 5) u22 22)⟩,⟨(R u94 Z1546 94),Z2794,(R Z3968 u14 14),(R u94 Z1546 94)⟩⟩,⟨⟨Z493,(R u101 Z1936 101),Z3331,Z4061⟩,⟨Z801,Z2255,Z3690,Z801⟩,⟨Z1182,(R (R Z2461 u44 44) u64 64),Z3880,Z1182⟩,⟨Z1591,Z2862,Z3985,Z1591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1598,(R (R Z2884 u52 52) u64 64),Z3992⟩,⟨(R (R Z519 u3 3) u27 27),(R u37 (R u7 Z1962 7) 37),Z3351,Z4068⟩,⟨(R u1 Z823 1),Z2260,Z3712,(R u1 Z823 1)⟩,⟨Z1202,(R Z2486 u128 128),Z3885,Z1202⟩⟩,⟨⟨Z160,Z1712,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4010 u22 22)⟩,⟨Z577,Z2033,Z3443,Z4103⟩,⟨Z924,(R u37 Z2285 37),Z3761,Z924⟩,⟨Z1384,Z2627,Z3938,Z1384⟩⟩,⟨⟨(R u71 Z321 71),(R Z1817 u97 97),Z3166,(R Z4029 u26 26)⟩,⟨(R u7 Z722 7),Z2126,Z3548,Z4130⟩,⟨(R (R Z995 u28 28) u52 52),Z2367,Z3823,(R (R Z995 u28 28) u52 52)⟩,⟨(R u94 Z1534 94),(R Z2722 u49 49),Z3956,(R u94 Z1534 94)⟩⟩,⟨⟨(R u1 Z401 1),(R u101 Z1895 101),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4047 u27 27)⟩,⟨(R Z779 u14 14),Z2203,Z3654,Z4150⟩,⟨(R u7 Z1132 7),Z2411,Z3863,(R u7 Z1132 7)⟩,⟨Z1557,Z2817,(R Z3973 u14 14),Z1557⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1614,(R Z2907 u128 128),Z3997⟩,⟨(R Z540 u73 73),(R u101 (R u71 Z1988 71) 101),Z3385,Z4074⟩,⟨(R u113 (R u65 Z847 65) 113),Z2264,Z3719,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1213,(R (R u113 (R Z2537 u97 97) 113) u114 114),(R Z3902 u22 22),Z1213⟩⟩,⟨⟨Z184,(R u50 Z1728 50),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4015 u22 22)⟩,⟨Z594,Z2054,Z3472,Z4109⟩,⟨Z948,Z2329,Z3775,Z948⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2680,(R Z3942 u26 26),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1842 u44 44) u52 52),(R (R Z3183 u30 30) u58 58),(R Z4033 u26 26)⟩,⟨(R u71 Z740 71),(R (R Z2141 u44 44) u58 58),Z3613,Z4136⟩,⟨Z1006,Z2374,Z3827,Z1006⟩,⟨(R u94 Z1538 94),(R u50 Z2754 50),(R Z3960 u14 14),(R u94 Z1538 94)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R u37 Z1906 37),Z3318,Z4051⟩,⟨Z788,(R (R Z2220 u105 105) u123 123),Z3661,Z4162⟩,⟨(R u7 Z1146 7),Z2432,Z3873,(R u7 Z1146 7)⟩,⟨Z1569,Z2834,(R Z3978 u14 14),Z1569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1630 u30 30) u64 64),(R Z2911 u128 128),(R Z4001 u22 22)⟩,⟨Z548,Z2011,Z3415,Z4078⟩,⟨(R u50 Z880 50),Z2268,Z3746,(R u50 Z880 50)⟩,⟨Z1224,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3916,Z1224⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3106 57),(R Z4019 u26 26)⟩,⟨(R Z598 u92 92),(R u57 Z2067 57),Z3508,Z4113⟩,⟨Z964,Z2340,Z3782,Z964⟩,⟨(R Z1469 u30 30),Z2691,Z3946,(R Z1469 u30 30)⟩⟩,⟨⟨(R u7 Z343 7),Z1848,Z3225,(R Z4038 u27 27)⟩,⟨(R u71 Z751 71),(R (R Z2166 u105 105) u122 122),Z3617,Z4140⟩,⟨(R Z1020 u92 92),Z2383,Z3833,(R Z1020 u92 92)⟩,⟨(R u94 Z1543 94),Z2767,(R Z3964 u14 14),(R u94 Z1543 94)⟩⟩,⟨⟨Z485,(R u37 Z1911 37),Z3324,Z4057⟩,⟨Z797,Z2252,Z3668,Z4166⟩,⟨(R u71 Z1172 71),(R (R Z2456 u44 44) u64 64),Z3877,(R u71 Z1172 71)⟩,⟨Z1585,Z2856,(R Z3982 u27 27),Z1585⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1657 u92 92) u128 128),Z3052,(R Z4006 u22 22)⟩,⟨(R (R Z571 u28 28) u44 44),Z2028,Z3432,Z4095⟩,⟨Z901,Z2273,Z3757,Z901⟩,⟨(R u57 Z1253 57),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3930,(R u57 Z1253 57)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1791 u3 3),(R u57 Z3116 57),(R Z4024 u26 26)⟩,⟨(R u7 Z707 7),(R u57 Z2080 57),Z3519,Z4118⟩,⟨Z976,(R Z2351 u14 14),Z3789,Z976⟩,⟨(R u94 Z1529 94),Z2700,Z3951,(R u94 Z1529 94)⟩⟩,⟨⟨Z386,(R u37 Z1876 37),(R (R Z3234 u59 59) u64 64),(R Z4042 u27 27)⟩,⟨Z775,(R (R Z2191 u44 44) u59 59),Z3645,Z4145⟩,⟨(R (R Z1046 u5 5) u22 22),Z2394,Z3859,(R (R Z1046 u5 5) u22 22)⟩,⟨(R u94 Z1550 94),Z2806,(R Z3969 u14 14),(R u94 Z1550 94)⟩⟩,⟨⟨Z494,(R u101 Z1937 101),Z3333,Z4063⟩,⟨Z802,Z2256,Z3696,Z802⟩,⟨Z1187,Z2479,Z3881,Z1187⟩,⟨Z1592,Z2863,Z3987,Z1592⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1600,(R (R Z2885 u52 52) u64 64),Z3994⟩,⟨Z525,(R u37 (R u7 Z1971 7) 37),Z3353,Z4070⟩,⟨(R u1 Z825 1),Z2261,Z3713,(R u1 Z825 1)⟩,⟨(R Z1205 u22 22),(R Z2487 u128 128),Z3896,(R Z1205 u22 22)⟩⟩,⟨⟨Z161,Z1723,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4012 u22 22)⟩,⟨Z579,Z2034,Z3445,Z4105⟩,⟨(R (R Z938 u3 3) u27 27),(R u37 Z2291 37),Z3762,(R (R Z938 u3 3) u27 27)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z2645 u123 123),(R Z3939 u14 14),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u71 Z330 71),Z1818,(R (R Z3179 u58 58) u64 64),(R Z4030 u26 26)⟩,⟨(R u7 Z723 7),Z2135,Z3550,Z4132⟩,⟨(R (R Z996 u28 28) u52 52),Z2368,Z3824,(R (R Z996 u28 28) u52 52)⟩,⟨(R u94 Z1535 94),(R u101 Z2729 101),Z3957,(R u94 Z1535 94)⟩⟩,⟨⟨Z440,(R u101 Z1896 101),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4048 u27 27)⟩,⟨(R Z780 u14 14),(R (R Z2217 u105 105) u123 123),Z3656,Z4158⟩,⟨(R u7 Z1135 7),Z2414,Z3864,(R u7 Z1135 7)⟩,⟨Z1562,Z2824,(R Z3975 u14 14),Z1562⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1627 u28 28) u30 30),Z2908,Z3998⟩,⟨(R Z541 u73 73),(R u101 (R u71 Z1997 71) 101),Z3386,Z4075⟩,⟨(R u113 (R u65 Z853 65) 113),Z2265,Z3721,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1215,(R u50 Z2560 50),(R Z3904 u26 26),Z1215⟩⟩,⟨⟨Z185,(R u50 Z1729 50),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4016 u22 22)⟩,⟨(R Z595 u92 92),Z2055,Z3483,Z4110⟩,⟨Z952,Z2330,Z3776,Z952⟩,⟨(R (R Z1392 u92 92) u123 123),Z2681,(R Z3943 u27 27),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1843 u44 44) u52 52),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4034 u27 27)⟩,⟨(R u71 Z745 71),(R Z2142 u58 58),Z3614,Z4137⟩,⟨Z1009,Z2379,Z3828,Z1009⟩,⟨(R u94 Z1540 94),Z2755,(R (R Z3961 u14 14) u22 22),(R u94 Z1540 94)⟩⟩,⟨⟨Z478,(R u37 Z1907 37),Z3319,Z4053⟩,⟨Z790,(R (R Z2222 u105 105) u123 123),Z3663,Z4163⟩,⟨(R u7 Z1148 7),Z2435,Z3874,(R u7 Z1148 7)⟩,⟨(R Z1574 u27 27),Z2837,(R Z3979 u14 14),(R Z1574 u27 27)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1631 u28 28) u64 64),(R u57 Z2924 57),(R Z4002 u22 22)⟩,⟨Z557,Z2022,Z3424,Z4085⟩,⟨Z891,Z2269,Z3752,Z891⟩,⟨Z1225,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3922,Z1225⟩⟩,⟨⟨(R Z190 u66 66),Z1765,(R u57 Z3110 57),(R Z4020 u26 26)⟩,⟨(R (R Z621 u5 5) u14 14),(R u57 Z2070 57),Z3509,Z4114⟩,⟨Z966,Z2341,Z3784,Z966⟩,⟨(R Z1470 u30 30),Z2692,Z3948,(R Z1470 u30 30)⟩⟩,⟨⟨(R u7 Z344 7),Z1858,Z3231,(R Z4039 u27 27)⟩,⟨Z758,(R (R Z2167 u105 105) u122 122),Z3618,Z4142⟩,⟨(R Z1021 u92 92),Z2385,Z3835,(R Z1021 u92 92)⟩,⟨(R u94 Z1544 94),(R u50 Z2770 50),(R Z3965 u14 14),(R u94 Z1544 94)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u37 Z1913 37),Z3327,Z4058⟩,⟨Z798,Z2253,Z3670,Z4167⟩,⟨(R u71 Z1174 71),(R (R Z2458 u44 44) u64 64),Z3878,(R u71 Z1174 71)⟩,⟨Z1586,Z2858,Z3983,Z1586⟩⟩⟩,⟨⟨⟨Z155,(R u37 (R u1 Z1666 1) 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4007 u22 22)⟩,⟨(R (R Z572 u28 28) u44 44),Z2029,Z3433,Z4097⟩,⟨(R (R Z915 u66 66) u114 114),Z2276,Z3758,(R (R Z915 u66 66) u114 114)⟩,⟨(R u57 Z1254 57),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3932,(R u57 Z1254 57)⟩⟩,⟨⟨(R u7 Z304 7),Z1799,(R u57 Z3117 57),(R Z4025 u26 26)⟩,⟨(R u7 Z710 7),Z2117,Z3524,Z4124⟩,⟨Z982,(R Z2353 u14 14),Z3791,Z982⟩,⟨(R u94 Z1531 94),(R u37 Z2703 37),Z3952,(R u94 Z1531 94)⟩⟩,⟨⟨(R u1 Z389 1),(R u37 (R Z1888 u5 5) 37),(R (R Z3236 u59 59) u64 64),(R Z4043 u27 27)⟩,⟨Z776,(R (R Z2193 u44 44) u59 59),Z3651,Z4146⟩,⟨(R (R Z1047 u5 5) u22 22),Z2401,Z3860,(R (R Z1047 u5 5) u22 22)⟩,⟨Z1553,Z2808,(R Z3970 u14 14),Z1553⟩⟩,⟨⟨Z497,(R u101 Z1938 101),Z3335,Z4064⟩,⟨Z811,Z2257,Z3707,Z811⟩,⟨Z1191,(R Z2482 u128 128),Z3882,Z1191⟩,⟨Z1594,Z2869,Z3988,Z1594⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1603,Z2892,Z3995⟩,⟨Z529,(R u37 (R u7 Z1973 7) 37),Z3382,Z4071⟩,⟨(R Z833 u49 49),Z2262,Z3716,(R Z833 u49 49)⟩,⟨Z1209,(R u121 (R u113 Z2525 113) 121),(R Z3898 u14 14),Z1209⟩⟩,⟨⟨(R Z163 u3 3),(R u50 Z1724 50),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4013 u22 22)⟩,⟨Z581,Z2035,Z3449,Z4106⟩,⟨(R (R Z943 u3 3) u27 27),(R u101 Z2304 101),Z3763,(R (R Z943 u3 3) u27 27)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2678,Z3940,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1819,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4031 u26 26)⟩,⟨(R u71 Z736 71),(R (R Z2138 u44 44) u58 58),Z3589,Z4133⟩,⟨Z999,Z2370,Z3825,Z999⟩,⟨(R u94 Z1536 94),(R u113 (R u101 Z2732 101) 113),Z3958,(R u94 Z1536 94)⟩⟩,⟨⟨Z444,(R u101 Z1901 101),(R (R Z3262 u123 123) u128 128),(R Z4049 u27 27)⟩,⟨Z785,(R Z2218 u105 105),Z3658,Z4159⟩,⟨(R u7 Z1139 7),Z2418,Z3866,(R u7 Z1139 7)⟩,⟨Z1563,Z2829,(R Z3976 u14 14),Z1563⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2909 u128 128),(R (R Z3999 u22 22) u26 26)⟩,⟨Z546,(R u101 (R u71 Z1999 71) 101),Z3388,Z4076⟩,⟨Z864,Z2266,Z3722,Z864⟩,⟨Z1220,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R Z3906 u27 27),Z1220⟩⟩,⟨⟨Z186,(R u50 Z1732 50),(R (R (R Z3103 u92 92) u123 123) u128 128),(R (R Z4017 u26 26) u27 27)⟩,⟨(R Z596 u92 92),Z2056,Z3501,Z4111⟩,⟨Z958,Z2332,Z3778,Z958⟩,⟨(R (R Z1393 u89 89) u123 123),Z2682,Z3944,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1844 u44 44) u52 52),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4035 u27 27)⟩,⟨(R u71 Z748 71),(R (R Z2143 u44 44) u58 58),Z3615,Z4138⟩,⟨(R Z1017 u92 92),Z2380,Z3829,(R Z1017 u92 92)⟩,⟨(R u94 Z1541 94),(R u50 Z2758 50),(R (R Z3962 u14 14) u26 26),(R u94 Z1541 94)⟩⟩,⟨⟨Z479,(R u37 Z1908 37),Z3321,Z4054⟩,⟨Z791,Z2250,Z3665,Z4164⟩,⟨(R u7 Z1149 7),Z2437,Z3875,(R u7 Z1149 7)⟩,⟨Z1580,Z2841,(R Z3980 u22 22),Z1580⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2928 57),(R Z4003 u22 22)⟩,⟨(R (R Z569 u28 28) u44 44),Z2023,Z3425,Z4087⟩,⟨Z892,Z2270,Z3754,Z892⟩,⟨Z1226,Z2594,Z3924,Z1226⟩⟩,⟨⟨Z287,Z1773,(R u57 Z3111 57),(R Z4022 u26 26)⟩,⟨(R u94 Z695 94),(R u57 Z2074 57),Z3510,Z4115⟩,⟨Z970,Z2343,Z3786,Z970⟩,⟨(R Z1471 u30 30),Z2693,Z3949,(R Z1471 u30 30)⟩⟩,⟨⟨(R u71 Z365 71),Z1868,(R (R Z3232 u59 59) u64 64),(R Z4040 u27 27)⟩,⟨Z764,(R (R Z2168 u105 105) u122 122),Z3619,Z4143⟩,⟨(R Z1022 u92 92),Z2388,Z3854,(R Z1022 u92 92)⟩,⟨(R u94 Z1545 94),Z2783,(R Z3966 u14 14),(R u94 Z1545 94)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R u101 Z1932 101),Z3328,Z4060⟩,⟨Z799,Z2254,Z3689,Z799⟩,⟨(R u71 Z1175 71),(R (R Z2460 u44 44) u64 64),Z3879,(R u71 Z1175 71)⟩,⟨Z1590,Z2859,Z3984,Z1590⟩⟩⟩,⟨⟨⟨Z158,(R u37 (R u1 Z1672 1) 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4008 u22 22)⟩,⟨Z574,Z2030,Z3434,Z4099⟩,⟨Z917,(R u37 Z2278 37),Z3759,Z917⟩,⟨(R u94 Z1331 94),(R (R Z2620 u49 49) u59 59),Z3934,(R u94 Z1331 94)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1813 u97 97),(R u57 Z3118 57),(R Z4026 u26 26)⟩,⟨(R u7 Z713 7),Z2122,Z3525,Z4126⟩,⟨(R (R Z992 u28 28) u52 52),Z2359,Z3801,(R (R Z992 u28 28) u52 52)⟩,⟨(R u94 Z1532 94),(R u37 Z2710 37),Z3953,(R u94 Z1532 94)⟩⟩,⟨⟨(R u1 Z395 1),(R u101 Z1889 101),Z3257,(R Z4045 u27 27)⟩,⟨Z777,(R (R Z2194 u44 44) u59 59),Z3652,Z4148⟩,⟨Z1050,Z2404,Z3861,Z1050⟩,⟨Z1555,Z2811,(R Z3971 u14 14),Z1555⟩⟩,⟨⟨Z500,(R u101 Z1939 101),Z3337,Z4065⟩,⟨(R u1 Z814 1),Z2258,Z3708,(R u1 Z814 1)⟩,⟨Z1199,(R Z2484 u128 128),Z3883,Z1199⟩,⟨Z1595,(R (R Z2880 u52 52) u64 64),Z3990,Z1595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287668 ok2287668)
