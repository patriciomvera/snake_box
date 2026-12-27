import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2292840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962437656616) (lf 57349) (lf 57349)) (lf 106113677910169) (lf 35738289143856) (lf 61029808365639)) (node (node (lf 7379454313395251101828) (lf 15033172047) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6715398561535624495238) (lf 8560226109437932765320) (lf 132507192107185)) (node (lf 10182981044251920580612) (lf 7449468971) (lf 6107603027) (lf 3195163)) (node (lf 10470252690) (lf 1499191) (lf 53332555702301) (lf 3219847))) (node (node (node (lf 1089541) (lf 123156845821996) (lf 1089541) (lf 1089541)) (lf 8265006124671624741008) (lf 581699) (lf 132506789404841)) (node (lf 253959) (lf 97318121808009) (lf 7315529805) (lf 2105565)) (node (lf 30238247673875) (lf 1450033) (lf 120960776315076) (lf 3326257)) (node (lf 6936696433977169445004) (lf 34088887402538) (lf 6510338135) (lf 13422362631))) (node (node (node (lf 13221666949) (lf 109964048269376) (lf 13221666949) (lf 13221666949)) (lf 3020202019) (lf 97926090784102505085681668) (lf 7584194605)) (node (lf 3288604689) (lf 1417261) (lf 8707854109071898083468) (lf 17248821441)) (node (lf 118209782210711) (lf 62126769446929) (lf 122060287959190) (lf 3195211)) (node (lf 10805829787) (lf 12953559197) (lf 53332622934048) (lf 94568200896536))) (node (node (node (lf 40133852209157) (lf 15033172035) (lf 40133852209157) (lf 40133852209157)) (lf 56628003282983) (lf 1646665) (lf 7449960495)) (node (lf 3422740499) (lf 3984712917445207425036) (lf 53331750363153) (lf 3227913)) (node (lf 119307817394327) (lf 132504104607889) (lf 977398781112287384) (lf 3277149)) (node (lf 53328528793625) (lf 4228309023) (lf 843875) (lf 105563585773596)))) (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 106113677893785) (lf 35738154827808) (lf 60480052543526)) (node (node (lf 24740957888517) (lf 16107044943) (lf 24740957888517) (lf 24740957888517)) (lf 26940786663461) (lf 630851) (lf 132507057856689)) (node (lf 14295408787) (lf 4058562945784431853606) (lf 6107586579) (lf 3178785)) (node (lf 18143888187405) (lf 34088551858214) (lf 123709890928845) (lf 10470088732))) (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (lf 2885984291) (lf 1630403) (lf 128108541313192)) (node (lf 1302673) (lf 1044928033423917192) (lf 7315628109) (lf 1810621)) (node (lf 47832447000599) (lf 35737416622121) (lf 120960574849172) (lf 3277117)) (node (lf 8117414157133615890572) (lf 34088216248346) (lf 6376087583) (lf 14227767303))) (node (node (node (lf 188423) (lf 117660629778496) (lf 188423) (lf 188423)) (lf 3020201989) (lf 918844288368394372) (lf 16175177933)) (node (lf 11879456909) (lf 59926672416811) (lf 778319) (lf 3187075)) (node (lf 7896026205551422750854) (lf 97318524526761) (lf 123709622509781) (lf 3342667)) (node (lf 10671579287) (lf 12684992669) (lf 123710025179297) (lf 13087473688))) (node (node (node (lf 40134926082057) (lf 16107044931) (lf 40134926082057) (lf 40134926082057)) (lf 88858040197222780681601030) (lf 43985364631620) (lf 131957436235982)) (node (lf 10403094675) (lf 130304007577765) (lf 101553901283135817486237712) (lf 3162383)) (node (lf 720660063086346376) (lf 8855301943827497287824) (lf 6241869907) (lf 3293535)) (node (lf 53328528777241) (lf 4228309039) (lf 6913024035) (lf 10469629980)))) (node (node (node (node (lf 1335429) (lf 100067101294636) (lf 1335429) (lf 1335429)) (lf 106113677861009) (lf 869299194305052832) (lf 131407277777063)) (node (node (lf 95118293049477) (lf 126458065109076) (lf 95118293049477) (lf 95118293049477)) (lf 26391030841380) (lf 876635) (lf 9445818464107209818288)) (node (lf 117108257235077) (lf 16040468655) (lf 51132995510293) (lf 3260711)) (node (lf 2213753419977885646860) (lf 279253416822489110) (lf 14832804045) (lf 11543830572))) (node (node (node (lf 2508919334607006007301) (lf 13893025846) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3615787041520735256611) (lf 42336097181701) (lf 7449960547)) (node (lf 1433759) (lf 58827026571307) (lf 15906513101) (lf 7449862207)) (node (lf 84023517438318590189256710) (lf 26941055115281) (lf 51682885648454) (lf 3227973)) (node (lf 4228128799) (lf 4094009373) (lf 123160269275294) (lf 15033171975))) (node (node (node (lf 1237127) (lf 13422362691) (lf 1237127) (lf 1237127)) (lf 11611218085) (lf 56630687899719) (lf 1957999)) (node (lf 11879587985) (lf 33538393350181) (lf 1827023) (lf 3252619)) (node (lf 18143619751945) (lf 132504104607919) (lf 123709622509721) (lf 3342673)) (node (lf 14966579351) (lf 4362592287) (lf 123709622460577) (lf 116558433779736))) (node (node (node (lf 92919001325701) (lf 117661166649416) (lf 92919001325701) (lf 92919001325701)) (lf 100616656707747) (lf 119310502125765) (lf 62129856946257)) (node (lf 15944596496403) (lf 8707709976289488486564) (lf 123709085556881) (lf 3293455)) (node (lf 972865490711134344) (lf 417827) (lf 6107586587) (lf 3309933)) (node (lf 35736342700049) (lf 105565935550638) (lf 7315431461) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 109962706092076) (lf 1335443) (lf 1335443)) (lf 7084274890716363292816) (lf 1153027620231053472) (lf 127558852591782)) (node (node (lf 918828892453707908) (lf 131955757547606) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318121824421) (lf 13826097346) (lf 811059)) (node (lf 14295408773) (lf 12819226791) (lf 414377900465750036) (lf 3309867)) (node (lf 103914654638229) (lf 12752183446) (lf 1008927826794610844) (lf 12886007872))) (node (node (node (lf 10000375941) (lf 126456051843126) (lf 10000375941) (lf 10000375941)) (lf 93469629776035) (lf 5704884293) (lf 7584194667)) (node (lf 1187857) (lf 10994736874783114616866) (lf 13758931085) (lf 7382745150)) (node (lf 100615985504407) (lf 62125695672337) (lf 122610110881943) (lf 3260743)) (node (lf 4228112407) (lf 12953559197) (lf 53332690051105) (lf 16107044871))) (node (node (node (lf 13745036271621) (lf 14227767363) (lf 13745036271621) (lf 13745036271621)) (lf 1368103) (lf 127008023060679) (lf 62129856897071)) (node (lf 1543675923) (lf 59927477723173) (lf 62127843418185) (lf 3326211)) (node (lf 17593863929864) (lf 132504104607917) (lf 119311307448473) (lf 3342675)) (node (lf 18144022470681) (lf 4362592311) (lf 9445746397716005191840) (lf 131951596797976))) (node (node (node (lf 110512261177481) (lf 14227767375) (lf 110512261177481) (lf 110512261177481)) (lf 127005875314855) (lf 128107668906183) (lf 62129789829200)) (node (lf 46731190542357) (lf 3288719403) (lf 132506252353681) (lf 3211543)) (node (lf 1946378259) (lf 1540260) (lf 53332555816989) (lf 3309935)) (node (lf 87045020344130017658339344) (lf 1581121) (lf 6577225764) (lf 100066832859176))))) (node (node (node (node (node (lf 155653) (lf 11274936360) (lf 155653) (lf 155653)) (lf 123705863954585) (lf 35738289143840) (lf 61029808365607)) (node (node (lf 1155085) (lf 15034081376) (lf 1155085) (lf 1155085)) (lf 8486285992611741450374) (lf 8560262138234951729288) (lf 141303419363561)) (node (lf 10268876947) (lf 4228243495) (lf 5704933395) (lf 3244315)) (node (lf 10604470418) (lf 34638307680295) (lf 51132995575837) (lf 10200743943))) (node (node (node (lf 872488965) (lf 126455380754476) (lf 872488965) (lf 872488965)) (lf 8265006124671490523280) (lf 680003) (lf 128108608430249)) (node (lf 385055) (lf 128104984289445) (lf 6241755205) (lf 2105533)) (node (lf 47830433718291) (lf 26941189365801) (lf 990910679573102740) (lf 3178813)) (node (lf 8117414157133615939732) (lf 34088887402522) (lf 53332690001951) (lf 13422878792))) (node (node (node (lf 13221798021) (lf 12885549120) (lf 13221798021) (lf 13221798021)) (lf 24741763391493) (lf 117111747322053) (lf 62129722466349)) (node (lf 5436088337) (lf 26941055131685) (lf 1695823) (lf 141303419248833)) (node (lf 6715326495144419672198) (lf 91880723694654925561987088) (lf 118761685827734) (lf 3244363)) (node (lf 10805829783) (lf 12684992669) (lf 53332622835744) (lf 100065759117336))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 44535120453701) (lf 7449927727)) (node (lf 5570224147) (lf 3984766962290204688396) (lf 62127843385361) (lf 3326217)) (node (lf 119307280507017) (lf 7084346957107568115856) (lf 1008925627905540248) (lf 3211615)) (node (lf 53330676293663) (lf 516151) (lf 876643) (lf 10469531676)))) (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938201) (lf 141300197744801) (lf 56631426072614)) (node (node (lf 42334217805837) (lf 16107823216) (lf 42334217805837) (lf 42334217805837)) (lf 22542605918217) (lf 876621) (lf 9445818464107210014928)) (node (lf 10537345173) (lf 11879702699) (lf 102157552558725185994768402) (lf 3277089)) (node (lf 33537319477269) (lf 34088551858198) (lf 15101305045) (lf 11274616839))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 1613893) (lf 131957033337000)) (node (lf 1433745) (lf 1044931881915957384) (lf 3984911095072614285324) (lf 17248788669)) (node (lf 47832446984211) (lf 62125695688745) (lf 990910679573102740) (lf 3350935)) (node (lf 1302559) (lf 1548349) (lf 6376054815) (lf 14228185172))) (node (node (node (lf 319495) (lf 123158187999296) (lf 319495) (lf 319495)) (lf 95119098552483) (lf 954873085387358340) (lf 16175177901)) (node (lf 14026940557) (lf 33538124898341) (lf 909391) (lf 3195139)) (node (lf 1253401) (lf 106114751783085) (lf 119311441764553) (lf 3178833)) (node (lf 12819095707) (lf 1564735) (lf 141302345490641) (lf 109961363914776))) (node (node (node (lf 79790579942186610048679940) (lf 16107724912) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811084653856798556166) (lf 40136872591368) (lf 131957436039342)) (node (lf 10403111059) (lf 103915728511117) (lf 101553901350691461298487312) (lf 3211535)) (node (lf 7969714099905612644488) (lf 450611) (lf 6241869851) (lf 3318163)) (node (lf 35736342732817) (lf 4228309023) (lf 7181459491) (lf 13892812828)))) (node (node (node (node (lf 1597573) (lf 105564659515436) (lf 1597573) (lf 1597573)) (lf 123705863905425) (lf 1153027620231151792) (lf 130857454854342)) (node (node (lf 112711552966797) (lf 131955623329876) (lf 112711552966797) (lf 112711552966797)) (lf 22542538801160) (lf 12175328519692063703106) (lf 9445818464106941382832)) (node (lf 14295441557) (lf 11745452199) (lf 50583239802948) (lf 3309863)) (node (lf 3394471143134332141588) (lf 105015642742935) (lf 121510330736797) (lf 12214255623))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 5704851525) (lf 7449960491)) (node (lf 1695903) (lf 3020251171) (lf 14027432077) (lf 901214)) (node (lf 84023517546408279781031942) (lf 62125695672361) (lf 51682885648406) (lf 3293509)) (node (lf 6375612447) (lf 35738221912093) (lf 122609909481630) (lf 15033491552))) (node (node (node (lf 1368199) (lf 13423370312) (lf 1368199) (lf 1368199)) (lf 11342749829) (lf 98530627489893313900199942) (lf 62129856929895)) (node (lf 14027071633) (lf 59926672416805) (lf 1958095) (lf 3260675)) (node (lf 17593863946260) (lf 106114751766697) (lf 119311441666201) (lf 3227987)) (node (lf 14966841503) (lf 532543) (lf 141302345441441) (lf 117657945423896))) (node (node (node (lf 110511187370117) (lf 123158724870216) (lf 110511187370117) (lf 110511187370117)) (lf 127004935774371) (lf 110514274869385) (lf 62129856946225)) (node (lf 46730922074131) (lf 8707709976289488486540) (lf 132506252353737) (lf 3326223)) (node (lf 972865490711117960) (lf 417811) (lf 423388948615282714) (lf 3211631)) (node (lf 53328528744465) (lf 105565935550622) (lf 7248560196) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 13892943916) (lf 1597587) (lf 1597587)) (lf 8264866511433774596240) (lf 1153027620096835744) (lf 1071984270166769830)) (node (node (lf 253969) (lf 126458870415456) (lf 253969) (lf 253969)) (lf 92919941079177) (lf 1679437) (lf 679987)) (node (lf 7822122132367603810436) (lf 16040452263) (lf 50583239688212) (lf 3178801)) (node (lf 121506840682645) (lf 12282282134) (lf 1826911) (lf 1597447))) (node (node (node (lf 11074117765) (lf 131953610063926) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 46734412128261) (lf 62129722712109)) (node (lf 2214731785) (lf 96218878664867) (lf 15906611405) (lf 7382745150)) (node (lf 118208171548823) (lf 35737416572945) (lf 119311441649815) (lf 3293511)) (node (lf 6375596055) (lf 1581245) (lf 53332689952801) (lf 16107233392))) (node (node (node (lf 22541129293829) (lf 14228676692) (lf 22541129293829) (lf 22541129293829)) (lf 30239321546787) (lf 7896134315035445444742) (lf 7584210991)) (node (lf 1812111379) (lf 59926403915789) (lf 62128917192781) (lf 3350935)) (node (lf 88520954929301) (lf 106114751733905) (lf 123709622395033) (lf 3178845)) (node (lf 35736342749213) (lf 4362592303) (lf 9445746397716005126304) (lf 92369446043676))) (node (node (node (lf 110512261243017) (lf 14228774996) (lf 110512261243017) (lf 110512261243017)) (lf 127005338427555) (lf 128107132035209) (lf 62129789829168)) (node (lf 46730922074117) (lf 3288719399) (lf 8855378520966094717072) (lf 3227927)) (node (lf 6107144219) (lf 1540244) (lf 51133398294557) (lf 3342703)) (node (lf 87046200935750735069642768) (lf 35738356260897) (lf 59380205125668) (lf 105564391079976))))) (node (node (node (node (node (lf 286725) (lf 13892911144) (lf 286725) (lf 286725)) (lf 123708011454623) (lf 292768064666468384) (lf 61029808136231)) (node (node (lf 15944059559941) (lf 15435874383) (lf 15944059559941) (lf 15944059559941)) (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 132507191877809)) (node (lf 117108257235091) (lf 7449468967) (lf 6107619411) (lf 3277083)) (node (lf 1286173) (lf 30239992635415) (lf 12839366271999406604316) (lf 10201653272))) (node (node (node (lf 1409359877) (lf 131952938975276) (lf 1409359877) (lf 1409359877)) (lf 1335331) (lf 811075) (lf 132506789159081)) (node (lf 9961593105864873607174) (lf 792726454291169416) (lf 7315497029) (lf 1941725)) (node (lf 30238650343447) (lf 35737416622125) (lf 120960776315028) (lf 3195197)) (node (lf 8117414157133615939724) (lf 34088887336986) (lf 6510338079) (lf 1695751))) (node (node (node (lf 1105927) (lf 13893107776) (lf 1105927) (lf 1105927)) (lf 3020234789) (lf 117111478853765) (lf 7315497005)) (node (lf 5436219409) (lf 33538393350187) (lf 663631) (lf 141303352131776)) (node (lf 7895918115861830975622) (lf 91882494582086001678942224) (lf 999917878962077846) (lf 3260747)) (node (lf 12819112095) (lf 1548461) (lf 53332488618016) (lf 105563317338136))) (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137507) (lf 40136939708425) (lf 110620845065368920025317422)) (node (lf 3025491222364862709779) (lf 3984766960640735870988) (lf 62128917192721) (lf 3178765)) (node (lf 88520954912905) (lf 8855234388183685070992) (lf 1008925627771322520) (lf 3244383)) (node (lf 18143888220177) (lf 516143) (lf 811043) (lf 13087506460)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 106113677893777) (lf 106115557105825) (lf 60480052314150)) (node (node (lf 9887797112474236461060) (lf 117661971955796) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26940786663433) (lf 745539) (lf 9445818464107210014896)) (node (lf 117108525703317) (lf 11879702695) (lf 1744981) (lf 3211559)) (node (lf 51129505521685) (lf 30239925518358) (lf 15101305037) (lf 11275395112))) (node (node (node (lf 4630683653) (lf 109963377180726) (lf 4630683653) (lf 4630683653)) (lf 3422871587) (lf 46734412161093) (lf 7449976939)) (node (lf 1302663) (lf 1044931881915941000) (lf 14027432133) (lf 15906611389)) (node (lf 47832447049751) (lf 62126769446959) (lf 1761367) (lf 3178821)) (node (lf 2214846491) (lf 4362575917) (lf 105784551419033653416149022) (lf 14362001415))) (node (node (node (lf 581639) (lf 126456722931776) (lf 581639) (lf 581639)) (lf 11342749859) (lf 954875284410613892) (lf 15906480301)) (node (lf 10805715081) (lf 59926403964965) (lf 1712335) (lf 3219847)) (node (lf 18143619768341) (lf 106114751783081) (lf 119311441764505) (lf 3211601)) (node (lf 14966579355) (lf 4362592311) (lf 141302345474265) (lf 10201194520))) (node (node (node (lf 79791760533807327459983364) (lf 13893173320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88859811120685952352403462) (lf 43985364631560) (lf 131407076245678)) (node (lf 84672462880915) (lf 103915460010125) (lf 132505178579145) (lf 3244303)) (node (lf 972865490711134356) (lf 3691405347) (lf 6376087635) (lf 3342687)) (node (lf 53328528777233) (lf 106115691372719) (lf 7315677253) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 11543273516) (lf 1204359) (lf 1204359)) (lf 123708011454617) (lf 1153027620231151776) (lf 130857454854310)) (node (node (lf 774704907479523460) (lf 123159664394326) (lf 774704907479523460) (lf 774704907479523460)) (lf 26391030841352) (lf 1695949) (lf 9445818463007429755056)) (node (lf 10537312389) (lf 12819226795) (lf 50583239802900) (lf 3326247)) (node (lf 3394471143134332141580) (lf 104465886920854) (lf 14832803997) (lf 12214919222))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 46734143692805) (lf 495455339820105770)) (node (lf 1695919) (lf 58826892337187) (lf 14832738501) (lf 901182)) (node (lf 100615582834835) (lf 35737416605713) (lf 47834259308566) (lf 3211591)) (node (lf 2080595991) (lf 1423172670715166748) (lf 1843297) (lf 15435874311))) (node (node (node (lf 1630343) (lf 1695811) (lf 1630343) (lf 1630343)) (lf 11611185285) (lf 98531217785703672605851654) (lf 7584211051)) (node (lf 7674638256168252833928) (lf 59927477755949) (lf 1712209) (lf 3285391)) (node (lf 13745371906056) (lf 132503030833321) (lf 123709622493385) (lf 3277139)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 9445746397716005191888) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 119311039013063) (lf 62129856716849)) (node (lf 46731190509587) (lf 8707709976289488437388) (lf 123709085524113) (lf 3277077)) (node (lf 1269787) (lf 12684927125) (lf 1810525) (lf 3244399)) (node (lf 53330676293657) (lf 105565935485086) (lf 7248560164) (lf 131951865233436)))) (node (node (node (node (lf 1597603) (lf 116559775957036) (lf 1597603) (lf 1597603)) (lf 8265006124671624773784) (lf 1597507) (lf 130857387475110)) (node (node (lf 385041) (lf 131956428636256) (lf 385041) (lf 385041)) (lf 128104447402149) (lf 5436448837) (lf 6577340466)) (node (lf 1237015) (lf 16040583343) (lf 121510599237781) (lf 3260721)) (node (lf 121508719763613) (lf 104465886920854) (lf 53332690034775) (lf 1105987))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (lf 24741763391523) (lf 5167947781) (lf 7315742765)) (node (lf 3288473609) (lf 11678351531) (lf 14832738445) (lf 17248952545)) (node (lf 118209782161559) (lf 62126769446953) (lf 122060287959238) (lf 3342663)) (node (lf 6375858207) (lf 106115557073053) (lf 53332555735073) (lf 85772107743256))) (node (node (node (lf 40133315338245) (lf 14362001475) (lf 40133315338245) (lf 40133315338245)) (lf 56627600613411) (lf 8486430125394151096454) (lf 7449960551)) (node (lf 5570207763) (lf 2213825486369090469900) (lf 53331750395921) (lf 3178761)) (node (lf 84122774184073) (lf 132504104607913) (lf 1008925627905638600) (lf 3195229)) (node (lf 53328528793629) (lf 4362592287) (lf 9445746397715736690848) (lf 94568469331996))) (node (node (node (lf 6198790635083801870468) (lf 14362001487) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875298467) (lf 8560262142083443769540) (lf 62129789599792)) (node (lf 46731190509573) (lf 7449485359) (lf 8855446076609906966672) (lf 3277079)) (node (lf 10404368998033204142098) (lf 1343636) (lf 53332555767885) (lf 3252619)) (node (lf 87046201075363972919820304) (lf 35738356162593) (lf 7248314404) (lf 11274838056))))) (node (node (node (node (node (lf 548869) (lf 116559507521576) (lf 548869) (lf 548869)) (lf 88521223381137) (lf 35738289045536) (lf 60480052543558)) (node (node (lf 24740957921293) (lf 15436734566) (lf 24740957921293) (lf 24740957921293)) (lf 1384489) (lf 8560262142083443753096) (lf 141303419347177)) (node (lf 10537312403) (lf 7449600047) (lf 5839151123) (lf 3326235)) (node (lf 18143888236565) (lf 34638307581975) (lf 12839352759550854397980) (lf 10469212167))) (node (node (node (lf 2483101701) (lf 105565330604086) (lf 2483101701) (lf 2483101701)) (lf 2617548835) (lf 1614019) (lf 131957033582792)) (node (lf 1187975) (lf 1044931881915957412) (lf 5167947789) (lf 1941693)) (node (lf 47830836387863) (lf 62125695688749) (lf 118761551593620) (lf 3244349)) (node (lf 8117414155484147122316) (lf 32988704620570) (lf 6376087639) (lf 1695879))) (node (node (node (lf 73735) (lf 116561118134336) (lf 73735) (lf 73735)) (lf 2751766533) (lf 117111747289221) (lf 13429734148749316948012)) (node (lf 2951695242168969035784) (lf 26941055131661) (lf 647239) (lf 3162371)) (node (lf 7896026205551489900678) (lf 91882494649641645491191824) (lf 122060220711062) (lf 3293515)) (node (lf 14966595743) (lf 1548445) (lf 141302345490653) (lf 10201096216))) (node (node (node (lf 40134926016521) (lf 15436636262) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 44535120437257) (lf 132507192058031)) (node (lf 10134659219) (lf 3984766962290204639244) (lf 101553310987325458780586000) (lf 3326221)) (node (lf 119307817394325) (lf 8855301943827497320592) (lf 6376104027) (lf 3277151)) (node (lf 35736342732825) (lf 516127) (lf 7181492323) (lf 109961632350236)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 123708011454621) (lf 141300197630113) (lf 131407277777095)) (node (node (lf 112711552868493) (lf 123159530176596) (lf 112711552868493) (lf 112711552868493)) (lf 26940786647049) (lf 876611) (lf 8892402629997261095088)) (node (lf 10268876933) (lf 12819243183) (lf 46734814781461) (lf 3227943)) (node (lf 51131384602653) (lf 34088551759894) (lf 15101304989) (lf 11543085063))) (node (node (node (lf 4630814725) (lf 12214460470) (lf 4630814725) (lf 4630814725)) (lf 6644097059) (lf 5167980613) (lf 7315742763)) (node (lf 1433735) (lf 3154485291) (lf 14832771277) (lf 140753327849660)) (node (lf 84022336846697872777953286) (lf 35737416605737) (lf 52232641372183) (lf 3195205)) (node (lf 2214846487) (lf 4362575901) (lf 123710025162911) (lf 14362402902))) (node (node (node (lf 1122439) (lf 131954281152576) (lf 1122439) (lf 1122439)) (lf 11611185315) (lf 1630279) (lf 131957301805228)) (node (lf 11879456905) (lf 59927477723179) (lf 1695943) (lf 3227907)) (node (lf 18143619768329) (lf 132503030849705) (lf 123709622509769) (lf 3244369)) (node (lf 12819095703) (lf 4362592303) (lf 123709890961569) (lf 13892780056))) (node (node (node (lf 79791760605864921497911300) (lf 116561655005256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 96218610196643) (lf 43985364615176) (lf 1974385)) (node (lf 1220629) (lf 6936768500368374268044) (lf 132506252353741) (lf 3260687)) (node (lf 972861642219094152) (lf 3691405331) (lf 6376087579) (lf 3178861)) (node (lf 53330676293661) (lf 106115691372703) (lf 6644342821) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (lf 123708011454609) (lf 9445602264933595480224) (lf 1071984270166769830)) (node (node (lf 918820095555379332) (lf 126458199326806) (lf 918820095555379332) (lf 918820095555379332)) (lf 26391030824968) (lf 1679555) (lf 811091)) (node (lf 14295474325) (lf 16040452267) (lf 46734747664404) (lf 3195179)) (node (lf 3394471143134332092428) (lf 12752183462) (lf 14832738461) (lf 12885426183))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 4899512325) (lf 1941613)) (node (lf 927837191354318982) (lf 7181017131) (lf 15906480325) (lf 770110)) (node (lf 118207768879251) (lf 62126769446957) (lf 51682885550102) (lf 3227975)) (node (lf 6375596059) (lf 12953559213) (lf 53332690051153) (lf 15436144742))) (node (node (node (lf 1122313) (lf 1695939) (lf 1122313) (lf 1122313)) (lf 774711505958748292) (lf 98531217821735768159698950) (lf 7584211047)) (node (lf 1204243) (lf 33538124849165) (lf 53331750395977) (lf 3293443)) (node (lf 17593863946248) (lf 106114751766673) (lf 123709622493337) (lf 3293523)) (node (lf 1318945) (lf 35738356211743) (lf 8302034753247350751392) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 131954818023496) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 114912455614601) (lf 62129722499121)) (node (lf 15944596496389) (lf 1433647) (lf 132505178546321) (lf 3326229)) (node (lf 2080612379) (lf 12617810068) (lf 53332555817045) (lf 3285391)) (node (lf 53330676293649) (lf 105015575691422) (lf 59380205125668) (lf 94569274638376)))) (node (node (node (node (lf 873787397950718084) (lf 117659287601196) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671624773776) (lf 565315) (lf 132506789404873)) (node (node (lf 647185) (lf 131956831289446) (lf 647185) (lf 647185)) (lf 128104984289447) (lf 6241787981) (lf 2105581)) (node (lf 17044108140563) (lf 8781505959783715651750) (lf 119311307415701) (lf 3309873)) (node (lf 103914386137229) (lf 104465886920854) (lf 6510338139) (lf 1597575))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (lf 2751766563) (lf 5704818693) (lf 7584194637)) (node (lf 5435957257) (lf 11678343330) (lf 15906480269) (lf 17248952513)) (node (lf 118209782145171) (lf 62125695639569) (lf 999917878962077846) (lf 3162443)) (node (lf 3468267126628559306774) (lf 12953559213) (lf 53332622934096) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 14362894422) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 8486466157489704943750) (lf 61030076833839)) (node (lf 1812127763) (lf 3984766962290204688420) (lf 62128917192777) (lf 3211529)) (node (lf 119307280507029) (lf 132503030800529) (lf 1008925627905638552) (lf 3244381)) (node (lf 35736342749209) (lf 4228309039) (lf 9445746396616225063072) (lf 100066027552796))) (node (node (node (lf 7379382255801213173892) (lf 14362992726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875364007) (lf 7969930299079227113608) (lf 62129655382064)) (node (lf 10182728842672787832836) (lf 3154468903) (lf 5839167571) (lf 3162395)) (node (lf 10604478619) (lf 12617810068) (lf 53332555767837) (lf 3187075)) (node (lf 106113677910173) (lf 292768064666468384) (lf 1892455) (lf 13087604776))))))
set_option maxRecDepth 524288 in
private def p2292840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47402e80b9004a00a402b8021000a214c4b488eb12d621ba475c11311d6259c1be496d80ba0094014896b8e2e21cc2a8891310e125a6436885302e205bc0818113003e22ec43782a90e2e09bc4b6887292b311642a1492992b2223a002c02100ae00a40128027017204740ba80051251256e1d98957817a02ec2044929921e255c2ad855312d224a4154895b12d605a4081801f04e625824b5c16706f9255e487895702e205bc081895d1176007c154826f12d625b610180b692d7007c4a48273089e25ac38b8927112125ae493889a92d3216c38b886292870f1440c492b84a20b3a493c5e10c150e1602b8029004a009c05c805900ba0e143e287cb123b249c49587850f92250c48e87d092cf22ec1ba80ec92871f3c3c28967016e0eec4b4835d128525a638b87d5040a1b0420d4967869a0aac18c87170faa1b04466492b8f820d4c12882ac870b047402e80b9004a00a402b802112560e144208799108a20fc49682510e2e212c2ad817102de080c08180b7003e25961a4826f05490e161c2892a92c7248c3db4961924622424afc01f12bb109c214848292b71c5c4acc9131129255e24a8857099a133c2268480870b09441c2495584ea25324a9c30f12a3071405b44fd884e10a424b885709fa11fa4a7c271073525361f6839492970d3413a82aa92570174495893b90a61e8c4208931877622ca495c11d00ba00940148057125624c44094939869a02da498c91910421c5c498492b823a02f405c8027004a00a40118057004224ac3128939127621aa49cc93911661eec49dc3b1122d24e61d583bb122e213a459c8b3126b09341bc492b9256109c214849710ae20fc24184810ab613f41dd86bf06ba106c0b3837a925724ac00b80530f320aac49c89349257243c495892d12760ab41bc835d0756251e48b8892925705d449482a9055a0df41bc8103003e09cc49583ab0e2e0d7420681710ab6245c44e493787760de2002c005126e251a4a4c485090612b4226494780b601643df805d10020474012802900ae1c42489c4ff0a2d1c4648789130e2e201a002c09b013a016402d8711070e02f405d8407000924de05d80bd0136027402c805b0e220e1c20349278c4617e42f087d6800b015c0118029004e02e402c805d00b602ec08e817504b2026c04e8711004202f41c38005126e249a4a2c4590c3124fe3c08700924f249c3e085f70f8924de49b83b307fd24de49b87cb0f8a24fc312894392721f6249fc2ab06ba24fc3ec4941821203b249fc64105c124f634b8516926f24dc42987a3108224e443b835d054a24ee49e88ba926f24dc126893b0c4a17f4320884f0f7621ac00f893d877624ca49dc24d055624e449a883f0f3224a249ac35d069a24d249cc6410bf924d63dd886b111624d400f49378552189431185fd0c82248c44f4935820602dc10081689267040c1bd4931800e2062497c92f06a60d54427492f90260d74412492d921e211a003c90f1039001604e805b000e001401380290bf1249e4938841103217de1a982510549001600280010bc2178c13582b90bee1c32493c92704a20aa4152862306a624ae491884c924f205c3c88927125322ec08180ec924f0aa431189259046248e2f085f8921b1564082816e8e2f15fc28d45f78f021c5a1c2c3b706f10b3e1e28378800f027402d8005000224341c282cf000e1b34386826b0bc2009c01485f6800f05ec00343858136027402c805b0e220e1c05e80bb07fe0e12490c85b003d246e279848492231eac43d80b6870b047412c805900b605d405e805d004e008c02b8385122e246c48888530f462004420886f10ee0d7408982a501da22ea48bc64105cd0e1602d8001013a001404d80590e220e1400189170262243401180250176065c2b580070d9a1c3413584ff0bc21a72489c80b1226156c0b84911921e201c42389111125247e3e487850f7e24761dd88ea92371f2c3e287bf0fb2244631289108a57044c29549198ab608540b849178df21b340bd8007121b0ec405d8025004624340cb491587761aba489c7fb042a202a488c35d0555243e089855902dd243605e8027004612a4173409f86ba1a4a003c741013e001c15b84928e2300140018001025e09a437e87770e21242e1f186b69213029424986eb120f1e043a04905872e0e6c0e78144920710ac29349018b16149247fc3d9080123f625d849891f704241bd48f987560de247bc11311eb0eec1bd48f38b16155c29248f183de100a477c57f11db07bc2e048eb86f20dec08488ba91d316842e048e7865e079c20448e58b361aca471c2790c312386131860891bf07d420348dd820a149246dc213016d236610080b68dbb029403786e90efe1b7246bc11706fd1bce39e86db814a1b6c37948d5840a085c05b48d381de0dea468c1f50805233e17a82f3046a0afa466c3bb0825232e00f828301ce0e6a464c00f0032095a463c197032602240bc8177118b002c05286cb0f021baa368c00b0d9f1b4436748c381de0dfa460c00b09261b3c3be8742917f1ba43bf871a917b09441bc48bb849a094c00f48b98c4209e415548b784c6182445ac699071122ce1bc837b04a6040c00f48b1825214d2457c2670cb21822456c12d0b460f5c455c5330d360e2a454c4db114f16042e248a58af216742e048a3875a0f34450c3370801) (q (ReplayFast.packedGroup 6 0x134c267861a92d70e641cb813912d523f647e86949463194435a4a2f839e02da516c4b5095e11f2472c65111c928ae08e839c9453105420d81cf1271289e1f783ed016d2896213842908f9288e1ad893894430e4c1524a1f827a05c250ec07501a9286e26984cd0d25286627f8534942f04742cd8540942b0d7c509c07905552846282859d0a611b1e3bf86c700151cc63be8730941f04a40aa4a0d80f60aaa370c77d0dc1282e1a9841294130eec1bb47498e92124a503c259073d28162a5895a9407152c2924a0189c211b24a8c39b07320c644a849ff87960e7a4fec3b906ed27ee03d848293f3179c2f488c093ef049409088c4936710cc4d949f589be11ba4f9c11d13e3166c2a349ef84ba182a4f6c259052927ae138890493d304a41c549e788a2182a4f2c357069602da4f1c343117f22fc05249e183d21712375c6eb0149277e22889dd8bc2181a4edc11306f527661e389d7822e0dea4eac5df095a14824e9c0a50e961dfc374430b8c9a261a15ec30b0579274613c8396939f07bc20449cd939a1452465c01901ce232c1cd831907311b360ac815300c61b324e6c6970be912c625884af0d5d272e27f851493930f2c20a49c7865e10224e2c0f91331270e26f85c4938308ec1bc49bf81de0df24dec3af136d26ee0e5817e937308ec1be47438e86124a4dbc1e7080526d627f8512936717842f949b1827a150a4d7c4330bf926b612c8290935707d40a9498581d626124d4c5e10c8217d24d3c433127b24f42fc49a58866244a4d1c57f134310cc28d499f866e10224cec1f5132d266e1e58396933307a44cbc06902b1265609e8398932704fc1cd499186ba1a524c7c6250d29263632686ae931709c41cb424384860a5a4c4c3370e8b0eb420046d589261b543a2498781260bd2366c36b0242049400586cb0d9a1bac052831384be0f7c1c442bf8886152c2904237862608dc15f49858392060a4c1c06902a9236e10188da930304f41cd497f84c60e224bdc263052125e6131829292e7071c06880b692df1924345493b827202da498c1d708051fae3f587e5093124b61a780b6923b01cc22284828e7f0d841a880b68d931b2439f8492923304f44ac49178bc217d2487c7810d952366272867e8447117c311845a843b08740548222917702f405d8406916718b431885f28e2307342d8434989fe14ca137c46b017e11a202ec5e10c11016e44986bd111d01661f1838a8047156c4bf400180b609bc02c87bf12ae016c02c826f0f7e0174400811d004a00a402b87db00020fe438840018046009402d80bb000209bc3fd897b0fb509be02c826f00ae00a40128027017201741a487c50f0a1f243e5896f123a1ef242dc6570cf11ce622c85468ae3163c3de434980b209bc1a4856b92e60ebc3de44fd8e82124a1a4c26f00b200940118001017606444bc426f8002047405e80bb00ba02e401380250052008c02b8021122e09bc0858169041215c2137c93b121e09bc2b583ab121e13f41a4898089fb13f44258863126113f61d5855b09fa22ca137c90f04de15ae3c487990f561c5c48c87b284df243c137892d10b624c2137c90f0ad609bc39c83498e2e1f843f2893084df243c27e817102de0d2408188bb003e260c38b87e104de23624c1c4fd1262212a2b5c5b5032215aa48bc957122d260642d88b292af042c4a3c3c706f5245e4ab8917075e1e2248bc3ab075e1f94459434990ae251a137c26f054a0d241a787dd122e1fd227ec83f123213f24bfc20b02d513f64ae862509f925f62d086b692f70ebc0c8400582160dea000c05700b60474002805d100201643df8001121e201a380c3c706fd001602c8701000a25e64b987bc92ef041c1bd49738f0a1f244b7c3c706f60de408388ba8e0301744b789730e0115c641f87990ae125d63d988630ae125ce08e805712de243c000897190b61eac2b8496f80ae017408e80050fce243c00087ec8e03214c3d18571878e22ca2b5c7e112321fc2001c4f30ab6177a000c00500b2026c01280290006000448981310df21b34380817d0ae215ac28c496d855608cc156496b84ea02da4b4c34f0555259e086895b8b2a1492002c11d00b6017402c80250052015c00288010f7e256c3884965878a258e127837e92b7016c00287ff00421e3402c87bf023a015c02e88010052009448788070e2e202c2ad816f0206007c4ad87f712c3093c1674929878a0e1632586ae800b001402c83851256256c3e048eb84f20aa239cc55b0aa624a2003c7770e710016002805d004e00a400387a30c46258a003c175023a017405c80250052015c010800710a621b4475886f0e2e21cc4b6817102de080c08180b7003e22ec4b44007800a047401380250052015c311890f000e156c4b0400780ae047400286230172009c01280290042001c4b2892310cd2596487817102de040c128801f128e25944b0c9670e2e25824b3c923113525961018965016d001e0028625070a02f40138023000e205c4b3886a800f047402b8171004600a40128027017a0e140028625121e001c101816f020602e4010801f1176251c05b896984de0a941858238928f125426684cf089a11fa003c9690e2e001c1d9894692d3208444e89678766245a002c11d00ba00940148057004200143cf80550f46243c3d589490e2e156c3d9400582ea) (ReplayFast.packedGroup 6 0x54a57bc5010aee145257ac67d0b761ae2579c6550c7219ea578c3e70d6d2bb633f82e715da17f2577c08f119d2bb6041842b09aa1302575c59b0d6d2ba618e866a8f4f004c3d34ae787a626f2572c11d07352b8e20d841507de279256ec89b15ba225a570c57b0a292b7e1cb83cb15492a264228a8895bb13fc55f4a7795ba192c326888b14ee006c00e801e95bb0f2432587f495b70124023815495832b042a14a2b84b228aa532ca6502a52b661ed83dd0dad2b5e27486c90e952b5627586d90ea12b4e3578ad18c922b12567c3d30d6d2b361e9897c959709142fa4ac9872e0e6c0e7814581ce0512563c1f503ce1fc2562c831003a004c00d878095870e641cd831904660a0a560c1410b6214f255fc0f9157b15fc28a4abb87560dea55cc37b078e1fca55bc6130c322ad618d866a956710cc2fc4ab18aee2abe2be8748955b166c26a85da9557138426b8a9c9553195427e4aa78c821f02552c6570d692a8e3a284010f820eac1d782cf049e09541bd87bd020e1e22550c6d70e6e115254fc263124d1c661df83848573029437787190e0a0ae40be83a8953b167c2d289089537018c0f98158953301a414b4a9782b2054c03189f6952b0acc2f482309527017c1494a918a0604840724a8f8662021c1734a6394ee298a546c81b104a1924539c01314e52a2e28185149513007400d80130efd1e7e357864d108a29dc00e879e950f15f42e24a858d6a0ea41808633150702943bc86649503093c1bc4a6d94ee29b253fc3c912c225dc3be4a7d823a016253dc4db1211297e08e8a5e94f30f1412a83788017002c38c82b894ef1abc326801294eb19044d74a73803600743ac4a718476230a3a2c32f0e8929be1f1836b14cf299c02c4a6d8d5e1934535c01d14d3006c3c44a6790d60e22532ca170b81298e357864d0f4f00743d34a2994821ad2490c2b70e8121ae12f886a91970abc462486b84b627da433c245122d218e21a851a90bf0ccc33f4857898e1bcc22b4853875e0eb43ee483f85660e82415c6410cfd205e12282968fff200c3fe88c48393072407581488fcb218444087b111891f2625d84b70a511eee2f1869c8f67167c2d087490daa1bb436c87ab8bca1a723d3c01b0ef91e8e21385288f3f006c3bf479d802a232a00fc7bb003d1e6e3d987c88f131e143cd47818f2a1e023bfc7990efd1df63d589208eef1ebc3be476b8f6e1dda3b4c7890ed51d763c687688eb31e443ae472b8f461d62111c4cf044512663d38498808b0114395442980aa10a220ec79d0839117e267845e88b7133c22d445d899e11723abc7a70ead115e263845688ab131c22a4453898e114a22bc42108ad1156210845488a7108422944998f3e126200ec01d0931004e00984988037006c24c401f90d6007a3e4c863003d1e6e3e4801e8f0320ac00f477f907e007a3bec85f003d1dde433801e8ed71f9400f47698ffe007a3aec817003d1d66429801e8eaf215c00f472b8f36007a214c429003d107620e801e892f125c00f4427884e007a36cc72b0db11c8639587208e2b1cac38a47078e561c1a37bc72b0ded1b9e39586e68dc71cac371450b8ed6142a249c76b092502963b580a480171dac00547338ed61cca3aac76b0ed11cee3b5873a8da71ddc36947478efa1d1a387c77d0e1d1bee3be86fa8e6f1df439b44fd8f0213f2365c7810d951d4e3c0875c8e5f1e0439747258f021c92374c77f0dd11bfe3bf86fe8a171d5c28547478ea6142a378c7590a151bb63aa850a89271d1c24940a58de20292374c6e901491b5e37680a480171b5c00546d38da6002a36cc6d90015231e1d888c693f3014451448fd943623f2465c01b119527de02489f68e83132c3a0495d884a27e24a4c95d12911b7602386dc93ab16244ea4a158c4a285252bc21514ad24762ac891c844710a4111405986d60162136c04b04d909a60258268825f0124097426b809609aa285c4230a1513a626284e88ccb132c33245ad899216b2220c41f088101be023806e80db011c036406b808e01aa22bc04d08ad1156026845488a7013422944e7898a139a275c4c509d504ce024813282630124098497389a225ca040c04f010101f6027807c80ff013c03f44fb899a13ea0a2c051028905260288148828701440a1414780a2051a141c05305050a060298280850b014c14245b189a216c2224c4270891112e213844a8cd3134c334466b89a619aa2d9c4d10b65117e214845e88b710a422d466d89a619b222ec42908b91c46268871094c3195c02e4a5f8a8e21fa52ec4590c25296e27f81290a6527ee22c89fa8ddf1bbc0524a598262243e005890f0df1295e3618002920f16b424989070ec51b2e365800a94ab10cc2354a538cf219fc32a833f12112946328860892a703444a947738d3217d2367c13f07310fce0be800b0d9e1c0a1f8c3f301620fc23a0c4930cca1d043c087728e3b1c743bb870a949f01d450e8173097a00e404c4a4d8b3614f2525c4bb097a0bca524c13d0a7d291e03d8172895f12bc25d8690948b16ac2d389089487143c2894a3f947e0292520c6510c3928fe374877f0e1128f605580a907ed28ee26884cd0bb9151622c85448ddf1ddc377452f8a5e182a512c23b05e923f651288fc889b109c2264a398796105a51bc0570909143e34b850f0bf128d609b85409467))) (q (q (ReplayFast.packedGroup 6 0x2042114cb33168a2b6c59382290db61db43758b4f169a129c1e583d30f3e0eec1e28b6716ea204c5ac8b29166d1e7e3578637166e0c8420b879e894f2d3c59986b70d6a2cf42d6865509fe129a3cfc79f16e92cde56d86db0ea21bac5a7867f0cf62c642738655132e13f45ac8b36969b2c9c5a28b3304522d3c5a64b7b8f3e204a5bcc11d07312dde0fa840896eb0ccc19e881296e70fac1f486ea96e3169435b4b2b847e17d2553c1b902a5281e1e58a068e37018c0fec1f102b107e60fe871b154e07e2535c7cf14d52a9e07788f50f8907e63e286c10faa1afc3ec8af7165e2c9c3e687830f8e07e438b857f154e0cfc5954aa787762cbc59387cd0f061f1c55484a5130a1adc35a86550ce22a74551c1ed0b8926161e583e30f860e5c1bc870984b208ec14841f98f8a0eec36087d50d7e1f645978b270f9a1e0c3e387bd15461adc35a8aa512fa19544c28aa9067e19d43748a9d0e1215f40fc85c4930b1f4c3eb859b07761b045538b6d034626142a3854108b21592553c6bf0fb225845534aa98cfe2aa427286ea95470f2c1f187c306f60de45b6876584660e5a38dc3d30e361f645b287c10d7a1f545b787bd0792192c55183210ec92dbe1d788f08ecb1f3c5348b6d0eca06a2534c24f130e007238dc3d307f21f3c3e687830f8e19bc19e86c50b6a2c3435a8b2716ca100432a87c107560ebc3de871b01de06a44b2876586fe00ec0498a688e370f4c20083af080e2ce435b8b3d0e361bfc38185ad1176140c3b28297052a1bec387822704da04c402c4703967a14543918702804f0a44013829496db041c08a878883fb07f45b5c0f916ce234a5b4c01b003d054614b8151080d2d9e5578b2316cb0f4c3a24b63852e2d8611d837e96bf0bf435a4b5d80d20a4a5abcb2306f52d4e598836b10512d262bb85c0968f17a43054b3f8092011c0ab4b2387760f1c3f04b1d898a132c33e4b19893e127428d4aaf878a0f1c3ee49ab867a101a49fc7490db21eae1b887aa8ec7131426485c28bd7017c0178296894f1c8c27e41fd96662b6c5a28b4f03fa0fe41e986b70d6a2d0c4de8b3d094e17ac37f86630cc21c6c2d68763127e13f4391869b0a062d1a391c5150946145a38dcb4f09fe244c28a84a30e071b543b085848dff2cf437486ef0eb61d9c2d684ff1226145425185848bd70f4c5a18b4f168a2b6c59981f51356056402f8a6e894f2ccc3378b270caa1b1437586ef0b6a2cfa0fec1fd1536129c114c06302b2030c0608a9b013a2d3c5a28adb052a19f414b8657044e08a434d836b06e6145c136802f0b971b2c3864229844e2d3c58e870d0ec62d5c13641fd83fa08a4253c3a710961af442743a78d821afc44e4229969e2d1456d8b3315ee08a44cb815302b2017c53783a707ca1ad44be83010cc2129c1d4869b06e20dcc28a86d9155d129e57b8b4f01be04cc37c893f09fa05f42be8717087712742e243a7969e2ccc37585eb16661b5c39b86ef0dfa2bdc1d3813309fe1684298869d0d66180422a43a78dd62d3c28185170d3a10e42f184fc84532bdc5a78b4515b62ccc0f4822907ca1adc35a85b90cc60c0433082fd0a36145434d8503150a0e840be87030e0a1bfc36a87230876129c25283b50da208f41704229969e2d1456d8b330dd62c8c5a28b3315b61bbc37e86eb127e1ba4391871b03d22bdc5a785cb0d2e13fc281817d163204cc0aa805f0d9608a45a78b49074e0ed449e84390bea2d4631e84fc96930acc115834705212c6659983e312fe2a122e5caf7169e2ccc28a869d0afa16e427e86310d6507f65a78b4515b62ccc59386eb16a207f40a9899702b2015c02f8a6f0b9617ae1b883730d95172e5a486ef0dfa1bac3378b4f0bd61b142e58b530d95172e420811d0a06048c28b869d109210ac2f0854f109a116423f85cb0a7d17ae5a786c107760de41bd803f16321e6c06b810702661b2c3f884ff16b217aa58cc11d04660e6a0fecb4516662b6c59386e90e121bac5a781fd16b22c625adc18f0a292d662808ae08bd72d3c28a869d0b0617ac27e4b5787c627a45aac6b7167a16b25a9cb4f16321794280869c96a32c9c5a78b4516662d325a7c423083e145a5a6cadb16572cac3754b4b86520f3c2004b49904e1b0441b4b4782fa2a125a2cb3915e2054a5a1c33b03e2101a5a0c1df0376054a59fc4fd0ece16b44e584a312252cf628085670a2926ae1e983f9166616d40fa8acd13561b14203866f06521bbc37e813306e6140c06f869d0bc22a122b9c5010aee167c2b9422986e208f411483b5074d2cee27f8503121f243c0994b358ade2cd2578c1bb15e12ce60d881b30d6d2cde51f81fc966b037c1f94b33899613243594b318846109434e4b2f8b4a2bc2596c371047e1794287869c96572bdc58c4b298c76190c27e4aa98cfe19ec26d8aa8964f0f94592c65b0d692c6658c8b238d360dc41b98b218a2e2c7e21f86ca96332c7457e8b1912792c7611f82470d96140c34e85ef0a2d2c6e57e85fd163310e427e4b11900a2c42587c3c7100a06a44b2809301222c3a58bc6510c29290635a825914812c5612a8376962718fc3a14b1180260074587c01b0eb92c361e98aa4961710cc28b4b09877e2b8a583c3ef0e7d2c161e584109607195c3594b0195ca054a57fc5c30cea1ae257ec63915f7178c2fa4af9823a) (ReplayFast.packedGroup 6 0x300607980fb0d952ffe07886d097fb10042048bcb07aa07dc4844bfb83ae05a22cec5a30b3a24225f7c20d03fe289c5f74bf987b60f744844bf78cb619544844bf5863a0fd25f9c0d9025d2fc62a0839b0632074c1fa49dd8cae27724efc65713bd2fbe4f2841297db150c29e81d101ce050a5f5c6750d692fa61cb83cb0d711b9613c839a811b1ba4372808c97cf044c2924be589fe14c25f1c3d90d6d2c4e31c8b1297c310bc2344bdf8bf2015c5e24bdd8d2e181a5edc5270a4a16442244a7b89ca29ea188c6950d160c443364bd98d36299a383c61904661c1a5ebc6410cf52e962d085be92732f5c5d28a2703fe24e42094bd7841a2f561ad841a97a70eec4694bd1838e16ca5e7c8af13ed2f3619e8a9897970f5c5e4c1e3080524b61af892c978f00fc08d4bc5885611fa5e1c4530e6e1d0a379c6090c0e098437984529783070c0a14bbf89e6121a5dec5210a4a01042244bbb80be03dc0ac493b944e0e5c1cc827f12750f4631e83d08a0b141428388c09773049c09188c4976f0db41b786ca8dbf110439786de976b16843594bb38a362bdc216890897630d641db841a975f0ee41bd47078c32184c18d82808c5f17cc34b851281bf0e8c06f83a1074618bc0be87070e912eb63ee89770eb12e763f9811517392eae3ef81150f012ea61e1810706fd2e9e318869c974b289c20a479f882a106c1e583210f3d2e8e1b583e312fd2e860bd857296d722045b54b9f90e6116444a4b9d8fe6041c3b543d18bc62b2a0d7c1af037617020d6c3d1035a100a5cdc115020e1df25ccc373172f140c34e4b95860a0bf414841ad835a0e8a5c9c2fd0e812e462f185f2971f0dac18943e186d604941f04b8d8d2e182a5c5c259072d2e263a185e50da12e1e27e8b73164a24225c2c61f170709f430a4b81887e091c49e4b7f87c61ad21a3c71f068d2df633086b496d71ec4430890896d3195435a4b6787720edc3ee41b5836a0e8a5abc7f1020e04543cd4b2b898a13242df4b0f8846107c28949c9898a132c33c47ff8bca2caa16ecadb169e24220fec1f903fa1efc16e880f0ffe1fec258c3bb09611ffe57387db078e12c6357864916210b763df81fd05ba1fec59387fd0f16200c1dd86af0c6e2c4424d84b10c9a1fdc4e486b70d6a166c32a85db1016167c54e8b2f06722aa216ec2dd0d5e2c441e9864d13121fda16ec3ab078a0f1c3fb87db03ce267a0fec8070f7e20140fe86bf0d7a1fec40581f507a62b9c20384030fb60c841d583ad0fee2c3c3258107022a29a43ae41fd8f7e203c0fe87fb0d82202c16e80ef01f22d5a16ec7fb15ee0eec3ff82dd03e601940ac47ff877620043ff84e503e6170c0ac81530b36168405e811d101219f432b8aad8e7220323ffcaf705bb2cbc593878b10061bac3fe880306f208ec53141fd901e1efc3c581fd01de03e407980fb0fb60f1c58781a906fe1fdc041823b066e0eb4556840905ba07c415782b30ffd07f61fc880f0f16200c59383d3168a2b9c36286b70b6a1bfc45d81fc96a3194c3034b0788362c1c20a424380be090a5a6c17d07452cde11e825b05212c6e229860a960b0a5c1138294955b0f440ef840694db09b414a43e187c20e2a531cafd163618fc27e49d381e6047c0a949878c7e18e42f887490db2140c07985168bd70c1436b43698cf619fc18289d309cd07e60fc87d106d21f442f583ab07760f141e38847103a239c3f645eb8d5e17ac44987a78c9208a22f5c7d10bd6211c357863710f221ec3d48a63103a08a4199849b09620914536888f0bb6166c5938297153217f435b805f00c611041f387a68bd721ec53185ea86d3261c1b44a7f87a623424c3c3bb078a211c2f5cb6510390da62f5822906d2224c02d86bf108e0f4c0fa8b6515ce101c40e87ed0642261c12a8a7e86d308a424d8369103a2d9455643698452126c1b48aad908e1b044478a6d964e21e442c87a9138229b457e8321067e2a7458286b694db2c9c43c88590f522bcc148829704b2017c0318a6f153a20cc4cd86b686d319bc1fc83d306d21fb40f389aa86d308a443d809303520694083811503061df405880a906d229a22f5c63710f21ea4170881d16ca09144238aad0bfa1b0435f888f11262cbc199867f153217ac26d84e508821e9e39886d685c31934114c87b0f4d07e60fc822905c20eec1e287c514d72d943e042e18d5e1f3c53687c1130a126c32487d90666091457982e0930b1f3c0098a6a85c31f3c53687c1155a1abc31b87cd0f061f1c33783330c9e19fc14b8985096202fc35b859b153a176c3ea422983f208a45b582e096530cc414b4a779512192442742e185c20eac1dd83c516ce2b9c40981e516b22d3c56d8b451666091449e8aad087210fc3758b5114ed079603181e502b12ab61f283230d6a0c141484a77848a2ccc48b85f5151e29da170cb4f15b62d1459986af0c6e0b845ac8703151a09141d8893d122e17d45478439087e29de34c86970bc613f449f86eb02f20f9454247038c96193437342e18d5e18dc53b82e115191b9e445801d00262da2170cb4f15b62d145998245127a245c2fa8439087e1a5c2f285e30a2a0b8438186b30d6e0f8c1f286650eea1dec38786db04da0cc414842e195b615dc54d84fd0e921bac3738323055e0234170422996d608a23cfc67f155a1ada253cac50c9a)) (q (ReplayFast.packedGroup 6 0x32fc40d4cc1849e09543ab45eb90f61f3c2f58ca1892a03bc07c8ca08bd71f3c54d887b0f9e1a1c44588550f4a130c26684d30d7e0eec51986910d5e0de41bd819b064215d411d803f082a0a4412187570796325c1128b2f0d6a1b442f54cbf86b232f635f86909973211426784d10a7a151c2a5811d10da01a424a898302ae03bc0f48ca1975e1faa206c88b099a1a1c26986c30d2226b43e784cf09a2125465687eb081a15d42c5887b01f2272c43f8c6f14670eec1bc8bc706f5103626684d10d5e10342ed4a1b82162eba4d6c6871116125435f83bb0d5e0de4499837b007e1d5c0858113046616641cd815f14751a1e50d8687108a1c0c40d82450c6e133c269832f122e221c14882590c391a1e44589ad0d0e286c31b8855098613342688495151a09145198867110e187c43689af10f632846568c390b161fac43f85d50bb6155c0eb87cf00d2205c0ab8bbb0ffe0c8c1988bb89943091443689af10f621543d284cf09a6220c1e88acb0bfa1a5c217861d04b20a441498323066201a42328a9d0f9e14c4612887e946709144188ca1146621b430f8cb8946726bc519887a9943091426784d109a6220c48b88870c3e2b2c2fe886d0d321a5c30e8ca104b221fc1c68cbb823a151a519c58b146532862d0897d0a6614c41c38465052528ce26684d10baa176c2a4855703ae21fc65087ce935b286c4458a330d7e18dc26684d30d260c841ac881b048a26b465cc917110d26b640d8245135928ce50d8703108a18dc40d8245065e245c44389ad935a28ca51dc215147532de01f875694371c0c402869f143530de089837c943730dc44584cd09a6286c422835d0d260a7449b4cb5827a151a50dc88b186e32dc50d8cb5053223e265bc29d0d4e0de265aca1b064232ce1e98400986f30dc40d4cb189fa0c9419a86ea986f222c6588887186e32d44188637196532d661b80b501660fd41cb4cb3908a0eb41b583cd074210041618916986f1afc1ae86a7126a23341bc837b186e094c1cd80e70ead32c63108a32995f0dbc090838c995b1b04107858f0bb532ae0eb84069953042c1bb48b189fe22c2653ca170d6d2bd657a840685df0bcc1778ca58c6e08ec2fa4ca38b4e1ada650c1291765327e326801c8b27110c2c985209403019c5004c9d87c60e2264dc5911589326607d8b80992f03cc5454c95867e0cac54e4c938ce2196c2e285bf03e62a72648c59f0d6619c42df4c8f889e323627f85a10a61322e4be8834988710cc28b4ad38d7e310c5694c898d6e0c1c3594c6983e6018c0ab4c438b2e2b12517c0d902ad033e027841b082a0c3c0678a2e97871bbc37e8132976701a40ab4b8798ce0e5c11c831507e928fe51f81fa962f096458b4b3180ea05a23d9cb310f650da60258368967710845e1442388462cea548c0f315211ece26487b2927f107c49f4a5396662e1a4e4c9c914a52c766218bb286d32c741b446ff89921bfa603c047180d2fbe20f8c689557132455543bd877a2fba5fbc4cb17ed29ee2628a7a8b3b13242ce48c5809623125ecc42317b12ee60248bb8948b13245224a69878629a254ec4c915392f0e2648bc28d8f107c36345058846141259dc049167507e614381f892a330f44a849198aa624624f5c01713d512c635f84b0952b0dc454a4a9186de2a423cec00f0f39215e0268856951b1c0c5464b9b822e2e6a5b6c10b16d91c6635f871894e7206c539422380aa088a22fc05508bd117602a845c990f156c5df4b518a02140c36c873d0e92114c5a84c0780c6017c6034ab38bc22aca642c0ef02dd320e12c89269903043c63fc25306f931f660d814898f711445eecbdd0a6911e62a384790a81251613c8944978716842cf8bc2864f1904193867a98f316445884c77879625f2482cc3d1209116e02a845a98eb0f042cb86ae94170efc505434d882610541a68c1298e7094c1bc49eb803227aa638c4490a5131be09f854698db13840fb85c498d713842e149e78bc2279a634c42f086e2302633c39b039e0e5a632c1d30a8d318e33686928ca7194c630c2b70c6930f6028805307350d9e1538c3d06cd317e153803505552e365c6853498bb096402e48e588b22974472853c98b708ac13443db87b6198c35a4c598afe170262bc1ef0f79315608a8c4e98a70f8c4be4c5187961ada5d5c7df078e2eaa627c25306ed2eae3ef897706f20dec1268baa889b12dc2264be98b42298432b825917d1313642683371045312e1f18aa4989314942908109084d311e5b98b710dd50e461b583e30721311619b87c09887108c20f8518988301e41564b4d8dde1c145a649018a92240261fc27d073500de01b844c987b0a9c06782a898770cf4200409f8d7e027a61cc5490b162ef230dc62308b2186a61bc0b3016a0fda61ac3b1074530ce1e188d68a2f145c618c6970be530be2bc859f0b8130b609a839a9857137c2df4b898bc62e22614c6570c11309e1ad834d144e02dc1cec1390739309609e854d0a8525163118944984718dc610c5750d5d307e2bc859f0b7d1b1e363872d0881307609c8170983705cc0e1816e98331c3c36b4c1785fa0bec3044c13841a304a60ac35d054d304e0ff80b6982313cc3494c0f817a02fc33f4c0d8412106a605c55b0aaa07f2604c0f91395231612f825b1189301e5db86ea980b1a6c29a4c0382aa) (ReplayFast.packedGroup 6 0x2aee55d884b187a33e442485a11a4a047409a815f06920df4423897d07960e5c544827d0b22125c02185289a4b31dc1cc4cf9827a154c1cd8c3f04fe33e467ac103021e1dfa55dcabb101633d46904d2384aa1e6a690c37b078a346e5b288209577346c4ab8aba9a3f16841a44abb9576057c68ec37b0756345e1e28d011a1607bc4e38cfc95770e6461f83cb1a1607bc68b8abb0805346e09e839b04fe30fc2a989571a3633d467cccf90731346e09e839907960fd468b8d1999ee0df268bc103021e2dbc3b44d159092266e13c899b12f931ae0f68c6a9a271bf464486ee93e3113c4f84d1197921024201833b15b12f260ed81eb0dad1cee39d8712954317041fe857709f90f761ee8bc8898f131c5504d0f92fa2172686c049009a28643d64d0b959a1fba684c7110169341e2bf89a3148603d407e8d05847e1b42681c6d715b20ca42034d01959a207a67fc8070a9a33f65668808948710cc52189a099f7078c2e04cf986fa0fd467bc0a9038a05a401a808099eb040c087815f187e1e6a679c2cf04aa093c678c37b02061df2677c2790c42186265dc809100e32ec3ed4ced96961d02388c3d316dd081e103887e836b04fc076871118dd037e0da80de99d70df41298bda970f09e41268b8699d300d40218480993f006464f4ce788d609bc0354ce58b222612605c04b1815289e13c8a2699c70d8434a4ce18b62151a66fc211040202da66ec4d508dd259e2a6896687ab0f54196840099b724b445c4cd984fa186266bc077016d30463128c1084471874111861499ab0f0449c4cd380ae11aa238c52508e214a2668c5911995333e13a80b68b27152c2c949d58a922752666c013003600743bb4ccb8036004c00e879a999313a42df4cb7893232d600d801d084d32b600d801d00261daa64fc27d1209317619e8408984f00743954c2190ae11aa609c64909da1a2a584c45d0a792c1e028805307290ef61de89e495c7223c2c787ec958306e40ab4a6984660a0252fc5911511033e0fa8156816702cc0674a238166288a51dc0b3193d289e0598c26869b02cc1a64939816624e21dec0b3077927e60598c1293cb02cc571493b816624ea496c0b3125926b60598a6892d702cc583495381662c22009c0b30025006e059801a92a302cc4f2401d8166007246dc0b3144d23560598952910f02cc4fc4883816625aa43fc0b312a11cfe059873e908b02cc46d48318166235205bc0b3016d206e22e8ac08307060c0d047a58a42010429244cf88160e6224ac44f08d50ff62e0849f0b8502d62ca85910fd502ce1fe84cf108a02cc41888a3103624ac24a40b3908a0ff405a80b3161a0fd43d2888690f707d44cf48558caa18d23e7c4e51545133e26783cb092a0ff405a80b307ee2a94443827913591d5e021844889a31b6439e44cf90aa20c426784d106d60f8c3ab87cf13d2297c1c54757892a0eec49a89330eae21b61298cb290ab0ff43d28887100b195c51d47a593a2125624a8804899b11442984091822a02440d34495892a3082261c26314c11256436884507761254261887f099a220c4be83cb07320e5c09a837906f608cc65b44cd899a1252261c4cf09a232d224ac3fd0f9e1e9426784c309a2125462e8887135a096413e837910aa0dec11d87eb01de00fc149875700be035c63788fb10fe21ec27f891316b21c8c57e893e98bb0ff432b8aa5079628ee62e8396899b21b442284cd09a21b0451d82150aae15442ed887b10fe15d4619c4ff11a6145242ac86d108a0de41bd80ef04760ff459388550f4a130c26684d1195a32e4441887b165e2a6c3758af714c521b61e983fd067a21b41d58400981730641364b5b83162d6a436ccc907fa0cf414384cd09a212544d581d708021d141d7881b0fd6163c2eb8c0b10da00143e781f9179a08ec6194cc987fa0cf424a888319920f4c203840103de0eac00287ea99930ff419e88830f9e0f4c46f4cc58ffe09b265dc5a111dd32ce087837699430eec20d49fd821627f2445c5a118551a1e0eb81fc89a7047429b440d847603bc4d343fd87fa1a1c44584cd09a61a3c34586bf0d7a10344418845064212541e98cb3075e1fac46f80050f9d10364228321075632ca1fec40d07fa133434384d311161af43488321099a134424a83d3080e10040eb83af0bb6163c3f543fd881a0ff4650883107b2220c26784d112fa21fc65d805899830f345b74ca19106133c2688acd10fe31bc66082ce87fb103440d83ad1106103466381f50f9e12540f787eb02160f1c1bb823b081a222c40d814b198a32841978325066a201431088871246245c252863d07fa331e1e9840287fb1e9442a8a9d07fa1ada650c495139e1fac1e3810b198e201449a837712ee3282663c287052218a412c89ac998b1e9426184610c3e1894443880512460cbc14882970812098401480bb03c601b437086d6998707dc36d4cbd84c60e3a206c687111613342698845081a20141ae8cbc9943094c3ab4c9d84a20dda5ecc6cb16e62f62206c40d184320c42f5825904c6221c4d6c4cf09a618722f5c36b1939103642289ad081a220c2f587cf10fe222c2d08687092a330c3f583b9197221ec65089cb0d7e3082661c1e90d0e222c2e08575197f1afc48a4cb9822e2eba2f5c845135a1f3c20688830d0e222c26784cd09a2134c6378cb90bd6)))) (q (q (ReplayFast.packedGroup 6 0x5cc077810b13461fba55dc11302de0df46408051049a109c293487d957604040978d35160e321422f8d1110fa2274586889a90fb2b3443e4d118c4a34644a48253055921f622f84611a6a21f43d6885d112e22342f089571a021fbc077810f03de15fc4a487770a36189411285150b8a127421f8b511131321609e8ca31362253c6884abb88ba04040978d351362321444d888f10e622542288a19023a2aec0b74c85820204bc22e89b1160e321469785a11a6e224443a889f09be16fc2bf89570fe534de5f88be910ed34be44b85e11a5d34d6081813502dd3466496835f027221fc60e4c859a32225c44888750b4210cc1a48913023a321268cc5e11a5e16844ab8d190fce23bc4374d199a6e040c68c813913ce24b469a4d199a320e6a69bcc1b02de24b409a89e71a6b0964152823b156623b2697c88d10e210cc2fc823b12ae1fbc4df89a29a4b21fc0b64d2186923482486c65d04d21822088c90d022210a267cccf9016d348629b845110dd2c1e05680af07ea2c1a5f8c5a109a711442694a07878a2584167837b007e040c3cd44d389a6281a4e3c64d151114ce4d88848825f2fc40978101138e213468b88490a66211c68ec1131a37297c292453389fe1684299811d1a49345e09e8ca30a8630fc689c1031a23043c2144cbb837214ca4e3c12f0202346c4e3880d0206042c08781131a2232ea4e3cd1b025e0404081810b021e33fc6888acd138d344609e8543187e10a267fc7110fe504be0978bf19016212c67f8d211015057e5a58d10825f057c0978bf1109203bc08581130fc2211c67ec57f13952fc60808bf0825f057c41e884302020e046518849025e211c646c37d154308ec239c903124504be2d0814b165e32341a48bb50c02047432e8b9902da04bc0eb8aa10df1057e0af811308e52fc609e8bf1073111ce0af850d0bfe0404239895706f634e468b415f9a36057c6898103021e33f44ab8d3d1a39057e080813d0a86113c09e815e9a3b255c4e385a11a760d224e3c7ef1a6a1ddc0f78961138e207a68dc10112ae3474651c13d02de05b4066887e88e704f42a1845d0a82149c23985b1038e05aa641c3b3138d2d2621c89bb8d921dbc32341a18b3e2d220afcc83073504060d08101137604d40af8c6506f926ee08081a11376040c55dc10f129e1e6a4ddc1011576068442589bb0aa622542ac888f09fe1ec4440889b06fa08ec1288c651042035c48b8923094a18f421f83d3194624fa632c24d04a61e6a4ddc89b08ba21cc63288950aba1144089837d049a094c3cd80ed124e09641ca8957137531964a78c650206043c3cd4c65836a31fc3cd4c59880610040608325147d064e365870d04d104060d08101032604d40af837d157b0934103c2530efd064e0808abb109a068463288490b42064c2ac884709fe081c077810b157a1f82103c559108e01ec2d0816903ae081c62c87e0840f01ec103419390922104228892704b227fc35b41018342040408e8051027a04d40af81930ab2340468f88ed06f9340637b837c91db0934129877c8def09341298776832715741be824d04a61ddc4ab85a111d9040655d8c650202346c0d0807b0ab22aec632845f0326168444683d31a02081c3f781ef0afe0ebc1e98b0d0d6a10142e288990ca20c8426a82ad0d1e1204129844c832715640c942078216081c0b4419392ae2b3444688ef0fdd040663281a11576052c2ae850d02260dec1be83ab04760934128825312ae346c56784c90b3e168442e8871103e1ddc3f780d701da07bc0ba8923122e10ac21784370c7a14a43a485750dee04040c94d1b959a225a68cc25913cd281e29886970d6e281c3054d13959a2232476c7a30ed215d44764bfb81de2fea680c6250d6e16845868898999f2c1c667839497e71ad41ed865d15392b0e16485f483432aec561884d10961fec0d088470a9a15644248841176a198c2d084510f2e210c1c0814b165e14c429b8a010a0e34ba0d0cabb1586212c3cb88430702052c4ab87e10afe068442485a109fe0d242e08515035e2fcc0f68d12834304f42a9839b0732117418c81a095872b0c4058d2119ff040c087879b12c2346a561cac319fe2b0c4ab87db03de15fc68088e91011340656189570fb607bc3c587fd10062aec406813d0aa6350c1cd839910020f1418c87f705060fd41128d1901de34fa561cabb1a6e2b0c29689571a72351c6a2837b078a273c1978d009a8b040c08781130efa25846a24d4792ae342a69cc3ab06f6040c08781130efa1fb44b083b310392b0e56189571a72255c2a68d430fda0f146a2c9cf065e20726a1c13d07360e6418c82831a8308cc1bc4d37957634da69fc3db18da231a69bc9571a6e14b42d083491a7634f61d583c51a02342c0f789c69a7704742d0895706f60de4081810f11de1da44be823313fd34de56189571a6e34e638887ee9a6f04f41cd839906320a0c1e58233080610041bc81ef065e2aba561c3ab06f60de40af8ac29a6b1fbc3bb83b312c2207a699c597199534c62008403067628fa1fdc3fb0b8134be37786fd025d34b668f881e9a5702ec51f4cd7809e335a632c39b15760e6418c855308ba068663283f48307060c0e581a09a530cbc2004abb987a2aec13c839b072e319c09e816319b62ba41114d2784f20e6c09e8c67072e0fd467cc31d0445) (q (ReplayFast.packedGroup 6 0x94c3c0415d83de0ecc2014073878a25941bb88fb1a450096039802502260574668852494531bec0984a178fe22d5c4bb812d9a460dda039c025020220dc405884b111e057450b889500e6042c66187f080e700940ae8101106e202c42588951a1220841e284ff0296220443087b1004e226c1ec8d2f04b2097c12d8a291986009441089651096202c080883707b21ec4440815d0fe20dac02c8be30d3a0474096812b0b4e178c15c833b1176101c14b81d7047605ac5d480730f3528a622d8a289a130f643d88861065e09141e888ef080e345469282970fe2075c12f80571176042c0b58a451a7d285e50b884a8a5f202c5b2884a804f0f642978026804b0094684815d1a39352e25b864e9a9329ec33287410ef6137436d4d4585123522684c02502ba044c6848524937712844dd4d3d97ee1ad2687c1d7080933b657f840697d713fc2818130870b0f241c24b4992c22d241674a71821e007a21aca7b0b8903fe0878b14804b05740808025104e1fec07f83e3030a040441386b70b3616844248d4b109a290421a40ff804a04043fd882702ba0f8c07f48e384c6017207fc8470202209c3cb883d02961adc2cd85a50b4221246a5884d1482210407f84330b6e11a42378067171e215a38fc0c5014a2fac38f83448e2329c44d040258e2200946768d0a804b238c6768d3d19da238c1ec8acd19da238c1e3810b02962f8c1bf85a10b4a13241ec8d291a1e08ec43e802506760ca41978d450dde207c37e896504aa04c406b87769357167c49184390d6a2a945f9865d135635360fb8335080d352e2f08263197a047429f844f0c152f161238bc4994f329c02c4d498d320db41b787730d6a17e43168bee9a8b0e2c1c786990ee6097c35a85f90c5a129454e4ced91c6057450b4a4188b2151408e8a40969309543b54a1797c6285c02c4acd92fa2232526c6f902612906520838e91c72b3408087df07a6040441a88330ff205744718b491072116452686b696930f1c0858101105e20a435b859f0e8a2c3435a865d16c226ae48b8b491245238e1e3810b020220cc41788290f2620b447186b682bb04044ab815d0a9a26ac41b880b10961fc444a83d90a5e044c6a285a7109621841ec8cd10a521ad4665842b075e23fc24d833d116633b26a2cbe3106d26ae0ae854d020226ac6a24d3d97b620224d5c10102ba15344ab89ab1982350a4d5c7df17b61fba0aec15d1096202c080883712ae1fc444789ab0aa62254661cbe30b56212c1ec8c2111de208444088610f620f146618b8106d63212661c3d9184203bc07e80f5118a34ba610c33b03d6101a4d5c55d0296212c08088370f62223c43088810a5a21cc013843306d60ebc2f58b8f035a23fc19d828d184123be19783b3080105764ab815d0ff6040441383e31a7a10d608088470fc215fc4138841086a1adc2dd84331486144c237869b05160e2221ac847108210d42bf883d108617042e285a509c210cc4d1851301ea23ba21ac0fd086a1c5a477c69b118a0e220aec957020205743ed8cc10ff11bd60f18cc28d1f0914521415d92ae23bc5ed895711de0f6408086f50aba22343f784610afe07bc0ae89ab1132101c2e2861f06420cbc26a881f0c9628c434746f58dea33044774d298092012c1c746f591de0f6437a8d07875634a455746f58aa623bc68387dd0dea040c6a3c10f12c21da237ac7e70fda1f8c3f4878707b21bd41bf4d0787b21d12477c1010f2620a441788330fbe07bc2bf88ef0b4a168441a8553105a31b46838d029a8b21246298826807b00f42244d43959a20d269fc11d115534f62a98d3b92fa2122268c4d108a934de2128b3317111bd65f1823b10f903fe2198a431342144c11f82470a061b4c37a80fe82bb057444b4d2f96c23452692c439136a345e25485fc9a2b0f6468a86b6962f17ac58b86b49a2b0f641c488b505221dcc2fc833b06521ad43168439148934460618a3e8a5f098c35b8cbd116a14ba45bc23b0bf1009e1ec826312fe1adc65e88b706da0dbc0dd866302621be437e80270d95340600d80130e5533e65558468990b0e241c5812b11892fa632882590c2d2f6e2d08be29507132c5414bc5887e17e2012c40705220a5c0f181f704be1b5c370806d004a2e024cdc85717c123ae219881891c72d8443ec5a50b3e10cc2fc8a430bc615f42dc86b509fa101c5ca833b0dd505760a5887d0aa620d40ae880890fb20b4400815d87b2098c4bf8cbd116e22d4305836f0d6e012426586630842169409886f90dfa2edc013c6ef0676009a088c13d184a328c4a78110825f13545e24101820204bc0ae853380e234d455d415d82ba212c09781010a66345c68a453382ba212c0978101109a21f403d884108ba2fc4299487d820204bc69a815d109a212c3cc8c8508be21242d084d3108234445f4884e82bb04bc080887d009e01d4038815d1a2e09e44418c6719f101c603d807102262f6a0aec12f10fa01d4080815d020604d4692415d820204bc43e807b08ba26c402b815d1136223c439889508a229520aec075009e057463b888282bb01c43bb894f02ba340243ec12f020234d455d887d160e266c31188e311d609341298428933709e41cb8d351a2e2aec4cd888f10e6225463282a511aa05cc68cc0ef1349266e13c8d17072e34d455d899b111a21c437b82a511aa) (ReplayFast.packedGroup 6 0x1c16197881682fb03640fa8b3f030a101c197832906762f6c2be8bfd188a07d459f866f0d6a07d43b185a5014a1de4374876f10d61ad40fa87630b4a1bbc38286d70df61bac2d081a1153a2fcc3188b9902fa2a141b58371026630040a94c458ec619bc2e184e90e962cbc3744bfd81b22f6c35b85b700d226745f5c51108dd2f6e0fa840706760ca43b18b3f0cde33b42e286e90e96290c2748b1d893a12842fe49ef8a36144c600869713dd21ae24786650c8e245a3f2cb9902b2055c149813301f621aa218c407068210c2383c159005225d2350c6a103f10fee32486ae81b300943ea80d90e0e0f4c3df81b50fca15fc1fd87bc8fcb03bc3c187c70f9a145434d84ff0d6e1ad43e98a43135619443e587d70c36096413c83890f851c1e1e980250faa0dec0dac3ab078e315c20140d987a606d40778287004a1f5406c87d90f061f1c3e687e5163a15fc3de8b6d134e1f2c57a87d712fa187c3e9845919b21c1c1bc4b1d81de2bdc3c187c70f9a146c28a86970d6a2bd421c85f5172a21f63168740836b009406c87d907a60a1c01287d50f061f1c3e687e506fe2c742ba857f0f7a21f43e58af50fae25f430f87d308b206d401d8ce9034e06a427b81c1044121f643e86b6963b009414387d50fca0dfc3c187c70f9a290c3e58af50fae25f430f87d308b22c740dac70719b206d43c44b1d99d213b44c24af593561ada3f2c3ab078a100419787c0885b0f1c1fdc93516d9036633780250faa1e0c3e386c507a62bd406c85750afa15dc357898507f619346a687c081b31e0c3e38d4f0fca2bdc28a851b09fe1ad455283fb0fa619443eb84a5085a03643e587bf0c4629723f2cd4f19da1e0c3e3850f15fa144c21c86b70b3e2a745fb87e495eb0eac1e28c4508010366676833d05222bd4200867f060a195406c8a7a95ff1b6c54e875119912aee181860895472fdc35949758a3617140ac80bf1632119c274806f0dc71b8c3a84931886621021fdc6b507f61ada330c6610e8522fe02f81588fcb0cb457a4191810e0642301c8bf0689137621c851a894715f426d85c48863101c69e85a515fd0fee2d28bf6858f165c4c2422f92122fdc2f18634830f167c35b41018946345a06cc59f07f61ada038cbcb19622ff2012c10101b220dc0128975109608bc089807310a60f640c38071126205ca0c3c975022601cc42988210fe20f642a68559112a116c439818711360b1c451889c858f18842f58be90d69061e1b583d90f62218444085eb00b20e8461a81ad07b61ad4200840304ca04740958633058e0b0c0bd8187066a075c0b487e51212015c2188030845f0364447884b0202009441b836b07b21ec44308881050e13742f5805917c61ad427f812b0b4e0c1434e8603045e18c4135870d09fa1b2c391802b1a4928d6081837c945324cc3cd44dd906e0f643d8888102960dac2f580590d6a2bc418289570fe20ebc20183a3179205e451440d981b213740898101104e0f8c68d854d1a7523c60898cea89bb036401284dd146a040458e8bdb1546342c1ec88f0946b2fac61b8a3500e22aea61bc1c70b612fae089807102e52f6e1e98c8b07a61adc2cd8a35175230da58ec3ab13b52a8e086894689bb0364012850d0a9a04046a183d917b6354c3f781ef1a72100a103c86d12661e0206cc025198632cc1038cc3004a03641f1897d17f60f144098b2306d60f8c1d58ba1186a0e8415782b702f22cbc42483e30afe1e5c41e884302962c741c881310df21bf427e86ef09ba2a8a58ec6b50ca21adc3cc8797107a210c12c8b1d108201ec30d884d154a213c31282ab055224b41ba8c1a963b15fc55585c503da061c58e40d9840e330c01280d9078a0f1c1d583d9080601640eb81ef023a05c4685807b17d503660a58d3f01b215fc499893512ae31cc3b440d987b234a45ed80d89a7f001469f40d99a9e33b406c4cfb8e3e1ad206cc38901b20e2a676c5a519f51c7e20385c505fa1c7a558c57d0d72347455887410dea33b26a7c1f7080e03142e24207998600941038cb3908e0f6416683c716de1fb2166c93512661df44768cb2840f330c0128d4f17f62c8c2bf82cd078a081c40942cd8aba212403d85a105992fee49a893310da1dfa166c4ff069214542e0811d17f5081e2a98841040e0eac591857f07c60dac2198a430742144c1668c30840f081c3f0857f134603bc5b08a42840f24d40858977040e0dda6a7cd4f125600926a7ccc3004a353c1ec8bdb103e354c0ae87ee9aa70f1c08589771aa31bdc1bb4d4f9986154c5f5c52d07b200940a5895700b22fac49a837904a60dec081876902ba1d6269fcc810d3624d41bd80ef020614542bf876897d70eac2018beb0b722f8a5f5c3d91a3a34a458781af17d603641c4869b06da0dbc2898515005a34fa5f5c1f718da101c19a881881b3347406c85151a9e2faa06ccd1d01b204c46a7c6fd0dde0c1435a4d3f8da61b2c37e81310146026c6234d238b2e2a2268ec4cb09921ae268ac41f084a17e2661c101104e20cc0128cc31a120f4c5d581ef0d6e168441a859b075e101451a8ba90afe07bc41788290f260c9419a8c810f020df411280ef118d330e08080251986342649588109987040441388290f2600945d581ef0afe0ecc1e986b70b4220d42a9882d08661ad420288b30b8a0c945554ba9849a))) (q (q (ReplayFast.packedGroup 6 0x14345b687bd0b1e1f343c18b270d6e31342b58b05880610040608b04989b1efc0fe833d19552db61d783d3187632ca5a8c4ff16a12c2614e8b6c81ef03dc5844b2b80f63132329c63b0ca527ee31189fa95ff2cac57f4c938caa324a5b6c27916d92c2621b8b088997132c6a44c4d8a66252253fc28714fd13162628d1097131af462645b98d7a16e24ddc4c5137510962128b8899a3073c67b49fb8aa627ea263c04d098d02461e18090966308445984cc98b16334264ec3bb126912e61db8c9c807b12e401e4cc392ae0dec4998d468a331a5c28c4cb38f7e100419b8c8b92561f025a0c6b71682322a658cbb707150d060f88341080d322e35a86b70cb61bfa643c2d9052d2df65be86b6945728ac0ab4c73808e34aa62bc5f31722179445a84fd0e1a09aa162c1df05891b8e03686e309cd313640c898d184f006c0098c26988b2a343574c41903228ec6804c318756214c5fec7eb131b16344c645b9878a192c2dc86ae97e7163c5f5c3c90d5d2f6e2d586d6960b06cc51f4a6d960a29b25e1c3a1045609aa5dfc41f084a17ca5becb4b080606cc6984b6d84ea0a646314b09811209240308030960f18944968afb04ea0a9a57dc625125a310405b47458ab601ec3a2816f027a117a57acc310a3121164998430889b01ec2ad862509e61d1435e8c8708be2114129844d06212116312807b0ab60aa4156830d125a211409d8170956301d40b94aad866e2f5a542c09d03f504be1fc80d913de1ed4442886510ea117c44b855b00f61d1444f895712561fcc4118c4d116e1904097867e916f13fc489851301de03f407a85830af60df45c488b694ff08ec21889a909d127be2a8813d194627bc4a78d12917717fc06c845f12ae24ac525855b00f634d43a288bb09fe343468e86b507b61adc552865d0b4e16ac43484e9104a0df407787230fea26ac48448bb8bfe2a9445d4a4b90a21e8443887e7103213fc35a83db0d6e19744d58a45142f160c21c851293570ecc0f589aa93df15444d8491b923627bc68c837c93df08ec55949ab866a101248dcd0d1a3a21744ab892b10a61784219892313661fbc40f8b990492090416983db0da22f2420248cf821e1da245dc45f11321d16312891a8d0f108421286068cc309e46338397160e1af43108cdb125a317c1fa80ab00fe13cc583839718ce24b405b831d0d2516e62c68984899309144d440418fb6094c3b44033806601045df44318862094412682530eb110c63fb8255049e1d7206cc0d913560fe4012842d8e3e1f52162c1f10dd506d6343840681b30f4c0da81f50b720b145b080d8858b03641e981b5085a07d459f80ef08622d3c162443183ea23441688406858b07d40d0840702b222ec264857d08621adc2d282c4885b06d40fa83d3085a16e61d58402885b03641e981b504760dfc07781f5119e05620dac3d301b208ec1fc8025036a0dfc1fc802507a616e43df8661085a1ef2330c3f9004a1e0c0f7857f02ba13222dcc3f9004a036411d83d3036a0dfc4f787bd16da03bc59787450d6e1ad43e086610b72101c1908a3b135919861128af70f9a1f1c3c18d4f0a36145401785030d961b4437584390cc127be07787cd0f8e1e0c38b81ef0afe30840178b710a2a340c2818d049357270406c48cf851e237a45fc6330e8103661fc850d01b11f960248bc28edf03ec45f4763827e1502264c6b709921d8a297c92b10410c5e2cc817d949612f42578317119d03660be80d90a5e1c7e1e386fb95ce1fc2297c0d915ce05f437d852f126a2d5c1bd46fb82fa20844b08a1689d3094c126801e82fb05f427480d88ceb159458444e9875629fa245c3d302b90876083821c858b3474435421d822a007a0bec3d302fa03640fa8403167e101c10e82c509160ecc19b87f4858b06842bf857d0fc610c43fa421d81b207d40d084071a3a2cfc201817d043a0ecc16a8325066a0cbc3f182c515ea2bec2be8a9d15610b163378a430589087606c81f5167e00940be821d091615d454281fc82fb03640be84e88c63139469e44e98d8a07d42018b3f034213a42ba857d0d5e0eb431b8a8d155a10c2274c1f508060eb4245c1f50b8216842e28ced161e353c0d084071a3a1ad433a871f05fa340c39b86fb091601a455586310fc9122e68e86eb161e13a4245849d1a92114c4f7417d82fa1dbc2be80d903ea2cfc14384031a3a101c4d58a851a9a0b5419286b70b4a1ad45be8aad15392df631885fb0a2210fc36e8158950b07d42038d1d167e0a1c33786b70d6a169417e86031176234c0ac49ab81b207d4203840302fa1dbc2bb857d167e0a1c33789ab1a9a0b5419286b7150a2ab621285f4950b1ad42d28d1d121218c421985f2935707d42038d1d167e1adc35a85a50b6e0bf430188bb17d605623b7c0d902fa290c0fa8b3f050e19bc162cd4f03ea101c46885c10b42171467681a11a3a325c58784e90916127458c851301f61a6c34b86b505fa1c7c36b8d490dba0b1437d86d102ae08c4132813282fb03640fa817d10061e2c3fe8403080e1dbc40086b70b3616942d08809150a22ec0ab811d13562ab2542c78b100619bc1d6886b96be180a3b7c0d903ea05f4201866f004a11842b286b70b3616942d08809075a101c3c588030d6a0bf42a08603023a22ec0ab476399da33ea274c4e90e9a1d2c27e8b7d0dd1) (ReplayFast.packedGroup 6 0x200c0c081ea83b70f4c097802302be060440781db104a09441e28961126629c41bb41db87a604bc0118181101e009c0af8cb30b6a076c44f828b16da01ec311855b03021004201832103ae0ab40b9810309d10a2e0c088890f7207ae219818b031b100c0c6840c83b71004201834503ae2db42ad807b14fa05c20e4cd1d1a52100420181eb03b621aa013c3d3025e008c0af8cb30ff22eac35a849f0766060441d88290f2620bc4d5840108060bf40ed80a50dd61de40138665065a22cc1b98371163d009e3ca85ff068a113441640238d6a2d4c35b859b0ca232cc2da848f02be124445a891b07563474694802703020a2c385889f16da16e43fa855b021614b4105858f0bae34bc0d182590392008c23b847b0c2d0a2e5c78d1d1a52009c0c08433051622cc33287750ef61cdc22b826f00b22bc436d48b59a3a09141978291080e0a5c12f8b3918e512460c0883b0fbe1af42c7838516ca2042247ccb302be3474477849f1a52009c35a86511a5223e447781810b6a1adc2cd848f0e1621a424885b88e171af44a1855b09e617740eb8407064226ca2dcc89f16da22642ad8a4089231adc6948c211a3a060427f85ab16b6101c19480a50dd61de433285e3178a2edc34e448f9a52308468e81811696100c0ed86ef014a1bac3b387790cca123c24885e30b5a2f142dc449f830220ec40886bd078a2634562428b88661ad445986b71a3a34a4013870b136a3494254849f0be611bc14588b48e1734740c085a70b561b545c987410e162a142034027804e108454f491b9a5234745be48f998420604219818b0652347435a86b7116619943bd86db037616a41c58d45071d16e65db8c8482bf060465987c30fb2057c35e85b90f7a163c1e388b7898a1aba2dcccb303021f642dc83af0f820dac330c2bb0742178420082c31585057e0c087d9196616e4535412f8cc20f4c6598c1102be04bc45b471d9a3a1c7245bc3f912ae1f6c4f788b70fe6117c48d80330fcd22de4ab8d270fb504be0af812e87ab0ebc201412f8d7a34741d784010806075c1ea812f0ab613cc1e4caeb0bb904be40087a1128627bc192887117921cdc1e48455025e286408e86e487ab34740c085b5031a0f5420687cd116e27bc3fb440d83b607ac2198345064a2f2442b86e108d2339c27580fd1631057e0af818112ae10343f38cab08020cbc528440d92ae10340c7cb650fb9063621989a5031a26d20c5c401080e062c0c7851a82bf23bc0c08b8911f223bc4a18433081a1e3c6618ceb0a5a04f41d78d1d0806075c0af873708ae334c0b84ceb8f1e22da661c78f0aa222da206c3c5059e10341bd48b78866347440a88b7103d23e6477818111f22e261d78a5189e6156c35e840108060c840eb85dd0b361ae432889b3951a1a4247cc5ff050e1af43148943156626cc11d88f90801250e4a18b8893670c842f089b3156618dc1448a510d1930461e9866103020fe44ab87f5182223bc40783c91a4e227a608c825078a0b3c12a8933180919861e9866119651c7662c8b39080519860c087d90d7a0fe42dc87c1075a1ad42008b650ca20c843df86610fae0d1460887ca868b26cc1698ab283f71ad4200840305fa030459c83450e3a07ea65bc015001a1e22659c3f9004a03643e84c8787120e2c133826513ed316e1388c66989b1e942908443196d301600f824f10492ab632b8aac87e70fcc36885810e8520fe1b8883e97e731544bb89350ef92fa64b08b9d06f52db6437818110ed1c0608b870096c726341144b5582320df23a5c1a9007a14a2275c6e90e9613aa5a0c11902121e6a51fc129147d2cae026804708d928fe60289e893131e9462448cf8232042400f48bb886e11aa422c1290d6a2fa41c747e98c4a24b44b6476d827a1b9422e47458086109a2b8c64b17e515ae1d089e707b6316a262c64913090fc608c81090f1104be097880c87ab1e2c4f787ac80671d142ad862500662caa1e4c0d913de246c45d4341809a012c305432d8d6a199431983a085770dac2f583a10d6a0c143198bc30cca1c543bd418183020f4c15d80ef07a60dec1d588a1155d060657381808577060456d8181068203642da8b4083030f4c0c080d90b6a21141ea82bb13120cb4002856a865b0eac1e48401065a2db215dc7e90f7a1e1c3ef87db11461adc3ee8b27160a0eac1288933126a233c1bb418187aa211406c85b507a614341fc833d07e21db45928d291a3a100420381d7167228fc63984c501720a5c14a823b04b215c41d58ca907561f7402c86b7023a166c1bf8103021e1da40c080170472075415d80b68ae315c40fc476d867a0f5442280d90b6a0f4c3ef8793105e1f0c35b8b7d164e101c0d983ab18e6042c5b144c5898a31cc643867e87ab0ebc5aa83d308060f543b68b5507a634a468e8bc90e1e2c345e1c36b178617aa3b6cb5501b216d41e9833d164a34a468e84011842101c0c5818f03b61db25aac84507a60ebc200833d066e34243fc41b7836e1ada3b6c6db0eda272c5aa4af5887218fc57a4b6d9a3a1e3c65948458ad621146558c4d16da15aa659cb050d6d3136422856b07a631342008cab8756255c6618852989b0cf44ab87da908b15ac42283af16db0f4c200833712560fe45868d27104521162b583af07a6100419e83370fee1f361e28845059d15ae06c85b507a6)) (q (ReplayFast.packedGroup 6 0x23d4245893710362e7407786e90eea224424587b706ea00fc3b586cf027e264c1e583ef11b60fb41418a23053a0a6c45e8823076220bc20d80830d82226a041c7d7112216d42bf81e90d6e166c33a876318de11d406a8083032d20be05c81d7099e085c069889b0afe0ec444288650f6a318c41f86b5118e196c44f481b81de1ba43eb87751122122c43287b70f6a0064008811b07720de449a8a8104761d94119880d10460f2c46d839b0172047449e843902a60f4435b86b516722cf45fb8b950e811dd637487d709161dd42a58875077623ec1bd837901de04643b58935046620341cd811d13051dee08c876a8eeb122c65c87f3195a164415f847710351ba6245813d07360eec1bd893306f2043c5a487330dd1122e426848b0ef62134245802313b22242245c7750916226c42687d7000a155c2c588dc8eeb21343ba88039122000e01180028eeb21343ba81130fae1c2c3bdcae70fe51dd6426848b11361dd43eb855706fa14cc127877b10191dd64268ae715711c6e21585fc8917213467f884d0b6a0364448871b0212122c40680250fae07d443287b50b2a14a421583d30d6a1adc656840716860bf4459849b15391c6e245880d109a16d406c88910eea1fcc08b871b0ef72d944114775909a16d40128ae70fad122e42685b501b222444ec87f31256122c4114733990209343b5471d86ee043c3b5471b8786093c1bf470b822e042c44880230fad11ee1e3847b19521f5a23dc3c7109a008c46b8890849f0954127876a88ef240408987d701de11ec3db84770d7a16e422e8c3913aa150c0eb8af888ef240408987d70f6e262423d8477187212dc573884d0d82245223bc44315ce213436083bb0d5e11dc32746ff83e6018c2e280c5052d1ba61198256822301ec2a681108cc30adc42a465986560cfc3774137826e150a0dcc3a3074205dc0bc88ca82630e341c481b9026118360ad80e7178116e62228443196916a64e388128933126400e80130036109c290426d84da110439987128b0b1964130860c8ae30cfc14a456b87c6329a12fc12909fe14d452d838d13d2096c131825f037a131c22a806318061cd215dcc991486269c07982ba89bb03ec43144d184c632f4471838d060e301a24fc33f06562422248c7310e9d123e2d08536891b0f9c0db83a2891316545f54479983209aa180c3e507420c0435a447794761aba16fc23b022611dc08b87e1007e04243bf8225049e0dd4119881308f21fec5ba850d05bd047e1d88641023d0b7e1d886410ff61f143cb8843107a047e54c867f151e0b7c17382af011219ec31985fd093a1b1c22081790e5a1b2437485a907ce076408f81be88f3045c3f0811301de11e442587c503d21fec421883d02a6047454d8bbb14de0e6c413447b8a92148223cc84f0d7a162c53b86ae88ef042455e444d89fe11342d3874311821cdc09584550a69113627f83490a6204ac268415f8666057a206c4a90be50c26184837882df31f40b743ff848a1fea1edc23312090f26089855702e50d161098cdf004906c60d88ac0867713642718d3c865b0dac1e689e8861323ec21842c9822a2eb2162c7db12561f7215dc57d0aee144401342ad982e0ffa145c8190c9a310211ec4f7131d07ee2a3847908b907ae2be84dc83bf0abc18441db92ba1824319823080f301e424041c9847e1b2a0c6cc011641062e280851482bf09141484151847a097454a412f8172131a075c1b1154d024608a8b14804f10942fc4023825e008c56d878701de251a011c027012204bc1e984010302036414384030182077c2da815100460c9468e82c50ea603ac0af8489091a1614587415f907e3002011cd1d155e008c3c7886a80471af40118bfc82a303043dc87f5078e1ad417e88d301d504be01381e7198d03ae37f86b68123009c06c850d02960f4c573840303ae07f42c7858d0fd5009e1d780d90302009c3fa86bd1861009e1d580d9030214340a5858f025e22241e983ad10d21ee435a86b7104a166c01380ef12ca02441bf823b04a209540fe880f003e2cb40a88b9501d6300419d87030dd61abc2d585d30a822262048c9650122069c00f80930035009e0c080d9025e0eb4412892b004d04be2c783ab0d7a1abc1d68a8c804f03642c7850d029607f40eb8153167e16d40c082c1004e1c6c1e98af10d6e101c19486fe8047163c35e8384800b000c00287ed12ae1f42002c0030fa20f4c6598005075e201c011881d078a0b32011c02310660dac450866080670b2448b4023900e228444987a910f20fe41c089ef19022234097889108be00cc437802309a60f6c4d5870f17b504be3728b87026a1df2011c3db0ad6279c1b88268800b000c1e98cb311de20741e28005067a0ebc20040058b6a016c5b14003825e06041e98cb302be000c011818b0d7a0eac0028c3083170eac00287f4804f062c407402380060f4c0978023196616d4013818103f5062e35e87f70ae21f6a013c003004e0f4c65985b51a521c72001c3af004e0f4c0978023030207240ed802707a604bc011815f196616d40f5818b0006060415d40038d7a061420084030642075c0c6855b09e61894001418d8bfe0b0422e86b71496166c2a88a7d0a7d062e0c08433031634a468e818c83d71af42da81eb1002156c279828a800723f4001428b8806075c1e441eb8f16) (ReplayFast.packedGroup 6 0x151a25fc4bf0f5d059e0348a9912f2059c14944bf80aa01446704303825227a41c6830304c6131a254c4550e7609aa017c917005e17ca245cc3d0f2912260e985b288f70c74336447980f604f423a895519bd11de272833f0cfd077626f8c1f111616842c085c318d60774551416199be05844aa44758aa6287a207c64918e90fce1e08c0c87b713dc055862518c503562a6852481070f6c1f9840f0cde0354426889b010620e41e6836b10ca1ed40128be30fae167c2d281f507121ad4182862d0e82132c212c4a90b89103e31b889f081e224406a884d1136020c41c83cd0c82208c5b787f30d8a1222207c0d501b221321f9c0d507e621321edc0d5109a0f6c44d83f39006035442680831072162c1e6836b07e61c2c08987f30fae27a444b854908ed0fce06a884d010620e41e6836b1202225c47989e90fad0f6e06a884d010620e41e68b6f01aa21342da83db01b222421edc7f301aa21342ca847b04761c2c38d8528869b0fa4592431f815602c410d42fb971e1b5c368824f82f22a420eac12502a603ac0d988aa834b04940ec815281ab0eec06a416785f6215a06ac31f01aa0f2c0b3882317d2093c44881a511361b044c68cac834b03e40f4857f010620e4442886502b2146c28a85c500ae00a434d80bf0712299c12c85f71019059e0418839063e03541e5888510ca1ed40d2816703d20d3435f889f0c8222a461783db0afe22440ea880d048a2eec5658773084a04841c5434d863e06940b381e9069a020c41c80d50796221443287b50d5e0dac1d8837906f632b411d80ef0936192444f815307c230d441f83010d6e056457e8c2f07b6048454e800107e5059e1a681a5063e1fcc1bc840f0d5e0dec4eb8cad173a2244324824d02ce227c199880c881f0de411d831f034a020c41c80d50796221443287b50d7e227c32087730bea0e2c1c48b270bca049435b859f15520ccc19c847887b707a42e088a90b8a30bc2d28630869b15d418f81a5010620e406a83cb10ca1ed4656859706d61fcc0f483b106020d320d2c89b034a1fcc360808310720c7c06a83cb110a21941b583b107b61abc1bc8cad0476126c324889f07c227a41d186b715fa05ec48343db8b1a32b20d2c6c101aa020c107858f08361abc18783f7195a072c25f81a4849f23ec1278a810ef60dda18fc7d7063e208c499840f101a091406a83cb010620e43db83db113608544ed889106f603bc49e843310ea1b042ad841b06420a5c02b8171023a073c1c5873f0ee6190444f43db9266103c406831f1046276c1ed8890881f24d4436876a87b7221443287b5048a0f441ed876b044a0dec077810b15ee24f45c087f3087215fc54588c087b7043c1bd434d8d6e16942cf83a10d6a171415b84ca863f24cc540824f0e390bde64c82970522018c12d8bd8846b179412d82b30461075647d89350ed606ae129818d82320dda0b3c89f010620e444288650f6a059c26f84e509b606342bf80f903d21c5c64b8af702b2054c014812517ee1ad45b983e9070e1b2c36e823f0521063644f80831072221443287b50fe60de44bb823b049e208c32085f50cf61a5c2f2865b188e06345318577192d059e44f80e90fe60de44bb824f1056208a074c57f13c1035604188390f6e0de41bd803f01aa1054208832102ce203449a8a230ed603a407381d50b36242a0b3c16706f20dec01f823b0356143447d8113049e1dac3eb8823044a221443287b50d7e047c44f41ab82ce0dec07783790476224436086bf0d42226c44f89330afe093c41186411399059e1bd83790fe62e744eb810b049a1a8440640d5810620e41bd80ef06f208ec44288650f6e075c06a840f02ce1f5c0d587f3173a27641a689f9044a224440682f7127a10fc54b41ab81aa020c41c83e30642221443287b70f6a08d4495835d1446208c44f81ab040a190444d86b70d6a167c32d8aa8846b061406a81670fae32b4207837906f60c8401f823b101a08d42c6898d0d5e12dc4648a99023621d42aa8520846b20343eb8083107203440eb80ef110a219444d821b016206ac11a80d711f622442f5876f1536231211ac03f049e046c1b2859107f5059e041837b0c1a03bc47b810b042a059c44887f3113630dc2bf85411396225a06ac37b01060de401f841301aa1dac12682350466203441c836b01de21943db87b50d821afc1f18cad1136227c334849b06260c7c35a8cdf13f219543eb87f30d6e079454e40d586f6020c41c836b01de0de411d88650f6a006408188fb173a1f5c44880d50762208c36086bf12560f8c656889b113e203424d81e506261adc57e8a9c81ab075c41c836b10ca1ed4360889b0afe1afc1f1889f0d6e167c2d2830107421ad42e2863314f5020e24583bb06f20dec01f808301aa11d447d83db0ed511d606a87d709160eec1bc837b007e1edc041889108ea32745ce876b01ce25542f68add0d8219d620d841507de288a2f6c7b710622b7223ac89101aa1f5c24583bb06f603bc0418897101a272c2ba81f903ae054c08e879d09160eec1bc837b007e1edc519876b13f208cc4a640d589160eec1bc837b007e03bc11d8083112e221443287b51436044c49987f31122093c399876b09fe208c4068225170224f44e58723134a2d641e885750afe21d4460889b17321b0410a8a570bda1e7c44f40838916))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec4430888110e601b42a982450faa03e428a893d03ca069464b818b07a20bdc21c832316d5047e039884b00320eec08f8cca80db183c152886280330364039884b00da00642678a3280330c7c699802510160064199806d0faa0364447831f0aea01cc42583bb0fe203e44e58895025a20dc1bc8709132504b607c87b110c222040f281a5166e090c17d401980e6212c1dd8379025a035c00c8025101601b43ea80d9111e0c7c2ba807310961ec443088810476133c3f880f9139624f444a843310e6127c41b813f0d9e264c1f683ef050616c430e449f81f224f421c843f03ca06940c58afd118a127c14844cf9a660c7a096c82112c229e43cd406d80e6212c1dd893300da20844b0812c80db0364447802500da202a18fc31f199504b644b812c80db091432085fd087201b218fc0d9111e0094405849b063e18dc326882100db0ccc33f82450f6221844d78291052e17f43ff8c0f087e0da42738b390e9e1b8436889d300d90c7e012880b01b201cc42583bb0d5e0dec1bc80ef04760c7c112823315022084267810b0fe20ec4320833315d9133e44787b110c222043ea81f903ae102c49e8397087e1b3441b431f80e6212c1dd8025101603641bc823b06f600fc077888f10c222045ab88970f361f540fc80e7127a133c21f883703ca29ba06cc07310960eec6658cc9023e03641bc411f913a0e9c1fd40d980e6212c1dd837b047600944058073109623dc3ea850d07761ec44308881022e2d043f8822515022084199811e80e7009440580d910e61bec3ea802300d2223c03980ef022e2b1c0ac40738df61f54011888f063e01cc41046fb863e281c41040d9863e208450380d90faa1bec66488918b7214a237dc1170df5215622c8136863f00945b2880a850b15346514025863e0a14012471f82520f6451f86b5071e113c32882590c0a14be1ea80ae885b152c25f431f850a212c3ea831f0e3e24d218fc28510961f54011888f085a2242142c3bb193a224444788f516ae061444b852f113a0e9c1ae8ca108260c7c0e280b701a6226c073837904760a14584839a850b02dc44e835d074e0a141ea88550d290a161428ab3142a21ca44dc3bb193a23d444b8b57030a22445194897821e28a2297c8970c8214ba44bc3bb193a224444788f516ae03bc1bc8517087e10e43d88861110208ec6328afd0bea035c34b85e515c22302448c8fb0f3631945aa488b99923132444c7910f092216335816a9107200c0b845cb8bd6016413581210b95044608880171849050e0a181cf0386105a43cc79f08260fb440148758c6201d43c8486b8f221062432c11d097d218e516859890ab192466540d981b2223a426c139016d211608980d49087105418681c301a202da41cc44f08b222c444c4831821e20be499801e8ceb0d6c50e400d801a19d2411c00d19a911e6006847882c300340b043bd801a0ef21a2c00d068916e600685b88e8b00343a247e9801a1fa240dc00d15f520360068b068f4700343d14669801a19a2401c00d19bd18a600686288fe7003451147d7801a31223dbc00d12711ed600689e48c23003430847af801a24b23cfc00d12d51e7600689528f3300344a84427801a109a3cac00d12bd125e00684968f23003446d478d801a23523c2c00d11051cfe006873e8ef700344b940b7801a02da0dcc3b103711dd612289ae8edf114c5a3476b8092243a3b1c8270fbe2b4c41d473b8b4a2ce42e047398a9614f238ec00d07f21ccc3c48025092e1c740024733801a008c3be87330f462b9c05a473380462e6c57387688e3b16d42ab8cc9093101e631284f700f11c6e32b8c7b023a27fc552470b87c60dac21485eb00b225fc4f48259023a05ac3bb85470bff19442cd86ba88f717fc23d43db8bfe0f6a374c5ff124907ee2ff81fa81072c5c04146e5908a020a350ccef010519b661f80828cd3289c0414667993e020a318c9d1010518a666d80828c4f3364041462393f6020a310c6e50105088e11180828a8b1514041461f928a020a30ec7390105186e47280828c33246404146178c36020a188c5ff0621185652e80828c272adc04146119276020a307cb9f010517de5c280828bdb2e0c041458b8bfe1e7225fc959010509ee13d808284ff09fc041427784ee020a139c273010509f613e808288b31164041448b8cce020a22fc611010509e613c808288bb183c04143d58c42020a1e4c62301050cb62ff8628854b187c04142838bfe0a0a142c5ff050905ae30e8082815f185c04140ad8c2a020a053c61901050156309808280a717fc22f40518bfe19b2027c5ff0c4d005e2ff845c802b22e4041400d897e122c05780ad014e013c00b800d00a200540298911054a01543c28557022605ac0eb820b0ed20f341ea405589160a9402a832d0f5d0a9602a87af014e02bc0568053122212fc245804f002e1e641528541196d0a9610a83c880a7014c3d7805580aa122a029c58b00a60eec3cc40538b16008c3c2848b0756014c0278017001a014400a83c7078a1da43c883cd11fe100c477832103ae1e34152837502d1162e2868017001a00542c580030efd12ce25984fa8b17162c3c284bf042a122c1c080af015a1b041fb84148b17122c2a0c12900b112fe0568541097d02f614880bd0525150600b800d002a1e6c629848a80ab242c2cd805500a2) (q (ReplayFast.packedGroup 6 0x15bc3aa85ac8ddf224c06486ee90f705e40bd88c08f6f119c40386ef85c20bec40e44678826105410287f285f719041228333052e17f433f8c0f0052119c17d443586f2104c20a820f040a28cc3f988c88543224c170881d108e08be1d683d31141060e0a58004819308bc0a580c9000a211a064c22f11260b8440e864103061fb4104810b13fa106c20a823b061e245c0648a3d06ca221c15081688193082420a841b13fa042c3db80c90c21060e170881d0f5221644a188070992060c41989370c220dec01f834504ae105413e83cb13022b320c1c333076219041b583e3062612341d1817b1139032606488c9030508be44987d1045e1fb4170881d086a211c3d48859165e2c9c377883310f61edc1bd8713100e03bc54d80a48ddf2c9c597864106d60f8c4858c5300b22a941c4859f0242227419983390dde029437687130f5609aa43dc64110661edc4038867198a057a21ac3ad10f508be3e881e911260b8440e87a910b222a43208b2f164e30bc44e8339045e0adc44a42e18f5221641708637078a1abc2ba82290b2e16343f68945112618e44a987d103d22cbc5938c91086925161e282e10c6e1abc11485970fda05f41ac8945108d25ae22d805492bf122c1fa495d86aa263a4acc41307da2bbc3c84315838a0c52170c3c505c21abc114858d0b2e1fb425e85750f5221644a987d112b2224c0be835915ce211a4acc1e9165e2c9c2e28c2f14f6227457e83211449254e1e28cf28787116431543bd87860ef24a8c5c5185e24024a6c205042e02da4a3c7a70d5e25141e387ec928b0f4c4de80048eb7161c364875a92870eec166493f8e1208a249dc263050e0cb4471865112761a3419083590522091440e493b8c6e192c433881c90d713e400c45d189f217444354315862a02da49cc847000a0f4c42386bd127221bc0348705103a24a457385b492731af427982a50d6a1f54328896e925b16343ea479b827a21fa242c13d042a05c403bc0770f22265201bc4f3054a153c22c81db0f36177c2428a2d006d249613f839683b71b0c10b820503b51b7e22087310e8501be36f806e92371cbc220491981aa23740b749118da21b5a487c0ab00a21a42484cb3318151136599844c8cb32ccc32c490796662c4a0dccb33037124065998ad685772ccc15d400996660022460cb33118113ae59984ea804f2ccc01348fd9666321a47ccb3317f123ce5998c5691cb2ccc582422f966608ba301cb330c0501c659980708fcb2ccc3f248db9666316237acb330de923565998b5091972ccc4f148c796662fba462cb33169922f65998c4691732ccc462408d9666023206fcb3301bd14165998504916b2ccc5dc48ab96662f3a379cb330de5227e5998986913b2ccc554489b96662b6244bcb3316e522565998908911f2ccc49f488b9666298a16ecb3305b9124e59984928d932ccc36446d596661b5227ecb3309f91d2659987488db72ccc36d46ef96661bba375cb330dd5029659980a48e872ccc3a146d796661b5a440cb33152d21e65998a6e85732ccc15c4875966627da36ecb330db921ce2f5805918a6096c52c44f1815213c42ed85df0aa216ca431c5af0bb5218627785de90ab08542ec484b954a2092384c6c10e1120de10b8790858f1afc1dd8201058e090a410cc750485202e1998a988fe300fc00985910a511f56544801b003a004c38e424384860dea100c2010f3d1346599812903aa13440aa40c180c605540ac811d018227b41cd47cd89ea085c00c47b18c1a0df23bdc77b0ba91e6e22c854f08f9162627785890ba91ce622c87388e13163435740258b66071c01241db816e1cfc2458692801300240ed46fb87c62f0a11ac2410469064e0258192899f189426746cd8aa6215233ac2110ce91b1616087cc868b02ac1a245b599922b8a2aec5b50ab915962da85648abf16d42af421b8b6a086a10fc5b5043d08862da82208b3316d42cc45638b6a158a2eec5b50d8916c62da85b08033177400c45d78bae00622edc5db003117662ec80188bab175400c45df8bbe0062109c2130031085e10b80188407080c00c4205840a00622e7c5cf0031085610a80188b93172400c45498a9200622e9c5d3003115462a880188a9f153c00c455b8ab600622e8c5d1003113c6278801889f313e400c44f589ea0062279c4f3003116be2d780188b8f171c00c44ef89de00622c4c589003116362c680188417082c00c458f8b1e0062361c6c3003117362e680188aaf155c00c46bd8d7a0062107c20f00311b0636080188aab155400c468f8032155444546838b22006a30dc459014d183e034846c899f0d74506408387c6020a24fc0eb16e1124635885c088d711ac227816b0d06029a1dbc3b706f50e9e43a801486130b041db8308863f11645f64317849a09cc1ea8c1485f71274220849109cd0bde328816a85070844558412d861a29a208fc3c90c35036659880738f220e62036c279142a1e44318402583a6105200cc11f1a66047c039884b00320e9c44e80d907760094096882100da20dc1bd879f02b60804121c58b1465080643c82010e7d056e1dd837906f600fc46482571466056c336412d8776192c1ac831680db00944058ba3004a202c08f85750032227406c888f00e6212c1dd812d08c201b46198894825b1a3c439406d8a5a202c3f88575111e) (ReplayFast.packedGroup 6 0x273610a893705460e9c125804f08321b0c3c884f9149e177a4e3cbf1074d220e10a855702e5213649b886f020a3274129872a820b04d4082829a8f0b25f42ab435b926e010c3f842ed92aa220a141c84d05060fb43c2429b92aa200c0b4419f8f220d6c49b895510060a6c0b4803f0ece1b0c2e88a1d05da067c4da429b926e0a6c03a8791072926de5528892936b026425ec4bd035906e641f81b8936701ec2ad8170935711445c649a587761042426c803050621340b6488980ea22224c7caa5113119a600b8c25020a19a24c6c35b111119a63bb8bf10e55184620c855b009d0e9e13c89810c2202ac33483a70cd6088a4c4c213040602da4c3c0230a1a00120ccc1990431260e2c686e692d3084c27a801892c709cc30d48e58a9e12fa46dc5b30bb512262aa84f30bbd06b627784890bb5063e0c785410f79063e629814b12d21f840c787db035a236c02088dd0009236e1ec814b0f0e28d438e85eb12162dfc087830506ee0eac47241ad87b21e1c49a83ab155e236c1b581ac831f25a43f083d918a6260c683898712c6063a291ccc90a45258e0a5896304aa001438e88dd8aae332446e498787b2341c1bf49838296044c002496998a60e041dd82150d8224cc20a841b06420c3c4bc8287130603bc08781130ed21fb44b084ff06f21f74391823b12f60f444b4498386ee0fdc0e78cd10ab605b24bcc3bb12661f6c64e87690082043c50449738ab6291a4b4c7870fc603bc087810312261da411289a5089b10fc2264953886626bc61189b492a31cdc3a149478b4214c40618c2b098d030e06185c08ccb18b433249438b0e170249fc07b0ab205ca49dc11302321e243e28c9d0f7d030e06185be88331b0c10a84189273042408c84969203155c29247b792c21eda43ac97d0fde1adc2cf86b50ca22cbc3c387e3154a09e459386551a7a215c265861717c21f9a410c7db1042104c35f87f5100a18c43ed482186420d741ad83530fea1e443ee86410cf6195c31847558d8200343aa82050fe6104a3b3c35d0ece1b0c20947678d861d522d6c36b07c20f8c4858b7f13d216b432a86d50ecd1ede47d876904aa06323b7c129024a1b5c43a87370edd1c7e5db8cb10712048412d86ca8a3303f421f85191789091e1238a928dff21d460186ea8ae3018c2b845d18d861742349c475027a0d1443f427784ee25a2314c27918ce18a2198c6450c7a0cc2015c4330be6310c2fe8b910d2e179401580f50a261b642bd85830e9110d6289851b0a02140c07e850f0663090446040d9820604d406c42e18b4a167c54e863f11390506228860681930504064866f05c2207442c83310fa2001411487a7108e126c63a894307761fb44038201076220cc1f1836b07461ad45c783d102f61d02198c0c906621a4c38f84348d2703241dd84359276211a198c14b0662201c21a884703ea0b8440e83ad198d10d6064814106ba0eec3db8ca1082602ac05480cd0c520fda198c0c905c220743d48859086a211c1dd871f0d260c8419183310f4e1abc114849b095e19441e88a9d0d651a4e0648435108e0eec38f82e1103a091433788590f4e1abc2ba8229093631d43f68a9907a21bfc0f4895089a724042e2443582820324170881d07f20cbc1d68b7712710506170881d09a61f440a08435108e0cbc34981f5075a1022349c435127e211a21ac4d302820a1c170881d10ce18dc1dd8ba3045220844194141900e134c3e8814110de03241ed843510661a4c190835d108e0f6446f893e8d27134c3e888070192050443783db086a20cc170881d0d26251c42381f507b20eb4201494789a61a4c064814110de0f6c3dbc3bb19422fcc20981c504351a4e064814110de1894279893f0d26211c23d83bb08cd0f6e1af83da886b134c3db893f086a211a49fc0c907f224ee49689468f6f24ec26987d1019224fc42381f5128e1edc1bc857511da2c244748993111924fe49f80c89277134c3e8814110de032426a84f31276211c49fc35d0f22233249dc1f50b8a15d44a344d39276134c403493b829600144a1884689a7052c002884701920eec1008ba31065060e5ef82968283032423081411066060c423893b100e250c0c188470192134c1dd871f8f4e24fa269c14110661f440c188470192118449d880706ba0b8440e8859077632845f984130fda0f2c0e280f704360dac05c88fc83070324170881d03061f444a383f907a624b41d688d082831c7c42384d3111a118400b80c9000a251c0a581410aca24b23dbc3c715ce1fb20a0c5430a7a24b40a085b08e3f134c4468461002e03241dd893706f61e7c10080ef03ae1f4421a8565132e201c47680e70a85134e38f84510bc20324170881d0f6e254c4238607128e2fc426985b50d620ecc4db49538e3e1edc0a58bf1086b032417083bb0f3e20dc21a47b781921f4400288470776080238fc0c910661edc403871f108e254c4b7c9430fa1254e2288461025228fc5ee86b11a411c7e38f8004928b092421b85f88f6f098c4f3472f8b32085237dc3bb13811bbe19982450c820bec1a6867f052e17f426f84db09ca00a4220872f11790a8607388ec819303241dd82a08193032415086ef11261edc403875510660dac1e582e1103a250c3e88bf30fda0ec44f483e106022a9437d86b68eab1e4410b800c8df70dac37d83a30e26))) (q (q (ReplayFast.packedGroup 6 0x8ec069850d102a1e3c0b287f703f215d435a86b7165e325c2cf8c99172a1b5c05286eb0da21de444586650ffd174655284758d7e20921caccd708e9051601a86c1006a0e543c881450a9e1f342cd8c50872b00d436085d10f82034c01a855d0729051640f85d101a600d42ae837b01de272c2ba8603028a18463608414828b034c1c9803f0a1a00d410b820f040a046c0a28ccf1191180e069850d006a0f2c1f6894d03f21fdc0b287671095175e06980350d820e5620a841303ae2534107830d0fba0e5407c8af88ba300d42ae86c1090b08542ad8485082a0fbc3c885b312d115761dd80348a47210c20944f9838602da09ec0d3023a04f469640d3806a0e4c47a80d3103a0dd43b28274872724dc01a40d3806a0f2c40e86b50ca20eec4ed837b07260de413a823301a620945528667078717b41e1816a81a71e441f7866f0e7e1afc546879f01a61a420b2c27907920592144c54b0511128625284a108dd12f62aa85490c5625aa256c0c5119511fe402863080bb096402e827888d7178432b89dd0be6118c33c43cf8a921482176c6070c160c1413442c980062072156c68f103100d61568819059220744098a7307a600d41c98aaf137a1f042998785006500d62c887f7006a1f0403489bd0fba2abc1e7811704761f242948bcd05261abc215882504b21ba423542ad90260b2440e82ed05590fce2dc83f288f309f420cc2a50c350f3e3ee8aaf11ad0e762cd85a11992155435e84f30ba90ab640e839d0fee1f044ec87dd083211e41bc837d01de0464399847f103e199c0f383ab044a20542f080c11776054c45a83cf055911fe2a586a9189911e640e839d0f8227643ee81e7083211e4119847f06f603bc580447f8f820e743fb89d90fba079c20c8479046608ec1d5837518ba209423f892308560fca23fc2a50c36199a23cc7450fe21d6220cc10911920df21f9c529074f1644539439d8f820a1c1c983ab155e079c1ce837d04760e9c3c78923122e10ac29385290aaa15d45b789cf07ba17141e780c50cee180a1d3c631079626f21d2c3c912c50e763e0810902321ccc1c9839d137a2aba1cec3cb13150e4e49a827506f50bb62ac8533006b00d43fb42c9930e204a040c2a9103e2604119893301020dea154cd1906f5040e0b08981021e040c6a087588537165c53942998b1a29ca144c459097e14f4141c1d10b6109d647d81190eb109c63ee8b6705922eba0dcc521177a12b42ef4089851219ea040c10f0eb100d6143811313b60a141be83ab103e0f4c0dc8c3b0f0a100c41281d702e61adc4be80350b36020427c8088837315641d5840303ae100435b897d067a166c41284f30113006435585d6810f0224043836b0371092e3608ca0833f15242a1417584f20f24318816587de1e443f98a12821b155c46e810c82c315446514135889e2b9450c4111885617ca086c7450a45010e03c8043103501d634c83a2806700cc03a85530eda0434019813d0a8e074c2d8811080eb00cc4d88033130209e403a8ca302ca1a4c00b4075821a00cc09e817100f601d44c0827504f204d405b4111821a00cc09e8551130209d413c811110fe02dc4d9813583a6005c524411180ea084c0b8410d932a00ca082c033027a253c0278621073233d46518553002e0414640877e820b328c2a8813d01da31bc0e585b0806700cc4ab87ee8067013c424814b000a044c4ed853306fa0eac2ab823b04a21bdc0f7881f026a03b4310817507a60e94019840481b30d1410f409984e20934154404f911203644c08105126e013c176811d026a02640868111007e347c3bb4111809e0a0a086c0d902221fcc155810d0c4a041404c804f05da04741d3898b07962a940cf410d926e0e9c0828099009e0bb408e823b1a3e2acc4384099926e093449b804f042a05cc01f82ed026a0e9c02980d902221fcc082823b0e8a2acc395847f09ea1e441ba8410809f03640278c2d0219013e0b080d902221fcc15581050a1a24dc1d380110496013c267855d0c2217443618791143a12f41f98098809f036408887f305560e9c027855b13160f2c4be898e833f347c44c410d81b204141d38937073a08ec53f8ab3099e1caa06cc0d9072624dc14c82751006269206cc27510060a6c1cc810d001a0f2c49b803f04e20e9c06c8aa50d7e007a086c29b06ea24da082c10d033e04141ce80d90ef90e761298936820b067c49b82530209067e49b823312da1fcc088c3ef073904164c6819f0832155c1558259020a0e9c08887770e5626ac08e8669053510660cf8105074e04444a5880305da307408e87f312da0aac395877704b226aa0cfc3a70222014c082894b1006156448e8c1d0f2a1fcc4b6410d821a067c14ec5590a65067e49b810d08f21894129829d111a224c0cf893704760e9c48b8641103a092c3be813506b731dc1ca419f926e043410a89b3026a23b2086c937053a0a8c1d3884d021a067c1ad803f0076013c14d813d111a2fc410a841902e61e442e88a1c86b724dc14e82a3074e1df41258981009e22345f8821508321b0c3c8882309f226d433a419f874e04d44c98955072a223440183cb02e22fc40cf89b6821b0d6c08283a7002e309442689370dee04141d38017184a24dc14e82a3138e08542ab8883183a04344e685b310d61c6c00f486b842a1064361886b0f21) (ReplayFast.packedGroup 6 0x34c07980fb0da20214081838b0712053411381a109462bf436a40d395ee07ac36a8af30caa18e432c86b507d2034a05fc0351022026c2a987c10a9620742a7852d08c220543c787dd0afe03e40f480df02a6056455f87170b82171408e80290d36166c05f861d04c61b741f488fc813704b43e080e9103a026c0f087dd0572093c07c800b07560c7c35785750a3610fc07c800b07561abc2ba808509ea2a940f48974863f0ae40428aa515190ae6096800b075600d418f837a849f03a440e81e10fba04b43e080f908c2106434681e910ca054a096c00b02ca204c1d5893307de10c404d8035102204b420d841310060c6418e8ba3045711640b5412d80160eac49983ef086200d4408828706d602144bf8459025a07ce518816a83c303a404d81651026286c14d87c081d303a42c98a7281d31f74296846102ca204c01a8811102a1e3c47b868f0ba21f042eb87f70cd20a2204dc1651026026c23a409d926610c41f7409b813a026c01a80831021026e04d83c9013b00d46258810813700d440887f71746242c02c859b023a1512042c03507c62042005c2ad103a05944098035102220543c781830d1a002c35f8825010a15f42bb809d0136037c5fb8aa30b6e19e206fc1e107d6102a04dc1f309ca026c2e1409d855a060c346881d010a15fc2bb857d006a204440a836b07c6037c02c409b89ca07cc04d809d0aee15f4607885b0cf227240ac86b10a2223ca042c2ad103a00d440881830d1a002c0b288130d7e209440a878f192e0dac1f18b2707c217ac1d183a116fe242c552856f0c6608ac26580e90b8a07cc15c400b855a060c346881d05361f742bf81e901f200d440888150f1e29cc1b583e309361adc127838907421ad418081970c6608ac005808515390a6e14d816510261a3401a881107761abc1f1839318a62a345528819103e0d8448586c388b227ca346c81d02ca204c1dd84f50c6e1a3440c86a9935e08ec4618c428d1b059440983bb09ea18dc01a88110cee0d8408e812911ca207a33bc9c1122d13d60b288130e1229ca20cc035102220543c78c9911c6098c0948a5b0d6232f20c1c16510260eec156881d0f8224cc1f7823b0862180c33b80ef0216043c0a4c7dd0eb208941198419103a00d4408816510260eec49983ef086208ec30182150d82105420d8321061e0f2c2ad829712f6015c0b8811d039e0e2c05b81490d3213d422c8182883300d440888150f1e1c5c2bf8439087e272c40f8af70a2a1a5c28185f50da22304483862d104a238c20c467782ca23d440946758ab608540b9460382ca204c1dd83ef047623ac469893c87df059449b8812855b059440983ef1032180c1dd8605055a15d42ca87dd0cca276c3e0466583d2270a156c3ef055918160b288130776059440988250d7e2a341d386ae8b5b242c2b385ac8c070fbc40c83f399920aa21f7c3ef07e614842218a7287e733241f78603103e18141f986650fb919a60f48bbb04c7098c4718a9f195e114c39a871f0d962edc183823f071a02f43b7466593b61f040f480351022174440a88fb06f60de43ac843101de0c7c11d822504c6178414888e105fa2eec440460582ca0eec4094603806a314c40843ef806a20442aa854b07dd175e0b288130776327447d87588ba3111408c85268abb19bc49786250d1911062a48524881704940db85a5037d0b26220802d0052056214cc113127d059601a8811053233043ee82c908161f042ae8165103d157608b8595140a0ab6154881885330a644c3881d05520ab21f9c11707e512b636086ae8817165409e43ef98a6207a1c9c81d086600d440888150f1e0f841b08129121617ac1388b7e86c300d402c8810862f1c3c36b42bb8a521f243ab837e855300d4408813d0f82143440a878f06d60f840b2881f0bd601645bf890b0ad604842a482a904e210ac21b842f0a521ecc07781170232042432a865d0fba1d64412831713321fda138c30511662aac237846900ca09c2154c13d0f8200d44088165103e11842b585490bd62dfc182890b07c60f8440a878f102626f43ee8aaf022e14a4215803d116606a40d38aab0382088423480b904e3181442b4165806a150440841458d5e352c290413d8226211440f80351022314c4804103806a0dac40840d38cf612b433c408186de2e5a01ac0d30aba020401a81030eaa1fda081c13d006a051440c87c10aba02041f6894d072608ec54c83210d82106a069c55d0102051440c80d302060aa440f413d806a0eec09e87c1132a207c06981450552206209ec55d0bae02061c98081028a206411d80d30f1e05943fb813d05761f020b2c081023a0e4c0698287086204fc6964081806a05141c980d30a1a0e641cd83cb046625f440f8081009e09e42b280170a85020601a814510320e4c06987f70aba020413889c50f810516069814502ca0d8440f85a116f20d221cac0e711e90d860b28393006a1b3c3b28759007e23d20b2c03507da0fbc0a285d1072a1f04296879101720f2c06983810d6a1adc597855d0b3605940eb820d0fba03e42bf8153192e04743f286630c39059601a83ed07de051420585d1072a1e441e58393083605941b0884a872b200c1ca45d187961742205c1450796102c2e8c97d103d102e01a840b028a0fbc1f683cb07260e542e881658f8200d43c880b90796)) (q (ReplayFast.packedGroup 6 0x19bc4858aa516fe166c32880190f7a0e2412c86170fce03a43f681830c6e1abc0a4812c8307310c4d7816581de055611d8a088293173c2b5412d80b204841f0890b0b362c9c36083e308360c841a9800b0c8219fc26a84d909c60cec2ed85ad0dae15b42da84dd01c71eac36840198d8208542a885d9082a00642c68a3d09f6221c2a240e1819e1f7c14380e112f21ef2070c18f0fde0f8c1b587e30f0e2a9406f80590712242c5bf812104b2194432a86170fce09c42198437085e1eca067c3f9050e2c8c3aa882107961e4405c887480e301c4124892280e3248c228826f13ce11442f08607060a090401a80710c8217ca038c4510bc20d0430385f308d222cc3228505037613aa01ac03500e20572063c5e106821b5c38788950c7a245c120890c80e300d41d981ef190604b403883dd018d01c62f0816503aa01c2063c5e1068204b420f80c7064a0cd436b870f006a07bc64180cf085e225431e891704820f6413440cf8bc200d40f7812d124e182423186b10b85031e01a83b3139d01c62318606806b031c1928035048a09841484035825a10ac2198071018e0c942f0814d080e07d40518437083e0d040ca803500660554133838f071203845db8a4c806b1f4401a87bc818f04b42178433083e17841a081490c0e182423184650e0a033c38681930b8a05942c387610daa18f448b824104d2038c04682d7080e031c0de86ea81c7064c2048bcb066a1baa067c12d0bc2052430384650e0a118c3048071086e10bc219841f0682093c389870f0e2a038c34e822d0d960384067874902ca078c0fb86d682cb060c2e240cf8bc2033a071c5e104c6142c27e80e3019f18f431a891705960b0c11d80cf02c9093e2f08341025a107c219842f00e20524303846308ca1c143048437049e1a7413184fd0c7a18d448b82cb058608ec5bb816484c715b42b485be849f08b45db8268844f167c3594149829207862cf8ace83ab07542f0834111361c3c35883d90b82170c2b484630d3a249c11682ec83ab31b427081838ace170a0a4c12d083e10bc21985e10682060c046865d09fa1b540c98761080e161c0a441bd837a0f5c2e1846305d9064e0f181f70dd5060e2f08341025a107c219842f0cba1b540c18761066a161c676889480e3279c2f084510c0e0c14508812d085e10cc20f8341044e0f442f08341025a107c219842f08a2181c50889e7060a089c31e8917048210dc038808d0326168c0f087530d96161c2838c6d174e0dbc0ea41e1860a1c34375826918da07dc2c384070ebe0e0c0f086d08327114426685370a0e1b2c0c988ad070e353437542278daa1d243b086f50b0e12444be408d85aa0b4448b407193ce17842288607060a28440968437085e10cc20f8341011a0cd40388227122e18f436a87490b3a1d8437a894280e31144303830514220d040ea88ad00e21bac3658bb703c3141c5d341d588a2181c182834105da064c3898507014a06ee29a81bb099902364f385e108a2181c1828a11025a10dc2178433083e0d040c1863d0c66245c1718241011a064c2838ba701c214d2046c8ad081207dc04641838daa1d243b086f50b0e10140a4cc6d11f104b62f083410bf217cc11d82450492090416982d90c7a1914096814903de07d40c184fd0d9614240d0816508a228420d0c5770a2505960ca8165034223fc3e141a1834223fc3ef41a192e2259c47f8834832b20243df87db12ce201a0b2c03302c9060e0fb81e306821bac0a6840082cb1f4438087bc82ab2eac3fc414d860e2aea0a4c5e10be617e409ec2d905a61022096c5e10842107c2fc846905a60b6409685bd07a61012096c5e1083e17e411d812d161e1f8c3808858825b31b42f081ef076617142e0812d083e1a1c2fc82d30d621012096c6450c7a17841a0812d08c617e412482db032a065c2b780db066104b62f08341124e181c1828a9c8207191431e8433161e10d2074c5490ad502fe1d88c35107e21ea042c5010af6144a02fc05f010a02fc65c884081a70ce446c40bf80be32e405f40c598a61f4a05fca8900be110c01ac5950069017e423805f112602ee35f80c880bf021400580c9108e0f0432086770d8219043d4805f100e0ccc12286ef02be1ffc33d867f052e17f432d84db005209b204ec65708a61cf404e885b0cf6031436d83eb1549027631d864316761aca042c9d900160214423880701921afc360889301370ccc26f882a810b211c02fc3c117e500d608b8528804b174c0d4400b8306002c40c802507e61a32012c2ad103a021400580250c062072012c7dd004a1f0400588190552002c40c8575199219943024025874e04f2005c00b07560dec04d881f00160eac0b28813006a204404e802501de026c40f8461006a204440a878f0fee02fc3e0812909a2075422a815302aa1cd405d805f176e0c0a05fc0ef00160eac08983ef1266042c087881d04760522012c0ef0136207c00583ab02ca204c01a8811102a02fc3fb80d30f82044c085881d0fba272c2ba857f0d8200942ad885481a704a40ea853502a6055434d85070176017c45c838c817f026c40f800b075605944098035102202761438c9d04ea02743e08c530d19027600583ab0139026e04d854f0a96154c40e87c1017e021614d80351022059440980df0d7e20940058185076a1ca439388150f1e) (ReplayFast.packedGroup 6 0x1fd4183836b05c221a407187d901f21adc2cf813306022dfc0f588be860f224c17083070686038c3ec434381b61fd419dc57f050e03e40f4831f8e0e1c5a183c2e1060e0eec4c183790bc2329435743078d820b8217bc2f707760b82181c303112620ec18382590bc2036c3fa82e1009e1f6407c8937077608ec3aa857f03d2290c304860b03d6170432e8b3a860f036c170883b009e28cc1708993113223d41dd80e706b61d52181c0db05c220ec0278621072a28ca171c0db0fea0ec40ad42e1909e0b8c17e80db0fea0a0c17042fd85fa213a17bc86d05ed0b8e42782e305fb000c44942e3858e1f6442780db15ce1fd206dc2e30fb2036c4278023078e0b8444942e382160b8a170c2e106f10bde49a882e85db000c42742e3878e24cc274837681c70eec64e89331062038a170c8fb09d10b6e64e83bb11f6233c071c4e91411036e1dc8977126a315400f40c38d9a116403d83c9074a24743ca4033904e00cc3fd402d8a02167c359865b0ae61cec57b81a101861b5c01680db01c50b6608983c512ca04341bf42d38f7a04a43f742d193122182163c557058733245f3422d8b1a3332052c0a5068d081607c81e50a2a1c8c2bd82dc82ef1b6c3a8409d8bc2195c4ee88af044e114c04e873d0e6e1c8448386790cf613941a1406789be081426f8a01067e019c33f40c5818a08b43ec40c58d7e031417187d0818b031400582c30f7a0ec400a87c306d60f8c4c2849b004a1e0c3e3857f186a04cc043883f02ee05ec0bc82af056e230444a80fd03da065a161c985045a1f6435f840e845b031400580150f860f8c4c2849b004a1e0c3e38641164e2cbc0c38d3d06722272062c985025a1f6406282c2825b19341df86bf06b205f438c40c5818a04b43e540c5804a00543e180c5002a1f0c0fbc3e3174611642f586b504b20bda096c0150f8604b40aacba3010504b6230866f050e18aa036c3c50015005601287830f8e08bc3e2812d0fa200543ec806d02aa07dc5938b2f0c620f2c3c88187017208ae44586ea83ef00543ec802500da1e0c3e38b27165e195c581822702b607dc53d822d0cfa190c19c8a9c82b724ac0054155845e0b6a036c22f0f8a1bec036407386662f5a036c12d0fa200543ec802515fa08bc3e283bb0f061f1c49b88f501de00fc57b81eb04562c9c5978a81112a1e2405c80e700e50056096822f0f8a005437d83bb0f8a1afc03688f50f3e0b4c0cd815b06b2192c4ac898480db1afc48b8637058e1aba00ac22f0f8a1afc09687d1004a0d7441187bd0afe0554006841307961e4403680cd0d6e1f2c2b280150b36168452180170fa608ec510853e82ab08bc1dd87c4825b0b44005822f0f8a33940aa82d90c8204b216cccbf0fb105560aa84c50fb1055631b812d85a2002c0aa87bf06660094122850d045e017c3de82d915fa219c56582d50cf61a5c27284610f061f1c32d828905c21f4c35b81e302590b6611787c505b21f6435f82e399ca0b4a16cc7cb02aa1efc01284df05a2002c16ac64110bd0b4611787c5077623d454083f080db1afc1ed806c840b215c36d8be10e91055611787c5077608bc3e2828711ea23ec49d402585b20b5401287c50776055449b837b0eaa00fc11587b5040a085c3cc8791082508ae3df87d90016095c264866704fa0e5c1e586b50ca20f0a0aac7c305b200943e283bb05aa1f640aa87d119921a3c4c286af05761934084800b05f624ea0aac2d9004a1f141dd81550fa60b8c16886af0c6e17ac5bf89af122e0964328822b0f950b8e01282db847624dc3e24155804a13fc16d815501de244c2f7836b0d390b6e27f82d50fb20b6401287c507761e0c3e38afd1a4a254c16886af0c6e1eac48b844d0bf905560aa87c485b31b0401287c485af08bc3e241db89e60a940ed42d58d7a00943e282d105a70eec45b42d18b1a2612165c2a50c2908be0028025045e0f4c16582d10f7a165408b897d08061f4c0eb8a050e950b461e98b6f00490b2e01283c705061ef2117c3ab000a0ebc4eb87bc804b0014664898507a61ad432880250c921a9c32687c90d3e12dc3ec800b07e205141e78aa5114612f44f587c2804b00141e986b50ca21adc2cd89851992009400583ad059608bc3ec42cb8d7a13bc34885db0642343a012c005130a33241e286af004a1ef41d782cb0d7a1f62012ccc9078a1abc08b8093004a256a165c3d318760b0e49587be8573091449142ad92c2002a154c92900150a6e32487d4850707bc1d58cc684eb15546648c7084e30de416f837a84df19fc17e867884db197c1588634837f2c0c32b84df09ca136c2d085a50de6179c54e8b3b0b09019e22b88570e6a019c25084fc836f16941f581af036e2ce40df426998a61b02133c01d0026006c214426391522252127c58d0b1e1faa116ca7b0cf107de2f3865283c7168c65d41d58c7e18e426f806908de17c454c8673192a1aca099c36b07c60e82003c1330ed61bf42f4825d000e2c6a0dec5e904ba30a2093c127154506ee3ce800a832b0a0c2a1419386b2002a0c6c0c319122bfa0c1c749044a1b620a4c3bb042a1842096c6b10caa196c32b8531128e11542c0857912a101061438935008103861df800a819f1784219843911a900661fc8b230031010647d8041031a1da200cc0e10d82033c3ef818f0fde0f8c1b587e30f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x2abc2da87e1015a1abc35e81b1961a1fd20a7c0190fda0b1405a87e1029e03bc00c87ed02261ef44ce87e70fd60afc685414f955e00643f680ad06fe08ec491842b016a14a2056c0190fda02b45578366815b02b43ed8b650fc10356089810902321ccc1f840ad8fc206c43fa83d501aa1f7c31882790c42073c4af80ac81ab00643f683cd016a01041d5814f0226035429287850fdd053e1e6836b0716047400c87ed0f7a0b4c21687e70806075c0a781f50d7a0eda0d8c7e100321fb402083ab155e0cdc47f87df0c620f2c20040cd879201ec1d286cd0f2902f632288c08033143400c8003164500660d889870fc200643fa822703ee1f7c0c787ef0d7e1f8c3c380590bd6047412c80cd171e09141e882610f7a0a3420d8321052e015c0b4817101de154c05e428d87c6075c10a8b2f030e2dfc2658a870e81098612283e10242077c64c88b8819b1afc3ed897907aa0d7462f82ab1942104c066807f038a086c0ed42278d7e0bdc0c9823702fa1faa0fbc9870fc200643fa86bf040206c4286837b018228cc11380e70c4100664c380190fc102f64d387e6803302f400c87db0a1a1fac3848255048a29d43f382610fbe063c0fb87ee84c31b0449b848506b228ca05ec261051a2cbc59387e30f0e1bec016888b017900b62bb802c817b1f7c3c386eb017202f43c88b8a851b06c43f1878707c60dac0c787ef04c20c4c1c5890b15e2061c5b4811d0b36019c30e87e6836306c44c387e0836306c43fa86bf07f20a343ed835d07262c8c3578413072a1faa1c9c1b10fea19243f5428d83621fd435f850d17461f7c0608287044f1afc1fc8b23126e23d41008392801317845e287ab165a1ffc1b8825d047e140449e84a5152a00240dfc64709261dc20d8c5e10fc61e1c0d886c10cae089c00c87db173206fc0de8bc50da2241c42d41b18362098600c87da836306c426187de836306c43f386fb156506c623081b10f7a132407081bb10060fb4178841283631f8c3c38a6113ba06f413086571932178455286b317320f9c36c86d10e7a1b5c229833f00c6169c33d889f052d04b632b8a61037e089c130867d10b60cfc14686390c7e2a940d8889481830f040648987018204b41b1c7c5060f01b41568cf506f504b606083c1055204b40628a1b0e5e0c1a060c0c1078203244c382a902960f0c096801d0026006c3858ac506c628ca1e1c575125a348c41e87e1138a03e40f48c9910822d1454d81531396325c2e08879023a001c424859b0c39030611b806d078203244c382a907861fec3ea80c102f90f0e09683be87830aa42c887d5077b23dc1de80c4877f056c58843bd999202d40f48591003a004c00d84290faa15d42e088e911ea166c666851d0a790ede2a483cf0bbe10ac66e43a7824603c40a943a38a421e9422484ef0b122f442ef43a18a460e621cac47b095d0e4e1ac8bc6871f1e0c3c98797009e1e2a06ec0dd0dd90e3606d880e870b00741c240f58a0603d428a43898e560e24022841d0852044c085877d0ed20e343bb855313621e041c78431059d0e3e2bf80ef02961c5c21f85150a061cec439438d82261df4077810b19fa1da2067c43f019d0e26036837a81f710fc07d893c870f046410e8376870b006c00987330f110e0e08983f086df01b44968b7a85c312dc25d852085b3143400f42c1883628f418782e080170b64005412d825a002a0a2c2c10289017e160805e82fb05f400543678f6e002a1b2c95d00150d8e1de800a86c30edc00540ff81fe002a184c30900150d6e540800a86170c2c0054359858223221abc38500150246048800a86ab1b1400543538972002a1a5ca0b00150d1e160836686871ed400543079762002a181c9ad00150bfe3cc800a85ef1c6400542f58582214a15ec2c105790b3e167800a85e7259400542eb85d6002a178c34b00150ba6174800a85df0b0432742ed86a6002a12bc2c104ad0256160809485c70b041b142e185820d9216dc2f30015024e049800a84ab1934005425185e2002a121c2f5001508de325800a843b095400540c186aa002a011c2510015007e449801f07760bb200fc8930182008c3ec80db101e007c00583d106f6036c40788690f7203bc0858831170207ac57b87f5044a23042bf8a8a803f24cc07f8a81003d030601187d905fa05241dd86c1042a106c18780c105c5053631585ec8183036c35286e70e0613c41b2408f974620ea011c0db101e224c0478023109e0eec0a588690f721b9c5d185e1193220ec5cc893711ea090c11d80ef0b1600fc10e85f5018230141128637029a1b44384849f0dad023e06d880f112621a43dc808f107632641b588790bd60f8c02c806304b21c7c4f4811d0e6a226422b8a5510ee20e430e85ff02d5077e0318b28811f008c427814b126e23d411d80ef011e077c11986670eca0fb44d3887708b222120efc03f01b6095a047c023109e0eec47a80ef126e00fc11d80db101e1ee41608a81180a087406b80e7170224f43fa839b073210e45ac8791046e34dc1ab82ef011e1b9a0a6cb95064609840a681de81b7036c16d82e081c70dac1ef838905fe0e8206dc2f70fb2224c07182e101b621dc18383c906060bdc3ec836b07c6184c22c89e911310b8e4c186ae81b7036c3fa80f90866310c28d86370aea1b0448a40e385c60c0c1f1889301b6) (ReplayFast.packedGroup 6 0x10fc21c823516b203d404ac3d11181017e08481190eed00e61b9837101ee1b4201bc2791209002615982b71181000e35e803700120a6c001850d19921f5435784ef075602fc19080e303ae03440828137028e066401c83570812017a01cc0d10d5e086405881c1007214a40768447084e0aa415e82e3049a09cc11c40398a3e13041758039012906662ea8525038e066209bc03705360b1c0014105817e038c068878d00120e5c1cc827f09f1038e05f803705361af40018cc90faa13bc00485df0bb615242cd85b3016202a4071868b07aa0b8c15440e38ca21aca05fc0090d7a00dc14d80030faa13bc34a83d519921a4424580bf004a117422f86af07561a3c06083c7027a006408281d7026e06b40a3819f01c5051e0e1860d0882051a0d6c3ab073e04744738bb3108104de0e2895e820b1af401b829b0006332435783c7003200243ea84ef0d2a0f5409e80c10d22122c05f802508be0eac2ef85db0a9206b42d981d1073e038e4738137109102fe2ab82d0800700dc00486bd0faa24b427780c90006038c01280bf0d2a1a44328845f091626242ed84f10b3602dc0e8839b104e0f8c35d40bf806e1f5449686bd0192000c07180250d5e0f1c00c80c109de126c00481050ff60ffc0fd848b061e0c34345816b054a1e5c41e88410866116c4ca88270eea0f8c1b5893d0c7a02fa0fdc98909e20b8a082c4ef19020d7c1a78095020a13042ad844a81c71af435783c7003200dc06083ab09de002407c8203108210cc10583d50d2a038c3d7886303f5082e1ff893c81c710cc01b801901f2052c3cb883d0d7a030400480d1043202c40e182e30c420a1c413893d0492090407185ca84071af401b80c109de0024152868b0d2a122c082854f03f60b8c05480d111b507ee01b884900121af410181ad03f5080e3c681fb8c6204de2a08826820b13bc3bd886080a3163c00c857518120092004c0510d1e1af4060805109e600dc33780c9000620f43cb8a770faa24b418886af0c4a2c8c09e83ff001200942ad88610baa080c10985b30f362e8c4134009922e18f40f08008817b1e5c41e85e1124617cc124833080a300dc3ea86490d7a02f406484ef06220cb449686af01820f1c082869100a202ac05881fb108a152409b41fb806e1af41d185570432236a082c2a3053e0af41be8239127102f635e80370faa19242778311065a24b435780170a1a000c42080c1078e02f429681051902112c2608095068a13c2082c561026d02f632486bd125a1abc59183c701821e5c41e84ef109202f409b81050bb616bc29c87af0d22014423d831b073e209c1b5820a820b1af449686af078e0c442e481fb0386041209bc4ef0c9224b435e88610baa071c082c7af121e086205ec849020a154409b88610a862af43d840098bc2219c07d8009173202f2105c5e11566092434e80810a020cc401541f7887210fc44741e78bc618f42fa41e181f22d6201bc03703c20eec38440bf81fa02fa0f0c013003a078414386bd0776030412b837883c300dc35e83bb0d5e1c242c78cc90026006c588835d04960dec10a811a83b70f8c1b58133056e02fa01bc649002607840f3803716220f541ae824b03b6253410b807f04ed00de0f080250c92004c00e801b03ce07c45688045083a08dc31b86bd048a1dcc0fb87a7135e097c6138037199907de00e801319921f5c2aa854904ea309c66680ef00d2283a0f8c6490026007400d8429046e1a8412b893683cf18dc37d891683c308543248013003a006c21486bd02920eec3cf841b15a21a04344830f06ba2c441408ba3015d06ce66485570931060635f883b04d222620b6c8271066060441d4117822e006209ec16d031e04f440381b303ce0b0c0f041e7831e06cc09e88070aae078657387be83670a0c0c7c3c7003105b61dd87fa827b0eec09e4103820600aa0a7c0ef0216268c00c414181de042c4e5857f003104f64c387fa81b30954588407780ee1a4a066c20b003102ce059816c818f09ec05340ad85da038420d40718aa60332020c0ef022e265c0f38018806b083c00cc0190fda00d40208b6706cd010601a83bb00e21fd400c87ed0f0e01043ed815f0dde0bec264807305aa09643ef865109be0dec0b587e713b61164564408d807e095a038c03507f22c8c01a86bf00321fb43f580b507f5010600c80410fd900d606c86b7015a04f43318035011a075c3f0814f155a1fd435e80190b6a1fb424487e70fc6166c0d985d90bb615242ab84d50fde1ef40c7807108a2169c0f8842f0c1e031a09ec035011a075c3f0814f015a2ab43fa86bd003216d43f684890fce03642f086b90282166c3f785490bb103661e987e0811b1f8404684090fc20bd40a7408d8fc2053c056808d198d00d63f0814f015a178400c87e30f0e00d406c87bd03ea07dc09e85f5005e09040f0808d064a0cd41ee86eb0dba1b2c517815883c31e1c00c87e1015a053c06c87bd03ee1f6c0fa87ed08120eac020413d8fc203643de81f5029e02b401a80190c8a0784164813d124507860a7863d0c8a1f843f1872d03c21b220fbc1f5006a17841228acb065e0ae446f81df0c8a0b24398889a81b302b43f0814f003200d43f387ed01b22d943ed40d98226156414c807b183603620d8c5f50be6092412086c6829f1f84056814f046e06c20a7c14f0032)) (q (ReplayFast.packedGroup 6 0xb9c172811d05f2092a09dc07b0aa605cc0b88cf502761fa20dac07b01b6044c14c8559183629dc0da422784ca08c20dac1b5043d014e24380530901086636e86fe842f24cc39541a18866137c0d089f508d2019422b88570e6e241c13741af835e168c1a4421380da2fea107c4390c5d05be12280f9127a10e42bf89c503d2079457b81e709a5049655782ad047a0dea087c069024a055a007c00f021e05ba0fec26511810336066810b12e507d62c68c268127095404941f1842a0b040a441ef849e00d40fe41c7868620dc0e340c18d7e0302003c0070c3902ce10a855b016619d2052c8b9052a083c05241cb912a23040908c68838f104c20a82f11299067e10b8bd482ff04645044097839605fa01dc2db04a200ec04b418d8e7606320b3c1e911d104960348121024a04a41498167117622e2045c4d70115067603489f4833301a440b415d8a92084a02ac0550d5d0356144880880ab16443ea400b80160352020c8b30db61d245558cf90b8a215c300840c80170f4c02a8091001623bc036815d00820dea0aecb6f075e000c61d8876801705745b7809100162b9c117415d876605742008003066e0e32020c113008208ba0a7c06914562d7206ac11b0121015606a80548287045c44840f7816a045c50140d581ee02441fc814305ae1564089829900f6035429281d7033a306c1d5806d0d561ab410f899f036a036a0a1c3d303ea100c1d580d5926a23ec06a8c4f0e39046e0c780e3822e0dea02ac0e3045e02441fc80550b7216442948ae7022d03de347809081c7038c07b811b031e04f40f78c828237276c04840f7812233242dc819e81c702442ac811305e6174429286830e39030e550837e8163152c239814680fb099c0b5407987aa09e41534055870a2a2200dc433048a24f2008c3bb0021004e1bc88f506b200fc08d401181620a9435f80110026003c02a801b09da192460980e30d5e09d424584b5090201f41008281014d0156008801301620a9435f801b09da192407180550d15004600880b10d7e0a9400e84ed0c92038c11382750d2a1a2c1a8865100aa120403e8803082a0f2c35a40558ca202c435f82a500061164061401381621afc152800300aa01e400984ed0c92038c34586510187053c5da8083106901e605882a508b2004c2768ce9126d015602a80b10d7e0a942148427092e030c165861b091603dc140807906ba01c405b81430a8e074c0e3841681ef122c15280030d7e080435081f101c61abc3c8807d016e086424081ff0d0a105a061c05501620a9400186bf199a314c56282010d42157c23e848309ee01f202ac6bf016203dc2c882a500061a94133801b0026007407180a700aa0c6c0cc8c9b0502314c1ae8777085a030c0a141998d7e053e3c8819881ef0a9435785b90c92148413380550a961944666839d0d6502c635f80b10776000c13b8649184e099c00d8013003a1a943d180ef022e0e0c0f4899716220f541ae86a101ee32840a7841284ef1afc05883bb077a1aba045c6450b02022c21784aa84131acc6448c6b15050596104841a829f07141fb40b18d7e000c06480b1184e10cc0a786370a2e05942fe414f877609b43888a428163053c058427587aa26420a7c6bf0192000c35f864904e609b4337814f018a271407c81e909ba25d20a7c003029e23d2058c6bf077619241398003019209b413a820111ea20b4077808307aa02c213ac0c50aca03e40f489cb14ca21c2139c239046a1aba136c5750afe08e4357426987522cd435b40538aa6014a130c83d0f2e03440afc24503be32643208a750666057c16a87ff163a139c1b4874f1672274c368425f965e19041998b27005a2272115c5c10d86054a0f0cb2701f207840f28b45045501460a585cd0b8e014442484590a79093634780048487082c2f9421385c22ef20dec1bd0425024e0498242849713fc2638534847b0454083877e8437113c22c88b1109106160c2821a843f061410f4219830a16620d3c1850431046e0c2811a812f061404b417f830a05fa00cc1a70031068e0d1801883ff07fc00c419d833a006208ac1150031066e0cd8018841b083400c42098412006211cc3b90031041e08380188217042c00c40938126006211ac5970031089e35784b50036004c00e842684271a5c46a40878762021a017c5e1005d083e1f48b5e815334a465840438152010a105c41f0dbd080e2f3826c834314040d0406f805201ba0fdc63b0cc107464b7800483870f5413b41b586be08f20d6c11918fd03fe07080fe8197032c2594005800a211a0d4c9390f91067e2ab852a83330e841cb4091930e001202dc31704d50016002805b075e00641d5809117e6201a02dc3d300b62344002405b800a032402d83d30122201c450815a81230f4c0648199050e052c1e983f901920ebc00c80910cde0cf42ee858f036902461d78019075a0eac1e980c90f52016c56786b512fa2cbc0c38b4311be0c8419486db07f20bf411b88590f52052c0488303070a1c7424d830b01ae2a7411d86f10c5a1dcc5d341998802234419e805a828f152c152873908b212fc2cd811d0b86055c26a8a3681871564061413786022312082c1a9003103de1a8841309160c6405740ed8c7a3182071c4f719c50346001884e817f000c00f40b190020dac42887a100061afc2bf87170182) (ReplayFast.packedGroup 6 0x2655280038012002c0688003071a036c00f8cc907761b040a286e70d5e1a3c2a48557018a18dc3e481a910ee18ac44c845b10ce03bc0348627141e20ea001c0030013002400f850d071a0914005884f00321f640ef801d03d2010401c883b11ea03bc4678153023a19b201cc38d0fb221a4629810f006722641448876803b03b400f40198012002c42788f7003d002600480190066007401c80bb00f20044020c24503d217841a08c2f1776248c20f804080f331e42584039803a006401981e900160024002883d0f2e0ffc3fd8bbb03be0f446178039104e010403c88410332022c0a7832317260f2c54e86b880f307a46178bbb0f2e001423081471092059c1d3858100af082c013404187a2219c49186450e86082c5ae899904ba2ffa01cc797107a07a4629810f109219a40a38840803b00cc0048019008200440f48c2f0bc20d041ae814b07761afc64e801d06f60de406488cd035a042411d83cb0e56107459781e712fa022c01c401d8c4a0d741dd86bf003a328420984f7038a0612020c033029600240058019000a010441381ad04e21a8c02b863104f218a46338a5f0f5e257c1fa80790a5e02ac16f847100fd015e3cb883d03d217845978c2f00ae037442040578bc21e5c00281e908c2189402b88490b422ed42e183fd0ca213543458637036203c41b981790246141c07240578a96323413881ad02120dd43bf8c5b10190106005883d0012001400c803303d2314c4248057028e210404583b10081015e0f48c2f18a621243cb883d000a17840408057010621044a2808b012b0ec40ed408396c202c202bc1e9185e314c4248797107a001407781090232054c0ac877f0242015c11280bd00521b2c0418841118e019431e82031179020e21584610c4a152c24386c709aa229a040c5e10f2e20f41d5836b07c60164099869d107e048415b87470dda02f43a1843d0da500ce01980c500121afc47b80c880a723dc4034033806600240058019000a1e5c16b83ff0ff6044c0298081104e0a1442485a112fa0f2c1f383e507320e5c08e813904fe0f4424780b7041204ba040cc53109215342b5405382261e5c41e8053104e0a1442485a117e21acc48b88410cba19140c685751121014e6298849124615344814033801207440198043850e0eec64e891f10da23ec1c18111084e0ddc62985270a9a1bda019c00b050e00240e88019107a0b5c5fd83ab0d4606d4420808b0066010441385330c52058c310404192160dac0998b7f0b3e0c04490403381161e5c41e85e1128a076c4138bf10065002600480190afe2c3c0b7803c803b0d7435f809f08f6104a004c01d018a007400c804107761afc008820106f615fc07a85e1068206245a980ef0e2e2bdc21f80090ff2054404a40098afe03d42f0834103120ec4004813280830eec436835d0d7e32744998ca10826011420e84971006040c6138319099d00762868091107a006400e804102de1fea020c0190676007201ec0f903d215fc18f401d8a1a024400c857f05ae00745fd87fb031203d428c83d106f61e5c41e80ef19ea2bdc0c1401d8a1a024400c883d0f2e040c420857f0756007409e8ba1031203d428c83d11a6e00240c681af026616840a888270c32212200ec3ab0a1a024441e879702062104143801d0c4a01ec020803d1092314c314882680831434048883d0f2e040c420857f0bc22e840c48b99017a10ac21f8053001213540998ba5006500f603d80710aa604ec22c81c31836010c10f401d875614340488797107a15fc0778cf513462104312807b0132209c62983e3109204ec0eb8087032d006e09f872a8033006400d82390d7e032408b80b50d5e224415d401b8032004400c88f50bc2042c1a08189003208e44e080ef15ee2d3c08a81070d7e178411c891701f6079c31b86af04e609b40cd8c970a2a00743cf88c10d36002411387808033063c00c80e300090066005818f021600643b1803d06f603bc11e89350ff6006c42082a508f2189c6478848807b063c4e0837b122e1914077823d15ee08942f08797107a079c07d8b99118100660c7801904e2001200cc0190ff60ffc0ef883d193221e200cc0df18a621240c78797107a052c0408005022e02d407b8529108210ac01e8019020a07040eb822101720f8c4858b7f0bd6061c1828040810302041ea808283db242c36180588103063c0408b61031217843cb883d03ce03ec1f18b990bd6061c0fe40818312178406f8797107a03bc11e8af7044a0204124836b07c62e6402c800904d102060f380fb01022302085c10b032303140b4810b85ae063c08540ed822e23d206ecbf1011603b401cc3b10e861b5401c869d06021d1c06e889502f206420d7c57f17422f1407a88c081db197407641898afa1914107411193b604420b9c8950dd6246c5c8417192661d72080c4db020217120b2cb6705da05920b4c2390217042c1bd4111900e013c41941038afe040a067c07b08c21e5c2bf862f01ea10ac21c843f0c4621244e580ef17f60eac4dc80ef0afe06bc2fa8169114a34da037c461107a1e5c143806f02221f12037c5e10c8207a448b82410be622a406980cf036201bc0788158819f033c55f41118bc2190441e879702e2001408985590222149a0b8c6410afe245c11d82410c5e033c4df851482d3075c0f6818902d2))) (q (q (ReplayFast.packedGroup 6 0x137c33f83210cf2195401780d3177e007462980df133602f200cc0130032000c0a483cb00362a94007401b877624cc0008c9d10da125c20e80450366032c166401980061904000801307761aa402983bb0296010c16640138002118400580030c821fec009801900360014664801d004218c4310827904e20f2c0e786a316461ad41fa8651015605ac11181a70a7606e2010c0030002002c3fd80130c820064012801b000a0084413402f8132000a014c6eb0dae1b2c387826b195d00862a080e910910076001864108d5006e0018001001619043cb883d135e00ac621823b031e230a00cc797107a11845fd8b23005600142ab88f08027002c3cb883d000201ac00282710013000c00084df0c8219e432a826f01a6002c3cb883d1646022c60f8b2f153a2a8a000c0030c82006c00082450666002401282fb05222efc025815e80130024001800109920a1c00d800f800619bc1dd86c1029200741bc837b090a00e401f814d04ad0026000801b0016000c004802504c20bea004c00b00362104126800b0036000c00084c90f2e20f401488270012212412286410bea0f442fe80730d3210e4328865b001e0dec1bc8cf5046604d40b5400f87562c8c547848d098e29145f2400982c2260413e8cf48003006c000800f0012200409e87f90d1e1b04009848503dd0026000800f0036000c32083bb0d8200243aa8467004a1e4c4148bab01020f2c07c83b1014620fc5ac8517087e10e443d88c100ea2e62007c00100361b0400780c90d1e0104400400f8002006c1c080030cde003c40087fd0f160074012802f03da1504404400f8002006c36083bb0702000c3208c9d08ce0f2c01c8009004a2d4c694802f0bd601645938259024205ac00784290042313c2e58115076220fa007c3bb11ea0de407781070476099c5ac85f501f6126c69b400987761b040cf8c9d042a24cc436888713661caa000c01b001621040008827049a002c3fd80090c6218841e48279039e003c424813517ea02ba007c3c90c35002600587fb0006195c02e8ade8003002c420801b049a000c000801b004a002c3fd88410f2e20f4320802f0792086c054884914b604a437285ab0d6228641f4867b0672131a000c38100161fec420801b0ab601ec00080051992044c48c400180161fec5fd83e306d60eac420807b0036156c06683810f2e20f42868009079200dc424800f09fe252422780190f761eac61a8301010e2f940958a1702f621ec52281f7049203f40008030806f3204038401b803600dc00184c9050e016c027893711ea005401f80ef04ae19b43b2811d07960b5435b85bb02a5013e027809f000613244168793105220d405c82891065016e1dd809f050e016c49b88f511ee00fc12b823313021eb4446885d0171016e0278793105202e44ed8832809f000c19980b1008e012c14a40378036027c00184c9001620f43cb8841109202e414480048037016c001864100de006c40087f9126e23d411d8359007e1d741198037122e199c3b28459079607ca01bc7f911ea0eec03b81110282202200dc3bb0006190464e804f00fe020449b88f50476006c48b862101ce00da00dc93704a608ec64e89170c42187c00d4081993a0eec41988fb175205fc3c0407f800601fc02687930f4227740ba407f800619041dd8c9d009e0314040807f175624dc47a823b020e245c01b40818776327402780030c82031403f8bab126e23d411d8253020e245c30f872a80ff000c3208bbf005a034c0c48abf01f215fc34b85030a2e1cec2fa843f17ee090446080810c69013e027820680df016c00580030c8220f43cb88410ff6209c03782d701a601fc0028271164607a459780a3164e30bc131407f80061904069800b0f2e20f4016818900fe21242d081271a3d01fe0058841107a000c337852d08fe0f2c5b487430e6e114c4ee83c90c4209e409f8617157a0c741a3406f8c820a745fd8005164601bc067405b98a6002c001805b10021ff43c5809d1011016e04a80db0776314c64e808300b601fc446405b993a0eec02d87a90f42152c47d85d10089016e1dd89c100b5026632d832680b702640018641018a037c2fa80d30bca17ac593805a8107036c1dd80dd1382020a06ec04900960e4204ac0db01ba1ff43c5816900a6020c12481890129037606d83bb1266314c64e886d0e561ddc004807081b7314c0058003107a1e5c4208849013b02740f640cb8d821184001866f0c8210cc31785750a2e00ac0778239006a04140d180cb0bb6166c0e686b70fe628e205eca9d112a1adc2e18c1f0796075c11c841080d7000c26f86410cf2195416a80d3135e00b40c48433188609041248743118211bc37080f300d500a60018333048a1904377815f05aa0a5c2fe8b1d005102a62a7811e805f000c32086570bc2245c01788af0cf619e42f982410672127427388ab04321d341f580a88053303c01486e2813f000c26482450c821684359865b12fa027c2fa40b984be000a058c2450006020c37740a38006178c0fd409f81a61a5c29881e3098d02664d480028107000c3208bbf005a034c0c48afd1116294c05188bc81030ac415a891080ff23ec02f8d5080830eec64e88fb03561caa004c3e3001100e6001866f15d1007636083bb03e1004e36083bb090a004a00cc391026620fc29a82af0951) (ReplayFast.packedGroup 6 0x242c02c80f7022e14a42cd811d10ee10ac2a380690929006600080b505ee06440168019005618e431f800f00060754010890b16fe167c3ad8c92804302d40a1882c8033003c016800116ce0fe43b186e712162e8c5bf8b8f0936167c43e401581021fe2003c00f09be11b44fa8457085e2542001c00f0002143404880150006006441e80210afe03d4017802307020c1c16b89c503d203e40b388410b82054c00388488047003c010857f0a1a024400c8797107a0054001882718a6212401189c503d203e442086690455008e28680910032003c4138015000600842bf81b7005e03d43cb883d10e50086000850d0122006409240078b36169408e80068033005400080c105b10056000850d0032008400a8091004500860ad87fc802b008400c8015001e0094024804d01421e2c6868d1f13ba187c0d087a0804b005400780350afe07a43e788a9004900d600c802d800224dc47a8107086100960078b2f164e00b400c850d012200044658af3112900865a9800102b6003c5978019002a1fe46298c4b101206840f68800803314340488021107a1e5c00c4021802a008400c8bd315b5008637d8d148033003c00a812d005a32645938b2f003200844458025047e227c28180f306e611dc3dd81eb05b9008638686eb00c60cfc5364019801e2cbc0168015193217ac02c812104b6003c45c86d1120e11da00ac001002a006464587be803300540008354802b006400a850d012200041838019004200d402680471a1a295403b87a0806b003c5978b27005e15fc3e78b0f01ea00b437580258392222a00cc0190a1a0244012804900960e441c740258032003c010857f0f9e2c3c2868091000200b45938b2f11961bac579889d0c7e13f200cc019004a031200cc00f004200bc2bf87cf161e03d4337850d01221e5c0b6802d00310096012802b8092012c1c88792804b003c010857f161e000407080ff055a24cc3c08037071100666298019036e0d3448840218a1a0244000819106c5006600c823f11161be200cc25b06da04c2009ca8d04e61b9a007c001001e006400980910249006600780350002093c01e400f8032004c00786c10191003e00980bf001e009407c803f169e326400c802101ea062c57a80390002038436081c7094e1c2456240218032000407085750076160c2bd802b08c2003c01280f9007e2d3c0f28adb19320082015c00f004a03e401f8b4f03ca2b6c64c80190002010c2198069134e26846218b0b08de128411f802b0a062b52021c1f5008500ae007802501f200fc5a78adb1932006400085750af6010c4d3802b047e227a021c0e1051612b201fc019000200fc2c683be807f0384256815b01b100ee31b84ac8073079456d8029034a294c31c87fe80431ffc0108bf70cf219ec273832b02ed003e0078019000203fc070803b007200fc2ad80ff01c208543608149055a00f420d8343016624cc17f80ef0f022e8c0e784bf139608b201fc001003208542ba803d81c21b04256841b05d20b3a01dc4330d5218dc01d851b0a2603bc5b0850e807715d42564039855a085a007c019000203fc0708215055a003c0b840378a3210cc01580f5010a18fc013823f0051006600c8013012200c60008306805f03f45c0402991821b2c5b48af3067e225a00cc0130122000400c802382b61fea00cc2d70026001404880d100020dbc07c8c99003215d428a851b15ea24c43cb883d08c206f402840198026024400c80d0804303e40ec80eb13a62da4460401985ae001407c81e5193202443cb883d03f2075c0f08b27168a21e40ac8153047e0a3c2118af30409004e00c800b01a219bc0098287004215242aa8849108218ac4ef85550a92116c0098287097a2ad405340218032002c0008cc90a4a046408482ad0efd007632b89170112298200dc36106b60e0a00cc00101c200643608cc918890066000801b0d1e006200dc0e10d82071a00cc66f00260a1c315800101c21b0466486af02aa129a009c00d0026002c3fd4013801a000407086c119920364357400f8d8202b2006c00102b5000e1c68001001e001440382f70d7e00442ba8003001a005c2b28013111a314c474883303ae06ea009c1950a79003600286bf00020bdc2ba823701c202442ae83650ca213542e28b7f03ae003441940038326000a007c38d0122000400780c10ff5003e000892f071a003c00980010181004e000892f05ae01b4011803d01262a22007c2130007038411b8002801308d4114400385ee1afc0be8165069602b4108831500750006001800100260a1c122880b0992002404d800f0049002600080030026091453a866f08c20a1c31584c91016002c3cb82d7000a1bbc089882706fa0dec0048285021a116c31340138026000423080030cde19041dd80190d82007400d862b0d52201c6648b110d5e05140ae81a9097a116c063866a80371b041dd8001000619043378c9d0d52032466486af03520bba00cc0190026000423080030cde190426f801d177e034c01786790ca22cac00d862b004200a43fc893711ea17b404640298f7e2cac62980df10ae00a4030846c804319042f282410be9006e001864100020eec3548c9d09be19e4328801d0042010c00d808111ea09e449c807c8043000c320800107761aa400e81d10036020449b88f50542188200dc0030c82)) (q (ReplayFast.packedGroup 5 0x1c00180050002038407f82ad19e10026003803111ee001e00780090006000400380050f521f440f4893711ea056c06082ad04760874077880711261df45dd80d71332040457e8c2f00ad001e003800f0002003403680110cde17742d480548023003c16b800903d200040ad87fb185e2eec036884f00260044230899900d2005c077815706fe030c08e823b0ac6151c0a781d30b6100462f0800f001207a44208015003200442c0843b0be500660018001037e090a00ac00f0cba297c5da8849057e2a22009c001001e056c3fd806d05ae00240f48013133201a4077815705e60dfc08e823b043a053c3bf80971281004e007800903d221040a3884902ce15d45da8651151222442fb8938801b0004070800f001a00240f48003167e30bc0098bbb126e23d4060835b11f608ec10e80ef1272233c0808afd133204b41058c27004e0a241d3877680270004184400d81c2006a003c00f0012000c00380050f521f4441981e90176224c06f88a9185e00344038bbb069a007432a86390cf211dc26f8172800f0004003806d055a23ec1c3877e8023003c00481e9185e00040df89bb0849001e062800f0026000400481e9167e001c09680c1011d001e007800903d230bc59f8011003201a400f883b03ba075426f8015000d007e004800f133203c40f48c2f167e2eec00f88a903aa1ffc014401f801e037c629800903d201a40ab811d133203c459f8bbb000222640528c6b13e2280200cc00f001207a46178b3f1776000c00c883b105a22a414488350b422ed41d385c30caa34dc4608671041608fc2fd4019801e00240f48c2f167e2eec0018c5301be00641a688a9003a18e423b8172803b22540e5825b0ae10066019800e802b195433c4013923e003c004800303d22cfc00a80df0026003403c80188027003c001801518a600240f48c2f00220e34454801d09be004a00ec00f003a0354400401d800203840078353126a0104144805e8033312c1c64013802619e45fb86550031004e0078c530c72001c0328a528013000c004811b00090026001800901da2162004c1910006003c00080ed0f5200b4009812d1126002417b4013832200b400180ed0026052c00e800903f100760ff820d0f22249405b4019981e001a009c003005a004c4198003001e314c446819101be1ea405d801f025a0d3448583e303da167c5b4806710dd004e0c8802d001e00ac59780190ffe02d400083f900262c9c00e84770dd61c941da80211212045c294824705e610ac365819d01ae20b422287a28043003c597890b07c60dac02c859f024204da009c001016a0bdc0c8802d16ce0fe43b180130302) (ReplayFast.packedGroup 0 0xb000a000441e800310b203841b088fb02320d6c20e40058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292840 : (runProg 6 (evenMask 217) (s2292840,get4 s2292840 0) p2292840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h28 h29 h44 h50 h52 h58 h59 h60 h63 h64 h90 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2292840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3987,(R u1 Z3 1),(R u1 Z3 1)⟩,Z790,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2606⟩,⟨⟨Z190,Z4118,Z190,Z190⟩,Z964,Z1867,Z2889⟩,⟨(R Z464 u26 26),(R u7 Z1145 7),(R u57 Z2070 57),Z3443⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z1341,Z2344,Z3868⟩⟩,⟨⟨⟨Z35,Z4010,Z35,Z35⟩,Z809,(R u37 (R u1 Z1672 1) 37),Z2680⟩,⟨(R u7 Z311 7),Z1008,(R u37 Z1908 37),(R u126 (R u125 Z3187 125) 126)⟩,⟨Z496,Z1182,(R (R Z2164 u105 105) u122 122),Z3551⟩,⟨Z699,(R (R (R u29 Z1469 29) u61 61) u157 157),(R u63 Z2388 63),Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4067,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u50 Z871 50),Z1734,(R u50 Z2766 50)⟩,⟨(R u7 Z342 7),Z1076,Z1957,(R u126 Z3306 126)⟩,⟨Z538,Z1202,(R (R Z2219 u105 105) u123 123),Z3663⟩,⟨(R u71 Z733 71),(R u126 Z1542 126),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3941⟩⟩,⟨⟨⟨Z156,Z4089,Z156,Z156⟩,Z924,Z1818,(R u63 Z2821 63)⟩,⟨(R u1 Z401 1),(R Z1099 u150 150),Z2029,Z3353⟩,⟨Z579,Z1228,(R Z2273 u124 124),Z3746⟩,⟨Z765,(R u29 Z1565 29),(R u57 (R u50 Z2490 50) 57),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,Z796,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z264,Z4124,Z264,Z264⟩,Z971,(R u37 Z1874 37),Z2898⟩,⟨(R u90 Z476 90),(R Z1151 u151 151),(R u57 Z2083 57),Z3469⟩,⟨Z663,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2366,Z3898⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),(R (R Z2697 u114 114) u124 124)⟩,⟨(R u71 Z320 71),(R Z1020 u92 92),(R u37 Z1913 37),(R u126 (R u125 Z3194 125) 126)⟩,⟨Z503,Z1187,(R (R Z2168 u105 105) u122 122),Z3602⟩,⟨Z704,(R (R (R u29 Z1473 29) u61 61) u157 157),(R u63 Z2398 63),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u50 Z883 50),(R Z1761 u114 114),(R u126 Z2793 126)⟩,⟨(R u71 Z363 71),Z1080,(R u37 (R u7 Z1973 7) 37),Z3318⟩,⟨Z545,Z1209,Z2250,Z3670⟩,⟨(R u71 Z742 71),(R u126 Z1546 126),Z2468,Z3947⟩⟩,⟨⟨⟨Z161,Z4095,Z161,Z161⟩,Z938,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2853 u117 117) u127 127)⟩,⟨(R u65 Z418 65),Z1115,Z2034,Z3382⟩,⟨(R Z593 u92 92),Z1233,(R u37 Z2281 37),Z3755⟩,⟨Z771,(R u63 Z1571 63),(R u57 Z2503 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,Z801,(R Z1653 u92 92),Z2627⟩,⟨⟨Z290,Z4135,Z290,Z290⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1885 37),Z2909⟩,⟨Z481,(R u71 Z1165 71),Z2135,Z3503⟩,⟨(R Z673 u142 142),(R (R Z1367 u59 59) u155 155),(R u126 Z2372 126),Z3902⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4040,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z833 u145 145),Z1725,(R u37 Z2712 37)⟩,⟨(R u71 Z330 71),Z1027,(R u101 Z1934 101),(R u63 Z3231 63)⟩,⟨Z515,Z1194,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3635⟩,⟨(R u7 Z713 7),(R u29 Z1508 29),(R (R Z2432 u109 109) u127 127),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u90 Z901 90),Z1773,Z2806⟩,⟨(R u71 Z368 71),Z1087,(R u101 (R u71 Z1999 71) 101),Z3322⟩,⟨Z557,Z1217,Z2256,Z3696⟩,⟨(R u71 Z749 71),(R u29 Z1556 29),Z2479,Z3951⟩⟩,⟨⟨⟨Z181,Z4106,Z181,Z181⟩,Z945,Z1846,Z2862⟩,⟨Z441,Z1124,Z2052,Z3388⟩,⟨(R Z597 u92 92),(R u57 (R u29 Z1253 29) 57),(R u37 Z2294 37),Z3816⟩,⟨Z775,(R (R Z1601 u93 93) u127 127),(R u50 Z2560 50),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z805,(R Z1657 u92 92),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z298 u69 69),Z4143,(R Z298 u69 69),(R Z298 u69 69)⟩,Z997,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u57 Z2927 57)⟩,⟨(R u90 Z486 90),(R u71 Z1172 71),(R (R Z2142 u58 58) u170 170),Z3524⟩,⟨Z690,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2377 u109 109),Z3910⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4045,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z859 u89 89) u113 113),(R u50 Z1729 50),(R u50 Z2754 50)⟩,⟨Z334,(R Z1046 u5 5),(R u101 Z1938 101),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨Z525,Z1198,Z2203,Z3647⟩,⟨(R u7 Z722 7),(R u90 Z1538 90),Z2439,Z3931⟩⟩,⟨⟨⟨Z152,Z4085,Z152,Z152⟩,Z917,Z1799,Z2813⟩,⟨(R u1 Z389 1),Z1094,Z2023,Z3327⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1223,Z2264,Z3706⟩,⟨Z759,(R u63 Z1560 63),Z2484,Z3956⟩⟩,⟨⟨⟨Z186,Z4114,Z186,Z186⟩,Z952,Z1852,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z453,(R u7 Z1132 7),Z2057,Z3424⟩,⟨(R u29 Z605 29),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2333,Z3824⟩,⟨Z779,Z1606,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3988,(R u1 Z5 1),(R u1 Z5 1)⟩,Z791,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2607⟩,⟨⟨Z247,Z4119,Z247,Z247⟩,Z966,Z1868,Z2890⟩,⟨(R u90 Z469 90),(R u7 Z1146 7),(R u57 Z2074 57),Z3445⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1352,Z2347,Z3895⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4012,(R u1 Z36 1),(R u1 Z36 1)⟩,Z810,(R u37 (R u1 Z1677 1) 37),Z2683⟩,⟨(R u7 Z314 7),Z1009,(R u37 Z1910 37),(R u126 (R u125 Z3188 125) 126)⟩,⟨Z497,Z1183,(R Z2165 u105 105),Z3598⟩,⟨Z701,(R (R (R u29 Z1470 29) u61 61) u157 157),Z2389,Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,Z876,Z1749,Z2769⟩,⟨(R u7 Z343 7),Z1077,Z1958,Z3310⟩,⟨Z540,Z1203,(R (R Z2220 u105 105) u123 123),Z3665⟩,⟨(R u71 Z736 71),(R u90 Z1543 90),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3943⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,Z926,Z1819,(R u63 Z2824 63)⟩,⟨(R u1 Z402 1),(R Z1100 u150 150),Z2030,Z3359⟩,⟨Z581,Z1229,(R Z2274 u124 124),Z3752⟩,⟨Z768,(R u63 (R u29 Z1566 29) 63),(R u57 (R u50 Z2493 50) 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z797,Z1642,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z267,Z4125,Z267,Z267⟩,Z973,(R u37 Z1876 37),Z2906⟩,⟨(R u90 Z478 90),(R u71 Z1158 71),Z2086,Z3472⟩,⟨Z664,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u126 Z2367 126),Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4037,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),Z1712,(R (R Z2699 u114 114) u124 124)⟩,⟨(R u71 Z321 71),(R Z1021 u92 92),(R Z1931 u166 166),(R u126 Z3200 126)⟩,⟨Z509,Z1189,(R Z2169 u122 122),Z3613⟩,⟨Z705,Z1500,(R u63 Z2401 63),Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4072,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z891,(R Z1762 u114 114),(R u126 Z2794 126)⟩,⟨(R u71 Z364 71),Z1081,(R u37 (R u7 Z1974 7) 37),Z3319⟩,⟨Z546,Z1210,Z2251,Z3689⟩,⟨(R u71 Z745 71),Z1553,Z2469,Z3948⟩⟩,⟨⟨⟨Z162,Z4096,Z162,Z162⟩,Z940,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2856 u117 117) u127 127)⟩,⟨(R u65 Z424 65),Z1116,Z2035,Z3384⟩,⟨Z594,(R u57 (R u29 Z1248 29) 57),(R u37 Z2285 37),Z3756⟩,⟨Z772,(R u63 Z1572 63),(R u57 Z2506 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,Z802,(R Z1654 u92 92),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z293,Z4136,Z293,Z293⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),Z2910⟩,⟨(R u90 Z482 90),(R u71 Z1167 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3505⟩,⟨(R Z675 u142 142),Z1384,Z2373,Z3905⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),(R u50 Z1726 50),(R u37 Z2716 37)⟩,⟨(R u71 Z331 71),(R u29 Z1028 29),(R u101 Z1935 101),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z519,Z1195,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3639⟩,⟨(R u7 Z714 7),Z1514,(R (R Z2434 u109 109) u127 127),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u90 Z904 90),Z1787,Z2807⟩,⟨(R u71 Z369 71),Z1089,(R u101 (R u71 Z2000 71) 101),Z3323⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1219,Z2258,Z3701⟩,⟨(R u71 Z751 71),(R u63 (R u29 Z1557 29) 63),Z2480,Z3952⟩⟩,⟨⟨⟨Z182,Z4107,Z182,Z182⟩,Z947,Z1848,Z2863⟩,⟨Z444,Z1126,Z2054,Z3390⟩,⟨(R Z598 u92 92),(R u57 (R u29 Z1254 29) 57),(R (R Z2299 u61 61) u173 173),Z3820⟩,⟨Z776,(R (R Z1602 u93 93) u127 127),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,Z806,(R Z1658 u92 92),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z304 7),Z4148,(R u7 Z304 7),(R u7 Z304 7)⟩,Z999,Z1905,(R u57 Z2928 57)⟩,⟨Z488,(R u71 Z1174 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3545⟩,⟨Z691,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2382,Z3912⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,Z864,Z1730,Z2757⟩,⟨(R u7 Z339 7),Z1050,(R u101 Z1939 101),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨Z526,Z1199,Z2205,Z3649⟩,⟨(R u7 Z723 7),(R u126 (R u90 Z1539 90) 126),Z2444,Z3932⟩⟩,⟨⟨⟨Z153,Z4086,Z153,Z153⟩,Z919,Z1813,(R u63 Z2815 63)⟩,⟨(R u1 Z392 1),Z1095,Z2025,Z3328⟩,⟨Z573,Z1225,Z2267,Z3742⟩,⟨Z761,(R u63 Z1562 63),Z2485,Z3960⟩⟩,⟨⟨⟨Z187,Z4115,Z187,Z187⟩,Z956,Z1863,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z455,(R u7 Z1135 7),Z2060,Z3425⟩,⟨(R u29 Z609 29),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2336,Z3825⟩,⟨Z780,Z1609,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3989,(R u1 Z6 1),(R u1 Z6 1)⟩,Z794,(R (R Z1630 u64 64) u160 160),Z2613⟩,⟨⟨Z258,Z4122,Z258,Z258⟩,Z969,Z1869,Z2895⟩,⟨Z470,(R u7 Z1148 7),(R u57 Z2076 57),Z3446⟩,⟨Z652,Z1355,(R Z2353 u62 62),Z3896⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4013,(R u1 Z37 1),(R u1 Z37 1)⟩,Z811,(R u37 (R u1 Z1678 1) 37),Z2692⟩,⟨(R u7 (R Z317 u5 5) 7),(R Z1017 u92 92),(R u37 Z1911 37),(R u126 (R u125 Z3192 125) 126)⟩,⟨Z499,Z1184,(R (R Z2166 u105 105) u122 122),Z3599⟩,⟨Z702,(R (R (R u29 Z1471 29) u61 61) u157 157),(R u63 Z2392 63),Z3918⟩⟩,⟨⟨⟨Z88,Z4069,Z88,Z88⟩,(R u50 Z877 50),Z1753,(R u50 Z2772 50)⟩,⟨(R u7 Z344 7),Z1078,(R u37 (R u7 Z1962 7) 37),(R (R Z3315 u124 124) u127 127)⟩,⟨Z541,Z1205,(R Z2221 u123 123),Z3666⟩,⟨(R u71 Z739 71),(R u126 (R u90 Z1544 90) 126),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3945⟩⟩,⟨⟨⟨Z159,Z4093,Z159,Z159⟩,Z932,Z1822,Z2829⟩,⟨(R Z410 u137 137),(R Z1101 u150 150),Z2031,Z3372⟩,⟨Z583,Z1231,(R Z2275 u124 124),Z3753⟩,⟨Z769,(R u63 (R u29 Z1568 29) 63),(R u57 (R u50 Z2497 50) 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,Z798,Z1646,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z269 u5 5),Z4132,(R Z269 u5 5),(R Z269 u5 5)⟩,Z976,(R u37 Z1882 37),Z2907⟩,⟨Z479,(R u71 Z1161 71),Z2117,Z3500⟩,⟨Z665,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u126 Z2369 126),Z3900⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4038,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z825 1),Z1723,(R u37 Z2703 37)⟩,⟨(R u71 Z327 71),(R Z1022 u92 92),(R u101 Z1932 101),(R u126 Z3204 126)⟩,⟨Z512,Z1191,Z2170,Z3632⟩,⟨(R u7 Z707 7),(R u29 Z1502 29),Z2404,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4074,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u90 Z892 90),(R Z1763 u114 114),(R u126 Z2799 126)⟩,⟨(R u71 Z365 71),Z1083,(R u101 (R u71 Z1988 71) 101),Z3320⟩,⟨Z547,Z1213,Z2253,Z3690⟩,⟨(R u71 Z746 71),(R u29 Z1554 29),Z2473,Z3949⟩⟩,⟨⟨⟨Z163,Z4104,Z163,Z163⟩,Z943,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2858 u117 117) u127 127)⟩,⟨(R (R Z436 u89 89) u105 105),Z1119,Z2049,Z3385⟩,⟨(R Z595 u92 92),(R u57 Z1250 57),(R u37 Z2287 37),Z3757⟩,⟨Z773,Z1584,(R u50 Z2547 50),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z803,(R Z1655 u92 92),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z294 u69 69),Z4140,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2911⟩,⟨(R u90 Z483 90),(R u71 Z1169 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3506⟩,⟨(R Z676 u142 142),(R (R Z1388 u89 89) u92 92),(R u126 Z2374 126),Z3906⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),Z1727,(R (R Z2722 u61 61) u181 181)⟩,⟨(R u71 Z332 71),Z1030,(R u101 Z1936 101),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z522,Z1196,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3644⟩,⟨(R u7 Z716 7),(R (R Z1526 u26 26) u62 62),Z2435,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u90 Z907 90),Z1788,(R u63 Z2808 63)⟩,⟨Z386,Z1091,Z2011,Z3324⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1221,Z2260,Z3703⟩,⟨Z754,Z1558,Z2482,Z3953⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,Z948,Z1849,Z2869⟩,⟨Z447,Z1128,Z2055,Z3417⟩,⟨Z599,(R u90 Z1331 90),Z2329,Z3821⟩,⟨Z777,(R (R Z1603 u93 93) u127 127),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4008,(R u65 Z33 65),(R u65 Z33 65)⟩,Z807,Z1659,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z305 7),Z4149,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1000,(R u37 Z1906 37),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z493,(R u71 Z1175 71),Z2156,Z3548⟩,⟨Z694,(R (R Z1392 u92 92) u123 123),Z2383,Z3913⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4065,(R u65 Z68 65),(R u65 Z68 65)⟩,Z865,(R u50 Z1731 50),(R u50 Z2760 50)⟩,⟨(R u7 Z340 7),(R (R (R Z1073 u69 69) u93 93) u117 117),(R u101 Z1940 101),(R u126 Z3304 126)⟩,⟨Z529,Z1200,(R (R Z2217 u105 105) u123 123),Z3651⟩,⟨(R u7 Z725 7),Z1540,Z2450,Z3939⟩⟩,⟨⟨⟨Z154,Z4087,Z154,Z154⟩,Z921,Z1814,(R u63 Z2817 63)⟩,⟨(R u1 Z396 1),(R Z1097 u150 150),Z2026,Z3351⟩,⟨Z574,Z1226,(R Z2270 u124 124),Z3743⟩,⟨Z762,(R u63 Z1563 63),Z2486,Z3961⟩⟩,⟨⟨⟨Z188,Z4116,Z188,Z188⟩,Z958,Z1865,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z458,(R u7 Z1139 7),Z2061,Z3427⟩,⟨(R Z621 u5 5),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2340,Z3854⟩,⟨Z782,Z1614,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3990,(R u1 Z7 1),(R u1 Z7 1)⟩,Z795,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z261,Z4123,Z261,Z261⟩,Z970,Z1870,Z2896⟩,⟨(R u90 Z472 90),(R u7 Z1149 7),(R u57 Z2080 57),Z3449⟩,⟨Z653,Z1358,(R Z2354 u62 62),Z3897⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4035,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),(R (R Z2694 u114 114) u124 124)⟩,⟨(R u71 Z319 71),(R Z1018 u92 92),(R u37 Z1912 37),(R u126 (R u125 Z3193 125) 126)⟩,⟨Z500,Z1186,(R (R Z2167 u105 105) u122 122),Z3601⟩,⟨Z703,(R (R (R u29 Z1472 29) u61 61) u157 157),(R u63 Z2394 63),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4070,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u50 Z880 50),Z1756,(R Z2777 u62 62)⟩,⟨(R Z360 u136 136),Z1079,(R u37 (R u7 Z1971 7) 37),Z3317⟩,⟨Z544,Z1206,(R (R Z2222 u105 105) u123 123),Z3668⟩,⟨(R u71 Z740 71),(R u126 (R u90 Z1545 90) 126),Z2464,Z3946⟩⟩,⟨⟨⟨Z160,Z4094,Z160,Z160⟩,Z935,Z1831,Z2839⟩,⟨(R u65 Z415 65),(R Z1102 u150 150),Z2033,Z3380⟩,⟨Z585,Z1232,(R u37 Z2278 37),Z3754⟩,⟨Z770,(R u63 (R u29 Z1569 29) 63),(R u57 Z2499 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,Z800,Z1652,Z2626⟩,⟨⟨Z289,Z4133,Z289,Z289⟩,Z982,(R u37 Z1883 37),Z2908⟩,⟨(R u90 Z480 90),(R u71 Z1163 71),Z2126,Z3501⟩,⟨Z668,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u126 Z2371 126),Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z827 1),(R u50 Z1724 50),(R u37 Z2710 37)⟩,⟨(R u71 Z328 71),(R u29 Z1025 29),(R u101 Z1933 101),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z514,Z1193,Z2188,Z3633⟩,⟨(R u7 Z710 7),(R u29 Z1503 29),Z2415,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4075,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u90 Z895 90),Z1765,(R (R Z2802 u114 114) u117 117)⟩,⟨(R u71 Z366 71),Z1085,(R u101 (R u71 Z1997 71) 101),Z3321⟩,⟨Z551,Z1215,Z2254,Z3691⟩,⟨(R u71 Z748 71),(R u29 Z1555 29),Z2474,Z3950⟩⟩,⟨⟨⟨Z164,Z4105,Z164,Z164⟩,Z944,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2859⟩,⟨Z440,Z1123,Z2051,Z3386⟩,⟨(R Z596 u92 92),(R u57 Z1251 57),(R u37 Z2291 37),Z3810⟩,⟨Z774,Z1585,(R u50 Z2551 50),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z804,Z1656,(R Z2643 u113 113)⟩,⟨⟨(R Z295 u69 69),Z4142,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨(R u90 Z485 90),(R u71 Z1171 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3519⟩,⟨(R Z678 u142 142),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u126 Z2375 126),Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),(R u50 Z1728 50),Z2753⟩,⟨(R u71 (R Z333 u69 69) 71),(R u29 Z1032 29),(R u101 Z1937 101),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z523,Z1197,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3645⟩,⟨(R u7 Z720 7),(R u90 Z1537 90),Z2437,Z3930⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,(R Z913 u114 114),Z1791,(R u63 Z2811 63)⟩,⟨Z387,Z1093,Z2022,Z3325⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1222,Z2262,Z3704⟩,⟨Z758,Z1559,Z2483,Z3955⟩⟩,⟨⟨⟨Z185,Z4110,Z185,Z185⟩,Z950,Z1851,Z2875⟩,⟨Z451,Z1129,Z2056,Z3420⟩,⟨(R u29 Z602 29),(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2330,Z3823⟩,⟨Z778,(R (R Z1605 u93 93) u127 127),(R (R (R u50 Z2564 50) u52 52) u178 178),Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z808,(R u37 (R u1 Z1666 1) 37),Z2679⟩,⟨⟨(R u7 Z306 7),Z4158,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1003,(R u37 Z1907 37),(R u126 (R u125 Z3186 125) 126)⟩,⟨Z494,Z1177,Z2158,Z3550⟩,⟨Z695,(R (R Z1393 u89 89) u123 123),(R u63 Z2385 63),Z3914⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4066,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u50 Z868 50),(R u50 Z1732 50),(R u50 Z2765 50)⟩,⟨(R u7 Z341 7),(R (R (R Z1075 u69 69) u93 93) u117 117),(R u101 Z1941 101),(R u126 Z3305 126)⟩,⟨Z535,Z1201,(R Z2218 u105 105),Z3661⟩,⟨(R Z728 u143 143),(R u126 Z1541 126),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3940⟩⟩,⟨⟨⟨Z155,Z4088,Z155,Z155⟩,Z922,Z1817,Z2819⟩,⟨(R u1 Z398 1),(R Z1098 u150 150),Z2028,Z3352⟩,⟨Z576,Z1227,(R Z2272 u124 124),Z3745⟩,⟨Z764,(R u29 Z1564 29),Z2487,Z3963⟩⟩,⟨⟨⟨Z189,Z4117,Z189,Z189⟩,Z961,Z1866,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z461 u26 26),(R u7 Z1141 7),(R u57 Z2067 57),Z3441⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2342,Z3866⟩,⟨Z787,(R (R Z1627 u28 28) u160 160),Z2594,Z3986⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292840 ok2292840)
