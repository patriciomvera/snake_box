import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1724098 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046683688) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 778319) (lf 69827243663455)) (node (node (lf 918828891648401540) (lf 14228676692) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605713) (lf 16846151899) (lf 3457321)) (node (lf 10268893331) (lf 9224227824150619963546) (lf 12986944727638820388896) (lf 3277151)) (node (lf 12819095707) (lf 581699) (lf 13503516619794991923246) (lf 12483354682))) (node (node (node (lf 1409392645) (lf 12482723892) (lf 1409392645) (lf 1409392645)) (lf 58827831877675) (lf 1728595) (lf 3187075)) (node (node (lf 14026940557) (lf 14227767375) (lf 14026940557) (lf 14026940557)) (lf 3959873587) (lf 51132995575837) (lf 3359031)) (node (lf 32437673631771) (lf 1564735) (lf 7315431461) (lf 3359079)) (node (lf 53328528744465) (lf 117111747289221) (lf 1007715) (lf 17046757502))) (node (node (node (lf 188423) (lf 12214403126) (lf 188423) (lf 188423)) (lf 97318390292645) (lf 51132995510293) (lf 3227913)) (node (node (lf 1220629) (lf 16912449638) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 139103322218653) (lf 3522881)) (node (lf 18143888187405) (lf 69823216672799) (lf 7449960491) (lf 3391859)) (node (lf 7084274890716363292816) (lf 12175328519692063703106) (lf 8523849851) (lf 138548666662936))) (node (node (node (lf 79791760533807327459983364) (lf 12483084346) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468971) (lf 53332287332425) (lf 3424537)) (node (lf 117108257235091) (lf 11585104751532957909034) (lf 140202833862875) (lf 3260747)) (node (lf 1302559) (lf 7084410014100092207262) (lf 8389500973) (lf 3408255)) (node (lf 2751766563) (lf 7315497029) (lf 16846250171) (lf 138548935098396)))) (node (node (node (node (lf 1335429) (lf 105564659515436) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 1827023) (lf 14093884496544902529086)) (node (node (lf 1695903) (lf 1597542) (lf 1695903) (lf 1695903)) (lf 106114751783085) (lf 53332555817045) (lf 3244331)) (node (lf 6715326495144419672198) (lf 106115557187741) (lf 1013431976714698912) (lf 3408225)) (node (lf 14966841503) (lf 1630403) (lf 140203773485231) (lf 589831))) (node (node (node (lf 4630814725) (lf 589876) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 1745107) (lf 3285391)) (node (node (lf 1543675923) (lf 1695846) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 105181121531399715726917660) (lf 3506487)) (node (lf 10404368998033204142098) (lf 69823350956091) (lf 1603340847549022244) (lf 3506535)) (node (lf 88521357631641) (lf 12027628456416746422278) (lf 811059) (lf 10200973336))) (node (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (lf 130303739076749) (lf 12544200348022960848916) (lf 3244303)) (node (lf 29139004465171) (lf 11437512780695877238806) (lf 139103053652125) (lf 3162439)) (node (lf 88521223397525) (lf 106115691405471) (lf 15906726059) (lf 3449251)) (node (lf 2885984291) (lf 1925325) (lf 8523833451) (lf 10469408796))) (node (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 1794139) (lf 3195163)) (node (lf 117108257235077) (lf 105016045559979) (lf 17114587355) (lf 3211601)) (node (lf 6375612447) (lf 35738356162593) (lf 16980484331) (lf 10201653272)) (node (lf 24741763391493) (lf 14832771277) (lf 1711436586065690716) (lf 12214255656)))) (node (node (node (node (lf 1335443) (lf 11543371820) (lf 1335443) (lf 1335443)) (lf 26940786647049) (lf 53331750363153) (lf 140204578824415)) (node (node (lf 1140957193) (lf 17047249022) (lf 1140957193) (lf 1140957193)) (lf 12953460909) (lf 51133398294557) (lf 3522861)) (node (lf 10330573011789929414664) (lf 139100906021021) (lf 843875) (lf 3514795)) (node (lf 35736342749209) (lf 46734412161093) (lf 1958097) (lf 14228185172))) (node (node (node (lf 13221568645) (lf 15033172020) (lf 13221568645) (lf 13221568645)) (lf 102816082649251) (lf 1728659) (lf 3416479)) (node (node (lf 82814444134824463330082835) (lf 17047347326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837769598262853778) (lf 139103053766869) (lf 3440955)) (node (lf 102814874558611) (lf 69823350956079) (lf 13208400242012121219110) (lf 3162479)) (node (lf 88521223381137) (lf 48933703852103) (lf 2056371) (lf 10201096216))) (node (node (node (lf 22541666164741) (lf 105565599039546) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488486540) (lf 117112082825364) (lf 3457297)) (node (lf 29138736029701) (lf 855784546461073558) (lf 9298154428528259072156) (lf 3408201)) (node (lf 88521223348365) (lf 140200686117023) (lf 15772442795) (lf 3391869)) (node (lf 15235063971) (lf 1925315) (lf 8255135803) (lf 10469531676))) (node (node (node (lf 9887797121270329483268) (lf 116561118134336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 6376087579) (lf 3391773)) (node (lf 954846693886673028) (lf 105015911211163) (lf 53332690051105) (lf 3391829)) (node (lf 4228112407) (lf 1441187619047604256) (lf 16980484269) (lf 1105960)) (node (lf 2751766533) (lf 15906480325) (lf 208915598770268) (lf 1597480)))) (node (node (node (node (lf 1089541) (lf 11543560236) (lf 1089541) (lf 1089541)) (lf 1333091880732491784) (lf 123709085556881) (lf 140204511576254)) (node (node (lf 5436088337) (lf 15033172040) (lf 5436088337) (lf 5436088337)) (lf 3691421747) (lf 53332555767837) (lf 3424565)) (node (lf 10805780631) (lf 139100905906333) (lf 6913024035) (lf 3424613)) (node (lf 53328528777241) (lf 4899512325) (lf 1007735) (lf 1106022))) (node (node (node (lf 13221666949) (lf 102266795671606) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 46734814781461) (lf 3522821)) (node (node (lf 14161191059) (lf 139652204838996) (lf 14161191059) (lf 14161191059)) (lf 1387137825643986964) (lf 139103322218709) (lf 3375425)) (node (lf 981871590655615122) (lf 69823216705591) (lf 7449976939) (lf 3309935)) (node (lf 123705863938193) (lf 48933166948361) (lf 8523800679) (lf 13892780056))) (node (node (node (lf 40133852274697) (lf 12482895930) (lf 40133852274697) (lf 40133852274697)) (lf 3288719403) (lf 14899888278) (lf 3227927)) (node (lf 46732801187861) (lf 12886392984) (lf 69825498701855) (lf 3539273)) (node (lf 8117414157133615939732) (lf 140200551866543) (lf 8389501035) (lf 3506557)) (node (lf 8338730055520019054755) (lf 5436448837) (lf 16980598971) (lf 13892812828))) (node (node (node (lf 112711552868493) (lf 139650862661696) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622125) (lf 14967087323) (lf 3359011)) (node (lf 30238650343447) (lf 138001260044443) (lf 106389051217826615441096736) (lf 3539285)) (node (lf 10805829783) (lf 12953575585) (lf 1957999) (lf 1105972)) (node (lf 11074289796) (lf 15906480269) (lf 139104999932092) (lf 14227767336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543150636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 909391) (lf 69827243663423)) (node (node (lf 9961593105864873607174) (lf 15033172035) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416572945) (lf 14967070875) (lf 3506473)) (node (lf 12282175639) (lf 9224218816401005428890) (lf 123710025212113) (lf 3318163)) (node (lf 14966579355) (lf 680003) (lf 13503584176538449985582) (lf 12885426183))) (node (node (node (lf 4630618117) (lf 12885426228) (lf 4630618117) (lf 4630618117)) (lf 10994736874783114616866) (lf 6107603027) (lf 3195139)) (node (node (lf 11879587985) (lf 14228774996) (lf 11879587985) (lf 11879587985)) (lf 3691405347) (lf 68725718556701) (lf 3408183)) (node (lf 32437539397651) (lf 35738356244535) (lf 195720318304324) (lf 3408231)) (node (lf 53330676293657) (lf 112163408068740) (lf 1007699) (lf 85772107743256))) (node (node (node (lf 319495) (lf 12214460470) (lf 319495) (lf 319495)) (lf 97318390292621) (lf 12544200349672429731908) (lf 3195149)) (node (node (lf 15944596496403) (lf 17046683750) (lf 15944596496403) (lf 15944596496403)) (lf 11437260579116744491030) (lf 139103053717709) (lf 3547567)) (node (lf 51129505521685) (lf 96114251522628260181950494) (lf 16040960235) (lf 3473779)) (node (lf 8265006124671624741008) (lf 1695949) (lf 8389615723) (lf 139648178307096))) (node (node (node (lf 84122371432581) (lf 138550948364346) (lf 84122371432581) (lf 84122371432581)) (lf 4228243495) (lf 53332287332377) (lf 3473689)) (node (lf 117108525670547) (lf 11585104751532957909018) (lf 17114603743) (lf 3293515)) (node (lf 2214846491) (lf 9371810785588483047582) (lf 7315497005) (lf 3441023)) (node (lf 29140078338083) (lf 5167947789) (lf 16846119099) (lf 139648446742556)))) (node (node (node (node (lf 1597573) (lf 11543273516) (lf 1597573) (lf 1597573)) (lf 95668720124038) (lf 1958095) (lf 14093884496544902398014)) (node (node (lf 1695919) (lf 16912449603) (lf 1695919) (lf 1695919)) (lf 11879702701) (lf 68725987057755) (lf 3260715)) (node (lf 1253401) (lf 139101174472891) (lf 123709957996704) (lf 3440993)) (node (lf 1318945) (lf 1728707) (lf 1144045712696787118) (lf 1105992))) (node (node (node (lf 78582687194285503361908741) (lf 647220) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129204361732267) (lf 14698586323) (lf 3293443)) (node (node (lf 3422724115) (lf 16912449615) (lf 3422724115) (lf 3422724115)) (lf 12550856883) (lf 123709890978005) (lf 3522871)) (node (lf 10404369013426501148690) (lf 35738356211759) (lf 195720318058532) (lf 3539303)) (node (lf 106113677910173) (lf 12027736546106338197510) (lf 679987) (lf 100065759117336))) (node (node (node (lf 1368199) (lf 12214648886) (lf 1368199) (lf 1368199)) (lf 6936768500368374268044) (lf 12544200349672429617172) (lf 3260687)) (node (lf 46732801122323) (lf 11437512784544503480342) (lf 8265136760400524181660) (lf 3227975)) (node (lf 88521223397517) (lf 140200686117051) (lf 16040943843) (lf 3187075)) (node (lf 2886000675) (lf 1794255) (lf 8523833435) (lf 100066027552796))) (node (node (node (lf 24740957921293) (lf 12885491776) (lf 24740957921293) (lf 24740957921293)) (lf 11745452199) (lf 6376104027) (lf 3244315)) (node (lf 117108525670533) (lf 105016045559963) (lf 17114587295) (lf 3342673)) (node (lf 2080595991) (lf 1441187619047604256) (lf 15906726061) (lf 10469212167)) (node (lf 3020234789) (lf 15906513101) (lf 208915598884972) (lf 12482723880)))) (node (node (node (node (lf 1597587) (lf 13892943916) (lf 1597587) (lf 1597587)) (lf 1333091880732508196) (lf 12396576851988690042896) (lf 140203773386943)) (node (node (lf 3288473609) (lf 647240) (lf 3288473609) (lf 3288473609)) (lf 11879686289) (lf 68725718605853) (lf 3309873)) (node (lf 10330573015638421454856) (lf 106115557073053) (lf 876643) (lf 3539297)) (node (lf 53330676293663) (lf 5167980613) (lf 1958065) (lf 15033171975))) (node (node (node (lf 10000375941) (lf 835636) (lf 10000375941) (lf 10000375941)) (lf 129205167055019) (lf 14698569875) (lf 3449251)) (node (node (lf 10134659219) (lf 123159530176596) (lf 10134659219) (lf 10134659219)) (lf 1387137825643986964) (lf 121510733455517) (lf 3522875)) (node (lf 120409073885339) (lf 69823350956063) (lf 13208400238163494748198) (lf 3211631)) (node (lf 106113677893785) (lf 44535120453641) (lf 1859795) (lf 13087473688))) (node (node (node (lf 40133852209157) (lf 12482797626) (lf 40133852209157) (lf 40133852209157)) (lf 8707709974640019669132) (lf 990909030104334484) (lf 3358995)) (node (lf 46730922074117) (lf 1581239) (lf 9298167940976408625308) (lf 3424585)) (node (lf 103914654638229) (lf 105015911309487) (lf 16846250155) (lf 3416479)) (node (lf 11476983971) (lf 1925339) (lf 17114833147) (lf 13087506460))) (node (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 6107586587) (lf 3490077)) (node (lf 954848893111279748) (lf 138001528610987) (lf 53332690018337) (lf 3424597)) (node (lf 6375596055) (lf 175926222913568) (lf 15906480301) (lf 11543085063)) (node (lf 3557138469) (lf 13758931085) (lf 139105067180221) (lf 589864)))) (node (node (node (node (lf 1409359877) (lf 138550008840236) (lf 1409359877) (lf 1409359877)) (lf 1400875) (lf 14027432081) (lf 140203706269886)) (node (node (lf 5436219409) (lf 835656) (lf 5436219409) (lf 5436219409)) (lf 3959857203) (lf 68725987057741) (lf 3473717)) (node (lf 10805780629) (lf 864795044787617948) (lf 15772442787) (lf 3457381)) (node (lf 35736342732817) (lf 5704884293) (lf 974947) (lf 16912449543))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (lf 11068262641749675245580) (lf 51133264076869) (lf 3547567)) (node (node (lf 10403111059) (lf 15033221216) (lf 10403111059) (lf 10403111059)) (lf 1387137825643986964) (lf 123709890928797) (lf 3408193)) (node (lf 981886983952621714) (lf 69823216705583) (lf 7315742819) (lf 3342703)) (node (lf 123708011454621) (lf 99135164195684672269221896) (lf 8523800631) (lf 116558433779736))) (node (node (node (lf 40134926016521) (lf 13893058618) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 14094483606) (lf 3277079)) (node (lf 46732801122309) (lf 1531963) (lf 12913153249393756454942) (lf 3162443)) (node (lf 8117414157133615939724) (lf 140200551866527) (lf 7315742765) (lf 3539325)) (node (lf 1351717) (lf 6241787981) (lf 17114816747) (lf 116558702215196))) (node (node (node (lf 95118293049477) (lf 589891) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622121) (lf 14832853203) (lf 3375401)) (node (lf 10256524826167014998022) (lf 7010609527555859234970) (lf 12986944728738600517664) (lf 3359067)) (node (lf 12819112095) (lf 12953559201) (lf 69826438324327) (lf 12214255623)) (node (lf 11544076420) (lf 8707854109071898083468) (lf 1139548160517701820) (lf 15033172008))))) (node (node (node (node (node (lf 1106053) (lf 100067101294636) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 1712335) (lf 69826975096895)) (node (node (lf 1302673) (lf 15033983072) (lf 1302673) (lf 1302673)) (lf 11215841098488869093392) (lf 9224371956933029675162) (lf 3522857)) (node (lf 12282159251) (lf 9224227823600260169882) (lf 123709958095056) (lf 3342687)) (node (lf 12819095703) (lf 811075) (lf 17114718443) (lf 12886007872))) (node (node (node (lf 2483200005) (lf 548916) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318601250) (lf 5704933395) (lf 3227907)) (node (node (lf 14027071633) (lf 15033172047) (lf 14027071633) (lf 14027071633)) (lf 3691405331) (lf 68725718491165) (lf 3424567)) (node (lf 50029725442067) (lf 35738356244527) (lf 195720318304292) (lf 3424615)) (node (lf 53330676293649) (lf 116561454579844) (lf 1007667) (lf 10200875032))) (node (node (node (lf 581639) (lf 13893025846) (lf 581639) (lf 581639)) (lf 103915460059301) (lf 12544200349672429731860) (lf 3162383)) (node (node (lf 29138736029715) (lf 139654889193596) (lf 29138736029715) (lf 29138736029715)) (lf 11437512784544503578662) (lf 121510330736797) (lf 3178821)) (node (lf 10478164982626875818004) (lf 106115691405495) (lf 15906726115) (lf 3539315)) (node (lf 1335331) (lf 1679555) (lf 8389615707) (lf 10469310492))) (node (node (node (lf 79174032212100) (lf 139650460008506) (lf 79174032212100) (lf 79174032212100)) (lf 7449468967) (lf 48933972287513) (lf 3490073)) (node (lf 86321931657349) (lf 11585104751532957843482) (lf 15101321375) (lf 3342667)) (node (lf 2214846487) (lf 9371806279240076607646) (lf 68726792233005) (lf 3539327)) (node (lf 3557072931) (lf 7315628109) (lf 9372081034554964132026) (lf 11543085096)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 1712209) (lf 14093884496544365527102)) (node (node (lf 927837191354318982) (lf 16913031292) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460911) (lf 53332555816989) (lf 3309867)) (node (lf 10330320810210796666888) (lf 103916399599773) (lf 123709823778976) (lf 3473761)) (node (lf 18144022470681) (lf 1859779) (lf 1958125) (lf 1695879))) (node (node (node (lf 10000343173) (lf 1695796) (lf 10000343173) (lf 10000343173)) (lf 102815948431523) (lf 14295916691) (lf 3326211)) (node (node (lf 1812127763) (lf 16913129596) (lf 1812127763) (lf 1812127763)) (lf 12550824099) (lf 139103322218715) (lf 3359035)) (node (lf 102815008792731) (lf 35738356211743) (lf 61029808365607) (lf 3309933)) (node (lf 123705863954589) (lf 113263053914246) (lf 13651140118577370775602) (lf 102264782405656))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 8707709976289488486564) (lf 120960574963908) (lf 3293455)) (node (lf 29139004497941) (lf 12282388631) (lf 9298167940976811344028) (lf 3342663)) (node (lf 121506840682651) (lf 140200686117047) (lf 16846282987) (lf 3219847)) (node (lf 87650737709102135901454371) (lf 1925327) (lf 8523833403) (lf 102265050841116))) (node (node (node (lf 24740957888517) (lf 12885549120) (lf 24740957888517) (lf 24740957888517)) (lf 12819226795) (lf 6241869907) (lf 3277083)) (node (lf 702645114753925252) (lf 103916399648939) (lf 9371954918371161129118) (lf 3227987)) (node (lf 4228112411) (lf 175926223028272) (lf 139104127639725) (lf 10470088732)) (node (lf 29139809902597) (lf 14027432077) (lf 208915598884956) (lf 12885426216)))) (node (node (node (node (lf 1597603) (lf 116559775957036) (lf 1597603) (lf 1597603)) (lf 1333088032240467976) (lf 12396644407632502292496) (lf 140204511707358)) (node (node (lf 5435957257) (lf 1695816) (lf 5435957257) (lf 5435957257)) (lf 12953460881) (lf 53332555767885) (lf 3375413)) (node (lf 10330573015638421438472) (lf 139101174472877) (lf 811043) (lf 3375461)) (node (lf 18143888220177) (lf 5704851525) (lf 1941713) (lf 15033491552))) (node (node (node (lf 13221601413) (lf 16912449588) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 1744981) (lf 3482023)) (node (node (lf 10403094675) (lf 14227914836) (lf 10403094675) (lf 10403094675)) (lf 169328347856932) (lf 139103053766813) (lf 3277119)) (node (lf 102815008776339) (lf 34638576148527) (lf 13208400242012120989734) (lf 3260783)) (node (lf 123705863938201) (lf 48933166964745) (lf 1728691) (lf 10201137176))) (node (node (node (lf 40134925950981) (lf 13087752250) (lf 40134925950981) (lf 40134925950981)) (lf 8707709976289488437388) (lf 120960574849172) (lf 3178773)) (node (lf 46732801155093) (lf 1499289) (lf 1826911) (lf 3457353)) (node (lf 121506840682637) (lf 105015911309471) (lf 9224444023324234498218) (lf 3441021)) (node (lf 12013887651) (lf 1053962173398220994) (lf 16980599019) (lf 10469572636))) (node (node (node (lf 95118293082253) (lf 12885737536) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 8255135771) (lf 3522845)) (node (lf 1237015) (lf 138001528610971) (lf 53332555735073) (lf 3473749)) (node (lf 6375858207) (lf 12953575613) (lf 139104127393965) (lf 11543830572)) (node (lf 3557072901) (lf 15906611405) (lf 139105000063196) (lf 647208)))) (node (node (node (node (lf 2483101701) (lf 139649520484396) (lf 2483101701) (lf 2483101701)) (lf 32438747504683) (lf 15101206673) (lf 1148555359906676926)) (node (node (lf 82209907429036952849055752) (lf 16912449608) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3557187619) (lf 68725987057693) (lf 3506485)) (node (lf 720660063086346376) (lf 1135012671898730652) (lf 128658095751330) (lf 3506533)) (node (lf 53330676293661) (lf 5704818693) (lf 974931) (lf 16912539772))) (node (node (node (lf 7231862348606289805445) (lf 12214362166) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11068532859376786292772) (lf 51133264076821) (lf 3383707)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 169328347742228) (lf 139103322218701) (lf 3440961)) (node (lf 1286173) (lf 69823216705567) (lf 7315742763) (lf 3482023)) (node (lf 123705863905425) (lf 12101460473106039095304) (lf 7986798647) (lf 123155503644696))) (node (node (node (lf 40134926082057) (lf 116560715481146) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 14899789974) (lf 3375385)) (node (lf 83418980732527781374738436) (lf 34638576050203) (lf 12913288357382577569822) (lf 3195211)) (node (lf 8117414155484147122316) (lf 140200551833775) (lf 68726792478765) (lf 3359103)) (node (lf 24741763391523) (lf 7315529805) (lf 17114816731) (lf 123155772080156))) (node (node (node (lf 112711552966797) (lf 1597512) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 16846135515) (lf 3408169)) (node (lf 10256632915856606773254) (lf 9224227824150620029098) (lf 12986944728738600452128) (lf 3277149)) (node (lf 14966595743) (lf 869299194305052832) (lf 69826438324271) (lf 12214919222)) (node (lf 1368103) (lf 663631) (lf 139104060407996) (lf 835624))))) (node (node (node (node (node (lf 1204357) (lf 102266124582956) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 1695943) (lf 14093884496544902529118)) (node (node (lf 1433745) (lf 835651) (lf 1433745) (lf 1433745)) (lf 11215908654132681342992) (lf 1810525) (lf 3195179)) (node (lf 12282224791) (lf 106115557187757) (lf 123709958095008) (lf 3375457)) (node (lf 14966579351) (lf 1614019) (lf 17114718383) (lf 1597575))) (node (node (node (lf 4630683653) (lf 1597492) (lf 4630683653) (lf 4630683653)) (lf 96218878664867) (lf 12470404363979179180050) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 835663) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 105180088500219139439820828) (lf 3473719)) (node (lf 50031738724379) (lf 35738356244511) (lf 195719646969892) (lf 3457383)) (node (lf 87046200935750735069642768) (lf 1630279) (lf 811091) (lf 94568200896536))) (node (node (node (lf 1122439) (lf 116560447045686) (lf 1122439) (lf 1122439)) (lf 130303739125925) (lf 12544182333624451366932) (lf 3211535)) (node (lf 46730922074131) (lf 11437512784544503578646) (lf 139103053717661) (lf 3227973)) (node (lf 10478164982626875768844) (lf 106115691405487) (lf 16846266603) (lf 3252619)) (node (lf 2617548835) (lf 1794253) (lf 8389615675) (lf 94568469331996))) (node (node (node (lf 83572548509830) (lf 12885450816) (lf 83572548509830) (lf 83572548509830)) (lf 7449600047) (lf 53332287234073) (lf 3522841)) (node (lf 117108525703317) (lf 11585104749883086422042) (lf 140202833862815) (lf 3178833)) (node (lf 4228128799) (lf 1581121) (lf 13429788191944845393964) (lf 10200743943)) (node (lf 29140078370853) (lf 14027432133) (lf 2072701) (lf 426024)))) (node (node (node (node (lf 1335431) (lf 11543314476) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 53331750395977) (lf 14093884494345342271550)) (node (node (lf 1187857) (lf 17046683715) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 68725718605909) (lf 3457325)) (node (lf 10330573015638421454868) (lf 139100906021037) (lf 1859683) (lf 3490145)) (node (lf 35736342749213) (lf 1613893) (lf 16040960209) (lf 14227767303))) (node (node (node (lf 11074084997) (lf 14227767348) (lf 11074084997) (lf 11074084997)) (lf 129205167038635) (lf 1794259) (lf 3350935)) (node (node (lf 5570256915) (lf 17046683727) (lf 5570256915) (lf 5570256915)) (lf 12550824083) (lf 123709890977949) (lf 3391803)) (node (lf 120407194837147) (lf 69823350956087) (lf 13208400242012121219142) (lf 3342701)) (node (lf 123705863954585) (lf 40136939708425) (lf 2056403) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 8707655931444491223180) (lf 120960574963860) (lf 3326223)) (node (lf 46731190542357) (lf 12819292311) (lf 9298167940976811278492) (lf 3375433)) (node (lf 121506572230805) (lf 140200686117039) (lf 16040943787) (lf 3375485)) (node (lf 11476967587) (lf 1794243) (lf 8255266875) (lf 105563585773596))) (node (node (node (lf 42334217805837) (lf 13893107776) (lf 42334217805837) (lf 42334217805837)) (lf 16040452267) (lf 6241869851) (lf 3326235)) (node (lf 954848893111279762) (lf 138001394393259) (lf 1843297) (lf 3375445)) (node (lf 6375596059) (lf 175926223028256) (lf 16980484301) (lf 327687)) (node (lf 3557105701) (lf 14832738501) (lf 1711436586065690716) (lf 548904)))) (node (node (node (node (lf 873787397950718084) (lf 123156845821996) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732508168) (lf 15101206733) (lf 140204511707326)) (node (node (lf 3288604689) (lf 14227767368) (lf 3288604689) (lf 3288604689)) (lf 1466419) (lf 68725987057749) (lf 3391797)) (node (lf 10268893333) (lf 139101174472861) (lf 7181492323) (lf 3391845)) (node (lf 35736342732825) (lf 46734143692805) (lf 130857723101360) (lf 835591))) (node (node (node (lf 11074183301) (lf 17046683700) (lf 11074183301) (lf 11074183301)) (lf 1053944579064422562) (lf 51132995625029) (lf 3514795)) (node (node (lf 12013707411) (lf 138552693194836) (lf 12013707411) (lf 12013707411)) (lf 169328347856916) (lf 123709890928845) (lf 3350935)) (node (lf 120409073868947) (lf 34638576148511) (lf 1925227) (lf 3285391)) (node (lf 106113677893777) (lf 44535120437257) (lf 137454121795762) (lf 10201194520))) (node (node (node (lf 22541666230281) (lf 12482838586) (lf 22541666230281) (lf 22541666230281)) (lf 1433647) (lf 14899888326) (lf 3211543)) (node (lf 29139004465157) (lf 1581209) (lf 69825498701915) (lf 3490121)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 1941613) (lf 3473789)) (node (lf 15235113123) (lf 1679437) (lf 16980599003) (lf 10469629980))) (node (node (node (lf 112710479126669) (lf 138551351017536) (lf 112710479126669) (lf 112710479126669)) (lf 26941189365801) (lf 104576584825608357357961242) (lf 3178785)) (node (lf 30238247673875) (lf 102816351084699) (lf 12986944728738600517712) (lf 3490133)) (node (lf 10805829787) (lf 12953575601) (lf 1135037413930401964) (lf 425991)) (node (lf 11544076450) (lf 14832738445) (lf 139105000063164) (lf 1695784)))) (node (node (node (node (lf 4630585349) (lf 12214255668) (lf 4630585349) (lf 4630585349)) (lf 32438613270563) (lf 1008921229322190992) (lf 3162371)) (node (node (lf 10805715085) (lf 17046683720) (lf 10805715085) (lf 10805715085)) (lf 3557187603) (lf 68725718556749) (lf 3522869)) (node (lf 1269787) (lf 1135012671898615964) (lf 7315677253) (lf 3539301)) (node (lf 35736342700049) (lf 97926090784102505085681668) (lf 974899) (lf 17046683655))) (node (node (node (lf 73735) (lf 13087719478) (lf 73735) (lf 73735)) (lf 11068532859376786243596) (lf 48933972254741) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 139653010145376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 123709890863261) (lf 3506497)) (node (lf 51129237069845) (lf 69823216672815) (lf 7449960547) (lf 3359091)) (node (lf 123708011454609) (lf 12101460473106039078920) (lf 2056315) (lf 10201382936))) (node (node (node (lf 79790579942186610048679940) (lf 123157785346106) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449485359) (lf 122059885166742) (lf 3408153)) (node (lf 86321931657363) (lf 11584834533905444192282) (lf 15101321435) (lf 3244363)) (node (lf 8117414157133615890572) (lf 140200551833759) (lf 8389501005) (lf 3383707)) (node (lf 29139809902627) (lf 6241755205) (lf 17114816699) (lf 10469818396))) (node (node (node (lf 918820095555379332) (lf 14227767363) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941055115281) (lf 14832853147) (lf 3424553)) (node (lf 87421443301523) (lf 9224227824150620029082) (lf 12986944728738332016672) (lf 3211615)) (node (lf 10671579287) (lf 565315) (lf 69826438291503) (lf 12482723847)) (node (lf 30239321546787) (lf 647239) (lf 2089087) (lf 16912449576))))))
set_option maxRecDepth 524288 in
private def p1724098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c446388b912c628a43e185d511ba266c2ec88650b7e07bc06689f90fc618c450183190cfa21e4511881c945b16bc2264a2b80ba20dc14d81ef05661a8648f81148c7b1a8431e86b906dd28a62e98a2b0bb2174c4328837053620040f788e30d2a0b5431e884f0d420c8c4f488c293f30a6c34b86af056e0ad406681db03e627e22f9c5d30be6213c16985d3112222c44cd88c71172175446e818b0be6213c16a87c310f2068c4cc88be8be7062c2e988b10baa224446388b911ba266c15f85f30f86266445f8a290fc60674515c2d710f128a62e988911162231c45c85d511ba16bc073844e933316bc51545f38316174c45885d51122231c45c88dd133616bc08589990be628a43f18199117e28ae28683e7089928a650182d89333174c45885d51122231c45c88dd1331289e03e82528c6b18d43404a2591de086233fc7490cfd288e13e82189443033c4ff4a1f86e223be477867e8dbf1b7c1e04a1d832e0dba50dc91d0de1286638b867c942f144429148c78ba62244458899b0ade231a4fcc81d13f21f8a50ac0d51427118c0d1810e941f0364506c4991409231e2e985d50bb2219444888b1106e0a6c50780d90fc6231c2fe8319103a07cc15a869b0c6a1c6c44f8395103a07cc5064a118a4e169c2234a0f8ba617644328837113e0a6c15b869b0c6a1c6c400839503de283629385111185282e44f8a0588c22812504c395113d281e20b850c940b0e542254a03918e0c5c2fe49ff833227fa500c46513ff017408a49fd862a17f24fcc31913f127ee06a844693f301f40ae8253023e086c17349f78aea17f2370c6fd0c530f0431486e093eb01f412a49f384020cd416246658e2219924f8c36b13df23bc33046338d321a6c31986350eaa1c6c2f785a10a4927b6187822f04a527ae14d890e93d316f410282c493cf148c295851103e620624f2c04100860b224f1c5250b4217aa4f0c2050425277e102821491f7068c47d85ea8d6b12e422a41fb81aa0af20fbc1f7001207ea32ac47f02710d0e04183430c961cdc35a40dd8006037430f874b0ca9277626f842f08ad276e270861493b3062c1b749d7920a27324eac8f30e9d274e14a828d01191b6e20e850a8c43188436d83c093a3144429249cf8e9a188a4e6c5c10bd5272e14d82bb139324142f549c78e921d524ccc5fd0bf215a42b78998938b060c24184ec8c1f035423282b70b56111a306c60f0b3218324e1c5cd05c127062cf85a50c1526fe2d085a5137b149c4ddc8e7056926e63aa86f38e921bca4dbc5bb06720b1a4dac5a50bd926ce339808d025a0d5417f4673845219ca4d8c6dd078119ce1a982fc8c6f18dc33949af8c621bc422349ad86b20d6c04649ab89c618624d4c22d0605269e07389a5898e268e214844e934317642ef88c486930d1c1a4498f85fe0c0c0bd898e84770c442fc4225847608fc29e8224933f174c2fc499d8b66113a4cdc5d51333175c1ea4997898e0c5c2fc499592621d3a1a8c34f06a202324c9c919088d264615782ad002d263e136808c931b149c4c5c71b0c6a262634d82bc8ce31d4c338498786e626164ad82bc926b1a5c31889349307155c24385f493031414286817d038125fe1f883ef0be925f62e985f492f7177c18249798b8225de2b085ea92eb171c2f649738e7a1d5a1a6c34d0c2d25c615c896f91ce149a4b6c24b049a0fe403f4349869202324b5c71b0e7a1bd24b4c26902f602324b3c6350d3519d631d86748d1f1cf434747178ea61c5a4b2c5710bed258e2fb85fd0baa23724b0c5270a2221d24afc6570cd31d343344937926e1bc24aec36b0566256e46786ba8d0f1d3434348ff91fe19c2440c881002d25663c888a301191c663a4871890ab21543c080168d1719b439b868a92af174c30a452d8a5a18224aac9310e0d254e479867a92a3146c2db494f830604e24a6c6a10ebe19724a5c0830782191c3a686dc92931b041b94947885225161c78450928712ec2274941898e17e249fc4b9089d23ee47d8372927b13ec49dc6bf0e1f1c44387493989f61d463a889378ea61c2249ac6bb06e5249e214845a8ebb249c3ae47258e921c92355c63b0d5524ce24c819d09f524c63af875c925f17642db417f82fe02ec084492d8ec61a963a486a4925710ac2db4929840a14c2493c75f0d711a7e31d869e924b10a422b49238b1e1422490c111123f1a5c48ec7530cbd246e2ab85ea92331bdc34e491781c210b42274915894617b239fc73f0b59244e03a82548c9f1b34317c0830c5e193a488c49d09f5243e0f382b4921b07cc15a45218a4217c2485c29b121307bc15a490783460dba482c8d30ea91bde31b86f692070a6c15b41cf84aa09440e78236920323ec1b748ff8ea61aea47ec1a306de17b447dc6bb11f31d4c3a848f78b7a14440f582050a4a14c447ac7150e431d7c39048f38ebe1a82478c1d10a3923be3a486bc91db051c0a2806d02460484475c0030106188c3a686468c4f000c312c6270c4923a629288e78d36239639e871a91c70a6c15a48e185320ad246fc299056d1b0631d86c091bb12c426183d491b71d4c37848d9810a021c1b048d780060f0431287470dbd235625c85f491a718cc34c48d18b8e17aa467c7530d2d233618682f104a1232e0dc81ad01190f461e880169193081429885a90589231e25a84c907a9) (q (ReplayFast.packedGroup 6 0x85c10a827f03ba27e204ec2a1112227a432683bd075609fc035809c87570ffc32783aa88eb033c24c850108960ff41bf89f885bf03dc06782a10c5a27e410e82df05c211d42d185cf088a1284372499183d608624bdc5bb058922461508201043a0b142cc82e0911b16bc2274889910622943c988ea910b10742864881861a244a43ec22d0cd60052434c42d089920fe14c8785056e209e46786a2901b178c24247f185560d5c4bd47d3855e0ab41e747b38266178c4db479d853a0a7c313476d8bc61db417f4289825a0d5417d4135860e0a24147879c81ff0abc21680ff026a02fa3cec349011a04b417d4791855a0c0a3c6c5af08a1114e2da84528f0f07bc3e2478585320b1a3bac29905891db609b83ce8ebf228c116822f00161d4e009873c8e9b0e1c229474b8c4e157c36f474984a2092c2b58015001607e23a3c86f045e002c437822d045e004c3934745861a26423a1c30d13651d062e389ca802f1e5400b47378f3a1cda39ac7690e691cc63be87308e4f1e1439347118ef21c4239ec79111011c0e3cc87028df71db437d46ed8f421bb2371c7710dc51b5e3ba86d68d6f1e2c35b43d58f1a0f521c4c04d07110eb620383ac87570ffc1d543a987fe0ea21d5c38107550ea61c083a887ab1e1c1ea4015802a0f52005c00b07a9004e00983d4802f221400b4737911a005a39ac7b3002d1cc641f80168e4f21a400b4711904e005a381c889002d1bee3e980168ddb224400b46e38fe2005a36bc80d002d1ade43e8016879f0f3c00b43898712005a1c5c38b002d0f161e28016870f0e1c00b438d871a005a316c6b70c5919be35b866e87831c0c1e040838e06020a001c70300051b5639b8734884f1d1c21346598e8e1962365c7470d951b4e3a689b08c471d3431146438e9a190a31cc74b0c711b263a587308d871d2c364402b8d8600aa342c6c30d091a4636186908d5f1d2436946458ea6191233cc7530d5d194e38886d6813b1cf404e46518e7a1c9a326c73d0da911de3af8476839b1d7c0e640b18ebe02c22d6c7430b5919263a285ac8c8b1d042d644778df611da213c6ed084d0f0637183c0839b19e40e640b18ca602c204ec6510139020e32680828c731914041462b8c92020a015c6390055000e31580028c5b18b40014991879e2642146c9ed051927e602089f893670aac4d946dd88061b7250bc385142d28862308a20933312dc4cc49ed852229724dbc345149119ce2b689ec8c3b0aac3394583854226da213c383084d1606201858288270ff420944dd8806160226dc40109b9107e20084da873f0dfc1cf4061807e018202fc03f00bd0eae02283aa875301141d4441587fa105207ec04101f903ee02080fa80cb0d5c30e4047808e0192033c04700cd082e202841e82130124084404b8096082a276c40909d90e8e1c383a2874b0e1c1d248f1871a23c228ec38d0a39162e205858a875b0e241d64a4184de29024e2c409138905fe024817e951714442984a8993fe17b2543c4e30a0d0c061808082939f000c4e786568c97128c325461d8bbe1872542c29f053a07b431346238c46000a541c55704992a062bc853094ff239429546b38d861aca53ec2e3056a29ee34a86ad8ebe1ab24b4c0a312d11cfe3af873e85170a4c145808c94f308b417e466b8bc20bf2312c0030c4a19aa36ec3c10b021b743a6873294ef1d542f6447d88fa11e430c496792ce0ada53ac3f507ee0942539c04900960b424b1c9630bd929c6155830d0bc208bc17e4a6f8b0a185a536c1ef0f4929ae1f483f50b2d29a6047894a94b717842a18616851b0c241468a5a938f10e4221428d8bbe0d2c184828d13a604b417d82ff055a290430b4677810619143a5867686cb021c04283648c9703644e345b18b8217b2180c7370c950bee18085b105f5299e14c89e8932311fc532815700f62642532c47d08fe0bfa531c07502ad29862e08299138d297e2b9859694bb0c1c52dc34b06f929662c28a578ad6165a52ac2b90d02084a529c9e10d020ae221cc5a70872149a528c10108b11a662e08698949f11ec23c8456949b0c243e54a4b8532243a1aec35d06be0232524c2ab06120bfa523c5ed0b46110a269c59d0889133626983c7099929162cf859d146d271e15b86998d32271c2f64a4381ea135422c4a418a9e08d251fc7550bd128f62e0860a8c3f1d2c30f80028d8f1d1c36346418e8e190251dc56f0be928e646185bd109d28de15b8a3592321112519c49d0bd91b9637283c094630adc517c91f0219247623180d514511a5e23180d5092e045448e8696945714444f08a190a4928a608a891f056d288e2d285a90bde1c6c2924a178a2e146446b4a03892e11124ffc5a3088927e607c80f711d526e60f7899b85320ae2378c395142d1a5e34b86f112e70ae44b3c5ab08891a064b3868092c726e422248dd851e0a24046471b92e61c6a333c46713fd19863a486608be7174c2f988bf118e22e42d7893f0ba6224445888c71172199c4b185f3117e28a42ea88dd13361e842d7844d13320e840a980ed01660eb422d46678ba6175444888b11336231c45c88dd0b5e18c231dc63b0ccd17ce2e985f31001191e32380828be7174c45885d51122231c45c88dd133616bc2f9863187e211322f9c5d314521f0c2f985d910ca227c233805d145620dc06085d31122) (ReplayFast.packedGroup 6 0x2b0e06a89fd10a20a6c0f782b915832b044354a9f90de2a7a55cc0d5158607bc0fd869d0d361bdc4728ab904fa203c55fc46505b92ae606a81ef03f6233c35d869b0c6a2ae410c836d034601741908abf0652215a55fc1ef03f61a6c31a821900ba231c0f781fb0d3618d444f89ab157d2b0e06a8ac30ae217d42f98ac503de215c563c1fb123e2802562c90306522ad2561c0d5032e15c42fe83190f0e07ec3ea8ac18d3a1a6c23283950dee239450846fb80161bea55fc8171132079c55ec05d04312aee020803f02212ae60f78986956f1a0410c4935926a240a55ac95b06dd2a6e54d845a9567194434d4ab183ce261a557c331066618aa54cc06f1122208440f8a9905a6208a310c4130c421b9a54ccaa31052017454c88030ae20c642fa87c90baa175c5108aa1140e20c254cc27d03d6289454c4a21819e1264510865f11b62812556c5fd155717e42b4856f0bae2a92550c82d15412aa60f5852495330dcc1b681a306420ca44188a99106d2a9e0d181970fb92a9642280150016004c3984a9b820e13b422b4a5d88c6033c24c84449493017443549ed871e149a448c7ad11221ea247bc9bf0e7d23b606580db11ad224653688e30d3623943df87538a221ed428cc3950a4d0b0624484950dc9088620781a080df01bc45b87c110c620d411088c505822a1c45e42c18f8222dc43181ef08c6035415082b90d2a1a7434d88f30cca18d454d82c1113912862de84748583017408882c1042911d610285110a65088606a82a10672088454d42dd872a2842110c6a3119e07bc15c406f949201bc428885d0f5a0b744108807053203540f382b90d2a1a7434d88f30cca18dc387863508ea0c842508865118e18642fc84d5062e1f34543822110bd128642c877f10b616ec1a0833f09420c5c3e6851910be16542fa85d50bae281c36ac00b0ea51466231809d03321264180810f09f6051433680f709ae04aa250c32106fa09d425082c9040a2182250c2c1042511d616e880703ce0a6406a82b90d2a23cc4f4886085bb0c5442a42b3904e0ae20d0c4d709b2252a04ec05703420452037ca4911da02740378321067217cc2fa8557056621c445c84a1102a185c2bc88f711690ace19c85f30bea17e419a833706420a8454a86950d3a1a6c38789ed062a0c5c15981e70daa0b742f985f90bea1b542f985f50aae1a3c13f88f305422a942de8205059211d410f8519039911d631a847500a2085223ac0f714b90b760f382a1152a1a7438786f70c6e199434a86ad01aa118c0cc8499123a043c0a2844500a2015c160847505ba169c0e646d5862e155c2f987e30c2e1f7c2bc88f68163109407b80b0856720743e3861909aa26ac40b822188c6066424c84fa80df0a844f682210be617e418a82b30be617e418b831505422a5434a88f30d5a27a436a88910fbe01bc552427f84fe01ac11f4aa58be617d42ca88ba94bb1654444406f952a1a7438786f701aa118c0cc8499123a13ec222803f08020e0c03746d593d22062110c2a104421284159c81503ce0acc35184d393d222d2159c8a3119e19e41598a9d019a1f6a250c8a3062a11c652e84a0844317342dd82a113fa2a5434a869d11e61ab449886650dee1c3c4f4860b0c1220642dd87750402160c07c80f7054227a42e685ff13860b8c11084dd0daa11c4380866d083e134c09446d7902615bc36b44d388c613bc0cc84d28daf002c36b49fd8ae227f24d9c425088902764d98823100620bc55183170f9220a4232809c954720b42fe85f90ad215bc2eb8aa1802a004c0058710953f0054009800b0e4d26ce411882d062a27f42fc8a5d0ada15d42eb801500261c42476c7af13661e9c3dd88ed06420ce43e188c70bea185c2bc855711ee1efa476c7a913661e9c150890f0d2a23cc4f487be80df1a7431b86950d5a05140a38121024e01ac037862f11da1b9410f85cf05c12a7618b85fd0bf216fc2ea85d705c6047c0ac815b00660fe400980f093671ee418a89b2953727a44604a99918e26aa42ac85b10a92a5e4db86bb119e243a54ac0d5056d1a2e094868b04452a4e041873909b9215652e8854936729744d94a91863215c42fe4a8f8a822a36001868d044529762fc85fd0baa175c2ba800a8b2b16542864a4986ce27b615f82d88daf004c00a86d6939704a44af80fa936f09f41b649b38bf217f42ea85d70aea26c600a80130e6921562fc85fd0baa175c2ba8753802a004c42a46fb802a004c37d44d3819e0454087805100ae1d4c24c850108960ff41bf81e909a60b123a9c883114a22fc0f4897a8c9f0d9c16c44a18bf217f42ea85d70aea0eae00a875283d308040f442df89aa186213bc21d11d507a60ff89f883bb0e5c225409d819e20a402e809d033206340ca88310a1a0774088865d11e6193a0eec40d03ba07a419c84a083bb017433d86cf03ba0ef41df838107fe0e5c4fc820104ee085a0f4c04100ba0a8406788f30d5a22444f483ab077a1b64368868511b6077416f806d072e07a401542df8082209441582de813b20a402e80cf022a197c46d809d141a20c223ac0cf0932112c1bf850107fa010423a833505bd07760ff81dd04290276067805d022a198c326865d0d5a23cc286840d077e0e5c04e864f8b06128646385950be90276326805d077a0ffc1c08635008203e404e83350582))) (q (ReplayFast.packedGroup 6 0x1a5434e869b11e6199431a89e9013a277c10b81df03da09744fc437b8592253408840a386f6217405182d705a61eb43f58821107216544a4c69d0d361bdc4728ac910ad165606a89b886f7028c42d84b90b2a175c2ea89490daa2dbc1bd89988b2b028c25c85f50bf20dec2ca496b81aa20fa307c96b0885028e05185710c1e21740518557100e260438f869f104207cc15a81fb16ed26064c0839510ad26064f388208d6b10a4226460f8972028c4a485f90aae216c3f5860f0f5a0b54410883903de0a6415a869b11ca14ac1c786b5089a039c215831b0aea15b436a460f8972028c4a4860f0bf1252642d85af0bae175422683f10da9183e3f5882103de12e4051855710b6183c2ba856d06321b543e6842b019a113415e838f14fe1a6a307c82103de12e40518851100e0c6c13e85950146155c428818b02a61ad41c7852b12921c7a051c85b16de183c42e84b90bea16bc2eb85d5111a113436a83a107e60f9c4cc811b010f054c4c080ed0636021c0518011046e07e4127460f9042183c4304acb81aa2b2a307c7eb0a2207bc42b83950a4e1c7c38e869f0dee183c15a8b778f5a0a6416a883896eb1fac41081ef040a0a64162882705692dce39f869496e311242d3852696df216c2fb85fd0bae175425e86d496d3216c2588b6896db174c2db4b6b8c9a1c32512ca2506e52da626186d496cf20e42e3884c96cb0cb45b1c19306dd2d86231829901aa280c5afc919056d2d760d1891c96b70e54502896b0a552d561358b5496b307d415c4a79855a29e25abc2af02620bfa5a8c5bb01b22d425aac1d304692d4e23280cf032e043c5a6865e96a30cbc41f4b4f85320cbc1634b4d919e236c3074acb83de2b2c2d485a713260ae2321c145028e05b4038c0710c86191a365c3a90d961b7a565c1ef15952d2e332870f021e290c27d4b49840a27a429a8b478ca21a9a5a2c44d089e2d0e01c83a2940f12dc5034b2b8f1a0fbc446454d8ab62caa2a3c54d0a8e165a5a0c2a3054a188a52fc2930836297a59fc4e3124916ce2d984508b13162430b4b3d8b7a0814298857915f20b1259dc29106260df259ccb350ac21d5e47287570bd52cce48282b494bb118424b85ed0eaa1c64379874f072a28145998b130886157c2ac85ab0b3a109421c86e514ba07c43164b37958624144ba4b358ac22aa250dc44714360442599c3950a46169c221466f85c602b417082e30a7a04a433786e49403033c0cb8a009627108c2478b130bd92cc63e4831310051bd632686f4831b04840c68144965f118c50148fd892e23f2589c7550de6110a489c8a516250a3e1478912965b10942234b2b8a262aa20b1c32702c60dba143c25b050d0aa615484250c89058e0b182e29653097c36e4b278a26148a4f9c2a113e52c1615080f916092c962c285db0c292c8e36f85150c4d2c8613d833106d92c7e3438646963b1c5c46d839d03e2284258dc28312952c6607e81128e5b0a844f4428781061a4c14343c187821cb258bc423088515f62be8608962b1e7c447894a96271e4c441894a8dc30a0c0cf8372894f1b842534b1182d60b8a587c38306fe110a4f2c9e50ef52bce28a8af295bb2aec56e894a83d30b140f482c6961b067c3154b0b80a207c410c4b098b46173c2e883df0dc92c1e1cd8566960b0cdc1634b03818e111a580c8ad002a002c009873695ff135430543ab91460eaa4d8c5d70baa1ee400589b095fb15bc54f4afb8baa175c5504af98642185a57bc341067e191a57ac79d0dbd2bce0f0852495e30a7414f81ed0c4e2aba577c057033e04524d8c7b90baa175c4d84aed833a0dba56bc3df15ad0076109801d042d2bae19489b695d3122427d4ae7808200fc0894ae587b60f642254ae387160e342db4ae187fa100427f4adf87c2112a1efc44507be111a56bc6290dfa12a223bc423024e124456b847695bb0e0c1bf844695b70644193836e95b309ec192836c95af108c235844495ab10944e7c9cf01f92b4620184010c0d2b3e1538a5c88e3173426c847094bb078428a84390e7d01be03787ff15a2193c52e4a9d828e112c034838f007929ee3fb8ace94bb1fac3fc8ad10fd20a843d287ed0fce29ec06a8801118e17e418b82b70f8a1a7433286f70e1e2a1c3fd84630332126452e810f09f610845214a7b8b9a0ce42dd87f905421e943f380d514f61f1415b883f0d2a1a7407a89310dee182c26a84590a0e108452e87fa94f71e943fc87e701aa1fdc15b8a7b15392b4e06a8ac495a31fac3f387f90f4a1dc406a82d30fda240c34a869d0d3624c437b88e50fe611943fe83ad072a14444fd8523084216742d185570bea115c2f984d50652182a567c00b002a004c371406f80de22dc3e08863106a0354481869d0d361bdc472889d159303540f78abe95870a6c54a4ac18d760db2448c42309121112238c33d0c1501be0378891108e11c4169887088e32174417829b0f7611c40f78ab992b60ad2238c8a308e2205413e89b706e60c8419481a30be622e445985f50c3215a42b784e10757002c1d54471914611c42b883190bea1f6c2f98a1d8652287254cc3210af2185a448c06f11222a6455c8ac3158207bc5648acd85a620e2565c5270e3e1c7434f86f7057216ac4fd4ac985362a5434e869b11ca1bdc06a8abf05a62102560c0d510a220244f581e71581) (q (ReplayFast.packedGroup 6 0x1aac32446818d020ad2609c6850425304639f8714981f08bc1814c0d864620fa605c56d0bed275634089e08c7b18f43ba42478b8e0c8c4ea4245920a17c211ac39903ea149a039c8b1002a004c376402f80e6001c01d802f048a090412382ff014e0fec0a68138826f04dc1578011000e0f4c3b68235060530261ca84468d97135c36546f58dea110a603c317099217f25a2c92515360f1c23c8b44980b033c50645198a221462601c411034a1402600c30d026205725ffcbc517092ff61c9839911ad2fee47a852e97f3177c1ab861697ef03643d44bf3892e2fcc3784a4791b623e45234bf5898a12cc0054bf38e3617c25f8c451089e0fbc1d14bef8a9616da544c4630536035424b8a8897db16e4198857f0c112fae24385f897d3121c3a84a8995120aea11ac26d04690d3e1a783698b0e185a12cc40b081218520e4c1a506d20b840e4825911d52f9e0d18bd297cb13842ee861893ab0a844f489d50bd92f8e07389a297c3125c2f64a898d3a234c37b875515112ad655a82bc932711944c94bdf800e00440fc4bdd81b203343dd4bdb893a1d42519c5c114651f6644f88b9141e20da2f7c8cf11f20ad42d285ee8df71f6437d4bd9926e13da5ebc42909722d125eac29b0b8e29f25e9c05d08ce0452138c5d90bc62c020ecc26d04e207625e8c3d5002600541c58389177d2f2e00a8bca979f004c00580ec979b20140f387e89797004c00583d505622b8a5e4c9ff0bd12f1e0f7829f018a0ae25e2c5c30ab217aa5e1c4470b4e148a591c51316452e1e2498b8694070af415a80c901ae169414e89b50c4e17ac24984a514052636227844d01820e3c4c64bc184ba140427d809b02ea18aa5dfc4e308ad2ef612f825b0a612eee0f281f50f3a188c5dcc0c9056d2ede15a85a90a4d2ed60f28626976707bc2954bb1899215bc2fd4baf836e06ac0464995932a18222aec5c30aba17aa5d6c1a306e52eae24b846314692ea638d89cc8ebb28f43ae8906974f122c24d86d2974b08040ff88ea9747061c0844b7f856e2dfc2f64ba1892e28d25cfc38f08992e76271845708ba16bc2188109030a18625cdc1a31733118c24b84fa972f2d0432349558c16255427d4b95885224944938b6f030e113c23c84ec972715640f088d6972304445c7c0c701a6188a061c10d0186189a5c6c0c102192e2e3f5875b0bd9218e102832f0b761dd442bc6a3119e253236ec6dd11a61af459047eb85321b0434f86ab10c60db2051c85701461faa5c3c5c50bd92e162f685eb07ca2e0e24586de90c70b1410682b4844316ec2e0829910c60b1410682b50d2a234c49887550441218e2e086a30d4a23e43b182218bda13c451e40a39042088441c80a310c607bc4a686950d361c8431a88e5170a2e0c5c386330a3e21845c4c5bd040a277c1d78532970f2e0c1c784870d692e1642e83951707149c2888860929307bc1ca89bf14b91e061b6837316ca0cac0d2894a8e170a0c0d28372844320843f5885705aa1eb43c0885f08ce0b4c42881a300ba028c431870b03de088435047819292217442b8781075a0b543d6805d05a621440f78429124e03d45c18a2f018203344a187cc945f28bc15e4b838316065c50387cd0976250c22680eb07451c2e4a4885d05aa1eb43c087eb075a2494271870b10bd2e0606681970d431a8415e470b9292217442b846705a621440d1878100ba0eb40f78429124e249407a84d50226197c33088cf0e160af427d8b7f8182121c2274b7d857a0ad4565c0d10f3928d606a8a350eb61d5434f86f312cd28d606a89b50bda2a542d18a349407156436f4993872a2b2a4a4c2d50f5a1fac0f7894903f524e60f7852b137e1d5a488c9930579214e06082bc8eff0cc4199894a8ea324e42f646af8ea217b211bc24b0a9208da1ddc1991221088642f81a310ca1704501885d0852017442d877f10a6216406080cd089e11443e6848707de12cc1c785ed15361b543ad87550eb20e9c29b86c10d5e1c3c1dd8b210dc2088427d4a03892e03542f687550eb21bcc5a5842114051bd637a83be950b0adc54282bc96f70e8c2264b79955e0dba5bbc51116712dbe22d8457030e02cc08449819302241a49dc93b09fd24de49b8442959b17245664b6987321e72566c5cb12952a0607a845c94ff12c4227437b819a0dea079c5a70a51028e42b8a7f0f5a03cc42880a310be068c3f58a8110422b3443285f30f0207bc563885d075a249c21482cf059a2db430b854b0b1a2da42fa4acd959a2182563c0d5158d2b3605185ff15021e0456685af0bae0eb454d4acd81e62144051885f10421fac53f87ad03462b341b9827d100e15c42fb83190f9a03340f782bd0d3a19943338856959b20843f58a7f0f5a1aec4678717159a07bc5b74b75819a199a5b7c2bd03f6033442e84c70f992b362fa8557159307bc4e84a8181e60b6453fca7f10c123b6244849511d929fe079885105aa1fac41088390b7a08142888b75129a0c84197869510ca17cc3908a810c2d279e0f7896f129926960ce80d906e626064ad82b6929b0a64484485590aa201a48fc0cd05790dee15e891f0ccd03ce07982d70f5903ce1bd87ea81df03bc00380f286f70dec56645958baa17da1bdc82106f6030406680d50f9a269442e437b90ae028c42f886110a621644dc829908ce08142de805d06f6) (ReplayFast.packedGroup 6 0x5543be8845100a01a414a808102b2047c03b884f051a0df441c8321016a21343f4881f03ce2f521bbc41b109502d60aa85f30bf101de03481550102057c03b8159052a17fc05a884d0e720df4552813306c902d60aa8081100a0b5c40f87ab179a25e43ad89a30d3e07ec4234081903e02d44278081109a201406089d6816b020440280c10efa2114146883912061a6c47281f3109a20142b089d1109502060aa8aac80d3207c53e8839108a1df40348351109e17341bb832114e603040aa829b12061a5435682e3023e056c019808107920fe41f68597157a162a034c80514e629f441c81550efa21141be89d300d2002405a884d0e82207a078c2d701e11d063f480c103d615843a040b58bfa1ce42b78aa5010204bc0ad406984ea29cc06082d7103e1eac5e682bd0d3a1a6c37b868f11ca01a439880eb108e2afc420406994e620140aa8007016a056c0348081047e0fe42b08c07109929f6539880517ea2134422877d051a213c060881f13af15840f989d7057929ce0aa81590efa21145398349025a274c1be4a7394fa05540af83f9180e213441c815502be29f41f683f900d205644028c2d03020df413a8a730fd130b63be884513a602341be8abd84e6165a53ec15502b2047c402877d108a2af44e9837d06420d441a4884f1072173440f81f3053629f255ec15502be0564034812d025e06045528839100a0df413a87e90e722134539c81f179a0a6c487869b0d1e158411f47398ad217f20aac155103d099e30582670c0d1656041873882ab055442387e91082264c16b87aa82ab16542438c2714e630b42d881550eb609d41488685179a1fa416b8841157a1eaa616c77d108a213c1a88b958bb629ba539c29502ab05543f482d706fa0c842ca8c270976179c243877d108a08ac539828d075a2e52539c75b0d3e1d3c356883916ce0a6c4f582e1056a201410d81db0ad60932115c77d108a25d42d88a73107105562ca877d108a2ebc0d589d3029a05540db8487185a08cc41c829b12ea1d6c34f82b5186208ac5e64c3183b6092c5e64233869208cc17d4c2f90822f4c3f44c2d8b2a309c42381b30f5606ec4248463090e28d2615c20b0b2d30a646d89728b2b165442647918bc21e42539c28d109d165625a84c914e616545524c27898a12cc5524a7387ea29ca612c229049519ae2f1813305fd15262a4866a97eb17642fb8b898bb215bc2b48aa5159712d42fc4a73896a29462b48aa4931315a42fb4881886229423afc3010cb603f220dc5110fd22ce4402416190fe22843c781ef02c219dc3af86bb06620ccc370862b13121d6c34f8b7c82c307bc0d1810b10fe22843c785a50b7e171c2e185c5056a217434e88d30c6e1af43aa8bad0dc209d413d827d102a05844a5816d8abe126c2f8416186420584196816d108e0aac44087db061a29c417e82ff02660eac20d899d8ae627d220dc22d17be106c39e4881893a2f740a2441b84522564117841b07551d7e45c81ef064221fc45188a10f1e19dc35d8bad0dc209d413d827d102a26744698755178a17ac2f685570abe127424587db12960584193832d10ba211c15585df061a29cc17f874316ae0bf40998881045a1d7c20d873c933b22e40f783210216228c450878f129a0af447182b5108e2f7442e8343052e1f6c2ef816114e60c3417f874316ae0bf4099822d0ebe1cf42b989f50837106c01749898b822f144e685ed11ef157c245894a8e1b119c02e81128cef233c47c82bd056a2b2c5ff461183da077c31341a78cee069a2d9c9c113d109c62278bf517e1040e0818834830f10a44928b6f030e2fc400381088207230428887ff075a227447b80f503de151c42681030f82264c45b8429124a0b4c13882cf10ee16442d988e50a4e0e3c226850308f20fa454d8b010bb6185a2d9c40d09aa10a438689890182113c2438503117a119c0d184f884e31ffc460889d11ee03d42a3884d05a60b54138454783de144414c85bd040a0b2435186a70e2e18d432884819712149a138c7ff03de23041d6889d11ee1f0416c899300ba041c08282cf059a22dc21489250b66120434d898911c603040518b2b04e1120624081ef0a2218d447282191592149c13a8557071e165c2a3844d0c222c0425b84ec8b671f044c988b7124a10a402e81ef118214442db85b3131218d447282191592149c13a8557071e165c228844d0a9611e428e8b010012131407645b3924a10a406080cd0b6626743f083ef08f212ec5808a9b0a96185a5a7c5bb169d308e28885bd040a26e4559853291ef22741d6892708b622dc21088c10ffe14441ca8c230f820b5442688350b7a0a644a681ef11ee1a52611c993106930862b9856b1601307e099815c901b04cc4064c1d8be612c42fa46cb87021b2a56ac38315a902c606380b0826f003409b493f885224fa60dc5df0bb6177436a4bc195c22f025cbc03f172d2ff61bf8bfc974b010c5d248c98b7a23225a4c5bd169111de2e88476834310040d046cb88021b2a56ac04115a92c564578b1490fb0ab443e4b138b8a2c4a3b6c7d30ed902c615280b0826f178c09b428f86260a3a36bc5710dad1b5642d86d481ff038407f42718bc209c21d6c04d07593066186815f02b201ec09886ec982f069431540739162002c0394b9780ae01445cb42b38532035415982c8982b)))) (q (q (ReplayFast.packedGroup 6 0xb543fb882d108a07bc454859704ea02242f788b084b322543fb840708120962045c40708120b5c3fb87b9105a22544c9808a84b324943c888a281172494451408981160224204840b0c3609642ef8360879b079c15e406180c2190431543cb84fa27821e1c13116ae0b3c05f423184fa2eb20ecc1a50c5d04e610282c281770a8411840658fee01942ab83cd07860764409857710b622a44168ac90e3e1b0434f89eb014602ec1908345136e21ba05dc2ab0bb20f2c045808905fa0c1418881390176004402582d090b72114454882d05320a220ecc7f7079615c40ec43ed83de08520eccc210aae0f0c0ec88b104b2306c4548303105907664e687550e320764454423d85320cbc4bd421b8da609e4140864680cb0f2c1e6821b00ca1b5c3fb8557115222540ec81eb0e3e1a1411e886f05a621144ef805d05ae1ee211ec69103d609f411e4065915a0fb4454855700ca1fdc422885b0eb61a7c4a6882c90b71fdc2f585a5051220b23c8c99310590196204840b00ca22c42e087f7105a1d5c56443ed90b6155c454882d0fee0c0e0f78ac911ce238a144c1ef13762b220eccac9105906ae26484b500290606186822d0302003c0ec81ab05120bd2124cba9159106060d5830d001e08b40ec8181026a09220c0c00f06060c340ec81ab03020fb44b4827506421fb43f4828b025a055c06087e706da0fe64ad88de87db08b4124430383560c34007822d03b20bec09682f5851609220c0c22d061a003c17a818105f604b414542f583560c3411681d9049315cc128418183560c3411681d9030215cc1294181801e25a413a832103560f5c1fc814f061a07640ed81810b7e177c17a815b02ae121c25f80c104920c0c411887510760a6452943038bce0c0c3c88833103e20bc41b855907d91e461158ac087db16e4288820513c219ec33e87211262236c299860b140a1b2a0d5c30d001e00240d5822d03b200543c8812d07da003c00481ab0ad60052165c1ef10650b0e165859f058521a634d88d311ca1d544f1476d8ec218223a1c0d5092e118c2f4875b0eaa1a7c379897287f30764116800f001206ac18683f904a609440ed8275026a0a2c0c082890bb2268442688350ffe21dc2f788c08e8316a42cd82c48bdf0cbc2f7473991e624c45a786979486182a31fc99310d5187e30f863e8bdf27844a98a6687f30fe46104555890e057a0ecc00f001206ac186807d03b221f22a4c5d912810c0e1818549103e1f9c51588328a930db42f786ba86071ffc4268a2b11810606156822d061a0bf4181818103b2003c00481ab0516074220dc89f10022f9c3e1414f8852053a124c7fb106221241bb887283b308b4007800903560c34156807d00ea00541a489ad0a361e442f081810e860d8c0ec8273049215521fcc5750ada00520e8c2510ae61d220a7c3f9045a003c00481ab061a2fc40e8844d098a053c3c8801483a308b418682ad001e00241d183f107de0fcc513825103a225a40ad82f50b6d0fe6116800f001206ac186887d05f6131403e812d089a0fc41f6c28b04a10de60668197130d0dde1b6834792b62532136c5d3046717dc1fa85f884630ce44bd422b919e23e44da82b6836f12c42618aa481af035c3ce41ab861a04cc2f187d31351055606a844482a3034c58e40b5818e26ca034c34705f500f6034837902aa01a40c581b303761df44228baf0356274c01e80b5045620140ed883913fa2d9c40f829b109a0ad446987550d3a199442487ab036e2a242f588470aae08c4137825102a2268a118c8490b2e30bc10580c107ce1152115c0b503ef08e40fb411f8182268a05ac03d1072055440f829b016a20145e6811f0bfa21345b382b511a61d544bb411f90720a6c2ab8aab109a2d9c4e482b4816b00f441c881f053601a40dd88450efa06ac4e981b7175e1fa40f782b50d36239405a85571592212a05ac24d13ea09bc6154077892e2cda01ec77d108a01a45d78067109e01a43be8845175e06ac4e98077103e2f3401e82fb046206dc11981bb109206cc3d5818b02aa02d455285e30eda263c5fa82970b6a213415a880d0d3a13543878b99108e03ac4d140b580d221143be81ab13a62ebc03b803d05f608c4520884b0fd2207c0d987ab02aa21044c98847016a165c5c4884d0b82106a05ac3ed07ce057443480eb0e6100f6034877d108a2ebc0d589d300ee055401e85fd109a019c42785c106ed02061d6845e80cf177c1a7403d80d2052c098813302921df44228baf0356274c03b8805037621240d981b7031605540408aa50ade0fc442687ab103e2f340fb80b500ce00f4398823105fa16fc1bb40b5855a114c3988847007a013c34b40818aae17842a48569052e21341a7881f03e6213c59989cc80ef08a417d813302960204128406980d22cec03b8069052205543be8845069201d40ad88cd026602062b9856b154901de0aa807702b201a40af8075107227f4426881f16ce0a443be88451676047c14d832103020b8c04686b10d5a09b4469874f056a17ac0ed8a8280ef01a40aa89fd109a20e45b3881f05360304481807705220df434a86ad06420b84171807d0066234c3aa82d70fd21eac0408841027a210c41e85eb04560f9429e846f1326129a040c22b092e211c2148b7a80ef234c3aa86950d5a0a440ad811f05ce086c48d825080d3) (q (ReplayFast.packedGroup 6 0xb4204fc15902ba05e404f81c2802f004c0058015002d2a2600980151507002c3814455898a115253ec8690569054e2e984e3085212e449f845911d617e428380b302a603b2539c0b301d9299607a8112948b177c5224a53802a1ada522c2ab0b6d28ae2b48afc944f0124026845a93db0d7430c861709d627ae2c3808c93c71ffc4ecc9d71139274e4e9889e93af264c45b49d39002264c45c49418be625024e4c5f70bf216342b486d708f218524ddc89d12ca203a4d0c1710225263e2de889a91471f6c40a889586322592044c8bb0b7a2122038c071011221f63f485bd0ff90226085807105b20d9c0448681132626ea340c8470b7a22d2038c08905a601c4438840b8c7e1fb2038c0890b3a167c03887f9152a1a7437b82878fe606ae232840a80e302240d580710bce0a1c1d6815510f90a1e2cf81ef075a0ad414388d30346058435e836e850f22cc0aac4e308ae11742d782cf135501c60d5859d0b3e01c454a869d0d361bdc4728103075a174c340848702aa228c23182868d03166c4be85570ae21c342924071811206ac2cd859f116e22843c78897116a174c0f7805d05120ad434085570d3a1a6c141827d04f625f42fb863711ca20542438319061e08d429387db01460f840668197028e063403842879132138c4d582cf08b9022644a80890fda1ff416985bd0fd1022644a84290356042c2cd859f01120eb44dd8457030e138c15f82d3134221b43c1846703de0a1c15a80c10d36114447289ec811310a404481ab0216166c2cf898f03de0ad434d88e50a4e0e3c22883ad16dd263e08185d3131d26ee435889b05a616f442049ad897222c24d0c87312ff0b4c4244895934206ac1d688950fe610a4493845712fe03d426a84e30cbe1c243fd81a308ce043c27d89a98182106a44ac9a110b716642cf81ef056a216c44a497f8b32167c46788f916fd23a6474897e9277068c49d836e9343040c0d580890ba60d9c08582d9131f23a41d6897f8c2e23de167892691d3174c2c2858d0bea307426184c7002625ec005801507aa0e2c5f841878852061c22d47f78ba60c644a0470d83e607bc3f2441b890e268a1e1cba308ad06ae044859f03562074400890f07861a6c46288e50b362cd21e1c089078622fc0d5881d0b3e243c34d88e5083622e404488f6883717cc2cd88d50aae2aa21e1c089100202240d5881d0b3e243c1e188d3109e1af4169823110f106ae04481ab05a6213c1e1c0890b7a230a0d5c0891002042c16c887903560f0c4bf80890b5e21e42cf81ef112a12ec3f183ad019a065c44f845b00ba03d451843c3811217cc46282bf115e223c3cf8599117e068c0f788e90cee1fdc35d865f04f60a0c1b78343113e05c438641ab811221e408582d91002167c20d88c503561f8c0668197075a227c02e8a31132603d449388b88357022443c81ab078625fe45c88f79326227a1e1c4bb03de22520d5c0890f4222fc5d588b9085223dc0d5830d078506ae47480a280cb01940d5418180ca060217ac06505e909c6032827083a301940e8414f80ca053a4bdc065179d25de0328bd092e701945e5496980ca2eba005c0650015004e032801291bb019446e413580ca04d23a4c0650e910056032801492bf01944b4435d80ca0d724a9c06513590d460328350851b0194146428b80ca0a2a1a4c06506910236032808c9197019446543c380ca0aac0c083c315c523de21488eb09660eb454d43c38556038c1e148e983460224457888f0f3e16642cf81ef11c619dc3fb869511a61aec13d82830d5a1d540b185eb0bda2f1447b441b811221e4400859f1186259418c87e3019a0adc34e8665083622fc144855711aa22e4500889e88370334044810b083511fe47482b48277055c0af847f0275092e03e824b14ea00dc0af445581d60e8422a491b80ca2994009800b07aa2b8a2a4c3110a9123ae2268039089d22c6226844f12fe2d0a01ec83b007a1f2a456c4631153119444c48a38b3a11940aa4089811216e43fe40b7816e0ab4398428780ba166c2cf82b90d3a1a6c332863511ca027408881150432085459a8165050d1a6634c82b4912b10a42cd859f13461134060838f12e120b6217880c811302242dc88750b7616e4416487d83de16742cf80d513260ae444e88990d3a1bdc597482d85a6212a302c0ad0252257c07e40898c0a20b42dc84290b36167c16582b511a626343aa808890df10a44c6485b91a6121c53b482d905a16e44c988b4905b16e444d45ef818203542f746058c0a16e4416859b0b3e07bc15c869b11ca149c1c786b5116a264c44d482d8182035441648459432149a302c6050206121c25c85b9113622d406a846514891a062cf86810431181630285b9117518162dc860508ce226a302c1ef0c0920b64d188b48c0b068c30287f69027259440a47f78b3e2ae41b946058fee068c2cf82b50d3a234c38786bd120e18141edc4fb07b613fa3fbc28304f6068c2dd859f056a1a7446986650e1e1af45738ae1120e0ccc3028aaf0c7213fc32c86e708262f4c02e80c516311ee632c80fc8f2322dc3f084c509662c02320c5d90bf117be4d188b68aef0ca41b7440b872a27ea204c30b0bed101e19089d8880b071c475425987b6252a06bc0d70579022e308879d01960ada044c4870b610196202840b00ca022c43782590f72) (ReplayFast.packedGroup 6 0x17341d587650c1620bc47a88b487570a8419786ab09a50b0e0ef8267862217642fc82330bee12d42b483aa83bf07240ef826701460a8419782c311e61ae4575853f8d96200c4b2847195f62a8a161c9e91065099e0ef83110bb21aca0efc26709b2135c20081c9065e042c14c8ab9014617343f587650c12077c161858313e627a429f8649070610944e584708a7f14fc26e873b03b207bc4ad41df8b9a0cbc14c8a970d4623cc46786790d72240c47082e305c22c8406581df0a821a2a55cc5d906220cbc14c8a9718662a2e0f78299040a299c28886a30d4e233c38b86511372180421c864491eb0a6426a820514ce0eb435186a708ae194421085110c021912133c1c9065e099c05182a10b9a182c3b286ab13d21fac41946cb8632200a133c1c90622176413386b3976217e42fb84b50ad22a8232bc2af0262303c0094267865e2c742ec831104ce2594386839b1031099e2ec831112ca0cbc58e870d10161dcc408826705822062133c32f163a20443b9880b11da1a8c533881883930b5442387cb04ce135416a888109b2195c40f884d092e1704421883d0ef617b43ad86c103922c8405186b3100a060439880190e16022e2e084970bda1d6c3608b210d3e18ac04580aa8caf207c5fa80a30d62201418c857112ca17f42ea8ab884cf0b5432b881f109a125c2e08843107a1dec2f6874f0eb624c4360826703de1c2c0554657903e195c5fa8c208d27109451b4657908620f43bd8b1d100a0c642e5898f0145172e2e6860b03921d922b3c20515150a1610280ba8107020c349828487f303641fc836e887f144410289e902720a9407a80fb08ba195c1d38b410a6623d41edc1f1185d0e6e53385110d46233c38b89b9087e149a160c32f040a299c28886a30d4e1aa447986a511b61c5c328870f0d721d8c56485270a6614c4160853907361b2a1e0c3c10acd040606f81008583182c30685a30b92172c2bf83db03260b02555c4b1155504fe09f84429873036446f41d983260762480c9010b610b0e0208043058530de0968158986b00d41d14c3392ca20624c7c5d912c904061578101131d2e2e487880886c7170424b8b8a82f705ec1b14afb89922bea160c1a50c5e2b3416084f707b2110a307c5f70bf2155c243860f1765007639088f3065e08144f485b30272232415182a502e615fc07d86570cb600743114c318bf208cc2fb84b50ad229ea5fac31117e930be1ce8526834315040d04c2d872a203a2d9c8f3126216ca610c32f065220e200ec301050600724c7c431131d306e5f8803b08a12e9e5d38646982f0a7414f80dc97c3171c5e74bdb894600843ad85b0979f0a6c5e7447f8b4a168423f4b99861e200a4e0c36f0d721aec49888cf13820ad2429c69f10a61142519ca330d0f1d6c010c6c10d3e2ce2000c1e704fa2e640d286470d0e00043ad89788003000434f869100420af25eac1e7130a26da0e4c32903912ee634f86c111421e3c43f8b388c4304b43104b39831e2cd659c829f1771063e590818f06de2d0c1b942258a222cd2010c0210449074e15581d28d67170424b85ed0eb61b040f38b99034a02aa0e4c29b0d821a7c35981c906dd2ba6279836e935f135c574495b92b615da3a6c723072a26ba0d8c38b0e9906a60d481b095ff10842d18aff08bd2f463048bed0af60682300c5a10c0214c23b6c5170af619143b649638946258a5e7cb7311c52f2e18c89650ae217542eb85fd0992005a560c5d91581259e46788db12cd2c7613e8b1c975f0db41b78283034d18860d4815684d7132403941d383a609aa1edc37107b613fc141862094c700340988a6301192ea62b78aa083a70b440e982fc84d70b4417e826b00952e8e0ce8bda973309f41b94b8986da0dbc13e819d0f8d2dee072871096cf0c644a04b1f963e088a5a1c283155d063e0c7819b0c552ce630880d6966f0ccc5b140d781ae0ad20e4c8e312060db40f681c891db0e5438b88db03de149c4e382dd0a26145447649c7872a1c5c46d89c714092cce0c984fa922307bc1ca8910965f1d943b0869f0e2e2eda4adc95b11c52c761b686b90d7624c446789c1121d2c660f38b390ac216a453e4ab184fa2ac24b1c0d90b82192c2d589628d63079c35840ab8b82125c2f6875b0d3e1d3c49882b5057a02ac14e80db0c46189c3238aaf09b228f20e4c0cb03911ac6471895b15d511c62e6829b06520b8c35886ad0cf2234c35c8761056a2c841b784710c22305a588c8e3014519be588866e931f04c405f46818d02186243ec4c30b3f002c00a859e8d0313ac046459b8bbe2d5a038c59b05ae01c416986808eaf1d5c292480d8bba13a430a46818f5616f43df459f80261cd20d8c1b10119166e2cf82d9101a0eb443e81ef0b360e3c1ca86810852249c08b8450901b263c42047458e8a2032560c30f0bed25de005897694ef205c2b68016947316645f049bd8ba6185a2cfca390b3e216e1d681548b3f28e453b82d500e216642cf87a50f7a1f0453682b510b6234c4de87ba94ef01c416a8a6d0b360eb43da83950f7623a616a85d30bfe23a24dec49714ed166e2cd859f137907260c981c894732b0451c85b90b76212a580c7c30b761eaa57ec19d15892b0603882d50f8616e43df4abd8ac218ca55cc4b509922a92556c2e30c0b05ac3024aab8986005a554c3570556))) (q (ReplayFast.packedGroup 6 0x220c452811d117a170443183ab0fd61d6c3b289cd0b62182429c83e508d61b7c25386dd1669047600088730ff60b5442488bb065e1e4c44188a514ce1a8c47988cf0d7226dc40b8bcb16721f7202fc00105aa017c41888b3117a170443987fb10920cbc44187eb10c61d6c3b289cd0b62182429c83e5091e2ca41bb40e18e2e149a02fc001116621cc16a88310ff621241978299152e205c45d82051516134c2b88ac110bd00c6342801c80030b5402f800110761fb4018887710460a640708429089e121c0f7869881ff26d44f440e190ee039c070849d0f9d03860608a608063017c00087ed05aa20ec2148823053200c4190833910a2176407f80c101c203a439382ad06c6075c43a8305184627141d3892481ff208c21487ed1346114425884c3153e099408e872701fe13b4440411d83de0e3c01d80350ce62024487869b11ca2582018c0010fda0b5402f8823107600c4060842910ea04740ef403180021fb416a805f104610a441d803110a217341fc81b791e624c434b87848063268c25884c3153e0b54411883b036e1a5414c890f0062076440442658a360d8a0ecc5d512c906de21482d51076047443a4031861e2e2a000c2d500021fa419780310ffe06dc13287c4836f0004018805f01ce1ffc2e082d50fd210a44d184870fce02dc023c74f0bd900060188001008e0b5440f832f106a09943e4404785aa017c0188001103e0cbc2148835036e039c4d184b3098a2a8429b882b0eee121c2148451144e0cbc4db880306da0dbc590827503b21cec02380a30b820cbc12385ed09ba2652023c101061a053c117838700f61d22000c03105aa000414b832f05aa00c40008297068e2bb402387e0852f1dec41e8843109a28cc3e54253829e0c342da85af085610b41c582fd08aa0886117800a808f0db4110836e8003017c073813d006210d416a810b1346121c0238321065e0ca419983311842213461385c10bda17843ad86c10d3e0004186822f05fa0a5c4844001908620f43bd8805179a243c0008c170579011e02f80e7134612cc262842900620b5402382c304a6028c2e680b707f31a544a6425381ce10a42288a2702020c340a7838700f6002c01d822f0ad6094a161c29905861ae435d80b7119e1704487881a858726dc1b6836f0442206a023c487109a16c43a78931078228f2018c2d5008e1fa402f89a70f8a00c43f3404780be269c21482d5008e207c197817d036f1ae408e883282fb2bb43e4411d91e616cc5218138816f0cbc39c404785aa017c05b89a7036e1f7c018c32f085206741b786b90d7623cc4678b4f11be03d406084591346114423c84ed010a05f408e8031008d06de1978a670d4623cc46786b9171215c456080a315da1e1c47140b7934e1f2c421883d0ef610a4010871f0586308442581ef0bb21444293898d071e06dc22880e101d202dc4a887308587269c3e5819d05860f0626a83ad12490d8e156892e858707bc4e04265833a1274480419387ba0f0202fc05f10e2064c16a883b10461fb414c878310ce21b443a886b075a07bc2888547072a0b0c07a85270e46116c47285670842180c2d641df8d2a26e20c9c05f0326208a0e4c5f7096a28aa0c9c2d500be21c43f6883b10d61e0c433886d10ea299c16186a280bf0b540e487e90ff20cbc02f819d07f21f9a02fc2d503921fe4085805f0ffe1f9c24b85c10fd20cbc2f6874f0eb61d5447989310d821bcc5a7823d147a18241b78b3704ca0694279819280bf07243e282d500be1f9c3f487f9065e135414c87fd0fe60eb4288839508ba115c07a84210b5e1e1461886a30632191438689be80bf07243f381c90f8a1ff40e482d50fd2042c02f41938ede1fd4315865901f6032c4d9405f8ff20cbc0ef81a503260a643b787ef0fea1fcc1d68511072a11841cd8363092a13d420786950d9e1c5447082b7077e08d40f280cb0c3e017a207c29911e61cfc11e820915990d8e23083630dde110a1cdc4210b46116c30580f50eca1aac3c2436388c206940c9832f11e624c411e860b0412168c566840f17b1077e3f9839508c2077c24389c115221c320efc95509f6168c49b41c98392077c1b1882f065e2bb435c839191e6299c45a4363833a0cbc1fc849906c6042c419820509b213541978777104a0e4421f8b470c010d8e197836315da1ae42d988b486c70d8c24c832f033a20cc2d988290e0e118427d4363865e067414c89a51382083431e41df83920b5442382d5108620f43bd81df109a28cc40f41df903e067406c8ac51562028c2788804839307240ef87db06c61f241cd87de86c7077c0e487c90fb61f443eb876b065e0a641b185cb152e1f8405187c709e31764160c30f12c9077e0e4832f03be0b0445b85c10d1628f4304882f09ae22dc450887f065e218c3f5875b139a16c429c849b09e21b4c31e873304021372345c32f0eca1fac41742c183be0724160868b106620d42e08497072320943bb84d5065e20a41d6846108ba115c07a842102721a8c35486a511b61c3c3b1844318060e445e8468b86c623041cdc32f15150d8e1978362858307240ef82c1073620ca269c5cd017624b4305439b865e16cc3a78835092e16c2160c3ab11561e6c44588c103de0cbc533839b0d460b0c16043ab865e1fac3b28a3c8587118447641df83920cbc0ef82c30146) (q (ReplayFast.packedGroup 6 0x20a402e8990839301bc014883103921f245108828839300a407ec4710d6501be01480010f5100a600080290f5e21cc438846300de2e8443b408b8bc604cc3e982fe80df00a40d080290fda00a404585e7000221cc43887af08c603543c1886d04761f3c0e4885105360ce419d833d05721a74332809d0c56196407e84870f5e01bc0c58bd310d503f606a826501fa2924088423b88c6035424c84550cbe199c43541c98bb200a418881c90155022e014808b034307bc3f6408b805200043d7887310e207ec34a869d0d5a24c43f6866508c603543c18867013a022c2438499092a1f3c05588510b9a0a6c4e1860b0c1209840d040ab8bb208ea045c0d508c6199404e86f711221e0c4368445016a10842d585a30c16182426c80ab0f9e022c42882e3138604a413086690c8d022e2ec8311011502ae0cc8b4a811717dc2ab828910e900a60008029011602aa0b0c04903a502ae3dd88b3116e02ac3fc8161116d02ae2e088a110fe1e3c483875d0d721aec26b8931119e23e430489cd0b6214e41f286df16fa1b7c0f281f50e961e740628980811700a404580ab117a0b0c25481ef0ff512a60fd88d30d7a12a437087fa8953234c3aa85b1091e27341f2869512620cc419985c10f26229431789130e0a14e420f860685871fec3c98883114a077c0f781fa83db128c48041df8b821a5446989310d7a1d54304836f16421b844e685b10322191c1f28539091e1b4a055c02901162eac3ff8bab13b1022e00087bd0f8202ac1998331092e16c43ad86c10ece1ec43db87a50e16022a055c4970b621d3c4988a3d09b21d64387875b0d821d9c3d887b70f4a2c8416181df011702ac0f6808a8053000401487bb1166068c25480a30b9a0ca414d85770d721aec3568931119e270c30482610a8221fc3c7890311c607940fa80c503e62a32254c8b30346099c3ed80cd09e60c3c25444f384ce1f6c06685d903462594254c81515621fe2237c27d03ce26141b5443f884610940944029800200a4203c7bd07bf1fec4c98898829f0f7c23784a88053000427980d508c6068c56980a300520cbc199843f061e0c4427a86bb0cbe1c241b9814f142604545708093155e196420387c715621f1227ac46301aa233c4b381fb093207cc3e3443f80520ccc19784f303462b4c05185d908c603540008beb12ce1aec32f870906e6053c21f8a12880f1264203402989e600040d1846301aa0dbc4c086b90d761af42d285ab05320a7414f8931119e236c330860b13f607ec0bd814f1426136401489ce89e7000427a8329014613cc18783110a361e9a279c329014617644b287a709e6146e3d18bdd033a2ac43d244f3865213cc05144f589ea000428d8319061e1e8c29687ac8a3713d4000851b0f5a14b43d189650ae217f426489b08a5b2f7457e4521899212d42cf451b931e13d600087a709ea1e8c28d83110a41146e00087a70a3614863d686b10f49146e00087a709e61e8c27acbdd17aa1e92279c5d909db2ec42fc85f7096a15a42cf44dd899215d42fd4455919e30a221fcbc10cb2101e07e8405853e099210dc46b0c150696531815f00f61cd20bdc38306fe21fc4fd87b0829f01043c78a150ecd00060008837012f0b54000884f012e1d6c34f894d1001025e2028001118a0b544278879117e053c0bd849d012e1f8a0bdc879034a213a0a7c299115e223c3cf855d029e126c245817b0d76233c486417b96ca086a0a7c55d053222bc447879f0bda17c42e285651002243c13e88d30d7a1e0204bc001103a101446282d5109e21e414c8097117e22bc447813d01ce1154243849b0916245c22784070d721aec47986ad119e23840ed814f10ca0c8c2e387850cde17aa0a7c7a1029e0c341298c190dda05ec4af807b1849101e073844f08420a645b2840710ca0c8c2e3836d0bd6200421f87eb0a761922203c7a1029e094c2038c1888ab23144278879117e0696457888f0f3e17b42f885c30b8a157c400894d11a61af45b2843f0f01025e0008837000222e445f809708c2227a04bc4050002231445c88bf092e21e416a884f012e1aec46788f9148e148447040978532125c0ec8265115e223c3cf8b6508aa1d3c3ad875911e61a7c38788e111be079404b8627065618ac0d28bc106e5115614c849703b20994457888f0f3e2f142f685f10b8a157c372862d03ca28244df443f850610fa10dc21b0f01091648685610489025e01287850152025a21fc27b16291016000883705aa0004202884f1002230c1d6889f0a8e03d4493440580020b54202411d81962d7c08e440f92de2382202c8b9109e0a6445f8405081e1f8c06c82b70d3a1bdc3ec440f9172231c44a44059002213c43c881d0532243c34d863503ce09f44f088c284b7016c5d2409786da0dbc3ba809704b610121fcc5c105320cbc3b683f90d2a1d3c47088df139a16c401280cb091e127c3a58a17038e1924355823c87f30a6419788f312621cfc296823c874f176418885f9096a13244c4801686e310ac53f40d78c8e18ac5dd80d683c7078c311436381e61d52161c74f0eb624c43608ae9147903ce38c86f301e6110a14bc4d91665076606d839d03b22464225426581961a4a0efc1a506e2026c28041d981b62d6208ec0cb1659017e20184010c190006000883100be10d400088730ff60b54424832f0f26) (ReplayFast.packedGroup 6 0x280418d865d0cbe198c11c86ad11b61c5c326844708ee04fc1df85ab032614f4170417d872a11942ec80230f92033c500865f11b61c5c22589831785059625e89f6815b28044f78a1c8077017c00181df00760b54056884110c6226a056c4ef03da1e5c45388870596212c1ca894d137e0cbc14c840f0d2a1a7434d88d30b4e145428988f30d5a1bdc31a88e50d7a2d3c11e8bb30402155c0b280ad103105961ca827d1322158c1b5805b02ca069c4a580d902f907b643181ec84b3215c53341ed83de0e5428885270e3e1a7c15e88e301b2028c01187ca8077077c3da805f000610d4536839500761a6c47285270a221efa01dc2bd11c62f7401d80a283bf1ea4001883303be07b441442238ae225942fe85d50bae12f455041ed840a0cbc1ca8511036e200c2b88ac10146173415080bb0d461a9c33c87170c8a0aa432882e10de2149c1ed838308ea159c130853d03c2011454641df85aa207a0dbc51104fa07ac42289e0815b2b0405182e105c6088c0b580ad0d12196407d417d892211220b9c94d0d2a23cc11e8201065e0ddc3058609050605cc5494169895a1bea01dc7a30047130405540038206000c0118169007605be085864e80771fcc1ca8b4d0ec21aec2328a35090e258c3e287f50ede170402f84350ffa0eb40be8bed0fca277401d836f06da06440cf808280770c8419480a3061a29c453d8573082e01f41fd850d074a06b4002803b051627d20b4c023000605a43f4832f0fea1fbc3b787fd075a0fe4210845709aa0e6a0b4c2d50f49008e00180231326224c43d8789113607bc288816903f61a6c0ef88e5086e10ec2934169946a123c24f80d503de07ec34e81df10d2199437b8331066615645778adc8047008c0014101836e1a52063c40109b1008e1d680230f6a226c16a88631081008e02f85c100460b540f7839516322cbc56880cb090e040426a83ab147a20f4063410188ba046428340cb8b821a642f685a90eaa1c6429340c783de0cbc610884b0ef620142888bdb0a4e1f2c38c81b502020c340c087550e6216c403d80e50aa9008e2e087bf14da14441ca85270e3e1c6434f8755056a0af42d885ab087a1edc3d8876714da0e5448889391626036c065855f0ab22c8c36f85270f3a3042001c0030fcd0076190832901460c34335816880070074085836705b20eb400e8023105220cc0be880303da1f244158777104a017c00182f10145000e2328395162601740be80c7126228f426a8a810a22000c06981510cbe0442063c05d0d721b3c3a786e115b62c841df85b1178a0962001cb130b82017c27786ad126228f43048bed09aa15ec22b842114361cfc06382a70c46000c37f868d083e088c0b782e485e327743bc830d030205a4167835306aa116c465828b011a10c41c5841d00ea029c01681d105e2055a011c3ad00be0c8419480a310661ddc415882902fa200c4ee816900461f220b4c77914e20c345508417097e01f4282850d09ca232c11482f480471194011401d8a3613d441988250eee20ac40f801d0b82017c277836f164200c448a8169175e28f40b287650d5604e2018c74f00621d6a28dc32f103e13d616a87a889e706445864023832e128c0118a0089b30eac42141598302057c0ac807b02621c42219c1310866056226bc5e316ad12a602e8216886f03542e085ed04561d6c35d869f0dc22a5457881fa886712bc25f83dd8cae1784009416996420dbc0b48bae803b1ae435e867f003907b60cb81ec867b12f42fa413f8a462f0c2d485a7027e0b8a0bec9790ac21d5438c86f081e7037c5bd40bf891e17b202fc5ff086a0d9c014805f1061027e0cf864680df04c404f8c01017e01f42d784330cad017e1b385ff086a00a43f383670bfe000421a802900de03cc41a833d0f52017c3e4817d03d61b2a0bec5ff06ce10d401480f3106a00043d4806f067a017c07e87c880bf118c09e80cf093205f41ee805e867b1ea43f3832910420ccc198832f08c6068c4158777086e0c4418787c91006033c24c802304fa0cf404e810f08e302b41b1443783d60ca441085d912ca200a079c3670bfe000421a80290f52170447e85ff06ce10d4014832f06660cc441580010f5201bc3f384630346125c2d8875b0eaa1b0431d86f30dc22eb405a821106c6044a037c5ff06ce10d4014806f01e50d8e020875e81e700041b180f3106a125c2e086ae81e71ea441a84630346125c3f38331066620ac41287770b621d6c360870b01e50d8e00088350b8223f43d440f38c5e1bac24b85c1135e1404079894b08261564137c39506c617a2079c55f01e628fa0e7ca7507ee29ac13781ce87cb017444c429795ae27fa02fc6bf0e1e068c231829700bd0f760d1809d050627c21ecc4370a510ae63e287e512ca15c42fe85d70baa132453d429789b20a5c4aa870911b627fa02fc4630a0226bc35c86bb0d7a24c446d866108c62b9c02f811508962b941bf82b8867b0dcc47f8144858717e42ec885485730edc15c40f387b20f7407942b988261ba437386d30c7217242be426584fa2642037c02900de1f9a11dc26f0b15072625a882c80df01bc01488310392068c231882b0eee08ec3e48499004628044144023819e197c330867111b61af40a3844b06e60dbc59086e100460f8c13e864284770c4436580a304fa0ca44db86bd0cfe))))) (q (q (q (ReplayFast.packedGroup 6 0xf24113809e818710a42e0810b027a030c3ad81a50bd9030e0cb86c10c76030c0c7401d875a17fc00e80e188522d1200ec3ad0b7217045bb85111052200c02e8927124a03d4166810509aa04043e484bb003a1ad451e838f01c21d82080c429021604f40cb8101034b121c4d188eb01d904062e085150b620e3c3ad84510c762e32023c10100e2000c45b804700e2000c3fc404780e2000c00088b500e2000c44b81730bfe0d9c01481ef00ba170443f88a10f1e13bc28883ad0492156402f848703da07bc43f88a10f1e2ee429281a5008e1d9407a843683db066c253846b04ae2df40f6869b11ca08d212bc8a10f1e01c42ff83670052096c0c584f30a1a141c12b841d09ca256212dca25168627020f6c07116fa1e745b9405f83de170434c80cb0b620a7414f83990e9e1d6c311862712621b045f686e100be2de20d2c05d03de065c06685250b5628c20cdc5ab14fa1a642ac846d094d05ce1c9855f1271046e11183a307e2093a05bc28303d9011e19883330042124c252875b178a2c6c5c3894b00b6066c51240318b9a10ca000c0b702e6000401880470235050613e8283163d04fe02a825a823701c42ff8367012e0eb40d288c0818f10a44584047806202dc0b9800100e217fc1b380970a220b5402387ff0fd212e4063811b11aa17e42b785710ad229ec18d80e706e1046e25c85d50bae223453d811b140d031e25c813f0bb21c3446a88e10aae15bc2b4869b14f623942158b9f0a51011e1b3851100e217fc04b81ef018e07bc2888259109a011c25c80a3131a17342108432818f0cbc6108047909a176425c88d5131a15bc2b4842b154900c605b8173000200c416a87fd10961e5c4538140806302dc0b9800105aa00c402387e88063144443181ef016e05cc03885ff06ce025c16a886f0ef620f403880c70b82121c25d85ed0d0e1f2a000c031106a0d9c2ff84dd00020eb40d2c93f022e249a018c8330fce0b5440f83ad105620943bb8031124e16c408b841a82e702dc080807100060b5442387f9065e01c4001894d07221a520a0c5c1065e01c44a684090d2a1d6c3b288f3178a05cc15c410189ea20ba05bc1410f49011e2e08429020202dc24380468203170403884291346030408041418f5206943e0827f0f560cbc03880030f76050425c84c70f7a1e8c1a38aec828305043df427f84fe01c400187bb0bfe1efc0a084b1075a14da0a0c071000605043dd427f80e2000c3dd84b90f7e0506536851b0f6e1ec43b38511131a16bc2fa855715920c0c38f87ad0d821a7c3488549061e0af43d187a7166a09f413f823f155e05041b541a58f520d9c16c81a500e2000c23a87ba8a6f10a454d44758f7e144453685ff075a14ea0d2c07100061eec2a085c10f6e1ec43b38a6d0f6a2c643df87a70a22263421085af085a11d43d685250f460c340c0861d0e6a14dc00288cb0349058618685af02c2094a292c5c100e2008438f875b0c92149411a8b87178a157c57a45418b821edc3d88767090e12ec2f686870f4514ee2148925153611e44c6453781c603ac39a452d8a2230544f4451b8bf217f42d78631136101be03784c509660b9228ac5110a4e1c6c2f64043808a010c29944f5800613762dc883289b3157c291447182d611c2269c071000512462a881d70a3911de005801515c50f1e188830f0f8d00be1e3802e834b06040d2447580e22f82223c461138d10f62e989c887f316ec1fc443b8b7a159a05bc071016d00be042802e834b0c340d244378b3a2bfa219c071179d107e40988b6881301c43f54159861a05621fcc33909a50fce1c28b2287bb060460c43db80e220fa1d5c30d0865047614f811c84cf152413343a580e23032159c07105650e6e038896a85e30c6426e42e5861a0f7215cc0710f090aa60388774852f12e4555423d8bb21022111c3f318690806243844883db066c1b941df96820b1a0d3c197019e043a0d2cc37034905962d1829682030cbc08088de813f1de446584e509be0234550841d097e143202fc191013d00ee14c8a94800700ec02f800302ca1f9c06a81a70d3a1a6c37b88e50fe611941ca81ab0896108424383ad08b62f0c50880f50aae1c345a985fd06321f120d3cac303f6028c09f870c82cb00ec02f80030f4a0b543f483ad0ffa14443f983950fce103c0f9870d027e028c0b287c506320ae20b2c5cd00760b543f4829916a2036407a89030d2a1cfc210845a827f17641878ac102ca15b42fc84ad14f500ee0ef805f000604fc01d8201014607b43ea8223101e0c640d3422383de07ec34a86ad0b9a0ca414d82e105c61e2444980d508de08740c8819f060219b421f8bcf0a22226a0f6c003027e00ec0ef81ef03f61a54356820101461734194829b05c20b8c34d88e50f12224c06a85e7032e04840f6895d04f60a0c317872f03de226c28883030a4e14f4583420183be017c001803b0bce176401187d5032e07b44dd830f101d07b601d813f01aa2ac20efc03b132604fe01d813f1051069e2f389bb101e17542eb81650327004c0058a52827f000c02f817d01460ca42e6882b0eee20942f381930a7e200c3e4813f0445064e19485cd072a0174232805f09de09f40f589910cf619f4341867f11b61c5c32986bd157e14ac1df836b159e2e3c2b1819f0dd2105209fc39500ba11941b3813d019e) (q (ReplayFast.packedGroup 6 0x2aa413f804b0fe2004432a41c980020c8405a88c702fa05bc0e489ab055608cc187825b0ff622640f38ac68393068c4d58aa703920c4413685f714b6005a05ac0b502050dfe42f832310910de62b784c912f908ce30b85f908fa08cc2fb854306610cce1198a510bed0cc61ea833282fb0cc41908001118e26ac41886190c2e13a42c28aa10ade25f441487e7099205f21b8c42308890cce0098476866302d441a41c989d20722107c499028902d600080b5106e000421a89d2816b0cc41b8820f0bbe176c2ee85bf06620ccc15f882b0eee20c44108aa10346118c24b8325064e0f5c3a885ed0eb61d543ac86c10c761bcc38780b50a02118c0d1800106e6026c180863906c61c04373811309b62c4c1db8412841f0cc410783719756069621a81a50ff50d564728224834b069444c420f866220c424b846303461de419983210c3227b426a820f0b8e1d42107c3210666185c419808f0af2186426a833110620afc5cd870911f21c4c31d86c10e0e1c8424b846303461ddc4158001175a1d4451c825d0b420d0c0b887e70226083c298422b84561aea198c3310b5e0eb45df433386660c8c1a9834782160eb45ce433386660d4c196832b0146177c19083470b8a170c30c86170b0a161c1aa8bab0f2a13a42758017011a0f5c047891286ab13543bc882b0eee20944188463092e2e6c38488f9148e13ac2f8808d07c229a21a3c333068e0d4e40f8bab10910d1e19980a30bbe0c84195832d06a620c4231834686a72eac01d88a50f2a220c3c988d30eaa186430b858709d6023404780be868f20c40d1849705be1d42199c0a30bbe0cc619089aa8653138c194804901010ca620b84bf06510cbe11281eb18261c7a194c61b0a12161c465408189c616bc04042c18c32185c27389ea854f120c4a7427f8a9e2d5212dc9ab102d02fe05f8bc51296127c2af85f084af23e405f88db0bda17c45238b0f0b860f8431440bf8b8a02fa124cad10b8222aa11ac3f30a4d088e153821f1385072e0e583f30a4e2e4c29140838126020a0f6c1810e05072e2478b168363036415e415981e605620cdc2c5058e082410389f8831f07ac1e5410183de0af2056c81903020b9438140878f920c34401403180ba07b200ec8cf11c1000600e8001021617fc1b38031010e1f9c03881010051021e08583670fce01c400180870ff100c6000810b0bfe0d9c0188101006200740008367044606940d1818f014602b44178071046902b60568ad30335063e0c78222834b22cc4c9883082fb28843e44031803a000408583670492000c01880878362021a018c001034a0074111805d02fa028c2e6882f0f1e228445a81ef12160a6c288830300621a5434d86ad0c6a23944e182e3042a149c29e80af08e6072c5fe424980e213720bec05d0bce1764011817d00e2000c3ed819703da2054187841e82fb05f441742239052134c44b4087885224fc5eb84b9116223ac22683c913320fc411183e7010e17f20cdc19b043508d62ff8029105d089e0f78ab71215086e29f87c883db09f450f899083cb033435041b18bb2042c25c802311aa26b4216842b0ade15a41ea897b001600540d841a5803a000419480a3021617fc1b381e5105201c400181a5112d079608585ff06ce063c0d2c5d9085226b4080c10105b1063e2ec85ff06ce063c03880290006008c3fc87db00ba065c0b082c11029063e2ec818f10062e644b2418f831e068c0cdc7e700ba05820c7c7e7106201740b08023032e1f220bfc45f02fe12120b0c1eb0235032e31c86e70829030e26a892480bf2df430880c51509007600e8102808f030c22740218316281a00ec0010216193c02385ff0202011c00e80210852017c023801d0196008421485c100e205841e0860a82c307cc2e080010eca1d84360869f11f20dbc5bf8197053608d405140cb804200042ff8329014604043f987ef0fea10a402f81f3046a03340cb842900be07cc1988333075a1dbc49380f501961aec32f8373021a016404140cb83ca07d4113405f8ffa14444c68487019616c41c788530eb500862ff8021020200040f781ed0852017c3ea84bb031e226a02fc00103de07b421485c100e2017c56887d7165e12ec1c786b480bf00040f781a502e613bc0f685c100e210d402f819b01460a6c018869914fa144c28f84a7165e086a010c429144e17fc0108101875a0382010c329014600040b0832103de17040388b19034a008456888110eca040434f891f0fad06961bf83850492032a010c05d02e607bc02f8197019a0af434e88690cca156408680410041017e2e08b1903de06943b587df0a22017c124c487131908d63b887e50f0e040425d835506a6232c442808c844f233c47c82b7139a2f145c3829f0e950406129810082c3226c12485590abe170458c880f0f1221ec44981ef00020c8419480a300421f540b081a480430de401082830eb62e1c3bf41ed832e033455a41a58976250c4c688eb01c6144438181811031063e288898c803b007441a411b84fa2892080c1810201041e27f8b6b0779040625d89430187113447580e3070d027e1d68186803b1f9c4198001008e042c1d6818710520004023801d03c207c40ed83ad0b822ddc2ff805d0852249c49280e1144e03d408281070eee209441588030516030c3e484bb0d6a23ac38883a30236) (ReplayFast.packedGroup 6 0x276a10dc29b12190846117813504a101a61868969045201a2107c19d06e500a603885f30ba600a2104c0011172008c3e1420781260fb20fac33b05c2098430441e3897228b446a41d78532192a0e4c55d1709038e071806e835b0c8c396419f83de08620b3c1671341064620185950b01062600881d7054e0c120b7c4e308521164543850502f20642041c0230216020c3fc8189013d020e3ff819f02de028c2e380d104721fcc1d687e7167e24943fd84d50346119c04189a90ea105be0b7819f01a210a40d68a4483830aac0c0830d14e2011c262891a835b0d5c2ef877113da186430b829309d216142c68a7b0a3a23c403c822d049d020e0d1829b120628a434e88d3007e1c3c35e8ae101060dba037c30d055e01ba0d3c4b3183d020e1938325053624d40418a2881a3067c0b780d10ffe06262e98429075a22c449384c309620b3c53d85851379034606887c50fce03343f2870d0ac2262c0c4419f80461fe20cdc975120a240a0c8c0a503810346011816f01a2174c08080a30ff21f9c263829b0bea155c38682b50d3623940c4c9d10ff903463f2816f00461fe43ff87f50fde1dbc2b087e70e1a216c3fd81a301a2028c2ef82ab06ae10a43f985b70c32119c28784d508fe2fa44c64017898a12cc00b41698dbe17145c240d18536171c2f588fb0e9e1d6c14082790d5a1b0434f81631206238c32380d1018a078a0b2c299121905560fa8bb4812b12542448441046902462c8850480cb15a436b40238046025202cc88500a5012e046895306d1008e02c82bf00ca008c0678197009622b40d2849901220dac35d86bd12ce19844148a010fcd024624c80cf0122236c4b3844b072a20a2048c0cf032e197c0d381150126024441487f31126084413d81fb08e21a7431b820e8123197c3918499019e065c50087f50fce1ff40388090829f24f41b7405980ca008c0cb80590ffa226c41982cb158d0166456804b00b2210441482590fe5016602c87e7144220c202cc071019e065c02580590932259c35d872306d6053c42180918a2228345de80910df1053e01d869d0dee301202cc0711106229402c8848811308ac1b7406590b60d1a029c35d058100c64d584e312ae09cc592803100a60d840c283ad08be16d4217833080a700c42718b25135625dc256842f090a0bac2fc40318ade0cf2011c0310112008c03280530fba2a9c0258463057e035400088c70f8a11bc3e389650ae20f1c2fa87cd090e2b0c14d8967146e1a5432f85a308461ab45568a14819712d453b40538112000446380230202019401880a315861a7437b86650d2a1ab414d82bf01aa179c0258435021622b40658abb02f6121c51b89ff08460b8c3028a15021e22945e588170322067c029410186220d5c1558232819722b400088c70bf202ac18c80a315861a7437b86650d2a1ab414d82bf01aa012c1ef81a3142a224430282e30b4627ec616846f050d019603280310f8a02fe4c987d480a70a6c02982e105c60874180866d0dfa10fc0a78a3680cb02240008023118e13040aa89ab150e013406540538b9e17440b24023806201c4044804b0002008c3e887d70f960a6401d86950d3623cc47287d5017e1f743ef805316b9008e018808902020d9c00088c7004612d4264806512e616142b4816880cb12d4264848701aa0c441d385f7066615a401d80650016004c34e86b70dee2812080c0890002231c1b38100825f03d41d24101815625f41bc856912e6203421784e9090a161c30c812f06c1008e260897d00460de42b4810112e606b42708be512ae09cc1b0417f85320a6c41c4101898225f401183790ad225cc270892312ad00c608088310346022410d87e7009600c44144169964a185c0c488d906c209a46154147885e13a40bf410181121f24260897d0ef20de42b48aa109c2255c2c3858f1196142205fc8c70fbe138c59286f10aae17d425e81688113022441a87ff113a10d44eb40898112051c0cd8bab01aa1fec05f86bb119e040205fc19b17561fec5d58793114a220c06a804b0dc20dbc1b6819104f613cc54288d30eaa02fa0cdc04b1062068c47e836f0b7e171c35f80a30e1e0d5c16f8b9a828f216c04440cb83720d72044c04b068e0d4c4568147113220c404488bb110622943c980d505320e6c01d80f901ee1a5434e88f30ca61bdc02982a91452081c104819f11120e5c225849f01960efa02cc03b05321a5451488f300a70164029819a828f118c025814707fa100449d417d93d22d1c2504147809600040d1849711fa0dbc2d285990b8a1ae435d86bf11e6095c38782c70e022e6c07c84da816b0a6c51b404b80960256000843513a620da048c0cf0c76045406781970c7619d40d38145028e0244238404b864202d402581a3137a00044638619135613a4553858506f2005a025c17d0096028c561869d0e1e199414d8327064a05bc15f8001064202d4463861909aa07242318b5d142a025424385f912fa0c844de85430aae028c14d84e904b6002c00980150e060a24371425b84b61b5a04ac40509f20ff404a836284b70d9c11c83790635072600088c7135622a400088c71356028c561869d0cca035408a83e50ff5012e190817d016a05bc0e484630002231c30c84eb09d20aac119830f062226f406a85870b0a0cc42b785f5090e259c32f8a1501ea))) (q (ReplayFast.packedGroup 6 0x4be0a48068824b037c07281ec81af176418585f8809708e416d830f0585007641987fd03de0074430829b01ae1f7c15a869d0cca012c43a82d711362dd43df40d7809621d409288c1062e03ac13c80d70bf1049615d804b10ea0b5c025887501b70b4c04f401d90661ff40f7804b10ea036c184889b024a04bc1be827505ae0b4c3df884b00ba067c00e867c825f012c43a82d7009621d41a287fd11360eb441987bf1326061c45a4125809621d406d87fd11360eb441981b30f7e264c45a82d3030d03ae2b78c0681cf288c319890e81b71f7c41987fd03de226c06d837b0f7d036e02582d710e9035e2fb84b504fd03261a88680811325a403482290296094202fc29b05cd012e3fe889b00961f7c0ce8833114e221c0f780950f7e0b5442588e10d36234c31a86bd00be0324044881904fa067c109836b065a04fa044c8330ffa07bc02587df033a226c04a87bf05aa212c47088d30d7a2bb441981ef11c2234c3aa86bd114e221c3cb832d06560c8c43084f111822f145c38173016e252a02fc83300be22d43fe81ef00961f7c0ce889b012a1efc16a884b11c2234c3aa86bd075a229c443879701b6206406b88c1093a02245e28b8702e602dc5b2832b1295036e0f788e111a61af434d88e50d1e18d434e8637033a09f40fe854d033e084c1b5805b00aa098c1968ba512961234092814481af20cc2788927025e218204ac46700ba079202fc04b0fbe20cc45388870f2e226c24c80d908c2283c4b386f90d761c2434f820f15da24cc601825d02ea035a025c05f116a012c4308833114e1e5c3fe889b072a07bc230811d11c61a7434d86f711ca0b7406d8439012a110a02fc0e700be269c46040e78ffa039c40c827d1066226c025886103421efa073c83300021ff444d804b10c20a6c4538b671182017c3df846700ba02b416582b4815b0a6c0d18a29018a171c34a869d11a61ab433286bd02261c2c483816315b20c8c1b1405f809621842e388330ffa226c14d813d114e221c16a884b06460b2c204890b02e621a43ad869512ea23cc356848b0cde0ae2025c001118620cc143854911821ff402582d501ce212c14c82cb056a21a42b080ad0852306a025c4ef0002230c14387fd106615244608367114e221c3cb87bf0096206411886bb119e23e4487805f0b4a0722025c79904720604071808b0e06012c134809e809703ac18685df098a15cc1d0815f08a60fec052804a850f1ff445a889b050e02ac4608833114e221c3cb8948850f000446185df050e230415dc8b51066229c44387970ffa252444d4287862212d4264827f0bed02b640c828701172064186879900f601d403e80ad12a6022a143c30d01ce1e640d38621051609542b9856b151102c647989f30c56189c09180b08103138c04086188503177c4d5427f8ad22a2213cc5d70baa2a2211bc8dd011a01d411b828e84ef00044614271861a01a40ad426f8bba176c544426d8bc61784544426983020c341ab82ab14e2166c3358a8284c305545be425b833207920fac071085e115c4ee84e9012d045e08b845a8243173417189c30242048c13b41c7862a259205dc1f5004a0ce42c180bb1386182405481c7151d08fe2ed8bef0c2d08ce0bf82b4844f176c2c4421987aa00540058013070e0e2c22641fd8ac608fc1f1852a83c7020c40041dd84fa0684011821b0d36239431a86950e4207cc14d80710a220a24293854d1616084c1f08203073e1b1436186c90b020ea429741a180ba089a0c1ca7d08fe16a43ab40218042208a074c511072a21144ef40218fda060c16a87af004203a443840218fda07bc0d0885105360ad434d88e5004207720d0c7ed03de00840d087cf03060b543d780cd057a1a6c43588e5132621c40eec8750a22251c29341a183060b543d787ed00420eb4435899310e210a4138894301c216145fc41838fda20ec43a886b03de253428886950d361c8431a88e5090104162718b2481d321ac4c9882281a7034c0ee404b92a6012c30c818305fd00ce038851117f62b22010c86b004203a416a8032804303a4010887301820b543d787ed08ce017421483ad1046116c0f780f512420af2074c823018220ec07487ec8043030401088230fda0b5441d80e990ea00e64dc869b11ca18d40f785111846277c1d7852680430084019c8710f5e208c4c987ec804300841d688750a22027c41187ed03de10a4493898d020a12ec0764021904600e443b823310e621ac0198037001203040d0887101d603a43d788750fda0b640f7805d057a1a7434d86650c6a239410a8219159208940fe82750aae202412a824f063a0bb417482ef045e0b4428e80f51256043401087468343068441d87ed13260b543d741a18342030414c8395007221dc15d869d0dee078c2d381ab08921ebc25180e50f9d078e0608970807308cc43980390182208c12d883b0532078c43888750a220984435839512e109860d0882283c7078c25c8a2b085623aa12dc2d50f5e1fb443581ef13260af4438869b03c623942ab8ac910e908ce060823310e203ac07488230f9e1ebc0cc87ed10d607bc02e84670d4108d646985a3147d08ce4118233107608d420587ae846b030407282350f9d095e37c869f187108d63f6886b13722464506423390461fb416a863f0f5d08b6258887c84571584137421d8bba) (q (ReplayFast.packedGroup 6 0x239421089450a4d01e61d680e10329005e41880c1075a226428887fb032a07bc01c82bd10921a7434d866511ca149c1c782d50f7a01e402e88730852038435a845b01ea0b34167810d047e005c553413586ae177c0ca8093026904161208104832b065416a8195116620c408587fb114a1e4c424801d0053253434d86350d2a23cc0f78511034a00a420741a58a2207bc0cdc395081d065645981a50f7902ee14d85c700e225d40cd86990e9e23cc3568931017504d609a8830831f0eb422b417188a20fbc267413582e204d416a884882e304d440b81710f79061633e81798e2e08920b8c849000600743fd822511321c7c02e8685132209f41698872826b205c14c890d0d36239400187fb044a0072084c105026a090c09681d48007000c41840d1822a04440ca89f8819704240c2817906f9012e02c82fe80530e740304003809622cc45e807101a20d9c0018029117e05c406587dd0ff603640388003117e07bc0d8869d0d361bdc4728899072a14ac29385570b4e08044be40cb902e0c64178899f019617da0b8c04b1166034445e836700521fec0f98071000622fc0c7816502e221220c7c0230f7a1a6c16a86351092063c00e41718362238c3ee81010145034643982d70096101c459404b917a012c3fd800110e605c414b80d701460a6c00e82890aae17f418b87dd05ae226406887bc82e3226400088730baa265c3ee82d70f7a0074068c0cd000221cc3fd8079807225fa025c8bd117e17cc02587bd00f2028c06887f70fba03340e0887301062a9c0b841c1862a05d414b899e82e3226402e829b146203d41d6892681a322fc45e804b00f2028c3de85f3102e05c443980d104fa068444c417182e20dd414d890d0d2a1c8416988490ff626f42bc843b117505c64cf8989052d01e645f8549038205c41a5830b00f105c60b8887283830c3c560899f0ada0a5a0b8c8bf00961ef404185490fba03342788817113209f41e6805d0d3618d40cf404b85ae0b5443987fb10920a64025881704fa079c00e89d51219012e16a88490ff60b5c439804b06fe04be12c801c809708e402584c3096229dc560409383720702030c205053201c41648a6702e227841f6825d01260182078c2050a220a6403880d50566266c6118a5501f21a5434d83a90e4218d43668bbd07da015c3174009801200440784005800a04ba064c00501910226002808883cb001411b41d5800a09c20e4c005042101a60028068835300140d441c1800a0702023c005008d06e60028252836b00143a241b3800a27b20b7c00505e905360028968828300143e94135800a2372092c005079d0416002813481db00144af40e7800a0d72048c00512a50236002828c80c700141454059800a0d22024c005011900be002830d07d20fd403d812d029a23741258255119a08a417c82f7005e0232018c041139d003e00280230e7a00c439b810b07160e341c380010dda01243988a45001e131c076845080930014085838b07120afc00640318e22001400086ed00461cf4085838b071a0f141c383cf07a20e2422882190182121c0cd86d5148a0032007c00507160e341e283cf07a22db4158800f0e4e008c10c873c801f25f42e9858d069900361e1845a800b1e2c00e8771001e0034002851100621cf41ca804913ce1de2029c48f06e1013602e89de80931df40078005001a00c439e80490e4e008c16a876880930b4c3be4031809a0124493401d803a21d416b8052803b00c4460801d10c2171c419829b00a6229c3cb87fd12160b2c0c1869511a6156447986ad0d7a0b540b18ad910960c8c1bb82a905c207fc0a0401d84ee177c00e88bb00a601640da8833006223043cc87fd0596018c0458487110a254c160408b8ac2039a031c01d1176014c0da87991032022c18681250302055c31083ab02be04cc1458703097e08840e8405980c60d9c0188059063e1e6400088c306b6254c00e88bb00a606f43cc828b083a02444428a590c2613845358a8880c7007445d80010502230a02cc8330062018c45a8001118623043ef84a300b2206403c8357109630e43fe82cb157901e62ef86170c3201e452082fd05f60abc153407980220ab415382fe80c7016440c805300c601e400088c3122e177c30b8619054e0bec17f81d5148101e6031801d117612dc255826d1512000453788c280c720cc3cc800111860d5c4a9884b0532018c2438833006209144604063803a22ec02981bd1109016602c806300a6007445d87990002230c4a981bd0832142c3098a5e80c7014c00e88bb0f32000446185df14f215cc20b82c1052606f403c80a704aa018c0fc4091837a1b6a02cc0011186016400e88bb04da1e640488a890b0a2c9430b84e712a60a2c20e8a56812312ac10e84e1012101663ef88330062230445a84a301b21ff416581b10d3a1a6c37b88e50ffa0b2c44d839516e100c600088c30ba6007445d836700a60b5401840538ffa1efc02988b51136264c419405381b61efc00e88bb10ea008c00088b51186014c25b84ab020a2a22029c8750002230c00e88bb0f320b6402c816f03720d745f288cb044e2a24194805282df007445d87bf10ea008c45a800102de230a02cc7bf10ea008c45a801d1176000416c88c30f32016400e88bb133209ba0bac315181505261938325174e25d209fc1550dbd) (ReplayFast.packedGroup 6 0x2262ac855f027d01f64758a73089d01ee34e869b0dee23945e140738abe0902034c2230241016e214829680b306e40d38048809b016c141819e806f23142f980368097060c2ac88cf0e2e23e415a8bb716d205a201bc081018d00be0f5822514320132016cb4103be0b1407b81ff0c4500160c0800507920f4c17286ed00f60c1c2b581c8800b0c1c017810900b2001401680730bc604cc0ea807500f60504025402d830201f40ad8131025a1bb401b824b005a095411483eb014e012202cc02f060e0f740348177029a052c099822902de01ca017c307005e01a404483f500e611ec23c8059036a08440ab405981120fd40398171005e01a413588b9090e060406080df106e1f0c23187b3109e0a64038888f03b22cec400832100b207bc04784550d4607a2044c30701120a3c02c829101c90226017806904d622e42438181060e076c0448059068a01d44278157018200dc41b86ed017202cc4cd869d0dee04140398a0b01c1041623c8458805f04cc017807281130c1c082808906f900be0c08131005e1bb2135c4c5096601ca072c18113ea0954126807b045e1bb426b8072815702ac41b889f0be617d42fb84c7062e0c6445c8879103a082416a801d109e14441ca81f3081d02ae2b4880101ca02ac43285f3106e17d42ab8303003902ae05580e5896a09aa06fc0e501be1bb2103c0810be906860d6882711c5051e2ee8a4f028d06460c888b70be606820c8c8b9032221742ef81a1905e211c45c8033153209620c8c82f03de22e43c7829b0342211c019894d04b2081414485390d360cdc19a86350322081c4f041a18b8e20bc14d851103de1e3c43f828110e20c0c471855f0ab210cc34a88d30d5a1af43aa81a1050609ec154897502c60ab62458240855310841d68296834320bc16a87bb0342225a138c585164a04d414a412791de12a2091c123024e09c2153c32716c50a5e0868456852b018c2cb428d86560902145c82f05ae0b4c3dd88470ff20074102828b0d3618d444b805d07d90a2e3fc82d3108e2534417428794d6070a140c01d0ff2225c1d6851105ae0b4c3dd8847105e017410282990a8e0fb407a867b08b623cc39085af167909fe04a87da84f30c8412c4277821a186203cc1af052a0df200bc01700f105a600b8168827f005c09f4029802e00a2068c01701a1018600b806081e3005c07840b1802e02c20a4c0170291048600b81208397005c0e54271802e235a137c01708e109b600b8b9684d3005c33b4253802e2ffa128c0171405092600b8a5c848b005c58441e9802e07a2121c01715ed090600b894a847f005c372423b802e18ba11bc0170601089e00b86468443005c36f421d802e18aa10dc01713f1086600b834284271f6c54a87a2842301d402c420f8f4e008c40441bf820e038c0de40a5837e02940de420b821a2c92100c0d70bf9005e00b882a83fb005c4a441f98b7a14b2045c1e7011507b627784ce83a313bc26541c389de082a0e0c4ef0999000e2858002837f141c00141bd8a0a000a0ddc50d000506e60de8002835f06fc00141a7835e000a0cac4df000505c6257800282c312b4001415d8956000a0aac41d0005054e281800282871394001413589ce000a08dc4e1000504362718002820f105c00140e3896e000a070c4bf0005035e25e8002815b12ec001408d8982000a040c4b90005019e0dd800280cb0234033814c802f00743fa8065002d00ce4a68ab30875005e3db80330006020443680170346020c449840107fe0ff4233805d020d020601980030f6e100c1ff83fd00e21fd4449846700ba0ef436787210a6a08141698842806700cc2f3840307fe01c405682d310860a6404087f5040a14d4392876304910206169884308060ffc45787f5040a2d2429a83210e561aac16480f5010102b63db886d0046000445088af075a2cfa019c8ab00660eb444980ad0f6e119c2328003114210a40a9893f115e2dbc00082d310d902b63fa806587fe01c420182d51086081429a872b0d3e2532019c8ab006622843fa83ff07fa01c4449806505ae1edc02e83bd0d9e1b64390869f015a16a454a4065875a100c1ff807110da008c3db82d503ea210c14c8205169214d4191872b01461a7c487881100ca2b02019c8ab08060ffc07080030972035c457897d0aae00cc3fa40d789721004000886d01ae0b4c42c884307f208143fa40e181c21c1c390807101c50386455840107fa13dc5708487021a038414d80a30156035c3eb819d10d9043603886950e42038e28880ac81c310041fe84f715c2121c07087d702860ada070c0ab10b2086c5488810815b0ffc201852e812f2b845e0849b170501e651481150d42169414f865f02aa23e45ff4017802e09dc0104047830206e4023406f83ce046a00bc021000201c404b87c303c60084000800300e2025c10487c3113e119c0d188af03de01745c087e300f223143508a2502c2030413a881d015a028c0c0806f061a003c03d81a703a208bc11d800b14be29ac00b40ad815a238a03cc00116ce152440e81dd0145005e186818101c60f7400781c300f604b40ae4003803a1fec44c83ad1062000c424854701ea249c0ca4003832a005c00185e700f2038442f813506ae177c30c8429134613a40b840e18ff620c40f78071032a144400185c70536238c34a869b0e7e)))) (q (q (ReplayFast.packedGroup 6 0x2441b88250eee00c4042865f0226007404c8104806311941ca88db0e2e0544018408580ba11941ca86f5077e1b4446d871702a2009203ac05d08ca0e544128777090e127c25187c900ce06ec20683bf0da2236c38b8151004a2c0c0e5406d80ba11941ca88250eee1b3c02d83bf090e128c20687c900ce06ea02dc465072a1bbc38a80d300630094221402f8b7a23cc39085350a6615e457c8740801301cc042805b10521ea43f3805d003a002441182d901c600cc017806d093600c2036c823004620bc15f81a308ce17fc3bb807501460d5c06386190f9213541dd814f0e261b0431d806d175901d60d185c70ea217b426a875b0c321b041908906806320a403987a900ba021402d801d0012208c017808f01c600cc011882f057e121c245849d0f92031c41088250eee01d40608030818f0d5c049408f811e06ca018c0310481030613d8203024e2b62018c1a308ce01742ac8bc50eb61d5431d871917ce044c5938af301520e640184075804620bc56d86bd0cc2047c5f3402f804620bc41287770b7e177c2ed85dd10422a841eb8b2b01822f9c32f866111f21af42f68bc515b22b6c38582ac801320a400e83ad00e6021402d87a900ba0b4c40f802f00660a4404f8147105e288407487c91662076c00485db00e9021603987a9018e1f9a03ac99d15410026032834f029a0324042807503ca0044004813a80b71f9c414801d0f52016c011882305a6207c01780cb01e70a4401940cb85a60eb414b810d0b5e10c430c845d06ea032a02dc05b105d029608d815d014a039c30c40e3830a0992063c8350ba6031c071882f040e029c2b48ba881c720d42e980231046071c1698033103e07ac414801d00ba03a2063c829106a174c3f380c7105e008c41181c7006607ac00e80e18a321c7437b8c050f920c5c07e40c7821620d42e983ad014e031c2618a3a818f2a842c2861711ee027a057c033062a028c16185d902c2035c0ba8aa081230c1c019407385aa024440f8829104a1ddc00e80e1106e1f9c16b882301e620d403988210b8e0a8419181ad03f21a8c210867911f2063c08682e30492094c2398087815e109a039c205106a04840198511104a1ddc2ef86170c3215e42c685910b0e16142c984d508761cac39187290d0a1c5c387808714f209dc06380730f9206a40ac40c7890e11f455083f704aa076c10a8527076e0ee427b40878bbe185c2bc843b040a20d40908033104a1ddc043830d01c6031c039c72311f21cac360849d15da1c2c5b285f1178a2e1c195807281c7185c2bc843b0e4623e439586c1106a20943bb847d15420f5c084882f01c62bb43858b65178a2e1c1464109886a070413b40f3906e1f9c414801d137a17cc2bc858d0b0a10ec2fb897d0e5611f43558aa1035a130c051882f17320e540db4091812220d407088370fce0b5c4118321103e007407981eb006610f427885710d96208446c897d0f9206b408486a711e6067432886b906d610ec13a8579050e165a079c82906420b5c41187e7003a0eb407989df13c209f4019843d09e215c4365882112fa1f2415081ad090e04240be86a30d52111c0ce83b507661c3c41780c309f103ce1d6867b0cfa23cc38b81390a3203d4493882e81c3000407040918122038616b882281230c8440f8829000220dc00e83ad0fce081407981210066042408a8155012220842e382a101c207e208ac1bd01fe04d4309811b154215cc14a4109822a0422090c27d065d04562c8810702a6185459285dd1541042607f8109026a11e4309806314d62a82084c3ad0006046422e40ff8ad609c2079c001106e0c8408485570ac200cc08a8487048e028c048829301fe2bb41b787c9010e062c0c08075119a03cc0ab4115821215840198001106e0c8408a824701460d6404881210f922bb407fc6b90d7623cc47c80fe8243060418681a900ea03cc0af4115892e127408a882e8213000441b88250eee2fcc4178109090e127408acbe30f91042619082470be2028c3a7875b0eaa024447987210d821c6404789e908762d941b689d115e60a9412f822703e2188a082c2050b7a0b2409c82a3067e0d04121826d172103962e08461092e07ac11540e188420a5a06fc5cd05c6088c09140c780b206ea013c2890fe5007e1cf8027003e045205cc5c30b8a0882012c5a7084a13640e5401b8036009410a40b7893e2b7a059c29b0e9e1d6c35686c10d3e058c56c80b7166a0872036c25d00ba0a0c0b3821880d70d5c0e9403380d6206c036803301662eac40140b3902a01ac40d806d0066202c3b98429101e119c1d687e508b602cc02e80f51012200c0d181730e1a044c025865e80d7203c4018033017220243f28001103a042c107881500da0174233870d17021f1c4a084c700d625f205cc80301720b4c40240b98fca0afc019810b101e264c04f881480db1f941d6880f00da02ce019810b05a6061c4018993102901b6019810b1012083c0008815103a016e1d6805a80671e9c01982d5100900ce00e8033102a30b428888030e1a103a019c7a7003a203c036851105aa20143f28001103a200c38680390066096420780c10af20c841c7878d0c2d029e25885d7085622c2036c2d7101101ae3f288190aae2b2438f869f00d60f1c181880680d7253440281ef057a033416a87a680d301b403582a100d1) (q (ReplayFast.packedGroup 6 0x2e5430c80130062016c07684291489016e1ab85df012500c60418009034607cc018889d08ce017404a86a10f2217ba018c083046205e435d4013813e0074005800300a600843d287c1002607ac5bb85610b4a21a4487800880270d5c2ef805b01261e8a005c0530042004c051806d00e6029c02980210026028c036807300ea00c42b7800a80eb014c0108013014601b4039858517f2027a036c5d30622099c011806c80e700740298511004203c400980a301b6000c00481f300e6020c03a87bb03361eaa039c2d900ea068c011827e8027174c0018053004217fc0098075004601cc078801d0ff2119c02e8023105e07bc0ee8b81114501ce00983ad11d100c62ff8c1d0062002a009c09f003a014c01080130646002403987bb04b2020a039c0530012004c01080f1034a00b202cc7c1004622da001c05301d6000c16c801d01c20d5c0518009004217fc181805903ba01cc2b087c080b3014c010800901d6000c00e80e105b20b3c1af83570146039c0aa80fd0606155c07280e900b2184c05281bf001503f6485869b11ca0c0c2ab81ef075a17fc07885190f760774074861308b903c63da8023112d03b60c4851c8007000c070c27700b30eb40704003875a002402981f504160c8400e82d501d60024001810704b22a92001c01d05aa03ac004800300b203b413983590b2e05fc2ab828880070434001401b83de068400d80a30af2177c13c861681d7014c0108083075a1e9414b810d0b5e185422e85910232000a017c205005e2382032c09f0515014e03282d300a62102032c00905a60b5c04f828b00a61fa44c987aa80a70b5c0298009057e027c14580650039014e00482bf013e0a2c06a80eb003a144402989e30ba6037c0f9801481d70afc04f828b0fe6036600e807b81aa308c02281ef01e1014e06a8299132611941ca876f0fde047446f89710d3a01ec37b85590abe014c09f40658f4a29b43da80390a32036438f87a30d3e019458840158a32239c4cd400b802a002a009c83b108e008c3d5400f934607b41f784508017004c005800f0e6903862d78296810317540704033810200ca002c005006503a614a803281cb03fc0194047808e00ca049c093006503860ba803281bf071c01940db89e200ca06bc9650065034e11c813681a32cec01940cf93fa00ca065ca750065018e03180328193296401940c792da00ca060c22f006502ce18c8032815f093c019409b849a00ca04cc56b0065023e1898032811b0c3401940898a220e542308497080a2fcc5898089081d022e2eb8aca810b17040eb402f805e1a52034c229006501861c083850a6501562b782008037081421d81ef0e561a7c35586851372006c030402b80ea00ac04f87ba805701cc04587a30932021401985d90f5a01d43d582a10ba61f0c19c89b107ae1d9c3d887a503d61ed4230839517ee2d6c225855b0dde1be4356806901be0154015408b81d626c2042c5d913621754040c575062a0a440e789fc80eb007403a82d30f5d01f618b84ec80eb1ea400085f30f8629b403a835717f218642c2807d045a17d42b784e90b3d01f600085f30f8604043d187bb00fa06c203aca6d0f4a144400085f306ce1eb4181890b0aae1a6c2fb85f511ca149c03a831b098e020203ac0010f8601d44de8585045a02063dd83950f6901ce04287c300021ebc3d4807306161eb416987ab0f4a0ce4097407380e617f42b789b10bf101ce039856901021eec04687a3010a1f0c00087af047a00743d282d30f5a1eac3d4833914ce1a8c4678c38810b02142e9897d0ade15a42c6859f02361852042c20b00e501d62e9857100ea081c3dd8085003901ce0b08072810b0d5c3d687a90f4a29b4485807d8d3623943a940758ba60d5c3d68965004a0c643d287a312161a7437b87b5075a283c47b87ba80e7035c2cf406d933e2624290405b893a067409e836700b600043e185e70ece1ec43da801d0f4a0eb42888429124a13ac274892709aa01f401281ed00e207bc0b9808b07ea0fa402580330e461c2414a84fd0af20ec4297405b8f5e016c190849d033a00043e187670f6200743d2851100da13545d184fb0b3216fc38387130e12185c39086c10d3e23e42bc853106e60834128802480db00043e187a5064212743b387b10c3216fc2ef85ed0f5a02cc012405b893a06741e0814e8063130c4be402d81061e92012c01d001220dc000882300e6009406d882e804b1f9c01681eb004900b641480730f521f9c02e8009106e000441182d301d2207a012c7e703c207c401680730f52033c41484650fce01741d68009106e0004411882505a6207c012811101a203d42bf845b087610843a6402580b601cc3d487e7001220dc32e865f11e60a14012402d801220dc000882300660a4402d88290fce01cc3d4805d0b7220943bb87c91662019c16980fd06fa207c41a8321040a01b403a88f30e420214018808f119200b433e80f90afe085c04d822680b720a43f380730f5201742888009106e16e40008823104a1ddc169881f013e20bc04c8a2101d21f2459881e103e203f441a849700b6021447987210822023c494857f0435026603987a90fce20a400488370002208c07281eb01c220d2012c71711b6002441b8001104620a423288250eee0e540a88abf181207ac01280af1069023e414805d08ca) (ReplayFast.packedGroup 6 0x28da002c0070516006c01280190006003400285c103de1d0a00dc007000600243e1801d0f820a2c24b82d3004a00440098a6d0d3100660018009000e0b4c012800d0516004400a80130146006400d87c30ece1ec400e87c1092e02ec0f38698803b0024015807c8037028c00c8009000e0b4c012800d0516004400a801300e20354231803b0d2a1a7447986ad0cca1bdc4f289f3160a0274448817b044e08ec334824500360ce42c182e301ee04a200dc00708c6035401d869d0dee2244038869511e62c1446987550d5a000c05588c5092e2d845e4843f016e017c29e8b148033000c004800705a60094006828b0022004c00a87e30b9a0ce43d1846301aa1dac038821307b61a5434e80f701f223cc35686650dee27cc171809d112204a43348226802b0d9c3d5803d0f960c2418b80a300ee2132009c367053205fc526803c8023001c001800905a60094145801100262eac145800300120b4c012801113c6004e3e187ab010a1f02008c02500122f74145800709320034008802b01be0f3434e86f7140a1ed2008c02500122f741458011000e06641458463001204f4077802517ba126400682db01b60c2c320823d03ee07cc1e683f508aa096c202869d03a2197c01f804f00a218dc37b846901a6043c54e814502f604940b5812b038a1892008c0070332118c24c800d004a01c416980a302fe2b0c05a891d12ce1a5434e85a30b4e00fc02e805100ae197c31b810f028a063400880130d5a07cc10f82e1039a07fc131826e80230e0c0588ad4801b0b4c0048065004a00243d280070fe6119c16987e9053201c406a800d0ffe004434e869b0d3e1bdc4728a05141e302424387c50b46169c067831703e617f42ab8018802300243d2802501aa0b4c46f87e8801b00243d280251756001e00a802500460b4c01687e905321fcc001880100520a2c00d8009003a0eb4288802f08b6115c00680f5017a050c0ca800700222f7c01885b7006600d4048839b0672028a01ac0f3006a06bc0aa807906ca06ec06d82f30196134201ac0f30092031c034855314f601542f2403380460b4c3f4828b002a009400d806701a20c841cd403181e6124428e85450a9602bc1e4809b0b2e0284047807e805f008c1458015004a01c400d84210b5e06ac06f86ef13c6170439f402d80360094011802905160b4c4c980d9108100a6011802785a6002404f4023804a006c0048003004200041048801003a07bc28883ad113e01742148927131a03d405687e3032e033451740158012000c01180150042000401b8208802b007401282d3003600241d68015004e210403d81870515009e00a802505a6006c004809f13260a2a00ac01d004a07cc169801b00121fa43f9809f0516035400a4023803a009400d800300460b4c01080011002227c02e80e28047006c00482d900ca07cc0fd869b11ca0d5428c87f28037002400187c3000200843d2801d0a2200940f782d30f560814580894d0d2a1a6c390863511ca14cc1f68527075e1ed200cc3d90c91004e06d80df0102175c0198192801f0004447879f00161d6c360863b175a241c370816704f60872005c25302da02e2004c00900060b5c01080011002009400e80210006000444f83ad0a8e03d415f81a5124e0642004c00900020b5c010400980060b5442740038012003c00180230ba60074288800b0fe60e54009840f03e6035c05987c504ae283a009c01b0017008c2e9801d001e002c08581ef004e006400983950a321c7c34f890b056a06c405185ab0c1e0c4416a87ca8027004c005402783de00a4022802e8047003c005810b00461e243f982d5108200a400e4023801e000c005810305aa00742308497072a291c3918071004e008c030402788c2125c1ca8a470e4614440388043011207f43f4401b80160b543f44019801e002c001846100270b54420400f8016002400e82d50216014c010800f0f12210400d87f2801f004c005801d0a2200241d682d50216000c0298021004e07bc016883d0ef610a408b81f513462fc42288019071e0fbc2938aa50e3e2e54360869f06420ad415e8233053a0a7c06e813d033a003c1b5827d01b500b60058009004e07bc00e810b00a600842a380390342010405480a30bbe0964190832b065a185c07d85790cb610ec11b872b0d0a0132013c00b075a002416a800300a61fa42148117124a07d44d1892718362fc422884eb01ea00d41f78a7b172a0c8415c86a3119e059403180c9013202bc0e180c111b1008e3f782051079004e3fc85ff0026064400e401385aa002e0018053004217fc005801301e2016400e80230f7620bc3c7887f0ff2068c233805d00de009c04a87db005a028c2ef808d02e60644025806b0cbe2992016c03111c5009e0098023105e07bc3fc402380a60084005801300b2008c3d287b10ece000c07881fd0011004e00e80130146014c010800b086a000c004802d004e1d9c3d887c1006229b447140318b8e0a6c038869511a61ab435e8755054e2b64385897511a2087411d849b091608fc28b853d0e7e021c1734027875a030c00580090006014c010802d0026028c00e81a30536040c2e3802708ce01743a889a91451009e2e381a305361e2443d802703de242c2ac826911a61aec3aa86e102920dba009c4350016000c02980210bbe027c1ab801d0556))) (q (ReplayFast.packedGroup 3 0x2a006c209000223143e186bb0cbe1c2411882d9057e241c370800d08ce227a006c32100021e7c447802503de00340d18435001e01740c1855f0ab2025c3638b7d003e234c4df87550bda052424380470145003e0d18001111e1e7c00b8113001e059c06287b88017233c5e3800a801b068c5d689870d760314005c8cf11f209840054005804e003401280090516004400280bf0f450016012828b000e006c5d5802500360064002823d13c500162ab8005003600944f1801300320c242b785690116064a009c28b004a006c4c9800c800b0a2c003801b08c6009406a800905a6003400880150026125c0028a4b046a) (q (ReplayFast.packedGroup 1 0x1f0c0f18003000a0084000800b0fc6001c00487c30346009444f81ef0129002e00380050042000c00080ab0012200400087c3001a0094462888f0f3e) (ReplayFast.packedGroup 0 0x6001401080010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724098 : (runProg 6 (evenMask 217) (s1724098,get4 s1724098 0) p1724098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h50 h56 h58 h64 h90 h107 h108 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have good : Claims4 f s1724098 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3998 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,(R u37 (R u7 Z1973 7) 37),Z3225⟩,⟨⟨(R Z296 u69 69),Z4086,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1196,(R u101 Z2316 101),Z3512⟩,⟨(R u107 Z523 107),Z1497,(R Z2461 u64 64),Z3754⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1672 1) 37),(R Z2829 u56 56),Z3908⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4018 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1032,Z2064,Z3318⟩,⟨⟨(R u71 Z364 71),Z4114,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1248 57),Z2347,Z3572⟩,⟨Z602,Z1553,(R u50 Z2560 50),Z3784⟩,⟨Z776,Z1756,(R u57 Z2923 57),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4038 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1103,Z2135,Z3353⟩,⟨⟨Z440,(R Z4160 u115 115),Z440,Z440⟩,Z1358,Z2371,Z3619⟩,⟨Z663,Z1572,(R u37 Z2716 37),Z3835⟩,⟨Z805,(R u37 (R Z1888 u5 5) 37),(R u57 Z3106 57),Z3958⟩⟩,⟨⟨⟨Z163,(R Z4060 u115 115),Z163,Z163⟩,(R u7 Z1145 7),Z2234,Z3434⟩,⟨Z470,(R Z1469 u30 30),Z2411,Z3666⟩,⟨Z705,Z1600,(R u50 Z2771 50),Z3882⟩,⟨(R u50 Z868 50),(R u37 Z1911 37),(R u121 Z3149 121),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,(R u101 (R u71 Z1999 71) 101),(R Z3233 u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4094 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1210,Z2330,Z3521⟩,⟨Z540,Z1529,(R Z2485 u128 128),Z3759⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1698 65) 101),Z2847,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4022 u90 90) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1051,(R u121 (R u107 Z2093 107) 121),Z3324⟩,⟨⟨(R u1 Z389 1),(R Z4123 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1254 57),Z2353,Z3578⟩,⟨(R Z621 u5 5),Z1557,(R (R u50 Z2566 50) u58 58),Z3791⟩,⟨Z785,(R Z1787 u43 43),(R u57 Z2927 57),(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4043,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1121,(R Z2142 u58 58),Z3385⟩,⟨Z446,(R Z1365 u28 28),Z2375,Z3642⟩,⟨Z679,Z1582,(R u101 Z2736 101),Z3861⟩,⟨(R u1 Z817 1),(R u101 Z1892 101),(R u57 Z3116 57),(R Z3962 u90 90)⟩⟩,⟨⟨⟨Z247,Z4066,Z247,Z247⟩,(R u71 Z1163 71),Z2276,Z3443⟩,⟨Z481,Z1475,(R u107 Z2420 107),Z3690⟩,⟨(R u7 Z714 7),Z1614,(R u120 Z2781 120),Z3896⟩,⟨Z876,(R u101 Z1933 101),(R (R Z3179 u58 58) u64 64),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,Z2029,Z3251⟩,⟨⟨(R u7 Z335 7),Z4102,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u120 Z1223 120),Z2336,Z3534⟩,⟨(R Z570 u28 28),Z1536,(R u57 (R u50 Z2490 50) 57),Z3763⟩,⟨Z764,Z1723,(R u120 (R u116 Z2891 116) 120),Z3922⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4027 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1060,(R u121 (R u107 Z2106 107) 121),Z3331⟩,⟨⟨Z410,Z4131,Z410,Z410⟩,(R Z1282 u90 90),Z2361,Z3593⟩,⟨Z631,Z1562,(R Z2616 u52 52),Z3818⟩,⟨Z795,Z1823,(R u121 Z2941 121),Z3946⟩⟩,⟨⟨⟨Z155,Z4050,Z155,Z155⟩,Z1126,(R (R Z2167 u108 108) u122 122),Z3395⟩,⟨Z454,(R Z1393 u123 123),Z2380,Z3653⟩,⟨Z689,Z1589,(R u101 Z2745 101),Z3874⟩,⟨(R u65 Z847 65),(R u101 Z1899 101),(R u57 Z3124 57),Z3966⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4070,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1172 71),(R u37 Z2291 37),Z3452⟩,⟨(R Z490 u90 90),Z1487,Z2439,Z3708⟩,⟨(R u7 Z722 7),(R (R Z1631 u28 28) u64 64),(R u120 Z2794 120),(R Z3900 u84 84)⟩,⟨(R u50 Z880 50),(R u101 Z1937 101),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4012 u115 115),Z35,Z35⟩,(R (R Z996 u28 28) u52 52),Z2052,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u7 Z343 7),(R Z4107 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1239 57),Z2342,Z3566⟩,⟨(R u92 Z578 92),Z1546,(R u57 Z2503 57),Z3778⟩,⟨Z771,(R u50 Z1728 50),(R u57 Z2919 57),(R Z3930 u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4034,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,Z2126,Z3338⟩,⟨⟨(R u65 Z422 65),Z4139,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1312 u28 28) u58 58),Z2367,Z3614⟩,⟨(R Z647 u69 69),Z1566,(R u37 Z2703 37),Z3824⟩,⟨Z799,Z1833,(R u57 Z3010 57),Z3950⟩⟩,⟨⟨⟨Z159,Z4054,Z159,Z159⟩,(R u7 Z1132 7),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3425⟩,⟨Z459,(R u92 (R (R Z1441 u84 84) u90 90) 92),Z2392,Z3660⟩,⟨Z701,Z1594,(R u50 Z2758 50),Z3878⟩,⟨Z859,(R u37 Z1906 37),(R u121 Z3138 121),Z3970⟩⟩,⟨⟨⟨Z289,Z4078,Z289,Z289⟩,Z1184,(R u101 Z2304 101),Z3477⟩,⟨Z499,Z1493,Z2457,Z3715⟩,⟨(R u71 Z736 71),(R u92 Z1638 92),Z2806,(R Z3904 u90 90)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u101 Z1941 101),(R (R Z3207 u122 122) u128 128),(R Z3990 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3999 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,(R u37 (R u7 Z1974 7) 37),Z3226⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4089,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1199,(R u101 Z2317 101),Z3514⟩,⟨(R u107 Z529 107),Z1498,Z2463,Z3756⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1677 1) 37),(R Z2830 u56 56),Z3909⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4019 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1046 u5 5),(R u57 Z2070 57),Z3319⟩,⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1250 57),Z2348,Z3574⟩,⟨Z605,Z1554,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3786⟩,⟨Z777,(R (R Z1761 u100 100) u114 114),(R u57 Z2924 57),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4039,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R Z2138 u58 58),Z3373⟩,⟨⟨Z441,(R Z4161 u115 115),Z441,Z441⟩,(R Z1362 u28 28),Z2372,Z3620⟩,⟨Z665,Z1579,(R u101 Z2729 101),Z3839⟩,⟨Z809,(R u101 Z1889 101),(R u57 Z3110 57),Z3959⟩⟩,⟨⟨⟨Z178,Z4063,Z178,Z178⟩,(R u7 Z1146 7),Z2236,Z3436⟩,⟨Z473,(R Z1470 u30 30),(R u107 Z2414 107),Z3668⟩,⟨(R u7 Z707 7),Z1604,(R u50 Z2772 50),Z3883⟩,⟨Z869,(R u37 Z1912 37),(R u121 Z3150 121),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z966 u84 84) u115 115),(R u101 (R u71 Z2000 71) 101),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z332 71),Z4099,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1212 120),Z2332,Z3522⟩,⟨Z546,Z1530,(R (R Z2486 u108 108) u128 128),Z3760⟩,⟨Z758,(R u101 (R u65 Z1703 65) 101),(R Z2858 u115 115),(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z61,(R Z4023 u90 90),Z61,Z61⟩,Z1053,(R u121 Z2096 121),Z3325⟩,⟨⟨(R u1 Z395 1),Z4128,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 Z1274 121),Z2356,Z3579⟩,⟨(R Z625 u5 5),Z1558,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3792⟩,⟨Z787,(R Z1791 u43 43),(R u57 Z2928 57),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4045 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1123,(R Z2143 u58 58),Z3386⟩,⟨Z450,(R Z1366 u28 28),Z2377,Z3645⟩,⟨Z680,Z1583,(R u101 Z2738 101),Z3866⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),(R u57 Z3117 57),Z3963⟩⟩,⟨⟨⟨Z261,(R Z4067 u100 100),Z261,Z261⟩,(R u71 Z1167 71),(R u37 Z2278 37),Z3445⟩,⟨Z484,Z1476,(R u107 Z2427 107),Z3696⟩,⟨(R u7 Z716 7),(R (R Z1627 u28 28) u30 30),(R u120 Z2783 120),Z3897⟩,⟨(R u50 Z877 50),(R u101 Z1934 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3983 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z992 u28 28) u52 52),(R Z2034 u56 56),Z3257⟩,⟨⟨(R u7 Z340 7),(R Z4103 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u120 Z1224 120),Z2339,Z3550⟩,⟨(R Z571 u28 28),Z1540,(R u57 (R u50 Z2493 50) 57),Z3764⟩,⟨Z768,(R u50 Z1724 50),(R u120 (R u116 Z2892 116) 120),Z3925⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4029 u90 90) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1064,(R u121 Z2109 121),Z3333⟩,⟨⟨(R u65 Z415 65),Z4133,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1309 u28 28) u30 30),Z2362,Z3596⟩,⟨Z635,Z1563,(R Z2618 u52 52),Z3820⟩,⟨Z796,Z1825,(R u121 Z2942 121),Z3947⟩⟩,⟨⟨⟨Z156,Z4051,Z156,Z156⟩,Z1127,(R Z2168 u122 122),Z3401⟩,⟨Z455,(R u124 (R u92 Z1427 92) 124),Z2381,Z3654⟩,⟨Z690,Z1590,(R u101 Z2746 101),Z3875⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R u121 Z3132 121),Z3967⟩⟩,⟨⟨⟨Z285,Z4072,Z285,Z285⟩,(R u71 Z1175 71),(R u37 Z2294 37),Z3456⟩,⟨(R Z492 u90 90),Z1488,Z2442,Z3710⟩,⟨(R u7 Z723 7),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u120 Z2795 120),Z3901⟩,⟨(R u50 Z882 50),(R u101 Z1938 101),Z3193,(R (R Z3987 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4015,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,(R u120 Z2053 120),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z4109 u100 100) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1242 57),Z2343,Z3568⟩,⟨(R u92 Z584 92),(R Z1547 u90 90),(R u121 Z2532 121),Z3780⟩,⟨Z772,(R u50 Z1729 50),(R u57 Z2920 57),Z3935⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4035,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1097 u30 30),Z2128,Z3339⟩,⟨⟨(R u65 Z424 65),(R Z4148 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1313 u30 30) u58 58),Z2368,Z3615⟩,⟨(R Z651 u69 69),Z1568,(R u37 Z2706 37),Z3825⟩,⟨Z800,Z1840,(R u57 Z3012 57),Z3951⟩⟩,⟨⟨⟨Z160,Z4055,Z160,Z160⟩,(R u7 Z1135 7),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3427⟩,⟨Z460,Z1447,(R Z2404 u43 43),Z3661⟩,⟨Z702,Z1595,(R u50 Z2760 50),Z3879⟩,⟨Z864,(R u37 Z1907 37),(R u121 Z3142 121),Z3971⟩⟩,⟨⟨⟨Z290,(R Z4079 u100 100),Z290,Z290⟩,Z1187,(R u101 Z2307 101),Z3508⟩,⟨(R Z515 u43 43),Z1494,(R Z2458 u64 64),Z3733⟩,⟨(R u71 Z739 71),(R u92 Z1644 92),Z2817,Z3905⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z1957,(R Z3209 u122 122),(R Z3992 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,(R u101 (R u71 Z1988 71) 101),Z3230⟩,⟨⟨(R u71 Z320 71),Z4090,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1205 u56 56),Z2325,Z3515⟩,⟨(R u107 Z535 107),Z1499,(R (R Z2482 u108 108) u128 128),Z3757⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1678 1) 37),(R u120 Z2834 120),Z3910⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1049 u5 5),(R u57 Z2074 57),Z3321⟩,⟨⟨(R u71 Z369 71),Z4118,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1251 57),Z2349,Z3575⟩,⟨Z606,Z1555,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3787⟩,⟨Z778,(R (R Z1762 u100 100) u114 114),(R u57 Z2925 57),(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4040,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1107,(R Z2140 u58 58),Z3382⟩,⟨⟨Z443,Z4167,Z443,Z443⟩,(R Z1363 u28 28),Z2373,Z3632⟩,⟨(R Z675 u30 30),Z1580,(R u101 Z2732 101),Z3841⟩,⟨Z811,(R u101 Z1890 101),(R u57 Z3111 57),(R Z3960 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4064,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u7 Z1148 7),Z2238,Z3437⟩,⟨Z477,(R Z1471 u30 30),(R u107 Z2415 107),Z3670⟩,⟨(R u7 Z710 7),Z1605,Z2773,Z3886⟩,⟨(R u50 Z873 50),(R u37 Z1913 37),Z3155,(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,Z2011,(R Z3235 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4100,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u120 Z1217 120),Z2333,Z3524⟩,⟨(R Z567 u28 28),Z1534,(R (R Z2487 u108 108) u128 128),Z3761⟩,⟨Z759,(R u101 (R u65 Z1704 65) 101),(R u120 (R u116 Z2886 116) 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4024 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1054,(R u121 Z2100 121),Z3327⟩,⟨⟨(R u1 Z398 1),Z4129,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1279 121),Z2358,Z3589⟩,⟨Z628,Z1559,Z2607,Z3816⟩,⟨Z788,(R (R Z1814 u100 100) u115 115),(R (R u57 Z2929 57) u58 58),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1124,(R (R Z2164 u108 108) u122 122),Z3388⟩,⟨Z452,(R u92 Z1370 92),Z2378,Z3651⟩,⟨Z682,Z1586,(R u101 Z2740 101),Z3868⟩,⟨Z833,(R u101 Z1896 101),(R u57 Z3118 57),Z3964⟩⟩,⟨⟨⟨Z264,Z4068,Z264,Z264⟩,(R u71 Z1169 71),(R u37 Z2281 37),Z3446⟩,⟨(R Z487 u90 90),Z1478,Z2432,Z3701⟩,⟨(R u7 Z719 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2788,Z3898⟩,⟨Z878,(R u101 Z1935 101),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4008,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z994 u28 28) u52 52),(R Z2035 u56 56),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z4104 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u120 Z1228 120),Z2340,Z3563⟩,⟨(R Z572 u28 28),Z1541,(R u57 (R u50 Z2497 50) 57),Z3775⟩,⟨Z769,(R u50 Z1726 50),(R u120 (R u116 Z2897 116) 120),Z3926⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),Z2117,Z3335⟩,⟨⟨(R u65 Z418 65),(R Z4135 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2365,Z3610⟩,⟨Z637,Z1564,(R Z2619 u52 52),Z3822⟩,⟨Z797,Z1827,(R u121 Z2944 121),(R Z3948 u100 100)⟩⟩,⟨⟨⟨Z157,Z4052,Z157,Z157⟩,Z1128,(R (R Z2169 u108 108) u122 122),Z3412⟩,⟨Z456,(R u124 (R u92 Z1430 92) 124),Z2382,Z3656⟩,⟨Z693,Z1591,Z2748,Z3876⟩,⟨(R u65 Z854 65),(R u101 (R Z1904 u69 69) 101),(R u121 Z3136 121),(R Z3968 u100 100)⟩⟩,⟨⟨⟨Z287,(R Z4074 u115 115),Z287,Z287⟩,Z1182,(R u37 Z2296 37),Z3458⟩,⟨Z493,Z1489,Z2450,Z3712⟩,⟨(R u7 Z725 7),(R u92 Z1633 92),Z2799,Z3902⟩,⟨(R u50 Z884 50),(R u101 Z1939 101),(R (R Z3205 u122 122) u128 128),(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1025,(R u120 Z2057 120),(R Z3263 u123 123)⟩,⟨⟨Z360,(R Z4112 u100 100),Z360,Z360⟩,(R u57 Z1244 57),Z2345,Z3569⟩,⟨(R Z594 u108 108),(R Z1549 u90 90),(R (R Z2537 u114 114) u115 115),Z3782⟩,⟨Z774,(R u50 Z1732 50),(R u57 Z2921 57),Z3936⟩⟩,⟨⟨⟨Z87,Z4036,Z87,Z87⟩,(R Z1098 u30 30),Z2130,Z3341⟩,⟨⟨(R u65 Z427 65),Z4151,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2369,Z3616⟩,⟨Z652,Z1569,(R u37 Z2710 37),Z3830⟩,⟨Z802,(R Z1843 u52 52),(R u57 Z3014 57),Z3953⟩⟩,⟨⟨⟨Z161,Z4056,Z161,Z161⟩,(R u7 Z1137 7),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3432⟩,⟨Z462,Z1461,(R Z2408 u43 43),Z3663⟩,⟨Z703,Z1597,Z2762,Z3880⟩,⟨Z865,(R u37 Z1908 37),(R u121 Z3143 121),Z3973⟩⟩,⟨⟨⟨Z293,(R Z4080 u100 100),Z293,Z293⟩,Z1193,(R u101 Z2310 101),Z3509⟩,⟨(R Z519 u43 43),Z1495,(R Z2459 u64 64),Z3746⟩,⟨(R u71 Z740 71),(R Z1656 u128 128),Z2821,Z3906⟩,⟨Z917,(R u37 (R u7 Z1962 7) 37),(R (R Z3210 u122 122) u128 128),(R (R Z3994 u84 84) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4001,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R u101 (R u71 Z1997 71) 101),(R Z3232 u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4093 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1206 u56 56),Z2329,Z3519⟩,⟨(R u107 Z538 107),Z1528,(R (R Z2484 u108 108) u128 128),Z3758⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1692 65) 101),(R u120 Z2841 120),Z3914⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4021 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1050,(R Z2086 u43 43),Z3322⟩,⟨⟨Z386,(R Z4122 u115 115),Z386,Z386⟩,(R u57 Z1253 57),Z2351,Z3577⟩,⟨Z609,Z1556,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3789⟩,⟨Z780,Z1765,(R u57 Z2926 57),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4041,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1109,(R Z2141 u58 58),Z3384⟩,⟨Z444,(R Z1364 u28 28),Z2374,Z3635⟩,⟨(R Z678 u30 30),Z1581,(R u101 Z2734 101),Z3854⟩,⟨(R u1 Z814 1),(R u101 Z1891 101),(R u57 Z3112 57),Z3961⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4065,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u7 Z1149 7),Z2241,Z3439⟩,⟨Z479,(R Z1472 u30 30),Z2418,Z3689⟩,⟨(R u7 Z713 7),Z1606,(R Z2777 u56 56),Z3895⟩,⟨Z875,(R u101 Z1932 101),Z3158,(R (R Z3981 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4005 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z976,Z2022,(R Z3236 u64 64)⟩,⟨⟨Z334,Z4101,Z334,Z334⟩,Z1222,Z2335,Z3531⟩,⟨(R Z569 u28 28),Z1535,Z2488,Z3762⟩,⟨Z761,Z1712,(R u120 Z2888 120),Z3921⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4025 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1058,(R u121 (R u107 Z2102 107) 121),Z3328⟩,⟨⟨(R u1 Z405 1),Z4130,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u121 Z1280 121),Z2359,Z3591⟩,⟨Z629,Z1560,(R Z2615 u52 52),Z3817⟩,⟨Z791,Z1822,(R u121 Z2940 121),Z3945⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z1125,(R (R Z2166 u108 108) u122 122),Z3390⟩,⟨Z453,(R u92 Z1373 92),Z2379,Z3652⟩,⟨Z685,Z1588,(R u101 Z2742 101),Z3873⟩,⟨(R u65 Z843 65),(R u101 Z1898 101),(R u57 Z3123 57),Z3965⟩⟩,⟨⟨⟨Z267,Z4069,Z267,Z267⟩,(R u71 Z1171 71),(R u37 Z2285 37),Z3449⟩,⟨(R Z489 u90 90),Z1482,Z2435,Z3707⟩,⟨(R u7 Z720 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2793 120),(R Z3899 u84 84)⟩,⟨(R u50 Z879 50),(R u101 Z1936 101),(R (R Z3183 u30 30) u58 58),(R Z3985 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z995 u28 28) u52 52),(R u120 Z2051 120),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z4105 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1235,Z2341,Z3564⟩,⟨(R u92 Z575 92),Z1542,(R u57 Z2499 57),Z3776⟩,⟨Z770,Z1727,(R (R u120 Z2909 120) u128 128),(R Z3929 u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4033 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1075 u69 69),Z2122,Z3337⟩,⟨⟨(R u65 Z421 65),Z4138,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2366,Z3613⟩,⟨Z644,Z1565,Z2700,Z3823⟩,⟨Z798,Z1831,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3949⟩⟩,⟨⟨⟨Z158,(R Z4053 u100 100),Z158,Z158⟩,Z1129,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3424⟩,⟨Z457,(R u124 (R u92 Z1439 92) 124),Z2385,Z3658⟩,⟨Z699,Z1592,Z2753,Z3877⟩,⟨(R u65 Z856 65),Z1905,(R u121 Z3137 121),Z3969⟩⟩,⟨⟨⟨Z288,Z4077,Z288,Z288⟩,Z1183,Z2299,Z3469⟩,⟨Z496,Z1490,(R Z2456 u64 64),Z3713⟩,⟨(R u71 Z733 71),(R u92 Z1637 92),(R Z2804 u114 114),(R Z3903 u90 90)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u101 Z1940 101),(R (R Z3206 u122 122) u128 128),(R Z3989 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4017 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,(R Z2059 u100 100),Z3317⟩,⟨⟨(R u71 Z362 71),(R Z4113 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1245 57),Z2346,Z3570⟩,⟨Z599,(R Z1552 u90 90),(R u50 Z2547 50),Z3783⟩,⟨Z775,Z1734,(R u57 Z2922 57),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4037,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1102 u30 30),Z2132,Z3351⟩,⟨⟨Z436,Z4152,Z436,Z436⟩,Z1341,Z2370,Z3618⟩,⟨Z659,Z1571,(R u37 Z2712 37),Z3833⟩,⟨Z804,(R Z1844 u52 52),Z3105,(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z162,Z4058,Z162,Z162⟩,(R u7 Z1139 7),(R (R u107 Z2222 107) u123 123),Z3433⟩,⟨Z467,(R Z1468 u30 30),(R u107 Z2409 107),Z3665⟩,⟨Z704,Z1598,(R u50 Z2770 50),Z3881⟩,⟨Z866,(R u37 Z1910 37),(R u121 Z3144 121),(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4085,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1194,(R u101 Z2311 101),Z3510⟩,⟨Z520,Z1496,(R Z2460 u64 64),Z3752⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1666 1) 37),Z2824,Z3907⟩,⟨Z919,(R u37 (R u7 Z1971 7) 37),Z3211,(R Z3997 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724098 ok1724098)
