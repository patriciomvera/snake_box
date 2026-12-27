import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2295246 : Store4 := (node (node (node (node (node (lf 155653) (lf 43985364631560) (lf 141304358969585) (lf 155653)) (node (lf 14563942553) (lf 123709622493385) (lf 3162431) (lf 14563942553)) (node (lf 22542605918217) (lf 1144037465621446814) (lf 1638472) (lf 22542605918217)) (node (lf 8254906427) (lf 62129856946225) (lf 8254906427) (lf 8254906427))) (node (node (lf 9887797121271134789636) (lf 14832738501) (lf 9482770506746634698944) (lf 9887797121271134789636)) (node (lf 990879889489084556) (lf 14967070875) (lf 3211601) (lf 990879889489084556)) (node (lf 15839109260) (lf 7315431461) (lf 131954281152576) (lf 15839109260)) (node (lf 1423205655862673436) (lf 1007699) (lf 1423205655862673436) (lf 1423205655862673436))) (node (node (lf 1543675923) (lf 5839151123) (lf 3178765) (lf 1543675923)) (node (lf 35736342749209) (lf 105181121517887267174711324) (lf 3219847) (lf 35736342749209)) (node (lf 35737416605713) (lf 1941613) (lf 35737416605713) (lf 35737416605713)) (node (lf 17114341567) (lf 8523833435) (lf 17114341567) (lf 17114341567))) (node (node (lf 1237015) (lf 531472590289027094) (lf 3326241) (lf 1237015)) (node (lf 123705863954585) (lf 1826911) (lf 109961632350236) (lf 123705863954585)) (node (lf 132504104607913) (lf 132507057627309) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704851525) (lf 69826438225983) (lf 5704851525) (lf 5704851525)))) (node (node (node (lf 4630683653) (lf 128106595147913) (lf 141304358772929) (lf 4630683653)) (node (lf 10404369013426501148690) (lf 136903762026649) (lf 3195205) (lf 10404369013426501148690)) (node (lf 26391030841352) (lf 53332689952801) (lf 1966192) (lf 26391030841352)) (node (lf 12752216218) (lf 62129789829168) (lf 12752216218) (lf 12752216218))) (node (node (lf 148437157003280) (lf 62128917192781) (lf 3187075) (lf 148437157003280)) (node (lf 6375612447) (lf 68725987057755) (lf 3277149) (lf 6375612447)) (node (lf 7449468971) (lf 557092) (lf 123159530176596) (lf 7449468971)) (node (lf 69823350956091) (lf 991351) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1812127763) (lf 50583239802900) (lf 3244303) (lf 1812127763)) (node (lf 35736342732825) (lf 139103053766869) (lf 102264782405656) (lf 35736342732825)) (node (lf 62125695639569) (lf 7315742765) (lf 62125695639569) (lf 62125695639569)) (node (lf 12819325087) (lf 8389615725) (lf 12819325087) (lf 12819325087))) (node (node (lf 1252017190694215698) (lf 122060287959190) (lf 3309863) (lf 1252017190694215698)) (node (lf 106113677893777) (lf 69825498701911) (lf 1376296) (lf 106113677893777)) (node (lf 1581209) (lf 7584211051) (lf 1581209) (lf 1581209)) (node (lf 11953868503918762827780) (lf 572024230268092478) (lf 11953868503918762827780) (lf 11953868503918762827780)))) (node (node (node (lf 40133852274697) (lf 1794253) (lf 141304224686305) (lf 40133852274697)) (node (lf 119857371906203) (lf 1794139) (lf 3342663) (lf 119857371906203)) (node (lf 3020251173) (lf 53332622835744) (lf 105565599039546) (lf 3020251173)) (node (lf 8389140539) (lf 132507192107241) (lf 8389140539) (lf 8389140539))) (node (node (lf 2214731785) (lf 12396644407632368042000) (lf 3260675) (lf 2214731785)) (node (lf 12819112095) (lf 53332555767885) (lf 3342687) (lf 12819112095)) (node (lf 12819243183) (lf 7919747110) (lf 138553498501216) (lf 12819243183)) (node (lf 69823216705567) (lf 974935) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 46731190509587) (lf 990910679573102740) (lf 3195157) (lf 46731190509587)) (node (lf 35736342700049) (lf 123709890928797) (lf 117657945423896) (lf 35736342700049)) (node (lf 91882494649641645491191824) (lf 68727060930637) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1581121) (lf 141304224653533) (lf 1581121) (lf 1581121))) (node (node (lf 117658348617879) (lf 119311441764553) (lf 3309867) (lf 117658348617879)) (node (lf 123708011454609) (lf 12913153249393756520478) (lf 138549740404776) (lf 123708011454609)) (node (lf 2039961) (lf 7584210991) (lf 2039961) (lf 2039961)) (node (lf 5839069255) (lf 140754603065534) (lf 5839069255) (lf 5839069255)))) (node (node (node (lf 9740205152083120300036) (lf 7315529805) (lf 141303956119745) (lf 9740205152083120300036)) (node (lf 6241361941) (lf 6376087579) (lf 3260747) (lf 6241361941)) (node (lf 7315234853) (lf 9445746397716005191888) (lf 138550948364346) (lf 7315234853)) (node (lf 8389140525) (lf 9445818464106941382832) (lf 8389140525) (lf 8389140525))) (node (node (lf 5436088337) (lf 5839167571) (lf 3350935) (lf 5436088337)) (node (lf 14966579355) (lf 68725987057693) (lf 3285391) (lf 14966579355)) (node (lf 62125695688745) (lf 131957033337000) (lf 62125695688745) (lf 62125695688745)) (node (lf 106115691405487) (lf 8389615723) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 10182728842672787832836) (lf 1761367) (lf 3277079) (lf 10182728842672787832836)) (node (lf 87046200935750735069642768) (lf 139103053717709) (lf 139648178307096) (lf 87046200935750735069642768)) (node (lf 97318390276241) (lf 7315497005) (lf 97318390276241) (lf 97318390276241)) (node (lf 35738289045536) (lf 140754468831452) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 17593863946248) (lf 123709622509721) (lf 3195197) (lf 17593863946248)) (node (lf 3154452519) (lf 140202833862871) (lf 116559775957036) (lf 3154452519)) (node (lf 1531963) (lf 13503584177088541573166) (lf 1531963) (lf 1531963)) (node (lf 44535120453701) (lf 141304359002361) (lf 44535120453701) (lf 44535120453701))))) (node (node (node (node (lf 17314234372) (lf 43985364615176) (lf 141304358969569) (lf 17314234372)) (node (lf 7969714099905612644488) (lf 136904298930389) (lf 3277119) (lf 7969714099905612644488)) (node (lf 26940786663433) (lf 1843297) (lf 1736788) (lf 26940786663433)) (node (lf 4501284809600976371738) (lf 62129856716849) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 95118293082253) (lf 15906480325) (lf 9482770504547611443392) (lf 95118293082253)) (node (lf 990879889489035404) (lf 122060556427418) (lf 3244369) (lf 990879889489035404)) (node (lf 3288719399) (lf 884804) (lf 138551351017536) (lf 3288719399)) (node (lf 1564735) (lf 679987) (lf 1564735) (lf 1564735))) (node (node (lf 1812111379) (lf 1744981) (lf 3195149) (lf 1812111379)) (node (lf 53328528793625) (lf 123709890978005) (lf 85772107743256) (lf 53328528793625)) (node (lf 62126769446957) (lf 7584194667) (lf 62126769446957) (lf 62126769446957)) (node (lf 140200686117039) (lf 8523833403) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 17044108140563) (lf 531476438915268630) (lf 3309861) (lf 17044108140563)) (node (lf 123708011454623) (lf 53332690034775) (lf 116558702215196) (lf 123708011454623)) (node (lf 3959840787) (lf 139104127393965) (lf 3959840787) (lf 3959840787)) (node (lf 4899512325) (lf 572024230805094494) (lf 4899512325) (lf 4899512325)))) (node (node (node (lf 4630814725) (lf 745549) (lf 141304224751857) (lf 4630814725)) (node (lf 102815008792731) (lf 123709622395033) (lf 3227973) (lf 102815008792731)) (node (lf 26391030824968) (lf 53332555735073) (lf 2031736) (lf 26391030824968)) (node (lf 1532058) (lf 508967238280806448) (lf 1532058) (lf 1532058))) (node (node (lf 1433759) (lf 62128917192777) (lf 3195139) (lf 1433759)) (node (lf 4228112407) (lf 53332555816989) (lf 3211615) (lf 4228112407)) (node (lf 4228243495) (lf 7248314404) (lf 131955623329876) (lf 4228243495)) (node (lf 69823350956079) (lf 8121147479) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1220629) (lf 46734747664404) (lf 3260687) (lf 1220629)) (node (lf 53328528777241) (lf 121510733455517) (lf 105563317338136) (lf 53328528777241)) (node (lf 62126769446929) (lf 8389533805) (lf 62126769446929) (lf 62126769446929)) (node (lf 17114325179) (lf 8389615709) (lf 17114325179) (lf 17114325179))) (node (node (lf 1252047977422446610) (lf 118761685827734) (lf 3326247) (lf 1252047977422446610)) (node (lf 123705863938193) (lf 53332690001951) (lf 105564391079976) (lf 123705863938193)) (node (lf 2040001) (lf 69826572574827) (lf 2040001) (lf 2040001)) (node (lf 117111747322053) (lf 572022031244836926) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 40134926016521) (lf 1786060) (lf 141304224686273) (lf 40134926016521)) (node (lf 1286173) (lf 6376104027) (lf 3162443) (lf 1286173)) (node (lf 3288703013) (lf 53332488618016) (lf 116560715481146) (lf 3288703013)) (node (lf 8389091373) (lf 132507192107185) (lf 8389091373) (lf 8389091373))) (node (node (lf 3288473609) (lf 12396716465226405969936) (lf 3285391) (lf 3288473609)) (node (lf 14966595743) (lf 68725987057749) (lf 3309933) (lf 14966595743)) (node (lf 16040583343) (lf 7919419430) (lf 138554572243056) (lf 16040583343)) (node (lf 11732417495893935505438) (lf 2039929) (lf 11732417495893935505438) (lf 11732417495893935505438))) (node (node (lf 15944596496389) (lf 120960776315028) (lf 3277077) (lf 15944596496389)) (node (lf 53328528744465) (lf 139103322218701) (lf 131951596797976) (lf 53328528744465)) (node (lf 97318524526761) (lf 68727060930605) (lf 97318524526761) (lf 97318524526761)) (node (lf 4362592305) (lf 140754468831452) (lf 4362592305) (lf 4362592305))) (node (node (lf 1253401) (lf 136903762043093) (lf 3178801) (lf 1253401)) (node (lf 3020234789) (lf 12913288357382577635358) (lf 1409068) (lf 3020234789)) (node (lf 16711688361) (lf 69826572574767) (lf 16711688361) (lf 16711688361)) (node (lf 179226167279687) (lf 140754602934462) (lf 179226167279687) (lf 179226167279687)))) (node (node (node (lf 110511187435657) (lf 6241755205) (lf 141303419248833) (lf 110511187435657)) (node (lf 3394345040695296950284) (lf 4501428942933745877018) (lf 3293515) (lf 3394345040695296950284)) (node (lf 11812577420) (lf 9445746397716005126304) (lf 139650460008506) (lf 11812577420)) (node (lf 8389140509) (lf 9445818463007429755056) (lf 8389140509) (lf 8389140509))) (node (node (lf 5436219409) (lf 6107603027) (lf 3178761) (lf 5436219409)) (node (lf 14966841503) (lf 68725718556749) (lf 3309935) (lf 14966841503)) (node (lf 62126769446959) (lf 136355079848104) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115691405471) (lf 8389615707) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 10182981046450943836164) (lf 47834326425623) (lf 3195163) (lf 10182981046450943836164)) (node (lf 87046201075363972919820304) (lf 139103053717661) (lf 92369446043676) (lf 87046201075363972919820304)) (node (lf 106114751766673) (lf 110016824881924623630434348) (lf 106114751766673) (lf 106114751766673)) (node (lf 1153027620231053472) (lf 16980476124) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 17593863929864) (lf 136903762043081) (lf 3244349) (lf 17593863929864)) (node (lf 161631296618535) (lf 140202833862815) (lf 131952938975276) (lf 161631296618535)) (node (lf 4228341811) (lf 140203907735727) (lf 4228341811) (lf 4228341811)) (node (lf 40136939708425) (lf 141304359002353) (lf 40136939708425) (lf 40136939708425))))) (node (node (node (node (lf 2483101701) (lf 110514274869385) (lf 141304358904033) (lf 2483101701)) (node (lf 1269787) (lf 136903762026697) (lf 3350935) (lf 1269787)) (node (lf 26940786647049) (lf 53332690051153) (lf 1753174) (lf 26940786647049)) (node (lf 1556667) (lf 62129722499121) (lf 1556667) (lf 1556667))) (node (node (lf 112711552966797) (lf 15906611405) (lf 9482761497348356702400) (lf 112711552966797)) (node (lf 2214846487) (lf 1810525) (lf 3342673) (lf 2214846487)) (node (lf 7449485359) (lf 884772) (lf 139650862661696) (lf 7449485359)) (node (lf 35738356244527) (lf 67078128812082) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 3422724115) (lf 51132995510293) (lf 3162383) (lf 3422724115)) (node (lf 53330676293663) (lf 139103322218715) (lf 92369177608216) (lf 53330676293663)) (node (lf 35737416572945) (lf 68727060930667) (lf 35737416572945) (lf 35737416572945)) (node (lf 140200686117023) (lf 8255135803) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 47830433718291) (lf 122060287959238) (lf 3211559) (lf 47830433718291)) (node (lf 88521223381137) (lf 69825498701915) (lf 123155772080156) (lf 88521223381137)) (node (lf 1556630) (lf 131957301805228) (lf 1556630) (lf 1556630)) (node (lf 5704884293) (lf 572024230805094462) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 22541666164741) (lf 876635) (lf 141304224751841) (lf 22541666164741)) (node (lf 120407194837147) (lf 136903761928345) (lf 3211591) (lf 120407194837147)) (node (lf 1342104577880981547) (lf 53332622934096) (lf 2064508) (lf 1342104577880981547)) (node (lf 4362559533) (lf 62129789599792) (lf 4362559533) (lf 4362559533))) (node (node (lf 11678236816) (lf 53331750363153) (lf 3227907) (lf 11678236816)) (node (lf 6375596055) (lf 68725718605909) (lf 3277151) (lf 6375596055)) (node (lf 7449468967) (lf 7449665575) (lf 138552693194836) (lf 7449468967)) (node (lf 69823350956063) (lf 1040503) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 15944596496403) (lf 50583239688212) (lf 3293455) (lf 15944596496403)) (node (lf 53328528777233) (lf 139103053766813) (lf 109961363914776) (lf 53328528777233)) (node (lf 91880723694654925561987088) (lf 7584194637) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 17114325167) (lf 8389501021) (lf 17114325167) (lf 17114325167))) (node (node (lf 14429659287) (lf 122060220711062) (lf 3195179) (lf 14429659287)) (node (lf 123708011454621) (lf 69825498701855) (lf 116559507521576) (lf 123708011454621)) (node (lf 1384601) (lf 62129856929839) (lf 1384601) (lf 1384601)) (node (lf 13691846853) (lf 141304358756543) (lf 13691846853) (lf 13691846853)))) (node (node (node (lf 40134926082057) (lf 5436448837) (lf 141304224555201) (lf 40134926082057)) (node (lf 2214830101) (lf 8255152219) (lf 3195211) (lf 2214830101)) (node (lf 7315267629) (lf 123710025212065) (lf 123157785346106) (lf 7315267629)) (node (lf 8389091357) (lf 8892402629997261095088) (lf 8389091357) (lf 8389091357))) (node (node (lf 5435957257) (lf 132506252353737) (lf 3293443) (lf 5435957257)) (node (lf 10671579287) (lf 53332555767837) (lf 3211631) (lf 10671579287)) (node (lf 1450033) (lf 136905372803273) (lf 139654083887216) (lf 1450033)) (node (lf 11732696719070832476190) (lf 140754200363224) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 46731190542357) (lf 118761551593620) (lf 3211543) (lf 46731190542357)) (node (lf 53330676293657) (lf 123709890863261) (lf 136349643374616) (lf 53330676293657)) (node (lf 106114751783085) (lf 8389501005) (lf 106114751783085) (lf 106114751783085)) (node (lf 4362592289) (lf 17181941996) (lf 4362592289) (lf 4362592289))) (node (node (lf 17593863946260) (lf 119311441764505) (lf 3309873) (lf 17593863946260)) (node (lf 2751766533) (lf 123710025195735) (lf 102266124582956) (lf 2751766533)) (node (lf 16711491737) (lf 8523735147) (lf 16711491737) (lf 16711491737)) (node (lf 1638599) (lf 1153061708313116862) (lf 1638599) (lf 1638599)))) (node (node (node (lf 1155085) (lf 7315497029) (lf 9482770506747171700928) (lf 1155085)) (node (lf 86322065875085) (lf 14967087323) (lf 3342667) (lf 86322065875085)) (node (lf 15839133869) (lf 9445746397715736690848) (lf 109964048269376) (lf 15839133869)) (node (lf 8388976669) (lf 1007735) (lf 8388976669) (lf 8388976669))) (node (node (lf 2951695242168969035784) (lf 5704933395) (lf 3211529) (lf 2951695242168969035784)) (node (lf 1318945) (lf 51132995575837) (lf 3252619) (lf 1318945)) (node (lf 35737416605737) (lf 7449976939) (lf 35737416605737) (lf 35737416605737)) (node (lf 12953575599) (lf 8389615675) (lf 12953575599) (lf 12953575599))) (node (node (lf 117108525703317) (lf 531476438915366982) (lf 3178785) (lf 117108525703317)) (node (lf 106113677910173) (lf 139103053652125) (lf 1277980) (lf 106113677910173)) (node (lf 132504104607917) (lf 139104396091597) (lf 132504104607917) (lf 132504104607917)) (node (lf 1613893) (lf 2089087) (lf 1613893) (lf 1613893))) (node (node (lf 10268893333) (lf 119311441666201) (lf 3277117) (lf 10268893333)) (node (lf 1384489) (lf 140202699612375) (lf 1523770) (lf 1384489)) (node (lf 4228341803) (lf 16108085422) (lf 4228341803) (lf 4228341803)) (node (lf 44535120437257) (lf 141304359002337) (lf 44535120437257) (lf 44535120437257))))) (node (node (node (node (lf 4630585349) (lf 114912455614601) (lf 141304358904001) (lf 4630585349)) (node (lf 10404368998033204142098) (lf 119311307448473) (lf 3178821) (lf 10404368998033204142098)) (node (lf 26391030841380) (lf 53332690051105) (lf 1835104) (lf 26391030841380)) (node (lf 12752216218) (lf 62129789829200) (lf 12752216218) (lf 12752216218))) (node (node (lf 112161729937549) (lf 1712209) (lf 3162371) (lf 112161729937549)) (node (lf 4228128799) (lf 53332555817045) (lf 3195229) (lf 4228128799)) (node (lf 4228243499) (lf 7248314404) (lf 138551887888456) (lf 4228243499)) (node (lf 35738356244511) (lf 8523817079) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 5570207763) (lf 50583239802948) (lf 3211535) (lf 5570207763)) (node (lf 18143888220177) (lf 123709890977949) (lf 1245208) (lf 18143888220177)) (node (lf 62126769446953) (lf 8389501035) (lf 62126769446953) (lf 62126769446953)) (node (lf 12819325103) (lf 2072701) (lf 12819325103) (lf 12819325103))) (node (node (lf 47830836387863) (lf 999917878962077846) (lf 3227943) (lf 47830836387863)) (node (lf 123705863938201) (lf 53332690034719) (lf 138548935098396) (lf 123705863938201)) (node (lf 1581225) (lf 1957999) (lf 1581225) (lf 1581225)) (node (lf 5704818693) (lf 572024230804963390) (lf 5704818693) (lf 5704818693)))) (node (node (node (lf 22541666230281) (lf 181426532859980) (lf 141304224751809) (lf 22541666230281)) (node (lf 120409073885339) (lf 9150593986187843240136) (lf 3227975) (lf 120409073885339)) (node (lf 1417261) (lf 53332622934048) (lf 2080894) (lf 1417261)) (node (lf 4362559517) (lf 62129655382064) (lf 4362559517) (lf 4362559517))) (node (node (lf 1187857) (lf 62128917192721) (lf 3252619) (lf 1187857)) (node (lf 6375858207) (lf 51133398294557) (lf 3318163) (lf 6375858207)) (node (lf 7449600047) (lf 7919747142) (lf 136354475212896) (lf 7449600047)) (node (lf 69823216705583) (lf 8523800663) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 46730922074131) (lf 120960776315076) (lf 3326223) (lf 46730922074131)) (node (lf 53330676293661) (lf 139103322218709) (lf 116558433779736) (lf 53330676293661)) (node (lf 91882494582086001678942224) (lf 7584194605) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 17114325151) (lf 68727664902236) (lf 17114325151) (lf 17114325151))) (node (node (lf 14429708439) (lf 123709622509781) (lf 3260715) (lf 14429708439)) (node (lf 123705863905425) (lf 69825364418591) (lf 117659019165736) (lf 123705863905425)) (node (lf 2039977) (lf 8523751535) (lf 2039977) (lf 2039977)) (node (lf 1630279) (lf 140754603065566) (lf 1630279) (lf 1630279)))) (node (node (node (lf 9740205143287027277828) (lf 6241787981) (lf 141303956250817) (lf 9740205143287027277828)) (node (lf 6241394717) (lf 8255168603) (lf 3244363) (lf 6241394717)) (node (lf 3020201997) (lf 141302345490649) (lf 131953878499386) (lf 3020201997)) (node (lf 4362444829) (lf 9445818464107209818288) (lf 4362444829) (lf 4362444829))) (node (node (lf 3288604689) (lf 132506252353681) (lf 3326211) (lf 3288604689)) (node (lf 12819095707) (lf 68725987057741) (lf 3244399) (lf 12819095707)) (node (lf 35737416622125) (lf 132506789159081) (lf 139654889193596) (lf 35737416622125)) (node (lf 12953575611) (lf 8523849851) (lf 12953575611) (lf 12953575611))) (node (node (lf 46730922074117) (lf 120960574849172) (lf 3227927) (lf 46730922074117)) (node (lf 53330676293649) (lf 139103322218653) (lf 138548666662936) (lf 53330676293649)) (node (lf 132503030849709) (lf 8389500973) (lf 132503030849709) (lf 132503030849709)) (node (lf 4362477601) (lf 17181941980) (lf 4362477601) (lf 4362477601))) (node (node (lf 13745371906056) (lf 123709622509769) (lf 3178813) (lf 13745371906056)) (node (lf 1315075283132653572) (lf 140202833862875) (lf 105564659515436) (lf 1315075283132653572)) (node (lf 136352328122520) (lf 8523735087) (lf 136352328122520) (lf 136352328122520)) (node (lf 1646665) (lf 140203706269886) (lf 1646665) (lf 1646665)))) (node (node (node (lf 9887797121270329483268) (lf 7315628109) (lf 9482770506747171569856) (lf 9887797121270329483268)) (node (lf 990879889489084564) (lf 14832853147) (lf 3178833) (lf 990879889489084564)) (node (lf 129754184654988) (lf 9445746396616225063072) (lf 117660629778496) (lf 129754184654988)) (node (lf 1423172670513840156) (lf 974931) (lf 1423172670513840156) (lf 1423172670513840156))) (node (node (lf 11879587985) (lf 6107619411) (lf 3227913) (lf 11879587985)) (node (lf 18144022470681) (lf 68725718556701) (lf 3187075) (lf 18144022470681)) (node (lf 62125695672361) (lf 549499634927362090) (lf 62125695672361) (lf 62125695672361)) (node (lf 12953575583) (lf 8523833451) (lf 12953575583) (lf 12953575583))) (node (node (lf 14228324501) (lf 531476438915366934) (lf 3211553) (lf 14228324501)) (node (lf 123705863954589) (lf 8265136760400524181660) (lf 102265050841116) (lf 123705863954589)) (node (lf 132503030833297) (lf 139104396091565) (lf 132503030833297) (lf 132503030833297)) (node (lf 5167980613) (lf 69827243663455) (lf 5167980613) (lf 5167980613))) (node (node (lf 14563877013) (lf 136903762043033) (lf 3326269) (lf 14563877013)) (node (lf 26940786663461) (lf 1144037465621479582) (lf 1572928) (lf 26940786663461)) (node (lf 4228341787) (lf 1974385) (lf 4228341787) (lf 4228341787)) (node (lf 40136872591368) (lf 141304359002305) (lf 40136872591368) (lf 40136872591368))))))
set_option maxRecDepth 524288 in
private def p2295246 : Prog := (q (q (ReplayFast.packedGroup 6 0x167a178c23b048d06c624484ab093a11840d883a70aaa036c0d7807500f60f9c00682f100ca14f230bc36b07c9185615d835186a20f3a2c3c14900720e3a251c38f0b0e08c2082c3bd06960f3c15982ad0576041424fc2450645041624c807500f60034007842d020a0c92216c38f071208c425184a1093e10b4244806306da11122dbc38d034616da0e2c01d09d105560e281548303003407a810a82f705ec0c083a483630e9c0d8401d803a1432309c36d0711184602780570859183e027853c8c1b013c03180748c1704a40c1401d8a0600741eb40c7801e031c03d43e987560fa2304c4f30c0f0d8c109401d803a13f2302c0ab00e917de00785f6803b007426345c9871e17241178446800b041c00281088c0704941f245fd854e0c3a2fbc0d100f5173e2b7838e8a6b08a4158830c8437092410d824a812f025c124401d8b9e00741d985f70bf9149629a852507f6148229ac3ff082614d22fec50f07fe13fa0d8c3c30bfe06c403a401d8b9e0ecc00e85f783a205da2f6c0c1015a01d22e0c1630b8100762e783a709fe105420985070a1217ec2fb85ed00960154027805709ba028c00e842b088e034c2fe460184760a9c172829a8bdb0e9c2fb85070bf60f0c2f64579847208f42bc806a83630f0c05681b08bff029c05483e68bfb003c0a4822f007917b62f585810bda111a2fdc3c305da06c22e4c38f071208a42e445f7878606bc1b983e48bdb17b41d181630496079c21545ed8bf617b42fb83288bf703d42e0842a8bf317b419585f783ca12222e7c5cf09d117d61a684968be706a41f345cf8a1a173c28545f186de0eb41f145ef86220e0c1ce45ed86860c922f5c23b054e09222f4c36b0bcf0d0c1c441b183620f9a2f2c06102c901be037826a8bc706ac0d684348bc308cc214849e8b9f173c1eb45df878606a42b345dd868212ba272c0d5019213922edc1470bb303540ec45cf881614242e784fc8baf08ac1c645cf8b9e103a037c06f05fe09922eac055056a09222e7c5cf098d174e2b783248ba30eb41b783c303520f922e7c14707f2173c0d4850e8b9f10340ec80d50a0d17361b383888b97089c18d45c986d612222b3c3af0acd171e1d6836f07c909ee19a827a8b8b089c1c745b385ca0bb42aa4581801e034c03d44fb892613ea058c23d0491021604280b084f709ec1da45198b420f9a260c2290aa912fe0c684f2897b051c0ec44b989ce063c28c44af81e60c92253c0f30b01126e0a1838e892b03cc08544858396061223fc48508fd11ae242846a88c31214230420f895e083a014c4af0051000e2578002886312e42184467897a119a22bc4bd08ad123e25e848e8913130424a442b898210aa240c4c1094d11e6260848888a3130423c444d89821142221c4c10885111625f8444889312fc240420f8936083a014c44d005111162228028886b11240144003886a000a218c431000507160e2840905f60fd42d9831a8897112c0144579800615e422a45c38b6e0e322e0c23d0749017e02f81bc885710ac00140b18096027a01fc03f0161017e011805e82bf0bdc1f9405f80be028a0abc15f02ae00b22dfc2e104c916f614e83f284cf01b413345bb876e0f3a2dcc2e10b6f0d9c1fb445d8052111425f845c8b6b09241d085aa8b67089c2d8c367071916be1b783308b5b0edc2d5c34b079d112e25c844a853f0a7c0c345a98346076a0aac1c5005a05540ed45a7873606fe1128212837b06fc0de802c839f07340e7802c8b4b0e8412345a384560e3a2d0c2e104d108fe11f82e304b9167e1db83e6884f12fc2138002891712f4245443f897a10fa2cec35d07a5127624e820e85470b241514201845a08022cdc1a302c916661d082488b2f078419142038456080a2cac2e104d905360ad8155005903ae0a680eb0051164e0658312888f111c014459183e20cba2c7c029093e12fc222458d847209222c5c0550afd16261158312892f125c1074587802a042a2c2c239048d160e036826a8b030d3c192457f8196126600a807a8867083c21984988afb005403b44838592095a0dac029036a112c25c848289270d7410944298852124c107457b86de0ba41ce4579898210aa2bbc14b045e0e3a019c03300620762080c10101f50fae19e8322817302e415082fe87d308e412f439d87d60e741f445758336136a2b9c4110ab5022e04581c9030d15c61b783868adf0d041ed411d86be047224ac495041d15b60e381848ad70fe41eb456987fa0be41f9456385ae0ff41eb41bb80ba158a0dcc1b90375159e17483e68acb0cd41da431f85ae0f5a073c2d701ce08d4145831e838b070c0e2802c8ac70b6c129456188020ed2110c22304420f4a2afc35f07a506ee0dd802c816304c4058802c8abb104c2adc35f07a9116e260845a8ab30a94127446d898211b2237c4b908dd103e27f850d081e142a048c0b90121155e1b883690aab00a41078447098212522a9c2db07ad154617083f28a9f0ad42a6c0cf061d152e1b783888a930ba4187454786820f522a2c0290032111425f843a889f124421cc0290872113a2a1c2b9061d15060ae81da8a7f0d5c192442f800600a421584c1088d10b6001842f085914f6001820f085a12f424b4437800610e421b44738052053c075c445097e11ca06fc0eb01be00b229dc0ed03b514e616682dd0425) (q (ReplayFast.packedGroup 6 0x17e60cb84dc819b03342fc44c985d2132230dc61b0c7d190e16d855307b619061af84228c7f14340cc84f2897f12fc27e463d818a0c3a31dc3c90a1918e629c809e8a97152c287463785fa0fda31ac275037518ce00d802c8b0707d42c142dd86c60b741ed463187fa0fba317c3fb07ad18b6047821283d707ac109462b84660c322e9c2a50ba518a603080788c4f02ac03c43cb85920f2a312c2cf0795187625882f283db0b6c0f64613859a084a1e5c3cb049d17de01284fc8b7f0d040904217861e085c188449f8592118e16c821281ef127c18940038006118c07b457983e20972195c1e5064502660ee832a812b026404a830e812f025404b4361874217c20abc0d50a2d048616b83d8823f07541f3408b81ae10e2012c0250af2022c08f85370241047e0ab8361023d048624281210c4a14222bcc6130425152e1d785048a6f068c0c245338af217c40f785be8243184c29b81210c0e17dc2994121804a048229bc485004a046c09a8613004a04841a086070a9614da30dc1850c3a186c28481a30a1a0a640e5850e8c4b0a6428746238a1218860a384e88c3706140c580b7004a184c0ab861a8c3f0edc2b340258c26009230ec61305b6181c1ed4025804a084a30dc5f7023d18662e385088c2b0fe4212c42507a9080600982008c27023c0c540b1809e02c2308c1c5065d183e1f3812f07c518060d7810507c912ee01484ba88bb112c22c806a81b3117406c45f786c2084a29dc2c907a5087e174821e8a370ebc2fb401d81fa007217cc3c905f113ee30384fa870b104c2af43838816156a132c3850705095e12b83410a35071617482e5038901be132853b00dd17ee11680d7062517e611683108bef0ba42b383a104b90db61d6836c85330edc2e34089853202222fac34b064916be1d685ae8707113c1c1833e816b02d403845e983e20ebc19742ab85560b9418745c986820c8a213c4270b8b121c0f4403585ba0d741ed4031806a00c418845ab80aa16322d4c3470a7915861a58388866b0cd42b042e385d60b8c2aa4565850a15921d8c1ab035a15521b9c1f107620cca1b5c37306d615522c8c22b0ae1161e06585428ab307742ac4069808201a22bec45700d115e61d685128aaf0ebc1b785908a77084414e813e8a370774191451784560c420f6c24f03da14561b183da8a270dbc19744f58706113c1df83e4843f07641ce8567018a035c1b9836b078215542e4844f043e0c32236c3bf08d9132611c825c898306ac09d81d889470d0c2fa449f854a15ba237c36f0b8e0e741df85b288db0f042aa445f87820f8a227c22f098110de1f782e1062110be1a78388885b0b241eb4425844a0f5a1f5c2cf081a0f5a1e5c22103d90f260c884fc85f312cc288426584e609920f3c48d03e507160f9848f092d064e198832f01f2113c0f9417f81f215520adc05d04a504fe0f6824e80a70034029807a81ff0d24257406580ce019421740db83d211e421e40a3871e0e2411782290aad02161d6838901fe0cc2013c0270145017e02f84fc80ef0d5c257405f898e140c0e28195010a12cc0c984f309ba01dc284815d00be076a03bc34b032613cc0ca84dd077a0554283813f0a1e18540e883cf055a056c06d836b00ee186424e40db8712036c1f2413f838204fc29d415b874e0eac287850503820be429d831b026a17120aac2b30b55029605280ad061d04fe09a815b02a904160968125020d036e09a85a880ef0ef41e782bb055a0acc0ca81050912161c246845f0942036c05480a507d215f403b81f304620e3c08183a90665030609c8612810b05fc2648513038a030409f81d10696145c20d84070a2a146c1e683c906ae0d1c1aa808500aa162c06580c70bd61784189408589be067c23e84330bd60214300413f83ce04fc28b41e78836101c28a851b056616ea09fc13f079e0e840f3413f83a20afc15983cb055a0aec28a84090a360fac09f80f30bf2042c250800f09450fae0cf847d048b11bc21985e906d604e4086833e818303040bf85110992144c0e2819b03320f3426f84f5068e0d54122804b014600942898057009e10dc24e82910425091612481b1047608f429e40c182fe071428985110992066406083a10796079e1dc83bb0646092400481e50c1d030626481e70a2e14441e782b3055a0aec28a84050a36127c1d385f70362091424e8489086e0304223836d8356186a060c0c10c1909161ba833f07c60f9409385ed021a11b422341e7899214440a3838f03ce0e841e583b90776091c1248009042a183a0f3c3c707660dfc21283cf0c2a0ab426485110606051c1c4818103ce013c122843707d612720f3c14703020e241c785f703ce10b4118807509421294060848906da10e20f3c1e10afa126412580a50af105fe0bf84c68363079c07a832882ff071428181b1077a12cc284841b080e141c28782b3074e17ec1e7817f068e184410e8219049a0c4c027805701a610bc0d7861b86ee0f92308c49d0c2218660278057086d184624e8249049a08f40f3843683630d2c0d8434580d601e20d8c345032a12cc0e883bd0c2a0f3c15982ad0a0e125c204850f0c220ef41e782ad056618540d8858702090d1625983bd068a0f3c15985070812143c1d3836b07ca05f419f44b3832213fa0a8c47502a1118610784b282ff0ef4172860102fe) (ReplayFast.packedGroup 6 0x92c21480070876165c00c406780ce02a4058845c82ef00cc03981d102960ecc0bb414b80d2142c13c814b032e141c206826680cf015403380a90b19052e019839f0ba900ce01983a70263142c068c171098d02a615782bd026100ce263816d0065025e1b780d8806709ac31081d909d2005c0198621060609ac054403386fe00ca02fc0fd00bd00ce1ae826b002e131c0cb836f0a260f941ce81ef07420b84019850505de025c0ec84c1029613cc06883db06820d8c1098291065604c21cac16d098d0db60d484fc838f14dc27e40d185a6095205cc0d1038d02a61b78331073a0e3407c80a901710d862f28078828b0aec0a2435d8a1a14241db836f0ac2074c2e3417582ea131a13cc069002e103413c435b85a60d8c1ec427987ae109412a4275881a09b61338197063e1372133c4f307aa0d8c1eb8255858a084a10fc191033606ae27e809f813e13ca0d0c5f7098503660a1842e817b10441eb83d5058a124a019c27904cd005e28383dd03a2006c00b817f098e02f413580d90066013c02b8002817b0f740e8801b043e06841ee81d102fe143400d84c704d602f426e80fd01ca095205ec0fd012602f20d0c16f09d100ce01980d981aa044c0ec403381aa09d40ec807b0066036415a82b1034206ac1f382ed04d903662cc80d882ff0f1c0bf401787ba074400b806885bf0664279829f8336027a147c02509cd0a360cc84d681b30f9c17280d885130d1c1e7414586aa0f3a06cc14501b109f60a181d8822b0454192426d8342180c23941a187860efc1e081a108fe1272104c13d092906ae0ec814b0355005e283820901aa005c135c1a30352097e0c284fc802f174c28383c7002e0c3a12cc50701fa095631185d8843f03f40bb42098036131a103c4390b661294315412b82560cc2102c3670729021e11d823d010d0806212829f05bd071e0a581d883770ac41148312835713040ec813105da17ba06cc0d907c905fe0cd84dd004e0f220a7c34f0456126a0a2c2ed0c7903660ec8313024a036208cc119064505061118364817b137406780bd03b104c61b5846d07c904761eb84250c25042601284f281cb102c01a861307ad036601d802909ea11d40a7401785ca0ca40f081e5002e0f942e381ab06ea036406b814103b1005e1df83df0c2100160848005002d0366192832903ca11841ad40bd8c8a0e0c311408b818a022a05cc03901b100de01b80b8816708ec179401b8a1e05b400d40ab87aa0d8c041c3d701030b24109407f86c2097a00dc171003501f6055825e80d302f431d4027804a18fa00dc50709fe006c01380690a0601743254069804e006c03f850309fa177c282806d04d607d4134825304aa0a7410282ff0166020a013c01b00fe140c013807d00ba13740d680cf00d21414174830f054a065c1eb83db0c8213ca034c08104d1009e00d8503004e01b4034850d0336186c26e40698a0a0ba4281807f00d2094c10084dc804f009c05ec50d033602ee31f809f804a1372013c4e90036140c03f80bb013e009a05dc26904a60a7423140b980760c42040c0b9031501a603f81bb0a05009e2b6807f0a0a009c0b2403f893e138a013c2e90346072410f85670af6146c31983bf0782051405e8082803713fc285801b00fa01fc01384fd078606a42ef83e70b421412013c4e9003601f403f8073007e01a426e80270a0900fe03e804b00fe01cc01284f3027a059401f81a30a0a0204136403f8bd605940d1826b03b207bc06280d70a320e841df8333043605fa00dc4ff00360ba411c803f00c2097a034c2e904b2153c22b84da807f142c00d82e907d2132403984e90b3601a200dc50500fe01b400d84dd004f16842a7401b80fe01b400d80bb02c9006e03f858300da09ac0f785130a12006c072802d007e059200dc08300360824319820702ca04c40998399072a107c1ae83d106be009a01fc03f038e12fc08e863a84eb0b942fe40bb817609a2131c18f09b901fe0b6807e84bb10ac10bc46501f50806152854c835b066c28641ab87ca0db41ba85b2819b0f0c2f9407f80fe03340b8852e819b01fc285850f04fe0a3414485050a02140c040c1f1099101fe27f850700fe01cc28784e90a1a033428282e90c3e06b40408503050e14040f8825d0402098c120857d0bc502061598080819b1434036827504fa140c0fa82b30b2a167c0ea830e80ff13fc283850f00fe01b4030850505d2098c1f481f10a060a1c280407f8a0e143c274828f00fe01cc31682870a0a0ba410f81ad0356140426e85e903e203340678375047e10e410b849c843f0ba42b3851b077e0f0410f8145019e07c4270462d8a06115e282864b09920ba41f4853700d308e4174857b0ace0e741df83c106ee01a40a2428f80fe0ecc147864309d20ecc25f809f85b601741eb842306fe00d404f81a30c5a061a04fc50505d2159c28d83bf0782051405e862d013d05160f8814480d3031406b8068831b063427e428f80fe0ecc14781f700e605940d184e90a0609b6282856705d208e41df83c1073a0fa410f8145018a035c1bb806988da112c10d845900d105160ec8217062205142f0421f828e087a040c1ad05d216341f4830f00d2035c22b85e280ff09f40fa807f0c96191c0c5407f810201fc13e81f504da02e431c464b89ba19260c784fc8c8f02e4136464589e6))) (q (q (ReplayFast.packedGroup 6 0x2b61d481f1065e04b4163825d08d209040148261015a15e217bc5fb0761046608c832885eb13c427784c509b618d4276412b825e04aa173c333065e04b42d98379004a12d4173848885e312bc27442ef82ce13a216ec5eb0a790b5e15c85928263035c098407b888e11e419181e90012001c03d42d587aa10b427d42d383de0a0a168c1bb07b10b3e03783cf06aa1272033c23d00ce01a201dc38900760e1a145c4450b8903ae100828a807700ec07542c7865e0ccc09680fa858b0d2c2d142c38456175c2dc830c853f0b24127417982d2131a077c1f507b5038607780e10059026604c83d280d706ec1eb4039861e00e4186405b82f2017a020c04100d61154226805a852301bc19181b103ca14f2137c1f507a506d6170822704dd03c61c4812f0369038e07180f100590a2e19b828a81b707a424584968033036c00c428f84ce084a145c23507350a261eb842504d2084a141c1f507ad0a06181842084fb0c0c211427b86060bfa13cc303060109de18e850684eb0c6c283426f8632141a077c0ef0a0d03c6078850681c3038428340e381c6141a136c2f50a0d09ae163850684d30b1428342678586141a132c26f0a0d098e13b850684bf0a2c2834237846e141a11ac2350a0d096618a850684ab0bec283423985a6141a111c4050a0d086e168850684230b5c2834205862e141a100c41b0a0d07d6167850683df104428341ed87fa141a0ebc4190a0d074e2048506839b0a0c28340ed81da141a0e3c4030a0d06ee20a850682f70a04283415987c20c3a0a9c15902a600b20bbc0fd002d05be2ee83d48283104c2ce413b85da17fc187412184460894127410b855a0482084c47d033d03de138826881bf08bc0a4838e81930eec15483ce81770afc2d6401b8006006a04cc3410131003e069800f062600ec08540b987561412053c60709ed01fe1d7807e8123052409c855480df0ee4144402781aa009a02bc21106c9011602283a4806b029c313402589760de200bc0170a16009401a83f9015500d60018502804b00d427883c9006a13c400b80250ae9013e14f850c806b05bc2854027845616c421b40178c8a000c31f850b07f2154c281400381ee005c3258017004e000c06a850703ae12fc1fe82d706b600d41ec834101be084a001c017097e009c03785630a0e02ec0ec813b017212f416e81410006184c1ed4003821e0d04048804f00ae000c192409180ea01ec19180070032151421e8063085501be0138017097e14241fd85390abd00d625f810f012601ba00bc0270396061c00b80350122139201ac01701aa032200bc0270396061c0bc803502ee142404880bb097a17e400b84dd0a0e0154084409187fa02420bbc1cb030e0fec0484035804a02ec01a827d09e500d601381cb006a1422084c2b50b1a01d40ec80b9014a04ec084411582260762064c5070ac6009e01384850972066c0644027804e18ea089c1130229057e2b784ae82970fec2ad40bd835a02f206fc2d705ee057c31881cd06ce037c2e5838a828303542c482a50ade165a05dc0bb01ef005c28740bb81ee08e405d81a30282142c1d5853702f613f2098c22f062503de0d180f704c6097a07bc1a3017607540e981c7034a069c0bc84bf0a0a15a428380350a1206ec07b8131052218dc2aa83670bcd05061fc814081ef08bc07b8576817702ec286414187ae16f4212821282630b7410941218476092201ac3fb006a18bc2de8212821b139c16a8530821300a4238810d089612b42f5807b05e60c4428b8545000e092c1d0826481cf029c30240bb8a6e0f22048c3f305420242034c0690b520c8a00bc03f074e005c01980bb032e06b4284857309e502ee01f83a7002e00cc05d863b097e043c037c06f0a1102ee01f83a7002e00cc05d850909ba104418f40bd8c7e0a3c31d40b5840a0f8a039c01b0a0501be20884dd021213ca034c2ad05e1006e0378069003602d4039816d09d101ce20880bd09ba0b5c039855f0a0213cc0f080f30b7e0c9a05ec411032e13cc1af835b04aa0f6205ac0330a1101be034801b006601ba039c41101cd01be05e84d2803700fc1d383dd03a2006c00b84ce807f142c0b784e90262048401f806900de0504135825880df048401f806900de047403984e90a0e14242ed813080e704c403981a3035202d427e4141881609ea090c06907d601ba08ec40b0ac901be0378502807f00fc28540a9809201d201fc16f007d01be1d68278807f13a409083dd015201bc054814100d204c4280840b07060f5c01f850701cb03942c584dc807f047427c8197007d0506098812102ee01a4054814b04e605040f685088297142401981470bb214a2090c069026204840a5840b02af1094041414b8242052c28085090a0a055c28341ed828e13940ec412187ba04820bbc069026206a427e817703460f740fa81ee82830b6c0f683db0282093a0fac273040201be0fa806e8403103431241ef8a0600cc284840b01ca0f5c136820082ef068c03980b5830e02d40b2415785d2055a0a5c40d05061892090c5030a9609e2037c27300dd04261af81208193064426f406786aa0c8a019c03300ce13f41e185c6815309d4034406786da00ce01984dd012e0422019c033019201540bb80fd02960e9c260807b00ea14dc05c81d900ce17b41f3839d07420efc1e083810436) (ReplayFast.packedGroup 6 0x140c00182e100660c1c18280730a1e052c28486230b6e12f2019c17f0a1a064c281803300b2188a019c19109fa063c27481930a0605fc28680330a1201660a5801b0a1d00ce0628003006604c40d381a3097a0c241c6838f067a021c082844b0aaa12b422983c50bd602cc004805907521702082c33d020a06842568321016716140598246834310cc11d8321048d021e09880330342087425584ad048e116c22583a30742021c30541a78066143c09880c5038e072c22584ad0341031606281a703b1071e17081a5038e12f20e5c0330a1e04c421a848f05c20fdc161836707120d0c17181f301f5071e18485c2836b08ec1e285eb048e0a6c004804300b10686158820b028e14d411482f3071e08742c24193831a0646281800300e602be242850e812b02bc04a80e682ef15dc06a81470bb20e3c2d181a7034a08a403d41758446143a0b9c26304da09da0b8c2cd09b9024e04984dc81af0b2c26e4017802e142a049c09301ad05ae041850c82bb184c26e415b825602bc01d415982b6137202ec05d09b9054e2a984dc8293086c26e40ed81da1372081c20101c60502070c3a906de16bc070802501f20e342b8814902060d0c1a6846f006a1552014c0370051049626b80030a59014611e80510491043e09284f2815702ac2794057821e015a0a8c51509e5053e0a984f2829b1574279414b829613ca0a0c54109e504f60a684f2826f0e142794023804613ca099c35f09e5046e08d84f2825b0efc30b412587aa0f5c1348606805300a40a8411f8ab613ca018c28903da06ec26c8031099504760f78288822f07942d281448063045c279803109ae06440cd81a0822f0a34018c07304860474269836f01b213cc08b817b0062155c266411d85a601ca08bc1f501de145408ac3410426044619181dd053d04361c78125070d041e29d821281f70ea41974071846a01c2070c36f045608bc114802501c216bc1ce83e301f20e841df846d065e122403e81e681c30dbc115822f05d20bb40c940d784d6084c11c810c81a30d4c1c4407d85d601f2041c19909fd01c6070827680cf0adc1a8406584ca14ca027c559064500be3078039088d009e1598026802f0ecc00b81070a1d009e0f081b1004d00ae0d88066804f019c123401781a205ac00b83b309fe000c0bb8503005607341428501004e13fc001850300560a1428080d7039900ae0388017005607dc1d984ff02ee0ce41da4017876605c42638111002e05c4017802b098e13a400a816b09fe082427984ff078e12cc02784fc805f05c426384010105005e068816b09fe03ec28280030a0607341428501080213fc1d98017002a07c406a802f00f20dcc0ff80f903c60192017c02f045a073c2a8831081f709cc13f85030006131a072c15d09e5020e286808301ca140c0e6811d04de0f2c24940838106140401582850a06039600180fa8107143408a84e9010603942814115876604460b9817709fd020e04180fa81630b640a04083816214340888082804f1424311802682230ecc01f86150a1d041e01f80fa81ff0edc1e7838707c60a940da4071876601c40158171098e035c07dc16b09fd035e05880d70a120d2c1e383b303a20a040bb86230b4501c60eb81c700e1035e1d98417080201c603884fe816314341d983f9081e01c601f850e80570ecc0b584ff007e143c01583f90a1a0b7c1d9816b09fe00fc287802b07f20be4286402b82d614041d984ff007e143c19a85090162188c015850d00e20d2c2e683f080e313fc1d9803f0a1e072c17c402b876605ac27f803f02e2131c00185030a02143c19a80d706fa00ac09983f300e207ac07d821280e30bf4038816481af0ecc0b584ff007e05c426380030a06143c1f780ff01ae084a07fc22101f70b6412740d7853a15aa058c3b302ee05d2056c0390c1e081a045c2b3016203241484031899e09942684013832e004c09b803101e603e40834031875204640f080ad002604dc09581d901aa06641ca82f4802704640ef81e10752004c19781f903f608240188465042e0c4c07f8199058212a42198349064a044c08b81d9007a08fc223403187520464009832f03f202b40ef81e1006203ec233846b0116127407f80c501ae10d207fc159062503ee1d4811900260cbc0fd820901f60cc2045c349067e04441924031890200c424483b9077e0b04189830d018a022c30e4031852e0a54186402585ca117a009c11903be0ea40a7803101e603fc09e8107092a0cb400981fd05ce0c440628025023e1552018c14f075200c41068115018a035c01282e5023f0f0408f41158232053c08a83a90482083412e846704c200941f0812c84c30ea411f425d896e178c1bc42418bf608b40acc293062100c60a7811903be06640f081130062122421984b5042e12a41bc81d905820bda018c11903c202b41d481df0332044c1a48375064a045c0ac84650956085c0ec823f088e0bcc018423f815e04b60968310842f031406b844682b30dd424082c10bf60564062808b086a12c423382f3025a0c320acc30f03b202bc21c861c825b07e41634031845a00c401e40ad83320ea41b981f1065e04b411f811903be07840a7815901fe0ea408c81e103be07c4197823f06e6078c10b8481058217ec0564217825a085a0acc4890866127425a84a901160de416081590a35)) (q (ReplayFast.packedGroup 6 0xe600380030062033402b80fd098e129c28482f106820d641a480390196014c02c85030162041a02cc2b500aa014416e405785de000a01cc0cd00670f5c1ea81710925001e0b4800389fe000c0cb80388007000c27f400585160c8a001c017006200cc02b8039000603f4002824300b214241a78143098e035424d822b045e08a40ec80d9025e01ec003803480b30014075815280af05ac01cc4ff00ae00e2003c0070645015e0578648807313fc018818b00060314285805d0072071c02c84c707b60f5c06a834104260c8c0ee8483009601d4030805702ca04c4151405d806200140e3805d04ae0f6a02bc08d013a053c08d403382da000e27480770066015c25380810006065c28181c702bd0206292816e80af00cc03b80570102000c06b8502810304642904057806600c403b84ff0006035425e81470a06016402b8095031e02041ed83410aee03c202bc077006613fc00185030062035402c84bd0346071c1ed834102ee084c04784fc806713fc0198197006603cc27f80770062005c00281c7094e142407583d3098e124c02e8056806701dc019850309fe02f406780d78a1203ac16a40cf8062051c06781d90346061432440bd898e00c40e3805907ae0f6c07583410a12051c02e85a30426140414380d68067090c01940b381920c4c03781250645027e15c80cb062601bc02a858b026602cc08580c70bc101de03b84e8811f023c0c3407789fe02f427f863b033601dc04f403389fe00c40028016806300cc018406d8c120f62018c03102ce143427480770062058404c8031021e04d40718509022e01b209ac16102960562036c16100d9043e01881610696052c09a8175032a13f42b6810e826b058409a4133857e04ca0bfc11700d905d607681da827b065427e4135826a04f41c4817f039d043e07181da806300c40ba818c8063043c0c684ff0a06000c0b68030831b05ac0c5c4ff043e02f2099c0550b69043e087813309e200ce01982888267043c275819b0265043e0c58133021e00cc0d6410f831604cc0cd850d021e01ca0c5c18b0a4604742908033021f129c087418b826606540578510831300c426b417580660a0a099c175026614320bac4ff033213fc0aec3c7013e18ea043c341010d05660ed817f027904ce0e6803307ad031606281328047023c01181b9031105460668132827f09d400c839682770edc15482e5015903461b780d082670f5c212815c823303ac08f4115802e0e9c0d1859f05c209d4077c237037902b609d80ac816b089c18480b4816f032c1874097802a080a036c14b0325004e05e801b00da025c05b81330026124a05bc0ef032e00fc08e83b303a202da04bc1190036045401f81d10a120ecc0a981c3012e04fa090c265024104fe00d81c702a601640a8808f027e0814151415180b2084a08ac03f03a21424280801b0766065c05581c303ea016409f82650aae1412036c06d023a142400d81f502f6025c1ed80590229046628485d109f901b600d806d098e046427e81a90786063c0e3818d0342186208cc03f076607440a88119016f016404080b6824b085406d4119824a09c412781dd0231054606a803f076607442828549054a02dc0cb83db07ae070c249808f0546069c0c340b787b60544055406d803600fc1d981d1050e05640d280cf00da1414174830f032e05d2036c01b00da03dc0b2818b016e06d20d2c1c700ba035c0d283da82b3006c27e8287031e071c0ac41a587ae124c0e141a182660f6a0c8c01506c105ce0e3817282eb0a940b9c3d707b6054609981c2824b065c0e340ef838e0f6a00cc01906820a942dd811d0a19006608e81750342054408b8191053a099c0e58019024a05d40a881170342064414e80190396099c11a84ff01de05cc28182a50a0a16ac263419182a20e4c1c881a1046a05d42d3415182ea06440df40ef81c6054407741a18a0206842e481e10a0503be100825901de038a0d0c225051d04960cd812483230a740d240ef822e064204cc14b0341015e16480990905004e01f85010026047402b80ee8143148408e85228047008c05040d781ae094a0dac2a1036900ee1ed834100750486090813e834f07240d341cf86ce0642050c0a109b9073610884dc839709ac26e40dd81ba1372011c02309b903a607484dc838f0b6c26e408f811e137204ec09d09b9023604684dc83870f7413e41c187ba10720dac3dd04f5069e1ee8278834b0fbc28741a187e6143a0c9c3f10a1d06461fa850e82ff0954287416183a6143a0a8c1c30a1d052e0e0850e82630fb4287411786f6143a082c4070a1d03ae1fd850e819b0ffc28740c587f2143a017c13b005d02ce15d811680e30ea4198401984be01c2003c0070031028e1db83e4810f0584075401b8036140a039c11d0a11016616c81508073140c0018031000a1352019c1ed0a1d00261e183a70c0100162818003098e05b40c9819109fa140c0bf850d00660024287814b0a12188c0024009874e0332002c50d09d2063c02c800507120dc418780c50006085c22681b501450016186822b00720c3c29a80c500060d0c00282170aaa11340da40058012128c21f80f90009002611d83c50bd606d4123829b0012114c021843080b3031427482a5054e016425e830b0b9d01660d281d50622113c1a180a2806705fc28684e90326) (ReplayFast.packedGroup 6 0xb8005000600040cd8012800b13fc0b480090a0613fc00284c705de0064001800700190016263850d05de000c00c800105720b5c2dd806f04320012003c41302ad001600c800300020ae40118009000e032c00280530556013429e40018006000401f80090002140c00c800700060ecc0b980010016001c0ae800109fd002e00180130a45000600b800102f2002400c80030016003c07080310a55003e005800902ce13b2005c1790032000c0008007038e04dc005800d81c21422005c003000e0064000800b074e071c0e8836f01f60034174857b00fe096c03e812b0075003600183a700320dbc012807101f60f6c1a085910ae20e240f98229045e048c019400b878e001c0168509038e04da000c0170a1a0004004850280030bbc0038003074e05e400c80fd076e0ecc0e880e10a12039400583cf00de003c1a0835500ae0004056830f061a07dc19d80b48003006400182e50b66034c000400b800e05e400c8003074e074407083b700120aa415b800b0852110400d859f0c1e0034010801d01b6005401a8555006e004200ec3cd0645003600c8007001a060401a80288037006418380008017006415b8003074e0edc1a383750036007c051812700150006001801905da0ba400484330852083c22c848708d2000400e80150932010403c401d80060064174850505c20e9c00481c50a0207a419980f7065203e408086288017001c0cf84770016112400a803503650006000800d0689006e00183b7074e0d1c1ba801f02fa028a005c00908f6122c1918325001607a2007c003076e00641d380070b7601bc0cf835508fa114401784328013000c121801b09fe003c00e80090a19007601c8508801f000c121801b09fe0bbc00180170032038401e84c6801300f40158019002e002404f84c68013131c01580190566000c1d385bb06aa0d1c1db81550486006c0038027003a04ec056800f059e16cc23f8009033d00be172802e807b000c121801b02d213fa015c2430085008e2d680028033005c00c80470a05007607a8321005601a4022824a803300f400c8023003a1424001804901da0e9c00380e50402076c02581a3046e028c2cf836705c204fa00cc16900460074001806b009203b400383a7008e017c284801901ca08040ba81a301460d9c07783968047007400183b700d6051402480ed008e006c1a585bb054a0ab4011816900b5008e0038109000e0914001401d82d20124003801d0126008a00ec06b009203b402380930039008e076850d05a2008c3044049808e140c02c8049057e000c02e85bb068e0d540d884c700a201540274059807a017402480590a120afc00180610b76021c2744061857e019c263404980c201740c4800300aa012412681e10b321634280850504c614ca024c061054a018c0fb82bd055e01740c48055000601ac06381b1007a0194024836b070e0e2411881390b1d01ae177803c80cf015412681e10a01018e01e80630b2e01961a082d10a19018e01e806b0a4d0186039850c80bb05a401e40598176000a027c10b0a7900f600180470079012602a83a7017e039c306812d0a79011e003804f008e057402484fe809f0124027804680af0e9c0d783770145013e0cd84fe808f012400180130a4607d4050804707b60d0402c404b83720502024c0570092012c0038003029203b428480e5040204540ed404b8a1204f4003804a8093015c024817b009d0166001836f010a0c92027c34b0006013c2dd40498092015e0038056809706dc2b68102808f13a40018167008e00fe01f84fe808f059c025804700b20ecc001837f078e07041a583a702f60dbc07f40598006059c025817b000e004c29181f507b60d0408880a68097011c001804b0092004a025c04b02ce148c0fa851d0006011c1ed81210aae147a02bc50d037607d4216806c8097005c0238003074e0d2c1db800706de0a640ad85f08093140400183b70aae0194282404789d214240b38007023a062a021c4e902ce000c01ec01b09fd00b628480030036001c01684f1029a13aa01cc413023e001e0018039000e044c0684039800e129c1778003002613fa019c48d0922122421c83bf05da17c2018c41302a6140a003c007033a000c00984ff0a12143420980310a8e0bc2018c003002600b60b384fe800f001c1ab84af000e0bbc041401181a60044116803c803f0dd419f40078a12000c286801309fe104c019400585ae032c2a182b9032a014c2bf858100ea0294059835504661284221845b003e026c0248088800701640018031000e001415c80cb00ae014c04f858705c200b4284834b0b1202ca016c105013100160188059000e00e4001802d0696015c064814b000a025c11582c503be0e1c02180c30321010e1b48090800b005c016834b0116140c28081ab0696022c1de8067079e0a9400280c3064a03d419181dd084e058c03180750096011c12883a504e202e2002c34b077a0f3c03380df0192022c2fa80f500ba001409c80c1071214f4094812f02c6060c02180a880bb034c185810d000900b6284810501ca052c0ed80dd01d205fc0164007800e131a02cc0590a1a00e400180cd01550166286850300b2001c0188003019a0ad4263809905c202da02cc50d02a2000a01cc0030072143429f80f305dd))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295246 : (runProg 5 (evenMask 217) (s2295246,get4 s2295246 0) p2295246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h90 h92 h113 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u91 := (R (R (R Z4017 u26 26) u27 27) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u51 := (R (R (R Z4029 u26 26) u90 90) u115 115)
  have good : Claims4 f s2295246 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3295,(R u1 Z5 1)⟩,⟨(R u92 Z591 92),Z2260,Z3606,(R u92 Z591 92)⟩,⟨Z973,(R Z2433 u103 103),(R (R Z4022 u26 26) u90 90),Z973⟩,⟨(R u30 Z1451 30),Z2863,(R u30 Z1451 30),(R u30 Z1451 30)⟩⟩,⟨⟨(R Z272 u5 5),(R u101 Z1936 101),Z3314,(R Z272 u5 5)⟩,⟨(R Z702 u94 94),(R u101 Z2317 101),Z3690,(R Z702 u94 94)⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),(R u50 Z2560 50),Z4075,(R (R (R Z1127 u82 82) u85 85) u94 94)⟩,⟨(R u30 (R Z1525 u26 26) 30),(R u57 Z2924 57),(R u30 (R Z1525 u26 26) 30),(R u30 (R Z1525 u26 26) 30)⟩⟩,⟨⟨(R u1 Z389 1),(R u57 Z2080 57),Z3372,(R u1 Z389 1)⟩,⟨Z764,Z2354,Z3868,Z764⟩,⟨Z1196,Z2753,Z1196,Z1196⟩,⟨(R u91 Z1586 91),(R u57 Z3117 57),(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨Z493,(R (R Z2194 u44 44) u171 171),Z3475,Z493⟩,⟨Z791,Z2382,Z3968,Z791⟩,⟨Z1226,Z2795,Z1226,Z1226⟩,⟨(R u50 Z1726 50),Z3231,(R u50 Z1726 50),(R u50 Z1726 50)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1854,Z3300,(R u1 Z44 1)⟩,⟨(R Z625 u5 5),Z2265,Z3633,(R Z625 u5 5)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2444,(R (R Z4030 u26 26) u90 90),(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2025,Z3318,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z714 7),Z2332,Z3746,(R u7 Z714 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4133,(R u7 Z1145 7)⟩,⟨Z1557,(R u57 (R u51 Z3001 51) 57),Z1557,Z1557⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3385,(R u1 Z398 1)⟩,⟨Z770,Z2361,Z3944,Z770⟩,⟨Z1201,(R u50 Z2760 50),Z1201,Z1201⟩,⟨(R u91 Z1591 91),(R u30 Z3167 30),(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z2219 u105 105) u123 123),Z3505,(R (R Z514 u3 3) u27 27)⟩,⟨Z798,Z2388,(R (R Z3981 u26 26) u90 90),Z798⟩,⟨(R u92 (R u91 Z1426 91) 92),(R u51 Z2807 51),(R u92 (R u91 Z1426 91) 92),(R u92 (R u91 Z1426 91) 92)⟩,⟨(R Z1734 u33 33),(R (R Z3235 u64 64) u191 191),(R Z1734 u33 33),(R Z1734 u33 33)⟩⟩⟩,⟨⟨⟨Z159,(R u101 Z1891 101),Z3304,Z159⟩,⟨(R (R Z647 u69 69) u73 73),Z2276,Z3651,(R (R Z647 u69 69) u73 73)⟩,⟨(R u30 Z1081 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4050,(R u30 Z1081 30)⟩,⟨(R u30 Z1504 30),Z2886,(R u30 Z1504 30),(R u30 Z1504 30)⟩⟩,⟨⟨(R u7 Z339 7),(R Z2033 u39 39),Z3323,(R u7 Z339 7)⟩,⟨(R u71 Z739 71),Z2340,Z3757,(R u71 Z739 71)⟩,⟨(R u71 Z1163 71),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u179 179),Z4151,(R u71 Z1163 71)⟩,⟨Z1569,(R u57 (R u51 Z3013 51) 57),Z1569,Z1569⟩⟩,⟨⟨Z447,(R Z2165 u105 105),Z3413,Z447⟩,⟨Z775,Z2368,Z3952,Z775⟩,⟨Z1206,Z2767,Z1206,Z1206⟩,⟨Z1606,Z3198,Z1606,Z1606⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z2251,Z3524,(R (R Z541 u67 67) u73 73)⟩,⟨Z804,(R Z2404 u39 39),Z3997,Z804⟩,⟨(R u92 (R u91 Z1430 91) 92),(R u51 Z2813 51),(R u92 (R u91 Z1430 91) 92),(R u92 (R u91 Z1430 91) 92)⟩,⟨(R u51 Z1773 51),(R (R Z3259 u123 123) u125 125),(R u51 Z1773 51),(R u51 Z1773 51)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u37 Z1908 37),Z3309,(R Z164 u3 3)⟩,⟨(R u30 Z671 30),(R u37 Z2291 37),Z3666,(R u30 Z671 30)⟩,⟨(R u30 Z1094 30),Z2482,Z4063,(R u30 Z1094 30)⟩,⟨(R u30 Z1515 30),Z2910,(R u30 Z1515 30),(R u30 Z1515 30)⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z2067 57),Z3328,(R u7 Z343 7)⟩,⟨(R u71 Z746 71),Z2345,Z3823,(R u71 Z746 71)⟩,⟨Z1189,(R (R Z2696 u114 114) u115 115),Z1189,Z1189⟩,⟨Z1581,(R u57 Z3110 57),Z1581,Z1581⟩⟩,⟨⟨(R Z461 u26 26),Z2170,Z3427,(R Z461 u26 26)⟩,⟨Z780,Z2372,Z3959,Z780⟩,⟨Z1220,(R u50 Z2772 50),Z1220,Z1220⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z3208 u94 94) u125 125),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2256,Z3599,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u51 Z924 51),Z2414,Z4008,(R u51 Z924 51)⟩,⟨Z1447,(R Z2830 u39 39),Z1447,Z1447⟩,⟨Z1819,Z3291,Z1819,Z1819⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3296,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z594,Z2261,Z3610,Z594⟩,⟨Z976,Z2435,(R (R Z4025 u26 26) u90 90),Z976⟩,⟨(R Z1473 u157 157),Z2869,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z287,(R u101 Z1937 101),Z3315,Z287⟩,⟨(R Z704 u94 94),(R (R Z2325 u105 105) u125 125),Z3691,(R Z704 u94 94)⟩,⟨(R u7 Z1135 7),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4077,(R u7 Z1135 7)⟩,⟨Z1553,(R u57 Z2928 57),Z1553,Z1553⟩⟩,⟨⟨(R u1 Z392 1),Z2117,Z3373,(R u1 Z392 1)⟩,⟨Z765,Z2356,Z3939,Z765⟩,⟨Z1197,(R u50 Z2754 50),Z1197,Z1197⟩,⟨Z1588,(R u57 Z3118 57),Z1588,Z1588⟩⟩,⟨⟨Z494,(R (R Z2195 u44 44) u171 171),Z3495,Z494⟩,⟨Z794,Z2383,Z3971,Z794⟩,⟨(R u57 Z1254 57),Z2799,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u50 Z1728 50),(R (R Z3232 u64 64) u191 191),(R u50 Z1728 50),(R u50 Z1728 50)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1875 37),Z3301,(R u1 Z45 1)⟩,⟨Z628,Z2267,Z3635,Z628⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2450,(R (R Z4031 u26 26) u90 90),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),(R (R Z2882 u52 52) u184 184),(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z2028,Z3319,(R u71 Z330 71)⟩,⟨(R u7 Z722 7),Z2333,Z3752,(R u7 Z722 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4136,(R u7 Z1146 7)⟩,⟨Z1562,(R u57 Z3002 57),Z1562,Z1562⟩⟩,⟨⟨Z440,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3386,Z440⟩,⟨Z771,Z2362,Z3945,Z771⟩,⟨Z1202,(R u50 Z2764 50),Z1202,Z1202⟩,⟨(R u91 Z1592 91),(R u30 Z3168 30),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z2220 u105 105) u123 123),Z3506,(R (R Z519 u3 3) u27 27)⟩,⟨Z799,Z2389,Z3984,Z799⟩,⟨(R u92 (R u91 Z1427 91) 92),Z2808,(R u92 (R u91 Z1427 91) 92),(R u92 (R u91 Z1427 91) 92)⟩,⟨Z1749,(R (R Z3236 u64 64) u191 191),Z1749,Z1749⟩⟩⟩,⟨⟨⟨Z160,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3305,Z160⟩,⟨Z652,(R u37 Z2278 37),Z3661,Z652⟩,⟨(R u30 Z1087 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4056,(R u30 Z1087 30)⟩,⟨(R u30 Z1509 30),Z2889,(R u30 Z1509 30),(R u30 Z1509 30)⟩⟩,⟨⟨(R u7 Z340 7),(R Z2034 u39 39),Z3324,(R u7 Z340 7)⟩,⟨(R u71 Z740 71),Z2341,Z3816,(R u71 Z740 71)⟩,⟨(R u71 Z1175 71),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u179 179),Z4163,(R u71 Z1175 71)⟩,⟨(R Z1574 u27 27),Z3052,(R Z1574 u27 27),(R Z1574 u27 27)⟩⟩,⟨⟨Z451,(R (R Z2166 u105 105) u122 122),Z3417,Z451⟩,⟨Z776,Z2369,Z3956,Z776⟩,⟨Z1209,Z2768,Z1209,Z1209⟩,⟨(R u30 Z1608 30),(R (R Z3205 u122 122) u125 125),(R u30 Z1608 30),(R u30 Z1608 30)⟩⟩,⟨⟨Z546,Z2252,Z3545,Z546⟩,⟨(R u50 Z877 50),(R Z2408 u39 39),(R (R Z3999 u26 26) u90 90),(R u50 Z877 50)⟩,⟨(R u92 Z1438 92),Z2815,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z3260 u123 123) u125 125),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩⟩,⟨⟨⟨Z185,(R u37 Z1910 37),Z3310,Z185⟩,⟨(R Z674 u142 142),(R Z2299 u173 173),Z3668,(R Z674 u142 142)⟩,⟨(R (R (R Z1123 u82 82) u85 85) u94 94),Z2485,Z4064,(R (R (R Z1123 u82 82) u85 85) u94 94)⟩,⟨(R u30 Z1516 30),Z2911,(R u30 Z1516 30),(R u30 Z1516 30)⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z2070 57),Z3351,(R u7 Z344 7)⟩,⟨(R u71 Z751 71),Z2346,Z3824,(R u71 Z751 71)⟩,⟨Z1191,(R (R Z2697 u114 114) u115 115),Z1191,Z1191⟩,⟨Z1582,(R u57 Z3111 57),Z1582,Z1582⟩⟩,⟨⟨(R Z465 u26 26),Z2185,Z3443,(R Z465 u26 26)⟩,⟨Z782,Z2374,Z3960,Z782⟩,⟨Z1222,Z2777,Z1222,Z1222⟩,⟨(R Z1656 u94 94),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2257,Z3601,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),Z2418,Z4013,(R (R (R Z938 u3 3) u17 17) u27 27)⟩,⟨(R u30 Z1448 30),Z2841,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z1822,Z3292,Z1822,Z1822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1848,Z3298,(R u1 Z38 1)⟩,⟨Z599,Z2263,Z3613,Z599⟩,⟨Z982,Z2437,(R (R Z4026 u26 26) u90 90),Z982⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z2875,(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z293,(R u101 Z1939 101),Z3316,Z293⟩,⟨(R u7 Z710 7),Z2329,Z3696,(R u7 Z710 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4078,(R u7 Z1139 7)⟩,⟨Z1555,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z1555,Z1555⟩⟩,⟨⟨(R u1 Z395 1),Z2135,Z3382,(R u1 Z395 1)⟩,⟨Z768,Z2358,Z3940,Z768⟩,⟨Z1199,Z2755,Z1199,Z1199⟩,⟨Z1589,(R u57 Z3124 57),Z1589,Z1589⟩⟩,⟨⟨Z497,(R (R Z2217 u105 105) u123 123),Z3500,Z497⟩,⟨Z795,Z2385,Z3973,Z795⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R Z2802 u114 114) u117 117),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨(R u50 Z1729 50),(R (R Z3233 u64 64) u191 191),(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩⟩,⟨⟨⟨Z155,(R u37 Z1885 37),Z3302,Z155⟩,⟨Z629,Z2269,Z3644,Z629⟩,⟨(R (R Z1044 u5 5) u17 17),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4032 u26 26) u90 90),(R (R Z1044 u5 5) u17 17)⟩,⟨(R u30 Z1502 30),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u30 Z1502 30),(R u30 Z1502 30)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2029,Z3321,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z723 7),Z2335,Z3754,(R u7 Z723 7)⟩,⟨(R u7 Z1148 7),(R u51 Z2613 51),Z4138,(R u7 Z1148 7)⟩,⟨Z1563,(R u57 (R u51 Z3010 51) 57),Z1563,Z1563⟩⟩,⟨⟨Z441,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3388,Z441⟩,⟨Z773,Z2365,Z3948,Z773⟩,⟨Z1203,(R u50 Z2765 50),Z1203,Z1203⟩,⟨(R u91 Z1597 91),(R u30 Z3178 30),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z2222 u105 105) u123 123),Z3519,(R u91 Z529 91)⟩,⟨Z800,Z2392,Z3990,Z800⟩,⟨(R u92 (R u91 Z1428 91) 92),Z2810,(R u92 (R u91 Z1428 91) 92),(R u92 (R u91 Z1428 91) 92)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3247,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z161,(R u37 Z1906 37),Z3306,Z161⟩,⟨(R u30 Z664 30),(R u37 Z2284 37),Z3663,(R u30 Z664 30)⟩,⟨(R u30 Z1091 30),Z2465,Z4058,(R u30 Z1091 30)⟩,⟨(R u30 Z1510 30),Z2908,(R u30 Z1510 30),(R u30 Z1510 30)⟩⟩,⟨⟨(R u7 Z341 7),Z2054,Z3325,(R u7 Z341 7)⟩,⟨(R u71 Z742 71),Z2342,Z3820,(R u71 Z742 71)⟩,⟨Z1182,Z2690,Z4164,Z1182⟩,⟨(R Z1579 u27 27),(R (R Z3099 u122 122) u123 123),(R Z1579 u27 27),(R Z1579 u27 27)⟩⟩,⟨⟨Z453,(R (R Z2167 u105 105) u122 122),Z3424,Z453⟩,⟨Z777,Z2370,Z3957,Z777⟩,⟨Z1210,(R u50 Z2770 50),Z1210,Z1210⟩,⟨(R u30 Z1609 30),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u30 Z1609 30),(R u30 Z1609 30)⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2253,Z3550,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u50 Z880 50),Z2409,Z4001,(R u50 Z880 50)⟩,⟨(R u92 Z1440 92),(R u51 Z2817 51),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R Z3262 u123 123),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115)⟩⟩⟩,⟨⟨⟨Z247,(R u37 Z1911 37),Z3312,Z247⟩,⟨Z683,(R u101 Z2304 101),Z3670,Z683⟩,⟨(R (R (R Z1124 u82 82) u85 85) u94 94),Z2486,Z4067,(R (R (R Z1124 u82 82) u85 85) u94 94)⟩,⟨(R u30 Z1520 30),(R u57 Z2919 57),(R u30 Z1520 30),(R u30 Z1520 30)⟩⟩,⟨⟨(R Z360 u136 136),(R u57 Z2074 57),Z3352,(R Z360 u136 136)⟩,⟨Z758,Z2347,Z3854,Z758⟩,⟨Z1193,(R u37 Z2703 37),Z1193,Z1193⟩,⟨(R u91 Z1584 91),(R u57 Z3112 57),(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨Z479,(R (R Z2191 u44 44) u171 171),Z3469,Z479⟩,⟨Z787,Z2375,(R (R Z3962 u26 26) u90 90),Z787⟩,⟨Z1223,Z2793,Z1223,Z1223⟩,⟨Z1712,Z3211,Z1712,Z1712⟩⟩,⟨⟨(R u92 Z575 92),Z2258,Z3602,(R u92 Z575 92)⟩,⟨Z970,Z2420,(R (R Z4018 u26 26) u90 90),Z970⟩,⟨(R u30 Z1449 30),(R (R (R Z2855 u103 103) u115 115) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z1831,Z3293,Z1831,Z1831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1851,Z3299,(R u1 Z39 1)⟩,⟨(R Z621 u5 5),Z2264,Z3632,(R Z621 u5 5)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2439,(R (R Z4027 u26 26) u90 90),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z2011,Z3317,(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z713 7),Z2330,Z3743,(R u7 Z713 7)⟩,⟨(R u7 Z1143 7),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z4112,(R u7 Z1143 7)⟩,⟨Z1556,(R u57 Z3000 57),Z1556,Z1556⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3384,(R u1 Z396 1)⟩,⟨Z769,Z2359,(R (R Z3942 u26 26) u90 90),Z769⟩,⟨Z1200,(R u50 Z2758 50),Z1200,Z1200⟩,⟨(R u91 Z1590 91),Z3158,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨Z500,(R Z2218 u105 105),Z3501,Z500⟩,⟨Z797,Z2386,Z3978,Z797⟩,⟨(R u92 (R u91 Z1425 91) 92),Z2806,(R u92 (R u91 Z1425 91) 92),(R u92 (R u91 Z1425 91) 92)⟩,⟨(R u50 Z1732 50),(R (R Z3234 u64 64) u191 191),(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩⟩,⟨⟨⟨Z158,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3303,Z158⟩,⟨Z635,Z2270,Z3645,Z635⟩,⟨Z1076,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4033 u26 26) u90 90),Z1076⟩,⟨(R u30 Z1503 30),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u30 Z1503 30),(R u30 Z1503 30)⟩⟩,⟨⟨Z334,Z2031,Z3322,Z334⟩,⟨(R u7 Z725 7),Z2336,Z3756,(R u7 Z725 7)⟩,⟨(R u7 Z1149 7),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u179 179),Z4150,(R u7 Z1149 7)⟩,⟨Z1568,(R u57 Z3011 57),Z1568,Z1568⟩⟩,⟨⟨Z444,(R (R Z2164 u105 105) u122 122),Z3390,Z444⟩,⟨Z774,Z2367,Z3951,Z774⟩,⟨Z1205,(R u50 Z2766 50),Z1205,Z1205⟩,⟨(R u91 Z1598 91),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨(R u91 Z538 91),Z2250,Z3522,(R u91 Z538 91)⟩,⟨Z802,Z2401,Z3991,Z802⟩,⟨(R u92 (R u91 Z1429 91) 92),(R u51 Z2811 51),(R u92 (R u91 Z1429 91) 92),(R u92 (R u91 Z1429 91) 92)⟩,⟨Z1765,(R (R Z3258 u123 123) u125 125),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R u37 Z1907 37),Z3308,(R Z163 u3 3)⟩,⟨(R u30 Z668 30),(R u37 Z2290 37),Z3665,(R u30 Z668 30)⟩,⟨(R u30 Z1093 30),Z2467,Z4061,(R u30 Z1093 30)⟩,⟨(R u30 Z1514 30),Z2909,(R u30 Z1514 30),(R u30 Z1514 30)⟩⟩,⟨⟨(R u7 Z342 7),Z2057,Z3327,(R u7 Z342 7)⟩,⟨(R u71 Z745 71),Z2343,Z3821,(R u71 Z745 71)⟩,⟨Z1184,Z2692,Z4167,Z1184⟩,⟨(R u91 Z1580 91),(R u57 Z3106 57),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨Z455,(R (R Z2168 u105 105) u122 122),Z3425,Z455⟩,⟨Z778,Z2371,Z3958,Z778⟩,⟨Z1212,(R u50 Z2771 50),Z1212,Z1212⟩,⟨(R u30 Z1620 30),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u30 Z1620 30),(R u30 Z1620 30)⟩⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z2254,Z3598,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R (R Z885 u17 17) u26 26),Z2411,Z4002,(R (R Z885 u17 17) u26 26)⟩,⟨(R u92 (R Z1446 u90 90) 92),(R u51 Z2824 51),(R u92 (R Z1446 u90 90) 92),(R u92 (R Z1446 u90 90) 92)⟩,⟨Z1818,(R (R Z3263 u123 123) u125 125),Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u37 Z1913 37),Z3313,(R Z270 u5 5)⟩,⟨(R Z701 u94 94),(R u101 Z2311 101),Z3689,(R Z701 u94 94)⟩,⟨(R (R Z1126 u85 85) u94 94),Z2487,Z4071,(R (R Z1126 u85 85) u94 94)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R u57 Z2921 57),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩⟩,⟨⟨(R u71 Z368 71),(R u57 Z2076 57),Z3353,(R u71 Z368 71)⟩,⟨Z759,Z2348,Z3866,Z759⟩,⟨Z1195,(R (R Z2722 u49 49) u181 181),Z1195,Z1195⟩,⟨(R u91 Z1585 91),(R u57 Z3116 57),(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R (R Z2193 u44 44) u171 171),Z3470,(R (R (R Z490 u66 66) u73 73) u90 90)⟩,⟨Z788,Z2377,Z3964,Z788⟩,⟨Z1224,Z2794,Z1224,Z1224⟩,⟨(R u50 Z1724 50),Z3225,(R u50 Z1724 50),(R u50 Z1724 50)⟩⟩,⟨⟨(R u92 Z588 92),Z2259,Z3604,(R u92 Z588 92)⟩,⟨Z971,(R Z2432 u103 103),(R (R Z4019 u26 26) u90 90),Z971⟩,⟨(R u30 Z1450 30),Z2859,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),Z3294,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z1842 u44 44) u52 52) u164 164)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2295246 ok2295246)
