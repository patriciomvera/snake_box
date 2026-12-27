import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2480017 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1409103) (lf 286739) (lf 286739)) (lf 1368103) (lf 630851) (lf 140203773485287)) (node (node (lf 385055) (lf 16913031292) (lf 385055) (lf 385055)) (lf 4228259887) (lf 1108007568553951430) (lf 8523833435)) (node (lf 12282224791) (lf 1499191) (lf 140202699579551) (lf 3162383)) (node (lf 53330676293663) (lf 17114325175) (lf 57731273498665) (lf 12214255623))) (node (node (node (lf 2483200005) (lf 12080283700) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 6241755205) (lf 1153052362330144976)) (node (node (lf 3288473609) (lf 15033172047) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 6376104027) (lf 1153060609606910172)) (node (lf 101165808402568) (lf 9076653869361651826838) (lf 9445746397716005126304) (lf 3309863)) (node (lf 123705863938193) (lf 141300197695665) (lf 128108474212521) (lf 15033171975))) (node (node (node (lf 188423) (lf 125356540198966) (lf 188423) (lf 188423)) (lf 101716168335497) (lf 778319) (lf 2023651)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 68725987057693) (lf 140204578693311)) (node (lf 88521223397525) (lf 16845725851) (lf 1876069) (lf 3195211)) (node (lf 15235113123) (lf 55530505183301) (lf 68726792429645) (lf 109961632350236))) (node (node (node (lf 110512261177481) (lf 13422362691) (lf 110512261177481) (lf 110512261177481)) (lf 15771984035) (lf 5839167571) (lf 8523800663)) (node (lf 10537312403) (lf 12282388627) (lf 1135030266232406172) (lf 17249050817)) (node (lf 6375612447) (lf 69823350956079) (lf 4353927054535982596134) (lf 3244399)) (node (lf 99517413499043) (lf 98530627489893313900199942) (lf 139104127590573) (lf 109962437656616)))) (node (node (node (node (lf 1335429) (lf 15033794656) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 12175328519692063703106) (lf 9372022478413690945710)) (node (node (lf 1187975) (lf 13893173320) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 1108007568553853078) (lf 2072827)) (node (lf 118209782210711) (lf 531458844581576726) (lf 1843297) (lf 3293455)) (node (lf 10625612834976808796176) (lf 140200551833759) (lf 7047258185) (lf 548871))) (node (node (node (lf 10000343173) (lf 126455917625396) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 14027432133) (lf 1153052362061512880)) (node (node (lf 10805715085) (lf 15436734566) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 14832853147) (lf 140754468831452)) (node (lf 10671595675) (lf 12416639157) (lf 6913040483) (lf 3178813)) (node (lf 15101075617) (lf 1153027620231053472) (lf 7449976939) (lf 15436144742))) (node (node (node (lf 1237127) (lf 12885450816) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 1827023) (lf 2056403)) (node (node (lf 14161207443) (lf 125359358771296) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 105180088500219139439820828) (lf 9445881521099734106302)) (node (lf 121506572230805) (lf 137451705548954) (lf 486444291670442020) (lf 3342667)) (node (lf 55528088969251) (lf 55531042021381) (lf 16980484331) (lf 117658213859356))) (node (node (node (lf 95117487743109) (lf 1695939) (lf 95117487743109) (lf 95117487743109)) (lf 130304007577771) (lf 14430134419) (lf 7986667575)) (node (lf 12147990677) (lf 33538661834773) (lf 69825498701855) (lf 3162371)) (node (lf 10805829787) (lf 11732696719620923834398) (lf 128108608413863) (lf 3342703)) (node (lf 95119098552453) (lf 8486466157489704943750) (lf 1957999) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 17047060606) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 1925325) (lf 16040960177)) (node (node (lf 1302663) (lf 125357748158536) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 712789) (lf 2056427)) (node (lf 12416458903) (lf 105015777091735) (lf 141302345490653) (lf 3277079)) (node (lf 123705863954589) (lf 35738289143840) (lf 15638257893) (lf 13422878792))) (node (node (node (lf 11074117765) (lf 12214362166) (lf 11074117765) (lf 11074117765)) (lf 468400752277372964) (lf 15906480325) (lf 974899)) (node (node (lf 11879456905) (lf 17047347326) (lf 11879456905) (lf 11879456905)) (lf 11879702697) (lf 9224371956933029675162) (lf 572024230805094494)) (node (lf 14698143899) (lf 106115288703145) (lf 6913024035) (lf 3309885)) (node (lf 3422904355) (lf 581699) (lf 15906726115) (lf 17046757502))) (node (node (node (lf 9740205138888510980100) (lf 13893107776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 163834346455083) (lf 15101206733) (lf 1728691)) (node (node (lf 29139004465171) (lf 126459138850916) (lf 29139004465171) (lf 29139004465171)) (lf 3691405347) (lf 139103322218701) (lf 9408965512754617893054)) (node (lf 121506572181645) (lf 68723839311925) (lf 1062977070778040484) (lf 3211615)) (node (lf 55528088969221) (lf 125907571875973) (lf 139104127639725) (lf 138548935098396))) (node (node (node (lf 95118293049477) (lf 14362894422) (lf 95118293049477) (lf 95118293049477)) (lf 130303739076749) (lf 46734814781461) (lf 16577781975)) (node (lf 1237015) (lf 29140413874196) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 10671579287) (lf 17114341567) (lf 9076870068535266394278) (lf 10469212167)) (node (lf 125905424130181) (lf 110514274869385) (lf 13503516619794991923246) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 1925315) (lf 15906709713)) (node (node (lf 1695919) (lf 688207) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 794709) (lf 68727664902236)) (node (lf 828750302433935496) (lf 7010591510958326464662) (lf 141302345474257) (lf 3277089)) (node (lf 10805813393) (lf 106115691389089) (lf 15638257833) (lf 688135))) (node (node (node (lf 13221798021) (lf 13893025846) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 15906480269) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 15435874388) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 68725718605853) (lf 572022031244836926)) (node (lf 51129505521685) (lf 864792845495992488) (lf 15772475619) (lf 3211591)) (node (lf 12013838499) (lf 1630403) (lf 15772442795) (lf 100066027552796))) (node (node (node (lf 13490004101) (lf 125357211287616) (lf 13490004101) (lf 13490004101)) (lf 129204227498147) (lf 14027399313) (lf 974951)) (node (node (lf 46731190509573) (lf 139653412798566) (lf 46731190509573) (lf 46731190509573)) (lf 12148170915) (lf 1135030266232520908) (lf 17249067233)) (node (lf 990878240020267148) (lf 1564735) (lf 1062977070777794724) (lf 3342687)) (node (lf 10773348927598900822020) (lf 1026930679425286276) (lf 16980484301) (lf 100066832859176))) (node (node (node (lf 918828891648401540) (lf 15302418532) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062946280693907596) (lf 51132995510293) (lf 8523849851)) (node (lf 10256777031044682629126) (lf 101167217918100) (lf 140202833862871) (lf 3326211)) (node (lf 14966841503) (lf 140200686117039) (lf 9076870067985174806694) (lf 1409031)) (node (lf 125906229436549) (lf 1044945627757707400) (lf 16040943791) (lf 12886310976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239321546787) (lf 745551) (lf 131407411994799)) (node (node (lf 647199) (lf 17046683715) (lf 647199) (lf 647199)) (lf 7449485359) (lf 999917328870719638) (lf 17114833147)) (node (lf 14429708439) (lf 30239992635415) (lf 8265145767599913156766) (lf 3211535)) (node (lf 35736342732817) (lf 17114325167) (lf 7047274569) (lf 12214919222))) (node (node (node (lf 4630683653) (lf 117659824472116) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 7315497029) (lf 1153052362330144944)) (node (node (lf 5435957257) (lf 15034081376) (lf 5435957257) (lf 5435957257)) (lf 35737416622121) (lf 14967087323) (lf 140754468946156)) (node (lf 101165808386184) (lf 9076653868811560468630) (lf 1153045214564843680) (lf 3309867)) (node (lf 123708011454621) (lf 869299194036617376) (lf 15638012073) (lf 15033491552))) (node (node (node (lf 319495) (lf 126456051843126) (lf 319495) (lf 319495)) (lf 97318121808009) (lf 909391) (lf 2023635)) (node (node (lf 12013707411) (lf 126458199326806) (lf 12013707411) (lf 12013707411)) (lf 12953460905) (lf 68725718556749) (lf 140204310388959)) (node (lf 88521223397517) (lf 104465551409306) (lf 486445941139456068) (lf 3244363)) (node (lf 8338730055520019054755) (lf 55531042054213) (lf 1639370194860933196) (lf 10469629980))) (node (node (node (lf 13490266249) (lf 13423370312) (lf 13490266249) (lf 13490266249)) (lf 1053937981860438178) (lf 5704933395) (lf 8523800631)) (node (lf 12147925139) (lf 1466531) (lf 1826911) (lf 141304224555201)) (node (lf 4228112411) (lf 69823350956063) (lf 4353900032388126785574) (lf 3260783)) (node (lf 125905692565667) (lf 127008023060679) (lf 130307497500845) (lf 11274936360)))) (node (node (node (node (lf 1597573) (lf 15302230116) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 1695949) (lf 16040960233)) (node (node (lf 1302673) (lf 13422461000) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 9076798001593970114710) (lf 17114816747)) (node (lf 10805764245) (lf 531454995955236886) (lf 53332690051105) (lf 3326223)) (node (lf 10625756950164884652048) (lf 9371810785588483047582) (lf 7047258153) (lf 1105987))) (node (node (node (lf 11074084997) (lf 138550545711156) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 14832771277) (lf 1153051262549885104)) (node (node (lf 11879456909) (lf 16912449615) (lf 11879456909) (lf 11879456909)) (lf 106114751783085) (lf 14967070931) (lf 2089087)) (node (lf 10537361555) (lf 106115288719529) (lf 7181475939) (lf 3195197)) (node (lf 123708011454609) (lf 9445602264933327044768) (lf 7315742819) (lf 16912449543))) (node (node (node (lf 1368199) (lf 13087801408) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 1958095) (lf 2056371)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 3691421747) (lf 139103322218715) (lf 9445881521099733975230)) (node (lf 121506572230797) (lf 137450900242586) (lf 486445941139210276) (lf 3277139)) (node (lf 55528894275619) (lf 97926090784102505085681668) (lf 15906726061) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 688195) (lf 95118293082253) (lf 95118293082253)) (lf 95119232770189) (lf 14698569875) (lf 17114783975)) (node (lf 12147925125) (lf 33538661720085) (lf 69825364451415) (lf 3187075)) (node (lf 10805829783) (lf 12953575607) (lf 131407143526567) (lf 3252619)) (node (lf 125905692598437) (lf 1646665) (lf 69826438324327) (lf 123156577386536)))) (node (node (node (node (lf 1597587) (lf 100067638165556) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 1794255) (lf 17248936169)) (node (node (lf 1433735) (lf 126457259802696) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 794711) (lf 2056411)) (node (lf 12416376969) (lf 135802505339063) (lf 123710025212065) (lf 3326231)) (node (lf 12953329823) (lf 35738289045536) (lf 128108608659657) (lf 1695751))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (lf 468396903785332744) (lf 13758931085) (lf 1007715)) (node (node (lf 11879587985) (lf 14362001492) (lf 11879587985) (lf 11879587985)) (lf 12953460911) (lf 1810525) (lf 572024230805094462)) (node (lf 14698111123) (lf 12953526453) (lf 15504023779) (lf 3326271)) (node (lf 3615787041520735256611) (lf 680003) (lf 15906726059) (lf 92369446043676))) (node (node (node (lf 9731907717) (lf 12885590080) (lf 9731907717) (lf 9731907717)) (lf 96218878664867) (lf 14027432081) (lf 1126035161941164210)) (node (node (lf 46731190509587) (lf 138553766936676) (lf 46731190509587) (lf 46731190509587)) (lf 3691405331) (lf 123709890863261) (lf 17249067261)) (node (lf 720662262378037388) (lf 68723839311901) (lf 8707908163813707907236) (lf 3244383)) (node (lf 55528894275589) (lf 125907840311429) (lf 16980484325) (lf 139648446742556))) (node (node (node (lf 112710479093893) (lf 15033172035) (lf 112710479093893) (lf 112710479093893)) (lf 792728653582860428) (lf 6241820741) (lf 16577781943)) (node (lf 30238650327059) (lf 32988905898004) (lf 123710025195735) (lf 3260675)) (node (lf 12819095707) (lf 106115691372719) (lf 8781695141208057757862) (lf 10470088732)) (node (lf 99517413499013) (lf 1044949476249747652) (lf 13503584176538449985582) (lf 139649252048936)))) (node (node (node (node (lf 1409359877) (lf 109963242962996) (lf 1409359877) (lf 1409359877)) (lf 100617059360931) (lf 1925339) (lf 17248919729)) (node (node (lf 927837191354318982) (lf 1695828) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 696393) (lf 68727664902204)) (node (lf 87970997764232) (lf 9076653869361651925158) (lf 1153045214564942032) (lf 3178789)) (node (lf 12953329821) (lf 141300197744825) (lf 128108608430249) (lf 1106004))) (node (node (node (lf 7231862348606289805445) (lf 12214501430) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 1204243) (lf 16912449620) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 68725987057749) (lf 141304358953183)) (node (lf 51131384602653) (lf 12819194011) (lf 15504007331) (lf 3227975)) (node (lf 15235063971) (lf 1728707) (lf 9224444023324234498218) (lf 105563585773596))) (node (node (node (lf 110512261111941) (lf 126456722931776) (lf 110512261111941) (lf 110512261111941)) (lf 15772000427) (lf 15101206673) (lf 974935)) (node (node (lf 46732801187861) (lf 139654889193596) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 1008927827197264028) (lf 17249067201)) (node (lf 990879889489035404) (lf 35738356211759) (lf 1892455) (lf 3244397)) (node (lf 95119098552483) (lf 1026932878448541828) (lf 16980484269) (lf 105564391079976))) (node (node (node (lf 253969) (lf 15435874371) (lf 253969) (lf 253969)) (lf 1062944631225090188) (lf 414377900465750036) (lf 8389615723)) (node (lf 10671546515) (lf 828761849185206420) (lf 123710025162911) (lf 3350935)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 1908841) (lf 1409159)) (node (lf 8412526040113757855906) (lf 1044949476249747592) (lf 17114718439) (lf 1409091))))) (node (node (node (node (node (lf 1106053) (lf 1409108) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 876623) (lf 140203773485231)) (node (node (lf 647215) (lf 17047249022) (lf 647215) (lf 647215)) (lf 4228243499) (lf 1108007568553951382) (lf 16980599019)) (node (lf 14429905047) (lf 279253416822489110) (lf 9371954918371161129118) (lf 3244303)) (node (lf 53330676293661) (lf 17114325151) (lf 7047274537) (lf 12885426183))) (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 7315628109) (lf 1071986469257216176)) (node (node (lf 3288604689) (lf 15301640271) (lf 3288604689) (lf 3288604689)) (lf 35737416572945) (lf 14832853203) (lf 140754468946140)) (node (lf 1269787) (lf 106115288719541) (lf 1153045214430625952) (lf 3178801)) (node (lf 12953329809) (lf 1153027620231119024) (lf 1049465172316979368) (lf 15301640199))) (node (node (node (lf 581639) (lf 138550679928886) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 1712335) (lf 2023603)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 11879653521) (lf 68725718556701) (lf 140203773386943)) (node (lf 121506840682651) (lf 137451705614506) (lf 486445941139456036) (lf 3260747)) (node (lf 1351717) (lf 55530236715013) (lf 1639378441399517260) (lf 13892812828))) (node (node (node (lf 7379454313395251101828) (lf 1695811) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318390292645) (lf 102157552558725185994768402) (lf 7986798679)) (node (lf 99516339626131) (lf 1466515) (lf 69825498701915) (lf 17248821441)) (node (lf 4228112407) (lf 69823216672815) (lf 4353927054535982366758) (lf 3285391)) (node (lf 125906229436579) (lf 7896134315035445444742) (lf 139104127393965) (lf 13892911144)))) (node (node (node (node (lf 1204359) (lf 15436447846) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 1679555) (lf 17248936173)) (node (node (lf 1433745) (lf 117661166649416) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 6510272597) (lf 17114816731)) (node (lf 12416376981) (lf 531458844581478422) (lf 436900847076114464) (lf 3178773)) (node (lf 10805829789) (lf 1581121) (lf 57731139051561) (lf 1597575))) (node (node (node (lf 13221568645) (lf 139650057355316) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 15906513101) (lf 1007735)) (node (node (lf 14026940557) (lf 16913129596) (lf 14026940557) (lf 14026940557)) (lf 11879702701) (lf 14967070875) (lf 69827243663455)) (node (lf 14698127515) (lf 12953526455) (lf 6778806307) (lf 3244349)) (node (lf 8265006124671624773776) (lf 1153027619828400288) (lf 7449960547) (lf 16912539772))) (node (node (node (lf 1630343) (lf 109964048269376) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 1712209) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187619) (lf 123709890977949) (lf 9445881521099197104318)) (node (lf 121506840682645) (lf 1126004372394033306) (lf 125909316706469) (lf 3277149)) (node (lf 29139809902597) (lf 125907840344261) (lf 139104127639781) (lf 125354795368476))) (node (node (node (lf 112710479126669) (lf 1597524) (lf 112710479126669) (lf 112710479126669)) (lf 130303739125925) (lf 981902380672499858) (lf 17114783959)) (node (lf 99516339626117) (lf 32988906012708) (lf 69825364451359) (lf 3195139)) (node (lf 12819112095) (lf 12953575599) (lf 131407143297191) (lf 3187075)) (node (lf 99517145063557) (lf 40136939708425) (lf 69826438324271) (lf 125355600674856)))) (node (node (node (node (lf 1597603) (lf 105565196386356) (lf 1597603) (lf 1597603)) (lf 100617059377319) (lf 1925327) (lf 16040927409)) (node (node (lf 1433759) (lf 138551887888456) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 712777) (lf 2072701)) (node (lf 12416458901) (lf 105015642841255) (lf 141302345490641) (lf 3178785)) (node (lf 15100813471) (lf 35738154827808) (lf 128108608659625) (lf 1105999))) (node (node (node (lf 11074183301) (lf 109963377180726) (lf 11074183301) (lf 11074183301)) (lf 468400752277372936) (lf 15906611405) (lf 1007699)) (node (node (lf 14027071633) (lf 15033172052) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 68725987057755) (lf 572024230804963390)) (node (lf 981871590655615122) (lf 12416622761) (lf 15772459235) (lf 3350935)) (node (lf 11208532131) (lf 811075) (lf 16040943843) (lf 11544002588))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 11745468587) (lf 15101206729) (lf 2023543)) (node (node (lf 46732801122323) (lf 139653278580836) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 139103322218653) (lf 141304359002337)) (node (lf 990879889489084564) (lf 68723570810909) (lf 1044961022799544484) (lf 3277151)) (node (lf 10773132748219717271556) (lf 1026932878649893058) (lf 15906676941) (lf 11544100904))) (node (node (node (lf 112711552966797) (lf 15033983072) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907620) (lf 6241820693) (lf 16577650871)) (node (lf 47832446984211) (lf 101716973625493) (lf 140202833862875) (lf 3285391)) (node (lf 14966579355) (lf 106115691372703) (lf 9076843046387410583718) (lf 11274616839)) (node (lf 125906229502117) (lf 936859236700815496) (lf 16040943847) (lf 12081004596)))) (node (node (node (node (lf 2483101701) (lf 12080242740) (lf 2483101701) (lf 2483101701)) (lf 127005338427555) (lf 1053962173398220994) (lf 15906513073)) (node (node (lf 1187857) (lf 14362001487) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 794697) (lf 68727664771132)) (node (lf 101165808402580) (lf 9076653869361651925142) (lf 1013431976714698912) (lf 3195173)) (node (lf 15100813469) (lf 141300197744817) (lf 15638241481) (lf 14362001415))) (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 128104447402149) (lf 1695823) (lf 549504032302579762)) (node (node (lf 1543675923) (lf 17046683732) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 53332555767837) (lf 141304358887647)) (node (lf 3394471143134332141588) (lf 16845889691) (lf 15772442787) (lf 3342663)) (node (lf 11476983971) (lf 1859779) (lf 1941613) (lf 10469531676))) (node (node (node (lf 11342585993) (lf 138551351017536) (lf 11342585993) (lf 11342585993)) (lf 11745452195) (lf 8265082710607389065360) (lf 974903)) (node (lf 46732801122309) (lf 1499315) (lf 1135030266232520860) (lf 141304358772929)) (node (lf 2214846487) (lf 35738356211743) (lf 61029942616103) (lf 3309933)) (node (lf 99517145063587) (lf 1630279) (lf 15906480301) (lf 11274838056))) (node (node (node (lf 385041) (lf 15436636262) (lf 385041) (lf 385041)) (lf 1062946280693858444) (lf 1761367) (lf 8389615707)) (node (lf 12282159251) (lf 99517749035156) (lf 140202833862815) (lf 3227913)) (node (lf 1318945) (lf 12819292335) (lf 7047274597) (lf 12080021511)) (node (lf 8412526037914533249156) (lf 1044949476249731208) (lf 16040911023) (lf 1597612))))) (node (node (node (node (node (lf 1204357) (lf 14362706006) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 876635) (lf 140203773452463)) (node (node (lf 9961593105864873607174) (lf 13422420040) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 1108003719927611542) (lf 16980599003)) (node (lf 118209782145171) (lf 531458844581576742) (lf 9371950412022486253726) (lf 3260687)) (node (lf 53330676293649) (lf 140200551833775) (lf 57731273269289) (lf 12886007872))) (node (node (node (lf 9463472261) (lf 125356405981236) (lf 9463472261) (lf 9463472261)) (lf 8486322024707362447494) (lf 7315496973) (lf 1153052362329948336)) (node (node (lf 5436219409) (lf 15302516836) (lf 5436219409) (lf 5436219409)) (lf 1369121227842846736) (lf 16846135515) (lf 139105000063196)) (node (lf 87421711769747) (lf 101717107974313) (lf 1859683) (lf 3260721)) (node (lf 15100813457) (lf 1153027620231119008) (lf 1925227) (lf 15301927012))) (node (node (node (lf 1122439) (lf 139650191573046) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 1695943) (lf 2056419)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 12953460881) (lf 68725718491165) (lf 9445881521099734106334)) (node (lf 86322065875085) (lf 137451705614490) (lf 468429893160960036) (lf 3293515)) (node (lf 29139809902627) (lf 55531042086981) (lf 15906726117) (lf 10469670940))) (node (node (node (lf 1207006482650996740) (lf 1597519) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 97318390292621) (lf 14698602707) (lf 7986798647)) (node (lf 10537312389) (lf 1482805) (lf 69825498701911) (lf 1157564759124213952)) (node (lf 6375596055) (lf 69823216672799) (lf 4353927053985891008550) (lf 3309935)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 9298226494919463764140) (lf 11274977320)))) (node (node (node (node (lf 1335431) (lf 16912842876) (lf 1335431) (lf 1335431)) (lf 96218610196643) (lf 1794253) (lf 16040960209)) (node (node (lf 1695889) (lf 123158724870216) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 5839167561) (lf 2089211)) (node (lf 10805764233) (lf 105015777091751) (lf 123710025212113) (lf 3211543)) (node (lf 106113677910173) (lf 35738289143856) (lf 7047028777) (lf 13422362631))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (lf 57727649128487) (lf 14832738501) (lf 974947)) (node (node (lf 10805715081) (lf 17046683727) (lf 10805715081) (lf 10805715081)) (lf 106114751783081) (lf 14698569883) (lf 69826438225983)) (node (lf 10671579283) (lf 12416639145) (lf 7181492323) (lf 3277117)) (node (lf 2617548835) (lf 565315) (lf 16040960235) (lf 17046683655))) (node (node (node (lf 1122313) (lf 12885549120) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 14027432137) (lf 1859763)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 139103053766813) (lf 9445881518900173848766)) (node (lf 121506840682637) (lf 35738221977629) (lf 1062977070778040516) (lf 3162463)) (node (lf 55528894308389) (lf 112713432342661) (lf 130307900350637) (lf 126454307012636))) (node (node (node (lf 112711552868493) (lf 14362001475) (lf 112711552868493) (lf 112711552868493)) (lf 130303739125901) (lf 5704933397) (lf 17114783927)) (node (lf 810733704834072708) (lf 32988906012692) (lf 69825364418591) (lf 3227907)) (node (lf 14966595743) (lf 12953575583) (lf 9076870068535266394310) (lf 3219847)) (node (lf 125906229469349) (lf 114912455614661) (lf 69826438291503) (lf 126455112319016)))) (node (node (node (node (lf 873787397950718084) (lf 12080144436) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 1794243) (lf 17248919785)) (node (node (lf 1695903) (lf 139651399532616) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 6510256201) (lf 68726792364093)) (node (lf 12416360585) (lf 105015642742935) (lf 141302345490593) (lf 3211553)) (node (lf 123708011454623) (lf 106115691389105) (lf 15638257865) (lf 1695879))) (node (node (node (lf 13221666949) (lf 12214460470) (lf 13221666949) (lf 13221666949)) (lf 468400752277356552) (lf 14832738445) (lf 1007667)) (node (node (lf 14027202705) (lf 15301640276) (lf 14027202705) (lf 14027202705)) (lf 97318390276241) (lf 68725718605909) (lf 572024230268092478)) (node (lf 1286173) (lf 12953526441) (lf 15369789603) (lf 3178821)) (node (lf 11476967587) (lf 1614019) (lf 16040943787) (lf 98966515908636))) (node (node (node (lf 11342520453) (lf 123158187999296) (lf 11342520453) (lf 11342520453)) (lf 11611234467) (lf 123709085524113) (lf 1040503)) (node (node (lf 29139004465157) (lf 138553901154406) (lf 29139004465157) (lf 29139004465157)) (lf 1482931) (lf 139103053652125) (lf 141304359002305)) (node (lf 990879889489084556) (lf 1423205656064065564) (lf 1062975421309026468) (lf 3318163)) (node (lf 10773348921001831055364) (lf 918844288368394372) (lf 15906676909) (lf 98967321215016))) (node (node (node (lf 918820095555379332) (lf 15301640259) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707655931444491223180) (lf 5704818709) (lf 2056315)) (node (lf 47832447049751) (lf 101167217918116) (lf 123710025195679) (lf 3293443)) (node (lf 12819095703) (lf 140200686117047) (lf 9076870068535266164902) (lf 11275395112)) (node (lf 125905692565637) (lf 8560226109437932765320) (lf 17114718443) (lf 12215222326)))) (node (node (node (node (lf 1409392645) (lf 13893009460) (lf 1409392645) (lf 1409392645)) (lf 127005875298467) (lf 1679437) (lf 17248886961)) (node (node (lf 2214731785) (lf 14362992726) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 1794139) (lf 68726725247036)) (node (lf 101165137297544) (lf 9076626847213796245654) (lf 1153045214564941984) (lf 3227943)) (node (lf 106113677893777) (lf 141300197744801) (lf 15638241449) (lf 14362402902))) (node (node (node (lf 73735) (lf 123157516910646) (lf 73735) (lf 73735)) (lf 97318121824393) (lf 647239) (lf 2056439)) (node (node (lf 3422724115) (lf 123159664394326) (lf 3422724115) (lf 3422724115)) (lf 11879686289) (lf 68725987057741) (lf 141304358756543)) (node (lf 3394471143134332141580) (lf 12013887643) (lf 8634112179769926238370) (lf 3162443)) (node (lf 12013854883) (lf 1613893) (lf 68726792478821) (lf 13087506460))) (node (node (node (lf 13490069641) (lf 139650862661696) (lf 13490069641) (lf 13490069641)) (lf 15772016811) (lf 1728595) (lf 8523800679)) (node (lf 10182981046450943836164) (lf 12282388643) (lf 1135028616763637916) (lf 17249050849)) (node (lf 4228128799) (lf 69823350956087) (lf 4353927054535982596166) (lf 3211631)) (node (lf 125905424130211) (lf 56630687899719) (lf 139104127590605) (lf 13087604776))) (node (node (node (lf 647185) (lf 16912449603) (lf 647185) (lf 647185)) (lf 3288719399) (lf 52232641372183) (lf 8523833451)) (node (lf 14429642899) (lf 101167217803412) (lf 140202699612375) (lf 3326221)) (node (lf 35736342749213) (lf 12819292319) (lf 57731273498697) (lf 12080701492)) (node (lf 8412526040113757855876) (lf 647245) (lf 17114718383) (lf 13423181896))))))
set_option maxRecDepth 524288 in
private def p2480017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fc36648fb882223ea55ac44b088a18a2559c40d082e1362558c9f905d913862ce854e89bb138420784dc945b016c5164aaf8cf21a72556c53315192aae42887f90bae09d412a825b0c112aa62718484954f16dc1314aa583b62a8e12b82729543095c0e14a9f8256055254ec2c500c2093254dc31704992a664fc82ee952f19e435a4a9580d606640ad4a938eda1ba40014a9186b20c1a547c3550d3d1bf63b586fc951b19ac2fd856e951705540a984a5086e13624b7c32b12dd2a26243848908ce1412543c2ef01b622f2392c725054d2a16260869c95070cc417f4a818fa60d3c42f4a7f86a2217a3a4c749081129f6165830a94f7233c53cc499117925a618f831d053225a253bc2d705f929d607380e1002d29ce03183f894e30f8c511856f0a721072537c1cf120129561e18a5494db1a44349841c94d7073c46a4a6987be158a533c2bb0556026a532c5e90c4d1c0e381808694c7086418d4a61830a0e5252fc1e1102129760fa82fc94b716442a84a59820e0c7a52bc65d108d1d0e3a1840894ab14a42a14a538c9218fc528c105090d293e082831c949b0d6418d4a4b8cb22362524c6470b421542523c105065e0c72522c07502b510e60cd86a90872056a521c10f04891d36108831a8e8b1d3437ac4090dea1d12520c07504f928fe12d827a947b07c412585510aaa10c401683d6924b0654492492f820a0c7c08e8121005224ba51dc105063d28e6299867107c6164c2ba49178cce245a51bc04100860c2a51ac6730cea22e424888c293a7198433c89d294671604104823093970d141a1869302e305c409a45878412161c11949c993921a8c21789ca83ff0b741b5834683f707ec00481fe946303042548134945f0ccc4934a2d83e2092a515c16f0e1b02cc04d40df8006037c374876d0e1928a60818484944f0dc43644a258b921882511c4f31443119c2404a1f8202026a50ec17d0721286e1af838e943312443e34a1786a21a7250ac2b10135284e2fd82190ae1264e341899294230b1c159809a8e7f126c3e0429181660a4404d46eb8dd61cfc2044a0f820a0f8c2434a0d8a521512505c3e90b360f92504c6790d35272635486a50b9217644e44a0787c6263c3268574940b028404f83928b5b16a42d68542940705d425685048d7309ac12a815b0332063404d46b78d7218b435b4a018c6218dc35a49ff8dbe22d24fec19b033a215a4fdc6df12b127e631b869c93ef13ec04d49f593ce026c4f9c12906fe0d1a4f3c25513cd277612a89dc93e30abc1d182990499261e198898693df1b5c49a49ed8a6e15424f5c257068527a63a0840893cf0df41a249e584de055a4f1c1e7124d23d61c188f493c31b544efc4f90cda1b2a497c2df125d2776094809a93b7095c1a549d9833a046a4ebc12d0839275616e812906fe262a4b8c36d12e1274e27386b493a305a44d8c347069605b44d849cf8552026a4e6c3810639272e34289c98d0e10724e3c4d5033a271622a852493870de41bd809a938309340da824e937f0dac18e49bd842a026a4ddc25704e926e61a8880e936f0ae40f5824e936b0d641a349b385ca0b8c00b49b1852a026a4d7c1df049526b6299854e93570d3c17949a983c20bf24d3c1f5134b17842a849a383c20bda4d0c2b90bb618aa4cfc35f0d6526760f382b9049d266e337838906392666218842f0d41265e10c824a932b1a0c35049938bf61b224c8c68f0699263e1f18671090d26362b686d093170c744c4c63f068d261e15a81e7049d261610782489307084416f831e93031a241a3497f86ee19bc364497d8a5215f42a3497b802e0edc1dc83f892f3102c4348445088e0f6c1fb4977920220fa4bac2d505ed25ce1398275087201da4b8c36f013525be10a896792ce0dcc190c645064125b610882df063125ae147896982da026a4b3c3730631259615782150499258e222844707f52586157809a92bf077417b495d86e20d1a4adc2d905ed25662ed86a292af0d4c34f49558cda12124a9c2db12a3038c17c494f85720b0c3fc494d8bc21a8a4a5c1eb0b4209224a4c335066e2052436c86d002d251e22a83fa928b1e6c44d809a91d3218c3c888e892871b5442b49418352048249fc7e10b3e224249ec333066a1f6a49dc5a1066a07bc125493982ea04d249bc08708121c0c3b78740926b1a0c35149338d12194a498c4e30d6124be1708016925b08242b040ad8bae0afc13e80ad0c5524ae26984cd083924a6262869c924f0b5c17b4925834e026a30ac2a10c2a184411881c50aa1248e33385610c760c2a385c73d0df7021c37d870a924301ac05c491f837a08a248ec2bd0751246e15c87fe9233065c0d5809a922f08241834915838a0bb2489c5d703ea1542471c66711c524460e782ec921f03a417c490d80d609f2485c1850721242619883a4920f11ac32946f18006021c376876f0e051bbe00186f10ddd241635185db0ffd240e16582ee92030b2c17848ff878e23f600184090dde1dac3a148fb8836137a47cc45b058a18a247bc337075923d61c2809a91e7036c17748f1810e0a9c380876d0e4923be19d827891db1a2c346841c91d706840c8809a91d307740f6801691cf166410c824c91cb06dc13184198832005a471c2090ac218ec18348e191c2124c24e888c91c322fc46fc495111d237645984931169) (ReplayFast.packedGroup 6 0xdfc04d4add829a2144425892b08de2b74596c2dd16571a4412d8344965317dc3644add829a11bc2598add0b7a2c9c1c0885e964f19e434c4add8f0e21444258adc829b2b5c0a6846e95f310ac21a8626829b2be415e869506d60534592c32d07452c863238556963b095c00b4b018bae1562237c46f1602126c3ff42b385662bd258cc3710d992c0658c8b1d16421a5456884b316021ee4591c355163f036c54c4b0190721e0c4198b01107220cc4958783163d2c8658e8b1908de126c165869515a22c8455587c09643126c431879111122c84580c2ab057625c45804b2189362224431892b0f222c7e2e58add9256096c3488add04f12c762378b1b8936213258cc46f16250ace347837105661b6c508812906860d1c32282e3154e1b221a4c5330b22153a0a6c19f029a0d2258bc6db0bf6188a380c701010d2c56347866d0da12c4e24d8499111d06ce10181b28313021c0c487018e021db438a4b118bae07ac2ac4ab3956609e2587c6010d912c3622484450a45122602480471281120e241864309112c2e10488a88e3b1dbc38e4b098ce20f8c2444b078816104c26f4b0581e20472581c201041228e440645198b26153a237c46f0a312c0604d8a7582520d0c12b826714ea054a383c7650e0d2bfe23f856295f312643d149f18b7a09f21a4c4dd13e22be40a2818f013609541a1c3490c960d0a559c5bd0d31295e0e28900925f195c52b446f88de24bc55949eb839e202a497c46f125e011c02f8aff0d2a2b4415e89ea925f11bc4978ab389322022497c46f125e1a5456884dd057a2acc02487830eee046c0678151120207140e7827d0bae1e9a559c69515a20af426e892115fe27ae55984dd15f203840a480e7002e26cc4f54af9956613745748af9086a136257fc69513e225c257ec2cb122d2bee24c8491117d2be64f88ab309ba2ba426c843702a62bde4ee827895d312a4569815300e226ca569c4a709520d1a4f8c40b082613624bcc65b0cba20f2490c459124124be34a8ad11566137416185a3066e093412789c10402012c1d689f107461b6c1ac892f12f21fdc55bc2cb060d25e62d189b703d225e400b80e1023205dc063809b11db01ac0a9446f8d2a1b9422a88ed08de0af45748ad1156e24bc291805f09c62b4a578c5dd0c4d2ade15e84550dca1a54568892f0a46138c2518ab715a70ea41ac8a970f6225c255fcabf15a52ade05c843700d6137a1edc3b707b511be47684550dca1a5440887fd0ef6200c3fb86790cae0b2c248880715a2148c25184fb14222b4c2d185970b3a1f54406880b039e14a4480846f0c7924661ac83a891db1b9455b87fd0ef6200c48c88ed0922201a55bc4550dca1a545748ab715e12bd61b883a895e7165c2fd862895e31b9434a8ae910661e0c48c88ed15df124441e4ae795ca1f4a55bc491156e2b9a574c40b08262ba4576c13709bd2b9e22a891915ce148c27c8870956f02240498ad1156d2b9e15e845515ce24ac165891911da2bae55587c895d3115422487c50346148a573c5f70b96189a572c35515c7036c48149198a2606ac48c89c30bfe1b3256fc2cb1221180e29985508a3314643ed882f05ce0ce430180db0f76033c3fc885110962b5c26984cd033a1074091811d00b203c4165865d0f0e212c184835904b62a3e34889b30689180e56b82cb0ff2180c56f84350b7a214442584b30b9e10742668a8f0f75180e30187f895bf216456dc1cf05e1180e428884b12022b7c0e281cf0c8e129c42c8557085e2b8228cc82f0c0614643fc8851109612cc571885f0cf21a741aa87bb15b6126442b8adf09a61334570c69108392b6e417865d0966180c571885f0cf21a741aa87bb0a321fe456b80630f0e214442584d3099a107412d869115c22b6a571c65d0a321fe43c3885110961a3c56b8adf01b61eec26984cd00c6107456d825b15c326cc03881e904f52b7e165878710a2212c177890106aa07143dd84d3099a107412d827b15bb01c40a589b306952b6e16588511096033c06d87bb099a276420e80f104b60c241ac834488e318e4238854695b303fc24245198ff2214442584b30b7a10d428c88590b9e107434f83550f76133456bc49910ad14662d184350b7a214442584b30d3e1a641aa86770c6619e43dd854310be0efc24c849110ae2154266866d09f2018c20e83fd0b5e14643634ad58f762aae1aa88f28aa707ac29985528c0715ec3fc878710a2212c24c849110ae2154031860310b615f44a7885908aa07ac2eb862b0c4a1b645554abb820a12124fbc4b3155d26f618e831b020226f2497c6550cae196c32e8a4b116222143d888c7108e165c5688abb07c60414301832d125e122402f822113ed2b4e314862b086a16bc20e4ad1833606a426e4acf806a03ba566c3590bd21aca565c17701352aee33883e315921364538c4a509461202525c6571495180e33883e314462b241fd8a71083a143c22b860315761222564c42f08560fca55cc67107c614cc2b784890bd224c21b9c37506e6026a476c6dd0cda13e4291842b08ae23b455c4ac78896112441c87e511521b34562c359122d2b0e32486c695831f7c49587b2957f0edc1dc83f292c30b044b04387870e0e2404d4abd820a048255dc10301352ae64e186ca956f1244291844909f213f43cf809a8d9f017405c46cd8d9e)) (q (ReplayFast.packedGroup 6 0x1e5c20e47358f2a1cd21dcc04d07711e36025891e87d3111c1f443e5888e0f921f3c44707cd1d2e3cb874a87c310fc1d883e0883b1e3420e4015802a1072005c00b0839004e009841c802f21d400b48339102005a40cc833002d1ff642580168fbf206400b47bf90e2005a3b7c87d002d1db63df80168ed721e400b4765910a005a3b1c7df002d1d5e3fe80168e9f218c00b474b90d2005a39ac867002d105e20b801687730ee400b43bb8776005a206c40d002d0ede1db8016877b0ef400b46f98e6a1be2399c7350e651c4e39a87128dff1cd437f44098eae1022043c757010d000e3ab80028de71d9437947478eca1d8a38fc76b0e3d1cee3b5873a8e571dbc4f446ed8ede1bb2384c76f0e551c163b6874e88cb1d2c23244098e8e1022043c709010d1bde382808680071bdc00146f38de6000a37cc6f900052ae62c98ab8957f105c57442b3964a0aca4dec32f13792ad655a8abe947b002c51e49f585ba27d23a0c4430e8127261db89c893a3025c4e84a078ce2281a21cc4d70871262e16e898a964b0af458f4a9d8b462a72560c7e51581154e2ca855295f706a45924a3f8ba228fa506c57d1419282e1dc8a0a93cf0b744f349a985b226a24dbc59f136d259619589649277018c49d420d80860832232c3b308c917ce22185f28be3110c2f844f1888213c21e5c3af0795014601f805087c301141f040f9808203e24eec38113b90a462258290945711245154aa785b2268a1ebc3b707ad0196023806488bb111422e491f8526247a113c04b044d089602582248447012c1114229809608a246ecafb11b91416224850488db0eec23643d5876e0f521ecc3b707b114fe1de853e8a0f112428345038892140a1f4c3b907d10f961dc83e48c13112c30443e787720f9a518c297154d05260a48a30940711245014b418a52158259fc62d0d392cf636e8b3989f2147a573c35515bb131455746b98ce20f8c2b740fb8d722b7407d86b9029a2b9c33c8b390f720d544944a7387c629ca59cc49909360b2c55587c1164a1f2a383c707010d2b9e35c80fb09322b9c57a86dd0f962b9441f4ae795ce211a592c6e513892c7e36d8af493bb19bc34786d088c7118c31e429f842e0a7a376c6ed000526ce02a824488df126441f40fb829a03ec22284490a3a126445140fb8d722b7435c846f07521b9407d4977876a18f212cc25904e925ae27186d0925712ec34c40fb88de053407d849910e91c9e1e1854a88df053435c897100d62a5423780cf09321c9c372892a8e4f07144bb46b98d722772059c0b312d51ae639389b301661ae43c38851031a026c16e89f506fa0a3431f8b1d8636044419149b393662772570c4bb0d3926ce42887870e4e05344258ae11366055c583c12913c92bde29b81c295c31c9c35c878710a20dfc4f24ad58c8e15c2559c63b0a892a8e083831c93fb0d542628a988dd3000c0eb86e90eda1c6a4c6c98d06451c9e39386b913ba0b743c38851109627f40cc818d097627d404d86770d261a4412a841d00ea2aca53ac5450c760bc2393c6b90f0e2144425814d0e4e27763dd89d786aa27562628b1e8e4f03ec1be837f013601ac4ee81570bba172c4eb46b9905e0b2c56a882f0e4e275435c49b380ea099c03889b28d7321443c386b9109629d44f2c2bf055a026a07dc9e501f51ae64ea86b8951f095c1a240fb81f62774547807500e209ac4d94a8f95ee055a4eec06b152a09e407080e716391ae6165878710a2212c0a68a8f13ba071435c82f0951f1e1c425814d151d27764ee807501f62774038826f136726cc1a18345025a2b824eec15713ba09ca547c06b152a033c07080e71202005c0e28aa293cb17742e5841d025a27941a140fb84fa01ac07d46b9819e05540ad86b9025a01d40388a8f083929b6348834481f709f413a8a4100e2095412b825b1366026c00b841d0252038407d846b0199248602f89208e4f1c9c417814d051e1e1c428884b14da026c03580b3056e2a540ab87db019e04b419d8901038a073c13d88590bc6173c20e4a6d82da05cc0ab807504ce01c44d98a6d069524ae22d85248e4f20bc495878710a21a54393819d033223d43734727905e24ac3c38851029a2c1c3938359105e19740a6885f0cf2126c4268a5709c61ad2583c78710a2053434a86e70e4f1c9c47a4741881217c43a0876f0ebd295e22a851c925724ac4eac49913f924ae1ac865d029a2b5c248851f10aa138c27c8a9710bd1c9e0358a9508de033c52b446f82ae0cec13943a18e4e1d9438c414d8d2a12cc237814d0ff20e843da84dd06aa2754237814d12561fe24eac6dd155e20421d0cb2512561dec40183a1142204044ea492b86d61a54568832d074d0536237814d160e24aa084c67502120c72583cb2505760aac15a8695160e0b9c568832d16460dac59c809a9677192c3654b3982020cb459182dd13160c7418c812f0ce6089408e800901dd2cde21a843704f12cd61aa869c9667012402587b10cde0c8a592c69515a22b72591c00d0092001402380ef023124ae0a684b316461eea0a6c46f029a24ac59284470892124444f8b2f820a120a592c32d03462c9415582bb06d60e9c2888b2f01362cc616e804900960c62597c10102f6052408e4b2583462b761b58b24925711bc0a68851109624ac5968add051e0afc3c3885108de) (ReplayFast.packedGroup 6 0xcc41234c6b85722902634c18f0135319e33586db0d1e270c3644c6582aa054c21b807898c714cc51c8c010d71318629985d703d6154259dc3770cde0e9c1d28b3b05212ab62c88aac98bf13e436c86c698bb08242b24c5b85960bb262cc2b90c45315e1ad835d11e1315610282030de1314e15e85d70a9e154431581f708520f5a628c35f0cc62ada624c2cb18920e3a627c6630aea080455b4c4d8cfa1a72625c69d0d36109425a874298930c1c11682ec95672acc1764b3b82d605bc59d4c3f987e150a623c5bf0e85152e0e7854a988b07141794c4386c20d8c49b4c41805200d41254c3f8c661a6261ec02301bd30ee326864114a130e61df854296772cec18e4c3785be19cc10f83228213120c2438a890ca205e40844c3587be1592617cc2f0a9d30ce0788482986314e43294b8f839e2e3a617c03907ad30b61ef855e9857174c35189c90c8e153a614c42f0ab1309e0f181f708313096299857498471a243504c2186ba06041c846f386160c1c37981650e2203e260fc121023e06640774c178526305a60ec1d305e1306e60c87df151f0b8c5474c1985ca04ac1a34c158cc6305260bc1bd04c528561628a14982b0b2c1af8308937f0b744df470b839e151a103c5610abe081c38583e0982711541fe4c118c8a193c2b785790b3606fc1114c0f8c6e1aca50fc32d06e60c6c18e8221143d303616a8329063d302e13081c298130b7c17083b695e30b4416986ec88a70afc2298af0980f082411a4c058cf219861af86630d69139e33084e70d61300e15e83ac98030a6c1114bff8a6e244a5fec4b70d392fee0fc875697df1f3c0768bee97f31ee407687be97ef041c234898e97eb039417e49c58cae27125f9c3590d99271646789c5112d2fc644783e3117d2fbe3e780e50edd2fb6299891297d70aec48642f585ea09f25f4c0ed01ca1dea5f3c289050608c25f2c2830e812f8e295854297c317dc34586c68a5b1d0c29686ee97bf0af407d4bdd89762aba5edc2a306c20e3a5ecc6730a76087c2b847458b8610243ae44c98e8a13225ebc7cb01ca03b400b4bd585b61efa5e9ca370f012ebe2968bae97a314cc2c98550979f20043bc87fb126d2f3645288770f4a24da5e5c35907212f262338652978f1a243524b97864a0eb45cb83a6978b16741eb4bc380e200ea5e0c07508752efe03887de977b22b400a800b00261f7a5b3c89b16ce20125ddc68710d3226c43446a18ba61a825dcc6850d0e2de25bfc5d316fd2e062ed8b8096ff229c2ec801500162dfa5dbc5db0ba6202a5dac2a10751206640c87f897671fd42f285d116f52ec632e881286cf0d9c1b2870294eb073c53a4baf839215125d6c2d5064a0bda5d5c70906ad2ea60e28230803b08c400e8234974f1b5c37188ce9287250c42f4ba58da61b7c4674ba387760ef4329473180061cc25d0c6df11412e7e2f086a68ea31d442784b9d82be058435a49778886110435843b3876625da5ccc7e517312e6e0f982fe9733002c00a80130ec52e5e1ba8a10972b0d641d144e1879a138228cc3cd0a312e4e34285cd0d4d21a6005886896f321445bc4b6980162da25c8c36106c61bda5c7c5290b0215125bdc81f16f52e3641c80150016004c3df4b8b853208925c4c1f505ed2e1e1e18546970b199c10485810a52158a5c1c5db0d51139627284e9126d2dc644d8b6796e22d9a5c0c8030bb22dbe0058b6e96ff004c3b54b7d903e1aa435285c90bb21a1c5bdc0150026002c3cd4b79802a004c00587a690331a9434386a90bca17444288b71002a20625bbc2db01ca0be25bac483090a01342338469002a0eea5b9c3dd09052dc635286a90d0a1a1c2f2800a96df004c00a875696db0f8c2b78b6b8c9a12025b4c01500261db25b3c6a50d521a1434385e510d300544344b658aaa154421883d696c719ac300856e827b13040c2813c96c323242c587ea96bf01ac1394b5d8492045c1234b5b84020c2c078811b048204723acc679152e0e441c7869d02c2128427880a50df61d625acc6010a7216ea5abc2dd04ae076c10881c30c820c7c18d810106fa026c02e82b704892d561b5832d16a60e8c1558a6702022d425a9c2b5066e0e8a5a8c2dd06320c7431f8673068a095c1124b4f84ae29b400a4b4d857a1b941d44b4b85ca2cac0094b499692228a258c69309612d26249889e93230b741c08990968f0b941718416968b017c22c80b883ff04b434981fe96870b3416786ee964b195c525821f0ec92ba63498871068d282e094837f068527a616e838113a31a3c1a2498980aa02e24aec68f12b9221615582bb1109247e322898888cb139427387490dea119437c852d0c7922164b8809b02520d0a440c69f0d3612e4263867b0e8515de25486930aee21f6171834a90f31ecc0e787cc90eb0b2c18445778d26105c43882e5069515ce2b986410aed21c6099841690db226c12b825b001621a6009877a90cf095412b874b013520ce019807683af2a4c377871b0e8617040eb41fd84f209cc2e585d7002a002c0fe481980261e9a159c6db05651ff604889d0802f1e8c00b47df8f5a20ca3dfc78310311e9e3c387fc8f371dfc3ef477b8f3621b23b9c79f0f7d1dbe3d4876e8edb1dcc3b6476b8f4e1daa3b2c7b10ec91d8e3bb87628eaf1dec3ab474f8f221d3a431c03707ad212e2238a0a883b))) (q (q (ReplayFast.packedGroup 6 0x34de1ac838e939f003c55282b7139d34d613c82730b7a07142a24d3386a22822698c1e31a5209ea697c53d104e204c3eb8a33105134b61718257068a0d2c0b98271001e00244ed89e51a5a07f2694c5cf1a51323641288570a7b0d441c7427184ae003c00489db05c601d4035801512e223d429e887d0d2205cc4fa838b191a0a7413885ba9a5b095c007800913b60b8c0ed8aa516be01d400a853d10fa32340b9809a9a5717942e8801483fb09e42ee81fc9a53178c00a4d2786a20bca692c6a3086a1a92691c62d0d35348616b82f89a1b0d3c1ca839105e60bb41528b9119fb035c5a149db825a1a4c5a389da93a30dc44e84ce786da0d0a5a6c4d5178d0bd63c1883905ea067c4b882f510721e0c0c78a1118d21fdc12a8343025a050c691827885eb33f41c6878310721fdc15e8ce7108a0acc42386791a4a2d341d1883f1a4e204c16b883b125616f469082f502b601d40388d0c85eb051c17a4d2182aa0d0c12b8d209a4f1e0c07d883a9a4b1fdc15e8cfd0f0620e44b8806b02ae23bc0968d238bba172c5c64d0d825a2e343488d0c9a43038407387be9a3b04b40ab4d118b921aa267ecd111a3a068c3728cfd10260ccc1d64d1f80e209f268ec83f1a37126441d4bd585b22f5268cc6b505161ac268bc0870ecd34561d683a7058e270a689c6470d952ca63458b289a230af43fb4cfd99fa0e34687c14d107533f667e88449a1b30641a282610f7d342e16183ac978b155c2a8842f178933f626784d719fa34263428b8c90fb1a4443e4d078b8e1542682c25504e5340e3498d01825a0d1a536c5b314d933fe1ea803a99fb1b8435286a318e2133c2e48b8c95971724351428f808e0eb41d3828f01622b2a56cc46915b12a7e071819d153d33ee46a835f108133e631b82ec99ef170425f869e99eb07340e386ee99e70cb418e47018e02062a678c1e103e61f7a677ca01122d33b6171853b03b62a82675c2cb0cce08241854ce98bfe188a65ec5dd0b962ef2652c25b0b9617d42dd44b1825a12c2232c64d0a9d0ece1d98464969f003c5a74a0f8cea283a14ac00d0529302e29e8c0a9907111c225857288cb11042324c6b8b32320a630c34f14c10f061d783c098ab010c62a44e5888213925abc59118c10f2e1d783ca969f0cbc5ab4a3d85c62d3a4b4ccc512d128b65168a3c96d316545b44c638bba31aa5fec59318c5295633e8bfc827b0d4c09e42598b9e096214ac693052926ce15b89b28aff15fc52a4963994a258a65dc5a1197932ae2d08cba98df1b6c6554c5f8cda317a528c67514a1296e2998a5a98170b8c6054bf585b62fd228cc5330a3113862ea84e0964b2c9449747fd81161ff252cc67514b1122e33a848a974f165c63743498ba60d224a1cba712852d663458b5899cf1b845c14b638a722d8a5b7c80316dd15a60258568991f1a446474833886620ca425c04d10950fa602683e887cf01341f3425983c60962672c15b02aa01c4095876499b322c40058cd899c706f41124a81835206745404b878a5215fc5c34ce181d6337e0f682fa99bb096c1a54427884e04fa66dc5bd0d3d0f161e281d30a8d3366458801500261d92574c5d10d5110ee0348007007200ac132826d068e02e421d8145026912ae0bc84ab0a09098e1b6834b036e098a14ac13305ca0044003841b15d20a541a54cd78c821542590c2c1164133561b582dd063526ce0f489b2987316f461c4a2d8b4228b2612c5951849334e2e686a287cb01341f24cd185ba08541be831a999f1944240448b88d2041c2454ccd82560562534c57f0a5229a2625cc8b18950f061e083c511f905de18f81770635332e33c86b099931a3c1c086c8998f07740f683ba998b0124025831e9987091c015824c99830adc02a8cbf83d2093a3a6c2df0e9932f602d83d107ed197e32f83610bde1aca65dc05b197307c41274cb783ba07b43b2495f85b2257a65ac3590d6932ce34487c4996310c41ed4caf85be0b843d34295852a098a656c36b074932ae1bc8ca98bfe1b221b3c66306ce1c0c27486b4994f112c22486c6994b102c2228447192e0fca651c063049d2c86030824e9393174c4e48b210d45328627a868d0d95327e29c85f50af12cd633c84c11669327616f821f063d326e08e8029024115a62b483e6993300241124c97805a0f6a64ac2df0771324e12380b1049532461aa834f10b92a1633c8a8494b30b8452c4b698a6607c40ef83b90ae91f1616b834686431f145b4431986420c62386c1690e19323e34486931779323614a8299038527be2f089ee97931a343368bc89587111c224844b0cda2b0c245495b83ca256a4a8c2db06662542645c67b0b7e1a6a644c201048914b6295852c98cf2a640e581d301a2075a626c6db15e617ec22c8c66988f19ac6444a938972313250fc35505e60bb406880d70c6e0b344fc86ef0d3612e42638c468e6f19cc50f43cb95261cdc1e54ab186aa2ac2644c60706f21b224cbc32f132d321e197810102413216091816b023d320e1978219049a048c08f816b142932065a18c7898ff0864339832f063531f618f865112a9264e369866b132531ee31d891091e70d3c47949a18dbe268263cc0d105dd31de176863b0a8d31d60e586ee98e71a0c36986a497db16445f64c7189ae17662ec86a698d3067c6344c6f8bea14e435c4c6d8586) (ReplayFast.packedGroup 6 0x19dc33e867b0a861a7c01284210dd61c6c04c881f03aa0b5c1058a910689026648184791135009e3f2880300b6175c45385e711520ae42de8445089628340138bad0c51009e13487e510060ae40e2827300b6023c30b8249004e25cc4c3881f18da0b5c04c814705f9261e3f281c510060ae402d8617048e104c2ed8cbd06a20cdc42845498bce22a42eb88a7057216f42a486170df21a6c50681c5048e0cac193885106a2207a37cc449089619e44ee88b08a930ae437c869b011e152440f81e7064e0bfc122802901d225ca2a4c35110a20cac656405b9006175c45387e50b7a016c2a446f98cee19e44b188b08a930ae422584450c5216645d688a880b71f94401826900b6152440f405b8fca016c32c865d1639152630b85d70572079c2098097011e09cc2a48973000e009c09a8987013115260f388a70b7a111c2228071113632c41b280990256051c3a582ff0426090445483f70afe222204cc2d70132025c1a583430d1e0e2c1d9c32713c50d96198892680b7080440185d7114e104c2ed8cbd0fca0ae413485bd082a102c37c88b114120d441aa885106420d9402d883886cb0864195836b11520e8c1a185290afa050c69a405b8b7a104c40185db197a175c45386f9116228241a888510dca228c205841506aa0c8430b87e5057209a41658ab706160d641b2834302560ecc2958c83088e111450685450a9222a42c483bf1a7222241fb805b0e950ece2058413082a200c2ed8cbd0bae229c2de8a0906aa0c84134834302560b2c33c8699097e12ec25a835110a21f9415c88650f26320c50682f111521d0405e8d390d621d2c00c83b299070714139814316a51be64328793087a112422586db0db2214445183510d361a7c64586370cfa12fc17682ef0e92072c0e989dd0df220e45f1c0bd06152c7645482191071258e3378ca684d3104c20a8b8104d1179e2cc8c8284d309a4401426d8642068c29042698bce09a42eb889b114e16f42bf896284d322b42eb88a704da179c2ad85bd0826105420586171a6209a44288bad0fca2e3c40f82d717c622c456386370d360bf41a980e9064109a62de82690c2e09bc58c8b1d11612c66224844b16312c7633c8b1d0d3134c6224844b13ba349e4588be38cf215ec45385291136150c2398698975b168c444857f1135179e20a840b1152349c2f3826d04ae229c45685bd17c62eb430b844b0892277445886790b7a1a642598445191a146c4514bad889611244ee88b10ce60b742238413082a102c641856f0432149c32387e50b16151450481cf103e0bdc5d682fd061e21441a383530182356c1904d27882a175c2c88c1719052f8e41c88ad115216f420a840b0a82179c1348be30fca166422584450c52349c45886790d3212cc5048413082a102c69888a30dca21441a98d590641356e076874a9ab311142248d57833a14726a1c89b0936258e4b188889a6319e46464d279906080432e844908961a3c33586d90da2228c1ac8d57191b24ac44d4be3882a102c2a085e704de09a412b8839115222b42de80990456088c641861717c622c43478c658cd6329a5f1c8a91906165c444858b0cba219433c8699163a21441af86b3152e128444d83c309862f8c2a18741051234ea58ecc650966104c20a84450892102c1d485210676228c0ab8b1c98cb104c20a840b0352066c4518b1d89820c82583c4d7099e00524edc8a3139f126444d487d82ee334404d44e584e2003c004809b02523192138c00f04ae09c443e82e309ca1a3c1a283851a5d139629e8d271a7221f4007800913b6095c1388d3109ca273c505c8270b161f5a272c53d1a4e35246a38d39001e00244ed825704e234c4695887d083e273c409877d102e209c3eb8815105a177469781fd06be19e4331827b02520a840e2834301662a5c359823702ae2f9c50284b309a61a6464685bf09c9273e0f08d588a7b095c29e800f04e221f45058d2e8e1b1c341468b1c8a7b21f4007825704e214f44428d5a8a7b21f4007825704e235746af80b30a7a076c4e7827b0252350a29ecd5d04e2095c695887d160e357c15083590fb6177413d81e10a7a1f5a6afc2571ab5357643e800f04ae09c41a181291a5f27946ad4b0784ae003c6ae8d2f160e0d0a6aec87d04ae09c46adc5dd04f134be43e825704e234bc6acc5dd04f534be00782a106b234ac00489db04ae09c469881c503c234bc42c885b146620ba697c22b1a5d3556146822690fb003c00489db04ae09c400a887d025235544f282789aaf18dc1834d55801e00244ed85cb0029354e07482fc9aa303a417f4d4f91a2073c414430d8932233a182c30d0c620c12693cd471a720b9c695827104ae003c00489db1a5a07f434889e5002a04a42ee834304f602cc0e2815302ae033c6938d4d829a214a6a5c35117b9352612b8a0b001e2794007800913b6095c171853b043e070c0f08d3904e207f26a3c25704e2003c00489db1a72221413981e103f935163f3858b116d350e21a81569a7718ec31783069a57003c00489db1a7634ac65e4d3b801e00244ed825704e234c413d827903c2076c6a187f113ca04a450583431a7602cc06781529a87095c138827b03c21a246964d418922231269fc3511a7b19746244d3b9056234c5378844947b0d444174271801e00244ed807504e228f269cc21319d9)) (q (ReplayFast.packedGroup 6 0x2ca1c3c027070d23d601388f49217009c4e142b3804e0aca475c027137922c601389e4915b009c4b448a9804e2a22453c0271421228e0138924913f009c4d8489b804e27d2444c02712e1026e013809a90cf009c475486591ae0d4442d4851947a211241cc5e304f9207e5018484900701d41398b37006a056a3f2c9b90ff11e5e64887d106a21eea3c9ca7f11b510760138ad30026002c20e8ba28ec314e43488ca48eb718c456d47538b2e11541f9474b976e175c40747278d22235c407853919491c9646085e1100d1c8616e831e8e3719d416e8a468e2b07b420a46fd856a03ea37cc2d717111bc619a89e28d2f0c9c30fc1ef05ed06be0d786f08bcf01c40ac426384c60d1a2e1c0db14dd112e0d483a688930cb40cd83a2888f33f4179444581aa0bba21ec07101ce056a20ac0eb05fd01de0de8222804f112c222802700ee188431289db0dca214421e889f1006105415c87e4887b124444d4415888e1124241810510721c542f3441381fa0c7a205c2d5130d101e33a8a4e80ef01dc45689db004e025e36f808f8d121a8a040c4d50d5101ee1a7890a80a3014437e86f680ef200c03b807b103e0d44040869712c6023c04b82f301ba226a04bc1d3039a229c2cf87e4811f0d444ee88b11a66109433c8a91107212cc30f85090af6009c43287970f26111c2098097011e1054224840b0e360bbc179863b059a0b3c5a181c500061d6c3b08721087a101c54984a10b860c8468c86b1039e17c43f2820d04ea09f42d1856300e222241ef88670916227a21ec7530cf2219421e86f88e3712cc2098415088a1124205889b01b6355c19046f98e8616a454186b30d620d8c278469780ee01ec40f88a30e3602061a88b3f06a20204451844908962a6434f869d155e27e433b867d0cf61be445882ed10721a5c1ac86d10cda2d2234bc02106a221943c9843d156e21d44b981af017a075a040c9dd155e22c203dc0770826105420589cf1146258c4d1883915860c8416b8715100602043a5869700f51c56224844b06b20d7c45886d90d991a5e31b86770cf20cd445886d918ca2b1a040c4150826102c03b89cf1146258c4d1883915222b0c19080e90dd6229c34b8727038a29da03dc4150826102c03b89cf1146258c4d1883915860c8407486eb114e1a6404085c100f51bae0fa8a768103273c45184150826102c03b8963134620e416b8ac306421d2c040839302fa1c5454b86ea8e2b20e419a87e50bce227c27586eb91621b6458645e7888e1124225848301e20c141008209115219c4276cb6b0af1020603b89cf1146258c4d18839082a104c20582d715860c843a58081080e009c3c98447087a1114224844b0542189c36c88b10d6a1acc2758283113e0cd43f282a5010e120c3b380f10a9217c2040c027088a112c38a83930542189c36c88b109da1ad203dc8a3082a104c20582d706421d2c4b1802710ca10f4222844b0bce020403d871507260a8431386d911621ad435981670b522f9418286eb04121c9238acb9d02ba22c418286d90d1e0cd46328b0b0fc9179e45184150826102c16b83210e96258c2bd8027088a112c58c871511621b64347862718ca0ae445487e50bce29da38ac39310ca10f435985a90dd61c5458e807d80fa062a58ec8650f2610f43a08937140a0cd460387e49633228c4b1802710ca1e4c21e844508960a8431386d911621acc2d48283126e0a9419a87e4952321943c9843d13ba22c433c835f14361ad43598a09155e0e442d48283084a12845484ac390ca1e4c21e835315262774458867906be286c3598a09155e0e442d48283084a2a465ce80a5126d268e4e78077082610542058a9106a6200c19082d506521d2e17c80e501da268c3a549638cae258c36c88b095231be4209841508161a7444d84c506421be434e84b31ab2228a541c57b0b5616a42df88a70b3a16444448c2d1151187e22284490542187c1ca817d0a41277601384450892112c36c86270d9a0a8469b498786520be20c3c1870df525ce61088650f26111c21e8391071e245c0c382a3115224dc55685c1114d179e1048ba88a930824182426d85ae0ca4487414783d2347a04cc1e7150501de4288027088a112c03b8147115901de42880991072179c013826d103e0ccc16b808f0816243c4a8892705f200d403b874b100606dc13c426d90a21e5c209841508160b2c44d8aab10060c840cd80fa8133026442841478dc2051a04cc027088a112c04c86e5028d09a6196867503ab04144df4099888e112404c41478bce189a013c1471006009c13688a703aa09a42de84130bb632f44b988a90a92349a4b9c5971112126c44d4963888e112422586550cae196432e865b116222a441c889f0d9a258c5618647062e15e2393c57b141a22a42cb88890e4e226a136c413082a2e040ea8617115a09b458c88b084db07542de86170cf21a6444d84b3082610542228449081624ac262826d11451c6e25d889a8bcf0af4401454990a228340e281cf103e0b5c32c85490c6e19dc37c8839068a0824548454988261054222844908161a6c34c8c8d06a612cc451868f06421b641a58521028229da0eacd43028f175c4014099965e2d2202dc1cf0465009e40184130bb632f4134805b004e1f942a488390bae229c2f388a90afa196429485bd10ca10f4506869b0c6e) (ReplayFast.packedGroup 6 0x23141a88b190cb60d444b386591a6e07143038b0a937f13342698bac8c0f293c5e8445d883a259c32e86550d061b5422e84f90d8e180430389bf009204144518b39099613445c649bf89f21b544aa848308ce01344518b3909a2002c4b1445d883a117432d89bf17ee23024dfc9670daa1a0c32d894d100d11764b386d50d06197432a834f08ba13e436386010c0e2cfc3c187b9191a228c28f445d8daa196c32a89790f92201c26a8ae90702020465085e51759107620e885315ae107632e8a8114ce107441f885108b910765338a81137e107411589670cb604145b58b3316c223240e78d2b0786223c5f88a8c96672ccc6ad8cfc96d71a3c1a88b6a94cf2a0420e89670cba18bc3418a671082162c0e7875b01b61ee42a285bd0fee357c64686a697ef073c69a4b3392ce0f8c546cc3b15192b1e0738b0c950310745408c95158d2c764888840958f18c458e4a818cba20ec533cac712cd26fe20e89670cb6195c31889791182073c459875b019e036c3e482ed0d1e0d44462880707020b744ee8b2d16660d1c6b6877318be04b4237c4d7001510764df8ad7137e197420e846e88bb356c422441d937e2a04299841d08ba2fdc466859114cd2fde2a0863105da356c0e2874b14b511764b386830da617ec22e441d937e2a0408289670d1e0d4420e8b6b8f2e1f943d683811836226c592c0e700a62c360cc811a883b259c32a849908392a1e6928b6e9503259c32d8979117e2a045438d5b11892a1e4b386d31a852a0642a868f06a20d3c46287c9100e2e7c1c082dd165a2b4c26b8bac937f2c3445a865d1076259c4df89c5893a222a4dfc3e3141e164c51c8b63043e2daa22ec5d308b9259e32b892f0f62196c4638105137e27141968d670442259a4e2c657137e27140ce87d3150218c454349c59afa36024dfc9c50cae196c463892f020a195419689be938b195c32d88c7125e195459289c50fe52c9608287b1065e08642cc8c411af1271632b8d7d11aa18c40e78d830cae35f446a81cf1b02196c463892f020a22f42c686df0a12195c32d88c7125e225c4e2859717ee2e9c50384d10996002c5924d818cae196c463892f020a1ec432a8d810fe60cbc10c8d7b8b3231046bd4d818cae235431881cf1b02360e3c982ec9b03195c46a81cf0f6224bc45e86890eb6036c3e9858d112e20446bfc921113530961978219188230926bec6570b2214cc32d88c7125e19546bf85d31afa296c0f188109aff195c3c98a6711b535f629987b10ba60d243448a5b00721d946048c4c9af3296418f82df0ec930966bc8c249af704246bccc2b063d35de1978219063135d63248954933704044cd4d738a021b2a587c68b161d35c614781229adf1a3427f86d09adb1a3c60c4d6b885e13626b4c1f70aad359e0d28193013531662cc8c5888bb14cc2c883490d7218843118999016e11725e1c0e7178526960f589a49acb0474091810300ba026a6b1c199013535860058013002a1daa6afc25b16b12afe55f84b09abb000c3b34d5b8c5a2b82360c64b0c920c7436084849ab308641978d2d0136193c6abc60710952a6608284f909060f9c24286491532352622a81a70a45248615f81991241351e31080b70c45350e55685d306920f941f78b069a6f0d4469ac63105d9317e3478c5e9a63039c5d14d2f843e15d2696ccc5070e23aa4d7c211135d34ae31785469a53017c6364d2780be026a636c1990245310602b832f04320c6418f8c6d188202cc08c4a2d8b2a28b2691c0571936047c05980350489347e2d48be48b1b18bc2c64d1581c21e9a67ec62f1176234c44a81cf0b1b0f0c2c6854698bf2a5444d4ad58bf6166456a484b8af2212c2b84ad595aa317a661c6010a7215e2658cb4d0f71329e36b86831521329600680050edd325642983511175323626784d71719320e32c865b1185299e316863105da299c34d4c6d8c9e08642ba8cc3185531ae1c082dd064531a610c8c2b1849319626786a4989b11a43294c2b85c232525dbc06d02b52eb60058013002a1dca5d4c0130016005400b4b978b9a133c5b74b758b1e162c4484b6b9472012c1f185930a66119c23483bb10d20f4428c842d0aaa00ac1fb497f8db617ec4bf4b55802600545a7c00b0edd2d2e2fd8c5e967f1a0c36a8b3e939b0b744e64b498d062d0e2e986a2967f0e044ef4b3b8b3a26f258ec911116d2c6648888c0961b196c4594b0b87ca2ab44614b078bf6165c310441d8d060d3c3e58809173e09c416e838109ae2cb420e4a8d8b2e2a32561c68f15852b6e00a874e958f0e044c94ac385ba194a54cc3870d961b2428085ff01352a4659d897e951322d426a87c69507233c26a87d2920b241444a4a67838a299a53fc5fb0ae127ae4f587d494cf16f42a84a4f8b7a348a013c027160d21f6013887c89cb009c2724271804e09c229ec0270a791c36013870c948f009c6974a3d804e352250ac0271a8d0a3e013828e92c3009c4b04a11804e34a20fec02703f927d60138d2c93cb009c68a49dd804e34aa4e4c0271391276e0138c4c8213009c08449cf804e31aa4e1c02718d126f60138c2a8e6f009c39b49b1804e28524d1c027172d002e013800a8027009c0094973804e2d2a4b8c02714cd25a60138b4e92c7009c5ba4885804e221200ac027002924960138b5486e7009c1b940b3804e)))) (q (q (q (ReplayFast.packedGroup 6 0xc741f380110012086c0da837f013618c417b8c1e967b01646154b3989262cf2057c2dd023e047459c80af0135343644d89dd00a61dca5c8c675020a2c3608f811d015e22b2510c4991442214a542c7971509108e21183ca944312641948a2110412986516882a944312643f38499161a156c68680cf144229843e34a218ab634345104a61830a0e44179858505de18dc31d82cf12ee2984152822d0ac601141d88cf51721343647c853d10092c365868b63820a2372586c499161a34c45b14c81830a0e441ca82a5150a22ac43f87ab1a1a2e440e68c81088d34c6586849911ba1a242ad8675100a279c69a835906fe22a41f38631023605f45108390961b126446e855b100a019629e82dd0cea019458683231a6206f2586c67506fe2c3402688a884c30b7434489f30cea01944548261009a2c326acc82b131a2f726a1c49110a934de15286f69a6b1a240dec2dd037934c611286490d2602542828484961b0dfc1be809b0c622c32697c65118562942695c5291a4f15f42b14c99991e227a032c1050cea0f9c52888a90906194404a808b031a12ac08d83231932019268cc1db048a0aa415b809a9a1f08541224cfd936232aa676c0e701c2005a671c1dd03da1dea661c0e301d61dca653c05701ce327408c818d013532861c883590e35327602e8199023132364118d4b1189320e3db8d4b0fa131f60c68d6298f325540738d4b0f3512f61a984bd155d31a6668809a988f25a440346ad8c661ab42b04c418652102c61dc0e301d6005c55388088a17142c1c84c318652102c07180eb0ef62a9c4024c1b8bae302e458827c97170b743908b8b06392fde16e834506360a4c67142618d120b741304b93871e0e44152870096d712645b1c7c7166a22ea5acc49110a52d2e0c681529693174c353446f899e11ba548c34f1502111c5ed8a90963b027c380426184c22c7259fc4d719b106f60de8b1c967b126445942618d120d1c1a2812d04c231c400a4b3986fa0c6414983448c63011c69345cd801a04ac476809a83f7174c2ce8550837b0c8c0de834480db1a244f9800f0cea0c3c1be809b03f6302c3188027025a01b40ad41fb8d1207ec0dd81b70ca6119c2e6815b172601b603680148b9b1a2400484d7004e0f5c2e64b338fea0d3c3da4b1d86460d1414982248b9b1734351854f0c2616ea425c29d10952c6607180eb0f4d2c2e0f9801695d30d4c56e4ad781c603ac5d14ad5802e07cc4044a99865e0864339834f0f6a0b743908ced198a21f407e89b30ed92936073879a932f0cbc10c867300c6166c4cb824d038a0a84176838f05922932548ca8d072a0e441528b90951b05fc0c186f6888f33d42234a81859e31e2527c0050ee5292e41587b7145b13041a98aae888f111c1764a29973e25e61a4842f12f128861a787c6942b01c43bd4a118bb61a9a4fac673193926e633982dd0e421a24662821f174526364dc87f492ff1f5c1a887f092f30d242e983d70072296a4b3cd190e821ac2225c68905ba19cc138889b08960384698444b80d606641388689152a054c26784d7025611b45d1844b0015255607080e70fbd253607080e70ee523e607080e70ef5207e1e9803a8eb71b5c4f9809a8daf19cc110837d064518c601381548b1b0b842348107103e0332225c6851861107629d8d2e83ab107432c81d51196292c32a8c830cba210c08284f90906013436c8a9883ab107464186590cba210c32a81d5083a320c32c865d10860414525865508960cbc4e6444b8cb21074641865d1086041452582e70caa1fbc22588d111721d6c06d87cf0d1e27a440689f518d60954112444b883a196431688b90896235c4328ae08897107452586d31691107632e865512ce10742c6844b12f21f643c184f90bf6166436c8b4b15aa23e43668649053228a404d444b8b1a259c32a86310432112c27c8105065e31f2318c58d083a259c32d865512aa1fa2317c12b0199075619681d48b1b163432e865512ce25e420e87d90c5e20d424e883e8c5f0f8c031859b14e62d8c1fd8429171a13fc51046078c9e08645168c688b1b259c1c0844b020a10746bb87eb083a04146bb845d89321f9a225c9670702196c20e87e904320cbc4b386551aee2cc43a680fd02021dcc6ac89b3100d1076225858d083a259c22e838d0cba25e442281a91a1e2cf2225c41d12ce0ddc22e86dd065a112a22ec58d0cba181c41f884508ba10741c689670cba0d543dc87f706e228540cd8d6d0f7e039c0388d0f02b5181e20e89670caa0ddc303810519e6192c4bf46078cb6163446288bf0c0e18b457088b28c0f196c20e858d12ce0ddc1968b310c0e19540ea4607918a0d543e48807033624922c6c60712ce107436b8683188e08ac32e862f0caa18c44a688410b16073c41d875b01b61ee42c68545106a16f41f186a9191a2d6403b8cc2929b25343fb463186ee0cb45988ca68c0f259c20e86d70d0625e41bb832d16622a4222ecd5b107510764b3865d0cb6195420e845d10aa2554417445d883a259c32e863108ba181c5278a11131a2c72508c6550cba259c22e841d0c0e08ac4c687f71422299e41a849b107528461f18bfd14ce288c5084a6789f20f8c2c98a2309022d8c23283cd1719263632a89670c0e255627c810512aa120c328864907022632527c851020a2daa303c65b0c62) (ReplayFast.packedGroup 6 0x7460e8884a89d311f456a835f093213a459e88bb16c62a5a59ec47d09d20d7c59e8b6389c62b5c4e24b3d8d12280418480f1015e2712274c4e911712bfe0f28bfa95af0f8c58484ed81e213b207bc2cb06be305407880f7023a237c501c17d054a0e4a144c289060d13b633883050612080431b8a010d66138c2f484ec815f2c244c78a030ca202ba2f3c0e70bcd042602c810895ab019468d4a9987c619c42c985330e2207ea542c645199d12ae07084aa94c30b5c3448ad705f1269e15281830725061e2c98533134d06060c0818694970104021830494430d4462449b985fe2ddc17c82d915a9265e0738d1489570b9407f84aa926703a4690438b82da0e2a388c5750ade06d4600470f8412161467785491a762bfa376c96d002d18be16b89328bdf0d7c104891719de152447182d105a6059c2f780f90e1e1c4431786ec930f1784047496d83e60bf246fc307061203d462a484b8792151a3adc07102b6054c01d84a91ad51a5e40583c30ffd13a62c2835f0412245c2a488e31a76158c1698a010082110c2f783b109d203e4387871115e218be38382a5003912be16b8a5d0fa912ae234862e863f31ec17682f3078a0c3616682cf01bd07c617682f3059a0b3c61e406580ca22f4032830c82130f440fb8bc280cb07c416a8065065e0424023805d063e19cc10c887c863f1d6c032832f0212018c4c3410983e2042425788dc82131d6c032832f03e20c7c46e832f020a2cf40848983095512f616a8696863f038c07e811e83e301940f8882513721e8c530831f117e215c25e8a99132e237a25ec2190ce61e8c19784bd144204044b68cec863f086433987a3065e015c02e831f01fa040400b809b10961d3218fc67313ea0c7c170801694431e8c1978c8516d526e60f8882510ae01944dc87cb069e0cbc45a88dd16260414031812102fa32824dcc065144223724b6cd19101112f63d1832f023e04846768199031a12f44b641f180ca07c44dc878716c6217440a8a4b150a1eea525c0651716288633a8a209373019419789b903e2292c46e4b6b824606646344a4b80ca19d45108b6b14952d8e5308b8a95bb34ac42c484b8a76212a0f8c06503e20cbc4dcc67313722374530c2190ce60cbc0828d7a947b03843b54a21865e2cf40708a3c83e307c43adc67511b907c646e8065065e0414390820103e204241ee8d2b115107c6032832f137207c45108a6107d21d6c031832f0b4226bc1fd83f907a225ec60480fd024202d44564a61865e2cf45308ac7893222da530c32f137216841978063020a048416e86890e3622b405980b51956093c1fe80ef0a9a03143294a2180ca0cbc4c3c3e7021223820f8c065065e26e40f88063130e28843ad8a3d865e041459e81091306039c1dc4a21865e018c4c385a1135e25ec0738c8519f926e6024804b0e41261e07e80e1023d07c6032832f07ce04240f8875b892623020f8c0650b3e0cbc16e8cd10d1233144f9809b136201740cc89c1049e04840f880fd17451c3634486a51a4a2e5c35144bd86fa026a188c45907f50426082810880cb0194620806510ae209418888cd116a0d4456e87cb101209c4676870c8623019441288570fd61e8c3d0887311422a443e582dd0d1227cc40489e704e2226c67683111a6112be19482d50ce604145c8810913ea038c255c0eb077101960328c2a84c312bc236406588ba01944c382610652038c07480eb095612f43ad88dc897b1f3c45c84bd11ad1d6e3398105021227d41dc44ab865222a45b189b884c30194255875b04c2039c0708a2110421e6c1388d589443288447c8271100928860708d4b18f2277440748a9893222e2255c69500ca126441084ab0f8e23e44ee880480cb117420580648daf0b7417c40658dae01923adca61069e320236bc4ab0b1b126441044ab893201b644c879910d62a42032c49300ca01b2130cc830f8d02be255834680db12643e3406585ba261c0328829104619cc082858d172201b44158679015e2b8441040af85ba1b5c4c68a3d0f3600143ad406585ba261c03286950d1209844f98b91118619cc66280af01fa201c16e8b9111363434636406580ca3234459406585ba19d4082858d00ca1b5c51088a91a962abc2598ac6969731ec2a34ac7900a28f454a877b128a01c40c6815a91530b7436b87ad101e28f44544a2185ba1b5c4c68351147a1eb4454c7df0eb701c4592809b089704a45a54065820a0194406426180da230c40386890d2a0984024844a84c3279c51e82dd13e609843b9800d0b9a06643ad426185ba001c002875b1a1a2b1a036c2dd0d1227cc34a8675020a163413088a90dae01341f1809b0332046c02983b9186e277403649879442215c4c387eb1a6a20941948c3a9a6b1e8443988a10ab62a443e58ced0a7a20224c3c7eb05ba34d44c388249a6b0b743d187a110e622842ad8a910f96202429e870d119a1a24188889b13ce27cc698c1990b9a048c02980168e1b0b743d183511a662abc2de84b3152a226c31f86910d262ea403a815902b60d0419e870d04f10c4616e87a30d12226c4f389f303322a542e684cf09ae005c5d48053158e0c4459644479502111a5accb5910a930ae24c8852983f073c3a24b3d8cea04140848b91023e2cf41f34b8b89262152510c55b1442237416e8675020a04246628b8b0e42)) (q (ReplayFast.packedGroup 6 0x347258ec22b05ba0cbc68a87b70fea06746818969165a293458e4d159a2a25d2682c813066a34126c5c7ab115621fc54889dd86be211416e83590fa2067440789dd165a25545f784d31489362624d88949b0f34d435a4d8582b601c43b14b1d9b0a356201fc03f163936162698b7a9883130c6204a3b8cea28ea600c2d506a6102c136895305ee03ac60087b49b07176c0474d7b9a961f7a6b1c4cb1731241634a89050ffe1a143438bff15b7004c0058ada97ff13442f286a897eb0d6434482d719660d1435286a31a4a12a42d98b8c8963132c190446b89962dea0f6c7b31ac62fd40f684cd08d612c25fac7b30faa358c61d8d7b03d9293e3e4880703ea31b45ff8bf5149d36063c187b918da1fda6bec1f314ed35ee69d8ccd999a01d45cb453d85ae1f3c29e880c9af30cec0a94d6b8efe0d4c3db8271033a29346ac84cd09a634ec5bd879b04b601c40fe8153025222c26b1cc3b14ed356e1d783b50a853566138815b02aa01c4095879a9a9704ac69d8154994b1a4c60c4bef991e34045de453d8a7a32945f78a7703e61dbc0958d3b199a055403a806b113e1a4c5cb4d3b899a134c5cbcb970d22004a5fcc7b917ea2fe453b4d3782ba06ba69acbdb072205845c9448f820a123c4624d3190462274437879d15221f24138894c9a5711e41794d2980c6251c08f810507d134760ce80e902452db63388b6c9a2b254c0f64d0d87d2251a682c6790fee079c6a889290f7133f60908215114529360708a4c99c719e43594ccf9146047409181010c611c563e087150ffd251e2d18946996f0f9c597888c99431f3438a880a92530d4c4944c8d87620ed42af49cb8526272a642c0630b46304a531c67314c507b664281e703ba07b43ab4c858faa07cc0f087629907029414188f093db07944f64c8180660f5a63cc6ab071a0192636c2710dd6244c07680e5077931a60fb8c1a98ab175c315410788d2041c2424c498b7e1a62620c5c10d3130f60bb89b1048930ee07487b2983b1a4c0968b47068d2f0e1438560971717945bc4ad591360afc4864a7b8d122f0a4bcc9790d411c062e8825b04e9142e2678d1c888b0b3c22241af804221d405e81ae882b0cd44af8953196e10543b2438b81c603ac3b241af871e0e4455b80a504fe06ba057c395088e34da032ca7b0a160e2c42b8065107e02bc45a88cd0f42228457487cb0e02209419a80e913722022380c35f05960d4443a870118a123ce0e28c5a8717142c057838b104a0cd456a438b8a162e2c032883f059622d442b838b11e61f2a1c5c50b00ca02bc4048063071609c4676801703d201c451f803b079e2ea409684cf02b12e2e032850b107e0b2c45a885706be1e8445080af10ea3144380834f0f9620241c5827119da005c02b81e9171601c401d8c6307a92c9616d80e305f52c2e4a9801695ab0b5c4af895319c2005a380c38f07220bbc13f80a502ba036c38045ef866a17ba387c25b04f1142e05780650e1e126441d8853117628b43e3850b06a22a2e410890f100928a60748d29190a026a508c33501d20bfc0f388069373079c17f490f866a1c560f38d508e1f02bc56a849910a6124c30f88b306be1a544108c1500f603c43e384ab100a27743bd88f9000a015c0f48071164a046c0be818d0726026c1508d048aef0cd44a9895f0aee1c543b646ed81ba3072321c8210c3f0cd44af89530ef6338c20a45ef92be254c38a87a68aef0b5c19a890e89d30cd430f446d8886110435b445f80ae07a412443f183d6335a07bc2a91a09033658582fe815f13a442b87eb00ca20fc05780f7116a2334510882515d21f2c07488090f4626e416b827114ee07cc00b812b019a04440a9815500ea09ac2bb84d881ef22d44668a21104a2ba43e580e910121e8c328864905fa07cc0f0801701962a2c0cc889e815f13a445088730f42019441f87eb10ae22d406488cb015e237442b835f09da2c4a057c4e9114221cc3d08065107e1fac42b88b50192232c22f8649015e209407b80cf01c603a4075801707e223244048aa71422045c25984a509b611ec248842f08560f0c5898bf107e90fc632483f108da12945a443f1953228a440440f789d202bc41288dd0ca211a440489a90dd903261af85850e1e17ba057c4e910ae1fac032883f06be1e8c4048afd119602bc06780c5019229bc46440c98bc230ec54c8bd108da078c0fb8416815f13a4032883f0fd6215c1af88b515fa232c17383390c9221cc45080c91192073c48080dd182a03dc07888bf015e2c4a064c4e900ca20fc3f5885706be2bf4465880905ce0ce4321864d0bc230ec2c98bd1135a1c4401c81e307e20ee4064811e987719245144173868a05cc1a54c37830a30ce1a9839089db263c1f184ec8a1719e41af8aaf0a161982607c3d10ab106ee0dd801114c106ee34482d714c20bdc0dd81b70ca60d141a5846702e705cc09a4b9b81d62e6a600c1e10ed92fee0818482920f0b944834a2186be28825e1c6a51a4a1a8c26785c910d10e2e34480e105ca04ac60c834b04b609541c5815302aa01d42678012974717245c04b9785ca04ac66e801297171a245cf84cf09ae01c40fb8a3f001513a62748c2a96ef08242c2856512460f746194b4184122d025b5c27f05062d8e6078306937707844dd4b3d892622ca274c8dd09d21172425c3dd0ac5) (ReplayFast.packedGroup 6 0xf3a235c6df138d09b616e835904da036c1a78d0d05e61b7c0e789eb0bb62cb45ff8d630d5109b61ac81b70dbe09b21e7c6df1b26344435485db1702340c3da43b38d120f1424d89fb0ffd09b63fa8b7d17fe2cb423541b786522cc41368d21196606dc534895f01d621c41d98101026908de1e2838d046e12cc1e788bb0cf216e44108c950d3916e61af83cf107622ec1e2823709660ca46008aae879f0f1411b84b306be0f3c42286790b72285c40945b985ae0d7c1ac8ae90f72133426987f716562e321e7c3c5046e12cc1ac8473079e20ac6c5850799061fc21e7c679155e24a44c68351163a35aa1e2c65718f108de1af8359078a08dc3d28877114a22dc42082dd1a1a1fb4239882715221f340ce880b04e22cb46818d6100ea2f040ad83cf147908de1af8359071a16e411b8751131a0d444288797165a0b740ce827117de255452242378b720f141af8359046e1e64435883b10420b742838d0d0fce073c03681f114a5141e16e8d0d1a8908de1af8359046e21143fb8ae90f7206741388d970d221a4c5c680751782056c1e780e10f7d08de1ac823710560b746868d8b0fe108de1ac86ab05ba34345338ae9046e15f42c587ef0eee1f543d98761033a340c6bf8a571732192403a8a0f02ae04a4283423795d20d6416e8d0d0cf2142432b869b0b8216fc4bb8aaf096e08dc5968b4b0eee1ecc0ce82711a062e6403a8bc102b60f3c070840c9697073c6958a52846f1fec1b08363179e1de43ea89eb054a08da533c6791252305a4b3c2dd1a190f66031899c878b0d7c1ac83c511a622dc4208ae90f9a202c0ce82dd165a340c6b080751782056c07383d8878b0e342dc83c5131a1d441a88797033a09c44aa815b1a962efa3a8c82b06a6305a1e2c35f14ce16e41ac83c511321e64435888b10422a7c18fc31f0fce1c6c385c49511650c7e0e78a91063d0f162dc8d8906b20d8c33c8c8b14122abc4948c41096e305c22284910cae19e44bb82dd153e14241e28751076a34743ee83af0e151d464bb872b0ea2259a529c1cf16950f1654f855b0a52367c1f383c5111a19d438d810514a606f21e2c529170e0f140e781cb03ae1f7438d886e982f1fd43db819d04e2356254fc2dd0afa162c2c4889318fe1f8236bc473108916e61af86d7107621143fb8ae90f7206740748a9f04e216e236bcc3109221b5a239c32908e6305a36bc3590652372423988c506521b5a6e4c2d50652101a6e3c4f312c537162d487449b87130c3a24dc1901a09c45cb876e9b7f16cc1a54bbb8d0a2eea6dec5d50ab1347e5048aaf084a128468f44c9884a13226bcc06b1af22d7a6ddc1d500c9293e52788229b7309c45f486ea9b6f072c0e9835105de34cc6458a93059e075a678ccf1101d310e2e08c42978311442ee8bc09b6b09c45f44db38b462682683c5351a0d36c634486a6990f06546434d37854a34da54dc32f06fe0df44d888a30136017454d81209b5f14cc2c88a5b0a9e10746d6c039076d08de1b08363152208dc1ca4d0d865e018c38d8a631a1936ae2ce805907a2304a6d4c4cd1b4f134c0054da58bb602024e7c6730432273c02e887c982f1b5c60b4d5181d607e417d46d795d2195c63c8d510dae0b5407480e301d61ed43b6853b043e07845504d51901a1f3c6a8827101d206740f98d4b0edd368e075874e9b43160c2be889088e711cc6d18c011b41368e1a98c1688e711cc6d18da4846f00fc11b4da58df224cc3da4da388e6368c33c8d2c9b4711cc4948d2d8df2203a239cd2d08e624cc3e6447388e6368649987d088e711cc5574d9f808a010c2b1447392ea0714239897c9a5b34b433c8c169a5b24a460bc80f12ea29a467845b982b601c43df453f8b72070429f43b38d120b5c1a28cb3064e0ecc17b82f912be2cc401a80c108310ece1d98327182e0c62130c0cb04c1348e60c876e99c318c41fa4cc582ba2e7431b830896ef036c1a78902934b0b5c19a8ce113c6254c4af875685d716544d241af85d606ba21dc40f0875199e3338b76984b19cc612487d85ba21f22c0c6670b0129ce3378d2c91bf166c53940af869e02ba334c66911bd10ee045843a95af198c56b4c3d998a30f2482c6df120914b61da852c99cb00146914c258b2a309243eccc510f9329e1388ce492eb0ca44ba4ca1866a3282634c00518d12d060028ca68d5b18b435645818b022d0268cc00f1a3134b61978d2c8d8319bc3604d9d839e28ca53ec1d514f9279636d89e494d30ca44a949f385ba27ca332c66514d1338619a8ce08c0f19143034ac38cde2b0a43ac1d510e92ade0ea8ab6949b03a452641078cea041a6b7c66d1add31ae3378c6a939b19bc4e64b0f8cd62c3a20ec67308391d2e2a0874a997b0ccc6a842938bb632f203bc29300ed2f5616a8bd49ab329346ac49a58a6626926cdc05d0489366624d881a8c7318e423d4d9798322a3c21e87be9b2b12443e44d9389aa134426587b5165a0c825a8c2cf05dd06de13681b691cb124441141b785ba1a24659832908160d144a98b31124e03ac0db8417026a02540808b5111c934de0c18394982b30541c889031a6e316a6c8c0e905fe079c4074d8f81d6038c3ef4d8d908a320e38d8d408eb319e43598c790a12320c1c782830eb1320e33c8a970d660e3c1c884ef1905180e2ca86029a3b31fc43d4d1580c6))) (q (q (ReplayFast.packedGroup 6 0x21dc06488d1078a01f43e6819d11a6288441380e9101609c43b08d4b0ed601c40ad84cd09a6358203ec003078a202c57488d30dbe2e0c4fd8bff09961a146b04003878a01f436f8b4d078a01f4043826d00da000c07986df0f6a176c15c8bff0102126c0f4850707b63212079c6df0faa36943d9408780fa01b41368003078a021c1a7868901e626943fa849b103611546d940f393f61f52043c08700da09b400180f2840b20a41f1882283db03ac690407d810e01b41368003078a081403e87f10fa2067440782b9046e22540f688d70b32243c4158c5104e208044aa8d4b08be1f7a11bc80f0fa21004031882b10ea09c4078895513b107b60ce857f170e16f40e2827d00e209c44aa8d7a80fb08dc1a8807d0afa162437a81ed0fae1f543f787b30ec230ec0ce82711582352c6c241ed86a210043db87f50ea220a426684d30ec22dea03ec23706a219e432b8509152e1acc62084e306fa126c37a81ed0b46018c60983bf0b5a100440b87b70fea1d44414807d099a134c56b87611759100603185a3066a34544ce87b486fb195c1a88529093607b41be85a300c6251c60983dd077e158c4be8201038a092c124833505721fd21bec81b066a1c520f6c1ed0fad08de11687f10cae1f443d5887f1156305441583351b2108b628486790cae292c2368236840b2ba43f8880f01e61bc40b3c34f105503ce2368a4b0cae0e3c1c8818302fe2dac478408780da09b400183c5010e1ee4079846b01eb126c41a40f3908a1f643c088370cae0e343ac88511a09021e57484ed1089000e32b83c50a12162c23684610d2a021c0798a4b0e0208b400186b30d6e18dc319867f0d020c2418381d1040603d41ab81cf14de151c06a88fe81eb059c39687290dde1c1407a84f08007195c1e2858b08c2021c28480f3045a11b452587530e021a5400186370c6619fc3408307040a1d042f883c70ebe151c38481cf06ad08b63de87fb0dbe3692001c6570b1611b41e28461010e03cc5258753045a0b2c0e78c5114de1bb45f3820301aa11c4001863d0ece14ac2f8422d8cae1ad427185e9078a1424043846101e61a541be86570b161c04200846d14961d4c1e185ad04591006525820505462f9c183801d06ae07241698730845b17c45d5875e81e71ee436f84d517061fda043c3c508c21a5432b858b08da14244d384ed14961d4c07986b30d6e18dc319867f0d020c2418381d102ce081438380870eaa1d742788669080217146ad40f389de195c2c58a4b134e11b431b86330cfe0c2418381d1040a080c2f887690ece1bec0bf80f30726000c11683af0a8d13be2f4865709361ad4271837d8dbe241422a85230a3605f4265839305420df2276c7f70dbe2ffc5c184cb1a1227ea230c46d09da1b3c525875308c21f440ce849b112a13bc35b84e314ae13342698727177913be32b846109362254387846d14961d4c284870109de1ad4500867f060e0d5c102872f0e8e17c2277c8d709c616e2230c65708da292c3a98d3f152e138c24d86f508c221ec56b849110dd118628486570e0211b452587531a7e126c37a86790d662a5c2718c4104561c646b5853d15ae11843e4819d0ec226fc52b44618a12195c2c5846d14961d4c69f849b0dea2a5c27186790d66310423084ef00fa16fc29585ed0d32074431e84b315e2295c50187028e33138c28487b5101a067456b8a57100e1334269807d0b4e2dba37ac7c110361ffc449819d01d209c46a587610e9e01c46d4815a80fb11b427584ef0dea2f943a0871900fa0e4a3a9c65701920ec45c24701949611b432b8bdb072233145c946cf89da21143dc877d033a1fdc40980e904e2352c3df81f317f113b632b846d04562ba43d6887f0f56211440780c911ae1c9c24d88950b2e1244462867115ae13b41f184f309f619343a98711177a0a4c458843304f916e656b8d40896313545c1880a84db09b41d0c3a1078902065ff87010d52020425845078dbe1f046d287fe891f036c4d543a18dbe2f1c34484d109961a8c4fd85c916dd0df65d1862684db01b41e2850910620df43d288a511a616e4136437d906201b41e2850904da0b9c38783a10f5a1f443f8819d065e0df44c6827112aa352c4e78d290fbe225402b848f02310df61c782a10fe206743d6850706fa0dfc04d845b0d9e01ac40743a18cae19e41a882a78d660e3c1c88283014a2e7415383a103151c3e3be87ad0fa2203c0ce827112aa352c3ef807102a6056c096812909a60a4c458870f17791df62c5835116962aba136c83100da0f142848473105620743be877f0f6e09b44c687511ad609c458e84d31a760cbc526879b06fa333c02b81e900e233fa418c3c505ba20c424d8ae9112a1eb4455887f0f562a443f88d0d0b462a6a418c47315d220aa2dcc35104db19e432b82379b0e1d62036c3c50a120d641af823704da20ec344806d15121f1c1e7c805063f27cc4f38a8f128a23e454a406d84da0d6411b835f107606dc41082dd116e0f1418f8d0d00da1f9a18fc34f10d61e6444c8a9f063e222a136c23706be0f1413686df079e204c658849b106a11544188781106e2a443ec85a313421fda1e7c35f17e909b61e28359046e06dc16e826d0f4a21dc452882707661f3424d88911a1a2a443f643b38dbe135468180811a222dfa136c2dd078a0d6411b83b304da) (ReplayFast.packedGroup 6 0x249c1b7814907a6098a47fc36f114d23ee4068951154e23ec47f49598cda1b224a3c3ad074e0dd44b04939812e22e248ac8a91195243e1c081b6920b0cbc16f82111b3629ca47fc2ff01d61dba295c4910936025c46188930a56236247dc1f303c21dba43fc12d1b8121ee396815690cf1a4c3488b5490a3171c2ea800a906309c41c082dd165a35b46818b4e8e830ca43a04471888a11c23fdc7e504e2265c138815b02aa01c409587a68f571a7c34e867b1526319a3c4c1d508ce120451184ff00c91df62d08c0e87b700cc21983da8ed311a407f84868ecf0ddc6e4475f875a0e940d288888ebb0c2c183816501f11d6600481e517891d563c3877f06a21eb23a8c7510ff11d4e2fd8cc882b301d40ac83410252291a3a8c5d11715169e47a85a70d9605d41a3474781820d1a3a0c2d517211cc633d8c4889df19e432b8a970d66347c1c7415f8cde13ba01fc15f007d1cbe12d888504f11cb64e1825519cd0c6e337831b153a0e1a394c5990e3319ac53f47158bc6173c009470f99f21a6a383c7a703c21fe2382c2111a311c0e2cf8c548e0319bc2cc8a128deb19e41a98d371526310c34d46f1842e355a376c1f903ca0eea193c2d5064e337a2a6c54d0ca51b5e2ce83108d9f069c6b380648d6f196c1ef85830ac50d362218d170be5070600881c108da0d32356c5d50c551a0610c8a630c9e15d2326c6510c9a2a8233fc2e1154517b60f485ec8cd3077c123464383a631d231ec327137117c607680e50ec917b604d8867056e35e22e4c159015205522e2c383068a0a5c36845b583ce16d466345b993620ae42dac00d000a003c3ab45ad8da6256202ac05503d200ea2d3c09b11ea32a22b6c5db10110fde2e48b7e80c301841fb452b8db2115427c85228a0f295431985290a5e1a746e1869a89e312cc4fc44ef87020c6a276c9990bbe26b2258c7d109a62332257ccf105fd11ce0ba84ad0a0509862db85b513220984561447194aa23f2230c89d08c111b6256893888d703b44b642838bba0a0a232c1f905f91186437879d126d117e2e0869e887b25dc33c88aa880319e44bb420f841e070a1ecc5c906410f4e3488dbe86fb1a4466e42a782b2055403a806b19310a0e002807103e6302a0b3c35302cd09b616b84e90f6603a4257422d92fe26342cf85d703d60ae413e8b01030710cc64040f3985e1542064c5d3011d025e001807d078a02062e9809680fb000c03e8081115621fc3d587f1101e03244158a9101e503263d5887f1156195c5f688d701921b5a079c081101e000c3a587ad00fa1fc43d588ab0cae0f1428487d101e61c0469a8d87108a280433b84731056245456a40f393ba0f12040cae9030603cc04083c506b20d7c248849b0ffe1f044468835165a09c425582dd045a2b4c6d3874e845b1ffc3e0888d04e20674255843d0e9d060e03e8003078a14243bb87b30faa0674557818309660d641af87d904e20b745968d0317322f0421983d3076e03840ad4081878a020411640f38cf203cc1368aae84ff09c43fb426d898612dc33c8657000615041e285091b0e1e243598dc5141108b632b8aaf09662a5c1c884e302fa295a040cae901020d7c001859d13ee000c1e28c1708e63602040cae905ce0d7c1ac83c5000601f424880811b5616745048aaf096e130c116423784e21dba116c35f06b219e411682370fee1ee413884ab0f7d08de32b89770a820b74082867515720c8c10082370e8a0ec41da887b0b0a158a11bc5bd0b4e16a435884e3090a258c1e68464845b201c3e48d31033a09c46a58772810302043ec40f38cae25da040c2dd1b5616743d987e9020a19d425583230ec614dc0da85510baa171c6e38b9880fb000c1e2807d101e362415c80630102021c4a5884510560804628407d80fa03ca0c1c67915d2060a079c67915d208ac1164081865e167c6d58063128e321c4d7804d136225ec12680fd19f901f61e2835f00fa0d64001859f0d5602043c187f70bae07ac15c8b0101e62ba43dc8c6304fa01c41eb40f3857207ac2eb859f08aa018c5248625128e252c14d856d114608a430483e90f1a00441718271083623ec1a68a5709f604d2040c3590e36259c248849b111901f61ac8d8c80db0f346de4003878a000c03e87c7033a03cc00180810fce01f43e3838d00da3254545406d800622ec33c808100fa01b4116c3c50a12060e32b82a681030f14001807d0f8e067404080f389aa201413888f902b6352c50a40818006195c1e2807d0f8e06743cc889900da14241c688bb0cf2361c4028c95104203a41388d4b1afa1dea03ec00300da0f1403e87e701020d3c321408181021f9c45b886b0f32226432b88050c3e20840c180f3182a20ea0c1c57b0b12268422a888a81e71f9c19788990f32208409b8657071e0e440be818302fe2c8c478827f05061acc35b86370d5a0bbc45c80cf139d020645b886b0f32226445d808110420d4c1c88a1f155e04e46db4081900a1f9c19a8080810f0cd42d183d88103278c3f3407d800622dc4358799113201b41e2880500fa22ec28489ff13f62ffc5dd407d934e19e41a9869b19160e445ed8a930b8205fc49b400380da0f141368003108201f43e680810fda03cc04388d281e708b41a88ca1104d0206001807d0f9a0f1404080878dbe12c2040c0030cae1e94452826d1082)) (q (ReplayFast.packedGroup 6 0x143c548d9800a258246bc00513c91cde002873691a300144e148cb800a3022461c005184d17d600285f4917300144d14871800a21c2458c005168d22a60028970876f00141db43bd800a0ef220bc005082d229e002897a8833001420c43bb800a0eea442c00511091036002840c9147001449240fb800a03ea1b9c00506e502ce00280b2870f00141c3489f800a23d244dc00512150ace00282b2912700144754889800a22c2148c005052121fe00288a690cf00145154865800a228a3a9c005113d1166002889a88770014444409b800a026a1a0cd2f020a0cb464d4145800a10ac21a8071025205144b8880304fa23bc12a8341067e10ec04d427f84fe1ee217ac82f05ea1ee2030c5a308b201822adc5ff06f21b3229fc55b0a7d08de3a982368de31bc411b46038c0608da380c701046d1ca639482368e331c6411b46818d0208da276c4ed046d216e5b68236908736bc11b482994c608da175c2eb046d20362ad8cb68fdf25e411b47cf8ab62fda0dec55b03791c463888236830f061c11b47b1953208da3d6c9f5046d181e30382368f53357c11b47a398b208da3cfcd77046d1e5658782368f232c1c11b441d883a08da3c6c8df046d1e2e61282368f0f156c6aa4783961208da3b0c761046d1dfe69c82368eef283c11b476f993e08da3aacb69046d1cde4ed82368e432fb411b46b996ae08da35acc4f046d19ce35c82368ce326b411b466b97fa08da32acba7046d182652d82368c03264c11b4349869208da2fecaad046d17ee60882368beb1cdc11b45eb97e208da28cc519046d16965e882368b372c5c11b459997b208da14fc29f046d154e2a982368b2f2bcc11b4595940e08da2c9ca39046d16464c78236843b087411b4221844208da10bc217046d084e1098236843f087c11b43e387c608da2bcc5fd046d15d630082368ae717d411b453b8a7608da10cc219046d15c633582368adf19c411b456b8b3208da29ec595046d14e62cd82368a67156c2d2452b8b2608da275c597046d13262ad878c844f156c11342258ab60892114c55b045112262bc823687d315cc11b43e78ae208da1e9c575046d0ece2b78236864717ec11b43138ad608da049c539046d024629982368113156c1f440818ab6182203ec55b07cd013647382368097164411b404986e21a3c4ac404785ae257201ec5c70c41003e0ae8390801b0ccc6904005808e1eb401e865d01260244044804d001e0014024800d0ef6124424c849b0f3e1e8c3c8848309c613e43d88a9706be1e1c24483330efe0f4c57d4047809a011c0078005009200343bd849109321e7c3d1848309f21ec40408787128206a4199811b0a7a03ba01ec78300fa00f43d68049009631ac3d8800f001a001416e832306d61e9c32b852a807b01240258c6b0f62003c006800505ba0c8c1b587a70cae0d64390878b0f2a00f434a867900ca303419785090efe1d543bb8a911b0d01f63c18049009631ac3d8800f000a003433986750f3e0ecc1ac836b06261e9c3b787ad00fa274c00b407d8f5a08dc0078005001a13243b6835300fa1dea264c4c912661dfa264c1370a1219e43cf86550f161e541a88097155e1ad43598d3309d617ac264476f8f62003c00680050f4e1954295c0810f62003c006800518f21e9a040c08100050ece3c183b30a5514f63718b4c87672cc4024804b18d61ec416e878b0f2a00f40078005001a0cb4194832f0f4e1dfc3bb8a910eda1dec00180970a820ecc3aa452b8f0619d43cf80910112024c0078005001a005c246894487a705344a242378a7a216c1e988b911ae22a4465853d10b606a429588290f5205344068925046e210c57287ce85830cdc3af83a7058222222f6c3c314a508de45488cb0a7a216c0d4823710ce056a29ec52b105221fc1c68865112621fc46b88a911961dbc29588290d1e230c0ce838d10ca203429e82370bda0ae40ad89a70966336c0a3476f8fde1dbc2958d4f11a220a443f88d7071a21942c588b910630bb431b8b4b0d391dbe34788c3101a14f411b85ed089631a44d345ed918622a4465819d046e09c46a5876f00e2056c269838d0a5620a443f88651172025c46c88311086112c3d48359070634f42f687ee8f57322c549890318b6035c06887ab0396131c47e48c38f9e21fc46b852b10520e3443289d51171224e49c88d890ff14ac414887f0f9e0d3c449487f901a22a4465819d09aa08dc0ad887f02a9224e45c809711b222a446586d50d121ea424d84911126230c4f084f91a9223d24d7c2ad19d10f4e40688a907a526ae344892513ce359a4d3c2711a45219e13887a910cd21fe038807510fd26860f480f6933319d455d499780c60cdc12749918c861d0a0a0c1410e5908de07080e7046d23fe1d388ff075925de094898092db0cdc3af444986d611224b3c057197119a61088668922b174c370808e90cf01ac038807511121dbc4338c1891f7270c3968255028609e229ec80d0f5201c403580751b8223d460e42fd81d60bf2295c9150a56235c34489fb101914ae29588a90a7a232a295c8fb10b60d4c45488cb0d2a23ec42d88b900fa236436c868f0f52124429588c3034e23d44ef4963805602e24afc4b30b7a2c9a47dc33311f51a1e3208d1287a7232c3718bff07a61a9435184cb0ba22d521e9c6870d0a2d52131c2d71a42) (ReplayFast.packedGroup 6 0x9064c88744842f227c368420792fa161c1f68b848287073c50f411386521be2066c333173501961328884802f081c3e588b500ca044c42b83c5119e050c41280e91012033434a827106ca0e141c1889f12b2173400b81f300a61d6a0a1c0cd02861fac1a88241042e23240e78830842f20241388ced0bfa085c1f284ab002e01c42258c68842f202413882168483202413881430fd62d842c7888f042f2484084889f0481044e10387cb0336044c41281d50566085a089c7cb0336202415e85f280cb081c3e588b51012044c4128065057a066c2f9c33313a60e8a032c65900ca20241b2889f12422c4a1b2c2d70d1e20241388d6d0f8a340c595801702520a0c5d4411382861fac32c82070f9603344048217022620fc165836510ae0d4456f8afd05de316c4648359019e07141388d6d002e01c4225893286cb1f2c40482bd03362c7a089c6590225085e10387cb116a202406688cf00ca0f140cd80048227202408980650336228a089c80904e233b416e81430cde1a3c1c088f508b206f459687cf1a06066415f806b02262ea421580b8840f03344048217104a081c1a988570be60d9446745f390120334103835310ae0af410b8825116a131433c86990b7a26ec1998b9b12a2005a103c0cd116a13141038aaf119d081e45a80cd098a085c4128b1307d604dc0a187eb101222843d086ab11ba124434f869d13f216f431686770c6619ec16b836510ae34dc2f986191b9220fc48b835d06b60d342c282068c33050c3f583590702245c41f45f38cda13ac19189cf10b626ac23686bf068d0d9615e83330db6235a10bc8b501b627f4066416b91ce0854521896e82d30ad44844143842e215c4048143104a079c1b24143842e215c40485f302860dac16e832b0c3205a404d88930c7e279a0b4c16b02d2262a30cc217034a215a0a1c83f019a050c3e5835515c622d22f9c0cd042e17ca0a1c809042e215c09b82710286193430c88248c9b20245eb80988287202413888d10e5a04ac0a189a1002d186606685f39012215c15a89d88b9317243a98154842f202410b8825010e2c4c45a4309921a227c6b642419ada005a10bc2411012085c2eb81eb03aa0e3403282b906121ae42f584c904e917ae19789e48613202410b81eb0482167c58085d705720c244db832f0be613242f545f384ea2022184c80900ae017400b827104ae20cc13b42419012085c0f5859f0bae335c0ea838d00ca0ae412389dd0492015c031811300fa238424387690c9a0eea10bc0cd06a2232445f832f107e23cc46488bf065e20fc0668351114221cc3d0821706b2003e16581d518b60bbc0078308842f232445f832f107e0b2c06681d5071a01941a88809057208ac45088730f42085c17780cf0f561f2c1388d6d002e015c03881470492112c07b8619013625644c44217919222fc197883f019a07541c680650d5608ac43987a1040209042f98729042e0b2c066869503aa0e3403283511012228443987a105de033c3d587cb12b235b43ad80168be70b2c1a881d50afa14a462d82ef0042072c55b830b0ac2322c1ad80bd1aba17ca45fc1d5071a019440482b913d6278c44789f3107e0b741c0815f080e1d7c1008665117d27ce0ea89eb071a019406683510456202445088730f420b2c48187ab019e1f2c13889f301e221d41858359040235b41228057002d27ce4048271193a227c6b68017168201c407b49eb819a07541c6806506a220240e281db03d2005c4f28c5b107d279607e89cc93c7168c651441385c2104a2e7c25b0b9e09ea394c53b04261ca246bc8d7074a069444d45f5834a17d24f0c64b19e517ae45a849b0bd5277e29b83bc93bb012c048871893b715c419186c893a71f2c21d819f06de0db4138806b13a6276c0a985cd067612a400b8b5f03d207cc0fe49db8f9609c4066843b033e0e345eb882513b303ec45a49d58122194a4e9c7cb087601ac138819f19da056a4dfc8851152099c094887a919b0d54262869e8adb32b40c9887e819b15b441288cd10ae0ccc4a88809154e26fc06642fd83e60bf2466c8cd10120f1434485ad119d273e1f1876888cb03ac23249cb8ba618224e3c32905aa35424e1c3230d8d26fe2b6882501d62c2a4dcc8e7024126c63378cc892db15c4191856b135515b6466896d0d1215b435149ad864626ae3648d47113d269e21d834693470cb44c9c3a7075a0b1c1b9496d919a25b43708856931f03c443a497b866e0e7446c897982020c624b8ca3519a917ae44788b5092223742f5856f0f1a164c3b483d10426005a4b6c1d5119a31e45d2475f865e20a2140c34504aa026a0d7cb410143040404d400f801e06ba02dc19b1396239a028c209059607541858afd02ca28cc02d82810142014212ecc030ebe064c454420f85c6097410741738022095c1388172800b00145ef4947800a251a160c0050581258600289aa828300140a048ff800a23fa4aec00512d923ee00288fa90f7001443d46cf800a1b3a0acc00502b11cbe002872e8b4f00142d346ed800a1bb2396c0050e5925660028c7c8637001418d4945800a36b23afc0050ebd1bf600286fc854f00141534843800a210a4a0c00518d906ee00281ba927300145144933800a306a492c00514c1242e0028d7e91eb001462f48eb800a2afa473c0051acd237e0028d648f17))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ac1ac835f10760b742e988bb08d62abc259880512261d8441084f70f8e09c418f8d0311f2056443445d38ba61b7404745b586a6322c2da45c98d2604b42e447539b062012350c4cb09a207e2276c6a108aa13b443587528d4321ac35088bb0ea711ac27746a18d121b743f744ed91761a2436e84ed0d4110162d484048d431a2436e86a10ea61d2626588688e6b16141158d450b1e222c39a88bb100a061c41087458a46261a39ac22b1a8a1614429873508d70d4423547358b0a08ac6a2846b0b0a08ac6a280910b1e222c27088530e6a1d0e348869310d11cd63cc886b09de13dc1af87350f8d11ae23588208e6b20ec48588048e570d441a98a4e8df70d4404b4085810a0886082859307c6120c11087c28def14dc3ac4655820a0cb40d481210682087602f8373080d07960f283b8810b13ac22a86550ade0f8c42d85930cd60fec1e6821d002a18c4538819501091bd625685048dcf115427583e30ae6216c29283fb1592325a2b9c6df0356065c373403d8ae600f232dc5711385058654b838f072212840b082a50811186636c82a111120e3c27e8bf288d71c84402424188d61dea03fc07f0481050e03f8142801f01fc007405180fe0142238c07f08e100fe03f803e8b6b01fc37a450780fe141a2c3c07f11f915b603f88f08a5b01fc60f40af80fe02ba27bc07f1521137e03f852c830301fc0c0446180fe2e4a0c4c07f0311110e03f8a8c887f01fc62543c180fe0f0221ec07f143d0d9e03f8366886301fc62b440980fe24da202c07f0e89100e03f8408880301fc39543ff80fe1d221f7c07f0df50fb603f8742878b01fc37b41d780fe075a1b2c07f11010c0e0da822485f70dcc67942d983560dca148c2b30d5109b604b880483f30e845bc41698ada268a085c63b0606158a083c06b0875021627b851c8107222413e407f9132126444c87a1052219641e28401113201fc24d888680ff0a4432c840508060ffc042808300fe110c21f8107106e0bec5e6836502d2213c0fc88af05220fb440e87e3066a018c083810b0cb60f140f785a11276093c146822912720b6429b8bc90aaa0f341f784df0a3507e614883ed103a0f14455861900060d4c1364169820e20dc14886590cb60f140fc84310fc605a444d87ea88630a4432c8443087e0d962c28c5c82d3196c14883ed103a05a440041f988ae06ac00b4107820e0a441f6881d03f225d217dc83f052107e614883ed103a20040f081f30e69042e085829107da207432c83c5087a22bc336848108d216d40fc87e3114a162c1b2410b950a120c14883ed103a196c085811188aa005a085c11102160bea148c5870cb62264202840307fe0214041807f0922126424d8461110e0f8c275845510ae0fec64b842f0862146c29286210c5613ec148485789d62264202840307fe0214041807f0922126442b846090b70f8c1f9485787c61e0e22a83f283f307e442b45878b0e22643c187a08f9707bc5924783913214ac1f18593012219cc14d878309321f0e27d809b0c62115c1fd478387c622643c18103013618c41fd849908ad196e44c84990db2196c42788990936221c1e288ab115e1864001835106a6167440e880112821f0a32dc8990932126c443865b078a11cc3f5465b8cb2101403f808501060ffc201865b08c20f8c32e88370f962cba1b2c52906c9100645584f9080222ba3e5c40508060ffc042808300fe195c32d87cb115d215e0f28734907f15f4294865906c920c622d889a8fd710f445746038a3e02d428d43c5878a2e843f58603104b1a1456548098cda13e45f047eb878a2e845c188008c070f1426886028f9f115431547cb89f211823d5c4f9165d1e86248889c8c07132c30146fd89320aca373c09b10fe15e4314439f8352149202dc39f00b500161c680048dcb0e3437e416b866e05aa2b6c32d0ad91b8e19589468ab71b6c2ad46cf811a1b3a326c59f1621148e370864c8a13142437341ad8a1206b226dc50909b5136628484d88a0b142428245038a12140a26ec50909b9005e29180168a3b147400b45218a42005a28fc51f002d146e28d80168a4b149400b41a7834e005a0d5c1ab002d06460c88016832b065400b4197832e005a279c4f3002d133626680168997132c00b41a98352005a22dc45b002d115e22b801688ab115400b45138a26005a287c50f002d13ee27d80168a2f145c00b45158a2a005a27ec4fd002d13de27b801689eb13d400b44f989f2005a288c511002d1146228801689a7134c00b44d189a2005a36cc6d9002d06760ce80168343068400b44d589aa005a36fc6e5002d1b7636f80168dab1b5400b44738dba005a0d1c1a3002d0ace371801680930acc0d186db11a2156c3478c6f0c8a067c4d385ff009211ca3adc43518511d4e2b98a248c9b1b4c36f8dba8c5b177c28c4619812e2262301c0150026002c39a45f38dc2159e161895c888315bc1f183d2827707ac3014139827604e417743ed91320fb424c801687db159c29488a5088222bc2c383ed1001161e443849b113111062b386330882110c0ea86b08acf07542b388a50afa0d922b3c5870fc6110c21f81d506ca159c2c18201110e17cc15c88008be7018c4a588008b0f07542c2836487db1b642eb84550b3a18ac4d7888910ca13f429143c5893222621b2c43f0886157a132c5d10f51) (ReplayFast.packedGroup 6 0x41c2e0840307da161c39181410362080c1288285060d036606c83c90c7207420a0c6ef09be072416881b2820f1cc45d786990c66150c0e883c70b0d019624888bc805309c4014841108362e5c3b280710b961cba014c065137e041c0a0802919b21a4c096887b00d601c445889a6805309c403a8157025604a43b28035100600a413e8255085a02e404d410780ca066c6534065828a1cb4032843519b21294251815111d6041c0a94151828a1cb41c6815109ad01960a2872d071a01945f5843b106e0d0c13384d680cb0e3419d8145068609ac0324145825a051466c406580ca23ec1c684d6828b09c409581450ec920de1388a4104fa09d4038825b0eca329466c47cb92a62e6c55387648e9302441f344cf917a133c331c4990db9133e41284ce8b5711540ce8524899f198c2678b3e88430d6457e43cb8d2a0f2c3a4885e87971ebc40887cb0b5607140e781cb03a61fcc15a83c10af616244cb889687830d5434d86370c6619ec33e82ef0a861a7c46680d108420f041e547cb86aa220c3d785bf0b821f2c44187af08791d2646d88830f5e1d2421e87e38b8216fc1aa87cb95262a0403f474991b61ebc2d581cb0f961d2444b47cb86aa162434d86370c6619ec33e82ef0a8603441e04749839e1fcc46d88110572168c44187af00c61c3c423832f049e26dc0e2843d11a91c3e1a785f195c622f22d5c3550e1d0cee138885f087601ac1b688d106de22a426b833b025604b43b2880319b1135e138885f02a621ec2f8882d0e92336426b85aa8e93142c2d5c8db029a22f22d4c5ab0b521852158c6df1805092e55e81050d9e22b2012c1ef066a002402b8967138e092c15882288047009401182f28d870cd43e546bd89561d9235dcca710211a1e29180c88cc72e0c408442987f610a41fc462f86a61f1c6dc88048c3f08ac6a2873513ba22f230cc5bd0c32023c45d4619808e208445e86950c3201260248c948c33011c4108adf107518562c18c2c8b9b134c43445ad8a9e10a4310453f8d9a1a1c30a451388b618a2278c4f50cb511b626584d110d10f7e16a899a8627147c2158016808f011c40241ab871213f4365416f832e06ac454889b0749044e4a8877a808f011c429833304b9020e23587c6808f020c45e804703ea000a023c083117a360c45d804705ae29dc17b8db50f8e0d4c5168aaf0966045428f40cb89961a92041c0470d1e196c04186cb0d0e1b34337866d0bd222cc41d86590c3e1f9c10485850b02159445b83df1226167444540838d1e032c023865b06b20e1444f837107022224429883b01061f1c1a981130fce079c1c882d702fa061422d833500ba148417f8245029213241a5411386a630cc0be818508b6245c2788520819716b445d4083870a222444f838304e236d404181f30ef603060cc85cc810709c45af833b12b211b2023c08302de144c34782d7018213d40b987c5113e11b43e38313008e032c089861910a5144e2718083008e032c317811390a60b5c1ac83470d1e22f41af883b0226000a0b7c04710a6020c16b816f0a260d641a383430d1e1d0c12a88bd0136219c054853f000518be20488bc8a27032c02388530182144c23587c706a6287229fc1f51071102632b8a968183032c023885301060b5c06084090d1e05f41a587c504aa0d644ac8c330f8d1026041804710a60b5c060868f06961f1412b8359113e11b420445039112189a236cbe911d9102661b87c68183214c27188bd0182090637c80028183214c32b8a9706be0ca441d404781060b5c02380cb01820d1c34984090a0a05bc12044098106032c060834304aa0904140c1970356026a120c3331805032e45d840909462dc2060c083008e22f41b5883b0cc60d642718a971179020e06083130196090444f8082818312b420484e3117a030433c8657196903060ba84ad0a0a11b4060809b0502214c00188bc881322ec34487e2850322a40d583a8818312b40ba80c1050229da060c149018211ac09a428185ae09541a28689117611b40f981e103ce1dec09587c70fce22f445b84e30f3221ac32b8a970b6a254442940cb82ea0b5c34780cb0626090444f828086271b1418940cb81961b6c42940cb82ea0b5c34786bf068a095404d825b03c207cc3bd84ad12e61aec065812b08da102445d862f0e9214fc281849d139e222a204c7c7013a107c45b879910d61b64534840910750c4e34782d7068e11b454786bd0d86020c0f9877b0196031c18940838d1e0b5c1a384ad02ea0d1412d886904aa026c03787a101050c4e2f488b70d1e079c3f38313107616044ed43138d1e0b5c0de8c6b0626194a204c4c106a630dc6108a930e620d6c2044241895a1a3c16b8241068a114c4364241895a1a3c3f182d702e60d641b88853048218643e347e391761a8c69285d110d118661a98c370c321e843f1424185ae04ac120446d9b721bac060846c903b11ac40247498d061b543528d250e91200622a83fa8ffb116c00b47eb85ae0ccc4a9846512b61dea3f1c45b0c4d1f3e31f864511fe0e943fe887e809322ec1aa80490f8d1f0e27a88688f4317742e588688eb3168c3e745d38cda13e436544598d1e1162276c5b90c51109647c842488d709c416b8be90b923334120442584e205540ad812b142910162128404863f214c001804b09da000c02580910f32)) (q (ReplayFast.packedGroup 6 0x6bc456809b047e08e60bc807d165d06be02e816d834e04820afc04d016a19d4082832f193633940d38315115902d638d804c806f043c026832f0cea04144c1823b0f4e00dc426885300ae048405a8ce502da085404d8497034d02d6082832f080e1e7c3288238806f06bc01b803500ae043c19780b510b232ac2d0877d0c3a0ff205ac32f00ae2af40d780370f1a043c0af8815006a07540828529016a101c18c8651040229441ee8d26816b015c1978ce5016605b41008215049e026c2bd80b510960fd211dc04d021e057c40a81d50cea041419782e114b211a433f8201043208ec0318abd049622b405987690d8202d41ee8add0b42093c2a683fc847701341978a59043211a411cc07d14a106be1978675020a260c08781af0f4e0b845c841af85ba043c082832f00ae057c40a811903aa19d445689cd0d9d057e1978675020a260c08782d516322e42030c32f0cea04144c1810f00c2057c58c863d0ff1057e0308675020a043c197881503aa1c6c4e68cd106fe026c02e823880c30414197806105aa13a400189cd082901861978675020a1c6c4e68cd106fe026c02e8061026e0d3c599882d136e000a030c675065e041438d837f19a2026c02e89cd130601840ea823880c31edc5268c9c809b311c026405588b602e2026c449065e279402a8945076e201c224823b00aa00cc1df832711820cbc15c804d13c6077429489f10a850156224866f065e01842b585a3100e0aa402a823d03d2104c3b9405588920aa4197805510460b54539815f13ca1dca0afc0eb0499015622486ab021e215419786e302be08ec3b987c90cd225340388055035d0aa60ed82ae849b01a402a406188921aac1978061055229cc045805d049a201c3828cc10dc61dca126c44914e60174197824c85530cbc17082df0ee612f417082df0ee60b54411806107ca1124337810f10aa0cbc1c38681100e08b415481af0a29093610c873104990186224832f07f229cc18d8061011208621fcc0630892193c380808907f106be19781ae8e630adc403451582be1f22193c4490cde043c42a832f05ba0e042f58a730ebe1d340448773064e208c28a87c902be02de65580b71975145622485eb0cde0cbc1c0874d129a08ec6688959024512f666088068893043c42a88c70892208c25e88c1036621541a888070e8a231225ec10f10aa231c2a080028893112450887c88893043c42a88c70892208c25e80028893043c42a88c7069e06ce04b88b282bf0cbc22486ab0dc606cc0ee815f069e0bbc06d88b282bf08ec3378659065e0b2431d8a730702057c3a682010ee6158434783810cde0cbc2f486d1136214540c286d88a2b0d3c1ca82a1093a069c28a8123005e262211dc05700ba08ec3b946e383660b843718a730e17126c45e46e38cb2017407e832f0bd608e63678120836708e43ff810f109a0cbc11585eb112e000c2a0893f036626da193c0eb064d19a61548d0e858b1244446423b85be29ca11cc23904761d3a157c2df120a0b14539423b92d21ffa11cc10f109a08ec40d822b047224fc430878f03ba0abc44b87ff057219a444a8d3309be16f40a387c08cd309443ff4449820a2732157c243111a203427c84991115090e248888a847723a411c859f04760b54087884d065e090c07580030e9e1054108866f1879090e19782fe84770b54087884d00ba29cc001889684730cbc48d87ff045a1d3c10881db048d08b602b8cbe83bb0cbc2bd85830afa22440d989b70ffd06ce0d981eb0ffd06ce02e805702d61d3c1708a73112e1b0c40d810f109a08ac0d9822d0a4627220d9c097111505ae19782110cd216e4080837f0631043e0b581b304860cbc11d810f0e8d06ce0d981050dc506ce1578499036608e4197883711b205ac0d481230dc603f40ee8449159d06ce0b5832f0352048c01a86e301fa06cc0448239106e236415781c5128a1c2c3b58b870e9e0fd422b88028e1705ac01a80fd0fc508e61b5816b042a239c11c42af865e0abc4b288e710721c2c3bd80fd06d60c640b5823984721cc2385c70b02d520e60b5832f036a270446c883786ea25e2371c32f0dc50abe2d182ae8e1707a440242af82d608f44458837107200d415781050e1520e60b5877b03b6201241bc32f01fa0dac18c47e383d61d5a371c96f13710abe197896f11ce046211dc16b065e08ec02e8373063108fe031812082d708fc37182af02d51d1e02e8802847f1d1c10a88e7065e1f8c090805d047e200e1b983a28fc71d1c10a88e7065e040418b88d907451d1e197897b048a01741b987468ecb138c245474980ba32223a3c16b07451cc619783a2832b069c0ca809a89bf10f40e981cb09bd1cbe1c08d028e5b2d0c001472388ae026a377c4f90c720e1c2e94639834e115c00b455d888602ba26fc7e30781030634780e11832227c1c183850181135e1008a7c842714ec1098440885b08042bd85e90aba15bc3a4442596b60922201c45b08750f2622a8524858306a416043c785660b0219dc35f09dd0cae22a8620860f20141388424855f0abc47342db978e023c56983f68187030c3a342d181221542142c6df03520eaa135c35f001d09462918d828407148c4de41c9854a301a0d9c32b043225c20d8c45107ad05461aa8029902200a43e9414585b631320a0c2e5134e04bc04d41078e62) (ReplayFast.packedGroup 6 0xf9e165802707ce22cc0cd8aea87cf001445942d18412163c1008593109a082410085930ade08042c78209012215ec1f3857911ce0b4440d8027000a222a168c57911ce0ccc168860d11fd17ee2c58b7507c623022f9c19d0ff609c426684d3172e1e9a1cfc455073d0b464f689510ce2251416841e383c6009a2f0c0150016004c1dc442d8cf20d7c21686b28b8b206c2dbc913004d16c62c7857b13ba224446083e306460fa22a6c8c711aa164c44b44e583d6009a258c40d082e1362255c4ab09a212c2255cbbd09aa0c8222bc607105111260ca801688732cac01342178d1e085a1ffcb2d004d0ff65808026875b1a243f743a79ad2009a17cc68f144d0ad615e802683fb22240fe406780ce1bfc1ff42958d2a0d4c4c687b7021209c4060879a851f0e0c1a2428985121b2a146c45509d6216a143c2b31a1509b615a802684c719b427c84810c920c6a11fc28b17850836143820c846715c44d641bb8d1213545cf41b188aa06c20dcc8c3004d04362f0802680f31a14669406189c61482015c4931045009e329829504662014015880f00c21fe424c81a9004e1fdc03c87b515ca1fd419988fe80f301843fc84990caa05342d5402b8d1200ac3da823300c21fe459d85f310161f5403c87f50d4a0ccc35181bb04c61f3a03cc80501b60be2015c2330d12319411980610ff2066c086802b037201843fc819b0c3a10e408d805f00b201e40ad823f09a900ae03087f9033608cc01587f50d121c344058359074e0ea419b87d50d460a34543410d80c21fe40cd823300561fd4344870d101603c4081826d066e04343ea843916de0a3c1ac83a90d460a361508359004e1fdc2d885af1b3a15bc1f18489051a17ec536428f804e21d43fb426d80c21fe40cd83ad051e0e9c46c812306b21872015c0610ff20ccc0cd802b01d235c2119c23f00c21b7c3fc41a184be16ea030c1a11022018413641a1847e20140d0868f09220c6c40341a18a9a1ffc1fe889f047e068422b8233099a134c4028b6f092219a440342338a4a1afc28e40618466201424d849109321ffc0018807102213e4030889f0db218e2030c0610466201400188110d1e1244403866d131a0b5c24c84f90b8a0ff40ce80e91a061b441a285b714622dbc27284d3176d0ff614a8061101e1ed41a988050936126404b87ff10220e1e34786d909f2112214ac387100d08ce4028491100e126c3ff823f052a009c3fb859d08aa12ac5b783cd0baa0ff42ac885b009e018c0e287d50b0a2c0c11944ab80c2203c402849b0ffe16742488807047e171c3348811012e0d4c4c687b505ae27b425584650ead19a636c8808852b08fc3348061101e0d4c4c682950f6a0b5c57f8d528cd32014349849b012e12443ff8811100e1b6427a84498ba60a2631c889e84070d6c14440ff89321b52030c80500c2000c40886d30d122f1c3518ba30932132a030c695004e1fdc3a582030ca6167422487f501920b5c4d289ed08ca018436987d50eae204414a835f09262dbc403851909c211a407f8cef0c822aa2224c4490ca5080e32985350d2a1d2c6d888050b3a07ec24888070406106c20887f515fe018425584da816702cc00b4303866a018c18142e189aa0b8232ac7f501d2195208cc98f0231195600687f48ca715343ff463d80ba10ea30ec7d5019e03a43fa82f91016009c3fb88050922126c40387ff16062ada17cc02714de1fda11fc499100905d60ba86f483730cdc11f402b81d2066c1998951197a046417c802b03721d5a2dac8b10ca5165e2918c228a9b126c40240218cf619f41f6401b8036008411942d385a62f8a2a1c2a1046914f632e85851259118e1698462892f1a244ea44778d120acc35243158dbe065e1d381970749009e402802709320c520cbc19710fd0c5e43f83a8804f2014013880b062e126c3ff84770892203a23bc7f9062e201424d87ff06a2025c408849909221b64403810509f235d437743f98bee26c2013c31707f21fe42c581cf0ef2125c013853d080d009e18b83f90ff2162c0e78541091e000c3da8811004e294c23b82f2804f19bc16e83170fca27a439785231746332435485f7004e28c224bc31707f21fe42c581cf0a820fac4028697170e125c0018c77146a20443f286d5046d14f617387e5166614562918a7a89d31a3c18c44bd8db2165a224c5231675108e1978a350a7a0864209887d0eaa324a203c2ed18ee2acc16682cf0046108a1fcc7d5006e0e1e2488804862f0c5c402437f843e14ec2758440864f0e040de431d88aa146a109c53904250c6e36c85d282c32abc2da8bdb02c10c5e3fa8499062d0c6636c89da862f0b5419484910936201c01b87ff0477101c51d823b02d90c56248849b100e19543ff43038b42093a17bc6df05020eaa049c0930b7502d62d180b485c31b5435242af8572278a154c3e509110936126897482db0c5c14c809b0c6205b2126c40b14be0e2a11ec32905aa2c3211dc3290202025416a837f06320c7451a830305ed08e63e588108143086451a803708fa0cbc53983870c9e0c6437880a0842b23e43e341af892200da05ac0631001018636e89bc809b12444104037816a06bc026817d006e01845e541af816a0134082832f0242326c031805d1a5e28ec10a82190472026a0afc0b5009a19d4082832f02be34bc51d82150432))) (q (q (ReplayFast.packedGroup 6 0x9a0edc1db004d07860f0802683ef07dc01342b7856e009a14ac2b9004d09ce15d80268217245c2a480f116e6042a101c001122e080c1ae834c84ab06a411cc8a3004d075e0eb83c083eb1bf42b341e98662062449341e78b7a07664dd8026839b154c013418983ce009a035c06b004d04661ac863d02310586372802682a30954013409981c6026200dc2cb03aa28dc104801b14dd04861398026823b07a4013411b905e00dc3ed40a58d2a05443c9409f8f32009c23587c70db222f40b08aae8107020c01340798dd6009a027c9510fbd013619982388093062404f80a50469011648e80268003000431d853c8003012400080790a2e138c0278581008a046c104865d061603c4026853d0c661ac446a8121039a217c199895b071604720e6c0490cba138c29e86330d62000428b8511009e046c49487d3004e03a4653404d8092000403c8511009a13cc271804f0b02197429e86330d620fdc46d4121917a22dc1af87eb10a501e6333804c809f00040e6804c8093000402681cd0002013432e804f009201142c0835f10b201e430f885c80f32f1c03c86a08093012408d8001009a199c27d80270bae1bac44489bb0715013e08d8333000206a41048585008a0d641d582a1046a013c09080f11245046e08d81d9102a07d400081a9023601340228359052a20b427c85d30a3e005c345868d08562dea14ac04d0cba14f43338633126107d600086de83b3046c000804d008a0d7c41681cd89f2199a0c0c2cb1232245a0a4c2cb039a071c176411b85960004026847d0412161432e8301008a16045e98359191a14f433386330a62138c27c84fb039a1ac446a811b10be06a436f831682370e341a8834f0f261d2c5418db08147231442a87250d120acc351404d800208242c2865d06020fbc0518c35009a0604022858106b2209c448885908aa33ec36c892305ae1a3c01380f10f8a0d1412a81950892149427e81490c62046a0c0c181009a028c0008491008e214c36c804506be22f20c0c04d07de060410485850cba205440b81d9008a0d7c410882d0a7a0a54283404d81460fbc25a804c81470fbc41180a30002161447181f50dbe1b6442a835f118d07d62c282090002238c1ac84b510aa0d7c463852f004e07d453b85d71376330a297c5850a7e13f425fc889004d12d62c2800111c60d6423fc33306290fbe0c0808907de1e74013886f0002082432e8afd0a7a0d6429881cd06a221540d486df1239073616582ed1206073432a440188aa167431543ef8a7a14a41f784b5080222da1f7c0010412161432e86df0db233ac29e85650c6611fc358885f07de22f225ac65d0b0a082461a8001004e175c200888b08aa16741fd85430c551006013865d0b0a2bf41ac853d0596082461a800115560fbc1d881a912390fbe1da83510a0d0ec60a687bb0b5621320c0c181063f0c7c46242b183520ccc118c2b1004d07664118c351035060600080f98dba181a051c5811181014602388208037073c00d80508093160446a40018932160445b84990002214c3f5853d0c66197459c866709c61ac410485851246124c31d849d0aca0f8439e87130eba02f424c8821117a0bbc01389ef009101162c288e28003161447182090b0a19742b282090b0a248c24e849307c21cf4389835d01f20004022835b07de16140e480a3054a060424e84930412161400e8231093214f42c0852f03b214342718667116507661f087390e3a0ec425981d9080212fc45b859511750766259849f096a07621fbc68907ee1a9a0ecc02703b20a4c2cb8db111a5165e2cb88ba8a87013c2a1466990e204d2169c01b05a6037a216c42d004d197e37c80268cab0b4c379465394ba009a30fc6791262199a30ec6e10c0f360c013425b84b6009a2eec3e30ade0f4c33982010bd22d8a0dbc36b036d176e36980270bb624d21d2c37307491746279851e8b5b174401344ef88aa13ac2b941318d1e0d1c0988871013601a463444b98bba009a229c5d50b590d86229802686771b6427c865a83e707cc013417f8cf2197c1b084ee82c312e450486790cae0d7c19d8a1b0d660e44202865f02fe02940b0856c8bcb1794013425184a2009a2d8caa7004d05862df85c10cae0d4c0b042eb85d6009a2cac689169102b605680268a9b175c013453b9242009a224c4550891144e2ed80268a07140c01343f18b3e0fc2220c3230a26227a0f5c5a103d6265a216c14d125626fc2de88fb01f50fa615a862a845f132c6b041e5845e08ac0f28d44857b07d4013422f84120804117861f03cb12440f2422f83ca08bc24986de845f08bc2bd81e5004e0af42eb862b09261152117c209012208042bd8719045e079423e858f07ca225c1f484930bd210b442686df18a6009a216c6790cba267a0c3c187004d0f9e26684aa845f15ec0f2822f137a0c7e24888ba8623128c00b422f84120244100857b0e32079411788db09261b7c248831e845f082410081e50dc2124430f41e58b1e15ec104820105a202441178145118a26f42918606828b02442b7859307a6225434489cb069200e41d68523103605140f242d18b1615ec5ba88c10bf615bc22083e90ed2165429d85790ed6040c02c8311013508be10082090b1e162c2d8854d0cba08bc2bd82d1085a1cac50d42d1841202442bd82d110aa0f9c303c5b71045) (ReplayFast.packedGroup 6 0x13bc1d44265846e12640a487b708fe007411b84990b160ad413285bd06421f4c32b82e90dbe0d6435985e90806189a190c2b50dbe0c8c11988310c4d0ba606587d1003a19e43e983710465099606587d1003a1a6461f867907861f4c39b87c0846f05243db82358f7606dc00e80030fa60b5c24c868f0cce0c8c2b886d90cb6169c27a8361064108ce36c832313b61e54366868d064213f425c81f588a2140a0dbc01d0ca9052606587d1003a05242c5858f0f9a1f04018854d03ea08cc3dd8677012e2b843e984550db21e420a4c01d0292024402581b7038a15342a842338a9a007402580cb0fa200c40fa87bb012e12643e986d9046507d606587d10062153400e838d056a166c3e98bdd035203ea0dbc0cb0fa206dc01882ec836f007416587b9146a18dc06587d100622b8412a87bb012e1f4c36c8236829308ac06587d10f9a21e401882ed05e631dc23c8148806300c43cb414981961f4431b82e90d39032e06587b902921a043dd414981961ee400e81490fa60e04300414982921edc0b7c6890a461cb20a4c01d01961ee451a81490652256c492414981961ee40a481b70f75052606587b90006243c3e940cb8292150406587d3000618743dd40cb803a1a2406541498f9a05241158301003a28643e487b10e7d052600e87b302920bac3e6414982921ecc2bb87b7071a00742a080030fa615c4132849109361f240b787c08317148c289896c82df14e403183e30f1210a419041498f6607d43dd410b88d2275207fc6950d4a03fc35140c5818a1bb207fc4cb0b5a12aa065c6d30cb631cc3518d2509460f6200ec01d02161f442bb82510f6d00760a487bb02161f4400e87b904a205ba00ec1490f761ecc065810b0fa21ef43b880ff15fa245c31b801d05460a942ed83570c0e1f4c38483670db900761048585003a08d448b8af10e2e15241c98a0502ba12640c540ff800217a40a487bb02161f44344835906be1f4c07f86c90c8a247c1a286a50d46349425485b30641032e24c80ca86db0a543ac40cb82921eec08587d1012e1f4c36a808f02161f4434485e50b5a032c19042898daa03220d5c66f0355042e0a487bb0512042c1a8869f0d3618dc23a82ee82171264085416f82de1eda085c10b1b2905be194824102de1f4a085c7b702921eec1b6807d02161ee419487ab1802025c3e9410b8292042c3dd436d82921eec23e87b704761ee4085c36d021615dc3d9436d89c613e460287d2821700042f485850cb2042c1ac835f162a1f4a11dc2d5065200dc11d428982921eec24887c906da025c3e9866d093213e424d87c10d1e1b64144436d89361f0424887c9093216f40a487bb06a21edc16b857706da1f3415e865f00f20bf419480e30eda14dc12b81d90f0e070a1b6c54100060e1c3e9416f87021a3c3db83290f8a29a42b381ed07be19a20a4c1490f6e0ccc0b742798dbe0e7a0b7c2790c3a1f440b78679125608c60d4823084f316f40a487b7019a0ad413c80e303b21db213cc1490f6e033417f81e112a21db20b7c7d3093205243db833308e605bc47f4149829218743e8827902c105260a4823904f312640d441498c3a1f443d986590f72286410487bd0ee200c40a441938b421d6c3be84db11622b4a0bac29d032904d624384830ca219242338175068e0dbc282403180620d5400287c680630d540d488e7032605441b68343006204d417289d1068a05d431f849315b21f22018c8e702a20db41a181a906aa0ad425686930266156c2b38417014a19e43e3892b0b7a09e401882748beb08e416e85f48a5b1a744fc869f0cf614b4176459b8096166a014c02910bd1ab622886ac8bbf0e3416582f4887f10fc67b80208b9704b406082710b96105a1d7c1f70ef508361068560817f07542be8351191614a46cf8a0d12fa0bcc17685c1075e008c16680bf08e2137c06f42bb8bbe13444ca414b85ae0df421c814b025212fc15d46b988d600343d382d705f91aa615e810d0aad1a9e24c877a813307844a240278132009a098c131004d0fc61f8802683d707ac01345f38be6009a0fec1fd004d08b61168026855f0abc01341bb8376009a0b7c16f004d1a863d080268183030401342418482009a22cc459004d173e2e7802684cb09940134697937e009a12ec25d004d0bf617e8026819b0334013417382e6009a184c309004d04ee09d80268d0b1dfc013468192c2009a33fc9af004d19f63d480268ccf1d840134005800a009a32ac721004d19363d1802682b30564013463d8e0a009a30fc715004d179e381802681ef03dc01345e38c9a009a153c2a7004d0df61be8026828f051c01342838506009a043c087004d175e63480268213042401345cb8bce009a2cbcb97004d160635c802684e309c401342938526009a12cc259004d159e54780268acb26cc01345539712009a2a1c973004d14fe5a980268a7b2cdc01340fb81f6009a297caa5004d145e54a80268a23290401344fb947e009a25ac9e7004d11ae4d4802687ef26dc01343ef933a009a1e0c94b004d01a6034802684df09bc013425384a6009a133c267004d0afe15f8026855b0ab401342ab8556009a038c071004d095e12b802684f709ec013427784ee009a13cc279004d01d603a802680df01bc013434d8bc6009a13ac275004d09f613e8026857723bc01342b98b96)) (q (ReplayFast.packedGroup 6 0x6d450583330b1e224432b8585092623042fd82d10ade273c064820110820b5c12e813500b603c4081830510fe2e520dac0230b1606d44698679007221641158b35003a10b46a241b58b1600e442c8585036a21040f28493118217ec2b78a7d01e204d20dac58b0072216437082dd06d60b6a0d9c075003905160fe801c821719e427340398072008c1c684910e69031607c88948073008c2c5838d046e008c01c829f018a16141af81e50b1e15ec0858c5104d1042e04886570bb903162c5838d0af6230439a81b30e56062c46240398046162c2bd803911820314462872b036503162c2858b00722304048858f111a28d42bd834903f61a244de83d10a46232c41189d5018a102a01cc585146a162c2c7838d0af60b3c34a82d30d1205141a489cb036a00e44a288cb02150b4e11b8022859f008c2c5838d046e008c2c280910b1e0e342bd8735012e0b3c44a83510b890b3e51a83e306fe273c3bb83bb08ce2144421429f8046162c2c2858f071a08ac41a883d108219ac3d888450e6a025c1a9827e84d3195440d425f9036097c41a82cb11162aac24c8265833a007212fc269111a124c12a4253825a0072126c3d1074d092e0ca88de846f000c42c423595de20ea119c1a911ed086e2368491043508be1e18c76816b0054005801317320ee405a421d899613445bc421b899613445d6415f812e008c36c8c5b091e00742d5815f03fa0fe442242038876011207bc2d705c60b9407b879b04061dec10e8023045e086c37d87a684370b9417180f7043a008c101822f05ae1e6c3bd819d833a086a117c40d0832105c09b87df095611dc0fc421d85c60b9407b82030ef60ee4248877309f22a1210dc38d029a1a5c07d420385ca0b8c07b86a683fb04dc1f341eb902a353442e40f780e2039c07b815b02a612a419f82d70896075609081fc831b000c0a7cb2710b904862dc811d024103de4ac80f7029d01ce039881e829f066c0ce8c2b031a053c03885d683470d34434414f83aa06340cc895905ae19142ff82170346053c25181de834707542e58959031a068c16b800b00e6077e0a881fc83ab000c01141c783aa2ec207bc07101ed06ee42c835111a5068e4ac825f0346192c32782b90b7503de08e80f6834717e44ac40c985aa1d9c33a80c882e3115425e416989e2008a0afc4d50b55042640c84d109962ee43a886a28193087412540a5833a0072032c825020e08bc352404d869e0072011c8bd09320134416802300ca1fcc06488bd014a236c165894316ee0074541819d02d21aea064c0c902122352064c0a50192236a084c8bd009a20b4084801d01b601943f98a6f0045042605284cf11b50296026882d00ca1fcc052802315be235445e8ae3003a126c084889680cb0134416806511b60294011815f0be200720afc04d105a008c03288db014a240c06782cb14f2057c46a81d5033a22f424d8897052a2d6c03183c082bf068c53c8023009a20b403288db079600740ce80a500c6168c16581d505da240c0e280cf052a109206fc3d10f19034e0ef898480cb29e45d280650582217a032c4cf003a008c026870f105900c62b78030804729e401187f3108e01940af40298436094c57b40238052034c026882d071a007444187af099e236c3c9817111aa073c63d858b18ee322c17982ed0a8a008c16682cf0b8211c406f4171803a068c084c109117a124413886bd118d00a6069802882d3013441680cf0d120bc45a48a6a82c7162c52940d3908e013441680d311b6148c0b188d5039e05a442f848f1179058e42380d311b60134343882c81a706ec069885f009a20b41aa869d0cee05c411c40d3809a20b41aa83cb11aa075406982a3071e06ec558869d038a18cc0658585047d034e026882d06aa34dc44187af088e0d945498443078a0e440b180d30a5a06ee26288bc81a7131c213404d809a0934423404d838e06ec46d804d10be10543f980d30f5e22f41a98d37125218dc33d86550cba080a0e3c01d01d201e406941bb81a60b5c2328595057a01e40868bc50a6e0e2a0dbc1bb0039034e06981a38e16225a069c0d3009a217a0a5c1a30039034e06988d4820f13442ec40d3917a1054126892f108e1fcc1f5858b11061ebc0db88db14f2052c00e8353098a24a4549869f01b218d408385c10922034c01088c708f61cec1df83e1170a0a320a5c0e9033a1aec26984cd19b20ae40a541b7917a062e34485130cc61a8a0b8c4b511cd05861c68337127a1f5a099c6df05020112098ca090cf21acc20484a10809031e16e868f0cde12d42b38347064e04c40638170825f161432c890318b608240e382d280df0b941a2834702a204cc097809b0a8616e4037827c82931a0c0c540cb8a9a182200ec01d0f8d018613681ea806314e40318213139e229a00ec0cb0fa2007403087b30ad605243dd81610f6e00c404b84990fa61b6414a84410465058611a8149803a05243e9857106461b6c17c41498932032c3e880610f660b0c00e814906621edc0b08399050215e40a8829e8293032c3e880610f660b0c00e856b0292195c33c85e90af21acc1ac82f682931b7c314845b08760c52030c1490f6e01840db87cc80c308dc0a487b70932099425982e90352032c3e886df056a0d6445c87b90cba2bd421d87d308b6018454b42e9856a1b7c00e849b0f82) (ReplayFast.packedGroup 6 0x9401183810cde1b64594868f0d9613d443484d302b101ce13888f9070209c40398d6d075d01ce1c082711a0210e422c8d6d10d21dec1a6807301621442033c01f011614ac0338091004a008c2b8854d0196027c33881e3120e251204fc09f03ee078c3bd861f0a3219f4434409f8a56169468381a2811b0a2445d408b938a0094011801f00ce17f419d83e480cf0094026c68f004500be0a8828e803f00bc3f38d45116e0094011804d003a022c41080510da61b6445d802500461a3c2608353030a21ac69b8c3706b21f14092813d027e007c5498c8b19ee019a045c86b0f32073c1a7843d1176101c24e80f8809b00bc3f388b7004a008c4358799071a04dc0268667018209c4045877b039e00640468c9508de31ca046c2f3061a0bb2026c02f0fce22dc0128023009a022e02886d90da6208407480c104e2027c3bd889f070a014c03881f30a760a0c67f404d804a008c0e78b8f017e22ec06082710da631cc3bd861908de0e041ff402f916e022c2be8529009a0a54017833510420234138877b11f2015c08e8071028e30e401d408d90d61e6400e84df04a222ea017c38d0afa0094011804d01420a542948659005e076c157888b04e21a3c12b82e301de22cc33680a9011a083c1c185ff017503be171868f0a5219643328615040217a412281c300ba190444f80bb8382085a054c02500461a3c0ed82950cda02a42f4856104020914123805d0c26026c44f8d728153095c01280230152017405d40a9852a076c1278009003a02a407780470c2e0762054c025004619b414a824b0d1e02ec05486d10d8e0d643698c37117502a609184ff01521a8413b40bb8cda026c2808216805f0a543bd8057023a08b412282af0ad2080426482291116023404a829b0532199445982631ade1a8413b8071005e06b409140a1852a14a4197803701421dec02b811d048a0abc10086b711150286337832f03b60b7c108890502ee16e2026c57d004a008c02685eb107501360268821066a04c2026c025004602840e280c1009a316a050c025004621ac3cc868f0182007426f834f1176003c289835900dd022e45b80250046022c41d80a1066a208409c80bb02f904e645b80a1066a20840128023011620ec1c682950ad61ca40be81490ef6325402b811d1206092405e84d6814305c402b80a1004a008c045883b017604e40bec025004621ac3cc838d029222ec64a800f18b60d64321843f09d105c60128023011620ec1c682950ad6093c1f781c51042052464a8c5a82732084098c18916490286342877a811715c419782190142104c045805d0aca18f43bd409f84e2207434782d71ada2b4c1a3877b09b204a41414025800605c4012803986a218bc4104025826215ec35580390fce0094435879904d620ec197813906b2027c22b41398d5600e43f3879910d615ec012826b10760cbc0b5838f0542259c3bd80fd013e1e2a012c82100a20cd40f78139004a259c30d8608827320840f786c300a21dec29b89ed16ca186c181413182e21a54355886b0f320e34098883b06be003c0288509010504c62a081710cf2195c43587990d3605fc2de869d096604e409882dd06b20d8c0ac801d0982020c27b87e70ada0fc404e889282b30b7413883ff11f2340c1e7815910d104e609c88210652197a09cc171072a05f433c869d096606740b88657071e0e5433c869d10d605fc34d83010a821e6427b8a930272110c3f384050c760b3438f820d08450676183801c8127096c0494171874222ea04fc3f700c60772041c0510db2008c07c88bb0cf2208404f85bd0d361a641a984b30105027e41082d700a21b6401180f9117621ac00182fd0482194c317832901c620ec3bd86f7013d056e36c868f080206ac25f41558db2008a09ac4f9004500fe01f8499033a2b9400e40d5871a19e409a403f8d2a0b2c3d2887710b208dc0dd84990046055400782ef18b60d641ae835b01b6035467a83c5054a13a41ca803f03910556347858516ea0c640b882bf113d02ae34782570ace076413d80ab113d042e0ad801c81e3055400e408589e6005a02dc3250dbe22e416c8314807b0ccc2d8403980b616142c780390af600f44268c2b00db08ac0428b58807b016c2c780f100da00f440d86df0a9a0ad4200403d8af6008c2c7858500b603c4036803d0dbe03e40858895056a153400286230af20a02085c6df08aa15341f4403d9042222c22a86df007a042c00e8279099a1732085c0f911761b7c22a84ef06aa149407c89f7117501b602d806d0932245445d40c989262312036c0f100b616142c7857b00da016c2c2858f004615ec0da881b0192042c2468204821728d40488657083a0ecc2f4848d1046042c66584e3091607dc3cd410b946a02441d985e9083a19e432b892b0b7a156466583d10eca0eda064c0910456042c24988230ade1c4406441b5804619e401c813595ce10b400e410b89260812064c09104560f4c03b82b50a9a09d2036c023012208ac410888b0192042c41d8493116615bc1f185930d6a1c4403b81bf06b201b43a18344821716641bf85e9021622ca064c22b019220ec09a80910cce1384434413580462cd40ff801c81e3161432a805a81930c04249866b1165016e2c585850b1e00e4115889110b2016c36f8d450dce1244460405b804600e42c588590456)))) (q (q (q (ReplayFast.packedGroup 6 0x2e340008b98831310d407c8aed0946129c2548188831b16f4259818c8313183c30687c502ea005a02dc18900b6075c2a6860f0c2216bc306860b086a011c001810d032a126c00b84a3156a2b6a0ebc1890b5e183421a8b79094612940eb8046831b2c9c07741898c22182c2f485bd096603e40c6829b0af204340c48b2703b50636308860b032a06340ee81898312091a0eec2b10c1e16bc30685e9086a005c2518b8d17322de4000824101dd076e3f8800110890636158854d0b7a12cc07c81db044e063407741db832a183c306843501f2062417f80e906222bb2096c12f025a026a0bcc56b017e008c0ad850f02f213b20ebc491133221520eac0b1023a05aa0e4c6df008e12cc07c85bd164e35020e1c0bf0c8e02f405d85e10765070647383a8837f0ad431140ed84ae03b40d141b981f221720c5c06b02ad042642e8943021103ce275832a80db06b40c5885d01e6055433c88490f0a06e403688590b16073c1798c770d3a11e40f8406d8096019c0368b1a8377055c133834283732b9c03340f3831621740dc80f3037e06ec42c804b035a070433c869d098a019a0e0c0bf01de008c0ad8169029204d4310845508b611441f2809b16f20a643b741bf83162174615806709360ec2079c1b90316217417386471856019c0f581c1076202941f5858f0bda216402581bf0a9e03cc0678433021507060c5806703722174424878501b606fc0a18858837f311430441bb90921e140a141b98b7a06e42a688588373162c0e78ab28317062c03341b58922147c09a8854835b126403341ab81a2056a0d1c257012e094c1a5419f82561e9a06ec12b06f9006600c80dd01560bca05cc06b017103b632381c281cb03b407287a6833b039c07087a683370d54645843d02862a040e581d6830b147c3018185013506661b0809a83270ae42814191821a056a0c7c4c5156104de09b84da82a704dc26e401d82a600720abc157003906160c8801c82ff135400e417d89a600720bbc4cd003905ce0c7801c80d701ac00e407180e20072073c0e7003903b6076801c82e3067c00e416f833200720b6c19b00390386070801c81cb039400e40e981d20072094c1290039049e093801c825704ac00e40818d560202011c6c7004505ae365802282b71b2401141598d9a008a0a4c4fd0045051e2398022827f15d4011413d8c0a008a09cc383004504c61c28022825f0dec011412d86f2008a092c3890045048e1b88022823b0ddc011410d8bfe008a07bc5f7004503be191802281af1b1401140d18702008a063c6db004503063698022817f15c401140bd8d1a008a05dc68b004502de3368022816319bc01140af8d06008a055c5f30f2d02a61da8506814f0c3c0b640a18ff61e5a04fc47d04750276295822081271a44049402983c600a204bc2e302e502362cf816a81070a542f3407b865a20da03ac56f139d01ce04b801e80cf007c42940438d4a1a8c2d6821a808300b462d402f89ea008a016c041069e0074017806b033209c4344850b0086104427d85970372106400180e70046019c0164043869e0074017819900d601042858689071a010c0394067804a1352021c34f003a0104344802505c100be020834f003a03dc0178043087100be1a7801d01ee0104344838d00ce04b4094809b005e01ce0118c7103f1019e1a7801d01ee01044c08043913e05bc0114041869e00741a8827112aa03dc020804300e601d403382a680eb09c409581290fbe026c0388151024101ce138895500d6017428b8199056e054c05c812d08562ef2021c041069e00741a882e70086019e01281fc808703dc13889550b92145c1538bbd025201d40ef809a80830d3c00e80f706a209c417384110836096c1be859702521f7c03881d48073035c0688586806f01040218a7d0f0100b607b802f0a2e026c44f8976804b126400fc02d003e0b5c01280230a9a0af403c80ab01c611943bd402d805a208401b883b003e00940118515117600e43f380670a9a0a541388309028e1dea033c821006e20ec45d80390fce139400f402d8f3221ac033802d006e20ec410801d030a01cc3f3834f003e318403d8c2118b60a841ad81c50106160c2b6888b0a9a178c04e806310660f04045c4c904ed020e01b883b005a208400e834f18b6071448180d701a201ec1ac8c610f3221ac033818500e61f9c01280230d1e196400f85410dd214c410585610bd2020c45d810d0b2a064c4e2408386b21f9c0168185006e20ec00f802500461e6426084310d3e029c2de850d07e225aa039cafd06ba0d6c057403780ce007c0128023006e0e0406382dd0d1e01ca01bc025004619bc033801f05ba0e042f588930e360cbc01b80890e9a1dec24a80b7111500b600f802500461a3c041802d107619bc1c0859f0db22ca40d586cb0b7213d43568868805b020c033801f004a008c18084e50b3e1b642a682950bc60db433f86ad07ae002401682290491020e041801f004a008c3f3808b1076023401cc067003e21ac3cc803915fa316c675890306ba0d6c05e8cf50aba04ba045c7e7004a008c00f809f011622ea04fc3810cde1a3c36a82bb1362174c36582610f85022e0128023070219bc03380830d1e196400f886b0f3200e418d86d911662ca436584f510d2107c2ea808b003a2a4c223836507da16a40ad888a8117) (ReplayFast.packedGroup 6 0x3fc3f840538016029405a806701f20554415815f08aa149400b81450292014a0afc0e901f200340af81c505fe0ca40c8884482bf03e444a8b87031103fe0578ba501fd02d6006800b021200b40e780f9117601b40af889480db073c2c5822e8017019c052806d0346055422a80170a4a0524017817d001602d407b8502834701b405cc49b0fc101b603680a502aa068c22a8525002e002c0a484bf0a06043431880b90135068e0d180e903c2071417f8329041e00340c888350afe06220c8c20d02aa0b5c0c481910a66116c15f862883c3068c00681e1041f16f40aa82d703120644299845b057e18aa0f0ca0d031303bc05f815505ae07cc026818b0356199c0c8822302d20d840c441a3801a083c0d1815502c6206c4098b8703c1058e01682ed05e6058c23c89f8841f068c2c5820d06020554020881b0786081c2a380bf009a062c09c85270392088c15441e181de06ae02681aa8347073c6cc4199809a062a0c8c1f30422026a0c6c21101be083c085406d8fb60294036881501d2019c0aa8b1b08aa06342928017105e002c0a4820d0a05063619480b1047a07b417f80fd0e0d01b60aa806d07d60ec4033406d801a02943ed884d00ce073c34a814d170e02840364131853a04c404d4139809a04e40c84157818e097201fc32d050900f615684bf003f0524224400d801a209c01e88d3003e275c45b401f807e009400f4121803a0d1c21b807111621362034c2530252136404d81510a7900fe42c801f116e00fc01e88d3001a0354413406580d6042c00e82530256136429e806900c9030e0b683a310fe04a41a1825704ce00740ab80e701c212c2032c257096100fe45b8859007a234c0068827029a0134091856702da030c0cc401f803e22dc42c814b007e00f4469800d104e053407d887f073a04a40dd403f80ca007e00f838d046e0634052803d11a60034413804d0ace030c0cc817702fa04846b087ed07fe00fc42040c38186039c3b5419981e2042c09581e0824305dc0be8d610a86096c3b5834300e204a4090418d86b20e3411b800d104e00b443b87a501a2003c420406590b2052c03288b710b223fc01e88d3001a209c0d183a904da09cc15587ed033200fc0c641a3872e03ea032c14b0d261a446b081b302fa055c19e8129062d00f601e8859004a00f442c8003015e2e94032418b85c6068a01ec03d158e0aca075c2530316055c21d826f068500f610c808f0b5a17946b088b7093200ee26581a90ba1003600680eb01c61dac01d803d10b1003601d800d10b108664608491116d085e290819b0c4d08362f4800101dd07ce16b80de83c301c43b54199934e04a404d415d932605cc0b8887f074903060ca87fd0135014e07b8192807700ec4ba803b065207b40f0821680770e3411b80c1009a0b5c06f815d06a603a40d18211097e026c035816f003a042c5a2812b0ed607cc029803b00d20f520aec01f02ba1fb4043849b112105761c68237003e0b5c06f804d108205741ac834504b612640aa8199000217a40ac8149005e08320aec38d046e030400f82d701be21043d2838f07220a8c01281990a92245c0ae8637125211820ccc155009a03bc05f866702d2056c6b081310331085e534876a84230134098821081bf013409c80de8183234c00180c10c0d081610283e0842304a41a3420f80d6026a106c1991ac1082e0a58044840b1ce439e8af10e261d720ffc14917f507f609a816a83f70b94171879a83f30ecc0e483e480d301a421a842b12c609f20f8c2c7018e0eaa0f7c11d028e0eaa0f2c07101ce042a0eec49d1129037e0a8834480631fc444a831f11a6037c018411983ba05b429f810f108a240406783370231077608788451202036c45d41d780d601c421d85670fbe0b9409589a6831b0b74420414f825603c2088c00300e600b4696882a8017002c0cd829280b701b43ed400b801616f425980f9031a016c36f814e80b7002c2de84b3164e002c0c684a301f2217402d81a90221066e4af800a80b7002c2de84b3164e016a042c35300e5016e07c81d68017055402d800b021a02142518448810b002c308860b00b611540aa8ab48017055421a800b0027072432480bd017605e2005c05b02aa002c251817702b2004c042849100cd021602d800b02aa128c0ac86390259004e2de84b301f22314459801310aa05340428822802703e44ab88c4801710d400582b91759002e15c819b00b6055421a8d61001613ac2d18b99086a16f450681cf16f61244023400b802a004c00583b70bc21e0a0cdc05b08aa10d42e3859d10a2178400a8013076e0fca0bcc5e1026a02dc240405b8a9a016c448849b116d016e0aa843500b615ec6d0858916ea03bc0e181790fc1016e0ee8155086a077c02d81c90486223202dc1dd0f1e218407c85bd03ae10d42d7805b01de2b6c40d8a0d093e05dc0e9819a83bf02f405d8ada83bb055424a849b1166019c0d48135002e183c22d812d02b1075e44a849b1175072609a80b7004506ae05881aa810b08c41cc812308aa1b7c2de84b30392021459382928313002c2f0801500260ef4244405b8312016c0eb8331064a183c2d7860d0c1617a421a80f9177a076c0778573010a07220ebc05b0bd203e41948335031221740ed80ef031b1534001418980b60cd419485af0bd210d40c6818902ee)) (q (ReplayFast.packedGroup 6 0x2c32b814b009e011e15a86df07520d646718a970bd2138c10b803b88b6080a011c00d00761e644358023008e20840a180f91175011e01d80990dbe011a011c03b017a22ec4358799001a036c011882081b700ec04c81e90fcd02f604c803b0fce09b4159823280770264158803a809f013c19980cd035216c414389530ec500ee04c81a90076131400580990cae2c9c2de86df008a080c1ac836f08b6338c047c5e90a0500ee04c80bd10561244159882300762ecc04740bd801a02f404c81a901b629bc11c810181f2211205ec1010132003405e823082030264005800301b20264080809f01b606a44808491038a041c3f887e9056600ec029808e820f0cdc136853f06b210ec3a48ab6820306a4087832d0fe20acc4c940d983521f5c4158949050d027e0d487d9078e211204cc00b0006019c04c809f102a06e457284910235027e2f787da8133002c00187851092003404c8815028606e204cc00d0b16002c00187851092019c32b81b90cf2131406c849b0922213442a8455013e20bc02184eb051a0f8c03a86b907f6026408b892681ef005404bc691012d037e13f87be8187323c0eb40af821603c4038819e80d7029405040278932019c15a87e70016037c0358821019a009c057877b0982079c593406b8016019c19b82b50d2a2cd40b6806b0185037e24c80d79176019c3708752816b026c0a8834280db0a5c040406b887601ac032852f0429004e417874110a9002e009806d0016033424c804d0246159c08940af8aee1f9a036c06d001a002c05a80af0982035c2c640dd8246013406382b5041a07040ad864501bd035e0e78ab0815f004c063801302da004c05780448037073c2c5801a80db01b40ab801280db02d40368013001a02f619b81610fba1dd4011406d802601b40b687e7024614fa027c0cd066616c4027401b840e006a05ac00b0166187400940b3893222ea057c123002501ee086832d023a02c447381f100f6026a053c2e501b902560cc827d00d601c402e82dd0f7d014e2f28052811306340b7805c80db126400540438a5208245c284630409004e0d6800b80da002c0d48013015e002c0a383a910fe05240b580b70085021e05b81fc8027004c005807f828e0b02010c45b005e035c1b081931719004e009800b028e01540108845035202c408e832d075621fc15585f500f7040403d822505be33ca02ac1470fb20146058811d065a06a402a40218026008201cc14b07510086005800d004200e4091807f00a2204a03fc1cf031e20ec028c2b5007d00e600580210352051c1c68123032e0ea4196887f0556204c0a4883b029a0612009c00b001a004c3f88021105600e42e188ba80731fc400581a9028e048c1d4887f029205642f48001027e051428f401380160084005838d00261f9c3eb814d093609e43f0401380160034036814703520ea4009827300a200e4472406d8246002a02ac1ef10fe052408089e103a9008609181f30265007e196815c8027051c026812307522ed443f8d9d029202fc0b5400b81f2002a007c02d001d002e006800b003e004c0aa81350072069c3fe401382aa019c0d78d410936004c04382c48027004c1a984c5093600842be80a70589008614a849b00421a7c40d85bd0eb1004e05280550afa1624009819b057212e41e481df02d22b6a02ac57700aa0294010805d0c8a07ec09c80e700e2026c094801c80bb084405a4055852a0294035805d00a900860168037088a322c52a80210b82124441e886f00fe0102010c4451ab62acc34f869b0c86130c0104039826a02dc02681c9026205aa011c3550045007e033800b129e126c426815508aa168c1b68629057212e40868b79005e1122009c0ef0c99002e009800b0fe202bc5d286a3020e01b4352400b80261f6c005801f00cd008e011843d0396074c5498c8b0b0e00e45a8401f82aa13141a9849b0fc2115400f80a7097e1a7c2de80950c4e04d401780f7021a02245cc819519c210bc1e4406d8996014e2d68b988047131c22f401382aa019c00980f91a82008c09a85e9021a03bc0ed8b2f089201f2011c06d026a02dc0e48649017a12141498179020607d2009c053001a019c009800b06a613142c5802308aa007c05386590a521a7c2de84bf0a0617a408681950abe18c404d83dd07ea0f6c5a240a781de336c07940238936124444680b7026a2b64011883506521d04082880d0f5a368a011c20d009a008a029c155001a004c00580a700a602cc07fc0f91055014e09a800d00ce0d4c26280530936206c34f85bd0129029e009800d0016029c059882b015e010a059c067039e123a053c06700a6239204ac455003e112408685028027004c084406d817603dc0e440178c920722009c15500ce005c6a181350a36147c0ca8451021a004a00bc067002e350a00fc095003d005e006800b002e04d4036882f05aa0ca451d8b911b922cbc58c8125043e029c03e406d826a1a54005820d0392056405e8aed085602cc57c401780da217440a8067002e036c537882f0162124442a8ba5015e04d40e4851f02ea05aa00bcba5015e073c10e80670922215405b8135039205ac2f4813f027a00045c38195105e213400b81250e4501b6033881506aa03fc0aa849100da21544268135063903fe34a81ea816b037c04d4053839e058a005c00b00a6) (ReplayFast.packedGroup 6 0x4e204ec815004a03e204cc04b0a2601bc3448163009f009435185231029012e005804b06520c04027404b809601bc0d680988097002c098806f0096024c039816a812720ac04288148097002c098806f009601cc0f580a118560292025c067035a02940258667012e079404980b50f3603840a74093813a2392037c5f5001501a604f815d00d100765d286068017007407c800a804f0acc303400b804e002a02dc151145d00ee10080ec8017007404c806f01260074005803b1176016c6c440a3808e030a02dc4eb007601cc085885c807701cc1aa805b0dbe012c15a8047035200ec315400b814622ec6c4822b07d6002a051c06f00e6024c051806715ca20ba051c06104da056c2b58091066e08b406d406f803a02640498821105601bc6cc8821098a2c9c2de817511c901be049882b010a205441084c500c22c9c2de806e8127007404980998132028a050c0a100b5028e02580be813303bc0aa804701e5024e049809900ce03dc0398b1a813300740498099014609946c440a3803a052c0e388bb0cf2028a05ac09101a9028e02586df056a011c1d48acd0c4502660758093820e00740498067013201cc0658d4281332054409882b0cf2029422a86670cc2138c28e809782ee05f45bd4093820e071c00e8103012622ec1c680cb0922028a049c14b071a024c0a680988127024441d80b5022605dc0be88690126025c2f48ce306b2150c0b0877a822702d40a58113022d02d625c82b9016a21a2089c1c5027a2404067801282171b7c22a82b5008e18aa081c8210922032c41140bf817e02440778155024a070a05fc0bf012203bc0aa81f881ef36640334073805a01ca05ac177016903a6252813681ab04f406d40cb822604f406540c9824e05ea03bc09102be055c09c842f10c60032029c0e90019007600e81ac809f04cc0f68bd48047008c034401d803a03bc02580c7008e06fa00ec01d0932144c59e814502ea271200ec1ad003a009e048804b009d007600e8077004e014c0b480b280ef16f425c82b902de2c9c25d886880df056c13681410285014e09d8174803b007405985bd0cf224ac504869910420d5425980b4803b0074013c02b167a0354064401d88ce01bc349802715a2054c254818b02d2014c00e80e101ce105a037c09109d619cc1f1810b0b220a6c081863101ee026a013c4670ade0244349802700de05c403b869302da07942da41718ade1a4c013806f01d7366441040b584a603ac0b88173087602d2061c0c30283060c13e4077966a0772037c09109d60f8c085871100ee0ad413a4027812215ac0ad826d028609f413a8183006619cc1098297082e056c0378141004e0e6c59041758ade024427583e30e22045a001c523000505be25c82b9177905ae648805a82d3127412f4003875a000a018c9df0005002e005803082c706dc0014161849a000a0afc6a90005034e0698002805300a4001415d83ee000a0adc4e50005018603080028147002c0514157830e000a0a8c2bd00050516175800282870734001413b8276000a09fc401000504f60f180028273165400141338aa6000a046c08d000504c621180028253125c00140cb8196000a092c4530005027604e80028243002c202411d8b9e000a08dc62d000502460488002823319c400141178b4a000a089c66b0005042e2c980028097012c001410995ee000a083c581000503de36b80028107020c00140e58bc6000a06dcb65000503665e2800281af096400140c387fa000a05ec555000502b62ce8002813f0f4400140798aae000a034c5590005019629a8002809f16dc00140478a9a000a021c59f0005009e056800280470f34001401b8b42000a006c0790005002e2a08003801621ac005802301ae002c3cc801b000600340a180268047002c0338821066603342d881128037002c033802300860034001800b1076011c410801b004d010e2fa861d0085011e00580e9019a11ac08940438086009c0014043801620ec0b6800b008e20840748042808f00340e78901019e010e0058003056a199c032843b0086042c07880130366094c00a4043800601940058069024200740d98742804705b411c4019866603a4690400b8932000e011800300ce002c02388ba8027042c078807102561dea005c067056605fc5b34003801602f401180a5013e0034027800300262c9c25980c3102a03a408580f10366036412980f6802702f40058679001a013c620869500460294001809f0f0a21242df8013039e0534050801912220b342384013813e02f4006800b0cae013c33c80030f0a21242c58023102a03a424d8491109a215400980db0a52074402140db80ea1ae205ec023014a027c005800310ba05fc05e40d981ca02ba04fc09f008f011c00540c38b16152c23c8a74813f008c0a5804f001a03e415a86df013e014c10181cf08b62d1444a8b870a4a1c9c0a2409f9056014c19980e9003a04ac25740538366030a027c00b013e013c0018053102a1f6c011894f014a03ea04fc00b0006014c011885d02fe027c05ec68903160674057409f80460292029c00b00a6011e011814b0cae011a04cc0fb04e621fc094843b0375014e011814b01321fc40bf829101d6014a04cc10f0016008c0a5804f0006036419b809f050e04640e28106809f002c0278023000615dc3ed404f8046))) (q (q (ReplayFast.packedGroup 6 0x1c0aa8015003e00dc4eb803f001d008605b8768801f1f643ee800f05ca013409589b4803f009440980330fad005607281b1010500460028073012604ac05380a501c2025c078400b800a00040f5881510ba006c024800b0032001407e80430006001400c88490cb219e45048aaf13ae2954052812101f6338c35884bf06b2138c064400b803600040088029003d0006002800100131a2407c8513009d000600c80010056009400480cf001601cc01e8041003200b403989d705e6071401c400b8002008c01580450f36009c0754001800600ac0128009001600540398155007a01f4010884500021fc2010c019005a033c48189d701ce037a00ac0090016011c015802510261f5c01a8021002a1e6a015c005001207ac40a885d003600ac01d87db0092000c2c2802e80930014648806a805f001400c82dd005e010e01e8b1a805f006400289d7005e067201dc0230057006c004802980320014417885d102a033c572890301ce02aa005c0430006011c0ad829516ba132413a4009800a011c00580190012008c023801b005200ac09e8015008a00ec01ec155008e00f409f40458006006c023801502aa196407f87d70b0a006400182df027a095c0cc81ab0212059c2f482010152158200ac005027a01cc049825703161a4c348827b03660052015c0190052002400d802b02ba009c01080eb007700ec020c49b018900ee00c89d700730c0402382dd012a0afc02e4021800a05740398093004100ae00c80290fbe1e6c039802d13ae00ac0e282ed059227e4259808880570edc018804700f100a6002800300320024011801b03d620540dc87db0b0a00ac3d380ab195e00a40ca802f02aa06d2017c0190006001409e88490cb22abc50484b7098a02a4090803b0ac100ae0028019004e2c6a011c043052a0394197808d045a0eda004c005008e0024005c689009e03e2004c0190016006c0118009005e00ac01a8813108a275c06f403582aa011c1068035007100ae00c801b00561f5c3ec897f15c60662015c00502aa011c3ed882f0056083401ac455015a1882017c005000604f4004801b0672011c017811100e602140fd825701da1e1c13a402f800a00640018339102a06e43ed882f15ca33ac0528b048047001401181c502ba1e9c3df80410f35008e00c800b0036011c0118035004e00bc01fc0f50073000c0aa803906b22bf4019c20d02aa206c24a8823009a0722017c019004e02e2015c0050006055440a87db105e108401c4027808e02b40344023800a006c00f807301261e6c010c0a500e2079408e8096803f0064002801b03d620540dc882f15ca0294057400b808e010c0ad829501ca006c00f83b70362020c31281550042009c0058022804f000c0c183d704ee104403640218006103c20d83d70102018c069401f8006056c02b80330116092200dc49900330014033400180020312002c05b0009004e09a80b70a3e0c4c5388aec800b006c0028013028e0142009c01b000a00640094017912a125446240138006051c009807d018a01fc00f81010003000c00085e9092a008409a80b7002e1202010c0f91189007e07c87f08033006c00280190006004c0d4814700fa00ac097812d10fe007c010845b007e085a00fc00300560d6400f835515fa01fc013402b8006007c1aa8013028e01f40158039106a0ad4017803f026a125441e403f821a08d40ff80c0805f011c0ac8627005e052422d8451171a00fc04d4039800600042f48159005e04d40a480470a06116c228809b007212545d6803f80ca02ec0d0403983be2b6c03281a0805701fc02a802795c61f9a00fc123028e082a00cc1470026206c091804d010e00aa002c01b000a006407f82b50dbe009c0d4801f04aa211200fc18100050066002801b003e00641aa8a090b7a06a400182b50dbe1964022820306b2116c5328ce28033000c33c81a90cb20ad400c8049007d006600180470dbe204c02280190405007e00186790cb2007c001838d0dbe0ad402580390bbe2b1417a401f80061b7c02382b5003e00e4409843b00330dbc00c800080971b7c15a80390093011c36f835906ea0dcc359801988b6023a002c01b004e012400c87f1003206a400287e6809300643eb403580620edc03c401b8932006a00cc013003100ae24a88228047035c00a40198586006200dc013138900660ad80430145004e30e80190026006c18f40138046006c00980350056000c08784c1155e01ec06381aa806b004c00d8035046900ae1aa802a806b00ac5728b3c803702cc00d8023866625442d880cd0d4d006e009806100460cb400d8675020a0694456864f1a5e027c02c811f006a02b405e402388fa0fac1c6845d004601241aa858c8093000c32c858509821a744fc86331a36000c10489170616158c11f816507c20da4399873c80472cd42c6401d800602c402681bc8027004c00cc0ad0215004e00c801280370cb433a8105157a017c1a082fa802712640b68239000601840b6838d008e0ad405682f500d21e6441087e70b0a2bf4675820900020a2c0b285e90c4a0374226844f00921abc3a1850d031612cc3bd80e10025002e0ad801b0972008a001c04b00ee01bc005804b01320074001809c803b144c51a809109d6046c08b8161023204f446583b7025201d404e80a116b201cc00e40a181d2) (ReplayFast.packedGroup 2 0x44000815105ae0034493800500070ca40ec825700060422008c9a50001003e0298000800b001458c40038f0e000a005c49b0031002603e8002800f124400c4001800a0024007800b004a0004008800702aa005407e80d10039003e001800b004a0004008803d00fa008400b80190002002c0128011007a)) (q (ReplayFast.packedGroup 1 0xc406c4003808e0044000800502a20b5c00689270006363a002c005001e00040a88085000e006c0058155007a0024446800d124e04540094005808e) (ReplayFast.packedGroup 0 0x2000c09c804702a20b5c00682fd01c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480017 : (runProg 6 (evenMask 217) (s2480017,get4 s2480017 0) p2480017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h58 h60 h64 h76 h93 h94 h106 h120 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480017 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4006 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,(R u37 Z1874 37),Z2843⟩,⟨⟨(R u7 Z314 7),Z4100,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1137 7),(R Z2217 u108 108),(R u57 Z3117 57)⟩,⟨(R u76 Z525 76),Z1341,Z2427,Z3382⟩,⟨Z768,(R u93 Z1592 93),Z2651,Z3905⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4025 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z961,(R u37 Z1910 37),(R u120 Z2906 120)⟩,⟨⟨(R u7 Z340 7),Z4118,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨(R (R u76 Z597 76) u108 108),Z1392,Z2485,Z3505⟩,⟨Z799,Z1650,Z2689,Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z418 65),Z4141,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1225,Z2345,Z3253⟩,⟨Z679,(R u93 Z1493 93),Z2541,Z3663⟩,⟨(R u65 Z856 65),Z1724,Z2770,Z3968⟩⟩,⟨⟨⟨Z186,Z4079,Z186,Z186⟩,(R u93 Z1067 93),(R u57 Z2067 57),(R u57 Z3011 57)⟩,⟨(R u76 Z467 76),(R u121 Z1277 121),(R Z2381 u106 106),(R u120 Z3305 120)⟩,⟨(R u7 Z714 7),Z1562,(R Z2616 u179 179),Z3821⟩,⟨Z895,Z1787,Z2797,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4010 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,(R u37 (R Z1888 u5 5) 37),Z2858⟩,⟨⟨(R u71 Z319 71),Z4104,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),(R Z2221 u108 108),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z538,(R (R Z1364 u28 28) u155 155),Z2435,Z3388⟩,⟨(R Z779 u12 12),Z1598,(R u60 Z2661 60),Z3911⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u101 Z1932 101),(R u120 Z2910 120)⟩,⟨⟨(R u71 Z362 71),Z4123,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,(R u101 Z2311 101),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u93 Z628 93),(R u76 Z1423 76),(R u57 Z2490 57),Z3598⟩,⟨(R u76 Z803 76),(R Z1656 u94 94),(R u37 Z2703 37),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4065,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z428 65),Z4147,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1235,Z2351,Z3259⟩,⟨Z685,(R (R u93 Z1497 93) u94 94),(R (R Z2566 u58 58) u178 178),Z3670⟩,⟨Z868,Z1732,(R u120 Z2781 120),Z3972⟩⟩,⟨⟨⟨Z285,Z4084,Z285,Z285⟩,Z1106,(R u121 Z2106 121),(R u57 Z3015 57)⟩,⟨(R u76 Z478 76),Z1294,Z2392,Z3317⟩,⟨(R u71 Z733 71),(R Z1577 u29 29),Z2630,Z3825⟩,⟨Z902,Z1817,Z2806,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4016 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,(R u101 Z1892 101),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z327 71),Z4108,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),(R u60 (R u44 Z2226 44) 60),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u76 Z578 76),Z1373,Z2464,Z3427⟩,⟨Z788,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2674 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1937 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z366 71),Z4131,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 Z1215 120),Z2325,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u93 Z641 93),Z1431,(R u57 Z2503 57),Z3603⟩,⟨(R u1 Z828 1),(R u37 (R u1 Z1672 1) 37),(R u101 Z2732 101),Z3938⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4069,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u120 Z2051 120),(R u121 Z2944 121)⟩,⟨⟨Z446,Z4153,Z446,Z446⟩,(R u57 Z1250 57),Z2369,Z3263⟩,⟨Z696,Z1513,(R Z2589 u122 122),Z3752⟩,⟨Z880,Z1754,Z2788,Z3978⟩⟩,⟨⟨⟨Z290,Z4088,Z290,Z290⟩,Z1121,Z2126,(R u121 Z3039 121)⟩,⟨Z493,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2404,Z3322⟩,⟨(R u71 Z742 71),(R u93 Z1583 93),Z2642,Z3897⟩,⟨Z906,Z1848,(R Z2829 u56 56),Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,Z4021,Z35,Z35⟩,Z952,(R u101 Z1899 101),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z332 71),(R Z4114 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1172 71),(R u60 (R u44 Z2235 44) 60),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z593 76),Z1388,Z2475,Z3472⟩,⟨(R u76 Z795 76),Z1638,(R u120 Z2680 120),(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,Z997,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨Z386,(R Z4135 u106 106),Z386,Z386⟩,(R u120 Z1221 120),Z2339,(R (R Z3236 u64 64) u191 191)⟩,⟨Z665,(R Z1442 u124 124),(R u121 Z2525 121),Z3644⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1698 65) 101),(R u101 Z2745 101),Z3963⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4073,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1056,(R u120 Z2056 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z458,Z4161,Z458,Z458⟩,(R u121 Z1270 121),(R Z2376 u106 106),(R u120 Z3298 120)⟩,⟨(R Z703 u94 94),Z1553,(R Z2593 u122 122),Z3757⟩,⟨(R Z889 u22 22),(R Z1762 u106 106),(R u120 Z2793 120),Z3982⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4092,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1126 u94 94),Z2135,(R u57 Z3106 57)⟩,⟨(R Z515 u12 12),(R (R Z1337 u94 94) u122 122),Z2414,Z3327⟩,⟨(R u71 Z751 71),Z1588,Z2646,(R Z3901 u22 22)⟩,⟨Z910,(R Z1868 u108 108),(R u120 Z2836 120),(R Z4002 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4007 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z919,(R u37 Z1879 37),Z2845⟩,⟨⟨(R u7 Z315 7),Z4101,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),(R Z2218 u108 108),(R u121 Z3132 121)⟩,⟨(R u76 Z526 76),Z1355,Z2430,Z3384⟩,⟨Z772,(R u93 Z1594 93),(R u60 Z2655 60),Z3906⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,Z964,(R u37 Z1911 37),(R u120 Z2907 120)⟩,⟨⟨(R u7 Z341 7),Z4119,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1187,(R u101 Z2304 101),(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R u76 Z598 76) u108 108),Z1393,(R Z2486 u108 108),Z3524⟩,⟨Z800,(R Z1653 u94 94),(R u120 Z2692 120),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4045,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1008,(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z421 65),Z4142,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u120 Z1226 120),Z2346,Z3254⟩,⟨Z680,(R (R u93 Z1494 93) u94 94),(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨Z859,Z1726,(R (R Z2776 u22 22) u56 56),Z3969⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4080,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1072 u69 69),(R u57 Z2074 57),(R u57 Z3012 57)⟩,⟨(R u76 Z469 76),(R u121 (R u93 Z1279 93) 121),Z2382,Z3306⟩,⟨(R u7 Z719 7),Z1563,(R Z2618 u179 179),Z3822⟩,⟨Z897,Z1799,Z2798,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4011 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,(R u101 Z1889 101),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z320 71),(R Z4105 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),Z2222,(R u121 Z3142 121)⟩,⟨(R u76 Z573 76),(R (R Z1365 u28 28) u155 155),Z2439,Z3390⟩,⟨(R Z780 u12 12),Z1604,(R u60 Z2662 60),Z3913⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u101 Z1933 101),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z363 71),Z4128,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1210,(R u101 Z2313 101),Z3211⟩,⟨(R u93 Z631 93),Z1425,(R u57 Z2493 57),Z3599⟩,⟨Z804,Z1657,(R u37 Z2706 37),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4066,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1020,(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z431 65),Z4148,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1239 57),Z2358,Z3260⟩,⟨Z687,(R (R u93 Z1498 93) u94 94),(R (R Z2567 u58 58) u178 178),Z3703⟩,⟨Z873,Z1734,(R u120 Z2783 120),Z3973⟩⟩,⟨⟨⟨Z287,(R Z4085 u106 106),Z287,Z287⟩,Z1108,(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨(R u76 Z480 76),Z1305,Z2394,Z3318⟩,⟨(R u71 Z736 71),(R u93 Z1580 93),Z2633,Z3854⟩,⟨Z903,Z1818,Z2817,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,(R u101 Z1895 101),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z328 71),Z4109,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),(R u60 (R u44 Z2229 44) 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u76 Z580 76),Z1374,Z2465,Z3430⟩,⟨(R u76 Z790 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2676,Z3918⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z368 71),(R Z4132 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1217 120),Z2329,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u93 Z644 93),(R u76 Z1432 76),(R u121 Z2516 121),Z3612⟩,⟨(R Z833 u145 145),(R u37 (R u1 Z1677 1) 37),(R u101 Z2736 101),Z3960⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4070 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1050,(R u120 Z2053 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z447,Z4156,Z447,Z447⟩,(R u57 Z1251 57),Z2370,(R u120 Z3292 120)⟩,⟨(R Z699 u94 94),Z1516,Z2590,Z3753⟩,⟨Z884,Z1757,(R u120 Z2790 120),Z3979⟩⟩,⟨⟨⟨Z291,Z4089,Z291,Z291⟩,(R Z1123 u94 94),(R u44 Z2128 44),(R u121 Z3040 121)⟩,⟨Z505,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2409,Z3323⟩,⟨(R u71 Z745 71),Z1584,Z2643,Z3898⟩,⟨Z907,(R Z1865 u108 108),(R Z2830 u56 56),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4022,(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,(R u101 Z1901 101),(R u120 Z2900 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4115 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),(R u60 (R u44 Z2237 44) 60),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R u76 Z594 76) u108 108),Z1389,(R Z2482 u108 108),Z3488⟩,⟨(R u76 Z796 76),Z1639,Z2683,(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z87,(R Z4041 u106 106),Z87,Z87⟩,Z999,Z1957,(R u57 Z2927 57)⟩,⟨⟨Z387,(R Z4138 u106 106),Z387,Z387⟩,Z1222,Z2341,Z3243⟩,⟨Z668,(R u93 Z1487 93),(R u121 Z2529 121),Z3645⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1703 65) 101),Z2748,Z3965⟩⟩,⟨⟨⟨Z183,Z4074,Z183,Z183⟩,(R u93 Z1058 93),(R u120 Z2057 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,(R u121 Z1271 121),(R Z2377 u106 106),(R u120 Z3299 120)⟩,⟨(R Z704 u94 94),Z1558,Z2594,Z3813⟩,⟨Z891,(R Z1763 u106 106),(R u120 Z2794 120),Z3984⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4093,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1127 u94 94),(R (R Z2142 u58 58) u170 170),(R u57 Z3110 57)⟩,⟨(R u76 Z520 76),(R Z1338 u122 122),Z2415,Z3328⟩,⟨Z754,Z1589,Z2647,(R Z3902 u22 22)⟩,⟨Z912,(R Z1869 u108 108),(R u120 Z2837 120),(R Z4003 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4008 u22 22) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,(R u37 Z1880 37),Z2847⟩,⟨⟨(R u7 Z316 7),Z4102,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1143 7),(R Z2219 u108 108),(R u121 Z3136 121)⟩,⟨(R u76 Z529 76),(R (R Z1362 u28 28) u155 155),Z2432,Z3385⟩,⟨Z774,(R u93 Z1595 93),(R u60 Z2656 60),Z3909⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,(R u37 Z1913 37),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z342 7),Z4120,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1199,(R u101 Z2307 101),(R (R Z3207 u94 94) u122 122)⟩,⟨Z599,Z1421,(R Z2487 u108 108),Z3545⟩,⟨(R u76 Z801 76),(R Z1654 u94 94),(R Z2697 u124 124),Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4048,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1017,(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z422 65),Z4145,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u120 Z1227 120),Z2348,Z3257⟩,⟨Z682,(R (R u93 Z1495 93) u94 94),(R (R Z2563 u58 58) u178 178),Z3666⟩,⟨Z864,Z1728,(R (R Z2777 u22 22) u56 56),Z3970⟩⟩,⟨⟨⟨Z190,Z4082,Z190,Z190⟩,Z1103,Z2086,(R u57 Z3013 57)⟩,⟨Z472,(R u121 (R u93 Z1280 93) 121),Z2385,(R u120 Z3310 120)⟩,⟨(R u7 Z722 7),Z1571,(R Z2619 u179 179),Z3823⟩,⟨Z899,Z1813,Z2799,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4012 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u101 Z1890 101),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z321 71),Z4106,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),(R u44 Z2224 44),(R u121 Z3143 121)⟩,⟨(R u76 Z575 76),(R (R Z1366 u28 28) u155 155),(R (R Z2459 u64 64) u176 176),Z3412⟩,⟨(R u76 Z785 76),Z1606,Z2663,Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4033,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z364 71),Z4129,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1212 120),(R u101 Z2317 101),Z3225⟩,⟨(R u93 Z635 93),(R u76 Z1426 76),(R u57 Z2497 57),Z3601⟩,⟨Z808,(R Z1658 u94 94),(R u37 Z2712 37),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4067,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1021,Z2011,(R u121 Z2942 121)⟩,⟨⟨Z436,Z4151,Z436,Z436⟩,(R u57 Z1244 57),Z2359,Z3261⟩,⟨Z691,(R u93 Z1499 93),Z2577,Z3746⟩,⟨Z878,Z1750,Z2784,Z3974⟩⟩,⟨⟨⟨Z288,(R Z4086 u106 106),Z288,Z288⟩,Z1109,(R Z2112 u106 106),(R u121 Z3037 121)⟩,⟨Z483,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2398,Z3319⟩,⟨(R u71 Z739 71),(R u93 Z1581 93),Z2639,Z3866⟩,⟨Z904,Z1822,Z2821,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4019,(R u65 Z33 65),(R u65 Z33 65)⟩,Z948,(R u101 Z1896 101),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z330 71),Z4112,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2231 44) 60),Z3158⟩,⟨(R u76 Z584 76),Z1378,Z2469,Z3469⟩,⟨(R u76 Z791 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2677,Z3919⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4038,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z369 71),(R Z4133 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,Z2332,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z647 u69 69),(R u76 Z1434 76),(R u121 Z2519 121),Z3613⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),(R u101 Z2738 101),(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z179,Z4071,Z179,Z179⟩,(R u93 Z1051 93),(R u120 Z2054 120),Z2999⟩,⟨⟨Z450,Z4157,Z450,Z450⟩,(R u121 Z1265 121),Z2371,Z3293⟩,⟨(R Z701 u94 94),Z1519,(R Z2591 u122 122),Z3754⟩,⟨(R Z885 u22 22),(R Z1759 u106 106),(R u120 Z2791 120),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z293,Z4090,Z293,Z293⟩,(R Z1124 u94 94),(R u44 Z2130 44),(R u121 Z3041 121)⟩,⟨Z509,Z1328,Z2411,Z3324⟩,⟨(R u71 Z746 71),Z1585,Z2644,Z3899⟩,⟨Z908,(R Z1866 u108 108),(R u120 Z2833 120),(R Z3999 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,(R u101 (R Z1904 u69 69) 101),(R u120 Z2901 120)⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,(R u71 Z1175 71),(R u60 (R u44 Z2240 44) 60),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R u76 Z595 76) u108 108),Z1390,(R Z2483 u108 108),Z3489⟩,⟨(R u76 Z797 76),Z1641,(R u120 Z2685 120),Z3923⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,Z1000,Z1958,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u1 Z389 1),(R Z4139 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1223 120),Z2342,Z3245⟩,⟨(R Z675 u142 142),(R u93 Z1489 93),(R u121 Z2532 121),Z3651⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),Z2753,Z3966⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4077,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u93 Z1060 93),Z2059,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z460,(R u121 (R u93 Z1274 93) 121),(R Z2378 u106 106),Z3300⟩,⟨(R u7 Z710 7),Z1559,Z2601,Z3816⟩,⟨Z892,Z1765,(R u120 Z2795 120),Z3985⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4094,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1128 u94 94),Z2170,(R u57 Z3111 57)⟩,⟨(R u76 Z522 76),(R (R Z1339 u94 94) u122 122),Z2418,Z3353⟩,⟨Z758,(R u93 Z1590 93),(R u60 Z2649 60),Z3903⟩,⟨Z914,(R Z1870 u108 108),(R u120 Z2839 120),(R Z4004 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4009 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u37 Z1885 37),Z2850⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4103,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1146 7),(R Z2220 u108 108),(R u121 Z3137 121)⟩,⟨Z535,(R (R Z1363 u28 28) u155 155),Z2434,Z3386⟩,⟨Z778,Z1597,Z2657,Z3910⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,(R u37 Z1915 37),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z344 7),Z4121,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1205 u22 22) u56 56),(R u101 Z2310 101),(R (R Z3209 u94 94) u122 122)⟩,⟨Z626,Z1422,Z2488,Z3548⟩,⟨(R u76 Z802 76),(R Z1655 u94 94),Z2700,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4049,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1018,(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z424 65),Z4146,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1228 120),Z2349,Z3258⟩,⟨Z683,(R (R u93 Z1496 93) u94 94),(R (R Z2565 u58 58) u178 178),Z3668⟩,⟨Z866,Z1729,(R u120 Z2780 120),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4083,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1105,(R u121 Z2102 121),(R u57 Z3014 57)⟩,⟨(R u76 Z477 76),Z1288,Z2388,(R Z3313 u124 124)⟩,⟨(R u7 Z723 7),Z1572,(R Z2620 u179 179),Z3824⟩,⟨Z901,Z1814,Z2804,(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4015 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,(R u101 Z1891 101),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z322 71),Z4107,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1163 71),(R u44 Z2225 44),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u76 Z577 76),Z1372,Z2463,Z3424⟩,⟨Z787,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2667 60),Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4035,(R u65 Z66 65),(R u65 Z66 65)⟩,Z977,(R u101 Z1936 101),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z365 71),Z4130,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1213,(R u101 Z2320 101),Z3231⟩,⟨(R u93 Z637 93),(R u76 Z1428 76),(R u57 Z2499 57),Z3602⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3937⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,Z1022,(R u120 Z2049 120),(R u121 Z2943 121)⟩,⟨⟨Z440,Z4152,Z440,Z440⟩,(R u57 Z1245 57),Z2365,Z3262⟩,⟨Z693,Z1512,(R Z2588 u122 122),Z3750⟩,⟨Z879,Z1751,Z2786,Z3975⟩⟩,⟨⟨⟨Z289,Z4087,Z289,Z289⟩,Z1112,(R u44 Z2121 44),(R u121 Z3038 121)⟩,⟨(R Z491 u106 106),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2401,Z3321⟩,⟨(R u71 Z740 71),(R u93 Z1582 93),Z2641,Z3868⟩,⟨Z905,Z1845,Z2824,Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4020,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,(R u101 Z1898 101),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z331 71),Z4113,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),(R u44 Z2234 44),Z3178⟩,⟨(R u76 Z586 76),Z1384,Z2471,Z3470⟩,⟨Z794,Z1637,(R u120 Z2679 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z370 71),(R Z4134 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1220,Z2335,(R (R Z3235 u64 64) u191 191)⟩,⟨Z652,(R u76 Z1437 76),(R u121 Z2523 121),Z3632⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3962⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4072,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u93 Z1054 93),Z2055,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z457,Z4160,Z457,Z457⟩,(R u121 (R u93 Z1268 93) 121),Z2375,Z3294⟩,⟨(R Z702 u94 94),(R (R Z1525 u22 22) u29 29),(R Z2592 u122 122),Z3756⟩,⟨(R Z887 u22 22),(R Z1760 u106 106),(R u120 Z2792 120),Z3981⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4091,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1125,(R u44 Z2132 44),Z3105⟩,⟨Z512,(R (R Z1336 u94 94) u122 122),Z2412,Z3325⟩,⟨(R u71 Z748 71),Z1586,Z2645,Z3900⟩,⟨Z909,Z1867,(R u120 Z2834 120),(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4024,(R u1 Z40 1),(R u1 Z40 1)⟩,Z958,Z1905,(R u120 Z2903 120)⟩,⟨⟨(R u7 Z339 7),Z4117,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,Z2276,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R u76 Z596 76) u108 108),Z1391,(R Z2484 u108 108),Z3501⟩,⟨Z798,Z1642,(R u120 Z2686 120),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4043,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1002,(R u37 (R u7 Z1971 7) 37),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z395 1),Z4140,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 Z1224 120),Z2343,Z3247⟩,⟨(R Z676 u142 142),(R u93 Z1490 93),Z2537,Z3661⟩,⟨(R u65 Z851 65),Z1712,Z2758,Z3967⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4078,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u93 Z1064 93),Z2064,(R u57 Z3010 57)⟩,⟨(R Z462 u12 12),(R u121 Z1276 121),(R Z2380 u106 106),(R u120 Z3304 120)⟩,⟨(R u7 Z713 7),Z1560,(R Z2615 u179 179),Z3820⟩,⟨Z894,Z1773,Z2796,Z3986⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4099,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2188,(R u57 Z3116 57)⟩,⟨(R u76 Z523 76),(R (R Z1340 u94 94) u122 122),Z2420,Z3380⟩,⟨Z761,(R u93 Z1591 93),Z2650,Z3904⟩,⟨Z916,(R u37 Z1873 37),(R u120 Z2841 120),(R Z4005 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480017 ok2480017)
