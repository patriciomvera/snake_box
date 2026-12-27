import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2313481 : Store4 := (node (node (node (node (node (lf 1106053) (lf 140203907735787) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 1105944) (lf 12148056197) (lf 12148056197)) (node (lf 106115691372703) (lf 138551887888456) (lf 106115691372703) (lf 106115691372703)) (lf 1720516)) (node (node (lf 13490069641) (lf 1728691) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 13422362648) (lf 1417261) (lf 1417261)) (node (lf 106115691421857) (lf 16913318012) (lf 106115691421857) (lf 106115691421857)) (lf 140202833862815)) (node (node (lf 12147925125) (lf 140203773386943) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 109962706092076) (lf 12282388643) (lf 12282388643)) (lf 8486430125394151096454) (lf 1062977070778040516)) (node (node (lf 35736342732825) (lf 3522869) (lf 35736342732825) (lf 35736342732825)) (node (lf 172627486793770) (lf 2080950) (lf 172627486793770) (lf 172627486793770)) (lf 1695943) (lf 15906726115))) (node (node (node (lf 1335431) (lf 140203773485287) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 1753223) (lf 12282290339) (lf 12282290339)) (node (lf 140200551866551) (lf 15034138720) (lf 140200551866551) (lf 140200551866551)) (lf 1605780)) (node (node (lf 927837191354318982) (lf 16980599003) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62126769446957) (lf 1884184) (lf 62126769446957) (lf 62126769446957)) (lf 1630403) (lf 123709957996704)) (node (node (lf 819742003734659206) (lf 1153061708313116862) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 20669964308) (lf 123157382692916) (lf 20669964308) (lf 20669964308)) (lf 128106595147973) (lf 1071984270166999238)) (node (node (lf 123708011454609) (lf 3473729) (lf 123708011454609) (lf 123708011454609)) (node (lf 139100906021045) (lf 17047224384) (lf 139100906021045) (lf 139100906021045)) (lf 123709085556937) (lf 1941613))) (node (node (node (lf 873787397950718084) (lf 13577312605488510795824) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 2080903) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551833759) (lf 16913186940) (lf 140200551833759) (lf 140200551833759)) (lf 122060220711062)) (node (node (lf 10134659219) (lf 17114816699) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 109961632350236) (lf 11879686289) (lf 11879686289)) (lf 13758963909) (lf 15504023779)) (node (node (lf 103914654638229) (lf 141304358904033) (lf 103914654638229) (lf 103914654638229)) (node (lf 103366241173652) (lf 138550545711156) (lf 103366241173652) (lf 103366241173652)) (lf 1044945627757707400) (lf 1071983720075411622)) (node (node (lf 15235113123) (lf 3482023) (lf 15235113123) (lf 15235113123)) (node (lf 103915996946589) (lf 1884355) (lf 103915996946589) (lf 103915996946589)) (lf 132505178546321) (lf 139104127639725))) (node (node (node (lf 1237127) (lf 2056403) (lf 1237127) (lf 1237127)) (node (lf 127555161342088) (lf 1490968) (lf 127555161342088) (lf 127555161342088)) (node (lf 175926223028272) (lf 17047486560) (lf 175926223028272) (lf 175926223028272)) (lf 1126021967331868826)) (node (node (lf 10537312403) (lf 140754468946108) (lf 10537312403) (lf 10537312403)) (node (lf 12550840499) (lf 131951865233436) (lf 12550840499) (lf 12550840499)) (lf 15369609413) (lf 15772442787)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (node (lf 104465887019174) (lf 15033876576) (lf 104465887019174) (lf 104465887019174)) (lf 1053962173398220994) (lf 16175145191)) (node (node (lf 11611185315) (lf 3416479) (lf 11611185315) (lf 11611185315)) (node (lf 7084401006900703232156) (lf 123158724870216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1728659) (lf 139104127590605)))) (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 1597575) (lf 15369412773) (lf 15369412773)) (node (lf 140200686117047) (lf 17047289928) (lf 140200686117047) (lf 140200686117047)) (lf 1720468)) (node (node (lf 900799099506311300) (lf 137454121795762) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 1753112) (lf 12819226795) (lf 12819226795)) (node (lf 106115557105825) (lf 2080998) (lf 106115557105825) (lf 106115557105825)) (lf 140202699612375)) (node (node (lf 810733704834072708) (lf 1153061709118554334) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 14362705964) (lf 12282388627) (lf 12282388627)) (lf 8486466157489704943750) (lf 1044961022799544484)) (node (node (lf 123705863954589) (lf 3359035) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559987) (lf 131953878499386) (lf 105016045559987) (lf 105016045559987)) (lf 1827023) (lf 15906726059))) (node (node (node (lf 1335443) (lf 140203773452463) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 15033491552) (lf 15503515811) (lf 15503515811)) (node (lf 140200551866543) (lf 15302574180) (lf 140200551866543) (lf 140200551866543)) (lf 122060220809414)) (node (node (lf 10805715081) (lf 16980598971) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 16107044888) (lf 11879702701) (lf 11879702701)) (lf 1728707) (lf 140752589668512)) (node (node (lf 963857191810515078) (lf 141304359002353) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103915996995733) (lf 125356405981236) (lf 103915996995733) (lf 103915996995733)) (lf 110514274869385) (lf 1071984270166999206)) (node (node (lf 864779649745649808) (lf 3391845) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 139100906021021) (lf 13423370312) (lf 139100906021021) (lf 139100906021021)) (lf 132506252353741) (lf 68727060930661))) (node (node (node (lf 10000343173) (lf 132507192107217) (lf 10000343173) (lf 10000343173)) (node (lf 96768164659336) (lf 10469212184) (lf 96768164659336) (lf 96768164659336)) (node (lf 7084410014100092207262) (lf 2080982) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 794697)) (node (node (lf 10403094675) (lf 2072701) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 14362574876) (lf 12953460881) (lf 12953460881)) (lf 112713432342661) (lf 15369789603)) (node (node (lf 10805829783) (lf 141304358904001) (lf 10805829783) (lf 10805829783)) (node (lf 99517749035156) (lf 17047126068) (lf 99517749035156) (lf 99517749035156)) (lf 1044949476249731208) (lf 128108608659657)) (node (node (lf 8338730055520019054755) (lf 3449251) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100905971885) (lf 16107724912) (lf 139100905971885) (lf 139100905971885)) (lf 132506252353681) (lf 139104396091621))) (node (node (node (lf 1368199) (lf 2056371) (lf 1368199) (lf 1368199)) (node (lf 127555161325704) (lf 12482723864) (lf 127555161325704) (lf 127555161325704)) (node (lf 175926223028256) (lf 15436906596) (lf 175926223028256) (lf 175926223028256)) (lf 140202833862875)) (node (node (lf 12147925139) (lf 141304358985919) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 17046929436) (lf 12148170915) (lf 12148170915)) (lf 15369543813) (lf 8634112179769926238370)) (node (node (lf 14966579351) (lf 3547567) (lf 14966579351) (lf 14966579351)) (node (lf 104465887019158) (lf 1884342) (lf 104465887019158) (lf 104465887019158)) (lf 14027432133) (lf 15638257865)) (node (node (lf 12148056227) (lf 3441021) (lf 12148056227) (lf 12148056227)) (node (lf 9298023808194401632412) (lf 125357748158536) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14430134419) (lf 139104127393965)))) (node (node (node (node (lf 1597573) (lf 140203907735783) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 13422878792) (lf 15369281669) (lf 15369281669)) (node (lf 140200686117039) (lf 1753295) (lf 140200686117039) (lf 140200686117039)) (lf 14094467220)) (node (node (lf 1433745) (lf 17114833147) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 15033171992) (lf 12819226791) (lf 12819226791)) (node (lf 1153027620231053472) (lf 17047617648) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 123710025113761)) (node (node (lf 118209782145171) (lf 1153061709118554302) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (lf 1646665) (lf 131407277777095)) (node (node (lf 123708011454623) (lf 3375425) (lf 123708011454623) (lf 123708011454623)) (node (lf 105016045559979) (lf 14362869824) (lf 105016045559979) (lf 105016045559979)) (lf 1958095) (lf 15772442795))) (node (node (node (lf 1597587) (lf 8855513644349823500462) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 1884295) (lf 12282355879) (lf 12282355879)) (node (lf 140200551866527) (lf 1884374) (lf 140200551866527) (lf 140200551866527)) (lf 122060220809366)) (node (node (lf 11879456905) (lf 17114816747) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 16912449560) (lf 12953460911) (lf 12953460911)) (lf 1859779) (lf 1153045214564843680)) (node (node (lf 963870386419851398) (lf 141304359002337) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 103915996881045) (lf 15436513332) (lf 103915996881045) (lf 103915996881045)) (lf 128107132035271) (lf 1044962122311188646)) (node (node (lf 11208532131) (lf 3424613) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472885) (lf 1753283) (lf 139101174472885) (lf 139101174472885)) (lf 132506252353737) (lf 68726792429613))) (node (node (node (lf 13221666949) (lf 9445818464106941382832) (lf 13221666949) (lf 13221666949)) (node (lf 127555161342116) (lf 11543085080) (lf 127555161342116) (lf 127555161342116)) (node (lf 9371810785588751483038) (lf 15436873824) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 794649)) (node (node (lf 10403111059) (lf 25502392428) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 123155772080156) (lf 16174686353) (lf 16174686353)) (lf 15369576645) (lf 15772475619)) (node (node (lf 14966595743) (lf 141304358772929) (lf 14966595743) (lf 14966595743)) (node (lf 846776247694688404) (lf 13423263816) (lf 846776247694688404) (lf 846776247694688404)) (lf 1794253) (lf 15638257893)) (node (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (node (lf 139100905971869) (lf 2080963) (lf 139100905971869) (lf 139100905971869)) (lf 1761491) (lf 139104396091597))) (node (node (node (lf 1630343) (lf 1859795) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 12885426200) (lf 1400875) (lf 1400875)) (node (lf 1441187619047604256) (lf 17047519332) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 140202833862871)) (node (node (lf 10537312389) (lf 140204578824415) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (lf 127008023060679) (lf 195720318328900)) (node (node (lf 14966841503) (lf 3424565) (lf 14966841503) (lf 14966841503)) (node (lf 100617260679318) (lf 16107618416) (lf 100617260679318) (lf 100617260679318)) (lf 15906480325) (lf 16175145161)) (node (node (lf 15369281699) (lf 3539325) (lf 15369281699) (lf 15369281699)) (node (lf 1564735) (lf 15436677192) (lf 1564735) (lf 1564735)) (lf 14698569875) (lf 8855504637150434525356)))) (node (node (node (node (lf 1204359) (lf 140203907735727) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1695879) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117023) (lf 2080975) (lf 140200686117023) (lf 140200686117023)) (lf 14094467220)) (node (node (lf 1433735) (lf 16980599019) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 15301640216) (lf 16040452263) (lf 16040452263)) (node (lf 1614019) (lf 17047715964) (lf 1614019) (lf 1614019)) (lf 140752589668560)) (node (node (lf 118209782210711) (lf 1153061709118423230) (lf 118209782210711) (lf 118209782210711)) (node (lf 20669964324) (lf 14362771508) (lf 20669964324) (lf 20669964324)) (lf 114912455614661) (lf 128108608413863)) (node (node (lf 123705863938193) (lf 3408193) (lf 123705863938193) (lf 123705863938193)) (node (lf 9224227823600260169882) (lf 131954281152576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1712209) (lf 9224444023324234498218))) (node (node (node (lf 1597603) (lf 1657386792662171696) (lf 1597603) (lf 1597603)) (node (lf 15503646887) (lf 16107233392) (lf 15503646887) (lf 15503646887)) (node (lf 140200551833775) (lf 16107880560) (lf 140200551833775) (lf 140200551833775)) (lf 118211594469526)) (node (node (lf 14027071633) (lf 17114816731) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 2080792) (lf 16174686383) (lf 16174686383)) (lf 1613893) (lf 140752589553824)) (node (node (lf 1286173) (lf 141304359002305) (lf 1286173) (lf 1286173)) (node (lf 103366241173668) (lf 131953475846196) (lf 103366241173668) (lf 103366241173668)) (lf 936859236700815496) (lf 1071984270166769830)) (node (node (lf 15235080355) (lf 3457393) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472861) (lf 15033983072) (lf 139101174472861) (lf 139101174472861)) (lf 123709085524113) (lf 139104396091627))) (node (node (node (lf 1122439) (lf 2056419) (lf 1122439) (lf 1122439)) (node (lf 127554490237064) (lf 12080021528) (lf 127554490237064) (lf 127554490237064)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (lf 598041)) (node (node (lf 1220629) (lf 140754468946156) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 15436316700) (lf 12282405043) (lf 12282405043)) (lf 13490495621) (lf 15504007331)) (node (node (lf 10671579287) (lf 141304224686305) (lf 10671579287) (lf 10671579287)) (node (lf 103366241058964) (lf 1753270) (lf 103366241058964) (lf 103366241058964)) (lf 1925339) (lf 132506789404873)) (node (node (lf 55528894341157) (lf 3391869) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905906333) (lf 14362935368) (lf 139100905906333) (lf 139100905906333)) (lf 1794259) (lf 139104396091565))) (node (node (node (lf 13490004101) (lf 1859763) (lf 13490004101) (lf 13490004101)) (node (lf 1053944579064430763) (lf 1597464) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 175926222913568) (lf 16108011632) (lf 175926222913568) (lf 175926222913568)) (lf 123710025162911)) (node (node (lf 12147990677) (lf 140204578824383) (lf 12147990677) (lf 12147990677)) (node (lf 12550856883) (lf 12215222316) (lf 12550856883) (lf 12550856883)) (lf 7896134315035445444742) (lf 195720318328868)) (node (node (lf 1318945) (lf 3473717) (lf 1318945) (lf 1318945)) (node (lf 104465886920854) (lf 16912924796) (lf 104465886920854) (lf 104465886920854)) (lf 1712335) (lf 16040960235)) (node (node (lf 12148121765) (lf 3383707) (lf 12148121765) (lf 12148121765)) (node (lf 106115691372719) (lf 131954818023496) (lf 106115691372719) (lf 106115691372719)) (lf 14161584277) (lf 1957999)))))
set_option maxRecDepth 524288 in
private def p2313481 : Prog := (q (q (ReplayFast.packedGroup 6 0x1de09d824d044a05c41ac8245068e0c3c0ff820906a207e4185823703d207ec161836d00ee083c12f80c6839308240da81d08347070c189829102ea0be41958015036e049c17a83028317001c0008286827704ec16a82a506ca05f60c9801f811e05d417a813d03b605f40c7818b039a07240d1823d043e06dc176801f000901d603a813f04d104a60ea81b1010a04a4111410183b2081400d82d70622023c112824b02e2073c08e810f027e02bc0804129811e09a40618128827304e41954049827a01221a8c005001a003c14442f982ea088c17c832a8277065418a4139827604e4199c15904ef00340078126849f00340078005050d07e60fc834a81df093c07742598366088a05fc0bf06a908c61268225033a05d41ab818d002a08e40d5803100a2010a0e9c0310085070611880bf044501d60e981b1026a070403a81e904b1063e00c801d031d09860e18238806f07ac11a818304fa00dc130416184ee08d200bc161002d09e60b08278845705841be410182c20402057c161015d00160b08004801b0584006400f82c2003a07fc16101fd05460b0836882670584199402982c200a200fc01f02660542075c0eb045500560c0801503050c16003800100850be60c1801505f1058e03a82f282c305840b1833506090c2607480ce850700dc0c4422b845608e20a6c14d0396050208ac05901b201cc051811484df0024137401b803600740e7416582ca0d420afc15f061109ce10e836084df002c13740dd801203720e4c1b50391050e00e8282828300740a140ad803a050200bc1db011e04f400b81cd016602b41bf417b808a05ec0c64017811e076c139821f011e076c00b426983aa09a21bfc21f06f90cfe1ba833e827f007409f437d81fe036c0144023805a008c04b43618302060c00a803102590376005836080b3037402c80d885b3016c16c437b8186012a1bcc17906ee0884069437780f6020409543758032006c06e4373811a043c06c436181820d82158c0c10561026604780dc802f005c06c8099004203fa1b8c33b06df01ec0408284868702ec1a1436d85ca02a41614151827a05421aec183030200ec0934017802e006c04c416582ca058c121435180520d440928055048d026e010809a868f066c117824682530304094402d812a00b404b430781860c1a0bec1db027a073a019c17d00660662097c037025e0622159c20b020a0912108c08f01b105c612582b28203040408e8170832306741288242823b0814121805d048901260ce818b032208640bd804900b2091a05ac11d016a0842195c175030109be05d836084d306c40e640b584de09a2053c0a5014e0912057c0b5015d0c6605b80d8862f014c0244309835606bc0d0836c85f30304061812685ef067419a4259846a096406342f5808a05ec1a342f3816e034a178c2f9027a0c22048c1b70122072a0f9c1f3046d034605b80d085df0bbc192825706310bbe126824b062d0bb6095812d0445097e137825e85d7077c10642d98062012a0e4c20903910b5616c819505310a96195830885430b540cb8298853f0bdc0cb82a28327064c152819705f1064e0ca81930541039e05f810901cd061e0ae8186851f049c0c34011851e0042145c28b05dd0a06140829e85130a241764287851a0bc2142c29105d509c61428270850705841ae4159850e0562094c01d0251050e0b08142827f058409f414182c205020acc28302b1003e0078158800b00140ac400d801a0562008c2f300210bbe1778010853f0a7c00842ed85da0042178c2f100210bae17a801084e30bac008412982520042095c12b0021049e0938010825b04b4008426f84e209ba1aec12906b9008e00b802280970064025404980320122026c019009908360b2820c837704b40dd41438252050a09fc129027d0506094814086db05bc01442538206094c092427f833a06aa131c27f04c50dae10b81ca842b05b40d340db808e036a0ebc21b01b106b6104824482bf058c0af81ac8203075c102821481ff040407f802884f302cc13c4369821e0444014436783ea08da1b2c19506310d8e0ef821486c3022419f435f83d608d2181c303032e0aba0e1c225055e065c0e18302869308640c14307808a037215bc0610235089e04e80e08387089417a83070386089a158c08901b1070e10c82b081db03b411c4135836204d40e981c2810b021409d81c2815f02bc01442b5840a023c0e5429385260d7c15a42b3844a0d22158c131030105c60b8802885270aec15b82b3033a0a4c0cb82b1027a0cd21afc19505250d760a181db027d0d6e09e8347043a0732103c207015e08520e0c13503810d660ce824686af05d40c143558212036a1a9c21d030508a60b481ae844f089c114815881df03bc11c4351820a041c014434f834e06bc02a806a869b057411b434b844a08da1a4c2050489039e11880e6868f04f40c74345811a03fc06f4279815a00a2135c27904d50d0e03d80ce868305dc0c14273827a0732136c27304d90cfe06c80dd00b2012a197c32f023d0cf60ba818e867702f401d80d0867306c40ea81ca866f05d40c642618192096e12d8260866b05d40c5433380ca01a4014425984b209ea198c11b065f099c13bc27904ed0cb604180d284bb040c08480f884b3096412e417382e602d410a432b832a0a8a194c1350301) (ReplayFast.packedGroup 6 0x32036c2110019017e03b800c80bb0ce4006405185e2003201ec135001900e6045800c806b04f4006403384160032018c1b7001900ae047800c804f0754006401d83b6003200cc1cd001900260d8800c800f098c07040018002007400c833c8003002400080070511003600680170599003600682da8037010406b400d861a0cac154800d0262009a006c357008200ec1438175001a02dc191810300620c640378222801b0c8c05b828d02ce00341b98033019e034c020803b050e09bc044801b029a0164015802100f203ea006c32301560c5400680ad05ee0c32019c167010601fc03d8081050e0cec0bc80fb017e070401a807101cd00c6117822d049d00ae17e81970551009e0cb82fc804b00c418b4013826e04c413b400d838600340098183049a06240988221016208dc0ef82450486068411c81e3026e05e41a98357004a03b4074802b0226009c05280b500f601ca015c189026e060c0bc822101a60dd403680b4804b0d5c00b82c6802700341ab8312801b01740e1800d0066003c1268239004a03bc009800500560414090830502bd004e0778231049a08e41a6822902d20604091806902f2010c000801302ca053c15981408057093411b81df04890096118824d046e0094126813b03e20012012c24d047208dc01c802501f201440d781ab04520684002802b00be0c32015c1df03c2044c05380e503920c32012c24d01d608c411c8237004a043408580e3005606040bc80430002004c0af8029007a05bc0d3403d834a050a015c13102fe00140f08222804b093411b8247048a06840ef8005069a08a40b4806b004a00ac1758153038a053a01cc03901f2097405f82d9048d00e6028803d007206bc114816f000a077c122815100120a2202ec033038600fc020803b010e093411b823901da03cc07480cd0196025404f8289049a025411b80b300e6049c00281df049a029c122824300ba02240894127869a08a40b4834f0056054c0a781c7028102ce10e81b90251027e0f1809f000a00940b4834e810f0a440e1831302ea021a019c1c302ee00cc1268291002e0b4c043c11101760c8c08e8222806705dc194801502ae055400681c3046e08e40fe80f30166003c0cd80330085003e00b82d2801b070c12b823706ce07bc0028087068100160ac800f000a0034080c12702560602043c25702da069c0cd82e10386095c0b681a703360a440d78055047204bc0bb81c304ae08dc0fb816d034e066c0808291002a08e40d7836703de068c12b816d035e069c02a8087013502c61a080b0834701440c18341044202c2051c0a303cd06460ba8223017604420c7c183031205d40bc81370511062e14080bd01a505f605b832c82e705e40884087810e002c0214079811201e20b8c1d90569059e01f80c5816e0dd406240ab832a0aa2036c06d067d02560ce8175031a09fc0d3805302cd00b601680ab0129059e017806a8287054c0a1814e829b042406c413f866208d209dc1fb069502c60ac800d016104e604082f281ab01fc06a4133859a04f4163412f819a026a094c015030204c4199411d843a06dc0884115808200ec1454111802a0d72008c04100760042080c25703e503de020803b050101c60f28071037502c6002800f05d901f603e80b081df089407740b1818202c203cc00900f103960a6813e81bf00640238028815702ac014409b83ba02bc04d808d0129026e0ee80af013600a206dc0b906110326040807b0021031e03d8081050103161bc81828163022415881b3022a0394039407980f2024c05580b1005102d6095828e816703dc1304077811e02dc0db807b022901d601f8356806f00ec02082ec802f005c1548017053201dc05980c7011e00dc00b82ab002e02d415380c500ea0ab2062c0b3018e01dc0628230816b031c03b808f0672082405a40c7802e0a8a059c0b3002e0a62059c01700ee05f41514049800a003c0244091845a08bc0074077802e0aba02fc22d035901260068280803700a40a880da802f04ec00d801704aa012418682db033a040c12382490562086c116818b0121012600d80170276095403b819d00be0124150407784aa01dc16b401780360a4417083230626005c181409186e608ac10681330166094a03bc08f0206017c06f80d903420dea02fc08f0206075c123401b803604ec191830d033a0cd4056805f04a2085202fc01b02760c8c18680c504620c8402f831b063e01d61af81eb04fa09ec12d826d019204bc0de405f803604ec191830d033a05d419a83290159006e00d82e102760b5c0ce8335027a0a8201bc20503b2040200fc19705fd006e03b805f011e04ec00d819d003e05d40c6809100ea08241028037016b05d4063812880eb05d4047833900ea076401bc19705f600dc17f4091832e0c0203ac175031e072c048827280370c4414f80750616006c1048205061e0d7c01b827d02ee096c1a880c902620a0a00dc1db00ea0c2c00d81cb042e087401b830f04a202d2080c36b0321031e1178138816b05b408e8173040e00a203bc313011e0c0c14881db027a0d6c0e681b704e5017e04781a300ee044403b813b046603141188101061e0a7c1268225046e07a411c82e501fa076c06381ff048206ac0d3805f02ce05bc05a806b01ee0db2063c24d044a090c0e5819b043a06d40c0834d06a1)) (q (ReplayFast.packedGroup 6 0x15401540078386010c11c80a3009900160068017000a0b4416f804500ae001c00f807b00dd001e03b80310132004400d82f3009e011c06f803b0016008400a400580a20034012800700c2004c0f68055003a017400282d7027e03f4037401d83da000c054832f0469004e0098054803701241794013802a0074016803505ad001e0068051000e013400d835700b2000c00a805d0036017c03e818906920d4c031807f0026010404f4059804a02a402c8267023203f403782d6800f001c006405983da0582003c077002e001c0694045811e0342003c0070036011202bc01b018900ce019809c80a30a7400a803505c900c60468058801f070c0188238800b014c02781750166003c002807900ae039c017806a801f01d403f800e8097020400c806500e202341a280d903ae030c02d8053009500960128017059500d601a8072804b0a9c00a819506160d5c027807300a60cac01d81490296051c04b802500a1016604580d8805b004405b82f30076022402c802c80ef088402a80bd017601dc0608014811f0d0c01d400f80a6003a039c053066900a6048808f0051016e04080a080af016c02b4055802e019a027c053066d004e067805f03ba039402a8073012a0d8c009401f809e007a035c04f00d5001e0038292814703d4149400f8486003a050c247001d027e122800e813b0924007409b8196003a00cc019001d0246083800e811f0414007408b821e003a019c033001d0206081800e80ff0804007407b8212003a03cc22f001d01d6116800e802b065c00a406380c60a4a039c0bf001d011e02380cd031901b60ca800d801a0a6202ec0b1001d0056150805d053e05d400a800f012202b200ac29f02ea065400a827100a605ea021c043001d017614f805d00ea013202ec29f02ea01740c68195001e01cc05280010302056c07280510476009405d806c80e70a7c0ba809b00bb065414f8053816a003a026c01701a50096029802506ae0132020c203014500fe0078225008207d401f805d016a02fc1a8405d844a02bc076403f844a07bc020401b807e0a4a007c01b001d0126137803a8083010c11b403b8076010403b4037816e01ec05681bf006e058a005c0790015011606a800a805b00b4005401f814203ea008c07f0015001e078800a8007000c00b82cf01720b74192810900d9000e02e809f0556007c16e800300220172001c0070092022c00140078102005c167800706860cec0088044800f0b9c00b82cf00920ae417182ab014e01fc16e80b705e6010401d80110112023c039809d000e03f41584007856e001c13240a785ba012407d8017059e02dc19282ef044a0d2c03d822303c2029c0fe818702ba004419580dc814f01ec0be80a70021017600b82ce8093005c167803f06ae0c3a022c0c901ad00c6079800a80570a640228031016e01240e1802b046e01ec11181e100ba07f41a68187065609bc07b405d80f605f405380f6809301140e1803101e608e2022c043055d00c600b829680570abc057802b03ea07bc02480bf01ca07d40f78049017e089405780ea805702bc1a5400d802e0a5c151800d006203dc1ab400d855e00ac00682aa8057011400b8297016e0a8c157802b055a0894055402b81b60abc00b8297054602dc02280ab047e042414d80fd0056017418382a7018e0d7c179827501ee098c113807281b7005c14b806f816e01b2022c031042e005c14b80b7008a0a0401b8138808b005c14b80b705460114037408f8062023a069c29700cf0b4c1638197058a065405a81330669018e03180668017002c15f40c1826e01040c240a78182096204dc09b0319002e00b800a8133086403dc17502f202dc04c80d301ba00da005c2950016065c160400b857a002c179807b031d002e020803b00ee037400e800a813700540e9818280af015c0cc4097811201ec04b409381c2038a03ec1890682004a02fc0cf01c5006e06d82e100360c9c0498117016e017c03e81c3006d01f61708139014e01da00dc01b06de0b8401583070625006e17080db0036045c1798041007601dc04d807d0639026e17080db055e0bcc020803b00ee022401f82bb00c202dc18182b100b203f404d811b064a099c0f5816081b70ba41708303062605d40458183008200ec142401b86760d0c1b7801b0509024e074837101b5019e033802880e301940348028800301c4000405d80560172045c0b700f6022415880590116021c0108092816702cc072403d810600f2017c0e7005e0392076c0e501d7084c121400b806200e4005405183520142073c1ab00a103960d3805081c706bc028406980d20142031c06300a10196032805081c305bc02840cf82da0142066c19f00a1032e0d08050817f066c02840b5833a0142059c16b00a102c6128805080cf019c02840af84ae0142021c24d00a1006612a8050801700d400c40038016000c0214051802e0b240578193028a0074018803900a2006204fc09f030502be08a809f002e029416440ad8062030411140ab82ea088a000c0010321004e0008012814f00040b9402d800200b2038c00100e1029600081108137000404d409f80020de201bc001006d02660008376812b0004057408f800204b2045c00101fd00a60008028810f000413c4081832a0aaa03bc001020100360b8800c80e30474006406f8132) (q (ReplayFast.packedGroup 2 0xf400a400180da0004001804b0009000e001800100320014038803300a60b5a002c0030002006409280870136039a001c003000200a400c802e80070004014801900a601a4049829e8003009402880050386010c01f8237000607a4003800b015200ac02a8061023e099c000826b006e0b5a005c043001e) (ReplayFast.packedGroup 1 0x2e034c0018001007a00040048027010a020c011803901ee062a001c00100ce))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313481 : (runProg 5 (evenMask 217) (s2313481,get4 s2313481 0) p2313481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h76 h84 h92 h106 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u71 := Z301
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u52 := (R u60 (R u59 (R u44 Z3060 44) 59) 60)
  have u69 := Z3894
  have good : Claims4 f s2313481 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2834,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R Z3896 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1585,Z4112,Z1585,Z1585⟩,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122)⟩,⟨⟨(R u84 Z186 84),(R u121 Z2944 121),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1076,(R Z3948 u76 76),Z1076,Z1076⟩,⟨Z1635,(R Z4160 u51 51),Z1635,Z1635⟩,Z2418⟩,⟨⟨(R u106 Z486 106),Z3257,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1276 121),Z4005,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z1814,(R Z2588 u122 122)⟩,⟨⟨Z770,Z3570,Z770,Z770⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z4049 u27 27) u63 63),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R u101 (R u71 Z1997 71) 101),(R u101 Z2732 101)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z945 84),(R Z3924 u43 43),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1592,(R Z4140 u43 43),Z1592,Z1592⟩,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z3137 121),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1197,(R (R Z3955 u51 51) u76 76),Z1197,Z1197⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2483 u108 108) u110 110)⟩,⟨⟨(R Z540 u76 76),(R Z3262 u123 123),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z4027,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z1847,(R Z2641 u123 123)⟩,⟨⟨Z804,Z3617,Z804,Z804⟩,⟨Z1533,(R Z4078 u63 63),Z1533,Z1533⟩,Z2048,Z2753⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2883 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z958,(R Z3938 u63 63),Z958,Z958⟩,⟨Z1598,(R Z4145 u43 43),Z1598,Z1598⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u65 Z415 65),(R u121 Z3144 121),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z3968,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u106 Z1749 106),(R u121 Z2516 121)⟩,⟨⟨Z690,Z3298,Z690,Z690⟩,⟨(R (R Z1337 u92 92) u122 122),Z4032,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,(R Z1868 u108 108),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z856 65),Z3830,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1543,(R Z4094 u51 51),Z1543,Z1543⟩,Z2056,Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2940 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z3943 u27 27) u76 76),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z4152 u63 63),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2325 u110 110)⟩,⟨⟨(R u106 Z473 106),(R (R Z3207 u110 110) u122 122),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1268 121),Z3976,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u106 Z1755 106),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z748 71),Z3333,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z4043 u27 27),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2680 84)⟩,⟨⟨(R u84 Z891 84),Z3875,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1547,Z4107,Z1547,Z1547⟩,(R u121 (R u106 Z2100 106) 121),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),Z3914,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1586,(R Z4113 u63 63),Z1586,Z1586⟩,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122)⟩,⟨⟨(R Z189 u76 76),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1169 71),(R (R Z3952 u43 43) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1646,(R (R Z4161 u51 51) u63 63),Z1646,Z1646⟩,Z2420⟩,⟨⟨(R Z487 u76 76),(R Z3258 u123 123),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1277 121),(R Z4009 u43 43),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z1817,(R Z2591 u122 122)⟩,⟨⟨Z788,Z3589,Z788,Z788⟩,⟨Z1474,Z4061,Z1474,Z1474⟩,(R u101 (R u71 Z1999 71) 101),(R u101 Z2736 101)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),Z3926,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1594,(R Z4141 u43 43),Z1594,Z1594⟩,(R (R Z2217 u108 108) u123 123)⟩,⟨⟨(R u71 Z365 71),(R u121 Z3138 121),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z3956 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2484 u108 108) u110 110)⟩,⟨⟨(R Z541 u76 76),Z3292,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1320,Z4028,Z1320,Z1320⟩,Z1848,(R Z2642 u123 123)⟩,⟨⟨(R Z805 u76 76),Z3776,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1536,Z4080,Z1536,Z1536⟩,Z2051,Z2764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2888,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z3939 u76 76),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1600,(R (R Z4146 u43 43) u63 63),Z1600,Z1600⟩,(R u60 (R u44 Z2240 44) 60)⟩,⟨⟨(R u65 Z418 65),Z3158,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),(R Z3972 u43 43),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z1751,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z736 71),Z3299,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z4033 u63 63),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R Z1870 u108 108),Z2676⟩,⟨⟨Z859,Z3861,Z859,Z859⟩,⟨Z1544,Z4096,Z1544,Z1544⟩,Z2057,Z2790⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2941 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z3944 u76 76),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z4153 u51 51),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2411⟩,⟨⟨(R u106 Z476 106),Z3241,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1270 121),(R Z3979 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u106 Z1758 106),Z2537⟩,⟨⟨(R u71 Z749 71),Z3339,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z4045 u27 27) u51 51),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R u101 Z1932 101),(R u84 Z2683 84)⟩,⟨⟨(R u84 Z892 84),Z3876,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1550,Z4108,Z1550,Z1550⟩,(R u121 Z2106 121),Z2799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z3916,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1588,(R Z4117 u43 43),Z1588,Z1588⟩,(R (R (R u106 Z2167 106) u108 108) u122 122)⟩,⟨⟨(R u71 Z321 71),(R u121 Z3132 121),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z3953 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1657 u92 92),(R Z4164 u63 63),(R Z1657 u92 92),(R Z1657 u92 92)⟩,Z2470⟩,⟨⟨Z535,(R Z3259 u123 123),Z535,Z535⟩,⟨Z1288,Z4022,Z1288,Z1288⟩,Z1818,Z2626⟩,⟨⟨Z794,Z3614,Z794,Z794⟩,⟨Z1475,(R Z4071 u43 43),Z1475,Z1475⟩,(R u101 (R u71 Z2000 71) 101),(R u101 Z2745 101)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R Z3930 u51 51),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1595,(R (R Z4142 u43 43) u51 51),Z1595,Z1595⟩,(R (R Z2219 u108 108) u123 123)⟩,⟨⟨(R u71 Z366 71),(R u121 Z3142 121),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),(R Z3958 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2486 u108 108)⟩,⟨⟨(R Z544 u76 76),Z3293,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1331,(R Z4029 u51 51),Z1331,Z1331⟩,Z1850,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z840 65),Z3778,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1539,(R Z4088 u43 43),Z1539,Z1539⟩,Z2054,Z2771⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2910,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z3941 u76 76),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1603,(R Z4148 u51 51),Z1603,Z1603⟩,(R u60 (R u44 Z2242 44) 60)⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),Z3973,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u106 Z1752 106),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z740 71),Z3300,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1339 u122 122),(R Z4038 u27 27),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u101 Z1891 101),(R u84 Z2677 84)⟩,⟨⟨Z864,Z3873,Z864,Z864⟩,⟨Z1545,(R Z4102 u63 63),Z1545,Z1545⟩,(R u121 (R u106 Z2093 106) 121),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z3945 u76 76),Z1023,Z1023⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z4157 u63 63),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2414⟩,⟨⟨(R u106 Z484 106),Z3251,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 Z1271 121),Z3999,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z1799,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z751 71),Z3566,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z4046 u27 27),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u101 Z1937 101),(R u84 Z2692 84)⟩,⟨⟨(R u84 Z894 84),Z3879,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1553,(R Z4109 u51 51),Z1553,Z1553⟩,(R u121 Z2109 121),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,Z3920,Z915,Z915⟩,⟨Z1589,(R Z4131 u63 63),Z1589,Z1589⟩,(R (R (R u106 Z2168 106) u110 110) u122 122)⟩,⟨⟨(R u71 Z328 71),(R u121 Z3136 121),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z3954 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4167 u63 63),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2482 u108 108) u110 110)⟩,⟨⟨Z538,(R Z3260 u123 123),Z538,Z538⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z4026 u43 43),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,Z1845,Z2630⟩,⟨⟨Z799,Z3615,Z799,Z799⟩,⟨Z1499,Z4075,Z1499,Z1499⟩,Z2011,Z2748⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2881 u52 52) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),Z3932,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1597,(R Z4143 u43 43),Z1597,Z1597⟩,(R (R Z2220 u108 108) u123 123)⟩,⟨⟨(R u71 Z369 71),(R u121 Z3143 121),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1215 84),(R (R Z3959 u63 63) u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z1712,(R (R Z2487 u108 108) u110 110)⟩,⟨⟨Z652,Z3294,Z652,Z652⟩,⟨(R (R Z1336 u92 92) u122 122),Z4030,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,(R Z1866 u108 108),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z853 65),Z3829,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1542,Z4090,Z1542,Z1542⟩,Z2055,Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2939 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z3942 u76 76),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1606,Z4149,Z1606,Z1606⟩,(R u60 (R u44 Z2243 44) 60)⟩,⟨⟨Z440,(R (R Z3205 u110 110) u122 122),Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z3975 u51 51),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u106 Z1753 106),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z742 71),Z3304,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z4042 u27 27) u43 43),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,(R u101 Z1901 101),Z2679⟩,⟨⟨Z882,Z3874,Z882,Z882⟩,⟨Z1546,(R Z4106 u43 43),Z1546,Z1546⟩,(R u121 (R u106 Z2096 106) 121),Z2794⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u121 Z2943 121),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1073 u69 69),(R Z3947 u76 76),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z4158 u51 51),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2415⟩,⟨⟨(R u106 Z485 106),Z3252,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u121 Z1274 121),(R Z4000 u27 27),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z1813,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z758,Z3568,Z758,Z758⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z4048 u27 27),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R u101 (R u71 Z1988 71) 101),(R u101 Z2729 101)⟩,⟨⟨(R u84 Z901 84),Z3881,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1584,Z4110,Z1584,Z1584⟩,(R u106 Z2152 106),Z2806⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2313481 ok2313481)
