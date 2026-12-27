import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2214797329) (lf 4362592315) (lf 55531981545509)) (node (node (lf 86321394720901) (lf 1105987) (lf 86321394720901) (lf 86321394720901)) (lf 25841275035683) (lf 125907571875973) (lf 130307497500845)) (node (node (lf 29139004465157) (lf 11543273516) (lf 29139004465157) (lf 29139004465157)) (lf 130304007577771) (lf 13758931085) (lf 17249009856)) (node (node (lf 50031738740763) (lf 13422420040) (lf 50031738740763) (lf 50031738740763)) (lf 3959840803) (lf 729161) (lf 3440941))) (node (node (node (lf 4630618117) (lf 3408231) (lf 4630618117) (lf 4630618117)) (lf 2885984291) (lf 105015911309487) (lf 1062977070778040484)) (node (node (lf 1433745) (lf 92369177608216) (lf 1433745) (lf 1433745)) (lf 22542605918217) (lf 40136939708425) (lf 811091)) (node (node (lf 99516339626117) (lf 13893009460) (lf 99516339626117) (lf 99516339626117)) (lf 3288719399) (lf 663569) (lf 3383707)) (node (node (lf 33537319477269) (lf 16913170516) (lf 33537319477269) (lf 33537319477269)) (lf 12148048020) (lf 6241869907) (lf 3522871))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (lf 24741763391493) (lf 141300197744801) (lf 860201)) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (lf 792726454291169416) (lf 8560262142083443753096) (lf 141303956185305)) (node (node (lf 3691192343) (lf 105565599039546) (lf 3691192343) (lf 3691192343)) (lf 3288719405) (lf 51132995624981) (lf 3375385)) (node (lf 720662262378037388) (lf 135252682399894) (lf 139103053766813) (lf 3522881))) (node (node (node (lf 92919001325701) (lf 10201653272) (lf 92919001325701) (lf 92919001325701)) (lf 95119098552453) (lf 1859779) (lf 13355992207901063921706)) (node (node (lf 10403094675) (lf 100066832859176) (lf 10403094675) (lf 10403094675)) (lf 129205167038635) (lf 1679437) (lf 16846119099)) (node (node (lf 119307280507029) (lf 125357211287616) (lf 119307280507029) (lf 119307280507029)) (lf 106114751783085) (lf 990910679573217476) (lf 3178785)) (node (lf 10671579287) (lf 1126004372998013082) (lf 193520221159456) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (lf 88521357631641) (lf 4362592287) (lf 13134568226422340206660)) (node (node (lf 95118293049477) (lf 647175) (lf 95118293049477) (lf 95118293049477)) (lf 3154452519) (lf 125908377182341) (lf 16040935630)) (node (node (lf 86321931657363) (lf 13892943916) (lf 86321931657363) (lf 86321931657363)) (lf 97318390243469) (lf 8707854109071898083468) (lf 3227907)) (node (node (lf 87421711769747) (lf 16644636744) (lf 87421711769747) (lf 87421711769747)) (lf 29140480991253) (lf 5973385241) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3539303) (lf 11074084997) (lf 11074084997)) (lf 15235063971) (lf 860289795624386718) (lf 7047241799)) (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (lf 10920940892388331929636) (lf 99135754527527676485877768) (lf 2056439)) (node (node (lf 6641530511650192507012) (lf 16912908340) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243495) (lf 1728595) (lf 3326217)) (node (lf 85837127537679366701088780) (lf 30239992635415) (lf 14832853147) (lf 3195197))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (lf 55528088969221) (lf 140750441922720) (lf 57731139051561)) (node (node (lf 14026940553) (lf 105563585773596) (lf 14026940553) (lf 14026940553)) (lf 1044931881915957384) (lf 876635) (lf 136905708339416)) (node (node (lf 100615582834835) (lf 12482895930) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 12544200349672429731908) (lf 3490073)) (node (lf 990878240020267148) (lf 1531963) (lf 139103053652125) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 11275395112) (lf 110511187435657) (lf 110511187435657)) (lf 125905424130181) (lf 55531042054213) (lf 9224444023324234498218)) (node (node (lf 945840594210685075) (lf 13087604776) (lf 945840594210685075) (lf 945840594210685075)) (lf 837765199746654370) (lf 5436448781) (lf 141304224653533)) (node (node (lf 88520954912905) (lf 13423370312) (lf 88520954912905) (lf 88520954912905)) (lf 106114751766673) (lf 990910679573102740) (lf 3227943)) (node (lf 1318945) (lf 33539064504365) (lf 827491) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (lf 106113677893785) (lf 4228309039) (lf 13134568226422339960868)) (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 88858040197222780681601030) (lf 8412670170696942895236) (lf 202317388120144)) (node (node (lf 117108525670547) (lf 16912842796) (lf 117108525670547) (lf 117108525670547)) (lf 792728653582860428) (lf 1712335) (lf 3293443)) (node (node (lf 120409073885339) (lf 15301640271) (lf 120409073885339) (lf 120409073885339)) (lf 1387141674136125460) (lf 119311307448473) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 1017906985415508131) (lf 35738356162593) (lf 196819561496614)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (lf 10920940892388331913224) (lf 128106595131529) (lf 2056403)) (node (node (lf 7822230220957683957892) (lf 13087719478) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040468655) (lf 745555) (lf 3211535)) (node (lf 88521223397517) (lf 1396149973036613654) (lf 6241869909) (lf 3277119))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (lf 88253503491431971867082756) (lf 1597507) (lf 128108474212521)) (node (node (lf 7674638256168252833928) (lf 10469629980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747504683) (lf 1794253) (lf 1007707)) (node (node (lf 819742003734659206) (lf 16644522042) (lf 819742003734659206) (lf 819742003734659206)) (lf 4362477613) (lf 121510599237843) (lf 3277083)) (node (lf 4228128799) (lf 94905178115550791936065562) (lf 1135028616763637916) (lf 3490121))) (node (node (node (lf 7379382255801213173892) (lf 12080701492) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125906229436549) (lf 55531042021381) (lf 7315693645)) (node (node (lf 29139004465171) (lf 116559507521576) (lf 29139004465171) (lf 29139004465171)) (lf 1053944579064422562) (lf 7315628109) (lf 140754468831452)) (node (node (lf 972861642219094152) (lf 14227767363) (lf 972861642219094152) (lf 972861642219094152)) (lf 864788446912512144) (lf 188022394601542) (lf 3457321)) (node (lf 2214846489) (lf 35738221977629) (lf 811043) (lf 3473751)))) (node (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (lf 864779649745649808) (lf 106115691405487) (lf 130307766132901)) (node (node (lf 647215) (lf 2031751) (lf 647215) (lf 647215)) (lf 783718705347707014) (lf 927851487757353094) (lf 1657384043480219696)) (node (node (lf 117108525703317) (lf 12080144436) (lf 117108525703317) (lf 117108525703317)) (lf 1062944631225090188) (lf 1712209) (lf 3449251)) (node (node (lf 981871590655615122) (lf 2064463) (lf 981871590655615122) (lf 981871590655615122)) (lf 1482916) (lf 119311240331416) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969251) (lf 11806208975238779502624) (lf 860261)) (node (node (lf 5435957257) (lf 125354526933016) (lf 5435957257) (lf 5435957257)) (lf 97318121824393) (lf 7969930299079227113608) (lf 16645021878)) (node (node (lf 30238247673875) (lf 116560447045686) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 14698569875) (lf 3326223)) (node (lf 121506572230797) (lf 135802505322647) (lf 6241755165) (lf 3408193))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517413499043) (lf 811075) (lf 128108407095464)) (node (node (lf 3422724115) (lf 16644276252) (lf 3422724115) (lf 3422724115)) (lf 10994520702001000833058) (lf 1794243) (lf 16980599019)) (node (node (lf 10330573011789929414664) (lf 109964048269376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3288670225) (lf 117112149942421) (lf 3440925)) (node (lf 10551816850933027127318) (lf 104466155389082) (lf 5973352481) (lf 3260747))) (node (node (node (lf 24740957921293) (lf 12483354682) (lf 24740957921293) (lf 24740957921293)) (lf 8412526037914533249156) (lf 125907840344261) (lf 130307900350637)) (node (node (lf 46731190542357) (lf 98967589650476) (lf 46731190542357) (lf 46731190542357)) (lf 90673421184014633310388236) (lf 14832771277) (lf 3129406)) (node (node (lf 32437673631771) (lf 2031683) (lf 32437673631771) (lf 32437673631771)) (lf 3557187603) (lf 1777753) (lf 3244331)) (node (lf 2214830105) (lf 11658617006051033448476) (lf 1053967672365564066) (lf 3391835))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (lf 4362346521) (lf 35738356211743) (lf 59930430971973)) (node (node (lf 95118293082253) (lf 1597575) (lf 95118293082253) (lf 95118293082253)) (lf 30239321546787) (lf 125908377247941) (lf 139104127393965)) (node (node (lf 46731190509573) (lf 13087637548) (lf 46731190509573) (lf 46731190509573)) (lf 95119232770189) (lf 15906611405) (lf 3162371)) (node (node (lf 10404224882845128286226) (lf 13893173320) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959840787) (lf 729113) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 105015911309471) (lf 1044961022799544484)) (node (node (lf 1695889) (lf 94568200896536) (lf 1695889) (lf 1695889)) (lf 26940786663433) (lf 57729259986953) (lf 811059)) (node (node (lf 117108525670533) (lf 116560312827956) (lf 117108525670533) (lf 117108525670533)) (lf 4228259887) (lf 114912724066449) (lf 3178761)) (node (node (lf 51129505521685) (lf 16644866148) (lf 51129505521685) (lf 51129505521685)) (lf 1499191) (lf 12765696388745191374874) (lf 3359035))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (lf 55528357437477) (lf 141300197630113) (lf 7047028777)) (node (node (lf 11879456909) (lf 98966515908636) (lf 11879456909) (lf 11879456909)) (lf 1044931881915957412) (lf 647245) (lf 1153058410315186392)) (node (node (lf 3691175955) (lf 12482797626) (lf 3691175955) (lf 3691175955)) (lf 35737416622121) (lf 46734814781461) (lf 3408153)) (node (lf 8117288054694580748428) (lf 135252212498582) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 110511187370117) (lf 10469212167) (lf 110511187370117) (lf 110511187370117)) (lf 125905692598437) (lf 1613893) (lf 15906726115)) (node (node (lf 14161191059) (lf 102265856147496) (lf 14161191059) (lf 14161191059)) (lf 102816082649251) (lf 5436448837) (lf 141304224768237)) (node (node (lf 88520954929289) (lf 16644571200) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783081) (lf 990910679573217428) (lf 3277089)) (node (lf 12819095707) (lf 35738222026805) (lf 193519952724000) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (lf 106113677910173) (lf 4228341815) (lf 13134568226422340206628)) (node (node (lf 112711552966797) (lf 1695751) (lf 112711552966797) (lf 112711552966797)) (lf 3691323431) (lf 8412670172896167502018) (lf 16040706222)) (node (node (lf 99516071190675) (lf 116559775957036) (lf 99516071190675) (lf 99516071190675)) (lf 130304007577765) (lf 1695823) (lf 3252619)) (node (node (lf 102815008792731) (lf 16913072200) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 48933972287513) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3359083) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 1581121) (lf 7047012391)) (node (node (lf 1695903) (lf 105563317338136) (lf 1695903) (lf 1695903)) (lf 89464347790445215167578120) (lf 99135754527527676485861384) (lf 2023651)) (node (node (lf 7822122132367603810436) (lf 102266795671606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702699) (lf 696403) (lf 3178765)) (node (lf 85837127663781805736280084) (lf 1396149973036711974) (lf 14698569883) (lf 3244349))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (lf 29140078338053) (lf 1153027620231053472) (lf 7047028777)) (node (node (lf 11879587985) (lf 10469531676) (lf 11879587985) (lf 11879587985)) (lf 1044931881915941000) (lf 12175328519692063703106) (lf 140754200363224)) (node (node (lf 100615985504407) (lf 13893058618) (lf 100615985504407) (lf 100615985504407)) (lf 26941055115281) (lf 12544200349672429731860) (lf 3522841)) (node (lf 990879889489035404) (lf 34638710399019) (lf 1135028616763703500) (lf 3375433))) (node (node (node (lf 110512261177481) (lf 11543085063) (lf 110512261177481) (lf 110512261177481)) (lf 99517413499013) (lf 46734143692805) (lf 1941613)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 1053937981860438178) (lf 6241755205) (lf 140754468946156)) (node (node (lf 720660063086346376) (lf 647235) (lf 720660063086346376) (lf 720660063086346376)) (lf 106114751733905) (lf 5973368903) (lf 3375401)) (node (lf 18144022470681) (lf 33539064504349) (lf 7181475939) (lf 3359063)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (lf 106113677893777) (lf 4228309023) (lf 130307766132963)) (node (node (lf 385031) (lf 15301640199) (lf 385031) (lf 385031)) (lf 96218610196643) (lf 8412670172895966150788) (lf 202317388120112)) (node (node (lf 117110136283283) (lf 100067638165556) (lf 117110136283283) (lf 117110136283283)) (lf 1062946280693907620) (lf 1695943) (lf 3326211)) (node (node (lf 120407194820755) (lf 15302516836) (lf 120407194820755) (lf 120407194820755)) (lf 1387137825643986964) (lf 136903762026649) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 35738221944865) (lf 1612345847780524070)) (node (node (lf 5435957261) (lf 10201194520) (lf 5435957261) (lf 5435957261)) (lf 97318121824421) (lf 128107668971721) (lf 1859795)) (node (node (lf 7822230220957885309060) (lf 109963377180726) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11745452199) (lf 679955) (lf 3244303)) (node (lf 121506840682651) (lf 11437260579116744491030) (lf 6241869853) (lf 3326271))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (lf 95119098552483) (lf 565315) (lf 136904835670185)) (node (node (lf 1204243) (lf 13892812828) (lf 1204243) (lf 1204243)) (lf 32438613270563) (lf 1925325) (lf 1007675)) (node (node (lf 1253401) (lf 16912957498) (lf 1253401) (lf 1253401)) (lf 3288702993) (lf 119311307530437) (lf 3326235)) (node (lf 2080595991) (lf 94905178124557991190806554) (lf 1135028616360984732) (lf 3162443))) (node (node (node (lf 7379454313395251101828) (lf 12214255623) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6641602578041397330052) (lf 97926090784102505085681668) (lf 7315693613)) (node (node (lf 46732801122323) (lf 125355600674856) (lf 46732801122323) (lf 46732801122323)) (lf 1417261) (lf 6241755149) (lf 3129466)) (node (node (lf 972865490711134344) (lf 14228676692) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691421747) (lf 188022394601494) (lf 3506473)) (node (lf 4362346527) (lf 35738221912093) (lf 15772459235) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (lf 864779649745617040) (lf 106115691405471) (lf 128108474179749)) (node (node (lf 9961593105864873607174) (lf 2064391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 819750800901554310) (lf 113263053914246) (lf 1007715)) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (lf 1062946280693858444) (lf 663629) (lf 3482023)) (node (node (lf 981886983952621714) (lf 2064591) (lf 981886983952621714) (lf 981886983952621714)) (lf 1482900) (lf 136354006204568) (lf 3424567))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 29140078338083) (lf 1441187619047604256) (lf 7047258185)) (node (node (lf 5436088337) (lf 16644243480) (lf 5436088337) (lf 5436088337)) (lf 128104984289447) (lf 8560226109437932765320) (lf 141303956300009)) (node (node (lf 1677910035) (lf 125356540198966) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 981901281160872082) (lf 3490067)) (node (lf 88521223348365) (lf 135801968320663) (lf 12839352759550854397980) (lf 3440961))) (node (node (node (lf 84122371432581) (lf 3506559) (lf 84122371432581) (lf 84122371432581)) (lf 125905692565667) (lf 1614019) (lf 136355079848104)) (node (node (lf 1812127763) (lf 16912711708) (lf 1812127763) (lf 1812127763)) (lf 10994736874783114616866) (lf 1925315) (lf 16980599003)) (node (node (lf 10330573015638421454856) (lf 12885549120) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 4362477585) (lf 121510599237829) (lf 3490077)) (node (lf 10805829787) (lf 137451705688234) (lf 193520221225040) (lf 3342667))) (node (node (node (lf 24740957888517) (lf 12885426183) (lf 24740957888517) (lf 24740957888517)) (lf 8412526040113556504708) (lf 112713432342661) (lf 139104127639725)) (node (node (lf 29138736029701) (lf 100067101294636) (lf 29138736029701) (lf 29138736029701)) (lf 90673421238059478307602444) (lf 15906513101) (lf 141304224751809)) (node (node (lf 50029859676187) (lf 2031811) (lf 50029859676187) (lf 50029859676187)) (lf 3959873587) (lf 729173) (lf 3260715)) (node (lf 35736342732817) (lf 1564735) (lf 1876069) (lf 3473755))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (lf 4362346513) (lf 4362592311) (lf 57731139018789)) (node (node (lf 112710479126669) (lf 13422362631) (lf 112710479126669) (lf 112710479126669)) (lf 2751782947) (lf 117111747289221) (lf 1067481769849749676)) (node (node (lf 46732801187861) (lf 109962706092076) (lf 46732801187861) (lf 46732801187861)) (lf 130303739125925) (lf 14832738445) (lf 3187075)) (node (node (lf 10404368998033204142098) (lf 116561655005256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482805) (lf 5973286937) (lf 3522861))) (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 11208532131) (lf 864796144299262110) (lf 1062975421309026468)) (node (node (lf 1302663) (lf 98966247473176) (lf 1302663) (lf 1302663)) (lf 57727112224777) (lf 48933166948361) (lf 679987)) (node (node (lf 117110136348821) (lf 125356405981236) (lf 117110136348821) (lf 117110136348821)) (lf 3154468903) (lf 114912791199944) (lf 3211529)) (node (node (lf 51131384602653) (lf 16913301604) (lf 51131384602653) (lf 51131384602653)) (lf 34638307680295) (lf 14832853203) (lf 3440955))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (lf 29139809902597) (lf 106115624206496) (lf 7047258185)) (node (node (lf 10805715081) (lf 100066027552796) (lf 10805715081) (lf 10805715081)) (lf 8560081976655523119240) (lf 745551) (lf 140754200477928)) (node (node (lf 3691241495) (lf 13087752250) (lf 3691241495) (lf 3691241495)) (lf 3288719401) (lf 48933972254741) (lf 3424537)) (node (lf 990879889489084564) (lf 1107989974220062870) (lf 121510330736797) (lf 3178821))) (node (node (node (lf 110512261111941) (lf 10470088732) (lf 110512261111941) (lf 110512261111941)) (lf 99517145063557) (lf 46734412161093) (lf 15906726059)) (node (node (lf 10403111059) (lf 105564391079976) (lf 10403111059) (lf 10403111059)) (lf 129205167055019) (lf 6241787981) (lf 141304224768221)) (node (node (lf 119307817394327) (lf 16913006656) (lf 119307817394327) (lf 119307817394327)) (lf 106114751766697) (lf 972894631594852500) (lf 3309861)) (node (lf 12819095703) (lf 35738222026797) (lf 1585317652275527712) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (lf 106113677910169) (lf 4228341807) (lf 13134550210374361710628)) (node (node (lf 918820095555379332) (lf 1695879) (lf 918820095555379332) (lf 918820095555379332)) (lf 3691307043) (lf 7822338331541218279556) (lf 7315529777)) (node (node (lf 117108257235091) (lf 125355869110316) (lf 117108257235091) (lf 117108257235091)) (lf 130304007577741) (lf 663631) (lf 3260675)) (node (node (lf 120407194837147) (lf 14227767375) (lf 120407194837147) (lf 120407194837147)) (lf 11363464594523139899412) (lf 5973286937) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3391851) (lf 10000375941) (lf 10000375941)) (lf 15235080355) (lf 35738356260913) (lf 6644359207)) (node (node (lf 1695919) (lf 10201096216) (lf 1695919) (lf 1695919)) (lf 10920940888539839889416) (lf 128107668906181) (lf 2023635)) (node (node (lf 7822230220957885309074) (lf 105565330604086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11879702695) (lf 6107603027) (lf 3326221)) (node (lf 85837127663781805736230924) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 3277117))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 55528894341157) (lf 1153027620231053472) (lf 136904835899593)) (node (node (lf 14027071633) (lf 13087506460) (lf 14027071633) (lf 14027071633)) (lf 1400875) (lf 1695949) (lf 2056315)) (node (node (lf 100615985488019) (lf 116560715481146) (lf 100615985488019) (lf 100615985488019)) (lf 3288703017) (lf 12544182333624451366932) (lf 3195163)) (node (lf 1302559) (lf 94905178124558541550665770) (lf 995415378645057692) (lf 3424585))) (node (node (node (lf 110512261243017) (lf 11543830572) (lf 110512261243017) (lf 110512261243017)) (lf 125906229502117) (lf 55531042086981) (lf 7315742821)) (node (node (lf 29138736029715) (lf 11274936360) (lf 29138736029715) (lf 29138736029715)) (lf 1053944579064430763) (lf 7315497029) (lf 140754468946140)) (node (node (lf 7969714099905612644488) (lf 1695811) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 797232803100295312) (lf 5973270551) (lf 3408169)) (node (lf 35736342749213) (lf 33539064438813) (lf 6778806307) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677861009) (lf 96111964126363120197550110) (lf 130307497681061)) (node (node (lf 385055) (lf 15301927012) (lf 385055) (lf 385055)) (lf 100616656707747) (lf 1630279) (lf 202317387923504)) (node (node (lf 86321931657349) (lf 102266661453876) (lf 86321931657349) (lf 86321931657349)) (lf 8707655931444491223180) (lf 1827023) (lf 3350935)) (node (node (lf 120409073901723) (lf 2031695) (lf 120409073901723) (lf 120409073901723)) (lf 11363464594523139899412) (lf 136903761928345) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (lf 24741763391523) (lf 1441187619047702576) (lf 196819561267238)) (node (node (lf 2214731785) (lf 13892780056) (lf 2214731785) (lf 2214731785)) (lf 92919941079177) (lf 128107668906121) (lf 137455464104146)) (node (node (lf 1237015) (lf 12214460470) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 14698586323) (lf 3260687)) (node (lf 86322065875085) (lf 105015642742935) (lf 6241820749) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 99517145063587) (lf 581699) (lf 136355080077512)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 58827831877675) (lf 1794255) (lf 8255266875)) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (lf 35737416572945) (lf 121510330785989) (lf 3375389)) (node (lf 4228112411) (lf 105015911211163) (lf 14966964382) (lf 3195211))) (node (node (node (lf 7379454317793297612932) (lf 12214919222) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8412526040113757855906) (lf 97926681079912863791333380) (lf 7315497005)) (node (node (lf 15944596496389) (lf 16644374568) (lf 15944596496389) (lf 15944596496389)) (lf 33538393350181) (lf 100344827939109294114897932) (lf 25636585534)) (node (node (lf 972865490711117960) (lf 15301640259) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959857203) (lf 1540279456575832086) (lf 3522857)) (node (lf 18143888220177) (lf 33538661785629) (lf 15369789603) (lf 3539287)))) (node (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 106115691372719) (lf 130307497435301)) (node (node (lf 1187975) (lf 2064519) (lf 1187975) (lf 1187975)) (lf 1384489) (lf 1646665) (lf 1007699)) (node (node (lf 117108257235077) (lf 109963242962996) (lf 117108257235077) (lf 117108257235077)) (lf 1433647) (lf 663625) (lf 3514795)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 12148048020) (lf 136354006106264) (lf 3473719))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (lf 55528894275619) (lf 1441187618913386528) (lf 7047258153)) (node (node (lf 5436219409) (lf 16912678936) (lf 5436219409) (lf 5436219409)) (lf 128104447402121) (lf 8560262138234951729288) (lf 141303956299993)) (node (node (lf 30238650343447) (lf 16644489270) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 1744981) (lf 3211543)) (node (lf 121506840682645) (lf 104465886920854) (lf 139103053766869) (lf 3473729))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (lf 125906229436579) (lf 1630403) (lf 1925227)) (node (node (lf 82814444134824463330082835) (lf 94569274638376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102816082665643) (lf 1925339) (lf 16980598971)) (node (node (lf 10330573015638421438472) (lf 13893107776) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 91880723694654925561987088) (lf 121510599237781) (lf 3522845)) (node (lf 10805829783) (lf 137451705688218) (lf 1585317652275527712) (lf 3391821))) (node (node (node (lf 42334217805837) (lf 12886007872) (lf 42334217805837) (lf 42334217805837)) (lf 8412526040113757855876) (lf 125908377215173) (lf 139104127590605)) (node (node (lf 46730922074117) (lf 102266124582956) (lf 46730922074117) (lf 46730922074117)) (lf 97318390292645) (lf 14832738501) (lf 17249042680)) (node (node (lf 32437539397651) (lf 2064451) (lf 32437539397651) (lf 32437539397651)) (lf 3691405347) (lf 5973385289) (lf 3309867)) (node (lf 2214830097) (lf 35738356244535) (lf 57731139264549) (lf 3490139))))) (node (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (lf 87045020344130017658339344) (lf 4362592303) (lf 59930162274341)) (node (node (lf 112711552868493) (lf 13422878792) (lf 112711552868493) (lf 112711552868493)) (lf 30239724216359) (lf 125907840311429) (lf 1135037413930401964)) (node (node (lf 46732801122309) (lf 11543371820) (lf 46732801122309) (lf 46732801122309)) (lf 130303739125901) (lf 15906480269) (lf 3195139)) (node (node (lf 10404369013426501148690) (lf 125357748158536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661834789) (lf 5973385289) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3506535) (lf 10000343173) (lf 10000343173)) (lf 11476967587) (lf 864796144030826654) (lf 1062977070777794724)) (node (node (lf 1433735) (lf 100065759117336) (lf 1433735) (lf 1433735)) (lf 10920688686960707141640) (lf 99135754527527676485877828) (lf 1666398938913718322)) (node (node (lf 117110136283269) (lf 16644472884) (lf 117110136283269) (lf 117110136283269)) (lf 4228243499) (lf 114912791199888) (lf 3227913)) (node (node (lf 51131384569877) (lf 2064632) (lf 51131384569877) (lf 51131384569877)) (lf 34638307680279) (lf 16846135515) (lf 3522875))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 55528894308389) (lf 140750441922736) (lf 7047258153)) (node (node (lf 11879456905) (lf 102265050841116) (lf 11879456905) (lf 11879456905)) (lf 1044928033423917192) (lf 876623) (lf 140754200477912)) (node (node (lf 84022336846697872777953286) (lf 109963645616186) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4362477615) (lf 51132995510293) (lf 3473689)) (node (lf 990879889489084556) (lf 1107989974220062870) (lf 139103053717661) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 11274616839) (lf 92919001391241) (lf 92919001391241)) (lf 125906229469349) (lf 55530505183301) (lf 15772442795)) (node (node (lf 14161240211) (lf 11274838056) (lf 14161240211) (lf 14161240211)) (lf 129205167022243) (lf 7315529805) (lf 139105067180253)) (node (node (lf 119307280507017) (lf 13422362691) (lf 119307280507017) (lf 119307280507017)) (lf 97318390276241) (lf 990909030104334484) (lf 3211559)) (node (lf 14966841503) (lf 35738222026781) (lf 1859683) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 4228341791) (lf 13134568224772871192612)) (node (node (lf 918828891648401540) (lf 14227767303) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691372583) (lf 8412634141899923931268) (lf 7047094321)) (node (node (lf 99516339626131) (lf 16644407340) (lf 99516339626131) (lf 99516339626131)) (lf 130303739076749) (lf 647239) (lf 3285391)) (node (node (lf 102814874558611) (lf 14228774996) (lf 102814874558611) (lf 102814874558611)) (lf 1387141674136125476) (lf 136903762026697) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3457387) (lf 11074117765) (lf 11074117765)) (lf 15235113123) (lf 35738356260897) (lf 196819561496646)) (node (node (lf 927837191354318982) (lf 13087473688) (lf 927837191354318982) (lf 927837191354318982)) (lf 10920940892388331929608) (lf 119310502109321) (lf 2056419)) (node (node (lf 7822230218758660702340) (lf 12214362166) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819243183) (lf 5704933395) (lf 3162383)) (node (lf 88521223397525) (lf 1396146124410372118) (lf 1810525) (lf 3326269))) (node (node (node (lf 22541666164741) (lf 3416479) (lf 22541666164741) (lf 22541666164741)) (lf 55528894275589) (lf 140750441808032) (lf 136904835899561)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (lf 25841543503907) (lf 1679555) (lf 1007723)) (node (node (lf 711652314142883974) (lf 125356808634426) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737416605713) (lf 12544200349672429617172) (lf 3244315)) (node (lf 2214846487) (lf 94905178124558541550665754) (lf 1135028616763703452) (lf 3457353))) (node (node (node (lf 6198790635083801870468) (lf 12080021511) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 125905692565637) (lf 55530505150469) (lf 7315742765)) (node (node (lf 46730922074131) (lf 13892911144) (lf 46730922074131) (lf 46730922074131)) (lf 1053944578930204834) (lf 5167947789) (lf 139105000063196)) (node (node (lf 972865490711134356) (lf 1695939) (lf 972865490711134356) (lf 972865490711134356)) (lf 864788446912544912) (lf 5570617367) (lf 3424553)) (node (lf 2214846493) (lf 35738221977645) (lf 876643) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 725166411895472272) (lf 106115691405495) (lf 130307766132933)) (node (node (lf 647199) (lf 2031623) (lf 647199) (lf 647199)) (lf 100617059377319) (lf 598087) (lf 202317119488048)) (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (lf 1062946280693907596) (lf 1958095) (lf 3416479)) (node (node (lf 120409073868947) (lf 2031823) (lf 120409073868947) (lf 120409073868947)) (lf 1387141674136010772) (lf 136354006204616) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (lf 29139809902627) (lf 1441187619047702560) (lf 1908841)) (node (node (lf 3288473609) (lf 116558433779736) (lf 3288473609) (lf 3288473609)) (lf 128104447402149) (lf 8560262142083443769540) (lf 16712130743)) (node (node (lf 17044108140563) (lf 13893025846) (lf 17044108140563) (lf 17044108140563)) (lf 12819226791) (lf 14295916691) (lf 3293455)) (node (lf 121506572230805) (lf 135802505322663) (lf 6241820701) (lf 3375425))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125905424130211) (lf 680003) (lf 136355080077480)) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (lf 58827831861283) (lf 1925327) (lf 8255135803)) (node (node (lf 10330573015638421454868) (lf 13087801408) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4362477609) (lf 121510330785941) (lf 3391773)) (node (lf 4228112407) (lf 138001528610971) (lf 6241853521) (lf 3244363))) (node (node (node (lf 1155085) (lf 12482723847) (lf 1155085) (lf 1155085)) (lf 8412490009117514285188) (lf 117111747322053) (lf 139104127639781)) (node (node (lf 29139004497941) (lf 16912810024) (lf 29139004497941) (lf 29139004497941)) (lf 90673421238059478307651620) (lf 14027432133) (lf 25636585534)) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (lf 3557187619) (lf 188022394503190) (lf 3195179)) (node (lf 35736342732825) (lf 11658630518499585654812) (lf 15772442787) (lf 3359067)))) (node (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (lf 2617548835) (lf 106115691372703) (lf 1062977070778040516)) (node (node (lf 1302673) (lf 85772107743256) (lf 1302673) (lf 1302673)) (lf 26940786663461) (lf 44535120453701) (lf 1007667)) (node (node (lf 117110136316053) (lf 12080242740) (lf 117110136316053) (lf 117110136316053)) (lf 3288719403) (lf 5436416017) (lf 3547567)) (node (node (lf 51129237069845) (lf 16644735060) (lf 51129237069845) (lf 51129237069845)) (lf 12148048020) (lf 1794139) (lf 3506487))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (lf 29140078370853) (lf 141300197744817) (lf 860233)) (node (node (lf 9731940489) (lf 92369446043676) (lf 9731940489) (lf 9731940489)) (lf 128104447385737) (lf 8560262142083443769480) (lf 136905775456473)) (node (node (lf 2080579607) (lf 16912924726) (lf 2080579607) (lf 2080579607)) (lf 35737416622125) (lf 51132995625029) (lf 3227927)) (node (lf 121506840682637) (lf 135252682399910) (lf 121510733455517) (lf 3506497))) (node (node (node (lf 110510650499205) (lf 10200743943) (lf 110510650499205) (lf 110510650499205)) (lf 99517413531813) (lf 1728707) (lf 7315742763)) (node (node (lf 10134659219) (lf 98967321215016) (lf 10134659219) (lf 10134659219)) (lf 102815948431523) (lf 1053962173398220994) (lf 16846250171)) (node (node (lf 84122774184073) (lf 116561118134336) (lf 84122774184073) (lf 84122774184073)) (lf 97318524526761) (lf 119311307415701) (lf 3522847)) (node (lf 12819112095) (lf 137451504222362) (lf 193520221224992) (lf 3375445))) (node (node (node (lf 9887797112474236461060) (lf 1597447) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1368103) (lf 117111478853765) (lf 139104127590573)) (node (node (lf 46732801155093) (lf 105564659515436) (lf 46732801155093) (lf 46732801155093)) (lf 97318390292621) (lf 15906480325) (lf 17249042624)) (node (node (lf 50031738724379) (lf 2064579) (lf 50031738724379) (lf 50031738724379)) (lf 3691405331) (lf 5973385241) (lf 3391789)) (node (lf 4362346525) (lf 35738356244527) (lf 59930162520101) (lf 3178845))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e0606f839a8edf21243b74b7f84da0e7a5bec0f916ad2dee51985e493af275c3b74b798a3a17925bbc3e716ed1f5e3eb84ca96ef07dc21b4b7584062dce1ab805305622dc60ae8a058ee220ec3a347e1940a1f825b7c8150ed92db62ca86c896d711a4322861096d301341584b678b12080c0ab4b3d81ca2cf25b2c5b716b92d8e2f486730c152d8630686a10a992d762c38b5c96bf11a45354b5d88d2153a5adc3fb077d2d5e0fc8b568d8719343614b598b162d5e029815c96ab1bec3784b538422072a5a8c6af0ca218825a7c0ff0a992d3604281c696970844378850703952d260b182c0968f19f43104b45852a0efa5a1c4830c49090612082b08fb30f9421a470f89961c3c3ec4b4181160c6a59fc33304560bc259ec1e103351d264078748967712043114b3993ae1d1259ac3e916692cde1708318966b0dd44fc4b338c9614742544b3185160eaa597c5e90c112cb601f8041075d2cae31e828b05512ca634f8a4c964f0f6c1ec86e103c20662592c28b0c860ab258bc5bd162d2c8e07f839696431a5c2b888330fd7214c3f5427d882e0f7213ac275000e09f258fc0e1163b16a40cc47b18e6a20c43d84b1b8c9e09a41634b19819602ba58bc5350acd2c5613484890c452c4e0f484369623101421a4b0f8a6a1582428c85110a61e2a586c5f30c3d2c2e08e85648fa7018c23f84bc8e0b1c143e984ca96130dd41f1838e960f17a43054b05875a0eac0a1828f051a1c2a581c84d0e0d2c061ad85210d312bfe2028641136d2bf6295857295f703fc2c583910d4a153257cc5e90c612bde36983cc95eb1a7c37b4af393a60e3a578c927048e268a3f1c8490fc52bbe0ee821895db0d9456c4aeb88160eb2574c75b015e2b9e0c5842307b91d6e16e875a95cb0d8c2228ae3866e0b22570c47d0c3d2b7e35786ee8fab1f54265475b88420f6a38ec71d0eb52b762c786c895b724ac1f488fa95b3094c1604ad785be0f7a56ac18b08462a7a569c2e307b52a2620c8a8895a3076c55ac3dd07be077c55a4acf86be02ba566c7b715971b4c390c72110a21bda564c29708420ef2563c65314bd2b161f783e311f928fe16482250595207e51f881e9587105c1e04ac18ca62ae255fc297015d2aee2c98aba957b280c2a64abb823205c255cc6b70d912ade1f78910956b0cd40574ab384ae0b1a558ca6308792abe025849a955b19fc3104757909e1d5a555c43d1553298c1cb4aa784ce0e62552ca7b097a12fc23c8526954715e45354a95952a29b2550c6ab0c412a7e1e08a9d8d520f7254dc47d0c452a66129835f05260b1254bc29507852a5625f84bd08ee149a549c6dd07b92a4614a82c0951f0054546c45b08ba12f2545c9d30c192a2620d80ae9033206441d87e495030a5c5404a87852a0ef2542c32f1507077c0574a81883a0ef253fc363052e0b2253ec71b0f2129ee2888513097d29e62ca8a5c8ebb1c7c3ae478390761e0a53bc363015d29d634c8611106a2056427881494e709541cc4a7184b20e62537c5350ac529b625f84bd09ee124a38cc7191011295e35985f514ae1592535c52b0a991e3e2f4860c8e9b21343a6477f909e1dfa3c0c78f10921e02517ca2f0fc129a6085839a94cf1b74532c67f0dd5298e4e187b894c3164408681708eef21343bb49eb93d61d5a38bc8150e2e20d434c4a5f8b2a1b2a4b9c9730029297637d86ca94b722444c780ae94b316542c8899e94af043400a49bd92d2221c4de48179092205a4a2c94510f200523bdc8310ef5295608f859102e1294e327898894a3245c527c9290df6249a526c7c10869292e35b86c69493193c3654a478de6291650e8804948727743b54a418bee1ad251fc853106528f60ab87978f2e214c3a04a3b8136132c398884d0fa928e61df83c303ca053a2a9c6b30aa6188a51bc6dd146b171c37649e193c210d2519c7bf101b203c4064a318b261b22517c84f100d28b634986f3145728744194a1582260e6a503ca0710a11f063e08a150ded28a650c86309047212441147a18e3e1e82513c64f0c4128962db81ff0bbd288e2448624944307fc21c4a1f9026287642988509437049c1d04a199046212442b4a178dba1ad250ac71f10b9284e2e386ee8f3721243cd4a118ae6283e42b8a0d90921fba505c5350d69282633586ea940f214c3db47958e3e1e523c6c78d140b213c3a14a038fce1e4a500c2330595210642086a693ff026c02c872f10961c8a4fec125073d1ce631886a3075d1c5604d87150e7127ee04180ae93f308fc1c749f784560a6a4fac0eb073527ce123838e8fcf1c743f349f186ea0e424f7c52b0a9527b618d8317044e0bc24f5c84f0f7127a62c986c693cf17a4121828b0c1618c44f2c81313c7214c40f49e18756277e3db89dd90a61e5a4edc0150532037c1e149d9800a003c13b49d790921eea385c00101361c1c42687308e130004385870893ab182c4e9c79113a320ec40c49cf86e60e424e6c71f0f81272e42787e0939300042658709108e1f5a4e3c7190f1d27160c883de9387213c3c647878e5e212c3c349c184be0e624dfc3d5062d26f612a8265002926ee4a3894f129a11a42a449b9844e0bac26dc4db002926de14586310d460eaa4dac28f0c6126ce0a28403136315cc35283ac935f146c2dc85e4935b16cc2ef49ab88fa15824d4c3510869) (ReplayFast.packedGroup 6 0xb7c6078012951b302c00849db97fa17140c780110dbe0f724bfc37311220e444e1879892f71b842d6497783221b8413e497386ee0de4384496f92d2303418b85010acd25a628184ff0acd255e370888107b912d625a856492630d841b48902923717ac4204903951202bc0c583d891d316a437083de919b1ac42b248af917e091c46b489186e60eb2441c373075522060cb84d890ff263c16f82e1001221b6008882a90cb116c2b3485385ba0b7c3ea80ae909f2574170800912ba0b7c170884d802220ba425caa5151921262c68b74908f002c4ed4845814a2b42421c513155d005644e80149077218441d4839913220e2418c875106120be43e882e905b21c4416482b912225ca412c8651055203e44a8824900721a440747fd90da200a3dac8870ff9137e44684de807700ec3da445d80961172228c88108a11a2602486888937144c24d44998a2612623eac88d0fa9137e44184de8027004c26f40098012137a008c01109bd00564bf8014907722bc00a483992f60052418c931002920be4ab8014905b246c00a482b919a0052412c9770029203e47480149007240c00a47fd92d200523eac96f00291ed643f801489b3136400a445d88ba0052228c4510029117e22f8014899f133c00a445b88b60052230c46100291c4e3da87128f671ed43d947af8f6a1eba3a9c7b50ea51cb63da872c8e531ed4394409b9006026a000c80300011c36418870c8ed3211c3b4473f908e1cfa3e1c84d0fa91c1e42687068f5321343d4472f90961cba0ecc7c303b11dd63e187748f0b1f0c3c246a790921a9a3e6c8490f991fde42787f68ebf213c3af4733909e1cca27ac84f09e91cde407873681bb203c06e47f3901e1fca3e8c80f0fa11f7641d87dc8ff720ec41c47f9907620923e7c83b0f9d198642986608e77214c39d46a7908a1a9a3fbc8430d4d198641586608fbb20bc330475f905a19822d1c7fb0b451cee3fb85a28e6f1ff42d147338ff2168a27ac7dd09e907663af81d881bb1cec06e409b8e6e026a397c72f01351c46399809a80031c44000470d8e1a0002389c71300012a562c48b88893f160424f4a8d951a2a525bac64b16e9276e00889da976f00fc5db4b738c962dca5ddc45917752df62c38b7c95a302ac5684a5788c2295a536ca8d14d92a8e5518a5893cf18f44f349ff807a27fa601c57f18452d2e2e48b4a955f117455747d38b221f4a59bc67b166d2bbe0668aee95d70dec575429180820a420a3c03f028d11d6229847488e7114c2394059807a016202bc03d00ad015601e805493ef1444601468b8d6e0f02246c45b091901ce022807280df01140374071808a01c2293c5110a4d14962888524829f011c0a74151808e0542344c33313ed0a6602482988537012414d453b88be14ea245c45b0915123e22d848e8923116c24845178a2e1a222fcc5170d15175623085f88a2b14542ea449b88ba126a24cc45d093101d6022807482d301140b44b1f836e2c7a611c52b028215ca39ac73501352c0e0008b030e791ec63d884148e0f1c1c000405d80ba0b02610c0eb0389307e1e787a78f861e9a60ec78b0f47214c3d14a8581962a1260dc1c701c2072a60cc5f50461305e3058c158d460e4a420c8531081304e079870a98230b7c1ed4c0f8dbe0f6a53eca7d072130362818505062d2da6075838b16d205d25f2c94b17c9302e36f82e107b5302645082471171127e2ed849f0ae11d8604d82070e5e212c3b04c0784c6189a602c0a1013e10a23d8c7b101351cd64188734980713e42934c01848e24325ffc37316612ff62d385a907b92fee04181c08927116c249477187261dc41544bf98112098418c45438d42150c3064abf87820efc0a58abe97e312545f84131806604c25fbc4fd09f212da5fac13507892fce20f841d015d2fc623184b697df093411f88f297db0dcc4fc4beb86d629da5f4c06701a12f9e29585748ba7013415645cf8ba613442e74be590f202ba5f1c2690c412f8612982df06211c0e425870300011f1e42387c697bf01b41644727908e1c9a260c5950ca601b426047ef8c7e125c253c4a70ae21fac3e547198bbe1c643f74bdd86ca111a0b4c0c5004e05a40384bdb93c61daa3edc3911406152a265c7db09952f662c7812a97af1bfc3634bd5848e191c1584b6f8bd218f45958b6f0c152f4e0ae878d07212f4633586ee979f0dd41f18390979b0dcc1d74bcb8d5a15825e4c5c70ac52a0e1e183c1066e2a0a5e3c3bd056a0e725e2c6df04f92f0e40485e4978303fc0ae4bbf8a4202dc34c4bbd8b2a194c03684bc977717bc2f889c893bf277c5d44bb98d3a152a5dbc13d02721c2a5dac24717670dcc1c94bb184fe0f0a597c469165d2ebe029851d09552eb61c98a7d8d4a152a3b8ca7d0ee12eae14a8a38975305041d64ba786d20d84057478786ba1e1c04d4ba583f217925abc58d16f11d2e2c68b568e8b21243a2471f8e3e1d2a398c73101350e361ba8247071a2e8e3c6815c9743125c5cfc5e90c5d2e7608f839a93a7274c1ca4b9b824a0e6a5ccc0e103352e5e3dd879b16612e56045831897271654363471b8e361dc25c8c68316810bb619582ec971f1aa45c6c6fb0d892e2e1128a3893b71aa400780df13b60f0c19b83c0971307e407c85b70bca152c34686a10c152e1e0f48b8587f611225c1c0eb0a95)) (q (ReplayFast.packedGroup 6 0x31ce31b864d18e6251a67bcac511fa33d611f8aaa99e7101c204871096e32dc45ea4cef929619fc37786af0db21b6c30f862118be08cc23c8849128d328e5e783e3199131161018c4498ff17a4638c63d0c15275e4eb89df18e231fc677891719461adc362863711f21bc437684490cd61b3436d83fb19d6249412186f710aa33c640a8b0699df31c463f8c9f993e33b2650c7750e3e3282676c6b70d8a1bc4376839907361b6436d861900661a1413b8507001e089409583c3167a071a63fc913125a30be64f8c2e98e331c4495891517171adc362887918c22e2a638c4e918e231fa675c67d0cee32a64908ca899d3090c3054ca185620abc119827f073a0f0c075813502b131c637686cd080231c465088f90f821f62638c6b706ae0e64362839b046618dc63887bb0ede0aa413f8ce7877e0f0c0f28ce581be053a638c40118e1328649086ed0db61b643788c870d06328263fc6f10dda1b6436d8c9908021a0c63f88fa993324dc0098009002220c24ebc6fb13be13a464c892b128224541ab864104061adc1cc839b046603ac671813507820f0c1fd827f0876275c1544ce38a5616245b3857319c31fac3a04cd9844a0a62639c51d0d2e20fc41b883d0e3e31ca64cc6fb13be13a466c892d14a21adc2c486d319321bca661ccc30d2d337e406883c99bb043c4174cdb8b1203e42db854a99b331b42744cd7801e001c0954cd5840610ea663c4810c3d32f6136839898db0d5c10186d30802320a274c8a9114e32f46638cd51172302429583751166217c456864718da228c1f4834d0ce617a43058813103a205442087850f2a20d436a86d705f60bdc1ca869909d20b4c07981071391332e1f183571995335635b86c70d8a19342cc4cd38de6283c2b84a75869a19cc28e8a7499a31b4c34b8b85906628745c286f4999f11a43064ccd8b6216d42654ccb961233264e187b9080210d2526c6d308022932609c205046e09146094cc78df622ac660c3e3197f1b4c2008357149932f645388a5197a32fa5c5c39b0de20e64019861904ee003c5c54cbf8d6e1b1431b86c70b32193445c8cc10bd232fc63c860b198b205441a8692998720f440685e499830d341ab8c9f114532fe33586f0997b229c35b88a90df622ac36984010af61bdc64cc85b0fe62bf409a83c107860cdc14c82250731277e4ef88bd194a254a64ac78b0fd6300a599cb330f9a215a62bc02f0395277e4ef83a3192a25044a886fb18c2315a62fc00918bd325664a840b193131560048c5498df265c6374cbb932e243c637cc8718dd326664c88ba99730144100815c996f014c32582b0996b148451d4cb382ba055c0288bb6992b277c6528c948697013c1564079869601e417d4c59931e321c62c4cb181fe2cd41c98909048e1bc4376890d0db21b6c33e8c7b801231ea657c6ed0db6264c64380130022203a656c14112fd32ae297854a9953004c00880091059329e0098011001220ba652c40b1931328e48b8a5112422d543768c870cf61a0c36d8ca1802600444164c9f8de23274227830b0731327637686db0de21a0c33d895d190e004c4264c9b8da631f264cc37b0da631f45d44c97850e31f41d54c95874622ac37d8c6d185d324e565878a805b1bc437686cd0db21b6c1e78177038a071c0168507002204ba636c8b518d9323e538839b18b70484087883893bf316c4ef8c8e98c3252c6304c918f72270c4fc4c2181fe0e424efc9df07fa0f8c1b988b71842227c082839113861ee4645c357086930861fe83e306e61b4c1ab8b110f6e1ee43d189c3079e0e440bb8c20990319cc5b54c5b9902316c6458c8f98ee22a2630cc8718c131de101840506ae31da645cc8b114a323c04481210395323e5388c8d107531b66438c6c991b043c1cd4c8b87fa0dec5d4879b10ae0ff461e4c898a3628ea643c6ed0de21b6436d8683001131ce3e6880d18e5320664088fd115210141a48c85840631da641c7c1087532064ef88a307fa31fe56687d898fb1e6c42b86f698f7004400987fc98f308cc1cc4c7788761edc63ac9dd143a2bd45d44c738b12014c325851d16b212ac2a385e498e3080c5e1c35708751f661a487d896fb07e42db858917862df2637c6ed0de21b6436d868318a931a65988a430551316e62d8c691152227c1fe83e70da60d5c3e08b1098db1bb437886d90db61a0c635c013002220ea634c9df118e07dc2c485b7080a319e1ab843b18cb1efc631c80d0bbd318637686f10db21b6c3418c5f802600444a249df86f60ff4101835713be10ea62ec0130022209262dc94d116e30ec46a4c598dda1bc436c86db0d0621b6009886c98a30a1c6284c57928230bc4a94c558026004441c4c5385a21c2a628c283176d313e33989e6989b090c5b74c4b81f21bec4ac85b703f21d2c5e1c51d0e8a2f0a624c699188f1dbc41b4c45887a310e3db8c41943a30fe2008c3d8da61bda619cc3311820f944634c3b86f60ff44ef8b76987305040ab4c378c46188461ac4ff091930ce1f383f311f930c61698af6972f2e5c21a4c2f8df61124616c44f065e30ae2148c29813e0db2613c1e101ca0542612c0830621308e358856297130b7c129829504621aac1e183bf02961084057806706ce0b02568c41716ea11141b08ba702962b425bac36508892b461de83c10d520f6c16f8298955f) (ReplayFast.packedGroup 6 0x24a41ba88bd134203fc0c682af134a13841c982330c821bcc42a88590ff61a5c28e898b0c9a18842f38c6d8a561fda157c37501fe091c2708392831b268445e893f12a624a41ba80ff113a266c33582af134a13846108b3507260fac488823311b61a0433c818d088a10745f980830622072c0e38a9585e20384395c007025d06361868ba70396071c070818d001204ba270c78b143a0b4e36986f2855f091c395413793be04dc4a882af05a5121e3fd879085a70b4c45d899f090e249c3788375132e1bb463786d90db632c462a87910cfa1fec4d186471a09121e1a68cba85a7267c45d893d124e03fc5a689630b121b4c1ba899705a61abc35486d90db61b8c62a84e118e60e4c3c9871d0fce2034243833d069a243c54a88d907d607e42db8c6c952b2d04045826f04b6072c0e380e11071121e4cf88bb124e31cc676858901fe121c54a4c739132265c119823f0c4a243c23c850113120c6c5be843f174e23641e081e1038d2a561c987710f2609fc3a48d0a890f22ec4cf892701fe07e446c8cef0466189428084870396071c070812e89c313842c4892701fe265444b897913462bc432383930f261e443a487e7101a274465c8b61195e332423184cb18e60d341a28a95121e1c5446c808b03e2142428c85e298e70e4c3c9874919721e2c50e86a90ee209fc6398d0b82ae04d41e14cc98cda17ac3054caf8a5a16c42a54c7383e21c5419486f896c719b434942d3933e22ec493837501fe1bbc33582d313462bc4395c64716c60e4a17bc40f0ded0b4e335899f11761624369892706ea03fc4cb8995112e25e456d867f0cfa243c62a823f07d20d3459a859f0f161e4c3c880790f461d243f3878311b232e417d82f700ee0b4c16881cb038e05dc07083cf025e103c00b872f0e221cac384852f09dd2d361f1835719922f3a157c93d12a2265c157896307360e6401986d318e632bc35486d90db631545a68cf1908e04aa3b9c80d0ee533b631b864b0c3e11e44c44b4d9132265c62d8225077e0f0c5f98b3d169932be487834d0dde19ac647c641145931ce1cd8399006629c441c884718e5021e04389ec98e70e6c1cc803314e220e407080e3132e1bbc33d86830616315422285ad083e1452636c1ad0a9e179403b84630a321422157c951055e268c3238c6d121e275c339824319e21ee2636c35712a2323c46c83e714993116054809f06e12e665158692909b0fec21d42af88562544157884d121d2b6e36c86770ddd21361ab83e514990abe4cb826d0cfe0e7c37786af0db21b6c3128c55006a140418c831b06560bc41b8800f013e066c0e3812a826f277c09b894d116e24e4157892306ea213467b8c5912160fa44918c59121608fc31b8adb133a19cc1c78b638f2227445834adb98b2242c1a6823f0c6e193468689849563298c1c749d788021f62436c00910d9213637d895f07c60d5c62242af929a22dc1578c5919d90abe37d8c6d12bd04de4ef82af13ad01ee306881d10361e543f383930d4a2d3a03cc23f16461e443c1879300f20bec17b807d00f604da274c1f102ad0b5617d82f700fe0b54382872a889b113c22483c5883e2e9a157c4e91562213463982af067a0d3422788fe855f13a407f884d156231cc1578b33078a1e443fd844d195d2b2e47d8b631275113631b8d04878b0e5c1c98adb06ea1bc4376894111fa1b6436d83f50d0a11244638507083e072c5cc81c6855f213463982af067a0d3447f88fd06ea32c4226878b07f62b2a157ccaf0c9a18dc07f8d0b047e23f447d890506ea1adc029858b19621e2c3c98791143a1d2438d8159055e04d413f8d070789342e657864d0c6e342c4a38d0d996e1dbc41b8d049a170dd46588d098f221fec6824d0787f630f2682c6f11a0719ac3494caf995e1bb209bc0ff06ea0b4c16882d50fae132c38487150a5e05f409b80dc9a0333dc47d4cf9926633de35b86c4995f1aa43624ca792ba329a639c84d01fe31cc3788c9d0dda318433d86830d9a0dd46578247072611243c583fb0e4131ce33f86f098bb2c8c3c68b5898972f3c4e187b9080210da600c52b19b52dc60048c5c966708fc600403d807e00f40ac4ab186ae213407f8203156113be5a7802109de01fa558cab118c233da558cbcf07c62ac2426c6fb01fe2dc449689410da60dd44268cf90b121bec326895900a6125c59986f2909b1bec625834d11fe0d641a283750da616244ad895510f603fc4268961048e191c1c9878b0f261e443f58a1d0fce27445b084710a5630f42b98841081e04ec2f6870a98970dd436985890df603fc6258c7319f325841238cef99de0e4a639c6370d6e19344ac80530a3a1a5c419883f143a1dd438f86f5055e05641fd827f17e9312e1ba86d30b121bec4ad895510f603fc6258961048e191c1c9878b0f261e4450e87490fce274465c8b6108da14ac61e88410a96103420785eb0b6228ea625c6d30df6213447f8cef1669213633f85890df6257463986ef11921abc36c86db1896187c310803708f2096c4264cef8f16328e50e86f298e7257433f86ef0d5e1b6436d861f0c4200dc12d882f0022022c60d4b7181fe0d5c651887712862524101858919ee338c09d8b71129e31cc6774b7184060d5c123864716e2013c0288cf919e633fe21d8cfd8f6e33ee50e86f899f325cc38482850ee1))) (q (q (ReplayFast.packedGroup 6 0x171c45480f7118d36f62d7857906e637244a685930b7a36d44548d9b11fa05044a7824d072636f42bb4dc98a56152c6e285709b8f1bec67b892b14ba2e3c2bc86ed0b5e0e6c075855d129a14ac2a587df0fd6300c2b888a9092e16544a34dc593961fb26e1c0ff192a2ed26e0c5c118bd36fe1b9828b0ee136f63f9879292ff03fc4bf48198c1220642a44b078c6e2c1a6ddcc610dda1b64342407b81fe01ea6dcc8410f1526ee295853d128e15f44dd4b9786ae10145cb4db78c9a187a6d2c6d918bd251608d810b1289365e2db851d0b0e07fc6d24b439b66186433b8b431b2e1bb26dacdb318c219ec6cb4db38dd61bc436c8d9699c315cc67081569b63190414583af1ade18c25a1c94b0db61b646cd8b4318bd36be355822d0d920b0c163858f018e01c26cbc94b0b7a365a6d6c1f902ad36ae1fd87218e4220126d4ccf714be1b2c49589470af236626b4c4971ad135ee32083571af52c8624b8b209b4f099c1ce4da58bca337c34c4da386ae32da6d0c51d0fdd367e47e834d1641367612d826f09b5366e4a586770cfa317a6ccc497080a35a26cbc5c318bd36562c885648807100c6c9c1f3086d364632986c89b1f280c1c84cdd99ba23fa6c3c3331b0d363612783929b17063c1ee4d899752355e6ab8c029b0f08ac1754d859ab6178a6c1c373080a0eb26acc4690bd2125c5358d590fbd2bee4e189cb15f53606019812a9aff118c25c4d7b851610146bd4d7d8d160f0c1fd827f1af710ec31887f90f7901ee123807b0d461a8455e83929af309fc5ad4d77949624fa03dc24700f535d62db81f91ae316242ef85b701f235c261cc5b701f230e46a74d73844a107414c4d71900e272c6a74c398b121fa438f81f9187135be3fc879c919b233427e8c2281eb013c07a815c9adb14c429989c89ad70b9c118437f827e04ec385437d86fa0dfc3834d698c8635a435186a11662355c2b84d69851618cc41488270f421fcc59886a50ae1359e23e86231acb1acc2b24d638a3a291a6b0c6f31abf28ac3484d5d8ff61a4a6adc745101134861cc839b04b234826acc9e30c5d0a9e0ad815d026a03ac1e1839d04fe08cc153475388d2192430486a10a91197e1e780db079a0f3c32f81850ea6132a6abc7f30f3d291e52385da9aab230464687fc9aa72314090883094d715fc5354d518f9e1f926a7c57f13dd33761cc839b0066096466e4d4d97e6112264dc37b0816326c5984d4b8a5e15326a4c1cf0bbd351e1c085ed0fed0e0e1c1852f0fed35163eb85ed0e11350e0bb81c486870d0c20384349a83074c1e74d3f8a1a1a4211cc5ed047100f601e8c2f147534f64c88975112628ea69dcadb0db619f44ef4241809e090211ac23505060aa2628c3ab18a20eb2230c5f508c134e62fa86249a6f013c12482b09a6b022401c418d9992063433887c29a6719c4336860709961c4c29780ef0a9934c64cd80130012004400a4d2f840610da436c98f10d931ae36d86d9116a00246354d2d8db21b6c6534d2b826a2ec20fac05103ea0572694c6d90db632a264ecc9d11fd349e1ba8c209a4b0d341ab88fe9a47104c2088730847308e43054d21821e04844a24d1f848a34763848cf298d722d436c86db18d5346e0fe85e49a330f9c68bc1ff086d345608781211075344e2d885de9a2320342f14d0f88be118435a4d0d868a0ca415486070d25342e28685e29977146c2da85da9877152c275854c985f115c229854c983b0d0c1ff843495bf19fc377473b8a5a16c439d472f8e5e1cc43e287070a5e152c2a684eb08e90ff60e886f685ef1b4c17b42af8da6103437a418d9992184423687c2826f2b7c312402d826e238c47888f711ea063401688e107fa228410186f10dda1b6436d89df0d0623741f282ae93bf23bc65d402d91c623c40c688e107fa2394617840b11e20ff41bd88a111be03fc01688bf07d632b2016c8a111e2237c07f88ef0de21bb436c86db005a0fa446e8c870d06277a016c391183a00b21fec8a10df623941018c9f11be30ec1fe4d09987e3416353885687fb22fc15783e511ba29c41fe4cd18242330e13583a087fb0e641cd826b19850abe1fe82ae993f03fc625c3e318950636471818d11be23c44508d05193e063446f88a111e21adc363857904063342682c8e30df62394101858919a133b61f283e707320e6c46e88bf0066043c538880299a31adc2958c3f10b61fcc40685730bbe04d42db83c3117e0e641cd82250066330e0878802831b23c40c688a0997700244efc0130022200a0c6c18d13be2392620c6d31081277e07f8bcf078b31043c5418d8df632ec1ba86fb19ee063443488ef089a23741e288eb0a3a18dc66843c58c6e1bec07f864d17de0e5465d8d08831b23bc43483e90892113c1e288dc826f277c09b818d134d281e1018401055f30fc5038436831b24fc4a9818d055e268265dc33d089d32c60fc85b70a3a330a5c0c3fb0de92d36135825917010abe45e85890d6e2274157852b169a1f7c66d88db18e70e641cd822500662e060878014969b1fac50e8afd187a04d454ac3fb0d150abe1e18b811471063645e89a1125203fc4a9818d169a25920c6c95312520dd445e89a101fe24fc44e899b031a0cf41a68911055e26942708c2107260fac119844511b610745f9808306360c440e581c70cf22a520c6c9530da6) (ReplayFast.packedGroup 6 0x1be442e8859139a1fec21d85d90d2d18ae202849b851628a437c43a9929621e435b849b0d761af449584050df2217442a885b10b21e8440a87f30ff22bfc4718c5f11520ea42bd8581129a251c5de806d0fa6118c23e84bf1096253c06786390bd2280430643a98df221743d0885b0fe6317c45488590ff61fe44d883a9075618ac2b886a10a5618bc4a6863f0c72251c4a7847d177918ae13f84970c56251c03684bf0592146419e869687531a7c35186a506e60ea466989150c62125c31c8947129e01b413384bf154a033c1654c5f8282160c5d486a50ae5183e350860e98bb03fc62e474b81ee1d2a57dc24718fd25162c18d2f0f6e1fac50e87ef8ae60a9e34e86f682670a9c4718c5f1b3e251c28e86c50d8e193c2bc894f026622a44f4894d08d214ac3f74133854e238c3098941128a0d4447e813313822452099c613128225141a888fd026636d44a641338c2625040998203054e238c62f86c50c9e253c36385791b3e251c28e894506a223f42348afb100e17942d78c609b3f317c15388e31b37194c3624d9786e632546104c5f854e238c30989410d6e24ac20286f910b61fcc62f8d97128d317e28e863f18bd365e3298ac70d9622a42c78c031299317e30989410d6e24ac20286f910b21fec3548a090d212516309894118be251c28e863f128a1adc49584051ae31a5c641ca2b0df1251662f89470c7e147430989410d8e15e44a288a904062b1634b8d1110792516363857918be251c31f851d13d22512099c61312820fc456288c7026619ec6cf4b07960e1a5a519ca330875317e15388e30c2625043298ac71152080c67b892b080a33fa619c51d0c961a5a5c3c1ff020a10f4590ca63072127ce28e8b208ea70dcc4f942a7854e24ac3a9894d1b6a36cc5c3894f1b362d0e36d85bd0dd91d4e3098941054e24ac5a18c5f118e07fc3a9867f129e17a46bd47538c26250462f88c703fe1d4c4a38357186610f43dc89cb1ae2253c326852b19b636a44544c5f9686317c4a78c831b2e367e4a58c610d0637026cbc94f1ae30a9c5c3892a99070a9c495867b170f313c47e4753968619ac309894106ae14743258d970b0e1a64463883518be272c40a894f0ea62dac2d782431697318447e4b438c262504153892b06ae1bac09986cd118e10140ff8c829643161c2f242a78d6e0a9c31b86c49377272c2a542a78d6e26ec45486c70b2a251c28e82a70cd6184c4a083570d2e1adc3638579107a20345a586f09377184c4a08203054e19ac6d986f1026625342d78d71118d0a9e35b86c50d6e184c4a08357137623f415388a90d8e27a42ca894d128e365c28e88c70d32318441a8c5f0b5e3732153c61312820d5c15389470c9a253c2f48693106a20546e942a784061adc1ab851d0b1a014c34c883f139a1c7c3ba843d02ba368c153838b122926ee59089bb128d2c86309894106ae19344a785e9198a33a24ddc6b70c2625041ab851d0d3220fc38f8775137622a4101858d00a6368c153823f122926ee28e86b70d8e27a42bc8945929a14ac59046138df62e1c4a286131b3e238c32c858f1375184e6d986131685367e37d89451b6619ac5c386370c9e194c4a789470bd2147424b8691160f207c3174945928a22a42c18b87129a14ac58388e30c9e194c4a78ddd128d2c1e4a28b87160e19342cc89ba960f25344a288a90df6253c5838915048e03fc6cf8d4f0b5e318437886ed11fa19ac366834d191d367e4a288a901fe1f7c3f48a1d19e31e5465ac39317171a7c3794b07929e2e1c37d89450bd225344548637160e24ac1458c4f11fa31842d786311042272c4fa8d4e960f253c5c386fb128a17a414e894d115218dc6e38b8b07360e642d780331a9e1f944e88dd30cd61bac0998cf093771bec52586c712561aa465a49459bb616544a38b87128a253c28e84971bbe238c2c9894d0a5615e431b89bb0cfe367a4ddcddb0b26253437d8945129e317c46385b70b2a251c28e85790dd61b3452349459bbe238c6ed8595128e15e45c386fb0a3a26ec3f287e313a220244a28b070ce623f46308b4b8b5e176a4a2c233048e090c48a88fd14e225141d049bb9bb6164c4a68595128e11a42fd852b0af21bec4dd854d0b5e16dc07588c7169636ec3784ddf9bb6164c4a6852b0b2a251c5c385790c9e253c6eec4691b41376e5c386370df6292c363892b0d5232d4471864f0ca6253c4a385e9092e16046eccdd90c5d32d65c38637051632d44a7864d128e125c2c086351bb3209c41187f310ae375e2b88dd58d3a1bca6e9c60b0466091c1cc8914996b17a41458b870c6e1bec43b89431292313c31888fd104e278c4118db5101a20cc42b86eb129a1be4379866b0af6104420986cf0da21a4465d8cb49ba313743424da58c12353640b88370d2104ce4a586f10dd617042e48da4825b04b4002813294ef373c6a68bf3041629dc2234dcf84260dac2274dc781d603fc1cd891498bf317c37686f10db6366a62fc94b0b8217246cd8c5f1b7b1b643754b878df633dc4958dc7122a0dcc6de8a791152160c0a08a5d0b1e253407f852b1b122e1c6704797875e1e5c0ac4dbd928e1bec67b892b1b8e24545c78a5d092e36f26e5c94d0b2622a26e4c5b71b9136f62bc86ed0dd616bc6de8dcb129a041429588c70ae217043f68d9b1b9b272c4dd4dcb8b26)) (q (ReplayFast.packedGroup 6 0x16046ec869b0d42334a71ec9970cee19f462a4b1983b62c6271dc0530b1a057271cc6dd0dc234c271bc335066e08c271ac25d073138ce1f683ce8b5b14e407085ac9c27384c1d740ed848e0de407683929c63181c699852d0a9938be28e85da9a8b17ac6a241a7829229820d0c1a1034e179260ac5610ac6118c0758c150c1911ce38187c508e538b60ba81dd02e12a2e2b1856101d6118c545839686430c843184e2b847a093c4b987071c5303c41c84e27848e1842712c2131c49254602a89509c4b082c0574e23838a0704282808e9c43084422740b9817202d42f14e1f8e3e056270ec2c10d120c4270dc33d05913866101843c9c2f08041ac815b0d321fec3a34e15850e0a0c3854e13854205626b7c6430282161424b8e130aea1a9435083af1ade18ca709c7f50fe21e843fc83af0d4618ca708cdc51a9d383e38f885c9c1b1bdc52285de9c17215440a860897332e6437a4e0186e627343ca87a11c0210d2704c1190ad1381e32786c89c0b084408c816e9c071ab42b24e0187560a7c1c74dff840a10f25cbc405172e0d5c5944dfd8ff218d26fdc7f90fc937e607b81f717472e8c1cb4df78d6e27a26fac7310e221c1c4b980ed072137ce35b8df18c9e1b126f7c46900f537b628c84b69bd7191c12382a89bd3101c2048a3a9bcf118c2b34de58ca62b726f1c2030bbd37860138033058d377e28e863f0d213776130808906360c4433282f09aa318e430544ab9aa212aa4ddc9bb100d051e06a81469bb718fc24b84a8893f203424f85489ba71cfc0a34b9f8c722e7a6e5c63915f136ce50f86f297032e04223405580aa254a6b8c48d0cfa13f4630c6ef0d5e18825d8c51d0bc528f651e889096432c846974a958df228ac6194a2f9912250e36786f490ef283431547ef8b8e2f42315c8570df1184e3cf879b0fe6215c3f7449b945e177a233c3bf07860fec09a8a110df1060e21283c0826705cc0ba80df02a1015630989410c56119c02a8183026610240f983a90bc61a3c6d987b708750ea667d88048307119c31586131282060c24d83a910092136231861e8937178c2ed82030b62372a1d4c6d11945060e28e8db3128e20142ca858f115225341018d1282670154233862b0c26250409983a90306251c2ca858f11522534101849b0d9e1bcc42e885b139a1fcc4068afd1806178c09a892b0d1e21341e0449b840621dc4a1894909362bf4601813512562ec42f18805143a2a5437c4bb190ee250c4a48db319121edc24c449b8fea1fac4e68805093232242f141838c7e015609984670d8218ac3098941075221dc4a18949093607cc10181ff040a22a42ca8593128e253428e852b08ca1f4438887310e4e1d3402a81830f851f4620383471ae111962da8465197628bc2a441838da216c42ed88050fd61cec57e80db03050156295851d0d9e1bcc42a885b10b2272c3e887fb0d2e31841ab84ab0a9a006402a449b89361474290851b128e16542c788a9129a36cc3db88050932177c2d88877128625246e9885b10b21fcc3fc8c0315fa24ac09a813f147617bc5d886309ba71be437984090d9e28ea6d9c51d128e163c4a685951152146c2908877128625243f58a1d15fa04fc37c8da58de6101c6bfc6cf1afd1f3629585708937178c40889cd0932202c3fd88090f9a1c7c4028a1d13c62b1437c869707f61014204833d06ae0d4449588e311fa3694026849b128e1654454815b026a1a2a24dc69706ae238c348887712862524255846309da126c4a7866d147636a636886f29b4b0b24165827f04c62be44a74c618d2e0d5c471846308d2253c24dc6970d220d443358c0711f9126620383470875119e309894102660ea43648467128e194c47183570c9a253c2f48499080e10241fd849b125618dc3158877128625246d28c6119121b3c3368c8e98c31b443798c6110b136963098941158a0d5c203840910ee250c4a486971b4a20d437988150d9e1b446d98dd2958b14845624b07826a05ca233c1330c26250424c83a90d9218ac28e8407081218dc43b89431292369437986cf0da22b1434d8a3b08ce253c32788e306ae125c5834ac5840a0d6c5624da590b6216440687fb0bc610c434b44998266184c4a083a90d9218dc315849911c6194c6d444678a3a17a433884671b491266099861312820ea436486370c5612644a7864d1b511266309894102660ea436484990df1373668887be9aff1b4451d4d218da21bda24cc3570c6e217442a8859139a1dd440a87f90ff610ec0ff88c70d2e30cc3498519128e19cc47e8d210bd2245424c824717aa18340268d7e9b8f1cc43d483f89b77045c1cd4db38ce228ea24dc1330c26250420283a90d9218dc6d98dbb0ca6126c4714dc195ea2cc26ddc1330c26250420283a90d9218dc3158da99b52251a6dac04d067a0b026d9c4050d3617a437a894f10ba216432787a10ff22bfc4714da98df2125c42d88590fe61fe42b88c7f8d4218ba315c613128204cc1d485790c561b22514c11d0aca00ac0b848798b7a158a3e9c8570de5126631b8879092a1264317864d0bd2253a315c63710ee250c4a48581128e1934329894f11c617a41ab862b12561f4c1fd8409080e31fc42c86f30d9e1b4464486971066278c5144d9f88fe2c2a644c521191131fe2f48c618ff228a6318827f077d280668286f28fa7) (ReplayFast.packedGroup 6 0x171433c8012982b233416f80071e723a9c60a85610b8a06dc7948012982b0b7c0068007091e13fc27e8501172a0c5c1148a85065e24c40e383d703c61ad435b8426919b0b7c0068f3918222abc1ec86dd119a1714045818b023204942b084ff09062e5418b823304a62e9c4b288f7117a262c49489a51e96368c3b689c3102a30527a5c6470c96261a424c8f7117a21244c54f4988ee17142b04f4788fe048c2b24f4581ee07dc5554ab186e62ac45884f438dd6140c3764f4188160eaa79fc5bd0b86326279ec10112e53cee33f86db0ddd3ce60c886e115ad26ae2c789aa9c6303fc6c68e3107253cde07f854a9e6b03bc6554f278dba2b6c377867d19313a0e20c83d895970674646839b1aa638d449d8e8311c2191c1cc81211e4e23ec339834d046633145654a7588d229d2799c2e71e513cc60c881c69e5f0804028815a9e5b1b7c20c82e507b53cae4e58bac9e531b7c1ef4f27821e09644184f2585ba0c42791c6e11e4306441ee4c0f8cca303a303c5c10dd9180e202840112561b7449f41558a56353c57e854902aa181c30182b09e3f101449d4f1d9d5e0efc118833508493c6e12282370e113c66202893e9e2f32345398e8b00293c5612c826b00293c4e4668e389e2303141624f0f8f422072786c19103913c2e2db81050a5615ec3ed497b832225ea73ec6b30c3d385e033816a945f14345174daf8af639f26bec0511b5d35c60038d7094eb090c53a4c7f8d5231fa255c58709552e260068b8892af002c4ab4d6b8bee35aa617c6b71af91cbe617872e8cc31434330407987ea01e26d7c5211c2d2e1e1f88b869ae308a46d74d0d8c8e3432658c58b196129d63258a748957191425544919ae21242644c50d191138560208e1488cb161c232437f807e0dfa425ca7b10953c1e21f8f069ca3002c728447388a611ca6eec0071bb937e61f88df89adb115c6b64d598c7e3562784c29d00592a0e7218a82975700345d54c359be630d25d0c6391741211e002884692af1b844ab405d86ce0172597c63b165d3a763288e9c9d271944749473b8da21cea422c09f1089345608b8d1498f7242463d4c55932e315271cc6df1c710ffe21a843d07fe08143884f0786560ef4782c22b05313c0e320835705513c0606f81728afb17a429584970afa11a43198dfb9bf6153277fc135009a03ac0b84ebb8d5630da58dc0611d762c6a77eca6d1d0b046c7424efb8b26001435b86ad023a01845148e2d02a13be6355864d15353bde17083de95df01b40ba84bf15de05c277ac67b0dd53bce0a085831b592ce659c81569de309dc1cf4d6f851635ba777c09f00ce3bb60a881729dd7376448e4ee99bb2261a330c68d0cc13b9e3dd843a9ccf10641ef822705d5255e0cb800f000a13744ab8e6707bd31fe54e83df08320baa2bac63f092e1fac4f18c7f0ae93b966ec89889c9b0dac7264ee38cfe0c6a770c12310713b7e07f84690a993b76322851d1da13b6e20b83be9abf357c37c405d84c2017276cc47d161b19445864d3b8de234ec3764ed78db219dc3754ed59046215c61e4c5998b2242a718c23d1c613b4e3ca88109da319cc6a68ebe9d8f105c36e8ec694ff02a45408a7f000a053a51cce43147129fe050807114fd3b3e14b8421077d3b3636e86ee9d9720345d84ec98b862d52763c27d1d8b03941e04ec38b921bc2760c5c119d53afe12686731aa13af637d8a769bc3111c22483631c49376631f8dd8986b193c5248df104ce369c3558de10c4618842af8c349bc3001c0138de11d770b2c196829a96cb03e45b24eb9822616625d5c00f17553ade29b8566999f18ec2f48cce8a3f147c2f14eb5831e0722759c6f71d631a742b84eaf878607941df4e8793ca18ba5aec8d702423a1a255c4690a3a12ac5ae4ead89a63a22755c53b0d69274e339824d13a63542754c25504ca117a752cb1509123a942f985c50b7e0022753c5650ac613f42474e43808e01241e1436f8586390c1b74ea5962a048c3598566903f207c3494ea385d62712750cc031d3f28343e94e9d80ca120425d4e4b8106071a5e2cde5134103960728e4a9207105c1e083bf052e0a5473b836506d602bc48181e1178a0baa74dc27f1b9528b631c8a2c9d3321543794e9784460a4274ac549020e11d234ac66b0d293a4e032826905953a4627d85269d1f14ac4dd4e8d93a235424ddc1ff0b6e26ea745c1211d09320e64186929d1313742e64e87901e043c46b4e8584ca0e82741c8c5191a0e641cd82551aa534163698c3f06f63412740c5af0dd939fe27f84929cfb14ac73ace7504fe119a73dc95f06a2242a73cc96106a2243273bce25088939d66e58e57104604d442b83c11ce70fec37c4e71905e39be37d80149cdb257c735c6fb134139a62058c3c9ccf0cd41754e658ca633da731c417088d35462f48d50937726ec2ef4e61859228fe51f829a9cbf19fc3134e5d8b6e383272dcd050de9396665187de9ca32fcc72880ae9caf372c41388230fe6215c72acdd50ae50ece1bd840b0765394e2c1857b116d39460a683c09c9f01b41654e4d80d60b2a330c661191110c61028431079a088418f870a9c9707840a74e49823216442b44e478af623c26f7c58b0c9237ba722c005001e09e2721c2c3018e0b1a720c10501ee22da71fc3f112c92dc607b839091a7234c5b84dd9892e)))) (q (q (q (ReplayFast.packedGroup 6 0x95c129868486730ce42fc44c18856243473c892512760fbc558422d885608b464186770dba17dc35a84dd035e3d32116c1af0dba29cc2688f430b921bbc335867d0a0e13fc27d8f4d0d6a08b4114822f07b60f7c0c584c10ac21b042c98d70898310ac2608f5f1dd113060068007001e194c260812f0396086c5428f109e9b29cc0078f4d1ec7379429d4f5f88563aae31c8f5f06a239ec4828eab165d3d7e31c8693106a20547af83d712162cbc4824f5f92462cbc48e47178c8a147438b4f4d9dd235ae7758d6b07ae33126b5c351198b37644824c83835e1b7400981910b820f7c377822b05c62bce19d868495a70fbc4f0c37309f33afc1268af287af19cc1eb408594e624a44cd81af1222021435785f5045e26941ed8ebf07f63d42042c99b035e13e44d282570c9e188431184ff0d0e0b9c6078f291ad638dc0c58295010a109a27cc4f9010a259227cca731252266c0d789111d7e20743ca824d08560fbc79c893f0d6e13e228bc9e1067513e64b283511e9a0f5c4d286ff1be10f5e75f863919890cee12b864f06dd02164cd81af12223d340068a7312523d6c7af8c83067a0cec5448441010a2b4c42a8859102a1fec75f8691134a147412b864f1c9a262a042c007001e38e41eb8085038e07042e284f917d204ba19dc00d1cee0a4c17183db06761b7c28b4f5f9336003431b86390c7e26944c582570c46393423c86211512303c3434f5b9b9e2a246f04c8394e624a44888f4d0d2620d440a8ebf134a095c32786230c4213fc3438c0f07f6320a7a6c66b0ce62694513c257144d2b4e4cd800d067a39cc5698e769e933afc40b88370c7219cc1a886929e730dcc1c74f0f9d5e3b3c0574b6b96d61914755c817106e311e28e8690984b075c0ab4b69998a35425adc99d01fe22e2557c9dd17fd298e53189ce93c309fc4f049fd99921c3a466c8550de91e363c681568663311c34941af80ea3ce416f89fd035e0cc429289a1134a269c4668be1062223dc112825912522abc581893f0cd62d6c108844507f63c3c57d4b5b927e22f407f8bb50f22274457d4b038d6e3b6a557cf390662149416f89fd119a0c4412c892917c223dc0d789a50cd62594521c3571263191c6628afa919b003479c82df13fa06bc19885250cd60c2c49888f7119a062c1ec83df150a38e428181c692630cf44d28931073224a2498c64705be091c4988cc5155d24c63b6881515f50cc60068f3905be27f40d78319062e08cc112825904a60cf44988b03134a269c49488f712ca0cc4521893f0d6e2d6c0068f3905be27f418c8229184a08cc18b833d035e269412c825311ee24c44b285e90c8e269c03a89a119f61dac3c587b70fbe204c419860d0d2e118c2348b69131530960098e390cd12da628c8929087607a421a85090b5e2a642ec859516d22eb2521c40514850cc619885f896070b7c00689fd062e24c436e831907b60cbc1ef81e3045201d479c800f0dd6109c38086b71d552b3e07f88ba94872cac5218bfe955f0aa4305827f0bce08c250fc10701e62c0c0a349fd9e72022c6128aae919b00345f08367159d06d618b83110cd608cc30540759e9a269c7a680751e92379447b80750b1e003479c89fd1e9a06d435882df07b60f7c0f18c25035e233418b866b07f624a44d286f9143e2bea6d1c96506ae3d6a466c58f150a0cbc4664c15908612e2466c0af018e033c42184b90ab215540e541af84b6305418c40759e920b7c0068f3900ea04642c988cd0d620f6c1ef8c2503c606bc4248317182a368a7aec35711bd3d6e47b893f16de26926d1c5930cb21b22424c1e3150a0cbc05780c702e906be61282df001a2f845c48da280eb003479c8075155e30447a482df07b20394358818b035e1b347a68f4f10920f0478c87c1153121267a6807518220b7c1ec86b1001a3ce4557818b035e3d3c045833d12de2f8418880eb046621220d7cba712de06bc2224c49996e14746244075984a0b7c7ae8319044a01d40068a851eb6078c19789311e923d7a7b0c8a5123a32dc46f4f5f801e28e42134f5d80ea00346128a851eb6078c19780af06ce0b7c4988f4d1e923ce460a86ff0cb21b1254cca9908753d6e16f8f39038e3ca42e28012982b19e460a4f5986e62ea254cc203117901d661282df00ea2a6418b83110c321962612c2df001a3ce4045808300262a242fb8f290dbe078c57484271c6e0ce4187866895330b7c0068f3904a62f84612808b002617dc7948e371eb101d616f800d000e3ce403a825317c23094045807100262a647948f5983c602ba7abc35719fd3d3e6ec895880eb01d47a6cf390dba171c37785258d0619ec00940759e921b14003807505be003437f84411512020c068831709f614927a4c6ad0d5206d42c786bd146a27ea4fec25913f93056340801293f737644c541b99bb223aa0dac2df001a3ce44668f4900262abc2fb8f290dbe0fec0f186b50d6e27ec6d181b51e9a0c5c11982590cf62f840da83170cd6305423186b71eaa3d3c47b41b5837206d42b14da3865e368a7aac6410c7223ca7a9c6111ea3287c37c4f4f9252269449f86111e1f0dcc7878b309e9b0b7c0068e370622368e4988426982b15840db856493f711f46d148cd85be003479c88cd182a096c2fa8e371b46120c00986791e520c640f189fa9b4717d412d85610c4a) (ReplayFast.packedGroup 6 0x1edc50e896d1116190434b86f90de6101c20486cf0da23222429c53708bd0dbe4cd8853053a02b4484888d073238d41cd827106dd22363208a4d111a25741ab80ad015624dc213840519362e5c4a88e1f0dba360445a86ef040619ac6bd869b173124265268909111a25741ab8853053a264c3398ab1189a24da558c4d7099a1a1405680ab07320e6c0198277044e08941df84250dba0f7c58f86ee949b22344ae84d509ae13341cc839b15e603ac089810b021e263c7298e8f11a50dbe14c836e911b22343cb49b982360e82429c79710a62574446c6fb1335214e35b89370d52223405680ab014610ac2138c9b12a20e6c1cc8a9d07b600cc070885313711e5e26a80ad0156135c266879712423d444ae8ab111a6293449b8427190a1aa45cb8c9b07e62544484899b153a0f6c37686eb163e0c141cf4c859ea225745268937080a0d5c64288b519421b1a5b9ccd907852ac65588a4b1ea225741ab8797124224dc2028c851b7622d2558cf5112ba0d5c5588937080a328464288b495631e5c4908dbb19ee2ac47a8895d116a080c3cb89210af2260c1cc839b046603ac5b94f519ea222d452689370f2e248414e80ad0156028c7b3898f073228545cd8af3042e0db42274f67853a135405680a309ae13346528c3912a2234c1cc8c8d07362bcc4cd8e3906da1bb40de844e9ea3293449b8797124237644c18a5f0c6e19344c9828b1b9620a41cc877514d208cc1548af3069a2422526ca4b149a22d4650c5951ed529363cb8921149633dc26a84d7099a054c7a888d3156207e45264ab18d6e2ac2526c797124233dc52585790c6e1adc4c18053149a24245d8834d194220427a8c6b7191a0e6c1cc81210faa3ae61128a389563163c3268f6d131d29361cc839b15e629a475c47978f2e22d47b88a4d12ba1e5c45a8f6707f624dc6ec898314be18dc32689930bd20a2c3188829088e1dd419e8dea8f2f3d9c5268f751ea224dc205888b0a161e5c02880531a46260c3d4858f131e03fc61c8c951b2e2ecc11f83f68f2f24dc0a083730af22ac4145898f01fe1e5a7a8cf6707f60a740a986b7015a02ac1e08f51077d3dd65258153053a144c0518511126e0dcc6b78141130636c42f489931ee7193453dc4b714f612040374f679ece22d478889371ee33dac7b7c59514953db66d789929ecf3d9c7b5cdd913053d9e2c18153149a257414e8f63126e1adc7b3885d10aa1e544e588151ed6252c1ba899b149a257435b896d1116142c5c68a4b0c9a163c4c9898f1c622bea7b5c6b7015a02ac5818f5115853d9e61e899b1d8e25427b1c3731d562ea27a8c14f001e0a62526c357099a3d9c4cd8f6b121229341f189511c723d447b14a4d86ae3dac484899b099a293421a89510f7238e440a8f629ed70fbc7b4cb29192210d27b3cf29126e1adc14e80ad07f610044a8899b1ecb289c78283be9ec71bac335867f15f6264a7afc357086a1ee44e187b7143a091c7a6caf5071d3d0633884ca9e531014788cbff1d571e6c3154e7f826a15da71bc23f072d387e4ae84d509ae133448483ef07e624846dd88d29a2f0fc468b4e118dba252c4b6888b0a160dd417b8b09179e0f8c20086d3079e008c21a843701ae10c26c0c0ad0156135c1ed83dd05d62c7c113839e9ae302d40f9872780ae1c9c388461b840a1c52256c5670ac6186c01b84ad091d0c0e18183de99070a2c1d84b1186f63d02579c25904d61f52569c3991b020e6a558c5930b1e22d46b78982944f1b741ed4661848e0ab22fbc513014614442c784b714f611fc037451780da29ea260c373080a0eaa1b7c3c301be1f5219dc5c90b82004a116c6930cc21a42042c0850dba08b41b7833b099a135c4ae86fb0dd61bb46f8868505be0d941ef81b3089d0cee539800d144e245c0d788ff06de130414a8ecf168a0cec1fd89611ea23afa260c00d144e24b45398917035e0dbc36e800f10863d3c2608c8309ba17dc7b186b48983194c47f85c90dde19f427f84fb12c212dc5de84bb1d7e0f5c2bc858f1156013440e8e7b01fe050470f436f94e6003435586ad0d6e25ec0d78a2711fe245c1b783fb0df2215440a8ebf12c2095c28b8e370cfa19dc21384c1194d289e37d8f5a92f71adc36e84cd09ae1354490895d126e1bec6ec8a370dda260c43685af0ca629e445a833981fe3844601422d810a1b74539842b045a1adc19c80ab015a248449b8427080a1be4608885d121227341a883ef16210ce611686b70d5a1aac215836f0672095c28b8e370cfa19dc21380130983079c2e0897a86df06bc36e8a9d07b60644113822b05ce0b8c0098f430d760dba19cc1af045a210c35b86ad0d5610ac36e8a73000e0fec19c86ef0dda19ac35d86bd144e158427f868505ce3ca40c584c0944f19ac2158a271d563ba2513ce7f096e29b40648e9086730ce41fd81af045a1adc355842b0dba29cc2e485c100260b9c7948669031619ac260c4271c6e08cc2608f511aa108b621586dd14e608b437785c70b92170428b8a27190617dc173866906720f6a513c42b09ae02ac0568921131e264c6d78c99084e2b4c60889088a2f17d4513422d845a1b74539892109aa02b405584d7099a10ac5588c99084e10141b98c1112121a141a883ef0a2d2ac626684d7015a2ac433f89931bb236bc4c18de5131d2ac614a8af28a0f)) (q (ReplayFast.packedGroup 6 0x9ca241c48909063aae26f8ea58022004c22d4e978f1a0e4a73ec0eb02b139de2df85c518a912162e284849ceb1bb47a185bd18a9399e56f88fe9ca311fc2b44e3f80261ed2471c3e311c5135e1f884af09ad389602380490779387e599838e9c371bb433d85c110d938464c58a651209383e2e0867b13bd378613f83fb077937561a88e189b9b162c76f4da788c630526bdc5c3194d34c629a89de9a37080c6e6843696672fbc59988dc990f16bc2f04c7f8d661554312433b88fa39f44d540a381460cea5f9c0a31eb52fae0518f0e974f028c5f5452581461492424c0a3109106be05181ae80eb028c03a4b97814639da58cc0a316312e260518de095e7028c75e49038146240a574c0a31ca12b460518ea494ef028c53b4abf81463892226c0a30899002605180088023028c0084ab58146321a4edc0a313b52a360518a8c9513028c5d34a8581462e22009c0a300252a0e0518ad093ab028c5f9499b81462a124cbc0a3157d264e0518a82931f028c55a498381462ba24bdc0a3151102be05180ae92db27541c7495d8382072c2d4819a92972adc4b24485824612142b449379c7e236a490c0a317fa004400484df1a1d23be0518c0b151a002468748d381fe2d9a45ac261058a00ac01385689117158401a85628fab16f42e18c548ed319b451d45178192033c164451388820f02288c6d90db63152285c6d91de91396240845a89af0f8c1f78951121e135636e8ade899b24fc49c85c7118912be4cf88d90b8e269a0c1c5df09ca178a0b4c9a111b617142df8d3082ab171c2de85c311a502ae20080aa815b1c7c4e683c3077e04d41fd815b0876013470d40ab87c610da051c9970146257447785130a2237644c1865302d222d410180ab0b06263c2c784bf1572013449b8141080a056c70786f88157028c4ae8dd9130605a445a820302aa25b4445850b0a5615ec25780ab0df202b442e885b10b219ac4e687f3101a1fe421d84990ae6178c2ef80bd0d1e04fc2d8871119121da436785ef0fba3a5c31840ab814625746ec898302d222d425789370d6e15ec295820301560fec6d783c1132604d46728ce1172e03fc49040ad814625746ec898302d222d425789370d6e15ec2958203133602b405586f910b61fcc40685730bbe04d42d786ef0dba060a257c40510ee300a0b4c8ef0ca6165428b41639a9a2cba051c0a311de05a44cd86fb02c508be40a8ebe82c72e3c37540a38146252c4cd86fb11de135c266822f17ba1a146f98937154e102c25788b51d56058a257c99b0df62bca117c0a313361bec47780ad015610a467b81698ca63daa051c4cd1c7208bc051879d0f361fe442b84ae814708bc4cd86fb1af6133471c8d811a3602b426b8dd51026028c33f82eb07b60fec0b18af31169058e49b8f591241028e05188ef13361bec2668e391b02346c2158e1f12f61354002808d0d5a35ec6d3866b09ae264c34286390bd235441b28bdd04660b0c22782c1036a194c0b4807107aa058c07444d591de266c37d84cd1c72360468d842b1c3e25ec356822f1af6369c33584d50156135c3ea819907be31fc182830114ca0b0c22782c11326194c35f81690056260c2b28e109c3f08bc4cd84cd1c72360433586fb0dda23bc26b8df10d8e2e344c985d50ca61ad44c185511c232cbc4c74dd5845e28744f184cd1c7212be2578e7307b512be4cd86fb11de35ec6d384cd1c72360405684d705d60c141808a650586264c3298ba1130508be4cd86fb11de35ec6d384cd1c721bb46c084d50156135c0078007010a141c0cc83df05be08bc342864f0c462974163855b095e12426d3c4cd1c7223bc26a80ad01560a6c344800f010a06641ef4d818df61baa6bdc6b7133623bc37d8b03082e2e3415d84469a3723bc26b84cd173126a61f789a899b308141ad843c9943148468d4c858f5e0fda5cccaa713cb2704342497f803627fa3b2cba113ca2cba128c14112fd0006000876504a123be0aa88ee972f05546d388ee95e705544778ac71ed505560aa899694f702240e44a4d9cce0f72521c5af17a124261458dca911b0fd44fc479781ca0ef22fbc21108890dbe79e839682ab1e5c1b7892102aa24dc4cd86fb0bed1fbe63e8bfe8bef3ca44ae4155949a22d42c181550b5e1adc446836f12420a7405185110bee37644c189091326191c12387ef148630542b4812300dd290e2f484630c1a204c73a8a1d1ba9242628980a30a223dca2fbca4d0f2e0a7436085f70fdf293445a836f12421adc3cb898f01fe266c37d895d06ae338c09a83c107f633f466a45f78bee3daa0aaca4d053a144c051851102aa24244c9415593360dbc49081550f2e1bec521895c82ab0dbc4908a4d116a22343cb8a7b1326266c37d895d0b060d5c10185df100a204440387a30fd628744e687950eea272c70881550fdd29ee526829d0a26028c288890995e637644848a7b13052bce2bc8a4d116a0dbc49087971bb2260c2c7898f0a563cdc3f188090bbe266c10186fb12b929366508a4c956302e451d4a4d8d6e0dbc4908797053a02b44cd86fb0d9225744848993149a3d7c1fd84011eca2542526c7971212264c37d895d06ae1adc446836f12420f8c4a886dd1b5e24c43f7c7ef131d24263268f6a911b266c3cb86fb12ba133426a84d711a60dbc49083f103fe0d5c21e87bd0ff6) (ReplayFast.packedGroup 6 0x18ca62bc209015d036e06d8fd68a3f07fc24b8c5710ba216c4e687f3101a10dc6c985770ae2147c6e94c57892e315c6eb4da58eba204262bc1ff0fea1fac4e68805086e364c28f81831b492b561728ad51c492a8e24b8eb290cb117c43242e580ce083c0b540db934e14f406b85791f8601b406d8135008e05240a5816102ca3eb457e88d90fd628344028857187e254436e8aa3015e0a5c21083db05c60cac172883905823b6c62b4aa3912e25e44ca80b10df21bcc65d83b78d9e1b446f440db81ae3f0c036853d0af23cf43548927132a225c2958fad11b20edc0b580eb0212045441c8a8707f6400c4a886d306ea0f8c61f8fbf10ba21543ca87a713961fdc1ca83cf154632bc61d80db004a2eea801ca85121e1c041a886ed0dd60f5c2e08e3d13450ede44c806d041e082471280af076e266c56482c912a219443698375187e268c7fbc8551f0717a43fb4f3d81ae3f0c036853d0af23eb446c83c31f3e0a547c14e259c4a3cf41de4ff58d3618c27e4c5b703fe383434e8f9a81af3fd406b8fc90d6e400c2ca85791fee36ec4c588db0e33125c0ff85b70e321f327fbc5950d6e15e46dd8ff712a21b4c2008c3f10b61fcc3e68fef1ffb07fc72e4fc981ae3ff47e4500387360e64085811b023e0584415822507853ff606b85791b763f0446c4ff981d626ea7fbc39b073205841e182251fbd035e06b8ff592c63b2e2ca8f4e8bdf17bc72d40d781ae249c2ca8eea81af035c7654fd794b23b92765c9a713f316544fd40d781ae23d42ca81b881af035c4fc8a591bfe3b2c2c98ffa9d970fc40ff8a590af23b2c4c44dff91b2164c46a49f98af237fc4fc857911b207fc2db81051f7729f47d9c8070bbd29f64e189cb14f937fe2bc83f111b227e62ca873f9bb23eea06bcff90e7e27e44a886d308020dd461f885d139a1e543d380ab079e07a40bb8dff0b26035a6ffca59033a165c2578119038927e652c8ffd1f52165a39fcff91fea16544ca8979112e1cfc4a886d308020dd47d9473f8b2a225c4bc89951ff215e41d181530dba3fdc4878f6907f6362c6ff89f90e7e005c05188389bff0d2442e8a1d1bfd1cfe7b4840708120d2429587b90fda10f457e82051a3a33cc38a873f12e63f5c0a38ccd0fb527e64e18b8b13f13fde36e870106ae29947fb4ff58a7a165c7da853d0b2e1adc36e900107f63fd47b4c3491ed140061ed83bf1fff0ccc7824ff994ce3fe47fec59314b23fee6ec89849ff30f8c4a883ef14ce16547fa4a6787c6254436e870106ae299c7fbc9a3141224c27fac53d0dba165c35b8cc50a5615e40d7875b0532119a7f9c0bb0ec1374e2998dd319e53fc621785de9fcb115422b8570845708ac7f24fef892e233a7f6c6a91fa1028e36e83db05ce028c7e84feb88420ef419983da9ef301147bc4bfb8016063c5fd80ae9a7319fc69c422b878e08ac1ed4fe98b8207127f3c3ef069210d27f2c3c707b60ccc14c4fe395fa26827f0c34908793f7e72186dd0736042c08d8d0e9fbb16dc08289ee8a3f07f428f4fdb86aa33ca0fdc1ed03f61c427eccf1b06dd3f5e50e86cf0de5364e2048d929fab1a0c7664fd3807e010c5f3436f86de0e3a7e8c7010dd9254e61f895281af23c44c68971111e25341ba86d3080202ac5848bcf079e10d412280d69f472c245e78435048a3e8a609cc13179d2ade55b89289f9f10c421a4fcd8e021baa7d2c1f30bbd238e47188de80b7108c36e80af00b602fc7d28d0e9f973f0c7e4cb9d133d3f1e085811b10713f1636e86ea9f8714f42cb4fc18a5627d44dd4fbf987a283c57e4fbd8e02269c0ce853d095e28d463786f10d621b644b486849f773eac4674fb99f56235a7dbc8f11f5622fa24fc52b10aa216c4e587f3093d3ed666080549f6730fc42e89cd0f2a1e9c0558435179e2c24079810708613e7e0b28f9e9f63042408a80149a33310c68c4ecb9f5e3b2c3df4faf86ae10f27d6c927133e3eae2958f9a9a8730fc42e89cd0f4e02ac1e781e91a853ea63808a369bff27346ff8d1c9f4f22640d789831072083c0418fa5831e070268ec23f06921e2c3db89f9072e10d406cc0d906ee041c68e4f719ee2217267ac34919e93e8e07984309f43072c01c85c909153e7e10789929a83095413288388cbf350432f4f9d873a0994753467594e60e6c33a839894eb22e453a88a29f3704144dd40d781ae10c27ccc5c31f1300240098f889f2f19ac33f8d250d313e5633e801291df137c4774b0b89122c2a33ac033107101f633a807d05f53e4e2448f9184de18927c7c215041a02ba7c6cedb11b111ee23d8c549a6b045469a4f8b84d2095c41c4aad84c62ab27c4c01110753e1e10780ae9f0b00240088013101d383e45f8e0f11b93e0e0b58f81822a3dfe084883895b301741b38ad9107138262e38e0895670a545594f7d814208627bbc05b1eed3dee2bd8581130901a60348f76886307cc2184f7980d202ba7bbc20f02e93dd61ab8c329ee707fc6254a6787de0f8c4878a6712a13dc64e68c8a9c3f270c70f4f6d9c86260a770c1111dc13dae33d8c549ecf3d9c4b24f5f9ebe0fc41f188c69ecf0f8c4a94f658b82172464c4f5f92820fac4644edb8b82172462a49039206012476d4f5b8cee18921e9c3d3059a0c427a8c53d02aa05a279ec297015d3c3e0e281c903ba030410d4ebd8012))) (q (q (ReplayFast.packedGroup 6 0x1a346438ecc876f035c051805b076e3d742338055122a1b4c200885d191e273433589d71186389451044678d6e28c4775864d124a3d7436e8bd7118607fc23388af0f6e10e41fd9000915f278c50e8dcb1af21be2233c6b71dd62f5c46186dd146219344928f5d10e218dc1f9900111f20fec21084230df23de442c87f90ff6372c349869704fe19ac28c83c30dde30540a48b1d08fe2b5c22d43b79f6a1adc51883b70c9a18dc5eb86b70dba119c4574a67886e1edc3dc8a1d13863d32457c6b7115e091c53383fb077e09fc7818bdb1b95299e7b886f8915f0d5c4c8889312ea299c46b446787e2400446b886311a222bc1fd85e906ae1be4498885d10aa21643368671139a1dd440a87fb087637ac5ea860d0d2e09fc142801d0bb235b42334bd79c861b7408c8ae700d2400421080ae876f1adc5188659076e3ed24ebc11918fd0ede31b86dd13ae0edc6ec88851302233c4b3835714cf07fc21e87b70f721ef450e89c30ff61be41a186970a4233ca1dbc6dd076d275e1f883b709cf376446743b78b8e382430b86ee85631f9c42d405b81ae028c02d86b717ad016e05180d700b61adc47886c9037219346d788f280b7028c06b86b70d92275c02d82b10c6e33044478971131a23541ab8a67107e217434986970df21bcc29084e7076d330635b857b0a563e6c39f864d155336bc46b49d78d6e015466082b080b71adc364805b0563248c7758daf0c9a249202dc6dd0d6e40041fd86c900b603ac08a8109155237a4662890b1b5e1934486405b8d6e390c36e8ae720021084057820f0d9218dc02d806902ea275c662804d0f760d2411f876f056137a636e81af1c86343a02dc6dd035e2b9c3ad8e43200202bc107805b02e9275e35b8cc513ae015436e900107f63f9c7754d7b8b7a35ea68ec1191e7916ae0eb85728a77089c35a83df0b5614ea0fdc9cd0f2a07ea554c3ef047e2aa47f34915987e24525c5c4011bd1299e3ca89cd131a223c4b881fa8f1f02c44c141fb87e207ec1a1cfd906f238a20fdc34303f610dc7ed843c8147028c4b1451f830626b451d40a38146147c47a895108021e3c08c8d1911b11e3e1cd8b8a8a3f028c28f811f0232047408688f5124e236441c81ff07e21e3c4d3451f934e035c47a80a30a7a054c1cd8fa9124e236453381ff1f5e1edc3dc87bf143a270c40a880d0a3d028e0518d1d01d6267c4a8857b187e217442d8795101a289446c8117179e249a051cd1d01d6267c2bd852b014636ec4dd88d88147267c2bd88f5124e3eb405188d89a3b269c68e839b124d347668e899512f2225c47a899f1742254268ec3851a3a37ec4cf4d1d933e035c36e899512f2225c47a889914ce2364573857b1efa04d457e87f50fd6273468e890f13063ddc7d34d1d8312081468e4f7d82e205bc7f580c5015d27c64a08f5f13e131fe2e38c230ddd2e2e4a88cc1124d1e3e49380eb19ea243c16f86dd18220f7c2118b1f1fa1147e4cf89270a3e190c31e89890f1e268a28fc99f124e225c1d1851f0b0226243c789a315e217a457d8397071e1834078810106ee13b4239478f88fa15a458b85651c7a31fc1198b8b071d147e0ff889712f2265428f85df131216bc2b4846308fa268c578878e94cf299c47a4f3d8b8e308c7e84eb382aa23526fdc57b1f59028e0758115021220e40d7890f07de08fc1cb89c70f763f9c1fd80a3134d37a61f18375139a1e543d38fa3086d304e7d688d897430f8c61f885d139a1e5405583431b26304c58447a58d4e1e9238cce39131d06261f78fe082c3094c160835f06ce02ba06dc52b08d237ec5d040d781b6165406b81891e9e0e6c35b8e430b2615e40858117023605843458a9707f620ac68788250d9a3ff20c4c0db0b26165435b80d70af206240b08a970e32245c4ac895f1b92125c56488c88e33164c2ca85790e32372608a810915a9062606d85951e9e036c0c48de88e3330dc38c41898312036c2c9859501ae3fec0b2814b0292011c09a85950d6e15e42958afd0fda1fac50689cb100a215c61f89511d9e02bc0588dc9168a1be46ec888513021ed4679801701021f1c0e585af1b5e32ec23a85489b9315e409a8afd141a215c739418981b616540c48f4e959304146e4418981b6035c56481891bd3164c2ca85791bd21c6648e89230e32230a6f4c5930b2a15e461bc73f1ff5062635b83c107860a5c00580050b2616541728c57015e05ac2118189056a0af407486b30a5230dc02a85951bd20dd47754de98da615e461f885510b61fdc3f985e90ae2125c4c34ac981ae036c35b8a970b2615e45648eb300c237a2759c82d10563eac412442583be3df42124e2587ce0f8c4614de981ae05ac56480db0d6e2a5c2c985791c860f044c983fb133603046f4882d10563f244124de98b2616542bc8e2500720b2c327848b1bd213fc18d8d6a9c4b164c2ca857904d209846b58de9924a3ee44ce4ac981b6035c35b8ac900aa2a5c2c985950af237a4030882b0f6a30fc24b885b0fe61f326f4c0db0d6e3e7c0b54ad59bb21ed2564c2e515922b542118e43015d315e1728c569ba728746e940db81b6258a6f0c25504ca20ba6ebc25504ca20aa06dc0db01ae15e47e585911b760e6c53980eb0216046c4128e8f10552a8e50e87eb1546262a06dc0db12c5374e3f589e30ae21a7435086f71bc2) (ReplayFast.packedGroup 6 0x267c4ca8979112e249c5d0896d134e25444878aa98dba3f4476d867b1f992a5e1f78c911fcd2a3e0ef8426950b06447f44a618c321baa514c28b092e190c3e68dfd0fe1284633d801100121ed24b6c3ef1ed10c0e0d78839073e063c07481c10d620c0a429c3ab075a050c70a46c981123e82334c6b101d116e64ee8a1d1b8115de41c890f07ca269c4a8818f0dba07040e283dd07be141419a808f013e109a2b5c27104ba200a246c27110610c7e202840112550b96202893c81af09c412e8838817b0b74782405d890209bc69a405b81ae016c02e80bd05ca1adc6c88e071dd21adc6d78ffa817b109405e83ba85cb258c02e805b01ae0c7c172842580da0184022811f073a095413388531d4d0b9602d805d14d20b9218fc05d00b6035c05e831f0777047c0b8839d1d0a011c12a8ea908b6159218fc0d700b6017405e82e5857a35044cf8dbb11b20e742958ff8857b15ec4cf421993c6287431881618d361bca05ec10b029205c202ec05b01ae02f402e815f8d6e36447a7405d80ba016c05e86b701ae3644775405d80b602f435b8e4301ae381c02e806100ce01b40b08a31057a0afc1e181490296057c0578ea71d9e1acc78e845e82c3016c02e806d05ca3dec61b405d85ca016c05e86b71c86035c7038161063e28c46f286371dd210940a4814b0b0235ac02e848d0f6901762f4811d04c205d410c80cb0182017401c827f08c6372c41088150c1219ac18d431f8d6e381c42183bb1ef50586172805b017a1adc72180d71c0e0c7c6f28ee9084a04d40a4814b0ad6376472b8d6b0f6a09fc0b0456b8d6e381c6f28ee9084a052c09a811d02ea086472b8d6b04fe0172246c29502c110960b88a97021a047456a431f85ca016c05e86b701ae381c421831f0777194c5de8aef006a29b218fcc3705cb02f402d80d7063e019c03682e51ef60eea172c06d00ce018435b8e431c0e28c408c82e51d4e0af415f81490d66117c5f58f1c8777035c02d80bd0d6e390c1dd81350296123405743bb8d6e2a5c6e4899302dd0c7e06b805b017a1adc7218e07063e0eec6fb8de5023238b40ba8ee90dfe083c21c80af0a523b3c02a86d306ea3fdc61f43bb8d6e36447bd431f81ae016c05e86b71c860c7c6fb811905ca38b40ba81350dfe083c21c80af0a523b3c02a8a11187d0c7e06b805b017a1adc6c880d700b602f435b8e43084a052c09a8e070ad602bc107817501d61adc6e4831f052a2d140b087f5141a0fec662879510ae3ba41f7824d077515ae35b848d9d9e015461f885b0fe60c7e57e831e884b123442186b702e22a5c08a845b177a372205ec0bd134d0b9608c816f05ca264a05ec0bd12c50eee57a839485af06dc1ef40bd80b6035c05e86ad05ae15ac44c892712da37644c4806d084a05240a583bb1b3e20e40b08576884b01b45308a2902e620e45438425150a15de7a4890e8ad70b5c421805b01ae268c4b68dd91312139603683b788fa194425e42d7817a1ab402d80d7087213941db8927133e17a42958669113201b435482d7077214ee38086ed0dd6303c76d43b79ef626244cf863b092e11a429583b70fbe15242d78fec89cb210c02d80d71dca01b424688991346194425e8ab309c910e608c8bc8863f15dc24b898485af1aa457381731fd63e1a05ec92701ae016c29d8ee500da1b244b68e4311b217a454781350292052c05e82d712a21b4c1ba8c3f10aa21643fb87f90ad62e7a16bc6dd0e0222bc4098ebf033f243c7e2867b1ce902f61f881ff0bd2225c4bc899515522544369840106ea30fc706885d10aa216c2dc85b3139a1e543d387f7101a10e41e78af70a66178c0bc819f063e02f451d83950e620b5c127870695533b3c0578e57115e09fc4098ad91d7e243a547c06d152e05c45308a21823a20e24b6c99f0af6304a364c53b01ae34746d7899e8cd3254436983751a1114ee02d8e4301ae3b9442189a300da194455984bf097a1204547814902e603344c9448d829204240b8429180121232111c69f0d3625b2051c5f30cd1016e05186b701ae1b1c37f80a30d6e035c02d8ab9173a0a44111895e87cf36bc4b0429181461adc06b805b1b762ae414880550da6100429d864d0dee217442d89cd101a1b240ff83e708721d9c1ab88f08ecf15ec51246c99552235229dc0a300b60a4402a8dbb08021b4c7bd86f710b61fcc406853b03fe28942f1851d130914ee46a8fef0f990a4635b8fdf0dba003c1cc82290a75016e051805b05221bfc6fb43b78fd639fc6e9405b80b6035c05182910d6e1b2431b891711ca3d3c3268961048e17a41db89410da60dd4379885d10aa1e5440a87f71aa21834294866b08c615944eb80eb1ebe0e521dbc5e911ca091c36e88af1026354475f860d0cd623fc231875b20021bbc2fc84230b7a170c653884f07be19a458f8d64864b17a42958a008523016c05180d712be1adc36482239e9e36bc326896080b7028c02d8df70dfe028c02d83b711be219c47386b7146218dc1d181b90c9a23cc2f48a2100aa238c369840106ea30f442e885510b21e9c40a87f70ff20f3475f85331b960c9411182910ece1ddc38382db049e3322510c0a30d6e28c406b81b90c9a23cc2f486370dba2f5c45788bf0f6e2014409883303fe0fc475f88dd0eb640041fd842308723de423386910c1214646d344678cd6)) (q (ReplayFast.packedGroup 6 0x6cc1fd805b125a102c4a08a25122e2394208841302a615ec36e887b12aa256c145864104321e2c40288131066130465d85af0b62298c4b086ef15be19ac69286928fa3120431344c1900a1f7c3c585db156614844298710836706cc06c895f11ca040c3e8805b125a15ec2db8f4f0df2216c42c880d0ff224244b0864d09811f4606c88c90fa236ec48b47d180b603644728f1112590a3e309889081b3016c06c88e111e2101414781ff0606237c4788e471f810a3e06c828f11ed1da66bf86f4851f036445f828f1b76237a147c0d9051e22fa260c52b0bb6146437c885510b6272c3f9854917e21f32233c6450fa21da46af428f81b223c402d88e106e6101443388e711da1be442e885510b627343d088150fe62034260828f08ce07cc102852b0af61f3465d862d1afe1fda2dcc0f31955119e4d488dd070a10dc21d88e308ce06bc30d8803022a10bc04488f31eaa17a45978d510c1223ac119846300c600e206cc0d910ee101459685b90f6d21de06c805b10ee24e20ccc1e3033121de02d893f10ee244c2bb83fb063e1b741cd83db0732042c08d89b7844e20c22bbc6f90aee216a43bc5b7126a24bc43981ff07e204140fd881110ba17841ab8521170e2aac1bb83791a3e2bd2426c11b19851d3e3a7884d0d3e2cc2426c6410dea1d3c50c89b68f371b4c63e8b108e9f1e6c42b879d0ff20a2c320873d9fea1bd206cc0d90e77101437c885d10b21e843fc8afe8c371b74084818f1b160f7c17082dd151e07040e2808b0b8200422ecc50f10ee1f32246c18f1dee0042217c6dd15be17042e4808904de2cdc00440d98366016c49c88c50af603620a3c64706ae27340a3843b0bb21f420c4c81513861bdc57a869b14660e4a0a3c357139a1dd421d8d7117a90366081805b028e24ec246893f03120c7c36e864706ae101c2048935125e21cc12380d90b5e16d42d886ef0cd61a4c41f8835107a1dd440a880d17aa332455840d9848e0c7c36e864706ae0fec6c58407081224d44978873085e2014408880710161e543ba80d9139620543fd8bad17aa23ec66480eb0a8601340d785491062118c04480390c360f640bb873b19121a5a30dc6dd05c20c147b286ee885f091c18f8935125e21cc21788fb01b2207475f448d927e062449a892f10e625b457c88fb00aa06bc36e83a9085e16bc37786830cf632640c882e5106204246c583df038a0cd4547442f8dba06bc2ef842f03d220c4084818f07be07141708f64885f04542ef8e2f03d224cc0318174828f016c4268147127d087629787da828f0c7c1fd8153091a1b7448981470b5e3c8479341478a560c7c1fd86dd1b1610242fd8935125e21cc21788051022201c3f589cb15fa152c0798107028e1cf4383821d046e20c406c88fb0e9e2b7a217c52b080e102465d85df1c5e0814217861b1afe1f2474c89cb1d2a29f2426c93f091a2134489448d822e0e84646848c909b24d4497887312da23ec33f8af900aa1b7437785af1eca14ac2f983570df22a5442a893313961934426854895f31b4c37b8b8b10b91d3e7b2826f01122cda0d9c1b312c502ce2db810510a6152c3a787110a5e07f40c385e5016606a2554c28b15f1298e1238bb501e6041c2a38d450c1926ee1458b10836706cc47a49b395ea0eaa0d9c1b3163a10144d9899e8aef20343b3439f933e249c181c3f1020a298c21b41b391b223d44d3899f13762c7402d81b310ba1e8442c87f9022e15dc4d184050c7a26da0d9c05b022e15ec2bb89a3080a040c61f86f712a21b341cf823303662aa43ce86130e3604d40b680290606243c1a48b2a955310146e041b39132083c4c781b31fa115de20286f910ba27341cf825d04da09c44878349086a10ec0f48576952f29b401b84bc94f71b4c4a849bb91ea2c74202899512f2225c4cf892713762e844a88aa9134d28ce2a2860c9377249c4878373152d0b9608a8a7a80bb018c02e41038206164c4b181030b2623d402d81030b261644172853d1bfe24f44c4857903fe10141ab8a331761040e172857900b6040c496895f1192258c2ca89591376245c5e485b7093e1be25e4c3fb081625044b28a258dba0e6c1cc83db0216046c113882e937725644af84971591214e0828bad0a9614bc78d410385ca15e408188f1117e3edc7e088de82070b9402d8853020526ce0ff89b30ecd214e2ca857910a626ec2028ad6937726ec5128bc8965b07fc5e14a25965a1efc4068a2497af04144e74b2d83fe10ec21b83f11f823d724ddc1ff127216dc63349b3902227345e148538b2a15e44628d99119d186e0f9861a82070b942bc8b1d080a26544bc899f11b216dc0ff852b0ece383440288110d3e27743f589cd137626cc21d810306aa214a1d8c03f00820ec258ec05b12790b96172859312c60b9458e8b2c891b09742464b2d8b26269a58ec2e50b262e6c47a805b05ca164c49e85c7124e10147e886cd0dba1bdc42e8b2d12a128a67e88adb0d621b6c2418566806300c424742e585ca16540dc82e50b2a016c58e892d12b2257c2bc8a28963b2b642ca8dbb16392f266b48984963b10147948b1c965b0f8c7004b1d8af235a448e4aef807e184c59641899b76244a06cc3ef139a1e540c4838f072e081406c4ad98b2a2b5e6ec893285cb23d417289629567177c7f985da85cb016c1728dbb12c6) (q (ReplayFast.packedGroup 6 0x35401c829f080a0dcc5778431067e0e7a218c843080a0a3c39f813500da194c5de8173097e033427b8526867f035401c8843053e016c19f840380da194c5de84bf09ee25b4293433f867e100c20284650f321e7c4e5880d051e331409a81af0c3610c42334465880610146c18135198a06bc30d846508cf1e6c3da446599f61f7c4028431886203ac08a8b5f101d10c60b781e91761100e260833f19890b962ca8eeb080a0dcc57782e5073f01541a7c52b051e30fc2ec8d050286217422c89cd0f2a1e9c5e7810715290b962ca833f05ca1cfa19fc40509921edc4d442e5880a0a3c0a281350bb214ac1b98aef0b2a33140d7861b0992201419f82e508a21ed4407851d08ca19e45d885b1040a119a19fc64f0cfe098c21784910c4d0b9608a84308073267c01c896282db17cc33b86208073035423d8927053e10141a780d500b60dcc4ca8979112e0e7c46c857b0a560a3c0a18145026a0cfc48789bf13462a94201878b0f6e1f7c402816d0b5e16d42d8803905ca25420b6c54b0a92177c075846903d22624036816c8807132414f433f912e25e44ca8405067d08ee3c587b7139e100c079823a85cb1b4c6a287a5152900e64df82e5035e186c41c806104c2045404480391faa122a552c10708e22af45314a958da60f8c0558fcf16112a3e083847114c6280c2a7421d81e60872531c1071b1926e65398a691056375c4dc434f869e28ce06a8a1988f6249a364c6d31c1911ee5398fc707350d3e1a7899e8863098403080890072000c50c86c8869f0d3c4b143ff81e6352a1a7c34f053e0dcc1c2857901aa016c202859715de26544bc839f0a560a3c0a1814511b226fc4d182e512a21b4c1f18d05187e0f142f6885d049e1c244e687a707fe10c405542e580da06bc30d883904c2022459b8edb05ca064408a847b00710f161e28b08873f07fc1cf49bf8cfe26fc76d86d9144b1c045324a1998ae122c1af8b90937f1c04378434f933e0a7c487896306e615e42028aef132a25e4147814502860cfe264823b87de1e2c3db89cf1e7210d4083823b069e0cfc38544c9880a33ea14fc0d500b6132414f891289932c7406a805b125a24e426488fb15b20d4444688c5137e0f5c49d49bf8c9e210c56b806d154a25b6107806902123bba38bc67306a21c5c64044c980b624e449684c9118a22362bd8faa8993016c06a8b1d15b2130449d8939125a13243cd8831010a015418f86d310930dd437b852b1fed1e6e03081150ea338b40a881708ba7098412988308993016c06a892d0c36042402a831f0da61bdc2bd8fbf10b604d4406817102de01b40f48bb112651306703864f0cfe098c550434386be3c9214fca7307363a14085883082070954132883081b307fc1f9843681ab03544b280d901aa040c1a1428394322422081c0d500b624b408180d905060a7c260840b12822394421828b099203ac086811d105e174c3a7cbb50e6b19243c545d392c217d450b86411e9e086423e864d1df21dac25e82330ba5132606a88e500b624b408180d9053e159423184c912c2091c31e85e90c1a156632488128993159423e8f4e853f035406c829f06872e7448b429f81b2035414188e500b624b408184c90686155c2ac884305160a7c4b0864104323d3c419864d067637b47cb4343925a23941a1829f12c119e62c08e2e853f102c4a083730d6219243c58813053e2f4457d46498c7a278c55443439e9e1ab435986c308fa19341a18ae08993016c06a84c191ca1d3c49643438dd215a214fc5370a6a1ac42e385c31192223447f884f03310a0e06a8962830b16f40cc40d5868623dc1a180d901aa2e7449440d58686016c49f840500b60d0c06a893f030a345c46d40d58686016c78c80d480eb01d435885350a6e117c1ed848505c2002206ac0d906861304081805b127e03540c2caaf0f6d03561b9819d1fce226c4cc864900aa3d9c4a986d30f36307405584351b262174141829f040a1e543d087a7072e1cd404d8d83079a0f3c06a87510efa061426482da8c9325b403a8119033a14f444e86790ac615942e285bf02d2118c71c82e1091a116c5858f47011200dc4d2898b0632091c324866b1ea519e644e807502321ac429a853708be1214044800905c20f6c1ef8849137e0c4433586790466368a4b6cfe712210d0e02d834301b21304081896d173a237a4b6c8e1080a25b445f89d799fa345a4b6c8e106e60e1420281190b8e25b402a88e30da6350a4b6c4390a6a1ac42e38e0911c20dcc43b86ef11ba13fc1f789df13522b6c70f87b88687036402d8343173a1cec48943438e760d0a0ccc3db03320f7a43bce090dba171c37784ff087214d44eb867b09bd0d0e06c84c10206016c43b83fb063e25b446281ff07e23ebc3dc87bd0f7e1fec406835713860fc40ff831f0dba24d44978873068633cc29085e10d2b16bc34a86ee92db1b7443a84391c12171c4eb85350dde3c9c60784ff0d0921de4b6887711f5275e21c89d700ea186c29a845f0d0619ec00448779f6a21d47ab8dd903fe24cc46284391c1201d430d847f08bd214e3268ae08983269c47a8b1d080a03640818d1d11b234644a88d1d11b207fc44b8979080a1b745e187b70f7e27744068fd1143a16bc3ea86f715ea178432e86d1075a0eac0a28287191106ce68e88d881b303644b280d912be) (ReplayFast.packedGroup 6 0x20ec6058f210011015e1bc803907e2227c1f788a307c6015436e814703e622e402b838b181211743778301050219ac33d81bb1f120dbe729859f03d2093c11e82331146217c45688b306de16d41ce833d06b60d1c18882cd0df2215442d880d0866073410d8bb1018a22c432982ca886735fc51d85eb0ebd0e760f4843b0f6e1ee43de8a1d13961fec153854d0c0a1a4a1b7c36f093210ec1ad839d10aa216c4e5880d0b723e94385439d8b3e0a9c2a587e31012145a1b7c7b70f720cfe50e89cb040b0a9c2a541478b92036e34186ee80af036c01c83f1113e0fbc451837907c601540f988b90dba06bc42f88b300ae07a414085af0b92170422e848d114220ec00b814704090a0636e86ef0d0619ec7c48191038e0c1c1ef420589d6062642a86f880af00e41bc8e5300ad036e01c83f1113e0fbc451837907c601540f988b910be22cc075810706021174450818901b6051e2c3814710ba1be20c4c03907e2227c1f788a307c601540f988b901d60c0422e88a10c8e0d5c02b843b0f6e1ee450e818883e71b740d78adf085e17242e0848d1075036e219820503e607a436e83f1113e0fbc45181af01d6041c0798301150a16bc2e4845d1f121234450865d107610bc04488b9038205dc1d4864710be22b445980db05021b441ce852d0e6e216a140ca3b09961be4389885d05021dd46f540db86de146c3388699067e20da02bc03907c6015406d88a700ae2ecc230ccfb0f15015e1f788a307e2227c45688b301d60c042d7845d00ae2282180c6dd0dde1a0c33d8f8905cb064454281c901060c1c10d81df07b1015e079810706ae015c17285211022179206dc03907de228c1f180550dba0fc444f8ae709c616bc56f86ef08c222e433586830cf603ac7c4819107be0c141808307038e086c062857711420b2c32980db116115de1ab864708761ee44e18815182d138e42f88ad09c613ac3dc880710aa126468985179f4a28bc2f244eb93863caa271c6dd07e2227c1f788a3035e22b445980eb020e11842e485c108ba1234450883b00ae000c3c744618dba1d6c57381af0dde1184341867b04363e240418f0c80af0d5c21d87b70f721eec3df8a1d13961dbc406839d0bca2de428d86f50d3a1b3c2a487c30fae1c943e3805717aa11d21bcc379134d132600d80ff048e014402982370e5d13063db8a1d15e90de601c88bb133e080c64f89510dba13042d78fd0843b0de410e44c1807222ec4cf85890406126c248c0ff1a9d122e0ae8db50875119e233801c88f734842dd880112861c3a10fc21f176d0076352837706f22d3c00e87030f8a11d425087cc88cf1a941bb83791dbe2d3c23887070e4a02e402c44658b921704436887f0cf60c5a230cbfb0396022441d445d835e1b742e485c1091a3e2441d867b05c22fe222bc45708a625c45a788ac886313ac2788610884b16246f143bb807e223c469885e873b1b447f886f686df11b427188b7040617921a7c64d0c4e188424084608607046c13883a085cb27343d0843b110607cc1028e148367001c0d941ed83da08ea0d9c64f1635033e2f98f5a80c317cc33b8be28073018401c80d500b606cc42180cf1e9d082629a88788367258c030c039173a01820b8ca73023f099400a40618072035402d811f108601840678eea80c300e408f80d500c2016c0d981711086164c067840513161604181828f1546236c09a87b702322c4c0b74171880a210c2c9893712963d9c0b88135051e1604067898a83670184218411f934e018601c80d500b601840d985931086033c775811f084a0eec29b839d04ce3e720d9ca3300c300e406a805b0366210c0678ad7080a0dcc172806113ae139a030c593023210e42e380610a6e309c0a88209038901862c981190872171c55d816f0d661ab429b804500c207a462b8a3110ca10dc14982bf04621edc16682e30f462bdc02a42e58b260fc41f783e3198a015443b84e6819f164c0368653177a12fc23b80ce836700e458e840505ca275c0d942e5963a0b94181c40513ad0b9601c853d1bfe12bc08c8a291f7908ee39887111c560dba107c5af0cf100e610780391341083e01c89650af600e406a82e5007210c4202820f03fe0c0a107c0391332226c4be820f01aa27e42188385080a236c1a78055051e04d40b88911156e08ea0b8c89d035e3ec40b8816f00c2315c00a82dd031e19a41ef443180b624fa19fc8170fc6183c2a442e5925229cc742829f94d2005211dc4c90475083e4d3803981aa0b944dc82e5053e257c202892313ae035401c820f05ca016c19f88d4841f0a7c172895f080a03544dc892313ae0b9406a8039053e10c44af89b91246101446a8843051e376409a898500da194c5de820f097d10c62ca8ffa880727343ca87a715290e7e3f188090cf10b961cf82e501aa00e402d88431e9e01b43298bbd097e13dc067c5270142033c51f8516873f0b947658038841f13dc293820f02e50d3e202837315de0d3a172c57b05c90cfe2bc8f7b1086100a172c03901aa0b945398a691d0a0cfc7e08824867f29a45398e8508ba045c19f83a10b2a01b4329826714d90cfe5348a73022e3a2c1d087b50466097c13387fd0e2e203a172c29f080a15dc14f840501aa00e402d82e5067e230c4218eeb0df201b43298bbd10b612fc3f984f70a4e2bf41078b06867f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0c1b7c2190ed50a9601c88bc850300e41bc801d117a0a0422e893e850300e437f88bd050223dc07f86b71be6269431c85e90df2217442c871f0ff22d9c695863085030d5c67e8a98803b007401c8379085a2354140836f00a90a0645b86dd05020fec20282a512710a0646a80f711aa345c3dc89c30f6e28741f88280885b00741bc842d08ae0fec202840112720e2c02a4457803a00e445b820306f2115c02a8acd0155115e00e8039116e115c49c8e53051f0504147446583222a140e480830435115e1bc842d0dba051c00e875b15ce296c041845711e20d9c23286ef0cf621b40c8805707be031418282cb0ca63fea22bc01d007222dc729835719aa0674101898d12e210be3df880d0f6e28740c1847b0bbd10b600e803906f210b41fd84050802130449c442d8072007445b890b07de33f46ea43bb8cf60b841894107885e136a02bc5c11e610076083837900ae080c2c480ff0072007442e885510b621644e687950e3e272c3f9880d0ff60eec5b3815d08ae04d44e582030b1203fc2168a7d087a30842da835708cd10b6101840507f6327c02a83f107de10b42ec401d8a2e041c20283fb06f2015c1018c9f00aa03fc01c801d0aee1d0c5b38135111a19a22bbc6dd0b1203fc4e189cb14fa30845918457195e16bc2db85b50d3e1a8c35286ef10c623441ed8b4f0cd60b34012897303771d7c3eb401d8a2e041c2038409080a0fec1bc80570406327c02a86dd0b1203fc6c5801d0f721d0c40388351c3233646ea8b6702ba342c19e8357026a15dc0d7838b1062238400b842f0112174c4ff8f1f06361474322866b0d21007628b80570406162407f80391386272c53e81bb18422c8c22b85b51baa09343db87bb0fd61d141dd801d02b9145e083842d07de0fc420283fb06f2015c1018c9f00aa162407f80390a2e1fb43a18807106a0eec5b3815d026a183c2ecc5d90cd31a2c462461b97fa1732307c4550f9917661fd86dd1b161624101860f1a16344c2038409080a15dc0d7838b1062005c21785d91e3d183e29086950bc9176638a85870d262d8c7a045878c8a191c4ff45778d1623ea28bc10707de0fc420283fb06f2015c01c81bb118a080c64f84c180aa122e36e82a587ba1adc76241bb820e10141fd837900ae080c64f8055037621cc1c5886a83770de402b8203193e015408383fb0dba362c01c85891396115c20280ff0376024429082a5035e051c1c58831002e02241d58233166e3c8464c43ab939632bc4e186dd09d60e4c2d785b50d3e1a8c4b986ef07b61f5c33582cd0ebd0a964e586dd01fe23ec35b83db054a080c2c4854b0bca14a440886b50e3e199c5b38d8717e90a962d786ef181e361c1df41bb8406327c02a83fb0dba362c2c480ff139632bc20281bb035e0a941c58831002e10bc78f823d126a272c20384090b1233cc39887771a660b6438484330b6a3cd21c5c6dd028e06bc35b8c0b07ba064447742a5938632d20ddc203193e015436e8d8b11f61adc57381ba820f015c083820301fe10dc10fc4c11641041e1bc80570406162407f83f1043e218c46586f910ba215442c89cd0e3e1fe421d8357020e08cc21d8357117e0574026833d09160b2c13f864f1b96235a10fc37900ae080c64f8055054a162407f80390716145c37c885d10aa216c4e6871f0f42272c406849908762d9c0ae84571a160d5c05b8107070e006c2bb821f075515de101858901fe057400d8d0b16ce1b7424885af15be15dc49d4517807e28f4439438b86f2015c1018c9f00aa1b74152858901fe00e41c585170df2217442a885b139a1c7c4e5880d093210ec5b3815d08ae342c19e8357009a041c119801b092216bc56f85870596194c2bb8ee88b0f080c2c480ff02ba006c5b388f30aef08f41bf45178d6e02c47b644e38b6a146c2f2438b87761d043f58fd2854b0fbc152838a88bb0dcc6c4438b91ba21ac48082030b1203fc0c4810704661be442e8859139a1c7c3fc843b02ba122c19e804d04fe0b2c6e5864f1cf1041e101858901fe270c4e584eb0726041c2da885d10b61c7c3f9880d08ce0572152c203193e01542c480ff06ae33543db87b90f761ef450e89c313961d143fd815d020e0a942c489ef0b5e340c766410795ea0e4a02bc3790072015c1c5810688073764458439d94fa201a1c5c40100aa1b741fd83dd0716302c27186dd028e06447c4438b8802015436e83fb07ba05dc451838b113e39040ff85b703561d5c3dc835108790e2e1fd8405114e100402a86dd0d6e2b9c6c581bb829e0f02083c0390376041c454436f9c823dca083c10719262f3a083c85f115a22cc08380f306de217461e436f86ea100a180c5c90b823e220ddc057007206ec44f8e411a2e1edc3dc8a1d13860a0657a8390837700e41ce83790dba0bcc02b81f3028e22e41c5845d1d9a0c04140866b0cf603ac0f481bb1f1210dc3dc89c306de0e5a1c5c8a11812322c1ab838a873b00e4451839d11522b344d4439d8072015c1bc839d09c7223444f439d914626a43dc89c306a20e745948390873b228c075839d046608fc12688a11172193c04284e30b9217040b68f8889c71b743778adb0cfa3e240c88957150a072441d80810006263a1cec35113520e2e3dc89c316520e3a02bc37900720fc41f783e3113e228c02a81af0dba051c02b83fb1b16) (ReplayFast.packedGroup 6 0x1f5c3af832705b105b647285b703f21b7411983fb0b1203fc7d98a7d07ea399c0b6864f0dba0fd447f84ef0cfe304427e8aa11241075646486dd0466257c123823f16fa258447f89590cfe2b7c326862708f2186a083c6dd07f6362c08388e507fe02144b08467049a3b3447f867b0d061172083c87d048e08fc1b8896111fe11840d7810681bb1a0c653404f80ae0fec01c801d12be22ac1c185af0b6e23244b1837f16461e2c50e804f11ca03740c6c2d3128103761ff83ab12c1013e01c801d1156257c1bf8b230f221fec4e8871b0f2620343f38749070616dc46485b10b6a16bc02b858901fe21ec4aa895b197203744a08f0906ea103420781e90e2a1cc462e8bd30f92013c15286470319037601c88ab01fe16243a48cb90fce21ec4aa895b1d9a124433589610c8e31c403d8cc904721a8c35084711a1a00f43eb870903aa075c06e437f803a257c01c838312c616dc46485af00ae0fec45580ff070a0dfc472845712c20eac4a0837508160fa41c9892d11fe1e4435b89d10a2e19ac6a84517968a1bbc00386db04c20f044178b3d01be3c3a1d5c8ab01fe0214766866b07563a343c843ab8dba2ecc49683db181e1adc1c58ecf05d50dfe00e895f070616c42da8057007222ac2c480ff12b6145c4b0864700f614fc1bf89410da60dd4206840f07261e2c3c988410e921f9c2f58cb900790dfe01c88ab0b12191c03d84710b620fec07f887b12aa256c1e486dd0756215465a879113a23afc1bf4517803a257c01c83830b6e23242d78057115603fc24889410da60dd4677449195b60fec36e8ecd0cfa11767908ca68707007401c838288af0ffc4a083e911fe098c2bb816d08c10ffe32786dd1b160214417806108c2115c377438392be22ac07f858909d621542488cf10fd1091633e86ee80af00e400e82451156257c210838307fe16bc2db88c906e2015c4a080599926349a02bc8e507fe16dc46485af01fe1b7404286ef0cd6115c4b0824f049a23fc0a3867b194e064402c869f1b1e015a02cc5b10b6a21ec4aa895b0dee217442c879518421a8c4b983df0fae0b343ee4057849a23fc127823d0b6e23242c480ff10f625544ad869f0d3a1b3c1c88b4f1b9a33343c886050e521c4c3fd80d3105e022402b81e917a62efc02c43ff8b1203fc53e88551a9e1fa43ca8af518410e0e210801d00720914119895f11560e1c22e85af0b6e23241b888e50a2e250436983e911fe15dc4b086f710aa272c369824f0dee21542d885b50b1221ec4aa895b025e3514636412f870618041ff400790fa1bbc36d86d9194e022c5ca8b4106560bc40078007025e072c58c81c88aef193c33f8c608a2f11742db88c90b6216d42d7838710f625544ad83c91d9a021422b8961047a093c12683f70f561eb4384870f0a5e1b3c2f58e5a86e308cc14e8247047e258447f8adf0cfe2b6c79d86dd194e3c245ca8b410656032c1b844ef8c9e397a22ec03908ba22aa23dc6f500b21b3c382872288af19dc33e8ca703221b7456f83df08ae11d619a83dc88cf1b7411985c90b8211840b68961049a23fc59b848d011220ba0b6c64f02d9117622e849088c317242e08ca688bb33ec3ef4421803a258a122c01d12be0914210442d8dba1bb2210c42111ca00e445580ff12c62c8c3c9878b143a1f9c6a785b7119216bc3c889d1187a2504766842d08ba365c496445d8cd6021435b8ecf08c110b601c88ab01fe2c8c3c987e71a9e16bc3c889d10dba3b3456f866b08b9108601c88ab01fe2c8c3c9878b143a1f9c6a785b70b5e16243c889d10f061d244aa895b19721bd434d869d0da61b3c4a08ccd1d9a1cb433584ef18e2258433f88ff1a4a0bea122c01d12be091447280391156258c07f84210f161e4c3c887e713a2353c21685b7119216bc50e895512b61adc37b86cd0da61b3c3778941199a19ac0428ecf0f5e119c1fb442191ca00e445589630b1203fc1c98bb30d3e1a941ba892d12821adc76786f710aa272c40a84eb19b62d3c2d788c91d9a0214335842108cf0bcc230c45708bb35444b044578dba2b6c33e8ea3194d10861ba89410dba21ec4aa88ff07ee2b7c3d5896108e225ca122c01d007222ac4af80ff085a09141fa83e91192250421084610725108600e895f085a1b741a682f3007222ac2c480ff070a1a8c22b877f102a13ac2d78ecd0cd631c44b08adb0cfa329c0c8895707ba0f7c21082cd05d60be40038077025e072222bc69f119910b601c88ab08ba24b2122c039115603fc122894106ea324c1c942458b1203fc1e486dd048a0e4c3c587930f2228743f389d1195e08141bfc8ff12aa256c2d785b70b6a2b7c1fb89610f5a191c4fe42458dba258c35b88ff10fa0dfc4c188c903f209121bfc6dd079223fc43e887b12aa09140f481f911920fdc0a381af01061eac02b8973091a005c68742458dba0f2447f858910f625541bf85af0b6e2b7c1fb8961048a1eaa1bfc69f0b1203fc27588cc846f02e40ad401d846e00744d043798e821fac7f142a58b1229ac0c184748503013c0ae424581fe1a944b9804f08e205743f08b4e846f0a04202801d06f20fec20382a5127e1adc37f82371be626941e083bf026a09fc4698dcb0ff21d1a11bc99912fa080c2c480ff11ee10b411b824519c60dfc2908d85197110b607f86b719c604d41e3827f0c82)) (q (ReplayFast.packedGroup 6 0x10ec1d5833d039a0eec65485c108c910962c48203123e03e42db876708ce201c22e835486f30814215853d000e24a401c88a507fe0dc217ac2031a5e0bd421d43558e42080c2c484ef05f212644f986f910ba1c7c4bf815c854b29145d842818982236a102cc7900fd04be62d88d881b3243c26488d8803b10ac00e407f885614f403f812f11ee00e40038929117a27044888f1711b60364215853d00fe001c2488929007222f42c483fb080a24fc35b83c1077e04d463988db01f20de45b3412f885600e429e807f0922001c49488bd040a015409788db054a0a0448842a580aa145c3ec87b7143a254a140c399169a0e6a102c42b0a7a01fc2488007125200e445e85170b12080c4cc897d040a16dc46d8c73191a0e641cd803301d600541aa81af12220d2466a82a5050204d449f86b707850816215853d000e01fc2488929007222f428b8589084a20144038a1d13960e6c0758204884b10ac29e807f0072109445e451787f6101449f86b707820efc09a8c7311b603e42db8b671ab6109219fca0f15e90a062c487b70f760cfc3a280fd05010cfe50e89dd067d13260d78c5a8983048400a449180fe269a22bc0550dba2a4c26083da848b1724122433f95ea3142152cb39087504be2db80f908020be45bb407f80fe04bc10182a5067e115c1fd8405080201545498177099203e42db8351092113061cd80e10981132636e83db15260e6c07084c11aa6089c1cc40d981f216dc17c80d888af080c22b433f80fe0a9401c833f07f6101420080550dba2a4c1ed84c9033a0e6c07084c1025623ec285c26b0731132636e83db15260e6c07084c111f630446a944c18d6e0e647218033044e343a1aac20319720d543a28ee6867f04bc152807f067e16dc26086d30f82080c697843b06ae132467644c1840633fc02a85b707360d5c26088bf11ba06bc0878121100513be1ad852116f610ea271c2030b121b22264c39b098329cc1cc89c100663552233cfa51c1a201c22ec9cb17710cfe4fa8589084a201419f880685f31edc3dc8a1d13961624102407f80fe10041fd82f90b6e254426088d885f30be4097807f08020fec15289511526119c47a834908b9130636e853a88cf0e6c070867488bb1b7454981770406119c22e849187e610f44f581aa88cf1b7407c845d8a7623621bfc6ed0dba2d2a17cc07f08020fec4a8890f18161b745498fd10b523b6c2e687011e8501fe097858900fe0dfc46c407f825e1c044ca8979112e10cc03f890e859f19d447a407f86a20674101843b0f6e287403f85af0dda1b3437a407f8b12080c3df880d09c6344c3dc89cb0efe1edc50e83511f4a179429087690dea1b3434e86cf1e6a1bac2a584cb0cd603f4396871300fe0b3c17c443398de142c76d43278da61b3c36883f90f5e132a152c2a5000e00e419383ff87f6101420084c112250c9e003812f064e230c3b38805100e28744e582a719b50ea6327867f180d0c9e1d48007025e0c9c15283ff0b6216d42d7819d0406162448f891910de1174492846700aa245442e89cd08763efc2f1813f0d1e10ca233c589123e24641e48cfd040634bc21d86f906a221541fc88150f5a1c3c2f1868f1991117646f8203084223e422bc35119fd10ce21d84990df20d6c51d8855102a3322210c2630aed0ffe1d484248757080c697843b09320d446e343878f6e287448a4327825e001c2c4832711860dfe07c8e8e864f0a94097829d000e162448f891910de3d7419385af0b6a16c41b883fb080a100420484071226015435b86dd07163b343358c0f07ba0f6c0c882cd1b0e33ac1e38925026a191c6be8693086620d21b8c2031ead0c9e01c8007025e080c14e82a506e23d7419383fb080a100448980550dba362c1ee838b07b6064447c837f124a0e0e323823886ff21c43268ceb0dde0d3c2e48227195220b43338cc686e33d7448e8f610ee627ca193c29d1eba080c2c48c6519a90a96003892683ab1b94784416d84aa099441d412f8072001c452801d03aa05b42db889f037604bc45041bb83760e6a097c039000e229400e81d502da16dc44f812f1a2a38d445c83990c8e0d5c01c8259114608e63398b6883ab0fec20288a70d6e1a2c1df839b0732037c1128033107505b601c8e5302d906ee5398d1482db04bc075852b0c561f8c2a5412f800e00e41cd88a4820f1cec453401d807222ea003c01d000e259202bcc951765013e1948630800f013c02b8039003a257c455858901fe1084083800711923d7c0fc85b71f75001e4a0840d081e05b447283750da608cc455895f0b1221ec4aa895b070a07544b0824d11fe08e42d785b50b62001c3358e99138604bc1e58c20825f093c11e86d3139604bc3848d45037508e6126824f047a103c20683750da6162407f887b12aa256c6a787df0fca272c3fd8fb304021cc43c387070a5e21042fe85ff0d2507564a083fb08ae349c3c58a1d031905b64a0837512be22ac2c480ff10f6256c0b688c91ebe27c40fc8bd30f261f9c264416d848e2584119823f11fe19fc32088ab12be162407f83710b5e118406785f308c618842a7864d0fca25643e78bae820f0fec455895f0b1203fc43d895512b60f2408388c903f216dc0ea816d12c208f4127824d1f66270c53e83870b1203fc4e58caf0a96153c79a8e310d3a1a8423687090ef2) (ReplayFast.packedGroup 6 0x20631585bf0c02122c4fd801d010202b44a880ad0b060a3c1f182a50bde0392152c64f157210c466283a90ab61082056c0ad0c9e2ae477582a5198a10c667e89a8854b0ea42ad84d4810318ac2df8601091627ec00e808112a20a3c1f18430851f160c48e8203054a245210fc913043e2312072c0e51265020604080ad815a2b5a072c583051e2472056c583051e3baa040c6dd02a61adc7678e43175602b431b863309ce171c0728a370dde108c360835b015e07cc505853708be28e409184850102072c00481e90cf633141a8843b0bb21eda319c6b71dd2376448e8d17115e1eda056c6b71dd2160c10186f910ba216405687f91d3518ae30085bf091600742c1829d138229cc5cd8399142a099410287fd0f6a14741f98d1a8c373a2c6468a73105516fe6ec85be8c1f19941ef46018916180400e405b8d621b6436d805a8c030dc40dc45ff8cee21b22f7c51d1a3516fe00089848b0f03dc5d1421f87e203dc10f8d16891727ec00e83fb080210144a8848b15ad15be3ca83968917054c245456d84660e5a1c5c351049a145a072c6b707161b742e38a930dde0f6c0728c0f1b0e0f1a27ac0010856001c49144ed824e044c41c446f942a19d2218cc431a5d0ffe31f864111d50ec600088f083e707cc2b14315942a07fe78a891083e71584445811108b505b6202814112890516018848f09fe0c5200fc10d1441007600f801c823b04747284037806e116a078c001133d016e2418560803f10ac01c805b114a03c4450816d117a007c0f988a7080a000445b8dd90df222c442e847d139a0ea44d488a2803f016c45280f1114205b445c81f3114e22cc456885f0bd20dcc20286390df2217442a88590f2a1e8440a87f911222e7c4da81450ada15bc56285870fee0ec43688d7f049e363400f8c890ce210c423784f483e72b0420140f1914a22f400088b701e20d5c0f983ff0b8616f42e38f89113e19dc2f981ff087a1ef43fd88531eea22c21ffc0f107fe07ce1f183ef07e222a445181f3113d0ffe00088b706ae190465f88a90dba13b441f89cd191610f41fd81ff113e2b6c12283fe89db30cc2df869281e322e414e8c09000222dc45988ad10be17a431e85ef0b8e227c0fd881d105220fc57d860d09da0fc40ff83571b962aac7ba828501e2040423945ef91720a746048357199615ac454866b1d9916fe458866b067502f61e080e501790ffe7918f8887c30efc1e080e51ffe0f820b6c0010bde22da083c5250ddd01fe03f85c50b7e0eaa02dc05b085600e202dc05b000222dc08388a107320e6c089816c80b70ffc215805a87ff000445b88bb117a17bc55c83ff0bfb376445c864d11610ffe22b86b70df221643fc8dcb04fe0ffa2f7c58f0805010e02180410c65176650e89e304fe1cf229cc92711ea14e448745d58b5e353a22bc3fb0802115a1fec3fb080a0c7c54986dd07320e6c1ed803301c226da1d6c0090026343a0e7c1cf07fa1a7c1d64287943a277414389b283a728744ee81d315ea0eb22e9c8f5143222ea0f6c3f103d908e61a682388b0f1b3c2f741b384d206ca2bec57b1fb915de12d8d388a3f342c28f43b187622c1224fc581093d15ae31c8b6882c718fc0b145418822325a1bcc59506f1116622c8d448a7715ec564453987de33d228bc3f11e8913be31c8ed089c7140c70744c9848e2dba260c5911b3d0cee326833a8933170479d4491842a385a21bc6dd1b0100c62808030886b1bd42f48e0a86b7198c2ea434790a2349a0f6c9cd0f2a10d421b835b068e07b2246c6850cca0f7c0cc8005001e0384778447b8dba1092234c67d18f5119e00880091c7d11964828525142111763418c9888ab19ac7e2442594c20e621ffcce7073502f61df900107b21b7c05e8d868503236c087828087f3114c22c86088757123436f8010870f23dc39d893e86f3194c03688431df90d560338174864f3dfc46c42398c7a08e217cc45508b218ba17aca1707320e6c071803308bd0b9631d857c85b303841ee4239848608e2153cd4111e9081645f826510490626133856a81fb17a431e8ce881df03bc12f825504ca1ff2077c8dd04d60964401407f831e3c3c75a80e901161ac429c848c800310ac29e8007040a249c21580390a7a001c10288a5125201fc1ff800119fa0bd2000c205085614f40038039125222941bc88df00fe0ffc2c4891f11f2000407780550da603f42d785b10b6a108449283870da6080c48f891910de10ec24c835b0dea217442c871f0ff6055c0ae801b027e28ec4ff85870cda311a07ec5890406119c1aa40ef80020814215853d000e23e403f8039114a24a41ff837911be10942c48203123e246443783c901de16bc2d885b51d9a1084335892501fa1edc3dc87bb0f7a28744e587450ff60a9c0ae854d003611a43028b0108f503f61018d2f09320fe419387ad0dea1dec38788550bd61d7c11082d881df1624101846705f213bc1d54001840a10ac29e800711f201fc01c88a512520ffc1bc88df123221bc07580ef01fa0b9402a86d309c616bc2a08421124a00046a3818885cb0814215853d000e01fc01c88a512520ffc1bc842511861b740a3845d0b5e3b3433d82e519511176215853d000e0814494807f007222941ff8379084a230c36e81470b12080c11984ef18ca0f2446188a50406247c43789290856))) (q (q (ReplayFast.packedGroup 6 0x24b44a08397081631d43c544338c9e1b2c217c58f1e9d09d647f827504b200cc13d800f085d09d610d80d504b2245c01980eb04660444417825712c209d44a0837508630e54200c79113a23afa10dc0d504b2245c019821b11fe0fa41fa8941119204444178275810a258a10dc259122e00cc129882f01c2044449b8f5f0dba0f7c18286ef0b7a170c42740d584b2245c019887d043609d44b280d50802171c2de85c311923d7c65383f511fe367407080ee8803245c56d8adf0dde23fc139867d07d20fd41138ca71282271446440d592ca09d410d80d5115608cc075825911ca258c48b83970f161e5420083e515b61bbc33e86151416329a1f2c5c707ca2322200c6b7125a0ff60a083fc84eb086c4b282298d5e1b6436d8483194e170c33e805b0c3e1bc436089628437239412c8917006603ac119896104ea09e47228227045210bc08c81af12820dd41c9878b13c610044b286d90db614942e38ca701160c5c622819b0436071a200c40112c510be01c81288803100435a8a0b0aae041c4b244018d6e2424496438389a2374212cc233080200cc089882f04ba096447f88e51a4a0e0c4b044098d6e339a203c80d0205101636f81988803044c6f0421f869a087a1fec9e313ba1904145873887e71bcc37c83231afd0fc60918111105d0f9601c88ab03f220440b4407f822201fa1f0c1f902050f1600e890f0df623fa1d8c6dd0db6066a1d6c1dd029d0eae20b801d12c90e2e0a38e1b0dd50e063418f6a86e31e344e7435b81d6379a1abc3970f2227443c587eb0b0a2e8c2b884a1094618420fbc1f7139d0d260908d54833f16d42d88547033d0cfe0e480c103890cee0a08a3c863f16bc14942f5920a1a0c23242a594e60bd41ad86ea85470dcc1ba892a85270dd43ed421b8196086a125c1470463137c118423b8a5a152a118c0110759087e3238243055108162db81aa8407074461241f782821e320f6c50f0f99067e22c860c82db0e046184137852608c2078c6df0c1d03be36f8ef6819f07240e2808b01061c62055c24b072d0206005800310750076055853d01de01d4040842b01e211f400e890f019e249c26b816d0b86144451240cf8cfe09b406787d5026d007603a801d010203bc05580f1040614f4179819f124e0fbc0b685bd0faa12bc71e80f71db214e20cfc0750856007407780ab01e2080c152846f07e623d41a4843d0f7e20340b4816d80ea10ac00e80ef1fa21b7419f40f181de01d421580f111b205b44878701086505b603a80f111b203bc055801d08563ea44a883e5140d03c603a89a3003a07dc078892701ee312c4a880ef0dba02ac03a801d08561c041c5819e82d316bc081c5830bbd03c607780ab00ea10ac38080f1121e31bc2e187d50a223bd2078c07501e202ac00e83f30ce611bc6ea88f50f7a191c6ae40f186ae0d4447a89c1121d03be03a89a6815b11f444c865115a202b412b8ee11d6e2192056c47d0aa62a6c2b385f51dc102ae0788075810201d43298843015a163c055847d076e12dc03589f71d220cea055c0ab080a0074072c1410b061be43098a0f136102ae072801d0b0624ec4978873126a03bc48988750406020405682a30b1e000403a86531e9223ec081821f0df207b421785c710b210ec05587f9067a25446e586dd010a09fc0a381f3116a14d40b4410381ca03bc4898f4911f600742c18639158a24bc439893510ea080c04080ad0b1e00041fd831f0c06304408188c5099a10c2081c40708120fc411d878b0f26287440686f30d9e147a077c0ad01ca007403a829d14e628545cd8399020603bc10283f302d90a8e05680e5003a0a8c1b8893e870f14646884371880a3d8c49442a380ea047e5398a15023e0e62056c0e5000200740a98939080a050472980ac83f71adc6468a3881cb020403a86b71bca0074215800109ea080c1cc839b154e27046eb899d1cf6037c2f48639185d01d60408075054600740a983870756039429e884300520dc4202831f1e3e244c49a8873125e091c31e85e903f6133476683570cd615aa0f6c3f101ee07b4590885d15e90eae040807505461adc00e83870b1e054c421802907560dc4476886711ce21a446f88f31e921be446e885d139a07b469788bf11c6171c0d786dd1d9a07cc0a3867b1a610dc61b8801c875700740a983fb0802254436e83e0870f00740a98421070e0396470858301c90e1e00e81530842080c1c38f568053163c3268028870f0ff403a42a3803a01d41d884f50546000463b893885470ec422b83708457222c2b084771d5505a647d81af075620c203ac42b070e24a40b4894b11ee00740a9808109ea01bc4d28247078a254449b83f1040622742c7807507f63d5a03ac1af181601d47a881f282d30e1c494801d02a6020427a806f134a163c000816d127e1adc47b8247078a254400e816d127e080c53383fb113625f44cc808102a618f42f481fb11b608ac7a38a8b13b605a400a86df148107ee2c18df90a2e07ec15188290c6101be2c7864d108600a623e84bd096e03240378029004e359a218c07503e508ae358853704562b9c0a74387803a054c1c384218d6e0e641cd83e399ce08941d4c2990d6e339c054833719ca1a2a19fca0712a10a9629e88d9095e0494514428f88de267a040c0811dc903962028141015b184c5d4833f18bd) (ReplayFast.packedGroup 6 0x1cee37d8653171e1bac7a18b988e730e641cd803313b23ae413b472f8dba398c20b827d08921a3e1b1868e82db19dc76c404782da011a04ec0a701391cb63568703042a107404e472986ea0fac1c7472781020f7226bc34d09ad1c9621f86c90e47052c1de4721888a0f740c586c88e33052c02447178aea204c75f471587d60e52128c40b04a1198623c8db68803100421943238cee17cc429422f845e2082171c449065a07740658048816f0a2c1b983af17fe075c5958661064602dc393420d86d2157c10684ce826f0b8c09b471386d62fa2387c00f05be06bc0cc470b8b22196a2c2c0810092211422240038006161233ac0030ce919a600186688cc7000c3314165800605921b4c00306d1033e00180ce8ab7000c2ad4037800600da2afc0030abd0a9600182a483e7000c0f9434f80060d3a383c00310c91c0e0018f8e8e03000c5f946c980062e9a34ac003172d1a3e0018b188cf3000c5c4461d80062bca26fc00314ed136e0018abe889b000c22644d980062202267c0031511116e001845a899b000c26c44938006136a22fc00308bd05f600184ce815f000c54140a780062752052c0031335027600189968103000c4bd404b8006295a024c003015d011e1f6817c808b0fd471b400d8b1e1592005c0f71b59000e00680030016011c44c80450ca62b52022c00d0006002c56a8049010202742938899009601142ca84be80930034001800b008e1a54024804511320b1c040809d0a4e19e4025883b1bb21ed425f84bb194a163c249861d12a210dc00a4047801a002c001801d105e22647378003001a002c40186790516029444c8dd90f6a012c0228047099a20b452a80a6899b000c006800b100619e414580a5113237643da858f09be180c31b864d101e242412384cc89bf19e4001800d0016200c14580a5113237643da804b014f20ec01481410b06395c40740a5814a0034001800b1132007473840a5801a000c00580a510762b5444c80810006165452f86c90c9a124a052c00d0006002c34787b50cf2027405380a514b62264380864d0d8a1aa461c8825002a1bac376867709bd1c0600680030016027405380a514b6200c40786790282162434d46c98102027402580450a4e12e2347c00d0016000c380880289f719643654081810213ec27f88990cf2012c022868f1bb2221c25c84bb0af2194c3268869112a050434dc28b1cad1a3e430869b010213ec27f8899009601142ca84b881030034001800b0d0e0034001868f10d2226433c80a7014a027402580451bb2221c329884b0b2a020465286c88d1f0034001800b0d0e1a3c33c8899014e029404e828b1bb2221c32688951b96208c42b8e690d911c066b786788d1f1a6c34788950cf20a2c6e588290f42226405380a5013a2c44364cbe5086e2272347c67900960a2c3208899008a003423c861f097a179c2bc85950c62020441388230fe6215c34744df8b82172426f4237840208da347c6790282395207dc0fb1b1919e643a86790d1d1a6e6ec88868d2b003400580030d0d1a3e72188748d0f007441746798d6e226233ac55f08920dac4bd46698dba2a0c3ad8f8e8ccf105c1ed466396062b0c20b8a831ffe05241088b268c8b29e401c424b849619ec509463b84ae2a420b2cf8f02ca2a02272c59109c918ce1f9869286d3113c224836912f518ae36e86fb0dd9125e1e4849706fd184e20b8a9e8c1f105c2fb43d186ea0f42301c5930d9509061a68240850f104414341eb827a07ac0ab460196b2281465b40f187360e6420d8b1f01e229322f7c6c70d8a165432c45d9813e031c77645bf84ca286a2dac5b71749161e17e832b05d516162278449083e2e9a245c7e30915125e37d803889132b6c2448b1700110ca608c81ca840707e42c341598b8a11dc72440b58ca21f4200dc14101fe0dcc3ef87e913ba1fac3ca871f1eb20ebc5f3839302b2055c10183291c26006c05a849713fd15d61ba8c4085f708fc1a683950f020bea2afc44f088e08544bd417d8da60f3c57b817902fa314a22bcea70aca001422b40cf8322033a2adc47f08ee3a922abc34d0ee114e606e88fe891f28d437886b10db61b642b389690012123a28fc7eb143a395228bc42f000d13d627a864d1e9d13d67a784f50d6617cc6bd89aa89eb11f45708a9b0cee03546bd856889af08fc15444d581ee3bca266c4cd1051037633d80dc899b0dcc3ca87a10eea2ecc1d78eff0559128e2c78eac894317a431e8e8715f5122e4048102890b0e6c06a839888eb3294496445780561d4221ec359068a28ea21dc5bd1f3110ce1ba824d07d20e3a1f2c337058101fe0d7807f024620ba1d4c5c70de10bbe3268b6c84eb1adc1d48ce684b303e4779421b85ce0f6a071c6f10dda1b6c29240d584b2245c019823301aa086c13a826304a620bc07189631e9e2584075858f072e1e542f4863915160f944b242758436035412c8917006608cc13a8257105e038c070810d1156258c3278433108610ec177843d12b2163c57089ab17ee19943748686887b03ac2c2843d0d6e24b40a083970aea1e2a21ec64f1c0e157c21e42ef8d5e17cc177847505d510ee11980eb04b2245c10d803301aa09d412b882f01c6043445589630c9e10cc070843b1c0e157c2ae843d0d5e18543778964887b1ad430f86e312c910ee35486b707be)) (q (ReplayFast.packedGroup 6 0xe1409481a282ab1e2c50e8e688253376436c86db09061b7436686a90d5e0e140aa819d02521894119822900aa1bec32683eb13d222c407b820284531b6436d84830d6208a43ea8566845303ac35786d90db6120c1c28155033a04a431282330dba1b344a883eb04071bcc428839682531b6436d84830d6219f437380110026002402d85670f6a164409441558db6080c71e820313121abc36c86db0906189411986b102aa159c075805b0dba1b3425985110a12254446c8ec301161bcc1e2885d07d215ba103c6db1c79080e36c86db09061ac40aa85670df61934467812302221ed47ca86f0812f025c36d86d90dba1abc436894d11e219f44cf86fb0c9a3b0c4c288d500a60fac5aa84fd0c4a16341198202812f0e1404b899f03e719347fd40978db61b6435484830346025c37d864d13d2100a04bc6d90db6120c04b81a38db61b64357861f0c4619f433f809980263af204bc6d90faa1b6c36c86a9012e19f4371886d18d6016c4f4870a812f1bc437d865b133e016c2c888ba8123043c0908085003a29c44174085803a23fa03fc999010a247c2878091013226442f4807f104e1fcc04b898d03461a742b88583173a22ca0d1c091013226442f4807f01cf208c3e940998132265432681a28133024404c88b30b06039c40289950a1a00744ad85db0df62e3c7404099932a00746ec895b14f2260204bc50f0af61f32048c085123e131c26284c30132025c04886390c8234f455388ec81cf143c07341ed9a7e18ca023c3ed008d073e0e881ce815b163c05641e784220ca20d6c1df0ebd066610a8712823b164408e4077971a01da06ec7350ea5021606e89810b02021206ec085132a26642878199034a23b406e86450c6e19344c885e90942091c03f866b105220843ca88151f8a18344a483750e520e4c4688545075226320ccc8b30b0602164ca89990a1e02144c6819911da068c32981a5116600744ad86fb19ee24d41b98d890a760fec33c88d0834b194c32241a39bb226020ccc96b012e0244444850f0a1a07b429587f50fe21fac3ca87cf0ff21fec40281a31302190c0cc84a7095218d403f846b050a0a843518393020a03cc2a3870d0ec617747ba8206834707b43f887f90fda272c3fa87950a562654000895b0df6068c45980ff1e6e16bc315894906ea2cd41c98907048e1bc433f899083471bec2878a790b2a18dc5258635051624d20ccc50f0a1a014c32184a90f96039e3f589e30ae21a8403f4085932a26640738805143a021407388050fd616bc287850d1d62291a073c9951332037428685db0b5e06640738375085a25420ccc50d0bb616bc3c58a1d132a2664042c0770de618ac04240e78a1a176c685899501ba039c4c885af0a1a06644688a350de21ac435486cd0cd626ac6f883ff1ac1039e2d780e711a206660d281a30721039e286842d12920ea4369866b0c72358206ec6fb00ed0216369894880ff143c3174077803a259400380770dba254403f82290802258203fc03903ce01dc36e8951010a1b6c06e407783ce258c01c800700ee254404288ab03c611d428b84f512c201fc0758209049623fc11c815f11c9021646488ab01ee01fe1ba84e1072101de4b18039000e01dc07385c70a2e01fc27a81f311fe2584042823911c9039e0738077000e258c01c8385119206b429c85bd033106b64b181ad000d039e003896301ce23fc50988c9035b10bc01c88ab03ce258c00384f512c208e4472858301ee07e40fb815f1259039e0038a1301cd01de0f389630072001c45585290a6a160c11688c901ee07e413c8ecd0b5e35ec2a885df09ea20444b087950eba0e5c0d68233049a01dc59b88fe84f3232407b81f90cd614e4217858319c2050449684f512c208e4126835711ca2b044ac422d800e00e445585830a6a14dc356852912c6171c51b824b078a145c27a89610472239404283f1105e15a423f84630459079e4b18039000e22ac0f383e907ea254446485c70a2e13d44b0823911ca02141f881f30ad214a429b8463105e160c23f822d9b4225620f3c963000e255443d8039115623fc0f385c700fe254406e859f0db6126429a8a1312c2145c335856108c6078c35a86d30bce18e421a86090796103c2068813102e20dc11641e38d6e11d206ec039000e258c47f807f12a2171c455853914261ac435486d91a5a145c045856301aa04445a08b9506562cfc0678279038e2cf40f180dc84f302940ee80dd878e11d2067c3b10092032c0e3407f8b8e01fc76680cf01b9079e47f800712c600e41c28f5f0dba039c06e85bd0a6a066628b888b041204a42d680e107ba079c28a40e78dba001c4b183851d9a170c2de8d7b0a2e213c27a819907760c5c06a802f011a028404f80ef0e1e0f6c20280e704f2109c5608ea68333258c00380390a2e13d476685bd0b86213c6bd85af115623240fc80f70332108c203879288471b741c28bb3125a1c3c1ed84050eb6108c002835f009209e40618b368333213c36e8233166e030c04680050331012e23e859100951da60938cc286cf0da410584db099e10642234337866e0a6a1afc36706be01223b3c703052e2d24540475f83ba076c54f429985320efa39fc65116750d5610a83548e7b2a042488703014e2f1c0b543318662135a272c84309c9154e23e8d670aa6159a0adc74102b5) (q (ReplayFast.packedGroup 6 0x76c4a6899d11e2191c485834d04860e6c1d886a9077e09e449c43b18dda1bac7a181bd0149076e00e895f1342267c04384370dba076c7a18c0f0d0909ce00e895f04e625340ed81ac84e700744af89b9133e26741e486390c36021c485867304e60cf4223844f07f6077c10b838b180a147467b865313090e2e3488a2b187909ce36980871216328c31c867310661a4a136c6ed0dd63d0c05241db810e268436e8fc501e21bb20d6c44708921b2442281db0dbe0f641cc8a730b0d02967448684810f267c0d6894d003a257c538826d116e021c1b284cf11e202942268c9b1271029605281dd0d16329449c4087803a257c4cf8273035a253422781e913421bc437585af0b4e1aa436c86c710da021c1d88938810f134c223841d010e029a101c1df040509ce4d08273133e1a0c33d886d0db60e2c0d68a710a1620ac1cc89c107360c2c06f801d12be113c22381df042e028460286b716e50ec62bc86d305fb102c706427394e209b64268a69105506b600e895f041a22dc13683fb003a257c0d680e5127109b600e895f07320da422382fd099e076c1ec41ad882e0da422381ad099d097600e895e845316ec1d887fe84070cd402441a380d60b12094c0c50091027602d8adb048a004204cc0bf0581025e33d845c80eb1c24194405b8d5204a404e807500b6099c32780770345016e04e80750252016c36d86d90d52025c138825d08ea080c47289df0df602643634203813a01d4094809704ba11d410189590c9609b46928271105e1b7402a823304f209cc49642038252025c12e847504da09c404e820300b61b6c36c86cd0d521bec1cd86c70de202640088c7b0f6a0d342e681bd170a30ca04cc17d14d2166204bc09d00ea016c04c892312be025c02d809d00ea2e3c4af4099813a01d404c8499122e04a404e807504b611d44ac805b000e080c37886d900ea1b742308f5f119208a424144998252026412d849908eb027410181290db61b64357864d08ea187c00880368933126404e8099040604a4137825b0db61b643668dd9094112a61ba84a787d60a8608282a089431bec3da80111d86233c72c857c893334a423a8eea813304a436d86d9013211d4775812900b6027400386dd00aa1b6436d809908ea080c2508ec311820fac24c44a18252016c04e80070dba015436c86db013211d410183e91d8612661ba8f0b09cd120e01c88aa88eb027410186af0cc1027604e807f803a258a023c07f008d02de03f80b6803701fc00d443d80fe10f21f9c07f07e5067e03f819e88d701fc4e4445980fe35fa21ac07f08b1109e03f87b0884701fc3b040b380fe02ca203c07f1c61101603f8df487e301fc32f43cb80fe35b21e3c07f1a4501e603f8078877701fc51d42d580fe0b5201ec07f00790ec603f8704875301fc3e1439d80fe132a1c8c07f0e61026e03f809a86af01fc3eb432980fe1c42178c07f1965092e03f8bba83ab01fc5db409d8a22027402d820302521b7412582f103aa25444cf88d9045b0dd411641d584661b743548ec303aa07a418c8329026a144c15183930f1627744a889bb12790ca64a8899f11760dd42c48e9686332b3c4cf42f18496027409482330db21b741788951127a26ec3cc89c317662cd439480eb121e23640458edb16a50bc604e829d0252016c36686a905e204d44cf852b0af63a7c2b9424b8496249a178c3c31ae60f020cdc19b03950a861ca82918f261f9c2be419b813e084c01681c70212066a116c3eb1e15027628888f5013a1944772409d8496249c36e89510252098c48783e906ea016c4cf826904ae05f410182330d5e187c28084fd08f213dc04e893d052222ec1168155072908b6075810504590a464938d97133d02764c486a9013a22ec53f822915d223641098c1a8497092c31b812904da099c11986dd12a2035c47a890f069a09e4139893c84f30dec205828b18d109ce423839a849704a4136825d04ce080c119805b0db61b6436e86af0c3e00dc0088a6909fa11e401681e9073603ac4cf898911ea243c45d834d0c01080e36c86db0252186433e80110012004c02d886d000220bc1018ceb171e035a101c1290d521b6c36c867d0012004c33f86e3070a09cc6f88e3c82531b6c36c86af040604a433e80110026002422d86230c9a2b52094c05b0252080c00386db0db21abc31286210de2193427e8290800f1bec003420384061b6c3578e3d0a22189431084790cb508b65a988d884071b6c3548203040e38f45a88ee48453162c082851d0b6e0e742da42078df637c2101c01d0db61b643578963194e193c5a341a394a237c449341298db61b64357839919d632a431284791dd502760cc86a90139044e0548c28819f1b6436e8f5f06360c64622832b05e2003c067405b8db61b6435784830346016c312867d003a329c094839919d5016e36c86db09061ac410182290b86159c02d820704ba044c0be42078346249c00e812912c5016e11485c300b6081c30c86c10de108a636c86db0906080c103861903461aa40088013003a20bc0948ca904521bc43ea839b0aba1b1a114c6fb0a21081e36c86db09061aa4357861f0dc61b1471e42038db61b6435880330012170c2b341a39bb2068c3288a528347376436c86db09061abc30f8623162a19f437385070022016c3da858f040d04a636c86db0906) (ReplayFast.packedGroup 6 0x105c36e84d309ba303c2e686ee80e3249c1ba88bb01fe0a5414b827f112e1b4c2c48dd9131201c441c80d30a561bcc42e88550f2a272c3fb8393195e30ec5358025804a092a038c3c901fe3a4c4d180371b96243c4148ddd0f2a23641f58d2680b323d4074807f03e604b4038899f124e0c6405580a71176269c1fd841712a2051c4d1809900b2243a04cc26301323b8a02cc92707d201620a6c52b0d4d051e3698849124d04c661e8c6d10a902ae45d83bd026a15fc295844503d23382038c12d11ea01fc07481f31176269c02380ab077a0efc22281dd075a0124002814714fe01c416081dd0d52085c09886191425051e1df86ad077a037c0a382c3058212c425a4147877a037c0ed800f000a0efc09a88bb028e0b24026844503d2160c28f815a828f1aa4356865104f6111410b85c7028e12b2055c8bb008e0ef409a89a7124e027c772806b05820b243288797029e160c002800f0a3e09ec3a080ab00162362098c6ad0b3a33940a780051d4d011e493841712a20dd436980a707f6269c29e8d0710ba21543ca87a7102a011c487813107d6236425782130106072c0558ee102ee094c1e9413186ea0f3c0bb80ab16e22362055c5c70426392a023c41712a20dd436980a701620fec29e889712f20fa475f83cf134605dc02388d9095e084c0e3833f017e18ec770404787d20dd407b80ab008d04b647a828f00fe0e6415381f3117615fc09686a9191a23641cd80df01c20ef413e83fb12a21b4c0fc8e5c825b23d41cc826713460efc09883c281d301fc6ec8989067a07cc47a83650d920d8c1b5890f134e078414a82b905660aec1cc892707ae268c15f883915d2053435586ad1542090c33e8e3d0cee023c0c980e9025a3b6c10581c6857f120405a8843097619f429341e191ea37644c489a70d92107c1b2890f06d60cf40ed83bd03c20b3c49383d71346194402d8f8b1d5e0b1c55080650cee20e460c872705d900d601a817483e723d4001807e82f319f433b801082cf05fc0bc83ba82c3107c391403786ea132a001cdd9006e058400181f3130a37dc057c6fb1315000e00182bf015e059c55c41f3806e05846ec86b703e6261c103898a83e700dc0b08dd90a5607cc48e80030bd20b6417287b5044a094c58189050e2e251a172c5e90a5600dc0b08dd903e6247435b814915860ed44a381090aea233c3ef857c85b300dc0b08dd903e624740018261120a3afc16c881b0c3a1f9c2be88ce85b300dc0b089fa83e700dc0b08dd9000607cc4de41a78df61b1a0b0c6b7000601b43298de505de16544218a96806f37644c480370422058408c845c82c300dc14e8003034e0a9c4938f8b134617a44cf852b02c23e04129890f1d7e204c16c84170aea254216cc29d0006069c15389271f16268c01b899f02c23e04129890f1d7e204c3f5852b150e04d415e857282c300dc00181a71f16268c6ec898900da0ed40a586c90bee04c61dc8dae806f0a7400181a7054e249c7c589a30bd208cc46c803712a204c44cf852b020a05942ba878a82630a7400181a7054e249c1ba8f8b134614f409880eb09c2094c265890e826337644c48003034e3e2c4d1829d054e249c22e872d098220e41298401121d00de0d38dd91312000c16c8037107204c4019859102c2380c76741318006069c46c829d054e37644c4806d02620b941daca810e0605aa172c99f0a560a7400181a7054e249c09a82bd0afa37142b942d9882e000c0d38227164e2a1a0d3cdd9131201b4001823303e6069c0a48927133e2a04381816b01d6042407088d90afa1fa43ca81650c2625420b2c3750e2902be00182b500ce029c1de406185ca2622001c0af00c2000a057c4750ecd018603080af052a0a5c0b0870302ca0e6437d8927003e13847c082bd11b237642be89890fbe01b4583851e82cb01844d386b71c0e37644d2898b1b5e2f120b0c70306aa1c640b740af8e4a0b0403380a70ece1112030c3b500da018439282c080c30ed452c859500da05942bc827f052a018409a8149029620e43648e931cae268a030c29504fe14ac0b58fc71f02249c46c857d0fbe278c0b0857512a202bc20b8ac30d52269c22283db05b2372c15d8d87107201844d143b589ee029c21f806705820b2c14a83b50d82124400f859689ef059427b814b0d92111227bc3c10d6e3b92270c01f133d132e1f489d2845f08bc6e544c78ca2154a0c3c74d030d131629b845e898714dc23f845e894332141ce4195832a0f620a1c533028615ca24cc0bb0846177a23ac3630e051186134873e817702ec2ef43a78d4a0e9c2b94161943a058222ec06d0b2205d20b8c8f702e20e6205dc0bb0bb50ff65388a150ed220921d8c91306972b2c462432d8d8201da181c36906ca1cbc5ee80810182031470e424984920d2a139c41704fa17dc3cb42438ca22a6a0f9c10b02921cf2065c4bf09ee12f2043c0cb0486021c45b8a69060620aa043c27311e219040f989390516021c485834d073208cc15483fd0ed509ce55380ca848738d406541f3933e032c0f98cf683f702041ed41db883e05341de40cb84e6021c4cf839913b20e6c01980cb025609dc112890b11e20d344ce867303f6313449c40cb810e267c00e895f134209cc0ed80cb073617bc35486b7076230b2065c9a1003a257c223808704e61124065836d065a))))) (q (q (q (ReplayFast.packedGroup 6 0x279437840ad8c3a2b2c37d86790da60fec37a885706f617a42e3814d0c35027646c88db013a1274273409d8df6233c0d28653113e33dc65288c4811f0a7439786fb008d02162a4852f0a5a11aa038c6b10db21b6c2ad856680d3095c03840238326171c6ec8005023a023c4b180691176008c51a8a3701721bc4358851112a2268c4b480eb006d01a6047806880472624011895107d20dd436984f91346016c23e8245013a03ac3798ca510ba24f43ca8e37008d008e4c486dd1426021447a834d07ae268c23e82451c7a027429a89770d72008c77040858dba284c4c4889712f2171c042893d01d2268c23e8e3d015a2c3a047c11d03263764002808f030621ec4aa89591156163c27a8961047203a44728ac11259060e2e380050df618ac51a80b900aa1aa41f48375034e163c27c898682b3163c11540e987ae3afc27783531026207428d8a1d01d20fca08ec1931bb204740c98b9b124d04760ac8b9b023a29443548a3482b3163c0c18958823b2e6c0d38916811f064c6ec80690b26074c21c86ad034e25640d288e480d3064c08c85c71bb2258c4c481e714b2056408e8069011d074e002859308721ab40d38d2509ea0f5c4b04193800a07644af8193133a021c4918ebf103a1e543ba8433129a074c478821f189e09fc49c8b03133d07664af86fb133d074e0e9899e810b021420b872083a7257c736861d010e1c0449c8923129a0dcc1f484f9133a064e02d80b9048a1bac2e085fe83071bec0c181251dd502762e3848915b62c5c2b3809d0026117a0c1c5c70172123a0b4c6dd00b6253a0aecca51279056e023893c82a31af4196414f8dbe086a0a3c4750ce903a60f8841301d104b629b8150825303d417840e9827a074c0ec40d3976a0d6c71340238bea1ad200cc01900460ab205cc05b0dd902661718446810b199c22184db066609ca03fc4c30ad101c62fa8242800b00144884061850a18c2029c28b17990016042807f121e01c405c890d00c223e404c88c1000a2374539839b00a6242c06989050ca629745c7873b09461bb2069cb650fca274463c8cce80a7285409387fc800b01c404c88c100c223e405c890d01a60014482805301d2242c093839a81d316dc07c84aa800b034c00280710132243c03088f900fe054c569858f024e11fc70186c681a70a7404c806111f2243c05c807f00e2054c06981290dd61bb47a1812d0b1e16f4525848d01d104b6487806111f201fc03881530172026414e80d304da04a6354839b0732069c4ec8bd881a70a7404c806111f2243c05c807f00e2054c27d80d30d521b7439c80e991fa329447d40d38dd61bb47a1868509ba17342ae839a8133018447c80d301322372069c19d14e63a2c6aa409980e2026447d81410b0602e434d890c8133243c03088f9191a067403881530d6e0e6475c809880c302e4486807f121e01c40a980d311f61adc525806116663764482858f1d8e242c2f488fd01fe14ac1ba86d31b720e4a030c90f00fe034c47d807109be1cbc46088fd07d60182069c0d3118203a403f867907f6039403840e981a6230403880b9121a01fc46e8dc31216171c652837e81a701c407b81f900fe160c26a81f70e8a0fac404816906fd02e603f890f00e2034c46081f901d2193c52e8d010af22a9c47c814101ee28f41fd840b12a218ac21b8bfd017103a603f80d31182016c03880e911f61bb437580b90b7a30e448540e991ba243c03f80d3118201c467b8a4b0c9a15e4482851d00a6030447c874b0e8e1f3c6ed40d380b61bac37685c10171030602d8424817319dc234409991f223041a4839a80e301fc05c890f122202644518071003a23fc0608cc50c9a297a060c8fb0182242c486852b014a23f4369837b1fee39a2052c62b086e140c05240c1921a23ec46e82110892113c19e832f01821bb4375866b022610a407884c911f103061088449089e0cbc36e8c2a8173243c45186b70d8e16546624099914601fc4888099010902ae2de8b0e813302644878df711f601c446e8b9d11f20a2c31b890f198a086464d864d102625444868afb0cd610da04cc603121d01fe1e2891080e3243c48883c5158e3312030c0f700c21adc47d840b195901865c686531989016647a8a1514e60a9c27683a0808f011c47a805903e6210c13f8aa70732268c15a82b704ca11bc1cd899f0b3603ac5368060808f23d40f980e900fe0164038899f124e0a5c13f88bb112e25e44d38099008e2f7422281e909b6236407b8dd90b06262405589a30c72372c72b8219104604d409f8741100a20cc42b851302ba060c08186a90172290c0f640ab80b619fc56f8ed90fa9026614b8071134e17e44cf88bb008e1a544878071133e249c14a88bb11b203dc1fa80ab12a2026401b86b30a6e14d44d188391f1638f451140ab91b207e436e83dd0cce05dc6c38c0f0dde16bc0d58da502050266487892711b20fd445d80f700e2267c14a829712a20ba43698037134602ac222844701821ba404c86510c2e16742b040c180b61bbc05187d48133016c04c40ab8d561bcc6ec885d13121e542b6824281331ad41e0861503ba04a41654071934e22ec49380ff0a7a0a5414b827f00e2254420b86dd0d2a11142c2866711b216240f480c10b6e026417580ab1dc6268c6e58c63104d02ae119826309d6268c4108dca8133) (ReplayFast.packedGroup 6 0x121a1c34300090d961c0800481df03bc0024145828a001202ec05d00090d865fd800486b715dc0024353955a00120d7c1af00090d265bf8004867f149400241b5836a001219acc1100090cce1798a4c86630bcc4ab432d97ba001218dc9c100090c5e1798d86862732f4002431185e63492187c84f00090c3655a800486172a34002430996ea0012183c4cf00090c164b7800486032f8400242ff98160012178c75b00090bb657680048107020c00242eb860e0012174c30d00090b96184800485c70bfc00242e186c2001216fc2e100090b76187800485b70c2c00242d98cf60012167c30500090b2e17986848113022400242c985be0012163c365000909de1798276857f0bcc1b642bb85e60baa15cc3170009022e0458004856f1a0400242b58d060012159c31300090ab618d8004854f19fc002426184c20012129c253000909ae135800484df09bc002425f84be0012152c41720010a5636d8606841f083c002428f9daa372a146c2dd0009051e0a3855e85070b04161806d0ca909ee188800484e705cc06f817480971acc260804a80330a2c484824710521e543d0877500322ed205bc0871245006600c80b684b719ac33f8693069a00120ddc25b116209b437586ed116e09cc18081bb0cee3bd453a88a084e7096c45886c504e611ec131425b8d8a193412d88b884e7091445388a908161b1431b826d0dd619ac28e838a84b717ec12288a704da1bac335827311420a94454840b04b509ce12288a704da1bac3358273046615646a84273916e14ac0d38579048a229c1368e81074203ac2a586490fbd09b6354824a84cf1bb47a185cc84c70e6405284370c561a0c18288e90b99092e02d88b90496001412288a70dba22a42058673117608dc12d82391141096e36286390716194c28e88b0849731ac341824b11420d9412d8b551175096e63586830dba1b6437283010a0a30344f680a101520cd410b844a84971b74454805b1172091445382831cd109263fc8908848b22ec12282378df608da122c8bb0d8a17f445d86c70d8a09142fd86590b1e36bc45b42459176007445586fb19ee194c2014243814e111a11bc01d11550886538800483572b7c002409b87d6026c1dd877d0b6605fc36b81ab0eaa1d643d189c707a20e5c11082da845719441318e4e843f1904290851b0fd6287410c86f90de60a2434e85ab08b1065620d8194843700744b041838602227a08ec25b000903a61fa8f0a806b38d45348fc701ae0e82012c647023900364218025127e25f444d8dd9131600d405688bd0282032c2c1851f13421d042c78de5076e11f4356804d1cfa0032065c0e50822104c0a0857b1806147c5068741100a215c65d823708b21bca056c6530b2a2ef40368479097e149c10a8eef1e020d5201ac98b0ca6269405689a101d216540368035097e032c29340e9804a24fc45e818303c102b64c58025015a03a445e40ad8b1e194c5de806d08ee12fc29382151dde04341aa4025804a194c4fd4025804a236c00188bd015a1adc2c181f91bb2262c56e89a1027716dc24d857c815b1adc0668dd913162b744d08daf154e2692012c003117a1adc44d819d120601542c186d31bb21bcc4c5885d10aa216c3298add0f2a1fcc40689a115fa32ec295813b004a033455380ac804b272c1ba80ff169e1fdc1c98caf0049080676e898a83db1e5469341938bd228020c1c97d1136064c49f8c3902e2060c78b88da82e303fc295858901ca05046018373003632542098ce10fe228341c9854d1876101c10087fb10ae18140f640e99316269414e842b12fa226c2c78ac1127e160c65280e50282104c2088e570a3e0a341d287410f16201411b83910f5205c4066800b01d203ec1fb840482e328540b8420f80b629920f9c98b03e6033431b86fb03ef0a2c4c5805b193625447e28e110cd60d3419841f38df60302000c00112b2262c37d805b19f20a2c10c876b0fbe07cc06686ed073616bc5c141f39316016c26b8e1083e3098c00241e7942a1a1a0bec17d142a3c541cc417d94e2173c6468cd102fa13342e541e1994a0152027ca1d13c617a437c851f0de636a402781d70da60e743d9841483b7033449341d986f6102c57b40618be201820e9cf910009039e2268004819b039c0664183819a007448b8c0312521fac3158805041d033600e891d019a060c2c788a51246074c49281d912260504601892914a21fd438f87a104b22bac4618951085a3b047e241d9923a074c492864d003a294467b41d38306007448b892903a61b4c4a881d912261adc76341d9803a24a40e98a51019a24742c789230d9a3a0436786d10a56060c4528579123221bc0a08c030fea1fb43f5871f139620142a4846d0752039411b83c683a7033448e858f1246060c45281d31d42244a0e9c0cd123a163c49181938d6e36ba0c1c91d0b2a0332073c49d1dd50336073801d122d00d625f8a6d097a033401a411d903e242207ec63d0b06050414583af19060e9c3fa871f0eea3cbc124837d078d039e527811d1226247436586530c9a237c49286c70d5224244108827102a20344948a0901ce1b4c07e8951000a18ac1b4820d0b5e07a408188a481cf1b2c32988df0c9a24940738908829b0fec223411d8d6e069c49440ad813a3a2c6468a73002a3a2c5398c8d02fa124c40786fb015a)) (q (ReplayFast.packedGroup 6 0x202437986f91976104422c40c98d6e24ec36989a508161fbc0d288f2816f02dc20d84191ef204ca02ec2ef0c9a1adc4218a79015a24fc47b828b0c82326c10c89510ed61f7c26b857d004a084402e81af016e3ec400a841b08320d8205bc6a91b1611142ec86a90e4e07ec0c5832b0091019e03382731ddd00ae4fd809f0df629745258ad71dd21bec52481b91bb207ca011c0b70056376405b85930046032408c81491316269423e82ef0c9a012c42986ad1086099c25b8073097905262c986fb14ba069c6fb86370d52052432681f31265052649d812d07061bb47a185bd1f0904b6145816f09ae1db44e18bec823300744b284f50435043661383de819300740a980230192043401c85fb00460a747aa8247016e04644be893f0d6e08e41be895102921b4c1ba80250de6064c42e885510b214c42998795102a1fe40b28afb19920184080867108d5046612385930df6069c3548a091aa2204c50e811905a6254208cc2390419043644d887b110a21cc37d8f6e819317a41b98db1007e006205bc023003a054c44789a11cda257c05b8ffb093a29e42ca864d1496267400c89388047008c4d088f1034a3fea05fc2c7089d008e00e802312ca23940d28f4e804700ac0118025017e164c37d81a71bee1ab43548f430dda1bac2de8119034a292477d814708ae254408680c9067e2b5208cc6fb1bee23844ef837303720c8c16c88f307ea13e2064c593034e1ab437d8df7034a292422b80eb006e3ba205fc00d11ed00ae5ce80cc804700e400e80bf0b26008c47b85c70055008e00e80c900460032064c211058e113c37d800c817f268473688f100460b1c710409f803a3d3a039c0c90a4d00ae08c85690232084470281750ac629bc01586ad146212c4039809f018e02fc09681c30c1e2cf2135c119004906ae02d81aa82df0fbc0b74263946e00920b7c3f5004600920a5c64f00ed052610881190b2605bc0a4814b060e25742fb8083014d01f61a6823f00f9097e4a882470e51009601288d8829b13146ca4005858e001207ec6d5123502760738703083a0b842234025813a22fc12f802511aa0534362826311ae19645c9889f01fa36bc462426384be0534362864d09cd053600e88c9013a22fc320825f11b61aa435b88c509ce0a2c131821911ae20cc326825b14f210dc0f0889e804b0074464825f11b6027445f84e70b1e069c52e8a4b0d52193446288d70516372c5048823004a215c19e814d0df1098e1458dcb141220844f38815005a2bec066425f91b61bec12f409d84be139c329809d118e232c43188db14ba1bec0a3808f0b1e227c46280cb11a9097e00e88c882f310dc198817883ff36a423541e787063cfa0ddc233049a0e64066411b8b32292a07ec8631196355c07e40198c7a0062085cd971171037e0078298812320e4016c1e7073603ac01680870442037c68a81ff0bf6024408d810b104a15ec29585b70a961f7c4f181bb0f6a2e4c1bc86b71006242441841bb83ce00b4043839b01d60244085822101be345408d88250b6e15ec295839f0a95024606f809104420e6412f88a103ce00b4043839b1a2a227c2db81ff01d615ec295854b0fbe278c0dd86b71212229a0ddc1bb117907fe06f822107360e64189826b1172042c40740df84420e6c0a980df03fe0e64189825f04ea24ea0ffc0df005a08840f38087073603ac189831516b9037e2fd8091005a079c0ff80df0da625441b3826281bf00b406f809118f20a7e6a8856b10260cf450e8b8083ff079c016808702a608841c5839a81bf19ac0f3802d010e054c110839b01be0e2c048802d02a608840f38087073603ac1c28b550b5e0c6c13a817d0761037e33581e7005a021c0488221073603ac61c8c0305021fb45aa89cb0ba902460f3802d010e0074241839b012223240fc85b701d6037a016c39b01d6079c00e82db005a097466e88c90b6e05f60fc80df8916353a016c6fb053e24fc37d81e7044205f40ff839b0d6e0e6418d826b002a037c561851300590b6e1d781ff82a607fc37d83b883ff0e6c08581ff07310a7e16d829f07730074241429f87720b6c37d8221053e22f21dcc2db0736046c1d7c23711790b6e1d782db04d60e621d7c1e7075e0ed6735825c875f00741cd810f01d60ebc18a88c8875f003c1cd80eb0df60a0418ac5b7075902be057895885b7054c1cd81e7025608847378090810b33243088b610c1a19c40cf85ed0109092e5ab8d5b1c75079e1258221072e079a125c315173a14f437d83830442285412585af0b8e16f42e18eb3087600240fc85830206201416d83a58b1e2b5216dca4b1062050428f424b862a1bec1c18221142a2e745aa86ed061a1c1c15a86b10d521b3412586db024a0e640ac8583074a0b6c23281f9088e36ac5d84315862a0e621d6c1f90206356c779407f80fe158a1c5c8bd1aea0a021c1c6d90715099e27f85030ac108ae37582f304cd0016115800482fb05f400242f385e60e0a052c2f30149008e1798022874f3b8c0024097812e001206dc0db00090e961fe800487433e4c002430386060012089c2f30225033e067800486cf0d9c002420d841a00121cec84d00090e5e3b4800487231c3c002435f86be0012078c2f301e10e2e77a8004870319a4002437d8cc600121b6c2f313b10da61798e22820f041c00240e381c6) (ReplayFast.packedGroup 6 0x163c56081a5125a135445540b1800e09742c7807309fa118c119803912c217a431c895510f6146429380b1037e19c430688131036205c50e880d106e1a5c2d785e103de0fca0dfcd4d0c2101ce42184bd096e2fdc0394039800e09742c784f508fa193401c8853153603542b485650b4a140c0df4039800e09742c784f50d561bfc36140079e9e259400389610c9a071448b895510f601dc01c86b7038622aa0e3c16701dd001e0e381c911ca071448b824701fe07444b2853d000e11544a0837507261e4c3f3867301fe074c6a741d1838a245c0e488e5048e14f44b2800715f603fc40e881b0f2a1f9c1c98375128210b42d78589175907260e381c912c207444ac81c5122e03fc6ac41d38b5e32720e8c653039225840e2891712aa21ec4b281a5115605c449686b700ed072e04582ac8393259400088ab038a245c4aa887b0296070a0e3c0011155071601c81c507360e640e386b707c5071e0e286b7154e0f9a0e2c48312aa21ec0e1c0cb125906760ce8216838306742e641bf833a1742095c19d025502360ce808c804b070401241bd838e00920ddc1c9004906de10580248107020c01241b3837e0092044c089004906c60db8024822b0454012412382460092090c121004906be0de80248337084c0124191842200920c7c5c700490426084802482230444012410f821e009208bc1170049022e04580248317171401241898b9200920c3c191004906160c5802482f306c40124167831e009204ac3ed012900fe01f8a1e827715ec09d401b8afe006a03ec3f500f9059621f83e482971adc0a540d9805a0362051c6d9014502d613480b4814719dc05140db8b86036a04cc3bf01320f02020c03f00822f344394149866e0b020a3c0011345011607b804482873c8c01240639072018c3a8413383960092048c39d14d208840484079869a0dd41f48293166a01e417d84f30f221e0c16a4127838a0092092c187078d032673b80248187170401240ad8902074a052c141127102561e68e3305a2059a049c35f04c209ea037c2610685013e0928024804723d4006c00d00de254436980011142013c47888f70df60e642c48023031234ec0498c8d0b5e33dc01288e103f20bf2011c8f7073208cc37d806f12a21b4c0168023053e23ca049c05b14c101be016839b073200cc037880304ee05e447b406f87320e6c000804f19ae089c03788f7085a1b7416b404f809e0074049404f809e28541cd8b9b0732049c401822711ee10b436e8184809f2e740168951009e0cf41a888e5142a0254223844f073604940938803073208940ef82170142029435b8428814b339c6024095805a013c1a8809391ca01be37d88f6809f2e7402788f3005a1b4c0118a2c809f01bc0dc40238cd619cc47b88f300b61bac37d800d803a2392000c0010c7217a400680230bf614f400e802b0d9e1b4c3688951014a03340038455015a125c2d780c3048e013c41089e310462054419885707f21824348869308da14841d4878906ba024c04a83f2809f000400e80230a7a17ec006802b0da6254405280cd0d9e1b440038455015a125c2d7869d0c720be42f48043018608f4127857b103211b423585b90fbe1fac0a1804e818718e42f48d510ad6204c40d881713c62874406883700860be4190869119121be40e8857b0bbd02b631c8ebf045e0f5c277881300820d043f589e3143a0be464486f903ae15ec57e40a582a600b42418dbb014900ae00e81530056033401684830ce61bec0dd829e805717a429e80070de6215442b89cb102a3afc295857b0d4e0dd44a8837f08aa16bc6a883890a9500360118001001a00ac066824d0ce608bc11c83d716d609fc47b833d1316194c5ef400d815a00740068964815b008c00080ad13f6165455c849d11ee226c01580cd02a60322056c023000200ac06680ad0d76030c4a888f7003a259444d85fb02a619641be849d0193006449f40c38046000401580cd016f1b4c1ba8324815b23dc44d802b019a17ec0a98659093a165400c8d76805700b42fd853d13f60de411c88f6800300ac2ca89fb00561654774802b0072000437d80230b2a15e402d8c3501720ffc37581b90b5e096c419883d0fd620347f28fd300bb087c2ed400180ba0a7401180cd005600e42ca8579015a1bec00089871e96147405b8951018602741c1893b1cd208b424f80250b5e0a5437882b51f09030e1ba86d30a7a2fbc1f482a1004a084414a844f0892044c1fd832f0dee012424f80c30b5e066a05bc6fb086e18ac106866b0b5e0d3434c8cdf0bb5000601c80230b2a1bec107834d0c82016c14e85790a5637640fb800112661afc15286eb12a219ac3698c8e815b27e4015405d819a00ac2ca8ee9004600e42ca853d0372000c32781b315ae0dcc05686c51d7608cc0f8814712a21b4c37983e900ba21740bb8795072a03ac08280250422373c1b440ad82a2003202ec3730da61bcc20583e9183e2172015c039004600ac02e80cd005a02dc177864d0d6e210c6dd8a79015a00942db893f11ee15ec145834d0c8208643b588051066176c34985190cd612fc550804d04660aaa05bc02d0a7a269437d81a70d5236ec115405d804600ac02e80b7034e269205bc023005601744ba88930d6e24ec06489510232009410880b6823315ec2be813b03fa1f7c3f181ef143a))) (q (q (ReplayFast.packedGroup 6 0x76c0ad83191765003e007872a80cf000c10a8066837b09ac22e41b195c6398208ac115064d05ae6a48afc82130ad408441698dd6138c37641479bce1832086c01b0bd23d54305410b805a024445d410985b2277a068c01d00d701ac4b140538282014a04fc185013d006e4d2821b00361bec4d140c7856a072a058c187016206f4040803385d60f6200dc9a301a2267400d893b021a292a00dc1471172006c652894e8037051c45c801b134603444ce85830386031c179842b0066249400386dd02f6140c07b81f91f0a0cec33283fb0892111c34783d881a303440a388b90036268c0e1866b00662494084893b011e33dc4a7865306ea261c61084871bbd04260a38033124a042c068c9a3018e051c45c801b085600cc492812b02de001c04785af067224ea063c01b03860b6415a8f850db62d0c06886ed133a05ac03cc303059e23a200dc8f3006624940a388b902122fbc00d81c30cd6268c063893b149601e44ce810d8b1e3ba203cccf70c6e292c2bc8033124a25d444980ff16461e4c3c887490fce1c6c65c8caf0482135c13f8b03129e14ac03c40c78212268c0e182f3028e006c3358f5511e60d34019892511722fbc086899d018e063c37686b10db205640b440c78066249402287910e36031a084c10903860b6415a8f851686267436d801b0dda03442d4810d127609f40b5c1c5129d0436019810b1249042600d8033124a027449d837303860b6415a8f851686267436d8f0b01a1031e14584d68037268c0e1842b006624940e4812b02de0bcc1fa80070dba14f42d781891f0a1994333810d1276031c45c8b5b0036353a063c1910abe112419782bf018e05ac08a810903623ccc24941c9838600cc4928383056a3e1436d8b430dda03444ce85a9020a0fac2be89510fd209f43ca871f12762ecc12c820d1811070e6de81c31f0a07244ce85c30de107260e18f851f8a253c06781c5806608b449241c38db61baa078c6dd085a03c47e240338066268a0e0c18b011604ca0d7c727030a012208bc0e7036e066c18382428133066c0244033934a07144b0802d0df602640a38033069a23cc1cc81c3142a044c35481a71b361662019c03314e6045c50a81c31436203a08bc1c512c21bec01981471172026404381130d522e3c6cd86371962261a089c6fb005a1bb43758f4305e60702019c147013200b401981c512c21bec08986ed022e0e6a0b4cc49130d045e2d781c512c21bec0a388b9013203ac2ae8a4b075a24ea089c1c512c202640a381130cd623cc3668c8e82271bec01686eb0de21aa41cd80330aba069a04cc1c512c21bec016839b0732045c0878b5d0386089404c80c3031206c40d78f850892113c7998113065e10242144099805a07144b083990736043c0e188f3069a1bec027811704661bb421686a902d22e3c78481b7033601240e4893b083a02620e4c63704f10716215821a8387099412a880e81a31bac3768f4305b2030c7c2402f85720acc017808c80bf017c29180d0837f00044d341a9811204540994195810602240408335002a059c393418d82ce00520bdc18f0dd9041e1358209020d04ae4a883e903b5009e23f80090976009c58b40a989ba02a415d819480670e641cd836d006604aa0bbcdc31279057e0c3827c81ab064422740cf83121bc2003c62b000d02c604181bc813f06f417183d880d7001c4b24039897a12dc035852680430b241c8818707bd001e003825d085e035448b803900ee001c12e84f501aa245c4b080210162239201cc00704ba13d406a891712c20084472815f125a000445580cf049a1aac354809f03c60394329894107f600e454e8a2701b6061c1874151820e1312077c58d03f21d2c3a2880917610356003848504b9033e01088e502be24b4003825d0042239400088ab1bb2160c0a08ca512b2147c4a0874110261b740df8d51031e2f42058c6531e9d0086003825d048e17a431c887b01aa02c43ab89c3102a097c6388ebf0c1a115436e866b0ce2118c0a880db019e02ac65385af000222ac07b80ed03f20e4c125837701de11cc0bb80210351035631c85e901aa2bec40e879510262874003825d031e091c0678239193a14e40a8820901d632d2067c247053a17a431c800704ba1bbc37886b11a5a05442b185611516140411c80ce81ab001c12e818f048e0a7433586730dde1bc43588d2d02a2158c0458a8b019f035406740b1906a1db441082470bd218e4003825d12aa21ec3178631092a0a1414480b1000219b433888ab01ee063434b8bd51a6e32dc28c804d00a225642c784b908c6183440e89d10f2a03b41c9870908d61a7c352832902f616cc2d1418d800222ac058866b10aa201c346818d1d9a16bc0fc85e08163000445580f710aa091c57d8cf1103900e6003825d0b1e00e400088ab15ba001c12e86ad0d6e158c2c1892d01d6050477980738a3e1d0201cc0390b5e001c12e8add0d6e24b400088ab07320eb407b89168073210c003825d0b1e01cc27e855508c608cc2d7803912c218e405884bf03861844409881d1036205c4f18795101a20dc34981c500da0f8445541c5800e097406a803912c2163c4728311121200b449689170d6e097c78986b48387118c11989610bd218e43398965005a34b448b860d102620744f1871f037e239448486b50d6e24b20dfc00704ba) (ReplayFast.packedGroup 6 0x76c026853d00462bc445d89a7003a01ac05d83810952254205dc0370216076c29e8023009a006c082893d010b0a445da404d917614f400e806b0322008c01b810b15e2076c4d388970036013449e838112a20dd432380850176270c40a8a63072603cc0cf40bb8eda215405d8e73088902ee01b801b067a0c1c0f78dea810b14f4011801b1176007403589a7009a24f432380370216076c1c0895106ea1b4c5788085138620541c985431f05021629e82bd134e22ec01b801d00d60e044a8885505ee0abc40388970931013601b810b03b60dcc45d853d003a01ac0c8802315e2269c44b801b0c8e01342d7808512a202ec4e18815176a03cc531819e8177215473440858dba008408a808a809b14f415e80370216076c1b9853d00462bc444b801d009a0e3c3c5879313ba2874143880d0bbe073c24c404d806e042c0ed837300362a3c29e80230c8e2bc444b8979003a02ec4e5881509d616e4042854308da03c4368804c81e3007400d80370a821fdc2f684350e121eac39983f71cd2060442d880d093102ee01b810b03b60dcc29e8023112e25e400e8799100e21546d48cbb0bbe02ec02681cf0a82108a04fc01b0c8e36cc3054099813e0c1a045c133024e022c0448167030e315404c883881ab071c41c405981160162067c6dd05e1031e20b84411e1103163588535072102fe2628158816f00b41cd822109d902865aa8b43012d026636f83908123308c01081330ad2049c044816708b5016671c819480af04440918014809f04440f1404d806e1b3c36984a08047013c00e806b006e013447a802311ee23c445081db0df601e41c181690db6042406789de809b00dc02b802d03b60074027804d134222f402c807983f204ea02cc8bd00d600dc01681db00b224fc35b807912a20eac7678ac30612077404c4079816e006a02cc037005a076c4be889b00b1013600e806b006e1bec19680bf07060fec0f481df009a22dc62c85af011e067403c8b57100a202c50e87fb0dea377c3668a0880f31bec00e89851cca01e2047c18903a1013600e806b006e1bec19680bf03be0fec01681db00360134720819d0142023c214807908aa1d92047c5b70df6076c0478a4b12a215e41f58c3d14fa215203cc0370df602fc06280a1065a077c1638e610852194c21b800700f20bd2026c0370df602fc0f4832d07f6006c31c85e9005a076c163811703ee066c4a88203187a217442a871f102a06d40d9808b16aa038c37682dd029231ac0268589178101660b8801a80af00dc02788bb02b6267c4bc801b0122015c0ea81da80af16dc07c81f90b120dcc02b8a8f047a0162048c8bb02b6225c4bc801b03fa05c40ed4059980218e42f487df0fd21f8c4f1871f101226d40e9404f9bb2013c00088f4809f013c4cf89a1034a2612027c037003a01ac00d804f1312262c021802b041a29ea027c01d00d6000c01b82c70122076c00d806d009e16544bc889702b614ac08c837303260644369844512a206c404084b30331013e00e806b000600dc04881db009e01640d2889b12fa046449f4059803a013c01b809103b625e444b811902b5013e0358003006e0b1c0c880d50612010c036817502e606c40f28653134e045412980c702ca14440108428808702bc4c440378416010c01b8023009e37645398a150b7e1ed2027c0370046047c00e806b0086021c02c80af009e24cc001811a80b3147400d867302c5013e01b8023023e00740358043131602bc4c2805912a203c40d6403783b6010c00d8201006e076c00d8edd003a01ac0ed8043003623ac499808f009d00de02181db0036080401b853d03b605bc0e2403783b6010c01b8113131500de09881db00860074035801b03ae3b74475898512660414047803712a104c60ed81fb03ad047e0218ee482273b7400d40438416010a027c40112a1010e00e806b0226013c2c780430046194c52e811e8087006c31c80430ce604c40ed41138416044a043c3b5010d044e0278043003a01ac10881db0002008c3298113134235d445e4211803618e43398131849a0fd475f8813143a088c3794113971e044a02cc40b0261013e105804f00b2056c0ed804303f70fd40e2c37309f2006a027c043133e013c1c28d750ba504c600d85e906f61b4c098404f933e056c021801b03b609341fa8373020a10c2021c043038a013c1cd4043803a01ac0fd800103b6006c27785e90c720f5c75f85210a360cf440987eb13c6287402182f90df21bcc1f9869d0da616ac4a88583075e07da0fdc01b03b6071429e89a702de08e40ed801b13c2056a0dec8f5117606440de41c583f608440e28023041708e400d41c58ca629cc105801d00d61bec5c781c48423006c0fd823903f9082e140839a83fb008c539812e83f7006c11c81d680ef01dc47b41d783ae006c0ed824d003a01ac33984ef0bd235441eb85210a36204c19e87eb13c6287402182f90df21bcc1f9869d0da6104c2d5895102b615ec1da81f6825f04bc1cd41f7889e111c0cd808083e70a1423941ef84fe05820bcc17907b1078e091883883af18e400d4199810606620eac31b0045074e0ab81d50a42178a029c05304921e7206ac2c701a90746061886c83970e0c3758f430dda030c08b80971f12370c43641c9836e02620e2cf430dd60b2c53981218736043c09084928387)) (q (ReplayFast.packedGroup 6 0x105c36e827d05fe0cd406d87d518aa1bbc0cb84cd0cd6009c0198afa80930064017801b0c8e00dc05b81db000e03dc0fc824704be25443c587930f220fac1c68a1d101a274402882af05ee26bc664809a80670e1c40d402f808e1adc017803181a200dc37d8057034e2d0c1c18013001200441d2402f80a623da00cc01d003224e4018802f116d00c600e899f000e00dc01680cd0046006c1da80d1041a00ca017c01d0032001c01b899f005a033449c89a1076a31642d780f70759006600c893f127a034401b86fb03ce012200cc03103b600640688001006e00bc37d8b430706015c0268f8880af034401b82b51d9100be02680408033006c2f4803103b6001c44b802f048e18f43a7890901ee20a4410882701ba00643ba8815101a1474592860d094a0682017cee500ae22ec0688037134e007401881db11ea0b1c1b9801b0bd2001c52c806d00b2254436983eb081639a4147885d10aa09fc3d388150fee0a0c17681d90a5208cc00f82cd1aa20d54182866b005d016600e8a59006e034436e80db00ce020419a801f00c6082418540578062076c026c007007b160c26a814100e500ce12f815512a100c601b802d127a042c4d38ca501ca25441fd83970dba2a4c51380db066a136416f8c54800f034400e8037000e25c44bc897d031e1bec5aa8b4301c60c341c182b5005700442284007806e006c0158031006600f40c780b7000e076c1ba8057112e011c3238af1009a35444988813103a0d141ac89e3143a1e5403082f701f603b403a404d803617a432383750cd61bbc35882d310ba21543ca8815009a0e4a02bc6fb022d01360758146809324f437d80a0806700c401e80370066012404b893d0df62d0a024c02b006200f401b8ca5000d00ce018802b006e00f4003818f16aa0572003c18f085625441bf86dd000e3b340108365009e02c40c38441006606ea018c02b003a00dc00d80311342226c4d380b7019a015c47b8647048e01240868813102e20dc3488583043d012601b8031003a268405b89a7019a00ac026805711ee226c3358059009201543698583003619c42f482470c8e0074523821f0d1a1dac3c58813055234dc07681f30c1901660158031134e00dc00e89a1009a1634335804900aa1b4c6b140498756012417f8f50809b006c01b8031003a268405b89a7019a226c026805711ee191c123810d1026205c41b86910bae087a02bc6b7003a2684029cde513f501362d7801b006e00c400e89a1016e269c066866b09e219b411486d10b420134024c3ab0091013602a83750325012602c804d0266026402b82c9057100c6015807100a624fc4d388f703c200dc163805903ee0c0402b8031036e066c2208049051a01bc0c683d8806300dc1638301006211140128f510836059c1ea80930925014e0158037003624fc4d3802d00a60332026c1b703360c1c0408049051a05e415c4031806e024409381330b1e059c04480310e0e03142b3402b805601ac02682450d6e22ea035c8bd00d600ae015804080e300744d0404d809a00f2035c037022e000437e404d831e00dc0c8826b026606a40268031162e159c3588150809b09ac0c7859100e2041c03f402b805600f402688bb046e09b40bd404d807a063c01b810b03b6006c0c8826b000204cc0d4808b0382254428886ef1cd219ac1b282eb05ba0ba442e88550a6a2c5c0a28795102a06f432380d2807b007401b899f076a31641c1808e805724f400088a6803b00dc01e802d019a00ac2db810502fa00f400e806b006e01ec35b804d0df60274122407b806e00f401680cd005614f4011801b048e01ec4a882a3094d01ee29e801d00d600f402686fb006e00b4066802b020a006c011820d010a229a015c53d0046006c3238037007a00b40668247003a01ac01581170df6226c4be80830b1203fc03d846d013e0dd41c9878b0f261e4450e87490fce2744067409f8036020c2c4853d0046191c01b803d005a033403d847108da03fc00e806b0056045c37d897d11361adc123895116062b0c13f8135017603c42f586cf0cda027a078c35712e60e4c3b88793087a1d2427440bb8a7a008c01b803d005a033404180ff0b12006c12386d10b6213ac74c4083806e0074035803d0056045c37d804c808306fc45e402b8a7a008c00d8647006e00f401680cd048e00ac0a9858901fe01ec229846d010602ec1ba83930f161e4c3c889dd143a1d243f389d10082033e15782f7197232bc66483ba8177007403586fb006e00b4066801b12a21b740e54083803614f40118037007a00b40668dc3127d00ae01b853d003a01ac01e804d0106008c64d8037003a01ac01e804d01061b4c00d802b114d020e37d838312a20dfc1068182809b00f400088bc807b01346ba804d0a7a008c01b801d00d6269c05d80f10b12054c0ed831900362bc46f7898900be25441ba83930f261d2465c878b143a0bdc3f3864700f6020c236853f0b5e16c478481b70336012418e80fd0079020e29e80230036191c05d804d0b12054c4d3801d00d600dc12383191bde01ec275898908da1d0c42a8cb900be25441ba82f7055e0e4c3c987910fce27446578cc90079017e36e80cf004209f420b815f02ce06140d782ff10720c1c041819b00be315205dc0370176076c078c221025d02ee29e8023003605dc026c0370216) (q (ReplayFast.packedGroup 6 0x1e843d3880d0ff618a431683b303b232ec34982d107e216c424c4007803a01b400c800f03222b94730836b00b606ba002c1db127a00ac4cf8979112e007400288f51936254408c800680570074007853d003602242c8804b11ea02ac3208063005e04b406780a1003d009e001805b04fa0a943338bcb1c063ffc0b08b1e80431fec010402584d6063c2b4401d803a22ec013899f001e016c012839b0732027404081f90b6e038413e89510da600e2012c00f004e267c2c48979112e24f401581f90b6e03e4058805311ea1904012834d0e821dac402883301ea055c11a89ad135e1a4c09c866f08d500ae652895100de02640318ecd1f1a3cb42fc80a305ce0482013c39b00ce13b2011c79500890076024801d1176076c03c899e803b0124007805b003a225c4bc88bb03b6011c4cf82bd063214ac0138023047e1bbc2d78f3709d61f7c403805c804f003c295805f013e25442d786d31cb23cda011c0470c82076c03180bb01c620fc09581ed12a1008610f834d0d2d0076024889712f222ec0ed893d133e0c641b98589004216dc011801d11ea326c01287410eaa1e2c3ef880503d608ec5dc85410165009632081f913c6087c14380610bca356c09440238b6e07e42c4837307ea036c53e821d0fb60dc43c9880710aa1a74296813d0e3a328473480250de9007600c800f0172007416380c5005600cc04b402183b624f41b98319004e23d43208c9b05162544003823f0aad001e007805b0172027c0108f8d0046001c06a4027801e267c49e81db117601340188063004e04ac12889508063006414e81db0632267c02d86ef0b5e3e34011806b0062118c119854f1406070a026c019001e01c404f801d0d56030c0484049801e10ac02483a3112e25e445d81db008e160c02681f901ee013c08185e30b5e087c04f878b0089013e3208583100a204450e82190a3e1c7c37c86f3051204fc0fa86d3084d013602380d7015a0d343358063191e038c53d4049809214f400788bb03b624f447a828b0c8204b410c80d70e821352024c00f01820a7445d81db02b600f40274033856600cc046401f803e0532007c9a70002003a01cc6f3148a040a007c00f117a00e46ba89a08073269c42180298052163c00d8009007237945fb8bca804b0494102400f934e000400740159a9200fa007c9a7001e210c02480150696226c4be88bd0196021a00ac0530841003e4d380cd113625f445e88430092160c4d080ff019614ac49f86b7001e07a40cd802519c1003e4d3800f117a03344218049134225f444d80cb127e013435b852b01fe160c00a88f7017a033402a812b063e3c2200ac9a712fa22f444d884300922684065893f0d6e2eac00a8444809b03341fd84170df201540958346802b0d8c1b58ae9002a020c74880588093002400d858f005201ec01c806900ca1344269818b017d003e4d380cd009a226c4be88bd1342162407f800f03d2066c065852b127e338435b8025826a264a007c9a7009a268445e8589019a002401286b719ee012403b800f07f6031c29586f90b5e0ac479b4025934e22f402689a112fa226c065893e801f1adc22282e101be01fc7628025001e0a6203fc2e505d201fa026c0090036163c4218029003a00e2024c019058e03141618e4d052e029c0e48308804f0cc4013804d00921332013c1870662137400c8027015213343648065058a0a6c18b8e82804f061c37084dd0032009c09b81af06d6068c18b83de8133137437080dc80671a240d1401d818a0064019801c81231abc0118230809f01a402780c9003602442b3853701310366453837301d102761cc839b021e020201bc0d9013900ae01b80cf0055038e20b814281bb061c199839881b70fd45eb40d981263e32037c0d900dd007600e802a81af063c04f40ad80b6063c3774007815a001a051c0a3000d034e0a58006819f09bc00340c583e2001a060c16d000d001600280068097012c00340bb84b6001a05cc2a7000d02de1078006806b00d400340b58742001a058c313000d028608e8006813f06ac003409d8172001a04dc0c1000d02667c5800680d301a40034097874e001a049ced7000d016e02d80068123131c003408b88c2001a044c4e5000d02161038006810702d400340298052001a040c0d7000d01fe1a7800680f70edc003407586b6001a039ce11000d01c61a9800680df0d24003406b961a001a033ce35000d018e71e800680b33a740034057986a001a029caa7000d014633b8006809b095c003404984d2001a020c271000d00de240800680670adc00340318c42001a017c625000d00ae3138006804f17d400340238be6001a00ec479000d006e23e80068033194400340098c9a001e01b801d01a2001c4b8897900321bec02b8b430706004c004802a803325f4003c0d1000e007401b801b0032009c4cf8023005a033435b89a1076a027462c80e7116e16bc0f48ec702063b4c12f40278032009c35b80310082006401386b7000200bc14e889b0b0601241d580bc804f00640178037016e076c00389a7006622ec0778027131100ce01b80d1112e006c017863d016e076c12380070702254436983eb06ea1bcc0c9885d10aa21643ca88150ff20e5457d8cc900c2040433883ca804f0064017829d006e03444d380b703b6195c44b8007003607e442185830092) (ReplayFast.packedGroup 5 0xd1000e00040018005001233dc04d89fa8013001400186fb13f5000600080070006002449e834b1266229c49f802d0df618fc02d80570dda024c4708f3f069a32c404340099bb2001c001842b1316010c458805b00e6024c7a18ca500ce119c4a88331099a01041cc4007800e00060008004800f37640038005019a000c21588b112ce22144c28589001600244c580af01a60ffc475800d008a1e2c0108790801b016c001800c8013001400180091315003637680931e86030c233400b8006259c4428985019624ca003cdd90016000c00280070d6e033445889fb01a63b1c0dc8055069a1b4c64786f30cd6217401180ac80170014001800913f5001e00280cd00062b5c0038dd90006001456b842b1162329402a89fb015e098a003cdd9000d002637d80b6800f00f445840059dca000e007805b0006002437d80050dd61bb452e80930b5e15e42c7873b010e0e6c00680eb0c8202ec4198835143a272c5dc86f2800b000c0668005001e1bec421800914f200a405b8cf7000e002c11f834d0c8200447208dbf00f2229a008c003001e1bec0048a790c8202dc11f800500b61bac37680931e8602ec2d780c31f1220d42c480ff09d5002e45088e110ce239c06540078006003c37d800914f2001405b8cf7000e01e406c4007801e000c04286ab0116002453c86fb19ee016c37680931e86030c009801119323e24228803b019500160018009001e29e437d8843005222dc2c18cf7014a24e428f8ca50e82015400584370c5601440474003803a00d400280470c82076c4bc8897003a003c003899f00320af4001857d0fbe00843f240038a56011c1a681db047e000c1d1897902a6016c0c8801712a204ac1ba86d30de6323c42e885510b619ac3ca87f70fe6203437783950be22bf42d78014802f00dc023864112f2225c02d841704fa038c333844502ce018c78386ef026a16bc7c6851f15fa19740a787df100a1fc450688390b7232ec3fc8857002e01840ff4019800e267c00283a303b625e400e8153001e027c1c085af12a20dd436982bd0a561bcc42a885b13961fdc3f9880d0a9617c457e816b007d001e00280470c82076c4bc8897003a003c00d8591004a009c4a883750da61bcc42e885b10b21e9c3c287fb000e0d3403e86930d2e19bc2908095081e10341dd85b302fe14c439b4007803616440558063009602d403a801e800b24f40ed8005000e23d4320828b06de135a003c00503b624f4015899f06e625e444b801d02a610ac00c806d057a14ac08c819115ca398419e86c9039a001c09589511cd21b4c205885d10aa216c42c8cd30fee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h48 h51 h56 h58 h60 h62 h63 h64 h89 h92 h94 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u112 := (R u48 Z2435 48)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u48 Z776 48),(R u63 Z1557 63),Z2551⟩,⟨⟨Z284,Z3913,Z284,Z284⟩,Z918,Z1754,Z2798⟩,⟨⟨Z457,Z4003,Z457,Z457⟩,Z1106,(R u101 Z1938 101),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩,⟨⟨Z615,Z4103,Z615,Z615⟩,(R u57 Z1253 57),(R u48 (R u43 Z2228 43) 48),Z3530⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z817 1),Z1590,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z321 71),Z3940,(R u71 Z321 71),(R u71 Z321 71)⟩,Z973,Z1822,(R u57 Z2926 57)⟩,⟨⟨Z483,Z4024,Z483,Z483⟩,(R u7 Z1135 7),(R u56 (R u48 Z2031 48) 56),Z3341⟩,⟨⟨Z664,(R Z4138 u62 62),Z664,Z664⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u37 Z2281 37),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z876,Z1642,(R u56 (R u51 Z2654 51) 56)⟩,⟨⟨(R u71 Z362 71),Z3961,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1017 u92 92),Z1870,Z3095⟩,⟨⟨(R u43 Z503 43),Z4050,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u56 Z1186 56),Z2124,Z3432⟩,⟨(R Z699 u94 94),(R (R Z1390 u89 89) u92 92),Z2365,Z3619⟩⟩,⟨⟨⟨Z181,Z3896,Z181,Z181⟩,Z902,(R u101 (R u65 Z1704 65) 101),(R Z2722 u55 55)⟩,⟨⟨(R u65 Z418 65),Z3982,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1058,Z1905,(R u121 Z3150 121)⟩,⟨⟨Z576,Z4073,Z576,Z576⟩,Z1210,(R Z2164 u122 122),Z3469⟩,⟨(R u71 Z742 71),(R Z1499 u89 89),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,Z785,(R u63 Z1563 63),(R Z2562 u58 58)⟩,⟨⟨Z290,Z3917,Z290,Z290⟩,(R u51 Z924 51),Z1758,(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨Z467,Z4007,Z467,Z467⟩,Z1114,Z1957,Z3321⟩,⟨⟨Z626,(R Z4111 u60 60),Z626,Z626⟩,Z1296,(R u48 Z2236 48),Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z847 65),(R Z1605 u127 127),(R u51 Z2597 51)⟩,⟨⟨(R u71 Z330 71),Z3944,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z992 u28 28),Z1843,(R u121 Z2935 121)⟩,⟨⟨Z487,(R Z4032 u62 62),Z487,Z487⟩,(R u7 Z1146 7),Z2064,Z3359⟩,⟨Z674,Z1355,(R u101 Z2311 101),Z3599⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z880,(R (R Z1655 u92 92) u94 94),Z2663⟩,⟨⟨(R u71 Z367 71),Z3965,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1021 u92 92),(R u37 Z1885 37),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,Z1193,(R Z2138 u58 58),Z3437⟩,⟨(R Z703 u94 94),Z1447,Z2375,Z3641⟩⟩,⟨⟨⟨Z185,Z3900,Z185,Z185⟩,Z906,Z1726,Z2748⟩,⟨⟨(R Z436 u89 89),Z3986,(R Z436 u89 89),(R Z436 u89 89)⟩,(R Z1070 u69 69),(R u37 Z1909 37),Z3198⟩,⟨⟨Z583,Z4080,Z583,Z583⟩,Z1222,(R Z2169 u122 122),Z3501⟩,⟨Z758,Z1505,(R u57 (R u51 Z2490 51) 57),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,(R u63 Z1571 63),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z306 7),Z3922,(R u7 Z306 7),(R u7 Z306 7)⟩,Z938,Z1762,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z473,(R Z4015 u62 62),Z473,Z473⟩,(R Z1123 u94 94),(R u101 (R u71 Z1988 71) 101),Z3325⟩,⟨⟨Z635,Z4120,Z635,Z635⟩,(R (R Z1311 u28 28) u58 58),Z2264,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z859 u89 89),Z1614,(R (R (R u51 Z2616 51) u55 55) u59 59)⟩,⟨⟨Z334,Z3948,Z334,Z334⟩,(R Z996 u28 28),Z1860,(R u121 Z2940 121)⟩,⟨⟨Z491,Z4037,Z491,Z491⟩,(R u71 Z1165 71),(R u57 (R u43 Z2076 43) 57),Z3384⟩,⟨Z680,(R (R Z1366 u28 28) u59 59),(R u48 Z2330 48),Z3610⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,Z885,Z1659,Z2689⟩,⟨⟨Z386,Z3969,Z386,Z386⟩,Z1025,(R u101 Z1891 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z545 u107 107),(R Z4062 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u56 Z1197 56),Z2144,Z3446⟩,⟨(R u7 Z713 7),Z1472,(R Z2379 u112 112),Z3658⟩⟩,⟨⟨⟨Z189,Z3904,Z189,Z189⟩,Z910,Z1732,(R u56 Z2765 56)⟩,⟨⟨Z446,Z3990,Z446,Z446⟩,(R Z1075 u69 69),(R u37 Z1913 37),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z596 u92 92),Z4085,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1233 u120 120),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3512⟩,⟨(R u48 Z765 48),Z1512,(R u57 (R u51 Z2503 51) 57),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z808 u112 112),Z1581,Z2580⟩,⟨⟨(R u7 Z316 7),(R Z3934 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z966 u115 115),(R Z1814 u115 115),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z479,Z4020,Z479,Z479⟩,(R Z1127 u94 94),Z2011,Z3333⟩,⟨⟨(R Z647 u69 69),(R Z4128 u62 62),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R Z2271 u107 107) u112 112),Z3574⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,Z868,(R Z1630 u64 64),(R u56 (R u51 Z2648 51) 56)⟩,⟨⟨(R u7 Z341 7),Z3954,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1002,Z1866,(R (R (R Z3050 u107 107) u115 115) u127 127)⟩,⟨⟨Z496,Z4041,Z496,Z496⟩,(R u71 Z1175 71),(R u121 Z2109 121),Z3390⟩,⟨Z687,Z1386,(R u48 Z2344 48),Z3615⟩⟩,⟨⟨⟨Z164,Z3884,Z164,Z164⟩,Z895,(R u37 (R u1 Z1678 1) 37),(R (R Z2696 u115 115) u120 120)⟩,⟨⟨(R u1 Z395 1),(R Z3977 u60 60),(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1044 u5 5),(R u101 Z1898 101),(R u121 Z3136 121)⟩,⟨⟨(R Z570 u28 28),Z4067,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u56 Z1201 56),Z2152,Z3454⟩,⟨(R Z728 u47 47),(R (R Z1494 u89 89) u94 94),(R u48 Z2453 48),Z3666⟩⟩,⟨⟨⟨Z261,Z3908,Z261,Z261⟩,Z914,Z1750,Z2786⟩,⟨⟨Z453,Z3999,Z453,Z453⟩,Z1099,(R u101 Z1933 101),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z602,(R Z4097 u60 60),Z602,Z602⟩,(R u57 Z1245 57),Z2223,Z3521⟩,⟨(R u48 Z771 48),(R Z1525 u62 62),(R Z2537 u115 115),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u48 Z777 48),Z1559,Z2553⟩,⟨⟨Z287,Z3914,Z287,Z287⟩,Z919,Z1755,Z2799⟩,⟨⟨Z458,Z4004,Z458,Z458⟩,Z1108,(R u101 Z1939 101),Z3317⟩,⟨⟨(R Z620 u5 5),Z4104,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u57 Z1254 57),(R u48 (R u43 Z2230 43) 48),Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),Z1591,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z322 71),Z3941,(R u71 Z322 71),(R u71 Z322 71)⟩,Z976,Z1828,(R u57 Z2927 57)⟩,⟨⟨Z484,Z4025,Z484,Z484⟩,(R u7 Z1137 7),Z2050,Z3351⟩,⟨⟨Z665,(R Z4155 u60 60),Z665,Z665⟩,Z1341,(R Z2299 u47 47),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z877,Z1652,(R u51 Z2657 51)⟩,⟨⟨(R u71 Z363 71),Z3962,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1018 u92 92),(R u37 Z1873 37),(R Z3099 u122 122)⟩,⟨⟨(R u43 Z509 43),Z4051,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1187,Z2126,Z3433⟩,⟨Z700,(R (R Z1391 u89 89) u92 92),Z2372,Z3620⟩⟩,⟨⟨⟨Z182,Z3897,Z182,Z182⟩,Z903,Z1712,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z422 65),Z3983,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1060,(R u37 Z1906 37),Z3186⟩,⟨⟨Z577,(R Z4076 u60 60),Z577,Z577⟩,Z1213,(R Z2166 u122 122),Z3472⟩,⟨(R u71 Z745 71),Z1501,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,Z787,(R u63 Z1566 63),(R Z2563 u58 58)⟩,⟨⟨Z293,Z3918,Z293,Z293⟩,(R u51 Z926 51),Z1759,(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,Z1115,Z1958,Z3322⟩,⟨⟨Z628,(R Z4112 u62 62),Z628,Z628⟩,Z1305,Z2238,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),Z1606,(R u51 Z2604 51)⟩,⟨⟨(R u71 Z331 71),Z3945,(R u71 Z331 71),(R u71 Z331 71)⟩,Z993,Z1844,(R u121 Z2936 121)⟩,⟨⟨Z488,Z4034,Z488,Z488⟩,(R u71 Z1158 71),(R u57 (R u43 Z2067 43) 57),Z3372⟩,⟨Z675,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3601⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z881,(R Z1656 u94 94),(R u56 Z2666 56)⟩,⟨⟨(R u71 Z368 71),Z3966,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1022 u92 92),(R u37 (R Z1888 u5 5) 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z525,Z4055,Z525,Z525⟩,Z1194,(R Z2140 u58 58),Z3439⟩,⟨(R Z704 u94 94),Z1449,(R Z2376 u112 112),Z3652⟩⟩,⟨⟨⟨Z186,Z3901,Z186,Z186⟩,Z907,Z1727,Z2753⟩,⟨⟨Z440,Z3987,Z440,Z440⟩,(R Z1072 u69 69),(R u37 Z1910 37),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R Z593 u92 92),Z4081,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1225,(R u43 Z2172 43),Z3508⟩,⟨Z759,Z1506,(R u57 Z2493 57),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,Z798,(R u63 Z1572 63),Z2568⟩,⟨⟨(R u7 Z312 7),Z3927,(R u7 Z312 7),(R u7 Z312 7)⟩,Z944,Z1763,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z476,Z4017,Z476,Z476⟩,(R Z1124 u94 94),(R u101 (R u71 Z1997 71) 101),Z3327⟩,⟨⟨Z638,Z4121,Z638,Z638⟩,(R (R Z1312 u28 28) u58 58),Z2265,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,Z864,Z1620,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u7 Z338 7),Z3949,(R u7 Z338 7),(R u7 Z338 7)⟩,Z997,Z1861,(R u121 Z2942 121)⟩,⟨⟨Z492,Z4038,Z492,Z492⟩,(R u71 Z1167 71),(R u57 (R u43 Z2080 43) 57),Z3385⟩,⟨Z682,(R Z1367 u59 59),(R u48 Z2333 48),Z3612⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,Z891,(R u37 (R u1 Z1666 1) 37),Z2693⟩,⟨⟨Z387,Z3970,Z387,Z387⟩,Z1028,(R u101 Z1892 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z546,(R Z4063 u62 62),Z546,Z546⟩,(R u56 Z1198 56),Z2145,Z3449⟩,⟨(R u7 Z716 7),Z1473,(R Z2381 u112 112),Z3661⟩⟩,⟨⟨⟨Z190,Z3905,Z190,Z190⟩,Z911,Z1734,(R u56 Z2766 56)⟩,⟨⟨Z450,Z3993,Z450,Z450⟩,Z1076,(R u37 Z1914 37),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4086,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1239 57),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3514⟩,⟨(R u48 Z768 48),Z1514,(R u121 Z2519 121),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z809 u112 112),Z1582,Z2583⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3935 u62 62),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z969 u115 115),(R (R Z1817 u107 107) u115 115),(R u57 Z2923 57)⟩,⟨⟨Z480,Z4021,Z480,Z480⟩,(R Z1128 u94 94),(R u56 (R u48 Z2025 48) 56),Z3335⟩,⟨⟨(R Z651 u69 69),(R Z4129 u62 62),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R Z2272 u107 107) u112 112),Z3575⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z869,(R (R Z1631 u28 28) u64 64),(R u51 Z2650 51)⟩,⟨⟨(R u7 Z343 7),(R Z3957 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1003,Z1867,Z3083⟩,⟨⟨(R u43 Z497 43),Z4044,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1177,(R Z2112 u107 107),Z3408⟩,⟨Z689,Z1387,(R Z2354 u62 62),Z3616⟩⟩,⟨⟨⟨Z178,Z3885,Z178,Z178⟩,Z897,(R u101 (R u65 Z1692 65) 101),(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z3978 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1046 u5 5),(R u101 Z1899 101),(R u121 Z3137 121)⟩,⟨⟨(R Z571 u28 28),Z4068,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u56 Z1202 56),Z2154,Z3456⟩,⟨(R u71 Z733 71),(R (R Z1495 u89 89) u94 94),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3670⟩⟩,⟨⟨⟨Z264,Z3909,Z264,Z264⟩,Z915,Z1751,Z2788⟩,⟨⟨Z454,Z4000,Z454,Z454⟩,Z1102,(R u101 Z1934 101),Z3303⟩,⟨⟨Z603,(R Z4098 u60 60),Z603,Z603⟩,(R u57 Z1248 57),(R u48 (R u43 Z2224 43) 48),Z3522⟩,⟨Z772,Z1553,Z2541,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u48 Z778 48),(R u63 Z1560 63),Z2557⟩,⟨⟨Z288,Z3915,Z288,Z288⟩,(R u51 Z921 51),Z1756,(R Z2802 u120 120)⟩,⟨⟨Z459,Z4005,Z459,Z459⟩,Z1109,(R u101 Z1940 101),Z3318⟩,⟨⟨(R Z621 u5 5),Z4105,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1288,(R u43 Z2232 43),Z3534⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z840 65),(R Z1603 u127 127),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z327 71),Z3942,(R u71 Z327 71),(R u71 Z327 71)⟩,Z986,Z1833,(R u57 Z2928 57)⟩,⟨⟨Z485,Z4028,Z485,Z485⟩,(R u7 Z1141 7),(R (R Z2058 u112 112) u120 120),Z3352⟩,⟨⟨Z668,(R Z4156 u62 62),Z668,Z668⟩,Z1352,(R u101 Z2307 101),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z878,(R (R Z1653 u92 92) u94 94),(R u56 Z2659 56)⟩,⟨⟨(R u71 Z365 71),Z3963,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1019,(R u37 Z1879 37),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u43 Z512 43),Z4052,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u56 Z1189 56),Z2132,Z3434⟩,⟨(R Z701 u94 94),(R Z1392 u92 92),Z2373,Z3632⟩⟩,⟨⟨⟨Z183,Z3898,Z183,Z183⟩,Z904,Z1723,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z424 65),Z3984,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1064,(R u37 Z1907 37),Z3187⟩,⟨⟨Z579,(R Z4077 u62 62),Z579,Z579⟩,Z1219,(R Z2167 u122 122),Z3495⟩,⟨(R u71 Z748 71),Z1502,(R (R u48 Z2461 48) u64 64),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,Z790,(R u63 Z1568 63),(R Z2565 u58 58)⟩,⟨⟨(R Z295 u69 69),Z3920,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u51 Z932 51),Z1760,(R u56 Z2875 56)⟩,⟨⟨Z470,Z4011,Z470,Z470⟩,Z1118,(R u37 (R u7 Z1962 7) 37),Z3323⟩,⟨⟨Z629,Z4114,Z629,Z629⟩,(R Z1309 u28 28),(R u48 Z2241 48),Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z853 65),Z1608,(R u51 Z2610 51)⟩,⟨⟨(R u71 Z332 71),Z3946,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z994 u28 28),Z1858,(R u121 Z2937 121)⟩,⟨⟨Z489,Z4035,Z489,Z489⟩,(R u71 Z1161 71),(R u57 Z2070 57),Z3380⟩,⟨Z678,(R (R Z1364 u28 28) u59 59),Z2325,Z3602⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z882,(R Z1657 u92 92),Z2687⟩,⟨⟨(R u71 Z369 71),Z3967,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1023,(R u101 Z1889 101),Z3105⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,(R u56 Z1195 56),(R Z2141 u58 58),Z3443⟩,⟨Z705,Z1469,(R Z2377 u112 112),Z3654⟩⟩,⟨⟨⟨Z187,Z3902,Z187,Z187⟩,Z908,Z1729,(R u56 Z2754 56)⟩,⟨⟨Z443,Z3988,Z443,Z443⟩,(R Z1073 u69 69),(R u37 Z1911 37),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z594,Z4082,Z594,Z594⟩,(R Z1231 u120 120),(R u43 Z2179 43),Z3509⟩,⟨Z761,Z1508,(R u57 Z2497 57),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z801,Z1574,Z2574⟩,⟨⟨(R u7 Z314 7),Z3928,(R u7 Z314 7),(R u7 Z314 7)⟩,Z945,Z1765,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z477,Z4018,Z477,Z477⟩,Z1125,(R u101 (R u71 Z1999 71) 101),Z3328⟩,⟨⟨Z641,(R Z4126 u60 60),Z641,Z641⟩,(R Z1313 u58 58),Z2269,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,Z865,(R (R Z1628 u28 28) u64 64),(R (R (R u51 Z2619 51) u55 55) u59 59)⟩,⟨⟨(R u7 Z339 7),Z3950,(R u7 Z339 7),(R u7 Z339 7)⟩,Z999,Z1864,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z493,Z4039,Z493,Z493⟩,(R u71 Z1169 71),(R u121 Z2096 121),Z3386⟩,⟨Z683,Z1384,(R u48 Z2340 48),Z3613⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,Z892,(R u37 (R u1 Z1672 1) 37),(R (R Z2694 u115 115) u120 120)⟩,⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1032,(R u101 Z1895 101),(R u57 Z3123 57)⟩,⟨⟨Z548,Z4065,Z548,Z548⟩,Z1199,Z2148,Z3451⟩,⟨(R u7 Z719 7),Z1487,(R (R (R Z2433 u107 107) u112 112) u127 127),Z3663⟩⟩,⟨⟨⟨Z191,Z3906,Z191,Z191⟩,Z912,Z1735,(R u56 Z2769 56)⟩,⟨⟨Z451,(R Z3996 u60 60),Z451,Z451⟩,Z1087,Z1931,(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4091,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1242 57),(R (R u43 Z2194 43) u59 59),Z3515⟩,⟨Z769,Z1517,(R u121 Z2523 121),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,Z1584,Z2586⟩,⟨⟨(R u71 Z319 71),(R Z3936 u62 62),(R u71 Z319 71),(R u71 Z319 71)⟩,Z970,Z1818,(R u57 Z2924 57)⟩,⟨⟨Z481,Z4022,Z481,Z481⟩,Z1129,(R u56 (R u48 Z2028 48) 56),Z3337⟩,⟨⟨Z652,Z4134,Z652,Z652⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2274 u107 107) u112 112),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z873,(R (R Z1632 u28 28) u64 64),(R u51 Z2651 51)⟩,⟨⟨(R u7 Z344 7),(R Z3958 u62 62),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1006,Z1868,Z3084⟩,⟨⟨Z499,(R Z4047 u60 60),Z499,Z499⟩,Z1182,Z2117,Z3424⟩,⟨Z691,(R (R Z1388 u89 89) u92 92),Z2361,Z3617⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,Z899,(R u101 (R u65 Z1698 65) 101),Z2700⟩,⟨⟨Z410,Z3980,Z410,Z410⟩,Z1051,(R u101 Z1901 101),(R u121 Z3138 121)⟩,⟨⟨(R Z572 u28 28),Z4069,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1203,Z2156,Z3458⟩,⟨(R u71 Z736 71),(R (R Z1496 u89 89) u94 94),(R u48 (R Z2457 u47 47) 48),Z3672⟩⟩,⟨⟨⟨Z267,Z3910,Z267,Z267⟩,Z916,Z1752,Z2796⟩,⟨⟨Z455,Z4001,Z455,Z455⟩,Z1103,(R u101 Z1936 101),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨⟨Z605,(R Z4099 u62 62),Z605,Z605⟩,(R u57 Z1250 57),(R u43 Z2225 43),Z3524⟩,⟨(R u48 Z773 48),Z1554,Z2545,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,Z779,(R u63 Z1562 63),Z2560⟩,⟨⟨Z289,Z3916,Z289,Z289⟩,Z922,Z1757,(R Z2803 u120 120)⟩,⟨⟨Z460,Z4006,Z460,Z460⟩,Z1112,(R u101 Z1941 101),Z3319⟩,⟨⟨(R Z625 u5 5),Z4108,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1293,(R u48 Z2234 48),Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3791,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z843 65),(R Z1604 u127 127),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z328 71),Z3943,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z991 u28 28),Z1839,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z486,(R Z4031 u60 60),Z486,Z486⟩,(R u7 Z1143 7),(R (R Z2061 u112 112) u120 120),Z3353⟩,⟨⟨Z671,(R (R Z4165 u60 60) u62 62),Z671,Z671⟩,Z1353,(R u101 Z2310 101),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z879,(R (R Z1654 u92 92) u94 94),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z366 71),Z3964,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1020 u92 92),(R u37 Z1880 37),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z514,Z4053,Z514,Z514⟩,(R u56 Z1191 56),Z2135,Z3436⟩,⟨(R Z702 u94 94),(R Z1393 u89 89),Z2374,Z3635⟩⟩,⟨⟨⟨Z184,Z3899,Z184,Z184⟩,Z905,Z1724,(R u101 Z2745 101)⟩,⟨⟨(R u65 Z431 65),Z3985,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1067,(R u37 Z1908 37),Z3192⟩,⟨⟨Z581,Z4079,Z581,Z581⟩,Z1220,(R Z2168 u122 122),Z3500⟩,⟨(R u71 Z751 71),Z1503,Z2488,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,(R u63 Z1569 63),(R Z2566 u58 58)⟩,⟨⟨(R Z296 u69 69),Z3921,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u51 Z935 51),Z1761,(R u56 Z2878 56)⟩,⟨⟨Z472,(R Z4014 u60 60),Z472,Z472⟩,Z1121,(R u37 (R u7 Z1971 7) 37),Z3324⟩,⟨⟨Z631,Z4115,Z631,Z631⟩,(R (R Z1310 u28 28) u58 58),Z2263,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z856 65),Z1609,(R (R (R u51 Z2615 51) u55 55) u59 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3947,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z995 u28 28),Z1859,(R u121 Z2939 121)⟩,⟨⟨Z490,Z4036,Z490,Z490⟩,(R u71 Z1163 71),(R u57 Z2074 57),Z3382⟩,⟨Z679,(R (R Z1365 u28 28) u59 59),Z2329,Z3604⟩⟩,⟨⟨⟨Z155,Z3875,Z155,Z155⟩,Z884,(R (R Z1658 u92 92) u94 94),Z2688⟩,⟨⟨(R u71 Z370 71),Z3968,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1024,(R u101 Z1890 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z541 u107 107),Z4059,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1196,(R Z2143 u58 58),Z3445⟩,⟨(R u7 Z710 7),Z1470,(R Z2378 u112 112),Z3656⟩⟩,⟨⟨⟨Z188,Z3903,Z188,Z188⟩,Z909,Z1731,(R u56 Z2757 56)⟩,⟨⟨Z444,Z3989,Z444,Z444⟩,(R Z1074 u69 69),(R u37 Z1912 37),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z595 u92 92),Z4084,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1232 u120 120),(R u43 Z2185 43),Z3510⟩,⟨(R u48 Z762 48),Z1511,(R u57 (R u51 Z2499 51) 57),Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,(R Z806 u112 112),Z1580,Z2579⟩,⟨⟨(R u7 Z315 7),(R Z3933 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,Z948,(R u51 (R u43 Z1773 43) 51),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z478,Z4019,Z478,Z478⟩,(R Z1126 u94 94),(R u101 (R u71 Z2000 71) 101),Z3331⟩,⟨⟨Z644,(R Z4127 u60 60),Z644,Z644⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2270 u107 107) u112 112),Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,Z866,(R (R Z1629 u28 28) u64 64),Z2647⟩,⟨⟨(R u7 Z340 7),Z3951,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1000,Z1865,(R u121 Z3029 121)⟩,⟨⟨Z494,Z4040,Z494,Z494⟩,(R u71 Z1172 71),(R u121 Z2100 121),Z3388⟩,⟨Z685,Z1385,(R u48 Z2342 48),Z3614⟩⟩,⟨⟨⟨Z163,Z3883,Z163,Z163⟩,Z894,(R u37 (R u1 Z1677 1) 37),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨(R u1 Z392 1),Z3974,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1041,(R u101 Z1896 101),(R u57 Z3124 57)⟩,⟨⟨(R Z569 u28 28),Z4066,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u56 Z1200 56),Z2150,Z3452⟩,⟨(R u7 Z722 7),Z1489,(R u48 Z2446 48),Z3665⟩⟩,⟨⟨⟨Z247,Z3907,Z247,Z247⟩,Z913,Z1749,Z2784⟩,⟨⟨Z452,(R Z3997 u62 62),Z452,Z452⟩,Z1098,(R u101 Z1932 101),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z599,Z4092,Z599,Z599⟩,(R u57 Z1244 57),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3519⟩,⟨Z770,(R Z1524 u62 62),(R u121 Z2532 121),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z814 1),Z1585,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z320 71),Z3939,(R u71 Z320 71),(R u71 Z320 71)⟩,Z971,Z1819,(R u57 Z2925 57)⟩,⟨⟨Z482,Z4023,Z482,Z482⟩,(R u7 Z1132 7),(R u48 Z2029 48),Z3339⟩,⟨⟨Z659,(R Z4137 u60 60),Z659,Z659⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2276,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z875,Z1641,(R u56 (R u51 Z2653 51) 56)⟩,⟨⟨(R u71 Z361 71),Z3960,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1012,Z1869,Z3086⟩,⟨⟨(R u43 Z500 43),(R Z4048 u62 62),(R u43 Z500 43),(R u43 Z500 43)⟩,Z1184,Z2122,Z3425⟩,⟨Z693,(R (R Z1389 u89 89) u92 92),Z2362,Z3618⟩⟩,⟨⟨⟨Z180,Z3895,Z180,Z180⟩,Z901,(R u101 (R u65 Z1703 65) 101),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z415 65),Z3981,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1054,(R u101 (R Z1904 u69 69) 101),(R u121 Z3149 121)⟩,⟨⟨Z574,Z4070,Z574,Z574⟩,Z1209,Z2158,Z3467⟩,⟨(R u71 Z739 71),(R (R Z1498 u89 89) u94 94),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3707⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3912,(R Z269 u5 5),(R Z269 u5 5)⟩,Z917,Z1753,Z2797⟩,⟨⟨Z456,Z4002,Z456,Z456⟩,Z1105,(R u101 Z1937 101),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨⟨Z609,(R Z4100 u62 62),Z609,Z609⟩,(R u57 Z1251 57),(R u43 Z2227 43),Z3528⟩,⟨(R u48 Z774 48),Z1555,Z2548,Z3742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
