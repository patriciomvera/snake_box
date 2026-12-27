import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2482209 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12482936890) (lf 155653) (lf 155653)) (lf 26940786647049) (lf 15906480325) (lf 495455339618631728)) (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 598041) (lf 140203773386943)) (node (lf 12416393353) (lf 34638710399019) (lf 1013431976714698912) (lf 3162443)) (node (lf 123708011454609) (lf 46734412161093) (lf 128108608659657) (lf 139648178307096))) (node (node (node (lf 4630814725) (lf 16913006716) (lf 4630814725) (lf 4630814725)) (lf 32438747504683) (lf 5436448841) (lf 1859763)) (node (lf 11879456909) (lf 3288670225) (lf 68725718605909) (lf 3195139)) (node (lf 981871590655615122) (lf 33539064438813) (lf 15504007331) (lf 3293535)) (node (lf 29140078338083) (lf 1468220762757857351) (lf 16846282987) (lf 139648446742556))) (node (node (node (lf 22541666164741) (lf 123158724870216) (lf 22541666164741) (lf 22541666164741)) (lf 1053944579064422562) (lf 14430134419) (lf 16980599003)) (node (lf 10403111059) (lf 483379) (lf 139103322218653) (lf 3211543)) (node (lf 6375596059) (lf 8523341871) (lf 1062975421309026468) (lf 11275395112)) (node (lf 99517145063587) (lf 936859236700815496) (lf 68726792429645) (lf 98967589650476))) (node (node (node (lf 24740957888517) (lf 17046683727) (lf 24740957888517) (lf 24740957888517)) (lf 1062946280693907620) (lf 9076798001593970114710) (lf 141304224653533)) (node (lf 2080579607) (lf 4026966052) (lf 123710025195679) (lf 3178801)) (node (lf 18144022470681) (lf 141300197744817) (lf 7047274597) (lf 85772107743256)) (node (lf 1368103) (lf 1925327) (lf 7449960551) (lf 13087703092)))) (node (node (node (node (lf 1204357) (lf 126456320278586) (lf 1204357) (lf 1204357)) (lf 468400752277356552) (lf 15906480269) (lf 1007667)) (node (node (lf 1433735) (lf 139653412798566) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 6376087579) (lf 9445881521099197104318)) (node (lf 32437539397651) (lf 4501284809600976371738) (lf 1153045214430625952) (lf 3293515)) (node (lf 6644080675) (lf 55530236715013) (lf 128108541542600) (lf 102265050841116))) (node (node (node (lf 13221568645) (lf 1695939) (lf 13221568645) (lf 13221568645)) (lf 96218878664867) (lf 5436416017) (lf 17114783959)) (node (lf 11879587985) (lf 106114751783081) (lf 68725987057741) (lf 3285391)) (node (lf 51131384602653) (lf 68723570810925) (lf 55531981545509) (lf 3309923)) (node (lf 24741763391493) (lf 8486430125394151096454) (lf 7315742821) (lf 12886278184))) (node (node (node (lf 40134926082057) (lf 139651399532616) (lf 40134926082057) (lf 40134926082057)) (lf 3984766962290204688420) (lf 1761367) (lf 17114816699)) (node (lf 12147957907) (lf 3959840787) (lf 1135030266232520860) (lf 3195163)) (node (lf 3468267126628559306774) (lf 106115691405471) (lf 495453140528414758) (lf 1572999)) (node (lf 125906229436579) (lf 1044949476249731208) (lf 130307900350637) (lf 109962706092076))) (node (node (node (lf 112711552868493) (lf 15301640276) (lf 112711552868493) (lf 112711552868493)) (lf 1062946280693858444) (lf 6510272537) (lf 139105000063196)) (node (lf 5838725143) (lf 4161159190) (lf 140202699612375) (lf 3326269)) (node (lf 106113677910169) (lf 141300197630113) (lf 7047274537) (lf 102264782405656)) (node (lf 6912598055) (lf 1053962173398220994) (lf 8523735087) (lf 12080283700)))) (node (node (node (node (lf 1335431) (lf 13423345736) (lf 1335431) (lf 1335431)) (lf 128105521160329) (lf 647239) (lf 2056439)) (node (lf 927837191354318982) (lf 8781505959783715651750) (lf 14832853147) (lf 141304359002305)) (node (lf 87421711769747) (lf 855786745484361882) (lf 6778806307) (lf 3260753)) (node (lf 11476983971) (lf 11953940561512800755716) (lf 1925227) (lf 10469629980))) (node (node (node (lf 1613957) (lf 15302418532) (lf 1613957) (lf 1613957)) (lf 129204227498147) (lf 123709085524113) (lf 8389615723)) (node (lf 1204243) (lf 106114751733905) (lf 68725718556701) (lf 3227913)) (node (lf 10537361549) (lf 11658900734477227950124) (lf 468429893160960036) (lf 3244399)) (node (lf 55528088969221) (lf 4899528713) (lf 59930565189677) (lf 13892911144))) (node (node (node (lf 92919001391241) (lf 14362992726) (lf 92919001391241) (lf 92919001391241)) (lf 130304007577771) (lf 47834326425623) (lf 68726792364093)) (node (lf 12147957893) (lf 12550824099) (lf 69825498701915) (lf 3326245)) (node (lf 14966595743) (lf 140200551866543) (lf 135805189808295) (lf 1695879)) (node (lf 99517145063557) (lf 876623) (lf 130307497500845) (lf 117659287601196))) (node (node (node (lf 918828892453707908) (lf 123159664394326) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 6510256201) (lf 69827176546398)) (node (lf 711652314142883974) (lf 106115288703145) (lf 9371950412022486253726) (lf 3350935)) (node (lf 106113677893785) (lf 1153027620231053472) (lf 860261) (lf 10201194520)) (node (lf 127005338443943) (lf 7315529805) (lf 140203773485231) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 14362869846) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 1695943) (lf 2056419)) (node (lf 5436219409) (lf 3288719401) (lf 16846119067) (lf 141304291885248)) (node (lf 120407060603027) (lf 1126002723126591642) (lf 15504023779) (lf 3277149)) (node (lf 1351717) (lf 125907571875973) (lf 16040960235) (lf 123155772080156))) (node (node (node (lf 1368199) (lf 13422420040) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 5704933395) (lf 8523833435)) (node (lf 1237139) (lf 434227) (lf 123709890977949) (lf 3211535)) (node (lf 14832345229) (lf 4228341791) (lf 1062977070778040516) (lf 3187075)) (node (lf 55528894275589) (lf 114912455614601) (lf 7315693613) (lf 125355600674856))) (node (node (node (lf 7379382255801213173892) (lf 15435874383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130304007577765) (lf 999917328870719638) (lf 563017030879117372)) (node (lf 98966516678788) (lf 32988906012708) (lf 69825364451359) (lf 3195179)) (node (lf 12819095703) (lf 1144019321196232862) (lf 9076843046387410583718) (lf 15301927012)) (node (lf 125906229502117) (lf 1679555) (lf 1067481769849749676) (lf 138550008840236))) (node (node (node (lf 647199) (lf 125359358771296) (lf 647199) (lf 647199)) (lf 7449468967) (lf 696345) (lf 572024230268092478)) (node (lf 17593863946248) (lf 105565532881048) (lf 123710025212065) (lf 3293509)) (node (lf 123708011454621) (lf 1630403) (lf 860233) (lf 123155503644696)) (node (lf 1035923583015338118) (lf 14027432133) (lf 1144045712696787118) (lf 13087752250))))) (node (node (node (node (node (lf 286739) (lf 117660227125306) (lf 286739) (lf 286739)) (lf 468400752277372964) (lf 13758931085) (lf 60480119504944)) (node (node (lf 1433745) (lf 138553766936676) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 1794139) (lf 9445881521099734106334)) (node (lf 828750302635278472) (lf 4501284810151336230954) (lf 1153045214564941984) (lf 3195211)) (node (lf 1335331) (lf 55530505183301) (lf 128108608659625) (lf 92369446043676))) (node (node (node (lf 306264566675865605) (lf 17047224446) (lf 306264566675865605) (lf 306264566675865605)) (lf 32438613270563) (lf 6510223437) (lf 1728691)) (node (lf 14026940557) (lf 11215841098488869093392) (lf 51133398294557) (lf 3219847)) (node (lf 981886983952621714) (lf 68723570860077) (lf 15772442787) (lf 3318163)) (node (lf 55528357404707) (lf 1468229559387799623) (lf 16040943787) (lf 94569274638376))) (node (node (node (lf 40134925950981) (lf 125357748158536) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 14698569875) (lf 16980598971)) (node (lf 12013756563) (lf 417827) (lf 139103053652125) (lf 3227927)) (node (lf 4228112407) (lf 8523341855) (lf 1062977070777794724) (lf 11543830572)) (node (lf 125905424130211) (lf 8560226109437932765320) (lf 68726792429613) (lf 102266124582956))) (node (node (node (lf 9887797121271134789636) (lf 17047347326) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8707655931444491223180) (lf 712789) (lf 1153060609606910172)) (node (lf 5838675991) (lf 101167217918116) (lf 140202833862871) (lf 3244349)) (node (lf 10625756950164884652056) (lf 106115288670369) (lf 7047274597) (lf 92369177608216)) (node (lf 2751782947) (lf 1794243) (lf 8523735147) (lf 109963242962996)))) (node (node (node (node (lf 1335429) (lf 138550948364346) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 1433759) (lf 139654889193596) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 14967087323) (lf 9445881518900173848766)) (node (lf 50031738724379) (lf 105015911211163) (lf 1859683) (lf 3342667)) (node (lf 2886000675) (lf 55531042086981) (lf 128108541542568) (lf 12886179868))) (node (node (node (lf 1155205) (lf 1597524) (lf 1155205) (lf 1155205)) (lf 102816082665643) (lf 6510223377) (lf 16577781975)) (node (lf 14027071633) (lf 106114751766697) (lf 68725987057693) (lf 3326211)) (node (lf 10805813403) (lf 68723570810909) (lf 59930162274341) (lf 3342691)) (node (lf 55528357437477) (lf 8486466157489704943750) (lf 8389501035) (lf 13087604776))) (node (node (node (lf 9740205143287027277828) (lf 688207) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3984766962290204639244) (lf 6376054807) (lf 16846250171)) (node (lf 12147990675) (lf 12550840499) (lf 1135028616763637916) (lf 3326235)) (node (lf 10805829787) (lf 140200686117051) (lf 468430992672604198) (lf 1597575)) (node (lf 99517413531813) (lf 647245) (lf 139104127639725) (lf 11543371820))) (node (node (node (lf 95118293049477) (lf 15435874388) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 712777) (lf 140754468831452)) (node (lf 10256777031044749778962) (lf 3355754518) (lf 140202699579551) (lf 3244351)) (node (lf 123705863954585) (lf 869299194036617376) (lf 7047274569) (lf 12886147096)) (node (lf 10847144907794660253730) (lf 1679437) (lf 69826438324327) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 1572943) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 778319) (lf 2023651)) (node (lf 1187857) (lf 1450033) (lf 16846151899) (lf 141304358772929)) (node (lf 102815008792731) (lf 1126004372998078634) (lf 7181492323) (lf 3342673)) (node (lf 12013854883) (lf 11953940565911115702276) (lf 7315742763) (lf 13892812828))) (node (node (node (lf 13221798021) (lf 15436636262) (lf 13221798021) (lf 13221798021)) (lf 129205167038635) (lf 941365585509941392) (lf 8389615707)) (node (lf 1812127763) (lf 797232803100295312) (lf 68725718491165) (lf 3326217)) (node (lf 14832345243) (lf 11658900734477227884572) (lf 486445941139210276) (lf 3285391)) (node (lf 29140078338053) (lf 44535120437257) (lf 68726792478765) (lf 11274977320))) (node (node (node (lf 110511187435657) (lf 15034081376) (lf 110511187435657) (lf 110511187435657)) (lf 95119232770189) (lf 52232641372183) (lf 68727664902236)) (node (lf 12147990661) (lf 12550824083) (lf 69825498701911) (lf 3211559)) (node (lf 10671579287) (lf 140200551866527) (lf 9076870068535266394310) (lf 1106004)) (node (lf 125906229469349) (lf 876635) (lf 139104127393965) (lf 123156845821996))) (node (node (node (lf 253969) (lf 125358687682646) (lf 253969) (lf 253969)) (lf 3154468903) (lf 794709) (lf 69827176546366)) (node (lf 963853893275631750) (lf 106115288703129) (lf 1843297) (lf 3178821)) (node (lf 123705863938201) (lf 9445602264933327044768) (lf 7047258185) (lf 13892780056)) (node (lf 127005338427555) (lf 6241755205) (lf 140203773452463) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 15033958496) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 1827023) (lf 2056403)) (node (lf 2951695242168969035784) (lf 26941055115281) (lf 9224371956933029675162) (lf 1157564759124213952)) (node (lf 120409073885339) (lf 33539064504365) (lf 15772459235) (lf 3211615)) (node (lf 24741763391523) (lf 918844288368394372) (lf 15906726115) (lf 125354795368476))) (node (node (node (lf 1630343) (lf 13893173320) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 6107586579) (lf 8523833403)) (node (lf 1269907) (lf 3959857203) (lf 139103053766813) (lf 3244303)) (node (lf 990879889489084556) (lf 8523341883) (lf 1062977070778040484) (lf 3219847)) (node (lf 88253503491431971867082756) (lf 128107132035269) (lf 8389501005) (lf 126455112319016))) (node (node (node (lf 7379454313395251101828) (lf 15436734566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130304007577741) (lf 1108007568553951382) (lf 68726725247036)) (node (lf 1237015) (lf 4026966066) (lf 105784551419033653416149022) (lf 3244331)) (node (lf 14966579351) (lf 106115691389105) (lf 9076870068535266164902) (lf 15436144742)) (node (lf 125905692565637) (lf 1794253) (lf 1135037413930401964) (lf 139649520484396))) (node (node (node (lf 647215) (lf 126458870415456) (lf 647215) (lf 647215)) (lf 7449600047) (lf 794697) (lf 141304358887615)) (node (lf 10805780631) (lf 101716906541208) (lf 141302345490641) (lf 3211591)) (node (lf 106113677861009) (lf 1728707) (lf 860201) (lf 125354526933016)) (node (lf 1384489) (lf 14832771277) (lf 7449976881) (lf 109963645616186))))) (node (node (node (node (node (lf 141839281831940) (lf 123157785346106) (lf 141839281831940) (lf 141839281831940)) (lf 468396903785332744) (lf 15906611405) (lf 59380607877168)) (node (node (lf 1695889) (lf 139653278580836) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 6376104027) (lf 9445881521099734106302)) (node (lf 1269787) (lf 4501284810151336230938) (lf 9445746397716005126304) (lf 3244363)) (node (lf 2617548835) (lf 55531042054213) (lf 128108608430249) (lf 94568469331996))) (node (node (node (lf 1122437) (lf 13423370312) (lf 1122437) (lf 1122437)) (lf 10994520702001000833058) (lf 5436448785) (lf 1126035161941164210)) (node (lf 10805715081) (lf 97318524526761) (lf 68725718605853) (lf 3227907)) (node (lf 1286173) (lf 68723570860061) (lf 1876069) (lf 3342687)) (node (lf 55528894275619) (lf 127008023060679) (lf 9224444023324234498218) (lf 98967321215016))) (node (node (node (lf 22541666230281) (lf 126457259802696) (lf 22541666230281) (lf 22541666230281)) (lf 33538393350181) (lf 981902380672499858) (lf 17114816747)) (node (lf 14161240211) (lf 417811) (lf 1135030266232520908) (lf 3277079)) (node (lf 6375596055) (lf 11732696719070832476190) (lf 1892455) (lf 12080701492)) (node (lf 99517413499043) (lf 1044945627757707400) (lf 68726792233005) (lf 12886310956))) (node (node (node (lf 95117487743109) (lf 14362001492) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693907596) (lf 5839167513) (lf 140754468946156)) (node (lf 2080563219) (lf 4228177943) (lf 123710025162911) (lf 3277117)) (node (lf 106113677910173) (lf 141300197695665) (lf 57731273498665) (lf 94568200896536)) (node (lf 3154452519) (lf 1925315) (lf 8523735143) (lf 12080242740)))) (node (node (node (node (lf 1597573) (lf 139650460008506) (lf 1597573) (lf 1597573)) (lf 101716168335525) (lf 1695823) (lf 811059)) (node (lf 1695903) (lf 16040452263) (lf 14832853203) (lf 9408965512754617893054)) (node (lf 32437673615379) (lf 102816351084699) (lf 6913040483) (lf 3178833)) (node (lf 11208532131) (lf 55531042021381) (lf 128108541313192) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 129204361732267) (lf 101553310987325458780586000) (lf 2056315)) (node (lf 14027202705) (lf 97318390276241) (lf 68725718556749) (lf 3350935)) (node (lf 88521223397517) (lf 68723570745373) (lf 486445941139456068) (lf 3162479)) (node (lf 29139809902597) (lf 1646665) (lf 7315742765) (lf 109962437656616))) (node (node (node (lf 92919001325701) (lf 1695828) (lf 92919001325701) (lf 92919001325701)) (lf 97318390292645) (lf 5839052823) (lf 16846119099)) (node (lf 10537345157) (lf 12148170915) (lf 1135030266232406172) (lf 3244321)) (node (lf 10805829783) (lf 140200686117039) (lf 495453140528185382) (lf 13422878792)) (node (lf 95119098552453) (lf 876621) (lf 139104127590605) (lf 13892943916))) (node (node (node (lf 112711552966797) (lf 16912449620) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 5839069209) (lf 2089087)) (node (lf 118207768879251) (lf 4161060886) (lf 8265145767599913156766) (lf 3277119)) (node (lf 123708011454623) (lf 1153027620231119024) (lf 7047274537) (lf 13087473688)) (node (lf 96218610196643) (lf 5436448837) (lf 110621361574202983892762670) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 1695936) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 909391) (lf 2023635)) (node (lf 3288473609) (lf 26941189365801) (lf 14967070875) (lf 141304224555201)) (node (lf 120407194837147) (lf 1126004372998078618) (lf 6913024035) (lf 3195219)) (node (lf 15235113123) (lf 125907840344261) (lf 7449960491) (lf 10469670940))) (node (node (node (lf 1122439) (lf 16913031292) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 5839167571) (lf 8389615675)) (node (lf 5570256915) (lf 864788446912512144) (lf 105180088500219139439820828) (lf 3244301)) (node (lf 121506572230797) (lf 1564735) (lf 130307766132901) (lf 3309935)) (node (lf 55528894341157) (lf 3837283095438648967176) (lf 8389501029) (lf 117659019165736))) (node (node (node (lf 110512261177481) (lf 15301640271) (lf 110512261177481) (lf 110512261177481)) (lf 130303739125925) (lf 122609976533143) (lf 68727664902204)) (node (lf 85772108710020) (lf 837768498751226002) (lf 69825498701855) (lf 3309863)) (node (lf 12819095707) (lf 864796144299262110) (lf 9076870068535266394278) (lf 14362402902)) (node (lf 125905424130181) (lf 1486246157188972620) (lf 1135037413930598604) (lf 125355869110316))) (node (node (node (lf 385041) (lf 126458199326806) (lf 385041) (lf 385041)) (lf 7449468971) (lf 6510256153) (lf 69827176415294)) (node (lf 963857191810515078) (lf 101716973658265) (lf 123710025212113) (lf 3195205)) (node (lf 106113677893777) (lf 1153027619828400288) (lf 7047258153) (lf 10201235480)) (node (lf 783718705347707014) (lf 7315628109) (lf 1144045712696983758) (lf 139650057355316)))) (node (node (node (node (lf 2483101701) (lf 15302393956) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034107016) (lf 1958095) (lf 2056371)) (node (lf 9731940489) (lf 3288703017) (lf 1810525) (lf 3162371)) (node (lf 102815008776339) (lf 33539064504349) (lf 15369789603) (lf 3244383)) (node (lf 29139809902627) (lf 1026932878448541828) (lf 16846266603) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 13422461000) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 12470404365078758055954) (lf 17114833147)) (node (lf 1466515) (lf 3557187619) (lf 139103322218701) (lf 3260687)) (node (lf 1302559) (lf 69823216705583) (lf 8707908163813707907236) (lf 10201653272)) (node (lf 88255274414894044026257412) (lf 128107132035209) (lf 8389500973) (lf 138549740404776))) (node (node (node (lf 1155085) (lf 16912449615) (lf 1155085) (lf 1155085)) (lf 130303739076749) (lf 1108003719927611542) (lf 141304224768221)) (node (lf 17044108140563) (lf 3557179428) (lf 123710025195735) (lf 3260715)) (node (lf 14966841503) (lf 106115691389089) (lf 9076870067985174806694) (lf 16912539772)) (node (lf 125906229436549) (lf 1925325) (lf 1135037413527748780) (lf 102266661453876))) (node (node (node (lf 1216014783430770704) (lf 138553498501216) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11879702699) (lf 6510157849) (lf 140204578693311)) (node (lf 12416393367) (lf 105565532782744) (lf 141302345474257) (lf 3227975)) (node (lf 123705863905425) (lf 1859779) (lf 7047028777) (lf 126454038577176)) (node (lf 26940786663461) (lf 15906513101) (lf 60480388137040) (lf 12482895930))))) (node (node (node (node (node (lf 1106053) (lf 125356808634426) (lf 1106053) (lf 1106053)) (lf 468400752277372936) (lf 14832738445) (lf 1007715)) (node (node (lf 1302663) (lf 138553901154406) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 6241869907) (lf 9445881521099733975230)) (node (lf 32437673631771) (lf 4501275802401721630746) (lf 1153045214564843680) (lf 3260747)) (node (lf 2885984291) (lf 46734143692805) (lf 128108474212521) (lf 98966515908636))) (node (node (node (lf 11074084997) (lf 1597519) (lf 11074084997) (lf 11074084997)) (lf 10994736874783114616866) (lf 6510223433) (lf 17114783975)) (node (lf 11879456905) (lf 106114751783085) (lf 68725987057749) (lf 3252619)) (node (lf 51131384569883) (lf 33538661785629) (lf 59930162520101) (lf 3228003)) (node (lf 29140078370853) (lf 7896134315035445444742) (lf 1941613) (lf 102265856147496))) (node (node (node (lf 40134926016521) (lf 138551887888456) (lf 40134926016521) (lf 40134926016521)) (lf 59927477723173) (lf 50583239802948) (lf 17114816731)) (node (lf 10537345171) (lf 3959840803) (lf 1008927827197264028) (lf 3326231)) (node (lf 6375858207) (lf 106115691405487) (lf 495453140528414790) (lf 12483354682)) (node (lf 125905692565667) (lf 1044949476249747592) (lf 139104127639781) (lf 13087637548))) (node (node (node (lf 95118293082253) (lf 15033172052) (lf 95118293082253) (lf 95118293082253)) (lf 1062944631225090188) (lf 794711) (lf 140754468946140)) (node (lf 5838659603) (lf 4161159206) (lf 140202833862815) (lf 3309885)) (node (lf 123705863954589) (lf 141300197695649) (lf 860263) (lf 98966247473176)) (node (lf 6912548903) (lf 1925339) (lf 7449927727) (lf 13893009460)))) (node (node (node (node (lf 1204359) (lf 1597632) (lf 1204359) (lf 1204359)) (lf 101716168319113) (lf 663631) (lf 67076786634802)) (node (lf 1695919) (lf 16040583343) (lf 16846135515) (lf 141304359002337)) (node (lf 10404368998033204142098) (lf 138001260044443) (lf 7181475939) (lf 3244369)) (node (lf 11476967587) (lf 11953868503918762827780) (lf 128108407095464) (lf 109961632350236))) (node (node (node (lf 1351813) (lf 15033983072) (lf 1351813) (lf 1351813)) (lf 102815948431523) (lf 123709085556937) (lf 8523849851)) (node (lf 7674638256168252833928) (lf 106114751766673) (lf 51132995575837) (lf 3211529)) (node (lf 121506840682651) (lf 11658617006051033448476) (lf 486445941139456036) (lf 3211631)) (node (lf 55528894308389) (lf 44535120453641) (lf 68726792478821) (lf 11274936360))) (node (node (node (lf 110512261111941) (lf 14362001487) (lf 110512261111941) (lf 110512261111941)) (lf 97318390292621) (lf 52232641470487) (lf 2072701)) (node (lf 12147990681) (lf 12148170899) (lf 1826911) (lf 3227941)) (node (lf 12819112095) (lf 140200686117023) (lf 128108608413863) (lf 1105999)) (node (lf 125905692598437) (lf 745551) (lf 139104127590573) (lf 11543412780))) (node (node (node (lf 918820095555379332) (lf 17046683732) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228259887) (lf 712729) (lf 69826438225983)) (node (lf 118208171548823) (lf 34088216215574) (lf 9371954918371161129118) (lf 3326271)) (node (lf 88521223381137) (lf 1153027620231119008) (lf 57731273269289) (lf 109961363914776)) (node (lf 127004935774371) (lf 6241787981) (lf 140203773485287) (lf 125356405981236)))) (node (node (node (node (lf 1597603) (lf 1572948) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 1712335) (lf 2023603)) (node (lf 5435957257) (lf 3288719405) (lf 14698569883) (lf 141304291885280)) (node (lf 102814874558611) (lf 1126004372998013082) (lf 13060772241828668530722) (lf 3195229)) (node (lf 8338730055520019054755) (lf 112713432342661) (lf 4501501009324950700074) (lf 117658213859356))) (node (node (node (lf 1237127) (lf 17047249022) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 6107603027) (lf 8523833451)) (node (lf 369322658980085779) (lf 1466419) (lf 139103322218715) (lf 3162383)) (node (lf 10805813389) (lf 4228341807) (lf 130307497435301) (lf 3252619)) (node (lf 55528357404677) (lf 110514274869385) (lf 7315693645) (lf 123156577386536))) (node (node (node (lf 110512261243017) (lf 15302516836) (lf 110512261243017) (lf 110512261243017)) (lf 130303739125901) (lf 1108007568553951430) (lf 68727664771132)) (node (lf 98966248243332) (lf 1482805) (lf 69825364451415) (lf 3326247)) (node (lf 14966579355) (lf 1144019871287591070) (lf 8781695141208057757862) (lf 15033491552)) (node (lf 99517413499013) (lf 1695949) (lf 1135037413930598572) (lf 126455380754476))) (node (node (node (lf 647185) (lf 138552827412566) (lf 647185) (lf 647185)) (lf 4228243495) (lf 696393) (lf 69826371108926)) (node (lf 1253401) (lf 106115288604825) (lf 141302345490653) (lf 3227973)) (node (lf 123705863938193) (lf 1614019) (lf 7047258153) (lf 117657945423896)) (node (lf 1035923583082487942) (lf 3984911095072614285324) (lf 1076488969238724782) (lf 12886425658)))) (node (node (node (node (lf 4630585349) (lf 15436611686) (lf 4630585349) (lf 4630585349)) (lf 1400875) (lf 1712209) (lf 1859795)) (node (lf 10805715085) (lf 3288702993) (lf 68725987057755) (lf 3187075)) (node (lf 120409073868947) (lf 68723570860085) (lf 15772475619) (lf 3277151)) (node (lf 55528088969251) (lf 1630279) (lf 15906726059) (lf 138548935098396))) (node (node (node (lf 22541129293829) (lf 117661166649416) (lf 22541129293829) (lf 22541129293829)) (lf 1053944579064430763) (lf 14698602707) (lf 16980599019)) (node (lf 1728659) (lf 3557187603) (lf 123709890863261) (lf 3326223)) (node (lf 2080595991) (lf 69823216705567) (lf 1044961022799544484) (lf 10470088732)) (node (lf 95119098552483) (lf 1044949476249747652) (lf 7315497005) (lf 139649252048936))) (node (node (node (lf 24740957921293) (lf 16913129596) (lf 24740957921293) (lf 24740957921293)) (lf 792728653582860428) (lf 1108007568553853078) (lf 139105067180253)) (node (lf 1677910035) (lf 32988906012708) (lf 140202833862875) (lf 3326251)) (node (lf 8191210140627843104918) (lf 141300197744825) (lf 1908841) (lf 17046757502)) (node (lf 8412490009117514285188) (lf 1794255) (lf 1957999) (lf 12886376500))) (node (node (node (lf 1187975) (lf 139653010145376) (lf 1187975) (lf 1187975)) (lf 11879702695) (lf 794649) (lf 140204310257855)) (node (lf 101715094462601) (lf 1531963) (lf 1153045214564942032) (lf 3342663)) (node (lf 123708011454617) (lf 1613893) (lf 7047028777) (lf 138548666662936)) (node (lf 22542605918217) (lf 14832738501) (lf 60480388137008) (lf 13893058618))))))
set_option maxRecDepth 524288 in
private def p2482209 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169c2028a23103a17241f4865b06561e2c25c8a2788e6206a511c4050b4e281c3e28749102a127432785250baa0f9c44f85990b3a131427989e10ca61fdc317882308c611e440c876b0c52138c49a868d0d060d441a984fd01220ab45114a258a3214fa511c0670d1514f60e785190a7928860f08214943f05c40bf84c8943b05640484a1b891a122c22b4a0d87fe0fec1df48cd8bbe233247cc36f06ea056447c48978d2618a4271850707f610c444b8a0c943306d40d387b8942f0ae445d4a158f56231c3c14a1386ee0de41df49d3834e274a508c2b111f1283e2188506941b24b43434a07893a281a48bc9170bed282e23185070836138c273875501211a2e02880ae8d131a2c3088688913f0f7444f4a0987b20f8c2624a0786522812266c4270c09132626683db099125de0278976940b16f432d4a038c5e195a500c747012127fe06d84cf08b527f62d1823c93f706fc4fcc22f04bd27de117819693eb066448149f392be0b6a4f8c62f0ce91a7639c869d00091bde39b86f693df09b42ff49ed80ae086a358c7370d6127ae155836c93d318d44f3c4ab0cad1c2e38583d493cb06bc2ba820893c70ae417549e1863e243a4efc61f0ab9277602b892b13b703344ecc0c70031275e30b82e293ab015c1e249cb807a272a4e9c2b91309274607080df1155273e0d78902939b0c7c45849cb83c2081a4e4c64b0c9a0fa24e3c0e305d127161a4811306211b8615782a701210a8e15186e100f9270e35c807c938314342a349bf8c7a21bc424c63d1092208a4dec157024526be14583589263158c4d748498c7a212434a89be914f0ff41fd866a909318f423b8849106e218c498863f137a229c4dfc47310fd26f631e89bb88f21e024dcc61d1213074c48449b7880615024dac61d05c526ce38283d493630e142b98532935f14342dc852e935b18642c3853a9357066416e49a98b0614ea4d3c31d05b524ce19a829306d5229e453817f126526962e9866a93470c6c16d471983520822383c7190d530f543548706934301b4134433783ca0cdc173499f850a0644120499d873214fa4cdc6591333181c2974995863626524cbc23304cd265615d88ba92db14642c1896c9327075410c853b0a7e1004014839a9323146431583a50b0215624c7c1e705cd26362c18214927718bc49d498b8a5e181c32a49898aca079c101498786260c4432681530241261619482d8930702ec4c0c491024125fe179897d85960b8a4bdc6490c2e189c18983150466055c2fb86888ddb1af439986ec92f316d432a497783aa08624bac1db038e006211dc63d0a3217bc2e385550d0a169429d81ef03e20d2c0e7823a92df1e644b789730f2e18ac1d2855f0f261e3439f85710af61e6c3c185190ab207bc0f8879508f21d8402b83c7078a10c41cc809100321394220845692e7118c3ca497183320b624b7c5670f3925b60e1853a8e0302a414180908d3f1a7c38083d492d7143429749698c5e19524b3c37706fa15024b2c63b0605258e304867492830aac4a0496186760ba2485c17f1215257e3048656928708ac4a1495d85520dac145821a92b717942fe495985760b724abc69111a525561d2846092a708bc18849518e060f524a7c4e70d0d2536089815e92970d441a980909293190c3248696928f1a3c27186290d0d251619d8822926f249449b83151287044c0484941837e084a49fc22f06311ab6356870a927b118c3f542df863a0b7a47fc34711fd24ee26986749247052c18a8319029e248a49cc2a5012124de063801905a208d4189493582e205cc40d4933885e1422498c63f0c820fa2497c69106de24b61a6834f012124ae10d818d043924a61178260924f0c54492c2d305a20062491c2870121248628c8538923f076448ec5cf0a75246e0e282e2923310041ff8662922f189c3434915874a18ac22e49138c5e24462e18654921f18d432b490d8c220c52485c69506e9242617882e2920f0064482c37706f20f12481c2b905b924060c8858503f123fe1a4809091fb0a040a7809091f712ac19685c30cb523e6154809091ef16e430248f583820b8a479c34b062923c616682e287f30f1c1e283f9073923be36086c98e761b2236cc2ab03960bc410946d3844e1b6436948ed8b9e199236cc73b0db123ae0e587d491d30bd417b87de905720ac00c48e78ff21d1c00c48e58d1e206a36ec7330db9238e0bf810291c30bcc17a87a891bf161c17a81d304312376314868291b7188429f48d982ae048246bc33b0ce9179e2f385e111ab01f41ea86b90e761c0a469c63d0cc9234628c85830aa9233e0a980c101e1233626786709197055424d48c98b4e1992463c4bf09720fa2462c5a70ca9230e25886569183044c18a48bf8a92183417548bd80ce09a235fc07d0d5a1afa45dc1a705b122e60da82d8916f06440fc48b582da060404848b3835e0b62458c2bb05b522be1348265031e0902456c2f106d9077e004801303bd22ae002807d0d421cec35c46a7800a1a9c35248a985720b6a453c4b7097a0fa2452c08101060d52451c00507aa1a94450c7370e09227e1f384ca913b18d432a489b81d20ba2370c6b70e721b8244cc30b04c9225e322864707d122560bc837091270f9400c46a38d721a8c35081e3000922460f485e70a91223e233847f0eed2236432846710cd) (q (ReplayFast.packedGroup 6 0x206426784e313e2208a51dc06713ea28de09d830b04bd09ce31a831f06060b6432a818704e6164c11383d50d5a1b7a515c46308f21dda247c48f09161a1a500c7ff1401259e0d789669447192c1198312943f18bc3294a15863e0b6a503c9e10fed0c5e19588a881ff03fc5038317141711dc3e44a0986560c7c3c44317862e03fc463c47708f21dba18bca23062e03fc24e8477118e27843fd48c788ee0ae44638a650f1d231e23b88250e9a20ec46382a7055e23fc50448c788ee20ec41288c70c961d341198a2b13ea097a4edc6210a811a8e351807c924f11dc408431781fe04d623b8473108103fe5038a23062e03fc09a84fd88f21d9209ac13509ef0ae423c8a650ec104d609a84fd093a084416b84f7055e0a9c04888ff02260c4411988c7122f005400680d6826b04d427ec4790e7904d60bc849d05ae04d417d837506d61a4c10884fd09ed2256041808106b113f624e88ff00ce11e43c0876d0c5e231c1198a5304c904d624e864f042204d427bc47913c21da21dec9c71005084623c8772826b12e40bc83bd11fe22541b584fd026a0ddc1bc8a1304220f0209ac8c70466192c1888313026a24940e6825e877b10c402a8a3a81ff03fc15c83bd14ca1e121dec2b90f9a1d0c3e3849d118e0ef448b87a313c21f0c32584f703ce1f5c493862f0fb61a4c1a58627129f17bc34249278ca616d43ea8a55113d245e3e6874305520ac417b80570122238c077889e877b193c50f849d13c21f0c1de862f0fb61d1e3498a38877b12743278a1f05720ef43d189e10f86194c2da87d50e8e227e23187d08e8f1f343e388c70c961d0c52a84f785ce0cd449343bd85ee015c47180db06d60cd417440ff8c9e287c24e80ff0556253c1de889f13c2245c3a3846309ee297248bc0ff055e0ef44ed864f113e127450f82ab129e0a9c50a86930c92282c27a89170d11285615c846314ce299444b873f0121225e3cb84f309ca1e0c4b7879701de225a4edc35b08be298a44bca5708b10ef624e864f143e03fc155894f055e0a9c1de8463112e118c24e89e10f4e1d1c401880d0af6024407784e508b20e7c1d289371011253e3d889dd05721a4c431862f0ca616d442b894f08c621424a7c4190836116406d82eb03c2079c4c8885a877b03fc15582a7055e04941de849d142a02444a789da92f703bc2728458929f1a4c324897b129d28563a58a4a93b702444ed8113106e0c44317824d04a2194c2da896792ce20c21dec64f143e0cd41b0835b08be277447f8091125a05740ac850711c60ee41de82b9093a278451b8a49101a0b9c28f862f0ce607842ef855693bb106c20b850688bf00dc01a88e281ff277422f80fe912f27843a384f78ff2225c40140ff8c9e287c1b5837105ee1a4c27e84f708c6193c52d889f0572299c31782b909e6127432b8653065616d44b78a150f2e03fc3cd4a678f42299619582da81ff295c22c80db01fe0bac1e381e70b021e7252bc39f074a1e7449bc1e70bca153222fc9dd126e117c3a587511497231c0998233062124de4ee88950d2612744f08a4b1019117e3278a1f0972277444a84fd14ae0dac27b846314ca24dc20c885101fa116622c861508bd24de463864b019a24da532c37706f60de441683c101fe116252bc0531475277632782d714ae2774531800f000e0362531c64f14b6227c49688ff14bb12744f08a37101a0cac50149dd897e12e44ee874b0ea20fa409c8903033209a42cf825e93bb0b5c3278a5714ba118c24e82b9066a27843ff87f9100624b4406862f0ca616d440389dd14922644530c1e105cd277617b858713b9297e31583a508bd297616b864f14ae12741a588ff10c6292e31782b90ca604e42d38a4b05b9296e1eb83df099529661dc855694af287c2188053015e28ec03380650916141c1af88e30172036218bca51140e0c5c23987d294ab07840f389910fad249e09980cd124d28fe2c08538941302444edc1130622254e11789da862f28fc18b490185320a84376c3450dda01f235ec7330d790c5e3278a23062e254c24e8900862f0cd418b8a09147f11cc3ab4a098c9e28fc24e88ff12032784264c47310090c5e32784c9141201fc04182af00a6019c06380cd00320c5c2398a450f6e0ae44818199035e097c43c898f0322264443d431785ee06fc49589411202097a188c3170c3a0c42529c5a70ca5294623984790ef1293e0d787d492a7282426480c70266033400c892512a5293620284c4949706641344a4993c21e9c4048a478572263a522c47308c621c2521c94304c929062478491062928fe1eb83df098928f619a89f10ebe23fc4064a3b815e101c03384ca873b0ddc1ce4a3986960dc251bc7f9118e1e2251ac125099528be17b837491670ae44594a2d925a024415383709447288c3d48a27140e1f145168a2f1467273c40e4a2f880a169c40a880f093a17241f484b90f160cac32d4a2d940e1f1440a880f093a240c5168199035e1864247881d0a8227841ff8a310fed288e5118a070f8a2054407849d13c21fdc51788230c5e195c195878b08e6206c51684bf097228c632583e8945f12744f087f71446281c3e28649144e28b624e89e10fee0ae43a48815101e0b6c481832b03321e2c25f84b907d208cc1338a2b80d604d44928318945303b422d4a23940e1f1440a880f093a) (ReplayFast.packedGroup 6 0xfe648283f88a7b160c29e49178b96265a46fc56312d5233e1608960916f015c46f45ed882a17b226dc41309b510b6207842c8e03107438048a1859a246a1cdc3770735016e01a805a80b300d402c4433882e10ca07ac03701e903c601b80f0912f0a1445b41f7807207da2fbc41d0bed07d601c81f483f300e40fc488d948a2232277c41b09dd11161bd84448beb10742fa45f9883a17e2278c41b09e113b620d84ec87570de41d543a786f20e9a1d4c379075103ce01b80f28ff30a244fe416f8266260a08cc037119d040620d84170231017602e810102dd1c162f286bd8a1a1522356c46110a113de349827389c6140a0b7ca0913e627343c4410180ba040418b87928203040402e84f6822b18ac1d28552820301740b780ff020209ca088c3a513a90406231847308ee0ae4532878f0f321e5c4b786ad0f06225c31782b914ca04043c6890305b6066408886530b4e09a4130822b0466024421880690a0213741f4411185721e4431784a1095a194408a83410e06107c35e85e30bca044235ec671099e140208ac2b90c5e19cc4c785e30223044445081148d5b0ae417b836b066a23fc173805103c21a964fa82128d431af403e427382de0174239827314721a4c1f2c3170f3109ce15c8a6684230afc15e81ad0d4d0456250811482231c9c35282dd035a06740d780050a2e10e4307405d80ba084408841858b062892088c11100ba0612135c6a10009061623c815d939a1da2088c2d701fe05bc02e8111122e05720afc5a70d71057616b89f51249044651b88fe80bb03fc088805c823314044294111882e106c2808110822b12b41ea411188e6214a041c5e50ce501760b780ff00ba0dc41b582f7022a1a4c0418185139a05cc0ae89030ff206640d7826913420984403806b0222031c07e8019045208c4048815f07d104460888119012106162d3818514ba1fe20c2c5a708c6061452e82b90b4e1ff43d388030af6240c50f81af094212b4403810104e61374280841f0c0a0a64381418594ba20320b9c9cd0f4d057e270815e82030d0c174814513e1020e08081730f56020c481415d80ce27d4134410188ee040423b85a70c9e0ae435683d907ca209c41b87ab104a1754317857b143e128425689030332250c12b831102260244135815d06861c0c20f85011426133c2c086710bca20ca080c067020204ec1fe8431023620940c247038bfa18142f182a111a91ab64fa8a52830b28c44a941158d5a0612088c11502220fa400c8975045b08c41304119845a08a41f48119003104060338101015d1ab602e86ad0c92254c239882e8d73129c32946ad82de0174535837082bb0b9c33981e10bbe0a42041c19912cd01760b780ff0d5a273451d8083125a057402e8a6300d601b419a880d0f4e0ae431782e705d2263c51e867303c2036c40484cf0bbe240c3fc8199035e201c28c850306be1ae4471858114b2140235cc5190736150202ec4f302ba020c4968a3b066a193c2d38a5d101a1ff43d382b90c5e29b402e857b143e128425682e705d2263c51e867303ca078c0a285e307aa1c1438187370e761a9439386b90e3601f426d82a1086a039c302860f000a025c28b838d035a008a52ec635063e1952356c0ff02de28ec0c2c47314b9057651d8083125a0bdc1ba8a6b030a193c536806b00da0cd4538809102ba031c35689cd0ff21b5c00c81e1128129c614389f504c106163278a6d00da169c12e8335030a02440ae86ad042629be0f086d785720b9a356c057086614020c2c1fb066a09ac4e6880d0ffa0ae448182e70c5e19cc50f81850bc6179425084ad03d60f5435686d694db04ec531815501760d64091828707b60f9c1f1825f12ea1752535c64f0d2d29a6279869694c704ec1328155050e0d62041ca3b0106020403383590276031c091849508e62974349850294bb27344024a3b947623fa47ec0a911f9295e2538656944f14740cb4a078c1a14ba492c925144e281a51bc067146e04ec017811701ad27ce25889f2949714bc524c60d05b905be0b783170f1505be0b78698944f01b45244a07928604ec12f811b022e167c06b83e9004a27e61fe80ae924b09844d08269045e08cc035801907d2249408b864d06291a6623c876a82df05bc4e4880f102a1d244fc8a0714961a62503c06d049e01ac5034699902a1d2440780ff0c9e04ec4a9811b0c92192c187869907d2289c481819904ce0ff428449f993f22722521c0db03c20baa4fcca4b13f1254e06380cd00322494129c22f062505ce0b98953148601b40358253140d290e521813a92a7019c4a9826493f30ae43a48815101e03fc4fc89ab14a527e63a4880f13f1294e4a1806d02e6250c524c06b04ae281e49283110626046c51849438276250c12f49f980ce031c0668903003206644fc49d98c960c4a0b9c26904c201ac11789d882df05bc07f8173139327343fb469b894e27820b9c2810e92205440781730122019c05482ad02761ea408d830b120606640d78267103a09ce2e885c907d105ce0a78155027601b4127806b124a272418c416f84e6281c5248749102a193c529817302de252c34d4273866a204c12184a1095a295c3fb82b904e5295e253893514a729243a4881501fe193c51d894b0d3129265248a4b88e624d2524c33501fe2924513427384e60b9a524c4630a06))) (q (q (ReplayFast.packedGroup 6 0x143c2f18597060219ca578c13f06092bbe3cc80cb01a60062576c4ad0b76194a575c33b05cd2ba620784150bf9067e288819e95cf032c0698753059a0bf41714ae58a32160429d4ae390aa2352570c29515bf1ecc23c876295bb178c56dc33b0ce5255631589548e33066c353804180821c620cdc19b03c6080a4bac2e712ea0ba214ac29515b31dfc56bc47910d92b5607082c106720ba2552ca97154a16dc38b4abd9526233a509c5df0b49209642f8017001a00543ae4295852a20043ba8a130af61dd4564863b0cd6169c425884d0cce209431f86410f9e0e1c14e83eb114e173443481ab08fe219c28284cf154e082453585330cea0104022838f067e2af2564c9bf0ccd2af637b86aa9427205c34a847f10cd264e42581b113250e1e4268386852b2af423c857b0ed22b2433587730cce284c3b289fd07d617343bd829d03562a5414a49fd8c8218fc3b9800d13f90a563b98a130eca0a54333863f0cd6169c31d8771053a176430282090676229c04b8675099e29b4282877884e729441398a2a95a718fc3208a62852b18ec19e82950ce609e41014ad18cce18fc3208a668f571eac3e24acf8f82174c2e58a66959b0bec1ba4acb857606bc16e4ac99092199a563c29d0f892b161a1834113852b0e23c8768958306bc525419f833e14ba55fc0d311cd2af623c8abc93fb1dcc31f864113f92af63b5869514a129de3028a770856270a55dc1c51342005a00ec203003a081a55cc0cb01a61db2472c8e50d221a5443f48e591ca208a55bc40f082a180a55ac37b06fa1892559c8610d22204a558c335010529f6315858114f92abe2e78668955b1c6c26d4a938c7605145494aab882a104c3384aa98c7613545494a778c0a17fc2118a76954f18ec19e85e90ce52a9654b853307161c5a54fc7b1153d2a8e2ef8554954316dc4d94a9f801a005c00a872a953b0cd41b54a9b899e2a662f2867081af02ec06b4a978b52143c2974a958bc616a42ff4a93867e19d251fc395147d041608284cf09352a4629782030a1607842aa4a8f8116020415a4a8d8c7e171c3344387801a0e1a531c81514c52a2e2ae885a932f00344cb4a4f834e293a544c5cd0b8e299e3f38a66950f06ac2974a858b3217da541c63b01052a060ec82e294ff154c2ac828d0bf129f61d285191322154c14685f903ea16640c6853a94f70a742dc84cc94f3177c2ff4a778bc61c5a53ac0a304c529ce0f385650a1a152a4eac00d13a929c620f860494db134426a88d494d701242be820893bf277c230429b8536017c1254a31909a20965188824944b00345124a67802e0054006874294c7005c00a800d0ea51eae33386410cd6174c2e588151462005c3d54a5983ca0b9a4f9c7ff13e5294e2dc89b093e728c44f94a139462284a522c0db119d28f621188d49477116422d803b087e110400b837a946f133c1cf84589463199c335863f0c82174c0064a25802a005c39448ef8166043c47780ea94470e942a9861f08ad264e19d82c11326233a509c6670cd618fc32085d313fb005c00a876c93e7199c335863f0c82174c4eac017002a239a4cbc017002a1cda4c9c97505cd2096333866b0c7e19042e98387802e2092011c061070e010c0d4802292eb07944ba49838e3e136a455c221115525d60f189d092df0a7430249678a7e14ec200839a92c30204159495382a6030407a49518bde147c2d2494385560bdc1b5493b845e276400b492585a6288c00a49239246214a447c88f10e211bc3bc492388ce2142486c45908b618ac1d4490585a60b441f142bd857a0afc35348298c9a20a418a48978c920c4a41bc64911e520d615382af106120ce30b890c906323fc0488113062120be32d8655094a12cc31889b2905b0b4418c482b85720ba22abc5570c26156a414c11f07c5209e426822f04660034412c0150e7d203e19a834b1276218a3f0c22b045e1c8c04847c7805a01ba3d5c0150ea508ee2c1823a8f1b021c48240198eae00623aec75d0f8d1db639e876c8ea71d243d547438e8a1e3239fc75310551cee3aa873a8e731d6c39c47378e7e1cda399c7590e651cb63af872c8e571d0439547298e861ca2393c74d0e4d1d3e018839a87d31d441f446f18e9e1bc21bcc03b06f119ee147867a8e9700e444b43ab88320eaa1d3c419074d0ea620c83a88e471d4439143a388220e8a1d0c41107410fa63a583e8802f005c1f4400d801a0fa200ac01507d1006641780188f8f20d400c476d8eda00623d5c80f00311e363f080188e7720b400c47399066006239bc78d00311cce41880188e5b20dc00c472b8f560062394c7c700311c9e41280188e4720a400c46f1904e00621f1c3e300310de61bc801886f70dec00c43d987b200621bbc37700310df61be8018800b1bc400246ef8de21bba374c6f10dd11b7e37886de8da31bc436846cb8de21b2a363c6f10d8d1ace37886b287ab1c8c1ea46f98e461be2390c7230e411c4639987108d771cdc35d46cf8e6e1b3a361c7370d851bf639b86fc887b1cec21e47178e762542135c73b04d51c5639d87168deb1cec37a407d8e7201f2384c7390e59145e39485168d771c9c28b46b78e56145a21ec71508790f5638483d480fb1adc03e46ab8d7601f2002c6ab000919ee33d85990bf123e601b88f8923700344c9423b8c4e08ea482c08d1245) (ReplayFast.packedGroup 6 0x172c3324bd581ea040a097c863002e0054396406580ca00240198027049a095418a80af081604bc0904bd388aa0f025d6c3470632063c11e4829823e0b4c009800907ce20a45d6831897a3184c29d4ba385622e8a58cc5cf04d1134e26984d1163125de2c38976964b160c5924bcf8b8e19921d3c03b074d2f36311845697970db41b782a916e92f26005802516aa00c410e853f04fe14640fc43898a4207bc2aa438387060e244514bc78c5e19c25d9c79b01a62eca5e2c37506da0d345ba4bc38b7206d446f4bc1839a08725decbbd0fe62efe18d87d8977b0c7c19187c0977716f44b44bb9874a04544668456976f075410e4bb58c5e020a47ac2cd11e92ece39980cb0f352ec65ba836a975f0cec5414bad850e08f25d5c5b511bd2ea656289c309aa19d25d3c5b5143d2e962da86b888d311a44324ba380aa087202dc05b02052e860128102973f00a41ce4b09961211dc4334b9d842a029c10c4b9b865620824f3c62f13cd2e6628c81d503860de42ac49978f26265a2adc62b0b0a0e942ad4b978c8619344124b95850e0a2c0cb4b938b9e255a4dbc409136d23c60e488f097230c8418242d5802e0b525c7c2b905b10b5600a800d07d20b5455a4b8d835e0afc16e4b8b8b860ca45c4c1b50ae22d7a305c60b0a592e1e0f08212921711ec3fd44c99002242c26445118a1e14425c2c4ab16ff0cac5bec5b50cb52d763178978876b189c1da490b8ffa242c405832b16fa06e45ae82da96c312945b04b5d865618244af82bd0caa12942598b5c95bb182432a490b95ba1fdc5bf890b0f862e0e1938b81836a0b82485c2f70556242a5bfc9cf0f4d2df619582e08a630dfc52485308d3b1a74379838e96f716e43e143b58be60d3434243a3876a11ac1d14b79834a1a9a5bbc1af0a652dd60ba816501212dce28c89910d960452180c329065a1f743c482f103a60c0204ac095012e18125b8c171145d2cd6245848f166a1a0a5b7c98f03ce18342a445b38c6216cc32a4b6d8572271a351c1e50d45056e0ad80f096d7066429f4b6989c6115c22c861b088203c40ac868696cf0b3416788e696cb186c3434b6394de15625b0c6330cad2d7e50382d892d716d40d7896a96a32d442964b5d8b5e26ca5adc575035e080a5acc5ab0c6219525abc5e90bc62352108c2e104220b6a5aac025005e08624e0c5610bca2702382c5610e092d4e24e865696a3181c3294b4f86fe14b25a6c6690c3214ea5a5c51d0a7e14ec2e6839a9693117422b815b017203c25a3c0830c0e151a5a2c0d111cd2d060e582e296772cec29c4aa18c6e2d022d4c5a915412d0e103803d020529b62f280830cee18dc5364b418c72235258dc531007a2c6a59fc0db08b12cf631c8670947b10ac51e4b3b80660e6a59cc4270afa180a59bc5b90bfd27ce4f987c2966b0d342fb4b3382ea2cc61588374965f18fc3324b2d853a29aa595c3ff0a852ca60e381db11252c9e3ff85c70b9a2752592c5190ab1243606d84cf12191bee13586fb07412c7e1428b1e964706e416e425385a2094a590c2d3022e0c5258fc19104792c760e5897c96370dfc1e04b1987421bf44d9414d829a03c258bc6170c42154c2ae8585032607d22d8c6090ce513de2d884f6962b06ac14e89889627186c22b46cb851a07d22c9c30501660c0c1828593021e1b2c3854b118b7a195246dc1d911b62a02587c1dd0e512bf63ce80d315f92c363c780d30e4d179e30285ff0856108c2f34b0b85820cec4c7410d8af60432221c443059e1892584c841074a21c257ec79d01961ce245ec2af117904360868adc89ef143c543427386de0dd4157892c821b2b8431a810d09ee1dd452882730a061e0426788d689ef04345708479160e11fc237886710ca140c27b84cf15f92c1e23c8816960b034c065873e84e309e41388202918718d419288c295f7143c296433785820cda288c9b30a221a9a573cae70f1504360868add8ed211e44004abf894e287a55ec439058a183a55cc50f152a178c14c82250b2d0c0617182cf059a2afa086cae106021dd408689cd0ecd04363b587710c6a2bb408686550cae16f42d584b1094e12843b087790e161a4c36f878115722a9c19d82c10306089c181410d8c6a0c8c3b2810d0b4e16d43bd81d908ee29443b7869315ca1e043be82c98676020a086cadd064a1d8419186350ca6129c3bc86930f020b243b8863515da194c250870b154e1c5c0868005157a1dc438189c30132025c21485ff003a08243b785e503c206c43be877b08c626443bb410d8c6a2bb432984a10e161b7c55382270e2e1c6c253810d08c6136c57d42c983062ae2086c2c9067e04341844add8c6a16ac32984a70ef21a4c56e878086032b841808479160727343f44b0195fe22c43ef4aff863e1f7a57bc33b06110c065708479102e0c0431a86550b7a1f3c2da886903b2169c32b8aff09562bda57fc6350caa16ac2dd8657109611fc43387070d26121457ec86f15f70cec4f84af9859e0b3439f4af5852617fa180c30115ea21a257bc8670d2621bc19d8a8310d62b945794af5902e0b0423f88670d2621bc467833b01c62a0c173886510d607844c88af3890220f24c9c5e30ce50c061928817109618d42da847f10ce1a4c4378a1f06020cec33a84cf090a1404383841f07e6181429982a113251c1e38384b48603)) (q (ReplayFast.packedGroup 6 0x306c61087e705720f841ef83d7183a275408b857b03ee1814608857b0832103420d818304a6186c3088a8b05d6007410382e701b6025c2308c2283ef30843f382b907c20f7c1eb8c1d13aa2f2c08b8c1b0af607ec3a88419081a023c04680850836169c2da8857180603343f0872303060b44129851d032e186c3088a8b03ee0bac00e820705ce2b9406d883b08c2011c611c851158a039c1354c21819e306a60ecc1b07be023417f8123183a307e4e68bca983b03243f34c1b8ee6106420d846f02322baa60cc9d31795305e5e5857b03322fec3e6829d0b7a080c2ff81e10bca300442d4c15811e0f840c78bfb0479304e5d683149797217c40a89399272214c34a8bca832b0c9c45d4191883210740ca81910ab930460668722981f190c3344c0d8832023c20e862105a207d42ae4c0b832207d2604c9df138e2142603c32d140530163f083189807076c0e3872293cf0cac4f34a8b8c22186420c841d03c2079c5454c018832107430c86110ab9277e20c841b083a263c17382e910b6078406d89de97f707140eb8722979727744164bab870a14ca5b4c8510c522da2524c49d07be0f8420b841b07ae1ae42588a4910a5248e23789230ee627760bf89dc86af19b41ab4aeb88b22142524c99702f21412509c4b1132d27ee16280df05d527de069872293bf18ac4ef495185822baa49fc853127311cc426482d905a1dca447c903048a22a2416c479109911f617888f4856b2ccc47f8bca84bb097423e89f705a2254412e888f08fa1f7a12ec011001624fc117825d17fe0ad441a89fb04ca097c2d38199038a20b452489030fdd20b63dc88df0f750ad64168011045e097415a8bab17f623f460081bf1272099c0898a1298030ad43d44bfb93f61ea25d5c2b5045e0974188811317550ad60fd82d1056a25460e28bfb05c524ee13f81f6856b0044005893f045e09745ff8c03056920b615a8011001624fc117825d17fe24ec1338265038a20d46008c03127608bc008800b127e005c416811312a130061178011001624fc00b882d0226097449d8265106a2eae49c87a8927709741178011001624fc00b882d022624e415a8bff12761ee43d4883508fa097c3dd8199175524ee12e822f002224ec0e2825f106a24ec584881697f7033c17e4b09819e1a6249dc25d045e0044005893f17fe24ec0cc825f106a301a49dc011001624fc15a822f04ba2ffc49d87df111e300a49dc011001624fc2d3825d045e24ec19a8bff08fa29243f78a471101292646f89cf0fe128ce44081af0fe127162ba81b1071a2fe2447c47d0022002c49f822f04ba2ffc519888e912f03fc40b488f88fa27dc3d4447d845e097400882b513ee20d412f81c508fa223c3d9805d0f49223e168822f04ba0044005893f17fe0ad441a825f038a066413285a7112e090c17f812512061f943f787e90fea15d46028969094212b419786e5152e1aa223ec011001624fc117883504ba0b444e28897056a05e40b88b7509de0d1c129861b0c2218b4447844908fa2c2422b447d84ca169c23e86b90ee911f635c847d107a0e9422b4951845e09741328011001624fc00b893b12a22fea509c405027527fe30682e68a63192c32485f8881727fc33a4333850617e215ac011056a0b44117825d112e002c49f88211802099c0cc81c512061f7a15aca490022002c49f822f04ba2ffc12182d105fe2084411881d0c860c4c18c833502aa24e43d48c0104ca0a4c14082b5015a099c0e285711026208409287df035e2a5c20580170666148c50943338bfe19cc2db86090c720b6435486e50665102e261853108152926008800b127e08bc12e8bff106a27ec132825f038a300412f81990fe6220c3de857714910976008800b127e01b412e893a93ef07bc4fb4a499492302249cc01113f60ab449c4c0984ca097c2d381990a5d301e3ef81af1039300e601881e980b194c303862f0a5e2212601c7df12d620725ffc1c704ce252e2e48bfe84bb08bc008800b127e0b440368067002e23fc4a58523105a192c0aa8357172a0a3c12e85a49803174c2e5801697ff174400b4bfd81061fc25fdc28117f515862b085750ad222022b0c7b90ac21eea5fdc83506ad2fe62da853297ef19942028666927f046c3268905127d2fd61b3810c97e717940418933926617fa5f8c3230ca929c61bf8a710815225e1a5889697df0d1c1884bed864625e25f5c2b306d508a6114825e97d308e44164be7823604ea11bc347046e0c4a416c64b10592f96115825e97c7193408d831493b3167c4ec4a1d806a0dd41b78281014e2872514c4411451296e52d810097c306b40ce86a693ef0b4429081bf13ed2a8e0f08aa2966b191c59a4829801e20a25efc6490c8a191c4ea45dd894e280a2ebc5d707ba1772381cae90e052ee63158bb88bcf2adc2f34bdd8afa29ea59ac3e716692d5e20a8b56947b103c51e44d38826134a4b5c56912d52d2e0058b4a92ef1e4446a493b85a224ea48dc97712352e662c18b9893d30c944f4430186460c025b9c58116e5269e15d89a684771a4411d422d8b9208b2414c64d105128fe28c8a3e8f1b02043c649518c8a2542512c7cd144927563ff89d4972f192c5cb4b6785962d9a3e3c4030f8d0eae01d83aa875300ec1d4422d838e08b2097c863001a04ba5edc61312cd2f66119831897af) (ReplayFast.packedGroup 6 0x1d4a51bc0c901a22ad2516c4c9100d0afe15f82da943b01ac39f4a138c861992508c0c7019a1cfa2c9caf10b2527de018853e9297003400b894a929f19144a749df8c922c824eec1db0a81275e0bd8169012124760e7891c931b0e5429f494b802a1db249fc00d002a005c399482d8f0620b43d1493980a60242497c583123524b60638752924b11e457948fd85ae23f2491c877063e200a47fc86d063e200247ec82115fe1fda47cc7f7063a1e2a45ac0db146d218e19382da90bf171c2a0485b863a1e7a42bc00d002a005c39d43c3802a003400b8018804f264401c83a50b02146421f844106f60e1c1cc8a3f07fa14fc01383c290a7005400b800d0e71214628e8624909b005c393483b90ce13043ca483590fe13043d0483189760e1a416c4bb0b962a7a40ac18d03e91ffe50c8a4f0f451f9e169801882b7056c22b42b58b4e14ea002c00505690976002825c8fc3001450e47cd800a28423d8c00512951e4e0028bc48ee700145ff4751800a2ec216ac00505a91c8e0028b7484e7001413946e1800a2aea006c0050019005600280148dbf001449246b7800a1b82356c0051475113e0028834884b00144184017800a005a20ec00511f9106e0028a2c883300144964417800a23e2206c00511690f86002892e87bf001447f4091800a02421ebc7db0652222a183c06d005e097a113c82106521f120fbcb9b0f1506465cc898c82030a4c10e40f18a322a3453f40b5863e25e2059c02d136e0e6a046c5750a5d01be43985cf0fa1001600288148057025c3014005800a24e442f401b864e22a2002c00510c6205420c893f0d2627740158b68800b2054327866d00de1a5c416817f109a0234336864f00de1a5c2798815000a040452d80ff0fce0bc400d408d8cda193c0378697102a105c20d88570b6a02343f38969143e0cac24e879302f21402047c2ab00b9023642b8815000a0bc42da862f0ca6213425887930196034c47a872280df2054002806f0fce0bc4426808d011e214c0598857003723c400d40b38c5e2e92047c06f0fce2054046800505e2105c20d817906ea1414155849d0f9a16f450f408d909a01bc3f387930962205400282f11406287c192832d0b6a1ffc3e68857010b0b2c540406f8572213407f8a650f2620b4426862f102a001420b841b02e2141442986b90b7a1f341558b70805711244918814800b00143d8401b819627da004c5bb0cb5001640a800903ee0f8400287e700360b2c41b886300de00ac60a8c17175a0c42015c3e100de1f345e5857b003607dc00287e7059620dc431862f0b7a0a742ff85e510b6194c0fd808f0056302c11e884d18020644524831506be275a037c01b000a1f9c0048751011a02145fd802b0fc20344416402b800a1f9c00d82cb03ee106420d831106320cd430d861115160b8c17682f301b61dcc23080e310a1006e00287e7179607ec1ef83e107ae1ffc31a801b064a265c01588570b6a194c24e884d0d7201bc429402b801200143f38bcb0ffe006c1eb83df07c20c944cb863503f600ac2d38653093a034c39188f105e621345fa8a488057002400287e717961ffc00d83230f9a2fec1eb83df07c20c944cb808f0056002c035824104cd00ae42680050fce002420c808d08361c8c47882f30ee603c42328aea80371ffc1608bcb0c6a00143f3800903f6106c20e86550cae16d424e8857005602cc00d872311e20bcc3b98c09066a0cec4318bf50d1100ae5e585bd0f9a00242da88571806169c04783e103061c8c120802b04cd02ce5e586350caa16ec32b8b59081a213425089b30d4e2f2c31a86550b7a16d42dd8b59066e0b04206870b07aa1b7c1138307016a02cc30782eb03ce145a002c005183e1ffa002c2b9179600240fb875108320234042841d18321f3450986ad066a0d2c4c782e713be20ac431885b10a203a431786750ce6039c26b844f0bc6183c285800503c2157400d8617180900160f18bcb0af6103435380050d4626cc15086b70b82109430246ad85fe2f2c0fb857b03f6106420d83151066188c606883b10b6218c0f385e50c5e0bac338854d01b6114c3564a13857207dc2bd81fb0832023c20d841d0c32186c308862d1516192417586d710c6036c19a846106222144605855d10b6179454c84530a9901be0bc80cf021900265e583e107be0f5c004806f0656265c063882c80df1f9c064882c80132f2c0fb83df07c20f5c40a800905a620dc4318a0300de1f9c0658a13109901be5e58c110b76205400481f705a620dc4318a0300de02c45f08b8e80df2f2c5ac840d136612844264009979630442de87cd0b6a215c2d38013011e0f843ff82410012307c3f34009801202141eb81d9019601bc1334c11979607dc1ef83e107ae19544b4863510c6275416988371029203e2dd84b30cb507de0fb880f0fce02341ef81210192306a5efc4b1143d20ee1f083df07ae275420d841d17be0d2c346480f811a0f7c09080b107ae0f844cb8bcb081a0cac5ac8b6105720b645f0882f0b7626ca0fbc3e107be0f5c60e89d518362f2c3a88417083630843f382b918321f340fb833513be20544288171101e214c42680ff00ba0d8428241f7902a0f841ef83d7183a275461087e718321f3408b8c1b03ee2f7c1298c1083ef218c60d817118421f9c5e5875103ee0a4c02e884c83ef)))) (q (q (ReplayFast.packedGroup 6 0x4c05d8afd062204cc1b5836d0c86221c435862d0eb608f4115840d129108f625881490fad04ce126827d047904c632188870c9a326c30e82e3005e06645d681d70e7222043eb81c1031e170c1888beb025604c4099836b052615842eb8a710a652fae090808b0102052c5f54ca98c6a07140e487d717da220260ac6351829329e0688c450781262e2bb898a994b031c0d94ca381a21ce2650c2e3059a2bf20ebc1d7038a1ce264fc14505d1327626c813a993719343258852931706ac4c545738b6a15cc2964c9988e6205a5fdc9c9104106b60d68902925b24b447e4ba180ae161410c4487890e183a4d4c519135116ce2d985c5187226ca504c0fd08b926f62c38bfa8807032c45080d307c50e7624a89bc805b00b4201839c8d430a6415086a081db1104076845c915712ac5fc414d86ea0db40bd83de820f18ec1828965020e0424455405b9742016a075c2eb05ce050c07540fb81f602e40a6485b9932282442d4c998fe60c943c34c978d2a199a2b7c56f0f8932560238c938542081a351c33b0d452b6e31d8ada992317442e48a629863069c101456f8b9630c2024c56f0091323e19d882a991b02ec18a4c0f85420a6446a4bf98b7a2fbe196865a977f18c42d7865295d71bdc3874a6b960a1e5219fcbe30dbd050619f8305028219d252dc5e115d51c2615d81b50de70c6c16c44d98e4608ac5f7433d8ae22fe213ac31f177d08862da822084930cf418182750ce5088652d865482c3169c6074149865a195a06ec3db07ce176203ec3210b7215d446f8a6b0c0a0a6c124824b044201842ff85950a660fb434e838f02121bcc384869f00fa17b426c833f02c203740a44c8b89560c842e186350cb131de14e8c76991317940f38569190f321454588b50a9932162f2856903ce22fa641c6430c82048a4c5c5c31315320640e87c503561ea263fc63512f131f619185c3113931760718876984b17246124b9d8b6a21a25bccb9d18ba08520dcc1b916f131ee06980cb0e5931e6303808c989323c45b94921829e0d5248cc9190b9a24822d1c5670a91123e24786668513168c14485f687d30fa4624448f928e18a45fb848f098d312600a8c4898ef15d40d5820298eb1e7c25f887c98e3213c46a48d9892a23622e2c4ad0b8930fe2d18b1e8b8b171432d4009895a002261cc633187d0b1e555862f10b9088e163822312c92cee0f68196930b192c63842e1880630e215ecb3b0a7506ce12e8738834306840d982e083431a9c15e81a1130931ce3f883a50fd531c62cf831898df172c6294c698582271a575c5130a8d10f626d843d0e35243612e8b048d4718ec48688ce8b630b8c1668b0485db038c2d88aeb05d900ce01983768087010c3514c4181921cda0e8c1d1188116c62d889c6888b03142224c49801a005c55a4bcb93ee259a4b1c0350781182e160863b189225420f2c5e903ca2f2a09fc141027e258c17445b7871616dc3054bf58b0631a2032c3db00c904462c281109543300c5504065810201925e4c1fb17e929661a08a588d7b07545e4410d83f604322b2c5650d7920b6202882c925f14644974c6d835e2622507c17d141d31ae3218314983f13cc60f494f8c4e253a605c285181531a628c891c98cf1e6c557878498cb15ec1034c638bfe180c1f8842c98c3034462fc0c90eb93176152809098b712b42e0865298b317442e48a6698af090c6294c55809630b42164c538bb2167c165831901760552628c5cd1449213600a800d1099313e31f8641132d269625e89a4989b13046154c4b83621a9a294c529088d30de3cf80cb186d312618181eb831607aa024c049040d311e39284da979b2f343258014988b24641ce4a238c56288a305c60b088d310e0778102988307043ae4c3f8942195a55dc1d3157530f62868565150d30ee61d81cb038207443944c3b8f46075c0e2872a97d304cc5f44aa392a22a8c3394c37986e1e7a61cc02d073530de069875c985f130c6174c3591422bba619c7830f46097406580d30e5527ce16787288cbb199c32189f2852b197414a427784ee1522618c5d314c530be2e68668985b1acc3894c2b8c86199a614c6f7071d309e2e5823304c12f9e25d8be6984b146c29d4c238ba619a2610c63909a219d21fac3f307e9307e23f8a510ee92b062bb8ac0983b0bd447a8c1b8192034439646a3808e1a8a5a3c5e5168d085e0df81ef042d3066064801890bf146c42f4c0585ea301260bc15109dd305619289788bd717ac2cb4c1185ea23d4606c0c901a21cfa604c8e90fbe301647a8a3a980710542098676980306d44814bff854a2f92205c40b10552436486867482ab0c4c0aa831897f70e642a14a8b8bca2a2a550cb57154219ca21ac435087203aa0aac15502412f660778458979b0b4c08b8bd900292cfe0f3856d0a9a22fc1cf8b3e8d7b079c35e4bcb8b620b9a494c1c512512f161fc803307892ec600e804a975b07240ee87389733185c5e64a378596190c51b491f8b02146448f4b8f88c62062496c22704ba03344964b75834e240a5b4c62f15da2d5a1fac3f50a652bfe2ac8553031a1b2a579c5cf14252bc617382e901ce1a8a575c5df03c2155a55dc1dd03921caa545c5490c0e2a6252dc60905b1293e28d85a4888b125c2224a49819a031c00c49398382074439f4035806a24e251dc0c901a2) (q (ReplayFast.packedGroup 6 0xf7a048c00701211d1e0bc87469133129c32d41078642041a3b6c1ab13610c3e00384e3128e283c20c430d83de155a032c00707f6101403581130d6e0c1c134889904560c3c1868065012119e6308861d0ea60b8c17882f30e5619e43b6445d853a17fa0adc15b08b919e6003863b06760b041bd837d06f22544467898f138e078406d855d0e7611842ef84cf0cf115163b684790e7d0a262a2828880fb26a403e49a5974201f24c8c545150925b6624807c9233246403e4955954601f2176c2ed00f9253e511807c87130e2403e493b97ea01f20c2c18500f9085e10b807c925f2bfc03e491f923e01f2468c8d100f9009e013807c922b253c03e4111822201f2443c92f00f921ee2a2893a903f297c03e4191832201f2078c0f100f920264aa807c8fe315145fe47d7977201f22adc55b00f91eee592807c876b0ed403e479d8a8a2cd23afcb6300f9045608a807c8eb729fc03e475996e601f23abcb1700f91d5651f807c8e9b2b9403e474b952201f23a4ca7d00f914f629e807c8e8b25b403e4741932201f211dc23b00f91cf648a807c83e707cc03e41f183e201f22a7c54f00f907be0f7807c874b0e9403e45f38be601f22f7c5ef00f91486290807c8aa3154403e46278c4e01f2315c62b00f9160e2c1807c8b0b161403e45818b0201f22fbc5450e95175e2a285f683f315140fc455d8aba01f22abc55700f915562aa807c8ab3156403e45538aa601f228fc51f00f9146628c807c875715141d5458b8a8a162a2c4c5450b110ea62a283a88b1b15142c645a386961924098445f859620da1dcc63d0ccd03561b8836f05560bea044c6410ccd021e3448627051101fe09280d480771b94197400f8d4e003a01cc1e70b4500de12386048023127c2f3400f8dc60cba003c089010e01fc01d80390022001c01b800f0e7e118c239847708f21d543ab874d0e7a116426784e30ebe1a7c500874908be0bcc17b87450e82036448189cf034e1d6439489911912329211ec0170481075e192889c836702ec1ce407d80fa1fc415c82db03ae06cc44341d783ae21ec40f86950772075c43d881f0d2a08f43dd807d0fe2175c5198902836701f43f8832906560c7c3eb879d0366202211ec23d103e0bdc0eb887b02fe01f43f8875b06ea0dbc3e682ab06921f5c18d8808930b0bdc0a6836f05620f7a0d9c1b304791fe632486850d0e26143fc831306220b4c46c498580260b4446c83148cb318d432c45d783ae175c43d497b86522eea45cc5b91291103645c81b5081925be21582a10c0925260da8a4a922307345ff48d78c7a235a479c05705ee087246bc6910ccd230619a894291130aec4d148818256136243ac37506de0abc1ef43b980fa1fc43338c2b0cd60ee440485d306361f5a0d9c0c7019a06ca435c5bd0652216656e82da90a70c9c50b484587be02440898c6a8efb0bdc0a64739809a2eda386c72309b208ac096826480fb01f440f449f8c66127c32946e78b7a25ba020c29d008107961a081e48d3f18ec46b465986462c422fac2cb023623ca2ebc4bd096e0ee45e7885280fb01f4179823c88ab0b8c3108bca8773190431f885282df0b2c4be834902de2614609407d90d611e403e41df865a25e203ec07d0ef903ee04080a717a901f607d81df0192175c03e81d710f621ac06783b90f3910362dc8a06877305fc3eb85250eb6118c23b8875108a0ee420683750502024401a858b015a283c0818455078d0ee60bf834902b213941a7897b1012040c4448321077218ec48885070d2a221a2ebc8f5194503ee44080c901f515861658908881b1a54349888711120a562588ba6849b0cb44b441df81922284651407d90d601f423c877c83af11cc435407d90d601f40bf81d6826318a4342407d86de21ac03e8881026222043ce8ca101962eb2098c1df110e12c44618bf9101202143eb407d90d60dbc1b581df110e01f409884b111862024165831317f21f5c126897c8523015c621413190d60dbc1b581df110e01f43ce886b0eb611cc43d8693111218bc09887bb05561f343eb89790646202416588c0826316d42b8886b08e61e74149885916ba287c24e84ad09422a5430283d50d3e1b9c3868131031b033c086413183f60b5c17f82cb06260cbc13e82430356294c1598093085903ee4788ca280fb04c403e836f01f62024435818d110e077e34a81d788e621ea07dc8090c3a0b8c3ce8afd019e07043dd80fb1952221a07dc64f052901f6098880900fa075c44380fb0efa077c3ce81790521077e03e81311012075c44389bf06761874149862d10b21d6c0ef8b4112121f343eb8881027a05b42dc887b0ae219d433984d10bd229da0efc12500fa04c440481d7110e03ec31f864110a60da430e82e3005e103425e89a50cd617340ef80d4881b0a443be40fb8c8218f430880fb0c3605fc4358c1708b6118c43a41d78c3a0b8c206877d0192033c0bf8bad03ae1e7443d888119161f5a206c62d0eb6103435b87d70b7a0a440bc879d10d60c8c258865885230a4443d440d82ca1e740c6c8c310d501f630e813110120b8c01781990c5a0db42068bad03ae1ce444087d7030607040c7818d00fa2fb4443429188ea21aa03ec7bb110221643ad86910c7e17d414e829113ae1c8c3be879d08f201f2206c0c9047b1df423c886a82631874171864b0262) (ReplayFast.packedGroup 6 0x20e4430863d0d1e212c23c84630ee2213c18788128d2f11dc42545c5839e01f21f2c413082a2f1a156c84b055a0cfe2398018855b204c2b38411082a153419f88610d260ab428681e707ca1f2c454832906360c9c42e87fd189a1e421f2c7af10aa0aac5c9885d11520cac18f87910e8e1ff21e1c1e70a990cfe156860715550ab62b38411082a151a128c33b12a908a66418091015204ea09ac5b518f2194a00cc81b067e201434b887f0c9217141a58253026a1f9c00c80bb106d04d611481350fd908a643380d114a104d609a83e5067e201434b887f0c9217141a58253026a219c4ef801900d61e64227822b045222f415680910f6e044c22f80ff0fd908a619f88050b8a1a5c43f86490696094c4ef801900d61e64227822b0466244411481350c9e09443a883c3149a17d452482fa889f113c12f491182ca1c8c35b8be48f330cfc402869710fe19242e2834b04a6277c3cc43c38b8a01ac50780250226046c04889f907851e660178018855b171413489a100d61f9c156469790ce206c09a833f100a171434b89110f3225743f680ff0f6e29fc0b8805c94ff08a417d495d8b8a0cfc40289110f32097457749118d2e04d4433881b0962280c195895d0fd91a5e09a88670cda193c34b833f100a171440d8a3314a1210643a81650e461adc1a3836c867f0cfc53f87ec867f04d443388c30f32033c42042ad8b8a0974035806700320f7c19f42a5855a0a940484229826a08a43cc8911100a230c43348ad855622b2488c81b0b8a24443f682f11639244609a83e50453171440d81250452201412e891115de2a143f649118b8a097439184d9022e04b44888018950b04d42e2881b0556017443342298b8a206c0928a7f0fda0bc461a41378e4604dc1144a7f939a04d238cc719040e01143554a7d87da0e3c575842c90fb18d45f8482f8bbe15722e2c5c510811f4e2b886550c0e14b4297865b101e20bc01084b11851171643e87ed026a219c06787990962171450287d294e307bc4d24a5f8b0e26724f7c17b083127b613f88148b8b21f43f687d30b8a04d23ebc5850fad171619680cf0f31164e31782c106460cec46188cf12d230e42e2859292270ca448942398472224a446c51d06f921f643e87d2910f0bdc4f6487d90d604d243cc32905b51ede22786b7049e044c507470f85060aca22dcb6508b504d6433881b0e1e21e452881350fda0bcc478887c8e1f04d43f6888d0f6e206c433870f0fa627bc450888693df219c4aec2f314a11c3e2bd81ab0b7214cc1c5829d0af618140d589b1041214cc04a838d085a1c3c358c6b108f2012a45cc2f3179103b61d280ec911b206c09a87ed08fa221e420887d826a1fb40688c1890e3079c4224779868217a44f786d6881b0aec16f43e18c560e945a44135826a206a148c3df062904d6443829110fa1de409a87b710e21f340b48007100a0ac417b83e1081921c617b8b710f3221c4454440d90fe2ebc2064871863a053440241358522219c43e8903035e069c43c87d317262bcc43f8805132a1f4c43e8b0b1206273c0cc88790b9e1d3409a429190fa2394148881b0d22219c48181fb035e21e42318871026a32243a4488788f2219a422c29d18610a463db82911083294443346a58e9a19840784247848e09142ff429190fa206c472886705ee10342f28adb100a190c42086a506d21f34446829102691a9640d82f70d4a014402683df0fce0dac189817113ae1e6411588a9064e1f4a420c5e515b6201415c81e10bee1c141738879066a210418946a58d4a206a420c6230c2e0adc2f2856715b6201416882d3003221040f08a8b05d61534267845301b60e7c230887090830754026862105ee084c14985ff0b4e00c42a0440d90360bdc433840d0c42185c4208583110e246c46885df15b62112443c58305ee07840c98951100a0b4c35e801890830adc40d88790ae221040f081f105ce275c19a894311721f4a420c8790ae2185c310881b05ee04d402b85851082086c2aa87d30526177c59b4845900a1f9e16887e69083206c15586a585ee1a92206c84110360bdc4228879110e07840f889d712a21b5c40283350c860dac18a89430f9a044c3e98799064e1032443c81b05ee219c4fa89a50269211640d82f70a32160c422895d110e27d44b3495d92760bdc0f081f113ae254436b8805066a190c1b5831304162c7c2e3807c908b24ec3e9858310360bdc02b88449083206c17b855f0af215c4420887900ae24ec3e9884591520c6c19388050f3224d44ae884505620dac10d833514dd28fe07188ce946f107c3734a3390ea05340b486b6846b0b4411a8b3a94470ac43454985802608bc12e8154800f001c4c24881800e220243ac00710e9211600388448efb001c3be470d800e1c32507c0071939100e003840289b3001c26c46a3800e1a8a019c00700650536003814c811f001c0474a07800e2de2500c007146d275e00389d6800b001c00247cd800e1f323c9c0070f251d4600387508e47001c39149a9800e2ca2139c00704e5251e0038ab4920b001c48246b7800e1ada1bbc00706ed0df6003837c87c7001c1f14907800e241a449c00711250dee003837a889f001c22743d9800e0f62212c00708490176003805c883b001c20e441b800e106a20cc00708311c06003870087c3001c1f043df800e))) (q (q (ReplayFast.packedGroup 6 0x8a40cc870a8de700cc32187f70452066437987a90e17073c0e983698f8a0da43ef470792b21f7a379c0330c861fdc58589be80ef01dc38c46ed80ee1e422c9c0770b251a8603b86a08b6701dc2d945a980ee16a2370c077181d041e03b81068d7f01dc451404380ee010a288c0770a211aae03b8af0854701dc151438380ee0e0a354c07717511a8e03b8a6c8d2f01dc376467980ee29da32fc07712e914e603b8ac48a6b01dc383449980ee2a9224bc07711a90f5603b83d4892701dc354447180ee1c5a20ac0770e15104603b86be87cb01dc4e143cf80ee26ca1e5c0770d550f0e03b8900859301dc4e84033806608a40cc86410c7e0b244818a66859300cc078823b05920f0623987e886d30aec37942c9857226ac11442ad8af21eb2019c2ad08ee00ca11dc695047500ce15680330452074c4df86430c5a0da43d387ad059216021b4c229137e190c0e481dd0782032447383690e4d0f0623c876906d21dba156c0330452074c4df864310021ecc156883d06d32c2c2c042ad8452074c3d981dd03921cfc064877503b21f3c0cc8b2c806708a40ec81c903a603c40cc86410c7e186429c8033002a03241ff83950cd61a5423987b30f9e1dd4596883c81e308a429a863d0cbe1844320863f0b9a0054006801706f203c44df8643175e2c9a114c2ad04521fa4320863f14ce18645448541072a0d9e23b87e286671a543354229845218f431f86430c32193c1b383c10b9a26dc2a0853b072a0ffc33586950666242c18d87cf08e21f22199c6110c3209a413382ab0d6e0abc1b483650666267c2c68ae10aba0e9c077805a8783190431f86430c32005400b800d13aa0ddc18d85410b9e28921b3c9bf0c8218fc321861906ce005400b800d13aa0ddc29f85410b9e28945d78583132a2a7a1b3c6190b9a15041ca864305b60aec40084770ff50c3e045896084530ab4320863f0c8618641878a630f521f7c3fb85cd136e0aec2a083ff132a1f1416d863f0c8623e41348267151e09f4120801304510c3e4df86410c7e190c3168a630b9a0c3a163cbaf10010ab615686190b9a15041ff86430c9e26d433582c713720bcc1b38ae0858f26fc15685cd058e190c31687a9061f1fdc164807c858f26fc15685cd0c3215041ca83ff0c86186c4da866b11720b1c23187f70d462062163c2ad0c3217342a083ff136a190c33588b9102d0ab64df86410c7e190c00a8017001a19e44ea422d88620f0209bc723054e04da10bc49709321892055c22d0dc101ee0e988ea80ef212c239884b07ca01dc163821710260f3c03b83d1055a1ebc03d841901550ab61e58415082215b41e1407b879e0f2c15687e500ee217445687cb00f6218431486870c5a19143238649061e1ff4217832316a613fa209c05702fe040c1b980ef0f990f46218818100310f2e1e883ca881f0e941df43d1842e1d4442583d107cb118c42743d1909616041d287410a32045414683d108e61394048803508620f1a1e8c3a51096207c0778091006a0f1c2398430879f204c425847300ee0f3a1e5c3cb10a90f3e34980aa879701dc42e8415081e16d43cc42c790ba138c1f2886081570b1c430407b80ee0b1a03cc503015613fa03bc813103601dc15687e50d2a01ec03c423b897a19aa03cc81b0d2a08ec43089bf12ae138c03c859911b908ee42784631095085e34b883880f720142d3823b0cc901de03b881280f3199c5fb84b7061d01de41b82170fca0f441e783cb00f601e403b8413082a206c425847908c61dc463882f302fe18ac1b78335092612f425b830f0c7e19942cc867710c2216e27186828927199c2848503092618fc453830e906f1a5440dc473109520161e883cf079601ec03c8077082610543388ae90c7615ec2b887fd0f5e158457142179096085c3f6c4730d291f4e0bf8508842f085c3d78415081e15ec11d8603053a1f2c47689cf10a91e462da87d28c170cec30542498c7609220a0c63b028102d631a80b48afb15f464a450782f6288a279c2ff10b5131e27984c6898b13cc26244ef89e613ba276c4f309d9006628380188a03140400c45058a0a0062281c503003113fe27f80188a13142400c417d82fa00620c0c1810031059e0b3801882d705ac00c416d82da006226ec4dd003112e625c8018896f12dc00c417f82fe0062218c431003113e627c801889eb13d400c44e589ca006227dc4fb0031139e273801889c3138400c44df89be0062271c4e3003112fe25f8018897b12f400c442f885e00620bbc1770031130626080188d1f1a3c00c46938d2600620bcc17900311a5634a8018867f1014595423b88261054316863d0ce2218210bc84b10260ab434b8839042e1bc411d8a8d061e19042398c97003108ee15686971072085c378881310961fb4187823b10c211e43b88791067d1fb642587e7896e0cfa378c5cd0ea90c3e00b8015001a1bc210bc81310aa1a5c41c82ad042e1ff43f38771061e11fc00c47e78b0a10542078571156e17f414985b90efa221c3e58ab303e2300c4eb88c0842f0c3c00c8855055a1a5c41c85850e121f2c155847f08ce1dc4427805711e618ac08880ed042e00ca3ccc5710bf91e4634a86971072015c3c8430f861e1a5c41c875100ae204c34a879185ee05fc471800701b6323c3fe47518ee211e442547478c560e942ac430f8d2e) (ReplayFast.packedGroup 6 0x109c4b38029102e0bc408086048cf31ebc40b460b87be0c4a2f4c51903a60bd452f89a5019207bc39f45b183c2142c2ae44ff896e12f41c344a99636082222fc503071f0fec00c4183897a198a0a5c13d0f99001643480730f9e16e40c18801071e1ecc22f886f102e01cc3e782f1000a1e54099824d00e621b43218a1302de199a099c2f105960db41b787cd0f1a052c325831112fa23d4099445f871e1ecc165881708be0d2c178808706da055c3e6438f80e61f3c1b1c249050f2c5414e81ab0ae216e40c686050bfe082413884f70a66109c211801f0bda0e3c37c873484930a740d585710b7206340f2860504122a1c2998427084610ac00f8607071e1bd4354418390d2060c40b8363050e1ecc178824908b70d3c20c87cd03020dd2124c3630f660b04178833500e61f3c437863b18221dd424487950642271c56a82491506116c33a44898b62032c49c445b858218ec30583050daa122439084da850f21a40c182868837042408586be86c70a143d9828780e61f3c0c6c57103190a16178836d06de05b43e6418d8b7206ac14e82090a66181404a801f076629f20c1c817183e060c0c680cf0f29063643480730f9e30443d9829d064218ec2b885b905820cec52c8141060a042c33c4183983e01cc3e780cf0cb221bc039886d137e235c4ab8bf70bb20f9c2634073831a169c039828510d902ae0ec874c813b0ffc265407389520a1c0398801058206342d38b9d09fe16d42d585bb013a1ecc58581e710de205c4c7833705d60cd419c80db0306120c27787950b6222f406780cb0eea038c432841b06c609a40558a1c883718a420d84eb08b513be1928b608307090c16b86e1082a125c1018207003a1b4402281bd0eea060c606409d8bd2205c155881704c209a42fb84ef013a1b622f4c4950b6113be3e38541102e188448444a9831a07645ce40b38a321d340598540850f205c0c685a7173a07643a689250f5e1dd20c6c18d102d053e1348261013e053a0c6c4ef10da01cc4008635026e19541928795031a1ecc0e582f1115a0aac5998261029e0dd20c6c073100213bc43686350caa0c943ca8653093a0634143817902e212a2143c37505e604320c6c2a70e4606320a7c14f050d13fe2bd85710ace1ecc43481cb00f913be09b82858cca19ac31f8641070e0a1425e44a988fe1dd209bc13710da174c2e583870c82199c25b8285983e205c17988a1181904de14281d900e6200431a84a90f66195419288170f2a194c067849d026e0432254c6350caa0c9440b879505e216c224ac2f1102d102631082cf059a297c39f4137826e2c121f9c0c90e7d0a1640b83f3050a1dd4179827313ae0d34153836c850b0fcc4348571102e193c1ed8073100218d407b82850332072c12c87b3026a237c24e8979021a0c943ca87930e4605e40b2835d093e12a424a81e104062b5454b86e0850b01cc4008635050a1e541928654850b03dc1f9881700e6200456a828504e61e4c0b286b6850b01cc40086350ca6127440b83f310d215c432783db05e21ecc086872302f20d8c0b2835d093e12a42778915092a1754142840904bd13be2b285e70bc21b8224ac627076a17cc30c86890aaa15742768491874a163a1f9c869102e01cc400886f07e60c943ca80cf0eea287c24e84910b620bc43d9810d08fe05e2248c57115b6178c34f848503320fd423f853487e72d7443743db87b60f9c2ea42558c560e9450d407380e624343ca407389de205c1f9877509220bc43d9886f092a01cc237892510ca1d242f28b3e80e7205c1f9877504aa2e740394491902e0fcc3ba825505962a044208b9d00e61e521f9c2f3146501ce434857109de21bc12a8817092a287c24e84b3095612940398335115a1ecc1a181e50e06107c27f407389de21bc43482550ae2287c25284ab096618bc40b89f10ce617a42f184930e3e0fcc45687b30ea201cc23784da87e7095440b84ef10de0d2435b877107e60bc43d94255902e0b2c43687fd0c82284c5188491096e0c6412a884b12f913be24a82cb100a021e3248687010e0c4a24ac817092a0b2c22f881b10260c54326883909de054443a884b85e6307a41cc4951036204c188822b107220ee0b68181012120e640d881310ea0dc417986b70eea139438c4837973a287a40dc86d0ffa122c5184813892a117c19a84cf13e221ba3fec86d0c861ff224ac49502ae02ec4868120900b0d2c40b47fd90da19945fb85cb070d1f9631e868f0e0f199c5fb87068f9714640e98583116e246c4b347af85e6032406888f10e7d08e619a833b10022f8c590831304720e1a3ccc17906e10a1e14380908f2318a427186868ee321d41b6818107bd1d5615f81b887e718bc33985e313e207942bd8869173a287c24283ef0ea2024c1ef881687df0fcc1f783f50a5a18140fe89fe8ea3067c24b83cf028a0ba430682c5189614ba38cc46f10c91c5e41d86668e1712dc25e8a628e0f12dc1c346f38c9619341c34369813a084a114c38f01e31bdc1e740438fd20e1c5f48b04806708a4321803301e2010c0e481c3038e1fdc3e287df132a1ea2078c0330452066432181db03ba0da43fb4043806603c431f8641137e298c379875510220f6438587a90afe190c3fb80b10452066438381d9158e080c10488cf1526010a383c1990e0d1c2e01986430fee)) (q (ReplayFast.packedGroup 6 0x1a4c3ed840f073e15a43d185670bca18bc3e289c10a8e19c43ea860d099e1f3c23c876502fe28a42128839043110963e282f70ad21e8a207c0290f8a1a4c3ed8695018a115c22c8b990c3610fc3e784790eca03bc207842f086228940488237175e1f0a207c7c50f9e1f6423c876502fe14041df80ff11aa0272062c7c50d261f6c34a87d90c5e2a6a014c7c50d2a1f64349803d0c560e9421287c111aa1e1419287c3059600a43a381150eb630fc2d083e70632055406280c10e7900a61d2862b0c3e148422b84fb078e103c3e780290e5211e40768764884b1f1434a8693084a0e9431587db0fb218bc387850b0c3e146422b87d509f616d45a7840e8e1f0454466872c884b0e9431587d9007a1f142bd85710f461f5428c8741022a1d6c0f88c3f0b3221743e08bbd06561f0c3c28425082710c402a83c6807b00f4433407b89c61e441e88418807b1f3c3e2847708e61f2423c84630eca1f44179817f007a1f6c34984e307a2106420983730e1e1a2201ec03d0fb219b43e784630fa211e43b284770f9222042d385b50faa21742f288dd0ace01ec54588a30f45217642e8748910300f44b487d8807b1f3c23c803c820b0b0419d863b060a041434f47558c3a199a2e0c4790f9d00f63e7876508e61f3c3e280c90b5e30ec40d87d50aee0bcc0cc8a0b02fe1a541b7837505260a0419a8209131200f408180db02b20ba404880f50c1a10c41d284a88b5f1f1417982e301a22202293c16d0e020db2045c08b069a04c42458688890f18bc4b485af0b820b6450187550a4e121c1e745e78ace179a471cbb118c9087617a8057043923760f081e7116e1e8a41cc1c3107123563e787c108f2033c3b248c188ee1f3a45ec7a3019e1f044e787d50f9e118c23b87d10f92295436b48a3899e2cfa2b9c2f70f190e0e1c1857291030b344f946318c6218cc1e7400f85820b0c007487f89ce2532151c5ff054617f210cc58700ae1e34521821890cf22a43e0486181c6278a42ac4cf0a0101ee03d87c512fe033c42a87c290bb01ec03e48598ce219cc1a184da90ab230c3c2405981020162427c5ff0bfa09bc151c0990545212e195880f10830cac5b0821184222d641e7483983aa1ca240dc1c9161d1cd62c287348ad315a449b481383ce278a402c0330cca199c25d87fd8b8e31420fec1fd0bfd041e068872880bf018402f82c1020d08762c3821c86d3073c1b48b188fcb17342e380148f8f12dc282404d809a2f02278c4f10a01041e11181068f27179404186070a911e3602b810289db01445c3448b891613b22d9c46310ed05f633989990c762dea0b5c17d02d60242043c0870b651d460be843100311cd629081ef0e8d1cb63a3881f03c21c8606d89e28e2f03243c1847d01a21cda381c8f101a2310237cc4bd096e2f3c4cb46e78d2a1e2a36ac2a913ad13660f783e2817b02f4646444f889e25f424ac8e10ed60bc43b1444f8f4e1da43fb847d01922d121fec1d514bd0f5e28c853a860f05b43e6836c82730bfc086412f8c5e27c433982e90bc605142498982804b193c18f832b07ae203401287a080cb17b4300402584ba00941ee83e7179a1cb4119806b005e113a012c0650f6e2204012812f0c9a046c507806700d62414148402584ba01b409d811702261cb40178307004a09a411583fd015e0242032c06509b204e424a4065823604bc12e811700ca1cb22fac0c901a222843964045808a324a0adc623059e056a29bc9350a11127e2da832b10b1125612e8823141e31ec3fa849f025e130c24a449f97ce125644580ff10dd11a64378c1d1375068625b812e820309fc0fc4087857e068201fc2a1007e0822039c817000b0014039886d0066199c33285c709fe1ebc60f4073800a01cc3e780870f66074c178897d0929021e03987cf0b7a021c234810110fa2002080c49d0b7a0b5c1658a1f10de0d2c5fc8a410f2a12fc021408780e61f3c14e85bd0202159c32c8801059622ac24f85ff0f2a179c2ef85e5027a21bc1a586490bea168c276808688d301cc3e785bd08d205fc0bc81810eea1e54196865512d218b443784190f221c62234c0730f9e04042b386e7083e1422080c101107a001440b87af09021dd2204c5bd0bfd04060398005020211a429b886d0daa1f3c2de84090f660a7453c80050b02146408a8865102e1ebc23787748dab15ec2bc87b3107a10260e984088d5305dc0484537824a00cc38b446982020014234886f0d5221b440b853712ad1aa6234886f0c4e1e5403987cf065a16f432a8635100220143fc45378b8e1f92234c79500e61f3c234886d049b16f41264469820211a425e8005006611a425b8bcf070d11a600283b78066199a080c817000a01cc3e781010f660edc43687af08d10f2614e84cc876f1b5408087b30af601cc3e7829d000a00cc3338bf70cca0e1c2d38817076e133441e43b78a32169c2bd85810c0a17fc20f85df0df20edc1e4853707322be435482f305c50ede01e83b716d6082237cc55713960f1a36ac0050daa21b437ac033179d1b5608087b300e61f3c002867908d1125632c880088d316f42bd829d0a321dd430285ff084e177c41e8581022a11a2080c00503a604042bc883d0813102424a82e28d531dd424683e108d117a625d86668203040441e85e9183d04060e9807d0b4e14642c1853f075a) (ReplayFast.packedGroup 6 0x196400741c18192034439b81c103d60b1e23b878e83d705fc17880570f1a07ac07789730f2d07ae3e6837504260dac34989ae83171e6c0c587a103d609de3b084790f2907ae34881fb05ee1c5c3c38709001e0aac4f589ef06e9062e0c589730f2e0cec33682c105fe1a7c5418adb099e177c0f5876105ce07842ad84810f1d07ae34a82f702fe140c1b78019097a22542198417103d062e19d89730c760b040fd847f0ec21c5c3c38baf119e1b5c34f8aa9154e2b6c38484d10bc623bc184818b0da607aa13ac9a7145903c6078839284a31a9c07483ca8493134459e423984f609da111c3210c762e44111841a846f00cc2608aae8417059c35440439152091c4814037850e1efa002c817006e003c0218005076609443f44043902e010c434869110de082c12487b28417300413a4043902e1a4434a883d0086161c11b82390416119c432862b074a1d0410686a48417146411b87e90b0e1a4434a846710ca045431583a50e820a3435281e104161c8c54e86d684731a4443785e50ace00cc6178695107a1fa423382c7066207a41f78b470a8e0cd42858b2107fa1cfc168823887df17941d086ff0dfa0fbc4ad85ff0132108c20883430d450fbe2d685bf09a62cf41e743318bca2a2c36b85490a9a134426a83410a2628f426985bf0bf9010e40b869110de1a5402185df0bca160428c81150517119c43240438f6615ec14e85ff0066169c33484bb0f6615ec617869110de1a5423388650e92079c5858801108a010a01bc00f102e00dc198828b07650cc63d9857f10d20cc453d8694873f0a7447b43318f66001419887e8820f06ac1d6829d0b722f0c2c789e5020e0e7c3a543b380660edc61786f510610e7e2ef83b30c010cc614e828b0afe26544008c2b142613042d384cc851711ec34a4037902e00dc13ac7e9046f0bc42444037846e1a542bc84270572240c16d888f006d08de11b84bb09860e1c37a8251980221a211bc3b710d21c246158800831f119c3f5417d88ce200a0aac6430066201a08cc5b91495041e0da8532818718ec128403d88521812014c709001f003c46087c8801f1f3c44f803d001e1f3c01487d908e611e43b280c302321f6c083862b074a03b439e845701de13740aa817d06561e14504833082fb28943ec87cf08e605f43e1864b0f8a11e43b2817f0f82235417982cb11b2132c0a68291015a14220bec03d064a0c7c46a878482ab003c3e780290fb204643ed81070c56030c1d284570e7a1f1423984790eca05fc217850901fe0ffc3e08bd305e61f8208cc7c50f9e11cc23c876502fe003c271807b0c8a191c00c842f1449041e3e2847308f21d940bf862f020e1e1418b87c105e62ac41b741078c5e1f1423984790eca05fc46a80ff1536140a061c7c50f9e00a43ec847308f21d940bf800f007a188c30d843f0882030c3c288d501fe09d428185090f8613942178431012208dc51240c388f21d9401e87c5024a0c5c19287c10f860bcc0aa82e3031e041a014c7cf09fa04643c2803d00521f0c18e87c10f8a03242d78c3b10360bcc00780c306ea0db44eb817b08320a2c14787db161618ac1d282b70ab9030e08c8785007a00a43e1831d0f8203242d78c3b10361f542bb81fb03320b04061800f061e263c31583a5056e27b42ae85df050605f40488035137e02b465342b78c32147c3328bf70bb100a6061800f0f8a001c32181190c9e003c22483ad007a1f143d182b7076e19943fe825500521f6c314879c856f1e8c32187d5139e1f043328bf701ba314a061c2b70232003c061839e800f1df436a800681870fbc19a87c50cca2fdc2478a25098e1f6c2cf817f06760dbc1b887c305ee2764188830f018626021f7c643137e0cec3e1439f801e199c32e833b137d0ade007839f076e0ada1cfc641066a046400782550ace199424785a70fb60d0c1a085e519120a8a08cc00f100a046425d82b781ba19aa08cc7cf09fa1f140b883ef023215cc45e41198f8a05c400781190f820adc40287d5066a0dbc1b882f70f4619941cf8bf714490fbe00780ef01fa0cc21cfc293066a166c2cc8c6d026218ac1d287db0aba0cec13f87c30eae2762198c7c502e20dd41b787cd066a22f215bc61b0c2218b432189bf0f860cec20588d48233033c2e08764818b159c062400f801e11cc3e740c58bca020c3048b4705d222d433b40c18d3e233c26780db103d00a65858a4706621b8c37e83a10ad1003e22487c50d2a1a4c3ec87db0c5e00a42af80c50c560e942c285810f461f542da8a1f0232177c007869f13e21f0c19a8153056e157428586190c3e188429783150e7a1ffc06088d511b10ade0f08c0b073e0adc31182eb01b61cf21cfc3110626186c39e80db0182261c4f188d482a718ac22b8b990c3e186c2ae8c0b0625003e224862f0b6a287c08c803d099e1214337881f07de036c3e7812f105612c44e282c5001d046633886730bfe051c24286a10e3e2162062c55f0bca03140f38c86818b17942af87a30b0e1f542da8bb506860d041514029881e00a43e286950fb21a4c3ed839f018a116406d8c8501b6184430b85670bca1f143d18bb5066a0cec3e188bf062a07840a981190f9a221a1cfc6110c2e159c2f2839f0ad21e8c5da833506760d0c1a087c30546270418a85a70faa2f4405d8838881f00a43e286950fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x130457041bd91161e8441a817915c1011601c81e70582263c19a8951008a07ac0bf81bd11161a540e088350fea0dc41db829316b622120dec0010bbe079c4a882c1131e00e402281eb02fe0cd40c481bd0d12265427380498092003a0f5c9450f1620840c484c1077101164d380390582263c19a81e712a201144a2888b03821fd2022c03903ce0b044c7833512a200042ef81890d1201142718b8f037b0b044c7833503ce00e417580db0ada05fc0de87f305e6103c1498b42837b079c4a882c10072263c19a80010bbe0624344804509c6070449e418991ca1a4c4104045856a205a01cc2c103ce0bac000856d0c6a00e402280f703d60ebc19284ef12f219545ac8659101e17ec4208471082a080c00e86c10da206f4001818901d6152c228860e875f273415a829985321f7a15ac69308b507ae4a8886e808b00e40f38951000215b443781e705820bac4c78339066a0cdc2ef81e70bc21dd432c800f008a205c0f5832509de203c24b40398582263c19a81e705d6254400085df118600e44e68659001e26ec0f5878b16121f7a0f5c6930d12138c27386b70f32028e3b080e30f2d00e6160898f066a00042ef803901460ad40bf8693005607aa15ac0010bbe0b044c783350072028c4618299819e1e2a100c437086a1b1c20a40a3960205fc349868909ce0124327800f132a1162024c6b706e100e646181e712a21e8406789cd0fe9000600084cf0402159405180490072181c33888851046081617988f11835000659f800084030ad400084e3167d06865fb81a08147028c3ef820100920ad40bf80a30002113419a82050fea138c3c885030032191432383fb14cd081664480008403028c15a80010d2632243fa40a380920ad400081e70ada2114007856519122cfc27188a91046009405186951115028e0bf80a31116220c31484e31452140c00c879d07f620942e4864513521e443418419051202b453a40a3937e133444287910c5209cc2718419069a0d6c341801901460a244c88264817302e4081402b85e609ca000c2b5000215942b681e700560804103402b856a012407b81e70ada08142a6802b0c060ebc4718c2d18c508162b28001056a080614e806f0a16012415a817f0002159414e806f0526113419a81e70ada0dc41b586950d260bcc44587f30ad2204c2298a8a80df21dc439881900de00cc34a86648003079c2b6854d0c0200041d8844d03ce15b445f81430056153402480f7056a081414c84110dfe0804149817f066a0e84229890315160dc41b5869305e61fd2102c02b0bfe180c2dd83af085a30b4471402b854200aa000c049056a18040bf856d03ce03dc22688bf028600e428a860d0aca08141038293053a0a843508299001e0f2c36286cf0c3a03ac00081bd00ba219230ec56d03ce15341038299089a22fc0a182a107960a4c10286010072181c19a8565056a0124073845317c219c4231861d0fde2214179840e8c3b1ebc3f446019032142e231881688b701cc3f442b588e615944348473102e01243d7803903ce15b445f8467009203dc2a6844d0286142c23987e91206066415a444d8ada2dba15ac56d03f6113413782a108221bfc1d083ad084e163415a85fc889b2ce430183a108561bfc35988e2872f169c2e7845a84ef0e5c622408b8c7a1a4446b82f306de0db44eb81690e02022a024c44d0092079c2b680e3117d012622684810ada079c02289fb0072153445f851500920e84070829904ed0126024801d0df516be21684110e25113660f81e70ada22fc2a6844d0eee322459f84e30f01116e22e800e884b307c014430986762c2c1d281a392a219cc0f0882e80f716fc21240298612003c32581a3137e1e0401486010cca1dec2d387750ed601ec3b1849508b60a1203dc76d0ede01ec20dc4630eed0c2632581a3137e1e0446985cb0b5e199a0d1c7750c9618043bd84630eee068c1848667185619ac30c86110ed2169c4a88adb1362237c0f085df0ede0e942ae43098c9618043bd84bd0b5e27f45eb8665119211dc00785990b36237c3b7862b074a04542ae858503c231dc3b141a38c9600a4300877b0ae20664184849d097a13042d785b713fa1d842c88bd7001e06ac0db81a3089e106c31d833b05822e42184c1990c9600a4300877b0cce19ac30e89fd05c6174c18484948d4b0b04307464b8d2a1daa014c7670c9600a4335465d853e00f2014c64b0c02199c615877b13fa1da42e980288c9712f426085af13fa1d845eb800f064e192c2d385c717121dea325c4c10ec212f44fe85af17ae003c1938a1311621da2300c3b70dea16ba2e0c1d3131916be25b84bd129507660ec800e8b5b07742c0899c8b4322840074573955e003a2a4c9050c49151e43987eb11661ed20e7c587039e23ca290c0ff0d721edc2d3870d00b9124628f862b0b32157424885548a2712dc49f44fd89721222055c0ab001d071e0e3800e89a7005c006801506f11346290837c899b00cc47644cb839e003a247c92b03f1122624484bd18e9122641284c1132d116632c87f2884b28f42fe440f82fe1a4c1b943b385820cec4b2439388f21fa2198c9dd001d0c260d5800e837719241a58684830f061c0dd42778dfa0f2a0e0c2f302fe1a541b7418b8f36062c3cf85b50c6a07042798654838309dc3ca86350b6a0bfc35c81c083d7) (q (ReplayFast.packedGroup 6 0x846047878705e607a60cc897c81db161402b873501da241a047c02f0f3e1e2c23981e908f21d840bf808e83d31d94017879f0f06274c23980ff0f1600740bf805d12e6142c04e879709ca03bc281881f00b70d9402d418b89ce142a004cc3900120842017c02f0f0e07a44e78248805f062c321864f04e611cc017427388e61b9a124c79b049207a40fd801d12e61e5c3a482c684931e6c12485d30f15092600e862703161e2c348834b0d8107a63c587650f06062c3f6800683171e243c584730d2a09240c587830f3607a43d0863b04e618643088c4f047609a40d58a530f1e25cc184879684e711cc34a824903161e0c3cd81e90f4218ec327801d0cce199425b848908a2147c0d58a530f1e25cc3cb862b0611092601986f9076d07a631e869112ae199c348863d0c9e11cc25b84890b320fec3ad401d803a1e2a017c79f185619945fb84b709121bd4637401d803a1e1c124802f05e207a203dc32f0dd21052017c765005e01ec3cf82490c5e00743c387030f36158c35c817f17e500be2d3801d0f0e01ec3cf85bd0b6a1e6c47885b1059e1cdc017803113b60b8a124c7a108e600743c3824905e61d92124c7650d2601ec3cf817f04e616f443e878906960dba00ec07b0f3e021c00e807b0f3e0ce43b2847302fd081e3368a68803b00740f4c1890f0500760f487830ada01ec3cf88a90002079c4098a4703d6050c34b83450dd61bdc361876501ee10d41e1896b0afa081c00e80950ca216ec1c8844683d301ec16b84f3116101ee3ab803300f60edc37a8bf70e9501ee03d87890d222ebc3d0407b8eae01ec3c1833f0f0e0924165803318561bd45fb899714820d2c0f4433f80f61e0c2b68757067e21c413c433f80f61e0c124c69103d306243d0407b8eae159c2b087870b4609243488695066a0d841af83df0f421e4c0988c21012617940f081e90cee0da435184d500f509263ab8567006614942d186910d2a1e842f2824908ee25cc3c7858713ea0cfc6338b4d0b4e1de44ad83ef0856108c5a38a5b068625da19fc6610b0e0cfc4de84c7120a29022d1c2b90eae159c13c85a305b6091c16e47578fda1d5c3c1818b0f061e24003876588f21d822d1c5df0bca1e842d1875b88c61e5a3abc79b03122c543d088d311ae09a4228874b8fce265a2e8c28f02d5148e2d08a3a891f0bc42e8421b891e086a118c52304621692394c66717ee1bd425b8a6282bf057c2a0472383b2076c2a0471f88e61cfa38bc63f0da102fe30f80bf13ee0dea389c8c30bc32c243c5402b8bc214ea007c02b001d073e0e7800e8a431484007404d809a003a1b4c369001d090e62c800e81bb090c06e40058486001215bc243056d08de11b800e8e1f090c5de470d9846003a37dc771001d17d62fa800e826f04dc007414f829e003a187c243061d1b7e3db800e8db328cc00746d5930a003a152c2a5001d1b4e456800e8b8b1714007453d8a7a003a0b7c24302dd1b465eb800e8d8f247c00740d581aa003a362c875001d1b0612187f88807100c00746b79922003a359c24319011aa6503800e8d433094007464b9276003a042c085001d1876613800e844f090c11345fb923a003a12ec25d001d17863d8800e84a7094c00745db8ee6003a2ecc2431051175e4f5800e8ba72e4c00745d19682003a2e7c9a9001d09ce139800e8b972c7400745c991b6003a2d8ca81001d16261218ac68ad3209c007454d8dbe003a28ac943001d142e35b800e89f728c4007405d80ba003a266c917001d12a64a0800e88b31b64007406780ce003a12bc257001d096e12d800e849f093c00742a7854e003a038c24300e108ce119800e846308c400744538486176a12cc259001d11462e5800e889b1724007441984861762035c06b001d08be117800e85570aac00742b384860aca11fc243047d103e457800e84cf099c007426384c6003a132c265001d01b6036800e80d301a400742af8ba2003a134c5d3001d0986130800e845b09a400741db8b9e003a0e6c1cd001d06fe0df800e838b071400741cb83b6003a0a9c1cb001d0276157800e806b0e94315817f05e600d41b5815306de0a4c27d84a90b62080a01ac17f066a0d1c1ef83490cea00d421884cf019e14041d28255013a08b21fdc62910b5053617a814d02660ac41ef43b99252003a1d8c28f0bad023e047800f010f0ca404343af90fe1f321c9c7cd15390ce6047800e856b006428183fb086509e6266800e845708ac007425f8426085402b858883d709e413d86d6837b097c00741898bca0002098c6371325009601288228117254c07a8081052101de1c98766807300e403b8189011606f4160898f066a00042ef847308ce04c43ca80cf160621b2098c63d0d2204c443241bd993200e2045c03908e600e44d381bd102e062431e807700720b044c783350002177c04586910262063a0dec9e910d906260f389510072028e239886e80ef307c01c404588fe1dfa01cc2c1131e0ce419a81e705d6254417f80010bbe15b40fd8039008a06f405180770f02222c4d386950fea038e23c807280ef0b04175895103121a2427182b509be138c16082eb066e00a431e89fb01c6255c3338bf709f2215c1b885cb052601dc00741bd866a1dac4a2882101c6062431e87911031028e0de81890d12138c05181eb056b31743bf41eb82f2) (ReplayFast.packedGroup 6 0x5c60b8800e818f031c00740cb8196003a036c06d001d130e261800e8237046c00741138226003a096c12d001d045e08b800e86b319b41ac45f18cda17e2012c68d004917be34180248bdb1a1c01245e98d0a00922e9c6890049139e27380248b831a4c01245ad8bde00922d2c5f100490d461a8802486a70d4c012434f869e00921a6c34d004913a6274802489d713ac01245a38be600921a5c34b0049164633f80248aeb19f401245738d0200922b7c691004914de31380248a13191c01244f18c8a0092271c6290049137e3248024820f07ec083405f8642017a248c4f10a1111760198728873f171c24840fb8af61172054c0a901f507de49681f6838f15d41cf402b838e00aa0adc61702b512ee3178672883b0bd43e5413f868604fa07ac15301e9105616886d4880714642d6421d83a6087209bc5a7026d053e20e814e87db18fc1f64089896e02220eac1d513790fee2c385c087e3198c50984bd05a90fb62e38a4e878f199c33284510859082e105800e876b137c01240898d2a022212ec40108a5020610b808084970fb41f885328477138c0124237865a033e067800e83770bdc06880c911ea1cca0c5c80706360aaa0bcc1e113c503ce4e6881d100e03cc239818b0ade05e418b800e82f305e420a418b8d26192431383b5031503ce23980f2834318bc4f383c681e700042ef881d139a201c15c80f303120092079c0ff05ae1a4c324834b03761e444398a6508d6003c421817901e614dc3cc8431034106a645487ee82ab207434a81a9098212f425b800f10d224fc0aa863f0c761994012859907f506a640e86950cce19ac31689bf02aa003c0d4826908a224fc32084bb11521fbc20185e9046e09745d94237917220720d4c57b0cda003c2d3829d0ae5055611b89bf0c7e19040aa893f06760fac11d85a704d20a7433985e306760b0402f82230352092a11bc8690d2a08dc3328bf7083216642c8802507f70fec2be45918d2a08dc3328bf70832199c25b8869024a07ec0c48a170fde315c403895103c212442bec46310e515ce40e88690c0a107c2398025098205e434a8505099e1a7c0aa86668adf00944e987ef0b7a25a41968563801e1484067877a8a4311e443444f18d1e13c21e3c521001d03d615581bc810308bc18c4053810210c402983c7020602e41d280f48a9b302c2d2451388ce21da288c4bb001d0b6616c800e88b31164155899f0379068e30a861f0c76068a27fc7e3124a1dbc4bd89cd0ff622a4195800f02e2097420a8a1089fb278440044f3845620ec06a44e185560daa198c39906610ebe3f98c7f0fb903ce32487910f322c841b780f3075e0bea26ec2f306dd135626e8502891311e438c4005800a1fa2243c4e11195065e0f78196861b0e24186862b074d11a60bf8a2e886b0e1c23b884c885b13fc215c463096e12f442b4423877e1f7a20ac0ff0829062e4e9818a882b1b7c02e440d85ee0aa41b542d9824a13f20d3c2d9034e1eca1f7c32912d10f0e1db87e8877f021c40b43b793a61eca1c8c7df112e20821c6c2a5039a06f2087c2c109b61c6c3648471021e165457b43858b7a1ae21b4c4730f650cfe23f876284ef0efc1e38277173d0c262588bf885bb02e407d427d8f5612f425b8ad30ade1992137c935001d08de38b826f0a26199a0d0c6110c2e0a44305811304fa0242051c2ab06e900de11c81470545009601280370fea0ae443782dd036a08dc05188e510921b440d08666858f09cc5c04025910a028c01b87f505720b6c012888b11ca0edc13c832710690aee0198572833b0674481429b84d208ea11bc237111503b631580ec800b001400d800e84e70c9c002800e846f00dc3fa82b9004a0b6a102c1b30a0900de41180370535018611b800e806f08140308885006e09ca030c473110a208c13982bb001e0b1c44588490d2a199c3328bf7096e018420c42c788d21efc0d585770b860cb4258899a8577221413982bb006f11a401b42bb819e26ea139c82304e60a6e3c0847910dd09ce17985f484e305e4007426f897a1c32030c9bf0cce018405184c080c326fc33284510dea221423487bf0b4e16441ee800f18ae20341908b15053a06ac2ba828714a617fc14d824b04e217b403082090d621cc2136c4c90f4e0bc43ee4249899206bc206421185ee23843d241cf864a243a007c00f0f2904be1a182a2823f07ac2ff826d04de1b5a08ec31f0576121a047c335176901a61668850806b1044392402f85a60c4c18a822b023e0474048854d054a01a4116401d8556073a007c02f001e00d43c484730f3e18bc576897305820cec09784a1003a287a01ac035011e00bc007878b0f0e1e7c17f821104921e6c0ec897f0ec909263178aed0b6a2d745d28653065e1284372871109262bec2f18a95070a17f404c842c801f1e843c58035011e1e1c23987650d2605fc007401d805e1e7c01a808f0f0e00742d385b50f3607643a682c683170d2c324869310761a1c0c58a388423023c3c385710af61e6c2b08782806b11e43b080350f421e2c00e8627005e1e7c32c878906961b042398692806b00bc3cf86590f1216f404787870c5e1e2c57686b90ca60bcc38184a10f3615c423b878f042214cc297838d0a2202c42b884990e3600bc3c5879f0c5e023c3c3801d01a21cdc4b988590f2e177c39a80350f05))) (q (q (ReplayFast.packedGroup 6 0x1f7c40b8065180a1a6204bc817012e0cac07984770dd9025e07988170bc216d440b87df14ba1fdc26f829b098e1a62032c0650f5101d62288a9e80cb03cc0bb8821102e019423c802880cb239413e8589035626fc231881909c61a0c0d4870b131216b2025c6af0e5e012c03a809700c905de0bb838b960e1daa0bbc0f302ee174440b84b1026a16d423b86b31022118c305841f086216d4258857711861fdc3498b510ca62efc3028091071618cc09e86e08c17206440884b10aee230c3fb82cb03f22d44329837f071618c437e83a114e60e9430589628ba3273c3ef41a991ca26fc11d86830a0617442f641778f5206a43b580f302ee1b4623c818c8d3700a43bf4177863220840d480f30d36205c3ef85b50aee1ac424e86d102ce05dc04886930e261fda368c10d09be0a6c2f946b180f6196a34dc0f3093716d456041a9863206a441043539042239413e428f8a6e13c424d422189be0a6a0d4c1a9053101ee5a88653177e0e2c319863500f506a63d480f3035e193c0fb82208317177c3414155851e0d4c04840f382aa1fbc0c5888301e60cac0d4425784e217041a5836e81e703cc0aa87ef0316220c19481a8825705d40b28091045604ac18840f3903a03cc43482570316220c31781550fde295c0d0831f100d13161d28255141a131212bc869103a03cc0c5888302aa1fbc12b869b100d095e43484df06961ac412982568d930dd4323c36f069e142a079c869103a09c4079818b110605543f780ff0c8e017440383618a160d84351c113049d095e05e825681e703cc40386478316220c0aa89cd0fdd03ce40e827110d22074362818b110605543f7864706e20aac07987b88c8f0d6c02e459b8bda0dc42bec4e70a150c6626088e51591062e0c5881c85a3166c2cc811485370b4418c4257819a1cca0c5c18b0d461a520ddc11b0c52003c1ef82570621062e0c5877b08fe0a6a0c5c155035206ec003880702aa1fbc18e818a853705543f782b905360b6a18dc23b0e590a6e14d81550fde0c6c193880704831304615400b801609041c64563869617a20ddc1550fde191c434856308f206ec2288269127e21a43bd847309ab12dc0bf84d48ac715f443445218c9217b20c5c1550fde001c0c5863e8a03130433541bb965e06ec49f84c31426201c0aa89a70fdd06ee320866482ab05543dc881d0376140214dc0890e2e0a6c49f415582aa1406290877a82ab07ec2b18883103a1a8c34a82f30a0205fc0e08375061e0a040b7880706b205544df83210d831304333416f8c8630ac0b78a128a03140440e46b188f21dea351c47310d1140606882f3019214022b1c5630a421dec43484b101a20324399881d05e62fe42d0428989be174c18985ed051214da349c2cb03f11a46317841116d21c9442c468f8ace1794204468d86960c4a148c29102260242344c5bd0a0f0cb432a45018b421cca02cc21506b2161402c440782ea0242153c36d06de0a9c41d435183022cc210ec2b10c91037606e812483db137c1a981ec83f3137c1a8821c83db044c18a402d82fe0bd402b878d0e6a03bc0fc87cd04be07b404884310a0e01c4016840717a61402305c4e717b1167627387cc8abf08ec2f6455d8c1606f22a8c2d305a21d0a1fdc5370b5a13c42a6855c87af146429b83d708a616b427885530d060e9a13fc47b108d087611583128203002c5aa81010e7107e617b821d116e09fc47881f882f31ef4423888302f2161c34941798f7a211c34888830a3207bc17681e10e7a208406d82eb13c60b043f98561101502fe2b885670af615e444185190f7a211c0bc877f0d1207840f780bf0fe6218443b82ed0e421cf2176c44107fa0dea05fc5670af61ef40bc868903de1dfc2bc88470ae2220c28c855f03a60fec20183d710421d741788561059e202c2d88453017e16742cc8625022a14dc2a8887706760bb20bcc579108e15ec3de85711106159c0bc88b703de1a320bcc579108e15c4441857b0f7a159c347855f0fe6208402b82f702fe1e3405c80db02f226945aa81c30eb91a262b38571110614642af8579108e1d1c34488768d1f15e442385711106159c28c855f0d1e1d1c28946938a321d1c348c87708c621b2347c579108e15ec3de85711106159c0f78ad90d1a1fcc410801d00360334063875c8d1b0324201875c822f14c4169811706291a26237877e80d7019c03583df04a61d74169811705211a1e11d80188d0b134c11d84e308ad1a0e11d84e30bdd1a0600684d3002e00541be855c8cff14dc2f4467d8f7a220c3b688468cdb000424a466180021ef2328c27106e919261a7834d0121191e50c89028c8b190c13a463f85ee05c41ba44c3898619aa31ecc050f5118a6033800e8c4f133c06d8808849f003c12783108c23169c2de84cb0a75182e2cf822c863308bc20a811b063117e62ef85d2888b189422283148937147c2d685ef0aba08ec1d3448780aa10c403380ae86af12e424d848706ae0ed22fac431015d17ce06980cb0ea50ec62f783b10bd9131e06680c70ea504ee281807902ce0242092c125098d036609280d880e304940384121824a0482007c13b001d059e0b3800e82ef05dc00744c18982003a25fc4bf001d12e625c800e82cb0594007406780ce003a035c06b001d0336066800e81a7034c007412b8256003a0bac175001d) (ReplayFast.packedGroup 6 0x17b427183c6815f012c03285c1015e00a407182fa815f012c4df80650b820d741a580f305e6062c057824909aa138c34181a908be13040918321050a0b042d68a9f1176299a124c0650c9217040578751074e012c2c7818b05e60d741a5833501e60a1429b82b70aa6177c2d682a70492048a153c4c10a021414099c8a7083102be03282f3009626fc2e0834b01e608ec33384c1015e04ca142cb15178608420c5c06505e6012c4df85c106ba0d2c0c5835309aa138c22f827d8e2e0b5213ac7b308b606bc16f4249874e0b0417389a703c21e940008558831726fc11d83c682db15c407941338f66092422d40af88c61ed412487ea812f2fdc16a404b81e6019402580970b8202bc099816d03162e0c14287f283171704138836e82db04cc05780650096025c2e082ab0da601ec37d82750fe504ce057806500961704083c3510c9102be04b80f300ca012c17887f3015e04cc5c180f300ca012c04b82f105ee02bc09987f3020e09d209dc4e30abd04ce2e080bb0fe604cc3e684e71702075c387880a8267170403d40bb855601ea057c09700ca012c17887f301e60d2c05d8275015d02ee384880a815f01941ad835d0c920cd404b804b05e21fcc15c82f70efe17044e38877047602bc2188481108d025e05d804b00ca1704079818b012e04ec099830701e615c405d804b00ca05762e0815d06e504ce09d82a6812f062c2e0813302da083c196827d06e605fc0c08499012e2e2c376846d0fd509f62e0857102bb0a4c0ae420f85561bea0b6c5c10266062c17b8107171601da083c4df0b8213cc06a831302da185c13e8106831715c42e0807b05260aac0aec7cd09ce174c2ef8408824713243ee40bb81760194324834b00961704091413b83f611ba091c0f306a207ec178826d064a0eba05dc0650c92012c1a585c101e602ec1a882f1085d02ee03285c100960d2c1a78649069a0e3c05d818101e615c42da8122815f019c28280af097e083c11681bd0b3e1752091c13b0032127420f86530bfa18b40c540bb86a20bc43e6846903020cd403387cd01e616d40ae83bd0ca6127431480bb02460f9c1ed840e82bb05743b343bd8c1218d41de43af875e31fc264438f80ca19242e0804b071e0d4224ccb8b0ecd0e3e032804b069603cc0fd838f08df3054136438f81e6019402582f10aea16441da864903020d3c3e6834b071e10be2e1887d17161f721c7c067036613d425f80af041e157416a41b3836618a212ac52706dd075e2e084df0bda185c14441078b82137c279831306220b4c090404b80962b5c025810703ae03cc03285c1085e170c5c587a510fa1e9c1a582cb0511075e0798107009611e414341078096041c03280f308de16d42b880f70b82095403d838f03ae1e9a237c0f300ca10bc2da85c1069619243d386350caa0c7c22d847707a21eb2217c23b08de1ed21c7c5c106e220ec34982fb0df509562e085f8820f03cc2da804b00ca09541c785b50aee17042c481d7020e174c2ef85ff0aca0a4c2d1857c820f1374083438f81e615dc03285c10bf201ea12ac04b01ee01942e0834f0c92142c0c08acd00ca17040714107847611bc401407b84e20dc2025c0650b82126402587bd01e601ec58a839d0b721a6c083817f10da19f4231842f10ee095451a823b071d126602580650c9221b403d80f30b72012c34d80650b8219f42318751047621da083c0f300ca1ef42e080cf09321fcc2bb8b150a6e0e7416c842f020e211a217c17f0b821f4c281842f076a209224cc7f306962654405404b80f601942e080f300961d8c0bf8499019e0b741968c7f0f4d12665c587a48097012c03d80f300ca2e2c0d585c108b612c409a404b81e601ec03286470ca209c40d585c30b821dd43b68371052626240d585770b8604d42508499041213dc4e2804a8ca303cc03285c1035615dc09a849d146e1f4a323c06501e6170c1a5864710fa1da2323c0f300ca0d2c5c585c3019e18c643e87dc80f70194079807b0f7a1a6c30589cf0fe50e7629b84f10b5a17a203dc06501e601ec1ce84dd0c1630543b4460b8b8205fc17986c8873b01ec079839d00f6019407985898aee17042da81d70b120d2c15382fb02fe182a2c4c2490fb90e7624f87a480f701942e080f304e20e7403d84950c8e194203dc4dd0b8201cc16b82710b1201ec153458989ba170403982d704e20d3c285865100f70bcc3b486350aee16d44bc810d093a01ea1cec06504e217042c487b30f4a1d8c07f839d06e2142c27385028b1301942c480f2873b09c42e0834b0c920d3431480c7073a04ea2c4c57704e217042da85890c170dc42fcc2930a1617fc27385f88b1316d42bb82710b820cd41a5834f0c920d3428580930c1601743588589093a08ec09d460b8fd223fc459458980ba27143ee87eb0582226c355457d90760dc226ec5c106960b2c349883b06e215f414442dd86961372053c0a705b911461da8504857f15c42da82be83db07b40fc8090857f0afc5af865b0caa06e42568630863309bc0f681f9054a024403384310d150196032838a82ab12c45f740978476138c26f868302aa17b2032c81700ca025c079845110420c645c18c0888a3025c079845108ee0cb4376445181e6033c5c587de86a726fc1e34097812e0d4a13ec3b50bd9098e4cf826282ef0f6c1304097812e)) (q (ReplayFast.packedGroup 6 0x14c60284810d35011623d802d805a011400f402d82d221b40b488470f7a0194022805301da0bc40bf80cf00ae034405c8c6103a200b42d9416980ca0114029869500e601940228053009605a40b780ec82d30194022805301da0536178869506a211f40bf80c901a2105c3c6872680cb205c032804501db11e434d40658c7a014a022c065193203b43de8847008a014c025846710ee081c0fc814d02d2202a076c0ed08fe1092076c36900a6326406480f708ce11f406887270e7603b4136819902d2113a029c0530317046423b87e882072f740c640538446014c00fc29d01e606ac0b685b906c611e40e382090a66092c00f4095809603cc0b685b90bca143446f85ff031617f2029c1190fe6088c0298076809f16141d287350fae0f14220804f06f5014e3d287df0d2a1f8c108805702fe001c08187dd02d216140298416803f025400f8c5480cb0194079422381e611cc43682c70fd107e6088803101d9073608c87de82ef14e44f8416f8d2a0bcc0bb816f038106de257842107ed05a6025833b02d1062e29681b7053e29f20bdc62f13e219cc26785df129d05de34a817f05e607041ba830f05020d620b4ca83009504de08a82d10e8e0a342f8412d8bbe19bc537855a81430c8405041218c761a92050c2c106760ecc0508ada815f0cec34f88cf0346189a050c5950445012e057804a80f30bc419f404b80f2028409080f3026e012c0b4812d08e61dd2096c4ab01a211cc096880109be0d2c12983f282d3012c0908473019e1dd2096c32516f904ae09683108243012c23f812082470a0c04e82850a15048609b804b01e6048424d83c0824304dc02580f3025612ac0908b7f0ecd048609b864f014201e402580f3170a1e94155817b02460d2c28a89d702d207e4115855105a60c440e68177024105ee09b89e90095053e1b983350c9201441098255020504ae09b80a100f203cc0c5814f02f61d9c3b182ab025602d43b4412b869604ac1b5417b8fd202d40b887b310020d2c28a414f8316053c3ba412b869604aa0a7c07905ee1eca09bc04b08fe02840bd813700f21dfc07ac0d105e6168462f40a58c920dba04fc15305560bc43698375069619240a7809f014a03d42cf8458860f0bc42d08c36826f028403c804b0ade26fc3328473026d0bbe06882df81921caa143c58511e509d629b851f0b5a15520bdc04b04ee012c60f804b078203cc4e78079014205ec1b4804a82f70bdc2b780a30bae05ec324414b855618fa09ac9cf0fd1028602580f3014204d40a5804b04ea09de239886c8143012c1b480a10296012c13b88ab008909de143804b08e630420a5c04b0296307a124c477108d052e067828681430a1c0a5853700f2012c2b789bf0cca199c2028249083217a415985ef066a0d3c24580a104ee1e9c1cf82c114c10a1e08c83c1009504d60d58135094e0a1a15bc34b09be14dc2b180a70bbe1024149837102ca101a159c4df0ac50a9e19489788083010432f42858c9205941b7428386da0a0c1ba414b8096052c60f428382ea192213bc47d0196034c449415189be0d2c2b185ed06de0db40a88700843b211c10e883c829703cc2dc8c3d009603cc0a582830f7a23ec0678276850709dc02580790ade26fc05080ce84fb032417982e301a20b341f14277829603cc5e18b150f49052e07980790096052c13a847311f621b212ac0db04a909d603c804b0ade26fc050426d926203ca0a5c2f702e206d40678bc30fe61fa45e185b9094e2e9446f8c7d16fa18cc3ee82450696179c0a5836a843b0ca444c41b582e20bdc2b7836f043a18fa08cc0f3036a05b408c425583c20bba102c0c90e4d075e29b843f09d20e94230418b88e6012a03ac26900e90376332882d0ccd02be23f804a815b03dc17e89cf0fbe16842f940a197ee199406e866680f33264025406588e60d8a025c065009601e405085c106a2192405640a78b4619fa050c079009626fc03285c1015a1924050818100e60dd404e82490d06029c51540ad937e17041b782550ba613e433340a180ca1704025834b0c92060403c8375015a028405780ad00ca06042e0868700ca0274079812306421704160854708c609d2057c4c1040a003a03cc04b00ca02bc17b8029137e170403c813b091104ce3e684e70bd9038e2e081d70b3a01ea03cc065015e0bc402589bf0b8201e417b802901e60cd41a5835d031619ac071823b0d0614142cc813281c716e42b8894901c61f720c5c06506960cd405782f1009626fc2e0807905ee00a40fd80f3098209b4190818b04921a0a0c5cb8101c731a43f540798096019405789bf0b82062c11d813b0c92038c03c40d781ae18a2071c5c1137e062c09d834b09c60bc425b80e2831726fc2e083c681c712f413e40af809626fc03285c1015e062c07185d3049319945fb824881c7062c02580650b8226fc057813b01c603cc141853705f6162c1d5866709ea01cc13b8b1508ee1eb2141c18b009601942e089bf015e17a433384bd049219920c5c04b00ca17044df80af02760f1a024c5c109ce13e402440e3809602bc032817f01c626fc2e080f30506062c2f64283850a14da124c5990831062e0258065015e26fc2e085e9076a139c03280af009605fc07185c101e60dc414182b3015a0a141ce842d0921038e02589bf00ca17041b8850b09ce) (ReplayFast.packedGroup 6 0x7c02580f30dba2ae42494099804203cc4e780ed007e09c400f80990d2a1304199826915a20bcc0934099803e03d43f940758d2a0902035c06d00d50086079807500421f7c04c82bf0c9e11e40fb876a8133012c010803f104201d43ef87a9003e11e434d80530fee2ebc34f8adb08ee118c408812d1031014e321829b098d00860258053007e09c400f807501e616d450f849d00421e9402e80b5013a142c3d3811307be093a010c47901e6014c2da85710096287c25684a10c5e25e401f827100ea007c19c8767004211dc17b832f0fc629143c64053807e007c04c87bd0d2a014a04cc03f04e2007c03a80ed01ca0bdc28a82b901460cd417480db0f1a092203ac075007e178203ac03f019e012c16b80750c5e03cc4bc801f007e15c42da8a1f094212b4010832f01321254057ca3f15aa233c34f8adb01be043a04cc2d7009618bc0798979003e15c42da84a1095a008419782ff01310086079801f00961b8c37286cf0926143c54b8afb0bc6165c01081868133012c00f847708f21d8c3b4876f0556054c01b89510b0a288203ac01f007e02642608074813300fc00f83070f7900fe0798111015e04d402580af013201cc34a886d0c5e2e7407981110aee25e450f832509661294400819f01f205fc17981e5023207a401f4119809600f408c833506860dac5ab8af48233012c07989f102622a840a282e90c1a046207cc0af013201cc34a886d009618bc0798979173a04442bb819f143e04a425284b30eea03cc2408577007e06c40a080df13f607fc07c4111815e044443680f3023e127c3f4411f809602bc088886d0c5e026400f87b301e60bc44bc83250b962002088c099003e02bc3d982ab0d2a116c4548903063a0664400861d0c8a1c1a057c12f015e03b203ac69501120ccc3aa848f00e902be0978099003e02bc08880d105e611dc08f80f505e603440bf86950382168404481270db20dd4064871707b20dec4ea850b0072056439e842a824f1a54199875506ea0964171411f8b420812088c04b015e02640798295003e03d417980d102fe168405182de815f04bc08880990096047c3f9818908ee1f8c2318695003e012c3f58c7309aa02bc5678a130fb9047e07989cf022304bc04c801f01ca007c04c817f01e622a44818463063a0664264810b0f7a1ed434a84d500ea284a085c2f70556145419a83df09da1b5a072c17f0f4a1fcc47480a2816f0aac14340998716012c40b80f302da1ea431e87df0ae20ae448189a7164602dc23185b71032044404c843901ca111c0bb852b027e042a088c04b01e618e421b85290c1d039621c844708ee0dfc0888810816f03cc40b838b02da18f43ef83170ae2269c3fb82b9164622a448188210f52007c24e84a3095e049c0bb8099087202dc06d80e501ce2064315816108ee047c40882a30b0a1cf41d285df0c3e154a04cc0f3034a012c0dc826b0d7e16a42f18131152a17f404c853882ef0ae407985710096205c28685e50e0a22440bb8439157a02dc31b80e505ca039c2388aad0ced05de079850d034a007c02581b90d7e1b6c2d48637044a17aa0b6c0f30ba20e2c40b804b003e04bc410818908ee118c40888190c560e9405787f70c8628ec2918415087e28220a0c04b01e61afc1358131152a0a8429c412f80960a54079410b803e012c079850d0bca2244151403f81e615dc02581e50b6a0cf454b852f08e208a4306803f07ca14e464f8176821310a41d1410381e615dc02585e511be07f4382403d854200f2070c0e704a10376079804b0b6a15c400f811f025e0ae407985b50ae2012c4b4832b143e0ba44f8813116da037c070848509b614d438e81b907e9028e34a80a280d72e5c035403781e6012c2b885b50c5e007c28685e5176a00dc54c40958c5e0c9419d82c10c1e050418286750212042c21e40538e2e0374320807509862a7a022c09104560c42016c1ef0951007e0798045035600b4025816d0b72014c081809502f61dd45d5801e82f703cc3688044803f012c07985b9005a014c081801f00890256079802d00a6011411b898a80a70114016816d009603cc0d585b913a618bc3f48ba51756007a022c05302d2025402282f100a6012c016862f01e619644bc832d08ee2004065893912f904661628382812b062c029c04500a6063456f804b01e616e401681030c5e0bc408c883d0eea025432a832d0646200416582710b0a122431583a502f6073454e40958232012c07985b9005a040c04a4119809603cc2dc802d0206231c178802d02320cb41918271038e161413882f108f228ac3b4862b074a0b2c0e6836b08260f7a0e6c2b10f9a0aa42728b130521071e025802d0c5e020c19a836b05261a3a0c6c04b005a18bc0798979005a014c194807680a700b40298237023303cc0258b5d0059040e317864f0d720196103807280a703cc025802d0c5e014c15387a480a700b4079805301e616e4025802d0c5e019428380cc80cb0114025802d09fe03cc2dc862f00ca05fc23182f70f1a040c2c2805707f20464639410385ee012c016862f01e6244c3f580ef07261fc2032c6b900a72e2c3f4404587160734025802d0c5e03cc0ef80ce805b03cc01680450356294c0814045805a011423b886c808b0194022805282d311dc3d940538d2a014c016847700e5019601687a9008a)))) (q (q (q (ReplayFast.packedGroup 6 0x56444983d907c618ac0dc8a010e4e239c59c89510bbe07843404245826e0b1a0ddc1db04aa00cc33481d3037609a210ec1dd05e204a423e80df059e054c1bb818483770ffc3a7407d80ca11cc3f4828b00fa04dc06e407d85720a2c03e82c701b901f6129807d04e625c2032c065193105f60ac82ee82cb037c03e406588e601940be828d02fa06ec2d3816507de22a409b821d017e109c48182450c0906ee0be81bb0fe60b94481819900f906ee3178385034321ac3f4417d83420c1c0dd817c8243048409683ce842b077413282ab05ee093c180821505c20f7413141bb83760a5413b43078b4e03e408f82bb143e129c1c34305939a2002116c265055608b412741bb84960b1a0d0c1bb03410a360c7828b0a260ca42ee41bb837621ac13b416d83ba07a426c816c83430a340bec18f0516144c2ee831f034205f2180c01d06010a3614683c104ee273423988008603077415582f7049e07a41cd428d887e18ac60f83e703a60a34180830513ce092443643058c9a03342a4430187ce0a3417fc3670fd106ee3f985bd02c905d624e80ff09f905963f48abf0fe5011608d81bb02ea05941ef8044826f074c0e1813685db074c0ee8265026e061a172c86b057908b6170822c851b074c0e1811503620a340e981c30be2045216fc9f5038d0b1e31581d303860e9449781c6855300cc15442c583a604741fd42c381ea047453142bf84e6285a0eac1f103a90a3e14781c304e902960bf85c105ee0d4405242bd96ea1ef215dc0f9023e2092158c17f055f170426f834b0b350ab60e985590d96154a154c0f5023a0fa2153c5df01f50a662b7825082471704091429588f613fa148c11b001d04062bd82ac803f040400f42878c22007a142c88d003d05e6176801e804300840bc406180c2007a141c3d7003d0a06198801e84f30fb400f426d8ac2007a135c45d003d057e0af801e80d301a400f42698e46007a0e5c1cb003d0996265801e803b007400f406f804201ba12fc5cf003d09661cb801e84ab1b1c00f41db83b6007a0ecc1d9003d094e325801e84a309e400f424f8a7a007a125c5c5003d0216042801e8487176c00f402b8056007a11bc2bb003d08ae2d8801e8453100c00f42258486007a111c7e5003d086610c801e81e3008407842098dea007a019c033003d081633c801e816702cc00f40ab8156007a0ffc41d003d07f61fe801e83d31ce400f41df8de2007a0eec583003d0756468801e80fb01f400f41d38a32007a0e8c455003d07363a2801e8393246400f41c78e9a007a0e2c7bb003d070e2c0801e837f1d6400f41b992da007a013c027003d06c63a0801e835f289c00f4185830a007a0d5c6b7003d06960ea801e833f1a8400f4191857a007a0c6cbcb003d062e55d801e830f259c00f417b90be007a0bbc5fb003d05b60c8801e82c32f6c00f415991e2007a0a9c6bd003d0516180801e82832d2c00f413f8b92007a09ccb27003d04d6546801e825f2a2400f412d80421aea095c0210a2d04a6484801e824f26b400f411f889a007a08ec5c7003d046629f801e8223070c00f410f83ba007a085c1c9003d040e1cc801e81f30abc00f40f58b9a007a079c53b003d03ae2a0801e81cf150c00f40e58a3a007a071c51b003d037e0e9801e81b70e5400f40b78b0e007a056c50909e2299a04bc7a50fba012e1a580e28043149400fc097102e02b402580f3003e036c01089cf0f661c1415582f703c227d412f4021815a036c07989cf012e00842338865015a1ecc05b80dd88f620f205bc097102e007c02b80b7074a16145e240db812e205c00f87e905e603442d083f2816b08bc0df8260815b307c010403f87be0d2401f40a382ca05d428583df012208ac095826481331b0c04c86a680b30164619409983c60b0c075409788e60082046c6670a22025a03ac27100f6014e351850a809f0e943158b490c3e188c30d8441009e00c44a3403f80ce18a406b830b071900b619a83df13e210c442a402181e600b401f8021003e014c40089cf0145014e03a80f3007e0084025805310da047406787e880eb03cc0168577007e008440b804b003e026403a886d173a287c0cf80a3035e2e345bb8a97011a0fd429a860d090a2c8c4f8826b0d3a00f429c40a38fd229ac036c45b0fd2205c0e2822f05361bcc4be806d06ca06f204cc02d007e008440b827100960264436810d093a20da04cc81704e21304086402d80421ecc01f881704e2007c079804b005a0bdc06780a30fd221b42da896911fe00de4fa810a805b00843d9877500a600b404c87e910da00dc06e85df124a12242c283e10c3e045204cc01f0042205c02cc2f10b9500b6010805310da03cc400802d016a1fa2016c0210f66014c4368817003e0aac01f827100960bc40a980cb01a60dac01b84d10e7e07bc166802d172a0162029c03f0042205c00f8695098213ea01dc4330a09008601f8099007603cc010805315820a62029c0530b6a03ca029c03f013200ec0108821003e014c3fb80f3019e2b2c3ef4099807603cc010876b03f600fc00f80ac80770264025862f01e600842bb8c5b007e09c42da8979143e067c24e84a1158200ec09c804b007e00840798577013218bc62d85b512f2067c50f84a1158200ec08189c501b6050446780e70fd603041b340db807e033a01dc01f0076) (ReplayFast.packedGroup 6 0x287c01e84b50e2a14e201ac1ad01ee15fc0f282b9006a0d0c031819d008d00d60d680f70afe079415c86d71056078c074804700c5000e07b857f03ca18bc15c88650c5600d40d6806f0686018c02380030131011e37e857f0c5e04b4353860f016210ec03280f1092e011c08440638d6a1b341e58163008e10a4150803d013616ec031406f8816033430d844105360dea01ac62f07a616ac2f18131007a21641a1803480cb0fac379829b019a1cfa026c7b304e20bec3ba81ad033a06e4026404f85fe003e005800f102e1f7c41088a9065223f40328b8e801f013c007800b12f60af2027c7e90016118c12287ea801f002c012804f001e044c0b3880b0182233c34f844b00dd059e436806502c3118c037406b80d6033414880c70eba08bc12141138226091418289cd08c6200a089c2710226052e07f805d00a702741ef805282430a0439f411385be03b607c811f02a20e1a007c0f70fd21fcc3d2862f001e1f7419d89510182078c467869f02621fac57680e90402135c090400f801e1fa2027c02500160bec03b804f017f03b4436404f84e2013c15c80bf01fe043450a87a6817f070c0d8404f84e21b14032804f00ba03fc1b0404f84e21dd44328b6d066a01361b5850b00a6044c25c84bf0ad20c42007c46300ca1faa005c025009e013400587df001e0efc410400f90421f7c0ee81d3001e23f43fb8635050e1952007c7df00fa082c00788168017009402681fb0b82012c005814b017e0ae406b89a31015035e0a285bd010e035644e880080170094026804b009e07ec00580bf057221e40c340bf8fe6196404b400b804a012c2e0807d04160aac13280d5045a0d3c32480f9023e019c0de800b047a12e406b404d809e00940268817017e09bc0b087df010e20820b0c161104227243ef4161902e20843ef800f8722003a05fc04d102e013c0ee802510420be43ef83910572021c16d826511fa003c0b3820b03e21aa2007c05d054a044c00782e104b6093a026c04f017e069c0b0804d02da061e444880a82db25ec026c2f703ba074c1558265009a061a0b0c7f30fba196417b81dd042a0aac1328225009a0584063816c834f02fc02781dd004a01dc0d3869b10160cec0e98b6d10ee18ac06141a7857209c43178879067208b447f88c482a711e43b340bf804a013c0a981bf034e25ec15c80bf03ba031c06682db12061d7412385df061907161a3840c834f054c0ee87e90fe61f8c2de8579143e1284256865d034e0e9c06380cd0e8604440f781610389069e3f4862f05ee0774224862b034e04f41a187cd0cea12ec0f484cf0bbe28a41868742837f0094027815300ee25ec463886c83730cd41ef882b0ce6024c0f582c8834f2d5c34883410975054e13882ab045a03e408f8151044a054c15d404f804a013c0d387df17f60eb40ee81fb03a606e40df8423004106fe02b822106320b4c0fe890683731f7c15c81b9044e0b6a0dcc817044228ac0bcc53703a608ec1d2817908ad069e012804f00fa082c1d681b9009602ec2de886b0c6102ee2e082ab0176121c324404f809e1f7c40b81d310420ae443c8463103207f4176824a809f009413881cd009e06fc0d341cd84e2077417b805701720334483811114e106fe0ee81b1075a07ec010897b067106c60e988010eea0cec5b688650c560e943af41a78fba1fa4231808b81821faa027c025075a069c027808b0b4e0eb40fd83ef0041022e0278025075a069c0d881371279013e01283ad034e06c40fd80210b7a0fbc0128271009e06942a882f700ae07e43c680b901161d0c0888126809f18bc0e6804f127906c6436897b0fd1069e13881fb04960aac07c811f00420544112815380ba0e1a0a8c4b90089045e0e181d3037e0454163810b0b5a097408c40fb8a6e074c26f834b0d1a111460581b080db04dc055406583a6070c0df811503620a6c0f98530804f07bc1bb822903a1009664c80650a6e074c012802700660a642b7821d00e61994333820917ee169c03681250886123403483e301a211d4212406d841a14440808a9f07922132013c02500ca01b40a88473045214dc0e9886d13d220045b384df06960c4c4558625088a08bc119802680db045c012806502a211cc11481c30a6e074c43687b300da16f443e80fb10022d9c2ef84df06960454222406d840a0b5c22d8229038614dc0e981d90156067c07c83870a12110c39f806d0b4201a42468bc8822f0874012408d85e204a40ac82cf02a60dda012c065004a0a6429b83c10572045c0d3856f053200cc1048bf70cce199404685110b4e0acc1538a9e834f0c9c15c8473034d08360ef81c300660824333851109a6005c1564117822e054623980dc822f0a640e981fd10c615bc01981dd039201f429b82090cce0234288834b0566054408b84d3002e07141bb820d0309075e2ef825883ab00cc5fb80330412199c2888a66804b009413b409181b6039a012c47301ba00943d980650782274c42581d30386119c60f886502e206fc08a872d098a08842d184eb03660242012c473004906e60fd802080fb14dc2d181d4804b21b43f4806505160ae443c82b90a6e092c2d380f9023e0e1c28484e900fa20f42bc842714ba17f440085df0696009203ec1b11486075a032cc9900ca01f410e81bb183e0bcc064817d053a03440ac84670e76)) (q (ReplayFast.packedGroup 6 0x19601980f50305018e3ee80130f4a0cdc16088e50a6e00cc02d83350c920ba4173809301c207843f5828f09aa0b52030c0250006002c00988e50a6e070c0ef805500b619241a68181086201840fa88150326071c15484b708a1018602d88e50a6e00cc0e9828f0aaa0b542b987c6808315ec020405591ca00cc1a58c2b041204ec2164013804e0a6447285370066074c0ee807d039220ec009805b069e19243e680550322047416a84b70ccd01560fe807100aa17d202dc8e50a6e00cc2f6839d076a0b52009c8e500660d2c099837080170094001801300161f7c02d8b750f51016e40b81dd00b6018400d864f08f2131c34d40618222050202dc2b910c6013c4d187f6809f074c0fe81df03ba00cc2608135185619a453185d9023624141f18315022208d433d83570c2a0e22005c0250006004c02d804f004e01840318065064222a43d287e30046002a031c6950066284c6158bf700d1013e327804f0d3605fc00981c303be0914013869500c2018c03282c1067618ec190895115b61a7c18181e10bbe133c10f85570a0609e425b84d280c71a5461582090855013e027892480c31fa415f87b280b7009400180270d2a004c01981d303ba072402d817f000e0bdc0308191004e0194190806911520cec34a8033025e13540314069823a12dc21a406580361f72031c3a703460412030c1d303fa015c02fc0b901b1016e012800300522494014804f8026009c00d802b0fba28fc045402b8d2a284c61584b7025d009e34a80330d81004e0e981db00c200243ef88a912060c740cc82370fee071c075870b05c21332004c69504a1000e001800910422b5c016877e8013000c01280090026009c40b802b09622fe401280030012004c013802b102e14dc0e9804f11861fda027c4df0596189406880c906f6020420a402b8006033c00940278b82182c0398309019d004e0138003004a00240158817009e12c45fc8013102d013e01280030012009c01582fd02b217ca015c5c100e600ac2588bf90b8201cc009c8c70452013c009807e8057170403988c70b8201cc114802b0b7a045c43e8b6701f6200c23287688057070c13885c10a6e074c02782cd0056085c28483b5097218a4290404f815603e40e181d303b204640cf82290a6e0ab41bb84d30a12110a013c00303a6077406f8119009e0bd40ff80c9004d013e01280030012013c40b816503ba074c06f81190802118c40c805b14c60b44463405b902e14dc284843f00d205e4463404f82ca07740e980df023210042e082f1013e0a0c5d1805b08a5002600180250012208405f802d85e60564630400b8676028402f83810b7e06da004c0030c5e002c0048817096200b40a48817096207644618a1f0fee169c0598267045e28ea016c8170962301c0274009804a000c004800b049a00b402781d905e625fc06480d102b2230c473404f8962287c2d380ab118d00b63d982050eea00b4400833b064a28fc2778951012a04c440783d503c604aa016c2050eea0b5c22d81d912fa0d7c49281d9040a08a40e3807f01f21bcc05e400b8012000c012800b005a042c2f9402d804a000c004800b019e2b9a005c00b005a070c06788c6805b002c02785bd00c615ec14e8a1f093a10242ef802d0332042c087820303c2155c0658378805b09c40e980f302321004229802d019e0432016c1d301e609c4016406380c6032c0c54063809e16f413881d301e6046420084530b26287c3d3849d005b0b2c4ec802d0319013e13881d303b2067c07981190b4e10040678063143e1274086804f00da0632031c62f18662a7c3b187a70906287c25680ae809f0544231885680171ecc10287750016070c492402181a62d9a005c57b040a1dd40e9800b053a10242ef8489022a2492005c817040a09c40e981d901e6169c0768a1f093a0432004c0030012037c0e981dd0232023441040098006002406f81d303ba04640b285a717be023440b40098006037c0e981dd0232023406f81dd03a6063440b85f308c61cd440c4003804a000c004804f00420c5c3de8853062e22a429b8b9b063a1704405800b0b460aca027c00900060094010831710da092418b82b90f7a065418b886d009e04dc0b0404f858e058201ec84b0f65008601e886d049207ec1d68020807b002418b80028013000c01287f300121f7c2e085370fd212c446187dd09be0d2c5fc80a7001720ec157400980061fa43f9800906ce1fa42588a1f0b4e0b1c49e400980061fcc3f484b1180e1f7c3f484b10012287c2d3822c801300740a94003804a000c01e800b0012070c0e9831b009e07dc454404f9456205a005c03d0006002c172804e80b719241ce4053810e0eda027c02504e2170429b82af001e011c25c84bf05b203fc1c3400f83a616b4278811f001d011e13885c1008d00f6001800b0fe600f43ef404d844203340638742807b1e9401285c1007a16f42bd887d056e1f7201ec02504e2170429b82af007a011e28182710b82139c0d9850b0c9201ea01ec1d3097212fc11280ad14ce16b4007c54d051d000e00780030013249c40b40038016013c172800b004a003c0278003049209c407f805d013a142c4e680530f4e0434004803508c6248a01ac4e501de016c15a4003809e0094007800b10da1ecc41e862f0afe0c140268003006a0f4c1e685ab0262) (ReplayFast.packedGroup 6 0x1449288c70ee9004e005801f002600743f9401f8006002c3d280090fe618bc03b817f0fe20cd428a401d800616f4317868f01062a6450f8297053e051c2428411188d00560b8814b0f65004600182ab04ca0bdc0b885150c92014403382130bee06f2006c0110005002e23980dd000b002c1d6800d000a002434a817f00ca005404482f301a207040a680c904120dd40ac837b02de1a140548648802b001400580270012006c002801d002a010200ec00b000a009c004801b002700ac00b87dc800b0034002847304090016006800b000a004c14c801b0781004e0018567053215bc01981b503aa199c1048bf70a2221c454f40058026002c2398004802700742398012801b002c0198c1f004e1a5403280890cca0824111800d00fd00560058695006608ec09d83d10c91004e00181890f6500462f280030ace010a005c01500260044436800b0b6500560098011005a000c00980110bca007c330401395b200460128013002a00a430585bd002217040aa8072802b009400980030c5e0bcc00a818902f9005600886890039004e0128013000600a42e0817f0022007c00a84b1062e2fe43d2802300020ac41a585df10660dc42e981570a15007e001802902fe004405b82f7003d002e01485c102fe004411d84e30a06117c0058a34802700940098010803f015c00f805e8027093400e8003062e004a012c025007e00a42e08073002212c40148bf9039e1374561403f804a004401ec0030bca093401e88c308f219b40428768807b000c2f28001002e1ecc1368800805300f40148512807b307c01e803e808b0bcc0688b67045500fe0088029007d01063f584630fd100fe18b818e805309dc60f8029007b0bcc064815901a21c7a014c011005211241d68369007600f419583c0807b000c2b689e90956195c4af86070006079c4c782eb0a9608e40a183a1068a1bbc37f4029802212ac5fc801c804b004418b8076802706243d240118026033c01287f300520af401287f30022004c13880b705ee015c06680b90572241c08882188053000c0088013003a1ef401e86610bbe000c2e082710072291c4058335005201aa01ec003002600740c487bc804b00440098025007a274c020803f004a17040fd80230696137c09d893c80830094001829d0d1d00fe0208024807b0044009802503f609c401d803d007e03fc0a58046807f0134011403d800600ec2e080010bbe1fa401c8a4710020cd403a80298092174a012c029004a00f432c8087012d00f60128271000617942de856712f62ed4108893280530684012c00304e200743d287b3029603fc3d38baf008d004e008801315b2000c012856d005216f414e86590bfe177c2f285c100e611e43b482b309c6106a014c0250052032c0ec803b09ba011c25f84b90006000401c85df13aa047c27880eb050208c41bb403b8312000a012c03d0f7a00941d685bd007a1d8c3d9887d0f4e0b2c01d85c106960a2411d84650f6900ee00185bd0ace0112012c02515bd005e5d7800280272b6400880130076274c0088017002500ee00181fb05f606240914017800607ec17d80230312095a009c011007e21ac138801702960ce400940178f66000c1388567017618bc2f28bb50ce2051c00b85a7109d005e01d82650556098418285690972005a01fc00300221e943f4803f075a159c2de8631009601163178bb50bca1a3c57685fd06820d0c14f85ae807f000c3d2827101760aac1328bb50bca159c19a834106760d0c3ee82a30b4e069409380b5005e1d0a008cc1f019e307c239886d007e0044020c1fb078500460b885bd0f6600440a280d48023000c2b385bd0f6602dc17b8057038a086c14987cd027a004201fc003003a1ecc2b687e9148e204c0008039031209ec0a1880104421a5c049896f03da169c31082d3024100f605b80df011a04a431081188053032c07280d306f9009605b808d05e204fa008c0110005005e01d86f3004a184c3108029002d00ee13280b701f20242014c11b008a0c54051803e804b099405b819f023203cc06d8045070d008e00187a500721f7200bc6190c42038c1f44015807a1fa2009c0ff021a05ca007c1030396039a005c5c10a120ed43a8852080070094001800b001e004c00a8537002e2394162828f0a9e008a00bc8e500ca1ea400b8a62804716b413a8c0b04f1005e2bd88e5006612dc1da866303ae17ba00ac0250006002c009800f102e249c122860080270094001800b001e00cc0e9825301be05940c280f5023a004c29b88e500fa005411f801700460ddc114800d096e0ed42f688a5124200ea011c0330886088a00bc0df03a60b340cb4015859630ac25b82a880270094001800b001e07740e98c050052004c3fb80c3147e18ac40c401382ca0b0c06f81dd04a6074c2ec818d045201fc027400f8d2a08740dd808900ca08242698017001e14dc15681c30869003e044869500ca08240068015002e05bc2a2400b804a000c00580130082003c472803300461b02007c8e50a6e00cc0ed800f0cc612dc1f8404191ca019429b803300fa010402d83551242139c2f785ad05aa12dc281404191ca0904129802380361f7a009c0250006002c0308055004e0a6400d88e500ca016c3248093066a004c08080270532193c3f487a50fc61f7414e82c10082008c34d819b00c5))) (q (q (ReplayFast.packedGroup 5 0x2e00087f6801300043d4400780021804000801b002a002c3d487df000e214c008800300660024472823b09c61a0c51483b10b4a097c0b5817b033e00641dd858c8013000400440078022130400e80030066159c2f280068017000400a800f00361f7c000800d0015007627181a8802f118c009400f803600540ed8033001e2394332400f8026000c000826503b600cc2318477103220440628017016e003c19a87f702ee00bc142401b80021f7c454800103ee004200ac4730027000440b401180020e2a005c8e504d5002601d87a8800f0964334400590420006000800b003a002400181fb0b82001c0bf82dd05e6001406481590b1a0744087803911cd0026003801d05e605f40008011003a001c179817d01be033c0048013002a00cc3338bf704fa049200ac00504fd004e004801d000e00042b7802c8013007400382f302fa033c13684ab0036051450240018006179400080090006001c179817d01be03dc5d7844e8013000c00480070312004c00b801500661a5403280890cca082454f826d027100560018189000e1ef413680171015004e001818908ce11ec0018007000a0ea43d6883f02b604a2004c00303120054009817f001218bc1268003000e0bcc0be826d003e020a00ac009007a001a004c013001209c400380150cb205a40108128802b000c00a8bb5003f001c19a833b0f4e0bc4270401580b2001a004c00500121eb2009c03b0c5e001c00a82f3002612ac5fc801b800e01144618204802b18bc0038079002612ac5fc862f000e193c03c801303b208ac1038621059e01fc039803102bd004e00380cb02b2062c17180d30c4229ac1bb815e8013001c00282f111ea032c58640078006002c00e817f000e170400283a90012004c2c68015003608ec27184571732117c30f861b087e0fa40c885990d05006e002801f0532006c013401f908e11ac43b401580061f8c3f987a5006600042ef8683003d004e00580070023029400e40098016007400380090022014c001801100260cd41a58a4702e5004e00883170006159c0bf85c100f60a4c28584e70ba6177c0008603002a107c0ba850480230044009834b01ad004e00182f70ace004a008c317002100262e080050fc60024011834b09be04ec00fc46b0fd500262e082f70012041c00182f7000a1f8c2b5801382fe0572004c2f70b820aac132820f0fba0b0417b817f0b82053a003c0030312001c002846b08c620f2003c0030016004c00e817f00121ed45d78803006e25ec43b8695000d00260068003001205fc00f87bd0a2a0cd4062401f82fe001400f87b300ba027401a850a803f000c0478514803b) (ReplayFast.packedGroup 2 0x6400f80130b4e007407c811f002e003c50f84e909c61ab200cc1d9059600841dc822f003206ba013c01b000d009600681ce8047001c008c0cf00210006000826a800700e400140218022000451d401f81a2004200ec0010355006e0008c050021006643d8002802703f4008400f80022062006c4b10025)) (q (ReplayFast.packedGroup 1 0x1c00d80088007000c0038005002200345fc4003801e009c00480030015003e003800f03b6009c00c400f804e008c00381d9000a0034012800b12fa) (ReplayFast.packedGroup 0 0x28003007600544728000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482209 : (runProg 6 (evenMask 217) (s2482209,get4 s2482209 0) p2482209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h3 h27 h28 h32 h33 h44 h56 h58 h60 h64 h74 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482209 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4056 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,Z982,(R u101 Z1937 101),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1163 71),(R u60 (R u44 Z2243 44) 60),Z3257⟩,⟨(R u74 Z586 74),Z1449,(R Z2483 u108 108),Z3661⟩,⟨Z804,Z1723,Z2676,Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4077 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,(R u56 Z2023 56),(R u121 Z2943 121)⟩,⟨(R u71 Z363 71),(R u56 Z1201 56),Z2335,Z3319⟩,⟨(R Z647 u69 69),Z1508,(R u121 Z2529 121),Z3755⟩,⟨Z869,(R (R Z1787 u3 3) u33 33),(R u101 Z2740 101),Z3979⟩⟩,⟨⟨⟨Z155,Z4107,Z155,Z155⟩,(R Z1075 u69 69),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨(R u65 Z424 65),(R u57 (R u27 Z1248 27) 57),Z2371,Z3424⟩,⟨(R u7 Z720 7),(R u27 Z1571 27),(R Z2592 u122 122),Z3900⟩,⟨Z892,(R Z1866 u108 108),Z2770,Z3999⟩⟩,⟨⟨⟨Z264,Z4130,Z264,Z264⟩,(R Z1124 u94 94),Z2222,Z3198⟩,⟨(R u27 Z499 27),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2412,Z3545⟩,⟨Z759,Z1641,(R u56 Z2648 56),Z3939⟩,⟨Z917,(R u101 Z1896 101),(R u56 Z2807 56),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z328 71),Z4161,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1171 71),(R u37 Z2291 37),Z3261⟩,⟨Z605,(R Z1473 u157 157),(R Z2487 u108 108),Z3668⟩,⟨(R u1 Z821 1),Z1728,(R (R Z2694 u120 120) u124 124),Z3964⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4084,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1050,(R u56 Z2030 56),(R u121 Z3037 121)⟩,⟨(R u71 Z368 71),Z1213,Z2343,Z3324⟩,⟨Z668,Z1518,Z2551,Z3773⟩,⟨Z876,Z1814,(R u56 Z2754 56),(R Z3984 u32 32)⟩⟩,⟨⟨⟨Z161,Z4113,Z161,Z161⟩,(R Z1098 u150 150),Z2170,(R u121 Z3144 121)⟩,⟨(R u74 Z469 74),(R u57 Z1254 57),(R Z2378 u106 106),Z3443⟩,⟨(R Z728 u143 143),Z1582,(R (R Z2616 u59 59) u179 179),(R Z3910 u32 32)⟩,⟨Z899,(R Z1870 u108 108),Z2786,Z4005⟩⟩,⟨⟨⟨Z289,(R Z4134 u106 106),Z289,Z289⟩,(R Z1128 u94 94),(R u44 Z2230 44),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u27 Z512 27),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2420,Z3604⟩,⟨Z790,Z1652,(R u56 Z2654 56),Z3944⟩,⟨(R u27 Z935 27),(R u101 (R Z1904 u69 69) 101),(R u56 Z2815 56),(R Z4025 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4067 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1016,(R u37 (R u7 Z1971 7) 37),(R u121 Z2935 121)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1177,(R u101 Z2311 101),Z3294⟩,⟨Z626,(R Z1494 u94 94),(R u57 Z2497 57),Z3692⟩,⟨(R u65 Z849 65),(R Z1735 u33 33),Z2700,Z3969⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4092,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1056,Z2055,(R u57 Z3110 57)⟩,⟨Z387,Z1225,Z2348,Z3353⟩,⟨(R u74 Z683 74),(R Z1522 u32 32),(R (R Z2565 u58 58) u178 178),Z3821⟩,⟨Z880,(R u44 Z1827 44),Z2760,Z3989⟩⟩,⟨⟨⟨Z184,Z4117,Z184,Z184⟩,Z1106,Z2185,Z3178⟩,⟨(R u74 Z480 74),(R u121 Z1279 121),Z2385,Z3496⟩,⟨(R u71 Z740 71),Z1594,Z2640,Z3920⟩,⟨Z904,(R u37 Z1880 37),Z2798,Z4009⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4140,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1139 7),(R u44 Z2234 44),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z540 u91 91),Z1431,Z2434,Z3613⟩,⟨Z796,(R Z1656 u94 94),(R u60 (R u56 Z2658 56) 60),Z3949⟩,⟨Z950,(R u37 Z1908 37),Z2847,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4071 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1020,(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121)⟩,⟨(R u7 Z344 7),(R u56 Z1189 56),(R u101 Z2322 101),(R (R Z3312 u120 120) u124 124)⟩,⟨Z632,(R Z1498 u94 94),(R u121 Z2516 121),Z3746⟩,⟨Z864,Z1754,(R u101 Z2729 101),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1067,(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u57 (R u27 Z1239 27) 57),Z2359,Z3384⟩,⟨(R u74 Z696 74),(R u27 Z1565 27),(R Z2588 u122 122),Z3866⟩,⟨Z884,Z1851,(R u56 Z2766 56),Z3993⟩⟩,⟨⟨⟨Z189,Z4122,Z189,Z189⟩,Z1115,(R Z2218 u108 108),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R u74 Z491 74) u106 106),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2398,Z3519⟩,⟨(R u71 Z748 71),(R Z1605 u91 91),Z2644,Z3928⟩,⟨Z908,(R u101 Z1890 101),(R Z2802 u120 120),Z4015⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4147,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1148 7),(R u60 (R u44 Z2239 44) 60),(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R (R Z1443 u91 91) u124 124),Z2465,Z3639⟩,⟨Z800,(R u101 (R u65 Z1698 65) 101),(R u60 (R u56 Z2664 56) 60),Z3953⟩,⟨(R Z969 u91 91),(R u101 Z1932 101),(R Z2856 u120 120),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4057,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1938 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z321 71),Z4156,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1165 71),Z2276,Z3258⟩,⟨(R Z597 u108 108),(R Z1469 u157 157),(R Z2484 u108 108),Z3663⟩,⟨Z811,Z1724,Z2677,Z3960⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R Z4078 u32 32),(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z1028,(R u56 Z2025 56),(R u121 Z2944 121)⟩,⟨(R u71 Z364 71),(R Z1203 u32 32),Z2336,Z3320⟩,⟨(R Z651 u69 69),Z1509,(R u121 Z2532 121),Z3756⟩,⟨Z871,(R (R Z1791 u3 3) u33 33),(R u101 Z2742 101),Z3980⟩⟩,⟨⟨⟨Z157,Z4108,Z157,Z157⟩,Z1076,(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨(R u65 Z430 65),(R u57 (R u27 Z1250 27) 57),Z2375,Z3425⟩,⟨(R u7 Z722 7),(R u27 Z1572 27),(R Z2593 u122 122),Z3902⟩,⟨Z894,Z1867,Z2771,Z4001⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4131,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1125,(R u60 (R u44 Z2226 44) 60),(R Z3205 u122 122)⟩,⟨(R u27 Z503 27),(R (R Z1336 u94 94) u122 122),Z2414,Z3601⟩,⟨(R Z781 u32 32),Z1649,(R u60 Z2649 60),Z3940⟩,⟨(R u27 Z919 27),(R u101 Z1898 101),(R u56 Z2808 56),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,Z997,Z1957,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z330 71),Z4167,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1172 71),(R u101 Z2304 101),Z3262⟩,⟨Z609,Z1487,Z2488,Z3670⟩,⟨(R u1 Z823 1),Z1729,(R (R Z2695 u120 120) u124 124),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4086 u106 106),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1051,(R u56 Z2031 56),(R u121 Z3039 121)⟩,⟨(R u71 Z369 71),Z1219,Z2345,Z3327⟩,⟨(R u74 Z679 74),Z1519,Z2560,Z3774⟩,⟨Z877,Z1817,(R u56 Z2755 56),Z3986⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4114 u106 106),(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z1102 u150 150),(R u44 Z2177 44),(R u121 Z3149 121)⟩,⟨(R u74 Z472 74),(R u121 Z1268 121),(R Z2380 u106 106),Z3449⟩,⟨(R u71 Z733 71),Z1583,(R (R Z2618 u59 59) u179 179),Z3914⟩,⟨Z901,(R u37 Z1873 37),Z2788,Z4006⟩⟩,⟨⟨⟨Z290,(R Z4135 u106 106),Z290,Z290⟩,Z1129,(R u60 (R u44 Z2231 44) 60),(R (R Z3210 u94 94) u122 122)⟩,⟨(R Z515 u3 3),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2427,Z3609⟩,⟨Z791,(R Z1653 u94 94),(R u60 Z2655 60),(R Z3945 u32 32)⟩,⟨(R Z940 u3 3),Z1905,Z2817,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4068 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1017,(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121)⟩,⟨Z334,Z1182,(R u101 Z2316 101),Z3300⟩,⟨Z628,(R Z1495 u94 94),(R u57 Z2499 57),Z3696⟩,⟨(R u65 Z851 65),(R Z1737 u33 33),(R u37 Z2710 37),Z3970⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4094,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1058,(R Z2060 u120 120),(R u57 Z3111 57)⟩,⟨(R u1 Z398 1),(R Z1231 u120 120),Z2349,Z3359⟩,⟨(R u74 Z685 74),(R Z1524 u32 32),(R (R Z2567 u58 58) u178 178),Z3823⟩,⟨Z881,Z1831,Z2762,(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z185,Z4119,Z185,Z185⟩,Z1108,Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u74 Z483 74),(R u121 Z1280 121),Z2388,Z3500⟩,⟨(R u71 Z742 71),Z1595,Z2641,(R Z3922 u106 106)⟩,⟨Z905,(R u37 Z1885 37),Z2799,Z4010⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4141,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1141 7),(R u60 (R u44 Z2235 44) 60),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z543 u91 91),Z1432,Z2435,Z3632⟩,⟨Z797,Z1657,(R u56 Z2659 56),Z3950⟩,⟨Z956,(R u37 Z1910 37),Z2850,Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4072 u32 32),Z35,Z35⟩,Z1021,(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121)⟩,⟨(R Z360 u136 136),Z1194,Z2325,(R Z3313 u124 124)⟩,⟨Z635,Z1505,(R u121 Z2519 121),Z3752⟩,⟨Z865,(R Z1760 u106 106),(R u101 Z2732 101),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1070 u69 69),(R u57 Z2083 57),(R u57 Z3118 57)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u57 Z1242 57),Z2365,Z3385⟩,⟨(R Z702 u94 94),(R u27 Z1566 27),(R Z2589 u122 122),Z3868⟩,⟨Z885,Z1856,(R u56 Z2767 56),Z3994⟩⟩,⟨⟨⟨Z190,Z4123,Z190,Z190⟩,Z1118,(R Z2219 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z493,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2404,Z3521⟩,⟨(R u71 Z749 71),Z1637,Z2645,Z3930⟩,⟨Z909,(R u101 Z1891 101),(R Z2803 u120 120),Z4016⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4148,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1149 7),(R u60 (R u44 Z2240 44) 60),Z3246⟩,⟨(R u74 Z573 74),(R (R Z1444 u91 91) u124 124),Z2469,Z3644⟩,⟨Z801,(R u101 (R u65 Z1703 65) 101),(R u60 (R u56 Z2665 56) 60),Z3954⟩,⟨Z970,(R u101 Z1933 101),(R u56 Z2863 56),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4058,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1939 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z322 71),Z4157,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1167 71),(R u37 Z2278 37),Z3259⟩,⟨Z599,(R Z1470 u157 157),Z2485,Z3665⟩,⟨(R u1 Z814 1),Z1726,Z2683,Z3961⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4080,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1044 u5 5),(R u56 Z2027 56),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z365 71),Z1209,Z2339,Z3321⟩,⟨Z652,Z1510,Z2541,Z3757⟩,⟨Z873,Z1799,Z2748,Z3981⟩⟩,⟨⟨⟨Z158,Z4109,Z158,Z158⟩,Z1087,(R Z2112 u106 106),(R u121 Z3142 121)⟩,⟨(R u65 Z431 65),(R u57 (R u27 Z1251 27) 57),(R Z2376 u106 106),Z3427⟩,⟨(R u7 Z723 7),(R Z1577 u32 32),Z2594,Z3904⟩,⟨Z895,(R Z1868 u108 108),Z2773,(R Z4002 u32 32)⟩⟩,⟨⟨⟨Z285,(R Z4132 u106 106),Z285,Z285⟩,(R Z1126 u94 94),(R u44 Z2227 44),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u27 Z505 27),(R u27 Z1358 27),Z2415,Z3602⟩,⟨Z787,Z1650,Z2651,Z3941⟩,⟨(R u27 Z922 27),(R u101 Z1899 101),(R u56 Z2811 56),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,Z1958,(R u57 Z2927 57)⟩,⟨(R u71 Z331 71),(R u71 Z1174 71),(R u101 Z2307 101),Z3263⟩,⟨Z611,Z1490,(R u57 Z2490 57),Z3689⟩,⟨(R u65 Z840 65),Z1732,(R (R Z2698 u120 120) u124 124),Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1053,Z2033,Z3105⟩,⟨(R u71 Z370 71),Z1220,Z2346,Z3328⟩,⟨Z680,Z1520,(R (R Z2562 u58 58) u178 178),Z3818⟩,⟨Z878,Z1818,(R u56 Z2757 56),Z3987⟩⟩,⟨⟨⟨Z181,(R Z4115 u106 106),Z181,Z181⟩,Z1103,(R u44 Z2179 44),(R u121 Z3150 121)⟩,⟨(R u74 Z477 74),(R u121 Z1270 121),(R Z2381 u106 106),Z3471⟩,⟨(R u71 Z736 71),Z1588,(R (R Z2619 u59 59) u179 179),Z3916⟩,⟨Z902,(R u37 Z1876 37),Z2796,Z4007⟩⟩,⟨⟨⟨Z293,(R Z4138 u106 106),Z293,Z293⟩,(R u7 Z1135 7),(R u44 Z2232 44),Z3211⟩,⟨Z523,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2430,Z3610⟩,⟨Z794,(R Z1654 u94 94),(R u60 Z2656 60),Z3947⟩,⟨Z944,(R u37 Z1906 37),Z2832,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4069 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121)⟩,⟨(R u7 Z340 7),Z1183,(R u101 Z2317 101),Z3306⟩,⟨Z629,(R Z1496 u94 94),(R u57 Z2503 57),Z3699⟩,⟨(R u65 Z856 65),Z1750,(R u37 Z2716 37),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1060,(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨(R u1 Z405 1),(R Z1233 u120 120),Z2351,Z3375⟩,⟨Z687,Z1553,Z2580,Z3824⟩,⟨Z882,(R Z1841 u164 164),(R u56 Z2764 56),Z3991⟩⟩,⟨⟨⟨Z186,Z4120,Z186,Z186⟩,Z1109,Z2214,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R u74 Z488 74) u106 106),(R Z1282 u91 91),Z2392,Z3505⟩,⟨(R u71 Z745 71),(R Z1600 u91 91),Z2642,Z3924⟩,⟨Z906,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2800 u120 120),Z4011⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4142,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1145 7),(R u44 Z2236 44),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z545 u91 91),Z1434,Z2463,Z3633⟩,⟨Z798,(R Z1658 u94 94),(R u56 Z2660 56),(R Z3951 u106 106)⟩,⟨(R Z964 u91 91),(R u37 Z1913 37),(R Z2853 u120 120),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4073 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1022,(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121)⟩,⟨(R u71 Z361 71),(R u56 Z1195 56),Z2329,Z3317⟩,⟨Z637,Z1506,(R u121 Z2523 121),Z3753⟩,⟨Z866,(R Z1763 u106 106),(R u101 Z2734 101),Z3975⟩⟩,⟨⟨⟨Z141,(R Z4105 u106 106),Z141,Z141⟩,(R Z1072 u69 69),(R Z2086 u33 33),(R u121 Z3132 121)⟩,⟨(R u74 (R u65 Z421 65) 74),(R u57 Z1244 57),Z2369,Z3386⟩,⟨Z705,Z1568,Z2590,Z3896⟩,⟨Z889,Z1863,(R u56 Z2768 56),Z3997⟩⟩,⟨⟨⟨Z247,Z4128,Z247,Z247⟩,Z1121,(R Z2220 u108 108),Z3187⟩,⟨Z494,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2409,Z3522⟩,⟨(R u71 Z751 71),Z1638,Z2646,Z3936⟩,⟨Z910,(R u101 Z1892 101),(R Z2805 u120 120),Z4018⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4151,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1158 71),(R u44 Z2241 44),Z3253⟩,⟨(R u74 Z575 74),(R (R Z1445 u91 91) u124 124),Z2475,Z3645⟩,⟨Z802,(R u101 (R u65 Z1704 65) 101),(R u56 Z2666 56),Z3955⟩,⟨Z971,(R u101 Z1934 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z327 71),Z4160,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1169 71),(R u37 Z2281 37),Z3260⟩,⟨Z602,(R Z1472 u157 157),(R Z2486 u108 108),Z3666⟩,⟨(R u1 Z817 1),Z1727,Z2689,Z3962⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4083,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1046 u5 5),(R u56 Z2028 56),(R u121 Z3036 121)⟩,⟨(R u71 Z366 71),Z1210,Z2341,Z3322⟩,⟨Z662,Z1517,Z2548,Z3769⟩,⟨Z875,Z1813,Z2753,Z3983⟩⟩,⟨⟨⟨Z160,Z4112,Z160,Z160⟩,Z1094,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u74 Z467 74),(R u57 Z1253 57),(R Z2377 u106 106),Z3430⟩,⟨(R u7 Z725 7),Z1581,(R (R Z2615 u59 59) u179 179),Z3908⟩,⟨Z897,(R Z1869 u108 108),Z2784,Z4004⟩⟩,⟨⟨⟨Z287,(R Z4133 u106 106),Z287,Z287⟩,(R Z1127 u94 94),(R u60 (R u44 Z2229 44) 60),(R (R Z3207 u94 94) u122 122)⟩,⟨(R u27 Z509 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2418,Z3603⟩,⟨Z788,Z1651,(R u60 (R u56 Z2652 56) 60),Z3942⟩,⟨(R u27 Z926 27),(R u101 Z1901 101),(R u56 Z2813 56),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4066 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1010,(R u37 (R u7 Z1962 7) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z332 71),(R u71 Z1175 71),(R u101 Z2310 101),Z3293⟩,⟨(R Z621 u5 5),Z1493,(R u57 Z2493 57),Z3691⟩,⟨(R u65 Z843 65),(R Z1734 u33 33),(R (R Z2699 u120 120) u124 124),Z3968⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4090,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1054,Z2048,(R u57 Z3106 57)⟩,⟨Z386,Z1222,Z2347,Z3352⟩,⟨Z682,(R Z1521 u32 32),(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨Z879,Z1825,Z2758,Z3988⟩⟩,⟨⟨⟨Z183,Z4116,Z183,Z183⟩,Z1105,Z2183,Z3158⟩,⟨(R u74 Z478 74),(R u121 Z1271 121),Z2382,Z3491⟩,⟨(R u71 Z739 71),Z1589,Z2630,Z3919⟩,⟨Z903,(R u37 Z1879 37),Z2797,(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4139 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1137 7),(R u60 (R u44 Z2233 44) 60),Z3231⟩,⟨Z526,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2432,Z3612⟩,⟨Z795,(R Z1655 u94 94),Z2657,Z3948⟩,⟨Z947,(R u37 Z1907 37),Z2843,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4070 u32 32) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1019,(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121)⟩,⟨(R u7 Z341 7),(R u56 Z1186 56),(R u101 Z2320 101),(R (R Z3311 u120 120) u124 124)⟩,⟨Z631,(R Z1497 u94 94),(R Z2511 u33 33),Z3743⟩,⟨Z859,Z1751,(R Z2722 u181 181),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1064,(R u57 Z2070 57),(R u57 Z3116 57)⟩,⟨(R (R Z410 u10 10) u137 137),Z1235,Z2358,Z3382⟩,⟨(R u74 Z689 74),(R u27 Z1564 27),Z2586,Z3854⟩,⟨Z883,Z1848,(R u56 Z2765 56),Z3992⟩⟩,⟨⟨⟨Z187,Z4121,Z187,Z187⟩,Z1112,(R Z2217 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R u74 Z490 74) u106 106),Z1288,Z2394,Z3506⟩,⟨(R u71 Z746 71),(R Z1604 u91 91),Z2643,Z3926⟩,⟨Z907,(R u101 Z1889 101),(R Z2801 u120 120),Z4012⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4145,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1146 7),(R u60 (R u44 Z2237 44) 60),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z546,Z1437,Z2464,Z3635⟩,⟨Z799,(R u101 (R u65 Z1692 65) 101),(R u60 Z2662 60),Z3952⟩,⟨(R Z968 u91 91),(R Z1931 u166 166),(R Z2855 u120 120),(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4074 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,Z2011,(R u121 Z2942 121)⟩,⟨(R u71 Z362 71),(R u56 Z1198 56),Z2332,Z3318⟩,⟨Z644,Z1507,(R u121 Z2525 121),Z3754⟩,⟨Z868,Z1765,(R u101 Z2736 101),Z3978⟩⟩,⟨⟨⟨Z153,Z4106,Z153,Z153⟩,(R Z1073 u69 69),(R u121 Z2102 121),(R u121 Z3136 121)⟩,⟨(R u74 (R u65 Z422 65) 74),(R u57 Z1245 57),Z2370,Z3390⟩,⟨(R u7 Z716 7),Z1569,(R Z2591 u122 122),Z3898⟩,⟨Z891,(R Z1865 u108 108),(R u56 Z2769 56),Z3998⟩⟩,⟨⟨⟨Z261,Z4129,Z261,Z261⟩,(R Z1123 u94 94),(R Z2221 u108 108),Z3192⟩,⟨(R u27 Z496 27),(R (R (R Z1313 u10 10) u58 58) u154 154),Z2411,Z3525⟩,⟨Z754,Z1639,Z2647,Z3938⟩,⟨Z913,(R u101 Z1895 101),Z2806,(R Z4019 u32 32)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4152,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1161 71),(R u60 (R u44 Z2242 44) 60),Z3256⟩,⟨Z580,Z1447,(R Z2482 u108 108),Z3651⟩,⟨Z803,Z1712,(R u60 Z2667 60),Z3958⟩,⟨Z973,(R u101 Z1936 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482209 ok2482209)
