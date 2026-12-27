import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116559775957036) (lf 155653) (lf 155653)) (lf 8560118009301034107016) (lf 136904298930329) (lf 2056315)) (node (lf 11879587985) (lf 105015777091751) (lf 53332555735073) (lf 3227927)) (node (lf 10404224882845128286226) (lf 125908377215173) (lf 66527500755017) (lf 3490121)) (node (lf 15235080355) (lf 5436416017) (lf 7449976881) (lf 3252619))) (node (node (node (lf 1613957) (lf 109963377180726) (lf 1613957) (lf 1613957)) (lf 130303739125925) (lf 53332555817045) (lf 141304224768221)) (node (lf 14295474329) (lf 138001528610971) (lf 7181475939) (lf 3178789)) (node (lf 2214846487) (lf 14362935495) (lf 136904835915977) (lf 3424599)) (node (lf 95119098552453) (lf 14295916691) (lf 811091) (lf 3539325))) (node (node (node (lf 110512261111941) (lf 125357748158536) (lf 110512261111941) (lf 110512261111941)) (lf 12819226795) (lf 123709890977949) (lf 1720439936224313406)) (node (lf 47832447049751) (lf 4228309023) (lf 13134550210374361710628) (lf 3260715)) (node (lf 1318945) (lf 8560262142083443769540) (lf 16846282987) (lf 3490145)) (node (lf 100616656707747) (lf 52232641372183) (lf 974951) (lf 125354526933016))) (node (node (node (lf 148437157003280) (lf 126458870415456) (lf 148437157003280) (lf 148437157003280)) (lf 3288670225) (lf 53332690034775) (lf 3449251)) (node (lf 153933775577110) (lf 516129) (lf 131407277777095) (lf 3440961)) (node (lf 123705863954585) (lf 7315628109) (lf 139104127590573) (lf 3391851)) (node (lf 57727112224777) (lf 136903762043093) (lf 206716307161192) (lf 138548935098396)))) (node (node (node (node (lf 1204357) (lf 126455380754476) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 1794139) (lf 1007723)) (node (lf 1204243) (lf 1107989974287311014) (lf 1585320401457250336) (lf 3408153)) (node (lf 120409073885339) (lf 125907840311429) (lf 7047258185) (lf 3244363)) (node (lf 24741763391523) (lf 123709085556881) (lf 1657385143260479568) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 125356540198966) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693907620) (lf 51133398294557) (lf 140754468946140)) (node (lf 116558702772370) (lf 137451504222362) (lf 15772459235) (lf 3326245)) (node (lf 6375596059) (lf 44535120453701) (lf 136904835899561) (lf 3391835)) (node (lf 1026915284114751620) (lf 981902380739747986) (lf 2056439) (lf 3441023))) (node (node (node (lf 110512261243017) (lf 117661971955796) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 139103322218709) (lf 17249009888)) (node (lf 100615582834835) (lf 34638576148527) (lf 130307766132901) (lf 3408183)) (node (lf 6509830175) (lf 8560262142083443753096) (lf 1941613) (lf 3391845)) (node (lf 127005875314855) (lf 12618104422856248573974) (lf 7986798647) (lf 92369446043676))) (node (node (node (lf 11678236816) (lf 138553766936676) (lf 11678236816) (lf 11678236816)) (lf 97318457409680) (lf 6510338079) (lf 3383707)) (node (lf 10805780631) (lf 46734412161093) (lf 8781695141208057757862) (lf 3547567)) (node (lf 123705863905425) (lf 14832738501) (lf 1957999) (lf 3285391)) (node (lf 10920940892388331929608) (lf 123709622509721) (lf 141303956299961) (lf 102265856147496)))) (node (node (node (node (lf 1089541) (lf 1736788) (lf 1089541) (lf 1089541)) (lf 102816082649251) (lf 14832853203) (lf 16980599003)) (node (lf 1728659) (lf 101717107875993) (lf 141302345474257) (lf 3522841)) (node (lf 1286173) (lf 1026937276696404100) (lf 57731139051561) (lf 3211601)) (node (lf 55528088969221) (lf 1728595) (lf 1657384043480219696) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 109963645616186) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 68725987057741) (lf 7986864223)) (node (lf 1237015) (lf 1024059) (lf 15772442787) (lf 3326247)) (node (lf 10805829783) (lf 12101532530700077023240) (lf 1117020815994978472) (lf 3211615)) (node (lf 30239724216359) (lf 186922681647172) (lf 2056403) (lf 85772107743256))) (node (node (node (lf 15944059559941) (lf 136353669906516) (lf 15944059559941) (lf 15944059559941)) (lf 3288719401) (lf 139103322218653) (lf 3227907)) (node (lf 118209782145171) (lf 4228341791) (lf 1062975421309026468) (lf 3522871)) (node (lf 53328528777233) (lf 1925339) (lf 7315693645) (lf 3539301)) (node (lf 127005875364007) (lf 9076798002144061571270) (lf 16712130743) (lf 102265050841116))) (node (node (lf 5435957257) (lf 3691405331) (lf 12913153249393756520478) (lf 3211535)) (node (lf 101715631349911) (lf 55530236715013) (lf 1908841) (lf 3162439)) (node (lf 2617548835) (lf 14832738445) (lf 909359) (lf 3457393)) (node (lf 101716168335497) (lf 123709622493385) (lf 141303956185273) (lf 123156577386536)))) (node (node (node (node (lf 1122437) (lf 1884262) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 16846151899) (lf 2072701)) (node (lf 10537345171) (lf 101717040758936) (lf 9445746397716005126304) (lf 3490079)) (node (lf 10805813403) (lf 179226167279687) (lf 66527500509225) (lf 3424597)) (node (lf 10773348923201055662084) (lf 6107619411) (lf 974899) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 126456320278586) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 51132995575837) (lf 1720442135784570974)) (node (lf 30238650343447) (lf 1423205655862673436) (lf 57731139018789) (lf 3457321)) (node (lf 14966579355) (lf 128107132035271) (lf 109412288176133265261609002) (lf 3375457)) (node (lf 10846928735012546469922) (lf 14295916741) (lf 991351) (lf 100065759117336))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 3288702993) (lf 139103053652125) (lf 3293443)) (node (lf 963870386419851410) (lf 105015911309471) (lf 108203214782563847118798918) (lf 3326269)) (node (lf 6509830169) (lf 6241787981) (lf 139104127639781) (lf 3457383)) (node (lf 1384489) (lf 9076798002144061472918) (lf 2039929) (lf 123155772080156))) (node (node (lf 9731940489) (lf 11437260579116744491030) (lf 1843297) (lf 3326223)) (node (lf 14563877001) (lf 11953940561512800755716) (lf 57731273498665) (lf 3375433)) (node (lf 11208532131) (lf 5436448841) (lf 16040935654) (lf 3359091)) (node (lf 8560118009301034123428) (lf 119311307448473) (lf 1153058410315186360) (lf 138549740404776))))) (node (node (node (node (node (lf 286725) (lf 117659287601196) (lf 286725) (lf 286725)) (lf 1400875) (lf 136903761928345) (lf 1024123)) (node (lf 14027071633) (lf 105015777091735) (lf 1585320401457348688) (lf 3277079)) (node (lf 102815008792731) (lf 117111478853765) (lf 66527500754985) (lf 3539273)) (node (lf 15235113123) (lf 6510223377) (lf 7449944113) (lf 3375481))) (node (node (node (lf 13221798021) (lf 116560447045686) (lf 13221798021) (lf 13221798021)) (lf 130304007577765) (lf 68725987057755) (lf 141304224653533)) (node (lf 14295441541) (lf 104466155389082) (lf 6778806307) (lf 3195173)) (node (lf 4228128799) (lf 15436677319) (lf 136904835915945) (lf 3473751)) (node (lf 125905692598437) (lf 14698602707) (lf 811059) (lf 3359103))) (node (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 16040452267) (lf 139103053766869) (lf 141304224751841)) (node (lf 10256632915856673923090) (lf 516151) (lf 13134568226422339960868) (lf 3309867)) (node (lf 2214846493) (lf 7969930299079227113608) (lf 16040943787) (lf 3514795)) (node (lf 127004935774371) (lf 12618104422856248672326) (lf 974935) (lf 126454038577176))) (node (node (node (lf 1302673) (lf 138553498501216) (lf 1302673) (lf 1302673)) (lf 401425) (lf 6510338139) (lf 3482023)) (node (lf 153933305790472) (lf 401441) (lf 128108608413863) (lf 3473729)) (node (lf 88521223381137) (lf 7315496973) (lf 130307497500845) (lf 3457387)) (node (lf 10920688686960707141640) (lf 119311441764505) (lf 25233924200) (lf 94569274638376)))) (node (node (node (node (lf 1335429) (lf 1490998) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 6376104027) (lf 1007707)) (node (lf 3422740499) (lf 1107989974287310998) (lf 1585320401323032608) (lf 3424537)) (node (lf 120409073901723) (lf 125908377182341) (lf 7047258153) (lf 3260747)) (node (lf 55528088969251) (lf 123709085524113) (lf 1657385143260479536) (lf 3473785))) (node (node (node (lf 40134925950981) (lf 126456051843126) (lf 40134925950981) (lf 40134925950981)) (lf 1062946280693907596) (lf 53332555767885) (lf 139105000063196)) (node (lf 116558434287748) (lf 1126004372998013082) (lf 15369789603) (lf 3211559)) (node (lf 4228112407) (lf 44535120437257) (lf 128108474212521) (lf 3440987)) (node (lf 1368103) (lf 1744981) (lf 2023651) (lf 3473791))) (node (node (node (lf 900803498022609028) (lf 123159530176596) (lf 900803498022609028) (lf 900803498022609028)) (lf 8781505959783715651750) (lf 123709890928797) (lf 3162371)) (node (lf 118207768879251) (lf 34638576148511) (lf 1062977070778040516) (lf 3424567)) (node (lf 2214830105) (lf 181426532859980) (lf 7315742821) (lf 3424613)) (node (lf 100617059360931) (lf 119311441748167) (lf 7986667575) (lf 94568469331996))) (node (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 97318457376912) (lf 6376087639) (lf 3178761)) (node (lf 10268893321) (lf 55530505183301) (lf 9076843046387410583718) (lf 3178821)) (node (lf 1008894837821505680) (lf 15906480325) (lf 909419) (lf 3375473)) (node (lf 10920940892388331913224) (lf 136903762043081) (lf 136905775456473) (lf 109962437656616)))) (node (node (node (node (lf 2483101701) (lf 1753174) (lf 2483101701) (lf 2483101701)) (lf 129205167022243) (lf 16846135515) (lf 16980598971)) (node (lf 10403111059) (lf 136901614297257) (lf 141302345375905) (lf 3277083)) (node (lf 6241361947) (lf 1026937276964839556) (lf 8121032777) (lf 3244369)) (node (lf 55528357404677) (lf 5839167571) (lf 1007735) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 116560715481146) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 53332555702301) (lf 7986864191)) (node (lf 17044108140563) (lf 368669) (lf 1053968771944571042) (lf 3375401)) (node (lf 12819112095) (lf 12101532530700077006856) (lf 1925227) (lf 3277151)) (node (lf 56628003282983) (lf 1531274456545771588) (lf 1859795) (lf 92369177608216))) (node (node (node (lf 9887797121270329483268) (lf 138552693194836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 401455) (lf 139103053717709) (lf 3252619)) (node (lf 118209782210711) (lf 4228309039) (lf 1062977070777794724) (lf 3195197)) (node (lf 6509830173) (lf 15705260236) (lf 7315693613) (lf 3359079)) (node (lf 819750800968704162) (lf 8191327264458147414166) (lf 16577781975) (lf 109961632350236))) (node (node (lf 5436088337) (lf 3959840787) (lf 123710025195735) (lf 3244303)) (node (lf 101715094462601) (lf 55531042086981) (lf 7047274597) (lf 3211591)) (node (lf 2885984291) (lf 8707854109071898083468) (lf 7449960551) (lf 3482023)) (node (lf 128105521160357) (lf 136904298930389) (lf 141303956054201) (lf 125355600674856)))) (node (node (node (node (lf 11074084997) (lf 2031736) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 14967070875) (lf 8389501021)) (node (lf 14295441555) (lf 136351858475160) (lf 9445746396616225063072) (lf 3522847)) (node (lf 10537361549) (lf 179227241021511) (lf 136904835916005) (lf 3473749)) (node (lf 95119098552483) (lf 5839151123) (lf 1007715) (lf 3441021))) (node (node (node (lf 110510650499205) (lf 116561655005256) (lf 110510650499205) (lf 110510650499205)) (lf 12819243183) (lf 105181121531399715726917660) (lf 1720442135784570942)) (node (lf 47830836387863) (lf 1564735) (lf 59930162274341) (lf 3506473)) (node (lf 12819095703) (lf 128107668906183) (lf 16040960235) (lf 3408225)) (node (lf 10847144907794660253730) (lf 14832804037) (lf 8121147495) (lf 102264782405656))) (node (node (node (lf 918828891648401540) (lf 136353804124246) (lf 918828891648401540) (lf 918828891648401540)) (lf 401453) (lf 9298167940976811344076) (lf 3326211)) (node (lf 1253401) (lf 105015844126878) (lf 108203214782563847118798886) (lf 3350935)) (node (lf 6509830161) (lf 7315529805) (lf 130307900350637) (lf 3506535)) (node (lf 26940786663461) (lf 9076798001593970114710) (lf 206716307161192) (lf 125354795368476))) (node (node (lf 11879456909) (lf 11437512784544503578662) (lf 53332690051153) (lf 3457297)) (node (lf 14564139161) (lf 117111747322053) (lf 8121032807) (lf 3408201)) (node (lf 11476967587) (lf 6510223437) (lf 16040935598) (lf 3391859)) (node (lf 8560081976655523119240) (lf 136903762026649) (lf 1153058410315055288) (lf 1409068))))) (node (node (node (node (node (lf 286739) (lf 123156845821996) (lf 286739) (lf 286739)) (lf 10994520702001000833058) (lf 9150593986187843240136) (lf 8389615723)) (node (lf 14027202705) (lf 101717107859607) (lf 1585320401457348640) (lf 3326231)) (node (lf 102814874558611) (lf 125907571875973) (lf 57731273269289) (lf 3162443)) (node (lf 1017906985415508131) (lf 12396644407632368042000) (lf 7449747505) (lf 3408249))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 130303739076749) (lf 53332555816989) (lf 1153060609606910172)) (node (lf 14295474309) (lf 137451705688234) (lf 7181492323) (lf 3227941)) (node (lf 6375612447) (lf 15436792007) (lf 128108608430249) (lf 3490135)) (node (lf 125905424130181) (lf 14430134419) (lf 679987) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 136352864600136) (lf 110511187435657) (lf 110511187435657)) (lf 12819226791) (lf 121510733455517) (lf 17249042680)) (node (lf 10256777031044749778962) (lf 516143) (lf 128108474425541) (lf 3277107)) (node (lf 2214846489) (lf 8560262138234951729288) (lf 15772442795) (lf 3539297)) (node (lf 100617059377319) (lf 12618104422856248672278) (lf 974903) (lf 136349643374616))) (node (node (node (lf 1433745) (lf 126459138850916) (lf 1433745) (lf 1433745)) (lf 97318524526761) (lf 6510338135) (lf 3514795)) (node (lf 1261025489527685128) (lf 175926021586976) (lf 9076870068535266394310) (lf 3506497)) (node (lf 123705863938201) (lf 14027432133) (lf 139104127393965) (lf 3178861)) (node (lf 10920940892388331929636) (lf 123709622509769) (lf 141303956300009) (lf 1376296)))) (node (node (node (node (lf 1335443) (lf 1523770) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 104576584825608357357961242) (lf 1007675)) (node (lf 1237139) (lf 1107986675685179542) (lf 141302345490649) (lf 3473689)) (node (lf 120409073868947) (lf 954875284611965060) (lf 66527500738633) (lf 3342667)) (node (lf 55528357404707) (lf 123159329734856) (lf 1657385143260282928) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 136351656640566) (lf 22541666230281) (lf 22541666230281)) (lf 1062944631225090188) (lf 68725987057749) (lf 140754468831452)) (node (lf 116558702723204) (lf 483373) (lf 15772475619) (lf 3227943)) (node (lf 6375596055) (lf 12101532530700077023300) (lf 136904835670185) (lf 3178845)) (node (lf 30239321546787) (lf 1531274456545771588) (lf 2023635) (lf 3506559))) (node (node (node (lf 900812294652502148) (lf 125358553464916) (lf 900812294652502148) (lf 900812294652502148)) (lf 1450033) (lf 139103322218701) (lf 3187075)) (node (lf 100615985504407) (lf 4228341815) (lf 1062977070778040484) (lf 3473719)) (node (lf 53328528777241) (lf 1794253) (lf 8389501035) (lf 3457381)) (node (lf 127005338427555) (lf 119311441649815) (lf 16712130791) (lf 1277980))) (node (node (node (lf 2214731785) (lf 138553901154406) (lf 2214731785) (lf 2214731785)) (lf 3959873587) (lf 6376087583) (lf 3195149)) (node (lf 12416393367) (lf 55531042054213) (lf 9076870068535266164902) (lf 3195205)) (node (lf 1008894837821472912) (lf 13758931085) (lf 909415) (lf 3408241)) (node (lf 101716168335525) (lf 119311441666201) (lf 136905775325369) (lf 116559507521576)))) (node (node (node (node (lf 4630585349) (lf 1835104) (lf 4630585349) (lf 4630585349)) (lf 1053937981860438178) (lf 14832853147) (lf 16846250171)) (node (lf 14161207443) (lf 136901614297241) (lf 9445746397716005191888) (lf 3522845)) (node (lf 6241394717) (lf 1630279) (lf 8121032745) (lf 3375445)) (node (lf 10773096719422698307588) (lf 6107603027) (lf 974947) (lf 3375485))) (node (node (node (lf 9740061028098951421956) (lf 117660227125306) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 7449485359) (lf 68725987057693) (lf 7986733119)) (node (lf 30238247673875) (lf 1024045) (lf 1876069) (lf 3408169)) (node (lf 10671579287) (lf 114912455614661) (lf 7449976939) (lf 3318163)) (node (lf 56628540153895) (lf 186923151433796) (lf 137455464104146) (lf 94568200896536))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 3288703017) (lf 121510330736797) (lf 3260675)) (node (lf 819742003801809042) (lf 4228309023) (lf 1892455) (lf 3244349)) (node (lf 2214797329) (lf 1679437) (lf 8389501005) (lf 3408231)) (node (lf 1035923583082487970) (lf 9076798002144061571222) (lf 16577781943) (lf 116558702215196))) (node (node (lf 5436219409) (lf 11289668611578869858322) (lf 123160269373598) (lf 3260687)) (node (lf 119307280507017) (lf 55531042021381) (lf 66527500755045) (lf 3227975)) (node (lf 2886000675) (lf 1712209) (lf 7449927727) (lf 3506545)) (node (lf 128105521225897) (lf 123709622493337) (lf 136904835801273) (lf 126455112319016)))) (node (node (node (node (lf 13221568645) (lf 2064508) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 9224371956933029675162) (lf 1711436586065690716)) (node (lf 14295474323) (lf 136351858360472) (lf 1859683) (lf 3178785)) (node (lf 14832345243) (lf 179227241136199) (lf 128108608659657) (lf 3539285)) (node (lf 125905424130211) (lf 14430150867) (lf 1007699) (lf 3473789))) (node (node (node (lf 92919001325701) (lf 117661166649416) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 123709890978005) (lf 1720442135784439870)) (node (lf 47832447000599) (lf 4228341815) (lf 13134568226422340206660) (lf 3522857)) (node (lf 14966579351) (lf 119310502125705) (lf 15906726115) (lf 3440993)) (node (lf 10847144912193109418018) (lf 990910679573217476) (lf 8121147479) (lf 109961363914776))) (node (node (node (lf 253969) (lf 138552827412566) (lf 253969) (lf 253969)) (lf 3288670225) (lf 8265136760400524181660) (lf 3350935)) (node (lf 18143619768329) (lf 105015575691422) (lf 108203214755541699262988326) (lf 3375425)) (node (lf 87046200935750735069642768) (lf 6241755205) (lf 139104127639725) (lf 3539303)) (node (lf 22542605918217) (lf 123709622509781) (lf 206716307161192) (lf 126454307012636))) (node (node (lf 11879456905) (lf 11437512784544503578646) (lf 53332690051105) (lf 3490065)) (node (lf 7969822190145161576584) (lf 125907840344261) (lf 7047274569) (lf 3424585)) (node (lf 15235063971) (lf 6510223433) (lf 16040902830) (lf 3506547)) (node (lf 8560118005452542083208) (lf 136904298930377) (lf 1121531562716496056) (lf 102266124582956))))) (node (node (node (node (node (lf 141839281831940) (lf 125355869110316) (lf 141839281831940) (lf 141839281831940)) (lf 96218878664867) (lf 9150593986187843141784) (lf 8389615707)) (node (lf 7674638256168252833928) (lf 855785096552431766) (lf 12986944728738600452128) (lf 3375385)) (node (lf 120407060603027) (lf 125908377247941) (lf 8121032805) (lf 3195211)) (node (lf 1351717) (lf 123709085556937) (lf 7047094321) (lf 3424633))) (node (node (node (lf 22541129293829) (lf 123157516910646) (lf 22541129293829) (lf 22541129293829)) (lf 792728653582860428) (lf 68725718605909) (lf 140754468946156)) (node (lf 85772108710020) (lf 137451705688218) (lf 15504023779) (lf 3309861)) (node (lf 2080595991) (lf 1646665) (lf 136904835899593) (lf 3359067)) (node (lf 125905692565637) (lf 14698569875) (lf 13651140118577370775602) (lf 3408255))) (node (node (node (lf 110512261177481) (lf 138551887888456) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 139103053766813) (lf 17249042656)) (node (lf 10256777044239291965458) (lf 516127) (lf 125909316706469) (lf 3359031)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 9224444023324234498218) (lf 3375461)) (node (lf 127005338443943) (lf 12618104419007622332438) (lf 7986798679) (lf 138548666662936))) (node (node (node (lf 1433759) (lf 136354743648356) (lf 1433759) (lf 1433759)) (lf 97318390276241) (lf 53332690001951) (lf 3547567)) (node (lf 153933775577096) (lf 1613893) (lf 9076870068535266394278) (lf 3522881)) (node (lf 123705863938193) (lf 15906513101) (lf 1067481769849749676) (lf 3195245)) (node (lf 10920940888539839889416) (lf 136904298930391) (lf 141303956299993) (lf 100066832859176)))) (node (node (node (node (lf 10872832132) (lf 1638472) (lf 10872832132) (lf 10872832132)) (lf 129205167038635) (lf 14967087323) (lf 16980599019)) (node (lf 1269907) (lf 1107989974220062870) (lf 141302345490641) (lf 3490073)) (node (lf 981871590655615122) (lf 1026932878649892996) (lf 66527500738601) (lf 3178833)) (node (lf 55528357437477) (lf 123159329734800) (lf 1657385142991847472) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 138550679928886) (lf 40133852274697) (lf 40133852274697)) (lf 1062946280693858444) (lf 53332555767837) (lf 8255299679)) (node (lf 116558702772356) (lf 483357) (lf 15504007331) (lf 3309863)) (node (lf 86441664369572614550798358) (lf 12101532526851584983048) (lf 1049465172316979368) (lf 3277149)) (node (lf 56627600613411) (lf 186923151433810) (lf 2056419) (lf 3539327))) (node (node (node (lf 1155085) (lf 126458065109076) (lf 1155085) (lf 1155085)) (lf 3288719401) (lf 123709890863261) (lf 3195139)) (node (lf 118209782161559) (lf 4228341807) (lf 1044961022799544484) (lf 3506487)) (node (lf 2214830097) (lf 1925325) (lf 8389501029) (lf 3506533)) (node (lf 127005875298467) (lf 118211661586583) (lf 16712130775) (lf 100066027552796))) (node (node (node (lf 3288473609) (lf 138555109113976) (lf 3288473609) (lf 3288473609)) (lf 3691405347) (lf 6376054815) (lf 3162383)) (node (lf 14563877015) (lf 46734143692805) (lf 9076870067985174806694) (lf 3227973)) (node (lf 1335331) (lf 15906611405) (lf 7449927727) (lf 3441009)) (node (lf 101716705222823) (lf 136903762043033) (lf 141303956185305) (lf 117659019165736)))) (node (node (node (node (lf 4630814725) (lf 1867876) (lf 4630814725) (lf 4630814725)) (lf 1053944579064422562) (lf 14967070931) (lf 16846119099)) (node (lf 14161240211) (lf 136901614182553) (lf 8302034753247350751392) (lf 3359007)) (node (lf 10478164982626875817996) (lf 56630687899719) (lf 7047028777) (lf 3391829)) (node (lf 10773348923200854310916) (lf 5704933395) (lf 974931) (lf 3391869))) (node (node (node (lf 9740205152083120300036) (lf 123157785346106) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 7449468967) (lf 68725718556749) (lf 7449862207)) (node (lf 47830433718291) (lf 1024029) (lf 59930162520101) (lf 3424553)) (node (lf 12819095707) (lf 128106595147973) (lf 7449960547) (lf 3342687)) (node (lf 56628540203047) (lf 121510599237843) (lf 2023543) (lf 1245208))) (node (node (node (lf 95118293049477) (lf 125358687682646) (lf 95118293049477) (lf 95118293049477)) (lf 3288703017) (lf 139103053717661) (lf 3285391)) (node (lf 963857191877664914) (lf 105015911309487) (lf 61029808136231) (lf 3277117)) (node (lf 53328528744465) (lf 5436448837) (lf 110016824868412175078228012) (lf 3424615)) (node (lf 1035927981531652258) (lf 9076770979996205891734) (lf 16577650871) (lf 117658213859356))) (node (node (lf 82209907429036952849055752) (lf 1499191) (lf 122610177982622) (lf 3293455)) (node (lf 12416393353) (lf 11953868503918762827780) (lf 57731273498697) (lf 3342663)) (node (lf 6644097059) (lf 53331750395977) (lf 131407411994799) (lf 3539313)) (node (lf 6789194545579406164104) (lf 136903762026697) (lf 1153058410315186392) (lf 136350717116456)))) (node (node (node (node (lf 1351813) (lf 102266795671606) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 1810525) (lf 141304224768237)) (node (lf 10537345157) (lf 1531963) (lf 6913040483) (lf 3277089)) (node (lf 990879889489084556) (lf 127008023060679) (lf 128108608659625) (lf 3359063)) (node (lf 125905692565667) (lf 14698586323) (lf 1007667) (lf 3506557))) (node (node (node (lf 110511187370117) (lf 123158724870216) (lf 110511187370117) (lf 110511187370117)) (lf 11745452199) (lf 139103322218715) (lf 1720442135247568958)) (node (lf 47832446984211) (lf 516155) (lf 13134568226422340206628) (lf 3195179)) (node (lf 14966841503) (lf 128106595147913) (lf 15906726059) (lf 3473761)) (node (lf 96218610196643) (lf 1761367) (lf 8121147447) (lf 117657945423896))) (node (node (node (lf 385055) (lf 125359358771296) (lf 385055) (lf 385055)) (lf 401449) (lf 1826911) (lf 3416479)) (node (lf 1261025489527685128) (lf 516145) (lf 108203214782563847118569510) (lf 3408193)) (node (lf 123705863954589) (lf 5167947789) (lf 139104127590605) (lf 3359083)) (node (lf 26940786663433) (lf 119311441764553) (lf 25233924214) (lf 136349911810076))) (node (node (lf 14026940553) (lf 11437512784544503480342) (lf 53332689952801) (lf 3211543)) (node (lf 1269787) (lf 112713432342661) (lf 7047274537) (lf 3457353)) (node (lf 11476983971) (lf 53331750363153) (lf 7449976913) (lf 3539315)) (node (lf 8560118009301034123400) (lf 123709622395033) (lf 1153058409375531192) (lf 109962706092076))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x105415348fd872623f42ef4a1d819e0f5250dc393075d28662b4863a942f0b9c1a04a15942a146428087f4942b1fac281884294271c7c3c14a118b3a0eb2507c393078d283628a85dc932701044c94a0b8162117c1ea4a098a860852503c1a5099928160cd820b044d280e105818488c30e6423083c29403180c31e464b8f22192c00346ef8f021bba4ffc5bd13fb141c2ed47878f0e1e243b747178f320b9c38b83ac921b100c2968049069123f647e83ac8e431214486872093f70f5c1ec83a308e91c36386834a9337127c27c899b139212fa4fcc5490c5527de2d683bc93eb110c20e493d86fe0cc243fc28d0516091443f4797927a1e5a487c37d0bc6243c3c3491d87260bb41d8891d097927ce201852d00920d124f8c42d075d27be2ce83ae93db02e405a8652938f0bb44e349eb8b4a0eba4f4c3e70bf5279e0d581e8924f02f42e5827c8e9b0c5c26e46918c3a249c3a6468b8f121a2a333c6670d2119c6338806093cb0c5c4f1c49f09b119a633485cb017a21f24f0c5210bed24ce02c822c8d7324cc35c46638cc61ae24efc0610e1e1e4433749dd83920a224edc5bd072617844ecc8fd075d1ade3c486b693af02c415d828a8d1f237c245466583561a3c0f486650d75223e0f582e5111e1ada4eac37d02b20ccc17289d3911e1bf24e8c37d0915273e068828c8e131c241a54903920626e24e6c0e713971ae43b9868c9393244c35a49c7893e12f24e2c60f0b5e16a44c649c385da142426149c182b203824dfc4c1137b16841d849bb85da24224dcc2ed076926de15d8288936b149c2fb49b38066039a4d8c295080217ea4d7c0cf05220a2a4a5c3ff129526b60e082888e170c1c26846578696195c38542c983620b2413d49ab8bc603843c689a98e861a3a4d3c88f0d1526962b4831509dd00764c781a503fa1334267836b003a0c32453c161114d268e28b837d06612686067828c933f129c2e9831f0a3a13aa4bdc5cd0a4225ea4cec5c9036a09ea4cdc4f9036a07924ccc51b09cd1c7e3d2871e932f023c4cac415021d264e0d281fc9323129c180851d099d263e0d2830b099d263627284eb048e15ea4c5c47307460f424c4c39f077915062a085b4930f12a4265403f807e0c0c1a247058b721772326c64d0e0a0d2a4c2c0cf063e0f5a4c1c56d08ca18fa4c0c263070616424bfc3250a4a0c824bec53b0af6092412182a492f70c7c49885b309d525e62e282c30ada13fc43c497780de01b417249758a6a14dc25e41398272106c23a464187260f1231fc6410b2618fa4b9c5990b3e18f24b8c5b90bbd25be2d485fc92db091c11e81fe8e331e2438c496b8b8a0b3413e496987220f524b3c95b00d2259608182d9054d256e104895a92c70c0426549618ada16224afc5af0c55257648a85908e0f1c1c1a5495b85ae0a9232fc65f0e2e0ec24acc0a11021255e2d883d492ab1924314495384160aa24a8c6850696197632e870c929f119431e494d84ca01a22ffc2970a5a17fa4a5c387093525262de85de928f232c3ca48eb83fe05e4100475391d61d4a4a2c5d10bf917fe20185fe928706740fe4941894e132a49fc561099924f632f87850bbd24ee1b583690c4924e60e481fc926f100447c49358e9a1774499c6630f1524c618f85d307ad24be48f874911f524b62fe892b8b9a173c19249298b520a9a493c7730f39249618084ce837f066c13281bf03f5248e0e0828c9243184c153491f893e13d4260491d8e9a1dcc38d491b83820a1a48cc23b10ff04cc03446958cce1a523a4c87f0e91245e2c884c3122b1db4489c7990e91198637086610f0e177a488c347068a0d94189490f89162436330873c921712ac479490987260ec2373c5070dcd241e44882e4913719843c385dc8dcf0b9444d86e6920b0fe407e49038916236e46d87169203184c47fc5610c4d1afe3c986be91fb22243c248fb89ea177247cc6430bfd23de20183f910a123d627d85dc91e7026c007474b8f121d2a360c7690d8123c620183ed10b523be2e6851b0bed23b6465873891d71e943b548e980c20d2c33888e78f261c1a472c289051a04ec06b48e388ae18a2470c5cd0a3617e246fc6e50e831d0c3a048dd87f617f246dc7990e7523661ce83d691af22643b648d58cc61dc445e48d391961daa455c2e50f4722ac3d147578f121d5a368c6670da1234629484cc919f10bc0a98484919b1d1c465c7a50f45232612f82e4918f1d5c3c487a8918b184c2da48c38f121e1a460c4a70a3e139a45fc8930f0522f62b6858a9177119424248b9873a0f5245bc7a90d971e2436548b5878a22ce3d488b18f121c82457c39f0b6922b60ac82e491571e9436e48a9873a0f42453c16900d11de63bc85a6914b018401b866f0f2219aa451c055045d228637b867980c2197433c489f80aa01a244ec4350909226e2f086670f1d085e117822b02f6085a44cc7990f2d225e14a83fb0bf522561d385b491271e943a946c78f4a1b1a448c787111f1e243704653800e018432787930ce1194600386530ca122361d183da9117199c37348898f321c5a443c007069619443c08708910b1124312488382120aa2440c79710ff1e643c2487d8d8e09f243dc16702be01a243cc1b509b6168c13d4877817a0f1a160c0c108ce0b0443ac3c50b4a09f2439c42508c21212438c3010779) (q (ReplayFast.packedGroup 6 0xd4a592c2d505a619c2591c18b097d2a8e2c88aa3070619c221dc72f08752c860f2801303d1079e01981e6963f10842424b1d86b20d5c1da49078a2a097c48385e284a309442c78591046e12ec0f24b1b8052005c0f54b1986f610ac241472f875e0d741d8443b8cae1cbc21d472d961a19bc20a872d0e6611c41c98909075e0d7421d4b17822a0eba58acb0d08e12ab62e9851d15592c4e2b0862a962300b40aa80e6961f051409680e0961b0e5420583ae961711e43244b0782ae2c1a34bc3950842118c34b42d18c1a04b41684b098246049431e4b07805a09841c18672960b183423482d0954716442c5837b15450b3e30682cf0ae218ea581c2f50c9d2c0657a84c305e61c1a4afc95f09a127a62e789e8944b06ac51246258a92189257fc2bf0c792bf615f8ab895f70ff454e4af98ada170431c4af78912161431f4af58a96128425f4af3872a10841d74af18b1e11fc31f4aef8ad6152c2c542d185a218f2576c7410d752bae17e851d0995019e033806304d52ba6469858a95cf00940734ae58c1e15643154ae38cea0bda1e6c3cd05192b860d580b1051d2b1656283d695bf0c542b484e495bb1b74465863e95b70b14163865895b3244c37d49b9911226e2537ca6f10192b5e2af855906a52b562a8859095a7204c568c60d057e253a567c18f097d2b360d58289051a04ec565c08d01ad2b260ac814b0fb129be52e8a6e956b097c0ac8ab505c92b1e38f8686958b034c23a83d095871d043ba4ac1885e0eba55fc24503a92af6306894e9577129c28d84cc9573183454d4ab78a4e0fac2fe4ab58dc21a2c5384ab38b5e16c4275828507ad2ac628d84a7153e0fac18f899f09ca0a140e881cf126215ec1d2800f0a762abe18284ca955b0c7c253899f09ca091c2bd81d30a7605e42664aab8c7222cc1e1491784ae154c1be891695531084215870c954f0dd424c4aa592261db445e437786fe0ddc5464aa38ad61c1a550c4a70dfe1cac2c8858f0a9215a426584e505ce0c54196494f8b86253a54fc3eb153b14842fe4a9b8b8215b431d4a998cb21bd418d4a978b9206d427c8a92952b1bf43b74a93893e13724dac3eb13692a461ba8590951f14842734a8d88c611a44744a8b805a055c0734a898066145c0f54a87872e0eba542c6bd0e052a0e2e281b10ae209ec45b863a9503154c4e14a7f87d617da4eac03304be145c4ea4a7d8d16039a53dc0bd0066038a53cc51706fa00ac177833294ef0dec4744a7588be0c541e94a738b9a2782538c159136529be15687fa94db25ec4074a6b863e1394534c5b307a1299e019851704be270c4e481ea94cb1fec531c2ad1019298615787de94bf0c7c1a14a5d8c52296e316860f0c2229662b2835292d3117c4b449a38066268a4f6c1b113d927d638a8739076a122c1738375069127b60d689ec929b228418e47a584b616423ccc5cd0b9e21623c9c51b094e1e4626784cd06d60c323c4c5c504f5036609a809301b11e0602a82268eff094c2a688e88efb099c4a6477b8416066c0e081850b560a3414480cd05ae01a4021826703ed1dce143828b0b521754152820b03a91dc61058a4706a51da651883528ecf0e2c04347638c2e10723b0c3d307aa174c191475f895216d23a1c6170e860a9a3acc10305b20a8a274c4e90b5613b23a1c10d001d1cc62e587308e6b18444fa46db8492296232dc6db0cb51b6636d86d88d631b6c35846a98db61aa2342c6db0d09018639a8060800f1cd400346558ed21952356c7810d591a963c086a48d031e0434046f58f021bd2383c7930e0d193e3c9864e8de31e4c3b346ed8f261bb2369c7930da519b63c9866c8cdf1e4433746e98f221bc2097c6e9025d1af637486bc8dfb1e2437e46c58f321b1234cc7990d3119f63cc867c8cef1d0c33b46738e8619ca392c7430e491c063a187008d371dcc34d40778ee601da395c7730ee11ca63b987588dff1dcc37f45398f4a14e234bc7a50d2d19ee3d2867a8b4f1df42d347278efe169a362c77b0b4d14e63af85388d371d8c29c46998ec214e2206c72b08191a5e393840c8cfb1ca420642758d8a09d2097c69b025d19ee34b812e8cef1a6409740778cf601da339c67d00ed018633b80608cdf19bc03046598ce60182003c659000d195632a80068cb7196c0034a598a7615ea48cc4a712310b062e582c0921f144c48748fb8b7623ea4fac39f13e925ee1f5897a807f0fe401f496b84da25aa504c2431411265e08e899694af15b452ac49f09b5239e2e9831f09c91cc61c980bd0789105620a806086970d2c47387308c9f193c0034a53807207da48cc5d50b69083610682288f2f10b43cb465d86961974358408181022462528c29d0511293e2558184949b180c2dc87978f2e1872525c26700d11de63d287789493082c1524a478c2a0a92522c2e70759290e106818494830e2c24b4a3f8b66139a51ec8cb0f0528ee22f83d09473175c069828a86e30dbc1b8822a946f0fa41ea4a35819e0f4a519c5150e0928c630a820f054928be30187051103220430e4a2d8b7623d2515c50d0bc128a6237846b11d11a7634e8060944f120c19483c2944b15a4277469d8cde1e4434e4a238346134a43ec56d10710f663d2887c87a70f4c2d683d894431aac351c7930d45287e2e9831f07b119d632686ea882b1da433a44138826) (ReplayFast.packedGroup 6 0x148c60384eb095e0a34144800f0276092401c8068867b0cf419045438c5a18ac2f789c48557236c24140978b9a129c28d84eb131a13940e786150a76150c2da8abb09960aac04b8023001d31962e685230bf92aae3ab87a90eb61c942e183c30b3a18e2481c3170b861194481859b0b422aaa631c5b912e20b0c5ad4c61873a0f742248b8498bf074c2ea81d489db174c292831f09d931761c8859d165e107262dc241048a06121d3c3a7011e107262cc9ef0c391d262838b410a9e2bd425f84c303d62fd41ae82f7005a1bac376864d0e22108c1c245e18b32168c3a485e0884b1094231848498af0df42414c55819e175c1f188d898a7079435c85e08e931d2425f4939852224e2628c291019a03f2123c4a7133e091c473406f80de01c42c84c4f80e201b42444c4d8b76140c2ee4c4b87c217f2624c4f3185d1dfe13185550efd311e18b83c8988b055c13080e50b221cac3464653836206b43294a9f8b9a2a7a621c2e7004a0d12620c7af0f561b443948978987b056461e4c3f893a12f261ec42d090930d60da8c3515352efe4a787af0f5a1b443928bbe987716941e34c398c7a23b42424c37873a0f842e780d4986b22dc13f4c338b9202f418b8a0e95d32ba431d4a958b222a541994c31805a037a617ca9b0ada2ba2616c8990d6930062e78c0095b312f456c832c985714a42fe4c2991120eb2613c54f098530962e6851b0bf92ff62b68bfc984702c414648978ba2225a610c5d10526307e29485f897730a4c5dc4bad873211ac2e1856d175930761628c1b858e23a260cc52d182f0fdc2fe4c158ae215ac4744c1391962802608c4ad0af5303e00c801f03f930361be84fd12c1302e27984be9813232c54d4c078a4613b2602c24905b5300e0d584de97672ecc39d4c0187d62ffe29685fc97fb2a6c46384de944f1d0451383ac97f71a040614bf987aa0a34122813f05b52fde27985c10ada278a52bc4f314ad27962e1856d13c92d5e15d8b5703d12fd62ca859b110322042ed4bf38baa073c147430d861a157c1b48bf18c5616bc2664bef86fa12225f6c4af17d7027c00740d587ae03541e84a7d94fa1cf25f4c63f11a62eda06ac13d011a03525f3ca9b0b3613625f2c58514ee182431d4bbd8dc21cf43b787a905ca18fc4a7814902b615c42b5860b11d22a8c53b836109051b3e36786cb0e4a1ea45de4a3987a627ec09f8a38916b0a2414682bb016222d431f4be3894e0d3c2ac8bbb95762eec2654be18e721d14465888b0c7e160c1724bdb8ac22f6a5efc2e5173216325b4c2c50ae2094c5b4863e963310ac1748b1911b7236c1d64bcd8c122f325eec39307852f6e0d18aba97b30b1412982e497af02c407e4bd58116030a5e9cb2304092f461ce83bc979f15b454d863f0c122a325e6c60b11d12f2e33886d305712f26012824d03ed2f1e2d084d8978b12b42da4bc38c1618e253bc38314ed2f0605e8bbf924e16941e24bbd878a16744a74bbb80460c325dcc5cd0a4617e246fc8df05c91e8e17287a313052ede1be85170b1d2ed62a9858a94bb1844221862893c317341fb89e08ffb29743fe4bb391120eba481c4d90eb61d5c39287a9078605362ce8b74815f05342178902815302a400480ae9763160425f4a7f8b9e29fa5d7c3f30bf52eb618b8aaa9757056412f803306fa145c073868d0d161cac370873d0b1e0b9431b8488958f0f1456380e096e3190c5b84ba98b5606042fe81f903fa0fdc03e804a8ebb0c5c3ae4ba78e4a1d6a5d2c4490c8618a24e5c1eb139603925d1c25f15112e8625384ea973f02c422f8760973b0ac44064b9b81fa058c0564b998e561b8a5cbc5cf07c222a25cac6f306312e4611f8b90972704141534b9182fe085237fc2ed093e171c18b891d12121c5438d88930dfe13642bf832c971f06ac4db4b8d86322e2e37a8708966f062c59b48a189b613640d988a106312e260d988e8970f04c406a4b85877a2e0e010830e805300a40734b818b3e18ea5bfc21303092df605d80b70ca52dae13782710c9d1d762e485050eba168c2d0899d16d60f0a3aec5c9036a13743ae875b0da21c944ce85a50785181630e86050c0e1c325bdc6030ada170431c8b7991a616225bbc1b503d12dd62e184650c712dce2e684eb09ca091e12381d296e3173c1f385f696df12f42d083ac96db117c1e14b6b8e4a1b3a5b4c8d30b1d2d96216861d0f361c645b24ab78b9e2ada5b3c0d1074a24c25b2c39313e12d8e2b685c10b16076c26d4b61901e148440c4b5f8e321d2c4dec9bd09792d7613682cd133a22dc55c4b5b947a18f25acc121025a1212139c273072e1b12350c4a109790b2613682c8859709b405c82ca8c97192c3504b5783560a225aac31507b52d4e2ea84af039e139a5a8c56b0c752d3e21b85550c392c6e58d82f89647128c5914b4d894e14742664b4b874616d25a4c02f01cd06260c481ad03c927b613d89ed04f91a863508196968f055432c4ae195c203925a2c4ab001d2d0e25584d0968300a40c881ea912322444b84b3f83d605c40f44b3d805a2cee0de81e895c32b840f442cb859609f2580caf5160215443834b39837a079259bc5510a9612ec386865b166b0e5c1d84b338b16164411b89df93be0e12598c58b0ad2151a597c45f0c792cb61ba8496965716f43204b298c1e18441a94b278aba))) (q (ReplayFast.packedGroup 6 0x8942a3404d8416330c0cd8a050f0201641a984b1196a316c08e404b8416002c661804d033628143c0805900960d4c0df8cb5023b04dc034404d857617ac03c820b00160134106875905ae01a402a8781045605e40be86470bee0f8419084eb023a211c1b3808702821e8c4094847841601546618353071a32d408c80868f47206440a825f0f4517b64658982841b17ac14c820c8bd7330c30984570c560db62b28b26841b01e432385f880f3082c66185ad0b52174408d82a505520fcc1fd83f70bda17ac2f382bb026e238c668820d00f2173c2e6836d023901e600588eb140a01e4025420d833e083464e86b58ac60d4a1b6cccf06da1ad442e854f10ad1ad61b688550f32217441e860306fa2a6c469896086db20542e688190ba216dc64488470f7a20843018c34823b1fc43f587ef19121fd208dc20b19860da466583530ee212c465a8615057604dc2da85d106da334408d86b50456061c2ae8a05023608ac2a4811d05ce173444f881d0c06205c261874719ab232c669ca9b103130d605e8c3499a308ec16e489f913e142c27f8864913f1fcc27987f48d6b316c16e411d823a0ef21b6c30106d90da61058cc30d6a0da40cf84ab18b60db418383530ab632d41168137113d0db6255819f077a134422a855b06a50da635a820b19860da41de8455023a32d41a943698416002c187836b06d20db4499822b02fa020411d811f054204dc2da85d105b91ad61058cc314921dc4309845501420ef4173836b060e24cc0c3819b103a1f9435a8ccf8a16145c42046b58f6e333c35a8ba3101d333e4898c27102d33363db880f17561f92665c2fb08aa0ef2664c3ef08060c82663c62706de18a249ec03112791e261668788998b1584308862a9987042430b895299830fdc43846b98a2a178c35c8a88997f14543a588c3097e1654506491785da245a65ecb8d09b12206216888099770bb44de4cb98212047a02bc057045d32de0ab8c3098b3222444c8c58996b18541544cb38c2e04241534a478a7e291a658c4150d06031a609cc130db932be21a815308ca30e2656c13b0512061412082da8d3b1a740ae49c99392270a646c9731339280e257819b14051d8e0848762988b00b4622434f8b9a0d3a5d4c00b1751245e0c7891691fb16f447e49858bae2612633c52318cd00e62ea803896ff12c45bf4bbd88ca2ef2622c383188922d62e188b4956317545584ba982fa2ea25b1c4ff16c509462858250922f145c48b4c5d8b2e317219ec5c306790c36186831090eb172c43a4bc18b962f0243cc5c910f12eb62d98c8c958b182c5d646ff89fa1bfa559c5d715891dee148877a9327175c559401d932600724c2c3ed1309319e1498c6693cb13cc4f24cab8b7e1772123c51d048d08362ad820c8013185c0044a5384ce294a4e3c4f7138d32a61498c64808314ac0204039852600e2603c5cd180d1a5e305869695d7129c5754afb8b9a2bea653c2b1103930462e88c10939f175c4e74c878bae321a4dac5cf136908360cf820c8ecf01543b34ca582fe0752651c4ff04be0792393c9270da21c9a650cc290df5327e10782a8934f269c0704c77901e32244094bc78aba18b23a1c13f082e11d2004c10d001a00241a8874318ee0aa21e3c4fd062e1c7c4498bc7078d32762d584cc974307242ea8ba096f32de431f4a538342294a64dc9f90b1532662eb8c04971b11942318b8c932714ac4c94987860214ac4c34c97814a2eee04e800e9743147c5d04095812a23921a7c4a709ca26341a7853b177532560e282d70511324e309862a99231d3c647c74117dd32361de8021011a003a645c46517dd322627e856d1205312e2e78c4a952713dc5494c87874a03441ed4c678ba2319c2fe437f86fe056c245488786fe12223a6c4f7093e1d32178c2eb05e2221a19ec465129e16741e1413b851a04ec144426983f20cf4134401b83f2006c0ff47538ea6162a602c093180906a60e484e703520a22642c5c10ada153c2798c490b160aec3b58289112606ac63448d78a9e10b42c588d70c39320e2e082c50aea18ea640c5610429010602081a5040131fe1b3838e98e3054c2178c7091f30ff447c4c498c06153c624457f885a1194301879b0e7a1ea430e84830afe2dd263ec41f0c5131ee1b583129007096c401414d8726171c232814d0ada06ac45a4c7984b620020a6c56d0b8631a40a6875701621ea414582bb130531de120821498eb1ce438f864098e7153c6054b258b8a2c9433884690c79302e24f8c0a98e32ecc24241d791d6075a635c54f0c0631aa637c5c114ad31b62fe8c6d0bf131ae30e85c118d531b61fe864698d715b43ca889318d10536232856d18d21d6c3ab87250f5205341e24c69893e13cc26d4c118bae119442d4c05826a035a19dc4e7067613ba525c1cf0519006600c80fc8a83138c191433d83f201f40fe41a9851a04ec6024039839200e40d482890a4617f42a081c90492304419e84ea8a830724603833d8642100c47241a98072148c2fe81c90012003414682890276150460384e7067a129c0fe81ff035225b611d8a4a8a83072404ac28904920a3404a8c110a8215ea01cc1c9139e148c2fe8c67007225b40e48c11079b0f342754c6783920f3460349bf834a067400748db85da14242c7876d1112244c4df40398a4617f40e483cd0392) (q (ReplayFast.packedGroup 6 0x93426a819b030e28c41448313052a2d4c2908b6113921e8a188c20b00aa08ac6618cd10ee10896408854f0622203c1b989c3083e1a42033c20b00aa08ac0cd8067049a13540258cc302fa061c0268cd114921dc430186150626139c2a7835509e220444058b61058617144e18ae90e8e1d443a588cb11161af43cd8a0105ca07ac30e8125081601b460a404d99860134112487786de047a436c39310ed1b5632886d5057121a62d1859504f50896112881c908f224c4658bf715f20c5451d47498c2a15ea2f5ca0b0c790c4e11e857a844b184c315820b00aa08ac309822d03360a9411d826b010a01f41548137057609340be8179030e012c0058cc315960034228845906260d4c2a385690c4e0b74324857d0ba216d41d481cd044a17ac3e0884110be2ad43f945eb8bd61fac3f687f106fa236a2f5c7b7101e204440a82ed13a908961f58a5e839b174414a89a081bb1b843b78af105c901361b6881c809717ac40e8cc304160154565804d00f21f94112804b039a12bc06e8185030e08ac2a4881b0a2a17ac40b86b5857616e43228cbf145e097c373876f0f52107c2c8814114020dd423f845f09322052112c04d01ba073403c80550096020411d822505421ad236dc8170a9e28ba35ac137095e0034050829d05ba17544728477873a16d206ec1cd0576013403c80550fca012c661820b159606ac0bc81cf044e093440b881b1016143c2df85dd0dce1e0c3c786c70d7a09fc0f480dd01421eda0e6c04d00f201543f285eb0096330c1058acb14921dc4151860106aa040c23b8179039a073c113822d00d209342a4806b103a205c40d880b0a1e16e452682c318c6241c57481250993102c60a44778bd62074105804d095e06140c38a4919861dc403c80550fca012c1d58acb102e206c28785b908ee08ac2a480a10f6e177c65f825f0f1e1e143b786b90d7a244c3a4859088ef206c40b850f0b5216c4126854f0e0a32fc050878f0ede1af42c587a30ad20cec66540559986016402a877080f3070c501404d998601343b8805904160a8c081845500f21f9222ac77d140901e640c804d149216bc66187710e16205c2f58079103a127c62687830f0a1e2c44989130e5631cc2a78b6283df08ac1138549030e12fa03cc04b1035013602685eb00961912026c05502360134112813700f225b4502407980aa046c661820b159601e40c38227049a0aec40b881d1892206203cc0550236330c1058acb009601e4661820b00aa2b2c40b804b1986082c02a8acb009a089415081ef0a9208ac09b823b00d20214116817d113e153c3fc886d189a127c3c2891309820b9c2be854706a611541b941ef90ce153c437407982360aec44f87e500f216e408e886910da046649a8c0a80f321ac03c886e809b330c10580551596012c040804d045615240a082bb0231047603c88188237184c47141198fca0464483886e82331f9444f807910d621942dc825f0dcd01e6301825f185d012e10580790992012c1fb811b0b6616c415282a900aa04dc0f78179133608ac23b8119023911de29086db09cd047666185eb0992012c1fb811b0b62082c15282a9026e015456580790b6604740f78187133608ac5bd8847057611dc60b86b50fe21fbc3f987f90fea17d44668c728d6b012c1fb8cc30bd6132408d85b104160a94154813700aa2b2c03c85b3023a07bc0c3899b04562dec4238477182e00942a486b4982f112c24b484780fe327235ac89f05761ad412f81eb0d6e1b840b688148d6b1ad44234b7b80960fdc08d820b0b620a9402a83b909920aa409b899b045615240f78179030e01e42d9811d19862b2c15d85eb06d20dd41b383530a76305c1a284ef09e232743b3881316f6335c666886299af097c2c8876b102a232c2fa4ccd90da11942b68b7896f71fc43f787f90fea11945bd4c9d8a92259c4234c178672139c192499b87ee08ec034807d010a0ee41b4c3490686148419241ef80f2012c1fb811b0b66082c2d882a500aa047415481370992089c62d818500d201f404281ef182e148419283b9068507be14080a1053104761058c19033628140f781848097082c02583f306d216cc2d882a50552015409b811d033628141338c5b00d10476661820b00960fcc1b485b1054a015456585b3089613242f58079023a266a565c19f037e08b208ec20b054a0aa409b8477023a020411d8497010a01a208ec20b0456089c0bc811c93371f9415d881904be205c624881c8097028402548478f02205c40587e51336206235ac647112d012e0258a490992082c1518c050c0217ac4238acb0d691c2e0cf85630e151ad640a86b5186b0b0c40546b582da1b74465894f0d6a2172565cbf315132054469cc771031211e0258cc30ee201641268a050f03097c3f2404b80aa012c0408225026e08ec03482670f011e8e3db880f15121f923c0cccd10291ad640985f58c06253a264c39d07c2046a0b6c16d05c908961058cc3023e32d422a8352837f156c35a416d82b21eda025c05500f2082c661804b009a08ac11384c902f205f429781bf06a611540b6806500c6047403c85b102360b741f085f515960a320b6c11d0542047c099816c823b16d44be811c841b0c8427741bf8c2a14ec2da811d89de0e7419040558416330c02c805506a612c465a8615026e259c16e8c5b0492) (ReplayFast.packedGroup 6 0xa4c60082a0808f0bd411185590c2612c42da835111c60e741928549044a31fc1c680470a5a0fdc1dc8344844b01541dc822485eb0154309834d198e1164321862b0a92157c1b58367044a16d405583bd0be617bc1fd8ba881570a84005800d121a02aa112c00d044a0bd460c8c0107510bd6544839d0543205c40c84f30ada0a8412d8c790ffe271c3a5876f100a0df44b042a189e6162c3b689131022271c407427f8a120df44ae4225852e17c42f98225073a0c941a08a88844f31dc40a422580160034055422380aa184c005800d06a6042422382a90c5605fc10881830ace088c45782970155088e0ce852904d105f60ce88d0827713cc2a9825b1179047625785cd0386148c273811d05262074031c5cd095e184c2da861300c504762e684af0386148c27584e7001a2074309892d0b6a33241e588e500c725f403140d782763254034408787fa0f9c190406786fa1622031c4af0b6218ac208845906a6084c65a85470aee0a9408182dc80ab012c03c87e500aa012c06b80f700ce202c161806280ab012c03c8cc3041601545658087102e1f94287881a810f012c06b80791986082c02a8acb009a202c40b87e51036153c16187811956018c3c5822d0e562a44043407d8f0e162a025c04d0416089402a8759044e330c565845504fe082c0058cc300aa2b2c112875908aa088c44f82270fca012c126811d057629242d7800d030e08b40be8c7b06ce019403e80ab05ea061c11685491032206c1508c4c85eb0a543b980cf01de25bc1b4852e854323543c5427f913e093413cc8171032153c11ecaa51815089e1058055044a047415d8a490b52012c113817905120a3c005800d01da02aa08ec055041608943ac8455009a330c565811d0473153c40b411d913e04743f242258446082c02a8225047208f4040827903361154116810310ed09e611287e4847b28143f24239844a082c02a82a3020611543f24225809a330c10580551596206412f881710160b0c62442239986082c02a83530ee212c430a82230456151c11d857d0446082c6618353196a040c06b83108447330c1a98055041632d408184550fca01541058cc306a632d408184551596088c44f804d0a921dc415d811c8447330c3b882bb00c50836285819105ea309a078c27f0b3209e2031c04d01ee153c28580d700f212bc30c80550416330c031817d030e03c440d86b50ee20d9c405808781ee03c440d804b009a061c03c854f01ae102c2858cc30416015456586db083e021a0bec227030a08e41354087809a03dc2a7825f0a1612bc30c804b030e05e407888111036191430185c50d6a1b9c3cb8ae91492050440a85690b520cec24d40639986082c02a804b009a03dc2a7825f01ae01e4257806500c60b7452487710b5218043a4835506ce05f4113818702f203c427384ef1016102c40d833f0b8a1b9c0a0808682fb01ac2578223030a06ac405854f04be142c0be86c90d9a1b1c36588990e561b743d4861d0b160b942e2863d161213220aec15d0d3e15c420a417d902217142a7850b04f609fc12f8ae90ae205f460a86710cf2109c5b58605185a2c820bec121025a304c17240f79986082c02a8acb102d019e2e68055041608b40bc806681e305e42e6817c81af035c105804b1986015456584af039e06140c385d500f2013430c881710221f942a7817d0a16180c322881b0b721ad451788810ee20a2420f8815053a05944a540d7841612bc0e781850baa01e466180551596035c40b817d0fc9035e10580d7095e073c0c28223049a012c66180551596061c03c804d0a622d4c11e826b010a205c3f2850b0c06089206bc20b039e175403c804d0096330c02a8acb0456035c0788321041a14c45a9897d0e9209245f98289019e0a72078c0d70416015466184af039e01e40258acb0baa013415084ea81af082c25781cf00f2015411585d50eb2013430c869101ae0c7c277897d0e9216c4124898514a1035e07b820b0eb2012c005800d01ae0b5c03481630155035e2ea81cf001a2fcc14480f101ad03de1058055045617540e784af009a18640258cc301ee0dc422d83530c2a14ec4b38b5309de0ce419f87668673330c1058055159601e4025804d01ee0dc41a9822b0a762d4c150c531041b082c11584af039e06140c385d500f2205c10687e481ef002c661820b095e073c03c8055045617543ac804b1596003408f80ab126a0b5c150806912fa2d4c27780f7051a033c0758339064103de14a80f70a620ce619c8086926b17540e78bf301da0a2246dc5cd151d116e1b8845a82fb0154025804d030e05f40cd800b1986082c5658067041a31ec30c88db0a42139c275853b063e0d4c1b38c6d0532100c07b836891b7012c026818702fa066c033820d0a92102e28588110f02202c40786030b8a0b0c4e18ae90e8e1d443a585710ad6232c44586bd0f36280417281eb0c3a2d3c092840b00da23a2106c5490c32082c3ac86910a1620443c0880f13861d443a586bd0ede2e8c2c587b70ad207341064691801a148427384eb0a760c7c2bd824918da2fcc14a80d680cf012c661820b00aa2b2c0cd817d030e0134115824d00ce153c28588110c061a4415d823b04d60214112852109ce13ac2b4831f15d223362e18812844b20442a7800b101e08944e183530e9618543b78b308d23)))) (q (q (ReplayFast.packedGroup 6 0x4fc1db85df0f06230c46580fb08b6075406e828688b70b5c143823f0549037615d80dd06db097c28a8bbc81bb2164281885904be15b406e42458bda1e0a09fc0fb076e0fb419185d7051a0a2c12281d5027e32bc309800d08b504fe2eb80fb051a0edc145824503aa060465283ed064617644468a6505b604fc1ed85b106d9223630989650552265c4aa445b8bae335c16c8ccd04162234154436d8b6a0e8c1b6845a99b315845a14cd7851e05fc1524cd1855e2032446c139111a043a666c7fb18470acc3e64bd5851e0a9411f81d49407143c2ed4863856e218a4dbc63b0c7e180c232885c92b31d044e840d7852207242ea82b3055e1fec4068a03051a035c0648a53001d1bde14881c90baa0a3406489bf0ded1bd640982910392175440886f5110f1e0c4b846f78a0e205a37ac4650e3e308c59545ef839217544db894e82a3054444343b7876e205229bc0fb05150ede2f784d504ee036c1db832707da0fe4409881108ca0e4c2ef87830f0a1e3438f88cb11121d045ee8b2b06361bcc37b86f50d0a14dc4ac848506b210843834537919618245ba894f0a6e0b1c5ea877897bb11945ee4ccb8f1a1d043c188cb0e3e11944a7833d11fa120c304860b06360d5c5c5495987260b844a78af30e5e182438443b792b20edc661c81d197f0adc3e64cb5857e20321dbc959076e32be4068c9d855e1f3264cc7d715a21f421dbc9590bde175430987cd0bb231fc1db881098ff203c0a9842f121d093e32c8adb049e0b921dbc9550886114c1db8c7d8d9e0d4a4acc9590bde17641d58405019e03ec04c809f001e292e2ea8a4a98f7015463cc81d056a1fea63ac6490c590bbe17783ac98db05242424c5b973a207262ac6130c4d30b64298603195d30a62328abd116619022f7c5ef052207242ea80ef05192f1627584e9095a0c4a2f7cbc50bde206a188c83d06221f4a4c6c85706221f6a2f7c81507f6332420182950baa204c407881108ca0e4c2a1842d144e17d415d82e1051612140588c748a87204440787e5103a1e041a7837d0a2e205c176891705561fec20f85430a9215942ae859116521db431489130bde12f424e898c984f0bb46144a2787261e9c3d688890e4a289a60fc14911d1305e02a8a90982721441c98c708237192408d4bc587de206a5d4c5d503a20b5c1474ba38c9223fa5bdc60f0aba116a52fc4af14bd0ce60ac87e50f020ce25b1c0a3001d2cc62a4825f0b212bc628c85e295970a440e48286954b2534198430b861624fe0d384d0926b068c49f471b82c601a22cbc5970b261e7438d89350c392a4604f8a8f8132003a53ec291051929d632e81bc94bf073c27549438382250a0b5c06502d529463af8306808b01140344935875a152449a4a3b84be2eda502c5c10b8a20aa4eac3ef063e25ec27484eb019603cc25684af001e0d1c1a2857b05fe2726032838e93871524649499b8b8a170c4124019807a0064040801f03ed26160678a390bfa25fe291852d0645138e6258c55039b138c0e6496d88b2324a451c4ef12fe139a133c2670aca228a4aec0b114e9252e1ce83df199525161d285b492770f741838bd0926b0b9c4a0492b8a32143c4204307860e0d4a494c3070ac6134a48ac6af037907c60f88346921b212c22887d491cb152420f854291c7129c0d184ce91ab06ac45ec2bb050d22be22487728db70e7436d48818ac621de0d3830909a5200e22b85e9041e1f2a3cbc64918f91e2601083bc8ee70ef449d8b828ee300841a24767894e2b944c6407f80fe02140ff475993f212f23a4c55f0c551b3e3078bc48bcb179418f86ce8db70f7c43846cf91b20a1427546b588e61104353c3a30ec51a7e2ca85530a162b3a348c31f184a267c1408096869f146c1a7463586d618b2318c02106851816182800e8bf7184c58945f3883216d22f8c0a5001d0ce619c851706fa18d431882f486b312141ac84888bd3110c2f3c45306a5179625785b3063e0f7c49888a91566103c5d645998a46173414b88dc8afb119436745778526251229dc9c7122a162217ac2f505c914be32185fa89930054452445b8c92189a22ac5d7135d104600988a4881729dc2444007800e1a9c0ca43cb8c8e307a1dcc2f309790e361448c99050d0dc605889aa86cf054c483433b8b3a2be219cc159006629f45f743118726119463842f59732163a16ec5510e190a8605883c884d329a4277424982b619e2111c1b501e107e6136878882fb244c4e3411989ea046208ec29303f1040e22c844706a502ae0178332808f207408e80470ba216b42d58103015606740be8c5b0abe156416e8353027e111c3b1410380aa184c49482a5021205ec0bf821304220d4c66385e90bca09a2055c055008e24ac2e785d10b5a16ac309822500160aec055862b0c5215242f285e704920ef41b58567042632d4081822284932a2463d8341122201fc63f40ab81560aec02a80470b9e17442d58613044a11642238353042632d42a381030a92088e16e8c5b030e205c40c856d181613cc3a3874b11961dbc31f858b04b6200c2328804808f184c023862b08b2088c25882130a8e02ac152417d895605f2023c613008e089632184510c5102ae124857c808f184c17a822304260a9465a8103096216d41a88055001600342a48559008e0ea463d822505ba019463f80aa844b) (q (ReplayFast.packedGroup 6 0x3bc12280ed101a028453040ed848a03bc076801f01420edc6688c98876f175c067839d17f20a2a122c81b01de02841228cc28623185c2da42458fca03bc05080a3013603b40c0881308ca140c2f1878d0e82184c12241818bae033c1ce828d001e060446242458f9a054c0ea40ef81de206c4b8878311962bf440640ef90360914076801f062203bc408431189aa072a122c81b1022007c26a80ed039625c43c687411026119446782450f9a0aec04f80990206003a0e5c5d7019e28e455f828d05160c8c006800b03960b640348045173503be3f28813103a140c44640ed903603bc076881103ef0284657411b95a228f42f140ed81de007c3f2881101da0284051809b0f9a003c67681530a06184c08d881308ca178c3c6874103ab1e5c242411b8c26175c1ce85b507aa060c09c82a881df206c26a85df0f06232c077880d0c1a0afc66940ef8fca177c3c687410f0a2224076801f023603bc3e68813085e233c2eb8969075d046e2ef88c301da135400f809f0132003c02587fb04aa31e4081811b0576075208dc5d70a06177c3c2888915e61e3c44587831196224c309810312ca0aec4fd82e5062a05240ad811b0b36167430484dd0e5e2e2208dc63d08be33741ea83910e5d03e6309813e81eb304c3ef40ef88ca0efc26a85df19861e343a088cf0bda1f2206ec463163d030e0cd877d03ed007e06e82910236174407783b710c203d449183ef10aa0fec4258393080620fc18b827701b603e454881a509fa15b456286ff10be007c06180ac803f303c00f80210356080426984df049a15243a940c381120a3414581ab0576137c3aa875b0eae2aac44487250f5211bc3978a0f0c76030c3048950834b0e4c294831110be1d54176865e81eb0fbc42a8403107e0c5c1fd884b052202c406480f5141e1c8c45887290e561ea418881a5049a13f42b684d90b1e166c252838106f2320c5148af8834b23ac0ff8201001e06ac0d2874d10bd0c4629489e510bd03be08d85d101ba0a441db80ef12460fec1f78311109e21641c9846518e22a443ee431187f6100c1f7883915220c4241cc3ef102520ce2cd8a9a8e43204c40788110f9a11943904311862220ca0b5c13302d60b6a41ac98d1099046e08d881487b7232c38f8893078616742d0863d11aa137208dc3db023621441f18bd5076e21ac47b8c891089046e1ed83b7023620d41f683f91092213c42984650c06177c3c188cb15f120d61ed83b71426101467480a108c120c6280889a82370f6c1db89030162033c08d83f91092213c2328a2d0f061c7c465833b86760f1208dc4051062046c674846188c2210c3ee81530bbe323c3c6483199d220e42ef87830e3e232c60d863d057e20c462388349837167430683c51069240e1ed890307f22042481c3db12061194509881292070f6c1db8903109e210c41c85df0f1a1d0408d87dd02a62fba481c3db01ba284c20285df0f06232c148809b0146338415d891b001d118640787cd10260c5c28081531136176c48187830f1a15cc2ba871f0e820cf4230815106b2306a509c3e3102126de407880d1026140444d8ad087b7206c1db881907b6321c1f68cc3102611944db80b11656284c51649b781ba0fb41488a9112360aec5168783119615b44db4c8787b60eac06e8291076e0c8c20285d7019e248c675845f190e003c04f8cc299db0adc40e4ceb81ba0eac20283db12e21e0c46584550576337e500881c87b703bc40d8cdf07b60fb41db881310322d6c1708ce3902611942ef878d0e82338a674c4651025339e2ce8ce58f2e0eba671c485083e21f266fc0dd07b60eac66f88f108ca304c3ef8291051a07045484cdf81ba0edc66f4ce18ada18fa66fc3ed05220a2c15d881310322d6e12285de87b70eac1db80dd16b60a4420280cf0bae0a2c15d881b0646206440785010bb61e0c3c288cb11120f6c1d7842f0f990f6e1c8859d165e0f6a66ec63b190615cc5464cdb8b3618bc26d4b5b8756101406782910132027c2eb828d0382003a41cc86b1072183415f8b5b0bbd2bfe3068afe9137226c3d44721862e054c217872117b932664b88a3d1931335e42e82b70fad037640a80dd076e206c40c83ef080631da55fc28d157e0a2a652cc8910b52fee3ef83fb0fa90c46644831097ab216c1fd884893e30a94144893d847e3292419cc891075151e107854681bb205406e83b704ee036c40c87e5103a140c4b887830f0a1e3438f88cb11121c043a08833102611942fa82c7111a20441fc880f062e0f0c49e83c907362fec56d488d885a276a419c81d1196175c06783e307da2044191842d1066117c1ed839113e120ce50087e985c2121206ec0ef01ba2052036c06d0d3904fe66b8bd481bb1f9406e813f076e1fa41fc8a150bc61e0c3c6871f0e82204c232836d058e0b1440c880f0f9a240c18b815102a615cc230867906b21c321b6c8c306d91fa640885ed999a204c2ef8caf1032184c2ec8503048a0aec4ed8a49083e21f45ea40dd8142037229bc61312a9037609f80dd0a6e1fa43f78ad1147a25c229bc5d9076e17b415d82bf107220d4419850313b6107c29b887d8b5225522f6c5df0f06232c409846515a221f431f40dd827e176406e810305761f94109c5df11860752081c613054a084c081895483ab0db440940fb8e5e2f3206ec7e50c26) (ReplayFast.packedGroup 6 0x2cc41b48ba2808b0064022832707da05ac2a3885116b6213a2a3c81b0a0b2d6c19f416b82d62162022c045142a21ac2828844808b00640228405077e036c07ac0f50bbe206a07ac0f51031089e1bf8b590ce21964113868100020312022c82b008a20821b0c2f311fa0d8426144dd80e61a72263c465085a289c2fa4461894e2dcc275800b02f21e4a22dc2ed1226130c4dc84c106c210842cd84a1094621a4384863b046e1ab40dd434984f609f405f8652868715a40d584e8867f25c43c1871f11962f744a7831b0c12182c66586f308561c1a19dc2ed065a11ec4dc42278f0a2224543864e840320bc309879683971b1c4658c8c82d7036c0b583ed11e220943f781a592e2060628182c301e905ae41087eb108a0b0c4b88a1501e904ae16182bf103d03d63c786bd0f06232c44986c7036a2674111887904e225cc2ba8469018a19fc3418b6b082a097459040458ada28ec3b5876f0d8e224c4618979145a20b200fc8931196136c2cd8af88033007c0228019195204ac07a82910ba221840b58c19044d05ae14885d1109605ac5ff883e82d732a407a88550522174443081a50bf904ae02282910032174400f80f517fe234a07ac2910ba2261200cc019102903b614885d7019e248c020c09b16c5006640d8045003e010400c82911026020c05880ed110d020e0e485d514f901060208cc3008220745ce8c790103012c54840418102020c02040ed88ca1c7c46583c50b3a17ba048c51f137e24e2041c04501ae1f32040c01f008a01042ea80190392020453e885b0192020c0508850810711940e485d505220e4c45a856917da228a040c0a10de900660e485d50522033c4e78acb1246006400740419036020c04080410bae0c942d48045003e024423288190f9a118424f84f502a601242ed87850f1a244c3a08489090a0dd420f834305ce192431284bc812302440204083810201042eb8325008a007c041886b10ce216c60880f519122114056c04901d9020e04080410bae0c94022801f010602b4024881701db0c042958344815b175c39140918bae204a041c0810082175c19280450522007c41a8723009214ac1a28943060a003c06480fd0282338a040c0410102206c04185d71032204c27a85db0f06232c32f846511961c7c04840838bae01141488082810301042eb8325008a0a4400f80810092026440b852b068a250c3024091808a012404880b10675020602085d7008a0a440408819101e151c4094091808a0a4400f85a912ca03f422d871a8083011414880410122206c40c881309ea176c19f8782812301140208291003e033c0958315051a06ac40d8819093e13d42ee88bf09b9020e40d8819101e204c27a831708ca03b42ed408190d632944224041808a007c0e5874300820c9440b8049052214ac4a18347068a0c1400780c901fa020c43f4041803e205c1488049019e03f44d7816b01020244020809b0301024629582910092033c07e861308aa21fc0408083008208041a480ad098e02442da4743808a0a4400f832302561c8e409846188ca118440d41cb808a072c40b829100920264295894317d5072e0228291003e0c8c09581cb10ae219c43288410a8f11942a0c50112e20c5c076c0ed0f050f6e2b0864907b5072e00f804505220c8c09586490396206c4db881887b723fc1b4c62d0c1e184422c8352854329940e5c6130c52189c2238ad6829b0abc41b4045808a2052076c71f05420f6a022c0ed029a225c32387e5003e03b40a681cb0ba20a5446e804509aa204c5b0878108ca0da432f87ad0e822fbc0a983b781421f321b4c4d50ba20a5446e8b6106fa309440b84f10c2602843e6815317de1cfc3958a3b0b2215a42a485530ff6324c221845306a612b42a34045808a07da19fc56d1126232c6348b8f1305011614a85d1103231dc05087cd0c26237429388170ada1e0440984f1056627c43fd82bb05ae0b644c180450f561ca43958c690b16163c0d5854906ea0a343158369019226541818953001d072e14a80a3013606041db414d8fca007c0768295029a30942e885fd09aa13c40e5833f101a0afc4088b610f02205c409865f07260bb45de837d08ca1ebc3d68a270dfa1d2c5b48b1917d2222c3a08421066625d41728c4f183d0cfe2e882950bfa309426a881116c2205c409839305da245c1be846505561fec21781d5982e1f320e5c5210ba20a5400f80cf03aa1504146414d839620642e882950bfa20444098c77029a149c40b41cb8ba20a542fe80cf039607544068323067e183415f80fd02821e044558cd283ab174414a812b819e28e2076c0ed1029040e09583c481db206c3f280ed18b633b43e6809f013231ec00740ed941a040c07687831196197a081ca0d01da1e343a081030142184c3e6881302a60752081c61301da2044409878511120e4c67240ed81da175c08180a10146026c1ce800f195e17b64628391895e2062081c0cf0bae03b400f8a0d0f061e14465888902062044657809f0132003c40c8bf305762034306863d08be0f541c885b119c9040e40880cf01da007c08188190bda1f32081c78511121e0c4658613019e175c00f809f0132003c08182bb19ce18f422f83d50722339232fcad31019075623281d48bdb1e343a08153119e10bc22f8a1f048b274440740ef82721d0c15340ed902a))) (q (ReplayFast.packedGroup 6 0x1c04445825f05ca05240ad818910262f741a48a79153106261df825f10320ca453640638c32150c16180f5008a006414f8781067620640e988130726018c40b850b177a1adc36588b10e960b0443a8bdd017e0a8418d86f30da60ae4285818f0aa6062458184c285430b0c312837d05da2fa458c815b0556108460a4063894e0a8404f80990b9a184c031800e85430c8423041d38c260d9c1df825f06760ca4079c819101e2d8418f80ef05422a7c0798911068e0d1400582ff1392074a1b3c3bf0f020cec40c8aad0652203a19dc2c30ada310431f43298586145c312837d17d205240ad8b690ada15ac4a6867906fa2aa462b87390e7a232c37e863d065a0ba45e642ef820a327c1a9406380c616d446d83a902fe220a150c5cf153e14844ea4269841201a2095c1b514a903d600c80f502a604ac3f387ed0fee0b0c21785df0f061e3c3c686c71196222c3a0821385ca233c212848b08d22f940d2c233046a05ae5c0827a80ef11944674027804e01da095c81b01ea196400c8111105a0adc4178367057604ac30989550826117207ac04501b6150c16180f50fbe1f243ea89710f061e143c688cb11321d040b587e10c0610b42fa8a010c76335c0d2845f08c611a43ee81df0d3905ae07a87d50fbe25c43c687410f0a22243c188cb0d8e150c0b587d708ca084a0b5c0450a8603d43e487d50fbe25c43c288890f061b1c16180db077e06943ee82690fb6143c150845f08d2077c3e982ed02d607e428287d085431f7c4b88c630c0216743cb89d884d303d406d85430f921f7c3ea83bf034a1f744b887830d8e0b0c00c8aad0fa61464134846902d607e43e88613174618143e542698fbe25c43c687410f0a22243c188cb0d8e084a113c49f09ea177c3c289130f06232c449891f05da0bcc1138a9a848f056c12c82e4844f18243178cbc84270b0c31e89730c7e18042ce86090c1609ec4aa8237083e120c24283ad06ae092438641df91961b1c0ef42018bba1e1448987831196167c2d1826f04e2178431d84c10a6a0bc20efc31f143e0606058811a82d71e34380878f111606c40d6815108fa11ec172825d03be2a920a8c7830d8e1e343a0878511120dfc113867104fa2dac2d282ee81eb1f9440d85430586084c3f2881b01ea150c00c81511022036c1df81a5058601144b887830d8e232c0b58819063e046c0588a1f08be337a0b5c9710f0a203c40e82a1102d054606d83bf034a20440a884b518f2206412380f718b50546161854681eb1f9440d8543077e0b0c02280db0bbe1e0c0c086c7119603d440c85d3063e046c0588a1f1262117c2d989730c7e289413d411b8ba603c413e81ab0b3e25cc31d845f0ad209a2077ca1f01de24c207ac8110a86046c49582c30bbe1e0c363878d0e021e3c44588cb01b60efc3c280f50ba6203c0a888170b5e16c430082ed13720cec31d8481035626920a8c5df0f0a205c3cb89b88237206c06d83bf0bbe060400c811b029b2ab440c411b901e177c28c816a808b011419483fb02361f6443182b3100a2dec2f489550c26053208dc32907f60fe41f183ab008a00641b6811b0fce1fdc3f787eb08ca0b0c0a98c630bbe167c3c1878f0f1a1b1c38f888b0e8209ec16082e502a20d641198bcc8237006419483fb07c60fe402283ab06da046c0a982010bde054c16186f588ca189612f88df17dd17be1618153120e216a100c6251089046e0a9882d104a2084232851915e2046c3c6881f0e82121444e820086db1f3c5fd87c90fae1f4c161836d15e10ca619488148a0b184c4aa841f0769131e25284da86531f9402280190a0a17641f784030652131c37a82c30bde30b442445ef82a60adc3a1885c898f1f3c5fd87e10fae1f4c16184c68653332420183ef0e360ca41618823104a208423288cf0e7622242f789bb10510ca63a981530f26212441d84650eba213c230884d0a2220d436e86df0dca1b1c38f88cb12261d04160894f067a25cc0a884890692166c1948191098120d60a988c88f27054c217875b0dca1d04467846513a220f23adc1530eab1e04172475382a6208c4128743885e1194391c4850e8a222c464471b9992100c1f785d90f9e2fec3eb87d3058611941c9875d0fba11843ed851105da097c1be8bbd055623945af42498292092237ac2b7105d1a763e9837f06d119660a986258586241a282c0450a0918163ee85d30faa0ab448b87d10fb6184c4aa84a7118a0e8c22ec45d0c92331a282c81b0a860b0c30283bf080a0c9c28288108c0b204c1f6881118fe1f322a1c0191015011605088150fca011400c840307de202c2a1881310220b0c40784c7103911862e6851b08c1150e4058cc908060fbc40886190586204c2328393101e1d7440c85cd0a8517be410834f191220aa22dc91f08b501163f28019186a0112150c42d1371011602282a107da17bc424885106da25c22f7c3ed10360c9c26a833f10250a8640882a110351206197832d03be120417242a185421464407433b84f603c44b980b108be2d5419d42278f1a1d0411342a18542151e4b8878d0e821e1444c87831196203c40e8603085a280431d837f08c611a41b4c603169e3052150c80f0032011440589710f1a1c043c188cb0f0a10142e9816b102e26e420f853112aa16bc3008c630c762b7c19d416b8f161cac324837d0542) (q (ReplayFast.packedGroup 6 0xbb424f85530a9615443fd8151013e2034007860d04da2bf40b787a70f5a244c13986c50e0213041ca83330e1a004c32d4151823618640268bea80eb0b0c1f784031992204c40780750c02253c3d6872517ba0c5c40c8523138901d6409839308ca203c469837d0a4617341a7881716320bb428482ab16d2107c210862b0a922de42b4856b09ca1c3424e8249192212f202fc30d09a50006000881080bb13d44f140018a86017430c802703b2036c40d818d048a086403a841f085e21f43e683db102e0004137827104da203410080110da9000640989710f1a1d043c288890f1e222c3c188cb0d8e0b0c13d827d016208d455486850d52017c06281b5000a00040ca83b105da203c0a8845f044e09fa0a8c63f046e054202fc05f08d2054211ac6090942318c4b4877880eb206c4b8878d0e821e14444878f11161e0c46586c713d60b0c03a82130469091612382448543232c161859f12e6337422f827f83be2062123c41f12aa184c53242458586206c4b8878f11161fec123878d0e821e14444878311961b1c06d821313d608d613d834904f9084e2348c6c83270b94245823517c9063616189710f06232c363871f08ca0db40c682c102b60a820a8caa90492091203ac15b05ca01d4245405d9022206c2a1805d080a0c9c0c9405d8a860b0c4b8878311961b1c3c687410f1e222c02e87cd02a610bc109405d87da203c1df8543058625c43c188cb0d8e1e1402e802703b2036c1ed881705da09fc0a8880d04b3027c10041518a1a0bb416189710f06232c363878d0e021e14489878f111618340fc8b0518c618ec0b8823712ea05441bb8aa9066625dc33c42018c320134547405d8a86017420283271036064e409818d92e21e0c465871f0d8e0b0c232833f17ba18fc4b984d704f501762a183ed1036009c12c89710f1a1d043c188cb0d8e1e141df82c303b2036c10088890ff6203c40b82ed04fe06340c98b3500b9080616189710f061b1c465827d12e6118c2d1878512261fec407881704021434176833b843e12f2100c80f102e1434100425981b60cec12c841f12aa31d43088ad684b30b0c4b8878311961b1c3c687410f0a22245ac8259069227ac13d42598f1a1d043c7888b02b60dfc17282590ffd0d261d7859d036a18ec341823708290cee16189710f061b1c4b5827d0b4a20343c288890c26339202ec65b0caa193c34180c500be01745ac8b250c122aa213fc50d1226116a0d6c55304b609fc540411b852e173c1d280cb0bfa25fc1eb4027804e205204cc2c301320cea031c8cb0d8e02c41e7811a80a32e7c31e4027804e0d246614045874217c2013c7e5008a018c00c88131016119416180a108261f3436e86e30dca054c36388cb0e8225cc4a7863f04f609f4304860b0ae2097c0d680bf018229dc2438433182a1c243288051004d0d9e309839f07420624401820f14b218aa0c4c2a503120aa2111c35315ca201a022c063008a02841b385cf073a006440582c308261b7436388cb0446206422e87890136003c1e9880d0c1a17ac4b5445d873a1096221845318f9088e36381cb1416088a209c75b0f990f4e25788c486db1194161894918c61e0c3c6859f0c12182c363871f11961d0413d82c10c7e122411b8a76830324c418f818086cf1f9440d801900c6202c16183b7141a054c3c7888b0ea90d2605080628653192462a401f8ada007a189c50905da328419642ff982a2f3431d406380c61f92164c63f0c7a182c60a42a18c7e18f42b8859d16322f32122caf705c9090e2ce8bb284572f3436241b587260e5c0624063808a018c2a18811036a119422f8153085e08ac161881910261e0417286dd0dca077c3a0824484570b0c04c41b5902210bc16181530e45062609b810e829b097c5db8ac313a103d62b6825f08ca11a417282f50dba0df41c1837b1126232c450859b19b903ce12f856d15ba0b9204cc1b5029a167c4ce40638f9a2044031854301ea03cc022846908c60b0c12f8647103a180c216814d0132205c285854f11ae18742b8879d0e562a8a0a6c56d09fe2a6c0da88c710f103ce031854301ea0b0c022833b0c8e207440c8603085a28043d3889911de08e430e409991de2062031c81101ea150c022801900c602642328813101a09b4161860d1506097c234846301e6053436686c70d961cac36e87a905ca18ec0ad847f0ad6205c474850b15a905365ae82c312d602c422f83d3062a206450f8ccf04be203c40b837d05da0cb438186fb11160a82079c465101a2d743cc825f08be0b0c0a680f30d9a1b1c36e82e508fe052640c880f0a360522079c80d055a20344b580b107aa0e8c1e98189064613845f18353062615ec56b87fb00b2090c115409980c6119407a85430586011400c861310261e04164881701321b2436381b50dba03cc150c2e508fa26e204cc613102e204c04c82a101e6245c3fd805517d50b2623288130b9e1e0416182c90d9a1b1c36e82e508fe06d440c851b155a052440741b58d961ea43668729036a13fc66d8a9a8593173c30982a11032129c28d8aad0b6a2f8c1d1835315ae25b2150c2c309aa26744bc859f0eae074e3d48cd28313173c4b581f9016206ac1e983d5064616cc4cc41498a2e2a82031c0f50a86018c40682c30c1a18f43d786d103f206ac4b580b104da267416487ad0e4a) (ReplayFast.packedGroup 6 0xaec16182bf101620342e882930c260a941458c95135a0a9c09a8093027230141df807506fa00643e6810f132a02bc1a88c931902205a00cc293077e01d419f80190ff606b440b4057902a0fec10187e508fe056402b87cd085e017c39c87450e76232c445888905ca33341da826305ce02ac40b8ac115e60bcc2ce82aa815714a42b08a2280bf10bc0ac80dd119e01dc109848b0652274422f881300ea0e0c40783eb052614b440581b70d0e2b9c4fa4057902a0fec10187e508fe056402b841f0856108402f87390e8a1cec465888b12260b945ec825b04c60bfc3fd82ab08d2011c2cd8be10c7e2ec440b405f902a0fec10187e508fe015c210842b083e04440ac80ab101e017c40b8181101a100c3d7888b0da20b94150881308ca30a424480bb0b0e0dfa150c15918020a4c40582cb12d607e41bf80b1035613cc4bd8818830320540ac8619053e184c649854905421b7436f871f1196244c605881900c6204c2328393078a253c244863f017618242b88a7680c7232c3638c0107d60a4c40580ef00c60602150c15905ca0b0412d82630f4e0ae424089130dae11a432b84890b0e2bd202fc7e50a5a20540ac804700be1fec12d82e50dba1c7c465863f0ada20642e6845b0ecd02ae40a83fb04061f9423f8057084210ac20f815906fa2fbc22f846908ca204c02f88170a120bb40d687fb05422034306837f0dba1b8446586fd01560aaa1bfc2e517b20b0413188e90f4e244c57a42a18c26324c22e8235164d017e40a84651026117c3f2801914ca011e0d183da803314a42e78619008e117400c40578222056430c82a10e721d1439d88cb1116244c172824d04b6098c3fd8057064e100c14f848108d218fc61c8be10ada16042cd8819097e2f6c40b4057901e0dfc02f85610346015a1bfc9b9102d0a860ac861901ba084c242848b0652274422f84650706203c03a88130a5a0fac14985cf101606dc36e874705ca2f6416084810b0e096c33887af04da1fec58086d104fa205c058837e836f1b1c46582a103be0bfc13d81b7103112060ac82e517b2096c5e540198c262b5c315845906a612a400c8945001d11fe40a83fb02b2206c4b8878d0e8203743c7888b0f06232c19482c1057e203423dc6130f2e118616382c302b225c43c7878d0e821e144448667090a122c543846507062b6c34080c701c10b0617282630581117622386a68807203c406865f0c1a0afc55c85cf07d618ec669863d16c215a418f88e708be29a2101c001040602a21d4c0f51029080e20183fb03b220543c083a9083e10ac210845d05760b0c15f82c7058a202c40685d10c260cfc6498549148e0a9c152810904062e4456b828f102e02c42858c45154609143b6445d883e07643c08159115a2ad436e86e1101e1c7c46586b701e620645b085cd08b61d9c40b850b03ca06ac274856905ea11ec31f445b862a0c7c5ee88128753000440a83fb02b207642018405064e1e0407a82bb05860afc405880d0ba2184c5c982a7067e0a9409c81090ff6104c40b850b0aa608f440c8b6107520a1454f43a9875230143678bf308672ea410a42858ba20fac18f8a1f14be0f441428a09147d104e2938ad70c56065422c817b06a6003c2a28aae880b1e0440787a315da274207ac1d90f0205644568ab50dba1b7c372880f119622243a080dd091612141ba837b0706119407a82ab102620645b0859d07d60c7c50b83ac880720541fd81591036177c3c6874101ba1e2c395878f111600040ec829d0806107c3c0864905ca14545ec862d058e152455144038bbe1e343a0878f111607640ac848508ca204c3c082e50a2a0aec1618c53101606ac2eb828887f700043db41a9894e06a21edc5290ac22fc21e9c2ab006e1824326866a879f184c31442ab8c760aac31e438f989e0392079c0f501e50dfe1ea85b3126903d627f80f484531574107822886ef14b42bb436d888e32e216ec67906922a8c57782dc8693142428588a4867f184c11a82a702121da2194c42b06f6122a186cc1505fe0b24129847b17bd0b065ec82e505fe11a457b42ab88d2305213fc613046a09260848352848f12a42664245979a23a460a84a10d3108d622c82278aca18aa0c9c1930c7508060738bc905c9075e30584630fd218f20cac52709a613341828b4482a300c432940858ada224c4658be68003000440a405f8a5215840d1805e803312a42ac8a068003000400c8065903a009e15b83b680330004013801902a20fec14b8599010a063403288d282a3000405087cd19a20acc30987fb12aa110c229815106a5019614b83fb009214b44f9834705f601920c6c0850b9e30045cb88d9185604f423a834d0886058e5c18bd082a3157419440018002207415b80010f9a31e440e8c17173902164bf892c800300044084065871e019404281d700fd046e284855306fa1e9203ac8131802203a000c54305860004013829700ea054c217811b18ca20640a88813130623b403b41518b9e3004615880f102e274417687390e76232c4448a1119a5046e217811107de100c66487211026203c40c839300ee0d3c39d8c27102d01d62a182c3004e000414b807518ca20643e6811b064a204c46984651306012429689f30f5a0d1c3928365071e19040b18bd682370a5c2b685cf1802046c2fe8c2b101e13c440b837d0a76))))) (q (q (q (ReplayFast.packedGroup 6 0x1edc009847b103500be30982a71462184c084896704ce0d4a009c0010f6e0564045881d00ae061c02980930fca011c0c9825b0dba1b8437186e511961a2c395874101ba0ca402f841f00ce039c0098037070600bc627858d101e11942b688131032100c3098062806f0aac186860908d219345f7866b006d019e2a485530c56205c2d788d080bf0ca406e847f015e1212023c001011620743db80930fca015c02981590ff6017c406860d0166107c210842b008e205c03386dd0dc2232c345840316920aaa033c60d0fca05641728bd904c60aac3d787ad0f56199c36887410e560384073801300ce11a416580bb17de202c03ac29300e9019e4748c15114a0d242a5806681670564121814880bf1fec02b80010f6e022c40e805301261f9402f87cd02b20a7c30982350166107c210842b1926011c2a4855d102e0d4c08480c70dba1b7c37086e311962224345872b18ba039c1d8801305da12e44c083d2818f05641728bd9057202ac13186d705561b0432b87a70ad6128434c8173040902ce0ac8243035a11fc24040af8426274422f8465101e204c03a83eb052606dc405405f8fca0564217805f04861cec22e81488127022c40e80010f6e015c02981d902b21e0455a80f3115a203c40c8b610dba1b8437183a90b9a1c7c465868b0e56107c210842b08b6100c0148c930ece152440b818b0a162bbc4c08aa9061a196c03bc0b30951014e3db80530586202c2e887e505260afc40682bb0512072440c856d051626b464a8613058e0b143db8159054e0a9409a8c0500d20efc035807515b619e41be84fd0d4a01dc10c825b042a163c29987751552256203bc5d10fca0a4c1be89ad0516184c1538093001e00443fd8199067e02bc3e640538586202c2e882bf101a184c15d8159054e0a9409c805304aa063c40b82b30f9a2e4c0848ad70826324c20f80c680a70aec15f880d0c260a9c07f81d9058e0b140ac87fb067e29243e68781085e2eac02987390e8a1cec39f86970cce1a5435e88890e5600a454580e7022e0ed456d81e105ba0d7c3778b1a80a72eac407842f0586202c2e882c7058a056406e80770652122c409838314ee0fac56d867107aa1bbc336800f00a6004438e8777076a0be42858aee829b05342ef41d78c122d420d6c15907f5064e0ac821b05c905360ac878d0e8203743c7888b0f06232c0d6842b058105260ac847f07b62f64337866b05ca30e423181490e721d1439d88cb0cce222431d80e705d20ed20a4c15908fe0f6c5ec89d106520b043d786670822039a080c1dd01cd03d63de83150661022e0008603085a1edc0ac808b01ea206c0c985de81eb1864323842d0c0600043db8159011630e423184690c32150a045c0010f6e10b404584611035022e161880b01ea00043db8057030e0a4c3f282df0116205c161880b0ba2056421686030c32191c06389b50a4e204c5b283930afe152438c8a4509a5031e40789d106fa053439f856d0291022e16182bf02b210b430181910316022c32a8275018e2d941c98465096e12143a085a6818f180c063808b885a0e5c54381010e2a1c64045879b0ef212dc30e40c78316064416182c70caa1a0c063810081eb00043db8159085a180c07a881b0bbe29343c1878d11961d0410981d70916064c16284e081eb03d43f2842d0c0600043db8159054230e4232846308d2186403a80010f6e05642c389d081eb10b400087b701ea0a86161880b05761744144805700021edc15087e5039220640d5842d079631ac40b43cb8ba218641e542a18586202c15d85d1051602c40ac842d0c3204041508816820310b408042a18586202c2e886470bf223842938819101e15b40a6410193821a244448c5909760ed202bc3ab00ae040425741e3916625ca080c81d085a00042cc82bb0586202c2e8864702020a4c6108289102e06ac0e48c6b1031040640e842d0f6e05643f28405057e0b0c40585d1058a0b1c15d881d085a180c0ac87450e76199c35e888911322a1c30e82b705be286c0f18cb7169e153420a82a10d260402202cc3d08ca204c3c084050a6a151a0f1c0b1018e0a3c34181ab082a00b40f14599903a10b430180010f6e056461c846308d2191c2a1c5430b0f207430187450e76222c44c816d0efe18722a1c81d0c061edc216815918721194409832913a2150c4078547936a205a1eac3a501a20f52069c96501a6255a257c00100ae12ba2a1c6031872118c23f854f0556251c30e41939872118c3c1878f0f1a232c4458741032514ee019851903d514d621686030a9e142c30e88d70f3e18dc3a08c3c8a0b0a3c2ea85d710b113862a68a76895f1edc40e881b02b2180c21685df0f061e3c3c688cb11161d040eb84610327084c0c9445988b21d22254c9a705c910ee2ce86090c1610ec4f743db8dca1d040ac83da890f27b41bf859f164911fe13183830d1e0b92174c01504be30541748036848711a410982431871117644489ee87b7122c06e86dd0dbe232c44483da87f71b7436f86e5119622243a0848b0706122c06e83db93de2c74155437f96d627b2150ca8d11d22f3424283950cfa1cea101c6290c261ff2029c6670d2a00a40298116835b1e343a080dd0f06232c3c7888b09160dec16041818b0a18ea055c60d0c12182c15c86d90e19015e23f82030fca20541fd800100ae) (q (ReplayFast.packedGroup 6 0xb7c40585d119090206011808104cf0a5c3db4081903a008c00980810f6e099c40c408189aa0adc63c87b701021f32133c40118c903ce27e80f284872a6c46389e4846b190c30981ad0c52189c663843f034e08642b3853f045f0aa40478188842711342b2862c841b06b461181a683ab075447740238046004c0f0c64303c21fec0d3880d193a1144101ca5b0449069e3fd829f0c2631541018cc70aba069a0f0c219056629943e681ad88a20f3a0d3c43f06a5066632187b70ba226c20c9c26d12d61c9c365849d0f52286427240b581e209bc0dd4089916e25aa03bc145168d012e59f8b3a804720743f2819901b6012c26a80130756008c04480770532077203bc25f0c06205c2a7850b00ee2ba41728571028a05540c98369084e187203bc25f0a161b8c39585910dbe244c591820d0dc21adc3018ae90ae2064c30e8427169e15ac009847900ee1c3438387090d621c4405a8b3d0709064e285825f002611e43d0879b0f3a222c35e87190e961cac1728b230b2205140aa81ad03d201843578193037902d628586dd0dbe1b1c489820d1646194405a827104f9064e3ca87a10d8e222c35e82e5168205140aa837f0ce10226025819900460ac44068603056e097c06d85cd00260eac044851b094e077463c87cd00aa047c27584e7062a021c2b4863b0f5e1eb444586bd0e4a0b940a082130a92132c55d8187034e1e8c0078691066a064c0f042138c0618ec3d5872b0f5a1c943d3889915d2145c407861d0b1a1a4420f837503c3204c24b839316d9047e02a81d1050221ec6598a3106a6113c02c856310ee047c082c08f001d022611c82770562203430182b704be1354009847918f21f3440b850b15d215a42b5857101122d3c30e8427020a299c0c88076820b1934387825f101e04144748385028a16445cc82e4820b01ac0aa802d12ce0b942d786e111b61adc4f340898a16097c3d0879b11161d2c1728b23028a05540308915042501de301825f0a162ba42b8856b00660bb45338a9503160de41c080890c3a109c38488e90ca2051403b40898f2a1e843cd88cb11161bf450082e5065e28a40a2894c8047066402582c310160afc40682bb056e004c04485490a9e205c28d8abb1282008c63c87cd00aa28c4659800f06a6064c082805903c20a8a06fc20910f5022615f880d05c20b1c16282c305760adc12f80df102e146c63c87cd012e01545188cb306a6158c55d894115d621dc0c382e7101e0c8400783bf0112145c0198a95070232c44e540df85c20ad416382c505860aec301825f0b9a135400984790a1608545a7861d084e04d4016850b04be173426a822f03560a3c05880df0d121a34489872b16462bbc53a422f805a07a435d89a91621085628587a10f36084c333874b03562c8c14781bd01621abc61880608427142c3d0879b0f3a1af438c874b0e562d040f48b230b2200b40d78671086e0bcc327839707650786104887b023d07762e68c2502fa0756043834e835b2c740d741998f6e0ad415882b7101a05360ea87fa826b0b1416386710d7e0afc12f8c1d182a2bbc250876b0eda14e44898bd28097012c40e410191122422025c7e5103204d40a6829504be180c009847909fe15b465382b518f21edc0258a9b189230bc3d787a70f5615342aa861b11161af444487290e560b942c7814502aa034c0808b3f03d206cc33888e90d460e540cb8017076504060ee83af0b42136a069c4ff04be328c0f581b3035d012e40682b70f9a012c3db860304be13fc2b685d100260aec1708a31020206b42a4854d0aaa186c0f081870332163c3b5877511962be4069806b005a19cc02781b7845e08b4104826a81a7117c15d8a31058a174460e81b714521024409835307ce034c499838904d10666109806b0702259c40785af0331084e1ba8603183a06dc204839515f20d4c3d3844f00b21c5c1b941e18f6e15b427f825f03c2163c3b5877711961af457c87a303d600b460e81b708120e1c1a941e1858e0b1427f825f08f20dd40d781eb0d66232c57c81b700d60e044b3880f0b5e185c29384cb05fa0d4a0dbc45f058a174460e8a290812204c1a983e707aa113c02c83730612003a0d7c02d0066277a0d6c2bb0c06097c27f856d056a162c3b587770eda224c33386bd11322d3c30e8427035a2b8401681dd098e30720d6c2c7058a15b427f825f194607ac0d7802d183a19c425286990d7e0812080c4ff102e09e42a7858b0ed61ddc4498667020231a20ccc5270999064e220844f02e70bbc30a8352826b1f9409a814d9032026440541358fca20640a68ca7101a20742e88013026a32fc0be84ff056a180c12f87fb00962afc0588173101d039615d82e105121994072417d87fa149c2fe41738066038c343868d1196198c5ab8cd2829b20740a4cca7101a31e415b81d50f6d04d612f8c85102d018e407831709fa018c4eb8bfc80bf0a2405881ab00bd03ce063855302fa1db2063c25b176902ce2e88401185502be54d8a3d14590256604878280af13e402b409387d228d2045c1c90ba232a41f38087012a301a033c3170ada13f4562858f0b1613641ad8381094a23a202fc56d09fa017a031c8190ada203c02fc317141e2e9c26f4057831e154c11e40478baa277201bc1550ce1004e40a80010f6e004c40d814d0116207415f880d0002) (ReplayFast.packedGroup 6 0x145425a825f05860b1416382e1005202240f481eb167e065c51081bc8113180c5a7825f005a00cc0d7824f0b22163c377861b16360eb41ca83688103180c0118a0d0f1e1e143c586bd1226226439582b5169e022404088168113180c506878511322d3c44487831196241c31d863d028a05542b58571010f2c3447440818a2a097c04040378fca00dc25a82b7056a0ac43db880d0ff61f3407b8a90806f097c3018021003a191400980230a2a28343c1878f0f0a1e2c46586bd1226226439582b7056a2d3c40b87b70f9a153c5778165006e2cbc5178591083e2a9a040caef006f0b14161825f0c06153c5178b230b22109c38686b1037a07a403881348047007440d4021803a004c23c8021096a008c04087f910de13fc12f8c4d0ada1e0c3c7878b1126222c35e872b0b1e162c1ad80870b36182430584db0e0e19340d980370eca0b942ab82c7043e034a043c56d09fe097c626878b0e56162c2c7835b0f1e199c3c188cb015e320c16381af05c2039a040c7e50ada180c25a801d002611e427f825f056a206c50680af0f1e1e143c582c5058e199c35e888911321cac5a7858f0b1606bc0698b3f05c2186c0148a870c95008e40e801d0c8a008a03ec4fb0586025465540238fca15b4301801d002613fc12f82b5103617743c1878b11961cac57e8a9b15f20adc2c782bb08be0dd43db880d0ff61f3451881651966126422783528043207400e84d5113e15b440d88170f0217742a7807c803b0074040801307560084321817510320c9c0ea4021803a008c0408529103220742e684a7173a31e403c81a311c62aec1b5855b06a6008402fc617112a003a00ec023010214a4009801d0c862dc4610881300be202c16180bd033220340448afc80bf14a413389370f6d007601180810a52004c00e805f103a203c15b87cd056a1fec5ce81a30d6a06fc269819505fa05ca02fc0130046020400e805f09aa14a41928087102602cc40e880b101e180c1fe8cd30f5e199c05e80b51886038a05ac1010f4d02ce02f8c34810f1354192805f0a52099c40582c3103a1edc4078603080217fc0be804913e6334c4b785ad068e0bf418287af091e124424986d101fa0ad405880d9011a1fec4b580f1083a003c0d1880d0356018e5bf835280bf02d4407401d89aa008c040852900260c9c191801d01b6017c2e783e7131615dc40e82b50ff6068c03185b301a9018e0df84cc80bf007402f8813186a135440e880b0c0630cc4598cd280bf008c00e88130526174406d832709aa20743018acd00c5007601180810a52004c133801d0b9e0f9c2fe401d8046099c19380810a52004c1d5805f10260c5c3db84011856207440585ab0c0613f41618bfd056a06ac3fd801d03461e4202fc02304ce020400985d101661f1c3df860309fa017c18b8acd17f90206040881680bf008c14985d10576017c1454081810203cc04341758c86203c40c83fd14e5021e009802302ea036c32188190b9a148c04585f716e2202c0438813058602f41c98199101a18340c94199835a069c3e6825b029612a2079c0810332004c3218023038e173c1f38b710a5a25fc4c5880f0ada03cc3fd81a7101a0abc3e68451178e084c1a941c78026071c4098393093e1354321880b0ada13cc100860d041a2032100c2c30c86334c39387ab04da1cac40680c7034d07be29688f8838f004c01180b5101e1bfc409419980260204321802304ce27a400980230102071c409880f0026066432184f7062e202c1618243010a18043a386270a92271a0e3c6430bfe1eda040c08118b505d63db881908020a5c6324081902e020440e408b8526022a05ac3fd06ed0206040829f0046076400986030a9e08041498269056a31e440c880b0586071c3d787a70f5a1eac44586d111321c943958b4f0c3a107c21381ef04c6094c05a8175017209f407885a304de06ec35586bf0e0e081434d417580c20914361820504de05d413d41f18e0e1aac0dd40b58ad6305438380b90d5602d413e41ef8c062d3c149880b0586148c2a7847905ca05040a2815506d2162c2c6850906ea203c1c283fd0e221c3c24b87070cde117c29982310e6215ec40984ed063e07c20e3c80b0586008c13488190a46173415b87cd0a9e180c009863b140215a42b5857108be09c45a7861d083e109c38386f3006e071c13185830b0a0da4514812d10260c741f381ef14d6203a0f7c2ed15b20cb42d183d90df1071e16188190046004c17286dd0dbe1b8c38f89130e56071c284880f063609aa0e3c5230b9a16441408375092e21ec0e382650412139c24e85b3095a07bc3b1805906a500de0a2803684e3117c2b8856910160b0c01188190a46004c3ca87a10f36222c38c874b04ea0b941318583050232ec407827103be11bc40942818b9a0ff4043880f09ca0bb461f42758f361d2c38c879510160b0c40c8013028a055413882ed0a1226f2138c71f1016203c54c826b87fa077c436881284d3153c3018023002615b4279849f10160b0c54d87a70f56244c394872b138e12f45fb8589101e0b9c18a83750a5a0ff41a042018a9e020406d80230026080440c8afb18ca022c40783e710160bb4284881305860e4c1d8891d0e2a168c33442018c06008c26a82691892334c17187af0f4e1eac445866712261ca46398a57030e06ac10042698586))) (q (ReplayFast.packedGroup 6 0xee2047c08f05c9025627884fb0a0e02aa047c60d0bba1e0c3c588cb0e560b3c31d8cd3161215a426e85910a9218ac0e485d5052216bc4d088a2809b007440d8661003a008402b87b700ce00dc40d808f05b20b5c0a6825b05ca01a4021804d09e213ec40c86f7127101363db80370042004c00e805700ce206c04782d905ae01a4021806b029a0a4423c85dd0f061e143c5871f11962224395804d103217540e4828d0162032406780911026205c595846f02ba031a026c619012900de0118661004600dc02b878105ca1f944068a65055a1454010801300ce1f342288037101a18343c0802304ee186423c80570bba1e0c3c787850f16224c46586bd0e560134167863b161215ac26e806d0b2207ac59f804b0d561bc406988170aae2b94079835506a5034e0c884b704e6193a01bc0670f6e008400e80130c2600dc40d851509f6141c28980d30f921fd43f987eb05b20b5c0b284510baa129c1ff806915ca11642da838b06a6105c24b406780ce33420bec5d502f9057e2ea815e8133170404c41018b9204020cac29509c5064e0cf8cd8831b17140ef417d87be17920bac4f3047905ce290828482bf147c0d4414987d61a42095c5d70799007e2e0801e810b1704042412587c2063208cc5c71061045e2e383c6821f175c51c410b8b26336a080c4f9025503ee2dd811881ef171c3a640f3888e331206bc4ab0e1502d62ea8a5e812b11e421d8a9a806f019c0108057003a004c06b881b0bba1e0c3c787850f16232c44589130e5600da026c833012900de30c80370ff61f340268a90806f11e43e684510fca1f3412d82e50c2600dc40b80d90c5604242a4897d15220aa42c584ab02fe15b440c85d516a62464277851d07460c8201bc25b0c3200dc0638b090ae202d206bc613003a004c23c87c50f621ecc228825f0bba1e0c3c787850f161c7c465888b12261cac17287b10c3218ac2a4858b0b2215b42b884dd0f862c2409281210baa00dc59587c10f7e116457284a716960d4a033c01d00ce03cc3db881b09f6035c40c40f3903614543f240ab902e2064049c4a71269019e0108057003a004c3db80670566206c06b85dd10321e0c3c787850ada0214465888b111218ec31f83150b3a117c049881308de2c5c1728bd904c602ac3fd40df902e2c4c0d1844d087e08a41a940ab8c2617743c2891311121e0c46581110156113421f8353041e08ba055c6131626205c31585490aca15741a9840905fe10e41798b6e80cf0084309801d0026206c2ee878f0f16222c395806712b61e0417288a7022a276c40983e90156113421f8353041e28c415482d9132d02ae31585490aca15742c8835306ea11cc24b406785661fea02bc2c3101632d402b80670046008415d808f8c26004c3db829108aa011c3e68819011e11442b684fb0f1602ac659872b018e036440b4057857e203403380230576008400980d30bba1e3c3c2878b0d7a244c395805680e3088c22c880680af0b7c15d8613054a0b1c30c80710f9a1f942288cb312ca036440b805700d601a41088a9080af0b7c16382c505860afc56d84150d5a1b5c02b82b881b32b5c315405780ae154c591818f167101c630982a708f21ec43d98451196618ac2a48a470b2209fc1a987b506aa157c3e0818f03ca07ac54080711665034e30985150a0e1f243f98451054e11645728248816b184c26e89f90b21019e0338c34811f17744a484fb10b1019e01182bf004202d44068111058e0b1415d80130f6e0a4422a8047102620644a487830f16224c39580d304c6019c40782b307fe023c3fd40d392921e2c3958783112613ec16382c5002611e416f866f0e1e15b4033858b0b1e0d6c1c240b5857e203401182bb0042004c3098781016a01ac15987fb1462256c153806902160d4c2268226816b0aec3f285150bba1e2c39587851112184c16382c500260b8415987fb01a60a9c07f87e50a2a17743c5872b0f0a22243c786950f06232c46184790169034e1c989db0e5e107c2148b1311d22bbc40b40b5882a1ccc05a8b150c72034c60a8439163a045c1b1859081a70e54214840c811f0124309895b054e229c628808f021e01a44ca841b148102d62ce80fa810310ec31e8b0f01010086010881c810f18fc042859f0c1609f41e084708043180c0a480210046177c3c1878f0f0a232c445866711122264500863b169e15ac2b880b3161e021a059c15504c60b92010c2bf101a008401185df0f061c7c16182bb016613ec28385131016206440b880f039217545d0899f051e0c5440980b1141d02ce01081490046177c15a878b0e561e0c46582b705860aec301801d0c8a004c3e687fb1016015416f82e1016602d40c381a303da068413c800f0baa023414740b5946232cc1a980b5103207242ea8371051d02d6227878b0e561e0c465856d15f2163c2c5845f06ea152424c80df126502ce5188cb306a6113c02388190af215b457c858f08be0dd424c815f10f61df40e28209049502ae3db87cd0ff61dec54840958ada136c31f858f0366049426e4089843e07aa040c63b0c7a15c439640218042207201bc0370aa2154c05540378b362b3c2c884bd06ae02aa010c7e5006e180c010801308f202040118a0d0f061e3c3c2878b1196222c33386bd111222643958089120e18ec31e8155028a2c341b44089856a) (q (ReplayFast.packedGroup 6 0x2a7a03bc0050756036c08880a880e300142dc85df0f1e222c059878311961e144448667002611e401086190101016e05889ab01c626f465d81550991015e2a281830965012e2e286c711962e04493402980520ca406e850b15de1c1c355804b097a2cdc260404b8a160b9c1a28341004a0dd4128804a806f00cc13b8ae100961ab403b4021800a036c01085c10b8a16e440d880b103200dc3f28bb90116191a01dc2930392319c2918c950af612b40958c64806f316c0108005103a0adc3e6825f03b223342e088190b8a202c2dc881b0b6e036c1d5803700ae0ad43fd803b0a360524253834f101e0c5419c8517006620541f3811f09ce15a402d858b0a922aec4a0818705ce1e8c542832e80b71dac3bb876f0e56232c44586fd0b2e18fc1728331083e117c0a08b2c8077008440e82b70f9a015c15a87fb00aa00dc46685c11032171440585b91036205c2a7805b16c2203c1f5831f16ce264c007896700761dc202dc50b000a097c2e185c10b2a00cc02d4057806e00842e2880b000a207415b87cd03b223342e088190b72206c2e182bb00ae205c28d8149101e0ce440a82b50ff60154518811f196614141a980d11102003a02bc2c5058e008431982bb000a097c2e2880b103a17042c985b70a9e14d428582b50b160b843bb82150cce2d3c30e8427162204d201bc021119a170440c85b9103600dc02b800504be076401085c1103216e440d881d0b8616541d583390a2e00cc40a81dd102e153c02dc2ed097a2a543a8874f0e960e0444587010ede0b94197858b028a15c44a64037804223342e088190b72206c01b8057953e203a01bc0210b6e171440582bb051602c4002825f0a2e00cc0724005800a16dc2e085c50b721edc02b881b101620644668295019e0fbc01b85fd039a043a02bc0050b72206c3db80050b8a170440e880b1032233414a80cf14962a4465f403787ce14ba002c08f00b6008400e8a63103601c404a805700b60084044801d002611e404987cd103603cc01b80710e0a29943c188cb0d8e1e14228880d04da18340fc896b059e18f431d8cd3035602c4168845f0ad2013440b800504c60b9406985490c5616bc2d885a9146e228a038c0890fc901b63c185de806f0084044805b003a298c3e287b30f6a00dc27d85070f8601343e0403780b61eec01b87b904da00743e2802100ae0224009847901261f3453187b50f66114438287830f0a1e343c586c711961c0439581f912d60b3c57e81ab05a21f0c02687c1010e098c17280d30a9218ac2d785a900d9016e00e881b11221edc009801d0042022440d80c502ca114407a84f109f6141c289807b0242305c3098809100e1ffc02d807080f711440b2861304321f9440c8817101e036402dc45900920db4548809f033a070c02d807b03f503d601080c5002611443db80f3003a015c049881b0c2611e407a81148243305c3f140f58e0a1e0c3c5872b1196096c17289f901a615c42c540c581261f32002c91311960012043c9131196141c002c0610cf2105435787370d06021c0da81bb000a05c40bb80c506c208aa036c4dd00da163c2b484e709de149407a40d38e0a1e0c3c586c70e56044c26e85908113024c009847900ae008412f808901e6026401185150e0a1e0c3c787850f1a1e2c36388cb01be222c35e87010e560b9408984dd00da16440f58b3f0f9a11440c38549101a2064136860d12d6034c40b8b4d12be203c173833281a712dc06986c50cfe06d2044c25f0126004c23c805700420074079881b0a2a1c143c1878f0f161b1c46580df11161af439582e5022602243db81158f9a09643fd411382422c242cf827c8113137403680890b2103ce01b880a81273344047809281bf232c3638571036205aa055c8cb0d8e04a4093897304f9024e01082b30046024c3d488c30bba14540c64093804600dc02b87b701260b940a781148127004c01082b3049a097c06f818d0e0a1e1448988890f061b1c04982e304a602ac21c811310161f9409689730c7e19ec13d85690ada160406081ab103232ec0a1881281bf184c3f280df0ff502ae010825f031a1c143c2891311121e0c36382530156202c09680f2828713b4407412d88da04b413e80f10b3e09bc31d8a9b0ad607c208ac0230566004c23c805700420b9408a8143029a063438289db02ba1e2c2b8872b0301063604a87e482bb1c144ed878b0e5606042b6815d0fca1fec40c804d102d05763828785122622244ed80ab0cf20b2439b815c829b050c02b801308f2145438289db0f0a1e2c444872b030215c433c87370299060631f863b0b16163c304860b06b60d2c238415d91122c520a6cb1501e727bc31e40ab85e615445b74095812a1fea049c02104b6094c13180130f02202c3fd809508f21c143c18785122619e439b80871032013440b80930c7a18fc164859b0b020ee2049c479012602ac30581808157117c23c87050f0619e439b80871032024c1ca842908d6204c4a683e9031a0c4c40740938cf21cdc17f847108720bcc47e40878d8e15b40438a9a806f00dc047c6e111860074033c9711035013628f8092806f01343db80370522019c009847900ae008400e881b101a1f34532860d08a202542ee87830f0a232c48982cf0c7a18ec66985690ad617540e4808f04c616044d088c1102e204c4518a29093a) (ReplayFast.packedGroup 6 0x97c45686dd11961b943a086e30e561c7c0ac80d309aa0c9c2858aef1026119419e894f06b2025c18d409581162052038c01d01a614840108019005e036c15d82bf101a184c04a8301132201c44a04095805e007404580210032174406980db05760afc40680a9102a184c1538c05051e06ac5f98ac9054a09dc1fb8813102e233415d83ab01b6031404a87cb10060d9c3c48104812b142c232825f058a0b1c04a8b4103d20794016818b15b62df4328839b158d025623286bb0d6e1d043b7809481a7022c00c85d101a61f9406ac815005e097c45686dd1196204c4c1881881a700bc06d82bb057e203430982a7180a04fa04cc33d0c7e253c1ac831b0ad6025e3058b8a812b2bbc439840a8077266c3f887ef0fce119401d409390c20264413408b80320074010808787fa11245d285b10c1e184403dc3bd05f60d4a022c81d004200741fe8b9d056e0112038ca47054e0a94602817b044210ca029c52102f9007600e881a80770b0c05e80398afa249c0f18bc0806f09540c7888e803b006401780db006e008401c85cf073a006c0928293186e0c8c00e84a7009a2314532401d805e036c00c8037004200e400d83e1024a0a4c61b8323062a173c00e803b101a0e7440b880f102a202c284837d0b8a014415786f90f9a0cb422b808680770e74212839d17a2324c3c4836b061d006e1f0864313d20a4c00d4039806e007401780390076014c294880f0642204c40a880b151205640258739012d014e1908ba1151100ee01c802100e2006201cc037003a00bc01d83211512203c01c8523102620540ac846517de1ce4025880a8077008401b801d003200bc32183f300760a4c03d809500a6203203dc5cd0a4617da029c60d00f6014c410407b80f609b4493881280f7183436581d280a720944148243105500de3f280d3006e007400c802f01b600841f080530116024c18a880f00f62052045c3e10115014e1f0805281a71f9401780d301aa203a069c037003208d440683e70c86034c1ce8c61089218d41de40d38026190c23c82af055a1f544868203100101c61f9805388922e942d8860f0c22014a01bc01d003200bc4078071006e0222038c0710fc9034651482c880e3204c0388814812f204c6458814812b184c5d2407182b21bd200ec019005e036c15d82bf05862034068801d01ba173c010839d00e230dc19184a7118900760178019057e203406880db003a00841f0807101170a646128323186d01c61ce83e10b9e184c46284a706460254224808a803b00bc00c82bf101a0aec16180d1119a0074309880b0ba201c440a8321012e234a038c64307e6112444285f715ae0e7c03840d18c260b0c06880e300420f841ce80d3024a0a4c40540e381a20b0c15d80dd8112202c2e88293008e234c40a8643175d007600e881081a3203c068861300420f841ce80d30fca03565d5881481a7190c45740d185860aec16f82e1101e036c309880b0fca205c2e880330a220a9c602828f035627340f440c58566202c40887cd0153174419f861308ae248431582a5180a291c5c8828e813f266c301880b10260b0c05e8465177d024e2e8839d11b22e5c55980d1081e106404940958ba20e7419188d9172e2acc046840f0c2e024e3c48b450b69023e30b830681170e744c5875f1275020605e86c70e3e0202044c811119a0072043c2e717a1006600c881c80a3232c363860d00a225aa040cc3b124d01ee12f89a313a622b200cc2b1101a0adc0108c7900321f32022cc790f9a0154022844b00ef1e245dd407581620e641e2404b817a1b1c025834301e100be017881a80e30ef426285b480b716c430a861700a70c1c1de403b8c8611240f7803b0a5d00be3db802f004100ae0158150807716b42d48772805f00bc0008027103a00de3218449041a29ba014c0290fc900be2e085c5119a20640ca880a8053026440540218026204200dc39d0b9e2dc44bf80d48033015464b40138032004c406801b055e01c200dc0190026001406d881b003a17042e185c5119a2064405802101160a4c0e480750a46319c40a815f139e0df42b48159102e142417a824d04b6047400d87fb0336003a010c81b003a171440585c1103223342ca8019000a1e043f28021102a056419c88ad16c2203c36f86e10dc61b941f58ab1063e2224489868b0d6e1cac3a08029102d008640d81e10041006665a801380ee00640098070804717540e4828e80270b0c15d80770042184c3e6880b1726008c00987fb00aa00bc0d0800e8027008c0ec8019004216e400980770f9a114430982bb0586202c65980d9102e141c16282c7000a177c3c5872b0f0a244c444878f0cce27e4063856d103217540e4805b051d008e00c80210b72004c03b87cd08a2184c15d82c3101632cc06c88170a0e0a9c1528b9312ca0b1400285df0f1e1af433387831126176406d829d0f021f941c681ab127a08fc0bf8c5f03d231bc034800f051600dc0128c05101e0f9418f838b0c61006601185b70b821714466881b1016206401d80050046008430980770f9a206c112881502b2170440c85c51016233400c87810fca0ce4172880f0dbe2a7c1f58ab1122603bc40b82830d3e0cfc3fd401980ee0084309800501b60aec16180230b82233440d87cd1016206419f82a5054e089409c881500a6006419c880f02e6)))) (q (q (ReplayFast.packedGroup 6 0x1c405a407f838a0a440fe81ff030e09343be823b0ff601ac0234041902e006440d80830b7a008400080c9077e032c27a85db0f061e2c449872b00fe203c07b81ab0082046c3fd407f80860a441fc803f068e003c0e0807e8083033406482910086294c027800e8003008400082911236010201acc970f99000604183bf0522036c0ec80c100020b5c406802115a20eac00d87a91186026c007812b019604644ff803480030304000800f01360082000c0830522248c09585b70ba2206c01080d505b201a4021800101fa0fe4038880e81ab020c148880d05b62b440998119101e012448240c18146008205fc04302d203f2041c083102502a609b81a8810703b40104081945a1e1c08d406d809203b405480cb010501861d0800e80a70e4408780d480731e0c38f808080070b0c001403590221edc3f2880f0152205a001c5bf000601b2015cb0b0c51000e01c84650b7e1b1c38f88cb10ea253c31f8973018202fc2ce860b0c1215a413d85df078606ac11b878d062a135c380874101ba29dc278848302b619bc0308053179a19ac357835d066600ac01a80030375056e23285bf1196253c2ef878d0e82182c363871f0c7e182443a80c112e609ec11b8a7702b612220dbc25d16ed06d62958924812324042fd8b0b02b9020e04180c90121063e22f837502f901c6232812280df141c38280710f1e1e143b786bd1226154c0c7825703d6130c2c8806f002a0cac04441af826606ba0d8c0f50a6104e609c8a00835f0904034414982922a6a0d6c1c1149d06a620d818882eb0e7c0ba8870834f117c0a1c0f1073a050a05dc0bb0ced068637682f68333144c3f541978042183c30883070c26203415687fb0326325c64e4195882e17ca071c0e301a6258a0a1c0f50285063612f86b880a3171402841238b82150208bc5c1022d014e2e580528227048c08940398b9600e2055c5c50155024e27f80928103170c040409787da025a03dc15700f5062e23c8406831311e423a4181892e20520bec495102905de24d881482d305a440a416182c220520bac43d102905ce1ee881482e3112c40a416582ca20520b3c167102905ae246881482bf0fd440a415d889220520abc3f11029047e2af811e80f716c4307861100f5035607880f501a902261ab82f701120e120aac0d30b69025e07a809682a30f7c08a407b8bd201ea0a7c391029b03942da4117912615b427d83171806045a0a4ca3d11e9011e148804680ab003410580550311050e1ef83d0827f11e429b4117862e14042b68117016222f404241398b72006a02bc4d500ad021e04388188097012c40c402380462062023c047103104d65d08818809b013440c412d978a206207cc4d501f1024604888188257292c40c41298d9e2062093c919103102d605a88188107020c40c41259146206203cc079103104862768818823f2bac40c411d9322206208ac931103104460e88818821f070c40c4105839e206207ac31f103103ce0e4881881e3174c40c40ef8a3e2062074c525103103962ea881881c7147440c40df89de206206ec4e910310366273881881ab13ac40c40d3894e2062065c4d50649031626a83228187055c1c740bd81f6005c25e40ad929a268a054c3f90159029e30384230c39027e0df8b4281332fd425f4097874a032c1eb408d81d202345c3409584b6178c3c38590812715bc0d984de811f0b34028408b8c2a023a044c6ef0e25021e2e98476810311941e440198bb2006203bc34d06a2159a038c50b0e96230c34f85dc80d7154c0ba4053878a0f0c0608a98809f0704061400182d20002022c37907020bfa01dc26d057a249a01bc55b048d00be10d821d097d00b62e58080803b0a74145401b9036006600e802d0a5a00dc0108a7f0032006c36d84530886188c4c383528037007401b802f01b600b41f5802106ee006400d8c37063e0c5440c88171016205416181590ada13cc5fb80850eae1b743b587a901662f645e7837b0aa2162201bc01d004200ec0438037133600bc02782c3102a204c01cc0bd007100ee01780370076011440a404f806e202a01dc09f103900e62328038806f007401685d105263064044402d803a00bc06d808b004200ec0298c37062a0c7c01687f10fce0b0c01b8299156d00de0ac87f50fe6227c5fb80850eae1b743b587a901662f645e7837b0aa22582016c01d007600bc06d808b0042014c61b831f062a00641fb809305322adc625833717a2115c6578159186a227c502825f115a1b7437086e30dca1b1c46580850d6e1cac41588651682037c243806b005a2c1c4c08037111e013c2a48809030e06da029c02100760074045805300e21f92029c053153d01c6010803b073a173c00e801900e226d436d8453088618843af835280e300bc045801d003200ec010839d0b9e0fdc06d8071102a01dc406860d04be22b466a86dc80ef0e74462809508ae252c64980770a7a01542b340958c260254259800d0016029a04ac3510a8a08ba038c2bb057e203430988c500ae0a9201dc01d00420fdc01780db00e20a6401d85cd153900ee0178071011600ec61a80d480e31f94010801d01a62784290801900e20c044a086230c3e33041cf80d880e300bc04a815900e2034c26a801d064e097c45686dd0dca1c7c4658741012e215c2328098812f01c400e8095005e) (q (ReplayFast.packedGroup 6 0xbe15981608013110c1cf834d003616e42ec880f008a205c00480c9170a202c2ee87851226017c04080cd093a00bc01e405f8c26017a01ec613031600043f289f9159d00be00d85d902e60f8c3db8159005e0aec1b8801c805f056400d85b90bba1e14489878f111600bc17240098036205c1cf861300be000c409803d101e020407882b30bda0024052800e807b006c309881700be000c409844307be0014173803d093e13d447d878512261d6201ec3df088600f40a38130807b00f41cf861300360334405805f000601c6043881280bf01dc049403d88860e7c00d803d00d21b6c0698813019a01c2022c03d01a61024309801310220e7c22180cd1016019c3c5872b0586006c289825b0b721e0c3c786c71196222c02f857105ca044c4fc8044819b0394188405f8036144c12d8c9a807b184c00d803d101e1404009856d04b620442218c9b00361dbc4618a2c807b006c2ec80131022110c09f8068806f0334085803706a600f42218118807b0334085803706a6185c00d85b9103a036403c80d3007a04744c7880b101e017c161851301e2177440983210f060adc02583b70f6d036640e80cd021600dc1a98603073e185c00d85b90ada13ec3828783119618e415b845f022205a2006c811056a096c159881d0b1605844e1400b8036176406d829d0536004c408800b001a035406c880d01ee205c077819d007a022c26740f780f2002c00680d501ca019c3c5872b0382004c408801b01ee0e740928569018f141c06340d9857e036207bc00b001a035403c88c5026d0366009881101b6006c2dc85d9020a002c00680d501ca0a7c306829d00ce1e0c15888cb103a18ec1578569024a03641ce808703e607d40948b29030a0ab408180ed00b203da0b3c18302f605fc656405581fa059c02a4169821210720b1c0a500c1015607e805502120aa2096c39d025a058a0b3c5af030905960b387cc814b02943e6416188ae1f3204ec09d0f99016602c87cc821304243e64107820e1f320adc3df1171007e2e0801e810b171404240bd893e02f20aac2d30349044e2e28112808f0394023415198c6006a0a4c14900350326064801a812f03c404b4031806206da0a6c013102204ac08d412388a6048a0a4c5b915fd03a606680fd0359037e1c880f101d205e406f40078a12001c2618af505e1051e1c88bac827b0e7c308814c80ff180c2dc807f0bbd044622287cc80a31e0c166805081830c14060401d81ca008c00e404785120a2c0888046826f0ad440e409f860201a404f413582ca1f32093c435076d032e0cb80ca807b04d407780d3024e263c01e413382e21f32048c019012104c61ce8150813f037404f40b7816e0382097c30302ae05741de412d86d60dbc1de412b837e1fea03bc21900ed048e11387fa82370c2c3fd409181221fea02ac0550ff501e603c87fa808301043fd4037806e1fea08cc5fb0ff5045648087fa809b01343fd410f83261fea085c9290ff5035e06b87fa801308640044103840e1fea080c55d0ff503f610587fa81ef085c3fd40f5845a1fea02cc0590ff503b62b287fa81d715843fd40e983361fea016c02d062a012a020c4b1148500fe078809701ea03a4020803f001d039e051890a8187140c0618100813f027c3fd40c39126030a065cb130ff502862eb80a080fb01f400d403d873a0e840308321137e00f2049c15d0c5501762dd805c80cf0064033408f8002202a00fc4ff0ada0df41c1837b0e3e224c465808f0126007c31f86390366166c2ce8609179a136438380cb1729024e27f856d06fa0e0c1bd846508d222842528a8d171a024a06fc0df0362036206ec19f0ff503561c8800e819b068c3fd40cb88ce040a064c8170a1a203a061c7831955023625a8173073a232c4238af90bae27dc22f81630ec20d940468180818324fc3fd40bf8c061e6c3b787a90c3a162431c841f031d02161ce8084817302c406140ab8b7628ac3c1889313c902860b988a8811f118c5e1408582e6023a022c0450b2101fe51e8b7480e3000c405406d829e202a035c4fb11961b1c2b685bf0292167c042827d12ba18fa029c14705aa014a01cc0f1007101a60ab817480a702e40558469025d005617b801501cd013e28c81e68093065c0aa4047826201a201cc39d07be00e2021c57503660b14641810b0c7d01060748052807b12ac0da403981ea0454454813d031100960ed858a800b110c4c440018042009414880a30136003c00080cd009e02846664001804a028c04d800f038200040af8005102e0a4405f80fd10fe0a1c0958161035e16ac02781850ff6061c12d806a804b028c04d800f02de001440b8083077e0a4413b81d9004a0124075880f0256233424f84f7062e006c51581230f061e3423588930e022a4c26c832f0aea15cc175865d0371001600d8083077e0a4406d8005102201b4190880f026a045c3c18a2c80030084000806d01060efc1908c770269000604180191036000406680b10522205c01e80690086011c02080e501e607fc09689ff062a00e2023c08308ca006440d85bd000202c427885db0f061c7c46583c50b3a2dd431e82bb008d00f60418465102e006440d85bd0002033406480b1007a13c42ed87830e3e232c1e28ad10b3a20345ba82d7008f15b4023403d81060efc148807f009200f4190880f001e) (ReplayFast.packedGroup 6 0x44095811b0136003c06e810501ae018a00ac2b50002019c3c786bd0f6e006c07280d30562203400a80110fca0534095878101c60adc28a880f004600cc0c381e909a206ac0458a5100aa0182008c39f0621001640e8005004e1eda002c81d01b6202c03382b1026e203400a87e50f1e199c4458783056e007409980050022203c53d8812803b0b0c3c0816c802b0004077803680230214406800101a605cc02d8086800b0004034812b01c50006008801b002620441db8001000a1edc0128159008e29342118431102e13d44b88785122602f424f84bd002a1e2c3958c0c802b205c01289710f1e199c3c1889300262b8c00a85730dd6017403f86e9063100060128005003a004c408803100021f9402388170a1e16e42ee878b0e561e0c46580e5145e108c01e82c7058a0b7c551401d808e0014009881100721edc01289710f1e199c0ac89b30f6e205c01289710f0a244c28781590f1e199c3c687410f06232c52684310846004c015802d03220b1c162801d008a02e40174039800a0ac4009881100721f94028880c805b180c012894f0272117c016403d8c0600944a781391026117c1ce83e3143900c601285b9102e001401f84f5008e00f45018a2f0f061e3c21886bd1016030c2b98030807b00fc002860300ae1edc01e87e48063224c4658043004a205c1618a9703962a340188b8c807f00143018025102e004c408803f0a1e011c5178059024e1eda02cc8170b72009428785dd0f1e199c00988111016000c0a8845f14e200b201fc04700ae1edc0028025002620443f2880b0006204c01f80c9024e28ba02bc047000a00942dc80db0bbe29343c1878f084610c436388cb1116202c161805302da055405982fe808f08e400240458b72205c0128a030f1e199c22f846508fa26cc016c8130286203a012c0210036001402288170a1e16e42ec81d90a9e0044023817302be055c2ed853106421e0c3c588930e56009401680b50069011e00881330bb2001430c8645102e153c30180450a1e076451987830f1e1e2c449888b0e56097c012859106ea05dc0be8141026a059422f82e5053a054415d80471015009640b850f0ada03ec0128c6e808b1f9400d8045000a2e742ec86190c8a205c2a785070b72055c01c8705118602fc2b68079056e00d2022c039000a006c15b82b1101a0114028c0790069011640788170a9e141c517841f0b7227f43c1860301560234409403d80fa023a016c7b71026202c1618067005a1e0a01cc2b5000900be474867103421a82015c5e30f0a226405389130f1e199c04c84c3097e10c425086750029008e0c6880e802f0e741f1805080230adc0024007873e0d4a002c81d000a001a005cc9314c5001e00d85b9019217743c7888b0f06232c01085d9000e0584008880d057e18341568149059e2bf40eb863b0ad2008c00b862b161616a459483b706aa0164052809d0f6e003c059800b1452204c04280df1016059c07a4023803616e406485dd0f06232c008880d0292117c00382ad15fa00840b086c70bb204040768b2906a618a41cf841d16160edc083802f014a1edc409800f007601b2008c021000e058400d85b9019217743c5872b0f06232c38f880f102e176430980230c562c2c2a48011005e204c1db825b15de04ec00d80c70ae216e43db809506f20e040158a29003a01d460e402f82e604b2008c613004205843158023024600441cf8109170a05ac39a402b803616e40eb825b018e0254373857106f2051406840118246017a003c01b0b7203242ee878512261e3c333888b0f06232c449878d101e205c01085d9056600ac585815d19a2184c6498081024615241a98409073e2e140af817302d61edc409841d029602dc4f280ff180a04345ec801d0dce075c05989070f0201e40078011000e128c25e82eb11d228a405d401d8036176415d82c3003a202a015c07719a1008e0b08628802f189c3168a5d0c1e179a002c02b005e006c010807b02ba055c2dc88170a0e17743c187850d8e244c00b8c930102048c2a48353073e001409782e7097a130c24e85a3093e061c06680871016204c161827b124e06ac3db809b001e03f40c24017803616e428385dd0f161cac3c289130f06232c0ab83270756096c03785530276031c2c887e50ad20dd401186e7028201cc0c0845f0c7a166c25e84bf002e0222011c2bb0586202c00080f300460a9c0908c04805f298c0108817003601ec0ae85b90a0e17743c1878f0d8e232c445802f101a204c15f814915fa0b3c0eb845f08d611bc0fb87b7016600ec474880b06aa02041a9839f074e04bc0a7800e805f20340a48afd034d00ae010801b00561edc4b888170f06232c017880d057e18340a48abd08be204c54d8142805f006c4b8878d0e82176401e8039003625c43c289130f1e199c0ac85b9005e0f7c5e882e701c202c409884f5093e0cec497403d8c26056400d85d9008a204a01ccb0b00ed00ae010801b0bb20364309803d02a6205c01c881308ca25243c687410056121201cc0210c260efc1ce803900d6020c2eb80cf02b6231402b80f901520aa201cc0a30072050c04b80f101aa0652035c0210036202c16183f911f601ac3c1403d8c2600f206cc1f7004102063078101012501de309812318aa297402fc10106a5011645d802b883e00aa01ec1610055))) (q (ReplayFast.packedGroup 4 0xe00280070062000c0048a62800f001401b8b0b14ba008c31340038006001c002400b82c200fa001c00500a200dc04980110036001402680510072002c40587e5101e20340018af1002e204a008c00500a200dc0238b0b0125002e0088005005a002c00a801d027a0d4a005c011000e0acc0b0800a800f00dc0178025020a01140208007029d00be016805100920394030803c8023006c002804f0022014c3db880b006200ec017804a806300e40198031003a0d4a01dc05d0bc61e0c36388130076057440680090046002a029c037005a021a025c321101e144c2f1878310260b0c025404f800a202c001802d006e01c2008c01b00a200dc0498011030e1edc0288039009a202c3f2880f00062bc43c1878f0f1a014c35e8701009e14ec11982610159004601680510022014401b83bb0c55017628a819880030244000405b81d2000202cc0c10001015e04f800080ab039c000405181d60002026c04d0001012608d8000808f0454000404581ba0002021c119000100fe0658000807b0124000403981c6000201bc197000100ce03480008063047c000402f81de0002016c0d3000100ae0878000804b035c000402395ae000200ec559000100562af800080231344000400f86020002002c81d056a001440e8001002a039406982b1101a) (q (ReplayFast.packedGroup 3 0x2001c01b000a0acc0028003103a0024003880e8013054c004890e800f0004028800f00aa016401588f2800b0edc0004003804e000600282b30006001401080670f06232c57e880d000233b2002c0210006006c27d856d000a0eac2f187830f16232c3958afd001a2032002c0210006002c00d85d9103a13ec3018015053a1c143c1878b11961cac57c845f00220014062880f000e028408b88128023000c00d856d09f61e0400887e4802b000c005881d0c06006c057807d196a202c02d80348023007c2c74009883e00fa003c0290005001600781570266015c0b183bc8007008400c8005000e00dc00180230125) (ReplayFast.packedGroup 0 0x4c408800500020edc159800302ba010c668400580ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h30 h32 h44 h56 h58 h63 h74 h89 h90 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4008,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1022,Z2268,Z3105⟩,⟨(R u71 Z368 71),Z1372,Z2450,Z3425⟩,⟨(R Z620 u5 5),Z1752,Z2655,Z3658⟩,⟨(R u65 Z853 65),(R u56 Z2030 56),(R u56 Z2863 56),Z3854⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4038,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1109,Z2330,Z3187⟩,⟨(R u74 Z479 74),Z1489,(R u57 Z2493 57),Z3488⟩,⟨(R u7 Z710 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2681,Z3719⟩,⟨Z902,(R u121 Z2100 121),(R u57 Z2926 57),Z3879⟩⟩,⟨⟨⟨Z183,Z4108,Z183,Z183⟩,(R u71 Z1169 71),Z2359,(R (R u63 Z3236 63) u64 64)⟩,⟨Z512,(R u32 Z1559 32),(R Z2565 u58 58),Z3522⟩,⟨Z758,Z1865,(R u101 Z2740 101),Z3762⟩,⟨Z945,Z2188,(R u63 (R u57 Z3010 57) 63),Z3954⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4148,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u56 Z1201 56),Z2383,Z3333⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u32 (R u30 Z1609 30) 32),Z2626,Z3616⟩,⟨Z791,(R u37 Z1913 37),Z2797,Z3803⟩,⟨Z986,Z2252,(R (R (R Z3076 u28 28) u44 44) u58 58),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1051,Z2276,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z387,(R Z1389 u89 89),(R (R Z2460 u44 44) u64 64),Z3433⟩,⟨Z635,Z1757,(R u56 Z2659 56),Z3665⟩,⟨Z865,Z2052,(R (R u56 Z2880 56) u64 64),Z3861⟩⟩,⟨⟨⟨Z155,Z4044,Z155,Z155⟩,(R Z1124 u94 94),Z2336,(R (R Z3207 u94 94) u122 122)⟩,⟨(R (R u74 Z489 74) u90 90),(R (R Z1498 u89 89) u94 94),(R u121 Z2519 121),Z3496⟩,⟨(R u7 Z720 7),Z1819,Z2688,Z3735⟩,⟨(R Z915 u90 90),(R Z2112 u97 97),(R u121 Z2935 121),Z3883⟩⟩,⟨⟨⟨Z187,Z4132,Z187,Z187⟩,(R u71 Z1175 71),Z2367,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z522,Z1564,Z2580,Z3574⟩,⟨(R u32 Z768 32),Z1870,Z2753,Z3776⟩,⟨Z952,(R Z2195 u44 44),(R u57 Z3014 57),Z3960⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4156,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R Z1232 u96 96) u120 120),(R u63 Z2392 63),Z3341⟩,⟨(R u74 Z573 74),Z1723,Z2643,Z3620⟩,⟨Z802,(R u101 Z1936 101),Z2806,Z3823⟩,⟨(R Z995 u28 28),Z2256,Z3085,Z3983⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4025 u26 26) u90 90),Z35,Z35⟩,Z1060,(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1428,Z2475,Z3439⟩,⟨Z652,(R Z1762 u97 97),Z2663,Z3690⟩,⟨Z880,Z2064,(R (R u56 Z2885 56) u64 64),Z3866⟩⟩,⟨⟨⟨Z160,Z4053,Z160,Z160⟩,Z1129,Z2343,(R u63 Z3228 63)⟩,⟨Z493,(R u32 (R u30 Z1504 30) 32),(R u121 Z2532 121),Z3506⟩,⟨(R u71 Z736 71),(R Z1843 u44 44),(R Z2699 u120 120),Z3752⟩,⟨Z922,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z2940 121),Z3939⟩⟩,⟨⟨⟨Z258,Z4137,Z258,Z258⟩,(R u56 Z1189 56),Z2371,Z3321⟩,⟨Z535,(R u63 Z1569 63),(R Z2592 u122 122),Z3579⟩,⟨Z773,(R u101 Z1901 101),(R u56 Z2765 56),Z3783⟩,⟨Z961,Z2217,(R u121 Z3029 121),Z3964⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1251 57),(R Z2404 u39 39),Z3384⟩,⟨Z578,Z1728,Z2647,Z3642⟩,⟨(R u1 Z814 1),(R u101 Z1940 101),(R u63 (R u56 Z2815 56) 63),Z3829⟩,⟨Z1004,Z2260,Z3096,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4029 u26 26) u90 90),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1076,(R u101 Z2316 101),Z3158⟩,⟨(R u74 Z467 74),(R (R Z1441 u90 90) u96 96),Z2485,Z3465⟩,⟨(R u74 Z679 74),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2667,Z3710⟩,⟨(R Z890 u26 26),(R u57 Z2076 57),(R u57 Z2922 57),Z3875⟩⟩,⟨⟨⟨Z179,Z4060,Z179,Z179⟩,(R u71 Z1161 71),Z2347,(R (R u63 Z3232 63) u64 64)⟩,⟨Z499,(R u30 (R Z1525 u26 26) 30),Z2557,Z3512⟩,⟨(R u71 Z746 71),Z1850,Z2722,Z3758⟩,⟨(R Z938 u3 3),(R u74 Z2152 74),(R u63 (R u57 Z3000 57) 63),Z3943⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,(R u32 Z1196 32),Z2375,Z3325⟩,⟨(R Z545 u67 67),Z1591,Z2615,Z3604⟩,⟨(R u32 Z777 32),(R u37 Z1907 37),Z2784,Z3789⟩,⟨Z970,Z2221,Z3052,Z3973⟩⟩,⟨⟨(R u71 Z361 71),(R Z1362 u28 28),Z2435,Z3390⟩,⟨(R u74 Z587 74),(R Z1735 u33 33),Z2651,Z3652⟩,⟨(R u65 Z840 65),(R u56 Z2023 56),(R (R (R Z2853 u103 103) u120 120) u127 127),Z3833⟩,⟨Z1018,Z2264,(R Z3100 u122 122),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4009,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1023,Z2269,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u71 Z369 71),Z1373,(R (R Z2456 u44 44) u64 64),Z3427⟩,⟨Z628,Z1753,Z2656,Z3660⟩,⟨(R u65 Z856 65),(R u56 Z2031 56),(R u56 Z2866 56),Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1115,Z2332,Z3198⟩,⟨(R u74 Z481 74),(R (R Z1494 u89 89) u94 94),(R u57 Z2497 57),Z3489⟩,⟨(R u7 Z713 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2682,Z3721⟩,⟨Z903,(R u121 Z2102 121),(R u57 Z2927 57),Z3880⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,(R u71 Z1171 71),Z2361,Z3302⟩,⟨(R Z514 u3 3),(R u63 (R u32 Z1560 32) 63),(R Z2567 u58 58),Z3524⟩,⟨(R u32 Z761 32),Z1866,(R u101 Z2742 101),Z3763⟩,⟨Z947,(R Z2191 u44 44),(R u63 (R u57 Z3011 57) 63),Z3955⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4151,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u56 (R u32 Z1202 32) 56),(R u63 Z2385 63),Z3335⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u32 (R u30 Z1620 30) 32),Z2630,Z3617⟩,⟨Z795,(R u37 Z1915 37),Z2798,Z3806⟩,⟨(R Z991 u28 28),Z2253,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4017 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,(R u37 Z2278 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z401 1),(R Z1390 u89 89),(R (R Z2461 u44 44) u64 64),Z3434⟩,⟨Z641,Z1758,(R u56 Z2660 56),Z3666⟩,⟨Z868,Z2055,(R (R u56 Z2881 56) u64 64),Z3862⟩⟩,⟨⟨⟨Z157,Z4045,Z157,Z157⟩,(R Z1126 u94 94),Z2340,(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R u74 Z490 74) u90 90),(R Z1499 u89 89),(R u121 Z2523 121),Z3500⟩,⟨(R u7 Z722 7),Z1831,Z2689,Z3737⟩,⟨Z917,Z2117,(R u121 Z2936 121),Z3884⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4133,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1177,Z2368,Z3317⟩,⟨Z523,Z1565,(R Z2588 u122 122),Z3575⟩,⟨(R u32 Z770 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2754 56),Z3778⟩,⟨Z954,Z2198,(R u57 Z3015 57),Z3961⟩⟩,⟨⟨⟨Z334,Z4159,Z334,Z334⟩,(R (R Z1233 u96 96) u120 120),(R u63 Z2394 63),Z3351⟩,⟨(R u74 Z574 74),Z1724,Z2644,Z3632⟩,⟨(R Z808 u96 96),(R u101 Z1937 101),(R u63 (R u56 Z2808 56) 63),Z3826⟩,⟨(R Z996 u28 28),Z2257,Z3086,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4026 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1067,(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨(R u65 Z424 65),Z1429,Z2481,Z3446⟩,⟨(R u30 Z662 30),(R Z1763 u97 97),(R u56 Z2664 56),Z3691⟩,⟨Z883,(R u57 Z2067 57),(R u57 Z2919 57),Z3868⟩⟩,⟨⟨⟨Z161,Z4056,Z161,Z161⟩,(R u7 Z1135 7),Z2344,(R u63 Z3229 63)⟩,⟨Z494,(R u32 (R u30 Z1514 30) 32),(R Z2537 u97 97),Z3508⟩,⟨(R u71 Z739 71),(R Z1844 u44 44),Z2700,Z3754⟩,⟨Z924,(R (R Z2142 u10 10) u58 58),(R u121 Z2942 121),Z3940⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4138,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u56 (R u32 Z1191 32) 56),Z2372,Z3322⟩,⟨Z538,(R u63 Z1571 63),(R Z2593 u122 122),Z3599⟩,⟨(R u32 Z774 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2766 56),Z3784⟩,⟨(R Z964 u67 67),Z2218,(R u121 Z3039 121),Z3968⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1254 57),Z2409,Z3385⟩,⟨Z580,Z1729,(R u56 Z2648 56),Z3644⟩,⟨(R u1 Z817 1),Z1957,(R u63 Z2817 63),Z3830⟩,⟨Z1011,Z2261,Z3097,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4031 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 Z1087 30),(R u101 Z2317 101),(R u30 Z3178 30)⟩,⟨(R u74 Z470 74),(R (R Z1443 u90 90) u96 96),Z2487,Z3467⟩,⟨(R u74 Z683 74),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2675,Z3712⟩,⟨Z891,(R u57 Z2080 57),(R u57 Z2923 57),Z3876⟩⟩,⟨⟨⟨Z180,Z4105,Z180,Z180⟩,(R u71 Z1163 71),Z2353,(R (R u63 Z3233 63) u64 64)⟩,⟨Z500,Z1553,Z2560,Z3514⟩,⟨(R u71 Z748 71),Z1852,(R u101 Z2729 101),Z3759⟩,⟨(R Z940 u3 3),(R u74 Z2161 74),(R u57 Z3001 57),Z3944⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4144,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 (R u32 Z1197 32) 56),Z2376,Z3327⟩,⟨Z546,(R (R Z1603 u96 96) u127 127),Z2616,Z3613⟩,⟨(R u32 Z778 32),(R u37 Z1908 37),Z2786,Z3791⟩,⟨Z971,Z2222,(R (R (R Z3073 u44 44) u58 58) u64 64),Z3974⟩⟩,⟨⟨(R u71 Z363 71),(R Z1363 u28 28),Z2437,Z3395⟩,⟨(R u74 Z588 74),Z1749,(R u56 Z2652 56),Z3653⟩,⟨(R u65 Z843 65),(R u56 Z2025 56),(R (R (R Z2856 u103 103) u120 120) u127 127),Z3835⟩,⟨Z1019,Z2265,(R Z3101 u122 122),(R (R Z3999 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4010,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1044 u5 5),Z2270,(R u57 Z3110 57)⟩,⟨(R u71 Z370 71),Z1375,(R (R Z2458 u44 44) u64 64),Z3430⟩,⟨Z631,Z1754,Z2657,Z3661⟩,⟨(R Z859 u89 89),(R Z2033 u39 39),(R u56 Z2869 56),Z3859⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,Z1121,Z2333,(R Z3205 u122 122)⟩,⟨(R u74 Z484 74),(R (R Z1495 u89 89) u94 94),(R u57 Z2499 57),Z3491⟩,⟨(R u7 Z714 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2683,Z3722⟩,⟨Z906,(R u121 Z2106 121),(R u57 Z2928 57),Z3881⟩⟩,⟨⟨⟨Z185,Z4111,Z185,Z185⟩,(R u71 Z1172 71),Z2362,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R Z515 u3 3),(R u63 (R u32 Z1562 32) 63),Z2570,Z3559⟩,⟨(R u32 Z764 32),Z1868,(R u101 Z2745 101),Z3764⟩,⟨Z948,(R Z2193 u44 44),(R u63 (R u57 Z3012 57) 63),Z3957⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4153,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1209,(R u63 Z2388 63),Z3337⟩,⟨(R (R Z571 u28 28) u44 44),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2641,Z3618⟩,⟨Z797,(R u101 Z1932 101),Z2799,Z3810⟩,⟨(R Z992 u28 28),Z2254,Z3083,(R (R Z3981 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4018 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1056,Z2299,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u74 (R u65 Z415 65) 74),(R Z1391 u89 89),Z2467,Z3436⟩,⟨Z644,(R Z1760 u97 97),Z2661,Z3670⟩,⟨Z871,(R (R Z2058 u103 103) u120 120),(R (R u56 Z2883 56) u64 64),Z3863⟩⟩,⟨⟨⟨Z158,Z4047,Z158,Z158⟩,(R Z1127 u94 94),Z2341,(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R u74 Z491 74) u90 90),(R u32 (R u30 Z1502 30) 32),(R u121 Z2525 121),Z3501⟩,⟨(R u7 Z723 7),(R Z1839 u44 44),Z2693,Z3742⟩,⟨Z919,(R (R Z2138 u44 44) u58 58),(R u121 Z2937 121),Z3885⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4134,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1182,Z2369,Z3318⟩,⟨Z525,(R u63 Z1566 63),(R Z2589 u122 122),Z3577⟩,⟨Z771,(R u101 Z1891 101),(R u56 Z2755 56),Z3780⟩,⟨Z956,Z2205,(R u121 Z3027 121),(R (R Z3962 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4160,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1248 57),(R u63 Z2398 63),Z3373⟩,⟨(R u74 Z575 74),Z1726,Z2645,Z3633⟩,⟨(R Z809 u96 96),(R u101 Z1938 101),(R u63 (R u56 Z2811 56) 63),Z3827⟩,⟨Z998,Z2258,Z3088,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4027 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1072 u69 69),(R u101 Z2311 101),(R u121 Z3149 121)⟩,⟨(R u65 Z428 65),Z1430,Z2482,Z3458⟩,⟨(R u30 Z668 30),Z1765,(R u56 Z2665 56),Z3707⟩,⟨(R Z885 u26 26),(R u57 Z2070 57),(R u57 Z2920 57),Z3873⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4057,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u7 Z1139 7),Z2345,(R u63 Z3230 63)⟩,⟨Z496,(R u32 (R u30 Z1515 30) 32),Z2541,Z3509⟩,⟨(R u71 Z742 71),Z1845,(R u37 Z2703 37),Z3756⟩,⟨Z926,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3941⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,(R u32 Z1193 32),Z2373,Z3323⟩,⟨(R Z540 u67 67),(R u63 Z1572 63),Z2594,Z3601⟩,⟨(R u32 Z775 32),Z1905,(R u56 Z2767 56),Z3786⟩,⟨(R Z966 u67 67),Z2219,(R u121 Z3040 121),Z3971⟩⟩,⟨⟨(R u7 Z344 7),(R Z1256 u26 26),(R (R Z2432 u103 103) u127 127),Z3386⟩,⟨Z581,Z1732,Z2649,Z3645⟩,⟨(R u1 Z823 1),Z2011,(R u63 Z2824 63),Z3831⟩,⟨Z1014,Z2262,Z3098,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4032 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 Z1091 30),Z2325,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u74 Z473 74),(R (R Z1446 u90 90) u96 96),Z2488,Z3469⟩,⟨(R u74 Z685 74),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2676,Z3715⟩,⟨Z894,(R u121 Z2093 121),(R u57 Z2924 57),Z3877⟩⟩,⟨⟨⟨Z181,Z4106,Z181,Z181⟩,(R u71 Z1165 71),Z2356,(R (R u63 Z3234 63) u64 64)⟩,⟨Z503,(R u32 Z1554 32),(R Z2562 u58 58),Z3515⟩,⟨(R u71 Z749 71),Z1853,(R u101 Z2732 101),Z3760⟩,⟨(R Z943 u3 3),(R Z2164 u122 122),(R u57 Z3002 57),Z3948⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4145,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u32 Z1199 32),Z2377,Z3328⟩,⟨Z551,(R (R Z1604 u96 96) u127 127),Z2618,Z3614⟩,⟨Z780,(R u37 Z1910 37),Z2788,Z3792⟩,⟨Z973,Z2250,(R (R (R Z3074 u28 28) u58 58) u64 64),Z3975⟩⟩,⟨⟨(R u71 Z366 71),(R Z1364 u28 28),Z2439,Z3397⟩,⟨Z597,Z1750,(R u56 Z2653 56),Z3654⟩,⟨(R u65 Z847 65),(R u56 Z2028 56),(R (R (R Z2857 u103 103) u120 120) u127 127),Z3840⟩,⟨Z1020,Z2266,(R Z3102 u122 122),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4011,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1050,Z2274,(R u57 Z3111 57)⟩,⟨Z386,(R Z1388 u89 89),(R Z2459 u64 64),Z3432⟩,⟨Z632,Z1755,(R u56 Z2658 56),Z3663⟩,⟨Z864,Z2048,(R u56 Z2878 56),Z3860⟩⟩,⟨⟨⟨Z153,Z4043,Z153,Z153⟩,(R Z1123 u94 94),Z2335,(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R u74 Z487 74) u90 90),(R (R Z1496 u89 89) u94 94),(R u121 Z2516 121),Z3495⟩,⟨(R u7 Z716 7),Z1818,Z2687,Z3733⟩,⟨Z909,(R u121 Z2109 121),(R (R u57 Z2929 57) u58 58),Z3882⟩⟩,⟨⟨⟨Z186,Z4112,Z186,Z186⟩,(R u71 Z1174 71),Z2365,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨(R Z519 u3 3),(R u63 (R u32 Z1563 32) 63),Z2577,Z3572⟩,⟨Z765,Z1869,Z2748,Z3775⟩,⟨Z950,(R Z2194 u44 44),(R u57 Z3013 57),Z3958⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4155,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1220,Z2389,Z3339⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1712,Z2642,Z3619⟩,⟨Z799,(R u101 Z1934 101),(R Z2802 u120 120),Z3811⟩,⟨(R Z994 u28 28),Z2255,Z3084,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z4022 u26 26) u90 90),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1058,(R u101 Z2304 101),(R u121 Z3136 121)⟩,⟨(R u74 (R u65 Z418 65) 74),(R Z1393 u89 89),Z2469,Z3437⟩,⟨(R Z647 u69 69),(R Z1761 u97 97),Z2662,Z3689⟩,⟨Z877,(R (R Z2061 u103 103) u120 120),(R (R u56 Z2884 56) u64 64),Z3864⟩⟩,⟨⟨⟨Z159,Z4048,Z159,Z159⟩,(R Z1128 u94 94),Z2342,(R u63 Z3225 63)⟩,⟨(R (R u74 Z492 74) u90 90),(R u32 (R u30 Z1503 30) 32),(R u121 Z2529 121),Z3505⟩,⟨Z728,(R Z1842 u44 44),(R Z2696 u120 120),Z3746⟩,⟨Z921,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z2939 121),Z3886⟩⟩,⟨⟨⟨Z247,Z4135,Z247,Z247⟩,(R u32 Z1187 32),Z2370,Z3319⟩,⟨Z529,(R u63 Z1568 63),(R Z2591 u122 122),Z3578⟩,⟨(R u32 Z772 32),(R u101 Z1892 101),(R u56 Z2764 56),Z3782⟩,⟨Z958,Z2211,(R u121 Z3028 121),Z3963⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4165,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1250 57),(R u63 Z2401 63),Z3382⟩,⟨(R u74 Z576 74),Z1727,Z2646,Z3635⟩,⟨Z811,(R u101 Z1939 101),(R u56 Z2813 56),Z3828⟩,⟨Z1001,Z2259,Z3095,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4028 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1075 u69 69),(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨(R u65 Z431 65),Z1440,Z2483,Z3460⟩,⟨(R Z674 u10 10),Z1773,(R u56 Z2666 56),Z3708⟩,⟨(R Z889 u26 26),(R u57 Z2074 57),(R u57 Z2921 57),Z3874⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4058,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u7 Z1148 7),Z2346,(R u63 Z3231 63)⟩,⟨Z497,(R u32 (R u30 Z1516 30) 32),Z2548,Z3510⟩,⟨(R u71 Z745 71),Z1847,(R u37 Z2712 37),Z3757⟩,⟨Z935,Z2144,Z2999,(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,Z4141,Z290,Z290⟩,(R u56 Z1195 56),Z2374,Z3324⟩,⟨(R Z541 u67 67),Z1590,Z2613,Z3602⟩,⟨Z776,(R u37 Z1906 37),Z2778,Z3787⟩,⟨(R Z969 u67 67),Z2220,(R u121 Z3041 121),Z3972⟩⟩,⟨⟨Z360,Z1341,(R (R Z2434 u103 103) u127 127),Z3388⟩,⟨(R u74 Z586 74),(R Z1734 u33 33),Z2650,Z3651⟩,⟨(R u1 Z827 1),Z2022,Z2845,Z3832⟩,⟨Z1017,Z2263,(R Z3099 u122 122),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4034,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u30 Z1094 30),Z2329,Z3186⟩,⟨(R u74 Z477 74),Z1447,(R u57 Z2490 57),Z3472⟩,⟨(R Z702 u94 94),Z1799,Z2677,Z3716⟩,⟨Z897,(R u121 Z2096 121),(R u57 Z2925 57),Z3878⟩⟩,⟨⟨⟨Z182,Z4107,Z182,Z182⟩,(R u71 Z1167 71),Z2358,(R (R u63 Z3235 63) u64 64)⟩,⟨Z509,(R u63 (R u32 Z1557 32) 63),(R Z2563 u58 58),Z3519⟩,⟨(R u71 Z751 71),Z1854,(R u101 Z2736 101),Z3761⟩,⟨Z944,Z2170,(R u57 Z3003 57),Z3952⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4147,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u56 (R u32 Z1200 32) 56),Z2382,Z3331⟩,⟨(R (R Z567 u10 10) u28 28),(R u32 (R u30 Z1608 30) 32),Z2619,Z3615⟩,⟨Z788,(R u37 Z1912 37),Z2796,Z3801⟩,⟨Z976,Z2251,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3977⟩⟩,⟨⟨(R u71 Z367 71),(R Z1366 u28 28),Z2444,Z3424⟩,⟨Z599,Z1751,(R u56 Z2654 56),Z3656⟩,⟨(R u65 Z849 65),Z2029,(R u56 Z2862 56),Z3841⟩,⟨Z1021,Z2267,(R Z3104 u122 122),Z4005⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
