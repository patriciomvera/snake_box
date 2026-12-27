import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2479641 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126458065109076) (lf 155653) (lf 155653)) (lf 58827026571307) (lf 132505178579089) (lf 2089179)) (node (lf 1433759) (lf 132504104607917) (lf 53332555816989) (lf 3277083)) (node (lf 118207768879251) (lf 8523341883) (lf 129757943210180) (lf 1695879)) (node (lf 35736342732817) (lf 119310502125765) (lf 110016382146554406048989228) (lf 15302295652))) (node (node (node (lf 2483101701) (lf 131956831289446) (lf 2483101701) (lf 2483101701)) (lf 486415151055323172) (lf 51132995624981) (lf 8523726910)) (node (lf 14027071633) (lf 4228276247) (lf 105181121517887267174711324) (lf 3326257)) (node (lf 50031738724379) (lf 4362584096) (lf 127558852591782) (lf 13892780056)) (node (lf 123705863905425) (lf 1679555) (lf 130307497500845) (lf 138550948364346))) (node (node (lf 1122313) (lf 7449468971) (lf 47834259308566) (lf 1157564759124213952)) (node (lf 1220629) (lf 106115557187765) (lf 123710025162911) (lf 3211601)) (node (lf 720662262378037388) (lf 46734412128261) (lf 15638257893) (lf 13892812828)) (node (lf 1315075282931302404) (lf 3984911095072614285324) (lf 110621361574202983892762670) (lf 14228676692))) (node (node (lf 112711552966797) (lf 62126769446957) (lf 119311307448473) (lf 3326217)) (node (lf 117108525703317) (lf 139100905971885) (lf 1153045214564909264) (lf 3309933)) (node (lf 10805829783) (lf 1630279) (lf 62129722712165) (lf 116559775957036)) (node (lf 125906229436549) (lf 1958095) (lf 508966138500743216) (lf 14362992726)))) (node (node (node (node (lf 1106053) (lf 123159664394326) (lf 1106053) (lf 1106053)) (lf 96218878664867) (lf 132506252353681) (lf 2072701)) (node (lf 2214731789) (lf 16174686353) (lf 53332555767885) (lf 3178789)) (node (lf 18143619768341) (lf 8523341855) (lf 129757741613220) (lf 15301927012)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 132507057873069) (lf 17047126142))) (node (node (node (lf 2483200005) (lf 139654083887216) (lf 2483200005) (lf 2483200005)) (lf 103915728511117) (lf 46734747664404) (lf 1153061708313116862)) (node (lf 1543675923) (lf 3355754518) (lf 69825498701911) (lf 3227973)) (node (lf 102815008792731) (lf 12953575601) (lf 62129454243941) (lf 125354526933016)) (node (lf 8265006124671624741008) (lf 1925327) (lf 1957999) (lf 12885549120))) (node (node (lf 1188963496839159812) (lf 11879702699) (lf 122060287959190) (lf 3195139)) (node (lf 15944596496389) (lf 103916399665325) (lf 9371950412022486253726) (lf 3277139)) (node (lf 846764701413179532) (lf 11953940561512800755716) (lf 132506789388489) (lf 125354795368476)) (node (lf 15369281699) (lf 15906480325) (lf 132507192058031) (lf 16107724912))) (node (node (lf 253969) (lf 11216124835161333678124) (lf 1008925627905540248) (lf 3211535)) (node (lf 117108525670533) (lf 9298010295745849426076) (lf 1153045214162190496) (lf 3342703)) (node (lf 12819095707) (lf 1468229559387799623) (lf 59930565189677) (lf 131952938975276)) (node (lf 1324114368627269666) (lf 62128917192781) (lf 9445818464107209818288) (lf 15302516836)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 6107603027) (lf 8389492828)) (node (lf 5435957257) (lf 417811) (lf 53332555702301) (lf 3211559)) (node (lf 13745371906056) (lf 140200686117039) (lf 61029808136231) (lf 85772107743256)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 139104396091621) (lf 12482895930))) (node (node (lf 10000375941) (lf 8707709976289488486540) (lf 14497259668) (lf 141304358904033)) (node (lf 1812127763) (lf 1482905) (lf 69825364418591) (lf 3342663)) (node (lf 1286173) (lf 1630403) (lf 62129454243913) (lf 139648178307096)) (node (lf 2886000675) (lf 1053962173398220994) (lf 62129856897071) (lf 123158187999296))) (node (node (lf 13490135177) (lf 16040452267) (lf 123709622509781) (lf 3260675)) (node (lf 10182728842672787832836) (lf 139100906021021) (lf 53332689952801) (lf 3277149)) (node (lf 6375612447) (lf 125908377215173) (lf 7449976939) (lf 139648446742556)) (node (lf 12148121765) (lf 1695823) (lf 9372022478413690945710) (lf 13893173320))) (node (node (lf 647215) (lf 132503030849709) (lf 6241869851) (lf 3326223)) (node (lf 7822230218758660702340) (lf 69823350956091) (lf 7181492323) (lf 10201653272)) (node (lf 1318945) (lf 8486466157489704943750) (lf 62129722662957) (lf 12886376512)) (node (lf 1450151) (lf 62127843385361) (lf 811059) (lf 16107823216)))) (node (node (node (node (lf 1597603) (lf 126459138850916) (lf 1597603) (lf 1597603)) (lf 26941055131685) (lf 6107586579) (lf 140754468831420)) (node (lf 2951695242168969035784) (lf 12685058197) (lf 68725718556701) (lf 3260715)) (node (lf 14563877013) (lf 1581121) (lf 131407143297191) (lf 105563317338136)) (node (lf 123705863938201) (lf 876623) (lf 139104396091565) (lf 123157785346106))) (node (node (lf 1122439) (lf 3288719403) (lf 1761367) (lf 141304224686273)) (node (lf 10134659219) (lf 34088820293674) (lf 123710025195735) (lf 3260747)) (node (lf 88521223397517) (lf 55531042054213) (lf 7047258185) (lf 105563585773596)) (node (lf 93469629776035) (lf 7315529805) (lf 69826438324271) (lf 138551351017536))) (node (node (lf 9887797112474236461060) (lf 35737416622125) (lf 123709622509721) (lf 3350935)) (node (lf 99516339626131) (lf 106115557073053) (lf 53332622835744) (lf 3277151)) (node (lf 6375596055) (lf 125908377182341) (lf 7449960491) (lf 13087637548)) (node (lf 15369412773) (lf 909391) (lf 62129856716849) (lf 139651399532616))) (node (node (lf 1433745) (lf 12953460909) (lf 1827035) (lf 3227927)) (node (lf 2080579607) (lf 69823350956079) (lf 486445941139456036) (lf 12483354682)) (node (lf 53328528793625) (lf 468418346611163204) (lf 68726792429645) (lf 1695924)) (node (lf 1908913) (lf 101553901350691461298487312) (lf 2072811) (lf 17047347326))))) (node (node (node (node (node (lf 286725) (lf 131955623329876) (lf 286725) (lf 286725)) (lf 32438613270563) (lf 132506252353737) (lf 2089147)) (node (lf 1695903) (lf 132503030833297) (lf 68725718605909) (lf 3326235)) (node (lf 711652314142883974) (lf 69823216705583) (lf 129757943210148) (lf 14228185172)) (node (lf 53330676293661) (lf 128107668906183) (lf 110016824881924623630434348) (lf 15436513382))) (node (node (node (lf 4630585349) (lf 138553901154406) (lf 4630585349) (lf 4630585349)) (lf 486415151055323148) (lf 46734814781461) (lf 8523595838)) (node (lf 14027202705) (lf 3422871575) (lf 1826911) (lf 3350935)) (node (lf 10404224882845128286226) (lf 35738289045536) (lf 1071984270166769830) (lf 116558433779736)) (node (lf 123708011454617) (lf 1794253) (lf 139104127393965) (lf 139650460008506))) (node (node (lf 13745036271621) (lf 4228243495) (lf 51682885550102) (lf 1157564758318907584)) (node (lf 15944596496403) (lf 106115557187757) (lf 140202833862815) (lf 3342673)) (node (lf 846764701413228692) (lf 55530505150469) (lf 132506789404873) (lf 116558702215196)) (node (lf 10773348923200854310916) (lf 14027432133) (lf 132507192090855) (lf 14362894422))) (node (node (lf 774704907479523460) (lf 62125695672337) (lf 123709622395033) (lf 3178765)) (node (lf 117108257235077) (lf 139100905971869) (lf 1013431976446263456) (lf 3211631)) (node (lf 12819112095) (lf 56630687899719) (lf 68727060930667) (lf 117659287601196)) (node (lf 1368103) (lf 1712209) (lf 9445818464107210014928) (lf 15033172047)))) (node (node (node (node (lf 1204357) (lf 131955757547606) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 8265082710607389065360) (lf 8389492828)) (node (lf 5435957261) (lf 132504104607889) (lf 68725987057749) (lf 3227941)) (node (lf 18143619768329) (lf 106115691405487) (lf 1062977070777794724) (lf 16107233392)) (node (lf 53330676293649) (lf 8560226109437932765320) (lf 139104127639781) (lf 105565599039546))) (node (node (node (lf 4630683653) (lf 139654889193596) (lf 4630683653) (lf 4630683653)) (lf 130304812884109) (lf 50583239688212) (lf 141304359002353)) (node (lf 1812111379) (lf 4161060886) (lf 53332690001951) (lf 3211591)) (node (lf 102814874558611) (lf 12953559201) (lf 7047274597) (lf 126454038577176)) (node (lf 1335331) (lf 1794243) (lf 62129856929895) (lf 13893107776))) (node (node (lf 1188989885118226436) (lf 12819243183) (lf 118761685827734) (lf 3219847)) (node (lf 46731190542357) (lf 103916399665309) (lf 1843297) (lf 3342675)) (node (lf 2214846491) (lf 11953940565911115702276) (lf 16175145189) (lf 126454307012636)) (node (lf 99517413499043) (lf 13758931085) (lf 140203907735727) (lf 16913031292))) (node (node (lf 647185) (lf 11216124826914795126800) (lf 1794139) (lf 3244303)) (node (lf 117110136348821) (lf 1564735) (lf 6913040483) (lf 3252619)) (node (lf 14966579355) (lf 127008023060679) (lf 68726792478765) (lf 138550008840236)) (node (lf 15503515811) (lf 53331750395921) (lf 9445818464106941382832) (lf 15435874383)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 1053944579064430763) (lf 5704933395) (lf 8389492828)) (node (lf 3288604689) (lf 3959840803) (lf 68725987057693) (lf 3227943)) (node (lf 17593863946248) (lf 140200686117023) (lf 495453140528414790) (lf 94568200896536)) (node (lf 123705863954589) (lf 647245) (lf 132507057823949) (lf 13893058618))) (node (node (lf 13221601413) (lf 8707709974640019669132) (lf 118761551593620) (lf 141304358904001)) (node (lf 5570224147) (lf 1581209) (lf 105784551419033653416149022) (lf 3162443)) (node (lf 18143888236565) (lf 1613893) (lf 7047274569) (lf 94568469331996)) (node (lf 6644097059) (lf 1679437) (lf 69826572574767) (lf 125357211287616))) (node (node (lf 7379382255801213173892) (lf 16040452263) (lf 119311441764553) (lf 3285391)) (node (lf 10182981046450943836164) (lf 106115557138605) (lf 53332555735073) (lf 3162463)) (node (lf 2080595991) (lf 117111478853765) (lf 7315742819) (lf 12081004588)) (node (lf 11611185285) (lf 663631) (lf 1974385) (lf 125357748158536))) (node (node (lf 1216014783430770704) (lf 12953460911) (lf 6376087635) (lf 3227925)) (node (lf 1237015) (lf 4362592303) (lf 1876069) (lf 10470088732)) (node (lf 18144022470681) (lf 1646665) (lf 68727060930637) (lf 1597620)) (node (lf 1908903) (lf 62128917192721) (lf 679987) (lf 16912449615)))) (node (node (node (node (lf 873787397950718084) (lf 131956697071716) (lf 873787397950718084) (lf 873787397950718084)) (lf 59926672416811) (lf 12470404365078758055954) (lf 2089087)) (node (lf 10805715085) (lf 12148056213) (lf 68725718491165) (lf 3178801)) (node (lf 14563942553) (lf 35738356162593) (lf 130857454854342) (lf 13087473688)) (node (lf 106113677893777) (lf 876635) (lf 132507057627309) (lf 125356808634426))) (node (node (lf 1237127) (lf 3288719399) (lf 52232641470535) (lf 141304224555201)) (node (lf 10403094675) (lf 34088820293658) (lf 140202833862875) (lf 3293515)) (node (lf 86322065875085) (lf 46734143692805) (lf 7584161865) (lf 13087506460)) (node (lf 1351717) (lf 6241755205) (lf 69826438291503) (lf 139650862661696))) (node (node (lf 95118293082253) (lf 62125695688749) (lf 119311441666201) (lf 3178761)) (node (lf 117108525670547) (lf 139101174472877) (lf 53332488618016) (lf 3293535)) (node (lf 6375858207) (lf 7822338331541218279556) (lf 495455339820105770) (lf 109962706092076)) (node (lf 15369281669) (lf 1712335) (lf 508967238281003088) (lf 14227767375))) (node (node (lf 1695889) (lf 11879686289) (lf 14967070875) (lf 3277079)) (node (lf 5838675991) (lf 69823350956063) (lf 468429893160960036) (lf 12886007872)) (node (lf 53330676293663) (lf 468414498119122952) (lf 68726792429613) (lf 14228553812)) (node (lf 1908873) (lf 123709085556937) (lf 2072795) (lf 117661971955796))))) (node (node (node (node (node (lf 286739) (lf 138552693194836) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 123709085524113) (lf 1925307)) (node (lf 927837191354318982) (lf 12953460881) (lf 51133398294557) (lf 3178785)) (node (lf 963857191877664902) (lf 69823216705567) (lf 1062977070777794724) (lf 14362402902)) (node (lf 35736342700049) (lf 119311039013061) (lf 132507057873125) (lf 16107602032))) (node (node (node (lf 1409392645) (lf 139653412798566) (lf 1409392645) (lf 1409392645)) (lf 486413501586505740) (lf 50583239802948) (lf 69826371108926)) (node (lf 7674638256168252833928) (lf 4161159206) (lf 53332690034775) (lf 3178821)) (node (lf 10404368998033204142098) (lf 35738289045536) (lf 130857387475110) (lf 117657945423896)) (node (lf 123708011454609) (lf 1925325) (lf 8855504637150434525356) (lf 13087801408))) (node (node (lf 40133852209157) (lf 7449468967) (lf 122060287959238) (lf 3162371)) (node (lf 46730922074131) (lf 106115557187741) (lf 122610245099679) (lf 3195219)) (node (lf 846764701413228684) (lf 55531042021381) (lf 16175145191) (lf 117658213859356)) (node (lf 11611185315) (lf 15906513101) (lf 140203907735787) (lf 15033983072))) (node (node (lf 918820095555379332) (lf 62126769446929) (lf 1008925627905638552) (lf 3195149)) (node (lf 117110136316053) (lf 139100905906333) (lf 1153045214564909216) (lf 3285391)) (node (lf 14966595743) (lf 1468220762757857351) (lf 62129722712109) (lf 123156845821996)) (node (lf 6912532515) (lf 53331750395977) (lf 9445818464107210014896) (lf 15034081376)))) (node (node (node (node (lf 1335429) (lf 138552827412566) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 8855378520966094717072) (lf 1024108)) (node (lf 2214731785) (lf 483379) (lf 53332555767837) (lf 3309861)) (node (lf 18143619751945) (lf 106115691405471) (lf 1892455) (lf 16912539772)) (node (lf 87046200935750735069642768) (lf 8560262138234951729288) (lf 130307900350637) (lf 13087752250))) (node (node (lf 4630814725) (lf 6936768500368374268044) (lf 119311307415701) (lf 141304359002337)) (node (lf 3422724115) (lf 1581237) (lf 69825498701855) (lf 3227975)) (node (lf 120409073885339) (lf 9445602264933595480224) (lf 57731273498697) (lf 131951596797976)) (node (lf 2617548835) (lf 1925315) (lf 69826572574827) (lf 116561118134336))) (node (node (lf 110511187370117) (lf 16040468655) (lf 999917878962077846) (lf 3227907)) (node (lf 46730922074117) (lf 139100906021045) (lf 53332690051153) (lf 3178845)) (node (lf 2214846487) (lf 117111747322053) (lf 15638241481) (lf 131951865233436)) (node (lf 125905692565667) (lf 15906480269) (lf 140203773452463) (lf 17047249022))) (node (node (lf 385055) (lf 11879702701) (lf 6376104027) (lf 3260687)) (node (lf 117110136283269) (lf 4362592315) (lf 7181475939) (lf 3187075)) (node (lf 14966579351) (lf 7896134315035445444742) (lf 68727060930661) (lf 139649520484396)) (node (lf 15503581351) (lf 62128917192777) (lf 9445818463007429755056) (lf 15436734566)))) (node (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 1053944579064422562) (lf 6107619411) (lf 17249050861)) (node (lf 5436088337) (lf 3959840787) (lf 68725718556749) (lf 3309863)) (node (lf 17593863929864) (lf 1144019871287689390) (lf 495453140528414758) (lf 12080840728)) (node (lf 123705863954585) (lf 745549) (lf 132507057823917) (lf 116560715481146))) (node (node (lf 13221666949) (lf 8707709976289488437388) (lf 14295793812) (lf 141304358772929)) (node (lf 5570256915) (lf 12886376600) (lf 105785658228184424664121374) (lf 3195211)) (node (lf 51129505521685) (lf 46734412161093) (lf 7584161893) (lf 12080873500)) (node (lf 11476967587) (lf 5436448837) (lf 69826438324327) (lf 126456722931776))) (node (node (lf 24740957888517) (lf 8781505959783715651750) (lf 119311441764505) (lf 3293443)) (node (lf 86321931657363) (lf 106115557138589) (lf 53332622934096) (lf 3211615)) (node (lf 6375596059) (lf 125908377247941) (lf 7315742763) (lf 102266124582956)) (node (lf 15369347237) (lf 647239) (lf 62129856946257) (lf 131954818023496))) (node (node (lf 1187975) (lf 16174686383) (lf 6376087579) (lf 3277077)) (node (lf 1677910035) (lf 4362592287) (lf 59930162520133) (lf 11543830572)) (node (lf 35736342749213) (lf 44535120453701) (lf 68727060930605) (lf 13423247432)) (node (lf 1450149) (lf 101553310987325458780586000) (lf 6577340466) (lf 16913129596)))) (node (node (node (node (lf 1089541) (lf 138553766936676) (lf 1089541) (lf 1089541)) (lf 26941055082509) (lf 1744981) (lf 69826438225983)) (node (lf 14026940557) (lf 103915996881045) (lf 105180088500219139439820828) (lf 3260721)) (node (lf 1269787) (lf 35738289045536) (lf 130857454854310) (lf 109961363914776)) (node (lf 123705863938193) (lf 1486246157188972620) (lf 139104127590605) (lf 126456320278586))) (node (node (lf 1368199) (lf 4228259887) (lf 51682885648454) (lf 141303419248833)) (node (lf 10403111059) (lf 279255615845777434) (lf 123710025195679) (lf 3342667)) (node (lf 88521223348365) (lf 55530236715013) (lf 132506789404901) (lf 109961632350236)) (node (lf 55528357404707) (lf 7315628109) (lf 110620845065368920025317422) (lf 1597519))) (node (node (lf 112710479126669) (lf 62126769446959) (lf 123709622493385) (lf 3211529)) (node (lf 117110136283283) (lf 139101174472861) (lf 123710025113761) (lf 3318163)) (node (lf 3468267126628559306774) (lf 8412634141899923931268) (lf 16040960235) (lf 11543371820)) (node (lf 99517413499013) (lf 1695943) (lf 508967238281003056) (lf 14228774996))) (node (node (lf 1302663) (lf 16174686381) (lf 53332555817045) (lf 3195163)) (node (lf 5838725143) (lf 4228341807) (lf 486445941139210276) (lf 1597575)) (node (lf 35736342732825) (lf 468418346611163144) (lf 59930162339885) (lf 14362771542)) (node (lf 1044931881714614408) (lf 132505178579145) (lf 2072763) (lf 123159530176596))))) (node (node (node (node (node (lf 141839281831940) (lf 139652204838996) (lf 141839281831940) (lf 141839281831940)) (lf 10994736874783114616866) (lf 132505178546321) (lf 1794235)) (node (lf 1187857) (lf 16174817457) (lf 68725718605853) (lf 3277089)) (node (lf 1253401) (lf 8523341871) (lf 127558718357668) (lf 15033491552)) (node (lf 53328528744465) (lf 128107668906181) (lf 139104396091627) (lf 16912908412))) (node (node (node (lf 2483134469) (lf 138554572243056) (lf 2483134469) (lf 2483134469)) (lf 130303739125901) (lf 50583239802900) (lf 140203773386943)) (node (lf 1204243) (lf 4161159190) (lf 69825498701915) (lf 3195205)) (node (lf 10404369013426501156891) (lf 4362469408) (lf 1908841) (lf 123155503644696)) (node (lf 7084274890716363292816) (lf 1794255) (lf 9298240007368015970476) (lf 109964048269376))) (node (node (lf 40133852274697) (lf 7449600047) (lf 999917878962077846) (lf 3187075)) (node (lf 46731190509587) (lf 139101174472891) (lf 9371954918371161129118) (lf 3227987)) (node (lf 846763051944411276) (lf 11953868503918762827780) (lf 15638257865) (lf 123155772080156)) (node (lf 12148056227) (lf 14027432077) (lf 140203907735783) (lf 15302418532))) (node (node (lf 918828891648401540) (lf 11215908654132681342992) (lf 977398781112287384) (lf 3162383)) (node (lf 99516339626117) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 3309935)) (node (lf 10671579287) (lf 1468229558850879559) (lf 68726792478821) (lf 125355869110316)) (node (lf 6912598055) (lf 62127843418185) (lf 8892402629997261095088) (lf 15301640271)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 5839167571) (lf 1024092)) (node (lf 3288473609) (lf 417827) (lf 68725987057741) (lf 3326245)) (node (lf 17593863946260) (lf 140200686117051) (lf 61029808365639) (lf 17046757502)) (node (lf 87046201075363972919820304) (lf 8560262142083443769480) (lf 139104127639725) (lf 109963645616186))) (node (node (lf 2508919334607006007301) (lf 8707709976289488486564) (lf 14497259716) (lf 141304359002305)) (node (lf 5570207763) (lf 12953493657) (lf 69825364451415) (lf 3293511)) (node (lf 981886983952621714) (lf 1614019) (lf 7584161895) (lf 138548666662936)) (node (lf 3422855203) (lf 1925339) (lf 69826572574823) (lf 117660629778496))) (node (node (lf 13490069641) (lf 11745452199) (lf 122060220711062) (lf 3252619)) (node (lf 46731190509573) (lf 103916399599773) (lf 53332690051105) (lf 3195229)) (node (lf 4228128799) (lf 125907840344261) (lf 16175145161) (lf 138548935098396)) (node (lf 125906229436579) (lf 1062963875027648652) (lf 9372026984762365821102) (lf 13422420040))) (node (node (lf 647199) (lf 106114751783085) (lf 6241869907) (lf 3293455)) (node (lf 6641530511650192507012) (lf 35738356244511) (lf 6778806307) (lf 3219847)) (node (lf 8191210140627843104918) (lf 8486430125394151096454) (lf 62129722662989) (lf 12483723322)) (node (lf 1035923583015338118) (lf 53331750363153) (lf 811091) (lf 16107044943)))) (node (node (node (node (lf 1597587) (lf 139653010145376) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 5839151123) (lf 17249050813)) (node (lf 5436219409) (lf 12685058213) (lf 51132995575837) (lf 3326247)) (node (lf 88520954929301) (lf 1144019871287689374) (lf 468430992672604198) (lf 102264782405656)) (node (lf 123708011454623) (lf 745551) (lf 139104396091597) (lf 117660227125306))) (node (node (lf 13221798021) (lf 1433647) (lf 118761551593620) (lf 141304224686305)) (node (lf 3025491222364862709779) (lf 1531963) (lf 105785658223678075989245982) (lf 3244363)) (node (lf 144131132739452940) (lf 55530505183301) (lf 62129454227529) (lf 102265050841116)) (node (lf 11476983971) (lf 6241787981) (lf 61030076833839) (lf 131954281152576))) (node (node (lf 42334217805837) (lf 1450033) (lf 123709622509769) (lf 3326211)) (node (lf 117108257235091) (lf 139101174472885) (lf 53332622934048) (lf 3244383)) (node (lf 4228112407) (lf 117111747289221) (lf 7449960547) (lf 105564659515436)) (node (lf 12148056197) (lf 778319) (lf 62129856946225) (lf 138551887888456))) (node (node (lf 1302673) (lf 132504104607919) (lf 423388948615282714) (lf 3211543)) (node (lf 47830433718291) (lf 8523358271) (lf 486445941139456068) (lf 1474695)) (node (lf 35736342749209) (lf 44535120437257) (lf 62129722466349) (lf 1474639)) (node (lf 1908901) (lf 101553901283135817486237712) (lf 2089213) (lf 17046683727)))) (node (node (node (node (lf 1409359877) (lf 139653278580836) (lf 1409359877) (lf 1409359877)) (lf 59926672416805) (lf 51132995625029) (lf 8523726942)) (node (lf 11879587985) (lf 103366241058964) (lf 105181121531399715726917660) (lf 3309873)) (node (lf 32437539397651) (lf 4362584112) (lf 1071984270166769830) (lf 10201194520)) (node (lf 123708011454621) (lf 1695949) (lf 139104127590573) (lf 131953878499386))) (node (node (lf 1630343) (lf 7449485359) (lf 51682885648406) (lf 1157564759124345024)) (node (lf 84672462880915) (lf 855787295844155546) (lf 140202833862871) (lf 3178833)) (node (lf 103914654638229) (lf 55531042086981) (lf 128108608659657) (lf 10469629980)) (node (lf 55528357404677) (lf 6241755149) (lf 110621361578709332567638062) (lf 1695939))) (node (node (lf 95118293049477) (lf 35737416605713) (lf 123709622493337) (lf 3227913)) (node (lf 99516339658901) (lf 103915996946589) (lf 141302345441441) (lf 3342687)) (node (lf 10805829787) (lf 8412670172895966150788) (lf 1941613) (lf 13892943916)) (node (lf 125906229502117) (lf 1827023) (lf 508967238012370992) (lf 14362001487))) (node (node (lf 1433735) (lf 106114751766673) (lf 68725987057755) (lf 3244315)) (node (lf 10256777031044749778962) (lf 4228341791) (lf 130307766132901) (lf 1105999)) (node (lf 53328528777241) (lf 468418346611146760) (lf 68726792233005) (lf 15033860192)) (node (lf 1400875) (lf 132506252353741) (lf 2089195) (lf 125358553464916))))))
set_option maxRecDepth 524288 in
private def p2479641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17dc3d189090f760bb41fe825700ba06ec47287cd0ff222ac38785f905c60a7c0f880d901ce006c19281b907f6168c10943fd80ba06ec2fb89090f7623943e685fd0f461c3c456828d05da0ff43a882e3053e0364073801b037207fc15c48fb8b46237a1fec5f70bfa1e8c32587d912121eec02e81bb049222b41fe82ed0e621fdc0be80cb021e045407c8041004207f42a785471052209419281e704ca196a456c5f712121eec2fe87a303c60ff614682ed0549092615888e484270924109405d8bee24243dd864b0fb223943e687f9115617f43d1805d0a4e14d4414859707fa0bb447d88170c6e242c2f682e304ae1d44456832691f717dc48487bb11ca0c840c482b10e6101762fb89090f7623943e687f9115617f43d1805d1052165c48782b1121623ec398490f8bee192c3ec854f12121eec2fe87a30f9a1fe445583fd0b2e239417186170ea217b412b890d102e0c74456c17102fa22b4398490d83060c9a485c6370c3101762fb89090f7623942fe87a300ba157c2b8876d05c20744158829f0e620bb447e875107f60c8202ec5f712121eec47287cd0ff222ac2fe87a309f213bc417876d05c2168c0e882b1053e1cc406082ed00b9242615688e492070f1430c464d881e109a325c5f711ca047448186170bee1f343fc88ab0c9a207c2ce88e50bfa1e8c0ec85030a12152c1e581f9105208d4176864a920b077c14f49038bee1f343fc88ab0c9a207c2ce88e50bfa1e8c48182d705c60b843dd8751120a1db2483c53d0a05241614b850305621cc40be854b1052098418e49038bee1f343fc88ab0c9a207c2ce86188c9b14e4326464f87da136a326c33911ca17dc3e687f911560ecc2fe87a30fee193c0dd81d10eda193427e87510abe15c417188290562186415686370e621eec47dc81711a30bb442a464f867223942fb87cd0ff222ac1d985fd0f461fdc15682b10f761cc414682ed054a234414f82e305c21d443b680cb0c9d234647285f70bfa1e8c0608299111210a421581ad0bde23442af805d91fa1d4402e83208c9f1934214842b037e06f42f785f30822104c47d88d08c9b222427d80cf018e17bc27684ef000e109432684850c9e1ade35b839c9203149c15885450e6220940be84eb11220c7410f84f691ff0bb447ec17d064123ee2b4884691f313ac27b48f7899e043a47ac0fb021d222644484fa91e70bb419048f18672222a477c339085523b616e861891d7098419348e983aa140a473c54d0a0523962fb878891c704bc0a148e185da0c7a456c4631159236e1aa850887f717f43d187cd01821c3c14c829b01d6039c06f80d9100e1cc400d81ab00ba047615687ba80bb1f343fc8619115618240b8818902ee061440b86371052236c08e8509103e017421483390fb20fec1e780610c9720b43b6405d902e04c41d987f90e1e1fdc2078413101e238419c83450fb2001c1fd84570c920f3c271864b00ba13043348085046e01ca470c4110bde10ac27b849f0ac21ae63688653873a194c35c411d86660f2c21481450be6047246dc5270a6a236a46fc061046923761a68453085d236e281881e91b315d430648d78ada183246ac355085d14fe1a8853f0a0d234e0b883208d670bdc18f438d84ea0212026c04d06a60e32145c28b04ee0212323c6470d660e72468c5f5083e13da467c3f30bc123361b8854706d922a630c85870b2e22a2465c08f011a0c92464c5510aae13da463c16b08f6131a462c40f087d230e1bd809106f1230640186370ff922fe18082a6917b16bc2ed48bb86d6113a45cc6b5073922de14682ed057522d61b5852091670384218430d8bfa180c415430b86160c32458c4a90c4522be1368084915b0fec27448ab8bf222a62fd83b0914f100c23184e8914b1d3c2fb87509147083411748a185c2072c14f489f8b3e140a44ec5910a05226e15886f6863b0bb418e489986d6112a44bc57b0c19225644887b291270d44283489189d614ac27d488f80360cbc198838c861b0c3404241638496058c042427384e60212446c3510a11222e20784288cfb1bbc33e48898bde10a2443c88704f209f43db48878eae0a1c3b44885891a10aa441c1d10ecd1f063e0801a8fa71f4c3ba48818e061f74042478d8f1a1be400d487f8c5a1ec234cc6810dca1a6243ec2870bc921ee43a8879856221de159877090eb1c64439c2ad0e2921c614385ea90df0c04311486d80e60e7433486ef0d691f4e0ec87d290d712340c184d6823b047415d41678a82147205ec167017a040a434c17d064d07860e781e10035219e251861e90cb035c21848638932183a430c2b10ee9217e2078499084d217602081128cb701cc02586670dda196a42dc0eb053d19c6358865980e6196433841ef8926135a0dbc1b703dd216615c860d04360c7a42bc59503be140a0dac235046206d410a485583120c82429c2ed10a3060c190484f800e01cc32486ef0cd12136003884b8c9e1932424c4eb09f1211e003839d0c9a1bac35b48458abe183232bc0070cb2195a421c27d0bc92106049883f80e609ac41ec6670dda1a6a41dc19d032602121d6c3ad003520e62f882a4906f03ec22045b183ce16c428a40fd81fa12ac17a8835887e17cc153483387d220c624884da90430d44217481990422064297881a904314d42958820905f0bb4416c261063d) (ReplayFast.packedGroup 6 0x140428d833306c20de24bcc5af0c4125de32a86ad06cd25d62758516909f003c427497385b625c62cc861892df157c30c496d894e12b4436496b830e04524b4c41301ea02da4b3c0170db925963bc86190b0e165c2fd89638032005c00786ec917f006400b800f0ddd1c1e2fd86190b46163c3d588bf00321c1a34cc4750249081e0928699040d258607985be919b0fa443648bf8c3217e42fd85a3001d22e600c80170df9213e00c80170f191f3600c80170dc91f2e25184488e37006438d47c9840a1a7233fc67f024919c61ea867106d11f1e13085e08f8b1f8c42747c384ba158c43647c18c460c8418f860f02a211b420680930f7f196436f47bd8c0a00623d2c3cb08691dce1e484348eb3129c25486bd0ca619bc32b873b89de17d238dc0170de51c2e19784348d9f082c10686cf0109070e322884d0d121adc2bc81c28e0f005c377401b8e16006a381c7070eb11bfe386873a8dfb1bc438d46ef8df61bba376c6f70dd91bce38187c08dd71c1437546e58de61b9236ec7090db91b6e38786da8da71bd436945c187ba17021d8c70107611a8e37f86a2866300fc19841b7807a06da1b8c3dd06e10db61ee836c86df0f741b746cf8e021b3a1b4c3d506d10d9e1ea836686cb0f541b243b18dfa0ec200cc0190761003e00783b0802f005c1d8401b8f92006a3acc7c500351cee3e5801a8e371c6c00d46ef8f4a006a376c77300351bae3e1801a8dcb1cec00d46dd8f8e006a36dc7cd00351b4e3ac801a8d9f1efc00d46a38f7a006a1d5c3ab00350cc6198801a87430e8400d432f865e006a350c6a30d411a5e35186968d1f1a8c34746838d461a0a330c6a30cc10e7636e839c80e71b7403940078dba001a365c6dd0db51abe36e86ae8ca31b94328441b8dd6106a349c6eb0d251a2e375868a8cf31bac33c46738dd619ca356c6eb0d5919ae377866a8d931bbc45c46498dde1922363c6ef0d9d1a9e37786a68ccb1bbc33246678dda199a362c6ed0da5106e363841a8d771b2c20d466f8d92106a335c6c508350e7635d839c80e719bc03946678cce01ca32ac66b00e5001e32a80068ca31944003469d87b21a72454c32f115114162a08504809b118402648498a5621222e0c331119916fe14688be8b7b0f642df43f787a60fda25bc3d90b7912d61ec85c089670f5c25b440d87ae12ca1fcc3d709690fd61e983f486b70f4c1fc4053865e0d6a01cc03900a5102e1ed840c849f0f6c20541038076040a082c03b020906de12781b6898f0f7c263435d865e0d722e7c3e10b9d13261ef84c886e30cc41b8436d86620db22e8c3e10ba10dbe198836e853b17dc14e48c787be231a05ec03b0179257e25f84e492bb0dac28d495b881e03ec21f49598cf619b6336807292af03ec154425583da09524aac0fb0f2d1926324800692a7157c4a8420f841e08ba4a8c48b0c15058e04f8162915f09ec457494f8be213e24a6c4bf0806115c27046b58dae1b5437586ef0d261ad41ce85b503d1252e141827101092526245860e909709ec0424317824a001c425867e862b0c5c04083148d3b0e742de86b50dde1b8a343c69d0dca1a1a22cc4590891247e3c9891e928f165428549458a9617b24a1c4b1095e21b24a0c42308491a1603986670dda1a1249fc5950a0924f60f182a4889b0dac226466d8dca19b249dc59b0bd10d7e197835e92730bac19649378a86171c2f54935809e0292499c041071d24c625f8457089124be2078424884717bc21184fa8a0b0754282492d8b5217aa142c5a910cd09ce14282729257152c494c5850a05249e1f083db0bd524962078440924715ec2ba881a92430fb42f0491f8df2021248ec1c5041a08b248dc20d037124660958142922f1054252843c8c8b1bb432280068d531bac354491581f6044232fc6eb0cbd244e2e3851a9223124c30746bd8d7a0e72487c2c9053d242e17687d89213114c218490187de0df247fc2ed0f4523962b68612915b03e407a884e91570ce447c483d87da0dfa40fc3330abe14223ecc0fb054d09fe1b1851684df09fc137808487fb099c41e8072863b05fc26d429d80ba201c47280e50e6203ac3a885fd0f460ab447f87ba83c3046430a85f70ff21f3402e880711561c3c1aa8509086a1e2406e81e0823317dc3fc87cd00ba201c4558119053a207a08cc5f70f1217dc02e880707fa205c3e687f911561f64414859712160b5c3dd82e10eda0b8c3a883ff023217f43d18299086a0ccc48085ed04ae0c723ecc5f702321fe43e688ab0fb218642d1876d11d604723ecc5f702320b5c17087bb11d61db2334c66900e5192e1e185ec87fb17dc3c487f90f9a017440388ab07fa10d407587510c96186445485a310521db408e82611219192e2fb805d100e1e241fe829908690ff62fb878907fa207c3e687f9115617f43d1833307920f0c30c82d705c60b843dd87510eda243412b8261105224042f643fd8bee1fe43e6805d100e22ac14ec59d06aa186421a8509053a1e221fdc4eb0a2504662fb87cd0ff222ac08c83c90c321e2416b82e305621eec3a8817d0e6104662fb805d100e10d408c87310f1203ac156875102fa1eea08cc42f023210d2124c16b025d01762fb87cd0ff222ac472864b0fb2092402e881e849316740ec88e680bb0ff412b85f704921cc448487bb00ba21a43a8405d8bfa)) (q (ReplayFast.packedGroup 6 0x166c2c487dc9203011c48048ab818a22aa427c6030bfe18044274a6587ba0f8428f475987ae1d62519c265146528064d78a0091170f5c44549b587ae26d24bfc3d712fd28c61ec8a30919b0f4c46644a587ae12924a1c3d7128526f616f89bc92db0f5c4b64a1d87ae2872474c53d11d1298e3fb886c94c31cfc43649698b362982455c29112d1083e2c6820e8a5b14b44554a0d8a86298a16cc59114c90b4e16982d8939303ac506487f81be272200dc58f003518be317887e92e718e44b9484f8f26213a53dc60514f5170601f85c086e300fc1b8436f807e0dba107c1cd041d2a8e16781490286017c09586da953f1fe40078a9e93b303ec4ec4aa184fa179a54fc7f90032005c36d45318a620d8c514ca290881287625484a714392a762a68500953715c412d85dc81d303a406d86ec953315b42b88a990f0d0db601f836c95330b6c3a94a9783d614724bac52d12e9261629684eb13092a561f7818b09b52a4e167812b028d09fe29684eb04fd28f653a8a3c95230cdc19e8846918f231c2274a8f840a156a546c12b017d2a2e1b5895d050a1112544c2f90b761882543c1830e212a160e381d70db52a0e1808978950310c421780dd065d29fe2b6872894fb273433484ad0c451f361308712870714741c185248e831d043e645238a8e0dac2914a7b8bfa181c3ee4a798b12083a53bc2df10b529d62b3860c94e710a42f784f68903120425384d694e30fb426a4a0589da2812537c4870c1d29b619c88888c8b1914352834694d70bdc3114a698d261952533c23f04761452532c53d0a01298e2e1895c94c309f446f48e98b2a23a252fc2ad0edd297604780910bc1296e52a860f08fe123c2554a598122023426c4a57809e0e2a34dc2f305ea1964333869b0c1e11fc2478a330d7a09ac52ac56b0c1925564aa81128f8709942b987c294a70d8c2214a51866610ba527c0fb06c611042f982a8949b17cc2204a4b81f60d8c4924a4981d610c2523c0c1022929160888a43818a03343244a4181c210da51fc47f0c1d27a624789e8947b183c30683bd08fe1ada255c31f064e287c179818b10d9129625584a510d928ee1b1844094730be417d886c946f0ccc21a4a358ac61832519c7c30c1928c62d985ad10d928be1f68531117907be0bf81ee8a5314a42d783fa82db171c2924103889611140b680b9020517662ec86208cc7199c3318058945b09941934a2b85f2097419249a38ac2268a514c5ef0a2523361f988cc944f0ccc2c8850a849b17b42f1824d0ba128962b885dc944705942644a218b6222b22c5c7930b16167442747cb81e61f2a44ec54b1139287e17a838d82f60c82144c289071928761b286ad0d6d286e0b08102927710bc218803506b9100614782910c910a0e141840112752866072890e942f12fc22242d585aa1cda50ac4a90c3d284e27b85ef084902c615d80b105720aec2aa81250d061af216cc73505b21d4a508c2df01b20a7a2abc5570be9283e18088b085df16a430f414d829a056426b414b85de052c190429b853608d2506c0e701b21bca39dc2930e750a5614a8a0b882617d20a5c14b0575282611f869c940f13b427b42ff851a03e417f4a058d6e280e277884c94031b244e689a910d927fe07c810e93fb0a344fc49fb860218824fcc301057916062c089f7873a1b824fac411084927ce2dc862093e3061419349ef82f203e408946b98b5a188224ec6b909390b4e16a82d30e65054e0a982ba93db1d1c06c80e70e0527ae24a89e98ae6182a4f3c3d307ae13524f2c3d307b2176a4f1c75d10d927863f3886c93bf05f447549dd830a19524edc177064127660bf810e85ff0bfc15349a79336269c2b786c88fbb1fd400c800f002e1bfa38dc7dd0e3522e62fd85f90e42003c45c49d58bf217ec45f496793aa259a4ebc3ff09cd006e2cc85a3003527562c8859d00371fc400c800f002e006a4b3c81b0fd2165c00c800f12cd274e2fc85fb12c51c1e383875693a3062419349cf8ea6168c2c78962939b0c2418386689397055c08748b98e4217e42fd88b892fb17844be83f30cd126f60e588df003126d64da8427137a127a4e4c0d901ce1bf24e3c23f0c41271616b82e30e7118be317863b102d21fe43f87ba93870edc1da842a93830b841718732937f0f4c1eb84d8937b109c1dd8428893f194c368849e911726d4333866d0d9a1b64206840f1116109c1dd849e8d23192434844778822048424289b508ed26ee4da840c937305dc1778320936f1e243178770936b104423684269367104423e84a708ed0c5e23a8316932f05644cb49b18cce19a435286490826109c21483bb0691053e0a781510c45063e342818e862f02c418b49af87b20f5c30f49ad895a265a4bec5e10bba0fa44be49ab860626a62d98620934f266c27e833f0d9126962d4851c934715bc35b49a185e2188a4cfc2f112f126762d7861e81e302ec078499b8ac213b427c4999882211f421344d18bbe13443124997860a188a4cac04102291c6e007871a93270bc447e48bf8f5622fa4c4c40f13111f3600787cc93230be417d8654931f16742c58962931b0bc445849638ef2258a4c5c18902fa1d1a4c4c0cb091a109a4c3c51b0a42094c2e74985867213ea4c1c47d09121af24c0c2f1063d25fe1f783e512d925f62d686c892f717842ef855f0b52) (q (ReplayFast.packedGroup 6 0x19ec07f806d00d229f2172c2e50b3e0754589462587b20f5c3124b138a0618642a5864296230ce433cc5390cf12c3e2548a708f971f2c3114675895229aa1f5c8cd096e1a7437483eb0cb10ee61dc8674961b0bdc3078adf95be29aa585ca310c412c260b88322960f103c20980fe960b0b944b84b038b0e1c6a580c2e305ca1d4a34fc4ad138e176604b80730bb21a7c13548a38396228a4fbc4a711220cfc310897915ca16d44fb8aff8316097c1924af38be20a3c148894f0c4213ec2a88a90889b0dac22680f315e52bf60ee829e86772a540008669054e10042f9833a95f709141524af38556078c31085a90a4927de4248891067e19d64fb858281ab035433a47ed82f61fb2577c98708692a36019835c8cf32244579467582022a32068c6510cea0342000ca95029a19a432a8aef0cf2000407f4af9877a13f257bc0950d092bd64bf837895e70ce427e894109f60ef423e84ed09de20e435b8621048a1a4c0f44af18b52078c28f4aef8c92100420982a70152109a482c2e11209231e46380be8a930d442a4838895db25243c34aeb838e075c3814ae986420c7c04982590d092b9e0e381d70ddd1bae0e381d70dd52b963108a890b6a25b2571c21b09f12b860f1851695bf133c1904add811a1a1256dc3630e792b6612f832695af165c4b14ad582ea060432a46af8d5e1a521c6c2fb071925de1ea897692830ce44a088ee86770cec2124ad382f6135a0a9cab70d3a187a058c153016101261bd88c300912b462ff860100312b3e19985e7159b0f8c1bc48438a8a210a565c1ed0109227e0ea889e95931154459475f85e61d7a051c5e301461792563c2eb0b52128c3144a098aa22822560c10705692a862e385450a39170629285c10a3929961dd8378945b261c28349bd8286051c0b0809b0351261e1ac835512970ec4493c01700320cba489c0c1022122a63168631104d212e05c80ee9077150c4894837807600fc22547f989b611b4259427380ba0a7421888068037006c13947f580362b223f4c01b158d04a600d81288513006c14447e1803626f2007c01b001d005e00d801684df006c1374019803600623d5c01b12950a2e00d828a8f27006c454430b80360c2a042c01b01091de600d883a8ebf097418f4035885e00d421847218bf2261a380c45310411b3e1a884368d1b0bc419043dd85ee21521cfc36301f628a200dc8370f561de400d879305da0a3415380f307ba1f843ec87208037006c1cf8a7a8c2b09944f843d184ca0c92041c18b145901ee01b835c8037006c42540658ada2542003c0070d1a070200dc01b0fea1fa200dc3d10f26006c3bc81d9124e01ec12b82610ebe2114032407b8d660c7c53287f880cb0b24380808300f60e7c11a822f0c2a1b3c508806487a3006c1e88aa0924f006c1e889270f262a8614682ed0c1a15cc52dc2bb063e052c30784711465249e3bc801b0fea1fa446d88d90ebd1fd646b801a8fe304ac16781428fcb15cc1efc49b0c250f761ee83df089d1f460bf84d689a3290c44543e188da183a1edc1d91139006e1f083db00361fc426885e30fca18f431887ab0ff20f841ed801b0fa21fc23f2c9270fea0f841ed801b0fe213442f38aa10fca0a1c3d547e58ebe1f9412b83d114b52a863f884d100360f6c1f08aa094cb0e7c532492789a21fc41f083db0036178c31587f90c721eac3e8c5e704ae1aca268c84b09a21fd43e883db00360f843f886370bd2095c493831e954b07444874a6785ee21423e8c7e5109613443fa87790fa20624390c2b10e411f4600d87f107b60f84193832104ae17a431582f70ff1134642587d109a21f92493c3df07c20bac17b87f90c6218a246dc1df121d13461e884d10ff20bdc35986230c42183430783210aa208fc1de846d029e024c43644d180361fc41ed83df07c218c42f4862904ae13423e8c84b11b61f423f6c18b0cb11f463f885270a9615142a787e90fda1f4427583d114ea287c307847f091e12ac35e86c914ce1b5437186590b7a062c04b851309b20d8c25948db8996212c304831900361fc41ed83e10c3619042f4854b04fa1fa444b875e8c2b074c0188234874f0a3456041f1867213f200dc7f103e20e9c00d8845154907c60f888450c2a1fd21d4c25f10d907c61d487f103e607c449343a98ebe0ea446d4a6585da213a457c6c904b2097c33443a98fe222bc3f6855f074e0ea44b385fd106e1e4c3d5828d05da0ae418f8219109124763ec80fb0be628ea48dc29101ea0aa246dc8450fe922be2a28a6490971eac41bc2ad0ef11ef613086b289a30bac18f424b881e20da0e6c4d10649058e0f5891a8253083430382cf02c61ef415f80610252004c457891c82d307342d088da82c7004c5658acd02c6092c567816910952b3e1678144958f16345634acb8c0e2b2a566c607059e2474565c0610f792b262d1858f003129de0e58a76958f168400c4ac58f0a25e43c14ac38286051c04d806695830c041524abf8a9a014a2eac4a70c3e175426a43c58bd60f142f2429b86de113a09dc13b05352af629c8abb867229ca55cc28706592ade31182470c3d2ad603986e6956702a40894ab181d610d2557c579091e184a556ca750c1a183c2bc847f10d92aae33086b08d0b1a140c64aa98396077437f491b838a246a553c103086126960f189a4954b) (ReplayFast.packedGroup 6 0x21024dcc2f7137128962a0850293ef13bc00343d1830a0f424dcc621137218324f6c6210c4616cc44549dd892a271e2bc860a932b16842c6896292e305dc4ca47418bf217ec3a0468585c225c20eec1dd121d05460a88684937b05dc4ee42518e9e036412849b98bae0c7a4dac2b9136306c40f449a58dbe103202ac605002d00be02a81bf008a00ba49ec26114491f8e2a585910a011b4e0e386fe8ceb120c30740a783a2071c0eb86d280d301a4053861b06321dfc33a881500021c9c17187cd85ee1a7a33ac0690632186c00087270efe029c17b893d0eca1f8c57c82cb0f32183c24a8483063e26e42dcc2590751029e03483190c36000439382f70efe19d440a80a703761a7c098829f01821f4c0bb818514d616e4310469f93160c8233ac2f70cea01a430d831900021c9c3f1860f092a120c18f832104b205dc1d4467580d2186c18c877f00021c9c3b281d105ee19d440a80a70f9a17f43cc85bf074e0bfc310862301ea06b412280070d3e00a40c2888a8ceb01a430d831900021c9c17b87e30c4226943cc89b90c1e183418f832109061f0c0498674934b01a43bf876510c62be40e8812913da243a4cac1850cd124f617082df15f2205245ac3a7134a1882068c1cf0a0501a630d8319000224f417b885505ee252445a81bb0c360c64000872f01a20a7c17b80c115be109c2f9806884a309443a7493d87ba1c52029c03300a522d630d83191169231e2ca85ec916b00040538a2684a3039c37f41cd8d961a520dac2510369029e05381cd10ff05f43e947cd93261f162fe8798839b0734053860905ee1f4c0c281770f8a188431185b9911609142dc82a50be626d23e2c0cd018a042415382ab051e188412287c48d3f0a7c06081151196222a33ac23f107d1986060899503f90d064e3883e85b3221408a802307ed07361ee80a6817b21543bf40a78002073439687150e4e029c17b871f017a12341ed87110e5221fc1a0872b0a8a07ac33a8b110e4a22d438e40bd81821c7c304869f084e0b642f9840f0e52188c310872505ca27dc2d4871d0e5624f429140a785ee000439387150e3e0344053848d0e220f6c39483410e5602f414f81c703ae1bf205ec0010e4e1c7c33a8b110e4a1c741b588c7017a26f21a0c60913ee188a19ac1d90a96140a068c2e3150e0c82053c715162a198439481c703ae1bf442880a701a201a216cc0c10c4610ac19989590e3e13cc16c872b15ca2a2419a89c30682136c4d88183035621fc38841cd8ba6000439387150c860bdc3e681cd091211f430c88b915a6168c57f8712839b1c5434f87cd039a2664213842b081e18844bc8ad30e4a16a439583350e3a151c4ae41cd8d3e25640608b150e5214d4211899b084a0cfc31184a712da28c40e64b158e2a076433047cd85c21f3418f4661853e1c52121c2430a290fde21584db022a02444e1837707ee012c33086c295a718845698622875329541d44b1394b2044a57cc8630e8d073612e81cc95e71044209812495df0cfc2154ad3895a28c2513c3dd12921cba4c0c4a70c4522be1dd8af88957287c45784aa800300044c049a18c0e18145774983943e29541d484aa93030ac43c44941924a1aac1b3400180021aea459c1c503d607f2435c26113011aee158877e80030ac4000877088ab14e446442d188aa10c20a6c6570d75000615882f7029a000416888b28bb30ac439a42d1800211541684001800217643d68b0d1009176600085d88fa70bdc19045d985622bb229bc5370ae20fb43e340018676000443c444d8b6a156a1fdc52b07f50b9629c894081ab06b40f4400185620002034c2f70cea0b92000c2f700d2041c33a877d00022b7c10b877705ee256406a8781089a0a4431080d103061762226c2f705cb1a7c4ac87d281ab256410b877705ee0b9439a81830bb21882000c2f70ea62bfc00080d509120bdc3118ae5094611343c140d588720bdc3a98aff10a2041c4ac87d30522034406a87808fa70a943e982a681a317cc1478427084a0d1406840d5800210e417b814d0ea61ddc083854d14d6128c226886b0b7e0a9c06a85f3158a289c2124959895a2b4a2ecc32509b608fc2ec486b863e287c12f825912b203fa34fc18b064a19e604b84da80d301a419dc2b10ef501a643c82d105620bdc3128069042e0cec39a8183091a21ac192869f09b50cee22d877508720bdc3128069020e0b943c083390cf20cec1bfc5fd0edd0cee29c833905ee18941d389ad14d618840d6824511920cec4bf898306fe232c32c406980d20b4633a81db85621df2034c45b0003000421c82f7020e076c15886250ea61dd43c083390cf206f40df8069082602a421441db820e0ac417b82ab054e18841228623095a129c14785f10c4a1d4c3ba878103b614e419d833909ee2324244821f0955076e3ba87810a722bca000c2f700020ac40a6c8510e69000621c82f7020e076c000814d16260b8c16883210ede133c4d04b13962617ec158898e829b0bdc312814d162a1f4c15285f3051e0a442128427005601a258ac18b152a0c9412f875a8fa7189458a84270fa62c1a58ac625015203fc3e9c67b0cda0914310400189e60bdc3128439020e07643e980d50ea60a3447082b914d60c8412c8203099e00020edc5bf0bfa0ac43b740d583b2076c0e4876f01aa1bb2034c6510c92)))) (q (q (ReplayFast.packedGroup 6 0x18c44eb405980d21be402c886980ba20aa430c2ed0f311fc6047865a8fc7180c3cf47dd86c61f5a14dc2ed05351be617686f88f271044213477984c221a43a746f980b2184a34cc48915dd184e2fb829b8c061e8202cc05900d21e2402c82ed0c061dba0d9c401036617d202cc06900b223fc176829b00b2184a14dc29b00b20bb44a487988537016414d82ed0f3d0a6e02c82eb05da18c442788630e6e0a6c3cb895b09461be434c429b8c6212fc31486990b8e00ec14d469987fe18a427385cb0ef10a6e25f893105351a1e2ba89508cf7023c523455394aa16e42a946138f220bcc17a89eb0cea28d4519855393e221b21a0c289126901661a08058884306244df434180d2180c3fb42218252063436d81d1142106360738afc80b301a40c6817102fa01640c6818502ee0bcc33a8a5510da02ee24a829280b32c9c30186050c0e1db43a88a9f0252018454681450176039c36d4027844608840138058852715fc30941b383660aa20c6c327031a0bd4119c6750c1e12542dc418d831a08f4193418d831a272c0c68327022a19d40478232831b0bd40c64251892a183a0c6c18d064e19d4119c83f13d628ca0c6c32704ca023c08986750c1e08cc24a818c84671834307855308420a842fa418d819a031435e8657051e183c210860d0b0228142fa40698f260bdc190817702fa0c7c049818d068226bc03484cb0f421884311823f0cf626f44b880c5019a213433e82930d320aea0c6c341031a1e4c3c3418d86820bdc190817d0f2605dc0b8831f012626bc3e08069099606343b582590d0d06363a782cb03a204a44b48251031a1fc41d7858904651e4e17b832102ee0c7c04989af0c1e18343108483092a08fc2a8886c8c4b281427d434190fe0bdc18f83d100d20c84049817709960d0412c86250c121a1a37fc29304060ae21a0c62506811a1e4b8867b0212290c14782a68cf7222c311426b83a20a7a0c6c12904a21f74096818c846704a43ee8aa90dfe084402f8232831b051c0308a7a80ab2a4c030805480a70f2c029413587520f444538135026209ac0248b2f063217f431b83db0fc6152c44f82e70f2504d61e88b2f099604d417b818c84d70ea417b826a87530ea402483d10e5a0f6c38a43a98e3e1cbc17b83a88cbf225c3ff404980920d6e19d8722809301243c0804905621ca2024c04905ee2cbc265835b07a206321adc049026b0bdc59784cb0c4a0c840a78ae880930bdc1e8867b026a197c17b835b165e132c024868710c101261e8831f0c4a012209ac2f707a2229c1ad4049864204d402448a785621e1232fc2f706b609ae597865f09961894311862104d60c7a33dc625063e0c840c081750681197e431852d85621e1a22cc48313e90ee633d861886b72cbc38a83d10e5a0d6c2fe83b90e2e1c4c1468459057213ac295831f04322b8a1adc72f0e3e0ea2024c17503020ce429c852d04b22b54338865f06f201241ad80cf138504d619c88f1026a24ba343c637064205c4453452d8a5a087c4c2426b847e03220c6c621063e0c8411f8093029e09ac343818c87530f441d44b318022002437e4b2f8c360c6400080690e452cb615282a703ce07944564b2b86a215340ec8506929700d4217834d129524f62d7893c96532c9c39a82cf0ea52c9e16582c90e652c96023837c96470a343ec4a098c1a183c1de846d14112c8623f856a963f18343078a55163b0ef424e456b8afe15ac35e4b1b8596216a35fca2708690d6e33386bf06b52c660f182aa962f164c2804b1581da03743814b078c0e261a57fc55115ef13c4289466b881a19ac36a4a4d81f62932578caf108611f2e3e585be949b29343ec4a81806a2a02578c42f006a036c1974ae58f0a29243a64add88da105421e4aa384ba26f2543c0fb0c422bc415549ed82522722449c54d112526a601b832e932f181c00c46d3944e050233dc5971171170607680dd0df914960eb86d288b30a341d382b90c4209142ac89b5096e1a5c37443d18b820bdc1e88459019a0c843128109054e10044d4897087a311641e880690996149430489ec8b83116417b8625150d14962e987c088b3174c17b8af700d21494158876f074e16fc3118621158a078c07984a30b5211642e045258ba61f0417b882d0e26149429785350e562b94394452595ee1c5c14682f700d2132c57f83a70b7e26ac4cf81e3132e1cac33d82650a4a0c9233dc71f00e619b434a867b12f22c1c0f481b30be9149638f8aa315ba177c2d4851d0a4a151c1b0837d0e392c460dd829e95ff2bdc17b83210ebe2c4457f876e96230bdc3128ad50d26267c4da4aff85621c5a4dac28d136a0e9a0aac1550c452be63c185230ee92bde2e985fd0f812b962a0889e82a3189431180c986420c7c0498150805f032401742738bee09ca017c33d005d0fae1ec83ea95470f4c57b43b98c6e1a1214cc3d3077104ee14c813a951b04a455148a38592228a513c3cb151927fe0c083268f831f0451388270fe60bdc54389ff019a0c843af897102122b7e20082a6950f0f4403484cb02fa032c5438a2b01f603e433686d915a726ec31149ff87a201a426589ed93da05dc4ff4a8782fa032c0874a278f821e1c3e0884185621cba3e0c9b90fde0bdc1d4c62100d2132c1d4831f047e1f021d4c60f090612543118621063e0c84258823f0752) (q (ReplayFast.packedGroup 6 0xdde25b86e9094e12b41f5869d091e136c0c3865882e703e40b9810e869328c454d4091891a032c08a810f110a266426b87eb06ee024407c8023076a0d2435286c50cce191c259830713e51fae246831c826b016409a423b8fd6052e176828d11c20c8415282b9029608ec0498a6913611fc607580df1002016439547e585ee175a3dfc60f1642183223dc99106422a8c18f43878a660d8c3f84385886210d41c2838686bf13b427587be849311ec124403380660f2c1af41018202112a012c0250152213207fc2a9054a055c07f43038ebe1f9449a82f5060524d651a8a6f0fca21b451989fe924f045c05c8a1a92330d4c1a6892691ff0ec400c800f002e0cbc21748c78bf617e421a8773001e0d723e5c3010f9522a62d489fa90bf128c52947f5808e061c08947f181f629345148ac708851f7616587388f33181458347918ace182a2ebc6230c420c7c30685d714111de625484428ed30b8c533871087530ea439146eb8c1a183c1de8aff0b010c16182815505751a7e58d87108c2b16ac57b430394de0c7c19081751465090618182b9048218822aac6190bf61fd21f8c0dd121d034e2a588c6815b043c089801f01a602bc05685f482db02f40b680a0844302f411080a087cf1ecc3dc88970ead0f8653a8a550ecd08e630682b90576183c2aa84711639086e30682b902960c7c11c821b107d0a6e1f383f1161508860e8822082db1fec3b5816d04c21de458d88e10f4108863b5816d04c20a6c18f416d915223fa05ec0a1017a05b43b180fb0442222c31887690c2a1d7c51a860d0c1e15cc4a689e282db02f405087fb0fe218c41f086ea817b1fec05080bd0fba18c4228816d0ed1081e1dd84f682db222c3af816d0e6629243a9416d946a18543ae817d14de0c9c42f89e2817b1fec0508207017a081c0b688550d3e0c84075817110b21e443cc416d85da081c0b6455387b22ad42de42078c62114425f844901e6081c46c8784840f2924103817d11b21d32103c88b12621a6c4758113021e1fbc572801f018619a432c8a6f080219242a9856b055206c40d6805704490286050820711ff20540c4829b064108863f888ff0eba1d94110885491ff1fc43ae87630eca03ec0c489348fe3222c498869b106a1fc2445c2f513b520d60c489bf11151fc640480fb0c251a6e0c28ad8840f028410387dd017b02f434d81890efd1a6e193825f0efe26fc34d420781421fec10387dd8eca23fc42a4207840e05c40c4898b10b21e64075879185962c6c48c8aea840f0c84176816d8c061e643c8888a8143081c3c382070ed61fec18c81070142203407d87f302da05c414d831f149a1f64155883504b20a3c25189bd09ca1a4c22e87dd03d105b640680fb0fe623ac1938113021e0c84413825f04b2007c17a86550cd21fc4200837305520db40f1816d10460d8c0f28441082e2132103c2070f851bae4b88177030a1bac3be47c386322b02375c0fb1262184e4af83d507ae110a103c7fb040e184c1f087690ec6270c3ae832706420bb417a875511ae18343b387c303b229bc58d873287c325c40c2817702fa05c442c89cb12621bac1f0497192620c9c190826104be0bd43f789711015272e46c879e8c27174c309875d0ec603ec49a89c382e205f439989c30eaa242e146890a938703ac58d82cb1232029a49ac113064e0c8404782f305ea20fa309c61310b30a3417688588c27184c0b8817d02ee061449a89310dd61e5c3c889708dd703ac58d82cb038e075c0a1812b0d461bac4b8c0fb12bf1964307860d0ad6253620a846d087d24d61f0893185e6096418f43e194aa0f842bf860c8c27016430187970f2203ec193825f04b20c84087811305ea184c00f86550cd204c432d84010ce61a4c15480d3000a105c51d81e88c270bcc17a8a550c1a157c2bd857f07c229bc4f081d90a9624a428584d18c02261a1f0c74514c203ec20a83e1087d081e10384d10c2623fe17687e38c061d52309c6130641134630988f309a1184e0b8861289a323643f140a188a2292422884bf0892184c27081610141081e22884bf089220dc103861309a213840b0836f08122b2c55047fb80b220143fd80590ec21f6c44587fd0c62236440148f18b2617b23fdc059100a1d843ed888b11b201643fe88030c061e5414682ed0fb21fec25f85ff064205c44eb86010e35222e0c4832704be1a6c42a48698b1a140a42fc7c307bd184e228895e83f707ec05243f98a9e07541a889468467261c58b40a18142069a110c9d101061a6a103c451142d04260fc80d080d31cec1a4405980d20424434810900d21e2408480690c261d443fb8059040e0fe43d1817705960c7c11982210ed91efe50286b701ee1ab41b389248df3032c42f41098212184e0be83f8821301a402e810889a318c44a64387870e17b21fcc0590641042608483f90fe603ec02c88c50fb20aac190831f051e08ec0bb8185031213444b843f9821201640348321063e19d40bb8185031203ec526895b05560f541fc823b0f7d042630981090c26081e02c828d040d04263f9828d00b20a9c15282ff06420c7c07a8109047625c433e82bb024a2bcc2388426840f0bfc15382a505760ae418f86750c1a03d411d81b10aaa086c103461380b2180c309884f10aa1e5c3c883b30f3212fc190831f0cea05c40bb8a330f3e) (ReplayFast.packedGroup 6 0x28a22ec45d01451ed61eb83d90bee187c3fb46a38032005c00786a28f6314d42ed47ab8bf217ec4a5477f86d60dc23a3c1d504411c9e19983d507a60de2382c0fb088510f621e85ef0e070f541ec85128d770c04382427b8c1e11fc247838d0b71077607681dc84db09ec13680848147028c3d587b082070dac08140a381461aec39340a381461c0c0e8877e8e0701643fe87470efe028c16f87028e8f1f3430187c50e8d028e051877f0f6a208c408876583b2211411040a38f6a1d9405188971021028e3bf86bb0e4e1eac3d880590ffa204c3da860903b2152c49488250c8220542af850b049a0d441aa824f00f201d405148258d761c9c3d587b10f6a182405e48238f6a225c3b2470983d61c22409c7b510261d942ba88158c1a1ed2404c28d0be9200624d82928b9b131c2e64675851a0c0443185bf0c1a19d405d80b08fd7091c2de410186d604023dac6bb0f561ec440a877f0e4e01643fe87b50eca0b840e887eb0e0729dc508818d0e051f1643088fc8f6b1ed43d587b1102a20bc3e2425d84ba0bcc19247b58e4e200440488130f561ec43da80fb05ee293431082ab06c216a40f1851110331474232481788a61502400c72710021eac3d8898b0fa61ed2400c77f0f561ec439380590ffa200458a8813102a0b8c48485f7086a0f6c40b8a2705ee234c0a448018f561ec439380590ffa1dfc40a81c70fd60b8c42d47eb902a1c9c3f587c48f9b1f3440b47eb8e8e1eac3d889930f6b205c2fb88148f570ab43bf4691874e16fc0f480f50d211e4e07d85be8f1b03941684009801224623bcc00913511d2e0048af0868300241a0472b80122a02385c0090e150a26004828884df0024137432f80120cba390c009111d1c3e00487aa85170024145430b80120c2a042c0090109006e004801a8dcb0ab43c246c583d611921d6c4ad029e135a1d5c45308890e8600082ad0ddd000600483190db61bf430d800107420eac1d6870f0d891b6e39086ed00b21cac4e486e502fa0c8417686da8e57002402c870b0de51c8600480590de61bb438589c910fe1b9236dc0090db60e84427470f88be23fa386c54f080e295a110ca2504411c2655082208e0b22d411046fb950e088237bca9704411bd6459822082cf059c11046f19086088234dc83b0441184e39082208ba322ec110450d8a1a2b120b1c1630441173654582208a47148c110424d8a1a09322e4c8e90441171e4ae82208b8728341104547920e08822a2c97b0441095612a82208a0b14141104543926e088229fc53f0441150644c822083db07b411045198a3208820f5c1eb04410dae1b582208a7b172411045218b9a088228fc5c3044114762a282208a37150411044c78a8e0882234c543044106de28681b688cb147c110440b8a3a08821b8c52104410dbe28d822083df143440c407f8b8e088203ec50d06e101d628685d0807f14341b7403d8a7a088201dc2871289002600486f6802709e4196401189061e4a004c03d0df600ec382807500fe01f407d890b123e17f438680090592222c37a89310d36184a004c07500fe01f401f86fb00761c1407d890b123e00242fe870d002600440f786e502fa0c9c08781130642222c11e80c1011e09ac30986f483df1c3403a807f00fa220400989c910b609ac37a81d9112e1c2201dc07500fe01f401f88810076114441b403f8026004400482ad007e1bba033c3c7081500fe02c803d85621bc201dc6f705621bdc009800900222cc401d87b50de500ee37b846500260024008870300fe01f403a8469055a1bbc387803b06420bb448f82cb0e9500ee03e8075035200f4382872b08a6004c598800900221c0c01f803b089e128c26385f70e1a07bc37280eb029210d41e58a2703be019a387c07d00ea0ab40d48013002200243778469007a1c142328b310e061c3c03f807d00ea004c004801106420bb448f8b1b0e970b343f5470f80260024008870300fa00fc01d844f0946131c2fb870d03de1b940758b1b11c511a623280130012004415686ef06420e8c009800900220bdc176884f0db5119637b80131662002400888010e0500f60098b310e56002400887030872119420e803d018227643a586e4807b004c00480110e062cc4395843908d200f423246af86ce1abc0f443b1830e2c4a1c1c849005a13da01ec0fb007a1e341d8870f142a12a43bc85a9087e0e0c2f982210a220aa21d8c60107620d3421a472b80260024008870311362cc43958823104a09cc307870c904b00fc01d844b0e0a01fc03e80750952256c21888808f1b004c00480110bfe18143878a0f0f19208e395801311362cc400480110e061bdc4118705007e040a411c0c10026002400889d90c9a2724372480183121bea3f8c8cd030e136a3f5c70d12221b923dac0590df70ab437d479d800e13e2395c01311362cc400480110e0620dc382872b0182004c004801108621bcc245895b0e1a12a402e47838ada176a395c07f00fa01d400980090022276439586e5110210c43a5c9c90ded1cae4ad80fb11ed1ba607c8179021d1b1609a86f2847702341be42218f0608ec11085fd10450886158823b0d8a1d2c16582ad0f6a1fc4304872b00b2200458d826b04421f9441246c5855a1ed411d82b10e5605f419082f70c06209234ec3bd09b508ee3ce82ad04761ed21f5c47f0c15))) (q (ReplayFast.packedGroup 6 0x1ac32a41c380d6070a104c06b1159072e035865a82df0ffc274413d841205bc09e81cb041e0d3c54e420f83c2185c10782db076617f43b787530f0a1dd429d83010536143428d429b8f0a0a34180886f13f60c1428682bb08ea28c414d82630a89083e0e5854b050e192c280416f839604ec2fd85f9002e00643bc81f70a0104f610481e10bfa1dbc09e816f0a3504f62fe876f039607340f085f70a020ccc1a786190eea18e43c2853b07da0de41b0813d0c2508260ec813a839b18ec30c41cb827613fc2fb85910bf617e42ce8017001e0064198861303c213cc4b385fd1506162a09dc13b0bf6263c281851b027617ec4c781e10a0617f43b7816f8a9604f6180850c82770ab40f0813b0b3a04f408485fd026a1e2c44e822115061eda09ec13b0b3a04240f085fd0f2a227415682211006267c3d6413b83c217ec2fc80170032003c1d04001917e005c00c800f000104262fc85fb130e0424280850703b2263a077c13101dd04262fc85fb130e07840fb85090b3a005c00c800f00021bbc156898e805b17c41518516800f0e0406f80a101b2039c37781290f1606ac38c82df01821074003855f021210e401687b3027615b43dc85550bee1eec4d5830105fe0e9c0e6886e82770b7c06c80e70dde04a43c581cb110e1edc53c87e1027608d4117813d00b608240428601098a1eec18a896102dd04261c087af000e157c06f83810142036407386ef02521e2c060841d005a1ecc146840f085213d42fa402d839600b4068850907462afa003c0df07021c6405080d901ce1bbc094878b035603041c987b9000e1ecc4a88011072e1eec300802d85be1fa401680d103f2083a016c7e902121f82003c02d02521e2c0d58535000e00b429a87b902521e2c0d581eb00d600445398abb13ba0d143d384c70efe1ebc1af82950f3900b6094878b0f720b7c0e581ab110e1edc53c8969117e11ac01687bb12a20e5a016c3d30f6604a43c581ab0e120e64003c4eb109229cc14a802d000d0f4e2a588568733149c29588570f650e5e035828d0602184424a82ff074e1f644fd886f048a1ad44dd439381be0e0438c80a105be036407386ef02521e2c0e581ab0182155414682ff0bee1eec4fd886f06020e9c12287d9039a221c47d89d4839b174c4bc84e303d207344dd438181be028420e805907521cc41c085f70e5d0e0642280df00b2039c06c86fd083a0ea439883810bee1cbc13e872d03f2034453f860c8703037c02c80e701b21bf40e5841d07521cc416f88df15a1028638980590ead01c60ec888280df01ac36b86d50d5a1b241b2861480d71f343bb87a900d61ff43ed406b80de1f9c035843d0fdd01ae3bb806f0fce01ac03885390f9e279c03587b50fe6124c39f80eb055a10c421087a880e301c4199806f0fce1ed43f9806b07ae0f641ea83d3110a187c1bc84d50fee1f3c249869b0e7e0e04524407180e21dda037c77700de01c63da87f300d60f5c1e984d509262ac439f406f935e1fdc2ff84d080d702844d787f70c621fbc3bb8399072e0e4c038806f00d60f641e9843d13c220ec2ed855f0e3e076444687ce887b1ed43f983d907a615b43d840a18d4602843f3843d0a4e210c29c852b0fde1f3c20184790a3e17ac14484c3104911e6201845d0d4611e42f5828904ea12f42a18009072111e6201845d0d4614f42a1839108f200222a1c45d0d46013c042816509d10e26201845d09720dac2e18009071110f6351884f07ae0f543ef843d08be205221ec727087a1fbc35180a10fce100c4d787f709861c0c1448542887b1ed43f980a10f061f9a050c6a301421fbc4218777103e1f3c41b884f087a1f7a427c4bf1049207e3bb871f83b20f641ea83d306f2207c2ed40a18a961ddc0ec89290f6a1a8c15682b10f521c7c4d787f7097602844c386408ebb076449446a38eba213c43089af0fee18042ff86a2910b14ac381c4eb0e05220620184e090c30ffc270484f87ae0f54228845f0fbe2056382871e8ebb1ed43f987ef102a213c3ef884307b20f4c2ed855f0aea1d7421e8746909f1f9c3da87f30fde15b44f28843907614d43f3483b8a5e1ddc41b853b0f9d20de0ec853e904b26bc3fb48158fde11441cc8397072601c4037806b088a2054412803f106e1c044f048378f6a1fcc3c1c3d907a61e0a412c7ef102a11441b587278f9e1c9c217482386d60eaa40ac52f0a760dac3e7443d87ae0f5421e4813880617b2081c103086120460f5877e8ffb0164158871e8843118422e84210e3d1f3615687768f8b13842748165034a1eae042828b0a7a17aa048c17f0121116e18089b484670e8c119434188ba252a03bc0770681040622d81008c8711743d546418a9624fa265c4cb0c8106a626581a889c7132c321424f8996093a051c4e30145139e27380a289cb139405144e189c2028a274c4e9014506860d080a2834b069405141938326028a0cac1950145065e0cb80a2897312e405141a38346028a228c4510145137e26f80a288af115c051446388c6028a204c4090145137626e80a2880b101405144038806028a260c4c10145130e26180a2897b12f405144bb8976028a25fc4bf01450ffe1ff80a28c6318c405141998332028a0cec19d014518f631e80a288bf117c05146378c6e028a316c62d014518d631a80a2833f067c051463b8c76) (q (ReplayFast.packedGroup 6 0x1d9c3a983870ec60dcc3e58451074e27ec122886f06020bfc29c875711fa1ccc4e080eb086a0ccc51384550292051c4bf815f03520de404385110ce10e1e07d85bf0bee1db2038c73f0e26113c375875500e21db421a875301d61ccc4c9879880e31d4c2fb844f15621bac3aa876b089e1cfc389873312221c6c3b184f3108a244448580710eae18d41c346eb8dd6113c39384350e6603ac3a947278e7e1c4c393887f0ead113e22789868f330ab43ab444f8c021db422787990ea9113e39f871306e60a3418085bf10de1f6407984a30ec6113c01f851b0d7512d627b8a0709d612d23c1c0c50b151c7e2ee871f0bb51de614589388eef0a44505473b8e761c4c39fc2b10ea51cee0838727014101c603882208e4f0ab43a947238c7a063238fc09707f91c6e228842e8e1f0ef427b4037806e2c6a381c5f90bf6002421a4549898e2042053c40308ba20dc03e8548806f04c459480eb086a00dc13d812b014d1bce51b88908dd7180c3b645ef833217ba36cc0b301f6106a366c39108a601f203bc40700ed1b2e01a884b08610b3e2a782ce8d9327043a746bd88be12a43bc84368d3f0ccc448446386662b32167c05108c60b3a33ac7850a961e020d0c4510ce906560d081950109017602c841d00ba042402442e7842e0b9a34ac13f034d19b604985428993132427345ef88be139225bc45d080613a2155c2ab0e69105631e8ab8855712dc3a785d90e2203ec20a82f7149a188415585110bad12de2ec871101f616fc2fe87368953117c43244658d3e1c8a21fc6ad05350b5615687b685830b5416087dc85ab0b543c54415855a1ce21dfc66d09ad089645882250d790a8625084d6844b12a407d844306c222c415082a903c61b2421f8a150b521194293830706120ec403986e70d2a25dc20a85ef05ee07a44d881ad096e2c3c51883bd077e10a411283fc896f149c25b855109f2146c28e881a8d9322c425486c901f60a8422182a90a222852150c5f3054210fa364c8b10d7b0bdc43d46b790ee1c5233dc2ad05621c62045c2cd05ae1e2a044c08901161362336c09509a90236087808d022114661cb86d8861b18f443e42c98412291418a42738a32179a12ac53d04a9047608e8788802b002c00a80dd0e5610d422e835c823b047418c82730cda0ac435e82c90f4509ce139880f05621cc415687bb061a242c3d142738cda201c415867b08a209ca33dc67b061a1e8a33dc2ad0f760ac44688730859319ec16482cb0eda1adc3a8467b8cda201c33d875101d62c6c55281d7150a04ac13d467b85621cc43dd817d11fa1adc181832711160bcc3b685430cf609aa35ec28d05da1cc442a823905da23f439846b785621cc40be8327111624c412f835f14aa29bc2b583df14c519b6158873100b20472334c54f08060e4232dc57d0ad2196a32bc539067213dc55d84fd140e17bc2778029018e109432b8485092e0e02333c4990855196e0de85b88b2314cc1b185128b1f1dec19ac58f0cb60cd408488030ec2140646c8804833b067404243c38a020f0c2f143358cb60cd432d8591108a201232dc6690cb6186c15887230b1e199a32dc8070cd21ffc336858f0ec2225c32d414d829a17d22c0c0870b011ad60df833d09f519b62c78761100619b43ca8603100e0ab43de87ac8cdb0ab433646a3851a116c15d869508ea1b2c206469b823e04842dc466d90061eb415887230b1e1d8443588070ccf04643fd434f8a6a26ac4d68571051a0c044378a0f0b7e25e415284a701ea10a4131834f00e619bc34a873b03d1163e2c7855f0cce201417086188ccf199c3ca858f0d36200c2b9866d0cd11a6e2e986670f2a0ab410d87ac8ceb12fc222458f8b1e1834402466d851a0bb42e141b5836a08c22c7c2e10c32183440285a30b1e17ec38d46678cce19a615687ac8ccf0744301880705ee243c4f68743064205f432a46638e1e17a20cbc197034a021232dc8050bf6196c30c86630e860b8c3bd4663900a17ec3bd88050cb61864166879505e2042447e80488cb7165c581465989420e64366465585621c8a167c403071d086e14682ed11c20c84049821a831b153c4094129855a1dea02ac129059e27243038055031a1bca1ebc3bd0aa20f5a329c63d034a065c3d543ab925228b21c4c36b075611a41c4427b95861e940a3418f868e04f6354829a82772134107408d811a063a084c109027a04ec0ec877083c301e403a85e88213078409d810903b204d43bd406b80d609ea325c06b0ce9191e03587be86ef01ac1bb447b80d611ea181c06b060502460358090829701ac0a5462580d6268a30bc06b0dd508e60358238843701ac10d461380d624d224fc06b093d170e0358a5a8ad701ac2b545b980d6211a2cec06b163d162e03586248b0301ac596455580d628e2064c06b0191151603585b88a8701ac41f44ab80d612aa28bc06b130514360358ae889ff01ac3f644f580d62b521fec06b07f913460358aac898b01ac51e44bd80d62a4224ec06b14f911e60358662816301ac058443d80d62882214c06b12f9063e035818e884301ac4e643d980d621b21ebc06b0b010f56035849c874301ac4d3439d80d60e721ccc06b0c8d0e5e0358652872701ac364438180d61af21afc06b0cb10d3e035866c862b01ac334407380d601ca151c06b0ccd0a6e03586b6841f) (ReplayFast.packedGroup 6 0x18842d689ab12f2188c45c83b3063e0c84132814f12861a8a20bc82f006d0fbe342803687c30bdc4bc420d8b2a00da0f9c20d03e606e211fc5e1047e176a100c5b70402156a051c93b068e0ffc08b80a281430284247860e81430c04146860d147e0282161c0fb14862502140c28105860cb2198c019001e005c19843df80b21ca21e6c857006d07560ea8036875f15d42ee439b8a7624821a7c31f04be2954286835f14de15ac1ef838084770d3c3b74095812a08ea1c3c77104721dbc1a7837585ee183431186b30c1e0c840a7857f08da15121a7c6030f110a4e51f89310a2e123c149434b88fe17541f54011802214644dd42b9851a0c0415c4323956e0efc18a431d928e00da18dc281006d0b6e2c38ad685430b0c01b427f896a1772074c0e90e69088e16d8036843f04f41a5421d808e0df404a8112843317e42fd80010231076e228844481fb0bdc08e40b58a721ad2013c02710a2086412c80270306087c29b80fd143e02d209bc557072503f629c84eb01660a840ed40b589d614e410f833d0432096412f820f062a009c0c1822308020d7c36f833707b215a442481bd043a213407e82f7096613641ba85130aae02bc05a8136844713ac29c821904be09641af86df004e060c10f897504fe14541ba831d09b218742594219921a009a0edc3750a25009e29c802704b213ac1a74027804e02241938a1f04be0c52059c0b309b5009e29c84eb043e0ce419b8223004e144c1ba833d0a6e10042fa818b072615a42ad8849043229544e881da831711cc23784d482f7129c30f40278a6e087c44b82230672009c1cd831d02f6062c0c48553094e188c18d81da863b14dc19082a185420e6c17a82f70aa50a8654a83ef016711b426c408982f6062c18a40278a6e087c19b889706720a842b48537043e0ce419b8897054215642da8223067a21240de80890cca1b1c2508a95004e02cc0bd831d09ad02ce54a86490b6a0d7c36f84b309ae0c6c2008adf0166155a044c6d5143e12cc18a808904be062c1f78a5901310c760ad832085430e4c1cb831d0dc61b4412f85bd094225641ec4223843e0cdc275853906c609fc2898917048a145c29c827f09d60d8c2898245122e087c19e83370672088c12f80fd035a21242b483970702129436884ff054103f61b18513048a245c07e84ab062a192420084170aad088e29c827f09d60d8c2898245122e087c19e8337067214dc18e85690ab2088c07e8327031611e218ec393072e0e0437186d109fe16f42508323152a155210fc4eb0a7214dc27d84f7037e06f410f857b0ad215f418e818303120e1c1c986490832091c0ed8363122d091e23e842483b7076c359824683b7176419d8ac903b50e1e0c5817b062a0d3e121831e848f1cb439787310c560462121c24704850c76275853909ee13ec124c21f064d07be00d85e4833b11443e5419385761bfc34d41798822121421240ff8326067207cc67701fd036e07c80db02f21e9c156877482f309240bc81ef021218642fc87030b4a03ac4b241ef8492190c18e81ef0ee10d3613188ce856f072444941ef84920c740f78701056d07be31c831d0f0a00dc124831d0c720adc2298ac9085e040c19981ef0f0215c447c431d855a27540bcc24911ba0d343218179086a03ac15bc77d044a26da0bcc8dd0c86046430c877301d605e213dc5af06ca1ac413d88bd0bba025c1af830912f109ee2b28577143a187a06dc0db049304a43d6412f81c217bc0cc845f095209243698a4081b7036c07cc2e305ba1dc206dc0db01f204bc56485f7055e1e240bcc2250ef904be07c80db006e042409782ad0e2a1e042fb82ad0f1217f41a7876e825f0dcc372863912ca03ac08488c70c3103e63b88ab1066603ac42d81bb03b22b9c0eb81f70f6609ec09585f70f16224435d87ba81b7036c1b981090ee203ac218872700f6052426f861881b718ec0cf85fd0bf217ec06d8019002e003c38580eb01d1036e30c89030ee60f3427380db0492051205ec04707f902c60bc830901f1028605885be8127124c18e407186a603b421940378ea61e6439d876100e204bc01b875480e301c415b876b0e6629bc1f080a10eda0bdc359860f0bae0c84544849b012605d41ec40a1825e1f8a038c0bd0eb60c6439f80a10ec204bc3aa860500e10d1e2288430817b0c6439f80a10ec204bc3aa80bd006e1cca05ec3190e7e02843b08351017a1174389817d0e0210dc3b180c111e902f615b876b0e7e1c4c42a82f701790c9622e882082bb05ec17a832482ab16c40f382f3107103e607c8155095a05721a0c3470056008c08a42b7825e115211cc2ed051a086c30685730b8504be097876b0ea60adc20e82ed051a0ac4389885511fa08e215bc73b0ec104be1a088530e661d5c3a9812f0bf201c4595875a825f1cfc38982b7025e0e1c3b1412f8ea603ac58089090eb610d42278a27074a0ebc0a4814706ba057c005c00b025d1d5e18c87610e7e02821a0c05d0bf217ec3b0844f06821d6a024c05900911c9e32181090d7d00de01b87528e37176c11f83fc86f714e4112896d060e129c310829b048a16ec356891b054a0da4147884d097a01141bd46eb8f22182c2bc8380817b02f43b64511808a011c104444f889e11562fe875480f710d43b9807b053d113e03887530bee1db4156873f0e26))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec2fb874e82ab13e427b81bf037a1912054c0a90e9e029c3a481550ada1d342af873502b21d0c39c82390e6e074413e848b0416161a0aac0a9015b18343a740a98e7203f430488a501520b7c3a685fd133e1cda054c60901521cd44e088a50e7203f42fe86190e6e18dc4cf874c81531ce439a81590e8603f4054874f015a030407287110312045437485fd0e6e1d0414e82ed15120ecc4fd89810b6a232c53040ad81521cd4364826a815328fc39a81590e86029c3a480fd01521c4407280ad03761bca056c73502b21d0c39c84a504721cda054c60f091e029c3a487390e6a29d41c086830c1a1314339856d02b203f4275852b031221544e880ad0486055c2a1808f03a2045406080a90916049445b8736814f029c0aa82d5108a1d3a0aac1a10e720554053873502b21d0c2c3816915a1068639c8155014e05643a1875105561cd43a281df0b0e142428181a1085a1f2c39b41cf8c1a1884311846d07ad06860ef81f28107020c1ec41558e6a029c39c84a90e6e08e426b874e814f1cd421781550e721cd405381d9106a1d3c2ca829e82ab1ce439a80a701fa05643a180c101ca161c38881ab039e062441a8893022a043c3a7873d07b614cc02280470e9a055410440a78e7204243a7873501fa056446c874d014e183c2ce846d14d5029e0ac87430ea2029c0d08701007d029e52a81590e861d14053873d15b614cc0b6c60f15ba0f541db8a6481fb1cd439c858d01fa1474384875105ee1bdc2d4862081fb03f40b689c102b21d0c39c858704d505b607e858d0ba61ce40ac87430e9e16242c140fd8e7205643a1858705621c4407e82970b2a1d3c0b687e50ea116560ac8743059a1cdc176890b0e8a21541a340fd85621c440ac87430b0e0a7c0ec874901fa225c3a740fd82b21d0c2fb84310ea203f4155874510aa11422c6c7390e9a1634417873711b217f43a7458d8e7205643a1858902961cda2c4c55b02c6161e07280dd01da1b6c2e0458384361cda0acc1590e7201642ec87108aef0aac3a244b384fa0632217c2b10e21107e29584eb0af613dc2fa841f0c210e762c1839d0dc10566156873481ef056425940c381ee030c087442787fe23c2209c45112750e8e217803506ba0e8c1ff8861144613a2203c72f00b22012057c40712590066057866e801f006400740c78826031c213456b83be0b5428443df87be1ffa00bc345019a2222007c017001e159636d86fc87bf0f7c3d9400790c6001c39c4137879210ba01bc137006d07ce0f9803685030a0401b4217932a00da06dc21701b5156e552803680ab015401b45378cc600da0dac1b5006d14a610b87fa83bb077401b43d387a600da136c26d006d14663a380368a0b141401b45178dea00da0b1c163006d145637880368027004c01b416d842e05b2069c0d3006d0fc61f8803687cf085c1f3426b84d600da289c869006d1436320803687f30fe401b44ff960a00da26bc905006d12d644f8036895b172401b44a991b600da0b4c169006d129650c803684df09bc01b44a192e600da109c2170425122e487803680b7016c01b4227844e00da114c229006d09c613880368423084401b4479842e169a115c22b006d11562c6803680bf017c01b427984f200da031c21700c508c6118803680c3018401b43bf8b4200da1d6c5a3006d08be1178036846b08d401b42e9842e0ba21cac589006d0c8e2cd803685bf166401b42d58b3e00da0e9c1d3006d07160e2803684fb09f401b41d183a200da116c2df006d04ce52683610df5048e09188a70e59048e091874d0f0a04cc0be82d482670b5409983208417228c01b41338266180c17b882882671b943db878502461d343cf813310520bc415888fd0e5904ce2fb821b104d048e37288a70e5a1edc02c8785100603ac0918133104e20d401b821b154a1e7a099c5fd114e1cb43db8123031223cc3cf41238f0a229c3968059100603ac1a3880b0246209c2fe890b0f3d048e453872d0f0a016440180eb12161e7c5528b1b006e0764491860c8203082c01b40ab845a00da026c10106d601442638549009a1c82034c411094e0e5430f85b313660eb41918999048e29c41df84d7041e1a9c33e802b026602ac426806902450b8631e84a309821de4311413781ca0b8445086bd053d02ce07d844f09b602cc36b86d5091e122c36c8136889f1fe426c427b87ea0d7c361426789d616bc29485b102f60d9413d86b10d5a1a8431285db0bba0fcc13342f98c720be220cc14f0e31105e170803682330f0c08c80c9819221d21e1c62d0c761cc40648718877312e427243a9880611a432942f985ae0ee2141c59307850996141803683bf077c01b414f87520324132871705e21c5417c814f082e1c4407588b106421c940b889090d7e052220bc2650e2e0bc442880c8829f053c084872e85f31c540a7872f0ed20322132c14f0bfa1cba0a8c5870b2e00020a7cb0d019101ae132806b0c8e13fc19340c9829e1cbc13280c905ee0542132ca8905f2175a064c14f0e5e032417b83030fca1acc1908a8902ea19b2064c14f0e5e0bdc535893106420d3c0ba80c8829f17f445c8717029e165c2d184170e59053e2fe871705e218842d48623094622e40a7803704ca21ac39642658c6e0ffc2f484e704ae2c220a7c71505c218640a786370e59053e2fe871705e2) (ReplayFast.packedGroup 6 0xcee22f80e108610b4607082d0843f157c2ba81d50a0500ae10f83d9008a00ac4b5433582561bba052c5a90239013e027840500b60292194c06104690c4e07380d90ddd092e1b0836b04961eba174c3950a6d069e2d4807f09d61642098c131034d051609882e8804f051401341418282009a0a3c147004d050e0a18026845b08b401343119602009a0c8c191004d016e02d802680bf017c01340e781ce009a0cdc19b004d0b16162802685c70b8c01342dd85ba009a06cc0d9004d037e06f802680c30184013412d825a009a09cc139004d04ae0958026861f186c27142ef8c36132a03ac61b00e90b9e30d85ce823b18a408e42e189860472166c63502390b2e189811c85570c4408e42a38a42047214ec30f02390a262e5811c84ff171408e407f80fe047213ac627023909c6319811c84db180408e42618bfe0472051c45f0145097e275838284bb14ec41e420189e20802123c411048d09661438722849b152c3ae40d384fa034a024c04900a9019e04e8066826b04d402a424980aa1eb2121c7b90467000409140ff81fe009a114c4bb023908661df8455001d0786316811c83730e94119405d8372015402e87868373252402a415d8c060472041c9e9146a28fc50f808280e70b2c01340558372047430180550212201411c879480ab01540dc811d00e614a41ad407380e6048c0dc8219023901ce02a85010ef6195402a87ff0ae2098429a81b9023a163c31681890f8e0fb41f983e902ba097415180730d4a1b9c1a0827e80ab0d6c02a81e0843318ac2c741e1900a06e40e9c5f7023901563ff8055039f235c09140558b1e1dec0dc811d0c62244401381cf00aa1e520e7c58f037204744688630837306e40e981cf0cbd06e618c81d30c12186c2c7863f0ba6132c0dc81e0839f0c640e986090c36163c31f85d309e6183c17b8375039d084e000882d0245080e17b82b110aa053a0e9c80503a617f43ca41d385e2080c42a81d30ef5080e40282030b1e0cec1e14203900a163c46082f112f20c840c289ab08f607ae349845a83c30c642c7861b0c1218fc2e9821b0f2906e63bd81230b1e18c408e81b903a70ac40a741b982461dec02a80270b1e18c443f811c832b18c408e418d88a611a4411836b0a82128c07984d902260f8c4994161897e0472026c461009901a623e806882a318f420481a505c2139a0a4c45f086104fe0a48026815f0bac1858329015e1882097c569151d045e366838a81cb00043eb40db8a3e145205fc101032e004a04fc4070f71018e29e85e48063032c3bd40018bf60002017c203040a16e2000c5f7023a18dc017800102a2045c20e82190c320ffc2fe813f04ae05840b8809f01ca0414097803109fe0c9c06d4031813e18641d281a702be00c421a80bf06ae0cbc13e82e70426071c0f581b8806310b41e782290062018a097c4e10862059434a40e582c204fc2fb811d005e054431b81170bfa1864321810908be04bc0ca843104e2039417341618bee047401781510c6e08641ff800109ce128c0b0851d0bc50586177811c827f18dc2fb811d005e054410c83ff000204fa082c161124e0d1c082413f8a3a17b208bc5f7023a042408b8637066a012431b8619005e0b343c585f7023a000428e86ba822f18dc2c7802f021217dc08b400182120002040c4eb0a56225427b81bf0cb50006017863700020e9410c40018102100c2fb811d005e18dc00085970a9e093208bc11d00921dc2040c5f7023a00bc31b85f90002165c1ff824d031a17f40f0808109fe036c08b807503f217a208bc5f7023a18dc2cb83ff04ea17a42d4862105e21dba040c637007e00bc2fb811d0bf200042cb8619031a163c0f081170bfa0ffc173827d0bd201d403c808103a5045e2288347089605bc09f81170d95078601785f7023a17e400085970c6e06342c783ff049a186417181f90bd201d403c808103a61e3422881e083a700bc2fb86370746117c0d384c8831b00bc2fb811d0bf2000420e804903a61e9c3b885970c6e186404589c507de0a340c641e187fe165c2fb863702de13840b2828903c2069a0e9c7b300921ffa017c5f9005d06362758985037e17d43bb84110cb6195a064c4ed0ad213e2017c2ad03a617dc08e863712c60ecc0e688ed0212128416380270f021dbc143818d0eea0acc064802f06020a3415c8205032507ce06588ee83a70ab416d40ab84da074c05541df91d6048a0d0c3870f0d03ae0758026824b0a3420686d50cfa0e4c092855913f105562bd8611093612dc0b883a9018613ac0aa419f833e0bd41938a6f100215120cfc931064223f40ba834e833306640134159886e0386070802682af1d2c013411194ba072a07ec1cb022102b60cf802681531cbc4068b230f41029e31e81970501009e39a82ad015a1d440d0862301fa02b43a8802702ae05c439c80a70e9202a444b874f0a5624f43a6863702b21d0c25184e508a215da0d0c739015a0bdc3a841578e7202b43e98750804f1ce405687510152029c3a480fd09d614ac01385d90e2206240ab84f9070606f40d0825904be0e3418a81cb0c922acc08a41a18e7217644e8871082af1ce42ec8711031202a4053874901fa009c0ac857d02ae0d04124889082af029c3a480a90ad215f439c80ad0ea21a941cc84a714d502b60ab85f70159055e05480a70e92)) (q (ReplayFast.packedGroup 6 0x67a004c1cf018e037c44b81070436078446b8123032a002210dc10703c205f447e888b064e0bcc17684050f1e0c0c0918543032a05bc023895483c309ac0d6400b80161cbc06f8897018e002c39780df039e1c540e8821b0606078210dc41d08ca0c4438b400b856206843c380c700160c0c10d823a8017002c0e7435d8b12101448e426b845a03ac13541cf83a6073a174c1e50b7107ae15881a0839f037c06381cf03d609220f0c21b03c107ae02c8119062207860ae8716839f14b40e1c2b1035b08e411d40c783a6037c06388970f7105e629a812282cb0ac43b840c7818e1ee40f080f981361dc2063c1790ee2031c06f82b10e32235c3db819502de03e400487a681f30dcc1b687af034e03ec0b2828d0fb203e44ab41798ee2074406380eb045a0a7a07cc2eb03c6047442f88188017037c00581ce818f031c0ca80cf84fe048a063c7710492066424c80df04fe1edc06387a7080612cc158839506461c6445f80cb0452193427084570f5d031e24c8339018e1c64065842a818f14e424c8339125e041c0f58425085605e406385670af217cc067842303860e4c0d680f884ff235c06f426580fe14520f5c33908b20dbc24a860a833309243b881d1045a001a0b2c15d0f15001e003829e801f09b4130800e80131174201800909c1050624d89c68263183c24d83d88137105c3834009896e100c0b281310452026c0a0827f0662002419183ce82df0584228886104c20566136833082830ba413283308233046439740e781ce1592005c45f02b203840cc8195096e05bc27281eb144e0d7417082291652002c0a0436f867214e455e84fd09ee281c01484ef07321a240e0412b84e211a4095436b8abe0962194c0fb0fb20d8c3f58a28852f0a1c28e81c7859a071a0f5c45f01c207aa06fc0df0f01089e2ae85c6842b0eb41944027825a0d6c013830b044e0afa055c36b098e0dc41b781ed0aba0b9a006c00d042a02aa06fc0df055a1eca145c32d09ba17a20f7c061027d075e29785af075d071e03f812b878a10ba052c4a30149037e06f82b10e5205f40f7812b103a24440cf412b81be0ac4394817d0bfa101a06fc31901be07bc095829f00e60b8c3cd8859103904ae0e3829705160ac4394831907be037c0f7883510b21e6c21a801502560f2c0a341c783ae071c36e41ef863207440f7822d01be0a7a0f7c1ef0f360a2c181821a83df07440f784a50e5205f42028320889718342af820b0e5507be18c81ee8517207401b81d283df0ac41ef40df81be03ac1ef403d8946130425c88670b52114446a803d12c616140f78a6b0ee107be31e81ee834716a4433877d0b5218f4145847b0896068c38a888108c111ee31e853d032e1392145c77d0b52117422f871508c2147c4b18607051511863ba8533073d116e431877a851727ec3b74137823a08a4170828b026e0f14219c26112c504de09b854f0ee904de08e82e1051605843be8229094609844b183ff0bd204dc22f851d08630d8c1a7c7050e29081e17582ab053a10243b784e709d20a340b0845f0efa1f6438a4095886625e4091878708621dd429983631162188431185a90b6a16ec25184b1069e1e0427582071186025419c877b08be0c843b881a3089718f4272434f820e152c21b8771069e143413e820d159d10de422830c886722c40008432840f12c4257894306be15e410386ea886725e40914431887201f44bc8123044a0b3a217c07f05ad10b619d840585ee05721f4c15d06750f960ca8161074a04741b085a907f601fa02bc3e500ad0ece4ef812286770bb43d043118c1a15b410d42f181521e8417687b8823720743eb852d05a2046c04f42d1855a1e1a08dc53f03b21e1a03dc989012100de01b8787006e012408d800100f61df44c6837e80f7000403d8a67000101ee168807a8237012418c8785023617f43b7886b06220bc430c830f06761f0c0a742f18bfa1dbc3c2886b075a274a0f5c3e902b1046e2fe81038f0a1dbc17889ab133e0c840f584f480f7053c0c485fd0d1a1dba01bc3b302060bdc01b8049023603ac171807b0c3210c439384df027d046e02480eb05c60c6442a8419086a10c4513811b027d084e464835f070225fc57a84db0ce2143c387403785ee040c1d98405042600dc4288000806f21440918417009200dc0a7817d132628ac3c783d704d510162fe83b284272144109410382060eca101c0eb1211040e1018404809b114c026810288230ac420c440791e61e6a202c64300910fce075843087df114c0c6869f08650fa6513813e87670bdc158804907660c840b8872f10aa05f40758347086a289c09f83db80e602a21ebc0c10b0e045408781ab0a210ece1d9804887872244424857d06810f06039829e87670bdc19083b3056203ac3978189076f117421843b382fa21021d4c14f00ab016402a43a582c2076a155c2cb055602121d1c54f080618f44384331801e22fa16bc26d04c20cc41b7427785ae074a03bc453020500ce386832b006601da031c27700c50b6e159871485af18e416b82ad12c90b5e31c82c705ae1dbc2fd82db0745015e2be849100ae0cdc1e043a38a3a0a1c45485e4813b0274127438d891a0e2e16e8618870f181c4b1438385ee188218bc8d90bfa1e1a15ec2bd062e188a1bac45102c211221adc05b004d0d5e25180f30ba1) (q (ReplayFast.packedGroup 6 0x8e2e382270efe094c17340178396005c0048037016a090a00bc123002e244405982ad001200dc3dc80f10492005c09b817f0166037c11287af004606343d38057024e0532011c00902fe12041128249027a008c017408196220fba011c00902fe037c24082250f5e092406080dd01da043c08a86ef01ea01040d58081004619240a387a7097a011c2b482010939051e19983730a9e114c1c8864507c620c209ec0df09d60024045828d060216fc15c85f50dfe03d4102841b0cde020414d83430ca104de0598009006e19ea093c86f051a0ae44fd84a704821f22078c0b5002e03c4043c0cb02fe123416c4017839602cc1568016805f28dc01740178166002401b87b9026e002406f80b1044a1ebc1718107002e09240758203086a1e9c1998a270a72051c09f815f02e206a404385fd0f160c0443789fb074e26041228212805f2c4444a401781be0b8c017851d002e06ec0de81bf053e002411287af01be02c4060831313321a642a487a70d762af42b48126802f00bc00480df044a1ebc09e87a70a720b9419c812f002e29b423e8782827b0534064c86f06ae16fa017c2e3005e2c4406f80090a5604bc27580c9002e05341808295074e2604174402f81be0024295812f09d602c40608313133206ac09e81bf005e05362fe878a824f0e5c2dc8681024e22aa017c28d06020a542df802f057904f606f80c9002e1ddc2dc4137816603c409b82f90e5d04de05982af01e3002420880b2816b0ab4059c0df01661e1400081a48167037c44b80df001200dc3b887850f0e09dc29580f1026e1c540bf848109d604f442480c9016615f405a85fd0ede0c041468192827b002411280df006e1dc43c2878704ee03c409b871502fe12042758639037a06fc09e8965058e1dbc2df828d01ea053209ec17f091a032c1fb40b381be002401b87710f0e09dc2958849019202cc1e1857d027904de0048107006e1ada078c0df112e03c2097c4890afa04da078c78500121e1c01b877105ba039e31c896481670a1c00480df04ee14ac000863910922614064855f0afa1dd41c6854f0bda17941f185a909aa28741fd40098386037c00480e7034e07d40fb81fb063208ec29a856d051a0bfc305812f01e20e6c1f6823f0bb602cc3fa83fc81e314d42b682ff0c1604bc032877b13d20a341f5877501e2073c0ef82a7021e044c17e80290221073e29a84eb0b62097c27b871f0b56063a097c18709a604ba078c56d0a6a0fac07881cf1336061c11f83d883f71e14138815d0ede0a3417f8949147e18342628a75155e157c356839304ca1b8c27585f50db20aa415381e70fd60c541fd83b10fea10ec1b2413982720afa0fbc2db01cd07d60e181d30f0d07ae1758581055505860b081e315f1077e07980fb102e1df20e7c61109a603c20e5c89701bd04ae03f82870255070e15680e6834f039c15680df03a6069644b87868333032c246817f13121f4408783570f5d039e0e980e6831315c429a834d0f4e092c0c480fd841203f20c4c4c7153616a43628313053d05e60e582c881fb03f4521865d062a012c4f740fd8dd203f2073c0e70012037c0c48199034a05e439741a5947e2abc53a84aa833307ac073418987ce039e0e980e682c314d419c83ed048e09741bc804706d219c43568625047d04de19f8a1281cf0024073813702c205e60c4821a82c3039c004813700b20924488826b158104de09b81558a5a1cba09bc0e7001209fc0a281c3026e060c1938851047a124c50f86790a8504de38a81d1026d05164a48248826f1074232811d84721c5a044c39301120c82073c0090f720474073891104d5039e56080e6825f1c6c2f0411d8492218c0cc400783a2001a082c8e501bd039e0b2871881b3036407340f187d6184427e84f9091e13b409e8340819f04b44b1400983a60022063c35b01e204fa019c17901bd002601982d1001101ce13c80728067037c004827f02460a1c0638297019e0b3415682b300660414056819705120552082c57b055a057414b84eb050e031c1668415028a1dbc27b828d1012184420f83bb08de163c1ea81370b5204ba019c009055a0a1c1668033032e0cac144811d051608a41ca832312c500ce00482cd050e01cc06f82b3055a0a5c019816107ca04742d483fb06c2111422b871500621dd42c7849911dd00ce00482cd055a00cc08e81a70806139a019c009052e0ab415982cd0026128c01981050eea10c43be403385c2002414b807d055a0a1c1668085081206940e781a708ba00ca0d3c0df0eea069c3be41cf8a6e17ac11581fa834b102416684e882ab047438a82cd094605843be80fb118a0d3c2c7836302aa1dd2067c1cf00120aac0d282cd019e102427341cf8012058413a82ab034a037c16682ad0566235c0918409074613a41038466838f0acc439416f815a0b14196410585120e8a063c5270a56071a039c0ad05a60cb200ac45102c20dd408284e480170b3414e80128013074c063800b020e073c00482f3002a05f40ef819502de041c0ae82f0802b073c004878701d600541db87d6802b037c0e7800b020e00243c382f301d60d1c1888123032a20340d382f100e60a7c29281f503ee0f1400a431181d615c429a82f100e60a7c0dd8a3709f90bce063800b00121e1c0e7826b02fa086e21683208013002400541e182fa) (ReplayFast.packedGroup 6 0x106406f81d1045a010402487b90bfa1e2c18083a713f62c8c4bc809703c616a43d785230f4e019c47740978012037c29a807d06020e9c4378b2305fe25e44d586b908da103424f86d7115e1a4c06a408b8f260bfc2df886f13f603d4092407d811601043bd82ad00f9022e03e82ad00fa022c04b80a302461264053836b0c21029e24c80df0e2a07cc3ba40a38932041204bc09501be029c0458119019610ac1a2853500fa028c3c3864d06e605cc3be84570c76005c11180df039a025c4e780a90771029e04a80a30116046403e80170f0e088c06f85350196002403e81cd0abe29cc1a2863b06e60104024801702e6021c054801305d6029c2638132815305c40cb8115046e0442053c0cb0012125c24282eb0d720e4c36a8ad2814702540458119019601f406f8775157a025e2af87871532073204ac2330f0d022e159807d8012010402481650082002420c804900fa090c3dc814d00820924065800901be05cc29a89ab08ee1e4c18083a710de25e420686d70daa1a4c06a83a0810f005c00480df09d616bc2d8871e80fb0104431824880e30c2c140406981ca1f52020c04100d201c406f88d7001200dc0b24071856601a6020800901be01a446b803680d301c408c800900fa01a43dc407d802e0ab43c382230c7617ec4e7861880e309fc020405f827e050c02f833480830104038812308be01443348353002e09f42a780df059e0d84199807d0a2e2194197407d89d614ac44881bb15c207f2038c041024602a403882b100fa021c004877d05ee0252043c7e5001101f6004807d094629aa03ec45f01461122038c08b02ca010605480090116005c091827d0832021c1b9840308ba153c038804100fa025c43f83f2812f10643be82f7026501f620e80968083005c00487af0f261e2c02081630ee2074406d40418f5e00243c9878b01f6117400b807d071e1dc402089130ab501c62a7840306e6005c13e841d071201c404bc00901be14ac2758a6b05ee18842d485b50bce157c30584f704be11b41dd818e80e3002406f83890a5613ac21c845d002e09f420e877103a201c41f980970f160fc4377820b0abe294427b409786020a3405340878012022c20c80a9002e048c13e80f3010e0ad40788589017e09aa043c0090832037c20e801709d602cc04b81d104d602fc0ee83f10c1a021c2b24097812e1df2079c0090832005c13e845101fa03cc07883f30b1202fa079c01704fa03f428e845100121dc453582f70946188422485a901e62c6420540fd88a2002420c801701fa0fcc22580be81fb002401f877114d6128c0ed40f1802e0744004802302c6036e0ee83f10ddd02ce3d387af06c6164407d80b2817f21fc011c0230f15025e06f852b001213ac3b8877506c616442da816d02fa002406f852b0642050453783270aaa025c59240b78b0e1bba045c2b3011502d61ca80da814f17d418282bb0c46047c090866a8117048c31e8009011611741d182851101022e09182ad0e2a0ab40048775011600fc053877d01f60d8c23080b38886187452640a788a22a9a045c63d002e09f4004851d01161df41b687930df61dbc17582a1014e02fc12a40a98246002401b824300020b42045c51d08a2104c31e83ff0f89021e2af820a80db252402bc123002e015c40284a10491015e0048049024621e402b82d1002e128202bc017110e00243dc87710832105c0e88087042a2752025c08502020afa00bc1cb002d006e3d08301033a02a200bc04b001200dc02b801b0f720ac408c8017049201a60a680238f2606743d740178012037c00b85d30066008c01b857100361ee40f88657157a06ec171806781820a7a02bc01b0562002420c80370f72005c2e980df0ae2008c517803307da176c2d6823f069a0894058867106f217f419b878b12da21ba011c04b001200dc3dc87a70046015c321824880af037c00b80090ba600cc02b8023023200dc3d3857100da131c12580670f5e256c07d86fb0962187449283070bba098c4bb40678166002202bc2b10035008e011804b855a006a011c009044a006c01b80170ba600cc06f87b90f4e1ebc158841904ce013412480c900ae066404581bb037a06fc0c4401b80461e1c00480370ee2012c00d877b0bfa1dbc1598119033a1e4c3be401b8c760dcc00b80090ba600cc06f8571067229cc32b80c105ba02b409f814300ce139c251816b0c46006c49c404b802e00242e9803307da037c2b885db0b5a08fc1a68a2f044a0acc38a80b10ce20c54107837906fa0cdc19e896d07b2100426c84d5031611c4086810b0bea02dc50140238eea01a4011877b0c861e1a011c009006e1dc43ba878700d2005c2e9803301be15c443b811900da131c05a81bd037e008c3be80fb0586249448a836714ba2aac0254023802e00242e980c90ede0b1c01181cc816b01b400b800901be1dd42e980330ae2253c27c84ef01661df43ec895701f60c1c35789248167115c2e6406d802e002406f85d3006615c42d784eb1092097c2d885dd0bb613dc0de8263076a0fd421e81790d820c2456f40698eea00241128037002e174c01980df00d21dec3be8267009901a600480170ba600cc06f8571025e0d340348057037a06fc43c871501620d2407e405781be005c2b885d300660024034834d025e266c1d08a0100da1272017c4210c45)))) (q (q (ReplayFast.packedGroup 6 0x72400140578b26000a026c3bf000501261aa8002808f0d6400140458a06000a021c50b000501061e68002807b083400140378a96000a019c1d9000500be1a88002805315340014015802a055400a802f00660ac420c80290e3100ce156802f802a1c5415981a10006211428c401784da10ca00ac107002a1e1c16887b9002e00a6001851b03b2141c1aa800e802f1ee417b88fd002e1ee417b810701d600a41a383da802f0f743dc4015802a005c016c765000500a600181d9053d005e0838771047206843b780030a32181c10c4015802e000c28d821f0c19002e1668107002a02b416982ad059a002c009877d0ede0bac5914021864a000a00bc0030246146c0dc8021085e000c09180170a3606e4488863d0c1e126c243860d14aa157c0a9854700c6128c0cb84e508a207640d1830c8043000c091851b037210bc00181230a3606e4010863d015a00a415681a3086d00a6001845109ca0fcc01e40218006048c28d81b901420ab43b78019855a18141c34017895a000a004c7010005001627980038006002400280368007000c0b282b300070124001877b009201c2001c0df0012010401484190162008400b8771082e0744017852b0006174c043830f12dd000e06f852b09d61dc400b81d10012010411287af082e1edc443802d05be212412f84f7045e07fc0db80330f4e0cdc22680df09d60104001817f001212041128049002e0a6c1cb868b003207040d785f48067005c0e880df0082000c0bf854f0cc20202017c009008208943d7801700ee00bc2e9830f0e0d00be02080170f6e221c16f851d046a00bc1e3809c805f005c16f80090bce16a4017402d801218240168551005f27ec0a6402d8082000c0bf80090902005c1ce82990d3900a643982ad0082002400b8021044602c401480e7024616bc4fd837e8053002402082250efa000c0bf848104ee013401981230eea0fb4419802d0bb628c42d68028805b0104004822501be158402b80471401008600282d10f71001600189110081000e02480030492005c00480050c1200dc0174005805a0024001802101be15e42b380050082010c17b898115120222021c0030092092400b802f84d61dc2002c005005b000c3068020800b000c010800900820bbc06f855f0ada048c00284190006002402082ef002e145415885a907061dc2010c009006e1ee2002c55f01be159c2bc802101be14e40048041002e14542d48a150c3e05ec14d86ad06d20012010c55f0012012400182490082005c05a827d0a2a16a450a861f09460084075822d086a0e142ad8a27036900a652e8056804b03ac0744003809204a4014800901be071c0208003004a00b401789ab135a15bc2b085d50fe20f62014c029005f000c0e38025063200b4156800901be14d40208017135a26ac38f85ad0b5e089443784a3094e008421480bd00ad00b62fe8a5e8053000c00480df008200943048049077a15842fe8659130200241808a5e804b005c250812280431df441187748007019416881c700060094010860e804b29d406f40218082123c23f80df09d600241128049072e0a6c1c986a90d5a00a400c85f5051e0a444268021067a011401288908043037c2958009008208940248365068200b444880210225000e18c81c704fe002402080df002e183c23f848f00da000c29c860d0abe159c0a984cf005e0304075810f03be1dd2017ca5f05a6181402f81ef02860ab406740198db200640874029808200240c384cf005d000e13f80410c1e11fc247800901be0894024860d0ace054c14d84cd099e1aa4356836900060d04002c90106f5000e1c086a10d2e1a3c14d800901be054c00280030be213ec010802580520452001c00900060c1c57d86208007000c004804101be02c400b84d103d209a402182a90132009408a40058012010406f8049002e01f40e08005035e1d6203ec00901be13ec2c585f109de03d448d81e9060e0a9a036c009008202c4024828d13f616fc03685590aae03d44fe86d90cfd01b6004804113f60e9c437824506ed0196024812880bf0b4c0c8819b04de0c2c0428101027208c202bc04107da037c1be825d06d20cdc21f40498082107402f8057001201042e9805f083a012400b80650f720c3c07c406580da0ab400480df008226b4032822513f60e9c3be85a90b5e0582036c2ad06fe017c16840658012107402481c702ca106202fc41d0082037c032806c8083010402f877b0082017c038c2ad0491019e0a8830a80bf0024020804900ce017c3b840678012019c03e80ad002e0b4c02f80df012a048c18d863d065a0acc175871504a2188431185a909460e8c273877508120ce4038845901161dba04ac27f00cf017c04a82b300be0464033801700fa02b41698787039a009c4e740678012037c29a805f00fa005c3b789ab0f0e18ec1c580730abe0bac4bc86b90c46019c509833f068a0e9c34881b10145019e03e80df002e11b424f833f115e29cc27b80cd018a27da02fc009055a01f400b804100920ac420c80670486094444381d1045a025c305855f045e07fc051805f0f15028e437808b08ea27f204bc2ad008201f400b800900920ac420c806704860944443812303a2120c045878b00be0c8c1ca86070661017e116820b045e0c4c08080ff00bd019e15680df11ae002403e80170562) (q (ReplayFast.packedGroup 6 0x2400b8144803703ac05440178062005c000800d006600e4004841900360bdc47e80eb078100e6004800d018a174c07680330062106400b841d0072183c3068a550abe15fc021808508d621fc1ea4039817e0032018c009002e00043dc800d0ba603b4019860d0abe0112011c009006603ac1e08022802f002420c83dd0012005c00ec07d0f71005e00e80090c120bbc0358016803b00344888019806603ac05082c1053d005e00285d301da00f4051809901ce09f404b804901e61794127807900e900460048770801b0ad4004c2ad0011002e406800110150026159800900fa1e1a004c005002e002400c800d059a00fc3ba87150016218c3bd83a50efa0d8c07d8a4d069e0044298400b800a1c5400b8019001a0b34056823b11b20a3403982d300160aac0f5805b003a031a00bc1230032003416680ed050e03c400b401185d60292006c2b3001a001400487750e2a0d8c526834f0c3a1182006c01900621df400882b3000a006403e8787001200fc38a899d001a128c0ed877a80631df4008807d0f0e00c401ac0050aea075c4bc899d0c22096c131815b08da0d7c4d24031800a0b4c13c80e70b5e00243ba8533063225e44ce815b06020c1c3b7871f0abe08bc11a821100c20e1a008c005001200fc09180ed00021e1c00880310566183c24c877b08a20d1c306803501de157c05c830d050a111a018c63d015a00c43bd828700021e1c31e864b0ede0b14033816e8063114427281570972017c0674011800a048c00080ed001200fc01e8099061a0ccc2d4801105661e1c38a861f0946076c3bd80310ccd004607682b305a6004200cc07d0f0e0acc01c80090eea0fb438a809311b2006401d804d002d00ee13c80e705a608d40308016807301f4159802f00321e1c002878504e200243ba85330e2a05743b7860d051a0bfc51f8a550abe15fc1c9803b0daa1b8c1f18329089e061c1ec82fd03ce0a92017c123004f00f407680e7008900460088026803301f400c40278012048c143802680332bb400c402b838a011200cc07d00321dea013c0e7024603b40134019800a002418c87870eea14cc00c85af07da25e41a589e9145e177c18483070ac615d41fe808f056609740158714803324443c280c101421dbc07a801880230014143800905a600f404c80e7046a011c117805b036e00e40fe400980fa0ab43c382ad00110036002849912f22674308815b0ac615cc06586f9002100263078009001a12643bd400980420acc1568787001a00243bd807b0e290026014800d00121c54002802f02fe024c3be83e301f6217408b4009855a003421c80090e2a02443bd400d855a0032016c0050aea14bc016402588ba03ac058401595060012006c787004a003400a80dc805b25e42d781d713d6176c183830904c609ea00ac015015a0964201863d00da015c27389630452181c080400d800a00a40568319001a013c073812312f216bc297830706121c7c2af8070804b0ab457682ad0ef60056069802f004a10d2002c07d0009004e06c8312800b001415880df000a005415680b3017a00cc03183c9002600b41308478805b02cc05e803300c60f2404e8158802b00140168015055a0412016c02d0009004e28e8012804f00f403b4005800a1e1c00a845a801b18f4201831b007a17b2002c027000a0032009c07f032a034416b400d8ee206b43c340058566037c01382970246001400688d90f0d003606f815d059a02d407f801505a6004c02582cb0556019402d800d018d009e0138015026a1dc2013c027017a1aec3b740278566037c0028027058a02b43c3871501ba02f420a82eb061604cc0a8877c804f0b14013804a800b01440028771029608ea002c0df00a202d407f83730256001409188d9009f0b3413c8073009e0aaa028c0df011a005412480bd0ee2068402c814f0f82039c01e805108060b3c13e827303f9023606f80ab0ede0c6405e82b3002a1dec1b98715011a03243be40ab820e037c16280d501b602b405e80af01561df405e831906e60b6c046c40f01f6256c099892509620c1c1b3808d0d5603340d982c2815f105431e80ae820f037c1b980d504b2048c46c800481b70054402884504b2037206ac0db004f0354162802681bf01f406f8107017a00cc15880150492027c4a98044820f0ab406fc07d01bd02d615180b4820b04d43dc405d80ba1dc2059c0330165037e3c3801512921dea025c01501ce09e402980de804f04b4013819b03220c2c02541018ef61e1c325876e80ef01dc029c053046902d60f680b481fb0b8c14f401580fa0052076c0370245020e3af808281bb236409140b781da037405b40f988d60cc2001c21f00050016002811a80570014015407b800a01ea07ac1b9000500ee01d800281e724ac00140f1884e000a074c56b0005039e0ea800281cb0b5400140df8a0a000a06dc5190005035610b800281a70adc00140d18506000a067c3ab0005031612680028183001433a40bf87a6000a05ec51b000502d60b38002816708840014091800a0242058c6cf000502a64d08002814f001430b40a381a6000a04ec513000502662868002812f0fe400140959656000a044c0d10005021e25a8002810b261c001408182d2000a03ec109000501de18e800280e3239c001406d8b0a000a032c4550005018e283800280bf) (ReplayFast.packedGroup 5 0xfc1d2872506c6001c08c83030e5a0654009400b800a001c007801b003a005c0068003012a00fc1d2800502fa23ac034800b0a660d8c07d8a4f149a044c087821d03ca079c17a80c3003e04ea00ec017001e001c0f0801b800a003403e80170042006c3eb8003007e0e94406800706ba007200dc005000e003c00b8003004205f401f83a502ba006c11c80050a6629bc3cb830306c6029a00dc8f30f1d003e0038017001a03ac00d807d068e003c406801d8f420cec591400f800e003400c8017003600940758347001e06140bb801d01ba00340628037000a174c299800714aa000c498802305da1e5c2a9839e8047002400389310006065452a831f04ae1834078857f01f20f6200ec8590f1d003e0038017000600644758327024603b412b819501e2003a00bc00700fa0054488818300060fa41904015801a03ac21a8003000e012400740138132118c05140078012001c00a8016800f002400680130006001c3dc862f0135001e004801d0492218c003401d800a002403e87b9002e14bc00380130e32000c010803f0f4e0e943d783630c2a00141b180fb149e293410e84410886079c239815b0261001e0048017002201f43dc88d9001201f43dc822d04d6001c12440138012001400b852f0e32000c0098249003a05fc0658989106612343278999021e01bc07b87d0803b002400b80130492008c343801c8047002400980e70ee208b401180e5010e03a401481f900a5008e0048013049225243dc40138026002400b8015003309ac006401780121edc00180ed0022031400b805702b1005e019804480270024488801c8007002420c80170006004c1d980090026005c3db801591b20072009c00900061064009817d002e048c00a89b9000a0f7402a807d133e28ac3d0855b00420f5c3eb4015801200140018419002605f44cf8a2b0ede17f43c3861305f625e2009c009002e000c00880130492218c01c401380121edc00480150f16156c05b80810c0a265a001c005002e048c1f080090026005c0918003083200641248039000a1a1c01a8a4b00590066004803301d6006407e87b8803300640114013800a005c09180030022267c18b876e80070014004803107521dc400b81230b5e01f404f86210a5e187c0ad8015060e1e2c38f855b0abe000c00981f9041500c61358005002e1e141f08010802f002400b83a90ba600c4121824910c6002400685d301da01040628033002e0ea401882430492106405d804300760cc402b808900260a7a021c009001a174c0768041002e0ea401882430492192c160403b801211ac04586070f1500c60048017006200e603e809e8063))) (q (ReplayFast.packedGroup 2 0xf4015400f80060524002c00d00fa1e1c002800d8562000a002c00501060042005c007004e1e12003c009034100160088293005d000e00480050072001400380550006057408e4005800e002c00b8119000a00545378a55033e24c40ba81810261001600280170016008400c871d0a660014010871d0006) (q (ReplayFast.packedGroup 1 0xc0048248800700340038003001e03840088005000217f408181d2800f000c00780e10022001c1818786800f000c00780d701c61e1400380c10dda) (ReplayFast.packedGroup 0 0x3403e80050f0e004400083d10359000600180090016048c02e8000800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479641 : (runProg 6 (evenMask 217) (s2479641,get4 s2479641 0) p2479641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h27 h30 h33 h44 h58 h59 h60 h64 h84 h92 h110 h122 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u61 := (R u125 Z3105 125)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2479641 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4135,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1027,Z2053,(R u125 (R u121 Z3143 121) 125)⟩,⟨(R u71 Z330 71),Z1223,Z2333,Z3446⟩,⟨Z523,(R u27 Z1566 27),(R (R Z2588 u113 113) u122 122),Z3920⟩,⟨Z772,Z1846,Z2776,(R Z4028 u26 26)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4158,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1098 u30 30) u150 150),Z2124,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z369 71),(R u27 Z1353 27),Z2354,Z3551⟩,⟨Z609,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3950⟩,⟨Z802,(R u101 Z1890 101),Z2798,Z4063⟩⟩,⟨⟨Z141,(R u7 Z1145 7),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3313 u124 124)⟩,⟨Z440,Z1527,Z2415,Z3690⟩,⟨(R Z700 u110 110),Z1730,(R u84 Z2677 84),Z3970⟩,⟨(R (R Z885 u20 20) u26 26),(R Z1931 u166 166),Z2832,Z4086⟩⟩,⟨⟨Z293,Z1197,Z2264,Z3359⟩,⟨Z479,Z1544,(R Z2482 u110 110),Z3816⟩,⟨(R u71 Z736 71),Z1765,Z2754,Z4008⟩,⟨Z910,(R u101 (R u71 Z2000 71) 101),(R (R Z2885 u64 64) u184 184),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1050,Z2057,Z3158⟩,⟨(R u7 Z336 7),(R u84 Z1227 84),Z2340,Z3488⟩,⟨Z547,(R u27 Z1572 27),(R (R Z2592 u113 113) u122 122),Z3928⟩,⟨Z777,Z1865,Z2783,(R Z4033 u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4164,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1116,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3262 u123 123)⟩,⟨(R u1 Z389 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2388,Z3635⟩,⟨Z628,(R u92 Z1637 92),Z2648,Z3954⟩,⟨Z809,(R u101 Z1896 101),Z2806,Z4068⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u71 Z1158 71),(R (R Z2219 u105 105) u123 123),Z3319⟩,⟨Z451,Z1531,Z2434,Z3703⟩,⟨(R Z704 u110 110),(R Z1735 u33 33),Z2685,Z3974⟩,⟨(R u84 Z894 84),(R u101 Z1937 101),Z2839,Z4096⟩⟩,⟨⟨(R u7 Z304 7),(R Z1204 u20 20),(R Z2274 u124 124),Z3384⟩,⟨Z484,Z1551,(R Z2487 u110 110),Z3825⟩,⟨(R u71 Z745 71),(R (R Z1791 u3 3) u33 33),Z2760,Z4013⟩,⟨(R (R Z940 u3 3) u20 20),Z2025,Z2909,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,(R u57 Z2070 57),(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190)⟩,⟨(R u7 Z341 7),(R u57 (R u27 Z1251 27) 57),Z2344,Z3500⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1588,Z2613,Z3939⟩,⟨Z787,Z1870,Z2790,Z4054⟩⟩,⟨⟨(R u65 Z66 65),Z1126,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3298⟩,⟨(R u1 Z398 1),(R u92 (R u84 Z1434 84) 92),Z2401,Z3651⟩,⟨Z652,(R u101 (R u65 Z1698 65) 101),Z2653,Z3959⟩,⟨(R u1 Z823 1),(R u101 (R Z1904 u69 69) 101),Z2813,Z4072⟩⟩,⟨⟨(R u84 Z187 84),(R u71 Z1171 71),Z2250,Z3323⟩,⟨(R Z461 u26 26),Z1536,Z2444,Z3746⟩,⟨(R u7 Z714 7),Z1752,(R u37 Z2703 37),Z3979⟩,⟨(R u84 Z901 84),Z1958,Z2858,Z4104⟩⟩,⟨⟨(R u7 Z316 7),Z1212,(R u37 Z2285 37),Z3390⟩,⟨Z490,Z1557,(R u57 Z2499 57),Z3896⟩,⟨Z758,Z1817,Z2766,(R Z4019 u26 26)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2030,(R u57 Z2927 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4153,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1077,(R u57 Z2083 57),(R (R Z3210 u110 110) u122 122)⟩,⟨(R Z360 u136 136),(R u92 Z1326 92),Z2348,Z3522⟩,⟨(R u92 Z588 92),Z1606,Z2639,Z3945⟩,⟨Z797,(R u37 Z1880 37),Z2794,Z4058⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1132 7),Z2170,Z3305⟩,⟨(R u65 Z415 65),(R (R (R Z1469 u30 30) u61 61) u157 157),Z2409,Z3666⟩,⟨Z680,Z1726,(R u60 Z2661 60),Z3965⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1908 37),Z2821,Z4077⟩⟩,⟨⟨(R Z269 u5 5),Z1184,Z2256,Z3328⟩,⟨Z472,Z1540,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u7 Z723 7),Z1758,(R u37 Z2716 37),Z4004⟩,⟨(R u84 Z905 84),(R u37 (R u7 Z1974 7) 37),Z2869,Z4113⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z1219 84),(R u125 (R u101 Z2316 101) 125),Z3425⟩,⟨(R u27 Z499 27),Z1562,(R (R Z2563 u58 58) u178 178),Z3908⟩,⟨Z765,(R (R Z1839 u44 44) u164 164),Z2770,(R Z4024 u26 26)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2035,(R u125 (R u121 Z3136 121) 125),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4136,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1028,Z2054,(R u125 (R u121 Z3144 121) 125)⟩,⟨(R u71 Z331 71),Z1224,Z2335,Z3449⟩,⟨(R Z540 u91 91),Z1568,(R (R Z2589 u113 113) u122 122),Z3922⟩,⟨Z774,Z1852,Z2777,(R Z4029 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1100 u30 30) u150 150),Z2126,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z370 71),(R u27 Z1355 27),Z2382,Z3613⟩,⟨(R Z620 u5 5),(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2645 u123 123),Z3951⟩,⟨Z803,(R u101 Z1891 101),Z2799,Z4064⟩⟩,⟨⟨Z152,(R u7 Z1146 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3315 u124 124)⟩,⟨Z441,Z1528,Z2418,Z3696⟩,⟨(R Z701 u110 110),Z1731,Z2679,Z3971⟩,⟨(R Z887 u20 20),(R u101 Z1932 101),Z2833,Z4088⟩⟩,⟨⟨(R Z294 u69 69),Z1198,Z2267,Z3372⟩,⟨Z481,Z1545,(R Z2483 u110 110),Z3820⟩,⟨(R u71 Z739 71),Z1773,Z2755,Z4009⟩,⟨Z917,Z2011,Z2906,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4143,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1051,Z2059,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z338 7),Z1228,Z2341,Z3491⟩,⟨Z551,Z1581,(R Z2593 u122 122),Z3932⟩,⟨Z778,Z1867,Z2784,Z4050⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1122,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3292⟩,⟨(R u1 Z392 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2389,Z3644⟩,⟨Z631,(R u92 Z1644 92),(R u60 Z2649 60),Z3955⟩,⟨Z811,(R u101 Z1898 101),Z2807,Z4069⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u71 Z1163 71),(R (R Z2220 u105 105) u123 123),Z3320⟩,⟨Z453,Z1532,Z2435,Z3706⟩,⟨(R u7 Z707 7),(R Z1737 u33 33),(R u84 Z2686 84),Z3975⟩,⟨Z895,(R u101 Z1938 101),Z2841,Z4100⟩⟩,⟨⟨(R u7 Z306 7),(R Z1205 u20 20),Z2276,Z3385⟩,⟨Z485,Z1553,(R u57 Z2490 57),Z3854⟩,⟨(R u71 Z746 71),Z1799,Z2762,Z4015⟩,⟨(R u84 Z947 84),Z2026,Z2910,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1073 u69 69),(R u57 Z2074 57),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z342 7),(R u57 Z1253 57),Z2345,Z3501⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1589,(R (R Z2615 u59 59) u179 179),Z3941⟩,⟨Z788,(R u37 Z1873 37),Z2791,Z4055⟩⟩,⟨⟨(R u65 Z68 65),Z1127,(R (R Z2167 u105 105) u122 122),Z3299⟩,⟨(R u1 Z402 1),(R u92 (R u84 Z1437 84) 92),Z2404,Z3661⟩,⟨Z653,Z1712,(R u60 Z2655 60),Z3961⟩,⟨(R u1 Z827 1),Z1905,Z2815,Z4073⟩⟩,⟨⟨Z189,(R u71 Z1174 71),Z2251,Z3324⟩,⟨(R Z465 u26 26),Z1537,Z2450,Z3750⟩,⟨(R u7 Z716 7),Z1753,(R u37 Z2706 37),(R Z3999 u26 26)⟩,⟨(R u84 Z902 84),(R u37 (R u7 Z1962 7) 37),Z2859,Z4108⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u84 Z1213 84),(R u37 Z2287 37),Z3415⟩,⟨Z493,(R u27 Z1558 27),Z2541,Z3898⟩,⟨Z759,Z1818,Z2767,(R Z4021 u26 26)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2031,(R u57 Z2928 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4154,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1080,(R Z2086 u33 33),Z3211⟩,⟨(R u71 Z362 71),(R u92 Z1328 92),Z2349,Z3545⟩,⟨(R u92 Z591 92),Z1614,(R (R Z2641 u113 113) u123 123),Z3947⟩,⟨Z798,(R u37 Z1885 37),Z2795,Z4059⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1135 7),Z2181,Z3306⟩,⟨(R u65 Z418 65),(R (R (R Z1470 u30 30) u61 61) u157 157),Z2411,Z3668⟩,⟨Z683,Z1727,(R u60 Z2664 60),Z3967⟩,⟨Z864,(R u37 Z1910 37),Z2824,Z4078⟩⟩,⟨⟨Z287,Z1186,Z2258,Z3351⟩,⟨Z473,Z1541,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3755⟩,⟨(R u7 Z725 7),Z1760,(R (R Z2722 u61 61) u181 181),Z4005⟩,⟨(R u84 Z906 84),(R u101 (R u71 Z1988 71) 101),(R (R Z2880 u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u71 Z322 71),(R u84 Z1220 84),(R u101 Z2317 101),Z3427⟩,⟨(R u27 Z503 27),Z1563,(R (R Z2565 u58 58) u178 178),Z3910⟩,⟨Z768,(R (R Z1842 u44 44) u164 164),Z2771,(R Z4025 u26 26)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2048,(R u125 (R u121 Z3137 121) 125),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4138,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,Z2055,(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u84 Z1225 84),Z2336,Z3469⟩,⟨(R Z544 u91 91),Z1569,(R Z2590 u113 113),Z3924⟩,⟨Z775,Z1855,Z2780,(R Z4030 u26 26)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4161,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1101 u30 30) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z386,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2383,Z3632⟩,⟨(R Z621 u5 5),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2646 u113 113) u123 123),Z3952⟩,⟨Z804,(R u101 Z1892 101),Z2802,Z4066⟩⟩,⟨⟨Z156,(R u7 Z1148 7),(R (R Z2217 u105 105) u123 123),Z3317⟩,⟨Z444,Z1529,Z2421,Z3699⟩,⟨(R Z702 u110 110),Z1732,(R u84 Z2680 84),Z3972⟩,⟨(R u84 Z891 84),(R u101 Z1934 101),Z2834,Z4090⟩⟩,⟨⟨(R Z295 u69 69),Z1202,(R Z2272 u124 124),Z3373⟩,⟨Z482,Z1546,(R Z2484 u110 110),Z3823⟩,⟨(R u71 Z740 71),(R (R Z1787 u3 3) u33 33),Z2757,Z4010⟩,⟨(R u27 Z932 27),Z2022,Z2907,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4145,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,Z2060,(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z339 7),(R u57 (R u27 Z1248 27) 57),Z2342,Z3495⟩,⟨Z557,Z1582,Z2594,Z3936⟩,⟨Z780,Z1868,Z2786,Z4052⟩⟩,⟨⟨(R u1 Z45 1),Z1123,Z2158,Z3293⟩,⟨(R u1 Z395 1),(R u92 (R u84 Z1431 84) 92),Z2392,Z3645⟩,⟨Z635,Z1656,Z2650,Z3956⟩,⟨(R u1 Z814 1),(R u101 Z1899 101),Z2808,Z4070⟩⟩,⟨⟨Z182,(R u71 Z1165 71),(R Z2221 u123 123),Z3321⟩,⟨Z455,Z1533,Z2437,Z3742⟩,⟨(R u7 Z710 7),Z1749,(R u84 Z2689 84),Z3976⟩,⟨Z897,(R u101 Z1941 101),Z2850,Z4102⟩⟩,⟨⟨(R u7 Z314 7),(R u84 Z1209 84),(R u37 Z2278 37),Z3386⟩,⟨Z486,(R u27 Z1554 27),(R u57 Z2493 57),Z3866⟩,⟨(R u71 Z749 71),Z1813,Z2764,Z4016⟩,⟨(R u84 Z950 84),Z2028,Z2911,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1075 u69 69),(R u57 Z2076 57),(R u125 Z3186 125)⟩,⟨(R u7 Z343 7),(R u57 Z1254 57),Z2346,Z3505⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1601 u91 91),(R (R Z2616 u59 59) u179 179),(R Z3942 u26 26)⟩,⟨Z791,(R u37 Z1875 37),Z2792,Z4056⟩⟩,⟨⟨(R u65 Z70 65),Z1128,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3300⟩,⟨(R u1 Z405 1),(R (R u92 (R Z1443 u91 91) 92) u124 124),Z2406,Z3663⟩,⟨Z665,Z1723,(R u60 Z2658 60),(R Z3962 u26 26)⟩,⟨(R u65 Z843 65),(R u37 Z1906 37),Z2817,Z4074⟩⟩,⟨⟨Z264,Z1177,Z2253,Z3325⟩,⟨Z467,Z1538,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u7 Z720 7),Z1755,(R u37 Z2710 37),Z4001⟩,⟨(R u84 Z903 84),(R u37 (R u7 Z1971 7) 37),Z2862,Z4110⟩⟩,⟨⟨(R u71 Z319 71),(R u84 Z1215 84),(R u37 Z2291 37),Z3417⟩,⟨(R u27 Z496 27),(R u27 Z1559 27),Z2547,Z3902⟩,⟨Z761,Z1819,Z2768,(R Z4022 u26 26)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2033,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4129⟩⟩⟩,⟨⟨⟨⟨Z35,Z4156,Z35,Z35⟩,Z1088,Z2117,Z3231⟩,⟨(R u71 Z364 71),Z1331,Z2351,Z3548⟩,⟨Z599,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2642 u113 113) u123 123),Z3948⟩,⟨Z799,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2796,Z4060⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1137 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3310⟩,⟨(R u65 Z424 65),(R (R Z1473 u61 61) u157 157),Z2412,Z3670⟩,⟨Z689,Z1728,Z2674,Z3968⟩,⟨Z871,(R u37 Z1913 37),Z2829,Z4083⟩⟩,⟨⟨Z288,Z1191,Z2260,Z3352⟩,⟨Z476,Z1542,Z2470,Z3756⟩,⟨(R Z728 u143 143),Z1761,(R u101 Z2729 101),Z4006⟩,⟨Z907,(R u101 (R u71 Z1997 71) 101),(R (R Z2881 u64 64) u184 184),Z4115⟩⟩,⟨⟨(R u71 Z327 71),(R u84 Z1221 84),Z2330,Z3443⟩,⟨(R u27 Z512 27),(R u27 Z1564 27),(R (R Z2567 u58 58) u178 178),Z3914⟩,⟨Z770,(R (R Z1843 u44 44) u164 164),Z2772,(R Z4026 u26 26)⟩,⟨(R u84 Z1019 84),Z2049,(R u125 (R u121 Z3138 121) 125),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4139,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z1046 u5 5),Z2056,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z334,(R u84 Z1226 84),Z2339,Z3472⟩,⟨Z546,(R u27 Z1571 27),(R (R Z2591 u113 113) u122 122),Z3926⟩,⟨Z776,Z1858,Z2781,(R Z4032 u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4163,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1112,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3257⟩,⟨Z387,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2385,Z3633⟩,⟨(R Z623 u5 5),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2647,Z3953⟩,⟨Z805,(R u101 Z1895 101),Z2803,Z4067⟩⟩,⟨⟨Z159,(R u7 Z1149 7),(R Z2218 u105 105),Z3318⟩,⟨Z447,Z1530,Z2432,Z3701⟩,⟨(R Z703 u110 110),(R Z1734 u33 33),(R u84 Z2683 84),Z3973⟩,⟨(R u84 Z892 84),(R u101 Z1935 101),Z2837,Z4092⟩⟩,⟨⟨(R Z296 u69 69),(R Z1203 u20 20),(R Z2273 u124 124),Z3382⟩,⟨Z483,Z1547,(R Z2485 u110 110),Z3824⟩,⟨(R u71 Z742 71),(R (R Z1788 u3 3) u33 33),Z2758,Z4011⟩,⟨(R u27 Z935 27),Z2023,Z2908,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1056,(R u57 Z2067 57),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z340 7),(R u57 (R u27 Z1250 27) 57),Z2343,Z3496⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1583,Z2606,Z3938⟩,⟨Z782,Z1869,Z2788,Z4053⟩⟩,⟨⟨(R Z61 u130 130),Z1124,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3294⟩,⟨(R u1 Z396 1),(R u92 Z1432 92),Z2394,Z3649⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1692 65) 101),(R u60 Z2652 60),Z3958⟩,⟨(R u1 Z819 1),(R u101 Z1901 101),Z2811,Z4071⟩⟩,⟨⟨(R u84 Z186 84),(R u71 Z1167 71),(R (R Z2222 u105 105) u123 123),Z3322⟩,⟨Z458,Z1534,Z2439,Z3743⟩,⟨(R u7 Z713 7),Z1750,(R u84 Z2692 84),Z3978⟩,⟨Z899,(R Z1957 u110 110),Z2856,Z4103⟩⟩,⟨⟨(R u7 Z315 7),Z1210,(R u37 Z2281 37),Z3388⟩,⟨Z487,Z1556,(R u57 Z2497 57),Z3868⟩,⟨Z754,Z1814,Z2765,(R Z4018 u26 26)⟩,⟨(R Z969 u91 91),Z2029,(R u57 Z2926 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4152,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u57 Z2080 57),(R u125 Z3188 125)⟩,⟨(R u7 Z344 7),(R u92 Z1325 92),Z2347,Z3506⟩,⟨Z573,(R Z1602 u91 91),(R (R Z2618 u59 59) u179 179),Z3944⟩,⟨Z794,(R u37 Z1879 37),Z2793,Z4057⟩⟩,⟨⟨(R u65 Z71 65),Z1129,(R (R Z2169 u110 110) u122 122),Z3304⟩,⟨(R Z410 u137 137),Z1447,Z2408,Z3665⟩,⟨(R (R Z673 u30 30) u142 142),Z1724,Z2659,Z3964⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),Z2819,Z4075⟩⟩,⟨⟨Z267,Z1182,Z2254,Z3327⟩,⟨Z470,Z1539,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u7 Z722 7),Z1756,(R u37 Z2712 37),Z4002⟩,⟨(R u84 Z904 84),(R u37 (R u7 Z1973 7) 37),Z2863,Z4112⟩⟩,⟨⟨(R u71 Z320 71),Z1217,(R (R Z2299 u61 61) u173 173),Z3424⟩,⟨Z497,(R u27 Z1560 27),(R (R Z2562 u58 58) u178 178),(R Z3904 u26 26)⟩,⟨Z764,Z1831,Z2769,(R Z4023 u26 26)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2034,(R u125 (R u121 Z3132 121) 125),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4157,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1089,Z2122,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z368 71),(R (R Z1339 u89 89) u122 122),Z2353,Z3550⟩,⟨Z605,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2643 u113 113),Z3949⟩,⟨Z800,(R u101 Z1889 101),Z2797,Z4061⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1139 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3312 u124 124)⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1494 u89 89),Z2414,Z3689⟩,⟨Z690,Z1729,Z2676,Z3969⟩,⟨Z883,(R u37 Z1914 37),Z2830,Z4084⟩⟩,⟨⟨Z290,Z1196,Z2262,Z3353⟩,⟨Z478,Z1543,Z2480,Z3757⟩,⟨(R u71 Z733 71),Z1763,Z2753,Z4007⟩,⟨Z908,(R u101 (R u71 Z1999 71) 101),(R (R Z2884 u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u71 Z328 71),Z1222,Z2332,Z3445⟩,⟨(R Z515 u3 3),(R u27 Z1565 27),Z2580,Z3919⟩,⟨Z771,(R (R Z1844 u44 44) u164 164),Z2773,(R Z4027 u26 26)⟩,⟨Z1023,Z2051,(R u125 (R u121 Z3142 121) 125),Z4134⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479641 ok2479641)
