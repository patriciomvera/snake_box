import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2471214 : Store4 := (node (node (node (node (node (lf 1335429) (lf 184724396580880) (lf 1335429) (lf 1335429)) (node (lf 4228128799) (lf 1908841) (lf 4228128799) (lf 4228128799)) (node (lf 11745452195) (lf 17249067261) (lf 11745452195) (lf 11745452195)) (node (lf 549473243359494186) (lf 138551351017536) (lf 549473243359494186) (lf 549473243359494186))) (node (node (lf 13758603405) (lf 6510288921) (lf 13758603405) (lf 13758603405)) (node (lf 106113677910169) (lf 1941613) (lf 106113677910169) (lf 106113677910169)) (node (lf 8781505959783715651750) (lf 3178801) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 69823350956091)) (node (node (lf 29139004497941) (lf 14832738461) (lf 29139004497941) (lf 29139004497941)) (node (lf 15369281699) (lf 17114718439) (lf 15369281699) (lf 15369281699)) (node (lf 3959857203) (lf 92369446043676) (lf 3959857203) (lf 3959857203)) (lf 140200551866543)) (node (node (lf 396334361072549908) (lf 9445746396616225063072) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 127005875298467) (lf 8523849851) (lf 127005875298467) (lf 127005875298467)) (node (lf 104465954168998) (lf 1474612) (lf 104465954168998) (lf 104465954168998)) (lf 15369609413))) (node (node (node (lf 11074183301) (lf 15101206729) (lf 11074183301) (lf 11074183301)) (node (lf 10805829783) (lf 7047274537) (lf 10805829783) (lf 10805829783)) (node (lf 1941645) (lf 17249050849) (lf 1941645) (lf 1941645)) (node (lf 1532061) (lf 1867876) (lf 1532061) (lf 1532061))) (node (node (lf 1433745) (lf 6510288921) (lf 1433745) (lf 1433745)) (node (lf 106113677861009) (lf 15906726117) (lf 106113677861009) (lf 106113677861009)) (node (lf 1450159) (lf 3318163) (lf 1450159) (lf 1450159)) (lf 69823216705591)) (node (node (lf 12147925125) (lf 6510338079) (lf 12147925125) (lf 12147925125)) (node (lf 99517145063557) (lf 17248936169) (lf 99517145063557) (lf 99517145063557)) (node (lf 3557179428) (lf 138548935098396) (lf 3557179428) (lf 3557179428)) (lf 9371810785588751483038)) (node (node (lf 88520954929289) (lf 129757943210180) (lf 88520954929289) (lf 88520954929289)) (node (lf 26940786663461) (lf 8389607532) (lf 26940786663461) (lf 26940786663461)) (node (lf 104465886920854) (lf 102266795671606) (lf 104465886920854) (lf 104465886920854)) (lf 57180510879817))) (node (node (node (lf 40134926082057) (lf 1613973) (lf 40134926082057) (lf 40134926082057)) (node (lf 35736342749213) (lf 15638257893) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228259887) (lf 3227913) (lf 4228259887) (lf 4228259887)) (node (lf 2072769) (lf 138551887888456) (lf 2072769) (lf 2072769))) (node (node (lf 3288473609) (lf 14564270233) (lf 3288473609) (lf 3288473609)) (node (lf 11208532131) (lf 2072813) (lf 11208532131) (lf 11208532131)) (node (lf 1450153) (lf 3252619) (lf 1450153) (lf 1450153)) (lf 106115691405471)) (node (node (lf 3691192343) (lf 1843297) (lf 3691192343) (lf 3691192343)) (node (lf 1368103) (lf 15638077617) (lf 1368103) (lf 1368103)) (node (lf 12416622757) (lf 105564391079976) (lf 12416622757) (lf 12416622757)) (lf 17248559295)) (node (node (lf 7969822190145161576596) (lf 1062977070777794724) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 128105521160329) (lf 2089087) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115288719513) (lf 138550679928886) (lf 106115288719513) (lf 106115288719513)) (lf 8560262142083443753096))) (node (node (node (lf 110512261243017) (lf 720918) (lf 110512261243017) (lf 110512261243017)) (node (lf 35736342732817) (lf 15638012073) (lf 35736342732817) (lf 35736342732817)) (node (lf 11745452199) (lf 3260687) (lf 11745452199) (lf 11745452199)) (lf 1564735)) (node (node (lf 10805715081) (lf 15101305037) (lf 10805715081) (lf 10805715081)) (node (lf 55528894308389) (lf 1957999) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953460905) (lf 100065759117336) (lf 12953460905) (lf 12953460905)) (lf 140200686117047)) (node (node (lf 12215107735) (lf 9445746397716005191888) (lf 12215107735) (lf 12215107735)) (node (lf 100616656707747) (lf 1153052362061512880) (lf 100616656707747) (lf 100616656707747)) (node (lf 34088551858214) (lf 138549740404776) (lf 34088551858214) (lf 34088551858214)) (lf 9445602264933327044768)) (node (node (lf 12483543195) (lf 6980165670) (lf 12483543195) (lf 12483543195)) (node (lf 8560118005452542083208) (lf 140754603065566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115288604825) (lf 138550948364346) (lf 106115288604825) (lf 106115288604825)) (lf 15906611405)))) (node (node (node (node (lf 1327236) (lf 14027432137) (lf 1327236) (lf 1327236)) (node (lf 4228112407) (lf 7047274597) (lf 4228112407) (lf 4228112407)) (node (lf 15771984035) (lf 17249067233) (lf 15771984035) (lf 15771984035)) (node (lf 549473243359494170) (lf 139650862661696) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 918820095555379332) (lf 729161) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 123705863954585) (lf 15906726117) (lf 123705863954585) (lf 123705863954585)) (node (lf 1450033) (lf 3277119) (lf 1450033) (lf 1450033)) (lf 35738356211759)) (node (node (lf 10537345173) (lf 16980353181) (lf 10537345173) (lf 10537345173)) (node (lf 12148088997) (lf 17114718383) (lf 12148088997) (lf 12148088997)) (node (lf 3959873587) (lf 102265050841116) (lf 3959873587) (lf 3959873587)) (lf 140200551833775)) (node (node (lf 396334361072549896) (lf 59930430971941) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 819750800968704162) (lf 8389615675) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 104465954168982) (lf 109963242962996) (lf 104465954168982) (lf 104465954168982)) (lf 15369543813))) (node (node (node (lf 13221798021) (lf 15101206673) (lf 13221798021) (lf 13221798021)) (node (lf 14966595743) (lf 7047258185) (lf 14966595743) (lf 14966595743)) (node (lf 1062946280492531852) (lf 17249050817) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 2072763) (lf 1884262) (lf 2072763) (lf 2072763))) (node (node (lf 1433759) (lf 5973286937) (lf 1433759) (lf 1433759)) (node (lf 123705863905425) (lf 16980484331) (lf 123705863905425) (lf 123705863905425)) (node (lf 106114751783081) (lf 3285391) (lf 106114751783081) (lf 106114751783081)) (lf 96114251522628260181950494)) (node (node (lf 810733705035423876) (lf 140202833862815) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12148056197) (lf 16040927441) (lf 12148056197) (lf 12148056197)) (node (lf 3557179412) (lf 98967321215016) (lf 3557179412) (lf 3557179412)) (lf 4362584112)) (node (node (lf 119307817394327) (lf 129757943210148) (lf 119307817394327) (lf 119307817394327)) (node (lf 22542605918217) (lf 8389607516) (lf 22542605918217) (lf 22542605918217)) (node (lf 101717107974313) (lf 105565330604086) (lf 101717107974313) (lf 101717107974313)) (lf 48383880929288))) (node (node (node (lf 1188972293469110281) (lf 120960776175764) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 53330676293663) (lf 15638257833) (lf 53330676293663) (lf 53330676293663)) (node (lf 7449485359) (lf 3293449) (lf 7449485359) (lf 7449485359)) (node (lf 1482909) (lf 139651399532616) (lf 1482909) (lf 1482909))) (node (node (lf 5435957257) (lf 123709622395033) (lf 5435957257) (lf 5435957257)) (node (lf 11476983971) (lf 1941709) (lf 11476983971) (lf 11476983971)) (node (lf 1581233) (lf 3187075) (lf 1581233) (lf 1581233)) (lf 140200686117051)) (node (node (lf 3691241495) (lf 436900847076180000) (lf 3691241495) (lf 3691241495)) (node (lf 56628003282983) (lf 1153052362330144944) (lf 56628003282983) (lf 56628003282983)) (node (lf 101167217803412) (lf 1376296) (lf 101167217803412) (lf 101167217803412)) (lf 141300197744817)) (node (node (lf 7969822186296669536392) (lf 1892455) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 6789194545579406164104) (lf 69827176546366) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 101717107875993) (lf 105565599039546) (lf 101717107875993) (lf 101717107875993)) (lf 1917132))) (node (node (node (lf 900803498022609028) (lf 1777753) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 53330676293661) (lf 1049465172316979368) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819226795) (lf 3293455) (lf 12819226795) (lf 12819226795)) (lf 35738356244535)) (node (node (lf 11879456905) (lf 16980386013) (lf 11879456905) (lf 11879456905)) (node (lf 11342749859) (lf 201219084509230) (lf 11342749859) (lf 11342749859)) (node (lf 11879653521) (lf 1245208) (lf 11879653521) (lf 11879653521)) (lf 140200686117039)) (node (node (lf 1253401) (lf 9445746397716005191840) (lf 1253401) (lf 1253401)) (node (lf 100617059377319) (lf 1153051262549885104) (lf 100617059377319) (lf 100617059377319)) (node (lf 34088551858198) (lf 100067638165556) (lf 34088551858198) (lf 34088551858198)) (lf 13758963909)) (node (node (lf 1286173) (lf 130857454854342) (lf 1286173) (lf 1286173)) (node (lf 8560118009301034123400) (lf 140754603065534) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 864792845495992488) (lf 139650460008506) (lf 864792845495992488) (lf 864792845495992488)) (lf 8707854109071898083468)))) (node (node (node (node (lf 10000343173) (lf 15101206733) (lf 10000343173) (lf 10000343173)) (node (lf 6375596055) (lf 57731273498697) (lf 6375596055) (lf 6375596055)) (node (lf 15772115115) (lf 17249067201) (lf 15772115115) (lf 15772115115)) (node (lf 1581243) (lf 1638472) (lf 1581243) (lf 1581243))) (node (node (lf 148437157003280) (lf 729113) (lf 148437157003280) (lf 148437157003280)) (node (lf 123708011454623) (lf 16980484331) (lf 123708011454623) (lf 123708011454623)) (node (lf 35737416572945) (lf 3178833) (lf 35737416572945) (lf 35737416572945)) (lf 35738356211743)) (node (node (lf 10268876933) (lf 1826911) (lf 10268876933) (lf 10268876933)) (node (lf 11342749829) (lf 140203773485287) (lf 11342749829) (lf 11342749829)) (node (lf 1482805) (lf 105563585773596) (lf 1482805) (lf 1482805)) (lf 140200551833759)) (node (node (lf 396334361072533512) (lf 7248609381) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 1035927981531652258) (lf 8523833403) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 101167352037526) (lf 138550545711156) (lf 101167352037526) (lf 101167352037526)) (lf 1026932878649892996))) (node (node (node (lf 1122313) (lf 1008921229187940496) (lf 1122313) (lf 1122313)) (node (lf 12819095703) (lf 7047258153) (lf 12819095703) (lf 12819095703)) (node (lf 3288719403) (lf 17248821441) (lf 3288719403) (lf 3288719403)) (node (lf 1581237) (lf 2064508) (lf 1581237) (lf 1581237))) (node (node (lf 11678236816) (lf 15101272265) (lf 11678236816) (lf 11678236816)) (node (lf 123708011454617) (lf 15906676941) (lf 123708011454617) (lf 123708011454617)) (node (lf 11879702697) (lf 3309935) (lf 11879702697) (lf 11879702697)) (lf 106115691405495)) (node (node (lf 1237015) (lf 15034212510) (lf 1237015) (lf 1237015)) (node (lf 15369412773) (lf 15906709713) (lf 15369412773) (lf 15369412773)) (node (lf 29140413874196) (lf 100066832859176) (lf 29140413874196) (lf 29140413874196)) (lf 4362584096)) (node (node (lf 119307280507017) (lf 127558718357668) (lf 119307280507017) (lf 119307280507017)) (node (lf 128104447402149) (lf 8389492828) (lf 128104447402149) (lf 128104447402149)) (node (lf 101717107974297) (lf 1490998) (lf 101717107974297) (lf 101717107974297)) (lf 57180510822408))) (node (node (node (lf 92919001325701) (lf 770136) (lf 92919001325701) (lf 92919001325701)) (node (lf 35736342732825) (lf 15638241481) (lf 35736342732825) (lf 35736342732825)) (node (lf 7449468967) (lf 3162383) (lf 7449468967) (lf 7449468967)) (lf 2072757)) (node (node (lf 3288604689) (lf 1810525) (lf 3288604689) (lf 3288604689)) (node (lf 93469629776035) (lf 15906676941) (lf 93469629776035) (lf 93469629776035)) (node (lf 1450129) (lf 92369177608216) (lf 1450129) (lf 1450129)) (lf 106115691372719)) (node (node (lf 100615985504407) (lf 436899747296051232) (lf 100615985504407) (lf 100615985504407)) (node (lf 56628540153895) (lf 1071986469257216176) (lf 56628540153895) (lf 56628540153895)) (node (lf 1499191) (lf 109962437656616) (lf 1499191) (lf 1499191)) (lf 12953526433)) (node (node (lf 7969822190145161576584) (lf 7382827111) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8560118009301034123428) (lf 69827176415294) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115288703145) (lf 1523770) (lf 106115288703145) (lf 106115288703145)) (lf 15906513101))) (node (node (node (lf 900812294115631236) (lf 6510288969) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 53330676293657) (lf 16040960235) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226791) (lf 3326223) (lf 12819226791) (lf 12819226791)) (lf 35738356244527)) (node (node (lf 7674638256168252833928) (lf 15101304989) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 99517145063587) (lf 16040943847) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953460881) (lf 109961363914776) (lf 12953460881) (lf 12953460881)) (lf 140200686117023)) (node (node (lf 18143619768341) (lf 9445746397716005126304) (lf 18143619768341) (lf 18143619768341)) (node (lf 127005875314855) (lf 1007667) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015642742935) (lf 102266661453876) (lf 105015642742935) (lf 105015642742935)) (lf 125907840344261)) (node (node (lf 8117288054694580748428) (lf 127558852591782) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8560118009301034107016) (lf 140754602934462) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 833265998702641304) (lf 1572928) (lf 833265998702641304) (lf 833265998702641304)) (lf 1712209)))) (node (node (node (node (lf 13221601413) (lf 14027432081) (lf 13221601413) (lf 13221601413)) (node (lf 6375858207) (lf 7047274569) (lf 6375858207) (lf 6375858207)) (node (lf 1053944579064422562) (lf 141304358772929) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1532085) (lf 1835104) (lf 1532085) (lf 1532085))) (node (node (lf 1302673) (lf 6510288969) (lf 1302673) (lf 1302673)) (node (lf 123705863938201) (lf 1941739) (lf 123705863938201) (lf 123705863938201)) (node (lf 1369121227842846736) (lf 3293521) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 69823350956087)) (node (node (lf 12147957909) (lf 8523620447) (lf 12147957909) (lf 12147957909)) (node (lf 15369314469) (lf 1144045712696983726) (lf 15369314469) (lf 15369314469)) (node (lf 29140480991253) (lf 1277980) (lf 29140480991253) (lf 29140480991253)) (lf 7084410014100092207262)) (node (node (lf 84122774184073) (lf 6980149284) (lf 84122774184073) (lf 84122774184073)) (node (lf 1384489) (lf 68727732019293) (lf 1384489) (lf 1384489)) (node (lf 855785096552431766) (lf 139650057355316) (lf 855785096552431766) (lf 855785096552431766)) (lf 1638599))) (node (node (node (lf 40134926016521) (lf 1810629) (lf 40134926016521) (lf 40134926016521)) (node (lf 14966841503) (lf 7047028777) (lf 14966841503) (lf 14966841503)) (node (lf 3288719399) (lf 3350935) (lf 3288719399) (lf 3288719399)) (node (lf 1581213) (lf 2080894) (lf 1581213) (lf 1581213))) (node (node (lf 1187857) (lf 15101272217) (lf 1187857) (lf 1187857)) (node (lf 123708011454609) (lf 1941733) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953460911) (lf 3342703) (lf 12953460911) (lf 12953460911)) (lf 106115691405487)) (node (node (lf 2080579607) (lf 17047478430) (lf 2080579607) (lf 2080579607)) (node (lf 15369281669) (lf 17248886993) (lf 15369281669) (lf 15369281669)) (node (lf 3557064724) (lf 102265856147496) (lf 3557064724) (lf 3557064724)) (lf 4362469408)) (node (node (lf 6789122479188201341064) (lf 129757741613220) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 128104984289445) (lf 140754468831452) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115288719529) (lf 109963377180726) (lf 106115288719529) (lf 106115288719529)) (lf 468422745127460872))) (node (node (node (lf 92919001391241) (lf 6308954134) (lf 92919001391241) (lf 92919001391241)) (node (lf 53328528777241) (lf 15638241449) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449600047) (lf 3244303) (lf 7449600047) (lf 7449600047)) (lf 2072733)) (node (node (lf 5436219409) (lf 68725987057693) (lf 5436219409) (lf 5436219409)) (node (lf 1351717) (lf 16980484301) (lf 1351717) (lf 1351717)) (node (lf 106114751733905) (lf 98966247473176) (lf 106114751733905) (lf 106114751733905)) (lf 106115691372703)) (node (node (lf 10604445847) (lf 123710025113761) (lf 10604445847) (lf 10604445847)) (node (lf 1324087980348211239) (lf 1153052362329948336) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 34638307581975) (lf 125355600674856) (lf 34638307581975) (lf 34638307581975)) (lf 17248559281)) (node (node (lf 7969822190145161560200) (lf 60480119693350) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8560081976655523119240) (lf 140203773386943) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 101716973658265) (lf 109963645616186) (lf 101716973658265) (lf 101716973658265)) (lf 13758931085))) (node (node (node (lf 9731940485) (lf 794713) (lf 9731940485) (lf 9731940485)) (node (lf 53330676293649) (lf 130857723322538) (lf 53330676293649) (lf 53330676293649)) (node (lf 16040452263) (lf 3309863) (lf 16040452263) (lf 16040452263)) (lf 35738356244511)) (node (node (lf 1220629) (lf 16980353229) (lf 1220629) (lf 1220629)) (node (lf 12148056227) (lf 17114718443) (lf 12148056227) (lf 12148056227)) (node (lf 3691421747) (lf 138548666662936) (lf 3691421747) (lf 3691421747)) (lf 140200551866551)) (node (node (lf 13745439023113) (lf 9445746397715736690848) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617059360931) (lf 999474) (lf 100617059360931) (lf 100617059360931)) (node (lf 855785096552431766) (lf 105565196386356) (lf 855785096552431766) (lf 855785096552431766)) (lf 15369576645)) (node (node (lf 2214846491) (lf 130857387475110) (lf 2214846491) (lf 2214846491)) (node (lf 1400875) (lf 1153061708313116862) (lf 1400875) (lf 1400875)) (node (lf 1531963) (lf 109964048269376) (lf 1531963) (lf 1531963)) (lf 53331750363153)))))
set_option maxRecDepth 65536 in
private def p2471214 : Prog := (q (q (q (q (q (q (q (q (w 0x88602882210431 0x3ea1cac0c90005 0xe521cbc29301ba 0xccc1904395817a) (w 0x49e0128127062a 0x71a190c2e305d1 0x52a0e3c0270052 0x5040a44399827e)) (q (w 0xe7604e81cc8737 0x9aa1cfc0b90291 0x3540ac43a1855e 0x39605980e48747) (w 0xc72129c23704a5 0xba2187c025061e 0x35413b431d8542 0xe9604a81ce84ef))) (q (q (w 0x9ba107c20f04dd 0x23402b42118422 0xb6202bc16102ca 0x77c13443a78272) (w 0x31e063826c8753 0x57a136c12b0059 0x3640b2415f836a 0x57e06d815e8757)) (q (w 0x99a1d6c1b10059 0xb8c17543af8506 0x4b6096802c8763 0x5dc023839502a5) (w 0x30c09880fc872b 0xed606d802c8767 0x3ee07d80b101f9 0xeb21dbc24705e9)))) (q (q (q (w 0xb7417541af835e 0x6a60d4815a875b 0xce0f6803303d1 0xb2075c0eb01ad) (w 0x522097c13d025e 0xaf413d413d816e 0xc6419583228773 0x7620d5c0250356)) (q (w 0xc66054813702f2 0x41e08c80b3020d 0x3ca191c0d902c1 0x2540e6406980d2) (w 0xeee148826a8657 0x5821dec09b039d 0x1440ad40dd81ba 0x15e06c8056877f))) (q (q (w 0x5821e0c13f0291 0x7fc0f743c381b6 0x9c6157827083df 0xbaa14ec29d05b1) (w 0x57a1e2c2e3046e 0xb0413d415f82de 0xc461988310878f 0xbd2198c04d0431)) (q (w 0x4e40ec42f585c2 0xf2e17082ea8793 0xf21e6c29504d1 0x71401643cf802e) (w 0x4dc13641c38386 0x6dc0da802c84db 0x58402a83b4836b 0x4fc1cf43b582c6))))) (q (q (q (q (w 0xf4615982d6873f 0xbea1e9c1570431 0x4a401643d5857e 0x14410b4129826a) (w 0x39608c80e487af 0xed20d4c1430351 0xc5c01243b582e6 0xc5618a8024862f)) (q (w 0xc52012c31b0049 0xca418943158666 0xc6e19483268627 0x8a012c3290049) (w 0x4fc0ac4327800e 0xcce02c806e8653 0xf6611182250679 0xeda1edc2e5076d))) (q (q (w 0x85a1dbc2e50342 0x68419543dd848a 0x7760ee83cc87bf 0xa18dc31b063d) (w 0x32e06580bf817e 0xe0e18583010705 0xf3616f814306d9 0x1821f0c09b0399)) (q (w 0xaac0f940618106 0x1fc0c142ab856e 0x9c203fc19f039a 0x81c1e840cd819a) (w 0x1040a54135826a 0x4ee09d812c8307 0x7320fdc20303f5 0x15a049c1a50126)))) (q (q (q (w 0x2740e7405782d6 0x25e04b82528407 0x81e05b803f029d 0x72c0ac80e90291) (w 0x4c416940e9827e 0xade14883c684e3 0x22603b808900e5 0xf1e0b9805500e9)) (q (w 0x59a1e8c3ad0291 0x6d4016816780aa 0xa09bc1370256 0xec07c400b8016) (w 0x1403a403b81ea 0x7403a400580e2 0xf8e00c80fc81f3 0xa1f2c0c501f9))) (q (q (w 0x65c1a243e78092 0x5940468160868b 0x91e123821482cb 0x952142c28504f1) (w 0x58204fc1ff013e 0x16403a41ad835a 0x7203ac027002e 0x22402c40398072)) (q (w 0x7fe06481528113 0x772193c1f7064d 0x5040c141dd855a 0xa9c15e829e8307) (w 0xa9c0f94105820a 0x9aa1f4c2b3057b 0x8d41e543eb8546 0x96012832c87db)))))) (q (q (q (q (q (w 0x7ca007c00f03dd 0xbb20f7c2a9056a 0x14410c42b5846e 0x55e0ab821685db) (w 0x38a196c16d02a5 0x66c0e540b38166 0xfbe0d081cc81c7 0xd020f0c1e103e5)) (q (w 0x8fc0f943f1832e 0xfd605b826e87e7 0xed21fbc2350761 0x38413e41c38386) (w 0x9c6149827081c3 0x28605480a10059 0x33e0f180cf04dd 0x4e0f680330025))) (q (q (w 0xc640e1427d8622 0xc461db83428387 0xc4404d83ef06e9 0x20e04182168623) (w 0x5b60b680cb02a5 0x58a05ac1010169 0x4ec079410182e6 0xc460cb8310842f)) (q (w 0x91a1a1c2950751 0x87c123421d843a 0x77415181f28753 0x11400141dd8686) (w 0xa3405c82668547 0x69c0d083688687 0x3541448278834f 0x1e00381e4876f)))) (q (q (q (w 0x56206ac0d50509 0xb8416f41e5822a 0xfe6141827487df 0xb841fdc13f05bd) (w 0x85e0b2821687fb 0xd621ffc2af05b5 0x1da200c37102d6 0x9c02c4403802e)) (q (w 0x26604c81ce804f 0x1a059c1190165 0xb941e6400783ee 0x114109411986ea) (w 0x266092809883ef 0x802092c1e303ed 0xefa0fbc315064a 0x2e41cd43158286))) (q (q (w 0xd060c98340864b 0x5dc14c80190765 0x186040806082ef 0xda2040c19b06e1) (w 0x3d21d9c13f0282 0x84201dc03b025a 0xab416d412d83de 0x9601282ba83df)) (q (w 0x49a108c28704f1 0x60403f81cb021a 0x5ac0ff407f85c6 0x2260448072821b) (w 0x21c01b82210355 0x4441e2809704aa 0x8a411b83cb0406 0xa5c1ff4097813a))))) (q (q (q (q (w 0x2fe00480be8357 0x2fe05f820706bd 0xb7a0ffc2ab05dd 0x7ca101c14105c6) (w 0x9c00e420783b6 0x9e1d98148803b 0x7b2002c00501f1 0x88611580f98022)) (q (w 0xa155c09707c1 0x4fc09e405780ae 0x70e18281c2827b 0x1ae050806b02bd) (w 0xe2a148c2910715 0x9cc16342ad872e 0xb06160838a858f 0xe2a13dc27b0715))) (q (q (w 0x9cc072427f84fe 0x9ce139829a81cb 0xe2a149c2930715 0xadc1c5429b858a) (w 0xb161dd838a856f 0xe2a082c1050715 0x9c41c540e181c2 0x37606e838a84e3)) (q (w 0x6a21c5c3b90715 0x15401641a980a2 0x3760b980dc872f 0x5e40e9816704d9) (w 0x70e0dc81c282cf 0x7320e9c1b503b1 0xa048c19f0122 0xed21dcc0c50176)))) (q (q (q (w 0xbea1dac017036a 0x2a420143bb8582 0xf2e1f381528153 0xcaa0a9c16b02a5) (w 0xf2e1e583230332 0x4821f1c29907c5 0x5640c080d101fe 0x1a40af40ff8286)) (q (w 0x2a034c0a101b6 0xa4416282690182 0x88c10a4121855e 0x606116838682b3) (w 0xe1a10ac307070d 0x8ec1c3422d8612 0x8be11783868477 0xe1a134c30d070d))) (q (q (w 0x8f41c340a7814e 0xa461818386847b 0xe1a11cc239070d 0x92c1c34205840a) (w 0x82610483868497 0xe1a12bc257070d 0x8cc1c3420b8416 0x2b605683868467)) (q (w 0xe1a052c0a5070d 0x2bc1c340a38146 0x2ae0558386815f 0xe1a130c261070d) (w 0x96c1c3425984b2 0x97612e838684b7 0x93212fc25f070d 0x944106424d84a2))))))) (q (q (q (q (q (q (w 0x31e14b80c6841b 0x1a2054c1790151 0x82416d406982f2 0x81411c825884a3) (w 0xb6e11c8260855f 0x7ca025c07b0095 0xa6412843038472 0x73401a807e84a3)) (q (w 0x82c12f403581c6 0x294057802c80ff 0x38e09482d6814b 0xbba183c28704e9) (w 0x8ec0ff43098476 0xa6410481f0861b 0x54c024805683e3 0x9a405681d880af))) (q (q (w 0x4ae09580a0870f 0xffe0c0820904c1 0xb2087c10f024d 0x74a055c0ab0146) (w 0x5cc0798069002e 0x4060e88100802f 0xb3c1e7801f0005 0x3f406d80d9005a)) (q (w 0x40402a806d01e6 0x7e0b981d700d6 0x5cc0b383b501e5 0x2a41cb807080d7) (w 0xa8a036c0a102e6 0x36c00f806d01b2 0x4ac034401f80d6 0x57418c802c80d3)))) (q (q (q (w 0xc00a806f00aa 0x5cc06d80d90546 0x5a02ac01f00d2 0x15400f8173026e) (w 0x57c050806e802f 0x31400b401f82e6 0x1a61ed822e80ab 0x1a4054803f0299)) (q (w 0xc1918199036a 0x6b41bb814100aa 0x5c07680b702e6 0x1561b181c30726) (w 0x152034c017017a 0x5c03480030192 0x2b4117807680ab 0x1ae08a82ba80d3))) (q (q (w 0x7c03482270661 0x15400b81730012 0x9a403f81b4803f 0xf1c12780ad070e) (w 0x5cc10e80ad045e 0x154178801701de 0x3b40b981ac80ab 0xe6c1bd4069802e)) (q (w 0x2f40e1836700d2 0x1540018017016e 0x3ea00fc299003e 0x5c0b980b1026e) (w 0x5c062800280ab 0x5e1da801f00aa 0xf8a00fc01507c9 0x2940ec40558262))))) (q (q (q (q (w 0xa441dd406984d2 0x9e408a80d680db 0x44c0e5406f84ea 0xfd41cd4077822e) (w 0x286134825080ff 0xc32054c28904ed 0xc7403f40b1845a 0xdc0fb407f85c6)) (q (w 0x3160d2815a817b 0xc32064c1a303c9 0xa6416940d78616 0xe403940db8262) (w 0xc4c18f403980e2 0xdd2009c06f0026 0x2ac12f406f8306 0x88c1e9821080e7))) (q (q (w 0x20e124808281db 0x1ca077c0b106c9 0xffc1ec40738412 0x50c0cd803481fb) (w 0x964051824e806b 0x8cc116823b07fe 0xb8c1e641018412 0x63c0c883488227)) (q (w 0x45e1128336822b 0xe8c06481a50049 0x4d40f940c98152 0x4d614b83ea8257) (w 0xb6a081c103053d 0xacc0f94137840a 0x14e02980c4829b 0x7ba062c18500dd)))) (q (q (q (w 0x4c4128415b840a 0x57e180830882bb 0xc1a0b3c22b03d9 0x1ae15b821100d6) (w 0xdd20d2c14107dd 0x37c05a41ad864a 0x37e11e8346816b 0x3da0e1c189068d)) (q (w 0x63c1a340f7823e 0x10e0218346823f 0x63e11a82370426 0xd32053c0a7068d) (w 0xcd4023803502da 0x4020e8c225006b 0xa940af410185e2 0x84c1038101071e))) (q (q (w 0x8941aa8335008e 0xd6410d823b0446 0xd62080c21f03a2 0x57e1a08195078a) (w 0x1b41aa828506ad 0xc9c109818104de 0x54406881070216 0x13401f816302d2)) (q (w 0xbc018806300ca 0x2541d28123024e 0xbac11a817f00f6 0xf5419082a105c6) (w 0xa440cc819b069a 0xd640cf819d0202 0x6841c7815f0682 0x136023816c805f)))))) (q (q (q (q (q (w 0x66c1a6802f066a 0xbc1958034805f 0x57c058834106b2 0xbc0c3834e805f) (w 0xbc0c68350805f 0xd602d83d8805f 0x86120802103f5 0xa7a031c31d0589)) (q (w 0xaa4067406d8166 0x860ed80208167 0xd1c067c18906e9 0xb7c02082e301a3) (w 0x841c241018296 0xebc145810503e6 0x1040a3834704ce 0x49a010c14106ea))) (q (q (w 0x19403081110062 0x70c04a832b039e 0xa84010814f0172 0xb740a082e906ea) (w 0xc3a010c2250202 0xadc19782870066 0xe3c1c281e700d6 0x77c03f80ce8063)) (q (w 0xe2412380830062 0x44404b83470042 0x8a41ce809d039e 0x3ac18d82008063) (w 0x9e40f681e900ee 0x18c143803304ea 0x53c1cc82dd016e 0x7741c282250296)))) (q (q (q (w 0x10601083890062 0x7340f581110179 0x13c02e805f039e 0x7741c280410432) (w 0x841c48031044a 0xc6148838e8043 0x1060988293003d 0xcea027c0e50215)) (q (w 0x62c0cb834700de 0x86010838d00b6 0x6aa024c0490219 0x4e4050405d8262) (w 0x18606080b480bf 0x1ca031c0c10741 0xc041c740658466 0x1ce182838e80d7))) (q (q (w 0xe3a03bc1bf071d 0xb041c7407f85ee 0x25e15f838e8107 0xe3a04ec2c3071d) (w 0x6cc1c740a18372 0x2f60e2838e816b 0xe3a067c1bb071d 0x7041c740e5837a)) (q (w 0x40614d838e81d7 0xe3a082c215071d 0xbfc1c741078496 0x48e17d838e821b) (w 0xe3a0a0c2fd071d 0xbc4127414785f2 0x54617882c6829f 0xd1a0afc2f10391))))) (q (q (q (q (w 0x64c1a341638486 0x1f603e834682d3 0x81a011c07b0045 0x964045813b053a) (w 0x1ee10483ff0532 0x22e15c83f90105 0x38a09dc09d0245 0x1dc06e416d854e)) (q (w 0x10c06f821281bb 0x1de03b812282ff 0x2fc1d58067042d 0x19e15180d902e6) (w 0xe020c0c0b10701 0x51402581a5068a 0xa40af41458002 0x3cc0b081650036))) (q (q (w 0x364000816b030e 0x57e0e183728053 0xa41af804b028a 0x2fc00080670262) (w 0xa607080028003 0x502025c0a10245 0x53c12f40678142 0x2840da81b70416)) (q (w 0x1205fc269015a 0x24199400580b2 0xe9a004c01501e6 0x5614c820904d2) (w 0x16607280cf0059 0x42a067c1f90579 0x6340118365027a 0x8140aa8009022a)))) (q (q (q (w 0xb4058811b023a 0x9a405681d90416 0x82c002812f019e 0x1fa002c155015a) (w 0x33c12f82d7029e 0x1405f837081c3 0x4bc0ec80b101c2 0xd92002c0ad04d2)) (q (w 0x6340a1803f0296 0x6c4046837900e2 0x764067805f000a 0x2b413481790272) (w 0x8bc058801706e2 0xfe0b181fe800b 0xe340c583110161 0x28408281d880e3))) (q (q (w 0x20c0398122811b 0x404036827e80e7 0x206040837880db 0x33205fc0970245) (w 0x1ca066c29503be 0x41c0a0407380b2 0x4060ec826d01e7 0x6bc1ad81a906b9)) (q (w 0x8bc1058337036a 0xbd4122825b04ba 0xf5c19b41158332 0x664091413d86b6) (w 0xca408781ca828b 0x59401d40e981d2 0x5ac0a983e701b2 0x82c039403b8186)))))))) (q (q (q (q (q (q (q (w 0x20a039c08305b2 0x48c054c2b90152 0x97406782d681b3 0x3860708260821f) (w 0x48c0a380bd0499 0xa4c0828072817b 0x41c03240738272 0x51e0b8838680cb)) (q (w 0x64067807b03e1 0xf0c052407b82ba 0x19a0a5c0a102de 0x2341368067820e) (w 0x5bc082814f8296 0x3ae075813a82bb 0x5a41af4161805a 0x70c03c807c82c7))) (q (q (w 0xffc12d8007020e 0x10c06f80a70062 0x582003c22f02fe 0x98412d820b020e) (w 0xe6c0af40438062 0x1e60b183890172 0xcea03ec0b1067d 0x1e40b483610042)) (q (w 0xbc1a54079800e 0xd4400383350042 0xac032400780f2 0x5b40a680e28057) (w 0x1960b6812a805f 0xd8203cc1950721 0x6b41b040a7873e 0x25c18180428257)))) (q (q (q (w 0xdb403b80eb0156 0xe24095822f014e 0x44c1ba40438062 0x10c02680a7830e) (w 0x9cc03681f281d7 0xb4c104820503ce 0xe2a036c03105ae 0x79c0f982d101aa)) (q (w 0xac157825f00f2 0x1b409480a3020e 0x554117838907d2 0x3ac02180a90062) (w 0x2c402683708057 0xae07580430056 0x20a021c20b00c9 0x66409182b904ea))) (q (q (w 0xa3419d8095039a 0xdf40158389000e 0x20418a40078062 0x1c1a9402b86e2) (w 0x1b60418270800f 0x9ea03cc20306e5 0xa4c16c40a38526 0xcc07440d58106)) (q (w 0x14c1c2822301da 0x28a019c13f0506 0xce0f380330106 0xcc029c22f00f5) (w 0xd841be80070712 0xe5400340338062 0xe14111801280f7 0x7d415e40a38506))))) (q (q (q (q (w 0x39c051806d01aa 0xc402980310262 0x1ec01980070712 0x5a41b040078676) (w 0x202029c0210067 0x1a036c155030e 0x48a029c37d00a6 0xcac0cc80310116)) (q (w 0x14c003838906fa 0x234033812e800f 0x10e054804280a7 0x162033c20b01c1) (w 0x10e08280e50086 0x1c021810501b1 0x39403380588087 0x7ca033c0ad020a))) (q (q (w 0x1c0828137017e 0x2b4117813300ce 0x10e0038043066a 0x2841b4832506b5) (w 0x4cc0a34067816a 0x6140b8802680f7 0x414083812f03b2 0x25c1814027815a)) (q (w 0x9c086825b0103 0x2b408280b9045e 0x9c03d835a804f 0x1c1c4818d00ce) (w 0xcdc0c281ac804f 0x9c1c48007031a 0x2b402940278086 0x4141a6833502e2)))) (q (q (q (w 0x9e0218007004e 0x10e105807f00c9 0x10c087808104b9 0x16409780af0416) (w 0x10e003810501ca 0x14e0ec818d02f9 0x29412b809d005d 0x414083812f00a6)) (q (w 0x414021814100b6 0x414025402f800e 0x9c01783890116 0x5e403a4027800e) (w 0x52017c0af045e 0x4140a04015813a 0xf62025c26d020e 0x41407e80cf00be))) (q (q (w 0x3c401e405382f2 0xf607182d90212 0xf402fc08b0711 0x4e4082802d0416) (w 0xa1201ec107000e 0xce419e80ff02ae 0x194037813c80cb 0x91401e809d002a)) (q (w 0x5d40bc811f06ea 0x1c03983890272 0x5402f810c802b 0xb8c0298007020a) (w 0x754003818506ea 0x560138043000e 0x4e400a813b00d1 0x10c0138007020a)))))) (q (q (q (q (q (w 0x52c025808c802b 0x1c021801502de 0x3141b24015804e 0x5e419f803d823e) (w 0x1c013801502ea 0xefc017807c8087 0x2d41bc81430332 0x9c00a805906e2)) (q (w 0x2b4080402f800e 0x8941ee404b820a 0x17e08283c880a7 0x43402f809d0149) (w 0xcfc082805100a6 0xdc4021802f0096 0x560038027002a 0x9c00a816f029d))) (q (q (w 0x1e0588007020a 0xe2400ac34306c1 0x8dc1d88374804f 0x1c0c38169005f) (w 0x9e1a9838d004e 0x2f2021c02106c1 0x12e17783f3012e 0x9c1c4818b0255)) (q (w 0x732028c027032a 0x26c0f98097028a 0x1ac17783f1047e 0xd4400380270562) (w 0x3ec005402780a2 0xa641f1818f0017 0xc5a028c2310032 0x24c07481a304fa)))) (q (q (q (w 0x4c06e4053844e 0xec4029836d06ea 0x14e113809f01ce 0xab202fc2e707f5) (w 0x7b40098173001a 0xd84029805f06da 0x994113813101ce 0x4440438126801b)) (q (w 0xef41f08253013e 0x4e11382370136 0x39c00981690019 0xec4068400d8676) (w 0x14e0b980548027 0xe141b6817300a1 0xd8400982e707f6 0x4e132813102d2))) (q (q (w 0xdc02fc21f04a9 0x1960498037824e 0x73c1f0811101ce 0xdb2033c2370136) (w 0x2dc033838500a6 0x14e11b83ad0292 0xf84088823700c9 0xdba032c09b039e)) (q (w 0x30c0238177065a 0x4c029806506c2 0x3619d800d01ce 0xda2009c32101a1) (w 0x1441c240538386 0xe6c1d6805302e6 0x4c13183c10292 0x5a41b0828b0262))))) (q (q (q (q (w 0xb540fe805e8027 0x20c09882b50542 0xa04009809b046e 0xe24006833b0506) (w 0xe341be8027000e 0x841558032801b 0x4e1be800d000e 0x841b2806d0655)) (q (w 0xdc420083ca8067 0xd9406181690066 0xdf400680210026 0x48a006c02701ce) (w 0x36c16b820d038e 0xbbc11f83f3012e 0xac409881550316 0x12c1b540138706))) (q (q (w 0x3415883830026 0xfa009c007004e 0x44401b403380d6 0x8d40e681cf0122) (w 0x26c0c582ef06ea 0x4c158806b0066 0x9c0738007001a 0xce4010835a801b)) (q (w 0x9e08f800c8027 0xce1c681910019 0xba01bc09d05a5 0xcc003800d030a) (w 0x1bc08f4007804e 0x63401e400d830a 0x9e058833f0162 0x2ec07a82cd0215)))) (q (q (q (w 0x46c00480230006 0x23c105802d023a 0x4dc12d81d904c2 0x5e400b8005023e) (w 0x9a4013822f015a 0x1c40c083590266 0xcea002c0b1000e 0x6141ae4009801a)) (q (w 0x9e0c68360801b 0x8d408a40098012 0x76413482e105d6 0x9a405681790262) (w 0x1a017c007031a 0x5c01783b307de 0x260028009030a 0xbe19d802100f1))) (q (q (w 0x12400380010005 0xdd2000c0c302a6 0x5a4000803387be 0x1c19d802f06c2) (w 0xd84010837c8003 0x1419d8001030e 0x6a41b940018012 0x69c195402f86d6)) (q (w 0xbb41b5402f805e 0x61c017403d806a 0xf4010836102d2 0x2400080070676) (w 0xbe004837c8003 0xbc010803b06c1 0x600082990676 0xbe1b583fd000d))))))) (q (q (q (q (q (w 0xdcc017818706bd 0xbe003836b0352 0x2540c381a70399 0x894176403b82d2) (w 0xbc01d833b0026 0x1c004833b0002 0x28c1c44001800a 0xa2004c15500b6)) (q (w 0x79c00482930082 0x7c2004c00102e6 0xa6400c80550016 0x8bc09881730012) (w 0xff41b640098002 0x141ca800706c2 0xd3a000c0090002 0x41a94005830a))) (q (q (w 0x9c1c483430003 0xd840c3803306fa 0x1c19d83890686 0xcb408c40098002) (w 0x1c02380cb030e 0x40048389002a 0x240b480148013 0x38a000c0010712)) (q (w 0x80c1ba40098572 0x41d480068017 0x2003c1dd0003 0xa5c00040138242) (w 0x661358000802b 0x2013c1e30001 0x83c000402983c2 0xce0928000805f)))) (q (q (q (w 0x201dc0c70001 0x4b4000403d80ba 0x1060608000807f 0x2023c0630001) (w 0x56c000404980c2 0x14609a80008097 0x2029c0b30001 0xa3c07c4001819a)) (q (w 0xe201ac385006a 0x760198089003a 0xb609780370059 0xfa400a83b90031) (w 0xd941e2800c8033 0x614005400d823e 0x644006838d0017 0x6c07b8150801b))) (q (q (w 0x82c009802700a2 0xec01e83b905a6 0x341348007002a 0x6e1a9813307d2) (w 0x82c07a8023009d 0x5e41dc801f0096 0x5401e811f002e 0x4c09983e904d2)) (q (w 0x5e006801b06a6 0x2200dc0350675 0x6dc0da82f30416 0x261f482690332) (w 0x7e003801b002d 0x4a005c00b06c1 0xb940044023876e 0xdc40c2814706f2))))) (q (q (q (q (w 0x2c09980d70046 0x260068017003e 0xd2c0ae82ed06b5 0x340048117066e) (w 0x164079802c8017 0x41400a803d0416 0x60c002401587d2 0x2400a8335023e)) (q (w 0x6a002c00b001a 0xa002c005000e 0x7cc04b80530206 0x4141f4822f026e) (w 0x340028009015a 0x841bf4005831a 0xdf2004c00506c6 0x8841a8400b800a))) (q (q (w 0x4c0038009050e 0xcec00c8043000a 0x4414381668013 0x1c1bf800d8026) (w 0x1400c83510676 0x5601583788023 0x240658057014d 0x5c00d8352802f)) (q (w 0x5200bc0090002 0x32c0088057030e 0x460048195002e 0xe44008800d06b1) (w 0x240008195002e 0x641a940018676 0x3600383848013 0x56406980850049)))) (q (q (q (w 0x91c13a82790432 0x240068289001e 0xfa006c21f0026 0x8bc00e400f8082) (w 0x140bd8001001a 0xb241658260800b 0x12402381030156 0x4153800d045e)) (q (w 0x84c0018029000a 0x24073822f0066 0x16000800d000e 0x3241ae807706b5) (w 0x25c04c83f7075a 0x3bc0f983ed0062 0x37c11a80090016 0x1e009800d0472))) (q (w 0x8d41e880b7005d 0x141c68007019e 0xa002c00d0162 0x40028045001e) (w 0x24011836c8007 0x8003009a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2471214 : (runProg 5 (evenMask 217) (s2471214,get4 s2471214 0) p2471214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  intro h3 h22 h28 h30 h33 h56 h58 h59 h60 h64 h73 h94 h105 h107 h109 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u41 := (R u105 Z2064 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u67 := (R u33 Z3913 33)
  have u86 := (R u33 (R Z4003 u22 22) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u43 := (R (R u33 Z4087 33) u107 107)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471214 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2035 u38 38) u39 39) u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z713 7),Z2647,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u86 Z1050 86),(R u120 Z3292 120),(R u86 Z1050 86),(R u86 Z1050 86)⟩,⟨(R (R Z1469 u30 30) u157 157),Z4077,(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨(R u86 Z293 86),(R u43 Z2230 43),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z790,Z2753,Z790,Z790⟩,⟨Z1177,Z3545,Z1177,Z1177⟩,Z1557⟩,⟨⟨Z452,(R u106 Z2373 106),Z452,Z452⟩,⟨(R u86 Z897 86),(R u120 Z2837 120),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u57 Z1242 57),Z3960,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z1594⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z2487,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z958,(R u57 Z3106 57),Z958,Z958⟩,⟨(R (R Z1389 u89 89) u123 123),(R u33 Z4020 33),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,(R u106 Z1755 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z2054 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z736 71),(R u60 Z2656 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R u120 Z3304 120),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R u33 Z4091 33),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u60 Z2242 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z801,(R u86 Z2786 86),Z801,Z801⟩,⟨(R u120 (R u86 Z1212 86) 120),Z3756,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,Z1566⟩,⟨⟨(R u106 Z486 106),(R u43 Z2389 43),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z904,(R u120 Z2890 120),Z904,Z904⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3978,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z1603⟩,⟨⟨Z577,(R (R Z2588 u113 113) u122 122),Z577,Z577⟩,⟨Z971,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z971,Z971⟩,⟨(R (R Z1393 u89 89) u123 123),Z4034,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,(R (R (R Z1839 u34 34) u35 35) u164 164)⟩⟩,⟨⟨⟨Z161,(R u106 (R u105 Z2152 105) 106),Z161,Z161⟩,⟨Z761,(R u120 Z2674 120),Z761,Z761⟩,⟨(R u7 Z1137 7),Z3353,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z4112,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩⟩,⟨⟨(R u7 Z340 7),(R u106 Z2264 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z840 65),(R u120 (R u86 Z2794 86) 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z3854,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,Z1582⟩,⟨⟨(R u43 Z503 43),Z2435,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z917,(R u120 Z2904 120),Z917,Z917⟩,⟨(R u94 Z1325 94),Z3984,(R u94 Z1325 94),(R u94 Z1325 94)⟩,(R u94 Z1636 94)⟩,⟨⟨Z595,(R Z2593 u122 122),Z595,Z595⟩,⟨Z1016,Z3211,Z1016,Z1016⟩,⟨Z1426,Z4048,Z1426,Z1426⟩,Z1870⟩⟩,⟨⟨⟨Z187,(R (R (R u43 (R (R Z2194 u35 35) u41 41) 43) u59 59) u171 171),Z187,Z187⟩,⟨Z772,(R u120 Z2692 120),Z772,Z772⟩,⟨(R u71 Z1167 71),Z3386,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1553⟩,⟨⟨(R u71 Z365 71),(R u106 Z2366 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z879,Z2806,Z879,Z879⟩,⟨(R u120 Z1226 120),Z3943,(R u120 Z1226 120),(R u120 Z1226 120)⟩,Z1586⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z2482,(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,⟨Z945,(R u120 Z2910 120),Z945,Z945⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3997,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,Z1657⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,⟨Z1020,(R (R Z3258 u123 123) u125 125),Z1020,Z1020⟩,⟨Z1437,Z4063,Z1437,Z1437⟩,(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u120 Z2049 120),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨(R u7 Z722 7),(R u60 Z2649 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u86 Z1056 86),(R u120 Z3298 120),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R (R Z1470 u30 30) u157 157),Z4078,(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨(R Z295 u69 69),(R u60 (R u43 Z2231 43) 60),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z791,(R u120 Z2780 120),Z791,Z791⟩,⟨Z1182,Z3610,Z1182,Z1182⟩,Z1558⟩,⟨⟨(R u106 Z479 106),(R u106 Z2374 106),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u86 Z901 86),(R u120 Z2841 120),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u57 Z1248 57),Z3964,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z1597⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z2554,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨(R Z964 u67 67),(R u57 Z3112 57),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z1390 u89 89) u123 123),Z4022,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,(R u106 Z1758 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z2057 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z740 71),(R u60 Z2661 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u86 Z1125 86),(R u120 Z3305 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R u33 Z4093 33),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩⟩,⟨⟨(R u71 Z330 71),(R u60 Z2243 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z802,(R u86 Z2788 86),Z802,Z802⟩,⟨Z1213,Z3823,Z1213,Z1213⟩,Z1579⟩,⟨⟨(R Z487 u73 73),Z2418,(R Z487 u73 73),(R Z487 u73 73)⟩,⟨(R u86 Z907 86),(R u120 Z2891 120),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3981,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨Z579,(R (R Z2589 u113 113) u122 122),Z579,Z579⟩,⟨Z973,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z973,Z973⟩,⟨Z1422,Z4035,Z1422,Z1422⟩,(R (R (R Z1840 u34 34) u35 35) u164 164)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R u106 Z2169 106) u122 122),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z768,(R u120 Z2680 120),Z768,Z768⟩,⟨(R u7 Z1139 7),Z3357,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z4113,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩⟩,⟨⟨(R u7 Z341 7),Z2267,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z849 65),(R u120 (R u86 Z2795 86) 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 (R u86 Z1223 86) 120),Z3866,(R u120 (R u86 Z1223 86) 120),(R u120 (R u86 Z1223 86) 120)⟩,Z1583⟩,⟨⟨(R u43 Z512 43),(R (R Z2458 u64 64) u176 176),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z924,(R u120 Z2907 120),Z924,Z924⟩,⟨(R (R Z1338 u89 89) u122 122),(R u33 Z3985 33),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z1641⟩,⟨⟨Z596,Z2594,Z596,Z596⟩,⟨Z1017,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1017,Z1017⟩,⟨Z1428,Z4050,Z1428,Z1428⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z2223,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z774,(R Z2697 u124 124),Z774,Z774⟩,⟨(R u71 Z1169 71),Z3388,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z1554⟩,⟨⟨(R u71 Z366 71),(R u106 Z2367 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u86 Z891 86),(R (R (R Z2830 u39 39) u53 53) u56 56),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u120 Z1227 120),(R u33 Z3946 33),(R u120 Z1227 120),(R u120 Z1227 120)⟩,Z1588⟩,⟨⟨Z546,Z2484,Z546,Z546⟩,⟨Z948,(R u120 Z2911 120),Z948,Z948⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z4017,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,(R u106 Z1749 106)⟩,⟨⟨Z652,(R (R Z2641 u113 113) u123 123),Z652,Z652⟩,⟨Z1021,(R (R Z3259 u123 123) u125 125),Z1021,Z1021⟩,⟨(R Z1442 u124 124),Z4064,(R Z1442 u124 124),(R Z1442 u124 124)⟩,Z1957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u120 Z2051 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z723 7),Z2650,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u86 Z1058 86),(R u120 Z3299 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R u33 Z4079 33),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u60 (R u43 Z2233 43) 60),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z794,(R u120 Z2781 120),Z794,Z794⟩,⟨Z1199,Z3689,Z1199,Z1199⟩,Z1559⟩,⟨⟨(R u106 Z481 106),Z2382,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u86 Z902 86),Z2843,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1288,Z3965,Z1288,Z1288⟩,Z1598⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R Z969 u67 67),(R u57 Z3118 57),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1391 u89 89) u123 123),Z4032,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,(R Z1761 u97 97)⟩⟩,⟨⟨⟨Z141,(R Z2059 u103 103),Z141,Z141⟩,⟨(R u71 Z748 71),(R u60 Z2662 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1132 7),(R u120 Z3310 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R u33 Z4099 33),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u106 Z2260 106),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z803,(R u120 Z2791 120),Z803,Z803⟩,⟨(R u120 Z1215 120),Z3824,(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z1580⟩,⟨⟨Z493,(R (R (R Z2430 u103 103) u107 107) u109 109),Z493,Z493⟩,⟨(R u86 Z908 86),(R u120 Z2897 120),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z3982,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨Z581,(R (R Z2591 u113 113) u122 122),Z581,Z581⟩,⟨Z1000,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1000,Z1000⟩,⟨Z1423,(R u33 Z4036 33),Z1423,Z1423⟩,(R (R (R Z1842 u34 34) u35 35) u164 164)⟩⟩,⟨⟨⟨Z181,(R (R (R u43 (R (R Z2191 u35 35) u41 41) 43) u59 59) u171 171),Z181,Z181⟩,⟨Z770,(R u120 Z2685 120),Z770,Z770⟩,⟨(R u7 Z1148 7),Z3382,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u94 (R u86 Z1544 86) 94)⟩,⟨⟨(R u7 Z342 7),Z2329,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z859 u89 89) u113 113),(R u86 Z2798 86),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z3940,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,Z1584⟩,⟨⟨Z525,(R (R Z2461 u64 64) u176 176),Z525,Z525⟩,⟨Z926,(R u120 Z2908 120),Z926,Z926⟩,⟨Z1341,Z3987,Z1341,Z1341⟩,(R u94 Z1644 94)⟩,⟨⟨Z597,(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),Z597,Z597⟩,⟨Z1018,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1018,Z1018⟩,⟨Z1431,(R u33 Z4051 33),Z1431,Z1431⟩,(R u101 Z1934 101)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u43 Z2228 43),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z777,(R u101 Z2729 101),Z777,Z777⟩,⟨(R u71 Z1172 71),Z3390,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z1555⟩,⟨⟨Z386,(R u106 Z2368 106),Z386,Z386⟩,⟨Z892,(R u120 Z2833 120),Z892,Z892⟩,⟨(R u120 Z1228 120),Z3948,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z1589⟩,⟨⟨Z547,Z2485,Z547,Z547⟩,⟨Z952,(R u57 Z2925 57),Z952,Z952⟩,⟨Z1384,Z4018,Z1384,Z1384⟩,Z1750⟩,⟨⟨Z700,(R (R Z2644 u113 113) u123 123),Z700,Z700⟩,⟨Z1022,(R (R Z3260 u123 123) u125 125),Z1022,Z1022⟩,⟨(R Z1444 u124 124),(R u33 Z4065 33),(R Z1444 u124 124),(R Z1444 u124 124)⟩,Z2011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R u120 Z2053 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z725 7),(R u60 Z2655 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1075 u69 69),Z3300,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R u33 Z4089 33),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩⟩,⟨⟨(R u71 Z320 71),(R u60 Z2240 60),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z797,(R u120 (R u86 Z2783 86) 120),Z797,Z797⟩,⟨(R (R Z1205 u22 22) u56 56),Z3694,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,Z1560⟩,⟨⟨(R u106 Z482 106),(R u43 Z2388 43),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u86 Z903 86),(R Z2858 u103 103),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1296,(R u33 Z3966 33),Z1296,Z1296⟩,Z1600⟩,⟨⟨Z574,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z574,Z574⟩,⟨Z970,Z3166,Z970,Z970⟩,⟨(R Z1392 u123 123),Z4033,(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107)⟩⟩,⟨⟨⟨Z160,(R u106 (R u105 Z2148 105) 106),Z160,Z160⟩,⟨(R u71 Z751 71),(R u60 Z2667 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1135 7),Z3328,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R u33 Z4101 33),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩⟩,⟨⟨Z334,(R u106 Z2262 106),Z334,Z334⟩,⟨Z804,(R u120 (R u86 Z2792 86) 120),Z804,Z804⟩,⟨(R u120 Z1217 120),Z3825,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z1581⟩,⟨⟨(R u43 Z500 43),(R (R (R Z2434 u103 103) u107 107) u109 109),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u86 Z909 86),(R u120 Z2902 120),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3983,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨Z593,(R (R Z2592 u113 113) u122 122),Z593,Z593⟩,⟨Z1009,(R (R Z3205 u122 122) u125 125),Z1009,Z1009⟩,⟨Z1425,Z4038,Z1425,Z1425⟩,(R (R Z1843 u35 35) u164 164)⟩⟩,⟨⟨⟨Z184,(R (R (R u43 (R Z2193 u41 41) 43) u59 59) u171 171),Z184,Z184⟩,⟨Z771,(R u120 Z2686 120),Z771,Z771⟩,⟨(R u7 Z1149 7),Z3385,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u94 (R u86 Z1546 86) 94)⟩,⟨⟨(R u7 Z344 7),Z2345,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z864,(R u86 Z2799 86),Z864,Z864⟩,⟨Z1225,Z3942,Z1225,Z1225⟩,Z1585⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),Z2470,(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨(R (R Z938 u3 3) u17 17),(R u120 Z2909 120),(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,⟨Z1358,Z3993,Z1358,Z1358⟩,(R u94 Z1647 94)⟩,⟨⟨Z598,(R (R (R Z2616 u49 49) u59 59) u179 179),Z598,Z598⟩,⟨Z1019,Z3257,Z1019,Z1019⟩,⟨Z1434,Z4053,Z1434,Z1434⟩,(R u101 Z1938 101)⟩⟩,⟨⟨⟨(R u86 Z285 86),(R u60 (R u43 Z2229 43) 60),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z778,(R (R Z2748 u113 113) u125 125),Z778,Z778⟩,⟨(R u71 Z1174 71),Z3505,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z1556⟩,⟨⟨Z440,(R u106 Z2372 106),Z440,Z440⟩,⟨(R u86 Z895 86),(R u120 Z2834 120),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u57 Z1239 57),Z3958,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z1592⟩,⟨⟨Z548,Z2486,Z548,Z548⟩,⟨Z954,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z954,Z954⟩,⟨(R Z1388 u89 89),Z4019,(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u106 Z1752 106)⟩,⟨⟨(R u7 Z707 7),(R (R Z2646 u113 113) u123 123),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1023,(R Z3262 u123 123),Z1023,Z1023⟩,⟨Z1447,Z4067,Z1447,Z1447⟩,Z2029⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471214 ok2471214)
