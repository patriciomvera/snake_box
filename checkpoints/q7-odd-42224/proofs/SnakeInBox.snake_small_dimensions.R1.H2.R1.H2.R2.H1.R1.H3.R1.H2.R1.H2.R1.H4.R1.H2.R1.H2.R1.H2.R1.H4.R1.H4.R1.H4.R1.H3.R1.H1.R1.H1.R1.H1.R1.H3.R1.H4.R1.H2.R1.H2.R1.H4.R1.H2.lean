import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2418798 : Store4 := (node (node (node (node (node (lf 286739) (lf 7449600047) (lf 121510733455517) (lf 85772107743256)) (node (lf 14027202705) (lf 104466155389082) (lf 8781695141208057757862) (lf 14227767363)) (node (lf 119857371906203) (lf 468418346611146760) (lf 60480387940400) (lf 119857371906203)) (node (lf 6778363941) (lf 102157552558725185994768402) (lf 3211553) (lf 6778363941))) (node (node (lf 581639) (lf 1450157) (lf 105785658223678075989245982) (lf 102265050841116)) (node (lf 5704491029) (lf 12819325111) (lf 15638257893) (lf 14227767375)) (node (lf 990879889489084564) (lf 1925325) (lf 135255098540210) (lf 990879889489084564)) (node (lf 126456052433063) (lf 990910679573217476) (lf 3211583) (lf 126456052433063))) (node (node (lf 10537279629) (lf 417813) (lf 7181492323) (lf 13892943916)) (node (lf 84023517546408279781031942) (lf 46734412161093) (lf 7315742821) (lf 125358553464916)) (node (lf 12819112095) (lf 15906513101) (lf 69827176415294) (lf 12819112095)) (node (lf 25841543503907) (lf 9076798002144061571222) (lf 3277139) (lf 25841543503907))) (node (node (lf 1695919) (lf 1107989974220161190) (lf 130307766132933) (lf 126456051843126)) (node (lf 119307817394327) (lf 56630687899719) (lf 7449960495) (lf 15436021862)) (node (lf 10625473221738958618640) (lf 53331750395977) (lf 3244301) (lf 10625473221738958618640)) (node (lf 7315234853) (lf 14967087323) (lf 3187075) (lf 7315234853)))) (node (node (node (lf 1351817) (lf 16040452267) (lf 14832803997) (lf 10201096216)) (node (lf 1812127763) (lf 3959791645) (lf 1908841) (lf 15435874371)) (node (lf 51129505521691) (lf 128107668971721) (lf 1007699) (lf 51129505521691)) (node (lf 1876133) (lf 1744981) (lf 3227943) (lf 1876133))) (node (node (lf 1188989885118226438) (lf 1466419) (lf 53332690051105) (lf 13892812828)) (node (lf 14295441557) (lf 12819292319) (lf 1925227) (lf 786511)) (node (lf 2214846491) (lf 128657491869900) (lf 135805122822326) (lf 2214846491)) (node (lf 15637815463) (lf 990910679573102740) (lf 3195205) (lf 15637815463))) (node (node (lf 13758603405) (lf 34638307680279) (lf 15772459235) (lf 125355869110316)) (node (lf 118209782210711) (lf 11953868503918762827842) (lf 7315497005) (lf 14362083414)) (node (lf 14966579355) (lf 14832738445) (lf 3195139) (lf 14966579355)) (node (lf 102816082665643) (lf 119311441764553) (lf 3162463) (lf 102816082665643))) (node (node (lf 2214731789) (lf 9076653868811560468630) (lf 1062975421309026468) (lf 109963645616186)) (node (lf 972861642219094152) (lf 127008023060679) (lf 69826438324327) (lf 972861642219094152)) (node (lf 88521223381137) (lf 5436416017) (lf 3260687) (lf 88521223381137)) (node (lf 792728653582860428) (lf 14698569883) (lf 11543085063) (lf 792728653582860428)))) (node (node (node (lf 1613965) (lf 8781505959783715651750) (lf 53332690034775) (lf 117657945423896)) (node (lf 1677893651) (lf 34638576148511) (lf 8121032807) (lf 13893173320)) (node (lf 6241361941) (lf 8560262138234951729288) (lf 679987) (lf 6241361941)) (node (lf 56628540137507) (lf 50583239802900) (lf 3309867) (lf 56628540137507))) (node (node (lf 13490135177) (lf 417811) (lf 53332622934048) (lf 125354795368476)) (node (lf 17044108140563) (lf 1564833) (lf 4501501009324950700074) (lf 15435874383)) (node (lf 2080595991) (lf 7315529805) (lf 8255266875) (lf 2080595991)) (node (lf 15637815433) (lf 47834326425623) (lf 3342663) (lf 15637815433))) (node (node (lf 253959) (lf 252231819058266134) (lf 55531981545509) (lf 102266795671606)) (node (lf 1253401) (lf 125907840344261) (lf 15906726061) (lf 14362329174)) (node (lf 1318945) (lf 647239) (lf 3285391) (lf 1318945)) (node (lf 128655344107691) (lf 119311374647496) (lf 3318163) (lf 128655344107691))) (node (node (lf 5435957257) (lf 8120639513) (lf 61029808136231) (lf 117660227125306)) (node (lf 50031738707987) (lf 1646665) (lf 131407344681134) (lf 50031738707987)) (node (lf 725166411895472272) (lf 114912791199888) (lf 3211543) (lf 725166411895472272)) (node (lf 1062946280693858444) (lf 53332555816989) (lf 1695751) (lf 1062946280693858444)))) (node (node (node (lf 882795696851353736) (lf 1369121227842879504) (lf 69825498701855) (lf 10201530392)) (node (lf 5704425491) (lf 69823216672815) (lf 7047258185) (lf 125357748158536)) (node (lf 121506572230797) (lf 876621) (lf 2023603) (lf 121506572230797)) (node (lf 12282355879) (lf 121510599237843) (lf 3244349) (lf 12282355879))) (node (node (lf 13490069641) (lf 3959840803) (lf 1859683) (lf 100067101294636)) (node (lf 47832447000599) (lf 581699) (lf 16040943787) (lf 1032271)) (node (lf 6375858207) (lf 7315628109) (lf 69827243663423) (lf 6375858207)) (node (lf 127554490237064) (lf 47834259308566) (lf 3260747) (lf 127554490237064))) (node (node (lf 1433745) (lf 100617327796375) (lf 486445941139456036) (lf 116560447045686)) (node (lf 252219172996694024) (lf 15369576645) (lf 1067481769849749676) (lf 1032288)) (node (lf 18143888220177) (lf 1695943) (lf 3178761) (lf 18143888220177)) (node (lf 3288703013) (lf 6376104027) (lf 3285391) (lf 3288703013))) (node (node (lf 9731940489) (lf 4501284809600976371738) (lf 495453140528185382) (lf 12483231802)) (node (lf 10404369013426501148690) (lf 44535120437257) (lf 7449944145) (lf 10404369013426501148690)) (node (lf 3615787041520735256611) (lf 5704933395) (lf 3244315) (lf 3615787041520735256611)) (node (lf 7449485359) (lf 53332555702301) (lf 15301640199) (lf 7449485359))))) (node (node (node (node (lf 1161964990027153414) (lf 11879702695) (lf 14832853149) (lf 94568200896536)) (node (lf 7674638256168252833928) (lf 102816283967642) (lf 9076843046387410583718) (lf 14362001475)) (node (lf 119859250970779) (lf 119310502125765) (lf 60480119504944) (lf 119859250970779)) (node (lf 1315106069726666786) (lf 14430150867) (lf 3277089) (lf 1315106069726666786))) (node (node (lf 1122313) (lf 11879686289) (lf 122610245099679) (lf 10469531676)) (node (lf 10182981046451145187346) (lf 12819325103) (lf 15638257865) (lf 14228774996)) (node (lf 990879889489084556) (lf 1794255) (lf 16577781975) (lf 990879889489084556)) (node (lf 11879637157) (lf 990910679573217428) (lf 3277119) (lf 11879637157))) (node (node (lf 11611021453) (lf 303125) (lf 6913024035) (lf 116559775957036)) (node (lf 100615985504407) (lf 55530505183301) (lf 7315742765) (lf 126458065109076)) (node (lf 14966595743) (lf 14027432077) (lf 69826371108926) (lf 14966595743)) (node (lf 58827831877675) (lf 9076770979996205891734) (lf 3178845) (lf 58827831877675))) (node (node (lf 113261375897744) (lf 1107989974220161174) (lf 1062977070778040516) (lf 12214796342)) (node (lf 119307817394313) (lf 98530627489893313900199942) (lf 8523735143) (lf 15436071014)) (node (lf 10625756950164884652048) (lf 6510223437) (lf 3162383) (lf 10625756950164884652048)) (node (lf 3984712917445207425036) (lf 14832853203) (lf 3219847) (lf 3984712917445207425036)))) (node (node (node (lf 1613961) (lf 12819226791) (lf 14832738461) (lf 109961363914776)) (node (lf 5570224147) (lf 368669) (lf 7047274597) (lf 983107)) (node (lf 1946378261) (lf 128107668906121) (lf 1007667) (lf 1946378261)) (node (lf 15369347237) (lf 46734814781461) (lf 3309863) (lf 15369347237))) (node (node (lf 10268844169) (lf 450611) (lf 53332689952801) (lf 116558702215196)) (node (lf 14295474325) (lf 105015911309487) (lf 7449976939) (lf 1695840)) (node (lf 2214846487) (lf 1679437) (lf 8523833451) (lf 2214846487)) (node (lf 11879620745) (lf 1761367) (lf 3227973) (lf 11879620745))) (node (node (lf 112711552966797) (lf 34638307581975) (lf 15772475619) (lf 126455380754476)) (node (lf 100066162573463) (lf 11953940561512800755778) (lf 59930162339885) (lf 125358687682646)) (node (lf 14966579351) (lf 15906480269) (lf 3227907) (lf 14966579351)) (node (lf 129205167038635) (lf 119311441764505) (lf 3244383) (lf 129205167038635))) (node (node (lf 5435957261) (lf 3825655833) (lf 1062977070777794724) (lf 12482895930)) (node (lf 972865490711134344) (lf 117661570236615) (lf 69826438324271) (lf 972865490711134344)) (node (lf 10805813401) (lf 6510223377) (lf 3293455) (lf 10805813401)) (node (lf 1062946280693907620) (lf 999920078253867162) (lf 12214255623) (lf 1062946280693907620)))) (node (node (node (lf 1351829) (lf 1450033) (lf 69825498701915) (lf 10201333784)) (node (lf 46730922074131) (lf 69823216705591) (lf 7047274569) (lf 116561655005256)) (node (lf 3394345040695296950284) (lf 8560262142083443769480) (lf 67076786634802) (lf 3394345040695296950284)) (node (lf 56628540203047) (lf 46734747664404) (lf 3178801) (lf 56628540203047))) (node (node (lf 1646729) (lf 3959873587) (lf 436900847076114464) (lf 126454307012636)) (node (lf 30238247673875) (lf 1450145) (lf 16040960235) (lf 15436734566)) (node (lf 6375596059) (lf 6241755205) (lf 8255135803) (lf 6375596059)) (node (lf 96768164659336) (lf 52232641372183) (lf 3162443) (lf 96768164659336))) (node (node (lf 385055) (lf 279253966913847318) (lf 57731139018789) (lf 12214362166)) (node (lf 18143619751945) (lf 13758963909) (lf 15906676941) (lf 15301640288)) (node (lf 18144022470681) (lf 778319) (lf 3293443) (lf 18144022470681)) (node (lf 128655344124075) (lf 119311374549144) (lf 3228003) (lf 128655344124075))) (node (node (lf 3288604689) (lf 1531963) (lf 495453140528414790) (lf 12483035194)) (node (lf 10404224882845128286226) (lf 44535120453701) (lf 131407076245678) (lf 10404224882845128286226)) (node (lf 2617548835) (lf 1728595) (lf 3227927) (lf 2617548835)) (node (lf 1433647) (lf 51133398294557) (lf 14227767303) (lf 1433647)))) (node (node (node (lf 73735) (lf 11879702701) (lf 69825364451415) (lf 10201579544)) (node (lf 1946361877) (lf 69823216672799) (lf 66527500738633) (lf 126457259802696)) (node (lf 121506840682637) (lf 12175328519692063703106) (lf 1859795) (lf 121506840682637)) (node (lf 15503581351) (lf 119311307530389) (lf 3277117) (lf 15503581351))) (node (node (lf 13490135177) (lf 3959840787) (lf 6913040483) (lf 102266124582956)) (node (lf 47832446984211) (lf 680003) (lf 15772442795) (lf 1695870)) (node (lf 3468267126628559306774) (lf 6241755149) (lf 69826438225983) (lf 3468267126628559306774)) (node (lf 127555161342088) (lf 51682885550102) (lf 3342667) (lf 127555161342088))) (node (node (lf 1695889) (lf 105015642742935) (lf 468429893160960036) (lf 117659958689846)) (node (lf 252219172996677640) (lf 125908377247941) (lf 1957999) (lf 126459138850916)) (node (lf 53328528777241) (lf 1827023) (lf 3211529) (lf 53328528777241)) (node (lf 59926672416805) (lf 8255168603) (lf 3309935) (lf 59926672416805))) (node (node (lf 10805715085) (lf 102816351084699) (lf 128108608413863) (lf 12483280954)) (node (lf 102815008792731) (lf 468418346611163204) (lf 7449944113) (lf 102815008792731)) (node (lf 1351717) (lf 6107619411) (lf 3277083) (lf 1351717)) (node (lf 4228243499) (lf 12839366271999406604316) (lf 15435874311) (lf 4228243499))))) (node (node (node (node (lf 1155209) (lf 11745452199) (lf 14832804045) (lf 100065759117336)) (node (lf 1543675923) (lf 483373) (lf 9076870068535266164902) (lf 786499)) (node (lf 1286173) (lf 128107668906183) (lf 59380607877168) (lf 1286173)) (node (lf 1417381) (lf 14698586323) (lf 3178789) (lf 1417381))) (node (node (lf 40133852274697) (lf 11879686289) (lf 122610177917086) (lf 109961632350236)) (node (lf 10537345173) (lf 12819325087) (lf 15638241481) (lf 14362001487)) (node (lf 990878240020267148) (lf 1925327) (lf 16577781943) (lf 990878240020267148)) (node (lf 11208532105) (lf 972894631594852500) (lf 3350935) (lf 11208532105))) (node (node (lf 95118293082253) (lf 30789681315860) (lf 106993846205060452603936802) (lf 117659287601196)) (node (lf 118208171548823) (lf 55531042054213) (lf 7315693645) (lf 14228062292)) (node (lf 10671579287) (lf 15906480325) (lf 3162371) (lf 10671579287)) (node (lf 10994736874783114616866) (lf 9076798002144061472918) (lf 3195229) (lf 10994736874783114616866))) (node (node (lf 1187857) (lf 1107986125593821334) (lf 1062977070778040484) (lf 12214845494)) (node (lf 720660063086346376) (lf 98531217785703672605851654) (lf 7449927727) (lf 1032312)) (node (lf 10805829789) (lf 6510223433) (lf 3211535) (lf 10805829789)) (node (lf 97318390292621) (lf 14832853147) (lf 10200743943) (lf 97318390292621)))) (node (node (node (lf 1220749) (lf 16040452263) (lf 995415378645057692) (lf 13892780056)) (node (lf 3025491222364862709779) (lf 173726729863196) (lf 66527500755045) (lf 1032259)) (node (lf 2214830101) (lf 7969930299079227113608) (lf 811091) (lf 2214830101)) (node (lf 1368103) (lf 51132995510293) (lf 3326247) (lf 1368103))) (node (node (lf 1187977) (lf 483379) (lf 53332555735073) (lf 117658213859356)) (node (lf 116558702772373) (lf 860289795624386718) (lf 7449960547) (lf 15301640271)) (node (lf 4228128799) (lf 5436448837) (lf 8523833435) (lf 4228128799)) (node (lf 15637815461) (lf 52232641470535) (lf 3211591) (lf 15637815461))) (node (node (lf 253969) (lf 279253966913945638) (lf 128658297356515) (lf 11543707692)) (node (lf 117658348617879) (lf 11953940565911115702338) (lf 13429720636300764741676) (lf 126458199326806)) (node (lf 14966841503) (lf 1695823) (lf 3252619) (lf 14966841503)) (node (lf 129205167055019) (lf 119311441666201) (lf 3277151) (lf 129205167055019))) (node (node (lf 2214731785) (lf 8120639543) (lf 1892455) (lf 13893058618)) (node (lf 972865490711117960) (lf 126457663258823) (lf 110621361574202983892762670) (lf 972865490711117960)) (node (lf 10805813393) (lf 101553310987325458780586000) (lf 3326223) (lf 10805813393)) (node (lf 1062946280693907596) (lf 1810525) (lf 12482723847) (lf 1062946280693907596)))) (node (node (node (lf 1613973) (lf 3288719405) (lf 69825498701911) (lf 125354526933016)) (node (lf 1946329107) (lf 69823216705583) (lf 66527500755017) (lf 117661166649416)) (node (lf 88521223397525) (lf 8560262142083443753096) (lf 2023651) (lf 88521223397525)) (node (lf 10846928735012479320070) (lf 414377900465750036) (lf 3326257) (lf 10846928735012479320070))) (node (node (lf 10268844169) (lf 3691405347) (lf 53332622835744) (lf 10469965852)) (node (lf 47830433718291) (lf 12752126112) (lf 15906726115) (lf 983119)) (node (lf 4228112407) (lf 7315497029) (lf 1941725) (lf 4228112407)) (node (lf 127555161342116) (lf 51682885648454) (lf 3195211) (lf 127555161342116))) (node (node (lf 9961593105864873607174) (lf 105015642841255) (lf 59930162274341) (lf 109963377180726)) (node (lf 252219172996694036) (lf 125908377215173) (lf 15906676909) (lf 15435874400)) (node (lf 53328528793629) (lf 909391) (lf 3326211) (lf 53328528793629)) (node (lf 1417261) (lf 119311240331416) (lf 3178861) (lf 1417261))) (node (node (lf 5436088337) (lf 4228341787) (lf 495453140528414758) (lf 125356808634426)) (node (lf 10404368998033204142098) (lf 40136939708425) (lf 7449976937) (lf 10404368998033204142098)) (node (lf 2886000675) (lf 5839167571) (lf 3277079) (lf 2886000675)) (node (lf 3288719399) (lf 53332555767885) (lf 14362001415) (lf 3288719399)))) (node (node (node (lf 188423) (lf 11879702701) (lf 69825364418591) (lf 94568469331996)) (node (lf 46731190542357) (lf 11732412989545260630046) (lf 8121032777) (lf 13422755912)) (node (lf 121506572181645) (lf 1695949) (lf 1859763) (lf 121506572181645)) (node (lf 15503646887) (lf 121510330785989) (lf 3309885) (lf 15503646887))) (node (node (lf 1155085) (lf 12550856883) (lf 7181475939) (lf 11543273516)) (node (lf 47832447049751) (lf 811075) (lf 1071986469458690218) (lf 117661971955796)) (node (lf 10805829787) (lf 3984911095072614285324) (lf 69827176546398) (lf 10805829787)) (node (lf 127555161325704) (lf 9076798002144061571270) (lf 3178833) (lf 127555161325704))) (node (node (lf 1433759) (lf 135802505322647) (lf 486445941139210276) (lf 12214599734)) (node (lf 88520954929301) (lf 15369674949) (lf 7449960551) (lf 15301804132)) (node (lf 53328528777233) (lf 1958095) (lf 3227913) (lf 53328528777233)) (node (lf 7315267629) (lf 6376087579) (lf 3342703) (lf 7315267629))) (node (node (lf 11879456905) (lf 104466155454634) (lf 9076870068535266394310) (lf 13422362691)) (node (lf 120409073885339) (lf 468414498119122952) (lf 60480388137040) (lf 120409073885339)) (node (lf 3020202019) (lf 5839151123) (lf 3326235) (lf 3020202019)) (node (lf 4228243495) (lf 12839352759550854397980) (lf 983047) (lf 4228243495))))) (node (node (node (node (lf 1220745) (lf 12819226795) (lf 121510330736797) (lf 102264782405656)) (node (lf 1812111379) (lf 483357) (lf 9076870067985174806694) (lf 15301640259)) (node (lf 18143888236565) (lf 128107668906181) (lf 1007715) (lf 18143888236565)) (node (lf 15369347237) (lf 14698602707) (lf 3211559) (lf 15369347237))) (node (node (lf 1188963496839159814) (lf 1450129) (lf 53332690051153) (lf 10469629980)) (node (lf 117108525703317) (lf 12819292335) (lf 128108541542600) (lf 14362992726)) (node (lf 990879889489035404) (lf 1925339) (lf 16577650871) (lf 990879889489035404)) (node (lf 11879637129) (lf 990909030104334484) (lf 3178821) (lf 11879637129))) (node (node (lf 11611119757) (lf 1499191) (lf 15504023779) (lf 11543511084)) (node (lf 118209782161559) (lf 55531042086981) (lf 7315693613) (lf 14228111444)) (node (lf 12819095707) (lf 15906611405) (lf 3187075) (lf 12819095707)) (node (lf 10994736881380318601250) (lf 9076798001593970114710) (lf 3277149) (lf 10994736881380318601250))) (node (node (lf 1140957193) (lf 1107989974220062870) (lf 1044961022799544484) (lf 12482797626)) (node (lf 972865490711134356) (lf 98531217821735768159698950) (lf 8523735087) (lf 972865490711134356)) (node (lf 10805829785) (lf 53331750363153) (lf 3244303) (lf 10805829785)) (node (lf 130303739125901) (lf 14967070875) (lf 10469212167) (lf 130303739125901)))) (node (node (node (lf 1351821) (lf 16040583343) (lf 1826911) (lf 116558433779736)) (node (lf 1220629) (lf 1564735) (lf 57731273498697) (lf 13422420040)) (node (lf 6241394717) (lf 8560226109437932765320) (lf 811059) (lf 6241394717)) (node (lf 30239724199971) (lf 50583239802948) (lf 3244331) (lf 30239724199971))) (node (node (lf 1253513) (lf 417827) (lf 53332622934096) (lf 10469769244)) (node (lf 1237015) (lf 1564849) (lf 8255299691) (lf 15302516836)) (node (lf 6375612447) (lf 6241787981) (lf 8523833403) (lf 6375612447)) (node (lf 15637717129) (lf 52232641470487) (lf 3227975) (lf 15637717129))) (node (node (lf 385041) (lf 279253966913945622) (lf 1876069) (lf 11543756844)) (node (lf 117659959279767) (lf 117111747322053) (lf 15906726117) (lf 14362280022)) (node (lf 8191210140627843104918) (lf 663631) (lf 3260675) (lf 8191210140627843104918)) (node (lf 128654538801323) (lf 119311307448473) (lf 3293535) (lf 128654538801323))) (node (node (lf 3288473609) (lf 66524279136281) (lf 61029808365639) (lf 116560715481146)) (node (lf 1269787) (lf 126458200178887) (lf 131407344877774) (lf 1269787)) (node (lf 10805780625) (lf 114912791199944) (lf 3178773) (lf 10805780625)) (node (lf 1062944631225090188) (lf 53332555817045) (lf 13422362631) (lf 1062944631225090188)))) (node (node (node (lf 1613989) (lf 3288702993) (lf 53332690001951) (lf 126454038577176)) (node (lf 46731190509587) (lf 69823216705567) (lf 8121032805) (lf 13422559304)) (node (lf 88521223397517) (lf 745549) (lf 2023635) (lf 88521223397517)) (node (lf 10847144907794593103878) (lf 50583239688212) (lf 3195197) (lf 10847144907794593103878))) (node (node (lf 110511187435657) (lf 3691405331) (lf 53332488618016) (lf 10470015004)) (node (lf 30238650343447) (lf 565315) (lf 15906726059) (lf 1695864)) (node (lf 6375596055) (lf 5167947789) (lf 1933532) (lf 6375596055)) (node (lf 1044931881714614408) (lf 51682885648406) (lf 3244363) (lf 1044931881714614408))) (node (node (lf 1302673) (lf 105015642841239) (lf 486445941139456068) (lf 13893025846)) (node (lf 252215324504653832) (lf 14295834821) (lf 15906480301) (lf 983136)) (node (lf 53328528793625) (lf 1712335) (lf 3350935) (lf 53328528793625)) (node (lf 3020251173) (lf 1794139) (lf 3211631) (lf 3020251173))) (node (node (lf 5436219409) (lf 8254873627) (lf 468430992672604198) (lf 126456320278586)) (node (lf 10404369013426501156891) (lf 57729796874311) (lf 7449976913) (lf 10404369013426501156891)) (node (lf 6644097059) (lf 6107603027) (lf 3195163) (lf 6644097059)) (node (lf 4228259887) (lf 53332555767837) (lf 786439) (lf 4228259887)))) (node (node (node (lf 319495) (lf 1450159) (lf 105784551419033653416149022) (lf 100066027552796)) (node (lf 5704458261) (lf 11732696719070832476190) (lf 128108608659657) (lf 13422805064)) (node (lf 720662262378037388) (lf 1794253) (lf 1728691) (lf 720662262378037388)) (node (lf 127005875364007) (lf 121510599237781) (lf 3326269) (lf 127005875364007))) (node (node (lf 1207006483456327693) (lf 417829) (lf 6778806307) (lf 109962706092076)) (node (lf 84023517438318590189256710) (lf 1613893) (lf 1941613) (lf 14227865684)) (node (lf 10805829783) (lf 14832771277) (lf 69827176546366) (lf 10805829783)) (node (lf 1400875) (lf 8191327264458147414166) (lf 3227987) (lf 1400875))) (node (node (lf 1695903) (lf 855784546461073558) (lf 130307497681093) (lf 125356540198966)) (node (lf 88520954929289) (lf 1630279) (lf 8523735147) (lf 15301853284)) (node (lf 53328528744465) (lf 1712209) (lf 3178765) (lf 53328528744465)) (node (lf 3020201997) (lf 4501428942933745877018) (lf 3252619) (lf 3020201997))) (node (node (lf 14026940553) (lf 104466155454618) (lf 9076870068535266394278) (lf 1695811)) (node (lf 120409073901723) (lf 468418346611163144) (lf 60480388137008) (lf 120409073901723)) (node (lf 6778298403) (lf 6107586579) (lf 3178785) (lf 6778298403)) (node (lf 7449468967) (lf 14832853205) (lf 1032199) (lf 7449468967))))))
set_option maxRecDepth 524288 in
private def p2418798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd6417742eb86b20baa176c35905d90b9e1a882e685cb0d4417242e386a20b8a173c2b905cd0b9615c82e485c70ae4171459f8b4a167a2cac5a50b2916362d2858c8afb16942be40558ba20152001c5d1000517062e885ce8a9f17642a744458bbe11121c0c5df070116262ef85888ae7177c2b945af8bbe16ba2dac5e30b6915262f185488b7f178c2e245a98bc616a22cbc5e30b2d158e2f085628ad717842e444458ba611121c0c5bf0701159e2e0838080ab15ac02a45638ac601522a9c56700a9000e2a980028a9f153c00147c985821f2237cc01d0df11fd604f87f48f8f0af43e344ab86ba12aa103c05f040d1c0600d87008fab0e143ea45b3879e16ca0f7c4d103dd1d8e24687628e8f08f43a3475184661d420cac01f0329065e00f819687030aec1c04445857a1112165c2b7059513b61aa84ec88430d4c210441f86a6107a166c2b705990b2615b82c88053006c01440278036009a173c02105cd0b9601082e485c70084171436d869e0db2060c01d018102fe00e80be86e30d5c1b8436f86ae0dba421c205034110961ad842489df0d7427744f186ba13c2279c35d09e512e610484b882930d6c0a4484189c61d5241fc52305d211f241ec37501720eda3e5c2e90f9515a62b480548ec3000c3b085708b47168c14e473789421cda41dc51508d120e622384648b0b066c10845498a92000a2a2c02d0365060e00181830a8a17842c2483788b2143c122454b81ea000c2a58578906b103c1de48338a4e03241314831868e0d240f6482f830a06ca416c66d00c520ae04f87be90530294413c02f01c9209601a80e4883b040413f441b883a106c387482387160e3a2bfc57f00a9208602a81610aff158c2f0857e878b138c33b43bf877e145c1e2429f853e168e2d180548ad317642b4481f87ca09fa40ec6730cf61054338481b84da09c43024819830a06f21c5c50d0716116a40bc0c7078120560cc8260902702bc07248118922127434d480f851e136c29f43e387c60f841de480d818e0f3401d80ea90170aa415380628e47089c3914809818e03aa403c0350105201605087ae900708f413f480183520ad23ffc37507711ff600581b28ff70d94282456f806615ba3fcc0af081e0f0225cc4b9039d1fde0c484648feb0b1424e871a8fe700e40dd47f186f610441da47ef8bc2151400145ab8bbe16aa3f6c1f509fd1fae04f80a102c11fa601d81ba8fcf02cc06b455d8bbe15723f2c3c3078a0e1c21247e388121f861d383a90b770e0c1e9431b8b760c6a3efc3ed0fbb12fc29b47db845609423ecc3c90e811f5e1c183c907451f561ff83ea8fa70d9c17f47d18a36121a3e7c271013e036a3e6c2c507251f2e01d83108f93124c3e3847708e6064426e86f48f8f110422186f48f8b14241c846f9816e02cc37c47c3845609123d4c2c50f511f061b283008f7f091428883908f7b02e412747bb85c211da3dcc225043a018a379c2190de601523dbc15b086d15962b280548f6b10ec23947b389ae1e223d8c19d04c11ebe1ba83908f5b0d9421b45b78b6e0c6a3d5c375071d1ea621d84568f4f10a406a47a5858a126422e47a381421e7a38dc71b08b51e8616287208f3f0fdc3cec2c5072d1e6e15f83968f33023c0bd82448f2f027c1c94795850e19ea3c9c0c704c51e4614386368f1f084c15a478d81be06ca3c5c2850c9d16e611081f08aa30c6c2a885b88f13012c0f84787840a074a3c2c14502051e0e16c846683df072c0f74781831206e400584668eff0d9417f477d818e09923bdc4470a460ba424f84828ef312840da4777803a007c128477187fe1dc23bac23d054209fa3b9c3e50201168e2b485d90b4515be0c481b88147000c05185450bc215ba3b8c385074d1dbe22382d5093e119a3b6c18905ba119a3b5c0c300c51da622484628ecf02a41d245b380620b5c18845478a8e16cc18d476589c610542a14763887611623b0c5e30a911d7e1b585048ebb0bbc25182ea895712cc278820f041209f21f3c4ab095a115a0a4c14907ce10923adc375076d1d6617e807105f51d5e0c6819d0dc21d5621d84748ea7142c2a047518526093a3a3c1c90e8d1d3e10f82b50417082c0dd474d85aa118a3a5c4e309f91d2617483c68b6b16d418d4747855609f23a2c651050a18e23a1c0a70e8310241c183a28e570a8c395473f882a1502103c13d04fe0a0c0a0820684eb09d4079473d8542098a103c20700c51cee22384628e7313542324737888e119a39ac19d03711cce174852307851cc6115826d04891cbe21d848d08b51cb614782b48e570a94031472783321c9c15387298a32099a393c2a704bd1c9610f819903751c8e10f80628e430dd41c9471f85d2120a38ec5710aef178c2bb471b8a1a0e4a38cc3f7072d1c5e1e786c48e2b0f34367471385261502388c4e509ba1c3e02a831b0aca178c2da470d87060f0a385c447094211fa384c14501951c1e20a84308e0b102429b470387060ef2380c0550052158c2f085588dff11d428782508dfb01140f8456d8b62155e02a85570ad91bee15f83928df3000c02a85490bc615922a6c0030a9715342a546f7858e1bd6001831b0a96177c2db45558006155c2aa46f38ac617842c946f18326139423a46ef876e144412746ed86c60fe421b46eb85aa0e82374c49709221b6a373c4970cbd) (ReplayFast.packedGroup 6 0x19ac178803b12da05ec398810d0dda042a4b6c1eb036606f425188428aeb08ac33c826d01a20a2c31d82210ce602841fb87190f5e1cc4162817b02fe19a41c8803b0a120de40d9818d0ae925ae145863b12da25c44b589118cda0e14488853692e319cc1e583cf103a19a44b7c365085d25b6145863b0cda043c29b84d709a20ca41c2893312d702a41d149338ce60f2c1e7881d1265237621e88dc84cf089c10f880b00c6030c133470d818e149c1e5870c87bf0434088843684830fc4209842e833f14940cf410b811e0254085824112d6141c286843f0bb215341ef85b692d7116c15f82c9074a169c1b985470a5a144a4b4c7ef0b4e0b224b2c0ed027e03a22dec1f7086e10c403b81390aa513860fc81f508e90fce0bf854c86db02843d040f982da03e2084c6790212124433b4109821219e424b8675088e2592084c679092e062433a40f982ca018a033c09d04de1cc40bf822b092e1fd408487ef0a9e15642de857b07e60e441cb8377058e1154033815b02b2054c1b684e109f9019e06d80d5005202dc03380f902250fce04e810f07e6036c45f802912cf01bc0388504821309bc04e8379016621541c8810901a9259633c8489093a119c16c866892c701c4036843492c3137c280495f8376002600481b492bb02e417087fe92b702bc42249598906255e0c685c492ab145c1d24953810a15224a8c1510569253e0ce8676929b139c26f870e9297001c00981b89293002c00b81b8928f0d94249874a928b061402381f103d212dc0e94943831a11e24a0c2c105f524fe24982e105fd24f624584e30f692106245884091fb0afc22b47f5893a0b143fa817f0f2e14341bb88fc92770f0c1de814b019524e642d850708e524de130828f0a8524d60c087a48abf158c2af803e926719a4498c3650869249e2958926925f0dd41da492d837606f40c6819d030e24b433b488189822202496c7550ce924ae1c183a09253138c42d85430a56215a493c52d0e1d249616182fa9247143423949218896148248fc0a9074a002c074491d87fe0e8a48dc52d0a791d9e16b8766909f0dac427491985be0eea48bc4c709fd245628488f08f3f02743cf491380060a32488c4d709a20ca2487c6f10df12436336890187fe2402485c15b01a9242626784d30651241e2238482920b02bc20788449207147c1d14901880a0ca22bac88b0eee0944126854f026a15d405f48ff840a073a39ec23d0e7923f645f845691f70b8c2d785b691f3130437a48f7874223d600a83a28ed7142c29f419f90160984131819f0ed50df61bd837d0de908d611a82370a9123ce16485a90ab523c620a853c90df0ed4437853c91df0e5c43c82c10e1d23b622b850d071d23ae04f839091d312b428947118a0a13fc1b583630e21239e149886891cb1a5c17486c891c70de41c945d3825604dc21842398472174a11dc23b11c30de428948df887a115a460c233016e230246ec5b7087e153246dc5e70c461c3a37ec6fd0569236611988d491af0a4c29f48d5852609e2275c4eb0a7d234e26f853e91a30d3c1a9842e919f0aec15b838e919b1ddc2f548cb869e0d5427e48c9888e127c23248c782be231601280da8e93148c3a448c389ba11ca37ec6fd101514ce28485310a66228418d48c18522093a442c87b110a13142da40b1812602c406a48bf898a130422a831b0aaa0de40498392917b1a8c19448bb831a11d245cc29b0532159245bc157116b04d406a41c78a9a163c0e348b382ba10da430c50510c20dac2b24895912a0e44458c8a107f513862a4854d0aca13842db48af911608cc32948ad87de10c22cec34f06aa140a001c0030b3922ae18d85470aaa169c454c2390ba60b2a453c34f06a610d2452c335072d228e1b183f5085d22861c8833307250fee2a885c707f5107e44a85630ad2170c2e6841f06ea1c841c8833307f5227e2a48586913b043c1c8489b912a107a44cc2bb056e0e4a44bc4d50a6d22561bb83d90721224e1bb83ef1123104c1ef40c18ec2030214bc52f026e0a5a447c5630aca169c2a4837907220e4c19982ca8aff04b4097854082c715fc0b1488d86aa0d4c29e488b85760af4289488989be14f2443c52f08320a5a430c50509fe0d8c43042958a5e0a54273853e910b21ec22e82c70b69220e26d847e910313142db487f8a3e0f1a43ec4e30a7921ee260843d08b121e61bb83ef072121de26f84c109fd0a5e14b854090eb0b4424f846290e7133c29b4871803a006c06b486f85be136c23e486d8cae0ca2435c09d07ee0e42434c52f0e7d219e297885a90cb11f4241820d09e1218e1f783f506350d861b3836110ad218626f85b490bf111c2828503097e136c231847d057e217616f82fa90b7138c29f48598aa616bc172414d828e05341f548578826106438747d18fa20f1a42ac37901660232429c3790721214626387a4909f0d8c387484d881e0b7c1df4591800616440e2471d811203d438e80be8a970f742a5456d86a215b4173484b828a033a424c2a1108f088415a4845877e0f0429182ec8ebb03f43ba45e3845e08c42a645e1868e0d141d345d1805a020a10ec21d044a17422efc51904fd17662098415063615442b385550ba710fc28945d18e56018c07d82808b9f147c1d345c98456093a2e2c22b049912062408515090916961ac875c85df)) (q (ReplayFast.packedGroup 6 0xe0c36747258546073c141425989260b8412c43b980ea01cc280425992460ee2004c94b04e21adc39286dd04b219e4150823d120e149c0048833131a0aac3708063031226644a484890d3a25b413f87730a6d25b61b289b0920f252c13887250dba241c4d982ef0312271212cc27112961c9436e852f04b226ec48389b312d92716252892d137b129416c8991130a11aa483c6cf0d3a0bac48686e1033a149448349bb84b214bc138894b0e4a1b74293800912db21f437049498d6e129449689a50a3a1e0a496c22712d90966138894b0e4a1b7412c8187060b0a143264259929609c439286dd12d6105436780091292066420786b7125a269428e851f134e09641e082ed06060c14233492d929609c439286dd12d6105436780091292063437084e3044e00b40de8489125a10e423a492d929609c44b587250dba089c004802d037a129434e836509121b8449682dd08d226c625f874a925b252c13887250dba25ac20a86cf01a200244a4840f044e00b40de84a5125a1b141ea83bd06e60e1c4848469057e1e5a4a4c273129126ae26a81f092931adc0c485451016097c064826100c614744a489aa8a8b089c2a249ab8312087c15382110366002c23484b709aa07424a4c18909e613bc10f84b30366002c2344009833a111c250800908fe06242788949096611aa392c2710e4a0bc44d8840f082a25ac36789ab033a270433c82850c9a08844b584150d9e0bc420789ab033a26f4064896b09320d9435b81850eae06cc405806300460014130851d139a27224d5c44f0d6e1b8417684a713360024326822112be269c4d549b193621c94178844f04e21adc06889c50c9a08844e386790a5e21f4370819d1376034422782f1138e19e4297887d0dc214940ce82210932098428e81850366008c4e549cd841207a24e5c52f10fa1b841b2853d09b6272624382df05fd271e11086b7054208f415a813f0eea1d1c4ad80630a4e2654130819d094d2716138899b13871b840ce8525050a19e44e0c2a1047a09824d8c271136219344cd86e10a4a1cf44dfc2850cf126c64d889bd84421adc12f89bb90161d5e0c285448e4b09c4068869d0e4a26cc37084e309161d5a4dcc2870c691d5e3ab853d0a8614bc1478679136f097c11e877504c226d6293895a93671adc0ce84a30e3e1b3c4d9880b0072089c0dd49b38a4a098428e823d08fe19e426d898f8a5e23c238fc4a30a4a067438f47258d3a1adc20a896b0d9e26c44c7864d13361b84251871f85d21c7c2418227043e1c924d8c18d033a2104370498f844200cc417471f833a128c4c7871e91f7105420988fa8adf12942b7498f8a3a14540ce84a3131d26be16a8769894a1da2480c2dd08d214dc2248900920f128448349ad897e13f237dc4390a1a1bec233457582fe15d24d5c995134926a602181f0934f147c12c83c68e4b14744d240098e4a066410f8008934b202c41980629347111c3c042ab847a0664155826093430fb429b499f882a24c245dc8bb04c1267628f83bc9337060426389789333089c01681bc929709ac1388662921b124c271890c8407001c4a58015037a119c101844703410d9e1b384348f77123c21d87ba932f0d9c180499385861bd20e1c4dd038612c2200c76d05ba264c224840708020ca24cac223005a20624c9c76d0156146c1d3499180660b64187498f84c206ec01c880a931b08f4150826304c206644c1822700c605143ba498b85b211aa4c4c033130f06240de498586820dc249bc4151082138c0c68936930703e415a4981815e1d6a4bfc2e9062125f6149886692f722e42b284190a8125e621d848b08b125de48a83b692eb10ec245847492e700ec0de497185760adc1ca496d807206f24b5c5270dca1054367495b828a03324a7c47f060a121a499c0a7079e0ea2496c47b05d901f60da807d0371244e050809b0c1d244636f869f0f461b1a394c6290651097e394825e921b0b8420a84730a0e14f2484c6b71211121629184a305d2121240ec379122519ae1c985ed8a1a115a2bac455117e0ddc1c9422f8a1e1162085c6730cf217b4333866b0216181c138809b02b60354117865104561cc405980b902fe153c2a6867b00ce1bb42b385b7087a0f122b3c3f1082610c21e2c5b70ace14ac289422f8cf2042c30382710ce6056c04d80db00460354057828b0c760884227822f078a15d40bd84a7037915d6145863b044219e4085860704e2026c339815b01aa02bc06d8023078a19dc11786690cf61cbc17a893c878b067429281b304ca05ec1148244845f19e4145863b0cf6042c30382710ce6056c04d810901b6008c11085ed0cce0bc437683c5094619dc21d822f09c605ec23a8231831a06ca117c09b04e21cbc1228511045e08c4435896882170a2c31d8221021615d401d881d0cf60f142518677087624321e2c1bb125a06741e2490d8442138c23a818d105d207633c8489091a253c0dd45758ce6042c33485750f4619ba2bac669051618ec33983650aea0fb40878911126624c4207881d018e21122bac67312e210bc207881d0a4e0e0c40b410b851618ec11086730cf21944136822b0aea19bc4b583ed12e2042c33487ad06ca054421782b5081e2074147838312b6093a085c6510aea19bc4b583ed0cf2125c4b8890d095219ec29a828b0c76088433985ed0cce) (q (ReplayFast.packedGroup 6 0xda418d84fd066a0c0217ac2a10cae023c398817b0197001c0d9406780b60a3c33f85f10d5621a439f84150eca19b428385090a5614b42a186b305420edc2738657017a02ec427842f07da09b42e2818d1156122425084a30d5e1a443ee85f1069a116422b817f12d1016e02d85170d76032c30686ab00ce1a9c00482f50cae14a405c822b04a2063445584a30dfd0bd635d852505e9019e065860d00b6149c32b826f0d76148c35984e309220eac355867f0be20d3418e8537097e13fc3a5836306ca1a4419286a3013e21e43e181d90c82278444b86af0876019c46183578b3e0a32192c35900be0d6c1e48a0e863b032c306805b0a4e195c13786ab06b20d6c1f6831d081218a40ad809b0f5a035434880af07920efa18ec05b019614d41f6860d0a4e195c13786bb0a461acc27184910a2a19fc2f88323063a1a8c206809f072e20ac4758105057e05ec284850d08d2216c23a86af141206444cd881c81971aec02d80cb0a4e149435382f58d66138c24886ab082a23c4283850908ea0edc0c680cf815e097a065c65704da016c065866d14122854297875110ce06342a080af0d661f4450c40cb8a320184192827d04fe073c191805f108e05ac080405b86b20184192835b06ba0bd432b8357100219b435d805b019620a413f82810a3a147c24383c7039e1acc06786a690530c8c02f810102d620a2067c4e30cfe17c4423815102d61aac3148765082a23c42b3829b053210d4295884e81970c8c030805f064a032c425810102d61aac42382b50426033c0e7827c819f0d641ad835d0a3a147c24383bd0d660f3424884e30d220d9428140cb86b2018402f832506b609fc140851f019e0ef40e780e1108d016e17a805f01960bd432b86bb06ae0d641ae805b0d661f4445584870946146c37fc6910d4e183435583d306ca10542178435107a0fb40ad86a3074602ac314405b85ea0d5c400866d0d76286c32b860d04de124427186ff0322016c35386ab082a25da02dc60d0cae19fc2f8835900b60d6c1d589eb078e03bc4c8838305e21a8c3ab88fb0aaa1abc2d882e31279286e30686570cfe17c41ac805b017202cc35389eb0fa2264435982f109c623ec357893d12ea0b8c0c88a178aaa16c2400c35705ea195c1198a091002183413787bd049e1a9c05787d10d66219c35d4801850e0a1431486410e0705ac423435785ea195c0c683570cda09b450a435785ea195c13682f506ae0c9440088ff108e05ac31486ab108628443578657045606341ac835b0b8a09440578a170e060efc35183cd0f461a42400c3590646018402f835d050209f428e81a1020211f40b58800942f1a9c35d865705320a6c33f85f1069a0c9442188ff1422075442386af02a205ac35584970c5210542b3843506d6213c379887686af063432b860d04de285433683570d4e02e43ed435786b20d6c1ae835713d61c244c883c70946146c41f4a158466282412649eb86b2017c1ad827f0a3e032c1e3499186b20d6c38483bf078e0e0c1ea435780c2068217ac6bb142a1acc271849106b20d5c1ad89eb031a25d423a84790d5e10e4283850d10fa285c3068a190f52098c2908991015e0e0c34882710d46027c3cb82f501ad285e35d8a1714331a9c20a86aa942f0d641ad80c70f52098a4f5c6bb142a1acc271849106b2018419283571382074c4f586af132206243488a170426140c1b286aa942f097c05786bb03660ad4011802f02a21834355800901b127ae21d899b0c8208840c289eb000a06ca50ac35906ba0674130851d090d284e048855494230d641ae8447094211f2507c0cb077d2836023812494170ecc23c47258e4a09fa3e8c35906b60d743e84a0985261aea503c15d086926d613089b504bd28160b582b4913b043444e4a038a1221f2500c43f02f127fe05783ba8f27149c3c949d3830a274a4fec185001a07c24f2c23313c91c0e1ac835b0a460f2c38149fb858a11724fcc237016609424fbc19d11551f4629187d093eb027c3ce49f3858a19524f8c16b024d27be287824c906b24f443e82df10691fe63fc854093db027c30c49eb83da07a425f817b08b127a611587bc93cf0b3c20383a093cb0a4c12649e387fe101443649e1852a221c43086f302be01bc06d4575813e15d412249df8126214a4eec4f709ce10dc217815f10ad276e439853709a621b24ecc2a30501275e1b9839093ab126c162866a93a7011c0f849d18a82080429e49cf8546073413e49cd839207a24dec0fd04fd269e25b827c932705b4020812691070634441497181fa0faa477c51b08c5176644585d8912b226444a48db8572236a3abc0930ead22ae1ac835d090117661a985d8914f0adc455488f9132223a388c97111dd107e1a9841e8b3b1674388489586a622523e4c2b70f9116f645385bc92d30adc4c9436186a60d824a6c3551299213e1a7884e88370d4c20d485786a6215a47dc1891379236e1a988fa90ab0adc4b4437d85760df2313c62711b51d5e11b88548447088c3ab47a98a32269a247c48f0f5126462528990931312944c448938a5a224a43ac44710e915b6010856c840f015c10349cb8c820ca24e4c66d0651271e35b8328938b011c09349bb8d760ca24d9c37706f21554461c5b106360b8c46149b1813e09124ccc965019d25b605c890a92470d9417d49078d8a) (ReplayFast.packedGroup 6 0x172254fc1871039213626b884c953b02bc04f80d4947f0fd41f7838d147d05de0bb817308b12a6e04f85750cd52a661f6879a952f191c34b89350da529361fa8a4c952b269c47f4a938a6e0fb43d74a91892211d2547c377072122d609688b4951b01bc3e74a3f91ba116a20fca3f113222c420f8540951700040cb49fb858a126c4fd82430cd52a26126824f0326064437c4401894a1002044c09101120352543c70907d52a1622084729507104c07a4a81831a210253fc02100360bfa482c52f120a1d4253ec011024d1c8e054872294f705f437a4a798042007c23b44bb856e0af4343849708b5113625d844c94ef02944f54a7582e61cc2539c12b0afe142c1274133826604c43a9824e872b0b1c262839494df12845374a378fba14124d9c375136525de292897693f7126c4fd41c38986070a415c27110551f2e25187ca9203149c48049dd947e28da4bfc4df13b9237615e88dc838714c40e142038312080a016c52512fd006601680188f970f343e542d389460b4a42cc02110b11d9e1e7876694e3100c44b482582de2092537c4470e7129b651c8a5d0c9129ae31888970c3908d611a824e9073128441c48b18a5614b428488b08efb149c3be4a69896a11322e0c5c1032d299e26989ca94cb135c43645ed82ea065a28ac2b7057a115a1cac5ed07290fee06280ea865f0cbc1fd44bd8a2a12f2531c2b9057a11ca530c8ff083b0c9c20e47b18a4a1ec2441c9e5110614fa2e0c5c10b1529762058a5c916322c43e241c18382078a1a6c4030699297e0fe847494bb134c29b4a5b8b320a3237bc17f0ded296614685e30b31295e4b180d894ab008c0db4a538652011c0f74a5189a2072c0f544b189be12c2527c8ff04c1293616383969497027c44c4a4987ea0d8c21b4a4790f21bd221ec9270e1e253421e84b0948b14b4209854094670aec15b86810f2e1822511c333146524e62718938903b112440e491d870a24721f3c49b07cd24ae511862c91eb23d44954a43815e17223dac48d0f69290624d882291c702644714a3f86aa0d4c2a14a3d8436273251dc41512dd1fe63fc85c8920b24142a04a39939621cc3244a2789c6289a51bc94d124e14fa429c09910a51dae0fa81f90ed60932188c0170621267628c899c8feb0ffc3fa4253803a007c1294a17942e0b9251ac2c70f5628ce19c845c93d703f44f54a1f80e6287a518c36105f528be2c48196945b1924162863e94570b143974a29802e0e92020c04101d9289e23a850710f91cd625081890e6927fe4cd86428e3f105424a82e113fe1c7a512c3730769288e319890d0c49288609a83b6943f01dc21a48ad882622b250ec99b0dbd286e4cd864e943302943194a15833206ca38fc3b50a1214342a0871f08ed280e50183b682d300d40b480e48093012419447d18fa2097a4ebc08f13ae0f1a508c2b905761a0c20a83b4941f279c3224a09881626ea4fbc01d00420eea4f5c403024119063208147023d279e20a875a900b0fdc40249e1821619d21b3c15d06cd269620a892e90b30d4442c49a391560ca2490c4d70a6d1ffe00e80210ffe17d21ccc3ff080a0e644904049881601240934823858a208c3ce492192420ca24c8c17f0a911d6617e8759004d20b631d8223105922ce28e819d1165263630582c50f81260e0a887ac92ff06741334977833a099c0dd4971833a097a487c16f02ce018a480c0c70e7920c641886348e73061c39c474387961d0a461c0e701da031401a80628f4305a405280e48083023c3d040198312010400c402b805603b201bc03702d203b2459c4a10f0122ae26b840b0a6d169624385a508fd213626889c6909702bc42648318806102c4e348298516192a40ec4cf08d1202e0ce895e86070e8c18183a690031284223876c8feb101419447e587da1eb23f1c49d092e1a623e8c19900c51ef61c183c913cd1ee620283ff13751d8617382fa8e570a2c31a472385ae0ea238fc18d0dff0a3c12f46fd857e0c021cec51b073a11a2375c43707b210821acc38306b1016e02d871e8d77016c39146b780b61bf2359c05b13051abe02d890084cf016c13346ab80b62632353c05b1349100602d840081f3016c07c419f80b6067a194c05b06511a8e02d87b8843b016c10e469180b6202a33fc05b0fc919b602d872a80c7016c03142d380660b4c4bf465789a226ea320c11f024e0f940814629809607a44188013024d183614386788be30afc1d445298942268a1edc05b0e460abc064825e86bb0ffc20289c686b713043874081888e21cc432407f80fe02040dd435987921baa1a6c38712e10c9643988fe86471964204861e863b10c41978434861710241ff84050e510bd611e827c80b7016c35b42ad88121f72033c5af05c5016e02d86ba80c30dac459405f84de1ef202dc05b051e19fc2f8834d0646018402f80670d4e0bd433682ad10ce149c3598a11020627dc0ce87d10d5e128c06386910c1a0a1c3fa86290d46102405582b102410bd602d80670d4e0a3c1ac835b0542195c13685c90b8a02bc0c687d1077e1acc24884e310b606442a1850707b614ac09b82af05ea0c2c0bd87c3063a183404d809f0c521a8c1e480170fc50c76042867f0be203443b080be861702bc3e886b309c60d6c1ac83bf036606d4185802f0d22008c33f85f1069a1834059890f0aaa)))) (q (q (ReplayFast.packedGroup 6 0x1b321b3c0ad0db61ba41ad86330dc6014c35885fb013e026430b816b024203bc4498243071628fc1c782c711ba1f7422c435b815a1ba436d83670d860d6c371442b8aa62644387435b81420fdc1c883730f461a6c3d786cd072a21e43e288530d621a242fd85bd0c2e0f342ef815502ba22dc4a6842b0a0614fc27e81f706b5177e35886890bf610dc218836b081e10644a6853f0e26198429388168b7b02841fb83910a221f14429815b105627bc1f9887709be16f429f436780a602b436d86e90d6217ec1b3861704e2026c0ad80d5050e1bb433b87dd106e14dc0c0864b0dc6134426b89690ace0ca446e88fd0ee10d9e02980ad0dd21ac434485fb09d61b34145864b0a6e1b8c26884d7064a0ca434d83cf12390c961b28241147610541fc843506ce05544a68aa30a0502b602983250d8602b43198a5d1561038648780e10e4d0c9619286770e22185c04f80ad0c66014c35886890bf621cc44b8a5d0a6e192c19484bf13d61b8c1598a7b13122042192c7110c2e027c0568633064a1984398817b050a192c110887309aa29c43c48328864b1c440568633064a19dc1428a470c950c96355823d0542177c13e89b5148e0c92388c053071202b4319888902d600bc0728711015e19842e4828f02420ad40a286ba911309c413686170cc205ac0458711007600d41e8869101ce20a606186bb14091c46045816b01ca03b406183d10d7612944c340ad912e20a2045c0c70e4e243c41340538dc2022c02988970dd1022e371808b0d861b84047887900a6075435886890bf61c4444484150d9a25fc52480ad086e0fdc31988970db62acc55a86610456286406d85750a0a13f455bc06f12992ad604788790d621a242fd85270d5619dc1168295014a185c06d857510c201bc3794ab384e228660528616901b1ac434485fb0e6221ec38d86610b6e0b1434d85e3048a09c430b816b101902b604580530dc21b0c388897f1492222420a86cd011e21e435886890bf60dac213894d0f8a214c29f80ad0cee0a5442785531322225c36d499187e621ea056c1d5011e1ac434485fb04e6225c36d87130cc2240405647138e62264445c40ad8d861a242fd8617015a20ac082871292ff022c36186e1111210a450c882b02b6214c02981d50d1217ec4bf8273112e0a3436d83f30b3125fe50c815f01161b0c047888908520e5c215871110f2014c0ea86b10d1217ec33b82950de62184281833512fd286630b8a1901161b0c047888908520e5c3e281510e2221e4029815d03aa1ac434485fb108e0a3c29f84e7129a1bcc19a886091131c4404586c3011e21e435886890bf6228c44488b702be185c052815d0c6522de4a6853d15461f1421685029113022c3618711011e21e435886890bf610d41b587dd156d1c4604586c30dc2023c43c80530d621a242fd841911461c4431980a50c2e09c40ab88b7016215043a988970a56091436d83f30b6d1c461fb8ab280a7022c36186e1011e1ac434485fb0c962ae443c8ab50cee1b8c3ee871114f6185c55e84191146014c2da852b1111014e02985ad0b0e0b944d286cd120219841368731053605f455fc1970b892af62fd86890d6229ec30b871110f2013c55b84150d9a2404330826d0e622afc0c0817d09ce223a53dc87904e229ec0278ab7157e139c4a6886107ea2af255fc4fd09fe109c55ec1d90f7d2ade4518aba809f013c55b4abb929a2a8c27f4a7b84e221e40ab8419116e292405885410ea614ac53d82448e230d9443c86b10d1217ec28284fd0426085410b8711083224c40a8812d056a0a84330826d14e51c4626f871107ea253255cc64b15720a1433b4ab98dc21ba4244864b10e614dc2698329051618cc3ae8202956f085c4304809879a202208ac11515552ad6142864a8117022c33b82871569022e045864b05162ad60558632811702ac3198389011e02a4009800d0c2e225c29b81ef097e135c19483d70db6056c35886890bf61b843718271092e035441b86ed02fe08840f481bf047e25a446e86f50a56022a4b4c0af016a02cc36686610a4e1cf2045c51308ae022c42a84b112d1296e336806301f609fa389c3f314b515ae017898689d70e0c1e583a285f314bc3894153816e054c06a407187ee09bc04e80db01aa1c6443c87c508621edc17c8071016e0cb416585a70ad6158c2a38421053213aa559c15508611ede1fb87b691f70afc22e43159556048a00cc48900760b6405281890032262c4c288fb062a0f341774ab190e60b743b88328950b008c1804a47844213544e94a17876e0ed405a8a16880f101c1678932941b00ec25181b893df125c138809f105605fc54d82c710a6291a4c5c4a5131525b6116852f0a25254e07e8a0c8eb312743ac49058a0e116246bc293120915ee29788d68ac312fc4e9455f813625b213ac70f0ad2224c2bd827486bf0c3c1af850283b7076c281433789ba2a1201fc73104560a2c01f8217042a0cdc0cb85c504a2254c45c43378b0e162c2a48055010a0a6c2e4403f83c613fc282833709ce01ac01f855f0ac20a6c2c4819713dd2abe33689a6955b072c10e81ec955703e40e489d895530c7c19384d8954f0dd43ad83b50176285a552c3b7076a02f442c4aa38a7a150c0fb892690470b1424d871b013228fc4114999933203a2550c13f01990a461488137826e) (ReplayFast.packedGroup 6 0x89c15a81bb051e255a3c4c0c300c51dee4558a7114a51de6145862e8edf203c130474991c623723a0c0250fa51cee11388068e6f1aec15a4269890609a239ac5cf13262aba399ca0513691c4648788070e1b19b442342078cda018c10382b48183007406046ff883215fc218446d8136242a12cc2e1092a138c12c80af0dfe24e2226c46d0899006641c80188e17283400c47079106006237bc46d14d11ba63d880188dc729bc00c46e18e6e006236dc46d12550e661cc80188dab1cd400c402d805a0062366c70b00311b0e45980188d63202c00c46ab92e2006234dc80100311a263e580188cef25dc00c45a58b4a0062169c2d30031020604080188a5314a400c405b80b60062330c7490031121624280188c97253c00c463392b2006230bc83f003117ee43280188bbb1cec00c45bd90de00620cfc19f0031161647280188b0321d400c452591920062291c85f003113ce2c2801889df1dbc00c44bd8ef20062253c77b0031128e39980188337066c00c447b88f60062174c2e9003106760ce80188943148c00c449f89420062243c4a30031120e29280188903127c00c447f88da210a0d0c46d034111f624380188897120400c444788fe006221ec48300310e7e23e801886cf11b4277435b88da1ba21a3c44b00310c66223801885df11b417742f588da129a176c46d05d90b2e4d087ac855b07842824275892e140a11fc15f14ad047641e80b90f4d046613780b702ae035200cc0190da9014e3df8397151e214c37b404f89ae134419480ab12a5006600c804f0c2e09c4370404f8032013c330826d0dc1013e371804f0d36022c366805307da1a242fd8415023202bc3ad86c3081210141ff8633065212a41db842f086214241bd815513a2213a08cc08b0d9a00ec02983ed0e4e243c07280eb011e0e7c3d786c2811700ec06388090e4e243a027c05307da0bc41b282ed085e103c37184150d9a1c34063808b0a4e275c361403d90921d1c487401980a60fb400c840b080a0d241a386330d860a2c050864b0f7e05ec2dc4019807a185c02983ed00320a2c143864b0cee013c19483e507fe1dd436180a10f7e05ec110853503d60724421890f0366211c089c0350cd9013e0e584d10442294400781ec8033014c31984030652006433b82850c96134411089d2803300f430b86e100a618cc35886890bf601bc3258019023204743ba86610dc6013c14081bf0022003c40e86db0dd20604263845d08b210fc01f404f8eea19840b5828f0cda172403c88128033014c29a863300de192c02984090d8600f430b86e107da214c254816b0d621a242fd86e30226112400c804f047e14b420988ad085e15044e8857f06d609d211fc5fb0d121ac401e804f0c66014c1f685b50b5a160411f83650f5a25bc51d812f05ce058403682fe847f1a2435885b70b56113c02983ed047e0b2c1cb423f811e08fa027c317009d006600c8810847f1b8402983ed007a185c35886890b6a16b42ad823f0f561b3417387590d561a6a11fc2bf031211a2027ca4911460d8c264812f0a0a013c10a882082271ac42fd86db0dd2060426384590b7a117404782c7023e2374077889280df13440238aac807b014c1f686b10d1217ec03786e1055a1b0c415839702f608fc15f803d0c66100c2058329095220744f786da807b014c1f686e1055a1b0c415806f02f614d4145815b0c960bd40778113007a16e217ac0530dc20fb403782ad0d861f1437185fb0f6e0dac43c815b0dda1a2406a85d3129a14fc14782870cee20ac11f853515261ac43ba82810cc206fc03882990aea10f2156c0530dc601bc29a83ed0d1217ec204840507fe18cc194828b050e056c2b384a90c9619dc3d680d5086e10c438381cb0d3602bc2e9840f0d9a213c1c183c903e60f0427984bc815b060441b408585420bd2037c09b013e1b0c204863280a71b840298367055a1b0a029c3670d8601bc05686e906b618cc36d80530d1217ec18c845d08b20afc283850d087e1dc42e783a70a2e0e0c38283950d9a192c14286770dc61cfc20a828f076e09f44d380af010a23fc05182690172198218cc24300df1b8c1b386c3063202b4374835b0c661b6c02982ad00de0afc3b883a706e6145c1c186cd082a0edc05783950c960a140c086770e621cf433043959346134438242ad86b60ab4319406f8d621a242fd845d11be115c0c0817f0a0e1434325839506ca0c0428284fd00de07e442b89310afe1bca1cac6890bf61a6c3ec86cd082a1cfc50b828f0e06185a18cc3670d8602b4374835b0c661b6c02986b10bf60cac1b184c50a0a13f40fc831914460ccc0c0864b0e0a13441948953123a19dc37188870de601bc50f8301082a1a6c1e486cc863302b436d84c50dd20d8c28284fd03f20c641b386c306b618cc02986b10bf610bc21b812f00e6155c2ee84ed082a1b342b683830e820e9c1e482bf05f61a6a1b3c0ad0dd21b6c1b3871107ea0e52388c0ad0db61ba41ad86330dc60d9c2de817f10f21ac434485fb0e2219ac47188f88e230d6c319817b015a1b6c0c0864b04421ecc37480530d621a242fd82c508aa114434d853709a20ca44a9867712da1c441ba86170d561b32388c52f052a221c11d842b10c2057c54646ab82d6177e01d83cd01d916f643c86b10d121c6c44282c5058e16b4172880d134a)) (q (ReplayFast.packedGroup 6 0x1c420acc0a90ee1013e01e810f0fea1b5c30988970da61b64027862f02b219741438673047a0a843ba86e9150226d20acc61304e21fd40ea85f70d0a1aa411581590922138c29b84bf04ca13fc27e8077040505661158613013609c43fa85f70d0a1aa437186d3092e1cc40bf8537097e09940ac815312ce1be42a98a2f04a1099614c84e70fda17120acc0db01ae056437c404f8dae00f40c2810f04421ecc1948a710e0a1b4c25f8497009e115c0dcc2bf02c702ac3b8404f807a043c11081850f660ca453886d30dae09c438284bf092e058c0bf83850fea17dc34284390876013c3398295036219740ce848303661484055800b0b9d06c64f28751032e02cc44f416388b2058c22e410f8442043c0c28a50821f1344382810f0c5d058e15f850f0ee2023c12241438e0a18ba027c7050812013a087c2870ce5014e336827e808308b405080990b22152c13c403d8db21afc01e80410cba1b5c3098271013e014c06a80d702a20bcc036857f021e19cc1508775047a0ad44da86e9034606a40c684910285043e2fb86a9050e0a540b140538dae027c2fb80af0e4e014c3398287052a0a1414b862f0c8e03e411082b5051e1a44032841e80a702bc150823d0e7a097c3748527031a12442718a2714161b22020c6d7007a184c13886bf013e1b64115873102f6010401180d70f9e02dc05c80b305e60cbc14982990496014c2488143036206e2029c6d7013e0bcc39885f70d52014c29e889b0b9a15a41dc815903c20d0a029c09f0dae09c439885f70d0a1aa426d84df04ca191c1a186e3021e014c36942658d92128404f86d70e6206040f086d304ca127c18c8585073d0d0e2fb86850c8e0a34371859907e61b4a197c85b0a7e150412684e7113605cc2e042f38d0a1aa4284889d1161050e271884108ea1bec36940418dae00f430982710456091c36c8041031a093412889e5051e02bc05c86730d92050c24884e308fe289c23c827d081e0b7c28c887e828700f4309822b0dae09c435f818d04a202e436480b3015e0934147809f0e621b642fb86850d52050c17982650aea078436986e30c8d0bce36484a1013e09c4398817b045617dc34286a90d2e161404086d3092e2a6c0c08713057e191c032830f130a0dc41a185b88103149429a808084cb027c36b873102f61a14354849d13f61b4c37186e10c8e0afc14581d901c61e5c1cb850509be0ddc1974143894206a4243847b056a0f541df81430cfd010635f8613013e1b5c138873102f608ac36c85f70d0a1aa402081b70372127c24386d30d2e15d44ea41b989121afc309809f0dae09c4398817b045617dc34286a909c625f433980e30c8e06e425f857503e21b4c25288970ef61a5c17683d507da0d244ae8391072e10343648373057e0f8441d83bc8373191c27184890456027c2fb86850d5213fc27e807703721b4c21d86f104072a2414d86f2837317dc35484a5112e1a5c1f68853151e0e5c17987c881c707840ec84fe808305ec10982210c8e06e40c081e109121b4c27f84e3093d00f636c86bf0dae010401e865d04da038c132802f0405038e27186d70cba15ec339822b04da063423f8841049a1b4c14780e304f90996271857b0ce60884113821f0c8e266c36980e314b61de2101c1b302f61f0c04780a10c5e05ac15a80e5051e290a01ec6d70db2010435f82030d920dd412c8697007609941b481bb094a1b4c21d899b12da191c01e867286d30abc35d82e18186097a132c6d704061b2412c869700760dd42718491031a06644208475144e243c36984390a0e1104252885b0e720a3c323826505162252132c08f01420394414862e84b3138c24882e112860962101c9010116031c33982ed0a5e219c43e828f081e1e4c3d4825e81c7147c28c822909c61b5c248826d01c60634513825108f2103c1d980af05be0f1c36440e3831200bc28e87810366129410982b30d7613fc25f8469002a039407680c507a1010635f86d700821474071865d04da099424f8781093e06340cd890f005e19741148251015e080c072426584da08a4369849704ca06340cd824d04a2243c14780af056a211c0d3864701ca131c0c0808f106d099636984970a3214741b4803b090e09940dd84470c8e084c26d891686d30da40178265844220ba071c6c3033a00b4358802f090e06cc0c2836880831afc36b80e304da19740cf8483033a05bc01a82650cee031c24f84870d920f4436980410d2d038e071818d033a066c32e890f13ca1714339828f056a09fc42386bb01f60a463bc864681c71e9c3d886d30d7e106c32e84f70e161a5c16282910ce60da411081b301c600d406f870c86d31b4c32384c7152d038e16281b3004600d417e866d05be0ad413f816b01c6052431783bf06da1b22148c295050a0be43a88647052208840d9802305fa0c041d983690ad913de0bd87c3011e0284317816b0f9602bc0728825004600ec0d58697056a0b144fd866d060219cc27b857a8f971d442e48673051e1d6e15a827f01f61aea20dc6bf0bee1a140cf8483005a019401a8265138206cc05780c70ce605ec364829510f628d420d875a8f6314a4371818d033a066c32e890f13ca1714339828f056a09f40d188ff099e00623d3c489093a125c34b86d300761b8c33b86470cba09b4142828b0ce618bc0b5874f14b6) (q (ReplayFast.packedGroup 6 0x136c225848905320a6c4fb823f00aa162c42c837b075628440cb817312620e6c06987308493144412483b687fb105428683b50a0e11bc4784253809a105450184910496289a026c26d009902f601d83cf01d901ae01186fc809b27a420a83ab04a62844377873f0a861d4c05e85090a5a14ac26d824d076a06340ff82df08e2112c4278489085e01342b18aa50d5a156419980270601013620a873f0a5a094c1d58a110a8614ac37780bd0ea609340ff8509076a11c4427842f086a063426d82df0896122405d804d12c6057418083330aa216dc2e383fd071a29d42a6406980d201ac21a407580ea10ba026c04d082a0eac508873f062a1424296852b076a213c172842f0b5a16d419c850487370d944b7894d06660c0218ac415143d0b6e297873f0c5a1504209853f09b6221c2f3862310b6067414a84df13ba15b44278485124a1892112c5470ab1050e0ce82da822f01b414f4115844a26a2041c4690032147423f8079040d01be03785f10286045c08a8083137603f402383148107012c09180fb002618a400381f103920d040418062822f17c44e28aab022e06141cd45f1880628222f6c7b9112d15e615087330ee9077628181dd09f90f762938691102a1a9a07ac52f046616442a688d50af20f7414380f48b87019435a45c1838a163c2c485ec8b7f21cc52e88bc86a30ff42a385c286770a1433743238906170216ac4c90b690856050871883830a2c055861e80f301e40d9410f83aa1b4c373865f0382252c08788368383060432f410f81a2023c2f586530712026c30f83230cca043c0c0817d0cbe284c52e88730b621c1443684bf0ee2247415f82d50caa0f4c24e8365128e0eac3b0410f8136187c1c48323011e07044cd865f14ba21cc087886c8383026c33283890646023c0ea81c10756105410a865506a2197c37386d30dee17c422e421581a2023c178849d06ca24c41e980d30dfa0ea20e0c09b0c3e19941c483230122023c2f586530cb60e0c3ec83a70caa0afc24e836505f60c04173802501a616b43d689310b7e15241ec841907fa15b419d8339042a070237bc0d10dce197c0ea86d30bd6194c1d583d305e2060422c850d087e199420a8a168deb0b242d5c5ab0b6d0d4618c84ef05aa12041aa835110da278c1c287710742023c1e7817b03aa206c1228745051608a439280fd0c3d1bce47980288daf134453246d38c72131c32f46cd89b60e7a1a7c34f0e910c961a7832480e30d3c038442b869e10aa364c34f1101152e1a7854a8d7f0d3c51f46b9869e1bd235ac34f15111ab61a789268d530d3c46e45a3869e168a352c34f10411a861a789b28aeb0d3c2ba469b869e1bca1e2c34f07891a5e1a788628d1f0d3c4bd4685869e24a21bec34f06f90a7e1a7829e8a670d3c299467f869e22fa339c34f10c119761a7888e8caf0d3c45c4647869e1c3a320c34f114d18be1a788848a8f0d3c2a34551869e15422dac34f0b690c6e1a7831a8aaf0d3c2ab4569869e15a22b2c34f0ac901561a780548ac70d3c2b145b7869e16da2a9c34f0aa5184e1a787c68bef0d3c37c45dd869e1c022e6c9ed0d8917060ce86cc8b730a14303458586ca138c4a381dd0a05160630f80a10cb10fa61f4852089cb139410a85028aff0e0c47a455f91962aea038c15b00e1152e096882088f711ec4114545825a29ca292c409112d107e135855e8687131c49a414182820d0a1a9c16f0e750d46267874c869f107c1a783510d361a821a8c41f08f61a3c1a7852510e60c64243835306a224bc35284a105d217ea292c3ed11a200f21aac4d30b010d3e01e86b50d5a0d4c1aa834f092e10bc3ef84fc89ef1284174843c88f700f435a8353069e11ec25f89a1085d11ee24e88ca883f1ad435c841f0a0e223220fc49106a20d54239441b8e0a22ac32b43e185261c1a1d9c6f70a410e6e0b280f90d4627321b6c90f03321e343934343827a200a195c4a105d224ea179c0a5008e190216dc48313810a462528782805705bc015421d94c202120f2c487007619da0e3c3190a41050e10e86a303ca03ec18a404f8a3a11f201fc3c9094500f601e804f007e0ffc29b8647064e0c7c26c828b0c5e02ac087c3ff063e2ac201fc04f0c8e00f408782910cba1b5c36c803f0fea0ca419581430da60b6c26981c701561de20e3c3a70fc2129447741438c260e2436b85f70302125c10184c70e620afc04780910fc21164178843f10a900fe32e822b0c2609c42fb86850d5212a40a182f306861b4c0c084970406131c142824504ca1164048843f038e00fa1a1c4cf093e17720a1c99b02850a461488647050a19cc11e82a10eea02143828a951369043e027803d0c8e1b5c08782bf05ba080c369432f802e1ff2179c2bf0406050e36984cf0516050a101c181092e131c22e410f8c8e043c204877882d3133c4d7410f8dae191c1018329021e19740b48259879e1c8a0b4c16904b202a41d4425987060dbc34b851f07360384364802f01ca030c35d86d904b2067c0ce85d1001e15120b4c0a9074d043e087851f04da0a2c14285370c5e19cc36c8aaf02d61f2c05380af02d1080e323828b0a6e18bc1a58159814e27c2087c3a7014e1de2027c03d009e043c3fa853709ae0ca40c28159040618bc053816b14f9080e1c2853709ae0884143867302b21d9c008836f147a) (ReplayFast.packedGroup 6 0x2bc29386cf06ea149c367803d12d60eda064c23d0cf20a140d2832f0016257c06482f50a3a062423484d50c99032e25486b8819308f433c8033036606141824057834a002c04581a704be015c0d481ab01920cbc06582b5081205c20d5c25f15420ad20d4c25f07ba1b3c13080af0dca00f44b58a0280af069c02b825f0352270433c8223060906a629380cc834f0a8433c828f10ce1b920d2c1a50d3a002c110821f044e19340d581a7034606a44cd86dd12920b644c582ef061e134c1b841ab8016069434e82210c9a266c2b786dc834b002c110864d0d76069415488330d9e1b94486803c8197173c00980ca81cf0aa434886bb0fe5002e00589c30c99002e0ce8221030a06cc00281f101ce1a44110819d030a06cc00586e9044206740c281b3000a001c011851d090606ac24f86dd090e1a74244814309a221340f4877103a60824362847d058a0b7c17e41ab84421ac20d2c23d137d039e0ce822281c305ec11840df91c61afa063c21b142901660178818805b016401681ab034a037c129402d80b200b4063825c805b016400980590312038401580ed02d6039c02c8017005a0bbc12a82570d7606ec17a830d06e20c7c1908101030a0a9c1b3821103a208f402940e181c2095412b86bb037600b402c824b03120aac18482f484ab01640cc81a3121e095417b42ab801e174212ec0130671095e15482e081870bbc00b8013030a030c1e7825900560c3419f8370818727fc360408b85560294155802d00b2062436e83030d3a022c367803b067200f406186bb140a095c12e89370dc90aae31a860d06061a7402c80170662004c1e780e712aa0aaa198c63506061a7404586cf06621b1219cc727121e0392198c80500790c0e18180c712021c9c0d28679121e039405289b886070c0c02c81890dba1b3c06186bb05e200b417a895f031a1eea18ac2890cf10c0e17b81a580b2069401a869104bd0bde393890f01ca004c02c42eb8db618da148c7150d39099e248825b89c6216c283847484ab096c15a405980b209540cc890f04ce03ac01a81a70495099e12a8199121e030c12d873681cf243c015878901cd09561b4836d0366094e01a824b8d220ad202cc0590076092c1b481b28497092c02c87170e2a00b401e803b01c2063412980c30d76262436e88410dc9094e07280a5100a18d202cc24b00b21a4415082af006a19e40d9825b0f4226e202cc0590f2600f4125802d0dca1a7448686ce84a300d4118424b807a038402c824b04a21aec113836901860f740d380e501520f42128c24b01c20ad434880350366096c072800d0ba20dbc1a0833f0a6d092e016808b05de0f3c01d80e104a2084c35d8369018606340d480e5011e092c36886bd014a1244271862d06be0fdc3cd424b805a12440b7824a84a30f3c045803b005a038415a897303660a3c348825b094a0634412819f0eca092e36380a50495067e0cf86d08497201431b41e582de067e42086ca82df1054513405980b205bc0d9836d04aa0ad20b7c6bb02ce016406180e50a32099c0d48221047a147400a846702de1e2c33d416f8a32099c0c6822102de08f433a82850c9105be420802c80b3146402c81a704cd016601a869106da0ad2016c19d005a016406ec02f036501660168059035e1ac202cc19d033e1df406e816f00b200b40f280170026003c2e8824b09e20c841b7424b82de03b40ce848303ca16941b7851b067e0e9c1e8419f81ba05bc0cf8257002603920cfc0dd02de00b415a40dd82f600b40cf86910a3e1aac00b82b5018e02bc33b84890daa079401e816b01ba03841d2824b09760944488863684a309442f9862b0d260c9435e425193ce18b434a87a30d95092e37286350d3a1b14367841507ee25ba124c33506620bea11fc22b00bd078e1ab831a837f013401e410981fe0a02051c0a305ca23c42d6852b0b69028e29c851307fa028a069c2df144a0c0a05dc0ab0c01028e25682e500d316bc2db404d80d2034c129804d05320a6c20a823f062a01d41b583ed146d01a620a825300d209b41d58a1101a6028c4fb8489093a125c05d817b0d3200ec3858973031a066c11087db121e192405780eb02fa0f3c55386c081771274129806902f6122418c846707760afc25f80bb0eda0c640bc869281770eac508804d053210541ba892f11461eac55282e507de0c541b585ad12c216d2051c9f702f6127424b860b0c2a1b8c27786030c1e05f4553406984da034c129804d05320a6c20a83ab142227dc03488f10a1214b429583b5014601d424e82e50b5a16d418e83390771028e42c86ad05ee0dea034c415009a27dc1d58a1101a6094c14c829b093a01a442c87f1073501a60268293021210540268253049214e424484db0496094427c843502ba01a4032842f07da13d427d849701760eac14780a3037e09f428e85190a3e0e7c2de82eb06ea1f0c04783030d8205e60c482908147105402682530912092c12489f707562844069828f03c629ac1fc851d0a3216f4286837502f2028c39843f984fa26f452d81c914d901d603a843084970634125891908950eee18c8464847f10544fb83ab142208fc42c8aa50fe224541cdc4df129a213c1bdc31d085e0fe4352423f882a27dc1d58a11064a1a9449840d3882a02e41dd82df04de01341248251031a094c1db850911e2))))) (q (q (q (ReplayFast.packedGroup 6 0x180c137803d0c7a17a4082864f01ee1924094829312fa12841748319090218ca094c5e90c7a19340458639020a03dc3248a5d013e21e431d828d0b3e04a418d869711460454207834d139504a6254852b09be272c29e840f069903de04f887904de02dc11580f501ee125c2ba8a4d05320a340e8859b09be154207bc29301e9022635c831b0eae15f413b8089025203da07ac09f04da08ac1278245149a21e4059817f07e61ae42cc852b051a150407a853e862709b43fc4145828a193a169c2a304fd0516326808b0c7209b40a2863b06c2051431d852f06da022c31c84a107c21d4428d835e828b0db40a282e905a600cc1898311125a0dc20a2c08b0c7219340a2835789220d9a0a2c64d0922138c01e827306da0eac178808b0c7218f42f4828f05360a641b4864906ae11cc0e882df05c612fc0a285ad0b6214dc20785970aae0fb4146836b02ba10ca1abc64d0922138c28684390bd2074425f853707da118c3a682bf071e190a0a2c99d077e09f413f8709028a11fc1ab43698922138c1b4893c86db00f41d582f1011618e431e85e909121294243864909c610ec0d386f106ce24f414d836985c607442d784c1098a1b2446d852d10f90d9e271885b0a1624e4127884b0a850d86045897d0c710d7e05784a286af1aec3f4433983361fa205bc157053602da198c15b0f590c361c1832a860b05740aa869a86070e0c25087f885fb12442ce42ef831a23fc2e28261851e0a02124c4af11d102de05b8133083204ea11fc28f047d08d613085c882271934045863902d60a3c17782970492041417b828f01a208d4089863a852f09b452180e4846b190c04c808b0c721934136822b0c7a17a417e8571007a15dc11a85490b8a193c0ba852f05f20a5c541827885fb022c31c864d04da00f42e4864f009a0a5c05f42498492190c17bc4090439092604586390c9a09b4177828f02d600f42e48731015e09240bd80e50c7e008c24e836506020afc516881d14ba272c2018005024d0bbe147808b0c721934136822b014e190c047803d0c9e17241268731049206340bd863f036612741b28023006a0c0433682bf145a18ec4be86e0849302bc0b5808b0c72193401d80eb079a0922170c4fd03f21a6a155c08b045618e2131c6a907890986147873684bb0324324853709b200f410e8603011618e4326826f097e126c2f4836509fa14140fc825d070617840478119118e1a6a12ec08b0c721934124c2490c89095e0ff849b07ce0d8418082fb004a11c42b640f584de27940ff875101662304398817301ea13a40d840c98c9e0b74064861d089e058c53640c9843a180c04d808b0c721934137863d0bd214dc25f80c9007a12741eb836502b6046427e850501b61bb455b4255893a248a129c645011618e4326803d049301343274237897e118422f86cd09f9087610e864e8463115c46f843b09d90876326821b0c8a022c0df863884370f2c2bf41d189fe074427e4209846e23820d3c08b0c7209b4326408b807a022c150863b0d220194147864f0a5e069c31e85e910b6150429f8295110e104c26d894d0ad229242c187eb149a0c8c324408b8116069c30e803d100a191429382870c7608f44e0883304390816042823d056603e410285788117193c04581a7005a180c04f820904be02bc06a8151056a00f41ed8a0e84130634326864f007a06640ce80f90922138c513816f056a11e420786450d760b7c3d48832834f069c104863f0c9e0a3c150863b0a5e216c01e828f054218ec297864d0a7e137c2a08295093a1a44032863d0bd21cfc4438857082615b42b182490b26086433942098c9e0a8431d81d38a5e0a3c42d80e7833a121c07341d180ee1a6a0e3c483033a1b0c13041a78c86193c0d381d102f6071c1c280c9073a14da0e3c64f03a607440bd82dd038e147411e84690c7603241438771015618720e3c64d0a42071c21c849109c622ea0e8c1d103a7120c29384e30c8a074c29788f10079074e322864d0922091c31e85e903a60fb401e841502de1d94218807503fa04b42d141d389c6124429b84bf007a1d2c27f84150eca23c403b836303ee280c09a86ac83a3074c30e82870c7608f413e81d110e6293a0e9c44f0116102452e8a6d0eba18ec1168245011e2ac20d3c643034e193a0e8c23d0eea10141ff89cb083a051413141a78c9a192424b81d10906149c2718645034e097c0578a03082a00f20e8c6490352147c11e863b050e187420480ab0e0a173c2f0801109b2049c092832702ca040a0d4c6e9150209820d3c18d0eaa06720d2c47308ee07fc0ca41158c9a214c254863d0bd2027c4158879072e05ec15f881d0c9229341f985b681171934138808a8193133c533408b805a180a03dca1f0d35015e372808b0016069402b80c90d8a06a40d382b50356015c0cc80f90c6a00f400581a503a21b3c03d823d0c1901ee293818507ba01ec08a89ab0765074602b818d034a002c486869d131207420d5c51f0a2e0e0c5508262835306640d386b30e561932064c619013e0e240cc818d019219e4150823d0d6600f415a8207010a18d4372807b07ee00240d481cf035626ac0e8c8410db906ae0bd87be83530a8411e8321064e269c20685368193066413982850c9a25144dc40578016015c36280c9034e06a203cc18700f226aa0d4c25f04c2) (ReplayFast.packedGroup 6 0x1c1425b84b3096a12fc131851f0a2e034c0428aaf021e18141e7803681a710243eb820d0dbe197c33a86cb0a5e1054069887d033a11f2106c409047e266c15f8933075208340ce864a859f085c3af42ad89c6263a11fc497019508360878604838301ac08e81c100d6029c38284bf09b212dc042808f041a09c42dc420d850a02b433a41558102012408e806b0102002c024820d047e091c20482ad0d96060424b84c70e62023c14280cb02aa0afc382873509b10ab6123840907921f5c3a1830d011e0d6c271826981c61cc211fc2470da21b7c4cd83c907061d0c195420d848e102403583ab009a1b7c0c08497098e0a143988155011e1c1406584d9057e12dc49985cf04fa08fc0d3c61b0347013430840498016020420387bd007a0b3c03581a301560c8418f8409074e012452e82b10356266c36f86cb009a197a0d1c2cf06420c7c20480ab07520e9c2e7851b0a2e0124382816505620d2c0928103095609f447f864a815b125c056400b8102001403581a70d3a068c106826900160aae52e811d81560472134c40901561f5a005c06b0dba060430c803d0dca1024367800b0cf20aac3828321059e0ab4198827d04fe12ac47f833b12b6023c13487c30cc50cee16783a90bc2146c28b864a866302ac2e742ad851e0a844f486628557102438284d9096e021433182ab051e27a2155c27d0a3e02ac131c2d7074d002e473800b0cc5083634e899b08021b720d3c1a300ae05720d1c0810812001412c869c8103069c002806b01021b044cd8693090e1b14363803d092e131c340818101960a1422c82bf0cde10e421f82050cb2013413286bd0c2e13dc34484db031a183c27e84ff0fb601dc2fb40818d8a1b1c01e86930556068c26d808083470c64252861706460972040c319094a1b1c362803d04c61af430b84a105d2129c02d820d010206340d1865901f21cb42e242ab8d8e138c3628491007a1a4c2f9868104c60aac32c82ad03260bdc239843902f10bde27182e30b6216bc17b874b09fe01dc1b1855705361a1217bc4c30992236c48d85b6855b138c51385c508ea11e420984190532110442788db099213f2155c2050675098e02688f10cb214bc102866e84bb1af40268658800b01ac00281a70d8a097432c803d0d8e12741314205840a0a8411e875a84c70a142c281430cdd097636285f30d02041401e86c7009a12741b286bd043a1b04131825d0b0a077407c849f0632128426d819b088d098e12180f781ee0ab212ec1050d0217cc10e86c1093a1cc41428585011e19bc24f831913d61fdc29a85be843b12741b28181098e20dc43d80cb08b224141328505058610fc10b868f10ae15242a089310122152a0d3c6c5034e09c430741a7805a09b432c415d9296206c30c4005815600143824115833606ca002c2f108120454558800482ab19e4338867b009a194208ec409156104562048345069617841d481590b7500161788aa90812136408a83a707520e0c1e9815902d604845548735000a1e140724115896612dc17884090022049c092815902ca03e415882b30292040c4e780850a32147c481870907a60f1c17684f281ef076439840f580ae198a065c18108b9022e29783e080f70a14035c03d01ee18fc32680f5034e01ac04586390bd20454321840904ba193c1908327016e28e438280cb09360d9425f829909fa141429d807a822b022c31c822b01ee18fc32680f5034e01ac31e85e9022a047453681298aea055208ec0f5034e022c31c809f02ba047432283870c9e03dc07a81a7011618e404f815d023a1914068838907aa01ac46b812882bb045407b863f01ea069c045836501a20e241ea809f00d61e743d788eb085e19141b9840f108a2a1c536411581ea069c03583ed0806102c08a89ca81eb03d40d3806b0c0605ac3c7864d0c0600f404586390c9e013432280f70c7e0d9424e850309c612840ae849f0a45057632780f70c7e193424e81a700d60bdc321803d06ca140c26f85050c7a17a43248a2d08f61314471824302fe044e43c86b881eb069c03580f50c060abc08940f581ea00f20aac09f13a903d607b864d01a20a3c0d3808b0c72032c32183d501ea1924157864f009a19141ab822b0b8a26c40c6817b097903d632681a7011618e4065864300d6041431e85e901ea193a065c1a700d603dc31f864d011618e42f4840904ba193c1908327009a28e429b864509360d9425f84b3096a02dc15584fd0a0a251c12681ff0942063423e82df0e821a6a064c0250d3501ae07b863f00d6190c326861d011618e431e85e9014200f41fb864f093a0d943d6871902aa057443c87c50582253429f850305321a6a035c61d01ee18fc326808b0c7208ac01e849d06ca032c1ef82450192180c10e83ed0f5a0544327804d0c8a0e0c1e583a500d603b2065c64d0c3a022c31c808f0e6203240548602819303dc31f808b0c7200f431e85e902b60cc4064846d0dda0fb41f88649016609740bf80ca84a7172c0ad822b0dda0cc449883f104c61082064c0f70c7e00f419883ed0191045e08c80d5022e035a0a2c411154d03de12981450792190c1e68603007a0eac04586390c9a18f42f480f70c3a193c127c15b07ee027c1378071105602dc0bf871910f2277c21b867f0a9a114c1b582650aa503de0a283c90c86022c31c864d079a)) (q (ReplayFast.packedGroup 6 0x6cc0da803b05e9069e143810a827307fc10085c4826f04e409b410783d201aa079c2e9090e16ca043c527009d01d61bb84130a5a0c5c29e84e711261bfc0dc8879010225bc03a84310aa616a42bb8107010e153445480f282e3151c2ea84cc82c314ac46940b98c0202e431641418d821b2c3a18630827f1bac21a4039890600e2073c43b09c624f4378810f05c60bdc2d885af0b2a1b2427e84ff06d6086206fc03d009e18140d385e50c1214bc119829301be0e241c1849701ce182c1b2885b05f20a5429f8a45081e137c0ae85c90b8a02bc1e382df05f60b0c2da85d90b0e2a2a073c03d009e18140d38383052614bc1e4831281bf037c027803d0c0a0a4c297853f09be136c443829505f2216c30781a70bca18240ae85c90b8a02bc0c680e70a360dcc23e823905d201043e6860a81cf0be420782930a5e216c189866107a9037e0278605007a179430480e70c1e0a4c263849701be0fd41638363067a077c22e40e783aa0e2400581c681bf131c24b8295110e29144ee82170ce5013e30c8039807a179430480390c1e04f4303804f027e039c30d852f052a221c0f2861501be0a3c3488a4500ca18bc2b240df83ca18542f281610c160b1452080df0e3504fe033803d092204f430385e50c1214bc14a888709c621f4087813f0386213c10285030992085c42b413f827a181c2f28140809f04f4303803d0072183c2f28609009e124409f8295110e138c08781710283050412641718922070c42781db040904fe3078067009f04f4303803d0c36039c297804e81cf127424b860b01ce1852027c19d02f6079430a818100d608840da81b3090e008c4c640398072069401e8039009e182c24e813d0c0e186c29784e310b6251c14784bf05ba062423484390a3a22ea027c13d0c0e00f407381690fea0d6430882ad0c3500e609e8607007a185430d852f009e182c01c8691027e05860ce805b0dd2184428e84150b4a136c29e4039809e182c113803902c2067424381ba82c3013c305813d0c0e186c297803d0c2a04fe271885b0a7a0a3c20a81a90c22147c1e48834809f186c01e813d0c0e185424d888707121794304829504c601ac02784bf098a13040b08065027e0634420819c82c30d942b488570c8e160c498824102c104fe110869104be0ad409f870502e1013e1b2894703a214140ce84db0d3601944b3869105fe06a416f804e84c700f41b285e50c120754263800b128e13f4282860109be085c19282410ada155c492831a84af1324102424d850e18020e3c2890c01039e07381c6847f225c03541f983aa0e24005828b0c3e18b40268636831714140fc84fc830f12940c3897282130a94084413b831611a400889aa8267106414d85d30266151409d422587920c32111c6d10dbe129c34f420d882a20f2103c18700d5081642784fc838711040e141e58646120c0ce86c30edd070620b8a2081471054478810f0a86142c28480a3076906e64e880750ac906960ce8528811b023431a415588760b1416386a0816b09c41368601005a187a046c6310c6e00f4046861f052606fc2978233016a09b44be87510b8a0be444382950af60a1420984df0e3a09e40ba85c0816b06fc31682930a5e08cc31185e704de216c05b8751049a0be42bd80b3031a136c26f84850c4a095c16282c30bb10236142806b044200f431b8155056a069404680b4834b00b40ce825f027e088c0b84155892e0a3c348806505b502d6420818d12bd023604684a5007a019c433828f050a01ac1108897016a0ad41f689830c490236244803d00ce221c04685f90c62138c14a8285028301ac0e882210ac1023617a82f1091208b401e80670a5e222c142843b14f2221c29784e3052a24f408788f103a20b8c2d786c880f70a1c4f04067827a19ec3c8808d075604f433d822d0d1a17fc016861b007a091c02b8271092201ec36f815508760704122817f03721b1c43c8129149a1a8428985330a6216342db8067034901ee03d80b58442061c05a408d827a19ec116802d0c36050431b805704e20a140358221038209140bd808d016b135444b89ab02361ada046c1410c6e015c016861b0da204f433d822d04e21244142806b0382091434685ff0dbe10ec0bf81b90d8e0dd4289853304ee155405a808c83731b7c38284bf08ae06e420d41c1813e090c363852508121b7c3ee897882831e5409ec03d005a08f41508143010a1dd410289b5028204f403588ff06420c9c2678873089210340e089af05160baa0a0c02d054208f43ba89b5031a015c0428143007a11341ad81c1033e05040b7815594361b7a0a0c02d054208f43ba89b5031a050c02b835b007a021422681c10332081411082b5040e05440a081e502a90706150823d0eea0814293883307d204020aac05700ca00b415089b7031a050c30d868d0c6e1b7c138809b020226541eb82f512ea036c37682f109ba0894014413d912e088411e82a10eea081440f82b5027a040208ec2b70b560b32069c0d3086d043e209891a81a70f6421a408187de0e3a024c38f06f20ddc35c40378402297a005c00b010200140358037007a0aac0248698815b00b432a40498d3e01242638409050a08fc33482bf040a0e9c32a8383009a1a52024c4c7011e029c3058271015900de01e8049001602040358155023a070438284d90812) (q (ReplayFast.packedGroup 6 0xa8433686370c3e01940df80b702c2291411581df0b8a172431680af01660e0c01f862506ca08c42628647031e1ae202fc169011a18843188635016a01b431586230bce266c0a1861f020e00f2021c03d02d202343108281012604f430f81cb038601b4315830b0c6a147c11580d102d2023405a806d0c56179c47b80430c5a02e41e981bf00be1f6c16b81fd0b9e023c08b40438a3e01b431588f703e60f2431282eb0e520dbc1f58423081e018c498804302a21742049c169011a09fc310400d82d20234310813d01a2024c01e861f02d218c431a80b500da18ac31185e7001a266c083c1f9044a18dc10e8624801b05a4046862104f601b431581f3030a07ac083834b001a00442e783e5049a1ca2049c61f02d20234310863100da18ac0a48093133609f40e5803d061614dc25f86370c6a05a431884970c46179c0df894701cd052601e81490c6d061e09c84ff03ea07dc2e240558d36158c02a81d10a0a169c2ed8363030d052606887090c3e05a431a8631092e02d4036862b0c46179c0df80b7029218b41c183c707820b7c1e4893d0c4a0d9410e8741046212fc1cc8536846309940ebc69b0a09064e15f885d046d05a6118806d0c5605a41858635007a14dc31b84bf027a187c0df862d06b218944a381d682d301b4315819302d21892118c2550c41064e0c98231007a21cc31b83ed1476138c0eb862c84ab0a140c94231807a18d424e836503b9089e21b8431065a104437a4193840e01b431581e50d5d061e1648230828b0e0c01f407983e6061a036c079032601b40a1861e812718d42508637037e18b203ec1450d7101b631a825700f2188c2f3822b00fa01b401e8637009a18b404982450132075c318849708f6012431282bf0d11075e0c4849f0632128431a86e100320afc26785fb05be0ba412a8624812701e4250863501a2188c2f3817b012605f40c086310632127c3708019057e133c47185fb0fde0b7c17485590eb21892049c1f30466243c017811480db064c115863504ae180404f824504e6188c2f381d70c620604094828d0b3215741f980b301260354036802883af05ec03c86230bce127c12786fb0dc205f40f081d7057e238c1cb83930aaa142401e863709621a5a03ec22b0326095c147866d0b8a1724113818d015e096c122817b0c6a01e431185e7097a01f40d98631090e00d431281290c01096e047809f104a180212bc63504ae09b430f4257827a064e31080790326187c0d2808c832718dc03c8635037e18b4250852f04da023418c849f07c101e603c8621050a02d403c862106020e240f9820703ca08fc0f481eb0c6e0d24297897d10b6103430f828f064e00b415a87870c02054454e825e816b02d431a4079860218d431185e7027a187c248829b007a0a3c157866d0c6e096c0b08a4500ca138c0c681930a8601e4342841904ad0a6e31a8301092204f430f826d089e188c2f3803d0c6e138c0878321037e18940c4832314d614dc25f82650e960bdc1b5836312720cdc14d8626864714d44c5432189c618d42488365128e140c25f82130a6e0fb44a887ac86030c040468620860318c431b8635091a00f4420818d0c46179c09e861f009a039c17882c51456123c1b282f502f6131c18081f314a90c7e05483a5145200440f4431b834206ea0eac5e5005a17aa074c02d0c35025e1bc80970721012643d845d0e36116c26286bf087e0122035c0e900d5061e0c3806a827704ec035405980b201aa03cc07900d5002e0ea800a800b075400242ef83aa0bba063c0c700d50c4e4d5806a80df01bc03542f38dae01aa175c92100d50b762f6806a85b7106c03542cd8e2201aa159c2f300d50aae1ca806a854b254c035429f8e0601aa144ca3d00d509de426806a84c72a7c035425993a601aa127c6e300d50936528806a84931ce4035423993fa01aa11ac1d511fd08ce423806a84431a8c035421983aa12e20f7c1ef00d508463a3806a808b01140354043808601aa0f3c1e700d5072e0e5806a8403134403541ff83aa1362023c04700d507ce110806a839f07540e741ed83da01aa025c04b00d507c626b806a83d707ac03541e983e201aa0f2c4d500d506160c2806a8127024c3f341df851e170c33641db809a093a044c09f0a1214ac4508088839b02bc0628234838f10241ff8405079602a4015866d038e072602e81671185071e031805d0ee60a040e68328837306e448782b1056605ac0a8803d04da08ac3bb81f304e6071c34686370d3e1bb424e836512621eb4069813707da14dc10d84bf0da213f40e48249075a0ebc17f85c912ce0a7a0e4c4fd0b6a191c2eb8967127e13b20e3c04d038e18b431287e50435071e02681f30ace071c1f6840507fe1eb421b81330cfa213c2548328838f14dc25f821b0d061a541b285670dda10d420c849d128e13f4282819b09b6253410882170387072403541b9921e07cc0b58151007a09cc01685eb0ca61994331861f0372159c0e381c30caa12741b28325086e196c1f6857e838f187c37685670ca617ac32c858107ee1f1421b86ff06d6168c4ee41c38ca617ac12c83ed13c610c421b84a90832213a0dcc1b90cb20f2c1e7865b133e19520dcc3f7100a196c1e687ad0ca903a60f487db015e00bc00680e8833f0a2c0358185089e06a40c687db033e02bc1c1891e8353) (ReplayFast.packedGroup 6 0x14bc14989e5020e1d444438295148a0584070827902ea07142c78573088a08ec05f4035807a1b741368043009a18540a0813f0d9609cc11980cb051e19b406b85c9006a1a6405783cd01d5048e07e814b024619b40e6c1e70501066e17484a1090e10f41cf819b096613c20e3c2850ce9031e13885f90d321f8c1b28187018d04e634c87e30ff504de13888790d0e17e4142817d03b2078433a813d0d72197c1b188a314920b04280813702be04e432e40c384da030a0dfc2870ce9003609f80b901ca0034056878480a7014c07d8062819f033c06c41b9828e018a007c1ed001e07aa0d7c7e30dba126434e41ad821a02ac09d80470a6e049410080fd0651067e02380a50171063e19c890e82e304ec29b40f3879203cc186416d86ea23aa084c2350432111a02ec32700ba073c084416b8712002a0b4c32701fa073c1414165818618520b1c0fd0ee905661a7845682970114091401580220054092405f80be13aa08fc13b0fb904161e1814b0849012e02581e882030414080400d823e0032091c12300190496092800c82430484006414982ca0032022c0450019046e08d800c808f011c00640a5814a0032055c0ab0019051e0b6800c827f05ac006413b88120032025c04b001904c6205800c81fb03f400640fb81f60032097c9f7142d02ee1ff80ba82530a643b5412783e60b3208ec1e50275045e24e87c081030ddc04041118312262a086c40505d502ee006860701760a9204ac0950d71041e4be804282070eac178803b052225cc35d816707f5007e00e801f0fb617aa07cc879048a178c2db40f788862a42074c33f06dd0386098871c80d71b74016865f007a1cc402186dd005a197c136848702f6122401d804d09c61b2c07183cd03e606cc0c6847f00d5035e33a861506ca0bc43f185f90d0e00b432f80d707de0fd41fb800d053e0a3c136804302c2019c0b8823081af00b432f81f30bf21a1c2178437025e054415a828f0cda010c01a807502c209b4118829702e2023c45240cb80ca19b414f800d07ee018200bc36504de13f40c585f9016e137c11880c712ce057c4cb87ad06660472002c69906ca18542fc813d0cea01ec0218295110e003400280cb097e031c36080ab002d032e0f98258818f01540eb40178812005c1c282aa802f0e9c15f80110f82049c01180f9002e031a002c365000a0a1433a813d0cbe03dc39840058136027c002800c80eb0fbc03a40c3805a197a018c031133102e6093800c815b100c00640a784da02b2041c2c5058e190203ec185051101c6344865a80cf04dc2a2893080bf029c00640438dca1b6402184970922127436f869f00be1b1c277800b040d017e033861b0086127434f84970dbe124418c848900be09b4115809f048a05ec233824f06aa0afc00c828505161c84267867b001a088c4dd80fd05dd010e033861b00be09b411585ff00fa091408c8043030205f400580f703c20dac1b281870cb9010e02f822b00ce186c03e826d048a05ec34685ff00860034143841f0cf607cc12680830dbe01c416e86c6810709b4115824502b6036c23680b3083e04640bf80b907e615242a785cb04a6156c09f836b0051010e02f80670c3601f434685ff008602e436f8083153208fa05cc11904da08ac12280b5825215d40bf818700aa17dc2ee80d680ab057c4b387ce8087017c033861b00fa09b408c85ff0d8e010c38286df097e061c02a808d82be259c06d405580aa1a6c3fd407d8486019c30d809f0d8e026c006808f0016010c36f870505b612fc47d877080db0b6434440678db201b4005806680df0ad4147866d006a0a5a033c06d0d8e019c36f81e5040e1aba036c06d057e0854006807d053e05ac03782b280fb019c36f805f04da01b415f8215001a05ac046887307da0e5c3d5808f0da20734413406d80fa003403386df0106017c0b5808d099e02940364093805e0a5a046c0670dbe29744dd816b050a29dc33d4083847e098c2f8407d80ce1b7c02f824701421cc4143828b02f619ec0f981e503d207ac0e1808280db112440e8463035a06bc15a828f052d019e036800d092e019c363807d0d3e0b141a187c10046023203ec06d001a019c363805f04da08ac24b844f0d1a17fc178803b011a060450e84c70196091443d8459057e0b1c04c843f0d1201f4368408d82d6017c14f828f014a0a5a036c0670d8e017c24b844f0d1a17fc05083f7100a1c64488873107221b4415f817f02aa1a22033c38900ce002e145800b0019019e033800d0812029c0b5829f00de0564090814700221dc4081406783e6017c13682870cf6019c34f81b906ca0ad41ef828f0cda1cc42e2803501c1019e24b81f30712113c02f826d04561a3417883cf00b2067c1d58067035205ec122887b0e5e0444086822680cf016401d81f300be09b4123818d08fe030c035405983e6121c02c405f8cca017c09e867b00ce121c14281f30d61017e332805700be1b7c34f86650d1a17fc033813d01d219ec138822d050a07cc03d8129001a1b1c332819d05b60cbc0b1405f80be019e033866480bf06943324043881208fa01fc0a110f100360068601005a187c0b4808d0c4218d4036862b0c6e06fc31681c704350036006803f00790036068805f001a010a01fc63501a2017c0b4808d0c4218c424b80b500da18ac31185e7051e)))) (q (q (ReplayFast.packedGroup 6 0x226405f887b03c5048608c81370486048209cc13f020904de0ea826d003d048604c803d0232010c0028497097601d443d80bf00920b1c0f14119807a0e24006411380ca2772083c005017e04642ba410583e608cc147866d04a21712080c1f3024101de002817f00860fcc2a486b90d92137c0b0887709fa01dc32b40f9817e010c002843b09c61bc40e840b1916a02c40b086b881db08cc0ce82a7055220b2074c3e3020a0ef205cc0bf008614ac29781e2808f04c4089400d808602fc0f9800d000a1a2c2fe86c501ea015c30c804701d21e7c0ae809f041a1b3c07683ed07de0fd407c8679017205ec08040b98096093405c4101800a02fc3d2828d0982167c34b40f9910e15ec17c894d08522312076c9f5000903a634e8487017e032e0c281f3006606f2023c0bf001a186407a86c50bfa1a2c0f9800501960274245826b0f8605fc02340cb8086186405f805701ea057404f820d0f861b3c0bd804b020e19e412688310173271c07e838707d614dc2118123014b051c158806303860a02023c3f710d605541cb400d8d8a001406587a305e202fc0f9813f056a003409f866d05460294022812701d202e2006c0bf06ca0bc40d78005058a2a14006404191c6010c29780bf000a010452686b8801b0294023800c81971a7405f86c500b21a74021802d017e07cc01d80ed0e2a1054402887d027e14bc15a8679019619b4184813881db010c07680bf03e6001440286cf01f205ec54081a881f303b405f80f3097e0a1c33c80f9039200ac031866d03860a0429b83e5020103e60f9823881e725e400240ed827e1a7401d80a501d903662b285530a9216240cb89f8819b121c27b8485068e083c27840bf817e00140c08851001502fe05f803c802709c400940bf81b2001405f80cd0caa060409e802d001619a4305822d01f1033605f80cd0015039632c80f30cb5033600280d9098e06043b180170a2a116443d850f019a0394241804f01f309c44d840e58bd6206c07c8604819b001406c80170302131c0218203057e14543b180d103aa01d431785ad05ca269406640bf8016001426380d9002e010c28a80bf048e06041368731003e026403a813681b305ac36280d90d3a0d0c00240d9851600f40b580e5000a03440c0805701b1039630c804302c6121c0a880e482c7266c00241598b5a16c42da85570a56106443e40e5827e00ec36286cf082a02944c080e482a30ba430c83ab0e2a040c01d8310817f0fd426580be81f3027c526809f01f105062da8656810b055c0af842d010904e60228352826f08bc22c88cd0d51048624389728237035405985f70a9a02341b580d30d9104661168a58822b007c05a4113815a22f2017c3cb145200bc0e480ed0d76045448740bd890e02f4487821f031d03ee0a481b881ef00b432c40eb8076121c38b80bd12ca1aec0c740e187ee027404b811281b303d40ae85cd0f85035e0178a290379033601680708197082c18d40c78de6115a040c047030a07ba003c2c5010223b41fa80068187125c16283650102045c17d802505ce15b42d786c9031503061fb880508da20ac4ef85d302fe030205ac09f04e2125c1158731023202d205fc2c711d90216170850480d7033412f40358d9e05b43624017892e0012009c22f1361001e162849b02b10016002828b000a1b7401e80430d0e17e4003827101360a1c33a846d015e04f432f804d03b61f0c05986cb0d82060c0b98013028a138c07b4013808617e401e8687000e001436e82870cea04f432f81db0d8204340f9827101361f0c0bd824d06520ffc29b84bf02b6159c34c87e3002d001e00281bf00861b7401e8615005a197c02686cb03e6001400386c107060f2c10d8535063d001e13981f30c2a030c05083f70f7e05ec06580d70d3201ac4b94005800e197c002813d038d0016003865f0dba010c01a80d104e2004c33a80850d8204ec0f9800503a60ad40a88147029206ac03187d1033202bc06a80d9011e008c1d383a3060e06ea049c13b01561f5a042c6dd008600d4009867504e20344003865f013e07cc00281d3056a05440a3814901aa02bc3e84005800e197c36e803d0fc60012029c53503d2046c022824a8027001c32f8775047a0214108816301f6072c0298221065201140a381310096004c05c403582ca001e0038537015a1b74136803d012600d4005809f0f860fb4098839710a60ca42548136800f00d436e826d007a010c049800b013e1f0c05b81e10d0e21e42fc81d905fa04e4243804d0d960ba429a80bf03fe0d2c1a28341061e008c3e78151000e02e205fc4b50966185a049c035038e18540528615008600f436e8035009a04fc36585df0c2a01bc1f6813f0d321f8c1b2896f03ba14ec049406f827e048407d86bb00dd00d602186dd007a0134365826d0d0e17e401a80b7017e1b041c181ad0cea14bc14981070ea20be414a8a4502c2128418180af109e103c1e483c70d321f8c16f87411462277419a8230817f1b74021803504da1a1c2fc809f0f8602fc33a89e50ea205cc0598182817f1b74136803d008600d404f87c302f602dc02686cb04e60a342cc855d03e609340258329070e02b407e83eb0a6e103c25f8123018e054417880db12c600a2025c1f1009500d602186dd007a0134136822b0c2a050405f80350ce902fe01e8043009a) (ReplayFast.packedGroup 6 0x91c05f8497027a19bc4438295003610ec42084e3055a25b408781d10d9216241c080010329006e00980bf03e6006c3ee818500a5006e0098003000e0674021813d0cde001400e803d092e0a5444380bf001217cc06881d10092136c34d86730a0a0c5c1b280230d26121401040038086001400e803d017e005c00380030a5e0a54443801b0876138c3da887d14f2043c0e884c50982236c42b835102be1eb200dc043003a00f405f80030026034400d83ab10d20a3c010c1f3033a0082025c9670071006e05f800302e208040f884bf0026010c00e803d002e221c14a8009033a01242b6804b003617d4049877f0bdd012e01e80bf00861a6c33983d706510126032815f12ce1a440674023807a010c1478691148a044a001c043017e00f4002813b002e000c21d84e30f6a29e401184150eca280c1d881c1006e1f740e84023808600f4271810f002e001421d8a7915221ed429b84bf128e1d2c27f82e306c60dac0fa8158800702fc009801d01a2000c1d5813d03e6067407682b10041000e05f801302e208040f884bf0086007401e8017007e024c020836514fe13f4282800309be084c0bd813d139206741eb81b3004600e2020c13d0cd100fe09e8670802700fc331803f0bfa02fc01f80130082010c00e803d0012012410081f100860a4c29780bf13ca1d4414a82f902c202cc20783290faa03bc46c81750b21012601f81710025010609d86790a6e09dc055812301fa0ac40e68124807f007401e8043000a001c24b803f0be6196413780b7008203e40c3804913ca05dc0d840498086001400e803d092e001c01f865904de01040c380b70be603e4001804902fe057c06c4041803a0014003826f008600f411585f3097e131426080410cde14bc17c875101661762020c0bf000e14dc0408046807f010c002801d007a125c05f813b007e09c400f811f008214bc14a888703a2138c26f804b02fe06c402a815f0aca1a6c2a4867301e20dfc4484055807a1eb4028404b800a09c4021801f017e20dc22c845d011e10fc15f81b10ee20bcc29b4041823e001400e803d092e09c400f80bf000601240bd817f02be055c020818701f2036201fc043000a007401e8497017e047c138801f010a0124297822d052a221c0e884e309be012c0bf804500a20d9449880d30a0a105401f4051807a010c003865501ca105418e837d025d012e0028271008600f424b8007106e288c22c845d0122176421f893110a901260218005003a00f424b8271003e02fc001817b008202dc07c8044808307cc0208650808b00140bf8271008600f424b80bf016e061c08d80d903a202441b58549086a161c29d8abe800709c400280bf106e11641468091087e000a01fc0c90071008615a814900d5007605f8007007a010c01f801d005a183c027813b0a4e043429b861104020ab405d8328803b00fc05f80070086007430786050276043429b8201065225f405d401d807e0014010848d007a010c05f8007027e00742f98659009a2104119897d01ce063433782f10cda0bd4022807f06a500fe01f8483005a013a01fc0bf007a010c0028021007e04ec00e8605021a14dc02682010c220ca425080df017500fe0108017007a010c05f80070c1e196409f804d0d7a08ac13681f304660a3c0b08a450b8a063406686930072008c14b8799036500e601e8365000a0bfc08b82e7058601a2010c6190026007609d80bf027e067a009c6c5000f00e41c480d1146600fc01c80430232001401e8007003a008402887ff13ce24f402d80c30bdd001e01f82470072010c08c8005007a125c03a800707ee056c04e886b0e3201843e286ed0a221bfc009894d0a7e168c0fe81f703f621dc27f80e108aa2802009c0430232001401e8497110e0a5403a80bf0d3621dc3234007807a04640028497008601d401f8039017e09c404f8107149a0154009866b02fe114409e8049129a001c14a81d080930014021803d149a01d401c81570161001e002803d017e04640218497000e19a403a803f0abe253420a81d109fe19c4270805a807f00e408c8005007a012c024803f0bd5012e5258038809300e408c8005007a09c405a80c1017e001401c803d023202d40f98043092e027c526827100ea041c02a80130cd605ec22880410ca214bc14a8887047610aa020c04b049a21b405680fd0a6e048c0a480a4807f09bc08a403980860464002803d092e00e41fb8061119e025c01f80a1149a0e443e2850d0dfe010412381d5129a10ac29f8295006e050c08540418232001424b8039007a010c1fb80a10f8a1bfc1cb82bf0722143452688050f4600fc03088cf012e04dc4a6842b0a7e00dc14c860500e2195201cc041007a046402180490072013c09e85270c0e0ab43084049805a01060218119000a00f409b80bf024214bc14a8887115e01d4024808302f605fc05c8605027e08cc147886702c2150408089f30081020e0218119000a00f424b8137024214bc4578049045a02fc398871b048a181415f82c5027e08cc053828f10ce21a40384049807a04640028497008601d42978099048621ec1c580830091048608c8137017e04840a3817b017219440f9824d009621b405680fd0c0a04fc119814b0cd902e6002803d0232125c43c8a4d113201dc05c88e308a208220a3c005007a046424b8879149a)) (q (ReplayFast.packedGroup 6 0xc600080070922138c005809f050a008c328800d00620fb4019c0e31055008e000849104d1001e002803900b6001c0568002803b0a1c338401b800a0e24005805b021a00e41ff80028033002c03d4017851601c200ac0050d9e006c081400f800a07cc0c281b5125a066434880fb0465003600d800101fa0c9c002805d0d7600cc0db81a1046a2762003c185000a07c40034003801a0ca2000c003007a000400789bf00c9003e00080650516014400a88310042003a00ac537004e03f400d8014801f012c01140018002010a003c007001d000600b801d12960574032826d0cb217ac32980010cb600640538a3b07da0fbc1fb8537097e01a200cc01d002e057413686590bd6194c000865b00ea0bc420a89a511460152000c4a100020064053401780f2021425f8017004201ac02480d1009a17ac329886d05160f5c03480530cb501a620a89a513ce228c02a849d06ca24c4167818b02561a9202ac0a305ca137c03440538942000432a8019893a0d9400d8018809b01e402680d100d6008400b84bf0096007c145805314220ca41eb80550d2a12741b28067059e061c27e86a50105014e145804d01a21284029849d06ca019c167818700321a942b6817b086e0bec1c6873080a7012c02884a1011600041948669015a020435d8052809302140358021002e01e4024860510da027c14580ad050a194407e807d045209140bd8014809302140358021002e01e4026807f00da0ca4145809f015a1f0c142817b0ce203f400ac015009101fe042807f009a01ac0108017097e007403c8051003e28cc1458089093a0d940338075030e0b3c27e856d12822532044c01d1466012c250808b0c160ca4334809f07ae0e1c05680fd0f860fac0be80890212103c1308540810b012c0288022810729244a64081870e05340b380c5084603fc0a7405380a2014a03fc04b033501f60b480fd05a5009629b8025002e0ca202fc13b00bd01ee09d805a80f3002c032401980a2012c00c406d8346181200ec16b00c9006600c807900390006036800080f3064c000407784c60002038c079000101ae0f2800080cb093c0004061823a000202dc23f00010166189800080ab05e400040538ad60002028c49f0001006600c800080970c6400040498dc20002022c111000100e612480008063276c000402f8ed20002014c6af0001009e4848000804b21cc00040238fee0002010c4cf00010076233800080370624000401789a60002009c4690001003e2358000801b1124000400785a20002002c4a50001000e0d2800180061a2c0108003007a003400b800f0006010c003803d017e07cc0008619000a1a7417a890d120e1b3c1e580a901ad001600180010c32000c0038717001e00140548030800b0bc41d580050086138c01e80bf03e624f4420810f05c606342d781a90d9205ec0794001800a003c001848b00021b3c01386790036004c34e4001807a107c000401b817e07cc1e483830002000c04d826b000a02fc245843b0f8605ec126835d0a6e0e8425f88fc801f003c00bc0030cc5003e0028001034e000c05f800703e6043400b8619015203ac1b7801b0ee209dc4e381cb001d006e05f801100fa049a00bc003007a000400b841f0d9d005e00180d1044a1a740d78013807a000c000815b0bfa1eb41f68537097e00f41b28001013609ac0ad8043017e036c0a980250461000e0018013057a0aec021896d027a199a009c0030572010c002893d0006194c0098609000e1a04021803d009a006c34140138006010c01e8653009a1a0c0038681056e0ae4002800104de11b40578017127a0514491867c8007001c009801d01ee001c00e85f3002600f40218005000202fc0268003091a210427180e703e606340c8810f128e06a426084c502f602543984003807a001c00e80130086013435e80230d260d941368005002e17cc00080670482000c36485af05ce0bec22a83df0e61008e05f83cd0076040417484870621007600e802d002500760098043000a02fc00e826d004500760098043000a02fc00e802383e6008c420818d030a06a2011c03d008602fc00b85eb0002016432a83250036196a00ec03d0086001400080bf009a007421d848d003e008a00ec01f0039009e1438000803b004c0028043007a005c00d804d01a2000405480bd003a1a5200dc383015200ba009c001000e006c3078913050e19bc009813d0cb1004e01e800102b6010c2b3827108da001c2f980050e6202cc009401b80360086000813d00f5006e01e8043000a006c05f80170c0a01342f28001004210ec011c4e301ce1bc41b2894704ea12fc18282ca804300f440d8043000a006c00b8605009a18442f28001044a182c00ec36500ce090400184bf09821b2429b80390aba0fb40308026800700f41b28043009a02fc27e80030461006e40d8001007a005c0ad809b01b6007c00280070dda008400d801d011a10ec0634021807a00040ad80430dda159c1b289310f5a009420c83ed129a26b429b401d807a00040ad86ed002e026c06d801f000a001c00d808d106e0114379817f11be014200dc03d008600042b38005097e1b2429b855d07da01840144013892e1bb403b400389be012a000c0010d16001c0008681057a0adc002813b002e1f7422b40018026015c00380030be600f402180050026) (q (ReplayFast.packedGroup 5 0x29fc2818437083201cc34d800103ea07dc133400b8002001432a80a712fa19a40f98185020a07ac0e1890e800700040038491000a000c0058585000a0a14020400b8002138c24885850c16195404f802280070004003800b001a24341b280030f6e021c01040038712000c0438012801b00143058003050e0102005c00100b60fb400384e30922298c0ae801f001a0d943d6850300e6002c302815b00050036002860b0caa076c001400b80ce04a434d4007800e091c00680f70002001400686930d8a125400382ed07aa138c486836500161af4281805b0a4e084c074851b00c10036003802d000e091c07a8007000204f4006871f128e12fc0b8801d0a4e013c0ad82ca801b001402082870031001e0038001000a003c34e86c5121a0034367890700be0c5405480010796001417684eb039200ac1ae80e900c614644e7400f8002138c002800f0d2617cc3408659092a09b41b2897d0012140c337805b030a04a41f68139060a1eb2007c00b001b01ac0c2802880130004271810f06ca251c28184e50992130c10b81410d09001e00380090c32056c0058005001a1a72004c15d000e001400486930c1e002c0ad800d8fca016a004c001000a002432a8605128e056c3ef87ac8013000400f897d0016000424884e3000a016c08681f3030a0fb41ff800906ca1eb4281812906090026194824d0cd1001e00380190d89001e00084e302ba00142488a63003e0064349865907aa183c12e8365128e019c1ab8503097e0a6429b83ed008e1eb44b784a902be215c264869a800b00f4003802d0012001400d86c5001e1b3c40289bf001a009c022400f800e0eac00a400980e2001a002c007005a001c0218017000200ec002813f0e9e0c6c10984e3092213fc25f8044800f00f4021801b0012003c00386190d8a0fdc01a40078002003c0048007048e008420a8491055a21f4283852b0a5a280c53c8a110eca04d401b85a3109e281a010c287007d003e004800700ae000412384e309222844087800f00421054156816f13ee1d944788a0303fa04d414e852b040a0b542d04021850a00fa009c6bd00061842004c00700ae001c293804f0026000427184910012043c531800f0016027c438802107da0fd429b84bf0e960234216842701aa150c09a855e804300042488032800f006c0ae80210026001c0128027001a26fa012c5cd0d8a14dc1f688310f3600ba010c0210027001414580ca8007027c035805b07da02b4098882b072e05ec15f8003002500860008491003e138c0878a63000e00c4302860f12fa181c006802507da04c409983290952008401782bf071e14340ee86f1109d) (ReplayFast.packedGroup 3 0x1e80430006001c016800b0cc60004002869d09261a2c2fe8008801700b4000806b03e606140f5847f01b9001e000800500061a7400386190016124c2c2400b800a1a741b287b700b620c40f9818500ee004402c40038002001c271849114c6000c005800f005a0032007c00109c6043c1b2894714fe140c27284c90986085c342864710ae04b4498400d8002138c087849114c600142f780a70caa0a2c4be80230cd2023c04c806f07da04c40568133065212a40068363109e184c378400d8002124427181dc801701ac02d83ed001a00b4005400d80021244271836512de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2418798 : (runProg 6 (evenMask 217) (s2418798,get4 s2418798 0) p2418798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h56 h58 h59 h64 h66 h84 h92 h96 h122 h125 h126 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2418798 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1149 7),Z2362,Z3939⟩,⟨(R u71 Z370 71),(R (R Z1497 u94 94) u125 125),Z2643,Z4085⟩,⟨(R (R Z647 u69 69) u73 73),(R (R Z1844 u44 44) u164 164),(R (R (R u56 Z2883 56) u64 64) u184 184),(R (R Z647 u69 69) u73 73)⟩,⟨(R u26 Z882 26),Z2086,Z3470,(R u26 Z882 26)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 (R u84 Z1219 84) 96),Z2408,Z3964⟩,⟨(R u26 Z459 26),(R u96 Z1580 96),(R u84 Z2677 84),Z4114⟩,⟨(R Z701 u94 94),(R u101 Z1892 101),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z701 u94 94)⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2164 u122 122),Z3608,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u66 Z284 66),(R u30 (R u26 Z1294 26) 30),(R u57 Z2499 57),Z4007⟩,⟨Z519,Z1723,(R u56 Z2754 56),Z4134⟩,⟨(R u71 Z739 71),(R u101 Z1934 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z739 71)⟩,⟨Z1024,Z2219,Z3703,Z1024⟩⟩,⟨⟨(R u71 Z332 71),(R Z1389 u92 92),Z2579,Z4045⟩,⟨Z579,Z1773,(R u56 Z2810 56),(R Z4159 u124 124)⟩,⟨(R Z779 u32 32),Z2022,Z3375,(R Z779 u32 32)⟩,⟨(R u30 Z1094 30),(R u101 Z2304 101),Z3866,(R u30 Z1094 30)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u71 Z1171 71),(R u126 Z2374 126),Z3946⟩,⟨(R u1 Z398 1),(R u30 Z1508 30),Z2647,Z4093⟩,⟨Z656,Z1861,(R u57 Z2924 57),Z656⟩,⟨(R u84 (R u66 Z906 66) 84),Z2117,Z3501,(R u84 (R u66 Z906 66) 84)⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),Z1235,Z2439,Z3970⟩,⟨(R u66 Z481 66),(R u96 Z1585 96),Z2700,(R Z4118 u112 112)⟩,⟨(R u7 Z707 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z3050 u124 124) u127 127),(R u7 Z707 7)⟩,⟨(R u84 Z1003 84),(R Z2169 u122 122),Z3633,(R u84 Z1003 84)⟩⟩,⟨⟨(R u66 Z291 66),Z1353,(R u121 Z2519 121),Z4011⟩,⟨Z538,(R Z1734 u2 2),(R u56 Z2769 56),(R Z4140 u112 112)⟩,⟨(R u71 Z746 71),(R u101 Z1940 101),Z3319,(R u71 Z746 71)⟩,⟨Z1051,Z2251,Z3750,Z1051⟩⟩,⟨⟨(R u7 Z336 7),Z1393,(R Z2592 u122 122),Z4053⟩,⟨(R Z596 u92 92),Z1799,Z2817,(R Z596 u92 92)⟩,⟨Z795,(R u56 Z2030 56),Z3386,Z795⟩,⟨(R Z1123 u94 94),(R u101 Z2320 101),Z3901,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1177,Z2383,Z3952⟩,⟨(R u26 Z443 26),Z1565,(R u56 Z2652 56),Z4104⟩,⟨(R u30 Z671 30),Z1868,(R u57 Z2928 57),(R u30 Z671 30)⟩,⟨Z932,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3524,Z932⟩⟩,⟨⟨(R u66 Z182 66),(R u57 (R u26 Z1245 26) 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3974⟩,⟨Z494,(R u128 (R u96 Z1642 96) 128),(R Z2722 u181 181),Z4122⟩,⟨(R u7 Z716 7),(R u37 Z1908 37),(R u57 Z3123 57),(R u7 Z716 7)⟩,⟨(R u84 Z1015 84),Z2185,Z3651,(R u84 Z1015 84)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z1365 u59 59) u155 155),Z2551,Z4034⟩,⟨Z546,Z1750,(R u126 Z2788 126),(R Z4146 u127 127)⟩,⟨Z758,(R u37 (R u7 Z1971 7) 37),Z3324,Z758⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2270 u112 112) u124 124),Z3756,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z341 7),(R u26 Z1410 26),Z2613,Z4057⟩,⟨Z618,Z1818,(R (R Z2856 u120 120) u127 127),Z618⟩,⟨(R Z806 u112 112),(R (R Z2061 u112 112) u120 120),Z3424,(R Z806 u112 112)⟩,⟨(R Z1128 u94 94),Z2333,Z3918,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R (R Z1203 u20 20) u32 32),Z2392,(R Z3957 u124 124)⟩,⟨(R u26 Z450 26),Z1571,(R u56 Z2659 56),Z4108⟩,⟨Z687,(R u37 Z1876 37),(R u121 Z2938 121),Z687⟩,⟨(R u84 Z948 84),Z2144,Z3601,(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u57 Z1253 57),Z2488,Z4000⟩,⟨Z503,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),(R Z4130 u127 127)⟩,⟨(R u7 Z725 7),(R u37 Z1913 37),Z3226,(R u7 Z725 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3666,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u71 Z321 71),Z1381,(R (R Z2563 u58 58) u178 178),Z4041⟩,⟨(R (R Z571 u44 44) u140 140),(R u66 Z1754 66),(R Z2802 u120 120),(R (R Z4152 u112 112) u127 127)⟩,⟨Z769,(R u101 (R u71 Z1997 71) 101),Z3351,Z769⟩,⟨(R u30 Z1087 30),(R u37 Z2278 37),Z3823,(R u30 Z1087 30)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1473 u157 157),(R (R Z2619 u59 59) u179 179),(R Z4062 u124 124)⟩,⟨(R Z625 u5 5),Z1831,(R u56 Z2865 56),(R Z625 u5 5)⟩,⟨(R Z833 u145 145),(R u57 Z2074 57),Z3445,(R Z833 u145 145)⟩,⟨(R u7 Z1139 7),Z2344,Z3927,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u71 Z1161 71),(R u126 Z2365 126),Z3941⟩,⟨Z386,(R (R Z1498 u94 94) u125 125),Z2644,Z4087⟩,⟨(R (R Z651 u69 69) u73 73),Z1846,(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z887 u2 2) u20 20),(R u121 Z2093 121),Z3472,(R (R Z887 u2 2) u20 20)⟩⟩,⟨⟨Z141,(R u84 Z1220 84),Z2421,Z3966⟩,⟨(R Z462 u2 2),(R u96 Z1581 96),(R u84 Z2683 84),Z4115⟩,⟨(R Z702 u94 94),(R u101 Z1895 101),(R u121 Z3039 121),(R Z702 u94 94)⟩,⟨(R u84 Z997 84),(R Z2166 u122 122),Z3610,(R u84 Z997 84)⟩⟩,⟨⟨(R u66 Z285 66),(R u30 (R u26 Z1305 26) 30),(R u57 Z2503 57),Z4008⟩,⟨Z525,Z1724,(R u56 Z2757 56),Z4135⟩,⟨(R u71 Z740 71),(R u101 Z1935 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z740 71)⟩,⟨Z1032,Z2220,Z3742,Z1032⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1390 u92 92),(R Z2588 u122 122),(R Z4047 u124 124)⟩,⟨Z590,Z1787,(R u56 Z2811 56),(R Z4161 u127 127)⟩,⟨(R Z782 u32 32),(R u56 Z2025 56),Z3382,(R Z782 u32 32)⟩,⟨(R Z1099 u150 150),(R u101 Z2307 101),Z3868,(R Z1099 u150 150)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u71 Z1172 71),(R u126 Z2375 126),Z3948⟩,⟨(R u1 Z402 1),(R u30 (R u26 Z1517 26) 30),(R u56 Z2648 56),(R Z4097 u124 124)⟩,⟨(R u30 Z658 30),Z1864,(R u57 Z2925 57),(R u30 Z658 30)⟩,⟨(R u66 Z909 66),Z2126,Z3505,(R u66 Z909 66)⟩⟩,⟨⟨(R u66 Z178 66),(R u57 (R u26 Z1239 26) 57),Z2444,Z3971⟩,⟨(R u66 Z484 66),Z1590,(R u37 Z2703 37),(R Z4119 u112 112)⟩,⟨(R u7 Z710 7),Z1905,(R u57 Z3116 57),(R u7 Z710 7)⟩,⟨(R u84 Z1008 84),Z2170,Z3635,(R u84 Z1008 84)⟩⟩,⟨⟨Z293,Z1358,(R u121 Z2525 121),Z4012⟩,⟨(R (R Z540 u67 67) u73 73),(R Z1735 u2 2),Z2772,Z4141⟩,⟨(R u71 Z749 71),(R u101 Z1941 101),Z3321,(R u71 Z749 71)⟩,⟨Z1058,Z2253,Z3753,Z1058⟩⟩,⟨⟨(R u7 Z338 7),(R u26 Z1397 26),(R Z2593 u122 122),Z4054⟩,⟨(R Z597 u92 92),(R (R Z1813 u67 67) u97 97),Z2821,(R Z597 u92 92)⟩,⟨(R u96 Z796 96),(R u56 Z2031 56),Z3388,(R u96 Z796 96)⟩,⟨(R Z1124 u94 94),(R Z2325 u125 125),Z3905,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1182,Z2385,(R Z3953 u112 112)⟩,⟨Z444,Z1566,(R u56 Z2653 56),Z4105⟩,⟨(R Z674 u142 142),Z1869,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z674 u142 142)⟩,⟨Z935,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3545,Z935⟩⟩,⟨⟨(R u84 (R u66 Z183 66) 84),(R u57 Z1248 57),(R (R Z2459 u64 64) u176 176),Z3975⟩,⟨Z496,(R u128 (R u96 Z1652 96) 128),(R u101 Z2729 101),Z4123⟩,⟨(R u7 Z720 7),(R u37 Z1910 37),(R u57 Z3124 57),(R u7 Z720 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2188,Z3661,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1366 u59 59) u155 155),Z2557,Z4036⟩,⟨Z557,(R u66 Z1751 66),(R u126 Z2796 126),(R Z4147 u112 112)⟩,⟨Z759,(R u37 (R u7 Z1973 7) 37),Z3325,Z759⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2274 u112 112) u124 124),Z3769,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z342 7),Z1447,(R (R Z2615 u59 59) u179 179),(R Z4058 u112 112)⟩,⟨(R Z620 u5 5),Z1819,(R (R Z2857 u120 120) u127 127),(R Z620 u5 5)⟩,⟨(R u1 Z814 1),Z2064,Z3425,(R u1 Z814 1)⟩,⟨Z1129,Z2336,Z3921,Z1129⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u84 Z1209 84),Z2394,(R Z3959 u127 127)⟩,⟨(R u26 Z452 26),Z1572,Z2661,Z4109⟩,⟨Z693,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z693⟩,⟨(R u84 Z950 84),Z2147,Z3602,(R u84 Z950 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u57 Z1254 57),(R u57 Z2490 57),Z4001⟩,⟨Z509,(R u37 (R u1 Z1677 1) 37),(R u101 Z2745 101),(R Z4131 u127 127)⟩,⟨(R Z728 u143 143),(R u37 Z1914 37),Z3231,(R Z728 u143 143)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3670,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z322 71),Z1384,(R (R Z2565 u58 58) u178 178),Z4042⟩,⟨(R (R Z572 u44 44) u140 140),Z1755,Z2806,Z4153⟩,⟨Z771,(R u101 (R u71 Z1999 71) 101),Z3352,Z771⟩,⟨Z1089,(R u37 Z2290 37),Z3824,Z1089⟩⟩,⟨⟨(R u71 Z362 71),Z1490,Z2630,(R Z4064 u127 127)⟩,⟨Z628,(R (R Z1839 u44 44) u164 164),(R u56 Z2866 56),Z628⟩,⟨Z864,(R u57 Z2076 57),Z3446,Z864⟩,⟨(R u7 Z1143 7),(R Z2353 u62 62),Z3929,(R u7 Z1143 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R u71 Z1167 71),(R u126 Z2372 126),Z3943⟩,⟨(R u1 Z389 1),(R u30 (R u26 Z1505 26) 30),Z2645,(R Z4089 u112 112)⟩,⟨Z652,Z1852,(R (R (R u56 Z2885 56) u64 64) u184 184),Z652⟩,⟨(R u84 (R u66 Z902 66) 84),(R u121 Z2096 121),Z3488,(R u84 (R u66 Z902 66) 84)⟩⟩,⟨⟨Z159,(R u96 Z1222 96),(R (R Z2432 u112 112) u127 127),Z3968⟩,⟨(R u66 Z477 66),(R u96 Z1582 96),(R u84 Z2689 84),Z4116⟩,⟨(R Z703 u94 94),(R u101 Z1896 101),(R u121 Z3040 121),(R Z703 u94 94)⟩,⟨(R u84 Z999 84),(R Z2167 u122 122),Z3613,(R u84 Z999 84)⟩⟩,⟨⟨Z287,(R (R (R u26 Z1312 26) u58 58) u154 154),Z2511,Z4009⟩,⟨Z526,Z1726,(R u56 Z2765 56),(R Z4137 u124 124)⟩,⟨(R u71 Z742 71),(R u101 Z1937 101),Z3317,(R u71 Z742 71)⟩,⟨(R Z1046 u5 5),Z2221,Z3743,(R Z1046 u5 5)⟩⟩,⟨⟨Z334,(R Z1391 u92 92),(R Z2589 u122 122),(R Z4049 u127 127)⟩,⟨(R Z593 u92 92),Z1788,(R u56 Z2813 56),(R (R Z4166 u124 124) u127 127)⟩,⟨(R u96 Z787 96),(R u56 Z2028 56),Z3384,(R u96 Z787 96)⟩,⟨Z1105,(R u101 Z2311 101),Z3895,Z1105⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u71 Z1174 71),(R Z2377 u112 112),Z3950⟩,⟨(R Z410 u137 137),(R (R (R u30 Z1524 30) u32 32) u62 62),Z2649,(R Z4101 u127 127)⟩,⟨(R u30 Z664 30),Z1866,(R u57 Z2926 57),(R u30 Z664 30)⟩,⟨Z917,Z2135,Z3506,Z917⟩⟩,⟨⟨(R u84 (R u66 Z179 66) 84),(R u57 (R u26 Z1242 26) 57),Z2450,Z3972⟩,⟨(R (R Z489 u73 73) u90 90),(R Z1605 u127 127),(R u37 Z2712 37),Z4120⟩,⟨(R u7 Z713 7),(R u37 Z1906 37),(R u57 Z3117 57),(R u7 Z713 7)⟩,⟨(R u84 Z1009 84),Z2181,Z3644,(R u84 Z1009 84)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1363 u59 59) u155 155),(R (R Z2537 u81 81) u97 97),(R Z4014 u124 124)⟩,⟨(R (R Z541 u67 67) u73 73),(R Z1737 u2 2),(R Z2778 u62 62),Z4142⟩,⟨(R u71 Z751 71),Z1958,Z3322,(R u71 Z751 71)⟩,⟨Z1064,Z2258,Z3754,Z1064⟩⟩,⟨⟨(R u7 Z339 7),(R u26 Z1398 26),Z2594,Z4055⟩,⟨(R Z598 u92 92),(R (R Z1814 u67 67) u97 97),Z2832,(R Z598 u92 92)⟩,⟨(R u96 Z798 96),Z2033,Z3390,(R u96 Z798 96)⟩,⟨(R Z1126 u94 94),Z2329,Z3907,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u56 Z1186 56),Z2388,Z3954⟩,⟨(R u26 Z446 26),Z1568,Z2655,Z4106⟩,⟨Z679,Z1870,(R u121 Z2936 121),Z679⟩,⟨(R Z938 u20 20),(R (R Z2142 u58 58) u170 170),Z3551,(R Z938 u20 20)⟩⟩,⟨⟨(R u84 Z184 84),(R u57 Z1250 57),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3977 u124 124)⟩,⟨Z497,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u101 Z2732 101),(R Z4126 u124 124)⟩,⟨(R u7 Z722 7),(R u37 Z1911 37),(R u128 (R u126 Z3198 126) 128),(R u7 Z722 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3663,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1378,Z2560,Z4038⟩,⟨(R (R Z569 u44 44) u140 140),Z1752,(R u126 Z2797 126),(R Z4148 u112 112)⟩,⟨Z762,(R u37 (R u7 Z1974 7) 37),Z3327,Z762⟩,⟨Z1076,(R (R Z2275 u112 112) u124 124),Z3810,Z1076⟩⟩,⟨⟨(R u7 Z343 7),(R u30 Z1450 30),(R (R Z2616 u59 59) u179 179),Z4059⟩,⟨(R Z621 u5 5),Z1822,(R u56 Z2860 56),(R Z621 u5 5)⟩,⟨(R u1 Z823 1),(R u57 Z2067 57),Z3427,(R u1 Z823 1)⟩,⟨(R u7 Z1135 7),Z2340,Z3923,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1210 96),Z2401,Z3961⟩,⟨Z453,(R Z1574 u32 32),(R u56 Z2664 56),(R Z4111 u124 124)⟩,⟨Z696,(R u101 Z1889 101),(R u121 Z2943 121),Z696⟩,⟨(R u84 Z952 84),Z2148,Z3603,(R u84 Z952 84)⟩⟩,⟨⟨Z247,(R u121 Z1274 121),(R u57 Z2493 57),Z4003⟩,⟨Z512,(R u37 (R u1 Z1678 1) 37),(R Z2748 u125 125),Z4132⟩,⟨(R u71 Z733 71),(R Z1931 u166 166),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 Z733 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2217,Z3689,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z330 71),Z1386,(R (R Z2567 u58 58) u178 178),(R Z4043 u112 112)⟩,⟨Z573,(R u66 Z1758 66),(R u56 Z2807 56),(R Z4155 u124 124)⟩,⟨Z773,(R u101 (R u71 Z2000 71) 101),Z3353,Z773⟩,⟨(R u30 Z1091 30),(R u37 Z2291 37),Z3825,(R u30 Z1091 30)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1495 u94 94) u125 125),Z2641,Z4079⟩,⟨Z635,(R (R Z1842 u44 44) u164 164),(R (R (R u56 Z2880 56) u64 64) u184 184),Z635⟩,⟨(R u26 Z869 26),(R u57 Z2080 57),Z3449,(R u26 Z869 26)⟩,⟨(R u7 Z1146 7),(R Z2354 u62 62),(R Z3933 u124 124),(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u71 Z1169 71),Z2373,Z3944⟩,⟨(R u1 Z392 1),(R u30 (R u26 Z1506 26) 30),Z2646,Z4091⟩,⟨Z653,Z1858,(R u57 Z2923 57),Z653⟩,⟨(R u84 Z903 84),(R u121 Z2102 121),Z3500,(R u84 Z903 84)⟩⟩,⟨⟨(R (R Z162 u2 2) u20 20),(R u96 (R u84 Z1225 84) 96),Z2437,Z3969⟩,⟨Z479,(R u96 Z1584 96),(R (R Z2694 u120 120) u124 124),Z4117⟩,⟨(R Z704 u94 94),(R u101 Z1901 101),(R u121 Z3041 121),(R Z704 u94 94)⟩,⟨(R u84 Z1002 84),(R Z2168 u122 122),Z3632,(R u84 Z1002 84)⟩⟩,⟨⟨(R u66 Z290 66),Z1341,(R u121 Z2516 121),(R Z4010 u112 112)⟩,⟨Z529,Z1729,(R u56 Z2766 56),(R Z4139 u127 127)⟩,⟨(R u71 Z745 71),(R u101 Z1939 101),Z3318,(R u71 Z745 71)⟩,⟨(R Z1049 u5 5),Z2222,Z3746,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1392 u92 92),(R Z2591 u122 122),Z4051⟩,⟨(R Z595 u92 92),Z1791,(R u56 Z2815 56),(R Z595 u92 92)⟩,⟨(R u96 Z790 96),Z2029,Z3385,(R u96 Z790 96)⟩,⟨Z1112,(R u101 Z2317 101),Z3897,Z1112⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u71 Z1175 71),Z2382,Z3951⟩,⟨Z440,Z1553,Z2650,Z4103⟩,⟨(R u30 Z668 30),Z1867,(R u57 Z2927 57),(R u30 Z668 30)⟩,⟨Z928,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3521,Z928⟩⟩,⟨⟨(R u84 (R u66 Z181 66) 84),(R u57 (R u26 Z1244 26) 57),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3973 u112 112)⟩,⟨Z493,(R u128 (R u96 Z1641 96) 128),(R u37 Z2714 37),Z4121⟩,⟨(R u7 Z714 7),(R u37 Z1907 37),(R u57 Z3118 57),(R u7 Z714 7)⟩,⟨(R u84 Z1012 84),Z2183,Z3645,(R u84 Z1012 84)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1364 u59 59) u155 155),Z2541,(R Z4016 u127 127)⟩,⟨(R (R Z545 u67 67) u73 73),Z1749,(R u126 Z2784 126),(R Z4144 u124 124)⟩,⟨Z754,(R u37 (R u7 Z1962 7) 37),Z3323,Z754⟩,⟨(R (R Z1072 u69 69) u81 81),Z2264,Z3755,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z340 7),Z1404,Z2606,Z4056⟩,⟨Z599,(R (R Z1817 u67 67) u97 97),(R (R Z2853 u120 120) u127 127),Z599⟩,⟨(R u96 Z801 96),(R (R Z2058 u112 112) u120 120),Z3412,(R u96 Z801 96)⟩,⟨(R Z1127 u94 94),Z2330,Z3915,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u56 Z1198 56),Z2389,Z3955⟩,⟨Z447,Z1569,(R u56 Z2658 56),(R Z4107 u112 112)⟩,⟨Z680,(R u37 Z1875 37),(R u121 Z2937 121),Z680⟩,⟨(R Z940 u20 20),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3599,(R Z940 u20 20)⟩⟩,⟨⟨Z185,(R u57 Z1251 57),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3979 u127 127)⟩,⟨Z499,(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),(R Z4127 u124 124)⟩,⟨(R u7 Z723 7),(R u37 Z1912 37),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),(R u7 Z723 7)⟩,⟨(R u84 Z1019 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3665,(R u84 Z1019 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1379,(R (R Z2562 u58 58) u178 178),Z4040⟩,⟨(R (R Z570 u44 44) u140 140),(R u66 Z1753 66),(R u126 Z2799 126),(R (R Z4150 u112 112) u124 124)⟩,⟨Z765,(R u101 (R u71 Z1988 71) 101),Z3328,Z765⟩,⟨(R u30 Z1081 30),Z2276,Z3820,(R u30 Z1081 30)⟩⟩,⟨⟨(R u7 Z344 7),(R u30 Z1457 30),(R (R Z2618 u59 59) u179 179),Z4060⟩,⟨(R Z623 u5 5),Z1824,(R u56 Z2862 56),(R Z623 u5 5)⟩,⟨(R u1 Z827 1),(R u57 Z2070 57),Z3443,(R u1 Z827 1)⟩,⟨(R u7 Z1137 7),Z2342,(R Z3925 u112 112),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 (R u84 Z1213 84) 96),Z2404,Z3963⟩,⟨(R u26 Z456 26),(R Z1577 u32 32),Z2676,(R Z4113 u127 127)⟩,⟨(R Z699 u94 94),(R u101 Z1891 101),(R u121 Z2944 121),(R Z699 u94 94)⟩,⟨Z961,Z2156,Z3604,Z961⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R u30 (R u26 Z1293 26) 30),(R u57 Z2497 57),Z4005⟩,⟨Z515,Z1712,Z2753,(R Z4133 u112 112)⟩,⟨(R u71 Z736 71),(R u101 Z1933 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u71 Z736 71)⟩,⟨Z1023,Z2218,Z3701,Z1023⟩⟩,⟨⟨(R u71 Z331 71),(R Z1388 u92 92),Z2573,Z4044⟩,⟨Z577,Z1765,(R u56 Z2808 56),(R Z4157 u127 127)⟩,⟨Z776,Z2011,Z3372,Z776⟩,⟨(R u30 Z1093 30),(R Z2299 u173 173),Z3854,(R u30 Z1093 30)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1496 u94 94) u125 125),Z2642,Z4082⟩,⟨Z641,(R (R Z1843 u44 44) u164 164),(R (R (R u56 Z2881 56) u64 64) u184 184),Z641⟩,⟨(R u26 Z873 26),(R u57 Z2083 57),Z3469,(R u26 Z873 26)⟩,⟨(R u7 Z1148 7),(R u126 Z2361 126),(R Z3937 u127 127),(R u7 Z1148 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2418798 ok2418798)
