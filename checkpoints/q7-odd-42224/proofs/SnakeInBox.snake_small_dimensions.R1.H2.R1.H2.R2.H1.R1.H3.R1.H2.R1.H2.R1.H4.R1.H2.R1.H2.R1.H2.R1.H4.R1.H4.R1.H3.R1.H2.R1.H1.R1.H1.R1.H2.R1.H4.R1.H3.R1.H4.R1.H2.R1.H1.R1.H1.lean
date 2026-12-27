import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (lf 11476967587) (lf 44535120437257) (lf 62129856929839)) (node (node (lf 6198790635083801870468) (lf 123158187999296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222823) (lf 132505178579145) (lf 1728691)) (node (lf 204821) (lf 11216124826914795094032) (lf 53332690034775) (lf 3350935)) (node (lf 2214830101) (lf 532509) (lf 531485236082262054) (lf 3244383))) (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 647245) (lf 140203773485287)) (node (node (lf 9961593105864873607174) (lf 15435874371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 163830319898658) (lf 14430134419) (lf 17114783927)) (node (lf 47832447049751) (lf 132503030800529) (lf 8265145767599913156766) (lf 3162395)) (node (lf 6375596055) (lf 4362477601) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 1679437) (lf 62129655382064)) (node (node (lf 3288604689) (lf 15033172047) (lf 3288604689) (lf 3288604689)) (lf 130303739125901) (lf 119311441748167) (lf 69827243532351)) (node (lf 13745439023113) (lf 417829) (lf 9445746397715736690848) (lf 3309867)) (node (lf 35736342732825) (lf 811075) (lf 8255299691) (lf 1597447))) (node (node (node (lf 40133852274697) (lf 13087719478) (lf 40133852274697) (lf 40133852274697)) (lf 6715398561535624495238) (lf 647239) (lf 1007715)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 123159866572952) (lf 141304358904001)) (node (lf 7969822186296669536392) (lf 9076626847213796245654) (lf 55531981545509) (lf 3211591)) (node (lf 88521223381137) (lf 1026932878649893058) (lf 15906726117) (lf 16107044871)))) (node (node (node (node (lf 548899) (lf 92369446043676) (lf 548899) (lf 548899)) (lf 15235113123) (lf 43985364615176) (lf 69826438324327)) (node (node (lf 95117487743109) (lf 139650862661696) (lf 95117487743109) (lf 95117487743109)) (lf 101716705222821) (lf 132506252353737) (lf 1040503)) (node (lf 86321931657349) (lf 132503030849709) (lf 69825498701855) (lf 3326217)) (node (lf 10537361557) (lf 69823350956087) (lf 131407277777063) (lf 3342687))) (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 876635) (lf 8855513644349823500462)) (node (node (lf 1695889) (lf 17046683715) (lf 1695889) (lf 1695889)) (lf 11611234467) (lf 671764) (lf 1144050110474928310)) (node (lf 100615582834835) (lf 8855301943827497287824) (lf 6510329936) (lf 3178785)) (node (lf 10805829783) (lf 141300197695649) (lf 132506789388457) (lf 10200743943))) (node (node (node (lf 188423) (lf 1597612) (lf 188423) (lf 188423)) (lf 88858040197222780681601030) (lf 14027432133) (lf 132507191877809)) (node (node (lf 10805715085) (lf 15435874383) (lf 10805715085) (lf 10805715085)) (lf 1062944631225090188) (lf 9076798002144061571270) (lf 572024230804963390)) (node (lf 17593863946248) (lf 1499191) (lf 6778806307) (lf 3178813)) (node (lf 35736342700049) (lf 1859779) (lf 15906726059) (lf 13422878792))) (node (node (node (lf 79791760533807327459983364) (lf 117659958689846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1384489) (lf 1695943) (lf 811059)) (node (node (lf 14161240211) (lf 131956697071716) (lf 14161240211) (lf 14161240211)) (lf 16040452267) (lf 1827035) (lf 17248821441)) (node (lf 1270031589472165906) (lf 106115288719513) (lf 55531914428452) (lf 3342663)) (node (lf 123708011454621) (lf 56630687899719) (lf 132507057823917) (lf 85772107743256)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (lf 55528088969251) (lf 128107668906181) (lf 110621361578709332567638062)) (node (node (lf 112711552835717) (lf 1597519) (lf 112711552835717) (lf 112711552835717)) (lf 128104984289417) (lf 8855446076609906966672) (lf 8523800679)) (node (lf 1237015) (lf 106114751766697) (lf 123710025195735) (lf 3244303)) (node (lf 720662262378037388) (lf 69823216672799) (lf 9076870068535266394278) (lf 3309933))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (lf 1026913085091496068) (lf 1794253) (lf 1974385)) (node (node (lf 1695903) (lf 117661166649416) (lf 1695903) (lf 1695903)) (lf 15772016811) (lf 1761367) (lf 17248985325)) (node (lf 118209782161559) (lf 417811) (lf 6510215200) (lf 3326241)) (node (lf 14966579351) (lf 140750441873568) (lf 1080992019110461608) (lf 11274616839))) (node (node (node (lf 1237127) (lf 14362706006) (lf 1237127) (lf 1237127)) (lf 100616656707747) (lf 1679557) (lf 8892402629997261095088)) (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 3288719399) (lf 9076798002144061472918) (lf 140754603131118)) (node (lf 119307817394327) (lf 531458844581576742) (lf 15772459235) (lf 3309885)) (node (lf 87045020344130017658339344) (lf 4899512325) (lf 1941613) (lf 14362001415))) (node (node (node (lf 110510650499205) (lf 131953610063926) (lf 110510650499205) (lf 110510650499205)) (lf 26940786647049) (lf 53331750395977) (lf 2007267)) (node (node (lf 1677893651) (lf 139654083887216) (lf 1677893651) (lf 1677893651)) (lf 35737416622121) (lf 14698569883) (lf 3187075)) (node (lf 10537361555) (lf 105565532897432) (lf 8707908163813707907236) (lf 3260747)) (node (lf 123708011454609) (lf 127008023060679) (lf 15906676941) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 13892812828) (lf 1335443) (lf 1335443)) (lf 55528088969221) (lf 8560226109437932765320) (lf 132507192090799)) (node (node (lf 647185) (lf 15033172035) (lf 647185) (lf 647185)) (lf 8560118005452542083208) (lf 679955) (lf 7986798647)) (node (lf 47830836387863) (lf 132504104607917) (lf 140202833862815) (lf 3211543)) (node (lf 6375612447) (lf 1581121) (lf 9076870067985174806694) (lf 3285391))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 30239321546787) (lf 1794243) (lf 62129722499121)) (node (node (lf 5435957261) (lf 131954818023496) (lf 5435957261) (lf 5435957261)) (lf 97318390292621) (lf 531476438915366934) (lf 17181868268)) (node (lf 7895918115861830975622) (lf 12282388643) (lf 141302345490641) (lf 3309863)) (node (lf 35736342749209) (lf 1597507) (lf 1925227) (lf 12214255623))) (node (node (node (lf 13745036271621) (lf 16107536496) (lf 13745036271621) (lf 13745036271621)) (lf 127005875314855) (lf 1679501) (lf 1007735)) (node (node (lf 3025491222364862709779) (lf 126458199326806) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243495) (lf 119311441666201) (lf 17249067249)) (node (lf 119309428072601) (lf 100617327796375) (lf 15772442787) (lf 3178821)) (node (lf 106113677910173) (lf 125907840344261) (lf 1639371844329750604) (lf 15301640199))) (node (node (node (lf 92919001391241) (lf 109964048269376) (lf 92919001391241) (lf 92919001391241)) (lf 26391030824968) (lf 53331750363153) (lf 2023635)) (node (lf 1946361877) (lf 62126769446953) (lf 1843357) (lf 3260675)) (node (lf 14698111123) (lf 1458346) (lf 1892455) (lf 3211601)) (node (lf 2617548835) (lf 1646665) (lf 8855504637150434525356) (lf 10201194520))))) (node (node (node (node (node (lf 286725) (lf 126454038577176) (lf 286725) (lf 286725)) (lf 12013838499) (lf 43985364631620) (lf 69826572574823)) (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (lf 97318121824393) (lf 114912724066449) (lf 1108019663920054450)) (node (lf 237589) (lf 11216124835161333678096) (lf 69825498701915) (lf 3178761)) (node (lf 144131132739452940) (lf 21206925340) (lf 531481387455791142) (lf 3277151))) (node (node (node (lf 1409359877) (lf 131951865233436) (lf 1409359877) (lf 1409359877)) (lf 125905692565667) (lf 876621) (lf 140203773485231)) (node (node (lf 1187975) (lf 15436636262) (lf 1187975) (lf 1187975)) (lf 163834346455083) (lf 981902380672499858) (lf 16577781975)) (node (lf 84022336846697872777953286) (lf 132504104607889) (lf 9371954918371161129118) (lf 3195163)) (node (lf 6375858207) (lf 35738289045536) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 12215222326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724199971) (lf 5436448837) (lf 132507192107185)) (node (node (lf 5436088337) (lf 15034081376) (lf 5436088337) (lf 5436088337)) (lf 792728653582860428) (lf 122610110881943) (lf 69826438225983)) (node (lf 18143619768329) (lf 417813) (lf 1859683) (lf 3178801)) (node (lf 53328528777241) (lf 1614019) (lf 4501501009324950700074) (lf 1105987))) (node (node (node (lf 40134926016521) (lf 109963377180726) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 778319) (lf 1007699)) (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 1794139) (lf 141304358772929)) (node (lf 7969822190145161576584) (lf 1107986675685179542) (lf 59930162274341) (lf 3227975)) (node (lf 106113677893785) (lf 918844288368394372) (lf 130307900350637) (lf 16107233392)))) (node (node (node (node (lf 9518817198302440767492) (lf 11544002588) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8338730055520019054755) (lf 128106595147973) (lf 69826438324271)) (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (lf 97318121808009) (lf 123709085524113) (lf 974951)) (node (lf 85772108734610) (lf 106114751783081) (lf 69825364451415) (lf 3244301)) (node (lf 10537361549) (lf 69823350956079) (lf 128108608413863) (lf 3178861))) (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 125905692565637) (lf 12175328519692063703106) (lf 9372026984762365821102)) (node (node (lf 1302663) (lf 17047249022) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 5503483924) (lf 8523833451)) (node (lf 118207768879251) (lf 1466419) (lf 6510329888) (lf 3211553)) (node (lf 14966595743) (lf 141300197630113) (lf 128108474212521) (lf 10201653272))) (node (node (node (lf 319495) (lf 13423181896) (lf 319495) (lf 319495)) (lf 88859811084653856798556166) (lf 1712333) (lf 141303419314353)) (node (node (lf 14026940557) (lf 15436734566) (lf 14026940557) (lf 14026940557)) (lf 1062946280693858444) (lf 8191327264458147414166) (lf 572024230268092478)) (node (lf 17593863929864) (lf 34638307680279) (lf 7181492323) (lf 3195197)) (node (lf 53328528744465) (lf 1613893) (lf 16040943787) (lf 1695751))) (node (node (node (lf 79791760605864921497911300) (lf 123157516910646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663461) (lf 1827023) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 1794259) (lf 141303419248833)) (node (lf 1270064574955225115) (lf 101717107875993) (lf 59380406452260) (lf 3162443)) (node (lf 106113677861009) (lf 98530627489893313900199942) (lf 16175177933) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (lf 6778298403) (lf 128107668971721) (lf 110621361574202983892762670)) (node (node (lf 112711552966797) (lf 1695939) (lf 112711552966797) (lf 112711552966797)) (lf 6789194545579406164104) (lf 1728595) (lf 8523800663)) (node (lf 17044108140563) (lf 97318390276241) (lf 140202833862875) (lf 3260687)) (node (lf 1302559) (lf 11732417495893667069982) (lf 8781695141208057757862) (lf 3342701))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 1026915284316102788) (lf 1925325) (lf 62129856946257)) (node (node (lf 1695919) (lf 123158724870216) (lf 1695919) (lf 1695919)) (lf 15771984035) (lf 47834326425623) (lf 2105589)) (node (lf 118209782145171) (lf 3691405347) (lf 15101321433) (lf 3178789)) (node (lf 1318945) (lf 140750441808032) (lf 1049465172316979368) (lf 11275395112))) (node (node (node (lf 1368199) (lf 15033794656) (lf 1368199) (lf 1368199)) (lf 127004935774371) (lf 15906480325) (lf 9445818464107209818288)) (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 9076798001593970114710) (lf 140754603131102)) (node (lf 119307280507017) (lf 531458844581576726) (lf 15369789603) (lf 3326269)) (node (lf 87046200935750735069642768) (lf 6778626117) (lf 62129722712165) (lf 14362402902))) (node (node (node (lf 92919001325701) (lf 139650191573046) (lf 92919001325701) (lf 92919001325701)) (lf 26391030841380) (lf 62128917192781) (lf 2007251)) (node (lf 1946329107) (lf 62125695688745) (lf 1843419) (lf 3195139)) (node (lf 14698127515) (lf 101717040758936) (lf 9003056068993060733092) (lf 3293515)) (node (lf 8264866511433774596240) (lf 7896134315035445444742) (lf 15906676909) (lf 10201096216)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 6778298373) (lf 8560262138234951729288) (lf 140203907735783)) (node (node (lf 253959) (lf 15033983072) (lf 253959) (lf 253959)) (lf 8560118009301034123400) (lf 6107619411) (lf 7986667575)) (node (lf 47832447000599) (lf 132503030833297) (lf 140202699612375) (lf 3227927)) (node (lf 2080595991) (lf 4362592305) (lf 132506789404901) (lf 3309935))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (lf 56627600613411) (lf 1925315) (lf 62129789829200)) (node (node (lf 2214731785) (lf 139651399532616) (lf 2214731785) (lf 2214731785)) (lf 130304007577771) (lf 531472590289027094) (lf 2089087)) (node (lf 7896026205551422750854) (lf 12282388627) (lf 15101272225) (lf 3195179)) (node (lf 53328528793625) (lf 565315) (lf 7449976939) (lf 12214919222))) (node (node (node (lf 22541666164741) (lf 17047060606) (lf 22541666164741) (lf 22541666164741)) (lf 100617059360931) (lf 15906480269) (lf 974947)) (node (node (lf 10134659219) (lf 131955757547606) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 123709622395033) (lf 17249067233)) (node (lf 6789122479188201341064) (lf 828762948696850582) (lf 8634112179769926238370) (lf 3195205)) (node (lf 106113677910169) (lf 112713432342661) (lf 1639370194860933196) (lf 15301927012))) (node (node (node (lf 110511187435657) (lf 12885549120) (lf 110511187435657) (lf 110511187435657)) (lf 97318121824421) (lf 62128917192721) (lf 2023603)) (node (lf 1946361877) (lf 62125695639569) (lf 1679517) (lf 3285391)) (node (lf 981871590655615122) (lf 1458330) (lf 61029808365639) (lf 3342673)) (node (lf 6644097059) (lf 44535120453701) (lf 1957999) (lf 13892780056))))) (node (node (node (node (node (lf 286727) (lf 131951596797976) (lf 286727) (lf 286727)) (lf 11476983971) (lf 40136872591368) (lf 62129856897071)) (node (node (lf 1207006482650996740) (lf 126456722931776) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 128104984289447) (lf 132506252353741) (lf 2007269)) (node (lf 172037) (lf 97318524526761) (lf 69825498701911) (lf 3211529)) (node (lf 88521223397517) (lf 35738356211759) (lf 531485236082032678) (lf 3293535))) (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 745551) (lf 140203773452463)) (node (node (lf 1302673) (lf 16107044931) (lf 1302673) (lf 1302673)) (lf 96218878664867) (lf 5570600981) (lf 16577781943)) (node (lf 84023517438318590189256710) (lf 7084346957107568115856) (lf 1843297) (lf 3244315)) (node (lf 3468267126628559306774) (lf 106115288670369) (lf 128108608430249) (lf 3244411))) (node (node (node (lf 1105927) (lf 12886310976) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 7315529805) (lf 141303419363561)) (node (node (lf 5436219409) (lf 15301640271) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907620) (lf 122609976631447) (lf 572024230805094494)) (node (lf 17593863946260) (lf 303125) (lf 6913040483) (lf 3309873)) (node (lf 53328528777233) (lf 1630403) (lf 16040960235) (lf 1597575))) (node (node (node (lf 40134926082057) (lf 12214460470) (lf 40134926082057) (lf 40134926082057)) (lf 8486322021408760414342) (lf 909391) (lf 1007667)) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 8255168603) (lf 17248952545)) (node (lf 7969822190145161560200) (lf 1107986125593821334) (lf 59380406698052) (lf 3260743)) (node (lf 123705863938201) (lf 1026932878448541828) (lf 15906726061) (lf 17046683655)))) (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 110514274869385) (lf 69826438291503)) (node (node (lf 112711552868493) (lf 13423370312) (lf 112711552868493) (lf 112711552868493)) (lf 128105521160357) (lf 132505178546321) (lf 974935)) (node (lf 85771907383428) (lf 132503030849705) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 10805813397) (lf 69823350956063) (lf 131407143297191) (lf 3195245))) (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 774711505958748292) (lf 1695949) (lf 9372026984762097385646)) (node (node (lf 1433735) (lf 13422420040) (lf 1433735) (lf 1433735)) (lf 15772000427) (lf 5503483924) (lf 8523833435)) (node (lf 100615985504407) (lf 450611) (lf 53332622835744) (lf 3244321)) (node (lf 10671579287) (lf 106115221553312) (lf 132506789159081) (lf 10469212167))) (node (node (node (lf 581639) (lf 1409103) (lf 581639) (lf 581639)) (lf 88859811120685952352403462) (lf 15906513101) (lf 9445818464107210014928)) (node (node (lf 11879456905) (lf 16107044943) (lf 11879456905) (lf 11879456905)) (lf 1433647) (lf 9076798002144061571222) (lf 572022031244836926)) (node (lf 101715094462613) (lf 34638307581975) (lf 6913024035) (lf 3244349)) (node (lf 53330676293657) (lf 5167980613) (lf 15772442795) (lf 1105999))) (node (node (node (lf 84122371432581) (lf 125356540198966) (lf 84122371432581) (lf 84122371432581)) (lf 22542605918217) (lf 1958095) (lf 549504032302579762)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 1071953480082866342) (lf 1794203) (lf 1157564758318907584)) (node (lf 1270064574955216914) (lf 106115288604825) (lf 9003074085041039229124) (lf 3195211)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 16175177901) (lf 11543969816)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (lf 2751766533) (lf 8560262142083443769540) (lf 132507192090855)) (node (node (lf 918820095555379332) (lf 14362001475) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123428) (lf 712787) (lf 8523800631)) (node (lf 30238247673875) (lf 132503030833321) (lf 140202833862871) (lf 3293455)) (node (lf 2214846487) (lf 11732696719620923834398) (lf 9076843046387410583718) (lf 3211631))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 1794255) (lf 62129856946225)) (node (node (lf 927837191354318982) (lf 125357748158536) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 52232641372183) (lf 2105581)) (node (lf 118209782210711) (lf 3691405331) (lf 15101321425) (lf 3211559)) (node (lf 18144022470681) (lf 1153027619828400288) (lf 1080992019110232232) (lf 1409031))) (node (node (node (lf 1630343) (lf 15302230116) (lf 1630343) (lf 1630343)) (lf 100617059377319) (lf 13758931085) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 123709622509769) (lf 140754603065566)) (node (lf 119309428007061) (lf 531454995955236886) (lf 15772475619) (lf 3277119)) (node (lf 87046201075363972919820304) (lf 6778560517) (lf 62129722662989) (lf 15033171975))) (node (node (node (lf 110511187370117) (lf 12885450816) (lf 110511187370117) (lf 110511187370117)) (lf 22542538801160) (lf 53331750395921) (lf 2007219)) (node (lf 172051) (lf 62126769446959) (lf 1794205) (lf 3227907)) (node (lf 10671579283) (lf 105565532782744) (lf 9003074083391570215076) (lf 3342667)) (node (lf 8265006124671624773776) (lf 8486430125394151096454) (lf 130307497500845) (lf 13087473688)))) (node (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (lf 10773348921001831055364) (lf 8560262142083443769480) (lf 132507192058031)) (node (node (lf 647199) (lf 15301640259) (lf 647199) (lf 647199)) (lf 8560118009301034107016) (lf 5839151123) (lf 17114783975)) (node (lf 30238650327059) (lf 106114751733905) (lf 140202699612319) (lf 3277079)) (node (lf 6375596059) (lf 4362592289) (lf 128108608659657) (lf 3342703))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 1925339) (lf 62129789829168)) (node (node (lf 3288473609) (lf 14362001487) (lf 3288473609) (lf 3288473609)) (lf 95119232770189) (lf 531476438915268630) (lf 69827243663455)) (node (lf 1253401) (lf 1466531) (lf 17248821457) (lf 3244331)) (node (lf 53330676293663) (lf 581699) (lf 8255283307) (lf 12885426183))) (node (node (node (lf 40134925950981) (lf 105565330604086) (lf 40134925950981) (lf 40134925950981)) (lf 127005875298467) (lf 1695823) (lf 974931)) (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 123159866687688) (lf 17249067201)) (node (lf 7969714099905612644488) (lf 1107986675685277862) (lf 1876069) (lf 3227973)) (node (lf 123705863954585) (lf 125907571875973) (lf 16175177963) (lf 15435874311))) (node (node (node (lf 110512261177481) (lf 13893107776) (lf 110512261177481) (lf 110512261177481)) (lf 101716168335525) (lf 101553310987325458780586000) (lf 1859795)) (node (lf 1677893637) (lf 62126769446929) (lf 123159933714588) (lf 3293443)) (node (lf 1286173) (lf 1392794) (lf 61029808136231) (lf 3162463)) (node (lf 3615787041520735256611) (lf 40136939708425) (lf 62129856929895) (lf 117657945423896))))) (node (node (node (node (node (lf 286739) (lf 139648178307096) (lf 286739) (lf 286739)) (lf 12013854883) (lf 43985364631560) (lf 69826572574767)) (node (node (lf 86321394720901) (lf 131954281152576) (lf 86321394720901) (lf 86321394720901)) (lf 128105521160359) (lf 132505178579089) (lf 2023543)) (node (lf 86321931657363) (lf 106114751783085) (lf 53332690001951) (lf 3227913)) (node (lf 10805813403) (lf 35738356211743) (lf 131407277777095) (lf 3318163))) (node (node (node (lf 4630585349) (lf 11544100904) (lf 4630585349) (lf 4630585349)) (lf 125905692598437) (lf 876623) (lf 9372026984762366017742)) (node (node (lf 1433745) (lf 16107724912) (lf 1433745) (lf 1433745)) (lf 11745468587) (lf 671812) (lf 16577650871)) (node (lf 84023517546408279781031942) (lf 8855234388183685070992) (lf 53332689952801) (lf 3326235)) (node (lf 10805829787) (lf 141300197695665) (lf 132506789388489) (lf 3277179))) (node (node (node (lf 73735) (lf 1409091) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 7315497029) (lf 132507192074417)) (node (node (lf 9731940489) (lf 15302516836) (lf 9731940489) (lf 9731940489)) (lf 1062946280693907596) (lf 122609976533143) (lf 572024230805094462)) (node (lf 13745371906056) (lf 3355738132) (lf 7181475939) (lf 3326257)) (node (lf 53330676293661) (lf 1728707) (lf 15906726115) (lf 13422362631))) (node (node (node (lf 79790579942186610048679940) (lf 13893025846) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486322024707295297670) (lf 1712335) (lf 811091)) (node (node (lf 12013756563) (lf 126459138850916) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 549490837693284378) (lf 17248952513)) (node (lf 1269787) (lf 106115288719529) (lf 59380406698020) (lf 3293511)) (node (lf 106113677893777) (lf 1630279) (lf 16175177957) (lf 17046757502)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 2751766563) (lf 128107668906183) (lf 110620845065368920025317422)) (node (node (lf 95118293049477) (lf 1695811) (lf 95118293049477) (lf 95118293049477)) (lf 128105521225897) (lf 8265082710607389065360) (lf 974903)) (node (lf 85772108734596) (lf 132504104607919) (lf 105785658223678075989245982) (lf 3211535)) (node (lf 10805813389) (lf 69823216672815) (lf 9076870068535266394310) (lf 3244397))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (lf 1026915284316102818) (lf 1679555) (lf 9372022478413690945710)) (node (node (lf 1433759) (lf 13893173320) (lf 1433759) (lf 1433759)) (lf 11745452195) (lf 557076) (lf 1702429936633856090)) (node (lf 118208171548823) (lf 417827) (lf 53332622835744) (lf 3277089)) (node (lf 14966579355) (lf 140750441873584) (lf 1080992019110461640) (lf 10470088732))) (node (node (node (lf 1122439) (lf 1695916) (lf 1122439) (lf 1122439)) (lf 96218610196643) (lf 14027432077) (lf 9445818464107210014896)) (node (node (lf 11879587985) (lf 16107823216) (lf 11879587985) (lf 11879587985)) (lf 3288719403) (lf 9076770979996205891734) (lf 1153061708850118878)) (node (lf 88520954929289) (lf 279253416822489110) (lf 15504023779) (lf 3277117)) (node (lf 53330676293649) (lf 6778593349) (lf 1071986469458690218) (lf 1695879))) (node (node (node (lf 92918464454789) (lf 126456051843126) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663433) (lf 1712209) (lf 2023669)) (node (node (lf 1677893651) (lf 139653412798566) (lf 1677893651) (lf 1677893651)) (lf 1450033) (lf 14967070875) (lf 3162371)) (node (lf 10671595675) (lf 105565532897448) (lf 9003074085041039229092) (lf 3244363)) (node (lf 123708011454617) (lf 98531217821735768159698950) (lf 132507057627309) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 10469629980) (lf 1335431) (lf 1335431)) (lf 6778331173) (lf 7969930299079227113608) (lf 140203907735787)) (node (node (lf 385041) (lf 14362894422) (lf 385041) (lf 385041)) (lf 8560081976655523119240) (lf 745555) (lf 7986798679)) (node (lf 30238650343447) (lf 106114751766673) (lf 123710025162911) (lf 3326223)) (node (lf 4228128799) (lf 11732696719070564040734) (lf 9076870068535266164902) (lf 3244399))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (lf 25841275035683) (lf 1925327) (lf 62129856716849)) (node (node (lf 1187857) (lf 126457259802696) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 531476438915366982) (lf 2007277)) (node (lf 6715326495144419672198) (lf 1499315) (lf 15101321377) (lf 3227943)) (node (lf 53328528793629) (lf 1153027619828400288) (lf 1080992018976014504) (lf 1409159))) (node (node (node (lf 1122313) (lf 15436447846) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 1941709) (lf 9445818463007429755056)) (node (node (lf 1812111379) (lf 125358687682646) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 123709622509721) (lf 140204243271902)) (node (lf 119307817394313) (lf 531458844581478422) (lf 15504007331) (lf 3350935)) (node (lf 88521357631641) (lf 97926681079912863791333380) (lf 13429734148749317144652) (lf 15033491552))) (node (node (node (lf 110512261111941) (lf 13087801408) (lf 110512261111941) (lf 110512261111941)) (lf 26391030841352) (lf 62128917192777) (lf 2023651)) (node (lf 15944596496389) (lf 35737416572945) (lf 1843405) (lf 3252619)) (node (lf 14698143899) (lf 12013887643) (lf 9003074085041038983332) (lf 3178833)) (node (lf 1335331) (lf 8486466157489704943750) (lf 15906480301) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 8560262142083443753096) (lf 140203907735727)) (node (node (lf 647215) (lf 15302418532) (lf 647215) (lf 647215)) (lf 1400875) (lf 14698602707) (lf 17114783959)) (node (lf 47832446984211) (lf 132504104607913) (lf 140202699579551) (lf 3326231)) (node (lf 4228112407) (lf 35738356162593) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 13221666949) (lf 131952670539816) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 1053962173398220994) (lf 62129789599792)) (node (node (lf 5435957257) (lf 14362992726) (lf 5435957257) (lf 5435957257)) (lf 130303739125925) (lf 122610110882003) (lf 69827243663423)) (node (lf 18143619768341) (lf 1466515) (lf 15101206689) (lf 3260715)) (node (lf 18143888220177) (lf 680003) (lf 7449960547) (lf 12886007872))) (node (node (node (lf 22541666230281) (lf 12214362166) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 663631) (lf 974899)) (node (node (lf 14161191059) (lf 125359358771296) (lf 14161191059) (lf 14161191059)) (lf 4058562945784431853606) (lf 123159866687640) (lf 141304358904033)) (node (lf 7969822190145161576596) (lf 1107986675685277846) (lf 59930162520133) (lf 3342661)) (node (lf 123708011454623) (lf 125907840311429) (lf 132507057873069) (lf 15436144742))) (node (node (node (lf 110512261243017) (lf 117660629778496) (lf 110512261243017) (lf 110512261243017)) (lf 92919941079177) (lf 101553901283135817486237712) (lf 1859763)) (node (lf 1677893637) (lf 11215908654132681310224) (lf 1826911) (lf 3326211)) (node (lf 18143888236565) (lf 11946770586) (lf 531485236082262086) (lf 3211615)) (node (lf 11208532131) (lf 44535120453641) (lf 69826572574827) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x276255fc30f0dc226bc0b7837d06f619ec19e8a650da11c0621587010e611ca639480a0957b14a41fd84b695771f4c27f84ca95731a7c36b4ab78a9e1a8c2cc4ab5847207f2559c5fb0b312ac605081d10e531c343d08728955f17a41138570955b17ec3274aab8202201a554c69d0c421b42553c46b08ce1502552c2410c061612268c3cb150d132e265867909a12a8e35183f109a12a8608084a8953f015c0ae439585e60bec1ca87558eaa0282389c7990e252a7625a85829537112c2484a9988f60bec31f4a97841a28aa509c68914252a5610b8854950b2a142574a93865a2442548c46f07ce1062547c4ed06f52a36346868f10d1245e24689169517022c0c843e587860f92544c61f0da92a1e24a84a6950b0f2c2b84a83811e089416444a58cce12942b44a818262133253fc1110d9925be1af835d025a25ba53ec25506b929ee01e810c94f313ac27484c894ef1a042664a758206286a539c1030fd1251e18e894694e304c40b14a6f892a0fa425d4a6d8cde1b3a2bbc285075915c62bb86710ae129ae24a84ba94d311dc32049c980ee2722533c54f14a129962e582b494c71a14114856e94c30f3c5024a5f8552082a4d9c66f0ce226ca24dc49b0a0212da52ec7a10dde002a3aec79f0eb9296e168863c94b3040408181d094af01fc14d4a558796129a529c115028d1c1e3cf870694a31a7430d858e939f0f1c33986b909d6273a527c367129d293626784d1093e148a525c311075d1dd63ba842a9493085c13c4a47865a0d52522c479080d290e33e8598948303e40a54a3f8202052a51ec111028928ee24a83cf095528e603f841a946f0f4451a85830afe09142fe8904946b152c2a689049467198c2544a31822e045437b4a2f842e2422508c3cf142128b623b840894570d1c33584a89453046c34d8352944f0fa42c14a25862e0c1c05a474385fe1d0c0504a23838614c2387c70f014128862a2857e8eef02843bb87a10e19287e2fb89e2943b09641ae4a1b892a12a250cc59b0add27fe07d89fe942f11dc2984a1582660d82509c68f10e51dbe3b7842a942315142b24a0f8262133a506c3cf0ad5282e11a8272941307340a24a078206280a502c5690cce12aa501c3cf095d2806098835e93ff070c4fd49fd879612ba4fdc065029527e618882ca93ef04c44fac36b06bd27ce2cf856e93e3040425549ef82020d1a4f6c2ef075927ae18f865693d3053c14949e78b5a195a4f2c68b0d1e23bc439813112c11dc6128835c8df710ac37d877093c7024c16549e180ca051a4efc63f080617ec1f3859893bb0ab416449db84520a642b7857308a600d41f149d988ee101a4ebc54f0d460fc42ce859492231a6448849d58092012c1aa49d3848209ca4e8c24104e908ce19b837a845f08bc0088232939f115c2e4843e81bb03744e6c4ed02f5272e1b683b4872f02841cb87558e261e643aa49c984520a624e3c1ab138b033c05a49c38c2e27062ee864c937f18542aa858e937b14444ddc49f099126e609680b4936f0cb41a949b587121b22186c30d016926ce12c8594936300dc01d815d098e105a4d7c323061e02d23b5c0cf05ca02d2378c6f10ed610aa4d6c13107e2133a4d5c6030a0a19624d4c5450acd269e3d186f2934b0bf423d864093470fdc2d283f293430dec27786d6933f171431582e906f126761f889610cfa16524cdc0bd01760e8a4ccc5bb0b7e15924cbc1af09de148a366c49509711b2e20280bf0805196636686590d95265632f86650d9107960f181e5110125ee188897a92bb07bc4ae4993892613324c8c98f123e02d24c7c2a706f1263618583ac9317180c31d49898dba1ae24c3c3f109a526163b6842a9307169444249819106179c443497f8db625f628a869f0da525ee10f829292f30cdc48f47018e021dd24bbc5050d9125d61af884292e7069c1bd4971853607fc14e496f84aa02d24b6c315044e0a724b5c221053125a6484882892cf17cc2b749658bce15ba4b1c3150bda195a3b2c7990ec925861f886a3099d257e2c686d692bb1ba41db495b84a20ce41b049598d421b424abc01f12ab0f0c1e2841a92a71a3c4a8c32d06a1116e16182c508b602524a7c255129b0d6c33d83629297094419c835a9293119c234841c928f0c2c05a49458bda1ae24a1c41d083611241f249418d3e133249fc3f10b291c8e3d18722927b24f41888315110d24f6422831f10b124ee34285f30d711cee3d1873a92730db41888292926f15142b44935892a12aa499c6db110124c644181ef11bd1cfe3cc873e925f06bc0bd492d8c0a17f4495c0a108561c3c3d1876c9253071c2954927835a038409b49258a0a14aa491c5d10d71191e12085808c870bbc323864304e608342b74921814201ac38687a10e05247e0b7837a923b1a642c0866906a9246e04582ca92331da438bc0a10e021c5a48bc08b01a5245610282669227077c0f880b4922309041a8490f879612aa47ec69911f92436190807905351bde00580a10de61e8c38746f580161bdc37a490b893e134a484c32d068d241e1e98905801610ac37a879f0edd1bfe00587010dfd240e05083010e871c343d087429203168c12c829a91ff0f3c253443b8876007a47ec2410b0219a41a848fb848e18142c048f98242141c1c388f7897219ac1a948f588e614c2479c5010a55) (ReplayFast.packedGroup 6 0x19625bdc5ff0ba618f25bcc3d90b3a15b25bbc71f0ef52dd60dd814496e704441b24b4590fa2d1259cc01316712dc60248047028d2dbe1e5846f08312db61c5838d0df92dae2e2862896d307340e0881c96cf219c00e8013003620ba5b2c0fb09512d8e2c7859505d618aa5b0c3f10a9e275c2c782eb0c5609842e281ff0add2d7e1e7856896bb17ec31e4b5b8bfe1df25acc54f0c8218fc2e885fb0ada163c1e583e7080525de349897695fb1a4457e4b578dfa1d8c1f64b558d3209045a9c5450b052d46281850912552d3e02f81cb0295290e52184d281b3126408a80d8969b213c42c85eb167b004c59e4b4b85f609e25a4c01b0f492d1e24c84a8968b007400d801310252d0e050879b0c1d2d06239892a967f13fc1f384ca967b006c00e879e967719f42644b39803a006c3d3499389fe264a59bc06513b12cc611e8b30966b13fc295486190c22cce27f86d2966308e44d84b2f87a212ba596c46112320fba595c0a5064d2ca634e86210b1d2c9e0d680e102752c9638b8788964718842aa85ce96430ee43c386f6963f0c4c1828ae2963b0cdc154821f04a2082c33b835c96370da458c83ad060e2894096835a96330c441b683ac86b70cdc1ad835f0d4a0de41548262962f0cfc56e801a96130cfc5764b058aa21a0a55fc33f067a10e251bc07b091a034a518c1730465268e19783310de926160bb823292ab227c1bd4915860e0c5c45348ab8cf60dea453c0b502de0df2451c809042e207a2c9c5930cee165a44fc1790871226e15382a90f1a02d244bc03b012917a616382c30bbe17a400e80130461224e34c8a3691231b84518402f89b200ba446c4d912a9218634d8b08803f1f8c00f48498fae21823fac7ab0fe920be3dd884890271efc41747c18fa6204a3d7c7df0f811e9e3d787a68f4b1f6c3d247a38fce1e8a3d0c7b30f411e7e3db879e8f331f243cc487788d2268a21fc7cf087d1e1e3e687868eaf01143ab43c580aa0f121dcc7c307711f16029891487ef11a41fb43f388d20fca1fac46907e91e363e7878c87df11841f743ed88c20fb21f5c46107d50fbe1de83ee87db0ef41f643eb877a0faa21fc7c5087d007600e843e8027004c21f401b803610fa00fc8a7003d218644d801e8feb1fd400f484990c2007a417c877003d204e44b801e8f83228c00f47a79026007a3d2c89f003d1e8e455801e8f4320bc00f479f9092007a3ccc88d003d1e36449801e8f0f224400f47578f82007a21cc439003d0f161e2801e87730ee400f43c7878e007a217c42f003d0f0e1e1801e87930f2400f47538eae1d4a3a3c7570e8d1cc63ab87308e4f1d5c393471f8eae1c7a384c7570e1110ae3c3842a81431e1c050400b8f0e002a3c2c7870f091d9e3c387668df31e6437c47378f3e1cda38dc79f0e351d8e3cf87628efb1e8c4c246f38f461bca3b9c7a30f191d6e3d1875a8e971e8c3a5470d8f421c32390c7a10e411c563d0877c8d5f1e9c35747118f4a1aba215c7730855028638a80a08e1b1c3405046fd8e220282005c6fd00151be637c800a946f0f3451b4a31960a2afa1cac2f9072925be1b5896e93630124518402f805e26c258ac33706f1276e00989da91f31a6c47c4a35820229823b6c4650ed927961e08a34933f11b44cf49558d1227924a1c955128524860238920933b1a8c4ce48fb8d3223ea582c319160927762f289dc93871b644e149a3878a268a589c337131d25b62d4896c849b012c126424980960922091c0490245092e025824a8c231194308447f88be11fa1ebc3bb07ad183e232860e8c271194309450f88c6143a286c4630a1901ae023806a80d3011c0344067808e019a1f7c04d07dd0fb602683ec87d701341f5447d88be11f2093c049024d049602481249537119c54d476b88da1daa4e3c46b138d0f8e1e183e28103013c040448f88ce123a248c467092104e602881388277014409d413780a204da48ac2e71229098e02982628c5311b4314426180a60982133c05304cd148e235852289470f1c25143e187860f82313c46d0c4d18ae236862a8c5b11b4316455b8792156a290c46b0a410fde1e283f687e70f141f9462f88da18ba132c05304c90fd61e283f494cb0ba453240dd831203724cbc46b132d249e0288926962311bc31f43b58dc20ed2587c603161b15142c04b0b8d460fc42c74b09892a046c25c4a3987e228e2583c71d0e271c4c05049a78016269c38c4b058dc20eca581c6a10dad1d5624c866c87271d541c94b018cee19bc2ba46f38de6002a57fc06f05252bf630186c695f70f043364af985560b1257bc4ff0dad2bd633a837895e7154c10547338cd2159a377c13306bd0876005821d0dde1e84399495f92be0d92578c56715df19a41a34aed82e20dea184c31b061202d2575c2a906f1245e03d89168edb10ac307876d0f461e524bac337108a0da41a486a7026225d209ac6a7026a0d7a574c4e90da52b9e02880530fce1a841b24ae58c3e194a571c0b515c30cdc028805306b52b7e19b8add855a0de24c8c33713212b6e3f5821710012b6622584570ca52b5e080814495ab04045154ad3842e23a2568c10900e6056a567c18706f52b362f485709597125c3364ac98b8a172456486d0957f2afc1d94ac98cf60de2563c17b06f52a7e54f8278958b15c455b85b4958712942534ac187ce)) (q (ReplayFast.packedGroup 6 0x344628986d29a1f0ce412e83608063057c01881629a1b0ce41e24a1586762852685c8eb140e22ea59cc819167134261f486930a0a15fc33086c4936b1a244da49c5834e27122cbc6a30b4a0fc42cb4d078be62622136c26d06a9341610b833101de0d1a681c49918ed1d3e25586670ac91cfe2b18beb092e12aa167c32d12120e0c07a81050e9a1d3c37a873f170208e42a481fd04e60b3c1514d018a0614aa67fc4770a51307e2a38c1e86c70db418e830b016a04b41b14cfb8d3a33ea4aec36d0622257267ec1810a6126e635289b899f718943684cf986d604b40b1490186d6240267bc1650352058267ac2d30a6214ac06281a30df933ce16a82d10b01336636c8cd899e3084c37a4cef8b3633aa676c103147533ae2a78ce98d0a15b2671c1e719c5339e30a85551615339630a85550b21278e18a89e299c7076405a4ce1807611541f14c738d0a31ca556c5c30b5a2ab266fc0bd017e190266ec1e3139532f635083b1075e32f43b54a678b36299a66dc5150dbe1b3a66cc61b0d3a1b4266bc0bf017614ba66acc25096d334e18a864e99a30cb45144ccf847a08e437b426d84da051a666c1b1026d332e1aa8583199304441f384ce998f124c2534cc589d2148a537c699023629ba661c443125533061c4869512a132fe2838501125532f60d586d295df0f3c5774cbb842e15aa65cc2f9196f085c1394cb587160e344954cb38c0e17fc4954cb1838614aa657c493095132b6302863e995703540914ca98d22180c5104ca78cfa19dc5074c5b86721a9412e8364946b0f3c51a821313e2199c24b8c5a994b11dc2974ca388a20f92650c5270c7d327e57e86610afd327631b8b410d561b1a64dc3a30cb225dc0de86070bfe1ab45a085289933133c52686810269325e1f48584990332042b64c8f8d56323a64ac495096d324e4ca83509713174c5c44c918c062bf432c86ab16a1323e356892a991b04442654c8b80ae0bbc1494c898cce15fa643c5550d05321635686c4968311ec5a04c83842e26a2640c04107c531fe1f4857e98fb11dc31f4c7b839a0e8a087c663187d042e085800f021d31e6107821518ef1d441c14aef82022bba63ac8fb136131ce2f386b898e311442b84c6f844608ac21d4c6d8a9e16524b2c5a912c92bee57d89d50df30d541a886f9033e1c740924c6b8cba125424c85830de631a63b083ea98c70b9c6314c6784360d1a632c33d15d5318634a8c6098c7081415a430d86420c32630c32d07120d4a62fc3cb082d317619b835e98b72fac2b24aef842e2bbc62a4c5987d6315e3b1876e98ab085c2b449198b0215fc11f891898a717542e98904923324641f54c518912107a627c0e3027503de33d867f0b1e16642d2820704c1016e02d80f70295313633286c693730da41ae835f04be26e2625c2b30415312619c833b0785311e19983350de5311628285289887188c3684c41848209da61fc6930a0a1b1261ec4af16fe0f3449542eb85d6098261dc3cf1873159461bc667094d30d609984a112c130ce0e58530986316fc336492d8c8218f423d8473125930be45983f111a930b624c84aa985718643294c29832a06842954c2785b60b5413949fb8a8e15924f0c9e1032a27ea612c6670b05308e30b86ce984309cc11a835c983f1dbc2a486f4983b1eb4408892a8f231a942ab825d0b21175e1ea821914090c0e3a283028857175c21587909837125c2534c198c161b1a60bc1bb022e052260ac5ff0d8d304e1d681351449304622f8c0f88c614a20a0c14104e930361df83bb094d302e4ea87b8979b15245e64c098a9e16742b74c0781da243a4c3c6a3130d30162fe857e98070d44598835298030fac2c14bff8aa615d25fec05b043209e25fdc08f00852fe613c81f904ed2fde0e1814497eb0b6c13b4bf3841a09e25c6cb81171a2fc62ea877c97df03c4089814497db1e543094beb8baa174c2b187750dfe126407884aa8eef18f432082db0eee11f25f4c5fb0b9d2d265f08b4897cf2d142f5888697cb017c0df814a97c717b42fb8bde97c3179c2f88bdf919e0074009801b003d2d2647488c70bd600740098b48976b17b45da4bdd8d1a1b325edc8590bce21525ecc8230bce207a5ebc5b70b1d2f5617783b297a7085c1a34bd185f221125e7c391071e1c3a5e6c2110acd2f2e0dd8bc9833e05125e3c47b0c7d2f160e2853096b719045ad847b0e1d2f0e139802504ed2f0602480470291099613282ec977f1b7437488e4926724cc4444bbd977a23c437288e4977b1b6c36c88e29777117c232863e9773110c2574bb78f36184a5dac5f311d12ece17c83a297630f1c1e48682975f158c31e475180161d425d6c45f08c614ba5d5c4730a512ea65bf87130f06286c2864ba78dd21b9c4714ba596fe14325d1c3bf077612aa5b0c6a30b3a2d825d0c2ef04e52e7e5ce88890db2221a5cec6dd0dce23c25cdc6f30efe14325ccc2f703920e8a5cbc1b903420512273c4970a06139a5cac4950932269e4d3812697271c3c5a386f29723065c0cc86c883ab1ca40ea4b8f88ca118c3624afb877e2bea5adc6410c7a11cc5ad4b8d970215ac1e9877c971710442b74b87906a2e1a559c23515652e262ea876e970f004c00e801b0f412e1634084d296ef2ddc23f4b838c061a443624b818ba6151c2b34b7f892e12a25bec63f0a4e) (ReplayFast.packedGroup 6 0x192c32986b905de0c543378685106a346c46388d3042e28bc1c48c61198209e40828dbb81ea0e8c61480bb199d192e2168435086e37544678dcb07022ce44278b7710ce0cb41cc8dc30c961b64469838918c204445848c650f1a023c08482cb044a00cc41a836f122237640b088cb0b4213725bbc46908d6378c1068b7719ce1a9c6dd88c715aa1fec09884d30996124c26c8dbd094d376e4618ddb022204c43fd8a09820228226ddc22b04461e325bbcde3119e230c6dd88d3069222fc282852b039a230c45f8505119e372c29581cf037a2ddc331839d0d912dde294820d119e372c25c8a2b150e32ac2218abd16ed378e46788c31b76234c1a48dc31bc622fc2828de70c961ae434288c70a5614a45438a1b092a2f7455081cf037a0f3c1e98b771955379e21a8437085a379c6f4c3811671379e6e182c505520b2c0478b090f19378e6e187cf08d210d405880a9086e11ac2168ce707022ce46f382c51bc60b2a6f3cdc3119e192c18a86b9106a376c3428131118e1fec6f2c21715a9378e047889a9b771a846dd4de180d21c1c37e4b3b967616626efc1cf0e2d3776120834e9b2308946c84ddb88d211ac337867309a512ce25985829bb311a4235846d12220d441a988cb046a04445214dd78c121df26eac84f10fa370c467846708da0c6437386529ba70b4413a4dd18cde1ae26e7c3691b9b1a9c0988c5c9b971a1c3448dbb11a5372608884d2954f07bc5534dc7842e09d26e2c3e9117d370e427843517b537061b383ae9b7f03541aa4dbd879e22ba6ddc6d91a3536e6581886694871a8c5214db789f613d400e4db58dba1b526d9cc65109d36c636e8d1a9b5f04044004dad848235ca1abc21711cd0d3e1ab865f069d2fb631e86f31702309c5f64dab8d4a097462d814d06b936a60808a2e9b4f19a432d83509b4b303407a86f29b4729743814b7d96fa0e8a52fc25314bd2b4e569883e9b4324244374d9f91ce3676517886e8beb088c2fa82c89b3720e417c88e28beb178c2fa45e9858e17bc2f445f58bea00726ccc4570d7129160318a448e7f0404633873f068d365e07f85d69b2b03c45a3465585f60bcc5a8444d8caa11343274d93879e1d3a6c8c08f0595363e36482dd0d893636050879a9b170ac41bc48a79b16229c33a84f509f636345b3437f946e12340c586530b960dfa6c6cb0906f20acc4174d8b8dce361a6c4c20d15a936160b9837a9b0717241bc48a78dce00443dd88671b06361435c8675159e0ecc18788a69b0f1ae46c2c4fb09ea17745b348a78dce26bc191816f114e0dec15a86750bba1ae26c1c5ed0632023c27d84f5058e0ab45b34d8191d60e244364d7f842a083c37a4d7d8e121da26bdc36906bd1ca639481d29af326544884a5f867a155c10f8a5e9aef0cb434c824106a932761cd89d28bbf0ab42ef86150b9d31ae22f8c9c8eef012c3bb4c4b877e31aa60ec3bd18392e561df8b94935b1a9c4d640d981e203624aac01512a915662ac8c4a9a2b11a423685929937141464d4b9397462e4a61ec45f1a292eee5d18c3c8eef2eec3bb4ba988c62ea2496cbbb1259224e1dd889298d7199c6354d5d865a27ba67acbad19e934de3498d36996711946594b4188be2d0265fc463197d23de34d88f6999f012c6674b218eae2c825a8c46316a1322634b8c889aaf08a46ae493f86ce24fa60ec4631aad2e560248b94963b205c60e49db86d62c724e4c9c913b526b626c89ac995b0bcc65649e38bde278a06cc33501b12be62f18af895ff0c4c57f43598cf60d62695c5ab1a55349e2d58d269a831b8468e4cef8d4229f266dc69f19b5283e3538a0e9433153c50c49658d0a2592625c33d1895139e35684e696f3153c5bc4b2d809a2cb25a6cbdb169928563538a1499cf1a9c6a04be38b42339a5f0c5e719dd2f6e2f28be2976b17845f04933977e24ca59ecbb517b52ca62aa8b28912f213c59e445588aa225a43bc05510ed0fde02a83f687eb01541fa4af984462be26b1c8d30026358a628c4db18a1301624b84990dfe30126bac20504c530163b4877507d630126b9c2f904e535c62a28b5e9adf0ab41bf4d6d8bca1ae26b5c11b17ed35a623b84029acf0fa445d4d658276058a6b1c8d3003a006c3d14d158c7234524aac33f0032003c4aa4d6187d2322664484ba9abf19dc337856e9abb16ac1ee8d2b1a4a15c26adc5f30595356619b835c95ff089457f4d558d4e344a49fc6a504b216946aa893e9aaf14142818c58939316ac4e44d558cfe19dc50e4d538b4a1642636c59f18d935462f086b8921f150c333890f0ae51cfe109873e86b31a041ac84d287e701541f94d4f826a02d26a6c33714f9352e2828ca49a930cdc1198d1306bd351e34084c89a8b0c74037829c9a870ebc1d8830b19c534263018d089a83128409984d29a7f11e40e785309a7b11e42974d3b8a8a289a69cc479081134de28289770cc612da69ac03f07c534ce0888a6a9a4710cc6914d3180a2014c1b04d2f862601bc696c22505391dc619c8770984b309425d4d2b80ee0f7420c4d1381c2344a694c691071618343634d2780ee08a414e4d25889a1242691c43d09f934862fd85929a3f0fc420d4d1d8c3e1b42587c691161d346e236846b0d9d043e08784b89a3301fc14e4d1780fa0a7268acb410c6e170a689c1ad0271103e2c8840f0b31))) (q (q (ReplayFast.packedGroup 6 0x3643c680211aae1bfc463876907d632a2682c7fb10ce0adc3188835111e1f2c23480a908d6046c08a88bf15ae132c2698325154e128446583f909aa180c6d9878d0042355c4638ca9161a0fac12285778dfe1da2133c1e31631081e1ac8207106a10dc1338c631632078c40c87c51a0a231c433832d046a11a4235895106aa044468d84cb09b2281c4574267906a0db42348435016602c4236837d06f219fc19e833f04ce05ec2c781e30aed346e45f846d08d636d44698867071e0e4415b8399106a0b3c44787cb08ba10dc3e28c631a0a2c644ae88c70366230c2828d010a5e11ec5a0874316f5081e11a88670ff6081c45f811b148d081e41a846908d611b41038ad7124e2a9c26985a50cfa2c2a56bc469016211ac1bd8681067e04dc2694aa788d210d4058846b124e132c26984a102f613e427042078166099c3e2820706f10d6615b8ad711a620d41b38d1b1196180c3b8846908ce11ac6dc8235161a16042c288c70cc2199c5c18aa70ff635ec67383590f1a0d7c6958111115e04044f883fd028d35ee41a83671a912a9e41a83671a36232c56b88d31af622fc28283e9118622bc37484db154d35ee234846b02620d646bd4db9906a0d9c6ac4d1b906a11a4236825906ba19fc2cc4d05906a11a4236854f0b3e163a5fec101143520d6167883494870fa425b4791896a1612193c46b08da1a243478db911a50c96234846b08da290a167c32510fa0c9c37488c31a36219c15b846d08d636d4469832d0d1e223c3e582cf11960904488860307220e3c2c086610cce152c5c185031682262c31f8655088e129a167c2cf109e17cc342832510fa0c9c37488c31a360adc236846b1b6a234c134846901661e4445784770a52141445f8ab718ca09823c8c0b31812167411182611a290b3e4638d1b10ce0adc1928a2f042e223c3e58103059d0c9e68d8867056e0c9443e846d08d636d4469832d0d1e09a4318888f08ba02cc0548dc50ff60dcc3c88391075e0bbc193893b118e341465b8bfd1492017c6674dc59b9637140be8d1b10ce0adc192888f0f96231c10b82ce9b971a1435c85f3109d37166e28435085a13f26e2c32510fa10d421b842d09f22a9c59c84d714ea22fa6e1c1ef076136f60e2852e9a37346c4274d5586ba35544a64dbb86d2078c1d64d1b864a21f4236846b1b6a234c344833706f20dec13487cf086a02cc05880a91a3605ec44d84f90042230c6dd87fb06d20d6c0888131117e14143664dbb82fa0c9444787cb15422b541078d029abf1d341c14d1b864a21f4235833706f609a42348435016610dc2168ce701c205c445f835b16720da43fd8a4181f2286a192c3251482219a5ebc46908da082410285989483346c5204b5b830212a2520c2b705f22d6c52088c3073209a4318888f0f9611a422e846b08da2c0c42788d30dda2df464d8603117e232c0988ddb0d4e132c26986b909b219f42f98bd696b72b5c469833706f6059c1c6838b07320adc31886ed11860be444787cb08ba0e742738b5b0ba21ae46ed8b7695af11ac2368b029483230c3fd81cd073209a40598375109e0d6c22ac11115ad0c961928d1b11850c9615b868f065a0be444787cb08ba0c9446983891bb2326c45f43259482231c34282b7015209a431880b307320ca417c83250cee19ec34e88cb048209cc106884f0be60dec165857503161152520c2b705f2085c4e988cb1482234c34e832494830adc51782f91492008c65b888f08ba0e246dd8c609453198c5c149298a0a24a24a4c54903f9233e10282608f23376451488be8ca3070c520464b822212f2192c46b08da1b5a15bc64b1b86233c233846d0ca2193437386d90dca230c469887d05de0c943fd81cd07460e24433884f066e0de423684671b86233c32686e511861b9c43e87fb039a1b64469865105de0c5463282b70f2214ac2828375117e36f4353835c8f2311a4059846d0ce219bc2c7837504c60d72192cdc3119e119c236864d0dce21f421a8437085a0e0459c846d08ce370c467864d0d66233c23684671b861934373887d0ca21b64427831518ca1e4419b86e51186234c6e58c6516121e340478dc3119e119c2368651062a20d443e82ef06f20dec15b81671b7a0c940e78d3f0a5622bc282894909b222fa192c87d0f9611741928d5f16da06f42848c29034936f641a8dc3119e02cc11a8263143232dc4634d5f90fa1f2c22e8d1511960c9437e8d290c1a08fc39bc6610b010c96010813d1b86233c233846d0ca20bbc3838737064a0fe44a4806909b209e445f834514350c9668a88cb069204246e1842d115e0c9402183cb07c22a1c6af88bf02620d92192cdc3119e119c236865105de015c192823f04ed1e4641a80b310ce09846de8d151526232a192cdc3119e119c236865105de1f3c05880a900ae0c9418a889b056e20d401a8acd04f2085c463432590ce02cc054843708da0c9415a826906d60a2c0fb87910ee2357c12488cb0d4e231c6e28b5292931f3c05980b10152252403a807f11360c92500c6a71401192e6ea864b1a3710d421b842d09f237a25bbc925117d192e4678dd5109e2ddc4338dbd0c96346a6dec46b08da0e2446986d90da9346e3fd832d119e372c234846b136e28a408888bf1bb2132c41a85ad09c1192e4618dd5109e2ddc43388cf1b86223c22e846708da) (ReplayFast.packedGroup 6 0x366435c88250f9e216a6d9c85b03c21fea6d8c51b0da521de2cc88770b2135ee31085550b31353e27c880c9a971b7451a4d43802a00343d74d1f8ff605cc1128313143e004a68dc82f011e08944ee8d1589ea343627d8b669a0b0b344904b3f82222cfa681c5e10ae9339e345868d11b1338e0e1880e898f131c5814cdb866e0d92666c255016932f6250868299330cec6864c7587de100a62cc013003600743e04c539276216a21ac5e10869313e00d8013003a2122609c01b00261e92453c8a710e12f9e00d801d17af004c3d74bd38c4225625e2c38110412dde30d8cda963f186c2d0864c9637319419b84fb15be197a58bc23519712bee32e8aa095c716845284ad7803a1e62568c8870bba2f9a567c3370d052a9e2f584810c9929363448a3d8702289251accbd12b1289647284f9104927de27a85e5170d05260cf8148939f08d44a6490b8a36242a4e2c61b0b2126e654a882693670cfc42449af999a1322054c0a91b6d26460548d42928f02a44a345e9815217a22fac0a90be925be05489c486c702a41b1495d8152353a48ac0a91931244e0548ce291a702a44dc430d81520c32465c0a91825004e0548012803702a400d48c781522c5a461c0a9144922fe0548b1e915f02a448a401d8152007244dc0a9163522460548890911f02a44b7487d81522b8a184c0a90611219e0548a4c909f02a44e74835815226ba40cc0a912251fee0548990816b02a405a407780ee0f6c68f47cf89ea17946b147cb932e13323c6c07107b6120c20f46a984560f7c2b8465f81522a3c00d8013087e2ec2236c0a915be2c5c0098bb088d716941f889b288d3174c495446785d218aa22ec65f17a510d61ee8cea868715542ef432780aa255a15bc8d70be62142147c11101670cdc1b040b1879e27c2054c327016621f441a82b7111e1f3c3e5846908ba10d405880a908ce11ac14788bf068611b4469838910ce1a9c67383370ea60de41bd87fb02f604041ce884f147e051444d86a900ae044401088c709a60d7c1b28a3509260a1c45784ad07961062236c46b08da2ae23a9c6a7066e27da1a1c0b310fa213c14788bf106a11a4235846d070220641a188c70d0a17cc354822716061a7c433832d06a60444269867d092629542ba4343851e0adc44787cb08ba0d0c3a984ad0cd6199c24b8499068e319c2b2821318a51d4e1478343056e22fc059887d111e1174235846d079e0f4c1ea88af0ea60d042b082130ac61e34336895d1196230c4338b0311a61aac3568c591951230e15b888f08d2117423583530222132c26c84d50ff6230c4d28c7492bb20d42368597046a09644a888668f1b22bc45f8835056e223c3e5845d08d611b42498c051196165c4c3823504b204441a788668ea70f541e982b7111e1f2c22e83471702268c5bf876e868722fc41a846908ce040408280f5068a0d0c3fd875307960f3c45784d900fe105a3a9c8bf106a11a423689370ad2232c2a186610a921a8c2cc823504b22bec43346a9856e18c449d84f90dd914ee17e83a2851f125414784a8885b17fc2e14359817e18fa147c495106a03b408081030ff62064584884f18ca1e34039808f044a081e52a8042821f11ec5e240b3906a043c10388d301661fec14786e9085a22fc1ac88670d52046c1968355046a34542d28aa686b3081c469883506ce1a941ac88ca886f1d4c1c1442d821e02cc14787fb0d4e219c15b820711a61a8c46586030dd20e6444787cb086a10b427e8101095e2b54550817d005a199c2c082451a050a3e3fd82b7040e234c337867b0d72174414786a31196180c31e82ef076602c40548437159e07ca21bc1b30ff611a423584f90a7620640818a3d09950a3e45f84371186081c46988bf0a0a20d4234846d0a5606cc1d883b306ce0a3c14085930d5110de27c8a41103102ce10380b311a50d6615b86031186141461f86610cc6160425c8235064b04444a642b586da370a103c46b08da36d2059c10f0cf602cc21b837906f6313c41a843501622c644ae81b303c6230c0bd80e116ee0adc234846b0996136450b88ae821f11a4059843708d611b41ac8867040e36c4469810f064a2b441bd837d0cfe1a0419e859909a60ad44658d05117d2b4641a836d086a02c456b8379067a0cfc0bd878d03c62b4256bc2b7106a02cc21b8ad7117e346c68a85a517ae22bc15a8b1912ba06cc6a588c29a3702cc21b88cb189e341615b8603106a223c3e58b1912ba06cc46189ab0a0a30fc6808391071e14bc3558b4095af20d42348435016602c421b846b09a612840bd8db303c62c6415a4325906a0db421a80b3016210dc1928b2701c205ec27c81e311862c641d682ef15ae0de4627cdb305692b5e15b846908d611b433f86810b32132446584d90c0631f44574325906a11a405980b1086e11ac1bd837d0d020cf462784c9056a054458c410f86b202c40878927026e038c1bd410f9b62234c1038835021e232c1928d150b4a22fc55384f914ea2062553c8af117e0adc46182cf88ee3112087c359040e36c44698d0510ce1fec15b8603123a091c1228aa7117e358416788c30a0a043a167c35910ce36c446982cf08ba13e440c89b701f20e444848147028a02ec0128920954f1fec43382b70c6220d444787cb08d202a423584b115ae132c2698167154e12841fc84d51b66)) (q (ReplayFast.packedGroup 6 0x20a457d87ef0cb6218c6dc886d0a9e167c4b3884292bf0e04406465b89b20fc403f85a514722ca420e844916ce146c4dd445d806211744a0845d0cb604c40c08db710560e044048827066e2b7c1bd817309f62e1a3c6c4d90f19196e22e868d030220dc12c836b00621a1c6db8ae10ee204a409687c11bee2bfc428445d8062060457d87eb08ba1fc436e836714961fb222ecafb03021fac344845c8987100c20483ef1afa019a22ec3810fd21fb419b8a5f15be2c24573837b1a3e1fd21efc5f7059506061ef803103021b7467d82690d1e196c34384c31282257c436821708ba040c4068b5f0ace218c2e883f11a2a2c8c4678d7a92bf24ec421494186d21aa65708d4a89870f7c01881810dba1a3c57d86870fde2f4c6d8846d1b321a14400845d020613ec3f4446d8026007470043df8062060436e868d15f62a343fe836915c228d20c0c0311c2625fc2368e1307be2bec3f884d910f206047028882830311b470983df15f61fc426c8879110200c4347885d0d12197471084770952285c294818109fe203c27a84fb168a1884581446d9c260f7c23684d916361a3c261886d1c0a218a261c65d0b12384c1ef846d09b22c6c01884c319b2379a261c46d1c2604c434384c28b130d1425444c385f23852236c3810d0e1a3c0188e1307be09a457d83750fde1fa43f68c5d066e2b7c632837b0266130c1ae87f502e62c0c00985890bee1aa450943df80621a3c346868707be11b454f887f10ba1454098894109961a044af4a9f88da00c41c0897f0d1a13e440d46398bee3162236cac108da220c31c8db910f118e623688811582220c10b83df0d1a21fc347885d026200c432d83f11546329c27f8ae3110e117407685670a5614a40d98639153d11b66d98ac107be00c4347865b08da21b410b845d020620342b385d11c3a210a236c13100621a243438e1708da214c19b8c6515ce2c2470d88489c2f0e0413488a319b6336411a8d73104511b609880310d121a1c2368e17042e2d7c66d8cd9046a35cc45c4e1790aa0cdc6328ae71612386c3d249ad8212385a236c1310d121a1c4d68aa3093e13fc236821708ba03b429581b307422a7a236c6730d0221546328ae709f611b26d9cac10d1a2a3446b845d020636ca711c4fb00252b067098b1b110200c41ef868f10ba1e3443c868f10ba04c43448ac11c43221c5cf8c729583197423b84a9142e14a407681b309fe057426580571581387e2e885f317a2190258dc0310d1e2c6c1c0880d108617cc70ecdfb1a291e3609883f1135a30d42ce89d715462ca424f805304be097428f83c7016a1e340094b1b87be2c6c7094e1b8ff63866084806d1c2f07840ae4b1b870204c42ae80310d0e1a1470b8b3d0d721b644118b1b10b1385e32e868705f212a41a28e1584e608d466d4e138d1a2a3443f83811b67206c65ec851162f0cdc56f8a8f14cf13ec62c43df95f60f7c509c80115f61a3c3f7826906ea1fc40188687066e33641ae8b171009131e36d893a87bf2bec3f8826906ea2bec34787ef0d1a1ff4018868707be201430d8a67098e31721efcafb0d1e1fbc34687fd0d121a1c17c83810fd20cdc62e8ae706ba04d4099823504be09741398277016a1fd41068057010e1fb456f837b02e6004c1ef80dd008500c6509868915f6201c3f3868d11ba04c40188cbd06d2381c12f894c997b1a2444480310fce2bec4038a13070236cc4124c538d0a17cc2ba822304561e8c526c33b197900c6018868915f6201c34688dd142604c4343836918b910d60988db680631a2421a803111e21a2457d88070d1a23745098131149a36dc4204a4d8d1223ac10b87e715f6201c509845d020620945af88bb10b6285648b87fa911b0e0441244358d1200c447886890d1a237450986870bce1a1421a8a190446216a21ac54f0fce179c5f08685143201043d18c49197900c6344868d11ba2bec40386310062136426b88bb0dda10d46dc88ea886b1a2462940318d12222457d88070d1a237450981310d0e10d4446884106d609640188a1506c20ce43d1488d8d1223ac17c888c886b10d42928689149a222221ac68915f6201c34688dd142604c4343843510820dac12c8031122a32641b044358d12239431886ed11121a3446e8a1305f210d412e89d7117611dc32085d11c231a1435c488d8d122bec403868d11ba284c098845d01da057402b8a48886b3844344888905f218c43448afb100e1a1421a88bb08ee248c32044358a9e1a2434688dd0fce284c343888d07e230d42ce83c7086a2d8a708c689111218c4376852514790d8e12c83629c1f147c05a4e0d8646195a705c51b0dad382622883e29c0f07ac0ed80b49c0b085c5af4cd38b46334a701c10917f5259e342822712cd380600d87f49bff078405a4dfd8026006c00e87a49bf70ab459149f7901227dc4134df990a617946274c13903e215427a8c650bca304a6fbc25906d6223c05a867f0c4a21da48bc31b03c2245a6fac0d10c9d37ce2f985749be308ac2b74def82122ec2380c70103a537b612e8594911f34c4447496b84a225aa6f5c229010e010a6f4c5fb09fe1b526f3c8e916be22e26f1c10900da05926edc07b1ba9376603d80b49bab07840b24dcb8a421b5a6e2c2f918f936e632e88fe9b6f0dac12c894c96bf196c5af4d21846a0f9c69047cf8702) (ReplayFast.packedGroup 6 0x13ec19b868507ea1a9c269867d0926127c2538b4507962fe41598d3c82b30564094888d16de214c6328db1109122366a5888d02b204c46a581111c5f1d9c71d4d4b82b204a46a5885b18ca2b7c3d18e1389ea388a6a5c159026204446a58767106d352e0ac81310222245c700820709ba0d2409e8d4b1c5e2c5a6a5c7671c25245e3b3885082b3081c0ac891716df0e0440e491791ca20e447087d7066e247c6a583f710a62c4c3fd84dd1bb2245c37688e31b3624ec30188df0b6218fc10b8b6f126d393e05d87289a970cdc4298c651a95393671b8d3c82b3056444681591c970cdc724c85b06f62b7c0b98e4189f6358a70dce251a79056619b81591c3604f47204e47904239161f488149c87012402684bc9c8313741fc83491c7638046fb8de71c7f14145ee83491c7b38bc71cc461092a141432c860d1c7214aa71dc381103538e60de81cf1c5905660ac8e3786f20acc0544e2d8e2612a438e8caa82b3247c70d84dd040e38b44138b1306b6209c0be815502b22a2c3d0800d011e02d40c8891702e613ec4fb862d0dda2e1c35c82ad0ce2173a716c2071c5a38c4131894c9c6b03b42544e31929a0b9c1bc4dd9809e3762716c2071c3613740aa81591c5a38c471a4c9b85f2326a71ac91f16262a2c1bd8adf02e638d42e885f717b6004c17c863d0c061eba71ac6b909f61bb421f891701692a2e00a8171151602d2709c8d91c260be43018b7c9c5b386c7164e318cde34f2716c159040e247c26e8349027a0dec584837902e638b47008e309c6713ec44b4e3190a238be608838d0a0a286c5ee852b1956073c38d8b6c9c5b38b43cf82b11c4538b642888570f3e141469b84951356003432c857d10b202d40438a3705de16241394e2b8bce169c2b74e2987022022713cc65104d386e19b8e271c352ffe2f98bfe9c4f1a9c712c365040a0de2710c5f31276329c1654e1f902a347c40f4e1d8702202a70dc2071a95385e27a85229a971a9c69ec36506f20b9c1314ca786121bb25fcc5e10d7215b42e786450dd91d9e2828bdc851f21fc28282590d4a1d9c331828f09712b8e0888bdc840f081c4cfc36b04b221de3528d588ecf141412c86a50d8a17ec1ae867f10ed08be0e28d3c840f08bc4158207049b203c4228103095e28ac1e58217194e220a103c17d045e2204444882b049a081c26c892510fd1306284852a840f08bc41588791a3e220c26e86a502620cdc2a786850d061284260876700a609741e38109040d1d9e342854f156e267c2ca424d910222242bc8349027a09341fc84d910fe141424a8df717ba0fb40ca87690e3e352a126c8810af20d2426e887909621d9c04b80c100c629145fc824d04ed1d9e44088791112347c441854f09ba1a9419b87670a12065c32c85fb0d0a1a0c260858f0b361bb457188868ecf0744395874b070508be1178e14849b09341f787670e7138561c0881d10a60cdc1bd8adf02e6103e27d8c4e845f08bc26c83f90af20d2409e840f1bcf0e044128de7103537de2828c9496af11845ab440f845e13643528df70fce210442d8b1b0ff62c4c3388685122e23ac478821705f209cc11a840f15be18aa6fbc4d907f215e41a4813d1bee379c41b4df7827a0d242bc83f909b237b46fb84d9124a2c5a709cc6511b6245c707c7fb002a00343e04df79c020e747028df708c234dc45e4e05877a34dc44a4e018092013453587d09bef0e740e781bd07420fe42bc8c571bee0d1410b84af11ae0f2c6534df787f228ac13c8273020a01a438287031b4a08dc38645df8bbe37be27a8c5898af14144bb8d37150e14a435586ad07da110c62b4ded90a2379e282849517ba12dc1f687690e3e14ac24a81bd1a9732ac254422f845e1a9419b8d4a9b731bf45b682f1074536de6538db388a22c8a5fac5051a7e14a42958471074206f41ce89771a6e196464783ff17e9352e1c084dd102a202468f881f0a9e1a14341849f1016329c22884fc9a1f0e742954ae38d7211dc70f422f9a961a9426e81310cea19cc48f822f02aa041c0848d0f1a620f1421c852309a508be3428db318ca08bc5714db382622a363428b09151a1e943cc8d1f0f412a363428675001a2b04546822f1b6313d427d8adf0025352e26e81311a96055408381091b61343e3528d0e9b631a9419b80b31a6209745d84d7d8bda0b1a6a5c4dd02621a9419b8b091a96155c12e8c6515c61a0c11784c1156e26ec4cfc59b0dda267a6a5c2070f321e843cf8e09194e1e9468fc21719cf0f3c5618a02994f2f84643c6ed1275081e19b800d09ea13ec0098555040e01045af822f0bbe0ab437685e5133e173a5afcbe10bc21bb435c4b29837a14aa591cbe10bce0f8c0208a18925320dc494880896370cdc3528c650ff62c6c0838dee9637022c0f08c65032213d427d817109462ec4643801295ff01b405a4afb820e04243e042078d4a1a0c560849300da021c1034ae384ba15640544ac18f962a7e48f80b4951b01b404383e1808613ec1f047cb8d4a097c1b241338676128409987cb01d526ee2ab8dec933f267c35c40318062339c345868f10de2bec40181310d0e26ec51ac36b18b9284e10986f293771a2c0188ce70d1e21bc57d880302621a1c58a885718ca336c15382628cb705c4075445d880a1b2c03341819c1e1b4a018c45d0d1e1a1c0188a8d0302)))) (q (q (q (ReplayFast.packedGroup 6 0x8a40948bb095ff24ec560cd990d7213d42f08896939f15442e749299c8e37da325c64b139d24562aa8e508e5b04c448a415982b21cb2126c19f09710566494882b02b22214126833712521efc0ac888500722bfc43f850517ba04445608e19162e041c6d58812962f07845ee811102ba01ec65e887895ff0cdc48f86a5026234bc4338109020e2c5c1e24a8d89e2128a53bcdb7190d24a65468a7712512a36546892901da2bfc50d8e3a95ff2bfc58dc0ed14352a360ac8a8d178a00e41c08e1a951b0cdc09886a7125200e40848107123e219c71b83c492532a3458d8837066e14140ac883d007224a43668111123e1f2c6a18e0f1061350e2828cbd892a2af45434b1b951a00e46978e28951b0e040ac813d197a2a3440584b10692208470a83f91bcd2a3665e81591bda05642588d430a0a00e45718505151a013c6ff4a8d98ca12c458d87fb03c2057403d8a8c9bdb0d2409e8df708c212c469e85051c862fd46f64d43866e247c01c8a370222215c6328b131a861fec0f08e1915161eba65ec159007232f4410881b1c37202c70a8131066e2a8c4cb837a9c2b387c6eac93b0d0a36dc3764cbd807232f2500c33714021fec70d8dd49a9705bc6a54cbd997a34be19b891f0d4e04c40998acb10ce1f2c02a80b503c205740368c5b078905660ac872d9c2a22020fac4fb15be313a0acc1f50e5a056443f8d2f1b9b29d4407415982b2373264cc6a702622454500816119320fd2713c937107507d60ac8dcd03ea0d2409e878f15fe38ea64cc0751931386e3fd8c6500da1f02707cdd91bff14ac6d8c1b302b92b2e3538e4c82b31cb40a681590af22b2c697c109020e204c58bcc65108929de1c088090212041c71387a082b31cb40a68579069204f41c0878f02b229dc40d4159827a0d243c7872d029a056457fcafb18ca2142396c1f50e5a0444098876710fd1cb60fa8579027a1cb4565c80f14ea29dc43f472d869205f453b887f0a0a1cb253bc6a7122f0cdc70d478f9bee14145ee8e431c7907d60fa813d1bee14147218e3e88231c6411d86f283eb07d420881111c762c5c48b44119c760cdc48f8411007205740278b091c6e299c57f87c0882307844288c651c1d098e3b483ea83eb04c43538579159607d419b80af06ca389413141f58f1e04c4353803910ce0f9c09983810822208c53b815d03ea033c0648d2f101529de2bc81310d4e00e44338a7707e91e3e2bc81310d4e00e443383f5026629dc0ae81b303ea033c06483e70f1e0f1410083810822202c6be88228f1f00841068381082238743c7822b103d283e3408c99141d15ce34285729a5f17b41654a7780ea04c4353803910ce29dc6ec4acb8262056253bcc99078a096c1b2478f8a8a26a42bf8583126e2eb4304804b07760f4c2ec878f0f16268c37886ad1595056635381588823180c353857f0b0a198411a86c509fe29dc1b241598af2393201cc039111205643a988dd092a0e0426e88251c6a10424fac305062602d2208c07f13ea04a42088bfb8f46276c42d4411825a01fc3f3836b0822216c6978225016a095414c44118822216c1128bfa93eb1f9c1b5815b129e21f2209c3d7094d054e12a8292807300e4440815913ea04c4094815102a613742098b6e9aaf0f746f58d57061a349a209c7d706d6214c4ed87fb01160c4c42480d3082634ba4fac75313ea36c45b782078212081a6d8c9db10a527d63eb836b09ba01fc0ad894f16de21f643e8e2c84931bcc39a8248840f041c424403982b2081c01c8db109fe141443f86a7026213641fa84d30d0227d26d8c0391b6204440988bdd10fd36c601c8e2f101e37fc6d849cf896e199c4e785829c5f00e40ac836b1bfe137403f894b129a09543df8e551026041c7174e5580e60424717c87d02b638b60eb80b49bff1d4c0ac4cb59c7612f41c08e46946b06cc716487d80f207840ad418983ae37fa01cc1890222395426c8e2f02b20dac72a818900a204a4096820709b2044451b81510d7a19bc33d8a350a0a0dac1bd8a6710fa05cc01c86ed0d7236646c18c58946b28d45ee80b514cf0dec1bc81730562299a51bc76711b11af67008a370a0a118c03f83f906d60cdc6a680b5016e00e446d86030d7a2db41ae8763046a0fac2c246bd8c0614141b58afd16fa1af41778851046a0a4c4ed82250f8128de1b58a351a9a02d251ac0b71a7a38045ee88bd0072236c3018b831756196435586ad196900e603f85ad061a28dc4b8829d00721f020c4ce5509b2081c1a4813d031238ec5e28a35073a38b64928e3a946b12542828925037a073c0e387ad102e12e432c860d1c59062651a81591caa01fc1b58979199a07840ad867b03120dea72cc94f016a00540068017124a1f0251aca3502b133365708ccd1299395e50d87c09cab0cdc72a46bd8cc21af42c04e5582b20dac50084dc93eb04c435389f49ca713d46274d7585ce35d2726c3371c99394615685ce9c2f030c5584d3d877a0efc44a8505096d2236647866c82b30564446880f1a7a36c653a887e9a7b203c10386a70262136443c8103140e12bc5158883066e21141e5820d0d0a2ffc69e488d82b2081c09e888d10fe2204444850502fa0d24396cbdd143614ac2948c291956030c38d872d03a1223641584d910f2347c44688829a97075c0c8488d89b204c419b891f1c2e) (ReplayFast.packedGroup 6 0x13641b083d187a225aa1b0c36111b12856434878f10dd280601c812309ba12c409e828f851e1f7446488b7136e25444f2c23d0472000669f8c290e1e1bf4494871b00020492091c86f10c6048c68f887110da179c3428843127613ec68a8551055a2fe42e783e30c8a37c24f1c3d3150d0bae27d84f513c507fe2ca858f03fe0baa4f1cc4f150e0f2c5af472981861ca24d6c2411af237746d38a9c933f13ec591425f871209044888d791bba23f419983350342183409287190e3a097c37949938a0a25dc4ca86590d561ab41a8877d047a2eac307497196ae073c295496d86a20d4c08f8cce92d712c47028df708c2315a1f0c08f07c1256e4da89950cb21aac60584651685253e1ea856892970e8c1398279037a073c11e86fd0e0e01a401185d6925330343798c4709320d4c06a84a890fb21541e7884a8f9719b435f85808cb714144148389136a19941a88df7086b15f432c43d18a0a390c4bb8d37132a198c4888e3909710d8609e836109b221a4193883686c3218c418832787120a3e12089111bba23f46d38583066a265402484650c1a0ef428481250e321c74623825f8e260bdc5e141338942196a091c6031b8902ce6b888ea8073048c05980390d4a096421a88dd026601fc45d83f318da23ac12ec3cf150d00e6059888911ca0e04412812306d61f9c46887e500720d2409e88ef051e237424a813300ae01fc45d83e9096e29ac2038507022211e425480ed1956057c38e887d059a1c4a099c0b30072048c4448381104a0dac4f1813302122fea099c36b02ca07844a7412381662224472884100720e0441281230266097c12e807b016622241c0894f1049097646e88bb07e6222468f88eb092a0e04412885b04ba12a4076894b014e02940f0806d15161e8a12fc8dd04be0e0441287e710b60c9c10b833718ca0f441b08aed0f450f461fc84950af21f9c46888a902222f7425d850107da1d845c68a1511e10d86084833702ba1f2c4d68e2c864f1254475859d150e12a41e580ed0836107c1f3846f14d614c40888db084bf23741c0882511760fcc68f88eb0a9e1a943f3885b14362a1c07683cb06c209743d1812902ba06cc0eb81e1142e02d4478825f0b36165212ec54f0d4a0ce412e82231376082c2cc859b054a0aac31541338d4a23940988133064e0fc443381d718b61e8c03a810902b90c9e35288411176347c475854f10b60c9c1e8803518a50c9e47581310d4a216c19383d198ca1e8a193c10906c205741e581b3064e129a091c3490166222442088e511de0e044128039027a24a446e812311760f4403d894f90b6252e3f387fa88231a145ff43d1827a0d2442088ef11ba048c45d849507ee222442d8381104a1f9c63283d111d6085c49b83cb083628542d843d190b61cb43d18129020e05740d98531094e11bc62f4123892a1f9446888a907d2126c25b8a6b0a0e2a1c1e683d1024603d4254412393ca048c208858292530e044128131159504ce08381328e5b0f741b0c22b1c0505662c08661170502ce0ac899f01660d8440e838111011af651484b886c300e40ac828f01662354470836b06c21f5c4298c650ff6081c6ed436180720564059849506d622cc1f484bb02220d8402b8405079e237c3428aff0dda25b4429436186d605844a58206864f264c295428f8d4e0c9a059c15906d602cc1b08435051d0d860ac8039110a1d4c43f8dcd0a0a29fc1b585050c9621e403f816303c2075c66640b38166267c0ac40b381661a14337867502b20dac01c86bd190e0d84494807f14690d86098872d06c20f9c11a896a8d7b02cc337867502b200e419386bd0a0a19bc1b5867512e22f7235ec36b1a62353448f80b510a201e40f08c6515f60592193c36b1932041c4ad40b381661a9c35e815906d624a403f8e3b0a0a00e419346bd8d7a02ca3b8c04f02c11af60ac894f0a0a2f7408887710d79253e353815906d600e43b889e30d7a21440288c6515f628023b8c079009e1a9c33d836b123e02d44a781110ece299a35ec15906d600e40b181e103661a9c33d891f1cb102ce01c815906d61dc403f86bd016628d671d8505064f2f740888a3502c502ce0ac836b0d7a04c401c80b3046a0c9c39683e712d72d4c5e246bd82b21dc403f836b146e00e44f1895b0d7a14141b5807f066e353448f80b503c22b8c0b146bd86d601fc4f186bd11b11dc60ac836b00720fd43968acd02b20dac01c8a3706d60cdc6a6891f016a01e40f089e302ca04243b88bb0864f05641b58a3700720c9c58b875307ee321c03f836b0b5625ac20d83dd12ae3124094835e990f0e0440f4b1782b20dac01c83f50e5a2b3671d836b066e141465a897182220d7a494ce3b070224a2193c15906d628dc01c897100fe278c19388e712b61af619b8d4d123e02d40f0816302221af24adc36b02623264396895b02120f12193c36b00fe278c2d5896b12ae0c9c08483f719ee355a51bc05100a602ca4f1c129020e0582193cc990e5a0424083832692e305641b5803907ea1cb44b888d711ce22d4282864b87d2192a4b8c15906d625c4643896d844e16a44b689e3159a01cc1f14971807205641b583f50e5a25c44288b17146e044462e4b178dda366435c84f50bc22ed40548013003634243cc49718b520dac19b8d4d1a62247c05a830d00f207844b8829d02c6)) (q (ReplayFast.packedGroup 6 0x12640e2816d0a6202e40c146c180722174193838f07221ef443a887b15f614aa193c17d007221743de887510f61b0427f850510fe177c442832714cd177e1208ddd1b4e177a360c6c9132a14ac29486630d561ab41a881c5036e129c11e8cc28077048c01c882b10ba1ef443a887b06c204f43a28391071e00ec441878f0a061b044a1494f84822c324a1c32d042e28bc07a8105094a129c33683d3183d00ee091803910ba0d844158745071e0e4440787bd10f604f43c7850510fe04cc34284f509f62d142f086b90dda154441587bf007638ac63788448e8b00e442e813d0e8a00e442e850510fe13fc5498885064e29fa3a2c7bd10f626541a88353047a30a43c743d185a20b54180cc4d06a10a3e06280a118d61d14180412387020a3c404812306c20e2409e8a9318c220840888ac307f228541e8881a8cb70e24565865908ca0e2436489950cb2198c35586ad06a20b6c294852b094e110c56687748bbf044426583e70b0513064a180410835086610c894e869f2f0c034432787e22a8c088834e851f048c1c48039051e0c9c41b85050cb632f44b5438d865a0e2463081110242057c4b681b305ee0e8a193c123051e00e409e8327071a177c260497185b60d422efc3891596381454989511a3e08f446b88c50a0a23e464d8a8b12490c9e1c4813d07f2177c1e8832711b10e36342838915962a4c5148e0511b223245fa88b6851f048c01c836f07120d8409e828f18c204cc088838d12e220c44138c650f4204244c9438d92a208d43d884b10d0a0e344eb84fb09ea20f46148b87048a15442f086b90dda38ac106890901ea04146d287190249257e3428ae2851f048c14784b100720dbc1c48361027a0c9c4af89e50d460fc41a781111546258427f867d132a19645598350869f1a8c1a78353046a19944ca86c709fe17ec59d4a15954625844cb868106f5279642b8d9f18c204cc63280ed02221ebc4c9c07502c1257e091828f027a13041c48acb096204f468f8c6112a223144f244c187122b2c44588ad116a13044a8428f827a12c4193868500720a3c571885718ca04cc3d7872d80ea1cb2147c68509620e24514828e824700e4406895f0962048c5848992824704f401c8829142a177c091495f807221a4406895f0266264e01c88290f760d841b78993108631944178075021233dc0b28ddb016a0a9c0c3c18706f9257e01c895f10d12b8e1f886a30b3a153c5b081ff1c55280633d8d4692bf00e441487bb06c20dbc4218c65024604cc41780750212023c67b8ddb02ca02d40d982a717660e8c43882ef1af904ce0838132824720a4500812286c3257c440836116dd257e1b0895f105600e4407885d0f7a21d443d8ae307220e3c57f887909b221fc2828495150e37dc29585290952110c0e2817f191e2f3c5ab84e71bae1b1257fc03910ba2b8c1c78391101e1ef443a887b15fe2bee0e28afa95ff203c3de887510f614c423c86fd15db040c5158aed09512bee37e810316b628ac576c4991afd2b8e01c880f10ba21d443d8a6709b221fc2828495150e14ac4ca84a9005607140db896c94cf00e442e8879101e281c533495f86c2257c7144acd837a377a4afc36112bd2b2e024804b069d257e4af8389027a2b2c25884dd07f20f42565c95f1c761364561c3891c3a2a4c1c08e151789257e01c895e86c30d84440803910d620e41c4889911820cb454989b711c22b0c26c88d502422b2c46f8217145e04144b682f7133609e2565c68505d52b0e26e8a9d827a220401c886b0faa226446084b11166097c47088531baa237c10b83cf158628ba1b0c03906c220ac565882907122a72565c82907120fe426c88370cb625aa54ec039105226dc4a8813d09ba20c4258838d12e320ec4138c6512e2042408387a092e3319409987a1011e13ec27a8ce7170e08344ee438d906220ac3d888330d0a13ec27a8b870bc21ae43768b23107a0914000c24700010d861c68361007221741c783910f7a21ec0be813d0076136443f85050f1f14ac70b852882670cfc099403b90f2347c44187bf0d0a2c2427d84f5168a15444228c65055a31bc4098bf9007627721c6c36100720e243dc838b071a04f44c983f909b221a4282878f12e237da4c9c38910ca217c3dc838b071a218c68f886d0d0a345427d8d3f0b7217845b6870f17761ae407a81050dda35fc6d28b2310de0e6c11d8272826704ac099436180720d8443d887510ba2a4c53f83f909b221fc6fb83ed0ec21d8c3cb899294ff21e468f8a6791061a14549888514ee211251ac6f30e32299a1b0c36114fe28d2545c1cf12b529fe26c85de8aef15dc1f645df87f215e401c813d12d621a445e87d1112a254442885df0982235a2efc54f0d0a17cc49d8b790bbe1bb2533cc29024928d601c83611402137409e8a350d0a0cb44a88c0b14ce222c45688b50983085c517894b01ea041417b83a10982333a533c951047208f44db86850962347c4628000946b00e41b08a01027a28d43e3888b115a26dc4a88a29116a085c517894b01ea041417b8c29199d28d601c8361140213743518a3502fa254411a8a6714fe1bb435c8d990ba230ec6094a7f89f6339427a8d1f1bf9299e2db84fb09ea347c42a83431bf928d61b08a299452267c3764a2994ee2b02500c8631a3e210c6ea886c86c300e409e8a0107f2) (ReplayFast.packedGroup 6 0x1fba09cc34902710e2e1df83bb13e21fca09cc00105e20d6c6088c0d02710d6e0248a090f510bc635685031a1e1b2209cc0010072267c392865b042e04e41e98c370ad104e610b899f16260cdc48f800104d20dd439a82f10d4e13ec27a86c102720d6a178c337146e1fec05b82f10d5616ec363839b18410bc6378892b0f160bc41c58c2716fa176239ac21715e215ac2b3802b01ea307a32dc65b10011c96632832709f613d436087f50cb72b545048aa1042a0f861078b9480731fb456a8215041e2824550899f1729000601c800111120e041f088248ae701fc1ed804287c3216c6328b090f46089404789dd040f13d4720403980720dbc0008841111223944398381104a216c1f088ef040e196c46e8c65161215cc3d18d1f064e23aa32dc8e507022094196885b0fce23444548c6502661e8c0108109064e23ac10b8d1f145e22ec07a83f11bb62854088812f136e0d5405a83870736333c153827919ae0de427f8a00840f00044728039040e237426e83f90ae722241c0882510e60f8442d88d111521f9409e8c6516121e8c010832711d6085c51780f50ae60e6c139834d047215dc5354573842e23e4196896d05ee252a1f0c88910e6216c5498c6516121e8c19388eb042e3272103c0011112239401c8873065a216c46887e5027a12c426c88bb1a3e23ac6ea89931a7e23bc1208a9306aa0e1c1c289828077180c64f400180020f844408b6f000200ec429807f161231941038849044a023c4ee804307b6394a1f0c001110200ec1c0881d10a62c246328207109201cc112832707c110d62a88d02871b15442f08a6284bf167c2b94001871a097c3de887b000204f43928391071e10d42828a750f1d10d61c6825f00021c941c7832d0f7a21d443d803b04d204f442284350206264c48484af16fe12a4106802d0cc6199c1b0888304260f4c2b18a350dfe1bd437983550eea1cf439a82a1049618242e1443598ca203c584865b10260894039880f0212023c02189dd086a0f6c4a1c4f5168910d608484348e4b1ef443d813d12a226dc392850514ea048432c82db0f1d1c964db811112a21ef443a803b027a21fc42287251286040c4c98909095e00b451a4943908a0cb43de8875101e196c4a188828e4b08d419681f9048a1c94442899d10f10a3e1d1828f0a610bae1c4850505d6324a4cfc50916510a3e168828e933b16944ce4983960e04924adca35024a090c58342eb8712130c565850514fe0bac47c8df70cb2073c1f482db1452256a4b5c1cf07460314298494388f2264c51a4479820a319a175c3890a0a25ac6fb8659132a15f41a840018002097c01d813d071a21ec3de82eb0f7a21d443d832d007609a409e84b109b221e4392820d06c2220c1e78a070426086c407892900161bcc51a8739136e0d541c78bcf049611e43658c6516122844204857d1026174405e808f0c7e24f4165492981ea30b21b0c6850be6196c4078103095e0f2c35c83610ae11c961a38103101e196c67388828cb7089c27a84fb168a1544494893a871b00ec392825f071204f4702838d0a0a196a494c9650dd91c96258825f007604f41c64679868a2e8a261c46508c6196221ac073044a0f82206c225052d0e366608c6107120e340fc8acb068a264c61484af024a00b44948718871b3304630838915960cb41348347020a03d46088c0d1852196c09285030e321c746d282430e26073c1d1828f0a610d862d486ec85d7137443f850514ea37dc366812106c214144a8865905d615f44c14361871e1e3a175c50512a21964392857d1109000612f88450712330400084dd10a20fe42828df7086a25aa000c8450702202c12f84f5198231841c4803b027a12c426c884b05d6215443e8ce70426086c2588235109a1ed442282690002215c351836110b211dc69f84c286c313ec2d18ce5112d0bae42588450702202c42687b5108e330463086850cb6142427a84fb132634fc44b81250bc21c7435c87130dda091c4cf885684bf00e442e803b070220344218c651612346a06fc389128500ee06f803b027a230444c87d5007221ac41c888101ca23841b0836f04be237c10b890901da0414630838d022223544b08a9c84bf00ec09e88c111321f5401c886b1072220407288e10d0a097c46a838105d6207212fc685007604f446088990faa00e44358839110203944708ae3153903961c489ad04bd037e01d8881107200e443583890fae214c54988e101ca03b406f840d145e237a206c6730be629dc4af8c090946088c115843881cb00ec01c886b107222041c48a9311c20dbc44c88c106c2039446f821712120414630838d0222235450a8a9c81cb00ec01c886b107222041c48a9311c2214c1b786790ce619f41b085f314ee16746048ceb03fe0104111840d078a03940b04a778ce629da545c3e919a929fe2828389136a199433186ab0d5a0d4447c84b70cb214bc16d857d08eb2d04307876d0f3a11d438b4a6787ba15c20acc60302b128a632c86c90c0e2eac64749e5892a1264092499381ea2d1a4a1cafd0cca24423a2c85718ca0c9c3d7472592a237dc69086588d830cfc0b88d6f00350c9e27a84fb011e08ac091c9dd002500ee1b08039024621ec43a87bd10ba20ac01d832707220e3c3608503017105b61208585123a0f9c64640b982062bb425487250dfa))) (q (q (ReplayFast.packedGroup 6 0x74e180899f168e0e0406f88091016204440b852507460654380882116b6207c5bd81d30a4a1c0441081950f5a2b5c39485d10c7e17ec27b84f3122a2ce2125c0a10e2e1c4c39c87890e3a14344f2824b000e07ec09289e311192cee1c08b4283a7025c30381d30d8e18f439586ad17e12b5e0ca87290c81037e17c82690702267c2928b470602037c0ce8acb09860e8c0ca872915ae18fc32082790bf6174427c8b5f1042228c27b84f30a9e394459c4195832a2e44332835286030e0459d8d4f133d0676303823d0601066e0ce819b132a0d4a616c3d30baa1d3a286c6030a1a2bf25adc59f16b51c06261860315fa18fc31e8a370cb21aac356844501860664380465d892a19720b6c69902d930860828da495671a14559494f8d32253a447c6a1111d28e62d28a388823088c2084c058d0a341a32ec65d180902c602380b080bf011c02f4aed981a2bb24b6c69b12d911d6232847495171a5c54548cb95c2232a394c45f0e512ace49d8ab282b31a440ac403b8d2200ea60fc3391c492ffe1e08c1e97f71a5c6b04bf9801a39525fac6931bed2f2e19b8e30911f0dac44743638d4a0d8a4fbc45713ed2ea60378dea9473136451c40778b4a01da5cdc21713a5291e0188a4684bf153c12f4a358d2e28d25abc04d16ad2e5e34b8d3a959f1a8456749b7806226da21ac68508692df634f8e0a96e71a8466d4b6f8d4231725b6c69d1af526ee35289ba96c3157459e48cf85ce233a5afc4f910152d6e2a7896696a701e41494b47933e0e241c08b3b1a9d2d0e27c87e896770e044cf8b2389f213dc279880b15be2ce258bc4f910112c1e023804b0f620be413b4aff8c7a18fc222847c95c728cc3648b9715c52bee080839d0289143632c803b0cca1ab41a984b50a1914ee0e4853a95c71b1c364860717512b5e0238e4e8f0b1e141254ad18be2225a566c01b00262b5a563c5f716cd2b0e2798b3895671ae46cc85e109e6225a54ec56109592a161dd83c10ac92a0e2d6830d1a2e02d253fc07902c929de1e984a694c719dc2e74a37877a0f042bf4a35892a290a514cc63087a2b1a50ec07f0b5a314250ac6a51439267e35d83990071267601684ae9303168c31747858f0a1ce24b5c2d11205250e03182788eb705cc55f837a86c332cc31d4039807200041b0896b0fe21d6c440810116fe12bc6ca802d133a11fc4a18ce28eb7000401c87f1110204041b0888712d608343ad87bd10ea21ec10b8b4f110626043428a19110a12a42578d951796199c1e58d7f133e1bf44dac2d90b010d8601c863112d61d6c37689b506c126b62fb8b4486c320ac00087f1110204045bf820d10f612a42578d951436124c016887f133a250c40781c3028a052c2988a170a562114088819f08f621e427f86c306c2261c4908883110a0b64586499d933a19d44d68378936b085c441893b10891d6e01c896b0eb600043f8888102022dfc44384a9095e365433183cb005a1b1c36485fb0a12267c23f81c3136a203a23fc4af0a62052c05f8bb9080211fc035877b8e121dea4dac4f512862b444ce86710b9e26b61568844933f1ef443a887b042e2d3c6bf88830dfa2f843068884933b00b41e5820d0f7a21d443d85b9086a220c4c1c213120d250e27d89428eb700e444080010fe225ac0808b7f0f7a21d443d84a91436124c331887f0d921b1c57e84ff0a12181c2ff888508ea14c40e58bbb0eb621e40a38111130d25ae01c800115aa1fc24b2c7fb0636246a4adc057052d25466d98be0929731943eb8c4f0d82247c112843a923f31943eb8c4f0d822774047843a8f1f179415682c48eb7009408084a9095e198c24b86c70c0e32cc02f83cd12411d166318b728e6b0f4c257472596fe241232dc4fb09ea11b21adc5510add0bc6647892b1966151c2e1413998ca0c9c27d84f50d821fd202fc0250202017c1078b92822701ac0898da2816319ac197833101621bcc382806a807300e409c42eb8296322c1d1413980021ffc08087d51132365456a8aa1143612bc3318497005a04e44358cc118c2045c4da81f9173504e61068853070220743eb87d51132230400087ff066e247c3fd80b70116388446f82130dea1e045b686c9172e143201cc001070200e409c87e91412044408081cd147e205c4cf8ad5154214c42958a1b095e00942498663017e100427f8e3b102a24844c38d2917890a3e0fc89b0827300e4000838b06b6267c178865b06920e246608c6112d60a3c0e6899305d604e4392428f933e30441474725865a3044400847912b5196e01c899f0002264c09c865b0e4a073451f8a0902022b545508531004a286c2578b951772049c20082130e321d6c1eb472580021fac63284fb09ea1b0423687f50bca0ab4541465b8fda21540e68a3f14122b5455080250bb3084c5ca413989f613d409c8c65064e17cc49d86c10dda1e843fa85a9044e040454241398d0a1fb44138ac1112e2b543768551041a259201cc38100020e2c1ad80390fd2205c0e68a3f00be07344cf8d950bb100e600081390071176656a8d7f1b7100e64cf8c1107160d6c01c838919823184549896b047a1bf42ec865b0e4a28bc06a8105199d1c961c588011b5e36546bf89088cb7319434283270be613ec27a86c10e8a1fd46ea8d89181117661c587ed1b2a0efe6bf8ad4807300e4392865b1bca) (ReplayFast.packedGroup 6 0x45c08a81f9004a1bda481cbc100b20e8c4818871114a23344b5490392062ddc3428c6500b20e8c27c85ed09f613d43608101147e12bc4cd8bb515aa009c435827108fd2ed608084af147e3034177805917e22ee44db895312122ed408b82d1004a2f2441d4bb984d2364442487a502020cb423c847e96ef2f0402c83a309f22ddc5dc8bf1114a25ae4db8a3f12a62ed408b899b12d5240e42c8bb90d0a13e4421890310aa36a4413490397e204041348bc100b20e8c0a2814b022e266c48182d112a52ee636c84f516921ae25bbc8710db2361a286c1110236206c5bb850c88fb19043478d930e9e2ee423e4bb5865a04040188b99175b08544844b9980b22e6460142eb92a6242411a820d05d51de6339866f00aa134c3e9450d8a2a143223ec77707aa11f41a88c470ef12df6249868296932f6c5a685dd10b12c9636c89449647040439f874e95f7347405a450d8ce619bc28649e7891a279a3ebc49309a51436269850d09991f3e5da8b490bba23a203ec07d08311e6e27f8bdc8c7302dc035405997fa18e435a863900b215bc3f383990702209442d84f909f613d45848c651ac61e8c156808f06fa0b1c0b78ca68c7301642b786390f3619d41c08e4910491e6e02c856f11ba18e43538d990d72216c63285e5066e197a31cc0590ade22a43f388d110e618e433a868511d62bec080832d0702209442d8479190d18e62b787cf00b3040450d8058859b0d7c1b2828706e90a0658a8b6f06ea2dcc12a83370d4225e46c2839713ea1b5c091c6d10db6148202cc39d02020e6409e80591c7621446328b090f820514088812310d21a8419b8adf1916361431c4123961231943e0808f121208344ee84fb1bdd01662b78101073204f43eb839b07022f045928a3f07162dfc646814502222c5c34f813d00b22034411880b16462dbc5b98917066e2b9c56f8b130c52208413e82810dae2df4496851f1672174405a808d05950166646869f161213d402c832b066e0cf41a3882f1086083404784fb0245016609e814502222c24018837900b20b3416e82d9071a0ab4686839786f20ab41bd816f16122c8c5b78b73122e2b9c314827d050202d4368891b0bee1ac4125438d90862c8c5b78b73122e307c42b828718c61e7c586838d10a901661bd8bad162e0e5c5a780590f35323634f86d9166a1b4a645c33716460d7c5b9891705023642592c7d7178215bc4bf8101070a0e1c5f88909147e2dfc02f8025164a11fa3cdcd850f362c965928c5b12411e6e42c883f17b61e6a643c32d070a0dec1bc816f054e02d405b89b104260d1a3ebc56f12fe04040188399027a1f5446087d7190e0d241c0881d10a62c2463287fb109202dc58b8145064e0e5c08888df05ba0b645918b0d11c1321e4bf810110d60e0440e8c8190a624241068c6d89f613d448f4b25994a01845924c6b8c7e14bc57bc5fb15ed316e23d8530964b2c942874c578da22ba462acd990d7217146134c5389f6309a628c5cb05d218a261ec97f0d3e366457484fc8e8302843a087130f061bf4383814b16fe30f428782a1194a000c0354c3d8e261e0c5bf814b1746143c2978ca51242009c25586630cce30f2613c01d0cbd2fc646081cd17592f261e789208bdf06bc27785208637121c18d85ee96bf118c5614b23866e1ca41ba8b6e962f065c5e447d1917a1f42561c461192a22f250ec68d192924be277892e912b1a8458189a1125d1f4644a87d1125527d62e58c62920f0a8c4a44739904a2074411882116ee206a127c6e50d72366427c8c568417093c105456f870215bc344899f0e022c5c39c8c508f3731940b78171003e1db600689f51b211ce65af83151b122b0a2b7c2690ade1a244cf810109f2228c515460f842e28aa2b7c689133e1c0462986e515650ef6640856e81cb3194421400b97e231ac5f884f917e20e043808b230e722cec0058c51162e202c18a84f7158631841128c5b07ca2872005c68917e2130c1c08d4f15960ef400586c70cca198435586ad06a2086411c8217145e15a407a890680171a245f887010702353c1de84c31596039400586650cc21aac3568351047a1db41e98c54877b13e4408400b8d12130c5f883811a9e2b2c0728701065a085c6608a2f08f2309c11c80f5094a002c336879b0a8e183a072c68901ca0ef45aa4c6b870213e440f4b2396462fc2630c3cf095e129c1a284a498bf0d143a74ac389ee1e3c27c8ac296470e045914c5b89f2205262bc5dd1585314e1c08c5189f2208a626c015001a1fd259dcb3b17e130de1c087e897e31a244cf4bb186a20d4c123824513611ebe42b8c650d821eba5a3c84318ca1b044174b43806608b2571c54b0afd00e601880388bdf17bc32b4ad7809a011c2034a198a9e166c50c856d13762a3602083c293c7019c1098da2922b0cdc56f8d8508d92236026804b0b051c0606f873902021c0239cc689168d1ca6352825906c90f061dd83c10ad22272380c0df16e2037c344853b133e149457142098b9a08242ad450d89aa0fd2180c0e91519092e009801d1761037e34480de83a7376420b40df933e13e4180899f168e0e0406f8809198226dc196880b0a4a074c17782fd05ea092c40f84f709e6089c3c78b38849708d440488110f5a205c12581a102421b2432c881b0cc217ec3018635104215942cb83cf1029)) (q (ReplayFast.packedGroup 6 0x2214221862f061e0dfc6c5861905620cdc19e826486ff266c442837f0c5e0c3c1d7899108860dcc51884fb17cd18be4cd888513221f7c221837f14ce02d40b789130c5e0ec2533c32303ce0eca1bfc99b110a26443ef81e309f613d45f385dd0d7219d46c58a9f06460dfa4c8c82114ce26444cd88850fbe0c3c5288443107a0ec44b78e07100608cc07c8d9c94cf20844cd8885075e26465288443107a085c4c88ad5100526465288443107a085c4cd888506d221bc08189088c5f08cc1b946118cea19bc30844439336221429287df063e299c55988b70b5a110c42b85ed0d72348c4f3864f0cea19bc2f186110c5d110e3ef899b110a299c18f8ab3116e264422183b29567266c4428a6714a20c7c226880315170404501444d86da0eba221c99b110a0db42d6852515161d644cd888514ce0c7c2268675088511366c283791b160ba42268be695171f7c4cd888514ce0c7c42b85ed13ce1ae405a867512e5060634f818094cf266c3738884876b0d9c18f83b50d4235047034a5191ce266c2b78884933714944cd444389ea13ec22186b8933700c41c0882110ae17b44cf88ef164a13d427d867113362f9a513c3cb0869289642b875b8fbe023c049875b0f5d2826384879c833b0e3c0ce4759814e02bc0f9471589ee13cc6a88be6836b045c0da8144888717745f34401814a03346b240278d1e03ec0a58145095e2dfc519852b1446100405f8117004e110c1eb87590e2a1c34378850f071e30624f9c69f0da127160db852a8e5b1a8441e88ed05f20e04410872d04e608d419b897906ca2c546c2813118a2372a396c83d0fbe08341ab868510ae13ec39684f517ce10d42a883cb1892331c341472d841a20f404783570d0a13d42f9872d09f60b242da83bd0b9a2f9a4d6c36b067209445a9888e931f0d9c1288d5492d7319419b8adf161236145eb468d8dce1ae225ec68b07d212f2203c5a10c2a193a13ec68d04820fa4545827d0936161428386690a9a152c6d3835505ba047c203429980fe169414c472582022b5410d821316460f4c4c987249237153c4f941558062127c26489bd0a3600020a6c155029a133a481c5ab14cd22be083810901da28bc3d0481785e60bec3894471894204ac2674407948a24ac38784710de60174203472986aa0d440cf81248d7b1ca442246938d261af23b8c605047e161237bc32d048200c41aa8911033e1c4c38e8101020a03d437b81250a9a31fa3a0c06305f609da37bc24112220d5406a819f0ded1ce624984ce8e5317944d646ef8ce208d46ba8be90b0118de07f8b2e8c6b1afc336461195f61b4c0d7837a897b046c6448de9097900e601c88888bf30de462886d086bb1a841ae45e38cea263a2bbcb11083115be3738c728a7717f4571450d855a22bc163450b8d3a354a25dc0fb1ad511f6159837888ab1a744e243df8c6a274a1cbc431087a17e21c6c49506b6142c3b789050ec6047c1f684ba86b712545ee84b7023e15da18dc4b9096e04845ab42eb8b462942166c0510ee10a3e1ce8ab0850306844db427d8d1a289a0a4c197029107d62328d8d0c2107262f1835a82270cec37740e1844e10d2058c67f0aa2309a02cc059016203840e68c7b147e09c456a40e18ade038451e40b18ade03841c08a25039a15bc070838110b6210441287e703921fec5128a09062602dc08088a911a21f9402c83a3147e02c448d85d10be617b447588f10e9e364c17a8af117720f5408940b190820404454820d044e0d1c475866b0162009c4f841c981c215bc1c081c9039a28920e4c399027a0dc42b780e110e6040402c82ea8383086c67841b998ca13d419386c10f45044e109811281c306e4350833706f603840e08b69051e38720e0c0e1039a06e419b856f073204f46c281c10c6207244bf81f510a503862b781b9066e0dec57386a100b20e6409e82811c3a2c4c56f80e116ee2ecc1478381103a20241d18a0905de04445b78b730e5209f43148b03112a06bc05a89a1118e02341ef428f8db613dc68886d3118e24ba070cb13066e0dec35086d90da613bc0d7892f016a231c07082cd06350a060dc83370d4215bc1cc813d1b0a07043188281162611541cb428180b206e40e0813d073215bc31881c9096225fc5d98b09162a1a841a488530f6a21340188101074614ec50482f502221d045b981a1046a14bc31b838c83930cdc1bd8d13050107060dc83371b0a15bc57386a11692070456f84fb17be2b5410689648383361442c86d90da213ec30b8896837315bc02c89030a1a07040dc81c9039a0e845b488110f5a205c40686db1566207c147810119a2254c196824708fa1ce2286c9030a1a2e641c0805907460bd429d896b10192e6628689031c3a2ddc36c893b0702204440b880d103a207c347832d020211e45cc847e96ef0e04411450d9206016436d8ab30a1a0e8c29d82f507020a3e4088817101a207c4db832d0202254c4848479051d143636d89031c3a01645bb83810a1a20325bbc6b909e62f6a286c8230a1a26da481c903039a13e44358101190111f639f847c93370ab430b85ce920701642b783a312062ecc29d82f5133604045bb4bb996fe2f04386870f0e821c0c5c68a3b176b00940354b77828a13e44358c2910ca2f0450d8740933713e44b5cbc100b204f45f88101136e28fc4a989090716) (q (ReplayFast.packedGroup 6 0x5400b87a70732017c09e81430fb611e40c187b3145e085c07a81cd839a357a2e1c273017a09d20e6c1190f86011438386f5047209cc13a80bd00d1060e029804f1271050e27a868509f610fc21a85510bc22e2a02fc119065a1c943e981190d1e005c626810d001a0054424805f09c2040451f8145121200940a1852b09fe04643e187cd00a214c455080bf0926199c4c3808317621b0c1a685808287040459a87d3002e003400a87a30d3e01540288caf09a504fe34f818280bf005c626805f028604fc0068015109207343df81bb039606cc08c868f021a014c0278909041a13842e189530e5e1ecc3bc8795052d1de608c87c30f9a16942d580830fb611e45d845c38232005c6268115069a046434789090e4a1f4c02987c30f9a01143d787ab0fce1de41c787df0dfa275c2e147af82320d243d9837313da09da3d5c6dd07661e5618887b68ef30fe4106811901561f0c3e6804500a21f9c662838f0ef21c5c37e87691afe07041f587b30fb6160c2d5890e8e5f04643e187cd042a2cc202fc1190d1e04341a9835509c2005c0068015109231340e581bb05b207341fc87cd008a1c3438187130e5e046452c81471212017c5da4725821a12c426f4687817e14c20aec9a9005a1592086c017021a3134055805500a205743e984cb0d0e015402884cf059b124c550418d81fa319a0aec017021a2ff4626414d822e2dd2086c00d002a013c028818d02ba04340be80ed02c6046400b813d10921a3c02a87cd008a1c9450d84a914661f4c24984cb029a13fc34f85290fce030c4cf8b911b1e2ac20c6c119002e005400688490692015402780510366063416687250a5614c408184ff08de1e9c26581e30fa60dbc54383cb082e1f241e78a170fb61f8c2d48aaf0f6d063600a800d031a0432392c05500a2286c55d852a8d0f1a7c662462f8cde1b9c4a245c383821f6a206c617087d04663dd8119066e0144029836486af0e0440941198156005408c89cd1155046627c87bb15c21a1c028805316e604643d583690001046600b800d002a21243dd86a70fa619bc028805316e60cdc206839902321f8c37386b91b322a3c1ab440d8fce005c00680151092204c0e6892486af360c21f41198f761a9c3e9805100a62dcc3f385050d4a020c34387c30f9a0114349815913560d5c08c82d90d561ab41c98b41039614ba1abc05500a601445c186c50fbe17ec35285990cfe0d92037c06f0819020e04188e10b8622143748795107a1c943ef84f90c5e20841ab810310ae02146d047958e4a170c442836d0106370c470475b86da0ec239ec3690761006636886d300322994396c37906fa0cfc497401980320cf4497837a8b872f1404184f911c10a8636382d30b861cf41504725810623844018059110a1ba408088c911421f7427b84f317ce16e431788e70e2b28ac2578b7f1326086c4c1462f8d0a020c38a88e085e301fc098862f149e381a132c6a103071b74369408591362c4c70340838106200c13288ed0062232445087df0fba02140c184fb08b2115c410810310ae28ac178820d11de29d45bf82cb11b20c444618dcf107a064c437819d0171060e042808310061f7c0c1817d10ae1c2c5f384ed020628ac10684af07961c941b68311075e1ad416282a71c0e2c62392c20d107a0d5c34285f30aea19fc1bd470b8a4a348a221c3790cfe173c316837d015e27320c1c82109ea2f9c41080850306215a1a0c6dd15920bc636e89890cea19bc2fc41838fbe17943ad850c810b020c40185250062221400083810d76215c41084f509f628943d78be712d62774193886f041a089439689088107099447688c911421f740808ad5095e08341a083cb0106208427a84fb17ce16e421a872511cd020e2218a5115aa0404257802d041a1ad413288ed0fba070c51188f510ae11ec17881670306020c04282cb0e160c44576883c85e3110c5288031020228cc36e88ef0fba09944768a2308f62dfc0e188f5114205146148cb30d8e2b541a08a1b119208cc1be886f053e009c1c7873f05e111a61158574888726445288ad5041a11a422c8857059624ec188844288d32b541a0826511da232445087dd0d7219bc34288e70e4a215c2dc879517ce2084574846893232644528c0591109264622b8a5117ce13a413288ed1192040427a86b71042070c5118ad5147e215c50b814508f6009449d899118520d5c6824a518bca215a4c8c2651276239c35c8b6b1b6a11a623488ee8f2b13ec27a8be70b72099447688c911421f7449d88e715aa0d04392472d820a200c47788e704ca23b429287dd107a1cb417c83571a3e292465b886f170208e411e8c210e0a1e540348613178d22de37e8a51125511a6081803104ca23b42548493095e0f5450388b7143623646168b7f1466264c46488a10fba2acc40184d9150206dc0e289911966149c31f86c70c760b4c2344a818062099447688c911421f74298852b08f613fc2848cb30d8e284c43786a715012ace0818031095219ac519899303862b5439281c116f617fc67a86c694e3089c6f941519c0e0544527429d80fe0db414e4a5183822e02509c90914262f3a4cdc1c11abd26466598a330d89263e0e0876e8c5f1364538461985e631f2221c35710790dfe19e898f046509964cd88850dce110c41e8265116e347c52842659336) (ReplayFast.packedGroup 6 0xe0440e84fb1236214c632833f109213d40098df90f5d246e018899f10a60e0440e86b311ca163c35a84f50f5e314a251c6b30062267c5de88e50db2128c48d8852924b04b405a491b8062267c472891b10d61a8419b8b1506f62b7c3ed820913421b5c3418c530bde128444a491b8702207427d8c651236212427a86c09237023c27a801313ba08341128dad1071128e018899f177a239436c84a30cf60e0440e84bf9b0a13ec1bc8853055a313a251c91b10a50ace4bc8b15159e0acc3ed82b109460f1c58180b5026212fc70c491b923620e411389249237246c4358dad041a24961c08c6d1039246e13480590ffe246c09887b6923700c44cf88e516260cdc56f828906f617bc58149178aba2b4c6ae855d15a624242ae8ad31ae2041441f855d15a623343f082af84820cb401883551526067c4e98dc705a602f46f0420b867a0abc1054913867a0cfc00f42f1816a25cc1d6400d801a0bc2042c00d0109054600681509203003454f4611801a18420c0c00d03010ed600683b48a1b00342864189801a0622477c00d1519092e006824a91db003454147c5801a1f12473c00d12c90d8e006836291c3003470348d9801a251a469c00d12dd2326006895c9187003448948af801a3122453c00d18dd16c600685b0861b0034186489f801a227a450c00d157d226e00688c2878700341e143c9801a0f2221cc00d0871224600689568877003421d43c7801a0f1a217c00d085d2216006889a90ef00344484309801a0c223b5c00d0ed520d6006883490df00344e34819801a20623fdc00d0ff502d600680b490af0b8c130413f910e04fc41186dd1592115c41ec4f517bd04fe443885710e205f40818859167a1b7409f88db145e20fc41e8a4a827f1b7434f813f0032146c5ed4857866e221c6c1823304ca13bc5a6483d86da290440248218092269a401c85d114e20323f3c509172214aa3f1c0f917ed093e1cc87df0fea1a2435d800100161c04342801f0702093a3efc39900b2204a03ec5ad091a01f2192c603064a2fea3eec55507ee09640c14579935e133a221c57908850d062bc8340841315e410447db8af23142041c8770105101e203808285d70bac04147d79236020a377c5790ddd17e62bc85f88a17142c04142998532020a22ac45501051f4e2bc8b6a8f9b240404147c9937e020a3e2ca1901051f0e50a80828f7f2d6c041425f84be020a3ddc95101051ede2bc891683ff07fc04147b392be020a1b1c36301051e363c680828f5f37ec04147ab99a6020a3cacaa901051de65e980828e5f2c7c041472596da020a37bc9bb01051a9651c808280ef01dc041446b88d6020a351c5791ae91a7655180828c5b24fc04143438686020a314ca5f0105165e2cb80828c4f33ec04146259616020a310cb630105187667580828c372f8c041461599ca020a2dacbe1010516ce66c808281ef03dc04145b191a6020a2d7cc350105169661780828b472de404145a19812020a2cfcb59010516764ef80828b372584041425784ae020a2c6c58d0105162e2c5808284a7094c04143f187e2020a2ccc61d0105165631280828b27188404145918c2a020a2abc5570105096612c80828b0f161c041458f8d3a020a2adc6a3010515562d180828a9f167c041443f8b4a020a206c5790b650fde352808287eb167404143578b42020a146c5790f890a262bc8628845b166404141cd8b26020a0c5c5910105060e2ca80828287163c04141198af2189a086c61b010502b62bc862c815715e42ad40a38aaa020a04ac54f0105017e2bc83f680ab15e42d840538af216ba022c57907e9005e2cd8082802b15e42da400d823201140518017001a005402987a7020624243cf820d09ee02544ee84f3087d014e27c8044809f0ecc1d8831106e501160a180ab0796005c00a800d009e017c09e810d02321a3c056805500a60cb40818a7513262dfc48487d3041a00b426c879f03061f243d98a07079a01143ed85b90ade30142f9862b1589011608c87c30f9a011437d89050e3a08e43944143802e00540068357009d02ae0278051820612ba027c00d002a005c3d3804f002a005c006811901da1e7c484820d00a1013e0558017001a00543d387b7009e13ec0a184f5087d050e1568186809f1edc027805189ea13ec21f89dd055a062c1be404f80be013c028815b02321a3c00b800d002a0004106814305120a3427a879f044e1f6c67387c9039a17b436c86570c9e112c20641cd80be043426c87d3014601540278a8707962a6c20c414382320d241b740ab801a005400b87a700be043408c868f0156050c3e984d90f9207341b687b31a3e1f6c392820d045a24246028cc50dee1b9c49d46f7980a1f9c08c87c30f9a01143f1819d0e5e020c30189d100c61bda397cc05015a015402980510d462adc269862b0b961a041bc472580be043426c87c9001a07341b687b31a3e1f6c2b787b70d0a38242f985710aea153c2da41cd80be04640f1804f00a2056c0768909041a07340c187b6839b046402f80ed1212083408684d9002e005400680ab00aa014445787db09ea13ec3cf85f3180a12a429183e316021f5a0a1c10d096213741fc805f001a005400b87a703c60e6409e8119009e01440a1820d121203b408280f502b60db40e687b282871edc08c832d021a12c426e83f9001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a45b746398b5a3462311c1eb14fd16c65148b148b4b07ac2d8458b866e0d7220fc4510896107a2a9c553079112fe1b68a56894702543414471875e076c41a444f94ca08b2207c3f108e10d7e17a838507450a861b383af04660ec418588d28523028c2c885ce850f1554373831f0bba164432741bf91c2058a0d4c38f0c0e296c4a940458296051c0df89b0805700ac0228839050e220402c87ff143623541c0881d10a6319427a84fb026606a448f4287808a20e4081881d10a613d427d894a835308944244045808a00ac0d48105020603d440e82870d0a35441484287806222044cf88df042e0a1c2e882a10bda214a150c2690faa22644718d9b13522f345f642878d7219d425f41e5821a1b420d4c04506be00c40158881133e23940228909068e0e04435832b103a1a8458a86d11b0a172c207402b8056040451581a9107201141af41a9805601140f2831f0352370443541a982020a1a09bc13703520eca143c31f0faa22644608909041a31cc46f88530bda0b1438a84af14660a7c2a383cf0ac62ab445941e58056011447181e510d6113c43588e50faa226446082871542199c0808a331326242419680310e7e084c38a81c10bfe0a845bd444f8202113c50d88d4889f09a409e869f13e61b4c28f88d9089e0ecc31182910eb1113e19681010faa226446083b30366214c60288df0e7e242423c8a3f028a30ec109811b022a235437981810e0a18e20f2c04512ba3702015c0450ffe00ac41c8157889a23640ed875a805701140ab88e318e6237c22784a30faa2264460858b103a07942e885dd0bd62f342b5856715e2313c01583d30a8e03d427189048b17113c203c103145507962278a2b020a13ec27a8c4f0d7219d43ff839903ca0fe422787d511820ec46c58369120221ac19182af080d128e67388b2889f085c2b788de82af01140ab835f842e0a1e46f893b10a5055e022815711ca1ffc318828685331a146a8429189f6394a143c94110d62424081881d09f613d462783410f29055e3ff8399052101162518933008a22040ab87ff050e0a4614887ff020603d4082888100621f5444c88c1127e21ac19683830e9a1d2c37a823906a2170c5e74291921224fc43542878ffe1f5444c820d042e083c10a88df10a61a1404285f318da21ac40e8a7502060cb40188993095e1bcc1e587190aea1ca4120809482af128c499804511022e9c0188899118204040ab832d033a2424106820f042a09b442989b118da2f9440e41578202128c440804510d608cc0ab83a715aa083410b88df10a617cc56f82cb08b213b46274157962a0cdc119813d04d2355435183f71a920d7c08881450366232c4294045894622045d389331072055c022886b11020d9c3ff803102020a1c0a281b304660cdc1d68d550f8609ec142823505310a1e018811106ce0cdc62e894d0f861a9c11a860302b21e4446a40459072055c3ff80310202128c4408ba712660cb4484820d050e015c0a38a3f022e046c08a8a33089e0e3c1a6858b05320a44022458b820200c451989090faa23042d286c5174a1e0c38981bf0b15169608087d5113223042ff88530f7e1c5446f458b8faa226442983830f7e1d340e088de889f2bf436386c906a2181c5d281f90f090a663018b0f0b02237c342890e850f20e40ab87ff00620cb41a484a311022e9c4998299046a0d54088811b11aa0a1c301828d02b216141bc84ff07ce19ec5c2428782ae1ffc1968031046a0d5408d88d5022a04441a884a311022e9c36e89330faa22644608287089e162c39f894711bd113e0808909041a0cb45d386e70faa226446088b30b4a219c46f84791646284c1e58853016e10646928491089e27e2433c6850d6a16822c5c1011212083461d88df080b27f412f42878ab60a1c142843f0b160eb427084cb0356219a14cc7ff02022424106832d107222045d389330faa2264460895d052e01142a7843f11be22cc39f8d92808b1ffc0808909041a0cb441c87d51132230442982990ba21cfc16588df0b5631b4459804509c2116453784a9095e13f446a8493079613a458084c88533180c1968101107200c43ea8899118218f431d80c50532237c2a2847911f62ec41c8874285331f5446085ab1166264c5bf84af07f6224a0abc4a311022e9c36e893302ae2544435829912ba22041b6895700e610141d6837911c20a9c429429990d608d41468b0f11be0a641bc495d8622214a4abc88106da0a4c1068909020620740f283ac92a3128c440893f810a214a1b1c36d11b20cee096894c85331a0433d832b0c0600c419e833f10920a6411a815906aa161427f84b502220f9c26988d4853308a403986750cfe0db44e482930b560bbc1d588d90c7a17442ba803f02b6059409784dc82af22040ab833b10d6220414c885306c601cc202c33d13650d8e440831106da0a4c4bd820d044a242442480ed0206038c40e81e502b50cee1b68339067609641b1884900e60a4c112885282af22040ab829984ae238458c885282af251c46f888106da2544435893f053222cc42983110526055c0a78b1882af0f3c1b6829300ae10141f383ad06f6078c0ab8997103a132c67688d4927f22041b6820d1212040c49f495186da020a4a3c7bf10a524fe40e81e512732634480831d0759246e1b587c28947128c018899f11ca) (ReplayFast.packedGroup 6 0x312c239844704d6190235bc3a511aa2094081893b11d6292c1d4c60f10810e9647288eb11aa237c1d486750d6e24141d282cb08b22a3c27e43a586220e94420821711c5241627b84f315ba358a1d4c399075224cc27b84f31ada358a1d4c8e511d62354412810311521f941d48d99128a280c27e88f1117613ac276823314ea12bc43988dd07960f541e98a2b145e12a42b08213108219741b6843f013f027c40343a991ca23ac46a882511be040c1cc88a90fca0ea45cf86e70d6a0e9c3c782cb058a238c53a84af08b20a9c0168561042e084c46e83cf07a613f431584a91a16210432e8a8f06ce0fc407b48e591be235441283990be61a1449d8933074e0b2c0288459079613f42ba867f151d238e46a882502062b544848807110a21ca46fc20d11aa20940818ad51212201c042887291ab31941038433087a1b043d1808f0bca1432469c001040e177435c867515ba216a468c0010a811b2e1198dbb1aa9192e3538a7d119118ce2798d62813f156c1f8863309aa027c29a84c88c6713f40e184e91b9205120fac3e90a8a0f3c51a8a6b172e15fc50886cb0806068416d89990c6607d2224c109020e1e8a15ac41d0892106a0f2c4d5091214540f286e9056a00aa170c2e114c6310a0f9c5050c95033e06781f28b6f0fc42db48cd8ab60fc453c48cb8612194a0f8c1df03e202d2462c5dd0d7213f433a8d8b120102662d6809891831a7c28a86d2917b13cc27b824e916f1a143dd48b389de148a456c059173e216c49d8de511d51e0e3b28782818f031c149489987960f94253868516f9224e53686b888571794563407780ee10aa022c07700890abe03b82ae804f01dc013488180ee22da13ec07704f90e3603b838c902f01dc40b487b80ee2e22147c077051d21de03b89048f0b01dc3c2486b80ee323a432c07717fd213603b896c872701dc1c9483980ee2ac205cc0770171197603b865c8e7f01dc39f474380ee1d0a419c0771921207603b8cce903301dc5dd47ff80ee24623fcc07717d5075603b81d48fab01dc60147d180ee2e4a3e2c077179d1e1e03b892a8eff01dc5c646f180ee1bc237dc0770df51df603b877c8eeb01dc3ba471780ee1c5a389c0770e251c3e03b870e814301dc050470d80ee1c323b7c0770edd1bf603b86fc872b01dc1ca473d80ee26c2367c0771241167623b84030812018c59644f188ee1672263c0af165511c60008c72849f2d1400d801d0026093a235c4710e791196245841688c313c4341445f8fda109e02c8844884b1a7c28a84d70991108603b87810efe1d8c3be83eb0a750ad60ef80b483cb122c0f8802a813f0fc426a841480ef131c03b409d8d3e145461140998912195a03bc077103a22b203bc427084a108404f809d01320ad443d807700b211843fc87d10ab60fc426c840f02aa079435d800b0e02157434287b3119a1f3c3e241e5856a21ec03b8833084e026404f809d0842109423087d111a2156c232845f08d6233400081e488c7107420d844900251186231846114391a6e28a86ce856b0ad460885ee856b1a6c4668357182213dc24484f309860ad234dc0771066109c2128421013e027404c846508be18fc177884d1276231410b8c1115aa13e43fc8b1d03de040c1db890906d22192013c1c3004d0d6e34d835a8f0b1a645d8464b8d22192a18dc69b06350a3e0cb828e832b065c0ca419d8d2a0672124c04b0491066e34a819a8def0db43c2447186d211c234bc69714851bb62d687fe8c470db4311440f89b2103a006c36900191bae1b383b08dd31b8454445258b522aba000c6e70001137629284dc89c3149427044df8a4a137a0f9c52503e513f629284fc8a831494376448f8a4a123a248c5250921148e29285228a431494290402b8a8200aa0f6c1ed005507c60f8802a83bb077401541df83be00aa288c511005513ce279802a83df07bc01544d789ae00aa26ac4d50055136e26d802a8a7b14f4015453f8a7e00aa245c48b00551226244802a8a6f14dc01545358a6a00aa28bc517005514e629c802a8a33146401545138a2600aa28ac51500551216242802a89ef13dc01546df8dbe00aa27cc4f9005514ce299802a8dcb1bac01546e38dca00aa36dc6db005517c6371802a83d307a401545ef8dd200aa2d7c87703d21b844618a891a8219ec1bd861f13e617ba2d1c45718e1130e2c889c080031b64372800088d70be431f444d8d0a17c42d142b5803a006c009878680ef01dc3ea424b8dce0c7c2264077898e2074456843f08c611840188839056a21ec2618b8f10ca198c1fb8259096e22f419b83f109aa212423585af137a1bdc051878700ee092a15ac6e905420ad440c86e9009e213240cc1df103207a442682a710cf0de41be8853867e273215ac6e9056921262ad83f1030520e646886db08c600c44be8ac2903b00c422f846108060f2c5af83cf118a2074607802a903b131c232845f0d0a16d4466881d0e0221ec31d86e9124520764bf88d0898f131c3eacc110055131e3ea8545118a207446884c71099207601887d50cc22e3a3ffc31f097d130e1c484c28fab00c423084650afd1f0e2f287ae80732d5c24d40018072016401880011676201a215c98f08551e46189830501691e16470825513d2293a0c0cd4103011d660d589730cf61b4a38ac3370d4217e2364c36b0d47)) (q (ReplayFast.packedGroup 6 0x178456841f388ee31f457b8528838f071c50b41ed8aba26e415741bf8146173a0afc455021a0d5c1f9822c82a702d46ec81ed08ca058c1f38d32802300f4141801082a3083449b404180fa0104476403d8ea600f208cc8d10e0215ea01ec11906d6003443f8b6f025a00f436487c1066e223c4288adf117e02241128e3b0596361422b8c58807b04641b5803c829f0cdc1bc837b125e057a068cd2701a234aa08cc00d0232206c0a788d710a224ec46884f8829f2374006887f027a15740054119801a0e0443f40118022003443c813d0d9222ec005870108e222e2008c36b029e22ec0088799007b0ce4128835c8023212c01e814f117605441b5801101670c140a94011802200f40a788bb023202cc088812d11622f7405a879109fe0224161815f8fb62c0a0a8c07300f21e6419c888e829f003443c80110e0222e2008c00d10f204f400885a9007a053c3cc8151067226b4190888e82a3002c45d414f801a21e44258315070220542f68d9082330dac5b740b386d604c45b7403d807a1e64112884a807b087c425401186d60044425803d0f32094410f8294807b01cc6964011862a212a006c00d00220a2c1b5827f029e0eb2008c36b04f60044098894c802300340a881bf0252004405980ed007a395a059c01102a206fc094836b001a05940f180b304521f0453a87a6816705441b5801106c606fc094811104f60bc4006820d02321bb41da86bf044a02cc428411982a2188c1b5816503c600340df8129002223bc1b182f100be09ec19d88d90536014c20b8491086205ec119401186c60544178805f04f60dac19d88d9053600340088201040608840f985ad0616057c3118cef05da046421983e50922105a185c27b06d60cec46c800d02a20c2a0f9c00d044208041b18151037e044413d836b0676236414d82f10d16083402983b503e619141f4816501da112453587671acd112646b8a6111610fa617688e083e709ec1b5833b11b20a6c006822105e211ac02940b387d207cc05943e98ece22ea1b1c36b04f60cec46c800d02a207bc0b2830b837e04a46dd8a7a82a3054413d836b06760c2a142c68b050909ee1b5800d04aa238413d83ac837f0dac52781be84ff00341b5827f12990a16301873715f9003600686eb0f961bda141c3e90d163092006c00d050a0954470836b06c6058c14183ac86c70a1412a88e106d604b4185c8d90759057e470836b0c4624940af428586d60d8c37b83ac801b17bc19b836b001a213418e864b09b900361b5800d063e18e2006c2f1001a017c03f8151066e0dac42682ef11b20c2c18e8363025a223c11a8251050a056c076844911b6237430189fd0aed112609682f106d61124360850517f2041c0ac801e909b05441b583ac8893112453a88248f471b0446d8b0f11ad1b06282815914ea208a35fc7c10f3207cc3d1463589d214822daca03117107760f681dd016912ce1c0882310b212cc43884f509f62b7c5ef457b80b2002c21b855d167a1ae2245c4f709e62f7a015c48b005512ce1c0882309662164632832709f613d4360801e896723a442c83811046319402c800b11e22c2400f84f5011e388c3e189dd044a245a129c55704a6212221bc68500150ede00b87e9023626dc1c8838f076d0ff621b8774876f0cb408d868f092a27c40808a6b1212051c0a2802d04da0ff405d86ce802f005c404813d069612cc41180010af607bc1b6831f076d15ee4078e1d1046000449d800a8967005c404813d0696037c40781ef071b17bc3ad4017865a04f4408834b0d1e005c2bd89b702420e3441180df0d8e203c5198105109a0bec259438d8af6254c11c8a93092a1eb4408834b0d1e13dc2798a1b094e2ce408283cb0b7216d440f83cf07a60e322bdc01706960e2440781ef0bde0ecc17784b310460c6440544b38bde18f42e886b909ee13cc33a8b3906f20ab44054017865a1a3c00b824112221b0c25986670af612da00bc32d0f5a20443478017103e125423c86bf0c6a29dc46f46358472152431a835091bf1a3c12e838c8d7f1aac61840178bf604f41a580168b7f047c6bf86fc802f15742df8bd91046000400b88b7091219322dfc68501be203c2bec5ef09ee13cc6a88b38893b127408f84b889d7030c2be43ed89d60fb461f87610d561df2275c6bf0cda13ac2df83ed0ec61dba1fdca1d07f62a1a3e5c30b11c111d650e80c316ad0d2e23a834b0d1e0e3c282875f818612542538abd06351ade373856f13720c641eb85e311c20eca061c0c30a550fee1fd85288afb20e429544b389660d52275c5050cce13ac25b44b389661f2a1a5c49508ea14143478bdd17ea0d2c1a687cb09d719842bd8c3e88eb1414258868f159634f447b89770cb2265409086630d5a1aac1a884b705b615f423a85288187030c29443d78002251217bc2f718810e961b385ef0dd6077c46c83ae85e30d9c041c259010503f610a80fd1211084637a886504220ccc55a409f91aa20941cc88a90fca237c08183a50d6e24cc5cf86e70d661ad41eb884106221e3c16582c508b20a9c6b184eb09da08cc5158a75095212bc01688dd0cce0f2c06388eb1a160f3c1e982130cba10fc352809e818f15d43eb867f051a031c17843d7820622a43f28269095e0f2c5158993095200b410b820f11d61bfc2ba85710ebe025400a83f907ae) (ReplayFast.packedGroup 6 0x209c1968213030a1bcc1cd8353023e047417e871704c614ea0c2c00b05f2209c17a8087109601dc01784530a1617444d2839908be0044421868f0f6a1d8438788f910a20fac29d86a4810f01dc01784410a1617440058855134a0044421868f108e1ed404382f5065a11e41d0818508ba1c3a0c2c32d0efa14ac24b8b7f09ca03d4610866d03f60baa043c02f0882142c03b85d1001621544d287010022210c34788470f6a18f41968479026605743878717010e1da43ce84750c2505761c28970826706f41c383a2810f0b6c196877d16fe1174610871703d900be00588550c6201dc1cb850b0022210c2e8870110b6211c3da88970b7217142e3802f010e214432582350266212c312843f1972209a099c9a50d1e28346c98a6900520cd417a82ea810f09745438495134a1a3c1e983d5010e0d7c1c282f50c7a190416d852706a20ccc1ad4087997e0c6a017c5b90a1601dc2e8800b134a0044421868f108e1ed4508863913521514106815d0aca0f2c1e9802f10a223e465f86fd093a0702017c84b0022210c00586390a1601dc2e889a50d1e211c3da84b1005e160c1f587610ed2311c38b838706a100be005870110b61a7c03b85c50b92142c00888430c620e6422f823504821564413807f0702202c099879f0212010c043849106fa1b5c0c2802e8c971c941f383f1109621f46b4464789e6080203bc0770a170e0427c880a88eb15145238583161a0fac2fe811f05d50bf600888431252047c1e586a510a10a8e17e81cf08f631aa03bc01110861a3c1c0880b065a01dc1fc800b0e02216c3da84f509f6264c105889708ba0a8c051859308ea08d4323850b020a09ea23ac68f065a117402c8953070a1c4c38e84748c8f00444218847046a2074285882688eb163c3478993065a1ca423a84ff08c90a8e00888430d1e0cb422e8381101613d427d88970b72002c105899300ee211c3da86390e1e1cec1518b090c8a07dc00182450a9a07f43cf82eb041a083c42a8903104d19164c986f318422674484463991f6091c1c28da688bb30a41a7c38706a50bae1968a4712a6067c38786fd0e761bcc0e089068417073c62d41c7869e09da03bc00b0e02216c00888430f6a212c03b88550d0a1ae436d81c7101613ec27a88970b72285c0de8d3f08ee1c041d0863f073a254c16d870f0e2e206461081ed8f3a09143094077879e30e400588470f6a0f3c49484a719ce125c0e0887a801701640088843108e1ed442c820b10aa002c42d86d9065a07b4425887d070211e4494880b1a3e339c41382130de61c1422e83e705d6174435c861109ea13ec05b84a7112e019c24b85b904a201da175c5651422150c17541ed87f20044421832d10b20164105800b10b61b6442a87b50702202c23c86390d72184427a84fb091a225c39789c30b5a07b441346398702202c27a8b488c47045c0cd8509034916a602c800a89bb2794293875f0952035409244a3979a31da232c5930dad115627a889688932154223ca2f104d109e3428ac087d3056427f816c87cb06bc45943b58d3e1a6a011c023005209d219ac3351b7d048e31e81230c7509ae38c82fb04d61c3c394812106a90d8e347864686bb0cd43aa433b8f8a1f52192c011145e210a173c835076509fe37283b104fe0eba0a9c49509b6029c03d8153180e059213fc1df1069004613f801085672c5419b83ab11860b9c3654251888e11142044123818a1d0a008c01102462154105c85916c21a1400086b88023117c4228e1d0246215427d83370d0a00445e8863109f21c0442d86a1161236141bd8897160a154415981f306021e344254123802221140918bd1196e08d421387ed066e157470e800b10b62dcc58a8d85022204c44288bdd09fe2c0c2e58e328247109c422855d0702002c405885b0d42216458a80010da2185c0548a6481bf08d458682588023004422f40d18fb60de2008c011024611c442a4011827a211442c801101be216a008c8270416094411a803d0962048c42a808300be0dac19b86a3111e2dbc3cf811101a20042105c82702462154041803d06d60cdc1ae885b041616ac2d4884b064a2162105c12310aa209c1b5833b0cee19bc4e48363129a04b409480b50f3e08841054363904e0dac19b835d10b604f4422890d01be216219dc36b1ab1020e1b5808282471574413803d09620dac19b88451c3a25e419d86a1162a0d746c289f502462c0a19dc845027a002c42d4339887e094a176c6df118109fe1cc8031108e1ed413f880b09ea13ec27c88970b720a2c3f6800d1282216c13d830b05da21544dc84a5094e0c861e983fc85db202c27a84fb112e0a2c3f6800d04f603b41b481e30d0a154417683cb150e129c42884930d4e04c4341815b006a22ba176c399101613d427d889704021a1435c800110b215443da803109f20a2c3f6894110b60c2c006827b01da0da40f185b9086a33a41768a87094e214424986a702621a0c0ad833916850bb617683cd08e6111c425898b07e90c2e28186ad1a02363c06187e710710bb642383fc8517264c2dc88470f6a040456a8b7f095e08341e5843510aa1cd4141c1c10edd09fe1cc817d020609fc50d8337162a214454789750d4e13f43f684330e8a1f8a13fc4f709e6225c08183a504f728ac257820d144e26e210fc6850945080e0d885228403))) (q (q (ReplayFast.packedGroup 6 0x78c0f686dd0dce17bc42d885904c60bbc1d6836d104e067417d8a17032a20e2131c00b108a07b42f7801110861b7442d834b10a20064425803b0dce216423b817d0d1e1ed431f86070c06156c131868509f6167c2a784f5104e285c44b819504f620e41a2894284c7002c42281ed0dba216c37388590032212c00888430bde11dc31f85ff0c820cb442387b510aa21f467384790baa24a41a2821304032dfc43b41ed803200ec425842718c221520e2c1011b2506de145803a830b0cf423e403b8032212c405800b108a0044421868f108e1ed408181ed0fda061401d86dd0dce216c42c8477142e12bc0db81c516fe28cc1e68cb30d8e18fc1c780b90e8500ee00c884b1016040c0f687ed030a098c42a8685108e1ed435c8d99007617441008b3d10b6138c23b8a17095e06dc0e283cd06c1061600588450022210c2f7818503de1d6c22441ed8206006418d868503d90c6e00c884b0206002c422831b04c6047442c8b3d0d190c6e00c884b030a280c42a401980322144008884306360d2c19241858d0a061218dc31b00322144192c4f914ea202a18dc00b108a0044421801910a2216c18d868510aa29d4405866f0dba0cb443087ed08f20fe43da84fb09ea286c44b8345064a0abc4138cdd127a002c422863106810c9636e87948637002c422885b0dba0064428801110860cb41fc88470f6a26246cc85d100762b0442a847914362a1c1a280f507a6159c4d488650a920b8e280835a807713f427684e911561b4a00cc03b09b21fb426a84b1001621140088843108e1ed4171880b0352216c34f86dd003106a60e18101065a009c56a82fd145e06341098b7f1b2a11fc29887f90dea11ec0d486fc85c700ec26c87ed051713ec145845481ef21dc3ba80d90e4e05aa01dc2e30fda12c407b880b063603ec257803b0ac628aa01dc4b101ee202c17187ed063600ec2a28567041a15941ea83d3064a209c07d82130952004442180fb07f2002c42387b51896197411a824710b224f402285ad12b500ee01d82e30022156c1f883970b3615e4493833f06f50e5e340884f06f10c9625880f710160b8c3f6831b01f60c9218dc0111086211c3da88550d0a009c0c242e385c600ec005884502ae03dc01d80111086209c18d86850d72080454988cc8637209c405885502060c92171c0f7101600ec00588450022210c18d8c7305c6215218dc31b01ee202c01d800b108a004442183970d0a040c484815713710e5e00588450d72366444b84fd0b9207bc1d883b306da360c1be84c710a50c6e18d885901ee00ec005801110861ed4466833b0d7230f42e8885b07220e3c30181ad02450cee33a8a8e863700ec639885501ee202c00588450022210c171c1030496111a07bc4f501ee1fb4171803b02020044421832d0016109c42a817d108e1ed418d885b07220e0c3a687490e420d1c5bf816b01b2070218dc011108600ec0058845084e21540808a2f104e1a3c34f86d313e6147c2fd88d9076606cc46181450c4e0d3458642e381ee1fb400888430076002c213885502fa211c3da8101065a1a3c1a9834704a704544cd40f784a6002c42281e30022210c01d842710aa0ec41d9836d05de209c4dc82e301ee2e6c44b859b0ce63662171c6b90ce6274c2cd4253801621140f18011108600ec2138855022204bc129836d104e13ec44b83b301ee1ae427c866f0ce635dc1f887950a46132207bc2ef0022210c2e385c51736156c1f8822d05c603dc6c14253801621140f183b08077002c422803b0dba216a01dc00b108a00ec3738858807700ec18d4203996e0cd401182fb05d506b6301839680770f9435d83a30c6200ec0d683f10ab612844aa859b040613220d6c3a3035a0fc42ad80110af219f434088490c4a27d41bc41ad84a60fc42ad800b108a1a94207807f06da1e7c47782b5083a3514248403b8022210c01d8603074609a41f284b107f2002c422801110861a3c42387b507220e3c1d08855067615fc1f383eb035a1d843b484ff0e961c5c1c1847b1b790cee30186670a861a1400587b50246174452a856c835b2804265837906f6249c0d6828d06750e8630183a119510f961d184b107f2002c0088843108e1ed418d82690b5610fc42a86030a8a23ec01d8ca907220e861f581230ec6174c2ea887b183a1ab45c1403b8c061a3c57e866500760d4c59f86588637209c35d83a30c62004442183a107d20dec1f2844f09960f9c18d444f8022210c0888d7687d30044421867b0d0235dc664831a87430e8c00888430ab60fc41d0867f0d020cf4500859b07ca0444523837d046a113a1d0c37906f60f941d085cb08cd0e8e00585ef10890e862ad84c9140219f411688cf06f10e5e12083e88677236425f431b8d1e2a9217ec1bb0722188a131c55d03db21f42574185801621142f786470d7104760e18a16813b13bc043c1af0a4101de318893d0b5a193a017c6f3067500a636f809c801701dc0058201070213d4405400b8a1601dc2e8800b0e02016442a89a5005e28346c98a1114d20f3c23b802905f20bd44fd84090c76184c5048066805f00bc220850b00ee17440058855134a0044421868f108e1ed404384290a8e047431e81330b8218041ae8880823b215400580770ba2021c4fd83d51702212c28589a50022210c1cc845f0d1e211c3da82f905ea) (ReplayFast.packedGroup 6 0x904347891d146e0d8c2c288fd0092067c2a680d5070a060408f84b504a20e7c2954251978609dc37a8cd70df9060647e80d5048224743478585070a067c0248241073a060438b87690a620fac1ff839b04ed060634382f681ab0d8c2a6866911fa090448e819f00921a3c51b80cf027a0604106827304d6205c38e82510e5203544844251833e012408f8270830309f4005807b06c6153433388fd048224740cf80490d1e161451b80cf027a0a64128811f04e20604139427185a60bec37e86f500462eb2128c26906060bbc16982fb0e2e1da41f583f908ee005431d85d1059633842b8418186c6152c47e8241123a067c024868f0b0a253c067813d0302047c18182d305f609c438b87690f260fac23b863b04a2176a181cc7d0c7e0fac23d87690e12071a0c0c21506c6152c2a6866911fa090448e80490d1e253c51b80cf027a1bcc0c0429984821624135427d88e201ea135c2730b860b4c09c41818d1e0604169826a83b717cc005407b86c6152c2a688fd048224740cf8049129e1a3c51b80cf027a0a6403d8883070a002c0ed88e90002251430880b70413191438741db85f2060203dc2990d76253c47e868f048216141f383630a9624740cf8111009228dc067813d00f60e540c0cc7d04ee18f431f80bf088a071c2ed87730e0901ee36e824111d2082403d818107660bbc18c8a9504e5060647081db0c6a1ba203dc6dd0d3e27cc26c890b0302185c246807b1bfa105c1ed8ca2841323a436e8269116a103413e88d70d3e27cc48581810c2e1f3c19182091bf90a664a788fd06c6152c3308241123a067c024868f146e033c09e8269069223ac6c0834b05661b141c7888311ae13fc0b684d9116a02e440f81e3053223a400086b717420eca14ccc7d0e82195441c88f48273028418140cf819e0d8c3338aa081631a1437185e70b4e122432684f709e6195c32186770161033e4a78801019e002c09c8c36819f253c400832d12221a3c1208355033e113c1a4826906e61fc40678807071e0acc2348433087a178414c86e7001604e415688c7088511a622787a90fe6196c05c87e8819f113c36e829907620ebc32d8759019d0bfe1bd83790fb6021e4d080870dad06961fb80dc830b15143018695195223ec15983eb0ed21d8c3a3887b0c7618f423d82fe82cf11dc52282fb034a190206ec0dd0fe200ec2278185100a03743f880310f521fcc3f58167041a2b6c3428215041e002c2f98c05100e264c6bf86f30ec2109c04a85a10aea1fdc1e582cf08ee31d2213c60302b232b431f85290a620bec0cc86fc82cf059c0058407084d119e298883901762d2a213c1390fd106c617d883882cf03743f888010466059c40386dd12b2099421384ef08da002c2fb8a2b036229ca0b3c00b100203740c288050fd6059c1bac1050bad059e22787eb0fe61ea468f823302ce139c3bf8b8106ea118404b80b701721fec3f444618e0a01a43878dd314910dd62848bab138a0ff20d8c0dd0fe2099401886b90cb619d43bc8c430a8a1bbc4618365076606c444d418581ba0dd40c28adb0fe2113c3738a2b02061fa432d84fb09ea299c462437581ba15bc3f8418581ba00ec3f840dd88c2201406e800b18ca0e043f48979161224543fa85f70eda2cec40383990fd60dd456d82f91416162a06ec3371676201c1cc868507021fa44bc8b0906f62c5406e865b0562061458285cb016a1fd424983011606129c26283cb16de2ea41ba44619676201c36c86d10c2e196c61b444f889e1b6c2f7880708bf2cec3f8444f88be1a1423387ef08c21fc419684f9089e1fa408183470016083456d83110f1d11861c0846088cf002c56f844e88c313e43f4445f889e11566b6800a88a713e43f4844f005229d43fe444f89e613dc236444986ae189216ac64105aa18ea126c68b1441089e2d5822705390566301847708f611cc159844702b21964362823f0cc2198c355886b0afe1df41268c68888f180c23b847b08e6141428487ff0a962d4460e8770834b0fbc596876100c609443be419b8a120e44614819b032a06920c5c0a30ab617742e2822d0b6e062a213c5c50b962bd435c441f89e637f220ece110bc2122a1f6cb9d069617ba1f4c6b90cde1852111c22300150f9600e801300360f121d2c55707910e8e34c8cca8743040402c8c7912110dfe113800a86c3114420f8587082d0d0627b84f916710c963458736832f141c0cb852e849b141c126431d8ce21794728431b8a0a30fc15986590cca198c1f684b68613363c061870e824f049c410871d0a9a08ec3b28c00854311a40054209890e195a0d3c319001504d618485e88227236c50b88b0819315141e783d30cb900ee1d28367001a0cdc1508b15046600ec6aa80c9034e1c2c63140c980160a84373800d06ce0cdc1198d55046a1aa417883a5162a0824064803b0f46027a064c00d06ce0cdc1198d5504aa0a8401d837f11921a9c09a831d02260eb40bd85b10192227c23082250d620b2a0d3c311044e356c22c893b06ce0cdc119803b0f1e2a3c1d681a7003605ea159c5031909073e0de81cf0e1d0a2e2538499092e21da13dc2dd1369098e30b86d084af337c03341ed9bea123a0dbc34b0ff900ee1b382b3066e24e200cc2570525004639f81c4801706dc01d817d0032212c00588450022210c34787b50fda)) (q (ReplayFast.packedGroup 6 0x207c03d88230dce03fc0ab803b0fd215ac4f78213060d03fe03d88230dce207c40488a31ae228ac08087e905ce11ac406407b903e03fc2f786dd104a180c40887ad023601ec0a4880d010a1fa208dc81f01fe1b7441285ef161e08d431883991022202401d880d069606141fc83cf1ae211dc029820d08120c444ad40ff903e1a2c137880902ae00ec3f4880d02362c3412283df0a8a20443d6856901fe032455043df901200ec40681570d16046c5868245060f0c4401d880d02ae1fa41cc88110f5a0ecc0d98101043605141c181150ea1046e2fd8603104a27cc6da881b02361e6a137c81f04de203410b80b107be26a2137c26f0fd20ace1b483b111c20c1c1d7426f84d2228c56a41498d16180c5878159056608fc31f898b05f609bc2e985d5106605243c34585862e2ce22bfc67506f512e665f8c95097230a45ab4579888a0cdc2d24343809a2d543ec41a18342143a0a8c6310002234c412838111120bdc0d3827111d61ae426288ad108215fc2bc809909e622ec6b183cf0686054424845798002234c41283811112069c13886b9098a18c445688410afe15e427e457f8866112c56c89810cad15e6000856d84e20cee19d86b88ad70e641968802869f13cc1a0412182420d3a11dc245047620a22acc7a90f721ef400687b08a970a9c41f4037803a00da01fc03f194512662798b44824f30a409340f3893203cc254454383b615d229ec85d00b21fba29dc3d5019114b65c0856b0ad217542a4828a81ff0f5407f8a04806f006c00987df0fe9002e01b800a844f089c005431d863a002a09ac135001502ce059800a8a4f356c005452591aa002a215c42b0015148e465800a813f027c00543d787ae002a290c945001514363e1800a8a172bac00545038f22002a037c06f0015140656e800a89df18a40054085810a002a274c7af00150d0e1a1800a89cf18bc00544d58f56002a027c04f0015132e538800a898f143400544c58bc6002a070c0e1001512fe592800a8393072400544b78a4a002a0dcc1b9001512ce6b7800a893b1efc005449391ce002a248c78f00150c9e193800a88231044005448b92ce002a243caf9001511fe632800a88fb17d40054475914e002a239c8c7001511c658c800a88d3226c005445b93b6002a222c8850015110e56f800a883b277400543ff9626002a1cfc96300150d8e22d800a8117022c00540898112002a160c2c100150af615e800a854b0a9400542b98572002a15dc2bb00150c1e183800a860b0c1400542ad855a002a155c2ab00150d562f2800a857f0afc005408f811e002a154c2a900150c46188800a85930b2400542c7858e002a049c09300150246048800a811b023400543178bee002a162c2c500150b2e165800a844b0894005422b8456002a189c31300150c5618a800a86070c5c00540f181e2294a153c363100a0a9c181882304d212cc44382f110e20e7c0e180f906aa24221cfc3030966221c1b18805054e0bc4438882301f62424106800b127a1e3c24543638966221c0068871054e0c0c411815707da040c46d84af00160f2c3df86a50b6a23a2153c4b3127a002c1b18805110e00ec438836d0606208c0818909095e12a410683cb005a0e7c45c8a0711d22cf43428d5b058a0a9c063439f841a12cc49e800b06c62014443836d0fc20fe403f8227052623a411a821318950d8e1b1839f096604fc478439f91e219d43378059173e17e21b1c13d0606208c45287e106c61a142d48887007621c40d485ef072b002c2f181f1009d0d8e2598303104622943f08887007621c40d485ef0d7213cc5a4413f910e04fc4c441a9869606a2181c3090606201401d8871065a04041a3800b041a0c4450f878f10790d665158355947e009423f4319820228ca184c4b3110d0c0e259888704cf099c00542f79276002a16dc2a700150b0e36e8156806f0b0c1b68a470222099c58c81eb08b601cc01b816085030b6c16e89528347068c14042e7865a00c44ea826b848209ac51742b78586002a157c6a701b90a6601e8dcf106d05fe42e803d105505a623d863f018214b206bc5030d5a1a2427387e706122dfc295872302fe035c0b4427d8c0602c20e3c6f10f16176a0d6c6ab182906062fe8b4082db286c5bf84a913ca1c7438d87130f02143c061411b8fd2046c40d4163892e279438f8774819f366431940b1817e033c06a80b109ae1a3c1b1816d0cc213fc28a85170d8a23c451e888903de1b9417340bf819e04f4120868f02c623f41c380bf0b09058e06780d50162135c005894f035a05b428a88890bde24ec46088ea81b7058c06d8164816303544a780b10482060413b82f905320bcc17d827511fa1a3c51b8585123a01340cf85be830302c406a80cf027a0904347827d0b0a060431f83ff038e1dec57f427d80ae253c058805f01aa033c17c800b053209f4157888310f217cc34284db0d7214f42688416855f033c06a81ef05de17bc1d9429991ae21fc15b86850bde1ae213ec2410d1e325a0c0c2fb06b102fe026838505f218fc13b80bf07fe06040e340b18162035413484b3110e17bc48b841d11d102c613e80d5129e0a6427c80d504821a3c53a80b11c8a161214cc0d509f229d440f427d81aa1b8c13886b90d0a253c46b42718bda002a135c21700460aba128cc050015060638386fc81ab) (q (ReplayFast.packedGroup 6 0x207c01c801904d20d240158825076e206c3d9868500e61eec4114073903e00e400c8269069200ac41283b710361ecc40a868510221eb4380880f0afa01be0ce87010d1e035c0cd8a1700a60bec0b385ff18f9014e5968b37107100e640f86850056025400c868f0f5a1aec2c781db05ee094425f86db101e208c105832d08ba00e40298815089a0fd427e861d11422262029c2f91b8a29a414085bb01422eda01cc2f70db609444078685097e208c00c82f903b600ac2c7822b0b4207cc40a40198056202400c849d103d006600c802b0aba16a441285b3003200ac2ae85a9104a14342c7832d08f21a3c40887ad104601cc40d812100f2029c36d82a300a608d44a980bb070a00e2029c809003201643f4832d08f200ac2ae85a9104a14344118073103601e440a806f1672014c05386db0b1e0dec043801900b220243f4802b0aba16a4412850d00de2ce422088230b1e029c36d82a30d1e0cb423c8079102a01fc21f80731036125427788110f5a17ec2ca80910f4e05d428180b5052e0234241820d01a62e040d9835f0971024603f8225012215cc14b80ed05de0d1c5d784aa80a700ac277833f00a61e9a037c019104615742d488250056163c05386db054601643f488090d1e0cb423c8079102a01fc21f850d00e6206c09084ef10221eb427180bb046a02bc1f38a1d09fe1b5c2ca806f06fa0dec4508225052e2a1c50d82b90796053a037c177113e140c03780b4815f163c05781828177254c5238385023e220421182ea815f10c4286858f09de19c433f865e814f006402c87e910121a3c196847900f2205403f802b087e15742d488250a1a208c039881b0b1e20443d680a7054602bc5748b38815f1a3c19681210882112c228899308320f9c50e849b11020574055c2f519420d7a053c02b0b1e136c36984ff0a26325459c83e7056901e6015855d0b522094286882300e6097440d4073805615742d488250b1e016440487e9073220443d68073102a0f3c494834f079e0164151847719ce278c2044073887e01fc26c83f102aa0ad459c4019901200ac40887ad101e0cb403c824b02ae0b0c41185ef104a0d2c40d8019068e0414039881f19ce14b440a807b87961a92039c55b00e608a411087a7067e128410f40738a9e1a1404a855b1046097c3eb83cb0bc218841f383f11ad2205200cc02b101208341b6831108e207ac47082db003201cc1b140799012203c19688110f5a1fa4080834700f2208c373856f063e0ecc40f81b304a6051203cc32d0fd204041a3880910221eb403c881f08f200441c1874d0e0e070408a80f1028a02ec0354079841a00ac2024041865a1ae436d845d041100ae02080a7016e01ec40780ff00560f5c4118701104a20443d68079103602bc36d80ab029219ec3508379101a0a7c196863911f21c3c50d8645068a153412281fc815f1ae43e98152815701ec40780ff00560f5c4118701104a010403c80a50c6a1b6a03cc47f0626029c34f81490a3601e43d3833f08e61284219808d062e1a0c165837f015501e61898225011212442c282ca808302bc03c807b101e01643f480ff00560f5c4118701104a11fc05a81490cf61a7c4558379103605dc0ba82ad0f4e2ce4039822501221144020414f81da010a0a4c6d70da60a2438586da815f02bc16d886680f301e405a82db0e5901e627f807b101e01643f480ff08fe00ac1eb88230e02209428e81af0a3e0df41bd881b055a0cfc24a869716721e9c40a805387b60244039822500832c6c021402b80f6203c02c86750cde10dc412814900560de41bd82db0fb602d40d786d6805703fc03d880f00b21fa41898079014e02dc020880d0d0a207c2a28149104623ec1968479086e209434588110f5a014c40a814f12122e0407a82eb048a3084387812108ba206c36d81dd09ae1454015414f865a11e440887ad068a084c0a780c9095107d61cd8387125a1dda0c0c8fb0b02254c2fe83870f0d05861468378829f15143a784ab0baa1972029c54511f60fe46b88a11079e014c10685d312520a5c11a82ea829301ec4078059086e2094342881f01fe000413883150c22279c40a8d71079e0d1425740418d0a207c03d880f00b210dc41286750fd203fc34587ad0ea60dac01e83ff08b61b24447805f03ea1e9c052814f0082205207fc07b101e01643f480ff101a0cdc0a483d70cde10dc41280010c221edc1bd80a5025227320a4c0ff101a01ec40780590fd20cdc4118701104a1a8438a87b70db604c417f40ff90122a4c05885fb00f6203c40887ad07120e141c3839d104a052441181530db6058403d880f0712209405885fb02a61b6c0a48823073a01643f488f30a56285c40d84ff102a136407f4161830214c20a9c6d10cf619bc45583790d72366427685c91671052636c86d10cde148208dccf902a602d207fc0b10bf61a2c2ef83891572209203dc07b05ee03fc404868b10221eb400086dd0bde208c412827d101a02144c98427077e1fa207fc07b0076203407f86dd0bde209408d83b7102a206c0b086b502910586196820d044208a44f789090f4e1fa4076812b06da01fc26c8160829316ac2d1890309fa2284547411b80f615bc4118603065a09a41cc868b10221eb423b863f05de066c50b81b301820eb41b687e9154218dc3c287430cce09ea07fc2f700f7) (ReplayFast.packedGroup 6 0x3d4099881c81ab0f0c10682170a861e9205dc67507ad01be19e8021067e0cac1dc8757066e20bc0f1839900821e8401883c50cf619d433f817d027a02ec2e886b913121b9c012801f0696066c13e819d0f8201bc275879909fe136450040bb817616bc36e801f0da22f545ae40bb905e05f405d83d7003d02ee012834b0eae0ee421d83c50c6209f405d862100de1e941fa8798817728bc23c8217197603d42b383d301ae2192020c33f067a0084217843b087201040128267049d010619f833d00420cdc41786810cf619d4195867f00621d5c1dc83c3078a12fc26582c3003e1e94409812d07a60f3c1ea8799054601fc07f80d5000e03d4020834716fe17442b080bb030207d41a98111023e1f0426c84ce817700c43ab83b907860f14352843f0f82060c0908235017503561dc8757025a0f3c3cc83d500620f1406a8b8108ba2c841758245046a10fc0c140ff82ba18e417a843f0aed035607f8148817f1b9c43883ed11b5019e26c813a8067066c06a80330d862a4a019cc0b09d6363c306866104f61962010c08f0212352c08a819106ee050419b8e1306aa131c33a86b90cfe173c2fd84f9023a02d40a38033045608342768135004204f42a0836f09d2378c0ad8b2709b202fc03380b110da339c4314067905a1ec42a5883b00ce20c205fc3370cea04fc42e80bf1055047670981150212023c0c8837706aa19fc08e85ce828f023c0848115032213b41bb82c908ae107400941418a06089415b4115822a384a08ec2e5058d04560c482b1030d03be42e870110e103a61a5883681b71a94434401989b201fc2d6861b0ab60fc400c815508c502f606d8400813f00c40d181951949014622a84f7083d009604f834900a2201c0128059111224cc1ca80bc819f07c40274045836a02340228cdf0d9d02f6028880700b200944998455019d01ae04687d0804b027c028880702a223c407780bd11521f9407480170976009c19683470386052c01287e3022a084c379811d0e0a14c423d806a81d3027c028880702a223c407780bd108222a43f2801111d627f40744011829a0cb41a3818d00221cfc109808d02521cf436781468253072c66f8a3e81df014455540bd80a2201c04f80bd065a00c4077811504da0d1a08dc20f047224240a08a46817b0144403809f11521f940808a1b145e009c1d04051813e0cb401888a90fca04f405e884102ce23ac34281db1326046c0818a7500a20d1c1e5802d041a083c2ba86f3012a1c641208728823705d4094811b11a1059e094817511a2027c05e884102ce28ba0c5c7970dfa184c54c4175825228f449941678206046a094c2f711d604a41aa81538d72053e1568af48253081c00b8103017a0ea2064c3dd0d4902f605e8a3d017a22244998156818f136400cc55b003102f606488eb018e0f2c02880bd002d031e06488eb018e005c074c0e1040d031e06488eb0d0a027c1a4810307022424444820d06da0c440ed82cb058a0b6c06340c98192005c09488d101d219d4280820682930cb401881c108ba1bf2096c32d08f214b41098c5f0ba617541454067879e339c516892904261bcc3828d3f00cd04a60648267002d032604f832d04d204a42a584790aba22a43f2810314ea12bc6858909095223741e5821301921a92094c00111a6005c1c081571111046e292801681ff158c04640f18702005a074c6b906aa081a069c4db00fe046a05ec4fb037102de12d82a515e5027e439809f1c96005a04fc381013e2222057c10316fd029e27c8016814307a400b409199660c6a046c2810c7a0b44169895281070aac23e40798be20eca039c7170f1100ae1888226803310fc03f8339081e224200bc017101a00ac00c880f066e0fdc04287e900e60b3410f4073802e20340158019101e0bc440480850fd220443d6881f1146365c4f780399346357a00cc017101a0cdc01583f710221eb402c87e9003220942d988230072246c40f88a310120be465b83ff08fe08d41bd8b73022204c40968129103602d4497817b0f4e22545ee80b70da6138c01085fb0db61dfc6e2850708c100e601580590fd2005c40680831012006441285b310460be41fb8337043e1a1462b86db06f60c0407488950f1a17ec63e881480331c042bd80011045005e01c855d002e20942d48079003220443d6832d145e11e408080f5011a0e3c1c8809100e6291a048c217069a04946e382730e3a02f4389408d92a601ce11c8c76802f00ac03980170b66208a03cc02b00e6005c41183b70b662092039c58f0ab620941db881a802f006401c8a2f02021fa410b8b81065a11e4347802b10221eb403c881b002e2094039808d04ba2ccc1ad408d842e0cb42a4823912a607f416b8202810f0b8c43b4073803200e451781010fd2005c41280f5065a11e4347881100e61b7440782f90416117440e8cb680f3006401c8a2f02021fa410b8269069200ac043807319ce01e440a867d0d02127c25083f109b20de4467822d0b962ce4285844b085e01d41b04087803200e451781010fd2085c252855d04d200ac1cb8079010e23fc40a408789ae0e5c1f8840f0b3613240888511125e291c11a857f0d72062c1a04079945e04043f48217065a1a3c01587ad19ce20541f884d90b36132408884ff148e0d4c29580c3047a0a3a039c5ef0db6203c38088248073))))) (q (q (q (ReplayFast.packedGroup 6 0x69c1654191837206420f1c1710965059603a810902c907863de826b10b9076627f80248127024c1654191819e2d12083c109020e204a0c0c1810329011607c804482fb05f427e417b82fa05ea085c17d0215005e0c8801683af075c00b41d583b2005a045c08b002d063e0c78016811f023c00b41098212005a0e7c1e7002d06fe0f08016837b078c00b4107820e005a049c093002d06e627d801682e705cc00b416f82de005a0b8c171002d06d635d8540815b1aec056419b8d7618aa012c6d3004906563688024831b1b5401241898a3200920c3c5930049060630f802482ef185c012410d821a00920bac6e10049059e36e802482c7163c01241618d3e00920afc6a10049014e02981d482bb199c32e41598d2a066a0a0c8c5005104b644687fe824b0d240b041198d220562072c691088d035634486c481770e3c1e840518bde014205bc24b0d6d02ae345858081530a9c48b4083887a020a052c223016d01ce2ad840e80d3177414840678bc2273a02cc6b906aa02ea025c4b107e50086289802480130e0400b800309f1001e36d8024800b01240258a470f71000e003800500060e041cc8679001200c429581bd065a302c02c8345073a12a44a989b713ca07e43228718800f0014001803107020e64004832d1212302c60680f5020a0cb401880590a56030c294845d073a254c4db80070c8a1c640e78125048e0fec1ad40078486091437e871b09b90016002800300620e0400b805907321a8406e8b2900ce303427d84f5018614a44c98a2b020a0084036800706122d24000807305ee384c05482310925001e02c800708ee0be4139827900d21c1438186f3046e1c32036c443170d019e00180670702005c221806c80e71a84000826280db13d427d8e13003602a45c383c901aa085c3428dfc80cf016400286a101ba00861b5803d17ba04445b74007809201340ae8b0680070e0400b800500061a8427f84fb08fe0cdc22186d30d66197a001c00500620e041cc8003000e0c24004832d181630340d1802104160822010c2810155002600b853d01ca057c0108b09105e054c084808f09ea24040c48d4b08560224036882906de347c0ad8de300ce218a003c00509fe059a002c39902320092001c32f0012001427f80310702005c1cc86bb02ce0c2400381f903f60d1c05281a3048601cc3368141084617042de8003000a04b44d2863b0dfa11dc3ae841280e7125c24a850f041601ca0a0c00509ca1abc1058712825b0cbc0048005006204b45c084a507a6082c33684e50f0d02960af8569170212941e9866d09ca1bec357400787320e0400b84ff02ce0c2419781f7000e14f40af80211612054c1098549105e24040fe808f014a0a7c0a08d731051001e35d832f000e002427f80310702005c02c81a312a6291c1ce88f502ee163c2a681750b0617f425a8163024a19b438d84e50e2105de01886d70da617ec0ba84650d6613d432d802118a505d62a6858082cf000425f866f0da5057e43684f509f60c9c5a3415d94d600f2044c0a50a06022411282ca82a70b6c1bc4151855a06fa023c047009609d20a3c5150049002e006886d028e2424005814d85860092005c00d10da10fc106807f06da0d2c46b84d906220a4c11a828d0015051e1cc8931071904fe400813f100211dc29881b3088a21b4294819910761f641cc814702931bf45768838828f11dc0ce82f3195a00942c781f2827f11dc188836d0a6206cc1d6413b84ce043c00b40798276220c03c8381004a14341a7413b8bde04d60288675098a04d41bd8379016a0ab40bb84f71bf904d60f885ef06060eca099c1ed0c9904866c28016823f1b9c0d3827107ae047433a84c5016a25cc1d9411d891a383208ac8cf0b9d03fe014888681e328c400b40cf89ea005a066c2db019d02661ee82a080bf01e42d481c510f100a627980290bba1b8c0a940298052009402f88bc80f316a4441405f80be1b8c2ee81a7076607c429f8c2a80bf09fc02f86e305ee13dc1a08dfd0206085c56a844f06d228bc5b3405f89ee2e1c371831f04e2017c22786e3063e0264566856f068237f407d8a0280bf07bc4e540418e6627ba014c27100be00a427984f706820074009801b078e0f1408184251436010202fc45301fe1b8c02f80f103e213cc066802909ee2e1c18f807881ff017c01486e3090a12242d982ed0a6a13cc0208265159a12f45b340cd819a114c01486e309e613dc5668aef05ee37f2078c30f15c9033602f86e303ca00a405d40bd879a21da02fc05f005213cc1c08340817713cc1a08a750081017e014803f89ee1262014c6e30052185c07840298bba185c37180290b9e19c435c40298a661b8c30b85dd0a6a194c28c82e1016a0334437830d106a00a401f86a106de02f430b84f90176005a01fc5cd0a321b8c30b85dd0a6a194c186802900be00fc35c405f82be2564467403f8d0a13e400b85330dc6185c2ee85350ca6146417080b5019a21bc1868835138600a402f840d082e00fc4ac836f02ca02ee2298a41017503c62ee889281771b8c36a86e3076a01042ee86e30a3214d4291406f89f203c2020c4f309ee3162010c4f9067e0cf4010842f087610e40378041049e0092020c33d00420cfc02087a1065601bc4098337105e02ec00f82f9077219ec33a867f054603541a38273020a) (ReplayFast.packedGroup 6 0x3794021411782be0372021c009008502a60548870821b1ae40678b48821305dc0ca40438086033600580a3842e101a050c18702a1010e010800b0086021e22181908087085c67381e101420dd410b885d145e03d425284a707a60cb401885d10abe19b42de819110ba21e443a87bd0086028c0c385cf10fe0a7c0438239129102861ba87bd10ba28bc07a8875094501be109853a80b330a40b64021804201bc5df83b1021a14dc0c6402180de01645df836d06ce00840504059819a01bc02c83ff03e103361b9806f03de01660378bbf076611a40c480250cde058402c40a186220282010cbbf019a013c1bc81df0cf60084084410d87620ebc0ef876a82132efc066837906fa0cfc0bd40a181420eca069c163030e065201ec1dd007a0dac06940d9822a054c05a402180420092049c10d09a901e61aa8b8680df01bc053800714ea21fc039c161028e0092038c0091055010e05183f10101004e18883670759002e00580091105002e00981670fb217bc44e800b008601c401d81a910d901c600985ef0086002c0e18167113a1f6441d806b80b61f8c07c803103522d945158a330fce0f82005c0130bde2004035883b00861b9c47483111002040c515820d027604fc45a800b053901ae00986e711d2059c02185ef113a1f64042886d033a035c05c4043808621b458a80f1055a06e46fe4043802617bc0b38043020224241068b7f05fa0e6444e87d907061d343a4872102d603646bf883b062212440998051862e024a021c801037a0e6423f83830e9a1d8c02184711075010e02180130bde059c1a58801037a235c37388e904fa0fbc02888b509b201cc3d28109011e059400b83a703720472028ca45027d010e35a801380a2200409a8043113a1f64009803b004e21b2009c01306aa0c5c09b8dfd02e615fa028c157008720ec0098355062e37f40c7806b10da0144080813d04662c541ff898501e205e415f82c1055202d408589ff095e1e9445a83cb00e2010a028c01302de0142035c0311076004c0c78101167a17443ec832d01fa2424107826d022e01e45a7806a831f004c1aa83171bfa2cf42e88801056621b4279808d056621b40098355062e37f4271889d0fb2033c05cc0b90307068c4e2416f898a2c540f882bb076501e60098b3d04e2014433784c500f21f4c13e8194813b069c165818f0765004e35c86750a020cec6fe81b90d7205bc27b866f0306200433a8157032a00942bf8379035e027417480b51b9e0c0c009418383860764295416f89ee06e4081889d0fb205bc4008ad5035221b401d883b0fc612a4107821518522e520b7c1b90206110444e87d902ae20ec22c8a2b05660834107821510da02bc079815905920b2c43b80b9053e0bbc305838f047a0b7a09cc0bb0271050e1d881d508d20eba0a0c1cf016904de35c8d99182504ce0678dfc823b05cc0b88dfd0f4a0ab404782c6822b05bc1bd40cb80120454065887f06ae00a400084c308de311208ac61b0012032e2c88433110621e401485dd000204cc2aa8d1f1055008e12083350046032c1f585830cd2153437c40cb8ec21da4623871f0e5103261f5824c817b0194516408182c6061c08a822c80fb180430c40758192031a013c4bb004d01a60af8194806f00dc5a2401d82be009200dc6e7001e04340b18194801f003c373856c80270ebc1d988e106e5003e05e83570dce0074009800f00d201d400d84810bd62a9c08e81ed0b32114420c808108d6098435c86710cde060a03ac5dd1ba21f22034c0bd06ae1b9c034858d154e0f942ee811d028101a600e8013017a0d5c373813703d6006a00ec0bd0dce0d5c03e801d026e01d200ec357040a16340348aa7003901f62ab80bd06ae1b9c03e81cd0286081433780691b32007203ec0bd06ae1b9c2c88075803a12040f34013817a1b9c1ab807d00ea032c09b801303d702f424083570dce079e2f581a70cad04de2ee83e881971b9c065848d0902050400940cb86ae00a437384c3002617ac1ed81ed0cae193442b858d08d6137c20a4075817a1b9c1ab80290ab6186c1f88013090217ac0dc83db0c9a10640f6859900ae01d4065884904c219440d240cb8ce219fc62a407d817a1b9c1ab83c708760e941e283c3085e032c2ad8449109216640f3826100fa0c7c06380b5026e134c0d583b283cf16641ab80290dce11ac3ee8271023a020405a817d0832075432483b2819702f41ab80290dce31641a58b6708d61f7426f84150836123404040bd84e207cc05e81e70862033c08181a700521b9c45b8a03107607b424780cb03d5079e0f980bd116e033c0f3802904d227fc51580b715b507ce45b88b503e607d4307883083eb1b9c05e81f5063e0eba0fac02911161f1c1b3836d10c61fdc0d480ce83e702f40f3c103019d02f637388b7005218c41cc81e70b720a1c034829f017a22d43e3888b106200c410b8ad514561fdc1ba810301ea129418584a708d60f4c40182110edd02f645b81e7050e16e46068c610fb220ec4c981f3145612bc5bf802d041e02f20f9c6e7086600a40be8daf037a050419183b283db15544f541e783ce2b342f581ec83cf22dc31881e70f9e37f40f6c1b9020611640d381eb952e0b2a0f3c0290dce079c68f8b870aaa0c7c673820d04e20e7c0f4c2cb0196123a0f3ca070371079622c8ce7041a)) (q (ReplayFast.packedGroup 6 0x83421f834701262c3a00cc045003a16a43de88750016040c10b8a6101fe21e426d890910ba0ffc1a38669065e0cc410c85670ad21bfc2e883cb0ed229d443f83eb026232a42cd869d07e2006429c851703a5011600e85a90f7a21d4005845f01f603fc3188de5105602740e2805f15e21d3c10d821307a6011442e83ff01460964054c7bd10ea264c50d8b7f10ee21fc2dc819b0b2d028e005801d0b5221d43de845f01fe027407d8af104261d3c29d8aa0813b1cfc3358aa081271994197833115fa0b641244077962e2fbc0d6887680d30a7c216404f8052152a00cc6730d7100362a5801d0b52002c006882b04e21b9c00781a7009e0064418840d19ce079432b820d03d1013e2a586e704e21fac0348ad5041a027200cc00b003a20ac007813513261b9c09e82b310520d2c196883709b2006408180b71211006600e8829069620dc344800b1056003c2a286e709ce09c43d8882d023a06e4067830b0ce62e1c1d185b9013a08ec106887707a6389a006c54b003a002c2d48019009e281c0068093003a002c545845e801b002c50383cf00ee00344014077950e05fa027c019003a16a449e854b009e01dc05180690127200c1b380010285023600e86ab07f901de49e854b003a21e422f8271000204040348077011a28aa027c24b003a21e442e817f04e2000403f85ad06d6141403b87cd053617ec11a832501a900662a5801918c2002a00cc32d0016007423c8349000a16a449e868900320e2c0278093014604040d482fd12121cd45bf8213070603dc18c874d0a8e0d740e0409386920074002845f019606a40c8404f865a002c00e8479069200141a586890a8a024c051810113de1cd45bf82130632013a051c7f70b5a047a049c349003a001443c845f04e200040d48ad500ee02360c8820d0b960b1200cc01d069616a4046801b0031023600e834b0b5224f4125800b0a8a007434485a910f221fc138800100fe16b426c80770bf609342c083e7046a130414b407181b620a2034c0fb03860d62027c35d0de621dc3b08609019100be344832d023603f401740378dce11aa012c6e715aa374406e401d804a01a400580a3004200dc0b3804f022e007427f8cb0809f008401b8167001601c40b1804e80e300c40798c0d0a8a22340b3810314ea28ac5038135095e12a410986f30a761d842a583eb09ce09342fd819480d3009400580a3006e05340b382b30042002c41687b11052040c034801b0a9612bc1e989690ac602bc4c9810f011a060c4404069820612bc1dd8a2b000a12a4109853b016e152a02ac3d50071009601b800b00aa09a4012806900e20dcc6f281a480e3059c1d7807108d101a601280550016379410b8d71022e0b9c3f7402580aa01a4049803702ce0acc0de80210016058c01b8167042e0dd430783c101ea033c0dc80d316ce065401283b30bf613fc177846902d232dc0c9881c812700dc034801b02ce033c0dc80d317bd01a601b8167056600c40de813d001601541cc80210a8a04ec054888d1906248c3378195004a0ecc2fd84ff08d202ac0b4852b032608fc41c4055806e059c010800b0126015409f803b019e06e460680690fde1ee45b3810113262b542dc873516fe0a0a034c03b181a06e4067801b0a96015c0b380d308d9015e002801080ab0084049803702ce002c2a280d1105a1ec408e87eb02022b5410d821316fe04242a5805500221fe44148a110aca01a400e8831079604942fd84ff147e14bc12680571521042633781a70211034601d80d10d16151444681410fde217c09a810115aa1cd45bf82130ff228440ae8aa0828300ec068868b0a8a22340b381410cde013e0a384ff0a5606cc027414782ce00920a0c4551246366454280cf002211b2068c3110a96139c0844093806e059c04980d1027f033c0dc80d3170d034601b809302ce04743378675027603440ca413b806e06f40b381a7076504de0ea814080e307540384125836606ec1d982ef1259048607d80f3040104260ba8181076600940d58140812706f41b6807182ce0ec200cc01910f101be21d8043867e078a01bc00900860084005806f173e00c408487f100e221740af80370fc60cdc03481110bf6037c1b240718042002c021806f02121fc45cf82a704e2024c49e834906e201c40e180f90d72052c484867500ae0834092829282130a9c5cf8269024221740bf8a7502be04240c84121973e0a9c1388093127a01c408184af14560f3c10688790d7201fc2d68675024a0a5a038cb9f021a06440bb831c80df002c010804300e201ba030c3cf08ee306c516840300c20fbc596876310f60b52038c8750f7a09a4080801100e2036653a87e3095e2b546ca8c2907aa084c410407184d21ef443a801110ba04f401bc47f066e048422180d906f61af4038803680230404008406f8042002c02182690fe201bc42e817f14ea021a09ac3d5043624da099cc290a0e1b3205ac1bf03ae02d203dca3b020a0282037c8750f7a01ec0448103095212bc0378908811311fc0448813011e089420e819081130cfc0f1819080f709a43de88750fe20cb423c80a110f2022453a8103095e01ec43f40a1879e339c4948c1b145a084c0e08a5d10f61c0c12b408983220d54050407182e202242174019803221fa021c04300e101e618b8078823b27dc35c40438016) (ReplayFast.packedGroup 6 0x167406880530796018c17d8bf3008d01067008039012601ec1068407019e31642dc8b4108cd007e0578039004e001400f834b027a1a241cc8039011a00d41068c0d132624240768103020a06f406781b900d2010406380a10ab620c43d08b8719fe128409584ff002f026c26980e70b0e005c15e8066803f006c2ad80350142031c00f84a11226026a01ac0390d7202340238ce108a20f8c69a809d006a0e9c1d580df08d100be057801b007200bc3dc87ef10e2040406b807d143621a203ec82902022d3c42f84b101b2218c23b8b37017a278459683cd05aa01f4051402f815e1a2400d834b005e03540658e0111b603f40ce811b02020bf45a787d0805f02bc01c80d909c20014196801b007203642ad802f041a028406389ef0fee1fd44028cff094213fc04d80e3099900be4c9838b003600e4046804707963384257802f013a0b2408082ef119e13c43fb40d188ee02340878b2d080633f41e580d11211037e097815a804f009c06c40db87960112047c08f01b3156c046807907e207fc03d408f816e023a06ac0e91051002e00580d3836a02a2068c20d008d03360b380a8819706dc3f7402f8a9621c445c880500ca34e4017400b916e002a03ac5530015009e03a800a8023004401340998132002a033c067001503262b7800a8107020c00540a5814a002a063c22b00150316070800a816f0dfc005402b8056002a05ac475001502ce0ed800a815f127400540a985ee002a051c011038d0286111800a813b149c005409b843e002a04ac0110439024e226800a811f1f5c005408d812a002a03fc61d001501ee2d0800a80f30fd400540778392002a038c4b7001501a61de800a80c310d4005405f8822002a02bc48b00150156243800a80a331cc005404d9602002a024c3dd0015011e2ba800a808b15c4005403b8aa2002a01cc685001500de1ec800a804b16ac005401d98662cb200cc23d05e609da008c55d0015003e01d8830801b00ec41b400b8032004400680cd0022003c00e85a910ea00640068039003a16a400780110f7a21d4344800b0032003410b860f094a064418584a70b720c82007cc0d0032004400680cd001e007400c8011001a16a401c800b003200440068217008a320c2e88047006e0092023c085100901162bc81a4801f0064008800d019a007400c8011001a16a440180450fc20d0c007404580320044006801d0b52200c01c8019002200340058a2f003a00641a586890016004400685a906ea03d4020c3830e9a00f638d80550de9004600c800b008e00441a48101007a2d9425787e315aa0f5461485d8807b002c00e86890032011c09e804500220e2c02485a91056040439a87bd01ae18c401e81290082017c3a782130436158402b83ff1966048c06f863d19e602a2024c011008a011c00e8689001600640288049009a026c3d88e010ece32a431680610f8d01460088349008e0074344800b003216a406b8051038603ec5b284af021e28cc47a866b07aa1f9c65986c707260b6416982d716f618f4090856312910146005801d0022011402385a9007a0104106805080af002c00e868900321cd406b8047037601da028c3370076110c08a80f108d201445c34011808a011c00e800b003218c42d4801110ea015c0774011808a011c005801900d2004402b87b880d3011c09e838a80230114023800b0032040400880d9008a002c0238019002220a4188801d0b5200f4020820d011901160668044809f046462287fc808f0074344800b0032011c0878c0d01e616a4057810314ea1cd42548a330cce1f9c066804f0692156465988810d8e09ec034817f08bd01a614c82f10fd5013e0058047019a006400e8689020628cc3f384af079612a4333873514ea281c057810f181a03cc0028cb311021b1c13d838f0fde01c44314047809e0d2400e800b003216a40228559008e21d4415845f02fe01ec3b38879022201fc1b5845b1796041c05a815a808f0114027804700761faa023c04f037a1112022c00b042e0dd4023804480ab08e41998728809f007400580190c6216a4027800500aa21d4415845f01de0d2c196847910fe028443c818500fe10fc26c83f1018e156c2608155056a023c20e824e80ab013c002805500d2083403c8829062202362488051019e2d9a03cc00b043600743448b7f0e6a2e8c2d48093011a24a42b0835c80d3002c00e8b7f0e6a2e8c2d48b8107f901560028345020a0112027c00b042e0dd400280458032007400583c101ae2e042d483210a5900e600582171b2e04044f78b71007100f6005873f0cd601544f84019814e00f4005844f01f6183c027803d089e03ec005801d16e236542548ba314662dfc6168667008a006456a81c1013a2c54034876e8033006441484f309ee2b541888b67041a1242022c00b007a113c07d84af07aa30b45bf8ba316e200746ca868901262b5201ec00b007a00640f78103042e28bc1a38445065613cc27b850116cd00f600c81ef08e217bc279807909ee1ae40a78b868033011400e85a90f7a21d4344800b0032040c07f803d065a24246338c2d0146264c04940a3803a1a2400586ad092e2a7433640938016084c00e81c10de621dc43d85ff035a2dec31d80c50f8900f600e800b0b5220ac43a868910ba05fc1b58a3b126a21e41ea807f007a0c1412a80b30536))) (q (q (ReplayFast.packedGroup 5 0x33c00e8119195a14c4294863f033206c200ecb870076026423f806e8037000c345813d07f20e6405486e7017e21c42a588a50fc212c419680b10c1a00cc0118b7f0171004e00f80cd0006004c00e86910732006c1a4800d0a0a00945c186610d561ab4349888d1a7a26ac0cf827b07262d046de40258026008605480250dce2012006c7fd004a00d4006401b802600740108a410195004e00e801b00061a44064802f1a7a004c06781b9006e14147218c45023201b201bc00b0ff900be46d8bfd1009006e00e8399003600dc017401d8962008435380dd0016042c001800b01f2070c0a281110d4e00743db40418d4e00e45264025838602a4373854b114a1f8403540218036000c301869107f228dc0028041020600842578a2b146612a4079810f005a1f9c333812d012a160412288288043040c01284af016602dc06d401d804a1f8c08880b300ae0074010867d0cfe01d40be84ed01d50106001803700161fac13e87ee8017040401c80b3019e06e456a84af041a0f2c023804d001500de012803900ae007433b80cf0015006e064854b100a21c445287e1003500d600186911a7a00c43d4804e8063000c0e18cb10a622f04072402f8006180c06a80cb04fa21a442f87b90a0a046432c852f195a065c0e58392804f016c0a28d95024d004e0128311016e0d9c14a8255026e004a00ec0b7004a0c5c00e400b8cfe00ec6134003807202cc0018103011a009c2034003805e002c0538003010d00be005857900160fdc06e83f7066e0b3404d402987960182010c049018e0112005c00b0042002c0148039011a02cc053801f01de040c484820d00f6011c45e8ce10839007e2f780a8802f010c05a400b803e002c046800310ba00e400b810301662424013c4af003308341e58046802f000c01880af00320004184887908ee20ac3de887510ba02340598191142e14a404081a30096005a00cc079003221fc05984d100fd007e00580cc803300e405980d8802f006400f801708520fbc3c1850e803b00dc022401988ee019459b8c170032007200fc01707de1da43b187310316025c0e8401793b2291402e805303a208f4179872b18fa311c16e83508017005c001885d0696002c43f400180020142005c0390166023c005401b865a1a2408082fd01fa24245a7820f0fa20e3c3ea401781661a2400d802f003e1ee442f887101ae005c434850517560b3c09980c30121005e00d8871007202340138863006a083420381bd019e06e467f8a2b16ce01a427f80ed0ab602d4250812b002d007e09e80af0d12006c1cc8039011a0d2c00f80d51c0234f446d819d01ae056402088b10226) (ReplayFast.packedGroup 4 0x404059819115aa12bc01d8018801b001400687f10f7a21d4007882b01fe000c34580fb038627fc0088a41004d003e002800d110e1fc403883cb01f612ba006c00100722e7c086400180120014000800d10560014001888704fa217405481b507fe22f405682ad00cd00360028001001a117c07c80a9036a22f425783cb01890036000800501a6029a005c01500d1001600f80cd003a001409e839901660034042800a801b000c301847719fe2b5c31f85310a12030400681490e85003600182d105a60a12005c0030026218c13e8831062202dc23882c505b62382002c003003a00140078d0908ee002c51182af0019002e00582af006d003e00186910c0628dc00987f7001600c40074005800600743488603146e0e64002802108ee285c31f80c100361fbc0e1800a8037006c001402180261fdc43181a9001500764c98021027a021400180a90dce152c00988a511721f843488399017e21c4258832d01622a4c0ac801d00661b0c117402181521b9c40280210015007600180b10c1a090434881390dfa2f0c01e401b84fa000c348809f01761d0a009c01f0026021400980cd0006006c301868b027a0e640158005003a040c0878a2b095e28cc254802d15fa1f9c333827b07261f4412280aa803b000c3458603146e001405980390372)) (q (ReplayFast.packedGroup 3 0x140c88a870796005c030400b800a000c01c8631016606440dc803b001600040028191007618c400880b310fe00e441587bd10ea0fe426c8099001a21740208a0f0876029402a808301160ca2006c003001a1a2c0588d770046181402c40138026029c05b8005020600fc01484ae802700140008003001a003c13487bd10ea18c40088013020629d425784a91456264c0bf802d0cce025447d824500b2291a009c0050111004600280d2801f001401c83d70611003609e8001801200340008933015100360028003001a1a2c3f888750002003c0e180fb148223d450b8b7f028a10840d08cb0801f00143f880050072) (q (ReplayFast.packedGroup 2 0x2c009800f0002001c039400180020014001882b014e040c26b80390c6209f442e81310d4e00fc01d8041016a018403b83cb002a102c39c84ac8017000c002801310561ef443a800f0c6200e40058103080e12bc254820d041e085405983cb009a017c0308047008a19fc00a83f902ba110432f400b8016) (ReplayFast.packedGroup 0 0x24002800b000221fc53a80a68003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h26 h28 h30 h42 h44 h52 h58 h60 h64 h90 h93 h95 h110 h125 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3954,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z843 65),Z1831,Z2810⟩,⟨⟨Z188,Z4072,Z188,Z188⟩,Z1001,Z2049,(R u121 Z2944 121)⟩,⟨(R u42 (R u26 Z456 26) 42),(R Z1205 u22 22),Z2383,Z3328⟩,⟨(R u30 Z664 30),(R u30 (R u26 Z1512 26) 30),(R (R Z2616 u52 52) u179 179),Z3753⟩⟩,⟨⟨⟨Z35,Z3975,Z35,Z35⟩,Z894,(R u37 Z1873 37),Z2843⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4093,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨Z512,Z1227,Z2430,Z3441⟩,⟨(R u7 Z723 7),(R u30 Z1620 30),Z2679,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,Z926,Z1905,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z342 7),Z4118,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1112,Z2198,Z3227⟩,⟨Z548,(R u30 (R u26 Z1293 26) 30),Z2486,Z3524⟩,⟨Z770,(R u37 (R u1 Z1678 1) 37),(R u37 Z2714 37),Z3912⟩⟩,⟨⟨⟨Z159,Z4037,Z159,Z159⟩,Z964,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z424 65),Z4148,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R (R Z2275 u106 106) u124 124),Z3299⟩,⟨Z596,Z1391,Z2551,Z3644⟩,⟨Z795,(R Z1759 u106 106),(R u126 Z2784 126),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3960,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z856 65),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2817⟩,⟨⟨Z285,Z4078,Z285,Z285⟩,Z1007,Z2054,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z477,Z1212,Z2392,Z3359⟩,⟨(R u110 Z685 110),Z1560,Z2627,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,(R u37 Z1885 37),Z2855⟩,⟨⟨(R u71 Z322 71),Z4101,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 Z1054 93),(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),(R Z3050 u124 124)⟩,⟨Z522,Z1233,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3469⟩,⟨(R u71 Z736 71),Z1651,Z2686,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4004 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z938,(R u101 Z1932 101),Z2895⟩,⟨⟨(R u71 Z362 71),Z4122,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1127 u94 94),Z2217,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1341,(R u57 Z2497 57),Z3598⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),(R u101 Z2736 101),Z3916⟩⟩,⟨⟨⟨Z163,Z4042,Z163,Z163⟩,Z970,(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z431 65),Z4154,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1171 71),(R u110 (R u101 Z2304 101) 110),(R u126 Z3306 126)⟩,⟨(R (R Z620 u5 5) u29 29),Z1426,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3651⟩,⟨Z800,Z1773,Z2792,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3966,(R u65 Z22 65),(R u65 Z22 65)⟩,Z868,Z1858,Z2830⟩,⟨⟨Z292,Z4083,Z292,Z292⟩,Z1015,Z2061,(R u57 Z3010 57)⟩,⟨Z493,Z1219,Z2409,Z3385⟩,⟨(R Z699 u94 94),Z1572,Z2642,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z914 u90 90),(R u101 Z1891 101),Z2859⟩,⟨⟨(R u71 Z331 71),Z4106,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u93 Z1064 93),Z2170,(R u126 Z3195 126)⟩,⟨Z529,(R u57 (R u26 Z1245 26) 57),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3475⟩,⟨(R u71 Z749 71),(R (R Z1655 u94 94) u95 95),(R Z2695 u124 124),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4009 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z945,(R u110 (R u101 Z1936 101) 110),Z2908⟩,⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1135 7),Z2221,(R (R Z3259 u95 95) u125 125)⟩,⟨Z579,(R (R Z1363 u28 28) u155 155),(R u121 Z2519 121),Z3603⟩,⟨Z779,(R u42 Z1727 42),Z2753,Z3923⟩⟩,⟨⟨⟨Z180,Z4046,Z180,Z180⟩,Z982,Z2022,(R u121 Z2932 121)⟩,⟨⟨(R u42 Z444 42),Z4164,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1187,(R u101 Z2320 101),Z3318⟩,⟨(R u93 Z631 93),(R (R Z1443 u90 90) u124 124),Z2590,Z3666⟩,⟨Z804,Z1799,(R u126 Z2796 126),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z880,Z1867,Z2836⟩,⟨⟨(R u7 Z306 7),Z4089,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1020,(R u57 (R u42 Z2074 42) 57),(R u57 Z3014 57)⟩,⟨Z500,Z1223,Z2418,Z3424⟩,⟨(R u7 Z714 7),Z1606,Z2646,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,Z919,(R u101 Z1898 101),Z2875⟩,⟨⟨(R u7 Z338 7),Z4110,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1105,(R (R Z2193 u44 44) u171 171),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨Z541,(R u121 Z1276 121),Z2469,Z3505⟩,⟨Z764,Z1659,Z2700,Z3905⟩⟩,⟨⟨⟨Z152,(R Z4013 u22 22),Z152,Z152⟩,Z952,(R u110 (R u101 Z1940 101) 110),(R u57 Z2919 57)⟩,⟨⟨(R Z410 u137 137),Z4142,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1146 7),Z2258,(R u126 Z3292 126)⟩,⟨Z591,Z1381,(R u121 Z2532 121),Z3632⟩,⟨Z787,Z1750,(R (R Z2777 u22 22) u62 62),Z3927⟩⟩,⟨⟨⟨Z184,Z4067,Z184,Z184⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2029,(R u121 Z2937 121)⟩,⟨(R u26 Z452 26),Z1200,(R u126 (R u110 Z2371 110) 126),Z3323⟩,⟨(R u93 Z644 93),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2594,Z3690⟩,⟨(R u1 Z814 1),Z1818,Z2802,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z845 65),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2811⟩,⟨⟨Z247,Z4073,Z247,Z247⟩,Z1002,Z2050,(R (R u121 Z2945 121) u125 125)⟩,⟨(R u42 (R u26 Z459 26) 42),(R Z1206 u22 22),Z2385,Z3351⟩,⟨(R (R Z674 u46 46) u142 142),(R (R u30 (R (R Z1524 u22 22) u29 29) 30) u62 62),(R (R Z2618 u52 52) u179 179),Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,(R u37 Z1876 37),Z2847⟩,⟨⟨(R u71 Z319 71),Z4094,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R Z2112 u106 106),(R u121 Z3039 121)⟩,⟨Z514,Z1228,Z2432,Z3443⟩,⟨(R u7 Z725 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2680,Z3868⟩⟩,⟨⟨⟨Z87,(R Z4000 u22 22),Z87,Z87⟩,Z928,(R u37 Z1906 37),Z2889⟩,⟨⟨(R u7 Z343 7),Z4119,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1123 u94 94),Z2203,Z3231⟩,⟨Z551,(R u30 (R u26 Z1294 26) 30),Z2488,Z3545⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),(R Z2722 u181 181),Z3913⟩⟩,⟨⟨⟨Z160,Z4038,Z160,Z160⟩,Z966,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z427 65),Z4149,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1161 71),Z2276,Z3300⟩,⟨Z597,(R Z1392 u95 95),Z2560,Z3645⟩,⟨Z796,(R Z1760 u106 106),Z2786,Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3961 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z859,Z1847,Z2821⟩,⟨⟨Z287,Z4079,Z287,Z287⟩,Z1008,Z2055,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z489 u90 90) u106 106),Z1213,Z2394,Z3375⟩,⟨(R u110 Z687 110),Z1562,Z2630,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,Z909,(R u37 (R Z1888 u5 5) 37),Z2856⟩,⟨⟨(R u71 Z327 71),Z4102,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1056,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨Z523,Z1235,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3470⟩,⟨(R u71 Z740 71),Z1652,Z2689,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4005 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z940,(R u110 (R u101 Z1933 101) 110),Z2903⟩,⟨⟨(R u71 Z364 71),Z4123,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1128 u94 94),Z2218,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1353,(R u57 Z2499 57),Z3599⟩,⟨Z776,Z1712,(R u101 Z2742 101),Z3918⟩⟩,⟨⟨⟨Z164,Z4043,Z164,Z164⟩,Z971,(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z436,Z4157,Z436,Z436⟩,(R u71 Z1174 71),(R u110 (R u101 Z2307 101) 110),Z3310⟩,⟨(R (R Z623 u5 5) u29 29),Z1428,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3661⟩,⟨Z801,Z1787,(R u126 Z2793 126),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z873 26),Z1861,Z2832⟩,⟨⟨Z293,Z4084,Z293,Z293⟩,Z1017,Z2064,(R u57 Z3011 57)⟩,⟨Z494,Z1220,Z2411,Z3386⟩,⟨Z705,(R Z1574 u29 29),Z2643,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z916 u90 90),(R u101 Z1892 101),Z2862⟩,⟨⟨(R u71 Z332 71),Z4107,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u93 Z1067 93),Z2185,(R u126 (R u110 Z3196 110) 126)⟩,⟨Z535,(R u57 Z1250 57),(R u110 Z2462 110),Z3488⟩,⟨Z758,(R (R Z1656 u94 94) u95 95),(R Z2697 u124 124),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4010 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,(R u101 Z1937 101),Z2909⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,(R u7 Z1137 7),Z2222,(R (R Z3260 u95 95) u125 125)⟩,⟨Z581,(R (R Z1364 u28 28) u155 155),(R u121 Z2523 121),Z3604⟩,⟨Z780,(R u42 Z1729 42),Z2754,Z3924⟩⟩,⟨⟨⟨Z181,Z4049,Z181,Z181⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z2025,(R u121 Z2933 121)⟩,⟨(R u42 Z447 42),Z1189,(R u126 (R u110 Z2358 110) 126),Z3319⟩,⟨(R u93 Z635 93),(R (R Z1444 u90 90) u124 124),Z2591,Z3668⟩,⟨Z806,Z1813,(R u126 Z2797 126),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z884 26),Z1868,Z2837⟩,⟨⟨(R u7 Z311 7),Z4090,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1021,(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨Z503,Z1224,Z2420,Z3425⟩,⟨(R u7 Z716 7),(R u30 Z1608 30),Z2674,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,(R u101 Z1899 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z339 7),Z4113,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1106,(R (R Z2194 u44 44) u171 171),Z3211⟩,⟨Z545,(R u121 Z1277 121),(R u110 Z2474 110),Z3519⟩,⟨Z765,(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3906⟩⟩,⟨⟨⟨Z155,(R Z4016 u22 22),Z155,Z155⟩,Z954,(R u101 Z1941 101),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z415 65),Z4143,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),Z2267,(R u126 Z3293 126)⟩,⟨Z593,(R Z1388 u95 95),Z2537,Z3633⟩,⟨Z790,Z1751,(R (R Z2778 u22 22) u62 62),Z3928⟩⟩,⟨⟨⟨Z185,Z4068,Z185,Z185⟩,Z997,Z2031,(R u121 Z2938 121)⟩,⟨(R u42 Z453 42),Z1201,(R u126 (R u110 Z2375 110) 126),Z3324⟩,⟨(R Z647 u69 69),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2606,Z3696⟩,⟨(R u1 Z827 1),Z1819,Z2806,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3956,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u65 Z849 65),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2813⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z4074,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1003,Z2051,(R u126 (R u121 Z2977 121) 126)⟩,⟨(R u42 (R u26 Z460 26) 42),Z1209,Z2388,Z3352⟩,⟨Z680,Z1558,(R (R Z2619 u52 52) u179 179),Z3755⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3979,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,(R u37 Z1879 37),Z2850⟩,⟨⟨(R u71 Z320 71),Z4095,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1050,(R u42 Z2126 42),(R u121 Z3040 121)⟩,⟨Z515,Z1229,Z2435,Z3445⟩,⟨(R Z728 u143 143),Z1649,Z2683,Z3869⟩⟩,⟨⟨⟨Z88,(R Z4002 u22 22),Z88,Z88⟩,Z932,(R u37 Z1908 37),Z2890⟩,⟨⟨(R u7 Z344 7),Z4120,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1124 u94 94),Z2209,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 (R u26 Z1305 26) 30),(R u57 Z2490 57),Z3550⟩,⟨Z773,(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101),Z3914⟩⟩,⟨⟨⟨Z161,Z4039,Z161,Z161⟩,Z967,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z428 65),Z4152,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1165 71),(R u37 Z2290 37),(R u126 Z3304 126)⟩,⟨Z598,(R Z1393 u95 95),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3647⟩,⟨Z797,(R Z1763 u106 106),(R u126 Z2788 126),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,Z1848,Z2824⟩,⟨⟨Z289,Z4080,Z289,Z289⟩,Z1011,Z2056,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z491 u90 90) u106 106),Z1215,Z2404,Z3382⟩,⟨(R u110 Z691 110),Z1563,Z2639,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z911 u90 90),(R u101 Z1889 101),Z2857⟩,⟨⟨(R u71 Z328 71),Z4103,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u93 Z1058 93),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z525,(R u57 (R u26 Z1239 26) 57),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3471⟩,⟨(R u71 Z742 71),(R (R Z1653 u94 94) u95 95),Z2692,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4006 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z943,(R u101 Z1934 101),Z2906⟩,⟨⟨(R u71 Z366 71),Z4124,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1129,Z2219,(R (R Z3236 u64 64) u191 191)⟩,⟨Z575,Z1358,(R u57 Z2503 57),Z3601⟩,⟨Z777,(R u42 Z1723 42),(R u101 Z2745 101),Z3919⟩⟩,⟨⟨⟨Z178,Z4044,Z178,Z178⟩,Z973,(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z440,Z4158,Z440,Z440⟩,(R Z1177 u95 95),(R u110 (R u101 Z2311 101) 110),(R Z3315 u124 124)⟩,⟨(R (R Z625 u5 5) u29 29),Z1437,Z2588,Z3663⟩,⟨Z802,Z1788,(R u126 Z2794 126),(R Z3941 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3968,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z878 26),Z1865,Z2833⟩,⟨⟨(R Z295 u69 69),Z4087,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1018,(R u57 (R u42 Z2067 42) 57),(R u57 Z3012 57)⟩,⟨Z496,Z1221,Z2414,Z3388⟩,⟨(R u7 Z710 7),(R Z1577 u29 29),Z2644,Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u101 Z1895 101),Z2863⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4108,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),Z2188,(R u126 (R u110 Z3198 110) 126)⟩,⟨Z538,(R u57 Z1251 57),(R u110 Z2463 110),Z3500⟩,⟨Z759,(R Z1657 u95 95),(R Z2698 u124 124),(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4011 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z948,(R u101 Z1938 101),Z2910⟩,⟨⟨(R u1 Z389 1),Z4140,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),Z2254,(R (R Z3261 u95 95) u125 125)⟩,⟨Z588,(R (R Z1365 u28 28) u155 155),(R u121 Z2525 121),Z3610⟩,⟨Z782,(R u42 Z1732 42),Z2765,Z3925⟩⟩,⟨⟨⟨Z182,Z4065,Z182,Z182⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2026,(R u121 Z2934 121)⟩,⟨(R u42 (R u26 Z450 26) 42),Z1191,(R u126 (R u110 Z2365 110) 126),Z3321⟩,⟨(R u93 Z637 93),(R (R Z1446 u90 90) u124 124),Z2592,Z3670⟩,⟨Z808,Z1814,Z2798,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3973,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z887 u22 22),Z1869,Z2839⟩,⟨⟨(R u7 Z315 7),Z4091,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1022,(R u57 Z2080 57),(R u121 Z3036 121)⟩,⟨Z505,Z1225,Z2424,Z3427⟩,⟨(R u7 Z720 7),(R u30 Z1609 30),Z2676,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u101 Z1901 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),Z4116,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1108,(R (R Z2195 u44 44) u171 171),Z3225⟩,⟨Z546,(R u121 (R u93 Z1279 93) 121),(R u110 Z2475 110),Z3521⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),(R u37 Z2708 37),Z3909⟩⟩,⟨⟨⟨Z157,Z4035,Z157,Z157⟩,Z958,Z1958,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z418 65),Z4146,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),(R (R Z2270 u106 106) u124 124),(R u126 Z3294 126)⟩,⟨Z594,(R Z1389 u95 95),Z2541,Z3635⟩,⟨Z791,Z1754,(R u126 Z2781 126),Z3929⟩⟩,⟨⟨⟨Z186,Z4069,Z186,Z186⟩,Z998,Z2033,(R u121 Z2942 121)⟩,⟨(R u26 Z454 26),Z1202,(R u110 (R Z2377 u106 106) 110),Z3325⟩,⟨Z652,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2613,Z3750⟩,⟨(R Z833 u145 145),Z1822,Z2807,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3959,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z851 65),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2815⟩,⟨⟨Z284,Z4075,Z284,Z284⟩,Z1005,Z2053,Z2999⟩,⟨Z467,Z1210,Z2389,Z3353⟩,⟨(R u110 Z682 110),Z1559,Z2626,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3980 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,(R u37 Z1880 37),Z2853⟩,⟨⟨(R u71 Z321 71),Z4096,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u93 Z1051 93),(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨Z519,Z1231,Z2444,Z3449⟩,⟨(R u71 Z733 71),Z1650,Z2685,Z3870⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4003 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,(R u37 Z1911 37),Z2892⟩,⟨⟨(R u71 Z361 71),Z4121,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1126 u94 94),Z2214,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z2493 57),Z3551⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),(R u101 Z2732 101),Z3915⟩⟩,⟨⟨⟨Z162,Z4040,Z162,Z162⟩,Z969,(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z430 65),Z4153,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1167 71),(R (R Z2299 u46 46) u173 173),(R u126 Z3305 126)⟩,⟨Z599,Z1425,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3649⟩,⟨Z798,Z1765,(R u126 Z2790 126),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3965,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z866 26),Z1852,Z2829⟩,⟨⟨Z290,Z4082,Z290,Z290⟩,Z1014,Z2059,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z492 u90 90) u106 106),Z1217,Z2408,Z3384⟩,⟨(R u110 Z693 110),Z1571,Z2641,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3986,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z912 u90 90),(R u101 Z1890 101),Z2858⟩,⟨⟨(R u71 Z330 71),Z4104,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u93 Z1060 93),(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),(R (R Z3129 u29 29) u62 62)⟩,⟨Z526,(R u57 (R u26 Z1244 26) 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3472⟩,⟨(R u71 Z746 71),(R (R Z1654 u94 94) u95 95),(R Z2694 u124 124),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4007 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z944,(R u101 Z1935 101),Z2907⟩,⟨⟨(R u71 Z368 71),Z4125,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1132 7),Z2220,(R Z3258 u125 125)⟩,⟨Z577,(R (R Z1362 u28 28) u155 155),(R u121 Z2516 121),Z3602⟩,⟨Z778,(R u42 Z1726 42),(R Z2748 u125 125),Z3920⟩⟩,⟨⟨⟨Z179,Z4045,Z179,Z179⟩,Z976,Z2011,(R u121 Z2930 121)⟩,⟨⟨(R u26 Z443 26),Z4161,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1182,(R u101 Z2317 101),Z3317⟩,⟨(R u93 Z628 93),(R (R Z1442 u90 90) u124 124),Z2589,Z3665⟩,⟨Z803,Z1791,Z2795,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z879 26),Z1866,Z2834⟩,⟨⟨(R u7 Z305 7),Z4088,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1019,(R u57 (R u42 Z2070 42) 57),(R u57 Z3013 57)⟩,⟨Z499,Z1222,Z2415,Z3390⟩,⟨(R u7 Z713 7),(R Z1579 u29 29),Z2645,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,Z918,(R u101 Z1896 101),Z2869⟩,⟨⟨Z334,Z4109,Z334,Z334⟩,Z1103,(R (R Z2191 u44 44) u171 171),(R u126 (R u110 Z3201 110) 126)⟩,⟨Z540,(R u121 (R u93 Z1274 93) 121),(R u110 Z2465 110),Z3501⟩,⟨Z762,(R Z1658 u94 94),(R Z2699 u124 124),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4012 u22 22),Z141,Z141⟩,Z950,(R u110 (R u101 Z1939 101) 110),Z2911⟩,⟨⟨(R u1 Z392 1),Z4141,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1143 7),Z2256,(R (R Z3263 u95 95) u125 125)⟩,⟨Z590,(R (R Z1366 u28 28) u155 155),(R u121 Z2529 121),Z3613⟩,⟨Z785,Z1735,(R Z2776 u22 22),Z3926⟩⟩,⟨⟨⟨Z183,Z4066,Z183,Z183⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2028,(R u121 Z2936 121)⟩,⟨Z451,Z1199,(R u126 (R u110 Z2369 110) 126),Z3322⟩,⟨(R u93 Z641 93),(R u93 Z1490 93),Z2593,Z3689⟩,⟨Z811,Z1817,(R u126 Z2799 126),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,Z1870,Z2841⟩,⟨⟨(R u7 Z316 7),Z4092,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨Z509,Z1226,Z2427,Z3430⟩,⟨(R u7 Z722 7),Z1614,Z2677,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3995,(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),Z4117,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1109,Z2197,Z3226⟩,⟨Z547,(R u121 (R u93 Z1280 93) 121),(R u110 Z2476 110),Z3522⟩,⟨Z769,(R u37 (R u1 Z1677 1) 37),(R u37 Z2712 37),Z3910⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,Z961,(R u37 (R u7 Z1962 7) 37),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z422 65),Z4147,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1151 u151 151),(R (R Z2272 u106 106) u124 124),Z3298⟩,⟨Z595,(R Z1390 u95 95),Z2547,Z3641⟩,⟨Z794,Z1757,Z2783,Z3930⟩⟩,⟨⟨⟨Z187,Z4071,Z187,Z187⟩,Z999,Z2034,(R u121 Z2943 121)⟩,⟨(R u42 Z455 42),(R Z1203 u22 22),Z2382,Z3327⟩,⟨Z653,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z2615 u52 52) u179 179),Z3752⟩,⟨(R u65 Z840 65),Z1825,Z2808,Z3953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
