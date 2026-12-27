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
private def s2477449 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8560118005452542083208) (lf 6913040483) (lf 13422878792)) (node (lf 1695889) (lf 531458844581478422) (lf 7315693645) (lf 131953610063926)) (node (lf 101715094462613) (lf 43985364615176) (lf 1859763) (lf 101715094462613)) (node (lf 8338730055520019054755) (lf 5570600981) (lf 3326217) (lf 8338730055520019054755))) (node (node (lf 4630683653) (lf 4228259887) (lf 9003074085041039229124) (lf 10470227992)) (node (lf 11879587985) (lf 1392794) (lf 132507192090855) (lf 1695939)) (node (lf 14698143899) (lf 1794255) (lf 17114783959) (lf 14698143899)) (node (lf 125905424130181) (lf 8191327264458147414166) (lf 3211553) (lf 125905424130181))) (node (node (lf 1122439) (lf 7583703081) (lf 8781695141208057757862) (lf 1573020)) (node (lf 204821) (lf 811075) (lf 62129789829168) (lf 125357748158536)) (node (lf 10805829783) (lf 1679501) (lf 572024230805094494) (lf 10805829783)) (node (lf 127004935774371) (lf 1794203) (lf 3195211) (lf 127004935774371))) (node (node (lf 92919001325701) (lf 1499315) (lf 1080992018976014504) (lf 13892911144)) (node (lf 118207768879251) (lf 1630279) (lf 974899) (lf 131955757547606)) (node (lf 106113677893785) (lf 53331750363153) (lf 17248952513) (lf 106113677893785)) (node (lf 26391030824968) (lf 69825364418591) (lf 3187075) (lf 26391030824968)))) (node (node (node (lf 1597573) (lf 1342130966160039970) (lf 6913024035) (lf 14362001415)) (node (lf 1695919) (lf 1107986675685277846) (lf 16175177933) (lf 13423345736)) (node (lf 6789122479188201341064) (lf 8560262142083443769540) (lf 2023543) (lf 6789122479188201341064)) (node (lf 55528088969251) (lf 557076) (lf 3211535) (lf 55528088969251))) (node (node (lf 13221568645) (lf 7449600047) (lf 9003074083391570215076) (lf 10201096216)) (node (lf 1812111379) (lf 1432179319744348190) (lf 132507192058031) (lf 15033983072)) (node (lf 10537361549) (lf 1925339) (lf 16577650871) (lf 10537361549)) (node (lf 1368103) (lf 9076798001593970114710) (lf 3227943) (lf 1368103))) (node (node (lf 1122313) (lf 132504104607919) (lf 132506789404901) (lf 1278031)) (node (lf 85771907383428) (lf 1859779) (lf 132507192107185) (lf 14362992726)) (node (lf 14966579351) (lf 778319) (lf 572022031244836926) (lf 14966579351)) (node (lf 127005875298467) (lf 1794205) (lf 3211601) (lf 127005875298467))) (node (node (lf 110512261177481) (lf 1466515) (lf 16040960235) (lf 126455112319016)) (node (lf 118209782145171) (lf 98531217821735768159698950) (lf 811091) (lf 131956428636256)) (node (lf 123708011454617) (lf 114912724066449) (lf 3162371) (lf 123708011454617)) (node (lf 101716705222823) (lf 123710025162911) (lf 10201653272) (lf 101716705222823)))) (node (node (node (lf 1597587) (lf 128654538793122) (lf 15772475619) (lf 15301640199)) (node (lf 5435957261) (lf 106115288719529) (lf 62129856929895) (lf 15033958496)) (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 974903) (lf 7969822190145161576584)) (node (lf 6778331173) (lf 531476438915366982) (lf 3326223) (lf 6778331173))) (node (node (lf 13221666949) (lf 11745452199) (lf 61029808136231) (lf 117657945423896)) (node (lf 14161240211) (lf 106115221553312) (lf 140203773452463) (lf 15436636262)) (node (lf 6375612447) (lf 7315497029) (lf 1702429936633856090) (lf 6375612447)) (node (lf 56628003282983) (lf 123709622395033) (lf 3211583) (lf 56628003282983))) (node (node (lf 40133852274697) (lf 132504104607889) (lf 132506789404841) (lf 15302099044)) (node (lf 30238650343447) (lf 6778626117) (lf 9445818464107210014928) (lf 15435874383)) (node (lf 1297054836638023696) (lf 1827023) (lf 140754603131102) (lf 1297054836638023696)) (node (lf 8486322021408760414342) (lf 123159933714588) (lf 3293535) (lf 8486322021408760414342))) (node (node (lf 1155085) (lf 3355738132) (lf 1071986469458690218) (lf 12214362166)) (node (lf 7896026205551422750854) (lf 8486466157489704943750) (lf 2023669) (lf 139653278580836)) (node (lf 6644097059) (lf 8855446076609906966672) (lf 3260675) (lf 6644097059)) (node (lf 128104984289445) (lf 9371954918371161129118) (lf 11275395112) (lf 128104984289445)))) (node (node (node (lf 1409359877) (lf 892977) (lf 59380406698052) (lf 16107044871)) (node (lf 3288604689) (lf 101717040758936) (lf 69826572574767) (lf 17047224446)) (node (lf 10671595675) (lf 1695949) (lf 7986798679) (lf 10671595675)) (node (lf 303109) (lf 119311441748167) (lf 3326231) (lf 303109))) (node (node (lf 73735) (lf 1450033) (lf 531485236082032678) (lf 131951596797976)) (node (lf 1677893651) (lf 1153027619828400288) (lf 1974385) (lf 17047249022)) (node (lf 6375596055) (lf 1679557) (lf 69827243663455) (lf 6375596055)) (node (lf 88859811084653856798556166) (lf 1794139) (lf 3211591) (lf 88859811084653856798556166))) (node (node (lf 79791760533807327459983364) (lf 417827) (lf 128108474212521) (lf 100066832859176)) (node (lf 47832447049751) (lf 112713432342661) (lf 9445818463007429755056) (lf 17047347326)) (node (lf 106113677910173) (lf 62127843418185) (lf 17249067233) (lf 106113677910173)) (node (lf 26391030841380) (lf 69825498701911) (lf 3285391) (lf 26391030841380))) (node (node (lf 385041) (lf 279253416822489110) (lf 7315742821) (lf 117659958689846)) (node (lf 18143619768329) (lf 44535120453641) (lf 2023651) (lf 18143619768329)) (node (lf 12013838499) (lf 679955) (lf 3350935) (lf 12013838499)) (node (lf 128104984289417) (lf 53332622835744) (lf 1572999) (lf 128104984289417))))) (node (node (node (node (lf 1106053) (lf 8560118009301034123400) (lf 7181475939) (lf 1695751)) (node (lf 1302663) (lf 100617327796375) (lf 16175177963) (lf 139650191573046)) (node (lf 88520954929289) (lf 128107668906183) (lf 1728691) (lf 88520954929289)) (node (lf 1351717) (lf 671812) (lf 3178765) (lf 1351717))) (node (node (lf 4630814725) (lf 7449485359) (lf 9003074085041039229092) (lf 92369177608216)) (node (lf 14027202705) (lf 11946770586) (lf 140203907735787) (lf 14362001475)) (node (lf 14698111123) (lf 1925327) (lf 17114783927) (lf 14698111123)) (node (lf 92370051022980) (lf 9076798002144061571222) (lf 3244321) (lf 92370051022980))) (node (node (lf 1237127) (lf 7583703057) (lf 9076843046387410583718) (lf 1278019)) (node (lf 172037) (lf 1614019) (lf 508967238280806448) (lf 126457259802696)) (node (lf 14966595743) (lf 1695823) (lf 572024230805094462) (lf 14966595743)) (node (lf 100617059377319) (lf 14967070875) (lf 3244363) (lf 100617059377319))) (node (node (lf 110512261111941) (lf 12282388643) (lf 1925227) (lf 117659019165736)) (node (lf 100615985504407) (lf 56630687899719) (lf 1007715) (lf 139652339056726)) (node (lf 123705863938201) (lf 62128917192721) (lf 17248821441) (lf 123705863938201)) (node (lf 97318121824421) (lf 105784551419033653416149022) (lf 3219847) (lf 97318121824421)))) (node (node (node (lf 1204359) (lf 11745452195) (lf 15504023779) (lf 14362402902)) (node (lf 927837191354318982) (lf 9076626847213796245654) (lf 15906676941) (lf 1572943)) (node (lf 7969714099905612644488) (lf 7969930299079227113608) (lf 1040503) (lf 7969714099905612644488)) (node (lf 303139) (lf 1761367) (lf 3244303) (lf 303139))) (node (node (lf 11074117765) (lf 11879702699) (lf 9003074085041038983332) (lf 13087473688)) (node (lf 3025491222364862709779) (lf 1432213954964602910) (lf 140203907735727) (lf 15301640259)) (node (lf 720662262378037388) (lf 1053962173398220994) (lf 1144050110474928310) (lf 720662262378037388)) (node (lf 30239321546787) (lf 123709622509769) (lf 3309863) (lf 30239321546787))) (node (node (lf 40133852209157) (lf 106114751733905) (lf 128108608659657) (lf 1695900)) (node (lf 1237015) (lf 1613893) (lf 141303419363561) (lf 15033172047)) (node (lf 1318945) (lf 909391) (lf 4686022498755334094910) (lf 1318945)) (node (lf 127005875364007) (lf 1843405) (lf 3244369) (lf 127005875364007))) (node (node (lf 110512261243017) (lf 417829) (lf 15906726115) (lf 131952670539816)) (node (lf 118209782210711) (lf 127008023060679) (lf 811059) (lf 139653010145376)) (node (lf 8264866511433774596240) (lf 132506252353737) (lf 3195139) (lf 8264866511433774596240)) (node (lf 97318121824393) (lf 140202699612375) (lf 1277959) (lf 97318121824393)))) (node (node (node (lf 1597603) (lf 401451) (lf 15504007331) (lf 15301927012)) (node (lf 2214731785) (lf 106115288719513) (lf 69826572574827) (lf 15302393956)) (node (lf 7969822190145161560200) (lf 8560262142083443753096) (lf 8523800679) (lf 7969822190145161560200)) (node (lf 2751766533) (lf 531476438915366934) (lf 3211543) (lf 2751766533))) (node (node (lf 13221798021) (lf 16040452267) (lf 531485236082262086) (lf 123155503644696)) (node (lf 7748434236364146507923) (lf 140750441873584) (lf 9372026984762366017742) (lf 16107044931)) (node (lf 2080595991) (lf 5167947789) (lf 2105581) (lf 2080595991)) (node (lf 56628540153895) (lf 123159866687688) (lf 3277119) (lf 56628540153895))) (node (node (lf 40134926016521) (lf 1080961229026295952) (lf 128108608430249) (lf 15436316774)) (node (lf 47830836387863) (lf 6778560517) (lf 9445818464107210014896) (lf 15436734566)) (node (lf 1297089471455674384) (lf 1958095) (lf 140754603065566) (lf 1297089471455674384)) (node (lf 8486322024707295297670) (lf 1826911) (lf 3318163) (lf 8486322024707295297670))) (node (node (lf 1207006482650996740) (lf 1499191) (lf 1941613) (lf 13087719478)) (node (lf 1253401) (lf 1646665) (lf 2007267) (lf 131956831289446)) (node (lf 3615787041520735256611) (lf 1728595) (lf 3285391) (lf 3615787041520735256611)) (node (lf 128105521160357) (lf 1843297) (lf 12214255623) (lf 128105521160357)))) (node (node (node (lf 2483101701) (lf 892965) (lf 59380406698020) (lf 16107233392)) (node (lf 5436088337) (lf 12013887643) (lf 69826438291503) (lf 13422362691)) (node (lf 10537361555) (lf 1679555) (lf 7986798647) (lf 10537361555)) (node (lf 827429) (lf 122609976631495) (lf 3195163) (lf 827429))) (node (node (lf 188423) (lf 3288719401) (lf 131407143297191) (lf 139648178307096)) (node (lf 172051) (lf 565315) (lf 62129856716849) (lf 13893173320)) (node (lf 6375858207) (lf 15906480325) (lf 69827243663423) (lf 6375858207)) (node (lf 88859811120685952352403462) (lf 549490837693284378) (lf 3227975) (lf 88859811120685952352403462))) (node (node (lf 79791760605864921497911300) (lf 417811) (lf 132506789159081) (lf 12886278184)) (node (lf 84022336846697872777953286) (lf 125907571875973) (lf 1007735) (lf 123159664394326)) (node (lf 106113677910169) (lf 62128917192781) (lf 17249067201) (lf 106113677910169)) (node (lf 216195324652584968) (lf 53332690001951) (lf 3309935) (lf 216195324652584968))) (node (node (lf 9961593105864873607174) (lf 531458844581576742) (lf 62129722662989) (lf 123157516910646)) (node (lf 17593863946260) (lf 43985364631620) (lf 2023635) (lf 17593863946260)) (node (lf 11476983971) (lf 14698602707) (lf 3178761) (lf 11476983971)) (node (lf 6789194545579406164104) (lf 6510215200) (lf 1105987) (lf 6789194545579406164104))))) (node (node (node (node (lf 1204357) (lf 8560118009301034107016) (lf 6778806307) (lf 1105999)) (node (lf 1433759) (lf 828762948696850582) (lf 15906726117) (lf 1572931)) (node (lf 119307817394327) (lf 128106595147913) (lf 1108019663920054450) (lf 119307817394327)) (node (lf 2751766563) (lf 671764) (lf 3244301) (lf 2751766563))) (node (node (lf 10000343173) (lf 4228243495) (lf 8707908163813707907236) (lf 100065759117336)) (node (lf 7674638256168252833928) (lf 69823216672815) (lf 132507192090799) (lf 14362894422)) (node (lf 981871590655615122) (lf 1794243) (lf 16577781975) (lf 981871590655615122)) (node (lf 125355601207458) (lf 9076770979996205891734) (lf 3277089) (lf 125355601207458))) (node (node (lf 1368199) (lf 62125695639569) (lf 9076870068535266164902) (lf 1597596)) (node (lf 86321931657363) (lf 1630403) (lf 62129789599792) (lf 131954818023496)) (node (lf 10671579287) (lf 663631) (lf 572024230804963390) (lf 10671579287)) (node (lf 127005338443943) (lf 14698569883) (lf 3260747) (lf 127005338443943))) (node (node (lf 92919001391241) (lf 12282388627) (lf 7449960547) (lf 123156577386536)) (node (lf 118208171548823) (lf 98530627489893313900199942) (lf 1007699) (lf 125359358771296)) (node (lf 106113677893777) (lf 101553310987325458780586000) (lf 141303419248833) (lf 106113677893777)) (node (lf 101716168335525) (lf 123710025195735) (lf 3277179) (lf 101716168335525)))) (node (node (node (lf 1335431) (lf 15772016811) (lf 15772459235) (lf 15033171975)) (node (lf 1187857) (lf 1107986675685179542) (lf 1080994218402152652) (lf 1695936)) (node (lf 7969822190145161576596) (lf 8560226109437932765320) (lf 974951) (lf 7969822190145161576596)) (node (lf 6778298403) (lf 47834326425623) (lf 3260687) (lf 6778298403))) (node (node (lf 13221601413) (lf 11879702695) (lf 1892455) (lf 109961363914776)) (node (lf 10403111059) (lf 141300197695665) (lf 140203773485287) (lf 15302418532)) (node (lf 2214846487) (lf 5436448837) (lf 8523833451) (lf 2214846487)) (node (lf 56627600613411) (lf 123709622509721) (lf 3326247) (lf 56627600613411))) (node (node (lf 40134925950981) (lf 132504104607913) (lf 128108608659625) (lf 14362574934)) (node (lf 17044108140563) (lf 5167980613) (lf 132507192074417) (lf 15034081376)) (node (lf 53328528793625) (lf 1712335) (lf 1153061708850118878) (lf 53328528793625)) (node (lf 6715398561535624495238) (lf 1843357) (lf 3342673) (lf 6715398561535624495238))) (node (node (lf 6198790635083801870468) (lf 417813) (lf 15906726059) (lf 139649252048936)) (node (lf 6715326495144419672198) (lf 7896134315035445444742) (lf 679987) (lf 126459138850916)) (node (lf 1335331) (lf 132505178546321) (lf 3227907) (lf 1335331)) (node (lf 128104984289447) (lf 140202699579551) (lf 1278087) (lf 128104984289447)))) (node (node (node (lf 873787397950718084) (lf 892971) (lf 1876069) (lf 15435874311)) (node (lf 3288473609) (lf 101717107875993) (lf 69826572574823) (lf 15436611686)) (node (lf 1269787) (lf 745549) (lf 8523800663) (lf 1269787)) (node (lf 6778331173) (lf 531472590289027094) (lf 3227927) (lf 6778331173))) (node (node (lf 7231862348606289805445) (lf 16040452263) (lf 531485236082262054) (lf 125354526933016)) (node (lf 1220629) (lf 140750441873568) (lf 8855513644349823500462) (lf 16107724912)) (node (lf 6375596059) (lf 14027432133) (lf 17181868268) (lf 6375596059)) (node (lf 56628540137507) (lf 123159866687640) (lf 3350935) (lf 56628540137507))) (node (node (lf 40134926082057) (lf 1466419) (lf 132506789388489) (lf 16107405424)) (node (lf 47832447000599) (lf 97926681079912863791333380) (lf 9445818464107209818288) (lf 16107044943)) (node (lf 1297089471455625232) (lf 1712209) (lf 140204243271902) (lf 1297089471455625232)) (node (lf 1384489) (lf 53332690034775) (lf 3211631) (lf 1384489))) (node (node (lf 86321394720901) (lf 34638307680279) (lf 62129722712165) (lf 109963377180726)) (node (lf 18143619768341) (lf 44535120453701) (lf 2007251) (lf 139653412798566)) (node (lf 11208532131) (lf 712787) (lf 3293443) (lf 11208532131)) (node (lf 128104447385737) (lf 6510329936) (lf 12214919222) (lf 128104447385737)))) (node (node (node (lf 4630585349) (lf 486415150853947404) (lf 55531914428452) (lf 17046683655)) (node (lf 5436219409) (lf 1458346) (lf 110620845065368920025317422) (lf 13423370312)) (node (lf 14698127515) (lf 1794253) (lf 7986667575) (lf 14698127515)) (node (lf 6778298373) (lf 118211661586583) (lf 3277083) (lf 6778298373))) (node (node (lf 319495) (lf 7583703087) (lf 9076870068535266394310) (lf 11275567144)) (node (lf 1677893637) (lf 581699) (lf 62129722499121) (lf 117661166649416)) (node (lf 3468267126628559306774) (lf 13758931085) (lf 69827243532351) (lf 3468267126628559306774)) (node (lf 96218610196643) (lf 1827035) (lf 3293511) (lf 96218610196643))) (node (node (lf 84122371432581) (lf 3691405347) (lf 1080992019110461640) (lf 13087604776)) (node (lf 84023517438318590189256710) (lf 918844288368394372) (lf 974947) (lf 125358687682646)) (node (lf 123708011454623) (lf 53331750395921) (lf 141304358904001) (lf 123708011454623)) (node (lf 22542538801160) (lf 69825498701855) (lf 3342703) (lf 22542538801160))) (node (node (lf 1302673) (lf 531458844581576726) (lf 7584194661) (lf 125356540198966)) (node (lf 13745371906056) (lf 40136872591368) (lf 2023603) (lf 13745371906056)) (node (lf 12013854883) (lf 14430134419) (lf 3211529) (lf 12013854883)) (node (lf 8560118009301034123428) (lf 9445746397715736690848) (lf 1597575) (lf 8560118009301034123428))))) (node (node (node (node (lf 1335429) (lf 1400875) (lf 7181492323) (lf 1695879)) (node (lf 1695903) (lf 1107986675685277862) (lf 16175177957) (lf 1597632)) (node (lf 119309428007061) (lf 128107668906181) (lf 2007269) (lf 119309428007061)) (node (lf 2751766563) (lf 5503483924) (lf 3162383) (lf 2751766563))) (node (node (lf 11074084997) (lf 7449468967) (lf 9003056068993060733092) (lf 12886147096)) (node (lf 1543675923) (lf 69823216672799) (lf 140203907735783) (lf 15033172035)) (node (lf 10805813403) (lf 1925315) (lf 16577781943) (lf 10805813403)) (node (lf 125355601207428) (lf 9076798002144061472918) (lf 3211559) (lf 125355601207428))) (node (node (lf 1630343) (lf 106114751783081) (lf 9076870067985174806694) (lf 13423050824)) (node (lf 86321931657349) (lf 1728707) (lf 62129655382064) (lf 139651399532616)) (node (lf 14966579355) (lf 647239) (lf 572024230268092478) (lf 14966579355)) (node (lf 127005875314855) (lf 1843419) (lf 3342667) (lf 127005875314855))) (node (node (lf 110511187435657) (lf 1466531) (lf 4501501009324950700074) (lf 125355600674856)) (node (lf 118209782161559) (lf 98531217785703672605851654) (lf 1007667) (lf 126458870415456)) (node (lf 106113677861009) (lf 132505178579145) (lf 1157564758318907584) (lf 106113677861009)) (node (lf 92919941079177) (lf 140202833862871) (lf 10200743943) (lf 92919941079177)))) (node (node (node (lf 1335443) (lf 15771984035) (lf 15369789603) (lf 15033491552)) (node (lf 1140957193) (lf 1107986125593821334) (lf 1957999) (lf 14362869846)) (node (lf 7969822186296669536392) (lf 8560262138234951729288) (lf 974935) (lf 7969822186296669536392)) (node (lf 335909) (lf 52232641372183) (lf 3293455) (lf 335909))) (node (node (lf 11074183301) (lf 16040468655) (lf 61029808365639) (lf 13892780056)) (node (lf 12013723795) (lf 141300197630113) (lf 131407411994799) (lf 15435874371)) (node (lf 4228128799) (lf 7315529805) (lf 8523833435) (lf 4228128799)) (node (lf 30239724216359) (lf 119311441666201) (lf 3244331) (lf 30239724216359))) (node (node (lf 22541666230281) (lf 132503030800529) (lf 132506789404873) (lf 15033663584)) (node (lf 30238247673875) (lf 6778593349) (lf 132507191877809) (lf 15302516836)) (node (lf 53328528744465) (lf 1695943) (lf 140754603131118) (lf 53328528744465)) (node (lf 8486285992611741450374) (lf 1679517) (lf 3277151) (lf 8486285992611741450374))) (node (node (lf 7379382255801213173892) (lf 303125) (lf 16040943787) (lf 12886392886)) (node (lf 7895918115861830975622) (lf 8486430125394151096454) (lf 549504032302579762) (lf 131956697071716)) (node (lf 2617548835) (lf 8265082710607389065360) (lf 3252619) (lf 2617548835)) (node (lf 97318121808009) (lf 8265145767599913156766) (lf 11274616839) (lf 97318121808009)))) (node (node (node (lf 1089541) (lf 401445) (lf 59930162274341) (lf 15436144742)) (node (lf 5435957257) (lf 106115288604825) (lf 62129856897071) (lf 16107700336)) (node (lf 155033153003538) (lf 12175328519692063703106) (lf 8523800631) (lf 155033153003538)) (node (lf 55528088969221) (lf 531476438915268630) (lf 3277079) (lf 55528088969221))) (node (node (lf 1105927) (lf 1071953480082866342) (lf 531481387455791142) (lf 126454038577176)) (node (lf 1677893651) (lf 140750441808032) (lf 9372026984762365821102) (lf 17046683715)) (node (lf 4228112407) (lf 15906513101) (lf 2089087) (lf 4228112407)) (node (lf 56628540203047) (lf 123159866572952) (lf 3227973) (lf 56628540203047))) (node (node (lf 79790579942186610048679940) (lf 450611) (lf 132506789388457) (lf 17046929534)) (node (lf 47832446984211) (lf 125907840344261) (lf 9445818464106941382832) (lf 16107823216)) (node (lf 88521357631641) (lf 53331750395977) (lf 17249067249) (lf 88521357631641)) (node (lf 22542605918217) (lf 69825498701915) (lf 3244399) (lf 22542605918217))) (node (node (lf 112159850864772) (lf 34638307581975) (lf 7584194667) (lf 13893025846)) (node (lf 13745439023113) (lf 40136939708425) (lf 2007219) (lf 139654083887216)) (node (lf 11476967587) (lf 745555) (lf 3326211) (lf 11476967587)) (node (lf 128105521225897) (lf 6510329888) (lf 1572871) (lf 128105521225897)))) (node (node (node (lf 2483200005) (lf 3288719399) (lf 59380406452260) (lf 17046757502)) (node (lf 11879456905) (lf 1458330) (lf 110621361574202983892762670) (lf 1695811)) (node (lf 10671579283) (lf 1925325) (lf 17114783975) (lf 10671579283)) (node (lf 125905424130211) (lf 9076798002144061571270) (lf 3178785) (lf 125905424130211))) (node (node (lf 581639) (lf 3288670225) (lf 9076870068535266394278) (lf 12215091254)) (node (lf 1677893637) (lf 680003) (lf 62129789829200) (lf 123158724870216)) (node (lf 10805829787) (lf 1941709) (lf 69826438225983) (lf 10805829787)) (node (lf 100616656707747) (lf 1794259) (lf 3342663) (lf 100616656707747))) (node (node (lf 110510650499205) (lf 3691405331) (lf 1080992019110232232) (lf 109962437656616)) (node (lf 100615582834835) (lf 1026932878448541828) (lf 974931) (lf 126458199326806)) (node (lf 88521223381137) (lf 62128917192777) (lf 17248952545) (lf 88521223381137)) (node (lf 26391030841352) (lf 69825364451415) (lf 3252619) (lf 26391030841352))) (node (node (lf 1433745) (lf 531454995955236886) (lf 7584194637) (lf 126456051843126)) (node (lf 17593863929864) (lf 43985364631560) (lf 1859795) (lf 17593863929864)) (node (lf 15235113123) (lf 981902380672499858) (lf 3227913) (lf 15235113123)) (node (lf 8560081976655523119240) (lf 1859683) (lf 13422362631) (lf 8560081976655523119240))))))
set_option maxRecDepth 524288 in
private def p2477449 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb2400a45ad8b6a16b22ccc5b50b3116062da858080f7174c03d40018ba600022dec5d30ba116ee2e985bc8ae317642b845a98bbe16a22cac5df0b29163e2ef85ba8b17178c3b3456b8bc615aa2c3c5e10b0d14c62f2853080f7163c03d45878b0e01ea2bac58b00f500062ba80008ae315c4000475d852a1d723eec03b0fb91f86130829c80530024014431786960c5a3bbc2c10fc11d361a987768e771d3439d471d80721c7237ec51b0df91de616287788e830a443a041bb807a06ea06dc03b01b506e601e81b885ab0aec16a449d8696127224fc34b093d0f8e1a483e280b700e402d40598072016202bc03900ad0ba601f82e885cf00fc17342e5807e0b921b2c34506c9037601d80dc845f0d4c11742dd85860b72036c04100d901be020806e86df0d341b74371869a0dc2077c04301dd03c602180f081db010c076471784621c5a0e7c045039d12d61a984b4839b01140e641d3808a074a1f8c35107e10dfe163837e89670d4c25944b786a612da1f7c35107dd0bc616282f085db0b1417641d1808a0742177c2c505dd1ff611987fc8eeb0d443ba472380861c8a424c3550989211e2ae82b8908b1254421c4010869210629282eb087920fe1ba80d507251f8e17587e28b1b163403d483d8a4615522d9c5b3055115ae2b58000907712542a1483989d6106a3aac755051d20de20d84eb04e1170608d829e862f0c5c24e85c10bc61752075c52901d60a22142c261008601141424835818213b2419c1950ddd20c6063882f80c20422416c127053d20ae234846d0a9e13f414e4815902a0782414c4f1088d209e1c08382904b0b843d0459f8b3e01ea17ac3f505ea0e42411c60b07a60e82410c40b0a4a111a40fc1ab02e5207603d81510b3f161c2f0859e8e4b149439244fb818218ea1fec51f095a153a1d3c351069a0ff21d0c3a109f60e9a40dc52505d60e9a40cc0c10709205e06588158092042a155c2ab0b6716cc03d458d8bb21632409c363048a13123e5c50b0f95204612b871487830f0414f480f8a1e144433c42df85860b7a406c37507050e0627483810839202e06587728ebb0a2414380e30eb920260e18286819300bc06443bf877e0ef41cf48078336063c333473f84961cfa402c0e70221200e1a9834d09ad10ae0f682b0884b10ac279842490030dd41ca47ff86be131a3c8c0630f211ff623782108ff7141c0d084228ff30b3c3e045698bc215a400045b78bbe16da3fbc0c102a11fd603582028fe70b2c1c1457f8bbe15fa3f8c51f094e10f23ccc2c709ea14d41df87988e8f0a443a347ef874a0e9c1bd83f08b8f171c18b47ed832a07823f5c25704fd1fa61b082fe8fcf13fc22347e5818203fa3f1c06b061d1f8620384090e091f7e27283848fbb0344067856e8fb7065438647c9859e1f22276c27109da0e123ecc0d50a3a09f22c4c58900f51f5e20084328fab071c14347d386ea0e123e8c44908451f3e1af83fa8f9b03a414547cb8a221a0a2e1c5c3062d1f2620084188f8f039c1d247c5859e107a3e1c1a903b11f0620e84e9070d1efe16783888f7b0b2c1c447bb81ce1ee614a82888f6f113421147b581820e1a3d9c0c104e11ec611c82b08f5f093426c47ad820607ea3d5c45b09b117160df82868ae70c5c2b985c48f53015407e47a785b6109a3d2c4e308351e8e26282fb091e0b842234787881611343c34029834208042118427067600a416e47a186be0bfa3cfc40b0a4a0bac22584428e2b146c38a479d807600f413f479b836607620d3c261053d06960d28007034d1e6619f846d06551e5e1e081248f2b059c1258793852e0ae22d9c58d0bb216ca3c8c1a104010286050808a8f1f120c268478d8942104421e478b87ca0dec1cf478984ae09f23c3c19f08451e1620684208f070944124808a845f0284117808a8f03039c17583a48eff12541ec85468efb100420d477b86c6131a3bcc2f108a60bb23bbc469096e08cc14e4775828e0f0c1f8477386ea0e4a2a4c2fd012e0bea2a3c54909b6151a3b8c4e109ce15120b1c16102c61a423b7c24705611db624a84be8ed7156c29a476985d60ea23b3c5c1062d1d9622986948ab315641f385210aa11d8e130871a8ec30f642a2475f840605d4102475d8386022a3adc4f70a691d6624384228eaf0bac29283a48eab10ec2aa47538e621a4a3a8c5230a9d1d3e00a874d85860b14187474b8a221d2612b827a8e8f070c3a2c28509fa0a323a1c1bf04c60a123a0c2470386080a39fc24701151cf623e84c68e770c44187833505bd1ce600d82708e6f14841d1473585d6110a2cdc5e30b351cce23e841e8e63100420e472f86ea0e1a396c5590d211cae0a381248e53125c248872780f60c5c2c485e30b811c96205844d087d1c8e0a280ad01d91c861ec83f68e3f11cc29a44cd836610d2264c239099a13240ec818308451c7603d805b0b0e17842bd471b82320a7a38cc51b086a13ac13f45918b7e15e603d85790b211c5e0bd81d28e2b06cc13d471385960e1a380c51b0e011c46200870f8322106a2b7c00100f615ac2f185888adb00042b7856c8e1b095c138470b88021c260cd841a8e0f0b44382c001062e15b42ef85c28aef00042bc85768e070b3c1c14327864e0052380c1b3086a13ac13d46ff81aa0e5237ec1b7092e10d237dc39309da09f237cc35b07f5) (q (ReplayFast.packedGroup 6 0x1be03f806f0e8103ae075808a9293027c0378200928f09840d380ef0511242e23e877c840b0acc15a8247068100960038025121600c41028427045a102c0e9494586fa03a41d4436186c20c024a1c0cb100124de18f8936928311f4385493f80860114145493d83fa009c10145c584c6171249dc06305b60c32077c0ad01dd24e619b8370926f0ca41e84935891e1102499c4ab0a9d238e28988448a9b0d4c1a8854c8977238c1c9446780d608120a2c83f0976119a077c14501dd0c0e21f8303088d1f36086802502211de613182c4813f07f404f82008c9709943e64475881606840cf82c5088504fe3258778814304fc05041d783ae09fa05bc19504b602dc1384387870e13a420c4417882e11d41bb838692630f5c1fb492f86be0fd245ac40311690a3614b824b048e022c071828c8963147c258854e923f155c48f492d831a15b2495c4491253102c493c50708410d060b28340924b1284208884092471284208843e86830564045407782560d0403b433d805a0cf416e48e18a0e2382490c095012e131a3c9c1610f25244629182b505662444117491f894e147c2a7491d812e024c1fc491b82960ae22b7c1af035615ba0ebc1d701f924661de83f0922f03f405c80bf0ad52456466827e9227029c2b5491182861542487c19503b1243624c84930e4d242e012802f040124261af876c920f06a421c490586e60e12481c2cd05f5036e05380da9203144c24a87d691ff13fc27c87c691fb098c29381c9051d23ee1af83f891f320ec271843291d323a421045838b0e160c03948f38a5a23ca47bc375072123d624a883b0a8e14b442c48f38a5e1c9a478c25904e123be06583a091db13a421948eb8a5e150241fc363107d23a601982dc91cf0d7c26248e588fa1302471c4e511912156120885491c3121c29a48df8672109246ec40b08851d6622b875891b709fc13d8571026e165c06e48d98b720b9246ac23111a9235e0ce827091ab05ec10848d384c20a22468c2e50b1e170a2c8c435086606c42c882e4919f139c2a148b988f222e2466c25d04be15aa465c3d907e9232628a83d90a8121ae28a839110d61502463c2350399231616788c3883213a41c148c181d20df43ab48bf88ca13ba394c4c709820d8c1ad8728917b1afc17586da91770de41c348b988061c3a45bc12d02720fda111c2270446076245ac5c3080a15b2459c2d3032e1f02458c239098122be1a2834907e903de07b81dc915b0afc15d838291571e742f94891880a2242454c40b0896108a3b4c5250ed1229e2488432830b06140d581d8914b09ec35c827c914707840b781de9143060c0f0487990e621e423d858a819b02e406680fa88eb11ec23a84170b8e15dc1bc80b9070d2146428889f890e122c44ec6d700260024008801490a31bbc367848900260024428489b8a1e1dca44cc655090e194244bc19504e1225615382a50b11224e0ca88369123062420d488f829a04dc07d485f898e217c1b18588911b076400d81de83a3074411b488b8ab6158c375472d8e5a1a62444c34506961312443c2c705921412442c35b07e9220e2b185610dd10f8e43883e291030afc15d838690cb1494225886490ff08e40ec487d90fa1a642ab869690fb156c2b086f687770ddc1eb83ba90f71624427856a8b3f04bc098854482a7167c0a9485f898e13041ad885e90f321cc20f82d10b150c1e18384228ba7198400480130022174a43bc503075121d624a85130a8121ce23a8403083521c61bb838490df124c23a84c085af0b5c225842090db053407d484d8d1a21323bcc0090ef121ae170848f087921a633b8013001200443224867887a110c11a84b690cb0bac205879f087a08d425b81cd08d205d42114863859e1072430c48f09810d5e1b0835710b1217e249858a90bb102c26384c508e6123c210843d05960b8417d47618a2a1d8241dc5131075216e2ba858f05cd21661eb83dd0e4d215e027814f01fd215602a81e08fcf1f9c1d440ab86f2033c0554853848a0782428c0110bbd213e1bc8384909b004c00880090bd9212e23e87c4907f0d6c39347a187a60b841d04779802600442f0476780aa1e8235cc1af0d711c5e1e983f68d7306ac3ee46b5868e1644174433b884e108c19d82dc80fb01f412946b18a3e12b421e46ad828a02b407846a9895a104423845c184d21702352c26904ce0c92052c06706da0292350c11d034d096612c825b0ad9048e091829e8d3b13f414f468781160464150467384ce0a8a222c63d032a1942220c44109f21112091c1230649197628e883e802b186c00a460f8c1e19ca315c5e90c5519162fa865c8bdb17e432245e58c1617922f1c6170bc517862f685e08bbf184c2ef45d98c3e17622e9c5f10ba5174630085d08c0f0d3c3bc432b8c0e0caa162c047058917f6022871685e30d3c17842ed869e0bb2177c34f05dd16d630385b485d30d1c17442e7868e0b9a172c34705c90ba615e82e885cf0af417342e5857a0b92195c5fd0655004e009832a80130024195401180220caa00ac6b5002919ce35480148c5718ac00a465d8ce60052322c6870029179635280148bc71ac400a45e18c8a00522efc6ad0029176635c80148ba7197400a45d18d3a00522dac6a100290c961928014858b0b1400a42c7858e005218dc31b00290b0e16180148593) (ReplayFast.packedGroup 6 0xc8404383510e460e841d4837d024a0f341db42898112074c2fe817d053901be26a89890db202dc14886610da612542e2834f069a0d4441481a9108610d421c86cf09c613a443a83a70c5e2114495806f0b6a0a2449d80cb0d7603043da82f701f9211605b8291128d0e9e05b82910cc21b4c4c486d9108a1b241ec82e30d9a1aec2b183b1074d21161a7835101ce01bc4444829816e0a444a54661816e0d3c1a981c7050e1404223434381821f4a05bc0b70cc10c661c7843883fb0d441a9850b0a2225cc36c4127869e0d441a981fc816f02dc34683190ac61b34093867709aa0d4c1a885530db20d3c120818f03b206a40d986d3104221ec364844b07b224bc35d40b78d1a0c642b186cd024e19dc26a835306a2154c36c8511069e1b3c0ca87db06861b4c120847d121e1fb405b841b098e06a400c83ff09d20d7c223852511a21b221a1c1b3108902de3ed87ed0032243c12b85110d3e0d0c4be80b7009e0a9c2b74319824e135434681d50972022404083190532094c1594319824e19dc18c8991031e1c3218cc323063213541a984b9069e1b3c0ca8241128211f4246890f0da6106c29a81a907fe20a24c8c0bb0186263436680f3024e19dc26a869f0c06141c29a84730482063c4c7c185098e07842b4835f06c615ec02c498d86420c8c18c83cd027d049e34684d503aa12e41908089010e02041918261053e0a741298211031e003c093812491bb0a1c46e874493170a4c0b082b0824f049c1588835052618ba0bfc34f06a605fc0bd844693130d441a9883c930f139443a4985880a05ca4c0c17b039925f64c087d90d91253606583968daf039c147457f832a20d226bc0590afe15d226ac4d70dae0d341a9868d09aa1984126897c89ab253433b868d09ae1b5c1a7834d06a6158426a8985035206cc369853509e620a21c6c38d086d261611c8983831e07624c0c34f06a20d4c38a827b04fa1b4c0d480cb03f92536346894d0c5e25fe0c7883492fb158426a497b831e13b24a6c6d70ac21b5c1a684d706a6135411c8293031e07640d4894b0f8b13c429a47c3852614a4385c0e711a5135e190888b0dae135c38584730d9e06443e1844f0f8a1aea3e1c1911299135e38586d712f61a342b086cf08e60d341a984d7047206443e1897d0da51f0e36781910f8525f63be86ce8f871f0c43d497b8642222a1d3c169074d25e60ca81dc9007029c13f470b8cc21b5c38585610d191c2e36b834d06a61a34126880309ae1b3c228870b0da525ce41e8676929b1df4369470b88e61c2a401c457049a200a3f3c25f019e09fa0fec5250fcd05161e783c900250146133835306a2180c34f868d0da614344ba84f909e2154c36c83cd0d9a12540fe8291052e25cc33b862f09ca13a44a086cf086a10cc37e883b0a82067c0d482a707ae0604103814508e611fc23b842910b2220441f82cb00a20c020a2c4c1028a12fa0fec35306a2154c36c83cd12ee13c427c8319000e067c0fe8473129a10a422c82dc92ef250436745538ab6154a0fec1fd0d9925d634682670a9a1b644a086cf081e067c283850506e625cc1e686cd07060b2c214847303fb067c24a8267098212fc11c835f0d76116414e817b03f925ce14b88190c5d25c610b870c8a9b156c2a6496f8352252a03bc11900ed0a06060863484f30a04270827892db149c0e488fd02020a1a37fc3750dfd25ae27584dd04f525a645680bb0ad5259e05a8836906720cc3354965867e14d23f4c0530fd10a0e06088d7050609c205cc0b9109d258e2b585a703750cde26b833709a519ce107867292c30b3c1c3495f8a8a08a42a04687841a0a72322c95f0d0e13dc1e483cf0c8a21a2052c0a506da04a426a846f054519162e0829d041e19124afc56112bd257608e829e88db11b414e46878ac2001c2fa867712ba14d427b882d056e0924343495f8a6a25761e783c9090621a2343c5610f06094408c8687053e084427b84830a69256e0c981870ad923461ec8391123a0b9c02c85810b7d2226149828891030af446847818a521e02055c0b90155048e005812290f70d3c1a98440868b220443d4145868a0512394c8890e510d5e12b87b286930d241ab490d8696243241fc345107d1bee28e86fa8adf00f42b7473981861ce242cc34910b124e60d089388e6b0a4439a48d1869223423c8c291040900a63c880288f030ebc3c04475889a11d2013c291004d02ae12f80aa80df13f4037493b88b224ea499c55d1265251629188088f8f14a43e347d188161f423acc5070eb10eee29783ba85af102c16b46b5807e1ad2325c5290c9524ae2948944924b113c492489f890e24aa445c485113d1cb6445872c8d6310443584607808e181a178c04705e10bbe02382ee92a31b640048950914f0ddc1bc8577114d25660bd81ce914f16fc2e382e5114d255e200886292ab0d7c17d495385c61b1a4a8c6d9002600442ec4145897a0512091c269001e001409148ed85c623b24a7c09b0132130a476c8ed0729253627c84f1084524e622c82db127624e4212494b84c20a1a46ec52901dd1cd629381c708a6237439a48d187b20f5c468479188b21e4246ec50109f21f523c2c4590f091d0622688dc8e27121429a441787fe13a438984268507063420b406f8a060a0c1d440278e82070c123806f004e07f2176c04705d9))) (q (q (ReplayFast.packedGroup 6 0x159c29a4075913e121c16e80330fa100d6293850503960dcc02e80750069072e07480f18e36022a074c52703960a3a059c26506fa03a407880b280bf1d3429a4027804e18bc28685110cfe0d4c31b850900be14340138694813f046c059405f85261c2a02bc2fd0a92015a013c511004e14243bc880f06a6189402f86590bea19bc2ad84b10f2a1cfc2a840278ef2009c1a8809e86d313dc28081c70c9616d204fc027013e039c02f86ad0cb5027e01387790a1e247c370850f00be198c0e3829509ba142435682870b8a037c28084f70bca192c36e847d0e11009e3bc805f0a1e0d4c28486310c46189c48f82910c720a1401387350c6a18b4043c47d1189017e043877900be156c25881d50a221374284809f06a20da433e81950c7e11d420d867508e60bac33b86a913021a7a1b4c5070a6a121433b863e86a30a4c142868c813f021c3bc805f0ab614441a985090c4a0da404f8341079e18821a0c00900261b3a043c77900be156c2878353101e18c414982850681017e3bc87990ab21e6402f83530c4e0ebc34480870da61a4a043c79900be0d4c31383af0d121a443bc85110cde142c3c0835f07ea0f4c32083c9079e2134256883c80bf1de4288850f0a121e4402f868f0cde0f9c07387370742140c3aa405f80be1a4c04386bb0d11021e348805f0d2606543c8850f0d1e144433780e70ef21374175881b11fe0f4c1a88697010e02d420d83f707ea052c25e881480bf1e6434887790f221444337805f0d12144433780e70a161ac43c0c69710fa2382358c4df06be0e143e783f5016a052c1e9810b0742012441243ed88e60904263405f81ce0bac3c088c108961e7c40d86b106f601140e581c907da0b1c045805f00111e86063805d02be042a3ccc50f0d1d1e461a986268ef31de428583530c76143c37187cb01ce142414988d28f07039c35647798a161a623aec5070a690a260e382888e7f0fb4045472384a2136236cc16702b6022a369c19508e91b3e008862a8d9b002400880130bbd176e24f80010bb5028e05184d283ef24fc0fb46c980ce022a35dc4df0e051ab614a81c70e89192e226802888eb137443140af83520b8449a409f87d61542013c291038e192c39a844d015e11d4013809f09ee03aa303c4470c0e10fa34fc4ad0822111a346c55b068119de1e483cf10d1198606587a08c8b1214214462f8a1a143c36f46038a02071c221893d0a551746130828e8b6b071c29587408a9b070c045452b84ca1de2270c0090022004c2f244d580220024009860e8977063c42a43ab8012068a1d3c6450d010e8e00880130012178a1b4c4ad0ea10d4e26f881886a3113c3f8434f802617421a6c48906ce13421a0c9110ea10c8e37583cd0cad0c860d48744851b06b40b9414584d2183a00bc0170289081600b82048517005c39f40a1802e0282144c017051903ae00b80ea83fb005c3c841f9802e0d02004c0170011004600b80108027005c00941f7802e1d720f4c0170fdd05fe00b8798824f005c3c1408b802e022a078c7750745017e02f82d906d20c4a05bc01707820044004832b110d02be226840b08ea00a44a4408789c2225a040c0cb04c20a2a00bc1fd002e1a32037c52904c21eea028c097098900d63f98034802f02dc00b806f0db2014431780810ac6021c36480af0cee14ac06a825704fe06a443d8453069902be03786d9016e0a4429380af0da5021e00b8051010214cc31784d50a4a1b4c27884f901820e2441a82cb030610a44bb408189aa01bc36c84f109fa14d423980f10a4a1b4c24a84c104720adc0438081131a20b40b540f1931a1b3403786d90d920f6405b834f06a60fdc0a582b5056e0a440fb81e9088214aa028c06f0db2005c05b829700a214a429386c90da62634057c4d5092a1b341ec88c909c6139421a8393015b06a4044c0cb0e8901be1a883530aa5014600b80b7052e13f426a83210112021c191829d053e2354108800f024a0f340b08051056221ec229852503f203c41d98110802f0224191806f0512153436c8017015a02bc05b82970642021c093829d04ce09a409285b502c220c2093c0890646049c0bf8210824f02dc26a83210112021c1918211001e014409240ad816e0a5c26a83210112021c19181270d5a02b409283cd02c21b341588239074e0a74108817f00a10e9e26a834f06a20d4c2808503088e0e7c36983af092a239c35d412781120c8c057c29f0542099c108401780de021c00b872301da02bc14f40178a9a1b6414480b7002e1b4c093887b08a626341a6c6bb0d92135436680ab86be232a00bc06f0512153436c86610cee135424a8719036a005c364898d0d9a0f6425d40178c5e19dc26a84b9016e1a7c301834f0642021c040835107160e9c1d083a9022a0d341be82f3075604944ba80ab0b6a005c49c85770d9e16fc17289008cc318bc33b84d5097202dc34f8603069e0c84043808106a2035406786c9074e0e841d48127069a0df436982f30756049424a89750b6a005c49c86cf1202210c17281b5085715dc2df428980de0a2419188d5016e0a5c1a783210112021c1a982a1053a1404133826903a6049421e816108550a260d486770c5e0a2436480d50fd50a2605b834f06a20d4c14483a70e460d341d4845309fe21021d3c34f010e0d4414f850304d203b41d4434d869e) (ReplayFast.packedGroup 6 0x19de112843482e305c432045cd8cee005c31380c110e20e2405c868b0c8116062c085cc8d1705c4345850703361a4a345c0230596060c2fb86850d16118c0578693031a1c1a0b8c3cf02e119de00b8645906a189a2a6c2d304b10d4e1a9889e8a930b441c4453d90e21c12287c3cf07920d02215c01b0182013c0c38344857f0afc15d87b50c510dfe029856e86bb0f242874017802e1a62177c49511f1005e00b8690815f10343224075889a0bba00bc0170bee1a2c05780f306fe0a9c1528549002e02bc03a41718792213203ac68f06fe01d40ea80f306ba1a4c0cd868f054a0a9c12b85f70d1610ac1e9853f0a7a05c40d2827f0d12032c2a641718c5e1a3c12b85f70d0a1a7c0cd81a50d1205c42bb856b0b7e169c17287d7037105c60da81710d2a13bc29282eb06e60e7a2a6c3a110360b843eb869486ff17dc34580f30e921e241bf83d901b2151c113842a86ff1a3c3c480cb0e92095c2fb868501e619dc1ae86890d26066c34f870d01760dfc0da854d0d291a7e06188d68d1b02ec45d40af802e01d4079868b0bee1a341d9868f07b212c43b980d90d3e0f643a48547015e10c43b2469f854a10aa057c3d90e92151c05784310d291a361d786890cef0d74349864b833606921aec0750a0e190404f83c9079e213420684850a6a159c22b87590ff6067c2f64017802e19ba03ac0750d210c5e41f849d062e17741ae8578884b0b6c212405f892a017a317c0bb109d02be3a484b1015e151a295c1b308721c6417088ee80eb005c32d866f0bee1a1434580f30a560a9c15280750d2610ac1eb853d04250fb60d988428427095c0ca87db0176030c1c0838309de0b4445a4075802e19bc32d852b054a0a9c32085f70d1603cc21583d90a7e141c34780170cb619bc079807507da1a540d982130e3114ae00b866f01e618bc00b866f01e60f64295462f8bee1a2c3b8827b04fa06bc45b842a8c0f233c13d41e98e7600cc1874197832e07a22f2c88d00b116ee28383ec8a9b206c3ab87750a060a7a1f6c2eb0a4a112c205886502ea0fb204fc0c5013d09e601d803d04f115261ec842b87ee15241fa409f84d2027a03ac68904ca1a4c12b8507079e0f2442684850a6a159c03a8695036609fc109c1b304ae063c21581d90812084c0b9409f81c2027a295c74903561e24215c5f70d0a063c38680bb01860dfe2b5859306fd0f1621582e686ff22dc06e434985a220320bac443087a05d4463432186920bea0f4c2d30839072e277853b0869027e1be809e82bf255c3784157859e203200bc0170d31017e21a84e310e900d64c38392802f1a4400b8295006a1e0c02f4035802e00d434a806f0d1e19041ec880b052a0f64033868900d604440af81570a99019e171806681b710342384067929a0c8200bc0170d21017609b8392802f190413085f901b61a5401a80170d1e0f6444d80cb03961e8402e80c512da17b202ec15f1136032c085806700ba1a2200bc65b0a56005a074c3c506fd02ce05a87d280bb0dd417a880c802f098438d852901ce02cc00b81e901d2011c045815f0216017447e82c481b7036c3484351847e0d4200bc529002d14ae05a897a81b7036c06580e701021a3a06dc42d01e609cc295868f07b2036a295c529073309841cc44278a0614ac3e342ef8a0e109a01ac0350d31072637b89410de100d634881c9006a17941e983d90d1e14a407383af05de0ea428185ba8bcb179406580e711361a3a2f2c5e50c810c861c884e9064210da2f2c1c9052a181c1d9806b0e861d140e185f90c1217b406285e48c13018406385e58bca04240ab808a8c0f01bc0e445e580ca057c084454d850a15343a245c58fa6179229cc4e30a7210d22ddc0e70a521ee22dac3c909a915661188958802f098400b4549813620721a8c91d03c10a1e15e82bf0d460f641c841c98c8200d407981c90d1e1a4434c83d904e6036e44d87d307ee0fd445b80db013616542d181508393196c1d7868904ca1a4c1d780e704c21c6c1a883cf04c2141c1778529075213fc1b9837b0706213416581c9041e0a1a00bc017050d143e1e7895087330e6414344bd85c6191a1cbc03b007e0e5a00bc29d041e005a224c0410d910fb6243845508450e66147817b05390d461e483f0850f0a3c14e8231039d07262428535084211c4265856681030f6444d405f8d1e0f640e3852700be13940408392806b00d414a81c70133149c4a5405f87b2071c2938541091e0a1c2808606806b190434886990cb6026401a83af0e421a3a01ac65b0d12099434983b30a4e039c130840b0a0e14141be839900be01140e482c7018e00d202fc5070816208402f844281331a4434c842d04e603cc04c82f3075e1a3c1ec83750962226c173812d0b7e16641f640998d2210b413983b30d120e2c1a880790132014c3f488a3097a077a1a8c6910d121a64132869308160ecc29382610a1e0f740978547091e141c2828399087a11242b383510d2d143e2fb868b04ca1a4c0a885a50b1a102c2838505031e08ec1cc81d9044606a4473844308921a5a25ec1bb05d216ec2d544b187b223da1a3c34710b511d601d803f100218221f6c0db07090d4e19c807486a314d41af83ec85fb06a443f405f8892159c02f4265832a069616788270f7d00d6130800307920f3c0048411006a00cc0d2889f090a)) (q (ReplayFast.packedGroup 6 0x1f4c1c287df0c160dcc1d0810107a614841fa861f0136167c4af881c82a3003400580030bc205842f64131808e010c3e9882307ed03fe290891881a71cdc30940178bea005c1308043008a0a3a00bc0830016005c3cb869c802f0f342fa82850a12010c02285d101a617a4149801681a70034001800b0c1e17d427882610252034c30d85610a6a25941e080fe82530034001800b0bd903fe236832a81a717d4294860b008601142e8861f07b2149c01685090bf6181401b803500be1dfc07f80d3044a14b429785b3107e053c1fc40ff808e011402188750a82185c2478527088e1404147402d805a1b9c1e6865281d30a5c15a407f85260ad203cc0e9093d003e2a78551001e1ff414e82a104d218aa007c00f04ce18ac14f407380d6039c0e887470db100b601683cf0ca501c61f98936805b194c1e483a300fe1bcc32986950da21abc30a807900e204a40d386730cfe027c37a85c10542178c103802d005602bc376819b08fa107c20d821d080a0904039409f8ab620ac13540798d2a194c0c686370c5e058403c8533090a03fc41586f480f31a54329818d0c6e01fc37980270c5e118c0b086d10d5e185413586f501fe141c2068079013e14bc1eb893107ea257c2cf83630b05027e30a86af0da201fc379818d00f2194c2c585b90b42027c1af87cf125e02ac09882e902a205b604982fe813f1abc36885c30b6e162c2dc841505ce12c436f809f09da0e240cc82d4813f063431b87c30cfe095c04f80b5018605b203cc31500f105b603f80270c5e063431b86d10d5e1854382858b0b7215f42c9816d101a1b7c17487c30cfe0e540d5866900ae1294361416d859610840b6842880f31be4442835b08fe04c42638079047a20720b6c4150da21abc30a87050b8605b42db85e305aa0684179845e81ff01fc37986d10c2a1bb40cd847d083603fc20f80b501860b4409582c1022a0eea135c55b0ed613dc2788332831b01fc37986d10d5e185406088350712060c13582cb0ca60f241e783a308c602bc0c686ec894b058414b837f80d60ebc08940ff80fe1bcc43887c105a203fa082c6d9020a1d1a102c133027903fe36886af0c2a21cc3e085c305a623c2066c871019a081424c80ff10bd081626080ff842e13b203cc079040903360138871029a0f7444786f901fe03342a287710a5a09c439c837e840b090c42f41d1875e2012052c55b0ea101fe34a856100fe19a405286c304ca1972052c69500fe081412480a50d0e1294106826104ce0742052c695014a081412482b30ca601fc14c86a1079e0e8a102c6950ca6185c03f80a5066e022c08c81f9040a0ad219bc25102ca0ada052c6950ca6185c0b083cf07920e8c241853509ee1a1c0788251014908160d3829880ff194c30b86950eb2093419b86c3040a01fc15b43378d2a1d6432e824d046618dc06087be84670a5c159407f8d2a0a5c22d83f30eca01fc34a8759049a08cc27b859c8467257414e868704660cdc1d147658c2e1a540fc86528eb3158434a475585220934423852312661b6232ec6ed00f61a522cec3c9079e167429a416b859602ba09ac2a5026901fe03f808502d5167624183a28a7b14842a743eb889e1284269438780d6114c100418d818220d40ce818d070e0b44317853c86f7102c3db4107804e0dec1cf878b07d6005a080c10702020e92212c459084914561be80e107490e5613f827b026e037201ac51500690d1e24b81b10871013e06a8375072a197413f87d9035606cc0d7813b068e0b9c02789170b71161629d84ee8b071c9c2c683bb0b3a045a199c29d08de153a048c849061901ee2b088e080e71c340108257004e01cc121823d00f606e43a5827f1226225203dc5a70b5615ac03d80a7054e1c1a039c21d0982131c1998499012201cc2c18585054e16a40dc896a81af0dd41e283df0b861c142c780d705ce0e521e2c37511360e4406b83c48e9b0e4c1c880d9068d1d26120890e8e871a4c0c8865a8e7f04e438340b78a02103405b473b81961c1a39bc19d1259016e00d805a89eb13d427880470752182a1c3c0c105060e1a39ac36d0f551cae35f88c50dc91c86445885109061bba38dc06906191c2e1e9889a896b0ce4245892888df11bc11984b4816f004c05b462b87861caa0dec46f11a906060de81808c0f065427645dd91d2108a2e6c00b000618aa0dbc27b04fa06dc0da87dc807f009c2e64039807e00e417f403380660b0a1bfc18b0e090136026837e8b5b00fc01e843681d316b42ee40b1816203a2295c12d0b3e139c13e4135893206bc3034133826a04cc3b8827c8427009c109442b86ea10aa28dc51b0a551826061896887db146c1f641f78a4607da26fc4530e1510ae26f88a6869700e4215431786960c5a02fc51300bd0bbe28982ee85830b0445a45198a3223b2012c1a1004914e6001860889b7136c29c44b18a2a12c20fbc29503ed0a2629382888c0713f4301470b875e1f8a384c0270fd501d62058074868f00fc1a3436989fa0da2383c0270f1102be28380ae8ba3148c2e846d3846226021b2c4c1098a0cbc1b245bd8b7a06e2367c0590b020d921a7c01100120d3a364c47f0e09106615d82c10831019603281128d7711cc3be46b185a20e0a15ec2bd058210ca354c19112151a8e29387d483b701640ed45bd8b7a16aa345c47d0dc9) (ReplayFast.packedGroup 6 0xa0c24a80f500be10e414e83d305c213f443b4283804a18cc060870d0506086c12a428381821c340c186bf0506066c37242838a0e14cc1a8425581821c340c188c50dca08063de8074805318cc060870d0306095c332869111061cb430686a70d9600a40ff81fb02a204a437286bf050625820fdc63301821c3424a80898436085c2604029830608e415682010336086c37284c1092a0542012c69111061cb401280890cf607ec441824b048e2504372802901e2193a0fdc691052e193c0b182b081131a443968883004a0a5c01387c30db600c435f806b011205f4101845912821b920bec2970516051607187448113009c14b87c30db600c435f806b06ea070c2548385052e02d4084864f01c60a2c4c54031892a0b8c48380888053140c27e8255092a009c13382690c1e00a40d4805f04fe10e41e9838f01960b841d486da8053068403084f70a020a5c01481fb08b208e4157828b098211cc21480310212044c07283b2804b1a4414b802709ae140427b82890cf60da40a8802500520512012c15109ee140414b81a902fa0714254802500d6079c030833a804b19ec27b825504fe032c1348109004a183a1b4c2550d220a5c01386e506d206a40e2827f0952032c15881eb021211f40cd896686d31b9427e85010d220a5c27a806b0252080c0418239091e23920a2c26702890a2614b83690512112c09484f58dca11f439544df853e046414544d78d220a5c3278163096b1dbc078824b05610e1e14a81c7070d12ce071808a895f10544198357082a20cc38684151066255c061866b082a20cc36a8619041706cc12b802704fe204409b879b12f2088404a84d68303099c105818080e7099c13480148007000c039410580060412078c00301e112b600187548067000c019428980060a22254c0030db10a2e001828a8143000c05040eb800603aa0fec00303f907e600181f8894f000c35242c380060b0a164c00305910c9600183248943000c3a7432780060c9a163c003058d0c6e001831a845f000c11741278006049a045c003011508b611681cc884f109c07382930f990e9e33783a70c7d11be1ee859f07ed11b612084c088bf116c1b6871a811312540448518885b068c08081c7008d027e216809e813310b4237402d813200b21f5c3eb00590dee1bd802c870f0e1c016445d896a00b2229c725005911463c6802c889f1a8c016407580ea00b21a9c35300590e66216839882eb05d4016444d8b7600b2144c28900590da61b4802c8897180c01643fd87fa00b2223c4df0059110e356802c888310b42ac4303860600b221fc741005910f6420802c8877219c0164413925200b2208c9250059102e491802c87f3247c01643a390d600b21d0c8bd00590b5e16b802c86a322a4016434b90ba00b2199c82100590cae3c3802c862b1e8c01643078f3e00b2178c757005907160e2802c85d710ec01641c1838200b216ac2eb00590a66254802c850b12b4016423b894200b2109c4af0059074e209802c838f071c01641cf8a3e00b20dbc5250059068e228802c82a31134016412988a600b2080c527005903fe225802c81f3113c01640f5885a17f2069c42d039d033e21681d2819b111c01640b3888200b2041c43f0059011e221802c808b10f40164043885a12ca020c4a7005900de208802c8037102c0164017885a0bc2006c42d08b9002e060819b0e19000e0068003001617841e681290006002c00685e1006e182c00d80ff075e1804006800b0006005c3078041052e17c41328613008e011403d861b031e09040ec88e70366123c41086168083006c07f83af0c02005c0b0800d0006002c30780450082010c08480b50e1a060c04181fb0472093430d821b0ffd020e00b80b50e1a063c2f8405b83b202540ee40378166005c07f838b0766000c005800d0bc2006c0b080f30c1e01042fd8605006e010c08482970be2068c0c7870d0792030c05d805b0c2622e41a4808311360fdc1a880d9103a15bc11d81d88107005c2fd8605006e0f641ea85730a62084a02dc507079e0cac057840d090a0c1a00dc01704ae040430580170a2200342e680ff0006002c307805b076e03043f280fb0e1a006c04183f707a6005c2fd860500860fec40c809706e613a43b4802d036e14fc13b84348107030438b860b001a000c00585d90a42011c02189050751016e00685cd00b603e407a80030016183c2fc814d029e052c080860b002e03fc2fd8605006e1c340c183b701061d2c0a885f1019e186c142861f04360332067c0450082116c12681fe8107005c00685cd019e09dc00b85110e1a040430580450bf6181401b8299050a187c04182a50c2e15d43cf80d28533005c13985f105321ec40ef42858ab60adc29e8239049a123c30d821b0981020e1798183002e020c2fd8605006e010c30f8919054a13d42bc85750b7e256c39b82e50be2184c21b8459082d09ae10d84c682a3005c2fd860503261ae202dc0170a2203fc13e827f076e0034001800b0c1e17340a7814d044a0bcc30280370b0e15ec2c685a5002e1fdc07e870d0696016a080c0ff07160ed207fc00d0202173404180470086054430583a101fe011c02183a5031b0dcc40c4151801a04041a185cc8263034443641018006002c020804302a2042c05a8111002e0034079860f0a22011c30280370262)))) (q (q (ReplayFast.packedGroup 6 0x75406c864102d20cec15b823907ce1954218870d018617ac32180d90a220e3c1e3880d027e118c24185350a0e19441f6815705a2061406b43e78676130423985350a0e11f432841cb84ae14441f381b30e2a14fc0e584e9085e0e421f3c2570bd6190c28883e70ca20dd434f84650a761ac426f453b835610142c2827a89bf14440ab80d688cb14b445f43e781b20f9a090c12105410f9e2838641071b0cec1c783c70e2604fa17ac3eb071909e613c82e7119216e429684d484f314ec277827908ca0b9c2c7841684eb091c25440d981b209d428882a507b20fac1ba838305ea0f9a218c07b100d059e0d0816687d70fac1fb438d8a4a0fda0e5c1cb04fd09e61ec84e904f20e420e5c38d039509d61ba80d907b2144444d84b104ea09dc13c81ca862f0ac4063807309bd09e6271842f119103661ec838b0a2209e414386fb0ec2151c3b880d909ca14bc296827b0722089c218831707e90fae04d83f4804b0a4419d83e1004a0a2c15943578522064e0e3802c817b064c05e870c823f09a414f811f011506262b682c10312097440f425584ae25e440b827e83fb00fc0fe82550a6a141c32586f084ab07f42398487118a1bc20fec69911c21bc40cd82550cda07f4126879306ad09561ae88e10de2066c1b48329063e13b4061825504a203c212ac6c706ba120c47086f107d618740ca897f041618ec12a868286af1a0c1ab863a8adf069c4c588dc8acf131410c84be81d714a440480ea8acb031c06285d880cf0f64033456385c203322afc2ed0089156616a846081e3120c29a83d109ee1a1c078406980d207fa2a2c47f09a914c6283835284b31ef4493420b84b2082a06bc25901ad0f9612c83e48a570964382404d84b20132293c25911e50b0612c82c08a4b096440e442b84b210aa28fc25911e9146612c856e85570964155451584b21642284c25910bd054e12c81528a030964452434584b20d1227ec259112913d612c872689af096443c44d584b2162a233c2590b8d113e12c8578889709642c6443584b2162220bc2590b85100e12c857487fb09643bb43f384b21c721f8c35f05f60c0402986b487df0d7c24a8909043213121d5c029048206a418a407d810a01f219ac013075505560aa807e847b125c11e84c486230c44187833500110fa612084c4878b14741e240678a26019a1f3c51d0e990f96097881c87c704bc29541358a2e04d2099c5170265081614b820482ab0a4c0aa416f88b605ba032c29700c905061d7814080070a4c00143e185220ad201fc561007d0ece1f983b2876f0fcc1db43b587e60ed21e8c3f307a10f7e1f9856686df0fcc1b7437187e60dc21e6c3f307e105761f983ee804b057401243cb87ca00921e3c3c7004905a60b48024875b0eb401243b1876200921b5c36b00490ee61f4802487430f9c012438f879600921b4c3cd00490d662b28024867f157c012433b8ac6009218cc33f11bd0b5e11d878e807f155c2af803e855b141c24582d685131584119c24d04650a0e0db82d5008d096612c88af004905be126816e84b30f34324425585260aca102c4a903861eb43a341fb88b6119a0b3c4590f4d01960b3806482df0a5c3fa4163803614120aac2b302b6049a0a0c2d50a29028614882b3034e0ad412380a0827300dc11d847081eb066c39940ed8346158412684830476134a018c4a9022100963488031018213b4012818f0cc9025e0768141056d009601880250cf60304386818307120b2c00586e5015e025c3274025804a07f43274031804a18cc0188665009308cc145815b01d100c601280310dd22384372804901ea183435386cb0c9e04e423984830912224420f841b106e135401082d1080602ec1dc87048273012427680c3079e0f2426a853509ee18cc0b182f30092183436582b50d0e0a4c078867b04a2082c1f540f5834a1afa024c19500f61b92018c18f004a00c437584b90091027e2838712812f0f3c2da40498c9e0f3c1e484d5013e0ff2018c0310c65009639680250d22220c0248633031e00c607a86330176030c34880310cf6009c30686a70d96090401481e1030a06a40d9856b0afa055436d80970ade225402c870702721514296852f0e0a11fc1ac84c6812f090402980970d7e131c183868a82ab1a9c306856d0b4615ac0d982410d9605540298097078a131426383df09261b220aac60d0d4e1b2c2b7889502aa0f8406c82048063193c013860d05261f843e1898b0ec61b6c11c822b011600a404681a9005a125401881ad0c1217241b240f5804e1834353870d04e219ec14987e10f861b6c12080290e5e078432781a9003a262c3b1802d04b208ac04584950062172c0468364809325fc01240298482260a012c69111061cb43328025005219ec34882910c66009c060804901f6052c0d382610562237422781e303da06a407a4049804e032c148826111a61d1422785290352125402f83190db500a633280250c66009c060869111061cb412b870d0052012407e87e501a203543ef816f054a07ec06080270fbe1c3430686cb04aa15041f185cf0b1a086c4a74255891e1b6c0db80c10e1a066c10d86e504aa054400d83a1008905be41d85430a8a09ec24c83e302de16f207ac49511c610d43728507082d00a633280250c66009c12b82730d22220c3968029035209fc06580d50db6) (q (ReplayFast.packedGroup 6 0xc5a072c0e501d501de1b4869702761bdc001868102c2036437082b10516092c12380e50a7201da09dc55b0091045e11382290e95042609d873e820b095c013879d014f06cc05387da800f001c3e1866281df19bc003865a81530f5c297850b077611bc0fb88710b3602a408b40df892a02da06ac62101aa193205bc1c301de016c05b83ad0a22041428d84e307a60e841dc85410dee1a640b4835901bd02de05b81b3021209040ef4109816e016c07780f3036614440eb843900a2131417c81090b020d920ebc241016d01461228050816f02dc02d81d50d2e0cec25781d70ddd069e3ad829e816f069c02d83ed04160da402d81b30a2202dc25e84388417016c1b48650834f016c19f81a70a6a141c1f686dc834f11cc24387110db9029e0ca80190415016e08284eb0e0206cc38c81370076144407780f3031e076402d82210896165c0d380d9072a029c4b841a78e0206cc0c781d90442016c38c813700760aaa08ac47308d903be077810509d2206205bc507067e121c22a836b09a20e3c1e384d9099213e405b40ef87da18d40d9862701de027c2b080290c7103be2878620813b100428b89010dfa0272048c35f0fd2091404884c6814b189c0128623031e09bc31c8623027a045412085070c4e009c2f38629005206a413081a7051e03bc05288e7098a13043168473060e1dac02e863a814b09bc31c8627091e029431d8495005e0e74199409387f614940498852852320fc26283fb048a149208ac62704de18e43118635022a18ec2ad875104f3123c0edc24111c9045609e826f0c72069c08a86350c4609cc31483bb09ae15f42d386a9037e0904425847d06c6130420f889109320b4c0dd81da84eb030c459426f8c4e04f42b086210a1e0f3c1e4833701e1035e12b869f004e21cc1a4877d0836101406b413d86d2188202fc0f90879017624a835f06c60d6c0f7813d00be151c2a081b109c6139429685270866135402e88d8827b12541af836306b60f641ee8515080e2164440834681230ba435a85b900a6024426a413387ba0a9c45b813307c604f2135c037036e120c23480cd0ab2020a0ebc75d090a075a07ec0d501f9097e29a84f1081508de009800900220b12118c1d30591033e3af80ce840b0e3c1b4813e82db20fc25f405d87b6017204dc09b02d907e61ec88c903de151c27384e504f20e420fbc95f07d610d2050c517054e13f428c891481331b843e786bc80e3100416782d10855009601282910006098405087e1034e026446e807111a907be1eb88ea83db0e0c1bc83770a5507ae11486768147028c1b741e78cea078e001865e83bb090c3bd41d181121c320e5c0d90c61027624a82e50b7e163c0e5876d098202741ad844f054e147a0e5c47708fe22044758416838706cc01441bf84821cf204cc2910132098425a419384de05f64b8826a82f30f541e241778a0605fc14e416f806e14d44b2848c82c713dc1e0415d892a144441d84e705de09f4330854681a3053415380d0828f0f0c0a3815c820715ac081415f91aa0a82092c71111221f6c24f86090ba9044e24788b0821317940ef40d181a204cc1ee813c803f1cec08440198032007c0ee411184be200a082c5110999040e27e850081bf049c15b40c9895211240e840c582d20ad204cc7e104c20abc0fc82310add0246198832f0601020601f853480df026414e4065852a064a021c129039500c61eb852f1262257c1f5846f0a4900be2838162801b0dd41ec83a2800f01bc34780038006001c0f782950122040c1584007852a044400380e70e89001e00181050062037c003800d016a00bc2e2400d800e041401880df052a000c0898161001a06842f0400d820a0a54089816102fa00c4065811106ae000c0c1800d02de12b40af864c801b0414032829502260584001803101be001c019817d06ae005c08881450516080c006830b06e20c7409281a6800f05f40828357002e044414a81450516080c001800702ee05e40cf808108b603240628065128a08dc021831f05be0dc418540c982220a540a2828b0006041406440818006067c0bb817d020a00c40658111052a0514145820306ae14340c1800d095a06fc26581c3022602d40f188010102254a0f1c6dd0ff21af20e1c237095106fe0888295028a0a2c1018003033e0d5c0aa800c82bf06fc033815e837f0204363417d852a04440a2828b000604140b48113019300c406f898b019104160828111052a05140754111852a000c0e184a903c60ac2018c2950e8e00c2048c003052a079c3a24003800602441f0410d87b2017a048c2750409000e0018091038612a414a810d022207ac158410d8122070c254829501c603ae14582b0818b12a414a806509660432048c29502fa0814158401587b200d2001c33b04c20a5400183f3049603ac1d94003852a000c12681fa80070d5c001801700d60414130829507e608e41458247049605f407181f7035206fc0f68109016a005437086e3092a1ef4048401581c60d5c14a83e7077a0f6429c80c500be00521f9c105052a0ac21f3c5650cad0ef61ec805f0ca90bde1de815c83af0e3c1e3889c8397074c0e0828281f7055c31080d50e0e0a9c152825701aa14441ba87b50182200438680fd01f6008c0eb82f701260fca0abc1570c7a036432080e982d20cec07441578396) (ReplayFast.packedGroup 6 0x72625580508377128c0284041808201420d8c55d00a106b62ab8050834f156c0284193839e01420c8c52100a1054e291805081ab03540a941338a2e04ca078c0f10121013e28e804e80bb144c02e416f89e605ba064c2930191031614980c482ff01dc257417d849e1cd20a2c293028904e6241813881b7121406d403b807600f438485f282f321c413887c10a9a105a0bbc491092e20fa0b9c32d065e107a051c0a309a1055e1b6872282971b4c23841418792003a09fc19112ad04ee11c891a825b1224004801300220b1416484b910a211cc21685d30322049641c87b2820f0b34295405b8266016c083853f1021041e45582f512be126c27181eb0a8d03ee120869681ef04b413e40eb81b2198a05fc4470cf1010e1d7806b08b610440db82d50086041c1884095804e04241f188fa80a30c8c028863b012a07b437b82570c3a02fc1388131031605f410d819906c601c41a240bf80a213ea050c18703561c3407b870880b3175c201849f1025014600780eb0de2028400783cf017e19b40fe86f70482063c07980950d6e1874396870d018602ec0ec83c9035606cc0d7895103c215b42b584630bae15f424f805111ce0162075c00f017e19b404a83c9031e07f437b847d048218741e7895108c607640d7812508d9039616d8446817f02fc34c872d009103761d78043836e010a05fc0bf0596003c34c829702c20f3c1c4880d016a1b8c25280e5105e0b7205fc00f0d3202fc378816106ba121420682970a0e02bc21081f1056102fe0ea81ed02d202fc04386c6817f025412b81d503da05a434f84150d6e1874179819b039211f4461827110e6106c16582d10176101422380e10dc5025604a866d0d06009434c40a1813e0d7204ac00f03aa1a0c013861d0d3207f437b80950526058401481a913161f0c3f08745005a0ad4371822b019606b40d8872d06ea0e4c129838507b602343048434812b25fc31d409186d2003a03cc47d03221d2411188b9112201e40dd408f921a07e2038c1170982087c110874a80af051c14f4043825201ac02181410941003e038800f0c7e0404130864106ae1f8402b86550ac205540bf8621005e082a02bc00f0c7e01c432083570c7a0984080804d0c42015c0c6802e80af003c31f8071020219041ab863d009a1884060865108fa224a026c29312de00a2007c071017e003c32a809101f6195c320856101d619340bb80570a22190c2f582570fb61a7c0ca80c10176188409d82a5054e025438480a1035615b42d788b9047e08243f6804d011e191c10e82d502820ebc239839f0c56069a04ac19504ee03744bc81d90b2e0254225413b8e961c1c0d581af0ada15c42eb859701ba22e4084849d0a96138c297870f090214aa07dc071017e003c1fc865481d701c405f800f0caa03ec1fc8656817f073c0db865701f61932007c05701221f6c0608621017e19340ab800f0cad03860bc852a817f015c048819503aa09cc03880eb017e0694070864709fe140c16a829d0da609e406640eb80ae02443ed80c10c4206541c0841503aa01c40bb80e101d61c0c32340eb875a05dc16a814105e20e7c06583cb0c561c240d481f70a6a09ac10240e18fb60304310819504ae144403885eb034a191c16a83af05e20e7c06583d30e1209f41fb83eb035e0f9205fc33b0c81024632880bf00ae075413980710cae03ec326844d0a0e02441a986548123194405f805703aa09cc038865701f6193422686470a0e190c2f58641071a04d428880a902661f3c06a82450122124c47340d58d6a1d9c29240bf80e2073c007c6410ab6003a02bc63d00e2190c2f5864104ae02fc14480490276195419d865701b2193402b82710186035432881a501d6191c165844681ab06dc06a81a1033e1784134837d005d03560a88507003606dc32a807506f60b2c242843b05c20b544aa864680af01c40db863d051204ec07986430bd6060c0cc818b0336194400d850702a201d41bd82cb090a1a3421d856905c20b542bd80570c8d02fe12b8621018209c431e80bf0336194205fc18300e2080204ec1b502e501c6320809d0c7a01c42838415017e14d404f8965113204fc01483c10366098431f40bf813a18f428686430bd600fc2ad833b0caa195c24a805d07d1027603880250c7e02742ad833b0cae02fc07d86470c9a038429980d481c3095c0c1819f03421ecc38685e10c4202d4070829700d60ebc08740d588b20c6421283d1094e0f0205fc07100f6195424a825706be131411c87cf02960ac414b862103261eca04ec0250c7e095c038807b0caa012431080d501121eca038c65100e219542b0809d0092009431081d703361eca04ec0710caa1584328863d088a255c27680c10c4204140aa863e80e31944354865100e2156c32b833b0c8617ac31e80250c7e036404e847d0f9101c6328850d044e18f402480250c4218fc06a8843036a066c20086430bd6107405f80711031035624784950cae14f42a9864d01aa1c2a113c6a90ca1082e222883483ef13dc14f41ed83fa195a0efc1630a69075e12b83a6819f033c101416b8bce17cc2fb80030bdd05a603b866a81d721cc20f841d08f610140f640bf85a602fc3e040778caa1a5c03b8639004a1a0412b80c104e2060c0cd86ef079e0f241c4816b113901de03b82970d2d01de03b869702c2))) (q (q (ReplayFast.packedGroup 6 0x214325865e80c300544a0801f02c2005403080410526020a030c01f01a6058407981b101ba054c149806081bb0bcc01bc01f074e00540cd81b10efa11cc08281fd028214d401b85d280c30ae4093824900c1034e00a81d501a625040b440d3802a007c0358297000609340d8845b03f6033c0c181c90d76134a042c161052e020e0d382b4802f0c4c00b830c803f007c00a8627033620d200fc0150336007c34285f70122021434b847d10961a24035894101ea21cc20d819302520b2c16882d307fe1014223868f01a619bc14a81c70406044c04140d38e1a02ec0704085802a06b404281ad03361df4239853502e200de278803680af19bc0a9826100ae01ba063c2d3033a1cc205bc8b707b61dca053c2d1118501e612b80710a4a04bc07b401f8cb600542bf801e80bf054c052404182fe1a0201bc1bb03d5007e04880150e86189c00f815304c20a7c01b86a9073221f40738146806f09cc03c869710fa0104076401f917209d40d2866f014e095c3ed80bb07020e0c168803708e6007a01bc8b90d121a142fb870f112202e41ff80e10d2e1a3c09c805e803f05c433786890d0a17dc00f8037039e11c4347820701c206ac4c2406d8a6a2594234848c80c3038c0a280d304c62222022c193039e07aa011c1b50a55007e01b82d502410056349801f0cfa0094022833b034e158400f867d002a18d44038834802b1bbc00182930cce00a40d487c3005a1d1436e80cb0029007e0a080450676007c060870d0ac21bbc0fe83890c5e1b342318022808f11ac234843c803f18d40228561034e0cec03680470282007a023c0d90dba1bbc05a80c70e1a085c10d84c101fa125406e401f808e18d40228561034e0cec06c806d052e058436e81fd02661b341bf8635052e058437786110d820d7c1f7892f0f9e159c01b848f022e14fc2388525003e0834107808d00c2047c2ef406d8dde1aac3088667100e00a40d5870d0152030c05d80b9009315dc23b847f08cd011e299804580da052c085809101b21b74024863501a201b405b80c110e21c3410b80f108e61aac30884b90e5203f40b782d5036e04a40238045038a11a40f8410b80da042c0a5c0250cf9042e05b810b097203c2085c0490c6a030405b84730dde0d0c36e81910e1a07ac10b886081fb1bbc3ff86c080930124036c807106a201c33380b708e61aac308863502c201fc33e809100da02ec06180b901e3050439040b98482263a027c0c104ae013c02a80fc816f024405c80b709da012440340b78172012405c8161016a03c4377853509e213cc0a58667009a199c37780f308c61aac308867d0216123c05b81cf026a02a40998290821719f433386ef004e11c4369814f019a020c170846106060b54182810b0db9053e06f81ea81e302e4079853509e2009c25c809702aa19f40eb82330cce02dc247805b03d502e60a5846306520c7c35586110c6a0a040a786ef106a201c0c58199017221c41c4852b01e20b340be86c0829f18d4140814b08c6024441a80b90712008e01188710d561844403818b042e086c012852b0cfa0d6c44286f9098604240a781170689052e0ef81f68273123c05b8040825b06ac2954111853e046404540f982ca022a051c11101461a3c07c8091007e0b5c1aa88ca82231044051c23b063e1a4c3448091090600fc05181a304ca196a00cc1b30222006409682e5086e13ac20488da825b16e42df88cd0b320e52090c193039e052c066407980f2076a085c9430215039607280dc823709a408d829e81db054c0f540b382a607b204bc561000a0216020819303d501b6403870c80230ca40428211024100160a080ed01f215840598097000a04b409c801106ce12241a6815704120a6419c830d00da05540e6853509e613c4023413989061f14228412d81da03e42b0812d05d60d3411b848302ae03c2096c0b3012e03b407c8561031207f400840b381da158407c80b3025a0624083412d81f205ec1758139069a004a059c1d301da03e42b0812d016601140bd84f102722594009412d8476041e0fe8012812f03b42b080f9012e04b40ac81070313120c12f41598ac205641b6836701e200220acc0f90122158416b800909120b6410484d909a208b41758155076a0c22096c0ed0822041e0fe8008812f03b42b080f9058e0c9c11882c505860c6c08381b700be0a0c14c812d039a117c12680dd0116025c1d48143056d04b614c80f90ac205542168341025a055c036808b061a056426782b6820f03b407c80910ac2138406c886902aa10b41da8309061e0db403640ed8282158429880910972081423180ed0272081c08386c10bfe1a6c32f8027032a20d4276862d04ea02ec1c080310706055416883a70312105a083c531040a03b423188ad0c961844333862f041613b41c488710046061c083420b8ac20c7c140816101e2094415b420983461eba102c20503fa0d3a102c5310c9607de0fe86cc802f0ebc00b406f80de01420a3c14703d905261d2814903ed02c628280b1053d029e2fb80a70cdd080617082d50dfe1a3a095c1c903d5003e095800e82b3056400740c7818e003a0b2c165001d05860b0800e83fb0f3c007411d823a003a08cc119001d046e08d800e83f314dc1ef41f78a6e0f320f8c537096d01462aa805083db154402841eb8a9e01420e7c28500a1) (ReplayFast.packedGroup 6 0x14c198890c802b0d7c0db80230036011c16583aa801f03cc041850b012e008c00d80d9001e03ac23a82870dc204d40548133002a1af404c83f101aa0b2c02982451142011a00ac475004603d406e818302821384231883f0125003e07980830a16008c0db81030076003c456862f026600c400a8135031e00a4120870d035614240618048802b04cc0fe81410076006c32f85d306be1f3c2b3848f022e036c29286d30ac6026a007c1b701b203cc28580970046006c35981690d8a18bc099818f02c200c40a081fd0e1a227405a80c308c60154023800f059a14ac20b85950029003e0fe8141113a118c359801b07060dcc272802f00e600ac007811900810156231801b05960cf41c1800f06e6139408c802f00830a6c238848f0426150c2a0808b054a0c8404686b4800f020c04b8023000e189434080c100821f4c33c40418cb203f425d8674800f020c285809701b2001c075805508ea1b8405e81350142030406888570689001e041850b012e008c00d81b701fa0edc01d82bf04ae05040fe862f000e0b2c0238183066a1ecc38684630c5a18e4311803101860b340968028800f18bc1c1838900820dcc06080070c5a0b844aa408381e2008c07180e90036020c08d82c28207039407e40ff8036034c01640fd836e006c06982d502ea0372075c0eb0cb101560e58624806f00dc03b404182d21a04362863900aa0d8402040018a620002072c0e50001036e06d800080f701ec000402f805e000204fc09f000103e612c800081ef059c00040f5855a0002078c151000103be22980008037006c00040e988260002071c32b0001038622e800081bb0d4400040d7887e0002069c0ff0001031e183800080eb01d400040c5924e000205fc5dd000102be0578000814f1e1400040a391c2000204ec88b0001021e1a5800081071fec000407d890a0002036c19f000101860d0800080bf122c000404b88460002023c4290001010e2078000807b1034000403788ae0002012c4870001008e283800080431164000401f804a197a00ec0250cc500560d5825d0729003612d80bb04e1001e1df8149073d001631180390a16036406886b5000a012c17f4005886a100c2b585a903721f9a000c001002a021c0024001800e001400a847d033600041208125037e05cc3f680f512420074367400b80fa0ae2000c007000200540cd800508fa049409e800b03ce1a22005c015000a11f40cd8125027a0034005801f0676031200fc0150336001423e801f024a189a00fc65b0252007c28580ef070e0ec403581e905c2250c221400d802a066c002847d0cde196407481250279002e00a819b12160012000c015000a066c23e801f0a16106c202870d01ea0084038841904ae1e744a080c10176035c00085710b56165c0dc8394800f001c00a8005003e1aa4120847d08da126448787ed1122106407a803d003a224c00680bb12c5001e005800d000e197c0128674800f00340058015000a11f40cd877d0832106c43984eb000e008c08087b30149008e2f980430c49001e00a8005033611f400f80f5059610643be80f302d602a426b85b905ce12c400380bf0cb1003600a800508fa007c01182730336095c386803b0d3e02ec05480368017007c002801508fa1a142fb86890016196c120802304ea02a4303886f112202ec295400b802a001423e819b0efa04a4005866f0202071c002801f002a11f43d2841b07fe0034141868e80170054002847d003e066c3be80d900161a3c22382cb01e900b621e8047050608d40f840238902029a002c023012200540cd88b9005a001430c86b30c72010e060854900bd01062858257014202f4081402d808200540cd804302c2001403083a7052600b417e82b080c31acc30c80f3002a007c28588b90336036438686e1016a069413a80bb07020184362400580860104002801e80c300c41c183af05a204b412a40438082007c03086968083005400f850b1172066c20087110e6216b424082bb00da191402083a70086017c31c404380860052036c0f3002a066c00f87310576142c3888481080216b445c81970c0e00c4317852b042a09b41464023804605a400f8005003e018605181708017005400586268047024400a802302d2066c3228041074e010e0cd877d08e6010a02fc0c102f1010e2b088350f8a0292020c257002a066c3d98040804702440118169003e001432d804300ca19ba021c0150336007c06c868f00860694344402382d2008c02283a7012203cc020404582c20a4c2b082b4808300540cd801f0a161cc415d80c7080216b43be84790902095c38680bb042a00c404e852a8047007c048865b0d0a17dc00a80f303361df424084790ea6255c165868908b601ac00b83550046232c0774023802a007c28580c70802095c38680bb070213bc1fa80310046136a01bc8390836137445582c0803f007c01b8193034e025c0f58041008a01b43fe8163020d010601b801f012e069c0c981eb053a13dc036403780c200542bf801512820754020805f006e18e2030c01f002a01040cd8835128205a40cd81a70c460934030877d09e21c7a03fc1eb03da0ad41598143045d01860d8812b056e07b40a180f8808300544a08061003e069c00a8161010601fc0204083803e07540d380f3002a055401bc13f006d018600a801f00c2)) (q (ReplayFast.packedGroup 6 0xb8c4a1400d80060644006868906be159c1fa848f07a60142006c03d0042029c025806d023600ca005c003097200b2004c003005500160018023000a1a5a003c0910006189c00580070006000425c85f70d0a030443880090cde054c130806f07a60fd41fb8011029a05da004c001018221c4004870d0262085c394400b8006189c001800b12fe196a005c03700061a5c060802502e200f407c4007800e003c00080030d2e008c24a865b022a14d40fc8090800f000c000800f00ee12540088626800b009404040038122002c003801302a6069c0f680ed07a6123c006829300060d7c47d813b0989000e0018005009a197a009c00b000e00c4006c0070025002e00c80078002144c0028007092a0af400580150bfe003401781e2802b0004289849503de0d7c4848039098a08f423f84770486147c27a8859025e23ea006c0010a2612540f782bd000a17fc33a81d10176030c0fe814102660d3c231800d06b620fc1fe86fc801b000424a856680170004003800500160fbc002862d12fe007a005c001092a0fbc316867501820742003c007001601140008293000a1b1403387c30dc1002e00080f30a2600541d381d70ac2016c0b440078002001c00a801b0ac2002c0b48639004e03043d4852901960e62005c0050d8a158400a40058122001400b80030526007425c800d034e03b4059800b05ee0a4c07380c9046a1d12005c15b0015003600e8005002e000414980030a1a0584006828708ea00bc33183d9021a02b401a401d800a005c00c80010526000c0228161001a1b841ec889b01961f842208744802f001400b801d006300040d38023010a027c4b2814110d2070c2e9401d802e00660d380158046005429a40178002006424a850d002e00ec15e802f03fa050400e402f80021254017401d80021434317849503de0af401d80f305e603ac32c85d3075e04cc0e8846302ba030c152816d05ea11fc440801c802f000414b806b004205843b780cf0472006424a850d05e60af40f784c1098a11dc23f835509aa005c2dc82cb00760e24406868d01860b9400ec3fd0865006607980010a1a0bcc1d3807b01b205a43598619031e0064386400581220014009c1a70046259429a809f028202741a080c10fa60044270848f032207aa002c013000a0004139807b0a26009c24a828703de00741ec810d072e1dfc4648035044a04dc154852d02da15142d8401d8c6225fc00e40278dc20d0c31c4013800a14a40528013004d00be02e83e8804f001429480a500f625fc0b4401b80f601da002c00700021254002801b0c46037c312401b818225fc0e88658800b000401d8513092a07bc15e80230026189400281fd02660d04231807d014e0b2c1c184e90ace1bf441f401380021254008c0891069001e03d81690c721a043598619000d003629480e7075e109c44440058246001403680610649001608e8123065200840028011064a0a2c031815f03fd001608e83290042010c0c082670222092c03488d5054500060488005001a01940098001004e1a5c01181010036196c344818f01f60d7c0ec81a904c2239c263802f091e11cc066853505da0e6c0fc80508027004c0024027800a00340118101003609843e180b08027034c011810100360984058829d087a06f4063400d800a0404052810104c206340174005800a0242004c21b0e19001600480050bee1a1433780130cb6003c34b80270d120d7c0c780fb0052159c386800d030a131c0d780c3007d009e32d800f0d2e17dc342866f05e60104347804f031e03ec014870d001a06140d780c30ada0f1405c810908ee0162009c0230bee19bc0138193003603c400980010d121a5c1af80870432159c018848f0abd004e01381930046006c07b80f10cde004c31380e50d1e203416580c500fa05c2009c20101ae070408d85ec801300140c98009034e008c04f89650a6a050423981eb013a174c247846c8013008c00d80f101c2011c05f807d01e2038400981410011011e011801b01ee004e0d380f101c2064c04f814100fe046c11b801301ae0b0c0f280748083034c011801b087a03f42478114807f11dc2ed403184ae01c40ee84bf091e03bc0d4827b04fe04dc1554005800a003c016c1f90057027c0b8400f807e028a003c2570a16030406880bd0e1a215c0c38345054a1402002c00700be01f4002802b01e611cc28580970036003c01d80150082034c016828701d6063c006803080830364239850b03ba01c403c89310df201041af8095097e1ad448682bb05f5010632f869b022a063c0148493001a1c340d580c30a5500560a0809c801f036403e805f08e600ec00a809700ee03cc007835f012a0774038852507f5003e072800e800b001c03e805f000a00ae0a08868800b001c03e805f01b2001400ac14109c100160038473012e03fc00a803b057e095c01581dd00e200140c7800d0f6600c638680c30171001612b82bf0c46197c3d9835f03160012015c63902d2063c3d94015812e001c07f80d900fa017c239807700760afc007835f012a02a403881dd097e1ad4481890c801f05041a740078a16025c0418007001e17cc33886590d0202a400a867907b2221405580b707d6023a00ac0970d0217cc33880a90046006c0db81030cea0d7c00a8183125e0f7401482410352078426384c5062a) (ReplayFast.packedGroup 2 0x910012001400180010cb612e4003838b001600a40d98056800f000400180070cb61a3c014800b035206cc0c8866f04c21b5a004c091000a000c003800100461434005800902e214cc01e800d0d1e1f4c40680b5059602bc05380c503ea07cc34483b3021e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477449 : (runProg 6 (evenMask 217) (s2477449,get4 s2477449 0) p2477449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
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
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u30 (R u26 (R u22 Z1511 22) 26) 30)
  have u14 := (R u30 (R u26 (R u22 Z1517 22) 26) 30)
  have u62 := (R u30 (R u26 (R u22 Z1518 22) 26) 30)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2477449 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1020,(R u57 Z2490 57),Z3916⟩,⟨(R u71 Z322 71),(R (R Z1366 u28 28) u155 155),(R u22 Z2772 22),Z4046⟩,⟨Z575,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2943 121),Z575⟩,⟨Z859,(R u42 Z2126 42),Z3359,Z859⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1137 7),Z2588,(R Z3939 u14 14)⟩,⟨(R u71 Z368 71),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2833,Z4084⟩,⟨(R u93 Z641 93),(R u101 Z1895 101),(R u121 Z3037 121),(R u93 Z641 93)⟩,⟨Z906,Z2218,Z3470,Z906⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u22 Z1195 22),Z2643,(R (R Z3965 u14 14) u32 32)⟩,⟨(R u42 (R u26 Z456 26) 42),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4108⟩,⟨(R u71 Z736 71),(R u110 (R u101 Z1940 101) 110),(R (R Z3232 u64 64) u191 191),(R u71 Z736 71)⟩,⟨Z947,(R u110 (R u101 Z2311 101) 110),Z3663,Z947⟩⟩,⟨⟨Z181,(R u121 (R u93 Z1274 93) 121),(R Z2699 u124 124),Z3989⟩,⟨Z523,Z1765,(R u57 Z2922 57),Z4143⟩,⟨Z796,Z2029,(R u126 Z3305 126),Z796⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2401,Z3866,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1049 u5 5) u29 29),(R u57 Z2503 57),Z3923⟩,⟨(R u71 Z332 71),(R Z1390 u95 95),(R u126 Z2793 126),(R Z4067 u32 32)⟩,⟨Z593,Z1865,Z2999,Z593⟩,⟨Z868,(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),Z3384,Z868⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1149 7),Z2592,Z3946⟩,⟨(R u1 Z392 1),(R (R Z1574 u29 29) u32 32),Z2839,Z4090⟩,⟨(R u110 Z687 110),(R u101 Z1901 101),(R u121 Z3041 121),(R u110 Z687 110)⟩,⟨Z917,Z2222,Z3501,Z917⟩⟩,⟨⟨Z141,Z1217,Z2674,(R Z3969 u14 14)⟩,⟨(R (R Z491 u90 90) u106 106),(R u101 (R u65 Z1704 65) 101),Z2889,Z4117⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1973 7) 37),(R (R Z3236 u64 64) u191 191),(R u71 Z749 71)⟩,⟨Z958,(R u126 (R u110 Z2365 110) 126),Z3690,Z958⟩⟩,⟨⟨Z186,(R u121 (R u93 Z1280 93) 121),(R u101 Z2729 101),Z3994⟩,⟨Z535,Z1791,(R u57 Z2926 57),Z4149⟩,⟨Z803,Z2050,Z3317,Z803⟩,⟨Z1001,Z2415,Z3896,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1072 u69 69) u86 86),(R u121 Z2525 121),Z3927⟩,⟨(R u7 Z338 7),Z1425,Z2807,(R Z4072 u32 32)⟩,⟨Z597,Z1869,(R u60 (R u57 Z3003 57) 60),Z597⟩,⟨(R u22 Z877 22),(R (R Z2191 u44 44) u171 171),Z3390,(R u22 Z877 22)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1167 71),Z2613,Z3952⟩,⟨(R u65 Z431 65),(R (R Z1653 u94 94) u95 95),Z2850,Z4094⟩,⟨(R u7 Z714 7),(R u37 Z1911 37),(R (R Z3129 u29 29) u62 62),(R u7 Z714 7)⟩,⟨Z924,Z2267,Z3608,Z924⟩⟩,⟨⟨Z159,Z1228,Z2680,(R Z3974 u14 14)⟩,⟨Z499,(R u42 Z1729 42),Z2906,Z4122⟩,⟨(R (R Z779 u14 14) u32 32),(R u101 (R u71 Z1999 71) 101),(R (R Z3260 u95 95) u125 125),(R (R Z779 u14 14) u32 32)⟩,⟨Z967,(R u110 (R Z2377 u106 106) 110),Z3755,Z967⟩⟩,⟨⟨Z247,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2748 u125 125),Z4036⟩,⟨Z545,Z1817,(R u121 Z2930 121),Z4157⟩,⟨(R u1 Z827 1),Z2061,Z3323,(R u1 Z827 1)⟩,⟨Z1009,Z2432,Z3900,Z1009⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u30 (R u22 Z1091 22) 30),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3931⟩,⟨(R u7 Z342 7),(R (R Z1444 u90 90) u124 124),Z2815,(R Z4078 u32 32)⟩,⟨(R u93 Z628 93),(R u101 Z1889 101),(R u57 Z3013 57),(R u93 Z628 93)⟩,⟨(R u26 (R u22 Z881 22) 26),Z2198,Z3430,(R u26 (R u22 Z881 22) 26)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1182,(R (R Z2619 u52 52) u179 179),Z3956⟩,⟨(R u42 Z444 42),(R Z1657 u95 95),Z2859,Z4102⟩,⟨(R u7 Z723 7),(R u110 (R u101 Z1936 101) 110),Z3225,(R u7 Z723 7)⟩,⟨Z940,Z2276,Z3644,Z940⟩⟩,⟨⟨Z163,(R u57 (R u26 Z1244 26) 57),Z2689,Z3982⟩,⟨Z512,Z1751,Z2911,Z4131⟩,⟨Z787,Z2023,(R u126 Z3293 126),Z787⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2388,Z3823,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1362 u28 28) u155 155),(R u22 Z2760 22),Z4042⟩,⟨Z551,Z1825,(R u121 Z2936 121),Z551⟩,⟨(R u65 Z845 65),(R u57 (R u42 Z2074 42) 57),Z3328,(R u65 Z845 65)⟩,⟨Z1015,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3910 u32 32),Z1015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1021,(R u57 Z2493 57),Z3918⟩,⟨(R u71 Z327 71),Z1381,(R u126 Z2781 126),Z4049⟩,⟨Z577,Z1852,(R u121 Z2944 121),Z577⟩,⟨Z864,(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z3372,Z864⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1139 7),Z2589,Z3940⟩,⟨(R u71 Z370 71),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2834,Z4087⟩,⟨(R u93 Z644 93),(R u101 Z1896 101),(R u121 Z3038 121),(R u93 Z644 93)⟩,⟨(R (R Z911 u86 86) u90 90),Z2219,Z3471,(R (R Z911 u86 86) u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u22 Z1198 22),Z2644,(R Z3966 u14 14)⟩,⟨(R u42 (R u26 Z460 26) 42),(R u101 (R u65 Z1692 65) 101),(R (R Z2883 u64 64) u184 184),Z4109⟩,⟨(R u71 Z740 71),Z1958,(R (R Z3233 u64 64) u191 191),(R u71 Z740 71)⟩,⟨Z948,(R u101 Z2317 101),Z3665,Z948⟩⟩,⟨⟨Z183,(R u121 Z1276 121),Z2700,Z3991⟩,⟨Z525,Z1773,(R u57 Z2923 57),Z4146⟩,⟨Z797,Z2031,(R u126 Z3306 126),Z797⟩,⟨Z997,Z2404,Z3868,Z997⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1060 93),(R u121 Z2516 121),Z3924⟩,⟨(R u71 (R Z333 u69 69) 71),Z1391,(R u126 Z2796 126),(R Z4068 u32 32)⟩,⟨Z594,Z1866,(R u60 (R u57 Z3000 57) 60),Z594⟩,⟨(R u26 (R u22 Z869 22) 26),Z2170,Z3385,(R u26 (R u22 Z869 22) 26)⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1158 71),Z2593,Z3947⟩,⟨(R Z410 u137 137),(R (R Z1577 u29 29) u32 32),Z2841,Z4091⟩,⟨(R Z699 u94 94),(R u101 (R Z1904 u69 69) 101),(R Z3050 u124 124),(R Z699 u94 94)⟩,⟨Z919,Z2254,Z3505,Z919⟩⟩,⟨⟨Z156,Z1225,Z2676,(R Z3970 u14 14)⟩,⟨Z493,Z1712,Z2890,Z4118⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),(R Z3237 u191 191),Z758⟩,⟨Z961,(R u126 (R u110 Z2369 110) 126),Z3691,Z961⟩⟩,⟨⟨Z187,(R u30 (R u26 Z1293 26) 30),(R u101 Z2732 101),Z3995⟩,⟨Z538,Z1799,(R u57 Z2927 57),Z4152⟩,⟨Z806,Z2054,Z3319,Z806⟩,⟨Z1002,Z2420,(R Z3897 u14 14),Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u30 (R u22 Z1078 22) 30),(R u121 Z2529 121),Z3928⟩,⟨(R u7 Z339 7),Z1426,Z2808,(R Z4073 u32 32)⟩,⟨Z598,Z1870,(R u57 Z3010 57),Z598⟩,⟨(R u26 Z878 26),(R (R Z2193 u44 44) u171 171),Z3424,(R u26 Z878 26)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1171 71),(R (R Z2615 u52 52) u179 179),Z3953⟩,⟨Z436,(R (R Z1654 u94 94) u95 95),Z2853,Z4095⟩,⟨(R u7 Z716 7),(R u37 Z1912 37),(R u126 (R u110 Z3198 110) 126),(R u7 Z716 7)⟩,⟨Z926,(R (R Z2270 u106 106) u124 124),Z3610,Z926⟩⟩,⟨⟨Z160,(R Z1231 u86 86),Z2683,(R Z3975 u14 14)⟩,⟨Z500,(R u42 Z1732 42),Z2907,Z4123⟩,⟨(R (R Z782 u14 14) u32 32),(R u101 (R u71 Z2000 71) 101),(R (R Z3261 u95 95) u125 125),(R (R Z782 u14 14) u32 32)⟩,⟨Z969,Z2382,Z3756,Z969⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1341,Z2753,Z4037⟩,⟨Z546,Z1818,(R u121 Z2932 121),Z4158⟩,⟨(R Z833 u145 145),Z2064,Z3324,(R Z833 u145 145)⟩,⟨Z1011,Z2435,Z3905,Z1011⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u30 (R u22 Z1094 22) 30),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3932⟩,⟨(R u7 Z343 7),(R u93 Z1490 93),Z2824,Z4079⟩,⟨(R u93 Z631 93),(R u101 Z1890 101),(R u57 Z3014 57),(R u93 Z631 93)⟩,⟨(R u26 (R u22 Z882 22) 26),Z2207,Z3443,(R u26 (R u22 Z882 22) 26)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u22 Z1183 22),Z2639,Z3959⟩,⟨(R u42 (R u26 Z450 26) 42),(R u37 (R u1 Z1666 1) 37),Z2869,Z4104⟩,⟨(R u7 Z725 7),(R u101 Z1937 101),Z3226,(R u7 Z725 7)⟩,⟨Z943,(R (R Z2299 u46 46) u173 173),Z3645,Z943⟩⟩,⟨⟨Z164,(R u57 (R u26 Z1245 26) 57),Z2692,(R Z3984 u32 32)⟩,⟨Z514,Z1754,(R u57 Z2919 57),Z4140⟩,⟨Z790,Z2025,(R u126 Z3294 126),Z790⟩,⟨(R (R Z993 u52 52) u148 148),Z2389,Z3824,(R (R Z993 u52 52) u148 148)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1363 u28 28) u155 155),Z2765,Z4043⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2937 121),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z849 65),(R u121 Z2102 121),Z3351,(R u65 Z849 65)⟩,⟨Z1017,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3913,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1022,(R u57 Z2497 57),Z3919⟩,⟨(R u71 Z330 71),(R Z1388 u95 95),(R u126 Z2784 126),(R Z4065 u32 32)⟩,⟨Z579,Z1854,(R (R u121 Z2945 121) u125 125),Z579⟩,⟨(R u22 Z865 22),(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),Z3375,(R u22 Z865 22)⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1146 7),Z2590,Z3943⟩,⟨Z386,Z1571,Z2836,Z4088⟩,⟨(R Z647 u69 69),(R u101 Z1898 101),(R u121 Z3039 121),(R Z647 u69 69)⟩,⟨(R (R Z912 u86 86) u90 90),Z2220,Z3472,(R (R Z912 u86 86) u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1201,Z2645,(R Z3967 u14 14)⟩,⟨Z467,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4110⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1962 7) 37),(R (R Z3234 u64 64) u191 191),(R u71 Z742 71)⟩,⟨Z950,(R u101 Z2320 101),Z3666,Z950⟩⟩,⟨⟨Z184,(R u121 Z1277 121),(R u37 Z2712 37),Z3992⟩,⟨Z526,Z1787,(R u57 Z2924 57),Z4147⟩,⟨Z798,Z2033,Z3310,Z798⟩,⟨Z998,Z2409,Z3870,Z998⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u93 Z1064 93),(R u121 Z2519 121),Z3925⟩,⟨Z334,(R Z1392 u95 95),(R Z2802 u86 86),(R Z4069 u32 32)⟩,⟨Z595,Z1867,(R u60 (R u57 Z3001 57) 60),Z595⟩,⟨(R u26 Z873 26),Z2185,Z3386,(R u26 Z873 26)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1161 71),Z2594,Z3948⟩,⟨(R u65 Z424 65),Z1650,Z2843,Z4092⟩,⟨(R u7 Z710 7),(R u37 Z1906 37),(R u57 Z3116 57),(R u7 Z710 7)⟩,⟨Z921,Z2256,Z3506,Z921⟩⟩,⟨⟨Z157,Z1226,Z2677,(R Z3972 u14 14)⟩,⟨Z494,(R u42 Z1723 42),Z2892,Z4119⟩,⟨Z765,(R u101 (R u71 Z1988 71) 101),(R Z3258 u125 125),Z765⟩,⟨Z964,(R u126 (R u110 Z2371 110) 126),Z3696,Z964⟩⟩,⟨⟨Z188,(R u30 (R u26 Z1294 26) 30),(R u101 Z2736 101),Z3998⟩,⟨Z540,Z1813,(R u57 Z2928 57),Z4153⟩,⟨Z811,Z2056,Z3321,Z811⟩,⟨Z1003,Z2427,(R Z3898 u14 14),Z1003⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u30 (R u22 Z1085 22) 30),Z2541,Z3929⟩,⟨(R u7 Z340 7),Z1428,Z2811,(R Z4074 u32 32)⟩,⟨Z599,(R u37 Z1875 37),(R u57 Z3011 57),Z599⟩,⟨(R u26 Z879 26),(R (R Z2194 u44 44) u171 171),Z3425,(R u26 Z879 26)⟩⟩,⟨⟨Z87,(R u71 Z1174 71),(R (R Z2616 u52 52) u179 179),Z3954⟩,⟨Z440,(R (R Z1655 u94 94) u95 95),Z2855,Z4096⟩,⟨(R u7 Z720 7),(R u101 Z1932 101),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u7 Z720 7)⟩,⟨Z932,(R (R Z2272 u106 106) u124 124),Z3613,Z932⟩⟩,⟨⟨Z161,Z1235,Z2685,(R Z3976 u14 14)⟩,⟨Z503,Z1735,Z2909,Z4124⟩,⟨(R (R Z784 u14 14) u32 32),Z2011,(R (R Z3263 u95 95) u125 125),(R (R Z784 u14 14) u32 32)⟩,⟨Z970,Z2383,Z3820,Z970⟩⟩,⟨⟨Z284,Z1353,Z2754,Z4038⟩,⟨Z547,Z1819,(R u121 Z2933 121),Z4161⟩,⟨(R u65 Z840 65),(R u57 (R u42 Z2067 42) 57),Z3325,(R u65 Z840 65)⟩,⟨Z1012,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3906,Z1012⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u22 Z1099 22) u150 150),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3937⟩,⟨(R u7 Z344 7),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2829,Z4080⟩,⟨(R u93 Z635 93),(R u101 Z1891 101),(R u57 Z3015 57),(R u93 Z635 93)⟩,⟨(R u26 Z884 26),Z2211,Z3446,(R u26 Z884 26)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u22 Z1186 22),Z2641,(R Z3960 u14 14)⟩,⟨(R u26 Z454 26),(R u37 (R u1 Z1672 1) 37),Z2875,Z4106⟩,⟨(R Z728 u143 143),(R u101 Z1938 101),Z3227,(R Z728 u143 143)⟩,⟨Z944,(R u110 (R u101 Z2304 101) 110),Z3649,Z944⟩⟩,⟨⟨Z178,(R u57 Z1250 57),(R Z2694 u124 124),Z3986⟩,⟨Z515,(R Z1760 u106 106),(R u57 Z2920 57),Z4141⟩,⟨Z794,Z2026,Z3299,Z794⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2392,Z3825,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1364 u28 28) u155 155),(R u22 Z2766 22),Z4044⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2938 121),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z851 65),(R u121 Z2106 121),Z3352,(R u65 Z851 65)⟩,⟨Z1018,Z2486,Z3914,Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1023,(R u57 Z2499 57),Z3920⟩,⟨(R u71 Z331 71),(R Z1389 u95 95),(R u126 Z2790 126),(R Z4066 u32 32)⟩,⟨Z588,Z1858,(R u126 (R u121 Z2977 121) 126),Z588⟩,⟨(R u26 Z866 26),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3382,(R u26 Z866 26)⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1148 7),Z2591,(R Z3945 u32 32)⟩,⟨(R u1 Z389 1),Z1572,Z2837,Z4089⟩,⟨(R u110 Z682 110),(R u101 Z1899 101),(R u121 Z3040 121),(R u110 Z682 110)⟩,⟨(R (R Z916 u86 86) u90 90),Z2221,Z3500,(R (R Z916 u86 86) u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1213,Z2646,(R Z3968 u14 14)⟩,⟨Z477,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4113⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1971 7) 37),(R (R Z3235 u64 64) u191 191),(R u71 Z746 71)⟩,⟨Z952,(R u126 (R u110 Z2358 110) 126),Z3670,Z952⟩⟩,⟨⟨Z185,(R u121 (R u93 Z1279 93) 121),(R Z2722 u181 181),Z3993⟩,⟨Z529,Z1788,(R u57 Z2925 57),Z4148⟩,⟨Z801,Z2049,(R Z3315 u124 124),Z801⟩,⟨Z999,Z2414,Z3895,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 Z1067 93),(R u121 Z2523 121),Z3926⟩,⟨(R u7 Z335 7),(R Z1393 u95 95),Z2806,(R Z4071 u32 32)⟩,⟨Z596,Z1868,(R u60 (R u57 Z3002 57) 60),Z596⟩,⟨(R u26 (R u22 Z875 22) 26),Z2188,Z3388,(R u26 (R u22 Z875 22) 26)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1165 71),Z2606,Z3950⟩,⟨(R u65 Z427 65),Z1652,Z2845,Z4093⟩,⟨(R u7 Z713 7),(R u37 Z1908 37),(R u57 Z3117 57),(R u7 Z713 7)⟩,⟨Z922,Z2258,Z3521,Z922⟩⟩,⟨⟨Z158,Z1227,Z2679,(R Z3973 u14 14)⟩,⟨Z496,(R u42 Z1726 42),Z2895,Z4121⟩,⟨Z776,(R u101 (R u71 Z1997 71) 101),(R (R Z3259 u95 95) u125 125),Z776⟩,⟨Z966,(R u126 (R u110 Z2375 110) 126),Z3754,Z966⟩⟩,⟨⟨Z189,(R u30 (R u26 Z1305 26) 30),(R u101 Z2742 101),(R Z4035 u32 32)⟩,⟨Z541,Z1814,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4154⟩,⟨(R u1 Z814 1),Z2059,Z3322,(R u1 Z814 1)⟩,⟨Z1008,Z2430,Z3899,Z1008⟩⟩⟩,⟨⟨⟨Z35,(R u30 (R u22 Z1087 22) 30),Z2560,Z3930⟩,⟨(R u7 Z341 7),Z1437,Z2813,(R Z4075 u32 32)⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R u37 (R Z1888 u5 5) 37),(R u57 Z3012 57),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,⟨Z880,(R (R Z2195 u44 44) u171 171),Z3427,Z880⟩⟩,⟨⟨Z88,(R Z1177 u95 95),(R (R Z2618 u52 52) u179 179),Z3955⟩,⟨(R u26 Z443 26),(R (R Z1656 u94 94) u95 95),Z2856,Z4101⟩,⟨(R u7 Z722 7),(R u101 Z1934 101),Z3211,(R u7 Z722 7)⟩,⟨Z935,(R (R Z2275 u106 106) u124 124),Z3635,Z935⟩⟩,⟨⟨Z162,(R u57 (R u26 Z1239 26) 57),Z2686,(R Z3979 u14 14)⟩,⟨Z509,Z1750,Z2910,Z4125⟩,⟨Z785,Z2022,(R u126 Z3292 126),Z785⟩,⟨Z973,Z2385,Z3821,Z973⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z1358,(R u22 Z2757 22),Z4040⟩,⟨Z548,Z1822,(R u121 Z2934 121),Z4164⟩,⟨(R u65 Z843 65),(R u57 (R u42 Z2070 42) 57),Z3327,(R u65 Z843 65)⟩,⟨Z1014,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R Z3909 u32 32),Z1014⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1135 7),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3938⟩,⟨(R u71 Z366 71),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2832,Z4082⟩,⟨(R u93 Z637 93),(R u101 Z1892 101),(R u121 Z3036 121),(R u93 Z637 93)⟩,⟨Z894,Z2217,Z3469,Z894⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u22 Z1194 22),Z2642,(R Z3963 u14 14)⟩,⟨(R u42 Z455 42),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4107⟩,⟨(R u71 Z733 71),(R u110 (R u101 Z1939 101) 110),Z3231,(R u71 Z733 71)⟩,⟨Z945,(R u110 (R u101 Z2307 101) 110),Z3651,Z945⟩⟩,⟨⟨Z180,(R u57 Z1251 57),(R Z2698 u124 124),Z3987⟩,⟨Z522,(R Z1763 u106 106),(R u57 Z2921 57),Z4142⟩,⟨Z795,Z2028,(R u126 Z3304 126),Z795⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2394,Z3854,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1365 u28 28) u155 155),(R u22 Z2769 22),Z4045⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2942 121),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z856 65),(R Z2112 u106 106),Z3353,(R u65 Z856 65)⟩,⟨Z1019,Z2488,Z3915,Z1019⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477449 ok2477449)
