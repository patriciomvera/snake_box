import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s1930405 : Store4 := (node (node (node (node (node (lf 155653) (lf 1564735) (lf 15906726061) (lf 16107880534)) (node (lf 100615985504407) (lf 128106595147913) (lf 2089185) (lf 100615985504407)) (node (lf 106113677861009) (lf 990910679573102740) (lf 3244381) (lf 106113677861009)) (node (lf 16174686383) (lf 8302034753247350751392) (lf 136350985551916) (lf 16174686383))) (node (node (lf 109961364504713) (lf 106115691372703) (lf 9372026984762366017742) (lf 109961364504713)) (node (lf 119307280507017) (lf 6241755205) (lf 3252619) (lf 119307280507017)) (node (lf 15369347237) (lf 136903762043081) (lf 11543085063) (lf 15369347237)) (node (lf 1499315) (lf 1062977070778040516) (lf 136351925076026) (lf 1499315))) (node (node (lf 5435957257) (lf 565315) (lf 2023651) (lf 5435957257)) (node (lf 990879889489084564) (lf 1958095) (lf 3227927) (lf 990879889489084564)) (node (lf 15637717129) (lf 1810525) (lf 16107372568) (lf 15637717129)) (node (lf 855784546461073558) (lf 1908841) (lf 15033172035) (lf 855784546461073558))) (node (node (lf 1677893637) (lf 1630279) (lf 136905708339416) (lf 1677893637)) (node (lf 35736342749209) (lf 1744981) (lf 3309885) (lf 35736342749209)) (node (lf 792728653582860428) (lf 69825498701911) (lf 16107405340) (lf 792728653582860428)) (node (lf 8254873627) (lf 9150666052579048063176) (lf 15302516836) (lf 8254873627)))) (node (node (node (lf 4630814725) (lf 69823350956079) (lf 16175177901) (lf 16107962464)) (node (lf 117658348617879) (lf 8560262138234951729288) (lf 2040049) (lf 117658348617879)) (node (lf 1466533) (lf 47834259308566) (lf 3244383) (lf 1466533)) (node (lf 132503030833297) (lf 15772459235) (lf 116560447045686) (lf 132503030833297))) (node (node (lf 112161730035853) (lf 140200551866551) (lf 16175194321) (lf 112161730035853)) (node (lf 972861642219094152) (lf 14832738501) (lf 3326211) (lf 972861642219094152)) (node (lf 1324114368627269638) (lf 119311307448473) (lf 15033171975) (lf 1324114368627269638)) (node (lf 30789681315860) (lf 1062977070777794724) (lf 12885549120) (lf 30789681315860))) (node (node (lf 10805715085) (lf 1613893) (lf 1728691) (lf 10805715085)) (node (lf 2214846487) (lf 12396576851988690042896) (lf 3244315) (lf 2214846487)) (node (lf 127555161342088) (lf 53332555767837) (lf 100066027552796) (lf 127555161342088)) (node (lf 1107989974220062870) (lf 66527500738633) (lf 116561655005256) (lf 1107989974220062870))) (node (node (lf 117108525703317) (lf 98531217821735768159698950) (lf 1941725) (lf 117108525703317)) (node (lf 53328528777233) (lf 50583239802900) (lf 3162439) (lf 53328528777233)) (node (lf 3288719399) (lf 105785658223678075989245982) (lf 102266124582956) (lf 3288719399)) (node (lf 104466155389082) (lf 7449960491) (lf 17046683727) (lf 104466155389082)))) (node (node (node (lf 581639) (lf 69823216705583) (lf 15906480301) (lf 136354743648356)) (node (lf 252215324504653832) (lf 1794253) (lf 1974465) (lf 252215324504653832)) (node (lf 1859755) (lf 8191327264458147414166) (lf 3285391) (lf 1859755)) (node (lf 1466419) (lf 1925347) (lf 109963645616186) (lf 1466419))) (node (node (lf 1302673) (lf 9371810785588751483038) (lf 8892402629997261095088) (lf 1302673)) (node (lf 10404369013426501156891) (lf 15906480269) (lf 3326217) (lf 10404369013426501156891)) (node (lf 15503646887) (lf 9150593986187843240136) (lf 100065759117336) (lf 15503646887)) (node (lf 279253966913945638) (lf 468430992672604198) (lf 123158187999296) (lf 279253966913945638))) (node (node (lf 1812127763) (lf 55531042086981) (lf 16712130743) (lf 1812127763)) (node (lf 12819112095) (lf 1728595) (lf 3227943) (lf 12819112095)) (node (lf 102816082665643) (lf 14832853149) (lf 109961632350236) (lf 102816082665643)) (node (lf 8120639543) (lf 16712016103) (lf 126457259802696) (lf 8120639543))) (node (node (lf 30238650343447) (lf 126458200178887) (lf 69827243532351) (lf 30238650343447)) (node (lf 53330676293649) (lf 121510330785941) (lf 3162443) (lf 53330676293649)) (node (lf 12819226795) (lf 9371950412022486253726) (lf 11543371820) (lf 12819226795)) (node (lf 4362559517) (lf 15906726059) (lf 125358553464916) (lf 4362559517)))) (node (node (node (lf 10268844169) (lf 106115691405495) (lf 69826438324271) (lf 139653412798566)) (node (lf 84122774184073) (lf 1925339) (lf 1144050660901912768) (lf 84122774184073)) (node (lf 6778363941) (lf 9076798001593970114710) (lf 3187075) (lf 6778363941)) (node (lf 3959873587) (lf 486445941139456036) (lf 123157785346106) (lf 3959873587))) (node (node (lf 113261375897744) (lf 292768064398032928) (lf 811091) (lf 113261375897744)) (node (lf 1286173) (lf 909391) (lf 3260687) (lf 1286173)) (node (lf 15637733541) (lf 6376087579) (lf 13892780056) (lf 15637733541)) (node (lf 105015642742935) (lf 8781695141208057757862) (lf 136352327729216) (lf 105015642742935))) (node (node (lf 46730922074131) (lf 125908377215173) (lf 16577650871) (lf 46730922074131)) (node (lf 12819095703) (lf 14430150867) (lf 3309867) (lf 12819095703)) (node (lf 12550791339) (lf 14832738461) (lf 117658213859356) (lf 12550791339)) (node (lf 8120705081) (lf 15638241481) (lf 14228774996) (lf 8120705081))) (node (node (lf 47832447049751) (lf 468418346611163204) (lf 69827176415294) (lf 47832447049751)) (node (lf 106113677910169) (lf 990910679573217476) (lf 3293515) (lf 106113677910169)) (node (lf 8781505959783715651750) (lf 53332622934048) (lf 123156845821996) (lf 8781505959783715651750)) (node (lf 532509) (lf 59930162339885) (lf 139652204838996) (lf 532509))))) (node (node (node (node (lf 1161964988953313284) (lf 69823350956091) (lf 16175177957) (lf 136353804124246)) (node (lf 118209782161559) (lf 128107132035269) (lf 2089153) (lf 118209782161559)) (node (lf 123708011454617) (lf 1761367) (lf 3277149) (lf 123708011454617)) (node (lf 12953460909) (lf 6913040483) (lf 139649520484396) (lf 12953460909))) (node (node (lf 95118293082253) (lf 140200686117047) (lf 9372026984762365821102) (lf 95118293082253)) (node (lf 119307280490633) (lf 7315628109) (lf 3260675) (lf 119307280490633)) (node (lf 15369347237) (lf 119311441666201) (lf 12214255623) (lf 15369347237)) (node (lf 1532083) (lf 1062977070778040484) (lf 139650460008506) (lf 1532083))) (node (node (lf 5436088337) (lf 581699) (lf 2023635) (lf 5436088337)) (node (lf 990878240020267148) (lf 53331750395977) (lf 3277079) (lf 990878240020267148)) (node (lf 96768164659336) (lf 53332555817045) (lf 136349643374616) (lf 96768164659336)) (node (lf 1107989974220161190) (lf 66527500755045) (lf 15301640259) (lf 1107989974220161190))) (node (node (lf 5704458261) (lf 56630687899719) (lf 8523833451) (lf 5704458261)) (node (lf 53330676293663) (lf 46734814781461) (lf 3326269) (lf 53330676293663)) (node (lf 1062946280693907620) (lf 53332690001951) (lf 136349911810076) (lf 1062946280693907620)) (node (lf 4501284809600976371738) (lf 1925227) (lf 1966159) (lf 4501284809600976371738)))) (node (node (node (lf 73735) (lf 69823350956063) (lf 132507057627309) (lf 136354475212896)) (node (lf 117659959279767) (lf 8560262142083443769480) (lf 2040033) (lf 117659959279767)) (node (lf 1859749) (lf 51682885550102) (lf 3318163) (lf 1859749)) (node (lf 12953460881) (lf 1876195) (lf 123157516910646) (lf 12953460881))) (node (node (lf 253969) (lf 140200551866543) (lf 16175177961) (lf 253969)) (node (lf 972865490711134344) (lf 15906480325) (lf 3350935) (lf 972865490711134344)) (node (lf 1499303) (lf 136903762026649) (lf 1966087) (lf 1499303)) (node (lf 1499191) (lf 1892455) (lf 13893107776) (lf 1499191))) (node (node (lf 10805715081) (lf 46734412161093) (lf 135255098540210) (lf 10805715081)) (node (lf 6375596055) (lf 132505178579145) (lf 3326235) (lf 6375596055)) (node (lf 127555161325704) (lf 12839366271999406604316) (lf 102265050841116) (lf 127555161325704)) (node (lf 9076653868811560468630) (lf 132506789404901) (lf 117661166649416) (lf 9076653868811560468630))) (node (node (lf 14228357269) (lf 127008023060679) (lf 1933532) (lf 14228357269)) (node (lf 53330676293661) (lf 46734747664404) (lf 3211591) (lf 53330676293661)) (node (lf 7449468967) (lf 122610245099679) (lf 105564659515436) (lf 7449468967)) (node (lf 102816283967642) (lf 4501501009324950700074) (lf 17047347326) (lf 102816283967642)))) (node (node (node (lf 1122313) (lf 69823216705567) (lf 8855504637150434525356) (lf 139653278580836)) (node (lf 252219172996694024) (lf 1925325) (lf 1843393) (lf 252219172996694024)) (node (lf 1017911383730471076) (lf 9076798002144061571222) (lf 3309935) (lf 1017911383730471076)) (node (lf 450611) (lf 1876069) (lf 13893058618) (lf 450611))) (node (node (lf 1433745) (lf 9371810785588483047582) (lf 1007715) (lf 1433745)) (node (lf 102815008792731) (lf 663631) (lf 3162383) (lf 102815008792731)) (node (lf 15503646887) (lf 9150593986187708924056) (lf 102264782405656) (lf 15503646887)) (node (lf 279253966913945622) (lf 131407143526599) (lf 125357211287616) (lf 279253966913945622))) (node (node (lf 3025491222364862709779) (lf 55531042021381) (lf 17114783927) (lf 3025491222364862709779)) (node (lf 10671579287) (lf 5839167571) (lf 3309863) (lf 10671579287)) (node (lf 12550774955) (lf 15101304989) (lf 10469629980) (lf 12550774955)) (node (lf 66524816023607) (lf 15638257865) (lf 16107765832) (lf 66524816023607))) (node (node (lf 47832447000599) (lf 1646665) (lf 69826438225983) (lf 47832447000599)) (node (lf 87045020344130017658339344) (lf 121510599237829) (lf 3195211) (lf 87045020344130017658339344)) (node (lf 16040452267) (lf 1843297) (lf 13892943916) (lf 16040452267)) (node (lf 483373) (lf 1071986469458690218) (lf 126458065109076) (lf 483373)))) (node (node (node (lf 110511187435657) (lf 106115691405487) (lf 69826438291503) (lf 16644964472)) (node (lf 119307280507029) (lf 128657491869900) (lf 3187075) (lf 119307280507029)) (node (lf 6778298373) (lf 119311441764553) (lf 3219847) (lf 6778298373)) (node (lf 3691405331) (lf 468429893160960036) (lf 125356808634426) (lf 3691405331))) (node (node (lf 1187857) (lf 12953575601) (lf 811059) (lf 1187857)) (node (lf 6241394717) (lf 1712335) (lf 3293455) (lf 6241394717)) (node (lf 11879637129) (lf 14967070931) (lf 116558433779736) (lf 11879637129)) (node (lf 135802505322663) (lf 9076843046387410583718) (lf 139650862661696) (lf 135802505322663))) (node (node (lf 5704425491) (lf 116561924391109) (lf 9372063017957162926262) (lf 5704425491)) (node (lf 14966579351) (lf 14698586323) (lf 3178801) (lf 14966579351)) (node (lf 15772115115) (lf 1826911) (lf 123155772080156) (lf 15772115115)) (node (lf 8120639513) (lf 16712081641) (lf 14362992726) (lf 8120639513))) (node (node (lf 84022336846697872777953286) (lf 360328107062231048) (lf 69826371108926) (lf 84022336846697872777953286)) (node (lf 88521223381137) (lf 990910679573217428) (lf 3342667) (lf 88521223381137)) (node (lf 1369121227842879504) (lf 53332622835744) (lf 125355869110316) (lf 1369121227842879504)) (node (lf 4362444829) (lf 16175177963) (lf 123159664394326) (lf 4362444829))))) (node (node (node (node (lf 2483101701) (lf 35738356211743) (lf 132507057823917) (lf 139652339056726)) (node (lf 118209782210711) (lf 7969930299079227113608) (lf 17114734785) (lf 118209782210711)) (node (lf 1368229) (lf 51682885648454) (lf 3162463) (lf 1368229)) (node (lf 11879686289) (lf 7181475939) (lf 102266795671606) (lf 11879686289))) (node (node (lf 112711552966797) (lf 105015911309487) (lf 16175194349) (lf 112711552966797)) (node (lf 720660063086346376) (lf 14027432133) (lf 3285391) (lf 720660063086346376)) (node (lf 1368103) (lf 136903762043033) (lf 12885426183) (lf 1368103)) (node (lf 417829) (lf 1044961022799544484) (lf 12885450816) (lf 417829))) (node (node (lf 5436219409) (lf 680003) (lf 2023603) (lf 5436219409)) (node (lf 990879889489035404) (lf 53331750395921) (lf 3326231) (lf 990879889489035404)) (node (lf 127555161342116) (lf 53332555816989) (lf 139648178307096) (lf 127555161342116)) (node (lf 1107989974220161174) (lf 57731273498697) (lf 1966147) (lf 1107989974220161174))) (node (node (lf 5704491029) (lf 98530627489893313900199942) (lf 8523833435) (lf 5704491029)) (node (lf 35736342732825) (lf 51132995510293) (lf 3350935) (lf 35736342732825)) (node (lf 1062946280693907596) (lf 69825498701855) (lf 139648446742556) (lf 1062946280693907596)) (node (lf 104466155454634) (lf 7449976939) (lf 1966287) (lf 104466155454634)))) (node (node (node (lf 188423) (lf 34638576148511) (lf 15906676941) (lf 126459138850916)) (node (lf 1253401) (lf 12175328519692063703106) (lf 2040001) (lf 1253401)) (node (lf 1400999) (lf 122610110881991) (lf 3211631) (lf 1400999)) (node (lf 16174817457) (lf 15772475619) (lf 16107618358) (lf 16174817457))) (node (node (lf 385055) (lf 140200551866527) (lf 16175177905) (lf 385055)) (node (lf 972865490711117960) (lf 15906611405) (lf 3178761) (lf 972865490711117960)) (node (lf 1892519) (lf 123709622395033) (lf 85772107743256) (lf 1892519)) (node (lf 34638307680279) (lf 61029808136231) (lf 116561118134336) (lf 34638307680279))) (node (node (lf 7674638256168252833928) (lf 55531042054213) (lf 16712130791) (lf 7674638256168252833928)) (node (lf 10805829787) (lf 123709085524113) (lf 3178785) (lf 10805829787)) (node (lf 1400875) (lf 12839352759550854397980) (lf 105563585773596) (lf 1400875)) (node (lf 4362543159) (lf 15638257893) (lf 123158724870216) (lf 4362543159))) (node (node (lf 1237015) (lf 117661570236615) (lf 2089087) (lf 1237015)) (node (lf 53328528744465) (lf 50583239688212) (lf 3227975) (lf 53328528744465)) (node (lf 12819243183) (lf 9371954918371161129118) (lf 11543273516) (lf 12819243183)) (node (lf 532539) (lf 16040960235) (lf 117661971955796) (lf 532539)))) (node (node (node (lf 40133852274697) (lf 69823216672815) (lf 1957999) (lf 16108011622)) (node (lf 252219172996677640) (lf 1794255) (lf 16712081601) (lf 252219172996677640)) (node (lf 1351717) (lf 9076770979996205891734) (lf 3342703) (lf 1351717)) (node (lf 483379) (lf 55531981545509) (lf 116560715481146) (lf 483379))) (node (node (lf 1695903) (lf 1581121) (lf 1007699) (lf 1695903)) (node (lf 120409073885339) (lf 647239) (lf 3211535) (lf 120409073885339)) (node (lf 127005875364007) (lf 1794139) (lf 105563317338136) (lf 127005875364007)) (node (lf 252231819058266134) (lf 9076870068535266394310) (lf 126456722931776) (lf 252231819058266134))) (node (node (lf 1220629) (lf 97926681079912863791333380) (lf 16577781975) (lf 1220629)) (node (lf 12819095707) (lf 6107603027) (lf 3326247) (lf 12819095707)) (node (lf 15772000427) (lf 14832804045) (lf 13892812828) (lf 15772000427)) (node (lf 66524279136281) (lf 16175145189) (lf 136352864600136) (lf 66524279136281))) (node (node (lf 30238650327059) (lf 44535120453701) (lf 69827176546398) (lf 30238650327059)) (node (lf 88521357631641) (lf 121510599237781) (lf 3244363) (lf 88521357631641)) (node (lf 12819226791) (lf 53332690051105) (lf 116559775957036) (lf 12819226791)) (node (lf 483357) (lf 1941613) (lf 16107864148) (lf 483357)))) (node (node (node (lf 13490069641) (lf 106115691405471) (lf 13503516619794991923246) (lf 17047617662)) (node (lf 88520954929289) (lf 5436448837) (lf 3195139) (lf 88520954929289)) (node (lf 1417381) (lf 136903762043093) (lf 10200743943) (lf 1417381)) (node (lf 3959840787) (lf 486444291670442020) (lf 126456320278586) (lf 3959840787))) (node (node (lf 2214731785) (lf 12953575585) (lf 679987) (lf 2214731785)) (node (lf 121506840682645) (lf 1695943) (lf 3326223) (lf 121506840682645)) (node (lf 11879620745) (lf 14967070875) (lf 123155503644696) (lf 11879620745)) (node (lf 135802505322647) (lf 9076870068535266164902) (lf 14227767363) (lf 135802505322647))) (node (node (lf 1946361877) (lf 125358017413317) (lf 2039929) (lf 1946361877)) (node (lf 14966841503) (lf 14698602707) (lf 3326257) (lf 14966841503)) (node (lf 1417261) (lf 53332690034775) (lf 125354795368476) (lf 1417261)) (node (lf 66524816023577) (lf 16175145161) (lf 15033172047) (lf 66524816023577))) (node (node (lf 84023517438318590189256710) (lf 468414498119122952) (lf 2089209) (lf 84023517438318590189256710)) (node (lf 106113677893785) (lf 972894631594852500) (lf 3178833) (lf 106113677893785)) (node (lf 11879702701) (lf 53332488618016) (lf 126455380754476) (lf 11879702701)) (node (lf 368669) (lf 132507057873069) (lf 125358687682646) (lf 368669))))) (node (node (node (node (lf 4630585349) (lf 69823350956087) (lf 16175177933) (lf 126458870415456)) (node (lf 100066162573463) (lf 8560226109437932765320) (lf 17114603713) (lf 100066162573463)) (node (lf 1400997) (lf 51682885648406) (lf 3211615) (lf 1400997)) (node (lf 16174686381) (lf 15504023779) (lf 105565330604086) (lf 16174686381))) (node (node (lf 112161729937549) (lf 105015911309471) (lf 16175194345) (lf 112161729937549)) (node (lf 972865490711134356) (lf 14832771277) (lf 3293443) (lf 972865490711134356)) (node (lf 56628540203047) (lf 123709622493337) (lf 14227767303) (lf 56628540203047)) (node (lf 303125) (lf 1062975421309026468) (lf 109964048269376) (lf 303125))) (node (node (lf 9731940489) (lf 811075) (lf 1859763) (lf 9731940489)) (node (lf 2214846491) (lf 53331750363153) (lf 3195163) (lf 2214846491)) (node (lf 127554490237064) (lf 53332555767885) (lf 94568469331996) (lf 127554490237064)) (node (lf 1107986125593821334) (lf 66527500755017) (lf 13893173320) (lf 1107986125593821334))) (node (node (lf 5704425477) (lf 98531217785703672605851654) (lf 8523833403) (lf 5704425477)) (node (lf 53328528777241) (lf 50583239802948) (lf 3178821) (lf 53328528777241)) (node (lf 1062946280693858444) (lf 105784551419033653416149022) (lf 100067101294636) (lf 1062946280693858444)) (node (lf 104466155454618) (lf 7449960547) (lf 16644694136) (lf 104466155454618)))) (node (node (node (lf 319495) (lf 69823216705591) (lf 15906676909) (lf 16107995236)) (node (lf 252219172996694036) (lf 1695949) (lf 1974497) (lf 252219172996694036)) (node (lf 1859751) (lf 9076798002144061571270) (lf 3244399) (lf 1859751)) (node (lf 16174686353) (lf 1892579) (lf 105565599039546) (lf 16174686353))) (node (node (lf 9961593105864873607174) (lf 140200551833775) (lf 16175145137) (lf 9961593105864873607174)) (node (lf 10404368998033204142098) (lf 14832738445) (lf 3211529) (lf 10404368998033204142098)) (node (lf 12282355879) (lf 136903761928345) (lf 94568200896536) (lf 12282355879)) (node (lf 34638307581975) (lf 495453140528414790) (lf 117660629778496) (lf 34638307581975))) (node (node (lf 1543675923) (lf 46734143692805) (lf 16712130775) (lf 1543675923)) (node (lf 10805829783) (lf 8855446076609906966672) (lf 3211559) (lf 10805829783)) (node (lf 1342130966160048171) (lf 14832853205) (lf 10469531676) (lf 1342130966160048171)) (node (lf 3825655833) (lf 16175145191) (lf 125357748158536) (lf 3825655833))) (node (node (lf 30238247673875) (lf 126457663258823) (lf 69827243663455) (lf 30238247673875)) (node (lf 53330676293657) (lf 121510599237843) (lf 3342663) (lf 53330676293657)) (node (lf 16040468655) (lf 9371954918370892693662) (lf 109962706092076) (lf 16040468655)) (node (lf 4362559533) (lf 15906726115) (lf 123159530176596) (lf 4362559533)))) (node (node (node (lf 9740205138888510980100) (lf 69823216672799) (lf 69826438324327) (lf 136354877866086)) (node (lf 88520954929301) (lf 1925327) (lf 16175079617) (lf 88520954929301)) (node (lf 3020201989) (lf 9076798002144061472918) (lf 3252619) (lf 3020201989)) (node (lf 417811) (lf 486445941139456068) (lf 117660227125306) (lf 417811))) (node (node (lf 1695919) (lf 4362592289) (lf 1007667) (lf 1695919)) (node (lf 119857371906203) (lf 778319) (lf 3244303) (lf 119857371906203)) (node (lf 11208532105) (lf 6376104027) (lf 10201096216) (lf 11208532105)) (node (lf 279253966913847318) (lf 9076870068535266394278) (lf 16107700288) (lf 279253966913847318))) (node (node (lf 1677893651) (lf 117111747322053) (lf 16577781943) (lf 1677893651)) (node (lf 14966579355) (lf 5704933395) (lf 3244331) (lf 14966579355)) (node (lf 129205167038635) (lf 14832803997) (lf 116558702215196) (lf 129205167038635)) (node (lf 4362543129) (lf 16712016101) (lf 139651399532616) (lf 4362543129))) (node (node (lf 47832446984211) (lf 44535120437257) (lf 69827176546366) (lf 47832446984211)) (node (lf 106113677910173) (lf 121510330671253) (lf 3260747) (lf 106113677910173)) (node (lf 16040583343) (lf 53332622934096) (lf 117659287601196) (lf 16040583343)) (node (lf 532525) (lf 59930565189677) (lf 136353669906516) (lf 532525)))) (node (node (node (lf 13490135177) (lf 106115691372719) (lf 132507192090855) (lf 139654620758136)) (node (lf 119307817394327) (lf 6241787981) (lf 3227907) (lf 119307817394327)) (node (lf 1876133) (lf 119311441764505) (lf 10469212167) (lf 1876133)) (node (lf 12550856883) (lf 486445941139210276) (lf 16107651130) (lf 12550856883))) (node (node (lf 3288473609) (lf 106115624206496) (lf 67076786634802) (lf 3288473609)) (node (lf 720662262378037388) (lf 1827023) (lf 3211543) (lf 720662262378037388)) (node (lf 15637815461) (lf 999920078253867162) (lf 125354526933016) (lf 15637815461)) (node (lf 135801968320663) (lf 9076870067985174806694) (lf 14362001475) (lf 135801968320663))) (node (node (lf 46731190542357) (lf 125358554316997) (lf 16712016089) (lf 46731190542357)) (node (lf 1318945) (lf 119861130461395) (lf 3244349) (lf 1318945)) (node (lf 130303739076749) (lf 69825498701915) (lf 126454307012636) (lf 130303739076749)) (node (lf 1531963) (lf 16712016073) (lf 15034081376) (lf 1531963))) (node (node (lf 84023517546408279781031942) (lf 468418346611146760) (lf 2089201) (lf 84023517546408279781031942)) (node (lf 106113677893777) (lf 990909030104334484) (lf 3342673) (lf 106113677893777)) (node (lf 12953460911) (lf 15101305041) (lf 16107536428) (lf 12953460911)) (node (lf 1423172670513840156) (lf 15906726117) (lf 126458199326806) (lf 1423172670513840156))))))
set_option maxRecDepth 524288 in
private def p1930405 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1cc624984910c111cbe122824105d51cb62ee848f0bc51cae24184910c391ca6207846a8a0f1274283836681c30384065808e866f0b5419b82e880ff0d8403f472785a60b5c392c69700fd1c7e23383650e3d1c8e10184788e3b1c74164472185aa0d0c174471f842611e238ec4c509fd1c6e2d5829a8123003400580908e33082410584a68e2f119c101866e81cb03bc072855a8e2b119c337471389521c461a1834709f51c2e16382c30e151c3e253870d89da099a385c35f06ca18da029c2d700de014a384c5730afe1c1e203829a8e0b0b5c17444c7805e144c20e44bd800613640a741fb80a202bc263807c83e30ad425e826883df07c42a381ef0a9507c60f881fb0ad11a2e069808a8cc7067c0a9811d0256044c22081c7038602041128039003206140a1451b8432060e0c1823e86270c44189845504dd146605a869c8a2f065c25042ad855a0aac17f4511888a079a285c1a303d514160c981b289f3064c0d843b9877211041de44e5857a198a1f2c2bd07c909c615e827084db0af4136426f857a09ba134c2b504d1099e15a826684cb0ad41324269848609a2133c24304cd0996121826489c7139427144dd89ca137226ac4e509a9132e27284ca898b139426244b189ca12c2146c50b051900be285802e8007142c00144a38a22128a268c51709a1130628b84c089db145c27644e98a361a2a24ec51b093912ce28c84b28977146428244b78a3213a2146c4f9051900be25d802e896712cc01744a7896e00ba001c4a70005128e25180028c530034314468f833e1a3a279c2b909e505ce1608172819b00d406644ad801612b2375c3dd0dd51a6e1e1869a8d13067c3444703833e0702348c1990d2101ee006807a8253003c09442c985660b2212ac24104a9107615c841c86d30adc1b44367856e0d9a00bc00b002d09a6008826884cf004413342658022099203fc00d00fd01f6006807c859f0aec167436d857e0db2210c2c10841108e160842286e30afc1b8436f857e0dba06bc2bf01ad1c062ce83c70b210ed622a826b07691b5e13586d6897312e4017469780061a5c25f449d893a000a33ec1850cf914360a981e4893f02bc001849f099113ce146841d09e6146c286408588b202140e246ff833e055c0f244cd822a058a202c0630da10c5e20283a885c70b8c173427586ee09d418240f3805e03cc259851909990c461888443062d1bf622a826b062d12e628884b88df716642d183610b2d0b8e21c82e3073519ce0e281c3010219ca37cc221043e00e2325c18b0c951bde04180aa809b006402646f580ca1b0a379c19f03cd1bc616983088ddf04740a981608ddb054c08946eb831e00740a446e9803e0522373c315062e0b741b644fb89f60a32372c3410dc70fd423546e183ee160a340c44305f10c6e18d86808dbf0d5c17d4651838e07140ba86508dbb076c03180948db7093417546d9865e0f7c36bc01f05111b5621a82e88c5301c403786288da7064c0d446bf849a1afa368c1a9087a0ba2190c3210d9f0f7c23046cd80e606ca31ac12b0c691b2e073837c896b12d401746c987060eba363c1190cb51b1609881c28d870b4c17444f589ea0a32360c2d305cd1afe1c183968d7b03bc04746bb80ca1ad235cc24d0c87190c1cd46b7849a191235ac3490d67093417646b184920bb2357c0fd01891ab60f685a28d57018c17546a981060712353c09d028513de09581c2894b0a3425284f68d4b00940b346a38106071a350c3cd02891a7e006800f03691a760cf821903cd13c604080388303060401c43a187120e8224dc49b09e20a3234dc38307311a660d981b100ee049c31446978a3612721f2c27107a609b20b9c3ed084605dc0b981e4807f00fc01e8238867b0f941f3839681af035c19e836c8d2b0b4c1834693886e11e2343c1830d0d1a4610781b28d1f1a2432c80388d130544344468d84d60c62345c4f305191a2611281e4845b0f4c2da422b845608b401c4687823a050a342c15303d51a0e034868186ae0b6417d467f833e1966059822703cd086e10d86588cdf0d8423c40cd819a079c0f580d10cdd19f60be80388cf708a40e241c1825e08940e04679823a07f42c0467783ee07b42b4467584320712339c12f007119c622884608cdf05c401c466d823e051a335c38707410e8e20783a28cd3100c1d14667830e052a332c26b08aa0c52331c461089a113c13843a584b20e92330c12b0cbf06840e3465d832607440d4465b87060f0c1cd4659843a00e2327c12f0c9e087c22281c88caf04ac32ac1a10381194e1c1839a8ca3034401c464f843e0702326c17f025e0522325c17f007119260a581050291191e1458289054a097a322c2d305d5131e25f851b098d190e21c82ea8c8319040c181870b6d19062b5818d0afd18fe1a482ec8c7b0cbc19485f68c77176401c4639841e11e231bc02f051a12d428d84f28c6b070c0e380d9011118ce19584608c630b6418a462f869203ac1bc462d86ae11aa187c2d9061d12b6017801709661464256462b8046059a25ec4ef095700bc25584bc8c53000c017849d0a3612d2250c003093f128424f462784a21896001828d093e145c27a44a9800612ac2544623805e05ec259851909b50d8e1e781310291081603c8363040a0d76183843d03650d161a2835d06f1188630783c30c29) (ReplayFast.packedGroup 6 0xf3c24c428f833e07920c1c0fd030508ce0e1879f0ca9057e07e823e824301b41854035806a17941ed8120806b00d4090c50b0bca0aec16084310922061c0af85aa806f11643544035806a123c2f24035851e0a5414b86850bce17941c88121046a00dc01a847f046607b40c785928243142c15e82bf085e04542ed84590242178423583410bbe14e41e580830bb20c6418882d106460fcc17345df8682076414a8297051e10142ec83570e4d176e21785e50bbe11fc2f581ab0bb60d8438e837901de1bba38ec50b0f311bbe2ef85db06c20a5c14a828f03b20de407880eb01c613f43778435046e11e2377c377022a142c183846b06ae176436886c10f120a7413a871c885f0a5c14a828f0bca07b42c9842f0ddd1c9e0fc84fc8ddf142c0a9816289b7126c26d817a8d9b03c425546858bca12442d545c783321a122b9c24d073d142e14a8747072110a616882fe872317942b984910721102e0e68193040e06c21f9c24d0b8d0e460fb85aa82bf07dc2b9402582a600940d1815f016607aa115c43b036105be0b7842282ef1d4402d849c804b00940c7415f8cfa1bba089c1930d9900960a9840b03460094011829b043608ac1c8850b01aa1a3c119811302ee057c1f940c388160d5c2144049864a0cbc13640278182030c02480268d0b083c0d8440b816a068c342405980b21c121d7c40b075d1c2e05a81e68ddb0fc40f2441f83460e3c08e86ec87fb055c1fe841f07e50cfe05a833e866f1cbc19b4709848a1c22205c24308150946122825080a701640294337856e0cda384c4390ec91afe15b870a839f073c282440b856e1d82128c00d0e4d066e205825080a7066c029444d878a1afa117c453045d0ef622683bc83e300440f840cd8e8e1c22018c031019915562288554850f100c143474788021d1a3a2c3ff0e891d0627087408f5315cc14d45938b260a6a380c7010b431e042d047a781be029a3d2c383078a09341cd476b80e61daa19dc2630bad022e0188019011602aa06ec0dd06760db20b3c40f02cd1e8e22b84f68db7018c36d47a18432067c0e1479f88b202223cec4670eb91d861b0835f0ec10e861ec83a08f37067c097822503851e661a0846a8f2f0b1c078837c8f230b1c1bd478386c219bc21a830481b3071c06c81c285fb01b437842a985fa0bec154825c845f04bc11781c28c6b068431a44f7834213da104c209083611da3bec47d0c391dc620a83b88edf12242fa476d88fa160a3b4c06d0d291d9e246874d891216da39fc73f096a1a961b284788cd7075c2db414b803e052a2aac45308b2187c1b086028113034c0444133834204cc0e343b3876604c41e8838f077513f62aa829a896f11343c14175840e11e20b8c2d1086a1d3419f411382e205d408944298eda11aa0e4c3850c4905fe0c5817f0df200e404081c88797020c22c831f0c610ed6247859e826b115c09a42af810202aa067c0ad019e02a2143c3cb0cd503fe1ac840708d503de07f80f684d7107c1c683b683df0f043c085a10f2a1dbc2cd83c90786167c0f784090ced07be2ce81ef071a11ac3b8859306a21e420f7c1ef08d509460c386a483df167c13582af06b207bc0c3825102cd09ae2ce85910b3e164c247847f0b4609ac2ca879703f2152c1a8829b083e0ed42cb86fb0efa0c1413083b884d7123c2cc847f06821da41ab841f0a960ed4075876684a3167c23f848f068209442ca83570ee109462d185990b3a16442cf879705ce0924128826b0b2e1bec1bc8377060a03c41648267096e13f2135c45504d60ed41dd8429026e0a1a3cbc43505a6165c22a826b076a0eec20a813108ee081c2c2476f8f2a167c201859303f219dc2a58123030e1a94334846b07121dba3cac58f0f2712442cf40f781ee00e205fc0c1017e0abc013479186b20a6a01ec041007a0dea3c7c75906091e36131830a860301a41804321889e0c823c5c517087d0ef61e883bc8f13013c03d43d787ae11823c3c249072d1e16215846a8dcf07dc2b4408586220c54373844901ba02123c1c3d108c11e06244859e8ef3118c3bc477f85a60c123bec12502621614103877b8d2606c217cc2d905f11de623286368eef0e342254775869e0bea3b9c307086a19ba3b8c1f90a95000e00181fe8edf0d4414d476d8822100414d47698b260d3c3b4476b81ce023a189c06d06b60c4a3b4c35505351d9e37d83788cd30f54334430f889e0c74187476585a60b5c1d8849d09d60992286c11b0351063e0d1850c8303063c0c047638326081c0d94675833e19d23b0c26509e313b427a41358df2070c0e2813509e11d7e0cd849c8ebb0d8423a475b80c60ba2065c2d705d5032606480cb06f106760ce82d7087d08360cc807104191d6621c83b08eaf115c1c78133076d1d3e3a7823e8eab083c23b4753841e078a20cc41908ed0ace15982b706ed1d46122824105cd148e34f85228d1b1154346474f8c561be2106c20d03651d361ad84788e97176414d47078e8a1c1a3a4c71b080e16da3a3c40908221d0a3a2c403081a1d0e2f2829a8e0f183c2f0870689c3102427047418afe100c2bd473f842e085425a4337866e0ba439ac7370e691cf61a183788017003400580928e770a7c14e82ec89c3103c30740038006138239cc2b3056e0dea39bc2e905420baa39ac4a50a060d2a399c49d099d)) (q (ReplayFast.packedGroup 6 0x1e342e445eb86c21da22dfc1f70afd117e050808108a20c9422f84f7037205240c086008a3f03ac113c4510cc105b63b085f081d703ac2d8816d0b62177c0fb857881eb1d9407a416d83da1662075c0eb02da0d8438785ae838f020c330416d81d601ec2da816d00da020c2d781c70b5a0ca43c685a6838f1a542d7416d81d616e403d85b502da15340e385af044e16b419485a7078e098c17ac305086a10e423c85eb0761089e0b785ae82db03ac2dc807b0b6a05b42d6831f065208c42d785a70b1e0f1c131871504021954092878e82db03ac17081c70b5e0cc40b6801f0e2a163c2db83dd0cfe147a07ac0f5007103ae03d80eb044e185c2fb863d063e17542df826306c204842fb82f503f21bba17ac23109f9089e075807b044e01b4041808101420bd4194854f0be90bd619882f5085a0d841f9442d87e60c2c215c1f90d1d0bd61ab846b093210b42158648844f03ac1138323065217b438b85950f321c0c33f863b02561bac2fa422781d6089c17a83610f3e0fca17ac227038e0cc411881ed0df5089e075807b044e17cc39183cb046301a43b28790844f03ac118879f0662152c11382f509b707dc0fc846b0ac210242a3441b83f2136c2ac422783b205b4121847908f6118c23282b90836089c05280df04720dec14f804509f607dc26e817a844f1c0c00c8039044e195a3cfc31f0f3307e42ab423180f6071c198806906ae1d943c880690eca1e6405280f503da08c42c885970402098c3c147998026195c3308201088611e417f8467049216442cb870104c609f23c8c7030cfe00e23b2c01901f60292075c76501d60204339849882b305640f24789857617fa3bfc78906c21dfa3c4c6950eff1804339c01f0a9f0f7428fc1810c9103ae3b280eb09fa08de32b812b0e06089c01c86eb0931051e38b85a081d71d94191807b035602340a383f3079603ac11b83f306c20de420f838d86820f42075c2d306c219cc07180f101d6153c28f8553060e11e423d841b071919ce1b0837906f60d2426d81d90377011411c4147828e05b61008656828f1d9400f832302da19cc0958147023a19da0b6c765003e05b40528055064604ac0dd83610bbe1dc60fb85768377076434981a9022a051c1ee849882db19843b2801f064603ec07a823103761dc4339816c8ee31c0c01c467387ba1dc41b08600846319cc32a416d846205b40a4477187ba11e4233859e89b70d842a7855303b211e423d8239053e07dc23184650836136a0e3c1a1038d1d96170870f06611c8e2ce84670e451c3e0d08083038f116409581c68deb098c35946ef8ac60cac2ab45bf8c060cac2f640f3808603ca121c243048a16fc1b08304880711ac20184988d1f157c131855088eb0034008830a883f07e40fb8546871b1de425c873709861e2215dc3610d2905be1a486f481b316bc1b0813108ae05f421a8467060e0aec2c7407b80f616c42dd81330b5e03642c7846702f903660b7813108ba036203dc07b026207b40fb8599083e15e214bc13103f207dc342841f0a8d05f61b0813108ae19bc23a8201082a070c22383b680f704c40f681f700f6168c20f858280f704cc0fb816f08ba01ec1c6817c81b3115c0cf829701b20284377849882fb04c4347841f0ae901ee098845d08ae0eac0d5808d05c20cc4139801f07a601ec0a4817d030a068406c80388267020c09946ff81d21e42060c357018211ac05a864a8d670d843bf465f856a1c3a305c19f03ce02d437f83bf877e0a6a262c2430f0616fa1f3c3610cde1e0c360837708c61194133829d09e101ee0fb85770ada15c41b082d30d2a0c1413384eb09de13b4262860b06f20a7c1a184e908c61d7433783e7041610fc0cb807a8c170b4c07182370f1219bc390873708c613d21e8c46b0777102424c42e3849a0b8c35943b381c60de2143c25b050d05be1d9816f063e0e36194826d093204c422b83cf0776111c0e380d901421bba0b7c13108ae05bc041865e82df0ecc2fb860b02620cc400f83d3029205bc3778081026505be1d9860305a6187c1b0813108ae05bc130830482df0eec1dc838d02dd0ece098845700920f441d947618bfa15741b0862e8e9f0b6c19f413388ae04ca3a4c1ed0b2d05fe098817e8e4f04c40bf814881f3040407c80388ceb020c33a43a382460e8a38ec31f0d051be607d80388ddf06041b1430186ae0c02336c12b0cd91af600d80fb01591aa61e883df04dd10460f6878087670eec1d983b887cb04941308770877f10441ac846a876f0efc1f283b68d0b1a142a5c1f903da152a347c5ad03da1652342c58f03ea15321ffc3ff074d19f6073854c8cf706842254673825e00e2331c1fd0ac519460cf867a8c9716dc1fd87488bd7049410086548bcf0d5438d4035806a192a2f2c0350e9d009601a8024818700d4061417f806a05fa042c035010903de01a80f6826b00d409a4181806a06022f0c0350cf9177e01a8662853700d414d45db806a1be22ecc0350ce516ae01a86508b2700d4347421b806a086a01cc035007114e61ab82bf02ae151a285c06303ae1af227ec1ed0b410ff61c683fc885f0b7419f43f383f215621e5c1f90abd0e462448560863316241ab8548858317dc1ab8562853f0de414f837a857f0d5c1a7835509f90af62c0861b081211aa15dc06d052f067c0e3429587a2) (q (ReplayFast.packedGroup 6 0x2da0f5c3570c9611aa05bc1e5016e07aa0e9c36103a6081c0ba8437086a118c23281b1040a0c1423d837b02d60eb4115c41d09e6145416284aa838f049420541c580b61c1206ac193087e102c0938778816f035405b41c1891206fe012857e836f13e435983e508f5066e022862282db081c007847b057205b20bec46308de0eba0b6c20708f21a4c23d843508c611940d8840302d60d041bb837905ce0a740b684fa81bb1bf433280d781ae112406e416d81c61b32007c00d001e06da0acc3850e25051e32d814681e70de4079837680031e5c06484b5094e013c260800100f9051e126839f05c60e6c151834308660e1411584f508ee05ac268812882670c0c26286b30cde0ad4133846308ca0f9c275834709d104860ba869308f6118c29182b9098d013e3a8849d0ebe0b5c0d9804f05d103662bd824d0add033e1d6847a80f70a04137404b809616ec0f685a30bbe1b82025c07b009611441eb84b7019e16d42d981330b5a0364009801f04de169c1a281210b5d04ce228863307b616da06cc4510d9e12dc2d6845107ae16cc2da85b70b4e1e9408a811901b215aa090c263078a093413e40cf80f6012c06784510bd6118206cc3db0ccd03460fc8560819f033c00c870f00961144113808100721e6c3c084890e2e1802067c04b044e0204095845f0b7e0f6c0ac404b8096033c2ad81f90b61033e02585b103da07dc05ec599015300942bc404b809616e4054813301b102a603d85b50e1e16bc1b083170b4e02f400f80ab0cae034405440bd810202a633985b6809702a414b804a8153012c099845701520d840be843506020c1a054c749010b00943b8404b809610b4054804b00f602141e583610786048413181f90aa2007c0e2801f0156037c1bc834109b5021602580bd010902a6025842d0096021422c827100f602a4067801f0aba09641ec8288819f0f2c05e836103f2154434783c7024102f622c83f28153012c042845902da173417a83f28097021422c844300f608c405e804b0152180c0a3801f088a19640cd81bf03821262054c04b003e01ec06783610e2e071c2ca84390d2a0f4403683410152015436141c786c2007c22281c70cb201b40df86950bea07061ee815983020522067c4590096007c138807b0e92071c0de860b0bc2092414483dd0c01012e22c804b0c2e17543018555078a096a025c45900f6033c2f985ff0ba207b412687890b3a1914036867f00aa012a067c3c3019e0d840e08717024201b4131859102b2071a067c4590b961d242f6824d004a178205ec085017a01ec00f844304621164067871708820bec2cd83d903ee0e8c2b442fb86c2007c0e3806d0d2a0ec42f840bd80f6021422180bd046301a436f40bd810a116405e85f30c1a17fc2e8836105fa08961a08402817b116405e81590e921c5c2ca86f50b21056600c84450cb200e41128158817b116403d80cf06c21c5c0e0806d015202ac05e81c70806166a0e3c07b0335070634a85c88337111432c80ab03821be2067c5fd09320f54336408580f6021406781c7085a0f2c00f81f90a96067c0cd81c58ac202042a7419b815616ac0e280df0076080420d40cf810a007c0cd807b038e08c403483090d7a033c01c879b0ced08c6138823106c21c5c17d85950d2a0c06036866085f7007c1c9819f0f36196401c80fb0156191c03683dd0d2a17d2118c01f0bda1d240cf879b0cb200e407d85cf0155021603d826f010a10ac0cd807b04de02142eb806906ae08c416882fa846308c430b85d50c060f141318361024108c603d830104920c242f08361060e1c5c03682310dcd17862ff86c70aed175e2eb86170baa180c2fb81470f4a067c3cd861b022a046432c81810b0200e4204862a8baf175c3a483610e2e1c8c2c8870104b5175e0cf879b0cb200e400c80fb015a02ac02a806d004a13dc10085d706c21dca2ebc5cb0bfe17b42bb83c7049a0464321419b8336175c2e6855d83f215722ebc07b04de0214215c3f30a96067c215442d83f2158a215c361085a01b40e2820108561e0a17ac1f905e9066e03d819b003e17340e381ed0b36067c3cd865900721af407d8069015617c42e7c06d0efd173600f83b187b219b20cdc07b04de02140cd85fd0c2218342e78361062f0f1c12dc2630241066e1d883090932048c1ea819b04b60c5a1d8c07b093209bc04283b10e9210e638b86e687770f5424c43b187aa067c3cd86590072060400c864885eb155c34786b28243048417a434588a20216041808486570d3c2f34309877618b217ec2d304ea1b0206ec0dd03cd06ee14f83450c6d012e0cf80a9014e0704025803881eb06ec1bd40eb86be1cf204dc1ed0b3501ee03d80eb0c321c3c302809b065e175c131832b0bf20bf4113409b81d616ec03d870f0c0a026c07a861f0c3217e419485d704c60f1c036808101420c2421c83b1024a07dc22f858281eb03d411bc1f90ac903d62fc82310d59026e07585bb0e1e0b840fc83310aca03d404d81ed046e168a07ac01f0b7603d404085cd0c92060430e45cd87ba187222fc11d0bc2050a07ac0a501ea1c0c35640eb81d6114422f807b0c0e198419285fb065e1734131832b05fa17ba2f5c3db0c11147e1b0862f0ac1117e28f806d01d60cac192807b08be1e242f9445f8a3e01b4075832b065e117c1b085eb0b93) (ReplayFast.packedGroup 6 0x58a033c001009e0c7c025805b85c207e40fb805b00ce0b041e8858080cf0d841038193039a1a7c262840b03de074c102878308f603c41d6806680b70fcc1848576809f012c00082e103f207dc18c83d10acd012635484e4800301243b78000809301243a68000809307e412d800100920004244804f0116016c208408b8a3e156202dc001091212dc138825b0096016c00f83df0db20a2c152808b059d016e0fb826d00b61224300404f80021044000825b089e118435481cd040e013c042c06d0a09013e18a80d706210126208804f03ee0124244851e80930124197805b804a081c2b781c706c21acc23d8263082a0ef42be404f864a02142ac4001800216b40f6859503f2155c01280fe8003013c2dc825b03a2064c29285a50b52023406a8201041e085c10a858f00020d84169816f0d2a1acc03b80f3031e0d1c1a182250ad616cc06c81190392197421f82e508c6196c1cd84f507921c32000c04f04b6000406a820f0b1e080402d80cf831e15aa02dc1fd01aa16e40e881930a4a16942d4808d019e16cc06c81190cba037402d82e506820d1c1a181c90dc60e7206ec1190b5e085410b81d1032614942d480f306b611cc07180dd036a169c03680f481c707140e881930a4a169406c811901ba12a424e84ef099e0994071812881eb0c4437e82610b6a038e1e186c881bb0f2417140d58b72074429285a50b52023427c850501aa0d840b786b30cde01e423d83ad08c605ac079871109aa04a206ac5b903a2141429285a50b52023406a80dd069201940e2865d0c7e002401640dd8ad616e40e881930a4a16942d4854d02ee16cc06c802d00b60b5c0e2807d0cba0e5421f846708c607fc271871081ab16e40e88505032614942d285a9011a033c2d9811901b2197402d802c813708e404d837c80eb081c1b080750ef5013e02780cb83f2158c0fb816d0b0103261b283b2813705a40cd404f84b60734103804b0816013c26281f700ea1d242bb802507e501d610381ef001e0d840e9809b040a1acc23d80f104c6019e0b58120809f0c0c12d81cd011a01d40278067071a081c0f78763001e1d440e2802c808b03c411c804506f9019e03382470cb901d6181825b039a1d8c036820703de003c0fc8193000202340648273019607dc2bd856d03da15a406e857d07860e0c06c802d00b60b5c03a873701aa10fc078817d01e90366033850c81970c0c10381ef039a1d8c00781f70ada151c201846906820d441ac81c50f5200b41d080670d61032610381cd03de1d8c06481f70af603642b6856f00fa03ec08d80e2819307dc0a3409b840e0d8409986b308f61a4c1d681b08003000404d85ad03da16540fc80250aad026e000825b013616e40e880cb066216bc0b786b30a9a06dc10780c8819716e40e885250b4a16a40c9808d06060c8c2d38159022a05ec2d9824d0d76046c2a6807d005a1a44064c0250b1d01f602d80ca805b12a4251849d098601f4016802b01921cfc231871082f7103c0bb854d00ca18fc12483bb075105662dc85250b4a16a40d4806500ce016c2a681770b660f2412682e302b20e6a0bbc40f024611ac1a8835902ee1c6a04dc001013605ea0b6c02509f9026e04d833104e6096c1038193039a1a7c000808d098a07bc0b6826b0cba091c116426b839a081c0f784c504e6064c34f8067045b08b40e98133040a03c434c422d87e600943a4416d839a013c1b0816c8137026c000817b83f207b42b180250b4105de1c486690931026e191830304b6000404681f9009e05dc123809b03da05ea04dc1cd0ec60574046826b045a016c16b82eb049a026a135c1a70e5d091e08d809b8aba009404d422d840e07bc0714177840e07340f7876303f20c8c181819303da06a4033805b02ee05ea0f7c2b9056e11ea0bdc551004a16420bbc15d011a05dc1e481ef004a15720bbc0e30482091c1cd85c281c7081c0078177005a00ac1b280e3019205d411c846302f6137438841778d2e01f2027c1cd0ec6081c2078177001e069c2358341038a0324176807d0012013c25f4177839a1d8c103800f032606a4033805b08d60d04064807d02ee12fa000c0010b5a03fe0fb85748003096c0c9808d000207dc2d485a50a4a16e40e880ff066216bc139836102de1acc34a807900ee09ac2d981190352019c0db821501e60d1c1a182e50392196c1ce826707ee13c20dbc36109f211ec0db83ad045909ae2dc81d106c21a5403c816f0d6614942d483d9036e085411280f2836f0d8427c847b036e0eb42da40ff8b7214942d285a90646169c06785b302320f24126865d0ae60e6c171806700b60fe41a181c8819f07f42a6840306a20d6438d83890932047c334400184b602342b582070816033c191856f0ad6081c0e6840b019e0c0c09281f90a8e15c429081ed0ad21d8c0a3857b000203fc2be829105320b741a8833f08d60c342098295084a0ee20a3c56f0ad607e42a381cd0ae214842b6840b0ec605b4201836506820d640e2879700fa130c25c8499024e0a1c2be40cf866215dc13983610d66033c09940ff860604942b885210ad600042be8455093203fc1e7826b0f510006093844d0dca000207dc3c9028d022e07d808a84b7012c2c381f904b615242b381ed004a161212dc1f70b0d09661898478846315340fe86850ad6068c1e88153069e)))) (q (q (ReplayFast.packedGroup 6 0x8d4016409b836206cc093862880af0f6408f80f480a300942be404980ae0144047402b8056012403f81f7057a07e41604049818200ae236811b0092026c015848903ae04842c681130c010486228808d0c69026e101809b0b4101262458048823711b411a848b00050226044810d039503fe23382590d2103ee1ec80f587160e92015c02b0c3611b411a8543091e0002015c02b046a11b4245800081b70f3406d40f388ae1c9a070c3d301c103c622c867481d70ae41154049863a0122071c45702fd038619186d68023004432f40dd88a6194206dc3870745036622b81c280b3118c232843500b1035e22c86a2819f006405640c1891e186a05ec4570d8901fe236823505c2000a03ec3590179016639a86d4801b09ec13f83c704d100161a8842e800700343b380c1000a000400685b101b616b429a80630a4a16942d480030b1e1a14233820f0422084c0f9856b02ee16cc08d807d093a12fc25a80ed012a01fc0474003801a16b400080db018200141008535000608942d98119019d000e2d880630e420bb402c800901c2005c33e81df0a4a169405c80dd000503060028201001a16b43b385b7000216c406d853500c614942d285a9080a0d041a48347068615340d486d3032210dc21d843d032a161c355858f01b208940f281e70cb216cc0a680b50302094c126864b0a2e169c27a83dd07c60fdc38d83eb0596105421840bd881a11aa002c00d0ece00342d885ad0002036c06b80bd069214d403187210b6e045429285a5034a03042c7846703e61c7c23c856b0c820dd4204817b02c602542d9814d000a01f424f81e2818316c41a4854d022a14942d280010a6a077c11285b3023604642b581ff0812030426f8587094201bc28240bd800214d42d8806301b61c842db81150a4a169417482ed00b2069421a800908f20d9400b80e70a9a038c2c781f30ad619042048163029a078c25084c90179005e176837d012a010439d82770592005c25884fe81c7077c00485250b4a02e407180038806000a071c0e101b901f60ce839500f9000e2d98119000503860048249022a14942d285a907c6012c31385b281bb0d641a8871a81b714d40ed866b091216e206bc00d000214d42d885ad0ece035a06cc1950a4a16942b581ff0e52137c2d982530a2d035e03185250b4a16e420281a90da610dc21e81970d2619bc355836506ea1b7404780070e49030e01e80928183164c0c4862a817b0b5416b80ae817710040ab8162801b00340f68781013707e40fb81c1072101d60b48622805b0034000802b83f207dc0f6852d0a5e00943c0400d819600342f781f70af20e34000853d03b207b42cc80630a52170402c84050eb61b0c176843505aa0024015858b0ec601c42838174805707dc2bc81f90ab614a42e085dd000214f42c9803b0942142438c847901c20d9a006c00103b2019c00681f903ee00b429685570aa6151c07786dd0a1603ac03a8341068e1ca42ae802b040e064c2058239007e03640b4862880eb07642ab850b00da018c07786dd0aa60324202875b06fa0de436182ed000a0b4421a804104ee0d6c1f98551095a1a3410483ca805b07dc0008067001a00b41a0807507a215d203ac1f703b2026c103840b0ec607bc03a80ef0dba018c11c803f0cba05a4002862880eb00041a0807481370d042018343068e07dc04d802b07a215ea015c1d901de1ce4031850b0dba00ac06c81a9017a082c12886ab01760e5401e8471087d02f60ec80630352036407787390a161b7401f80bb086a1a9412840bb8db61aac00b8395095e10fc23184e8805710f40cb86db0d56094c24e84af097e005c015807f80fe00f204dc34103ee000403ac3d10a5d00b60f681f700020764033800d017a06ac103840b0ec6026c077853b038a01d401680bb0a65026e06482b3013500b60c982b30a7e036401640bd8002076406481ed018214cc05e8594818300040ec80c9018214c405e8588818307dc0cf8659018215d4344863b030a008c1e8835906a21d2c0a9840102c9030606481f7000200940ec852f017b03bc36e850b080a1d6c00282508177100c1ac8351004a07dc0ec852f0f52101424c8389022a19a2045c46506be11e2033c245048216f43558536801b0034293850b0a39000600085bb03f215942dd805b83ee07b42c180250b45000600085b1009f07e40fb81ed017a156a025c38907fd0006027874d009e0004045804b00b60b6c3ba405b80b607ac033408b80d208c2025c08b00020ca4136804f0b4e16e4025858703a216bc1b085250b4a16a405d80df053e0dec2db82c70186085c10a80c10ef216d43ae83cf082a04b41dc40d587920cf2061c36109f21414337847b00f205ac3bc40bb809e012c04585af01760002060c3c704c60c2c18281af0eb102ee2c380bb041e163c0608230817716e40e883610a4a16942d484f90a0a1c54337847b00f2163c21a846308ca05ac06083050a9a098c37f81bb045602ec1bb405b88d607ac24c840700b5022e000831f0092013c000831f0d0608c2033c35500b71c6c2a681fd0d0a15ac0a9808a809f0004027848903f207dc0f6857f0f02030c2b040498092113c190830f0c620f5c06d836d05220d3c12e82f8809f019c0278001009607e40fb80d50d06016a06ac5470d0a0f4429c82bf0117100424c8187023a) (q (ReplayFast.packedGroup 6 0x6248800081df0dcc19840e586e60cca068c373093103261b982ce809f0e0402740758206013a02dc32d009d01161bf804e807f0b34027402d892e013a013c327009d0096243804e800311fc247800080171cb41b9800b08da000424885e28017178c23f85e88007063437440018002000c015861f03ee07b40fc876d004a1682001c0e50003000422e810f000614d4068800b06ae0d3c19580750a9a1a140fe856b02a6126408985870da604540c380ba8017002c001845d07a211ac2b5849903e607f4203858f0a9a009c325400b8006117420185b30002043c02a83d108d615ac1fa849902321a6c3c284250da606142c3400380b608dc02d804f005a03bc000810f0e72002c01f845d0006107c0fb81f90d0a0f441a0834f057e14e406484990312044c18c840b040e049c11c80450c45044e0cf80b680b700b401f845d00b617e41ab81f707a2160a02dc00306ae11740fb83d1009e00b401f805a805b00040168544821f076c0ec8534821703e409786a70c9d03b604480ec81f705dc3d040cf8202033a079c17b003e03ca078c44908860bbc17880cd015a00642ed85d8819b110c22480f90202087c2ec40cb81f202aa04dc17f013502a62e38691025201bc399409b82ee19ea04ac21b03cd02260cb80190bb5013e02787310b61016611d803500a3020432a404d810200e201dc18b009900762cf85b7033a02a40d1861d0e6212341b9861b003a07440ed858d0a8208640a380f1017a18041b083170076041c07d85d28077123430d81d103b616342a0821902be025427b841308860ab200ec59f0b6e00ec028848d03460e4c085810f022205fc0f2821b047605140a1801d02c901461c5860e8077067430e859f0b6e02a40d281a302e601443a084e1029a066c3988373007607f42b0870b0e9e08741b7403b8b1a064c2f185c50366016408b81fd0ac21c2c100821b00761c7404d854080b31b4c02a80ca80a301442a081a30bc6171402c815d02fa080410d8219007616340c9811300be180404d81b280b30694246861b0e6215041c983f50afe104c08c82ab0d3606cc300836100b2163410c869d028e05dc04440598da601cc02a8429060d01460d2848d0c361cc40d183f5019a180402c858d0432051c0be810d02321a6c028405987260fd402c820102fa057408c84130da607f415880550d5e15820bec18f0afd033616c80cd0895016629585c506c2141403c84f90cde11ec0928433086a1194231816b060a09841d6817501d613cc1e0805906ed03361c9831f02fa1a040b683830f0d02a60d1861d07ea0a641f783f1028e163437680a9040200ec0a680cd0e6206bc0e881190d3606cc300836109f219bc23d8433086a05ac1cc83c9002106ce16c817d089506be246861a834b0d541a787428063086c01c8031047d067624185b6833707dc0fe85b70a321582065c291004e07f42b040518196014206ec0dd00a1065e3d18050817b02f402840db81b6014203dc3ab00f506463bb805081c7038c02840e181c20142079c0f300a106261fe8050826b04d402841858eae01420c0c6a100a105fe1c78050826304c4028417d88aa01420bdc3d300a105de22b805082eb0ee40284171875610820b6c3ab0c4105a61d5827082cb0eac1f040ed86c60142061c3ab08b50036125800c80c303b4061405f80c21432028c05100be124c303412d803e020c096864f01f1057e28d868901f1056617982f7015901462da81f703f207b42af80510b39051e10c828e826703f400f83230159027e07c809f0c9d009e05a8026825b0c8c37b41218bb608fa060c1a30432048434e4095834604ac06080010432195c040809700ff00d411f405f8c2a017c24885b480e308640af405f86e607e40fb855f0afa102431685f300fe11fc30c404b8492012a020c4670c71001e1a481d500be0254047863f0e421b541bc812d04ee01040388007053a095427384bb0966126c1b48215083104b61a486ca824304ac11940e58ece16e206ec105076d0366233875481a3000c2dd402d80561174016846d03f214b411a81f7061214ba065c19f01b1030622981468153086c376407580c601742d683570a990046183830500f2004202dc57506ae02e407785710ada07b42b4846b019a0cd416d80b5067e0d6c1bc829f069a140c252846302ea11e42b382010de501661508396804b00942b2403f807e01640fc805b0ac900fe0eb81ed026600fc0548075007f00fc06e806d00c6023a054c48101c900fe01f847f01a100fe01f807581de12040fb80a8807f05640ae80cb0016030411c8481025a04840e786dd09f201c401f807482b311fc2df40cd8e8e03341fd857e819711f4065414d8e8a1c1c1fd860e828f08a40e140c18182016410081f703da160c0c785a2826711fc2cf412d88fe1632060c1ed03ee07e423f80c10ac104862ee80ef0e710246088844a80cf114c27b405983f201fc02c81ed07690166096802b03ba01fc1b982e1011a018c0fb80670122123c30785e30ac215fc02c835302421d1c05a81330402081c0f3819f0b190486090856082670cd404682e100ce018c23c81710d561d6c39b833704a60d2c1c2878b0a0104b61c9807f091e07e40fb85610e8204861a9846a823700942cf40f583f215840f681f7018306fc2cf402d805a123c2a0402d88da) (ReplayFast.packedGroup 6 0x60c11f802503e6020c2cf402981ea1cc42db400d81ea16dc39880f50b6e03f4006815d005208fc01a818b017e02cc024c1f30b3d00a6015861b00061634100802903e6006410d859e801b00ac30d80f50b6e000c2c6804903a2120c30e800f0c0204cc2e9831f0bea064c07e808d01721714295802503060804014850509f2022c00980190436167c23380d90e3e01040b581fb03c60fa435f814f09ae1364276800d028d012607a85b701fa033c053802b0c3603d42db80030b1a074403680fd0a0a08040c1823f017e034c01a404781ea16da015c48d0b6e1174015877c80870d5c1a783550346010c14d4045829a11aa021c15b016d00fe395800f0e6100ee00180c08073069403b4017802e16b424885f4802f005c012803903e61e4a01cc1df000200de00e862c802f00042db400781ce0d24031819303aa001c02f8016805f057c08b80530996078402480c7016100561248014805b049408684f9040207a2014c1d1010a029200ac16b0792035435f827f04f200541d681f0804f07542e3816b0d2201bc0cc805f041a00dc20b80a8804b00042bf401b8246011c0b340038086000c09e8061013a015a001c70f0036000c0178169025600a401a8149004a0b8402181070212047c01383dd005a0134067821f045e05e40b8829304be0324142402d825600a401a8149004e0f74012801b000601e40368097047e088c30e82bb0c01009e021811f020e01cc012801b000601e4036812b005200d40a483c1005e117408a8165090a109c01380ad00aa00b437882bb067500b62fe86b90b95009e07c823d02f1006e0958029006a0524039845d008600bc08f8089025600a401a8043000601d4056802505c201ac038811d004e00940958029006a01d4056807900aa1914124801b037a08fa001c12b004a0b84039845d0072000c077802c8073010c08f809f025600a401a814900e600bc22e816500b608fc10082230432180430e87150b3d00960128043020a0164324402984420142012c02f008604fc03f812d07ba05a404a8329004a0a1401c8029019e01a401d8219007b167c0fa85608077040411f40298bb603241538028807300bc096816906520a1401f85db008a00a634084f6804b0ca41ec83dd025a010c09c813f078209240d0828304ae041c08e80250052088c0334029825a00bc02181150052040407c85db02f210540f286530c2617f43ce859a805300f4034802900760482013c0810aed00960178075004e0abc0ac8069009e00a4012837100760a642ed803902e205e204ac07f07ba17d2044c02d02c902060f98596804f01d401380ac80ff010c08f802f00e6117403f40798c9e032a039c48d008601cc2ea81050006186a039c70f04e6010c0178073010200d403c80a1091a047c324807f8922059203cc48d00fe01e407c864d00e6025c06680fd00ea180c2b1827302de17dc30d83d5055101fe0398273008604540178019028202642ed86710342176408f84430c220aa43d285f680f3010c0398081006a09cc017807f091a01e4324407f815a125402180550c06047408f85810c221adc2fb80690cc501e608f816480e7193c07c80610156089c039802d0c3501ce11380430c9e03e403080a504e603bc17080690cf21bba030c043026e00642ed86548087010c030812f01f201cc055801902760482039c061025e03e404081b900fd013607c80cf009a029a030c0590216050c02bc0190241010e02b809f047e176c00c804280af04ac02c40438256050a019c6b50ba500be09880e3005e02240a1402f805e00cc07180ed026205dc0d080bd01ae088c0bf80dd08460a641f6804302ee0644078846a80870b7c04d402f834204d200dc01f01e6006c27b8169021e176a008c05702d9003e236800f08ba0252007c00f0402081c107807900c201cc10a82170f2a0d8423a8303048612440618377008600bc28980d10bea007423581a507c610743ae843502a60b0c00840d180860b4c17382750021030e2488341018615841a485f500ef0074235407381a214d2021c04306f101861b0807303aa003c07481b500f2085410b847500c201da03cc00f06c201e40ea807301d20c1c18581b5086a0eb43ae40e9887a06b4183407980f211b422e800f041e081c100816f0f2a025424885410ac2030e07e823f0107068c04140798356003c107820704021e5422e830306c211b40618095034601e4068c4910a8101e624881e503ce17d400e81110d1611ac225834105e20bbc3d38378801f0744007403d803e0ca4056400f86c2003c1ae866f08f61a4c03c843503620c140b583ad007a01de01784d3025100f61b0866f08ca003c181824308f6118c1ae80790d2606c40b58435060a0eb4075837706f6049420a826102ea0f0403b80d1007a03a413f82a1024e044c281834d049e1282021c04306ed03461b0866f08f610d4231830504ce13b4287841c815f04c407d4031874e111c08680470061025600080d0810700d40c580b3012900de2338199097a12843a984c9067207d4057401b810601d405581a10036176c01b4047808e050a005c1550802058a003c00b000d057e005862482a7002c3bc414780160a32093c00b0949045e00584fa805f002c0174113801613d2087c03f0509001e073800682070d5c394400387ba000a01dc1010075))) (q (ReplayFast.packedGroup 4 0x36002803c80170f1c2e94005808e1cc400585410056186c0ed82350026167c01d858d032600dc2fa806303520454015861b00321874009859f007616340078601001615040ed823501721714295811b004a005c08c82e10e420034307807d0036011400a800506d600d200dc34106a20bb40258742802b011405a800505ba00b41ad836b028605140c08479010e0f6403d820101ca144418a401380161504015861b03b6006430e82350b8a14ac38f80130b1a171c06c8041024a005408a81f3004a19040138143028a183c1ec801b00410056007860103b6171c2e2852b0da607cc02a8063004a17d4081835705b20c6c30782ff002a174a009c19500161504015861b03b607cc01280230352015403185f506ae00bc06f80f70c9e04bc036809300261a1a011c23500161504015861b03b6006430e81f30c82009408a81a7009208fc2f282010bb61d1c38a80230c0205840d0845905ba0242024c0df01ee023c036864e805f08d40128641047e031401185da8033120c023400d80c610d423182eb0e6e0024017400b8056186c00680f50b6e000c2c681d1032600a402a84830c3a003c30081a9022a013410084f9024a01240a180190146007c10d859f03e603fc01282dd00160efa024c0f50b6e00d4320821d0091013607a85b701fa) (q (ReplayFast.packedGroup 3 0xc2c64009800a158407a800b0bea07f4004400b801a077c00e804308d50026015861b01ea1904012800d0b6e002c398803b0b1a00142b080650692197431f82e9022a092400480110ba61aec307874102ce058c0a880308023045407a8641001e15042958273003e050c0928708801700ac30d80f50b6e003c2a08731000a15841e083c70016174c2fa806506921b440fe81150c82052a007c0110bea003407a85b70076163400285610056186c2e2852b033a1874398800f000d0046015861b001a03d42db803b0b1a07540ef80050ac2007423581a5032601740fe80250c8206a40ab84cc801700ac30d80110015) (ReplayFast.packedGroup 2 0x1000a1584006800901ea16dc057802b0c36000c2a0858d03aa00a402e81fd004a190432e811501761dac0ef85c50a56001c01c85f4800700ac30d80f50b6e000c2c68009000a158400585f50e6200fc032860103fa18fc012824901b60384019860e801300ac30d800f0a82002407a81d10b6e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1930405 : (runProg 5 (evenMask 217) (s1930405,get4 s1930405 0) p1930405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h56 h58 h59 h64 h66 h81 h84 h92 h122 h125 h126 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1930405 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1553,(R u126 Z2788 126),(R Z4143 u56 56)⟩,⟨Z525,Z1854,(R u128 (R u126 Z3293 126) 128),Z525⟩,⟨Z801,(R Z2169 u122 122),Z3745,Z801⟩,⟨(R u84 Z1215 84),Z2483,Z4014,(R u84 Z1215 84)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1585,Z2853,(R (R Z189 u66 66) u67 67)⟩,⟨Z581,(R u37 Z1910 37),Z3322,Z581⟩,⟨(R u81 Z897 81),Z2257,Z3901,(R u81 Z897 81)⟩,⟨(R u121 (R u81 Z1276 81) 121),(R Z2588 u122 122),Z4062,(R u121 (R u81 Z1276 81) 121)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R u1 Z1666 1) 37),(R u121 Z2936 121),(R u7 Z341 7)⟩,⟨(R Z701 u94 94),(R u101 (R u71 Z2000 71) 101),Z3425,(R Z701 u94 94)⟩,⟨(R u84 Z1012 84),Z2329,(R Z3956 u56 56),(R u84 Z1012 84)⟩,⟨(R Z1388 u92 92),Z2647,Z4089,(R Z1388 u92 92)⟩⟩,⟨⟨(R u26 Z454 26),Z1765,(R (R Z3102 u92 92) u122 122),(R u26 Z454 26)⟩,⟨Z764,Z2117,Z3603,Z764⟩,⟨(R Z1123 u94 94),Z2388,(R Z3976 u56 56),(R Z1123 u94 94)⟩,⟨(R u30 Z1457 30),Z2694,Z4121,(R u30 Z1457 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1562,(R u126 Z2794 126),(R Z4149 u56 56)⟩,⟨(R (R Z541 u67 67) u73 73),Z1868,(R u128 (R u126 Z3301 126) 128),(R (R Z541 u67 67) u73 73)⟩,⟨(R u81 (R u65 Z845 65) 81),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3753,(R u81 (R u65 Z845 65) 81)⟩,⟨Z1224,(R u121 Z2519 121),Z4041,Z1224⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1592,(R u128 Z2893 128),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z596 u92 92),(R u101 Z1936 101),Z3327,(R Z596 u92 92)⟩,⟨(R (R Z940 u17 17) u20 20),Z2264,Z3925,(R (R Z940 u17 17) u20 20)⟩,⟨(R (R (R u26 Z1312 26) u58 58) u154 154),(R Z2593 u122 122),Z4068,(R (R (R u26 Z1312 26) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z362 71),Z1712,(R u121 Z2944 121),(R u71 Z362 71)⟩,⟨(R u7 Z710 7),(R Z2034 u56 56),Z3445,(R u7 Z710 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2342,Z3963,(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1392 u92 92),Z2661,Z4105,(R Z1392 u92 92)⟩⟩,⟨⟨Z479,Z1791,(R u128 (R u126 Z3198 126) 128),Z479⟩,⟨Z773,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3642,Z773⟩,⟨(R u7 Z1135 7),Z2408,Z4001,(R u7 Z1135 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u37 Z2716 37),Z4130,(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1568,(R u126 Z2799 126),Z4155⟩,⟨(R (R Z570 u44 44) u140 140),(R u101 Z1891 101),(R u128 (R u126 Z3305 126) 128),(R (R Z570 u44 44) u140 140)⟩,⟨(R u81 (R u65 Z856 65) 81),Z2218,Z3823,(R u81 (R u65 Z856 65) 81)⟩,⟨Z1235,(R u121 (R u81 Z2532 81) 121),Z4053,Z1235⟩⟩,⟨⟨(R u71 Z320 71),Z1603,Z2908,(R u71 Z320 71)⟩,⟨(R Z623 u5 5),(R u101 Z1941 101),Z3359,(R Z623 u5 5)⟩,⟨(R u84 Z952 84),Z2270,Z3943,(R u84 Z952 84)⟩,⟨(R (R Z1363 u59 59) u155 155),(R (R Z2618 u59 59) u179 179),Z4072,(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z398 1),Z1729,(R u121 Z3029 121),(R u1 Z398 1)⟩,⟨(R u71 Z739 71),Z2064,Z3501,(R u71 Z739 71)⟩,⟨Z1051,(R u126 Z2365 126),Z3968,Z1051⟩,⟨(R u26 Z1398 26),(R u84 Z2682 84),Z4109,(R u26 Z1398 26)⟩⟩,⟨⟨Z499,(R (R Z1817 u67 67) u97 97),Z3227,Z499⟩,⟨Z778,Z2150,Z3661,Z778⟩,⟨(R u71 Z1169 71),Z2434,Z4006,(R u71 Z1169 71)⟩,⟨(R u30 Z1503 30),(R u101 Z2736 101),Z4134,(R u30 Z1503 30)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1580,Z2821,Z4161⟩,⟨Z574,(R u101 Z1901 101),(R u128 Z3315 128),Z574⟩,⟨(R u26 Z882 26),Z2222,Z3866,(R u26 Z882 26)⟩,⟨(R u57 Z1248 57),(R (R Z2563 u58 58) u178 178),Z4058,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1631 u64 64) u160 160),(R u57 Z2926 57),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z652,(R u37 (R u7 Z1974 7) 37),Z3386,Z652⟩,⟨(R u84 Z1000 84),(R u37 Z2291 37),Z3950,(R u84 Z1000 84)⟩,⟨Z1384,Z2643,Z4076,Z1384⟩⟩,⟨⟨Z444,Z1752,(R u121 Z3041 121),Z444⟩,⟨(R u71 Z748 71),(R u121 Z2093 121),Z3524,(R u71 Z748 71)⟩,⟨(R u81 Z1060 81),(R u126 Z2375 126),Z3972,(R u81 Z1060 81)⟩,⟨(R u26 Z1407 26),(R u84 Z2689 84),Z4115,(R u26 Z1407 26)⟩⟩,⟨⟨Z512,(R (R Z1839 u44 44) u164 164),(R (R (R Z3234 u59 59) u64 64) u191 191),Z512⟩,⟨Z790,(R Z2164 u122 122),Z3668,Z790⟩,⟨Z1177,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4010,Z1177⟩,⟨(R u30 (R u26 Z1512 26) 30),Z2772,Z4139,(R u30 (R u26 Z1512 26) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1557,(R u126 Z2790 126),Z4144⟩,⟨Z529,Z1856,(R u128 (R u126 Z3294 126) 128),Z529⟩,⟨Z803,Z2170,Z3746,Z803⟩,⟨(R u84 Z1219 84),(R u57 Z2490 57),Z4016,(R u84 Z1219 84)⟩⟩,⟨⟨Z287,Z1586,Z2856,Z287⟩,⟨Z587,(R u37 Z1913 37),Z3323,Z587⟩,⟨(R u84 Z903 84),Z2258,Z3905,(R u84 Z903 84)⟩,⟨(R u121 (R u81 Z1279 81) 121),(R Z2589 u122 122),Z4064,(R u121 (R u81 Z1279 81) 121)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u1 Z1672 1) 37),(R u121 Z2937 121),(R u7 Z343 7)⟩,⟨(R Z703 u94 94),Z2022,Z3427,(R Z703 u94 94)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2330,Z3957,(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1389 u92 92),Z2649,Z4091,(R Z1389 u92 92)⟩⟩,⟨⟨(R u26 Z456 26),Z1773,(R u57 Z3116 57),(R u26 Z456 26)⟩,⟨Z768,Z2126,Z3604,Z768⟩,⟨(R Z1124 u94 94),Z2389,Z3977,(R Z1124 u94 94)⟩,⟨(R Z1473 u157 157),Z2700,(R Z4124 u56 56),(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1563,Z2795,Z4150⟩,⟨(R (R Z545 u67 67) u73 73),Z1869,(R u128 (R u126 Z3302 126) 128),(R (R Z545 u67 67) u73 73)⟩,⟨(R u81 (R u65 Z847 65) 81),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3756,(R u81 (R u65 Z847 65) 81)⟩,⟨(R u84 Z1225 84),(R u121 (R u81 Z2523 81) 121),Z4043,(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 Z304 7),Z1594,(R u128 Z2896 128),(R u7 Z304 7)⟩,⟨(R Z597 u92 92),(R u101 Z1937 101),Z3328,(R Z597 u92 92)⟩,⟨(R u84 (R u81 Z945 81) 84),Z2265,(R Z3931 u56 56),(R u84 (R u81 Z945 81) 84)⟩,⟨Z1341,Z2594,Z4069,Z1341⟩⟩,⟨⟨(R u71 Z365 71),Z1723,(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 Z365 71)⟩,⟨(R u7 Z723 7),Z2049,Z3449,(R u7 Z723 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2353 u62 62),Z3964,(R (R u84 Z1022 84) u92 92)⟩,⟨Z1393,Z2674,Z4106,Z1393⟩⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1799,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,⟨Z774,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3644,Z774⟩,⟨(R u7 Z1148 7),Z2421,Z4002,(R u7 Z1148 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z2722 u181 181),Z4131,(R (R Z1498 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨Z141,Z1569,Z2802,Z4157⟩,⟨(R (R Z571 u44 44) u140 140),(R u101 Z1892 101),(R u128 (R u126 Z3306 126) 128),(R (R Z571 u44 44) u140 140)⟩,⟨(R u81 Z859 81),Z2219,Z3824,(R u81 Z859 81)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2541,Z4055,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1604,(R u57 Z2923 57),(R u71 Z321 71)⟩,⟨Z628,(R u37 (R u7 Z1962 7) 37),Z3382,Z628⟩,⟨(R u81 Z958 81),Z2275,Z3944,(R u81 Z958 81)⟩,⟨(R (R Z1364 u59 59) u155 155),Z2632,Z4073,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R Z410 u137 137),Z1732,(R u121 Z3038 121),(R Z410 u137 137)⟩,⟨(R u71 Z742 71),(R u57 Z2067 57),Z3505,(R u71 Z742 71)⟩,⟨(R u81 Z1054 81),(R u126 Z2371 126),Z3969,(R u81 Z1054 81)⟩,⟨Z1401,(R u84 Z2683 84),(R Z4110 u56 56),Z1401⟩⟩,⟨⟨Z503,Z1818,Z3231,Z503⟩,⟨Z779,Z2154,Z3663,Z779⟩,⟨(R u71 Z1171 71),Z2435,Z4007,(R u71 Z1171 71)⟩,⟨(R u30 (R u26 Z1505 26) 30),(R Z2748 u125 125),Z4135,(R u30 (R u26 Z1505 26) 30)⟩⟩⟩,⟨⟨⟨Z185,Z1581,Z2824,(R Z4162 u56 56)⟩,⟨Z576,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3318,Z576⟩,⟨(R u26 Z884 26),Z2251,Z3868,(R u26 Z884 26)⟩,⟨(R u57 Z1251 57),(R (R Z2565 u58 58) u178 178),Z4059,(R u57 Z1251 57)⟩⟩,⟨⟨Z334,(R u128 Z1641 128),(R u57 Z2927 57),Z334⟩,⟨(R u30 Z668 30),(R u101 (R u71 Z1988 71) 101),Z3388,(R u30 Z668 30)⟩,⟨(R u84 Z1002 84),(R u101 Z2313 101),Z3951,(R u84 Z1002 84)⟩,⟨Z1385,Z2644,Z4078,Z1385⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z1760 u66 66) u97 97),Z3050,(R u26 Z450 26)⟩,⟨(R u71 Z749 71),(R u121 Z2096 121),Z3545,(R u71 Z749 71)⟩,⟨(R u81 Z1067 81),Z2382,Z3973,(R u81 Z1067 81)⟩,⟨(R u26 Z1410 26),(R u84 Z2691 84),Z4117,(R u26 Z1410 26)⟩⟩,⟨⟨Z514,(R (R Z1840 u44 44) u164 164),(R (R (R Z3236 u59 59) u64 64) u191 191),Z514⟩,⟨Z795,(R Z2166 u122 122),Z3670,Z795⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4011,(R (R Z1205 u20 20) u56 56)⟩,⟨(R u30 Z1514 30),(R u126 Z2781 126),Z4140,(R u30 Z1514 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1559,Z2792,Z4146⟩,⟨Z538,Z1866,(R u128 Z3299 128),Z538⟩,⟨(R u81 (R u65 Z840 65) 81),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3750,(R u81 (R u65 Z840 65) 81)⟩,⟨(R u84 Z1220 84),(R u57 Z2493 57),Z4034,(R u84 Z1220 84)⟩⟩,⟨⟨Z293,Z1590,(R u128 Z2887 128),Z293⟩,⟨(R Z593 u92 92),(R u101 Z1932 101),Z3324,(R Z593 u92 92)⟩,⟨Z917,Z2259,Z3909,Z917⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z2591 u122 122),Z4065,(R u30 (R u26 Z1293 26) 30)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 (R u1 Z1677 1) 37),(R u121 Z2938 121),(R u7 Z344 7)⟩,⟨(R Z704 u94 94),Z2026,Z3430,(R Z704 u94 94)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2333,Z3959,(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1390 u92 92),Z2650,(R Z4095 u56 56),(R Z1390 u92 92)⟩⟩,⟨⟨(R u26 Z459 26),Z1787,(R u57 Z3117 57),(R u26 Z459 26)⟩,⟨Z770,Z2135,Z3613,Z770⟩,⟨(R Z1126 u94 94),Z2392,Z3979,(R Z1126 u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u37 Z2703 37),(R Z4125 u56 56),(R (R Z1495 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1565,(R u126 Z2796 126),Z4153⟩,⟨Z546,(R u37 (R Z1888 u5 5) 37),(R u128 (R u126 Z3303 126) 128),Z546⟩,⟨(R u81 (R u65 Z849 65) 81),Z2201,Z3820,(R u81 (R u65 Z849 65) 81)⟩,⟨(R u84 Z1226 84),(R u121 Z2525 121),(R Z4046 u56 56),(R u84 Z1226 84)⟩⟩,⟨⟨(R u7 Z314 7),Z1595,(R u128 Z2900 128),(R u7 Z314 7)⟩,⟨(R Z598 u92 92),(R u101 Z1939 101),Z3351,(R Z598 u92 92)⟩,⟨(R u84 (R u81 Z947 81) 84),Z2267,Z3939,(R u84 (R u81 Z947 81) 84)⟩,⟨Z1353,Z2613,Z4070,Z1353⟩⟩,⟨⟨Z386,Z1726,(R u121 Z3027 121),Z386⟩,⟨(R u71 Z733 71),Z2055,Z3469,(R u71 Z733 71)⟩,⟨Z1023,(R Z2354 u62 62),Z3965,Z1023⟩,⟨(R u26 Z1395 26),(R u84 Z2677 84),Z4107,(R u26 Z1395 26)⟩⟩,⟨⟨Z493,(R (R Z1813 u67 67) u97 97),Z3211,Z493⟩,⟨Z776,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3645,Z776⟩,⟨(R u71 Z1163 71),Z2432,Z4003,(R u71 Z1163 71)⟩,⟨(R u30 (R u26 Z1501 26) 30),(R u101 Z2729 101),Z4132,(R u30 (R u26 Z1501 26) 30)⟩⟩⟩,⟨⟨⟨Z159,Z1571,Z2806,(R Z4158 u56 56)⟩,⟨(R (R Z572 u44 44) u140 140),(R u101 Z1895 101),(R u128 Z3308 128),(R (R Z572 u44 44) u140 140)⟩,⟨Z864,Z2220,Z3825,Z864⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2551,Z4056,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z331 71),Z1606,(R u57 Z2924 57),(R u71 Z331 71)⟩,⟨Z635,(R u37 (R u7 Z1971 7) 37),Z3384,Z635⟩,⟨Z961,Z2276,Z3945,Z961⟩,⟨(R (R Z1365 u59 59) u155 155),Z2641,Z4074,(R (R Z1365 u59 59) u155 155)⟩⟩,⟨⟨Z440,Z1735,(R u121 Z3039 121),Z440⟩,⟨(R u71 Z745 71),(R u57 Z2070 57),Z3506,(R u71 Z745 71)⟩,⟨(R u81 Z1056 81),(R u126 Z2372 126),Z3970,(R u81 Z1056 81)⟩,⟨Z1404,(R u84 Z2686 84),Z4111,Z1404⟩⟩,⟨⟨Z505,Z1819,(R (R (R Z3232 u59 59) u64 64) u191 191),Z505⟩,⟨Z785,Z2156,Z3665,Z785⟩,⟨(R u71 Z1172 71),Z2439,Z4008,(R u71 Z1172 71)⟩,⟨(R u30 (R u26 Z1506 26) 30),Z2753,(R Z4136 u56 56),(R u30 (R u26 Z1506 26) 30)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1582,(R Z2829 u56 56),(R Z4164 u56 56)⟩,⟨Z577,(R u37 Z1906 37),Z3319,Z577⟩,⟨(R u84 (R u81 Z891 81) 84),Z2252,Z3895,(R u84 (R u81 Z891 81) 84)⟩,⟨(R u57 Z1254 57),(R (R Z2566 u58 58) u178 178),Z4060,(R u57 Z1254 57)⟩⟩,⟨⟨(R u7 Z339 7),(R u128 Z1642 128),(R u57 Z2928 57),(R u7 Z339 7)⟩,⟨Z691,(R u101 (R u71 Z1997 71) 101),Z3390,Z691⟩,⟨(R u84 Z1008 84),(R u101 Z2317 101),Z3953,(R u84 Z1008 84)⟩,⟨Z1386,Z2645,Z4085,Z1386⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z1761 u66 66) u97 97),Z3052,(R u26 Z452 26)⟩,⟨(R u71 Z751 71),(R u121 Z2102 121),Z3551,(R u71 Z751 71)⟩,⟨Z1076,Z2383,Z3974,Z1076⟩,⟨Z1413,(R u84 Z2692 84),Z4118,Z1413⟩⟩,⟨⟨Z515,(R (R Z1842 u44 44) u164 164),(R u128 (R u126 Z3291 126) 128),Z515⟩,⟨Z796,(R Z2167 u122 122),Z3689,Z796⟩,⟨(R u84 Z1209 84),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4012,(R u84 Z1209 84)⟩,⟨(R u30 (R u26 Z1517 26) 30),Z2783,Z4141,(R u30 (R u26 Z1517 26) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1560,(R u126 Z2793 126),Z4148⟩,⟨(R (R Z540 u67 67) u73 73),Z1867,(R u128 Z3300 128),(R (R Z540 u67 67) u73 73)⟩,⟨(R u81 (R u65 Z843 65) 81),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3752,(R u81 (R u65 Z843 65) 81)⟩,⟨(R u84 Z1221 84),(R u121 Z2516 121),Z4035,(R u84 Z1221 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1591,(R u128 Z2890 128),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z595 u92 92),(R u101 Z1933 101),Z3325,(R Z595 u92 92)⟩,⟨Z935,Z2262,Z3921,Z935⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z2592 u122 122),Z4067,(R u30 (R u26 Z1305 26) 30)⟩⟩,⟨⟨(R u71 Z361 71),(R u37 (R u1 Z1678 1) 37),(R u121 Z2943 121),(R u71 Z361 71)⟩,⟨(R u7 Z707 7),Z2029,Z3443,(R u7 Z707 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2340,Z3961,(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1391 u92 92),Z2655,Z4104,(R Z1391 u92 92)⟩⟩,⟨⟨(R u26 Z460 26),Z1788,(R u57 Z3118 57),(R u26 Z460 26)⟩,⟨Z771,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3632,Z771⟩,⟨(R Z1128 u94 94),Z2404,Z4000,(R Z1128 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u37 Z2712 37),Z4127,(R (R Z1496 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1566,(R u126 Z2797 126),(R Z4154 u56 56)⟩,⟨(R (R Z569 u44 44) u140 140),(R u101 Z1889 101),(R u128 (R u126 Z3304 126) 128),(R (R Z569 u44 44) u140 140)⟩,⟨(R u81 (R u65 Z853 65) 81),Z2217,Z3821,(R u81 (R u65 Z853 65) 81)⟩,⟨(R u84 Z1227 84),(R u121 (R u81 Z2529 81) 121),Z4050,(R u84 Z1227 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1597,(R u128 Z2903 128),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z621 u5 5),(R u101 Z1940 101),Z3352,(R Z621 u5 5)⟩,⟨(R u84 Z948 84),Z2269,Z3941,(R u84 Z948 84)⟩,⟨Z1358,(R (R Z2615 u59 59) u179 179),Z4071,Z1358⟩⟩,⟨⟨(R u1 Z389 1),Z1727,(R u121 Z3028 121),(R u1 Z389 1)⟩,⟨(R u71 Z736 71),Z2061,Z3500,(R u71 Z736 71)⟩,⟨(R (R Z1046 u5 5) u17 17),(R u126 Z2361 126),Z3966,(R (R Z1046 u5 5) u17 17)⟩,⟨(R u26 Z1397 26),(R u84 Z2680 84),Z4108,(R u26 Z1397 26)⟩⟩,⟨⟨Z496,(R (R Z1814 u67 67) u97 97),Z3225,Z496⟩,⟨Z777,Z2144,Z3651,Z777⟩,⟨(R u71 Z1165 71),Z2433,Z4005,(R u71 Z1165 71)⟩,⟨(R u30 Z1502 30),(R u101 Z2732 101),Z4133,(R u30 Z1502 30)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z1572,Z2817,Z4159⟩,⟨Z573,(R u101 Z1896 101),(R u128 Z3310 128),Z573⟩,⟨(R u26 Z881 26),Z2221,Z3854,(R u26 Z881 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z2562 u58 58) u178 178),Z4057,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u71 Z332 71),(R u30 Z1609 30),(R u57 Z2925 57),(R u71 Z332 71)⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 (R u7 Z1973 7) 37),Z3385,(R (R Z647 u69 69) u73 73)⟩,⟨(R u84 Z999 84),(R u37 Z2278 37),Z3946,(R u84 Z999 84)⟩,⟨(R (R Z1366 u59 59) u155 155),Z2642,(R Z4075 u56 56),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u26 Z443 26),Z1749,(R u121 Z3040 121),(R u26 Z443 26)⟩,⟨(R u71 Z746 71),(R u57 Z2074 57),Z3521,(R u71 Z746 71)⟩,⟨Z1058,(R u126 Z2374 126),Z3971,Z1058⟩,⟨(R u26 Z1406 26),(R u84 Z2688 84),Z4113,(R u26 Z1406 26)⟩⟩,⟨⟨Z509,Z1831,(R (R (R Z3233 u59 59) u64 64) u191 191),Z509⟩,⟨Z787,Z2161,Z3666,Z787⟩,⟨(R u71 Z1175 71),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4009,(R u71 Z1175 71)⟩,⟨(R u30 (R u26 Z1511 26) 30),Z2760,Z4137,(R u30 (R u26 Z1511 26) 30)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z1584,Z2833,Z4166⟩,⟨Z579,(R u37 Z1907 37),Z3321,Z579⟩,⟨(R u84 (R u81 Z894 81) 84),Z2253,Z3897,(R u84 (R u81 Z894 81) 84)⟩,⟨(R u121 Z1274 121),(R (R Z2567 u58 58) u178 178),(R Z4061 u56 56),(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1653 u92 92) u94 94),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u7 Z340 7)⟩,⟨(R Z699 u94 94),(R u101 (R u71 Z1999 71) 101),Z3424,(R Z699 u94 94)⟩,⟨(R u84 Z1009 84),(R Z2325 u125 125),Z3954,(R u84 Z1009 84)⟩,⟨Z1387,Z2646,Z4087,Z1387⟩⟩,⟨⟨Z453,(R (R Z1763 u66 66) u97 97),(R u128 Z3095 128),Z453⟩,⟨Z758,(R (R Z2112 u73 73) u97 97),Z3601,Z758⟩,⟨Z1121,Z2385,Z3975,Z1121⟩,⟨Z1447,(R u84 Z2693 84),Z4119,Z1447⟩⟩,⟨⟨Z519,(R (R Z1844 u44 44) u164 164),(R u128 (R u126 Z3292 126) 128),Z519⟩,⟨Z798,(R Z2168 u122 122),Z3696,Z798⟩,⟨(R u84 Z1213 84),(R u128 Z2475 128),(R Z4013 u56 56),(R u84 Z1213 84)⟩,⟨(R (R u30 Z1524 30) u62 62),(R u126 Z2784 126),Z4142,(R (R u30 Z1524 30) u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1930405 ok1930405)
