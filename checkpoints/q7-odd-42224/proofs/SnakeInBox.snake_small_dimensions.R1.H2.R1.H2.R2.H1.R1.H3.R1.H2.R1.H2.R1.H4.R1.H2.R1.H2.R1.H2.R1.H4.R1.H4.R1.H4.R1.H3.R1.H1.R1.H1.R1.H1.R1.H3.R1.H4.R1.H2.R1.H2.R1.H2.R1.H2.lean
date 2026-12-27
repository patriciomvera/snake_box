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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126456051843126) (lf 155653) (lf 155653)) (lf 127554490237064) (lf 15906480269) (lf 15906676909)) (node (node (lf 1812111379) (lf 123159664394326) (lf 1812111379) (lf 1812111379)) (lf 450611) (lf 118211661586583) (lf 8523833403)) (node (lf 1269787) (lf 35738356211743) (lf 121510330736797) (lf 3277089)) (node (lf 53330676293657) (lf 116561924391109) (lf 8707908163813707907236) (lf 13422362631))) (node (node (node (lf 9739988966106397196292) (lf 109964048269376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417261) (lf 6510223377) (lf 1144045712696983758)) (node (lf 5704491029) (lf 1499191) (lf 119311441666201) (lf 17114783935)) (node (lf 2214830101) (lf 106115691405471) (lf 123710025195679) (lf 3211583)) (node (lf 123705863905425) (lf 44535120437257) (lf 8781695141208057757862) (lf 10201194520))) (node (node (node (lf 385041) (lf 15435874371) (lf 385041) (lf 385041)) (lf 1433647) (lf 119861130461395) (lf 1007715)) (node (lf 47832446984211) (lf 9076653868811560468630) (lf 8255152219) (lf 3187075)) (node (lf 4228128799) (lf 9371806279240076607646) (lf 53332622835744) (lf 3342667)) (node (lf 6778298373) (lf 8560262142083443769480) (lf 128108608659657) (lf 13892812828))) (node (node (node (lf 3288473609) (lf 15033172047) (lf 3288473609) (lf 3288473609)) (lf 8781505959783715651750) (lf 121510599237781) (lf 16712130775)) (node (lf 252219172996677640) (lf 104466155454634) (lf 53332555767837) (lf 3211535)) (node (lf 14966579351) (lf 811075) (lf 1892579) (lf 3342691)) (node (lf 12282355879) (lf 7315529805) (lf 15906726115) (lf 117659287601196)))) (node (node (node (node (lf 4630585349) (lf 12482797626) (lf 4630585349) (lf 4630585349)) (lf 1342104577880981547) (lf 778319) (lf 7449960551)) (node (node (lf 15944596496403) (lf 139652339056726) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 9076798002144061571222) (lf 1941725)) (node (lf 10404369013426501156891) (lf 34638576148527) (lf 1826911) (lf 3227943)) (node (lf 87046201075363972919820304) (lf 56630687899719) (lf 1892455) (lf 15033171975))) (node (node (node (lf 13490069641) (lf 117660629778496) (lf 13490069641) (lf 13490069641)) (lf 3020201997) (lf 1008921229322190992) (lf 7449976937)) (node (lf 10470228117) (lf 279253966913945622) (lf 136903762026697) (lf 1148553160883421374)) (node (lf 86322065875085) (lf 140200686117047) (lf 8265145767599913156766) (lf 3178821)) (node (lf 1368229) (lf 468418346611146760) (lf 1908841) (lf 123155503644696))) (node (node (node (lf 1302673) (lf 13893173320) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 51132995510293) (lf 811059)) (node (lf 100615985504407) (lf 66524816023607) (lf 14967087323) (lf 3260675)) (node (lf 4228112407) (lf 4362592289) (lf 15101305041) (lf 3342675)) (node (lf 15369347237) (lf 876635) (lf 15638257865) (lf 125354795368476))) (node (node (node (lf 5436219409) (lf 15435874383) (lf 5436219409) (lf 5436219409)) (lf 4362477613) (lf 972894631594852500) (lf 17114783927)) (node (lf 88520954929289) (lf 532539) (lf 12839352759550854397980) (lf 3326223)) (node (lf 18144022470681) (lf 55531042054213) (lf 55531981545509) (lf 3309935)) (node (lf 11208532105) (lf 5167947789) (lf 1941613) (lf 136350985551916)))) (node (node (node (node (lf 73735) (lf 116560715481146) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 1827023) (lf 7449927727)) (node (node (lf 46731190509587) (lf 139653010145376) (lf 46731190509587) (lf 46731190509587)) (lf 1532083) (lf 123709622509781) (lf 69827243663423)) (node (lf 120409073885339) (lf 69823216705567) (lf 53332690001951) (lf 3309867)) (node (lf 106113677910169) (lf 127008023060679) (lf 495453140528414790) (lf 17046683655))) (node (node (node (lf 9887797112474236461060) (lf 136352327729216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130304007577741) (lf 5704933395) (lf 7449944113)) (node (lf 1237015) (lf 105015642742935) (lf 123709622395033) (lf 17114800321)) (node (lf 720662262378037388) (lf 105015911309471) (lf 1843297) (lf 3227975)) (node (lf 1400999) (lf 128107132035269) (lf 8121032807) (lf 139648178307096))) (node (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 414377900465750036) (lf 2023635)) (node (lf 100066162573463) (lf 8120639513) (lf 14967070875) (lf 3350935)) (node (lf 10805829787) (lf 292768064398032928) (lf 6913040483) (lf 3162463)) (node (lf 1324087980348203014) (lf 1925325) (lf 16712016073) (lf 100067101294636))) (node (node (node (lf 10805715081) (lf 17046683727) (lf 10805715081) (lf 10805715081)) (lf 11879702701) (lf 47834326425623) (lf 9372063017957162926262)) (node (lf 119307280490633) (lf 3959791645) (lf 14832853205) (lf 3277079)) (node (lf 53330676293663) (lf 46734412128261) (lf 486445941139456036) (lf 3219847)) (node (lf 15637733513) (lf 14832771277) (lf 7315693613) (lf 12214362166)))) (node (node (node (node (lf 1122313) (lf 126456320278586) (lf 1122313) (lf 1122313)) (lf 12550791339) (lf 6510223437) (lf 110621361574202983892762670)) (node (node (lf 1677893637) (lf 136354877866086) (lf 1677893637) (lf 1677893637)) (lf 466981) (lf 123709622509769) (lf 69827176546366)) (node (lf 1286173) (lf 96114251527134608856825886) (lf 105784551419033653416149022) (lf 3244349)) (node (lf 123705863938201) (lf 1646665) (lf 128108608413863) (lf 102264782405656))) (node (node (node (lf 112160656195725) (lf 14227767363) (lf 112160656195725) (lf 112160656195725)) (lf 8707655931444491223180) (lf 102157552558725185994768402) (lf 60480388137008)) (node (lf 30238650343447) (lf 1107989974220161190) (lf 9150593986187843141784) (lf 1843393)) (node (lf 990879889489035404) (lf 140200551833775) (lf 53332555735073) (lf 3195211)) (node (lf 1017911383730471076) (lf 8560262142083443769540) (lf 7047258185) (lf 105563585773596))) (node (node (node (lf 1140957193) (lf 14227767375) (lf 1140957193) (lf 1140957193)) (lf 16040452267) (lf 119311307530389) (lf 1728691)) (node (lf 18143619751945) (lf 4228341787) (lf 53332555817045) (lf 3326217)) (node (lf 10671579287) (lf 106115624206496) (lf 15504023779) (lf 3293535)) (node (lf 1892519) (lf 128657491869900) (lf 7449960547) (lf 109962706092076))) (node (node (node (lf 14027071633) (lf 125358553464916) (lf 14027071633) (lf 14027071633)) (lf 106114751766673) (lf 47834259308566) (lf 16712016089)) (node (lf 972865490711134356) (lf 1423172670513840156) (lf 123709890928797) (lf 3277083)) (node (lf 53328528777233) (lf 117111747322053) (lf 130307766132933) (lf 11543085063)) (node (lf 15637815433) (lf 15906480325) (lf 15906726117) (lf 116560447045686))))) (node (node (node (node (node (lf 1161964988953313284) (lf 136351656640566) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 127555161342088) (lf 1695823) (lf 15906480301)) (node (node (lf 1812127763) (lf 125358687682646) (lf 1812127763) (lf 1812127763)) (lf 483379) (lf 122609976533143) (lf 8255266875)) (node (lf 50031738707987) (lf 69823350956087) (lf 14832803997) (lf 3326241)) (node (lf 53330676293649) (lf 125358017413317) (lf 1044961022799544484) (lf 1695751))) (node (node (node (lf 9740205138888510980100) (lf 12885549120) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3020251173) (lf 101553310987325458780586000) (lf 1076488969238724782)) (node (lf 5704425477) (lf 34638307680279) (lf 136903762043033) (lf 17114718431)) (node (lf 6241394717) (lf 140200686117051) (lf 140202699612375) (lf 3277119)) (node (lf 123708011454617) (lf 468418346611163204) (lf 9076843046387410583718) (lf 13892780056))) (node (node (node (lf 253959) (lf 16643981379) (lf 253959) (lf 253959)) (lf 3288719399) (lf 1744981) (lf 1007699)) (node (lf 47832447049751) (lf 4362543159) (lf 8255168603) (lf 3195139)) (node (lf 6375612447) (lf 1581121) (lf 53332488618016) (lf 3178833)) (node (lf 1315106069726666756) (lf 8560262142083443753096) (lf 15638257893) (lf 116558702215196))) (node (node (node (lf 5435957257) (lf 15034081376) (lf 5435957257) (lf 5435957257)) (lf 1450033) (lf 121510330671253) (lf 16712130743)) (node (lf 88520954929301) (lf 104466155454618) (lf 53332555702301) (lf 3244303)) (node (lf 14966841503) (lf 1613893) (lf 1925347) (lf 3178861)) (node (lf 15503646887) (lf 5436448781) (lf 15906726059) (lf 123156845821996)))) (node (node (node (node (lf 2483200005) (lf 109963645616186) (lf 2483200005) (lf 2483200005)) (lf 1342130966160048171) (lf 909391) (lf 8523735147)) (node (node (lf 1677893651) (lf 125359358771296) (lf 1677893651) (lf 1677893651)) (lf 3959840787) (lf 9076770979996205891734) (lf 1933532)) (node (lf 10404369013426501148690) (lf 34638576148511) (lf 53332690034775) (lf 3309863)) (node (lf 88521357631641) (lf 98530627489893313900199942) (lf 61029942616103) (lf 15301640199))) (node (node (node (lf 13490135177) (lf 123158187999296) (lf 13490135177) (lf 13490135177)) (lf 7315234853) (lf 1728595) (lf 7449976913)) (node (lf 14228324501) (lf 252231819058266134) (lf 119311307448473) (lf 2089209)) (node (lf 121506572230805) (lf 140200686117039) (lf 9371954918371161129118) (lf 3195205)) (node (lf 1400997) (lf 119310502125765) (lf 7047274597) (lf 125354526933016))) (node (node (node (lf 1433745) (lf 116561655005256) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 50583239802948) (lf 679987)) (node (lf 118208171548823) (lf 66524279136281) (lf 14832853203) (lf 3285391)) (node (lf 6375596055) (lf 35738356228145) (lf 15101272225) (lf 3178845)) (node (lf 15369347237) (lf 12175328519692063703106) (lf 136904835899593) (lf 126454307012636))) (node (node (node (lf 9731940489) (lf 15436734566) (lf 9731940489) (lf 9731940489)) (lf 3288702993) (lf 990909030104334484) (lf 16577781975)) (node (lf 119307817394327) (lf 4362559533) (lf 123709890978005) (lf 3178773)) (node (lf 53328528793629) (lf 46734143692805) (lf 57731139018789) (lf 3342703)) (node (lf 15637733541) (lf 7315628109) (lf 7315742821) (lf 139649520484396)))) (node (node (node (node (lf 188423) (lf 117660227125306) (lf 188423) (lf 188423)) (lf 12550774955) (lf 1958095) (lf 8523735087)) (node (node (lf 5704425491) (lf 126459138850916) (lf 5704425491) (lf 5704425491)) (lf 3825623061) (lf 119311441764553) (lf 69827243532351)) (node (lf 120409073901723) (lf 69823216672815) (lf 69825498701855) (lf 3178801)) (node (lf 123705863954585) (lf 117661570236615) (lf 495453140528414758) (lf 85772107743256))) (node (node (node (lf 9887797121270329483268) (lf 139650862661696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 130303739076749) (lf 6107619411) (lf 7449747505)) (node (lf 17044108140563) (lf 135802505322663) (lf 136904298930329) (lf 17114603713)) (node (lf 990879889489084564) (lf 140200551866551) (lf 53332690051153) (lf 3293511)) (node (lf 1466535) (lf 128107668906181) (lf 7047274569) (lf 94568469331996))) (node (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 50583239688212) (lf 2023603)) (node (lf 117658348617879) (lf 66524816023577) (lf 14698569883) (lf 3178761)) (node (lf 10805829783) (lf 12953575601) (lf 7181475939) (lf 3211615)) (node (lf 1324114368627269638) (lf 1794255) (lf 1117020816129425608) (lf 102266124582956))) (node (node (node (lf 11879456905) (lf 17047347326) (lf 11879456905) (lf 11879456905)) (lf 12953460911) (lf 52232641372183) (lf 2039929)) (node (lf 119307817394313) (lf 532525) (lf 121510733455517) (lf 3326231)) (node (lf 18143888220177) (lf 55531042021381) (lf 468429893160960036) (lf 3309947)) (node (lf 11879620745) (lf 15906513101) (lf 7315497005) (lf 109963377180726)))) (node (node (node (node (lf 13745036271621) (lf 136351925076026) (lf 13745036271621) (lf 13745036271621)) (lf 129205167055019) (lf 6510223433) (lf 140203773485287)) (node (node (lf 46730922074117) (lf 139653412798566) (lf 46730922074117) (lf 46730922074117)) (lf 466965) (lf 136904298930391) (lf 69827176415294)) (node (lf 51129505521691) (lf 96114251522628260181950494) (lf 105785658223678075989245982) (lf 3277117)) (node (lf 106113677893777) (lf 44535120453701) (lf 131407143526599) (lf 105563317338136))) (node (node (node (lf 112161729937549) (lf 14362001475) (lf 112161729937549) (lf 112161729937549)) (lf 1062946280693907596) (lf 14430150867) (lf 60480387940400)) (node (lf 47830836387863) (lf 1107989974220161174) (lf 9150593986187708924056) (lf 16711950529)) (node (lf 1302559) (lf 140200551833759) (lf 53332622934096) (lf 3244363)) (node (lf 1351717) (lf 7969930299079227113608) (lf 66527500738633) (lf 10469531676))) (node (node (node (lf 2214731789) (lf 14228774996) (lf 2214731789) (lf 2214731789)) (lf 12819226791) (lf 121510330785989) (lf 135255098540210)) (node (lf 252219172996694036) (lf 8254906427) (lf 53332555816989) (lf 3178765)) (node (lf 12819095707) (lf 565315) (lf 15772459235) (lf 3318163)) (node (lf 12282355879) (lf 1679437) (lf 8255299691) (lf 11543371820))) (node (node (node (lf 14027202705) (lf 126458065109076) (lf 14027202705) (lf 14027202705)) (lf 12953460881) (lf 51682885550102) (lf 136905708339416)) (node (lf 972861642219094152) (lf 1564735) (lf 15101305037) (lf 3326235)) (node (lf 53330676293661) (lf 125907840344261) (lf 130307497435301) (lf 12214255623)) (node (lf 96768164659336) (lf 13758931085) (lf 130307900350637) (lf 117659958689846))))) (node (node (node (node (node (lf 872488965) (lf 139650191573046) (lf 872488965) (lf 872488965)) (lf 127555161325704) (lf 663631) (lf 1067481769849749676)) (node (node (lf 3025491222364862709779) (lf 126458199326806) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 417811) (lf 9076798002144061571270) (lf 8255135803)) (node (lf 10404224882845128286226) (lf 69823350956079) (lf 14832738461) (lf 3178789)) (node (lf 87045020344130017658339344) (lf 125358554316997) (lf 1062975421309026468) (lf 14227767303))) (node (node (node (lf 10268844169) (lf 13893107776) (lf 10268844169) (lf 10268844169)) (lf 3288703013) (lf 123709085524113) (lf 1144045712696787118)) (node (lf 83418980732527781374738436) (lf 34638307581975) (lf 123709622493385) (lf 17114718399)) (node (lf 6241361941) (lf 106115691372719) (lf 122610245099679) (lf 3326271)) (node (lf 8264866511433774596240) (lf 468414498119122952) (lf 9076870068535266164902) (lf 116558433779736))) (node (node (node (lf 385055) (lf 17046683715) (lf 385055) (lf 385055)) (lf 4228259887) (lf 51132995625029) (lf 1007667)) (node (lf 84023517438318590189256710) (lf 3825655833) (lf 6376087579) (lf 3227907)) (node (lf 2080595991) (lf 4362592313) (lf 15101321433) (lf 3244369)) (node (lf 1417381) (lf 745549) (lf 136904835915977) (lf 117658213859356))) (node (node (node (lf 3288604689) (lf 15301640271) (lf 3288604689) (lf 3288604689)) (lf 3288719405) (lf 990910679573217476) (lf 17114783975)) (node (lf 84122774184073) (lf 104466155389082) (lf 51132995575837) (lf 3260687)) (node (lf 8191210140627843104918) (lf 46734412161093) (lf 1876069) (lf 3211631)) (node (lf 127005875364007) (lf 6241755205) (lf 16040943787) (lf 125355869110316)))) (node (node (node (node (lf 4630683653) (lf 12482895930) (lf 4630683653) (lf 4630683653)) (lf 1342130966965370923) (lf 1712335) (lf 7449960495)) (node (node (lf 46730922074131) (lf 126458870415456) (lf 46730922074131) (lf 46730922074131)) (lf 12550856883) (lf 9076798002144061472918) (lf 2089087)) (node (lf 102815008792731) (lf 69823216705591) (lf 69825498701915) (lf 3326247)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 61029808365639) (lf 15435874311))) (node (node (node (lf 109961364504713) (lf 125357211287616) (lf 109961364504713) (lf 109961364504713)) (lf 3984712917445207425036) (lf 5839167571) (lf 7449976881)) (node (lf 14228357269) (lf 279253966913847318) (lf 136903762026649) (lf 2089185)) (node (lf 121506572230797) (lf 140200686117023) (lf 9371954918370892693662) (lf 3227973)) (node (lf 1466533) (lf 128107668906183) (lf 66527500755045) (lf 126454038577176))) (node (node (node (lf 1695889) (lf 117661166649416) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 50583239802900) (lf 67076786634802)) (node (lf 118209782161559) (lf 4362543129) (lf 14832853147) (lf 3293443)) (node (lf 6375858207) (lf 35738356162593) (lf 8302034753247350751392) (lf 3195229)) (node (lf 1368103) (lf 1695949) (lf 16712016101) (lf 136349911810076))) (node (node (node (lf 10805715085) (lf 16643981391) (lf 10805715085) (lf 10805715085)) (lf 4362477585) (lf 990910679573102740) (lf 16577781943)) (node (lf 119307280507017) (lf 483373) (lf 15101305051) (lf 3211543)) (node (lf 35736342749209) (lf 55530236715013) (lf 59930162274341) (lf 3252619)) (node (lf 11879637129) (lf 3984911095072614285324) (lf 7315742765) (lf 102266795671606)))) (node (node (node (node (lf 319495) (lf 123157785346106) (lf 319495) (lf 319495)) (lf 15772000427) (lf 1712209) (lf 69826438324327)) (node (node (lf 1946361877) (lf 136354743648356) (lf 1946361877) (lf 1946361877)) (lf 417829) (lf 136903762043093) (lf 69826438225983)) (node (lf 119857371906203) (lf 69823216672799) (lf 69825364451415) (lf 3326257)) (node (lf 88521223381137) (lf 126457663258823) (lf 468430992672604198) (lf 94568200896536))) (node (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (lf 792728653582860428) (lf 5839151123) (lf 7315529777)) (node (lf 30238247673875) (lf 135802505322647) (lf 136903761928345) (lf 2040033)) (node (lf 990879889489084556) (lf 140200551866543) (lf 53332690051105) (lf 3342663)) (node (lf 1859751) (lf 128107668971721) (lf 66527500755017) (lf 100066027552796))) (node (node (node (lf 113261375897744) (lf 136352864600136) (lf 113261375897744) (lf 113261375897744)) (lf 11745452199) (lf 121510599237843) (lf 1859795)) (node (lf 117659959279767) (lf 1531963) (lf 999920078253867162) (lf 3211529)) (node (lf 12819112095) (lf 12953575585) (lf 7181492323) (lf 3244383)) (node (lf 1433767) (lf 1925327) (lf 1925227) (lf 105564659515436))) (node (node (node (lf 14026940553) (lf 117661971955796) (lf 14026940553) (lf 14026940553)) (lf 12953460909) (lf 51682885648454) (lf 16712130793)) (node (lf 720660063086346376) (lf 532509) (lf 14832853149) (lf 3195163)) (node (lf 35736342732825) (lf 97926090784102505085681668) (lf 486445941139210276) (lf 10200743943)) (node (lf 15637815461) (lf 14027432077) (lf 59930162339885) (lf 12214460470)))) (node (node (node (node (lf 40133852209157) (lf 139650460008506) (lf 40133852209157) (lf 40133852209157)) (lf 15772115115) (lf 53331750363153) (lf 131407411994799)) (node (node (lf 5704458261) (lf 139654620758136) (lf 5704458261) (lf 5704458261)) (lf 303125) (lf 123709622509721) (lf 69826371108926)) (node (lf 1946378261) (lf 106115691405495) (lf 123710025195735) (lf 3309885)) (node (lf 123705863938193) (lf 40136939708425) (lf 9076870068535266394310) (lf 10201096216))) (node (node (node (lf 112161730035853) (lf 15033172035) (lf 112161730035853) (lf 112161730035853)) (lf 1062944631225090188) (lf 14698586323) (lf 60480119504944)) (node (lf 47832447000599) (lf 1107986125593821334) (lf 1794139) (lf 139654621561024)) (node (lf 2214846491) (lf 9371810785588751483038) (lf 53332622934048) (lf 3260747)) (node (lf 3020201989) (lf 8560226109437932765320) (lf 8121032777) (lf 109961632350236))) (node (node (node (lf 5435957261) (lf 14362001487) (lf 5435957261) (lf 5435957261)) (lf 16040452263) (lf 121510330785941) (lf 17114800375)) (node (lf 252215324504653832) (lf 8254873627) (lf 51133398294557) (lf 3244301)) (node (lf 14966579355) (lf 581699) (lf 1876195) (lf 3342687)) (node (lf 15503581351) (lf 5436448837) (lf 4501501009324950700074) (lf 13892943916))) (node (node (node (lf 7674638256168252833928) (lf 136353669906516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 864788446912544912) (lf 119311441748167) (lf 8523833451)) (node (lf 972865490711134344) (lf 69823350956091) (lf 15101304989) (lf 3178785)) (node (lf 35736342700049) (lf 125908377215173) (lf 1062977070778040516) (lf 12482723847)) (node (lf 127555161342116) (lf 15906611405) (lf 15906726061) (lf 123157516910646))))) (node (node (node (node (node (lf 2483101701) (lf 105565599039546) (lf 2483101701) (lf 2483101701)) (lf 1400875) (lf 647239) (lf 1957999)) (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 8191327264458147414166) (lf 13946306040904549089338)) (node (lf 10404368998033204142098) (lf 69823350956063) (lf 8265136760400524181660) (lf 3211559)) (node (lf 87046200935750735069642768) (lf 1630279) (lf 1062977070777794724) (lf 14362001415))) (node (node (node (lf 110511187435657) (lf 116561118134336) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 1008921229322191048) (lf 1144045712428351662)) (node (lf 117108525703317) (lf 279253966913945638) (lf 123709622493337) (lf 17114587327)) (node (lf 3394345040695296950284) (lf 106115691372703) (lf 140202699612319) (lf 3350935)) (node (lf 8265006124671624741008) (lf 468418346611163144) (lf 9076870067985174806694) (lf 117657945423896))) (node (node (node (lf 9961593105864873607174) (lf 13422420040) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 46734814781461) (lf 811091)) (node (lf 84023517546408279781031942) (lf 8120639543) (lf 4501428942933745877018) (lf 3252619)) (node (lf 6375596059) (lf 4362592305) (lf 15101321377) (lf 3277139)) (node (lf 1876133) (lf 876621) (lf 16712016103) (lf 123155772080156))) (node (node (node (lf 5436088337) (lf 15302516836) (lf 5436088337) (lf 5436088337)) (lf 4362477615) (lf 990910679573217428) (lf 17114783959)) (node (lf 119307280507029) (lf 102816283967642) (lf 12839366271999406604316) (lf 3293455)) (node (lf 1318945) (lf 55530505183301) (lf 59930162520101) (lf 3285391)) (node (lf 11879637157) (lf 7315497029) (lf 1071986469458690218) (lf 126455380754476)))) (node (node (node (node (lf 4630814725) (lf 13893058618) (lf 4630814725) (lf 4630814725)) (lf 11745468587) (lf 1695943) (lf 8523735143)) (node (node (lf 1946329107) (lf 136354475212896) (lf 1946329107) (lf 1946329107)) (lf 1499315) (lf 9076798001593970114710) (lf 69827243663455)) (node (lf 120407194837147) (lf 69823216705583) (lf 69825498701911) (lf 3244331)) (node (lf 123705863954589) (lf 98531217821735768159698950) (lf 61029808136231) (lf 16643981319))) (node (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (lf 130303739125901) (lf 6107603027) (lf 7449944145)) (node (lf 116558702772373) (lf 100617327796375) (lf 136904298930377) (lf 2089153)) (node (lf 121506572181645) (lf 105015911309487) (lf 9371950412022486253726) (lf 3211591)) (node (lf 1859749) (lf 119310502125705) (lf 57731273498697) (lf 136349643374616))) (node (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 46734747664404) (lf 2023651)) (node (lf 118209782210711) (lf 8120705081) (lf 14967070931) (lf 3326211)) (node (lf 3468267126628559306774) (lf 4362477601) (lf 1859683) (lf 3277149)) (node (lf 56628540203047) (lf 1794253) (lf 15638241481) (lf 139648446742556))) (node (node (node (lf 11879456909) (lf 16644694136) (lf 11879456909) (lf 11879456909)) (lf 11215908654132681342992) (lf 1761367) (lf 16577650871)) (node (lf 119307817394325) (lf 483357) (lf 123709890977949) (lf 3227927)) (node (lf 53328528793625) (lf 55531042086981) (lf 486445941139456068) (lf 3187075)) (node (lf 15637815463) (lf 14027432133) (lf 7315693645) (lf 105565330604086)))) (node (node (node (node (lf 581639) (lf 125356808634426) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 46731190542357) (lf 139653278580836) (lf 46731190542357) (lf 46731190542357)) (lf 417813) (lf 119311441764505) (lf 69827176546398)) (node (lf 119859250970779) (lf 96111964126363120197550110) (lf 69825364418591) (lf 3195197)) (node (lf 106113677893785) (lf 126458200178887) (lf 495453140528185382) (lf 100065759117336))) (node (node (node (lf 112711552966797) (lf 1695811) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907620) (lf 6107586579) (lf 60480388137040)) (node (lf 47830433718291) (lf 855784546461073558) (lf 9150593986187843240136) (lf 2040001)) (node (lf 990878240020267148) (lf 140200551866527) (lf 53332689952801) (lf 3162443)) (node (lf 1859755) (lf 128107668906121) (lf 8121032805) (lf 102265050841116))) (node (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 119311307530437) (lf 1859763)) (node (lf 1253401) (lf 4228341803) (lf 1810525) (lf 3227913)) (node (lf 14966595743) (lf 12953460897) (lf 13060772241828668530754) (lf 3277151)) (node (lf 1499303) (lf 1925339) (lf 7449976939) (lf 11543273516))) (node (node (node (lf 11879587985) (lf 123159530176596) (lf 11879587985) (lf 11879587985)) (lf 11879686289) (lf 51682885648406) (lf 16712130777)) (node (lf 7969714099905612644488) (lf 368669) (lf 15101305045) (lf 3244315)) (node (lf 53328528777241) (lf 97926681079912863791333380) (lf 130307497681093) (lf 10469212167)) (node (lf 15637717129) (lf 14832738501) (lf 13429720636300764741676) (lf 13893025846)))) (node (node (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430763) (lf 5436416017) (lf 140203773452463)) (node (lf 1946329093) (lf 30789681315860) (lf 136903762043081) (lf 17114783967)) (node (lf 6241361947) (lf 106115691405487) (lf 140202833862875) (lf 3326269)) (node (lf 106113677861009) (lf 57729796874311) (lf 9076870068535266394278) (lf 109961363914776))) (node (node (node (lf 253969) (lf 15301640259) (lf 253969) (lf 253969)) (lf 1062946280693858444) (lf 14698602707) (lf 59380607877168)) (node (lf 30238650327059) (lf 1107989974220062870) (lf 6376104027) (lf 3162371)) (node (lf 2214846487) (lf 9371810785588483047582) (lf 436900847076114464) (lf 3293515)) (node (lf 6778363941) (lf 8560262138234951729288) (lf 136904835916005) (lf 10469629980))) (node (node (node (lf 2214731785) (lf 14362992726) (lf 2214731785) (lf 2214731785)) (lf 16040583343) (lf 121510599237829) (lf 16712130791)) (node (lf 252219172996694024) (lf 4501284809600976371738) (lf 53332555767885) (lf 3162383)) (node (lf 12819095703) (lf 680003) (lf 15772475619) (lf 3228003)) (node (lf 15503646887) (lf 6241787981) (lf 16040960235) (lf 116559775957036))) (node (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 119311441649815) (lf 8523833435)) (node (lf 972865490711117960) (lf 35738356211759) (lf 14832804045) (lf 3211553)) (node (lf 53328528744465) (lf 125908377247941) (lf 1062977070778040484) (lf 12885426183)) (node (lf 1044931881714614408) (lf 14832738445) (lf 15906676941) (lf 125356540198966))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a4e33780cf05752a460668486951f0a3410b82e0951b02744fd4a8b804a03d2544c5170a2a237a543c44708952a16284853a8da30f2c36887028dfb1bf40234a838a760e6c23a4a818cce1aa253fc047030a1bf636f876f0df929f633588d294f7072c2c34a79809601241a0448d8c1e2062243c4870ca2123253bc0b101f10c6618c86eb8dd6011a372c7670dc929d61f8842894e713341714a71902a2074287881294df0b1c168879694db0e141e14a6b87221212223c647088e15ca2c0c1cb0ab21602534c0cd091124ce15d82b9019224ca533c5b10b7a214a532c2fb0c0e1a62531c4cb09921212530c0cd094200ac07e48cd8c0e233252fc327064a015247ec27b11f90cee19c833b00a9297606680fc80fb009403e4a5b8142278252cc55b0afd295e216847894ab106c31f4a53816214242444a51885a26f2149c64b0526113a527c3690b7a23b2526c1c5042608d2525c213037129260148202948f10cc2858474948b00d40ca813894871dbc35f80028e5b1db43964a41848618e251fc2c70fdd28f604e80a1030928ee0158202947302c423c4a37816a037236bc76d0dad28d625a85d100560f0a519c48b091a10fc2954a3187fe00e2517c369112d28b62818a2b88d611b421d84b88e831d041e54a2989ae289e2f4868a944b0a041554a23895227da510c2f30fd5287e3288464943b124c4a34a1b8a06119a50cc43b0926119a50bc4f109a9285620e83a6942719542d34a1185a202740704a0f86d2113a506c4b50ba2282e01583be941316cc1b58a070b2218244594a078aaa22ca502c6430899280e05c80b511712806140829e93ff0da44ec49fd88360ea24fdc29f0c9611324fcc49f13ef174433d49f5817a0aa24f9c3890b2927c60eb88dc916309bc458804693df05dc2a149ed859a20ca370c6e1008d27ae1c489e98aa216424f3c0470e861dbc36f49e58c0626aa127c24f043d278e0ef82b893c310b422649df8d6a22424eec41b0a851cee39d83ca93b710b422549d98aa215ba4ebc5d1096a19ea4eac53501b5274e1b485b90ae927460c080da939f02844e548ed91da15ca4e6c36911e9272e27089c986d2114a4e3c36308a5271605882ba9387021c4e0c1bb053d26fe174881c937b027422749bb85de20724dcc0cd057526de17787ce936b098c1ac49b3880204e24d8c0e903f526be17687ea935b075c15c473d84ea08fa365c3cb0d961cf24d5c037047d26a610b823c934f15642e1898e918b064c46249a5819a0af24d1c5590cd60e442e085a29343170c0fe499f80260054155499789e2265a4cec60f0c79266e146831d05c5266626681148e47011c18d86eb8dca1d9c39140a58006029435f876f0dd5265e21e846a932b15641be85c10b05264e0648054932310f4232498f838e15fa4c6c55b0af91cde2b081d90b451b0636087370795262e307850f0d3926262a88570930f0aa415380c1039e22e24c2c7710d85260e1368981884218fa4bfc3970b920e4a4bec5df0c4a097c12c82e092f70e4449086550b4525e62eb85d90add25de0ae84d10a5525d6216847692e70e9403183a292e307340ef889912df15442c9496d8c8a1a6a4b5c197033220aa4b4c25d04a6080a4b3c275129d259618682a8928b12c44a2496392ae250402a49578422255a4b0c27306b2096c101495f86fa15f24aec60f0c6d256e1c8848e92b31adc3cd47398e720f2a4abc32f05c1255616189310f2d254e3f682ed0fa1254619a833700a9253e0e281fa929b084c173494b85f60b8a4a4c0a7128f140c21d8466928b066407b4943851a2506086833105c51b46368874092170c7c485492f8a1e1a6a0a8c15102ab0b8c1738155125d24fe1388054927b0ccc15d42b783b60cbc15b493b8d6a20aa16cc65508cd041616c8104865b0bcc17487d286570cac196805492731adc4104937863a0aea49ac5d1126124ce0ed80549263198c33d492f84ae0152496c1c7040124ae17987e8925315642be49278c0215fa492c5590b05248e0ef820092430e44335848a923f19ec48ec65f0cc20e5a48dc64f0afd24661be8582922f075c48ac28f0579244e14082c7053d24462a885ad0ae5243e17d8358921b08d411b84010071242e19080549203076c48083250ca60afa484c1d7120f0a3c15b49058aa215ca481c25102aa0152480c325056d23fe206840f078123f6139805491f708140d4820291f310f423348f787820efc1f7838491eb10b422748f38722168a478c2ef100d23be37686f58ee21bd2476c647089d23ae270845291d312d4255887c91cf1ab441548e5896a128444348e3861a1a6a470c6110c12237e02383cb0dc21dc439c48dd85720af40af80d291b712b433d48d98876122a46bc5cd0afd2356270817b0a79234e2ac85c30b3d23460ac80d0919f143c29e48cd8a121a5a465c5030d1523260ad84d4918f10ec24248c583420152461c04700461b7c3b786d2918300d411f48bf8e6a1ba602386d10dd122f61b1844e9177128c42648b98006011c36187710dc11b1e00186c58d8e1b1245bc0b1055122d61b788b380060f2c362876d0e751b3e00186d10d9d22c636f876f0e2522be05e8478915b073c30885929157030c2888301115311dc32582a8914f10642718542914b16c440048a386fa1192450c5b70b62224a44fc5b70ffd) (ReplayFast.packedGroup 6 0xe44440427984f223025d9c431089d2ec640b89a310152ebe09f814b0a790a2e1458bad886219325d5c5690c992ea62a9856e96f70a1c05c8b7a974f1ddc3dd88de964f1ce45b78b2711bd2e9639d873111be145c1c54ba38cda15840f1859e97032e041ac4ba1850e2e725cfc30d0d312e7618682de973710bc22546178c2e1a625ccc2630c712e5e3058698972b1014204853a97270d7c1ad844a9723267c3bd4b8f880a102c31b4b8d8ab217042bf4b8b96062d0c46f4b89810e22f25c3c17f170b007c070495b8cd6256a5c1c6090b212e064608a5e96ff15742c24b7d8c861a0c3428b4f0e812dee18582a8964b2c545928b798bde1ce25bbc08d0166036a5bac5ef0bd615b43a086cf0862023422749e78c7218fc12589e708452dce284869a96e3216c1ec4b6f862a0c4c3704b6d82de2dae0a480da841b1b1c387820c96d305e42a14ae78c7e2b9c21086e096cf2cec2268b65969e2d325b1c6c30d8e1b84306873a96c32cb414387f096bf136429e4b5d8026004406f4b5b8d5e1ae444848e791ce20ca5acc405081618f238ec0030e392d5e20284090a812d561f3845296a721c4357882296a3106426f853a969f11341f2844e969b1b2c3a784e696972cec36f86e50e961d5c28c842d11ea11341f284e696931b0c3834b47824611325a2cb3b0a312d0e1af835b089d2d06300868a967f1d4c28c4b3d8d022cc418880da82db05b40a580da967710bc25f844c967310bc26c8b378a1a131a59ac42d0862031e4c280c68d8b131436243118d02052c1884b338dbe1b8439486c30862113422783e506ed2cc60a081430d35062637e81888d8b020c3624b2f8816102434b4b2d86be0d843264b2b8c161a5a594c6810a260c42573c63f0c721064573430f8d020c3c593c6130d312c9658a857506de1ce2591c6070b3d2c862f7873a963f0bf45764b1d8d022c5a58dc659091d2c662e5849f0cf52c5e3078696962b17ac2a98570962710bc26c844c9623182c2f5863886230c4434d4b0f86f617042be4b0d84be1892585c5f90d152c2617d8aec960f20941ec4b058cba198c4024b038026004406e4af795ee122a580c3870c0e167257fc305060e1b3257ec5ef0c7d2bee34082fd125d05d60c081750f8d2be63fb83d895ef033c295848495eb025c270844c95e71a044974af18ab216fc2bf4aef875615f2576c68115c12bae2ce85a304ba1892574c4d909be1d0220bc41d082e2b62573c60b0e712b962ac863f0c7a17a4303857d0b3a0d8c571c38707452b86307869895bf1b34398838c95bb15442ca4adb82b6058c26a4ad98a1a144c46f4a139426123a56bc431016a021256ac43108992b4e35b8ad18d5620ca567c5f113a52b3620c88de9597122421f83d8959314241c38486958f000c388820a91df020c08388ef01892b1626286c492771adc49d48bf880e22fc1c74ac38b0615fc1fc83809583056406a4a77839a29dc1554abf8dd21d7255ec61b0abe179a55dc28d042607140eb81b90c9e0af415c80c9065e0154012827703f52ae618e8ab784ea0d6255ac487091219ac1ca4ab38ab6196a558c111133525fe14286c6923f0ff41fc846a923b0a3419982e08ee7154c32647718a1a22ca3b7c90b00aa0434172476d85220b9a3b3c0ff01ea125c06a47618cb211aa3afc28105511d6e14082a68b43168432785a48eb3103c48f4751881e25fa3a6c25f15611c9e207891c872f103c1cb4393881e0e4a1cac40f07290e3e203838e871b101c1c6438b880e0e2a1c7c35d071d0e361ae838c87170d741c547258e4e1c9238fc7270e3d1c5639387148e1b1c9c38647038e4e1c0a37dc7270df51bce39386f28db31c9c36c43cb8eb60f2a023c75b008d000e3ad80028e931d6c3ac47338eb61cca364c7670d91155e3b685568e131db438446ef8eda1bba398c76d0e611ce63b887388d871dc436147478ee21d32395c7710e551c5e3b887168dbf1dbc36f473f8ede1d42343c7730d0d155e3af85568dcf1d842ab44398e9210e2371c74708710f2e39f83ca808f1b9c02346df8dbe011a366c6e3008d000e36680028d931b240014ab18d4a177c3124a0986ca2822501c0131405258e1468962949f02745274a0786c2281a4bec41312f90546028815091870044461497b8cd625ea2c0c5c30b01285e21e8a16935317f44d449898b5a26224abc28d12ad0ade14682b692cb0a1c4b241d1802a07420e9c01503a510e61af84388aaf0d842ab437786b60dda30cc40b0c31146e204851a8a33102428c437586b60dd2011c011004500860088020871f005c1c7438d802e0e321c5c0170715108e2028422818f004c06340c58026031253ac40d14e92abe1998aa6885310342144427881a109a311c4130c4514ae208852a8c43104c310462588261892313c4130c4d14be208852e8a531044294452d882214b2095c12b133125de2088976955b183c4b74aab8cd60e442ce4aa9885a02f423b4a0b8722282a372c6e5008d261600189850dd92a9e33486a88dd71bac18b49258b862492552c64f0b092a8e2ac857e8d871b0c001493f80d222c2481c5090d5101de03b89028e0b09dc49f46bf8aba06e20e1c00303861afc3b78704954315c454fc649053d2a7610982e095370d8c2254a99842a06e2362c10700061b1437b4a97884a153254ac5090909)) (q (ReplayFast.packedGroup 6 0x2c455a4c678b4631960e6875a98c7029c2364c618cc227e262fc07f0d85317617d8c5b82ce0d6262cc65f0b7e19ea62bc5110a16237a62ac0b10579314e1b4880a98a3145458b4c4f83be2062626c6130c16237a625c41b0b662572624c5c70b49311e0e6859698830d941d144b38cc612cc6194c3b8b660e241d34c1f8b56183c4f44aad8b562ab24f5c60f13d5301e2e6867a97b30d8c2b74a4f8b7a0da452789bd0c8e10bc5ec4c058aba2b0a5fdc48b090a05840684b0d8a6e18f2578cae10c82164253dc633159a19f434c499d800e03821a5c6b7100e29ec5fd8a7b0d6e201c57886b50d6e201c3558a7b161a20644ce8c0710160d2c1ca8679101e30540668c04982b121c2458a330cb2058c5494c078ba226763558b0d103229ec35b88070d6a19ec603880b059a1e64251834b8b66205420d881d183e0d2c4ce4c0794f61adc603880698030ae417d869c961b29ec35b8807161a202c2e28c070cf52c3660a8a7b0d56207435b88070d6a20543be8809101a0e6420d8c330cf2311c1668799094612b4538881118762d445868aeb0baa300462088de961b1adc40386ab14f630cc33c8399188e195c2af82c30fda077c2d08b0d0571311e1c984a3180930fe1c0857c987b06fc4e94c398dbe1b6c0184c338b8e19ea60ac6ab103a1adc40383070d6a3054619865f0cc2307c40c4c33902a05c440e85130cf61744616c80b1847106c2a04c158d6e201c35a881502e21aac40e851314f6150420d880b180f12d4602c2cd0f312fee3318af185861fb253dc6ab103a1adc40386b5102a2fec5788c0514f6144c0b88c3c980b2fec35a86b7100e1aac40a8419180a29c425184950f3220440c08c22980b1ad440a841917f61adc4038b510a8220440c08c0495e32fec35a86b7100e1aac40e88150a1a2bc42a0853b030213646034af18a1a30b253dcbfb0d6a1adc40386ab103a205453d880b096a127c3cc8a71030230f253dca7b17f619e435a86b7100e1aac60a881d102a106c2dc85b3102e2064619860b15e230e43e982690c7530e63008c3895e317a42f68af103961f4a619c819102e156440a841b103a1df4404880d0e7230cc53884a30f32060461f8c45186e2b62622c181188709b41a84c3f85f60c0c3f681df057e11fc2d14c338efa203461d8c330dc129ee5fd86b50d6e201c355881d102a1df4404880d14f630f40b8818103061e6425a84a3095a202c409881108362d4461d86e1187e310439c4c3b860a30ea620c4d90a7530fe33e860b178130f62a08c2d8836202c24f88130952204425a8799083210843be8809101a30b44ba80bb187a0e34307898b17820c14614c67d185130f639a87310dd22bfc61dc6130d3930b624f84a910262044615c42d08e92ff61018205039a077c0e58c2d103129ee5fd86790d6a1aac53884a3093e12543cc880b102230ec1b4881706c62034404877d0d6a2054355881d0d6e201c0c08bfd1856106c31e863704d217a453d87d298772034404877d0d6a2054355881d17f629c424f880b092a204435b880709461e640c0867917fa30ac20d850d0a260ea431e801904c609a413382050fa61b840dd81cb164a205a61cc1cb15e130de1828c3584ce0d42615c41b0c26182c56c8c2389be150a5fec41b030209b431e869506a12fee35a86b7100e1aac60a867b17fa2fea590c5eb164130062108c3297fb1aac35a86b7100e305433d8bfd07321aac40e86b7100e30ac17d8c230fda1ad460a867b0b5220542c4860f072a30042848a71090a196415c81cd0b9a30b64b788169803183c20d8305060e16a43be8809101a1a5c33e867f1866237c6168c009867060c2a04c2b8d561ad435b8807182a19ec2d4881d102a1df4404880d0b8e17442e688191016205c615826d04ce30b46174c3188761192617c60f15c21a7433e8ad8985b106c2f7895c9857202c20d899c985319fc46f4c2786ce0e8a611c6ab0d6a1adc4038c150cf6171c35586b7100e1ad460a867b0ba21aac40e88190d6e201c18186b5072a308c60f4c258162121a611c60f06062b8434e86450a1222dc2434c218032098c0fd4c1f903a20544c58812983b191c2c84c1b8abe196a60cc4f108cd305e33f8696959b10845664c15903a198c32f86610fda2064409830313162052609c2630c79304605e89f50c9611da607c38708f530362f886389817190c5e049cb812e272a604c71d05f1301e4088c05895a1e62601c4e113c130062e6881697ff180c2fe83d897fb171c40c4bfb8ba2202a5fcc8ad14052fde32781b50cf607f410084a900e600b25f6c80f09e22fb25fac17701b52fce1fb858697e315642d14bef8162142455a4bed89fe0f625f5c46b0af61a2a5f4c4ab08d12f9e596899f05560a9c36481490de203125f2c661092a231a5f1c1c1053d2f86003829e97bf0a4454e4bdd871216425edc28106060aa249bc28d126d2f665ba856e97af0e2c398873a97ab17bc5e9c5eb11652f460a980d0979f0e0c2324bcd8c8a1a624c9ca5f05720aec0f28992979710cc21a88b2979308740dc4bc7817602dc45c4bc585121b0a5e1c3750e561b525e0c50f0d2d2c0623a8b010d2d2efe2298b1306ca237a5dec56f0c8e112a5ddc09d08992c663308b189773176432648e18c7e18e4210841911c12ede1868af2976b00ec09c48c1909e) (ReplayFast.packedGroup 6 0x1eb433185d118c219ec3d3850f0d2e181c6544b198c1e31845e087a6919b0e4455588cd090911fe2e88cbd0f2e0a3c35587b10cc633dc58c87a70cf6143c23f81df0f5a30063078bc088ff300415e82b90c1e11fc3d64cf79632198c2e8867b0d020d2c1468cf703be0af423f82b899ef0a343d3850f0f5a183c0eb8c00997b0b0c35b8cbc99eb0fcc2144cf380c6230a678c3f9070933be30385a099db20a413487e099d71aac3f54ce98a1e2ab430781cd1801339e41382690fbd339641782690fcd338e41682690fc933863a1835899bf0bec4c54cdd816225d266dc6b719813366162880499af1adc4134cd5861a2bb2669c2c50ff9334616688269997332c3cb4ccf96de1b84289869a999b15442d5857099971adc664c2c30f35331e257867a998b0b344144cc1859a3302661c2c51609330665e87ee997f15442d58592997b0b143cd4cbb8056081265cc35f06b6114265bc029040918ce56686330bb932d6334866f113a143c4434cb382b2034a1d6c59f075a169a658c0a7095611b2657c099003a0382577c28f03c60af223fc5590b46167c23f874d15de0e4a653c5a3194e1682039c1fd00e60802656c2bd08fe237264fcca3193d32ae05080950f49327e2e3867b1952077c2cd85a3072612d414788dc8b37166c64f4ca983be171c624859f0726195c25a88dc994f195c2af82b90d4a1892652c1df0b8e31242cf847f0cae0af2651c5c70cf6077c64f847f1229328644b8857139e21fa64fc1df0b8e15842d143af875e0e4a64ec7c107b130ce32f8c329933190c34b4c958712143c2c886410d2d324e43785f90bfe0f622d2c66b0b920e442d24c8f84ae096c0dc4c0988623022634c44f189f191c2b74c2d8ada2dd4217844e891b19242b8408f991e205417a88070696206c3be8809101a023c3cc82d1012a05dc06d848d0fda0a0405a80bd17c61abc36486c7103a046c4538bfd0e76154c3714bfd89b6143429e46e38e761b8c33e864c891b0d2c40d808f0f320b44647881502ee0254070801901b602c417a880705ee1f4c13a8565091a2ff461681bb0ba60812616c2f5100e0bdc3e982750696206c047879905a20254647881502ee036c05880e100322ff440c848d10161abc40e8911073a307a5fec1df0cda07ec15e81bb14e309fc14f448d8696206c17a880705ee1f4c357881d011e1e641688c8f102a05dc04a8a4f01c2006413a877d10120e64453848d0b9220642a88a710c1e06ec2c98bed839a07ea538c09505a2244414f80090c960a1457a8c8c811f0bd440382f70fa609d40478a7100562fb4616848d0b9220642a88c4e891b080c5fe81df0919313e3078593039a259a616c6af10392fb61a5881b0b5216b4627820294e30bd44038c8f102a023c4058a71139e2042538c80b05ee1f4c40a86af08362fb426b8123193a30b4611850914e2033455a4bed902a326429d850914e219bc21d8a68811f0bd440382f70fa609d464788150696206c3f682c7050232544088c930d5e135c64c808f1016277420d81670a760d642848a7105f610ec63482a8811f323c3f68c9510220bd440386af1926135c1a5881b0b6e32645f685d5103a1a2417b87d304ea20543be8809101a0e640158c9f0376244c09088a7011d327e11b81b103f53256140834b10360b1c17a880701ae0bdc3e98275191e205405084e111d62784489836906e606ec405844d0056190c21881fb039a2f9a649c34b10360b1c17b87d3191e0bd440386af192a326464e8c9308c93276407843d19372ffc3454c99902a125c2558a711016325e20d853a99270d8c1a5881b05ea201c2db82f70fa609d42b2811d03761a2c2f48603192532561a5881b058e0bd440385b70d5e0a0417b87d304ea323c2b2880f0246049414f81bb144e1a2c30185fd07b210f4616846506c6324e1c1856f005615440fd81d9103130b640a8497095629c46164c918aa622ca15fc27b04e6297c02a80c9057d323e17a86b9100d2a7e09081250a85264e26d850d0a75131e3368992823b11942338363010e2a7c2b9408f810e023c08e809f052e323c32086470ee21b1c263873a991f15cc1b1837508d21ca421586c10cfe1932646ca430e520dd2645c5f10fa5322606480fc990f03fc0a980fa990b09142a1853d00d205343664c838e121b32640c2470486164a5d8c0a113991d0e0cd8742949f0d2c40d8a4f176131f64078bb589ea31f25b1c1e90779293e527834b103616f42d8880b10320cb430081cb1719293e1a5881b149e16c440c4a4f83b2201c5b187d305ee1edc64085a90696206c2de85b7149e202c40b88130ab226545c68583102217fc344836303fa080447a807306ae021c5da4c818696206c2db81c7102d2d8e1a5881b16c6072c5d8c5b7102d2d8e40382750b5207f2527c34b103616f42db8bb08e87063402a411b812e0b2c489828117c616dc527811b14861b2436987430df232042268453085e0dbc2b68c8302ee05cc0b4842316c618da641c0e101b6008c05c80590217042c0934c81812e048c26e80e116ea008c63fc06100c618fa08dc2cb012e10c405a8ad7089a046c06d4c7d8a0a0f6263dc06300be150263cc10f09a931de305863a98eb125433d4c73871211ea638c0bd071211e432582aa98df153c2b74c6d887612543308bfa98d702f41c48a5698d3))) (q (q (ReplayFast.packedGroup 6 0x21fc3308889135e29442e885cd145e215a4d7c8910cba2c1416282810376198444480bd0556197444886bb10fe027458282c50cc2222405e81cd0402006406e48918cba1ec439386610cc619d4448885713be14c450684b500560f041f7842900f23472448c6750cba1aec1cc8891112e26bc0e58ad29123197433088890d7621fc32f889b06d20e2435a8d23112126be3278ac28d77194468c86bb073234344d781bb160a197468f8d190d760e644e087b10cc6021c66c8a00935f26bc32e8d1f1a321aec1cc89c10f62197c44d866111122c1433186530c9e336463881cd0372084c569c7eb05e62b4a4d7cb050cba19844448d1f1a321aec1cc89c10f62197c44d8663103a26bc66c8c71039a19d467d4d0d8cee0fda4d7c65d038a26ba4e0c651095a029c1fb46bb8cba347c58288571a4e021c053847f0502270432e8d1f1a1a1aec41982e906962884331865d0ca6193c10982e703720b8408681d5067d3436582865d0cc2222468f8d27014e1ec405e885708fe021c44886b71a19349e32e88570952349a68ccd291a3e197433180a70f6233640e38d189a5319dc693cd1f0ca2286a68fc65d1a3e1f3a0bdc17b13b9349605e8bf49a47106c2d983a29a43106c1d14d1f85ea2b4a095c15b02553476024802501aa03f268dc36d038215ca68cc0d70b9a193c32e86611112197c44d8b051232215c63881cd19f5345e43983d88c6b214464a88828c6718d43194d0d93a220ca685c87d0876221a668c5510b5e15c260ec163099e14aa54ec1ab05cd25c62d9838912e118ee03380650c7525c660e847892ab33444aa82cd05a220c454e881b063a25c4681c66f135925c6668895505a225c444a8d17038e346254ec95505a233444b88895059a20c43408d0b153a345c6818d0c9a33173c44380d713da193c48c858310fa0d8c5284d17910e21541c98c951132343e0ef866d15ed2a76685868112aa0b446688971112a0b34418866f153a343658b8898996f09ec65b4d0b99a225541688cb512e22254166883103ae21bc4d681c714be09ec0fd806b05da1fa4665c601047d2a7643781df0b86332a4b8c2d1059a20c44b88399153a32d468581df1a12206c17687e9196a0e6420d85b91a16077c346828f135a15840e28967064a06e400c82150c4a343a685c5651132174c63a87e904ea075c6514a9d92e216e420d82d1059a20c468587e9153a206c3408b171132077c3368d1705f61a74303856112ce169c00c8d0c9a2f2a7440d8681162e345644c8d138cda26b2688c09d141d343e2d38d0d870e0e9a54ec31d051a2a72685c2d1059a20c463a889903be19b4176881b1a130c7414682b8997b19b44f6497185a20b3441880d710aa32f468188990c1e16ac4b886970d3a1a0417d881b120e0a344cd82b91a0f19bc6594d0390de077c2e488f3110e340c52f802904f6080a681c66d0572195c146859f1036181c663c681178123ce2e4866d03be23ca65ec85510de143c65a88871a0632f43f48c7511321724479c39111e6168c13d8273198d340e0e681df155a226265ec86f135a32f44b34ca3838a07f2479c1df0b92328c4794cfd8a1e14345eb4ccb935a071c0398a5e9947195c32781df0b92332a609c5c90b3d2fc61be898d8b9e263257bc5c317e127c62f4863692ab328c35b8c1313e232542d982cd08360e6466885310d1a25544148af7104e02744ae85e919ee2722609c9f10b66183c67e841b0b9a304c67fc1c703f933f60eb8cd0917b153c32388bd0b050abe32c82af091d331e32b8cfe994733f46638cd10cc6328a663c9f10732334406b8cc70726340a663c2cd13e21adc4148c95198d341617b87ca9a07198c2e381df0b46195c46e4d018ab2167457583d10bbe30fa67fca5f1526015267ec6b7198d33ee039802d040133e614681db065e0ae267bc4d70d1533862878c2299b7196424249f181ae11fc35b89f098eb06fc2f88ccc95ef198c63a843b092a17342e3839517ca2bdc1e784c9179d33466688cd3858a0b444014cd181ae1adc2344c958b66183c64a4cc98ac207642cf4c758cc231d256ec5af15b932963318ca50cf5331620e81830a85330620e854093e716bc2a889f2995b0d9c1b688b2994f143c497864308e9300615e815f057111a66608468963302c452b446999921e5a1fbc46908ce0fdc1c1427d83fa01cc13e433983b60ce415c49f1859a20824f6c28f13e126b614789ac88ff11fc58c86b70d5627b258cc47f059a300458c893a9803336c23f4b1988fe2c64340834b18c21744331828d0d6e19ec58e82fb065e30040ef8cad194d3006662898b198d2c7614682bb19660b8a58cc47f19b611fc58c86b70cc617441668c610cf633142878b1d06960a34600895519d220bc0ef86970c0e32b42d04c01998a143c6698c01198d2c763318c61198a143c16685d119a220b46698b1d198d334e0ef855916461a5a668c2830cc6288c6688c61198a10b428782cd0ba219342a78551160220ba665c2b9040632f60148a5e963332f43318b18998f0b344174cbd88fe334c35d8cc0963311fc58c82cd0d6e20aa654c28d063a0aec15c81db19c209ec02a815913352c662e88cc692ab0b34416447f8ba211fc3d484af0d7625543cd447f8d561ec423f87ab1996198c58c868106960a3463087a719d2327c3d64b199632) (ReplayFast.packedGroup 6 0x195424743af904a21bc43586350e4e209410981c504ea0ebc11b860110cd1c9e3ee86af10e61ae43b6864f079a071c39385e91236161434585cf0a060e023b6c7dd18ea219a393c8630b621c9a31ac8250b620a4435788730c6a219c2ae81c70cb610ac3b684d709fa140c431885b08960d8c2c285e90c021c9c3ee476d8d5e21cc2d8868b0bd2180435c87dd10c61c9e0e3860f106e1e0c20182910c7218dc131826b04ca106420d8c2f10920bec2e782e1036207f233bc4d70a062eec42d4635875e31d43ee43af8aa216c4412878308060a441108213038a2f7c13a8d2f05f60c7411b88730fee17a430782c705020aa4456869d0c7218dc0a5893e80e30ebc038847d0d6e2b4435b894d0faa20bc31a867703ae33e426586748cef1adc417894d0faa1c9c33b8d5e8e4f20bc34682910ac608743b682e1021a069c19f85e7191e17a42fc81bb199a20b233bc5050d1617fc33acc75105918d635a865d0cc211f435b882b105e20a466f867488fb1adc4124071875e0d0c3b7868d00e2198c23e805100a62fda23ec0710cc61944327868d06860a4433a8635038e11f464785ff0bf20cfc1ec816309ea33f233ac94d05220b840d581b1043219d413e4635929a01c439386610cc61944327868d06861ad41488ce90d1617a433a86770c6a11941fc8605043a1db40868ce68c6b17a469886351aca35a2698ccf1077223dc03a8cf499d31a340d3894d00e2198c32783430522141427a83d9043a1db42f3810d0bd2339e19f8c8f037635ac66688d680e31a341a186b5052201c434584d70a06141423e8ce71abe158c10e85e7034e0b82673c68d06860a44028805310d6218c42d886717ee075c673447d8aba11f2673cce910be354c63087a3109206d604e89c880e31ad4038886b0d6a218c02980510d1a0d0c0da8bf7867e28d65ef83d585e61f720dac3cd07aa06d4207805308220a440eb8a35042618040dc88670caa2fdc674885e97ef12146a98c610cf233ea51ac1d71a6106d60e381c50c09069e12f862680e30d0c0388d5f0bf20a442b1865b07ae17a44a68d6680e3253414883cf0a0a1ad434585e90bfe10041fc83f31ace196c0da81af036e0b84173810d00e2119433c84ad17ed01c61a18ce70ba228d40558139034e01dc0384d679ace288c63084409acf359c21d8ce799ce35ae17987e499cf0d0c6b4860f1ad609a467389ff0fb135ae2d586389ad31f9c43d8c3d10a5359e31a88d71acb359463a87e29acb31d46b1c7e1192a1f626b0c3031a9118d644986351115357e4a6829107b2044427a82e70d1606c410c8d31899618123b7c8dd129a1dba46ec6ab10e5235e17987e68edf1aac51046b185e61f42265c1c70b9a09f223ec1c711ad0ebe1d7865f0ac207642e385a30b3e32e414887590cb6350c23e86ab11ba25f4265461d980233e402a43af8cbe15840ec85c70b460a44358867b075e11f432d43af8ac207642d1859f19720a441c983af1a6223ec4b481ab04f61dba265c56105221a2c265850507b208743b685e70c3a0b84086833e9abb21e404e87aa9ab70da43f94d4b92d604e24a6c213129a0a446a5810d05cd356621688ae9aaf19241534a95983e2c5c1c38a9494a7294c34d4d5584a618926a9c663134935465c980930d85353e52186d29a9b02743d7494d929a2f7a525c1d91495352e3828a4c89f313e42a64d49850227d24a6c213129a0a4401b803507b2242c4a885630eda056c4b1833f191e097c11985e69a8f20ac4108833192a20ba64dc94d0a06326a6a2c3790a0211926a1c4a3096a0e4a6a0c133026e01b401d4d3f861a0a9a69ec4f109fe2be24a6c1110522253269dc4a9114534e61878b2915ce22c40bf806101c130b604e8be3185a0a7a69bc08d15a934d631586130a8614ec0bf8ad89a672c2c34585ff15f134c60ec85c9037207f42cf82730bca1892697c32305c134b610e876c9a5716ec694c36918d1349e01d810f0269347e088813484b7096c0fd4d198d36093434b431f863e086c1704d0d82220b8a19ec5e305c1095e60082b90372095c19e46fd8dfa061a680c6990c162d9a525c2910ac20714525407180e207fa591c1cd164533f608884d499b319542be4771965a1dc253dc40514f5279e00a89e696cf2d0c5b34ba586ba2e92661c65f1a0131461ae8c50966b0d7c59a4ca58b8e329256bc08d15ad327e3368c9e96b7158c5ad4cb9881e104c2d0477188121dc265ac35b11652cce5a18b32964f2cbc5934633880a18ca5dfccb9177d279e5ac89e6969710245a548cd8cd62332470cb5911c12d9e2048b6694130d6c5044ba588122e92642cb5719092fde0d78bf6995b0d6c65644178812105a626c40b18992b362028acc991b0b143af4c578812315a5e3c013178d2f860518be0951310245444ad988122b62628c40919f931261ad8c8c979719fc6284bc986be2f2a59ac01316692e9e3df8ba693d716ac4f54ad785122b5a157c653055d27fe2d789fe867319a419c4b838cbe31225adc29117912ce633f8b38961f156458748bf802e22fa0a8c04902a12c163318cb491cf2d6c4734ad38fba0f62528c80f07b128be43783d8935f0fec01c481b8696206a448c42f08621b3c35dc7350e820e2c5c1465d8cba1aec43f8891013a224466189af14022c124e0c09d053d26be448865d0d76)) (q (ReplayFast.packedGroup 6 0xb3c068880f01aa217c1e682fb0c6a21cc18187f70cde0a341e987a3013a0d244e280da8c6b10442098a8087a719bc14689b8879b013441282cf05e61f7406a885f10b603444078673081e104420982f50f820f344338b410c0218d40e584d7155e199c3fb8281055202c4247865508562a6c2c243cd809a209406a885b059e20dc3c184030b6e0f341e9844f0c96191c217843117c62f542b743d390b603541e685b710be0344407804d104a0b3c41b84030822104c1b4836f06e621241e982950ad215b435d864d0e4e21ac4a287f7155e21cc33e867f17ae307a516c7310715251641b840f0806104415480b1090e128424c87a310c6260c5fc4727882616940e681df0eb61fda35dc84910be20dc3c184030822104c215889110d616944ad81cd03be02c415687f687a7216c1b9836f0b6e013441282cf106e1e0c20184110826280414f8b150fee19144bf8aaf0e7621cc59d869a879b217c207840d013a028c049829d052e1e8c1e6836306d22124250802b07750f362db885f009a2094167840f082624442b9886b0a9e190433585a7039a077c5f387f681ab216c0268825106e1e0c201842d01aa0f34051809307a6112c26b82f30fba2d0443385b7053a2c542b985750c820fac36786c70e762ba425f88630d361ab4439467793b221aa1e9c3cd08920d8c05087c1013a1e8c051808701a2203c0268825059e19cc207840d0822104c17982970fba0f4c3fb8aaf10e618d44338369109200ac1de83bb0b9212c4435898b10c518d65a084fd0d790f4e1b1804d104a20dc3c184030552030c1e9886703962d0430084fd0b0e160443185cf10d62124662898687a70aa406180b106c620dc3c1840f080610341b4884900560ef44a285c910c621ac4c3818318850f3621680d1101e013441282cf106e1e0c2078403081a1044209844d169e113c26b836305e60bd43ee8b4110ce16dc1b4837310920f344398aaf0fee0a0448982a913ea15a42b680c301821e8c32686c9005613043a783bd09ce17244c1898710d50f362168b4f089a0f3434d892f1a010f3641b84030cfa19fc39c86cb0e5e1d3c273898b071a329a06ac0d1101e013406a882482370bd43e040d585f628d2068c04d05d22092026c04d1ad5014e2108b6880a30b2c4fa404d81a20bec207805300a2104c34680d510be0134407834115da19bc43581df0ac2169a026c0d101aa217c17d8673081e10441e6831d0fee0b1c3af875b01620734393848710d616c43078ae1039e1a7432184c30cfa052c1a9811b009a06ec50083d30f46025404e87c110b61ae433b843b092628b45f5838287a701fc42f8411081e02c424388370f06035c24b80c510b61bb405186c2809b02c4393886b0822103c24388370f060f340fd81fd076e174c026849d092e218c1c08acd12ba17a42c28aa50c690136026802c82370c743fb8087122606ec02681fb03fa0edc078802c81ab1ae406882fb106e1e0c4318af3125e143c4c5880f0c82190c33e867f0d3a21ac18e84770c261fdc06180c1159a14ec26b82c70eb6073465c85a90b8617244338849144e1e0c2018cad0add03463398d5f0ca21abc43980d50f461ae443180d110be255408d87f70ce202f414082ab039a32e42e185c91b05046e35788730cda35e443540d181aa1e8c6af866f0fee0b2c35788730cd621ac30785b108de1ae44318343106e1e0c20183d30d1617a431c895d0832106c42480d110b602745898a01044a1f7469c8b4110ce154408d86bb18131c7c17c40d1881e0144208849301a10f4e06a87a31abe19bc3fb82cb0d72218c207841109ae0f4c28187c102ee02544ee80db109202c4249848687a7357c06a868909ae1e8c33787f705961abc439866b10d61ae43278343106e1e0c1e983cd10b6141c04e8453151a2eec08c8363001e06ec321858515c2219c6b68c751811035635788731abe0354337866d10be21ac35c8d798c1e16c4431850f17821904321859308ee35de0e683af8162241a06ac7f7058e357c06a880f1ada35e4340896515da073434d80b110d61c9c6bb40d58ca60d0c33983d300a20b8417181b1022a1ae40cb83af06b232e42e4866b03f2035407a80fd014e12da6afcd7d101e36146bd8d5f068619cc1e98051075e04526c2c29105c5360e424885f0f460f3443184b90836143c29d8aa909ae2f3c42d4d818d9e1cd26becd7d135a1fdc2088413050e35b46c087a3059627d4154885f01621c9c43586a915da21ca6c0c2ef05da1f043ee8d7f832e2ada6bec9ad0fee07346be880f058e35e26bec1b11af70a441704d79850e35b41534d7790be143c35c88629aeb022c04c86ce81a303442434a13881e10342e78a1296c7170c65c840f081a0df45b189949ae70e2423a4d7183be171c65c4d6f88e6165a393c40f0822104c3934d6d861a35ae35788729ad305e42a04d078572341c4834d67832e0d626afc40f082606dc0d885a6968f04845a34aa78822104c5534d538c862c5a548c40f0822128c5484d3f816211ea698c66f1371337e20784110922337a697c2871a7d33a624b88c699cf0da42ba4cdf8cde231a647c07f055523fe01588fe97ef0b0c1408303054d284e1be83b8927f1a3419f491b851202d4155476f83be32e23b6c0b1081e1034208854d090e066442f80bd0f451c9e3358a128c6b) (q (ReplayFast.packedGroup 6 0x362e0c58d8a9baf36e44424dd585e61f825dacbb5120d2dce215864316e6123a6e9c28f019a19bc0eb82bc9ba3085c2f34dcf86ba0d7c41d850f08e937366dc87e09b97141468b4dc98f96371e1c487bc9b8b004c00b847a9b870bd417987b29b8318045bf4dbf858206c41704dbd85ea1eca6ddc4f50265218e431815b026136e6287897494b7138452d4db7811e205a6dac6730d7936ce0668aee998305e466047338e661c2a6d8c50f18552b7e2038ade9b5f34041ec4dad8c061a2a6d5c013002e295c3c34da989e213fc22a8c1b07b12a1e1b48a87139135560b8853c8b37166c35e4cc38b4616842af8d548b37077c3368d430b8e166a46ac84d0f7a143c46a45bf8b7e330a6d3c43d19f92bbe3368aee83c715840f14da5874a25cc0104da385d2204a6d0c6af0f35367e17487989b3b1e7c1b489fc9b37059c4ee4d9983be0afa6cbc1df057e080a1fbc02b07ed36560ef89069b27067c0c880549b23033449b4ca999521f32493c1cb124d252624b89489b1f03e407f80cb1b1b009402a4d8b832a015255ec217157936262fe83d89b0f2c943704d83810e27326bec61f0ea1253e13b894e98c7140c6314d798c021612368c6d1030d078e0f185a29ae30cec46d492d83ae24b26b5c0271ad535b601380549ad7065407f4d5f819a25144988d458b8e17441ca4d3985d20d2a2cdc5a30b361682677c1cd070e33ba691c503148a21ba680c6030a0a1a2a3a8c5a70ea2167a67dc61b0abe169a66fc5fd145d32b66568cbf85ea0ba43db4cb9904e0ba44084cad900e0bbc3dc4ac981622b22654c4f50a0a28ba653c2f70fcd326e2fc85848757119c1d5846a982b15645ffc28f0cb52fe627f83d897cf135c4ee4bd786660a341604bd58b7a16dc4284bb583b601525c0c43b092635125b4c4ff09e2345a5b1c38f07452bfe1bf83d89597157432d493d851a24f233bc28d0cb5103e17a840f0ced2aee43b84fd0f852a9e0e68a9b85f6241a548c3630751277e35589de950313fc583445b8caa116c2c24a5f8eba146a51ac543097e146a519c37d19b234ea509c5030d16119430183828e4f10ec393404d809a2ed230ec04d0c3923ce02688f291fb013447e49d7809a2ffa4dcc04d17012536026894c92c7013464d42bf809a0afa4a8c04d195125160268c148e8701343a144c7809a131a382c04d0e0924ce0268aba9217013456543d9809a0f6247fc04d14bd01de02680768677013419d48dd809a2542195c04d0655236e0268932918b01345194873809a23120aac04d02a921be026896290d701344854055809a0152433c5fd1a2d218e0988139099a045a42fc2ed1035216e2818403042e1eca424c36308d920de0e389a0904b328c3f447838b861e0a407c3f90d151fde02688fd06a6033c48347dd89e213fc51747c185d2206a3d1c5eb11bd1e0e0e38cfa8edf15645858aea8edb1adc417472b80ea01ec10147278926228a35dc43f19f919de1798b410fd111f617a87c488270bd43e544118ff2140c3da440f90fa140c3e6440d8a7a0f7c2a044038a0613c427f8c9c87ab0a3415e43cd8b8e197c46d411b99ee14f2068c28d05c101362078413009a21bc068886b1ae22e0c0e686b70fee23745fb882481a3013443788dd0c1e20dc3c1840f0806104406887f7079a218c1ea885f17ca318442d88490b66106c31e86b7104a0c0c08d826d04ce1a6434e8535185e190c1b2844a87ab013443788dd079a218c06887f713160c0c23e43cd809a1ad443740d1809a21bc33180d11522217c35a88dd10c632544eb884881a3013443788dd0d6e2094331860f106e1e0c3d186b510c60604068867b0236212424f8a2308fe217c42d8c370a1e2f044c589750a8219f433f81491599046e2d9841b0c6e0356514854281a3060446e88370f0616a42e685d110ce212420d8c230c7a18dc13682670bd617bc56c404d809a209406880d50a06046a06ac0d101aa0f541e6868a87ab16c42db886b16c6219a1e6c5e9079a218c06a8399081a0344221804d104a260c33b86390c7e093420c86bb10ce18041ea46bb8bd2209417d86730f06100c20884130d7a2a9c35487f70cca0c0443586e11312154439581c106ea15ba33bc34710490f3606a840d01a2013441287830806129450988670d5a16dc4398303060a1fdc1e6886b0c1e32fc31c81d104da1c2457f40d59092013441280d101aa17a431a87c10d16135c27b817b10c518d62818a2681ab013441286350f8203541ea4635809a0bd441244f98712348a06ac8490b7a1034068804d104a0354431841b068e18fa06ac6ad10e60c0c17e87f701aa203a206c0d10886013441282cf0ce60bcc3ee82f50f82140c3458b410bd2219c2db840d0fee0a0415480b109f2217c05e80c30f4619dc424863510c6129c3b646778a0612ac65888ff06c6172433b46358b6e260c3c18403083618fc1a7826713ba308c370850b08e61d1c1d1836709d113e62078411090e10ec248848f0cce1af2206c04d104a0b3c17987dd01a20bd43e0850305d2203c5a088670b6e1a2c2f486730f0610342088413155e21cc35e80d50732129427c816706a230dc13683cd10d62b843078c1f0aa219f433f869d0c6e15bc1ee8ba4879b17243b740d599be217c2098411155e21cc2818b4110ce21244f58a4b10d5034642d804d104a) (ReplayFast.packedGroup 6 0x177630585dc94f70a3417081b10571171e35e8d4705ea171c0c087bb0eee0b3461a87b5188629ea61ac181059a310c04e8b130f761efc3bb8181059a327c3e5860f15c21a74321867d0a262d3c61a88de988b0dbc2294b73813a2d0a53dcc8d017202745898e2b03020b3461b8d3914f5171e35e85c71a8d250626f84190a85171e174834b129a0bcc16685c70fa20a044fa87e10cc202740c08c8d01620b3414089f50fc202e43ed87790fae2c4c4a084df188630d470c49418fb61de4226864316e62b8434c87e70c26182c1c887d9188a2efa2e3c7790fae0ba41a5809d059a198c146894119f2015402b8dd50376171c3f387db0ef21f5c0c08d4f09be37ba2e3c5c703be09f26f7cc35185d353e22689e10c861f8457086991a9e1f9a6eac09d059a2c4c14f89fb0c8a25b426f86990a2631326aacb131165353e3038ca49a8f1af41288d4585ea0bcc17487930f2a350e4a6834a9a7f30a446f8c4d0aa6177269cc4df1c31344633681df11a529ee04e8b1303020b345dd8d550c8629ea059c0230166353a64dc64b050a344436186d5004529ee53d869898430384610835098df19f439c4c618cfe143434d4c3386be0d6c41c89bd0f3930761f28e048e6f171c39b425184a220cc17a87cf1066301e17982e90fd6253440e4af18c1e2bc25c1c1c503b207fa128c25110561d6617a82f305d2380c3e344b58ab6326a128cb8304a2301c41486bd095a0f343ac84b51a8d306621e8c1892f316ec4bc4c0784a2125c46c86bc935317f410b89a9046e09dc01c4be5859e200a5c1c2510d7a12b41e6875911b212d417a82f305d234fc1a589631bde11f2506c8010ff632543f944b5895a00ac2e88a0d07820de425a48d98eb219846308be511b2301c0b0852b079e13c446ac38318611d666a2875884a3094435e88271bb6209c2dfc0711a71128e4148c611041094625188d50d7a30cc1288829072e351c01585d1141a0f041f784b5885201ec47d425191aa1af4619882f04a219846308c07104220b463a87d5096a273c3dc44b5986620bc4a68cd5100d128e46a86bd04a2128c25a8d43105220842878d470836171c32f85bf105a14ec26b868b0bd22e0c1868807187a292c3ea4b838a1e0da42dc869d0c0e31ba46ac2f504a21af45c186bd1866094460e88d51baa34e246ac39705860c0c3e287cb0ebe2354058802b0ba2283407e83c100f20fbc2144dd580e21af260ec6bd1a721af412886610cf635141618303183a33be058875e983b122c60e8486970734e416184b509460c0c6ea850f05e62e0c46a87cb0b8e33ba5c1cd43096a253418187d91c2e143c6d8869d0712181c5c187e69bab128c6ea87c49c7f38ec4134e3d929a1f7a71dc2e910220bd43e1894d1c5138e65ef87d49c6f18542ee4e358ab617e42bf49e98b5a27a2718c2f50f9a0bcc71887e89aab144c6aa4a7b86a2150c1238a7a9b47368c3f0894d08f938ce0518be29767024c5d94e31929a1f02717c94d10352f6e1618bda9c5b0a745a14e2b8816102434e4e2985e61f7a128c2510fde0bd47128e278f6a1f44174894d0fd9389617987ee9c47143c64b4a5394a61d7a710c5631c352fbe5f7869a9c3f196421e8e1310b6085c34586031939384e1708e1305cd38765698b0b0fc9386e148865a928b183c4a24e19989a30a434c4e17839a2fda70ac42d0862031256ac09315a9384e0ad811499df1d6c6d88cef0d3930961c38c249c23090c1238bcd054d383e024803a9c1b092c1534c1d92ee196460e4cdb8ca6336a5fcc4f117f1382e0098015055931be637859c9c1336041c64e0786de276c702c3eb0ae936ee0888dba8dfb019c37e4de980ca37a26c1c4170745357e38481d298e71f941b487d895f70c0c17e87ec94430da4488425184a220cc174881d126628824fbcd8301fd25162c98641162d094612886bd15f6198c4fb8c3312892bee12886bd18662bec3318c7313ee213a639cc331abe2204331888d18e619ea6f1c1d71ac9357e3318d5e95f738140128dd30d7a198c6f180c900aa33e41a58afb163e2212702c2510d7a198c4fb86bd1ba6378c06481d71aca0bcc69f4e03902a38064a687e29bff170c0e389229bab25346ea4dfd80560efe1be85cf077d358e6b188949bf7358c4494a1b814e286a6fccc750fbd37de14782ba9beb0bd43e64d638b9e24b2553c50f0b6a0e245534d3f9ac61f9a553cd3f154d37ce21e8bce928b0e546a38945105137c621584749ba3157c6e84def8f9632543de49458cc603344a24a8189e22a026f6c14908ed37ae2698440950710b454189da983b30741714de980d215026f3cb41102d379639a838a8b3714345af42518b36094444d8dd311121af425a8857071212b443f8b191bc5375e63a88969acb071438281fa99bb31d43f542518d7a198c128859b111a245c2518881096a213c1c484ad163221da639c5cd13d6222a46acc9511a909466f280b10d7a12b4251859b04a2375c43d44cb8a1e11da128cde501621af425684b504a2143c2658c731095132e2878cdc84a303b406484b50cc6128c33c89ad0562080c128805504ee132c6b24de58d7a378e33189169acb35944414de183b607ea6efc6c30e0e07426eec2e910292a9e23a86430c8e1a6c553859486630cc402a4d539aa611da6edc2f50f853766012819501e9))))) (q (q (q (ReplayFast.packedGroup 6 0x98c14687e70ef21f5c33681df057a187405880cd004a20dc67681fb0fca25d428b81bb0a2a361a439ce2b0a62183c5708e030d3a190c33e86bb10e61f943d98a6b033213f470e8b67010e36ea6cbcb651b2a0bd40768d47052e24ac1798d991b2e0d426ccc5b10b6e16f443987e50fb21f9c0158dfe9b2f14c471586d11b2e253414687e70fae19b40ef82bd0c3a02c40668057004a37fc3f087e5085a25d428b8b110a2a2d9c0c3829d164a1bfa368ce2b0c1e2b8431e86391c061a7433e867f07c2019c0a186d09b2f1ecc52587ca92571f344a6892a9b2b367c4ccc2f513312e963ca894d0f251aee307855115c22bc434e867d0cfe1aec14e8571144217bc5d24891885a22426a8c0a31aa136463368d9699cf16ec673461d851a1872546c2d1151935c63348d709417172450541c98392370269ac66f1b2134467158e1899f7182c69a4c9b8022326a4c3ce0b130d095e1478256974b005c5d246fd880a1bf24d4c3d11351236624a88d899230a3c6df4c4f86c2324260ac66d18292b7e3368d98941712845054a33802e2b7a2e5c5cb146519de334867697af13d45a04a8b833e2a2a39bc65f0e6d2f2e3348bd6927b19a449e4a8f8cca33ea0f1c66d03c526ae1fd838293331e4c179894d0f2921ce4a6828d152e13ec2768c9d042e384a349c559124d0f4e01281fa852f0bec17e8303052e1fb45ef86b0852f0bd44cc82fd05f60a5c1e985b11a2620621e9c2fd0f321edc5b2819909fa0c1c1828347051e1df4404880d05f6278c69888191026183c31e86931796105458b880b0a1212c42a6429785ea266417d8b650d1a0a3414b85b10b6e0f4c4f18a67005637ea1e9c28d0f26344427e897d0d150a5e17d8b650a620d1c1798a8f13560f4c499828d05f634344f18c25189e1f9c588842d0aa21a4c58b864d052e2d9a1e9c28d13c60f4c54787b30f961f1454b8c1f1b9212c443949ab97be1e5213bc27713552a3e27e84fb09da1ecc5478c9c984b387453587e4952f1f245a087b2819f033c02a499986060bf417d8d4716ca206c401828d13c6226417a87cd09fa0b8c088894d0fd231d444a8c930d1521ce015828d12ae0b8c4398c89022a01544cc84d1152d05b661a869b02da30926bbc09d1ac70d2406d45198d3a2bc4322867f055211cc28c46938c1e0bec32086930b2635dc6a94aa38b862a8a688c7ad1a221eaa627c79507a61f8259dc16d16762e2a621c17d188530d633e867f0d75309634c869b0c262d2a35dc6430d75269633789a497cb0da42dc8c690ade023404d8c90926b2bc461282a8895f12bc49a4ba38e7229b638381d292d31c240e847498e92074a491c5ff15a511462b48450922b0d6c1b0856e81db0b3407644b3989e1142076c0ed1a8e0b0c5f243d5819603f2076c2cf01d90d166ca807701f90a4e01280fe81db37bc1a28b650d1a110c6b1866d03be12cc0768855096217240158915124603240e3829312d2189402a83d1084a29b2149c5c9174503b65b284b30cda077c1cc80ed122a033461a8393085a343c44a836905261a0440d828d19f21874439802513ed03b61cc8b65096619b40ef849d186a0e4c2168d0f112a0da42dc82930d02206c14683d50c3a02c40768975129e1a3c3f4826918190a4e34c86070ea2153c149864c9ac737bc1a28b651c2e1ad444c88551ac62b84340881b18ea24cc3f44d638056358a714cc750fd1385e6f78d47113238a46e98c35068a385a1efc3df169938a62d988989c2f0e245784e058c9e179a701c35d06c216426f7cd47059e1eba6a3c6b516c92f2e1c4860f0b662f2c31e86390b220f8420f855511bd34e6167881a986b0b3c44349e38cda278a591cd2f16461a625b2c68d0686110c16b412f801e114a026c12f09ea01344eb821504791d263a4870a94d7141453546bb96ca28122e3c4f50d75128e0888d84893f09242c942d79a8e127c1288c3510561af46f78cad100e1e6c413877f103e208c69c882d0946135c26f84d90d1617a416b81c10d02380c3638c910b8d128e04e84a29bdf01c43dc82fb05ee38e26eac603160d351e61a882704a220ac6a18d470d7a13843dc879b013a01c44038283053d351e61a82511056350c4138a8d0f35128e4f089c9094534e6038880705da1f540e58b411baa351a535c5ff0d15127e35e8c35105609446a18d39104e1e6c24f84d71bde201c34082ed0faa2d0441681c114d5380e1458569176529ae3bf881f10461a64535860b0fde2ba464680b50d9d37be415849f09c2376e03887b89bab173471a449f84a21e6c415809d093d353e38c82f89a8f141427a8b069a8725543cd4d39986a34e4413449f96261dfc40f8823089a278432188290d361a6433085130c26182c24f8acd1042150c0bf8bbe9a7309443cd882b1a72027414f8a010c8a29ac3f74ca586e625fa535c92f0d322b844148607194a20ba24fc44d13c210ac32188290d362b8424f850914d620ba69cc09d0efe207c4188a8d053e2804322864b050a25b449789bd0a2614d450880db0012031a68fcc7b01bd327e00c81fe986b16fc6ed85bf197225342df8e28938b17f410b82368b7f1af42df89c493a313d468f49c585e61f8c17a87c705d2350a2e3c5dd0e7516fe2e382f506060bec35e8d4705d20d2c04e82cd0b7e1ed41468663138a27422dfc5bf0d79) (ReplayFast.packedGroup 6 0x1c4410486e50eae2c4c0708b430a36150461188c30012113c32186470c652de6430818116ad2dae2378daa969705346f64b1f82822daa58ec607155d0dc633489ac8137026c1b84a7580c22842506cc4f0ae527e67158b43186a2d2c34d41d583aa06e24b1c137026600d40aa493589ae06ec54647c18d321a6c1258b4a87f70fec1c045cb868605b417a87c305e638f465c44af86d216ec673847d853a31a2207c2a70552073c50142fd85fa38c21dfc5cf038e1b42183c00f11e90bf6183866113f20bf2183c30705fa12bc32f8a22860f0bf42e88397095e12a435a830706fa0efc1dc802914ea33d42e54307881e0c0c17e830701ae11fc6a4847d00e21f02495cd011b121a2a207c92b081e1fec3ff88011316103c4008c750fa20bec5ef8afa92570bf435a840f060e035c23f88811ac21ff2257c40f1a8e0bf418380d708fe1fe443a83030d6a24ac2878c10881f0bf43318a23095e103a46cc94d0fcd1cde1c88bfa8a33250c069440f8d1a0d0c16b40838116020c06d42fd85fa14640b6840e8a330bf428c868d06861af228cc7c105fa05b443e84f70d160bcc3f485190bfa180c2a28a2f142e04446fa42fd8d1a24d446c893505fa0c1c35a87c107261cdc5068963059a352444282f30c1e0bd43f087c51a02140c34585fd0d3a0f642848da6941b198c06b89ec85d70bac3f049998bc60b9a4b1ca0d0ff924ae6a3887685fb0c1c17e881b0d1a24ac49a88d98d6a2362495c30305f6035c4b1892b0fe5258e18182fb01ae0d2435a892b0ff633843fe49358d1a0d0c35a82d69257198c58e47bf891e1e8646884d48ebb15542c84747839a2ab2008c01700220e9a381c68117de259211cc9ab07060fe411c46fd8b9e1b462ae89188a33180c2fe8df3145d0c1e3e08519060e0bcc17a87e912c61f32316c1e1120d16fe30785b30b211466183816d10f90c1e6a283430d1a1ad4128430593ae1a2a169c017002a16520b6c187060a027416982f502d90b4e16987c0860b0b4c0c3868d06860bec183830505fa2bec69c881b10121df4406809d0b7e0bd46bb8531065a0d1c1a48a4f0162284461a862d10321a4c347881704fe38cc37e42d3830e0bd428c82d3013a05b2169c519030e0b4c5b282f501ae110c17d8303060e0c1404e8c3316060bcc1a3834901b6284405886d117be1f4237ecc2d0c7e34a467946d18a620a343478bdf0fb61f9c61a85b10c591a3e33681df058118b63078b170c7a018c5a5451985ea351c49544e786b60d8441f85b70ae505b60c382d316062d0c0c382d3188638ac5b2853102d90a5e5e689f4830f139c368818705d231bc3e9418781da0a5c5b2853105ea139c65f84fd1c560cb45a0851900820114133830f186e184c0c38809102e1a6431c86ff16222de228cc0ed16ca0a5c27387030d1e14c4140875f0e8e32fc19684fd16822fdc0e68e2b1c160ba440c88170dfa09b428c814b01861a6c34e88130c82181c31685a518a615ba37ec0ed16ca0a5c273868f0a620bd47058cbf09fa1bf23a3c60f15da2bc434e84730a12204c24e89348d1f1a3c27382e90fd91c0e2738d470da21ebc3ca87030b6216dc3d686930f551c0e27387990d1e1e5c6a387af01da0a5c5b2853105ea32fc36887950eea13f46978965061e2c7c18887ad0d261eac3ae826d0dfb1e841a846d184420cb2273c99916ca351c17a892b0da2066427e84e70b5216c42db85bd05e625343f387e50fb23094535802b13a2071c0ec803b00de07fa273c6d116ca13f46c380ed052e0bd429883430dfa139c136826717ee25340e6875f0e06052c061869b0d3a1f8432086070c1e18b43f3866b0b4a234c639856f19c51c0e7158e0b0a31139e076829716ca14c417a8d870da238ac1a888730f7e010430981870d3218e431e86ff0e0619f433f83e10e8e1d042738b928f7f0a5c5b2853105ea03b46c38e0b09fa1e865138d968dfb382c1348351144e365c30986388da3351c17a892b05e61ecc36885b10b6e1f2c34987c88da3361c0768b65052e0bd41798bf70ebe1ecc29886d104c609b413386fd152e1f2427d84ed0396271464e46fd839a1ddc3df85190296030c34d869d0f8a1904303860f0c5a1f2c2b785a506d21ef2368cd8701da2d9414b82f505e61ecc3dd87bf0a620d4443986d10f961a4c3e48b111b3214c436887cb10e61ddc6cb86fd0bd218f4303868b09f613b46e88c9c8ebb16dc3d087750a33011c374870b0eba14640e94d998082184c0c386990c721bfc5bcc67f16f1365e43986fd0c7d361e34782f50f6a0bcc5d1c94d0fa121ce09f8b310c8a0aa21b8c37108a5051e0a3814512da0aa235dc60b174512ce1b785ef09651466307851915c11a3e4398d9505ea2d942988297068632b419682e909fa1df4406880918de1a3c13682670d7620646d988131b2e145c28a86e116960a7459288170d27170c34946bb9012206c40686bb1bcd31be40d85a90b6216dc40c8693102d1a3e076829706a221cc1748809101a1df45b28343195a13f46ca82f50a621b4440c8db31026365c28b85150d1e010430981870c7a18e434c86ff07c231ba347c68f1b0d365e0ef866d0d3a181c3a889750cae3152347c1430d1e1bf431e4d8796621bf4676ca270c7d21ce5b28d47052e365417a892b06860bcc6cc8e2b1b2e09b413388731266)) (q (ReplayFast.packedGroup 6 0x22142ea868b060a106c2f485e30fce06fc53885710c7e0d9c320826319ca09ac13286af18ae226c6118c5d0d35338658583d9087a265c60c8beb06c61a2c25384ad0af2223444c841b0b7a3384131820519e700641d44ce198321a2c25685e9113216f431f4cdf814e04e25b5c2fd16d6226a66cc1cb04ea334630089b9046e083c3a14cc388ee11d405b8e08997314041bc8cb09937032c07b4c8d805617241004c838b6e0b4404e8a8d03822d2c1b78ad51aa931b614186810c99258e088829112c530de15582a7029203125fbc5bd1b492f460718bd095a30de41ec4a718aea15bc0dd81bf0aa22fdc3f34a3983521d4233ccc6f0fa91256134863e88af30641ec41af8a621a343ae84a9104212544148c95105e197c1c98679035e20b42ac8aeb0bf2115c60d828f05221d1440341af8a621a343ae84a9092a0e4c33c882110523254417865f0f3628e40d78ad10bd21a2c6d48c3714e106be64a882f0d1a28e43cd877f104606ec63687ef0502352405e831506260aac64181ae98db197c0ef8cc303f92b4664a882f0a1e2b442dc8c598c8215c2568c5b90d2e181c2ce854f0ae128e66a18ad0926319642158a39057917362e68c8d0d5624c462c86b518d9323664686550ab62a0469d4c8d86fa257c48c85f900e22a042364c6d90420944419882b105e0e5464a8c6d10511c0e1868702973f1a045cf449b8d6a1aac3ae4495892a126c3ae4c83803e05fc06f4c79812a3492637c5fd1ba9317e0ae82e298730bb4403475d85ae20ca082c8df0dca2ce437c81048e8b2edc3f746dd8e5a1d1213bc66904ed0fa6304875c8063244c006828105ee00c4135826507d2074c3ad82ab18be2dba1f4c7070e161b0c023807f062a1d7a018c22d0c7218fc1f4861300ba00c461c86dd062a1c240e98d5698a721ac19e4c138cca304a622c21d05c130de04e8095104e140c3dc41af9906074a038c087037607143ea82ed05ee201c3dc80a70a061a2c0e381a9035606bc0d680710bd220b417088310e9a244c4c487ef105e19b42d38cbd15de120432d4c21879e0f5c3024c11892a30c2603c42d1806145439d88b30e6203041c68478980710b44ba8475018238225f2c47708ea030c5194b798d2e1a741228c2896bb0bf43f486b70fa92a1e1b485bb11da024c0518a0d150d2d5e0ee8d7c94b304cc09c8e0f14b12cee0a980d294b310f408b493d869229fa185c30b101b052c3af445788ae33622fdc5fb14b11df60e584b48d63180c66f4633837e3342166c94d0f9d046e0e086c68037006c0b680bb85ea301c3e7401b859a02ec65f80bb0d6202ec5b586ad05d2006a059c52718f1006e19688150036293c1a88267128202745898a111886036c40688090efa08840b6811b18fa1a2c5a085e9102e2f945508633000e02ca358c1810d5a377228cc28700a105d63f688130a32014208dcb570baa17f459d811a817702ec0ba86b1017702ec49e88b98162027406d40bb817622e40bac6ad02e922e605d8b6b0d5a0bd400d835104ce310c45c87b4817702ec358c1810d5a0bcc70040bb96d6006c0b68351188609a413386b116f2027405d8a108c672c4c5ae86df0dc218cc3698b25139a2fee00380228177036c16a86ad1a021ff45fd80bb175e1fec26b87110d1617f457c4bfb962625043fa87f116ba1b7c31986d304b223d42f4860100121ffc5f2802296f32dac35688b996ba006c22180d716f202746468a11140230cc05c80b5000e22e2358c01b0d6202745fd4a0d89be13642248a0c97f71d6c50081cd037630825fbc1d9037101b609b806d02652dae3558e30969702746168c68957f0dcc45948a589ae271a3dfc7e3109e30f4445472389be311228cc28105061fb218dc43f0a461efa13bc3330571096634584d713c1006e00d816d05f60bcc17487eb17be207200dc6ab0692006a06ac5b10b25006e04e82cd003610b45a58b6b02da110c06b834705ea0ba406a8a1101b630cc4f088f5016202f426b800904ee24f41968a4f101a2d0440b86ad04b2205213bc09d059a23d400489e109ae035c2218c3305d20bcc1a3842d16962dac0b687f50fa22d043ff88a50d5a1ff412cc31b0082093464d8c2d0c71035623782cd01ae1f3440d80d50a3224f206ac09d100602f406d401b8692006c1798da2803705b404e82cd05f6199c5fd82f505e60ba45ae80d5157e284406d8b130162006c6fb87ec8037036c058801b127a1ed200dc6670e220a4417d80db01620b84171810d0036090412c8217127a2be43018055038a09da12cc93d0fa1006e17d82e316ae2c7c391801b04b12afe3e68e2f0fd103565fd82cd16ba0ba417982f5068e0bec0b686ad0cce027422180d705fe0c045bc8e3117ee02c44898a111626001c6018c370e22304432c8abf1186108463d80d50a8614242db84d70912123c6128b4109760e444504c37949e1c9455f84211185304618082ff05f609644a54c03957e230c21085430e4a135c2db8a9684b30b840868abf1186015c63d85090d52096402a4bfb8d5a1d6255fcc23003e2afa5fbc09d059a358a5f7c0971805240e21085428e4b18f42a0860712050c6e1a48723063610844c187250a8617ac57449b393661a2a06ac42101aa260a55fcabf0a3517962f282590c452f36217844c914b2294349889e8e23148c2e34633808e) (ReplayFast.packedGroup 6 0x9143d14a6990d221043c685430a7a10842848513189a1a6455f88010cde29a25b2c0a109c211343258a0515aa05dc5468c8302362c443058c850d312cae02280af11262284434878d16561eb4168809502ee036c17788a710320bd44178a2715421a2c0df81c10d5e1f9c44d85fd0c06350c5fe83d9189e2f644cb4b2b808a02bc450886910821e34471888505ee0bd43f3882f0d5e1a2c44d85fd0c061db41ec8853095630623b6c41b1326388c28784e30a8233040b58c4d16f218f235dc1cb1af102be0228b410fce02bc3e58b0b14d60f646a081111aed03ae6c980eb1201104e2558dfc839304446a040af9682329a022c76d113202bc0228b41114102be057889b08261f2c17a81c8882702bc44d8045129a1abc4eb41c98d5e20ba057c41310f61db444c808716260114110853110d221043c6868d05ae2cac5b6850f110a07244a080af0a8613843e58b41112633ec5b288010502349c3d6894d1afe206417d8681061e34bc35d86989a4f0384616863f0c6e34160308c4c96cb14c45b28087162621a4420878d0cde254440c8283061e374c3d680e1185a2b9c03088b099f70b4416387ad1ba62002530c86910821e344898b1511da200439d836906e6214c4bf829f05a21eb40cb8a60815f104c298868d05ae01143b6889910f62cac0e4894116da143c4428b65010e2c4c43488410f1a10842998c4d140a114c56a8699015e20641878acd0d9a33945a0889299cb046c58a40af844221ec43488410f1a0b545a0889306e62afc4008d35015d2afe3618b6e815f21ec420878d0f5a02bc54681191a4d0726209887b0eda22645b6853503922a340bb8ad50a622d94022822110821e3455f82d516820be4449811b0e312afe0e4817f082621ec0438b6d0a6a114c29b8b2b0a622d945898045044221a4420878d10320c3c4588ae70c7a0f9c67d41c9882621ec0438b6d0a6a114c1b18ad50a6e2cac2988b651626011443488410f1a33943e5894d10320c3c53f806503922b9c31e88930bae0f9c55f4ce5882621ec0438b6d0a6a114c5028167165614c434682d7162601140bc853116ca088443488410f1a2adc17d86990c26313445883e715cd2db659584130a621a3416b887b010e2c4c022886910821e345a88b6d02ce317467281790f9533964a688190d021a6c17d8ab698bb313434b8b79140a14e431e4b6d882621ec5958087162621a4420878d0a8210845138d049657104c43d80451652144c40c8b2b129a1f2a595c4e119c90116209887b0eda2264043886910821e343f38d631626317440c8d610d5e226c5138d7d16da1eb46c3851316a2011439c867d16550116022872f0e0e0e346d888851a6a200416383151b13074c3ad4d878f1a21044348b6d0f5a35f458980411a0a143c4428d3510020b1c4898d89037e06f43098b3296db2c4c1688b6d008234146c48613189a2b9c26f8d869b1318dc31c85331b0f08944fd4d0596a22f82020c0411a092f866268b790c712db61688b1302de144c5b6894101c22ddc34d896d0cfa2f844594d7d88362c4c43488410f1a18fc31b826304ca09ac6be85131846059c0a08359063a200416388729afb182c5df84df189935de17688189ac71db444c8a671142104c3f382f70f9612540554d618fce0bcc4174d0584d62b9a52ec4a114b9317617687e68edb14c421c841310f61eb400d876c88731adc62e44138826206421c889905d21db2373cd050f5910e6209881908721eb405382ef0f9510e620988190886021c174882f0d5e226c168830f0d020a0c14f81bb05da1f9c17787cb05d220bc33988410f1a3584400830d1a5e259439f8bb70d32074c05a850d0c161c1c38684390d8619340e086e69ac309d466c81d712ce07f400c85d301c200a40b38d4791fe0d62682c9550d56226a209cd050f5a104c3f380871a8e226416882f3105e1a2c2f48d6302ee1f2c1488d5510020a045008d61037e0aa444982fb161617fc68683d89ac7104c3f38d050f5a021c6a3889905e620bc34585e905a2036c6b08d55100135861688a01017a08940df888511261c9c4298a6714a93556148831d11ae266a6a3c67316d71adc5b54d0588261f9c0538d049a8b23f41ac4413929a02a46a28bdf19c222641638413063a20026a2c213129a02a40438d4511322f7c20982fb06a621ac18e8801122606ec3ad8235039a01ac4b34d45929a33840544d43816202dc05a8885100219bc49b4b6b96d620ba69dc86b00aa34e608682e29a4f046c6a74d25863a359a67fc1d719fd238e21d849708cd1b6636c876a8e7f1a0447146178172036c58f8143115105a605c816901b50e8627082cb012e038406d88eb1626281429e89ef0742018c05c800907ba0ddc394873f0dbe1b0428d83130c2d33960b5853c93df13844f74a7186c615d24ebc81905d220ba4c7c28f03ae0f4c6b848d783ae341a24ac5a911ae12544eb802b032e29ac1ec84f5038e23ec65b8d2711f9235e2d485f90ab6263a24ac8a10b5220bc46b855b0929235e41782f50f96228446b89d797ae36ba24ac92711ad104e417868b092a214c255882f082630644eb88d68827104c41744958bd216f420d84950fce180c5388413814e104a670c6b70d6a3176355825094e333841cc88410f1a224c1c185b908da265c3b0846b094e125c1ec8655111a))) (q (q (ReplayFast.packedGroup 6 0xba30dc61b005d15862b0802e83bf077c01746658cca00ba335c66b005d197e32f802e8b87170c01745c98b9200ba336c66d005d17162e2802e8b83170401746238b12188a2d3c5a7005d16862d0802e8b3f167c01745a38b4600ba2cec59d005d18862c486208c4f162445045d38b12189a2afc55f005d15662ac802e872f16241cb459b8b12174a1cac589072912562c4867088c733dc4ee44618cce0c6a223c22b0c7d10e61c6873303a50f1e2db863c86ef05fc68f434d9312003c2b7432b81322f8a161caa9017a275212cc2cb017205bc06d41758b520d8c1c1856f0b921544017412d82ea1e62057c9fb08a62f3456a81c1116900be057802f0d72223203fc569088a1932022c5f105ad00be01780450f5a1b9c1688898808b00bc0228801058620bc16386b711310116017807f11320b3c4178b6500fe226401782cf105e04b442981a7110a011426b88410f1a143c12c80b112ea21ec28184ff09e21f2c1ec85d508ee14ec29e8643086605ac68c8acc84b300bc03f8899059e20bc0d388850056011426b89011b2603d407e808708c2278443d41a78056033452e89011b2504b6017807f11320b3c417804509ae106c29d86af1136143c6e98884820b2ae44ab8d928083117c23180fe805f011426b80af005e141427f83ff07fa1f2c43d82f701421f9c4fd81bb0e7900be057802f0f5a011426b804105ee0bbc3f38819020a0f64278887b014227ec0dd82750d1208dc10881b11b2607ec55b8127804a21aa082c275009b07144e24041815e01143e584f507b2010440c82ed0fce04142fe802f0f5a065c0228563042a01342f38863034e00d41954105808a1f2c27a83d90082206417687e7005e1eb46bf80ae809b140c43d84d7010e27ec0dd804c808301143e58041025a34b2020c0af0f9625343f380450a0621ec01787ad00fe226426b8ad50baa065c1a1886910821e34357889b024e0d3402082590cfe14342cd853b0d3634645988421020909663c6884110d200bc1a18041008a135c39c872f0dfe096420d89dd192e388c0a1838f030a017c1d34259908221a439d872d0aca011426b825913f6114c0de837684b3028c12c4041878a01021a6c49514cd096602284d715aa0962020c94116a210642f981430c7e01041328a7e84b321a4420878d1165049e434878d112622840df85f10ae229842ba808701460dbc0988c4f02022ce2057c82f05e60bd417487cb11b2206203fc531087100be02284d710d221043c680af00fe1adc44c834d10f62a3422981bb052a0d8c01787cb09ea14141ec85d5096a320c449402f808a135c05786b711320d3443d8a8d00fe06ec34482f702ee1f9c12c8101024e00bc39e4259808a02bc35b889909ae01fc1a6887b140a1abc44d878d13de10845898177114e210406d8baf189a1a6417d82ef10322a3414a868904b221a44cd82e51002081c1d08313185a34fa1a6c045015e1abc44d807f0d12135c420878d0a0613fc27887cb07b20bdc177817717fa17543f3881913ba036c2a1853d119e085c42980b1175e14244428acd0876124c12084890c4e381216bc1bf1541034618e80d080ff025404e807e815f20bc00d82f500ff21ec28187ca808b01145b58898808b011416b844710f5011616b887b069a02bc45087a30f96224c02288410f1a0f1c2ba857106c600343208647132e1d84235865108761dac44287e705da0bcc40c882f0d5e226c497850f05f611dc17080b100fe06c405282c1017a20021e3c29d069b1e8c3e58045069a226c357882f05d20bcc40c87e712c624aa1a6c2d710f60f1c05788a10f461f2c4498673008a14c43468447069a0d8c4cb846b0856194421d88850a1e11dc058876b0fce0bb40df88191226200449b86bc8ed736bc2fe88ca888f1e8c31a87ca869b21a4420878d0aea2ea42b781bf0382190432387e7088e106c1d4863f0c6e01841238ad918461a6c598834d1161111e346853110821e344298a1d110a143c4978cc305f61eb46bf8250878f0b5c43d80af11421e8c3e58893008a21a43c683db083217bc31f8637048e0f1c60e83e5037e1f9c46585fd07b2258c60c881905d220bc357889b165222c40308de90752143c429849311090f1e05788930bde228420c863f0c6e091c1e382d710f61e8c3e5804510d21e3429d854302860194374876b0c32143c44288bf0876251c235849306c60e8c42942d7815e2284449844705ae137c25942d7815e224c45087a30f96275c2238a6103822c4c43488410f1a0b5c6348bb317a50b5e3d187cb088614c434682d7037602bc44981bf0fce09d44f288a1008a21a4420878d06d215b42b488530d1617f41ec8963103231b453a842d0f5a2db44424a758d020c3c594828b14d22b9c0bf8a7496db065c595c02b094203fa530cb13088614c434682d710d221044768b2506d20dbc397838d14c236c44424447815e224c45087a30f96110c4eb85310d1a0b5c02288690f1a027404980a30f5a065c099810116720a742238a0d08960dbc6278a270ae1275e44d86af105e0bcc3d187cb0fce25344eb47a3815e22844498b2b10f60bd441787a316cb1abc44d4a698d9a339446f47a381421384226842b11d60dcc4e7885313c222142598b13140a2b5443488410f1a2d943d684a114d205ac0bc8c5d189a14dc31e86990c6e) (ReplayFast.packedGroup 6 0x181c30583df0fc616643498123015e222a1efc8810cd6027449d888f122606fc115888b07be170c2ac88010b3916663c4883d0fc60be434987190236222a264cae10d321a6c15386130e922d121fac83d10c2190c5a38c3482af183c5568593117a222a082c93b111e03cc3d482d105021d644738105039a0a9c1558d2f05f602c405e88151102055c2d8860f036225142cb82e10a120e1c3298b1a82af03cc3d482811276223c1688877039a0aac05e8881016a02c415382fb013a244c3ac882b0d5e239c3c4883d10c2055c1fa83df185a08ac44586930fc50fd6440866b013a0b4448981bb05021abc3c4883d10c2213c40084af111616dc7198b4b037e2afc1b187e300ae0ef467a842907ea1cf2257c7cb0d121dba1efc09d1276223c48981bb107a21842de84af11161a4c49287e306c60bdc1128273137a114c31f860b085e0f7a0abc66b03de17242cc83590976121c0ab88c4820b21dc3d4809d111e0b4448981bb050220ac4738789107a218408281ff0616170c2e4888b109e30b4695430b8b5221dc3d4809d111e0b4448981bb05021e2441e88610c1e335440a82730fc60c2c2f48c2d047e222c2e78b41129a213c1ca84bb09ae0ffc635844d08a6141c440842b06c61324552848486171f8c30785a9050202743c4883d10c218e431b80690616222c2a88e33115a11ce207831511610c2e3c488610b9e2d0442784d715aa2f34229839b141109ce11582250c7104160dd826304ea1f8c10081bf045616a444586390c1e170a079c75910561abc47388771276223c079860f020a1ff41638b9f102a0c2c139882b08e60094435829106b20b840cb8d930f8e084417b87e28617183c44787fd173e205414082c7039a06c415382fb06160b82139c60f173e205413a827b04e61f8c1858d3b154511ce41581fb0376280404380a10f8e25ac1ac80f505f633ba082c93b111e1d6441588e70d5e03cc43b8473110210b4315884f00561efc4bb82030b9e222c2a88c7518da1f8c082881492ef0d4c47e89758192241a3dfc93b111e11cc440862b109e00ac216860f0b6207340ed8aad0b2625146c9888b0a9e19042aa85cf15c2249c17d87e30f7e0bdc5b347bf810e028407a87c7019223f46b3462b8c1e16c41c48c470bc911ce69a81a7019a20541ca868115da2c5c17d85091a620abc483430b8c1e11ca079c877111e03cc329828f0ffa0c2c0d988cf0c0e11ce5cf862a86170b1c13f882b111616dc18581cd03ba0a9c1558d9305f602c41ac8ab703da1f8c07a85f1083f06fc0438aa08617222c2db86530cae0c2c01585c908e6080c2cf87e304c6181c606430b858e222c2db86530cae20ac427841f06d211cc00c83a5070e168c0fb830b0c570a4440a447392ce20aa079c82b10ee223c07982c70ffa131c33681df033e009415e889b019a170c2e48881096e222c4fb884e81e720ac07981cd03be07743fe8d931a5e1d6c40a82fb06b20b8c55b88fd021a2a8c3f140f3957a2ae4445882b10ee25d43fe862b1346213c1b4830b102a107c13a81fb01e600940748a5c883f222c3f185f10f7d03ce1b481fb003200941d2886b070e0d64171819701e625dc3e3848717622202185c30f05da1cfc4b287e3061609d40fd8019074a0ea4239841f117d18ae41581bb1402021c05087c712d62b7c05880f51516006401581f3109e0d641b484af10d60ea440a862b173d2b7e4b2875f102a0bec544c35905c6043447e497590ee1e2441e84c70cda236402b8025057a34240fd80b1019a20540dd8881061e2c547038a8912e92ae62ac85c31572071c5614ab98d261f8c2e1882b0056226c17682f715721ff255ec82b0b5216f42db884f111600ac349889b0fc61ff416382ed05ee2ae640a87c712d6258469d827b06b2080c17d8c649557077c4d149df8192015249dc67313be0bf449d4aa385ee1f1a532ca6505712a6e5d980a3189d285600f8a1483ab0a4410c81d4951f09ec03e4a7d84262534709447b8a1e14c46a480bd06260c5423d847706ee28cc21583990972119253ac66d0581299e21d866b0cb529866b38d0694bb21ac55b415190d601540a88358949707642d04a398fda2e8c3da40c78026031a505c513166214f24f1c493090925c604a8bf48bcb0e242da860f12e202c454d8af08b1316242f2402f96ae00ba4ebca39005d2756551802e934f304c01749a3991a00ba4d0cd13005d265653e802e8e6f1cdc017497b964600ba1a2c345005d1a3e347802e92c73324017495b93c600ba4a3cd0f005d1a4e349802e924b2494017492b970600ba494cda9005d24866ff802e91e7306c01748d995be00ba469ccbd005d233e469802e919b2af401748c1951e00ba45acc15005d078e0f1802e9143282c017489b9b2200ba44ccaef005d1d463a8802e879b0f340174837906e00ba3b7c76f005d1e0e3c1802e912723cc017488d92b600ba442ca4b005d21ee466802e8b4b169401743ad875a00ba434caf7005d218e633802e90a72aac017484195d600ba417c929005d2066580802e898f131c0174801918200ba3f3cb0f005d1f2e5c6802e8f5b2b9401745818b0200ba3d1c9a7005d1e364ca802e8e67268401746ff92f600ba373c9a3005d19c6490802e83cb079401741dd83ba00ba2ccc599005d07660ec802e87230e44017461f8c3e)) (q (ReplayFast.packedGroup 6 0x1cdc134884703c61ae458585590b9210242038c2b10ba19ac1c886af10811ae620284d70d722e54018440b8bfe1f9a202c8230e6e078c349875c83c7078c01881af10da2194204840b080a16dc29d8a290c6d078e39b8269108e172420484070f8e1ae44118745165e1fd4321847510ba0e440f146b58cd60e442d1426984d2208c35a85818d7200c2134c1af10da16f435a80310e6e2e3c5ac85e904d21f6c2c0885909ee1a2a3dfc1cb13a91606203840507460d8c1b4858110c91ad60d7886d0812101435a85e919ee14ea35ac5bd171d06be35a81ae8e6f1cdc436893b0e6e21b429881af8d6e1aac0d747378fc600c43df87370aa2219420584050b622e5431e84d716821f6c1348b528fc71efc3e3c6ad10e11efe39b8641165d1cde2d887368ebb0bcc3ed4745860638aa39bc40708161642330c5fd11990b364658d0110cd06be6da81af05fa227417982e905ea33ac166881a84a30c344bd41af9b6a20c40d782ed05ee376c40d41af806220cc6da88310eba09443ea87bf0a06253440d86810fc62f5c21e88cb105a06bc2f4846514260d8c33087c70cb60a3c3f78745061a20a457087368f8f153c2b085ab0add198633186610f8d1f8e3ae867911951f1e3a288288f7f1f543ae8db5106220cc1288031195a1efc63781af015230623dfc75d0d1613c410982911c251ea616882cf0f351e266c981db136224023b7c5510b660fa456e85910e76092c4b447598cd61cda36ec06d02aa04ca33dc66d1a11108e1ee83750dba108a2e2c6070b4d11760ec89a28527067c14944278b9221ea209c1b101a10fd62e4802b11350c8614682768617171433d40e78ab2196a057c6570b4d01d613382ff06a101362498670806324ec44780af0eb220ac02687e300620f3c278843d00ea0b1c16887fd0f520c2c44581bf0b6e17c453880e6861722d46e983970826109c473407589e21a2c447882b0fc610f427883d7079e181403a82f705da1f1c40a88e70d5e2ac46d387fd05020834043829f0aba0a4470d82731a1a183c190866b0a59083627881c9879e072203ac5a90b6216f42ac884f038e2462018c04d0fc61d64057893b00ea1dbc3fe888f11ce00c45fc83d907b60834445837f061508363d48443111e1e240df845512260d8c0068087011628ac1cc8c4880631ff414087a905a21e2441e88610baa0fd422e87bf111606fc2db84550be20bb4195829f0e7a15c4045820d00611efe2fc85c3105d0fd663a83f48edf20ac3f182ed1aaa205203ac04d0eb202bc49d87e3111e01d41b1876f15fe1154445476f80ea1f8c22e888e88e7077c41b445d86c611541fac88b0bf20bdc1fa4455837e16dc2f88574884f2204315884e80eb1f8c03a850315450afe2fc8bf081df071c25a407d8cb2194422a845d00fa03fc01288ff11b501f632886591b26067c19288da80eb223c41587e300fa0f6415f87fd01ce194407783bf111601d463a85c881df039c328842708e611b463180ef01c6245a239c4270ca2116407580ef12a22962077c03d151e23fc4d640e788ca11ac25580ef014e039c213803d12122a3c47f42bf88e61964163882b05ee0bb434587c7102a239c629896b15be029c0588dd880fb1dbc3f1407583ae26b415f832511fe23ec6c9806b00ea01f23b7c2f70d161f1c20080a71a951d266c980fc88e711ac0538aa2861717fc0e38b7e809b1d64057893b061620ac0268bf90d16180c1ec81c51682222c34586030bd209d4239817519760e0a239c43d132e119407884ab040a07ec2cd81d8861702bc49d8759009a2fe4415888f0f522d0444588e706161f1c23987fd05de2054146831d1336256c3a38d0688e71ea404a82d117f208843c4883d10c20a043a485b10c1e244c5a0868b111617a40e0873d0c7218dc03484728e930a043d4809505a22fe43c4883d10c21a4c44585b71226070434585e90e7a05cc0b48c7f14061b346af82aa8e7b0c4c3098a410eb505ce07080dd02e6280a185c93b111e02bc3ac882b038a0b440268bf904ea1e2441e89e507b210f45eb88cb111617a42db830b03821cf42b7836308ca253440a830f076e1ff466a8598876f075c0fd81fd076e166c264c56109911cf649d80af0eb201344158275038a27941ec8bd71116223c16888cb0bd216dc18581c1087a1e2441e854f0aa2221440a830f0b3213243fe45999a5e25940e980b5169113263368bfe861715c42648574809b20ac13a804d0bfa232c18587c689930d8c3248997010e0a7a1fac8cb0f8d0f7e48e81b70ced0c2e177881483df21ac17141579342009447f4105839a169a079c283014602840498ac7158a0b7a057c75911ce21dc07980af0ffa20ac49d888f0f520b4404e810501b603740b383f500be2cc41858815063a266c14683591a0e256c0f381ef039a16c40ab430b8f122184177830f0311041649d888f013a1e240588901020a2054177830f05da0c443e387e30e8609d41ac82fb11fe015c4fc410581620c741468937120e256c33781cd0b62183c4a28d6f110102be49d888f01e61ea41688877013a1d644738281122606ec082801901ba284405c80bd016a0fd4264830d06260a9405785b102ae07e418540af9276223c04e83f512261e2443080af0d2e2d143ab86e50c7605cc1158598815f027449d888f05a2244c3c4883d10c2) (q (ReplayFast.packedGroup 6 0x16c02b853b09ae18a431885b705f608b41038d7a845b0f9417d868d0ce608b454b854d05220b846868d3b0422309257bcaf70a792c060e682a5181e16824b6c5590afd0dde2878dc508de373c1bb8a3317ca291c605874f8c16313456684e3881a14ec271896a86ef143c6e2846f1b9e1db44b58c228547143c05e82cb07ca0a8c15584e906260c546e2837700b90a8e32582a308ed1636287864708ea19042c68bc089d30f942878d530b620a944a243e5858e00fa1b5c02b095603fa01fc50f1c1622a4497869d12da030c32182a708ea092c2c7803f00bb011c38581d2807f143c497867f1c1611bc6e7869d0cfa22a4061896d054e092c32184750b1e2b3429d8541039a181c1c385a10b52030401f8c7b02f20ea41f286cb0e761d3c274836b0d8d016e02d805d0a812bde033853a807f00fc287846f1b9e24bc57786430cfe19f423a8acd071a14ec397873907d618fa577c50f1bd12bae26b8cc509ed2ba6340892f0f8a1a6c28686990c0e2ca43bb87bb15c2077c187860b1a2222fc56685a5184e1ef2506c0db141a037233dc1df0cf52b9e1b788b282a3161432b81b1113e0542572c5590b3d2b7e27a8dca95bb02744894a6196d22d0248cc31d14c2266a239c63d044e18da13ec5cf1231094e33681df10b2170c239828f1802094c38281c704f92b165a0854d09ed1bde47e827b021a07ba262c5bb06d215bc69485751752191c005809108961b3c26e84e50e81041e3408287158e1b1c5ce86f7098a0bbc0834abf8b6a2f7255ec19d00a92aee43582e09573015c2074aa587261672551c20b1abe1c3a54dcb0b14d62dc23a5c4e90d821d2a548c2fb061a204468682e1043a2dc2547c2ed10212a1e01481fe94ff317c35448598cda2162534c5f30e711b7608886dc94bb13b427d83d8819b03340d180fd051e009c47f8d3094b313442954a1d887a13ac4514953814223aa208c2f70442021c4a982f30fde101406b84430f6a10445858a6b0aba2be452e81110522075417382e303de1d0c0d8835313a2227e03581fa880b088452c889f0ffe19cc50e8cd3080a2a823fec66b08761ff250ec1bf0ffd101606b80870ce61dec3f8844305e602543f787b508221abc4028405037e1ffc6ba8a6b16161cd44658af90bd2265c60c836306fa1fcc25c85bd0836312c2378b62880b02543da84430822021c110840518ea1ffc5358b0b15f208344a94405812a0bcc3f786af100a110c208808704422874237850f14fe1fcc20287ff113e29645348849909215d253fc0d7010e19cc1cc85bd0836308c25c80d9152211b250ec0950f6a110c208808b0132021c3bd87f10ff610ec50e846b0fe60d8c2de841b074636041c74a6981ae227c3ff822114b219cc3bd87f108de12e41cc82f3037e02643f785710d5e191c402850f19851cb61ba872d0e7510162ac878d06fa1704205840515f234f421e899708ca021c2558a5d83760884537829f12a60bdc13f8a9d02221ed21f1cbc3004500ce10a85fd046d001600283e3006529663e885f10ffd290636386cc9457181c2ce4a0d80be06223b7c54d0331078e0f1876e82e7078c0b94a0983c62a6a3b6c1e30ed90e860f183a0940f078c5344a0383c6301a4fcc1e316411f8e0f187e293ef078c5a649e383c62832459c1e31165103e0f1840e9363078c61a498783c630a24bdc1e3189d1bae0f186ea92d7078c53f489183c6224249ec1e3185922c60f188b08dc7078c371493783c62ba2484c1e3199d237e0f18c2e919b078c5e4431983c60c62462c1e3177d230e0f18bc6916b078c5be489b83c62dd2447c1e315cd06260f181889117078c599488183c62dba43dc1e311bd21de0f18cb490e7078c592487183c62e2a1e5c1e307951b060f186c08d97078c365473983c61ce23a0c1e30e811ba60f186e88dcb078c37246e183c61b82023c1e3008d1b7e0f186de8e77078c39d46cd83c61b32436c1e3140d219e0f18a0290cb078c4c3486183c6230a42ecd4d10f921660ef88ce909f0bb43cc449b8d6e126a423c41b0c1e312c113863c907b204466a87f8905f0bb440540a9823202a2415c5e91895208e21283ba899f133c32d44d389a6196a40ac79500361f52400c61104ca18f23a9c1e30eaa1d4c39887390cbf0e2c1f4430b8cbe0c2a3fec39113c51fd62b081d90d691f9e5c78be0874305dc1d047e3828224f2134c269150d1f6e0a08872841b1d1410647c7802a377a3aec2211c3d1d162818b408e6f0b1463c46bd832e337a35cc5f118791ace0cf8a8e89e713cc6d3453189ee2aea25bc531096d12ee29884ba834b14c40d245078a62141a25cc5310971153629886bc885314c4214452b8a6214aa294c5310a5114b6298852c8063153401841a1834200c20c7c18f0061064e0c980308a3b147401844ef89de00c2276c4ed006113ae27580308347068c0184491892200c22a5c54b0061127624e80308933126401844b1896200c22a4c5490061109621280308a8f151c01845218a4200c228fc51f006113ee27d803083330664018419d833a00c227ec4fd006115162a28030894f129c01844f789ee00c2356c6ad00611296359803088131294018440787fa2fca202c5f912bd078e1348847035e21b439b81e308161ae458583d9080a21643c6837d087a06ec4cb88b5010e244c3fa4405880a) (ReplayFast.packedGroup 6 0x17e449142eb89e2264215ac42d0a1e20620fac7e90d562d743f541f3807a1e520f6c46f192a234a0f5cde91161069e0eb81a683d31964328843b16760aea0d5c1cb113e332a0d4c5d51165069e0d18189034e241c0588581051e0ae43378669160a221c6a9889c834f0c7440d82fb06522bb444e41898312068e718883083430c9c47f88fd149106260d081890fd106860d088ff1a29068613a866d03be012c14782bd05720ca40d0894f038a158454c806b0c4a169c2408483047e1ac434484d309a9068633d81df0cda0a3c15c832905f6221c40d889d0d0224bc2c041898cf6217a075c0411ae2009419081fb0cd21afc1278189156503a602a8d6d0342208c07e83871631038e0dd8bec8083374c071803d10520a3c0eb827700820bac409404181c619a40208c011bc5038e07187c5111200f441485cb014e0bcc17487e11a46204a071c03d05ea20a2066c0ff1b1a075c1478cf90432193c32881b9038e0fda03ec2711bc10106012828f1ae100f60f6803d03e607a4074862e807b374c06680eb00fa0e5c0eb804111fa00f422181ed035606b40e381a301c618ec14983250672098431083d1070a10a41dd40e383ae010447e820303da071c0e2803d01d61d242d4844300fa06ec07180ad06b2349417d832907e2109466e41a383da071c3c481d7008223f410188a300f903360eb804111fa080c3c4867303da01f40e3859b03ae010447e81ed01d6068c07f803d088602b469281c5094a00f40eb804111fa068c07f8749010e23d41b180cd056a0d62075c1ed038e071407581d7008223f4101878900fa19cc2cd84b106b20bec194831d07e2175c4c58cdc807b00f40f681a912ee23ea020c32712e900f603e81ed0b5207d445d81a70b9e0e5c48084ab007a0eec20a81eb0d5e01043c481ed037601f40e2837105f60c741d883f10be21fac212c60f0a610fc644b8aed102d0ec64c4895d112d0dc60cf8358808323fc21483f1008107ae03e81a7072e12ac1dd842511fe1524020ca1f135900f625585cf034e07b40f581f50b520d8c14783b106f206ac0e28041007a0ca41b8403d834e01f40f681bb007a067c6c988ff04c2181c1708905112e220c6638816807b0dac053803d0d66351a252c8f30fc1010603e81a311b2322402080a7006200f4252852f0d660f5c47f80550c420982480c07d03da22ec2e781c51bf221e2479c2ed102523660d184a701fd22ee0f681c700fa1e24451c6730b351d2648087488f131adc0f681c7112a01f40e28e288e9f0d9443d46d185e2206a0f4c1ed03d2009447f89068d23239445d88548c6316c42c5c60f15c219042c942b18a1e25120f6c58b0c62076c6c982b101fa00940f68d46856318c40ed8d9301920ac46a2463b9b260a4c4ef80f88c6325dc3c481fb0c5f00946a34629804a2fb22ebc88915da204a2c5c5d701d60d6447f80250b15175e0eb89768b17075c0fd44c791122ab4441444190a22ab442b41578cb61aa421e852880fb077c46c807d02ae07ea03ec4c70096077c336828f12b62694194856113ae18941eb85df088219b4479807d0d15110622084c88a631a6462c86811915131e14784c687eb251c490885911320a3c4ad8393004a097c06740cd80560fd406689ad072e208c47f43e18abe177c5338750873b19542cf425387ce0f841d141938342064c02a41898ca2094c0eb83891261061e1ec8505136503661998d0c80cf07342d486070b1619ac572406385020142030c1870f2602f4165806701be016c5ed875f062a1ddc1898a0d011602641ce87c3144a1eec2988a4100c2018c00f863d0f7a181c34a860f0b922c02033c05b030e1e4c05e82cb17b61d7c18a8777062628341ce87c3144a25943dd80d90312019403385310c7e18f430386950c1e175c23b8b01086617242e187bd0f920ea41b385f10bb330243a045318b6e16c42de87c90f7a071c3c6439d817a0b2c21689bd013a295c48980dd01b6003c1ce805f10c1061e02d868d0ce6061c3e18531094e16043dc82f30f6632b4562868b0eba1f242f484650b6e0d8c4ec8884830f035c02d81870b021ee22c6c435018211da271c4e3071a2f04397867d0e71138e348864d0b1a138a1d5c3871be20eaa274cba50f31138e2ec838d07d71cc439d43e598562bdc519439f8b86292a1bbc4ab11450a8e339854c80b7016c15184e907ca0c4c18a83030a1e0ddc5778af70842135c676422d8c9a03044bd405b87ca0c3452783e50606016c2878dc508de373c274822d0a1e13a402d82c708de373c151839f1b8a16a42de85b707d606ec428802b134632ec0e681dd04ea28946c987e5016203f40de84ab180621e21f5c5bd09d2016c15181bb0a1e11bc6e7839f0d1a16a42ac858312da0d8c2f483eb09c61b441c9829112fa292a271c45d10950fae2378dcf07ca0c4c287842d18562d444ed8be5071a136457784210e5e31dc39c422d837616a42de85b7104220b434986d10faa08b4413439f9b8a06ec2de85b70f3e1eac349878d0f2a1e94116c1bd1805016e15184e907ca0c4c18a83030a1e11bc6e78dc500b62f04321867f0cfa11d41168af70b7a0e343978739081a0fac31d422d9466261c1cf84e280b7143c1f28dc508de373c15184e906260c5418185bd00b628cc523874e80b70f941868a4f0a1e0f94317854102f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe244344067803a019c3d98565020a0e640fa8673119630942f4843d09e611942a28291189612e42ae8a6680cf0ce40828795012a03643e881f505961f5c3bc868b0bd20c842c085bd097a106c0bb82590c6e18fc07088a71a09007657f801d0ca60a243f58105073203640fa867300ce1f4c34585e912fa09fc3358393073d09fe21e8399092a312c248851d142e234455a4067820a1e5406c87d1050e0c3434080510fc22b84335401d85121fac21e8363020a1e5400e865b0aee1a2a00ec27f05221f4c06c87d1061a01443f0868103ea0b2c3eb82a91a5e1a6434d80b100ce092c284848f070e25cc1d2801d10cd014606c87d100a207d2144c43d06c604143ca8289010e0c6c2ae865b05220cb63e982e90d5e1f5218dc0d90fa207d416587d70ef2199433385b50fc202f41c48c71039e185c23c80dd12e610d400e8a40851323e4356836301b207d408283990ce612e4333831b070e09f62de8d20820b09f43f081050fca0e6c06c87d103ea1a2c1908997065a0a2402d87d508271abc3f5439b820a1f940fa85bd073209f41c987e101b21f441b1837f1c3a1a2c196805b08361fac1d183890cca0ca2196c4a70b02306414487d4865317a42bc8577145618da16cc6650b39041608287eb03ea16f413e87e101ae03643e887d70ef21a2c35686af0bd2106c3ea82c91156260c52a863704ce1b3437080470dae1da414482af06c60db42358bc5004210ac61d86190bb61dca157c56f1752154430c410583ea16f41cc827d07261f8406c87d100b6129c4f585810faa0b2418181050513029c6e1410581b21f4416c846d1832119c345836307f219442f4856f15a6355c2ef810484fb09f447180a70f66157421d82ef05ea1f4c3ea8e1b0d5e1604345866b10561faa13ec399092e30c440788d484a70a2464741f38c720e6c31b407f80fe31a207fc289175903a606c87d1058e07d2013c42d0962012c01380e9171203fa06cc27d01b207cc194831d0fa623fc02b82fb0fd61a0412980d906861f5c3bc8ae10d361a641878b290a1a181c62686e512821c0451e872310b21f9213ec58101b107ce0f982530f6603642c08a5b0fc219bc17787d30826342212ac0d1051a0d5c3a18255123107ce06c86af0fd607cc129827d0f2a027415789070162036c0b383590b021fdc6e642af839a07d406c86af0fd616040ed81df0e8616c4307894505620d642cb85090fc223f41c382af152509f601e80d884a709f4196845b0fb21fac06c82fb063a1f4c3408ae10b020bec06c831d0fa61a040fa86990c161a6c18785bd11fe015c1a187d70ef224bc5948ad90a1a22fc36f82530e2609bc447445b8fd6036418e87d3073b1a0417d8ae10343077c2e481a0873701a4458432d8fbe09f43f5832d073606ec1ce843d0642116c345439d8fd60e74240c28f1595109628186bd1ace108e037803a873b0e7406c439b81b20e6c1cec66d0cde183c3f0839d0d022f042c0439d8fc207d42d880d906860a843eb8779073a135c27b850f0562262c29e8af704920504375439d8c1e16c434585e90b02257431c850f13162f040348419048a354c0a4898687370e6c3d982ef14f61f4a1cdc56501b207cc28188cb14d6309421e8ab10fa60a0c14f808708d615dc14784d31a810cb613e87eb03ea03643f285b7135a19b4337860f0fc209dc48380b11aa6143c2c042b992b61d1c15c427d8d5e036213bc1cd12de077a06cc2770f2a09f43f281f50faa03643ec85bb102a1f7c196828d0ce6370c46585030bd20e743f5854d12fa108c2a8860f183e15bc1cd8636884719b40ef83e10c0a0fe41fb85610ea10fde2488c30873b1ab40c08c230836142458e863681b309dc40a87df065a0a343ea8dc31196250c1ce87eb0666036448e833d15a606c45c080d317950e7613b88150fbe0cb43ea879504fa1f940fa8dc3059e232c2db83990bd20fdc621828d0ce61a342a6897d073a1544307856f069a108c31b439d8cda077c2e4839d09910fde2f48943051a0bec1a38d0d067a0b8431c8ad303622e04069868f1796183c3f543f18fbe07d416782671b86232c2f485b70c72184c12687eb06a2060435641d18b22165412581d084fb09dc40a87df0faa09f421e82f50f660c84465427d8faa09dc40a87df04fa0bd43d9832f8bf2232a13ec7d504fa1a342b28277102a1f7c19683f105f60cbc31288590c1e1a7428482f51b86100c67e8c2487e309dc40a87df065a0a3417182e10aca1f5417a8dc314d6216c0888e1c856f1624170427d865a09dc40a87df0fd615740e381d716b619dc13e81d5179610ec1c980d3128e05843118aae84ef075c19683f10fca0fdc020828d03ea09dc3f582b70b9e17943ec42b787e21f9419684810c9e109415b80c900aa071c0ea42b7856e0cc4483442587e210943f244818c3a1096012892c87ef19b42e181df0c3a071c03943f187e21f64196828d07ee24740d8827687ef1f546e181f50ce61fac2e580a70ede0daa1f8c041065a0a343ea8dc307e215444f98389039a09dc2df87ea87e30a3433681df19f209dc6c587eb0b96140c05388cb07c21b740c3432d865a1f521d8c5c90fe90e160fa8ad50baa1f5c3bc809d151a2c4c22981bb06c612d43f2872306e3046c39d41f383ea0b440f9433985ea1f52185c4a906150c9610e8ad28643) (ReplayFast.packedGroup 6 0x2ee2005c01d03ea105c09885e902da006c3f285b713060bfc6738d2b13fe29541b4841b0016099c5d483a90c6e186436c802085ff0cbc1ed8417026217a40fa87e50b6e260c06c87d1003a1f5c3bc82ff0792154c1a68639069e176c30680ff140d0d363f2801d03ea16dc09885e905fe2ea41b987d9082e260c06c87d105920d0c40a87d70ef2099c140834d0d860d1c15480c1017e0fdc3748de507d10d3613382ff0fb204c419783f9082e17a40fa87e50b6e260c00e8343102a03643e882c90ef21cbc37088ab0fc20e2c1f488a085ff04c419783db082e17a40fa87e50b6e260c00e80d90fa20b243eb877905fe099c1408e33069a1b84180839f055224dc05f86ce85ff0cbc1ed8417026217a40fa87e50b6e260c00e80d90fa20b243eb87790c720a041a782ff069a1b8217fc2ff1c190d3e164817106020d421a6c739162613646a8432f83ea1f940988c21003a105c06c87d10bd205b43f587d70ef22b4c2ea85df0bc20d3419787e1084607341a787d90b92214a1a7c5b713060b246738d2b14aa002c1298267069d0cbe2db8983059222ac1978a5506d2099c4ed86e9126d0cbe2db845b13b615bc1978c6888b710b42db898305920dbc1b9845b00ea099c31f84838a6e300a22dcc5717c90d362ea8417026217a40fa85b71306007406c87d105921f5c3bc89ff074a26242a881bb069a15bc1b7845b0fc222ac62b86cd0b1a046a22dc0d90fa207d416483a5082e04c42f489830fae1de4237845b0b2a0e2c3978735178a1ba418082a688b70ba43e981cd16b5108e0fa87e50b6e23041c383910fb231cc6904417803a05b435687ea826300740b687eb0d5a04c434543f781b21f445d980c106c622843f043e58c0e2e620bdc05704da060c21088dd0e4904c600e80d90fa207d417a87b302f60e640b687eb0ef2135c27a850506062b4c1fb855f0c360f941648281073e006c3ad82ff0dca1bc409843e5839a269a098c66515aa0a043ad8c3705f60f94284813087ef03643e881f505920a0400e84d7073e0c0c3eb87790b620e941f8c6e1025f2b543618d51025e244a1d2c8ad039e0bfc6ab439f975e0dde18082a8869f28943ad814914810c0e0c1890282f700740b687eb03ea03643e887790fb20c0c3f2868b0d5a135c0bd87b314d613d456985d5059227740b88cc5083616f41a7863d06921d6c12586e11aa22312181c1f5003a16f40b687eb0ef20da41818d2b0ade191c22586ad065f137c26c8a08860717bc2f5801d06d203643e881f5059205b43f587d70ef20a047198bb30d5a1b3c45989371735018e05c81470a26053a00ec7df06060bd42b282e90fa603643e881f50f66140c612832f003a044421e87d906ee1c9c3ca82910fc2252c03143038fbe03643e881f505921f942db839f0bd21a241d2860500ce0fe43ec828105ea1ecc5c08cb10fc21e544fa80bd07e20cac18183010fd60d2435680df130621821d2c2e90fa60a443eb80d90fa207d416487e505d21f4c1cf82f50f660a042f086890bd216dc19e899905f6056c3af875b039a0e9432d83e1087615441a687e10ade27d406183630f2a21946318983094d0e9617d82e90fa603643e881f505920d0c33986510d420cfc2a683a5023a06ec0ea43a581b21f440fa84a709221e5403187e0873f232c6de433989ae2a120abc2fb00c504c630d86a881f307d40988197014e0e9407c80cb016203643e882c702ae1d7a098c197014e0e9407c80b101b22b0406c87d103ea0b1c3af82fb026604c41ac85010845049e0fa80d90fa2065c17d839f086a0ce41fb82fb01ae105c09387d2886b0b1c67780f4882f1f7c04980a30fae1de44c280d90fa207d416385810d5e1d7c3f5805b0622031219cc39f06721f7c1fbc0d90fa207d416382fb032e1d7c05880f9074b12ac3ec850302090ce606c87d103ea0b1c1cf82fb032e1604357875f122602c419c81bb01ea1f6400c85bd08360ea41b18c73096a29ac56984f51b7604e453c803a873f0bec06c87d103ea0b1c14080a70fbe021c2c086af0fd61d7c1538913067207340dd87d903f616f420d8019004a0ea4435836318e61f4c66a89248737057452c43398162065c06c87d103ea00ac07e84a10fc20cb602d8412863718dc12388b0855b036414087d084ff25ec3714123824a048c06d415785f63512033c105003a1f9403387d30d1618141fc81570d5a0fdc3f5827f0fc1055e1fc81050f2a03643e8828103ea0b2c19585e90b760e643eb8779083618dc31f8607048e055c21d891f010e096414b8b8711610a5e16581811306219c06d41578f2a03643e881f50ce61f8425c805b00c6287c23287eb05f6195432c8a7f02ad09fe06c87d10f2a02f40fa82cb0fae1de402d85810faa18141818c4307b622a414b82ad0a2a145c1258d1080cf00740334107849616ec4bc841707520e8c00f858f117d019e3f281f5020a1e5406c87d10fae1de417487d50d5e1fac5cf873f00a30b2c697824b12ca02d4143832b16f6041c30a8598803b03643e881f5020a1e5400e80670fa60a1c13f87eb061a01443f0843b08d6021c5cf89130376183c492427f865a019e03387eb04fe10ec33382898aba386a13fc0670fd600740fa81050f2a0e64339827f08ca12e4356427f885619440fa80d90fa21f8405e839907260b2c5128479039a)) (q (ReplayFast.packedGroup 6 0x1e5a132c2251225058e2818895113a206c5358b0b0aba0a441ec843d19fa3434284816305f61a74296860f14cd07ae04381ea83eb069c40140f980ce002c07c8087027a20b40f5c5b9037e232c2f48aa0827b140c074855d035e10f4281854d05da201c67e869f1c3503e60338503001603e41b1813d08ce232c2f481af1062153420d85bd07460ea431f8637070e00641318607020a338c5858aff17d615e42bb81ff05b20e2441481d7092e118209ec3630a06002c21e88cb01d217a441685b9020b06fc2ba40f9903e1dfc28183990232265c235846d0caa194421d88cb105217a40d7841b106212e42de80d70c7e18dc13582650c0e03a441681bf13122a842ba8b150ea20d9c1b681df18ae02942c687ee81d329ac5858b0681b31a0412840678a06002c2c088cb0d5a24ec41885bd00ce2c2c41685e9037e0bb431985710aea201c3248363053e021c23587610ca20cf44cc83e102b6077c0ee833e80cf24ec41885bd119617a4281800b01b229ac033841f1059036635688cb0a06002c3028b07087a036460c846500e215742bc82ed100e0a4467e811103aa34342908547026a015419f806f19fd03662a284f31871019e1fc840108da152c09c405185da002e1a6813d0fb207d402880e9020a002c3ea80d90fa21de407c87df0a061abc03387eb07a20f5c0318e1d11960ab42dd841b0bd20c4c31b863f0d2a07aa07cc0d90fa20a0409e87d903ea014407481050fae1de407c82c3184a0cb649e83248587014407480d90fa2027419682c30fc2002c3ea843f082604f40fa805101d203643e8809d065a0b0c3f0867301ae110c25d81050e060f22196c1f501f204f43ec805101d2036420d867301ae110c25d809d020a27244f08bbb0a761f842158509156a1e8461240f980a203a408284d709ea14141c28ad280a30144074810500161f543ca8197136a07d400587d50f2a160406c87d10d5e1fac02d87e1027a1f6420d85bd0c7a183c33580f90b861eb207cc00b0faa1abc3f5813d0fb207d42de80e9020a03e43ef80d90fa2160420d863d0c1618fc14087d70ef21f9463982691c6617bc5d9829d024f2c4c459405181d2041400587d500a21e541a9812680a301441a64325813a34aa028c13d03ea035c17d80e900161f5406c87d10ce60ab43ef84bb00a21f9435783530fd6016c3f0834f05021d6c4e081cd03761cca028c1f501d203643e882ad0fbe041408c800b0faa1f5c3bc805108250ab60748105027a1f6400587d503ea03643e887790a061abc03387eb07a20f5c02d8e1d0d161f842dd841b0bd2177c2f08063055a18dc31f8c4b054e092c33581cd0b4e0e1c190ca15116106a621d84b882f3007c458416b85223112082c13d0fb204143ef81f50f66002c3ea80d90fa21f5c3bc80a1069a138435787eb0b7a106c4ee88eb02d605e45898a0506ca313434c863d062622c2082c13d0fb21ecc17787d303521e5408284f109fe0a441928e12835304f43ec80d90fa2002c3ea85810fae1de40bb832112e2229c65784d709b602d40d4806684ff1d540bb8281114e0c8461184db04fe146a0acc50b180504f609e87e100161f5406c87d103ea0cb42c0413d82b2124c3ef84a10f2a1264237800b0faa03643e881f50fae1de409e87b308260fde0bb84e1013a0a0416583a1151a018c19588eb162634dc2a1889b0d8e15ac210873d0d9904f60ac84930fbe03643e881f509421e54165849900161f543eb877902321abc3f5813d0fca0f241868cd50cd60e442ac85c110c50f263bc87d703ea03643e8800b023204f43f28a6b013a2c4c3e982f90e3e0f243a0893716a20e1428485c715a50f262ea867d0c162b4c34b85090b8d04f604e8b130596018c1408051027a16dc49e872306260be40f9871b0c161b2a09ec30d00a1020e459874115ae1bec16e8083027a0422028c09d058e0a04154832b053e1c8c58980b5023622cc38c867d05f21a6c028869886a30b1c529415980161f5420981f501b21f4416381590fa60f240ac87d30d02108c06c87d10cd609444b2865506a1056621187f501b21f440fa8159069f16c41fb415983ea16c4307834d05aa108c237839900161f5406c87d10fae1de417d83150626105c3f2834f0b2207cc1c3838b0bd2056439787350d16142438b86e909ae0be421081790a7d0d3e0fa85b10c1e191c2a7800b0ef207cc2f4868b09ae15f44af836308961f7a0acccdb090e0b8417188d102b206c41a744178b62183c20b8c1e88470d342378399001603643e887d70ef216a42e785c90fca183c2a880e9115a0fdc60f8315082f0e2c0f987310bd617bc4fc8c510cfe2c5a1fbc60f15c2191457882a915921a721e4c0d919aa1f421a8c0b10ce10d3e47e8a3a80c705bc18a8062869b002c2c087d4864305dc4ee430788761d620aec4d102ba14a2164c17902d622c2098c43b0cd6294a036c43b0922119a00ec4091439002e036813100160c8425e801d03ea105c06c87d105920ba43e985e902da1fac3eb877905ea1ecc38881110fc20cbc455826d0ab2199438887510d4a128a136c5b111c101b6098800b064200740fa841701b21f4416482e90fa605b43f587d704da0a0417a87b30e2213d408887e111560cbc1a384a30d4a1a8446e88cf00da2194043830712250cbe0e681b10eb60bec17242ff8bb6) (ReplayFast.packedGroup 6 0x196c33681f1112e205c44181f98c1e331a0f8c5b70209079e20287968393002c1df80a7055a002c05388cb0bd218142f180d1030f021c0c382d1109d061e17681ad102d055e033803f02c6055c1be81eb010e244c0dd86fc82af002c03381630d5e00fc0ab81870542140c0e48883037e16dc2f88c751226172404382ed020a0b0c1b188cb08d61d84328897d12c507261508503092628644a48307010e189c307818984e6244a0c3c2a11112225c63a8493087625243ac415785421abc281800b08de016c44b81bf0b6e17c417689130586021c46581050c0a0d8c2f18cb10ec20b840ab80458f62016c3d3403f82c6019c024800b197200fc3cd82d10efe0f6c4658a6b0bd220b42db81ad020a022c04c8c48807f32e45c0803f008a29bc35783cf0a06232c200818706aa0c9c08b8134830f0f44147818711a618840c488d7026906263a1835703c209820c3c24f043e0d6459d862c808b3554537403f99722e042c086af06f2002c0e48187010e0bb40228d5514d6062415682fb18ea225c01f888283132e0465c83790b02061c357808705da0114148818903cd0116535804483cf19cc24a82ed0586196c0db82e083132e0465c83790b02061c1cb86550cb211644658a6b07e60ee41dd81f903e207dc1ac81b90e8608640c441878d5e0f441e7850308d6061c535835503d231d444b888300b61ffa0e4c00b0b021abc1bc8cb917020f441e7850308160724236846b0ec219543288187119606341aa8401026e045c4be82e103620eb20e4c0870d5e19cc28182ed008a232c2f481ad0f56225c441847b080a19b44cd831d19663242022c8170b6e01120d6c5b705ad06261768c75102d058e0338049001607240f3883110aa058c12a85810d5e2274281825d110e06243c68a6b161628bc21e81ad0992200c5db881b02222a7212ec493087613241834189801622540df87af0b021abc44e8503110e062440d825d1196099414882e105c625f40d882b31966021c53a8a0110050ace1bc846d123e195432883ac84cb0bec18e8d491005097646586050bc60344401816b05f635220c4cbb70312200a12ac85518ea0efc44a41e780ce012400586b710420c2c25485cd0ce9072602481630392069c07541c988fe24e20b1cce100ce029c28180491062215435e88e9197235ac01d40678092209c425816300ce21f4670847e82c70124005882702c621e463a884b0b921adc43e86af10fe16042db85f1107206fc08282ed0ae20d8c408854f0c9207b414f87f9001a016c39e887510a61ad44508607039a1e9431b8639144a01a44334163904e1adc43e86af10fe160442581c903ce181c0b141e78ab2173c429885900d5058e2ac85cf0d5e21fc35b887d0b02058c43a88530cd60e44373889304ba12bc0e681e70ff21d0c487875a83931abc43f860f0d6e21f42d88a6b0b021e1441c816303921fe441e8255039e095c57882911521095e307838b0e6a1cc412b895d0c7201a420c86e9062a237a12bc5ed0be6314460b873a84ab183c4a2875b0b26165c2868513062615545668c510be618da0e4c1ed151d058e02d8bc10ff21a040f6881080d721d402d87f88093002c024806b104e335c43e81630ff21604357887f0b7a07220f6c255063a0a3454441c985da211c33d881082c721f43c2883902321abc2c0887f00b616f420d887501f221e453581c902c6211c23987430b861564335860703ba167a0e4c29d035309942234163823220e43c280f910f216f41cc891305da211c04388110b8615646dd8c3f0d122a6a07cc5bd083606fc2f88aa1162a041462c873d0c7e0d9c1b6826b12122b64361869b1846022c3f1406b904e335c43e806780ce0b443d24067807a0b1c3fc40498092019c2c086b70d5e0e64005806b01d6069c16887b101f219bc4a8884e81f307b43d340eb99a629bc3d7406b8a06252435e8197014e00f40998ac1151600ec0d488ca80cf012428183990016019c0358949014e318c414839308d61d8425384ad0caa10ac328841b106216f416387ef019a20cc6b88dd9016211e41c4894703be1d4441686070be218da066c62b0996077c62a406b88d21ea44188663182227b2033c0670f361ea441886ab1066255449d40678c6a0e644a483931052029c1b1800b00d603e441882c70fde0a3c033837f0aba071c4a380eb0332129c0b180cd08ae232c086899881d7071c64a80eb1065058e25386ad1436194412b40f9895a17341e68633105901ae0e681d703b21fbc1638831095a17344f9882c80cf20b42dc85f10209012607c806702c6232c1cc86b70a0606a40248b0b1a8207ac57f857b087a072403589490d7a00ec025821f05662b0454542c39036204c40e805b0fd90ace212828f09020acc35f406b8a060e6435b81a900922c2c0f58aff039215ec2bc800b058604e401d806f00d617a435781ff03b2106c2d982ed12ba2072161c3990d6e06a40f5857b0af2066c1ab802d040907ae2818b0b132e0f620d4c50307f2100448f846d0d7a06a2024c39918421adc28181eb08d611b421d84b90d7a065c099803b009201bc03581171a4a1d9a0f5c3990705058e07c86b7014e03e43578067001607ac17688cb0bd2058c2de841b010e0e6431f86370c0e0994156828f0586312c2b081df0cda169c53383928587355440e42ad8822))) (q (q (ReplayFast.packedGroup 6 0xc3434086990c16181c594830f0e7e2b843d2868d008a19cc3ba879d01d61d7c3ad80b1039a08a432a842b0b4e0e440798a0f0f3d08a639f8509061a1a04570867306a2223425d41a582a61e5c1db87750f3a0ae43d2830d0be216dc0d284df06de10641f682290ae90ae611083430886007417841a58be216dc1878b2918c23444135888e830b34bc34c81cd0b89054e01480af8f5e36544ac4029876e1dd43ce8d950f3600a43d281f10f3202bc0a98185079a1ec4340830f16520b0c3d589ad05f623fc630805710e61b820a9cd950f3601446ca879b03e206943cc40af9b2a1e6c0f8879900521e940578153034b2bb417d89ac82a71e9402880af83e21e641db80af030a1a040a941858b7a06843cf415383be06ec16187ab037e002c13a81fd03f6172400c8d9c805336543cd802902a61abc3d88385087612020a9c79b03e21e641db81a1057e2fe439387a703f202be35787b0805336543cd81f10f320edc3d583cd0f621a04057879f005223fc0a981df1126256c3d386570a1e1d443038696805302bc3cf8d950f3609ec014818503be172410141859b2a1e6c1e680af0f3e07c43cc87b10d020edc3d581538c1e2b8434b82fb0a1e0ae43d3865909262a52057c3cd0f620edc6ca879b03e21e643d585bb1652110c3ba879d061e0f3c00580af0bd217bc2f5818500ae054c0e68aad03bd061620d86e515b221ec3808c23132606120a9c27511fe241c1ac815311960692057c41b189607cc31f81df0c0e22c402b8c7f11fe0e9c15c8387015d0f3e1db841b0eea1e7411085f1003a312c31b863f0f26182c135876d132622fc3748c270e810f366ca8da0879317cc16b42f185e21e4a1dcc2870c990ede2c083ad9b2a1e6a1d5c2810b6e38cc58a8e071312280a0d0c1a113410e163d3879f072618ac4a342058052081403d83c286ff08747094365868615321abcb4100150d3627b833b1b5a17a42fe83d90ade0d8c175433f8442110c1a1801d05ee1ed43e2805b049d0cf61798832867713dc34542478c7e091c31b41cb8cd20cec160414f8b9e072c65d41478a260c545d781470fb6053a183c493060d0cd644488970dce215a193c50f15510b660e5800a85af2b3431b42c390b219b40ef828f14c90ace2888dec80db143c5e081eb0d3a191432184e308e900c62b2849108762a5458b866f143e142403688d5156a0fbc5e88030855b077c3c1426581a60b02130c33505c1041e08386b70f9909762a8836906de2242129c2d1058e1e4c01e87b4820f1f24083824f8d5e1f3a083c1070b0104f621d813c820f093c3da830d00c21a041438107058e33544b2875b0e7e2ca41878b9f05da143430588ef15460b7a083c0610f8a0c3434082870f761ddc1658ae100c62594153873f173e02d40e686070c1616943de810706da0d9c3b8424f85da002c13a86af0b021f3c12e89a1049e094a12ec5b705f623fc02b8ae884a72ab40e68ca2849f093c2e7858100a22bb417d82ed001609d45a08cd906b2135c6cd87bc849f16040288681049e183c5768bc105f6340c441424f8ce6166c1cc85a9050616040288681165a0d0c176855105a62ca4340860f061e307c0f58bc103e60e2c39889f8841b0bbc6db40518d5e07c440e89b7049e11bc35781f1103a0a0c4228791007a1ec42c082a10d6e069c16885b100a2225c10685510656094c14f81bb04ba21fc589832d0e46224432688b50d061c3439d8a2d03a1014666c8050849f1abc0f8881d050600f43d8824f0f9e1adc0d382d105da002c13a8253053e06ec66886af049e1f3c35b81a7007a1ec444481f1103a0a0c16885b105da002c129829f037621143c888970aa20cac12e887f085a193445a82dd0d9e02dc042425d8d5e225c13a86b70a06232c2f4856f059a0d8c21e83b708c9094e04e829d10fe1d142818897144e3332127c6af03e226ea106ccdd112d07c601e8d5483db10cc32684c31ae507260e4854283d7143460b41e7998a10740e4c4bf0a8106b60b881830dc1063e3748a5e830f13642254163889610c421788b282af093424f413d89221c0a074c4fd1681019e0c78abc807f31fc010401d82c6019c28180490016007441086af10ae160401f8b0b14d603a40f58aff041a20ba074c835010e029c3cf82d107b20bb44058291156204442798d0d0fe607bc28482fb1226015c3ad875f0d3a06f4068c24b10cd00fe01f8850814b00f43f9403f8d5e215c01f85f10a060bb40f8880b06c607b423587f30876016c426403f8be2021c053879f05a206b200ec03f02c6019c281800b014a1604465801d105a18142db85e9081206fc42481bf0bd2021c48987ef13120a3c33681df07c100762c08503003a03a2052c1630ce6019c00580d10a9a04f4033803f119617a40b1881f0efe140c08c800b105a18142db81bf0bc2177c2f18157058e31d44898665010e17244d38a190b3a073441481f10ae20e1c129800d0c8e22bc0524157905a232c2f487ef123a19a40f380a7030d034601f816300ce002c0ab83bf0392232c30285031196178c2ef85e10bd21abc12786590ca209740688c53080a1e5c2558d6a84bb140c50c86af03ce225c3ff881711061a0428783ab162e077c2d341e78a0607c463a8363196211b40f381df075909561358980849f2864235846706c612ac0f380d1051e) (ReplayFast.packedGroup 6 0x9d40a7405f8186094402f87b5011a19ec3dc40ed8a7e1f34332866b0f9e01843e240d182b222ca046c08d04a1017e128805f011b030c17984d080e7099c586807480bf14fc3e680ed01861eec3bb87b9050201cc02f86af0b021f3c02d87c5011a0a7c051809301361f242db826907fa1ef405cc3631141026e0e385c30ab219ac29f87cd124a27541b185f910820e1c1c8827d0f790236061866b0a7e1f3412886af01ae1eec3bb81bb011a06f40df87c90ab2170c49289d506c617e45d9884114860e1c1c886d317ee1ef2046c27508b6067c6c982110845017e12887b9050214fc3e680ed0f26027414f82d50f761ddc04d87c9037e38cc19682f90e321b5c08d80b5011a036c02f8022813706ec06187bb0eee170c24f88bd124a06f4115822306c62ecc229844f0d9e190c35785810f9e177449b40738502094407682fb10d61d6c3af827b039a02c41f8829f037601ca041c75f01721d6c1a883ef18c2020c593869909be026c06840738a7e1f3406187bb0eee1ccc03981fb0f92172401287bd065a1e4a1f8c087013a2a2c3c940ed8a7e1f3407682c70f6903b6128828d018607c420987b901da1f3a1e4c6830ee5095e320868515ce15ca128c7b7197e1ee435780c304a21ed401e810703420ab2128c7cf018614fc3e680610f8a19ac34082c7020e15642e182508187095c65682570f7214fc3e687bb0eee0bcc16785b102da1f3c260805707920ccc3da83a507e217a420b87c913fe030a1f8c281059e1a2c35684d7073e0fc2061c0c31311130612b87b902da1f3c46e83c984ae1ee417984688187154429f87cd0b5a095c3dc82cf115a0a0471987bb0eee0a741e4836f0ada0974326844d0982141c2a2875f0a8e030c05f86c311661cbc32f45478f761ddc3668ba710ca1cc432f4545868e0c0413689e68a0f22b42c9875b0c120c0443d4407839a06c43ad82fb05c10f262a885ad18d2113c2f788908753142c5af4027804e015212bc2570f6e0bb412982570f6e0ea413a82d90d5e105c11b87cf0d02335457087b505f600f41ac81b10f26059c45c890684a714fc12987cc84af0ea429f87cd0f761ddc0f887b50b62095c357858105f60d4c43587cf0b160d4463080570c1e07340e7869d0356237c28983c884af14fc3e683a90b6207c43da82c70aca110c3dd87770d5e16043e7860f03d6151403087bd038e101c54b868b0bd21cf44ae82570842106457883e9062a2e9a203c5cf080e141c1488a728a8b183c29f87cd0b62106c625863d0bd2098c34584d718b627721d4c3a9020e1eda1d4c7c90d5e1f3c29f87cd0b5a160455681cd06861eec3bb81f10f6a016c0d2839906d228844ff841b0b3606ec2f883a904ea327a29fc6b70ce61ee417e86ab0f9d14de17987b88297052c28d4089816e022406d437781860dda298c7750ef600f43bf452f906600f43d842158ac608542f3409188620244226452d8fde1fe400d87968a530dcc12e43fd962a15d447685ef13c6058a1fcc8b712150f5e1fc83fd08c9002e1eb800a869b0d34005414f829e002a0d5c1ab001508861108c20803b088400e40498442012203ec07d00151476665800a81d303a400545179b5a002a019c03300151456530800a8a1b2b1400545018cc2002a279ca7d00150b36166800a89c71c1400544db8f7e002a269c92b00151346442800a89971dac00544c793ca002a261c6bb001512be6f1800a860b0c1400544ad9afe002a1f9c3f3001512a6358800a894b1df400544a38bf6002a11cc2390015127e349800a892b34040054487938a002a240c9a9001511fe3ae800a88f735940054479924e002a23aca13001511b64a6800a88d32f7c00544619372002a13cc2790015116e55b800a88b324cc0054457949a002a223ca45001511064ab800a8867259c005442590de002a211c90d001500d601a800a845f08bc005420f841e002a118c231001509c6138800a842f085c0054215842a002a119c2330015107e2fe800a8427084c005427584ea002a01dc2210075087e110821e847b08f4005423b8476002a01bc03700151076301800a846f08dc005423f847e002a20bc601001507160e2800a811b023451b44138666256a208c2fb157221aa1fbc05b07ed10161b988b28803006450843f38ac62a62041c09d0c8619f42278b4f001e020a1f7c9b10f810dfe28184f109fe0a441bf83d8843b08742f343ed809e06446c743e1835e2272108c21100150f6e6c9819f04330a4410c8aba87af1d6c17d8d7f156e067c48641758ce60bdc00581c50d5e15941e881cd0362131c2208237087632ec2f486030d1205d423243d183f607f4015859a849b0bbc047424b849609343ad414d829a203211ac23500150f3e3378152879b01043f74081885e143433f86970c262ce45058b13030e2bdc366800d01021b1a1c2c6c10ec617da1a8c67d172d0bc63c980bd0f890b0e2178e150de61d0215cc879110625243e4426f946a1502114cdc70f8900a63368028834b15443078c1f115a07ac1c582570e6a1cc438a89f90c6e18e4210826e808b0edc34681530f2e0114339879d0d020c340d2843b0b6e08a43cf841b15c21cfc187869918c2142430580eb0ebe1d6c058848f070e0e8c1b3873914d908a61db868d02a61e5c022843b061a1a042498350834b06940a983b70f2e)) (q (ReplayFast.packedGroup 6 0xe0208ec09f112e03bc1b18953009a110c1798833024a29ac58584d708a6276c043888916da0e02077c09f112e04740268121067a027c44b812101de049604f889714d6065c02882a115be345c0928087026604e46dd810f11fa0d6453c803a824b027c44b8a6b1a2e0144163891305da06ec40e811105220cbc0f786f707a504861ab84a515bd047604f889700a2028417a891310660bbc17b81bb103a09d420b823f046e08440a8409f8ce6027c2a641178502046c36786c30d9a1cd43838301073e22ac3ad893707160fa40e94105858e0a0471985b717660ff4367847d0bd617bc49b816281c716dc1b4826913fa2ecc08d86c30daa00840c181e713f2260a04fc0e3009a16dc04f887f020a215c1b486b913fa006408b410581c6013404f887f00a20b1c1408e330b6e15944228791073200ac08b81bf1bae17c4082829f162a0d8c1b7809311420344444411780a20b1c25682fb0eb6073421940e3813e21fc02882c7050238cc2db8565108a1e4405084e114b623ac650844d11120d8c12e88a0813f110c339854d0686027c00ec2f7003a013204fc6730a9a159404f804d0a06029c0cb84ad08da1af4099836b02b626ac4cb8116813f19cc2a6827500a20b1c177881d013e215c1ed841b06b22a7c17d886b12261d6c01280e2813f0bbc40e86730a9a16dc13a84430aca01441638281108a0e6425584d102ea04741e881bb053e2c544888125013e04840bd411d80a20b1c148840681e315b41284051900a04740788051034103c60be87b1023a03c4419801b10fe153432e8a2282fb3384402803d0a9a03c208ec805033a047444b885701e2201442287910ce605f40f0834303e200f4297881d05a20a0c176820d065a013443f820f097210ec2648804841f11d421e82cc83c30a8c078417d8ce603c4028854c823b0474402805102fa06760d781a682fb20cc33982f5009a0bcc074405180a2201208ec80501f3251c1c9846f00820ab2078c80501e21ec401e8833137e03e422c8804804f12c40158c89004d041e236804c81f32014176881d03e20cf2078c8050b0220cc174801b05ea0bcc40e887f009a1094166819d006a2742076c50306ad03a62a680e88137078410786be80c30284589405f81d20136078804d0f2600f43da809b020e1edc29f87cd0f9216dc0be805f0f861abc2c087cf00c21f1421d849706fe047434581bf0bd2094c268404d81e2026c08387b70f9205f4026832b050207c43da404d81e203b4026858081db035c07c80ed042d013629f87cd01ae03e4078809b020e1edc3e485b702fa0d0c02f87c30f761ddc17d8323063a21ac3e787b500ae0184031835118c20a04208875f0f8a02c405a843b009a1ef420d82230bde22ca07cc0f10136041c3db87c90a7e1f340be805f0f861eec3bb8c750cf61ed435785810f9e0cfc07c83070f79085e078809b020e1edc10982e481db03c404d81070f6e07c407680f10136041c14887b681db1ed4078809b020e1edc3e4805f0f8608a40768c7505c2085c12784030d161abc2f487cf04a714fc3e6809b0f9216dc07883430f761ddc0308c4b034908a6114824f8b0203c2114c0f10452093a128c24b0c72090c122875a82b322c436f804703e618fc394876908320562114c0d711a21ed4078809b0a7e1f343e485b702fa0d0c02f87c30f761ddc346806100c60e6c3e2843b091e12241c38493183e1ef420d80f9142a088c2f489290d15088e39e8201916218fa0aec15d05c5063e1b18ae30651026e100805f0f86063c201853f0f9a03c435785810d161f3c2f481f10f6a01843e287270f7a312c04d418f80be1f0c0c782bf0f79080611187b6831f063c10080f10b021abc58587cf09ae388c307809b0f89088e176818e840303c42c0853f0f9a16f420d8472831f017c3e180f106ae100c2ad853f0f9a1abc3e78581082e0d0c3bb82d904ea094426184db057e08fc3db860f0b621ef44d78b29061e106c02b88b10c7905f612980f18f720bcc078417b8a8614f41ee850b0e5903c607886ad045103c607887b500be1f0c29f8cad08fe0f7c2a640f180be1f0c07887b905d21edc23f82290d5a09f43c9817b0732088c29f87cd04ce1f242d687b9059e0e943dd8777031e0bc4100817d01b610844c181c91aea17bc2f5874084fb03c402f87c3044614fc3e682670f921ee417487b708fe08a4356817b17d212ac1b183791832244464e81bb0901080629f87cd0f720b3c14087c506ee099c3e4879305e20604195886101bd063e0bd87b905d21edc02f87c30cce2864710840282f71a343bb82230a7e1f3413387c90b5a1ee43dd82e90f6e0b3c1d2828100be1f0c2a887bd072a346c20d82010f8a199c0bd818f0f26238c19c8ce8831f106c0c0840f18460724180818e840314fc3e687bd0446099c3e485ad0f720e9402f87c30aa20ddc6e381ed09f20fa41b1836708d62bac5d340f18a7e1f343dc82cf04ce1f2411185510b5a017c3e187bb010e0ba43db847f04521ab41ef87b5140206ec0e0848108061a2c2f4856f06c6119403a879301e212ac148859b080e0802114c05f0f8614fc3e682670f92088c2a885ad0f9e15341a68c1f0922102411442678a6e1ee465f825185b2017c3e183570902100a03ac18100ea0a5a111ccad0a6e13420acc375055d030e21d804c811b) (q (ReplayFast.packedGroup 6 0x2ca04dc2d9013503c614884f280b3012c10c400580b20012074ce3b19ad02ce16383cc80cf019c02640a78a3e014203ac4ff0a2d00be17982f5009a11b4179807500a20bf4017867301de0bd4026834301d20ba440b85b7020a153424a83d9087a02cc23a834d0a9e19042a884c9084e029a059c2fd09221024409880b13d61324053cafb025901d617a804d05d20bcc236881b05e60bd4026802f05d2029c20b841f083a0f6427a86ab01de11b440b880909d210f435685e9059e293c059846b06c615d42b7829d0382153c2a880750cca2ffc3f640b385ea0134179802f05d2029c20f841d07b213d435580ef0d5a13a4167846d149e105c40b8809030210f405985e9010e036c0708aa10162001c0dd84e300ea1fb414781d70cd2072c32d8035036e08d2077ce3b00360edc02387ae814f232c71d801b076e011c35587ae805f0bcc17482f5009a00bc236881b020a31f422380a701e100be17a804d05d20bcc1a180ef10360d2c082802f00a2172c053854d0452232c20e8a50805f0ba417a804d01de0bcc40d810518fa0d5c40b85b70d5a011c4a480a7119612542f48a51087a265c059836300aa15bc2a785510cca00ba082c41f119603c671d804702da094a071c6af19aa0142039c46f073200ac3488cbb11fa06441ea404785e6011a00ac013002a28943bd40478212053471d8073059e0bd40d680471c4e14f40b882811722006c14e8349089a1d7c70a812f0dd9011e1678073029a04240d68e3b05ea013400d84d709b2137c1748a3904fa0a040e085b71722038c082856d0ad211144c1825101e216340e7875b0ebe02fc374804710f61cd438582ff071616440e941cf868e0c0431c82ff10f506b67168e3a8213053471d867306ca01cc16782f5009a006c17482f314720a045008b91010e06b45c9880909ae1e741488108835b38ec04980a30502006c130853d073e0d243ad875f025e1bb40d680c5039e2a0c60142619c760bd402684d70892041413e425d96260a7c4768ca50e7505361798e3b003619cc0a6836480e70bcc71d867306ca01cc00d814d8cd209740a940739c7619cc1b282cf05d20bd4026801b05e628e41408b9100e61e745a18b9310120a4404384d702130984223826680e738ec0a6867306ca1a3417a804d021209f426b850509ea0c0c09786e100e616c4527850107b109f61ab846d102d0426140814d05ea16dc0828e3300e604241818983089215b4489410985021b3437086e50d8e1bd409787570862024c26c851b021203040424073849601ca13cc6090c222b32133c05511ba34e2130c21104c1097633481c5051e075c4c78c0109c505160a288ee84a71ab4028420197aa189c22e400b8ba2225401e87ff122604e42e88895007a1ffc16385c9037616a4015860f04e609d40fd81cd0362002a09cc6af00a1033640b87ab08360e645ea878b107e0d0c01e87ff019a136426f84e1009a12b435782fb058e01441a88159070a088a066c03d0ffe09d43c5883f068614ec2a1814302ce0d6417d832310d60144012808106a20b1c1118435070a021c5aa404980ae21ac256804d09c2014a016c8510f560b440f886af102e0834028813905060134024829f04ea06ec263802d0bd21a2462580cd099100b613a846104f21d0c016807c8353053c10040cd8cb210ac32880cd0d16220c20f843f07b104e63d5885117aa01240f8820d009a021c6ae8503027210f426541398ce611ac23389ab097204e433783551359012620d834300920bb440b81f10ffe06a44894049812a0274024804c81031364040424f807a1ffa114c43d094e13ac23342179a1a0132107c1390099079e27a804c830b194432a86810309079616380a483c307942cf41bd8a4223220cec30d0a3106660cc85cb064a20820ccc5cb1059060e1b7837310ed05f624689c10039045e27684fb160d03c61b9836901e2045a0bdc7ef02da1fe20bac2fd106105ce45087fa82c70bf424d4159829a1f6c611412583320132076c0a70099014602883e0817705a41288173013f31fc430405180a202ec473405181da16dc2d885bd112e215c028887f0f1a007416c4051813e1ec407685bd10ae16dc44b85b10ab216a402882c70502027414f81bb0b06127c205836313aa0bb417b88f50bf2207402683351a2e044419740ed813e1ec402882c705021e44092829f04b203b40df801d035208ac0de84210836094444540ed80a20a0404f87b1024a0b1c14f81bb108a1e44076804d05de0bd439b881d106609d42438121112e0e8428a887e82430b1c140829f02ee03840038971016a1cdc12c815902361b0c364875504fe1b541378421004503b6339836500a2027c3d88125108a1e440768159112e0484452835682b30964163828101bb0cac196893d04a2053c433886101b9053e0bf8c7f142103b60288281013e1ec409282c704b21e4443f80ed1196225c2f4832b04a2053c0a8c17f18fe03820a7c15911622952092c29d013e1ec404e887f012a0134043801d01da225c46582cd0bd229c44cb401d85e6007204fc0bb013e239a077c2f505e6041a04fc0ef013e0a8c1a1801c823b0d6417d886b004a10d204fc0ef10fe027c44b86730a1a105c16c80ed04ea0d5c11f8237036206ac51840ef813e225c339844301de0d8c4a9804d023a03a424a8275029e) (ReplayFast.packedGroup 6 0xa04719803f104200ac271818b03260aa45128309035220a421c8a568353128464d419380921e6c4a0877f103e0b1c1408e33007e208405880f7094220a421680c10792034203cc0491282172401582c7050238cc3bf803703fe073451282a701620b6c03c8829085a0ea4116407989420e441e0807901ed00fe2db836904d22ecc084812f0236290c4fc86d3007d055618d863e80f301e421441318452085a069c0d3120d047644382bd10f9038e2db800681bf0f5c5e740278326009c02040cd8f520162041c1bf15b901c6114846880b312344e04049835e20c2016c3690b760cfc695400b852e0152003c007005e20b2003c02d05ee00b435b88950b0220fc3c5800b05a205dc04a82ef102e25c407081f10ffe280405a80070385002e016837902721adc44a85810f5600f43ff805b1106093c016878b001621e424b807509a209d41a185b10c1e0d3c17d83150626116c0f9819f1b2617a4108823a80170b5413a87ab049e028427089fb037601240668851001632ea016c0590ffe00b40f8837e805b01643ff86b7112a04e403880d705a2020c40b80e310f20bd413a802d073a0d640b3819b031a07a402a8bb503b602c406d80df010e006423584670766080a086c43b0991038e35b8895027201c4041881705a2035c02c87ff013a09d4016839d06b2059c0cd818d01b602c45da402d80b21ffc35b88950b022f54016408380b21ffc146832e80e301c402cc0830d6e225416385810272016400e809d1402018c115883f16261e2c112826d06fa016c1d8888280b3020c1bf87ab0272160435b88950106038c06281e700b1038e02d8883058e021c50081bb044a08ac100863906fa183c1d8405980b21eac09c85810d6e2254041805b032e220c06282f107b22cac4288bd50836211c239855f0c0e087202cc7ab0272160435b88950106016c15c82c70886220c2f48689018a021c5008cf103760894148805906fa07bc250800b040903160cb8133021a23f408e408382721adc44a858100b6220c1638343107e1e2c0628063010621e421d8155102e1a0418680e312ca1cfc1878c6106a219ac09880b1159a1424249848f10a22f541c38a151b0634441f3822282ab0bd43458075083e0f6408881458726066c148815481071adc44a858102720314163883f0f1602745008145102e0c344b28083016a05fc4ce81c2828b1adc44a82c70b0204e4062809d140206ec031805b11060d0c16a82f90e321b5c13a8487006e0f6421f81e70222135434585090bd20e4c0d481670732038463d8bfa806f107401b40c582721adc44a858100b60b1c14087ab057203141cd8816818b160409c805b0d020c34071896516520c3c6308351028a0b7c105870f0dde155c14580c48737160435b8895058e04e402d87ab0572065c44182d508b6012417d886b019a1d7c01288510162128407e439382220cdc026886b045e0b921c2c3910cd617242d1859d03ba177c157437f85da205a0d4c2d10f1621445ea841b04a206a21bec85117aa2952127c2c7049d0de617788168303060459880da83df07bc0868054817b0b2c05e82aa86ef0ebc06f4375833601521b2c0b30f5108ee01c823a81130224459434d82ee14f21a5c88f0dc217cc2f6873886932f5444a85b910a90d1e17a868a864712441914341894e13dc167c0ed18320c120b0c1610ffa19ac1488561099d0b0623584671356152c107401b9b2a006c71d42bd885a2eea103c2cf147d058606181610ff90396221801c815704440f7819b015604ca038c24f0f5500c60d78831104201dc3cd81d700e20a3c1f98087103e1dfc3d480a9065e201c3408283061e2cf4201835705d220b40c08be3016203940dc8207057a0bec34789eb006220a215ec68105be1b1434d40e5851e193c2b08b09058101de03882a1035e20c41e6828f03ae039403b80c910420af444c862b0395039617b80ec8193032407284ae80ef075c255802b08f607ec0648c8900ee241a19fca090add0cf625083968673110c3458267142e007433c4337806a0132110c29106fa266456882210522084c17343358a1202c4446433381da238a194c4f910510ade11482b706510cbe10980f102220b9a194c22900a10c7605e850f063a11dc3038c98864710ec1eb88d4863b02f42878d4916022892181c2f5144d0b36245816182c20b3209ac2f1026906f60de865a85ff044409941bd9bd60b8a053c2ff09aa06f449f80a6847f04440784037806e08fa09ac1e7160d04661c383911ab220a205dc095017502b608c80ac8073046401c411582320452026c135009904de09b804c826704cc026430189fa013217fc4ef0099062e0c5804c831b06340264035806a01320cdc19b009906560ca804c832f065c02642f58a06013201bc03700990bc6282804c82230444026412982520132087c10f00990436086804c85d31a342a642d98d1a0d02166c68d0a550b0e34685d2855f1a3431240518d520142156c61b00a10a8e2938050852f0cdc028427f8a46014213ec61f00a1099e353805084c31a94028425b8d460142114c33300a108663328050839f199c02841cb8cd201420d6c2c7075506ae6e28cc2830f191c4484181960628320b8c3131c21053613a81aa825f16f44fe412d86be0b0a084c42f030d002600483e2820b0d4c12d40b3859e))))) (q (q (q (ReplayFast.packedGroup 6 0x394078422d80e20bf4102c581009103c643e80f110aa1ae400340f185ee039407840bd8f5e065c05e40f1840a06bc00380d7037e069c0784205815e08742e48204843b31d4003420b8e5e1cd439c86e90cfa144c58b42058056217c03882fd009208060cb896111f60a4413d81ee83ff1a041dc418587220c3439f8965030a0cd209dc4df0bea04ea0f6c09d0e4607b2041c007075a020c00e41ed813a09720f1c7391101075e43e88871a16124c3ac415582de05fc29c815483a300d435941b7891a15c45c8897a833f172465d418781b602d443386c702a210840e489f882fb08642af82ad0b3d0576141897f1a9d04a600a80dc824f079c5b84121831a0dd2084c03d0ff101c609c807081ef138404b8091024d03c60fa80eb10ba2802068c03d033e347205ec0ed06d501ee020817280f30f0c19e83bc80e301ec05e80790f3601c400381bf05a2038c2f8817c817b01c4072800700e201e40df881f0efe01ec1298e3f01c617c45678821005631d422a8b150ae208642e4836306de0dcc2a788a1105202f43f781df04060f942cf40bd9226024c068407b809201e6179807080ef00242b7402d86d204245de84df005901c6017807900ee1fbc038820c80ef01e4003804904a603c403b4079800e0124129807700f6154406b80791c7e16dc40f877f05ea1a2c2f48679199a15bc25e843d03760d8c4cb808705a2054405e87ef03960a3c0eb865b036e03dc26a8267054609fc13240f7821e04a42718234817b22b412c88b104d901ee024825300ee001c03d80bd0fde0b441068971051a08a4058868e817b03c4024407b800e094c03b807b1052035c03c8e3f035e0bd403a868b0cf210f40ae85c9019e01242db82cb0242201c1438b7b0a3202f417d830901ee142412d8b0082bb12e45e7412185ea1a2c33c81110672361203dc04904a601dc03c8e3f000e16dc03d817702421fbc168809501b602c4106828d04521a3a090c0490b6e01ec078c81f0efe16dc04a812080f710ec10c80490efe0bd434585e90cf209fc50b87fd02222084403807b019f13243f7407b8836035c15082cb11a2123c1c38b7b0c7e091c190407780f238fc12980070f36033c0e8846f030e01ec3f7807701e2201c141815d104212ac0158c87095d05760038551103e07b427c838906ce078a078c1cb051a08a40ae82b680f738fc47880490b6e11bc1cb881f0efe0b5403a81ff104212ac015807b0bd21a2c27880f080f7154402489890ade06ec1b183bb05d610a403d8487160d07fe14085510b6e07b427c8abf1a360d9c30483cb119a1a1c32641d18f36033c0248829079a02cc47880791c7e01d414084970876073c07884691c4209fc17d83f8830f134447840cf80f238fc17a80ed00ea1a2c33c8997183212ac1c14079800e094c067807881ef1dfc10c80510c0e0ab40f98135144d03d62db83690836042409783a3003e0e3c45f873113f2091a067c049103e1dfc168809d01ba033c063c4e114b625c44758d37175e0dcc06340cf8efe207c02480dd013a1c8c58982d10b6e033c2a881e9020e201c141832d030e2eec1e4864d126e1ce445982dd0e1a1cbc04281d1016e0e2a067c77f103e012406e87ef013a1c8c58982d10b6e041c403828313820cac49e832d0376053c41080cf105210b44f081ab079214cc288824710e1033e2e481df0396169435a860704fa195c31c8263150e098406782ba81bb027416885b70502096406e407984a60124003881f0efe1e6c03c87ef079a072c2168a5b0172208401581a9020e201c07b80f483d30dcc0e0891081ef0a6c14c89e11452262207ac0c9000e01242db80f48193032448b40f58506001c71985510c9a0f2440f877f05ba03dc0498085053e02c40dd80f500fa062e0ca818b00a903de34280f68353071455540b9939a028c01f4079809216dc40f877f00f202e427080a1089a064e2948452817301242db80790aa222b43bf881f058e0a04719803f0172021c4898b130e46041c0c388070792193422786cb11661ce416e856d0eae021405f826d0182052c6f486e0817301e43cd877f103e012416382811c6600fc410802b020e201c2a88049058e16dc1408e33103e1dfc05c842d0792193434282db0552030407bc8b304ae0a7439140b9809216dc2a888ad10421e6c40f877f1052128405c816701ee02c415482db0fc61934210806515fa061a05cc9410aa222b40c383c90c9a1a1416d875311660aa405f8acd04dd01e63bf881f00921e6c16382811c6600fc410807909c2296c0508453017220a203cc77f103e01243cd82c7050238cc01f88210b9208640158079010e0ec44b184d31052181c1318c0313c214cc1e3413b86de2ef203cc79b020e201c3bf881f009216dc16382811c6600fc41085c9005601e40b3819303d207fc13184e3027606a4414842d0792080412584830c7908062db896b08420f1c31f86070c3217bc2d08765070e291c39c41e98efe207c02485b7058e0a04719803f104206ec4898b150762024c4148e0701a1064e0b3877f103e01242db879b058e0a04719803f1042073453b8a25054e128409f8309105225ac21680c1084201941e4863f0bde034203cc77f103e01242db879b058e0a04719803f104225040c980790376244c58a83b10126034441441938f361dfc40f8049058e) (ReplayFast.packedGroup 6 0x1c2db80310b9616041408e330efe207c04e893d18d201fc1b78bcd011101fe0138071000e027402c8281136201fa044c0071a6e16dc0348a8c810b09d422d82fb10d618a43ad40278b02009a027c275033d009e0388085011200c471f80070b96000c10380b301422734410802b004e013c2574085811201c401885cb0efe207c71f8007014216dc03e828112262f8c04284b3016e2b5403440b780e2001c33f842f08a21932042c0710062172c0038e3f011216dc050807d05de0a045f189130efe207c00184dd09ca047c05b80690862021405880bf018220a424e866b01761314128882103e6172433883910c0e19542ce40bb800e15b45d94069800e01c408d86c3116627e43058351162218dc0348880816f0a0400385b700e200c42e5877f103e38fc2a8860f155a22b405b843101fe021433e80bf054a030439c8b3f0d3902de0038551000601c408d88b30e1e27e433e82091c6d01f603880070062172c40f8e3f00061fbc1e689cd11ea20841b9802b004e09c40ed807d040606ec2e4829f01be2ab2044c0710062172c3bf881f1c7e001c00183ad012e1ea42db82ef100e04f41928199154231a40e0856906de02ec3f784410276077c09184dd088a02dc14a8b4709321934414867d0111048e3bf881f15aa27845e688b31052175415785a4816f01c401885cb000e38fc40f877f075a1ea42db813d064a025c55081c101761fbc09d81df03321724634836f0ad21374222829502461934058867d11661bfc05b88288277001c0188e3f00e2172c40f877f075a1ea42db813d064a025c55081c1017631a40cc860f155a04ec29486370c7212645dd8069048620a44618122827b17bc2f5893d0c960a145dd89bd09ba101209dc00700e216dc04b860f155a307c0f4838701be24f463486370a520d8c20a8b4708020eea06fc645050a2b8412487c6819f000c03880070aa2183c45681f281532c7c5bb83511165012e001846501be26ac11e403180621604001802f09ee0d04478800300e21a2c148821308d2116420e82e702b6138c49f8457009600e2018c0710b0200c403dc2fd009100c6018858100e200bc27b877f103e001c2db83ad0812000c3d4807b100e0a0c187832b0d1617a433c843d05d60d8c2b785510b32033a03dc4f708121a2c33c8c1905d60884054823e806300c42c0802f09ee129c34580030cf210f406f4031805e08142c084f700e20edc00187a90276083403d803106760b0421e86788063000c0188070827713dc4108071000e000c3458323105227ac268407b8fde01ec403412794c60b342424105800601c433e86810bb102b6056816300e103361788126815b01c42e58049000609d4056800710861e3c43e81f5034e1ebc066813b139603ac04e8327110e04f426b84d909be057c40d81050376064a082c037090e04120c9c0070006274c17c85eb0e3e24da0afcb29173e1cfc6268535170904f60da8006827721540fa80ad0f5e21f403883270762221a066c0710006172c02480ad0f5e21f43c7884304ea001c09d80970b56033209dc0710f5e000c0d381f501d602741938a01110e06ec01b80fd1036121c6548105945e044421f84d50d1614941c9819b06aa015410882e4819b13840c98af4815b03a40d780ad019a01c42e580490006106c1cc8349000e0da46798104822b2ecc03886810006001c079872306e223b2082c1d90865033606680e981d221f2066c0710b96012435b80cc81fb335403840cd800e02b41b485af00e2172c02480030732166c20d827519e623ea056c0710b96029400180cd015a01c42e5804904ea00ac2e484d2819b338443e40ad80e2172c05280710b9601240018275005602b4472850f14b62c5c0cb868106b2206c47d886b076a0742056cce100e2172c02480cd000609d40038a5b110e02b40dd874707a102b603885cb0092033400180f10bd20bbc40d80ad07da0a4c02a886b04220b9434584cd022903c66668006819b012401e800300e2065c22d80a5005603f40af81c5086604140d9832f05b1029649c885481071b8436686c30e12074c48d407b833a04f4414405d8b921ad42d2855f04be0aba006cd2f061e0172001c003000e06fc567801c8007007403d8003000e06fc01780f101c617c402c83b7001a0294410400d800e17c407880e3037e01641db802f001a087401e808280b30b4402c4083800e06fc07880e30be2020c06683ac810717240ef8443079a12c401588f704060e1c58c8344801b16047124003803a001c07880e3037e17c403882c7122611540068251122a0a044cf8c75013a024c0d680030d921c2c37881d3186d01ee04180f1000e04ec03d87f3037e07c401e801d10161e7c14181ec80f704ec03d801c836f0ec43fd407b800e03c42f881bf131200bc07189150ae22c54324807b036e19b40a981ed85a227020dbc77b14de07b43cb407b800e03c407181bf0be201c422a8363122a262406b8531010221cc397838d1b6201ea09dc13b003904ae696812b02d504ee00385f101e2038c038891502760a840df82c70502244c00a8e33012602040db4083805e208400380f10be206fc4c4802f0b92020c3f7866d03be007403880f101c6001c2f88c590ae2153c15a86b51051020e00380f10be201c40df8989005e016c041882911420d8c22a40f1835e)) (q (ReplayFast.packedGroup 6 0x2cda01fc02713ba013a01bc303000e006401385b705a200541a18003007e010c0dd81c102fe05bc01b8251019e020a01ac071000e006401385b70686000c18182d1002a0554021868105060c3c594832b03e6183c30580450082013c20d8c23039218fc2878034809f009c03887f3036e143c20688cd0355011600382d100e2009c2db832b00262a8460e857501161dc46118c48808701c40038019004e16dc16880150686000c01f81bb006e018c0678040806f09d401b87ec8083001c0e082d100e2009c2db800300c609440c3808303e6022c21086c30a821c1c34a8d88807f0b440038003091a2a8419582f901161c7201ac179005900a61ac818d01a50066001802700e20064014803d02a619bc3d381f909d100a600c800300e200a43cb8cd509d100a600c8007005216b401380710ce6000c1a18013032e00fc3c287f900b62ab422d8cd5034a0734408839910d6166c01a872b0d65006600c866d007a054a00cc003004e01c40038029003200fc3cb805b0f4e19ac02284e8807f0bd4001819701da083c01f89ab132e0c1201fc2f509560b3a00cc02901c6009c038800300261e943fc819700b621d414082c704ea116c17d835118c21d6c0e6805d109600b400c8435138607ea016c0270836001c1d3812f071e0d9c1f54029815e005c17a8003032e03b4670820f0d1612a411782330462265c05e8238802f03a4009c02700e2001c014803f0542255404e801309c22bd4475897106e62ebc59a4013800e01c402080270b6e00a4001844301ae00fc61980130b96027439189550efe020404f814f00b206646348061038215a4403804f088231343f3863703e609dc31c85331902048a009c03f005201c40208007004e00b40098017008636ac6dc8c1f112603d43c0402d807e0a8401480710082001c01385b70886172c040802d09c205dc04b88eb00a6281445383731416018462686990dd6091458880f680c301c40208007004e16dc594830f0102110c2e5800311622c4443d402d804e010400385b700e2020401f80290886172c00182d1013a027c391814f00b231a40e0856903e2013c626802d061e07ca027c00700e2009c3918081005205bc054402d800e009c001804100e216dc016880b010200fc22185cb0fce313428781f30c72204c6408892807f01c402080270ce60ba40148041000e009c030804f007e1dea030cb730051013e0148041000e009c168809d01ba031c00180070052009c02080dd04ea01c42db809d0e460b4404084430b96027c0a7805918d206ec2b480370fda1a041878b290516281a01bc037090e2be40f38111028a1a2a01fc2cb025100a60388041000e009c2db802909c2014c5c980910886172c03080a114b61c8c2268a050c8e282c01f82a10a6231345038699061e055c047867b079a0eb201fc041000e16dc014802700e213840508a051416114c1b1844d0c8e1c8c52d89cf00c2014c5c980910886172c03e8c4d140e1a640ab83130f2e05cc3f94029807e0a840388041000e009c22185cb000614c4014881f075a0f3405c882108b2201c0fc81a8805300fc013804100e2013c014815303e219bc3cc81f90f4d013e01e803f80e2010400380270b6e110c2e5807d009e207c0bd820700b60a047198829007e20840d283b0809f01c422185cb0082001c01385b700fa000c0338681061e2ca45b08081011202dc0dd80b30f2e065c22d82fb15da0d4434d804f1ab6045205bc0710886172c0208007004e16dc03e80670d022d8404482830006244c476829f0f2e0d8c1b4819708b6079417d8aed15e605ca044c0270082001c2db80710102024c051829d162a060c1fe406780e2110c2e5804100fa000c0338089037602cc3f68275090e00dc57c81e702221e5c0cb845b066e21aa059c0070382009c02080710b6e2c4c3918b430886172c0348105176615a407f4089800e009c02080710b6e2c4c3918b430886172c0018b150bb1019e03884430b96010403e829d00cd01fe0cb808480fb14c4163801480cf028c0498027008201c400385b709ce020458a84430b96000c1fe836f0bb101060138443015900c602b8d10804f08b401880270b0238fa013c0710062172c2c08027000e000c18080410f52081c1b28125020e11bc21688070d0231b42a7855103be19b40648751041e181c01a80890d31010600180270b0201c401885cb0602001c3bf881f00fe1fbc03383b7024a0104083807d085a201c0438093014631b43408283061e04cc10785510aa62b1c08080350cda0b7c044c28f05f6236a033c58100e200c42e5807f0fde000c013830100ce0224403828d088208fc19b833105c5027e0038003127a192c4de837302b9022603880310b96160404e80070b6e009c40f89b10efe0a0c1878b3d1c66270449e818118d22cd45d5406780e200c42e58581013a01fc3f780070b6e000c013877f103e059c0338a11048211044038283167a38cc49e832d013d01fe03880310b961604013877f103e000c03f8107100e259404480710062172c2c0830d06a20c4439f830f0d02001c2db877f103e009c00180b3177a0dbc09680f316cd02ce03880310b96160418683510e7e001c2db881f004e12fc4fb836f08fa3072044c0070bd617bc03880030d022594186830f0e7e0c4409681ff01e6159c489407f80e2) (ReplayFast.packedGroup 6 0x39405e405f8122031c019400180be0002064c3f50001031e0c780008137026c00040c3894a0002060c2bf000102360468000817f105c00040bd893e000205dc357000102e607c8000816f053400040b585120002059c51d000102c607380008007000c0e140af92420002056c3bf000102a62058000814b170c000409f932a000204cc8cf000102464ea8000811f1e8c000408b8f960002044c8690001020e373800080ef2494000407189460002034cac30001019e25a800080c724b4000406188f2000202ecaff0001016641b800080a734cc000404f931a0002025cc9300010116602800080872c2c00040418f5a000201bc5f9000100ce2c18000806315e4000402d838e0002014c5ff0001009e2be8000804715fc00040218b0a000200fc5870001004e2ae8000801b156c000400986f60002003c5cf0001001600081a101f1000e2b2800180e2000403d80290006000400281a68007000401380ad003e000c002c07100021adc03d400380120004038807b0026009c0018275000a1ebc00388550b3632546858887092e0714412803303621f740254007800200143d78007001a0934000801311d2000c038807b00120084068886b08d100861cc846f000e01c43078027000201ec0018275183e2ab40f5838b039a1cc41e889f9037603c2002c007001200042d5802d110e008440d8023000a2152016c0270e6e0032011c001000601c403d8275092610ec0068001012a0b1400380030b56154450081bb090e1f7434584650bd22f6200fc001035e200a002c027000200340bb878f13ba135c34585e9004e106c0068095058a05dc038800105fa000c0708169003e088a000c02f0002207c002836106be01c463681f110110016017800106ba01c40038c1f005e00043f880230f3a004c41c8071004e016c41d82c70009008e017800100e2009c3f8805b1076004c41c835b06ba001c00682cb12e202c40718c1f0186348441a40018ce6000401382e900e100060008071000e19cc001827500122ab40e681c507a10026003800d00420024047402185de0032004c00309a10016038800d0006001c21d8497000a1c0c268808e800b009c038800d000e05840c2808e8003003400980011c7e1e9465582ef102200140f887f8800b009c006817700e22ff4168897100261e140038281122602d45f18036800319cc013807100020ba400681f1041900060138071000e000400180e30f2e016c3ba800d000a154430781a5115a106c62583c70bd20b242314005804e29bc03880070002038c3cb805b0f4e1dd400683070f3e106c0ac8993000a17a42f589f90d1600b439886d709ae0e3c02983a306da0082002c027083601c402d80030c6e00c4111400194de003401380e302ee025407080db05de00540038013114e0024000800502a2154403b4009804e00340bb8071114e2ff420d8c2313ba007c28984d7189a27c43454005804e00340bb88a701c6025407080db05de00540038013000205445508041001207045d4804e8003009c038800d114e2ff400380030bd217ac4fc868b0d961b0436b84d70df21b6c0298543175e008c0028001021500de2db88a700d100c63058058801b01c4006807b001a009c03880198ce60ba2006c00d003200a635b88428033004c006883906c20d6c00382f501c6289c2b7400d801a006435b81a68033004c01b8785004e01c4003800d05420d0c00185b703e22044594830f00322ab430781eb03e625a44fc401980e2004c01b800d03e220440038027061e2ca43c2866d003217bc01889ac8033003401b801303be01c40f88811000e006401385b7061e2ca400189550f0a035c1a181f30086181c458888f0c7e0f1420d803110961694014403780e2001c00c80270006038c1a18013006e1a041878b29008a154430789e9162e0b4c0f581f30bde17ac6288ad90e9605fc4ee404580e200640138003006e003406b804508de2bcc17d802984ea077c014405998fe00b2022c003006e0d1c20f841d0bd200340388019004e038c594830f12aa0d0c0ef8043008a04343c34045804e000c03888b1111e12f41ec404380ae05fc63f88ff06ed00c6013807105f623fc6308030806f01c40018027000e0bd40718343006e154430789e905a6010c287898b1aa611c41598157144e07ca021c071004e183c0f580e3000e154416980d513d21a2c2f48c4b12ba18e41c584190842090c105403f85f62b8201bc00d0032035c01b846f11a500de006810d002d00d60f8880a802f07c4409400d806a003435b8802801b00d4001803701fa00340d7878e801b000c01a8017006e01c400c802712aa2edc01f841f083a035c0098043008a009c038830d0d02000c5bd8965061e1cfc1a880b50a120f6450b810117422b1c0068099170d01161a180a480870c2c0eb403f806a0d1c00b4037820e206a01ac019004e01c40038343002616dc01a87850ff20b2c0318281065600dc06782510b3201c40038019004e16dc00980350ff20b2c01b82510686018c3c280cf05020cac021817f010500de00c800700260b2c038802705020cac3c285ef0bd600dc40886810e7e259405a8770806f000c083403580e2001c00c80270b6e000c1a1803505a2005418180370d020a0c1878b29065607cc307860b0b3200fc0bf86e111621b0c4478103086e))) (q (q (ReplayFast.packedGroup 6 0x212c3c288390ff216d4163841b19aa013431e8811017607140b884d700fe0b244ee405d803a014e05f80cf00ea09d40e280b3046e00e601c81b1016d0136002860f03d6106c625863d100217cc2f6826b03c6237a022c045009a1ebc0bb801d0012014c42a404d81d60114004804d10961e9400e817700a72f9c05d404d800a002402687f30f2e312c0bb8a2913b90136002801519aa007400285b10c1e00241a180bb00ea09d40e284d709e2013420d89dd0c7a05c4164404d87b2121c4054045808a01bc43e4045800a183c0758009068616c4701801500de212c3fc84bb0f4a01ac20d8c4b02b20d3c31e85e906261a2c26b80cd13ba325c2ea817f15b217cc4584021892e30c400981d500ba032c02a40098d6e16040228021015a21f4026888714b6217c004802b000e0802026c00908de01a2022c08d00110086004803d001202b409c806d000a00ac00388fb04c6023430785b101ae0e641a18e0303d618e431e85e90bda17cc20a84210d161ce403c84d706a61cbc1b1807d008a008422989db1766028c1c5886d0b210086408816b019900262c08139015a008402680090f5e21f4270811c8013001402680210686002415080170a1e16c40fc8b170c8219f433f8d5305a6373c4c5814902ae1bac5668d68802f0bbc00b404d804200240d3800505420d0c30785b11b9e07ac02f804d0a1e07e41588dc513162f046a9824902920c5c33e82d714d21c82026c2ed002d012e43a801f0f4d008600481a7001219bc0a98021000a183c2d8895503d6380c02f801d013a2c0c02384d709be1a2c2f4895d02a214e429980db0d3a05243f34047800a16c40414037800a02fc066828f01360b0c10a4009815a03ac01b804b05ee001c05f800904ea071402380b2809701dc029804b009a217a029c85d10fa1a2c26b8ca9138e013a01bc0370043001c17b801300c1007e04e80bf0176135c0f382f1151a114c0dd8363003e008201bc0050b62005430781eb1c0601dc02987970f4a33543cc804d01aa135c178814707b2175401b804f06c6112c3238473115a2b32029c00500ee16c4307801d013a0bb404087ed009a014c26b808384e62a32040c0050b62062203bc00700c202ec00481e7003d01ce177881280df00740674047846e011c01c406d85ee0232034c007110e00b4039405f800e09d40e281fd196e076c47f812108b501360168111000e004c0ea829103de09ec54381b105cd011e0d88a8680130714003841d0011007e00683d8800b06bc00f81a7003e01340024045861e2ca41a54005812200140778047003e19b40a980b9012238fc00f85610b92017c034804500da077c0be828f043e00b40dc406d8cda02442b0828d045206f417081b1010501a60488e3f013a207c00f866d0ac20ba418082ed100e0a3405880d5085612f421f8bbb169e06f44fb82fb06a1017e05f868b126a022a02dc36300cd0136064802b015d0116336856104fa0782002c005003f007c129801f017a0134022405985fe0342022c091014a0164016804480b3024471f816d05ee30e42b080a9014a0c04021868b07b2044414882e3005a07543a680a70ca2258a026c01f0b0101061158912803f007c02081390345010602080910ac202940168068808302f400f8175012221f402080eb0762221c52d804c808302f400f8175076201043d782f7009b00ac05485c9032e25840268689011d013602180d9145d010600f88870b920c74401403386c600ca00fc01f00b20104023c2f7017901060488047040e1dfc3f782190ac202f4052804d104216f420d8041044e11cc02d86071549013602f8091008e086405487ef012238fc036879b076220a402689db06c600b403b404d831602f426b8043160e02d461c80a50222013401681d900de07f2036c0911c7e04640ec8088803f016409c40098012007a02fc21904fa026202dc28104a2095431b8607013e073415382ab02920bb418c405985d201641a1809119a603ac05e82c70ff21dec3f8805b0ff6017c0f28e2309ae1364270868b0bd2037202fc09100b203ac16387f90ef61fc402d87fb01020e642878db116a201b202dc66b0762016c0f240598686031c04785e9005200dc05f80ab01ae01643bd87f115f20bdc25e80dd00be1fea06ec50f1b6236e45a8806d0b7a106c6118255048e04fc4b5406d80da0e3430583ea80bf19ac1d887f300b716f420d802d00bd0166063805b01ae02fc01b80290bd20d0c052801505ee01646e783d9097a079c06e884d0b7a106c0ac825504a218dc4b580de81bb065c015896101b302d40168cb6816b00ec02a810f0099016617b805b01ae0d0c33580590b7a106c0ac825504a2017c4b588bf0376150c1d18449122501662b080a50cd603641d883d91016079c06588fd00b102ae04780bf006e00a404880b515f20bdc0f382ed01561fb205ac08f017e00dc014809100b602d41ec82f703ce0bb440980ab852202aa05ac08f01ba016c05f8037005217a404880c7014a005461980b50b7a106c0ac808104a2095431b88bf1882313205ac5610cd603641ec880b087e02d206fc9411899032e21f8adb0322032c292811302c901660ec805881bb15841c240d58d16010c01483d881a70bd419940d1805200dc1ec40cf85ea02ea04cc1dd0131031e00e80bc80bf02942b0805e8123) (ReplayFast.packedGroup 5 0x6e00a80091c7d005600a844309ee007405d4015805e03940028009015a0e540d7801b083602ec26b8a8105d214ec061850906c6117c00a8328803700240568820802f035c0084015839e231a008c02f001206bc41887a9002a00441294015801200140d788310b621e6c40f8011002a38fc00b8177012e2fbc45384e113ba2c4c06d875302960d3200bc009002a38fc3cd8011002e002400281af10621dfc40f809d16260bb4403801b0fde072c1468131056e035428484d70a7614f4023816f04f1006e00285b1013a2c4c020891304b2089447040178012005471f879b0012027405d84d7002e04d200ac0090f36005417b800902ee02ec26b8a8113ba0304410401581ca033a008c01105ee002403d80110ce60eb404a80151c7e02ec17484d714ba005e229836301850056004807b0ce602fc174833a80230024002807b0c1e004433983ad002a38fc00d881f013a011c17684d7100e0204296868b05d20a3406889b1007e085a00ac0e50023002403d867305d20002004c6b70b0204e40108011002e00f400a8803000a002442a85b310861e3c02640158886005405d80bf04ea0714059823707fe00e200bc0050012004442a80210f5e005c2d98846802f002442a841b088627bc00ac0bb001232a413a81c501860fec0594011800a008430785b11c06005400b8011007a007a008c0050c1e07ac20d8c4b002218f440085f30bda09ac46f887b15b20504611401f800a183c0f585b11c0600243c081e50fe60bdc66a80811016021c04980a3018a135c17881e7028e0f642ea801f08322b3443688ac803f00142d8860f08e5005e1a180bf0176135c00f803d002d007e00285b10c1e106c64b80110c7a150c28980651162001412182450c61005e00280090fe6079466a880b04ea071404282370422364a00ac005004216c40048015002e211c00482ed0069005e002860f0b62211c3cf87f3013a020200ac005004200540128c950836007c4f783cf002d007e221801f079e012a012c0090f3e007c1778034802b001405d84d70042183c2d88e03068603ac00a80310836277431e8065004a1e5c0bb801e806300243cf87f307ee007a012c15902e222c2010c021054200940848009004a212c01087a5003a02ec26b89dd02ee00da012c021007a008415081f5004200140f88025154e312c2f4834700e619bc0a9817708c50096004803505de01ba010c045000a002402e885510fa325402988871a16034c3688055005a008409587dc8043125c3458043004230c413d8025006223ea02ac005092e00241ca88e307da0a4c3ee812700aa194c18f405d800a183c004834300ba)) (q (ReplayFast.packedGroup 3 0x277440084730a76050c303850912d6179c02880570436002a009c00d000e00b4011400f800a00242d8868b008617a40148255160e12f408880191052003c410802d0025003e004801b000a10b43bf881f0b62003a009c01b0d1600a4003801d010e23d40098032803b00440998137032a00ea00cc27f087e1352007c3891ae6106c27c83e90a2220043a7400380120062000c0030002071405f80090036028434584d7022e016c22940038012006c0e280bf00060d9452d868b09ae04d402d89da8007002400d877f103e007405084e111d627ec56a800f0005007600a8009038a02fc345813505e2019c03880070701) (q (ReplayFast.packedGroup 2 0x2084003802b00c500360048011024a0c041e6825300170014004860f19aa201c040868b010e0162001c001001200540088005003619cc17b800305da201c00784d7026a1a24006800b105227844ed808706c6019c027802703ee208425b80fb07122c62005c009000a005c006877f0b62073c00988210836) (ReplayFast.packedGroup 1 0x5e000c01780008007002402440018006000417b8253000a0044004800d024a0c0400587ef0c56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h26 h30 h44 h56 h58 h59 h64 h66 h81 h84 h92 h122 h125 h126 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4045,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1941 101),(R u126 Z2797 126)⟩,⟨⟨(R u1 Z392 1),Z4140,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 (R u26 Z1239 26) 57),Z2211,(R u57 Z3118 57)⟩,⟨Z599,Z1559,Z2373,Z3472⟩,⟨Z777,(R (R Z1760 u66 66) u97 97),Z2590,Z3915⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4067,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1076,(R u56 Z2031 56),(R Z2853 u120 120)⟩,⟨(R u26 Z459 26),Z1341,Z2258,(R u128 Z3244 128)⟩,⟨(R u30 Z664 30),Z1582,Z2412,Z3608⟩,⟨Z802,Z1831,Z2643,Z3949⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4093,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1129,(R (R Z2112 u73 73) u97 97),(R u57 Z2923 57)⟩,⟨Z509,Z1393,(R u37 Z2284 37),Z3318⟩,⟨(R u7 Z713 7),Z1605,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u26 Z884 26),Z1869,Z2676,Z3970⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4118,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1177,Z2156,(R u121 Z3028 121)⟩,⟨(R (R Z572 u44 44) u140 140),(R (R Z1495 u94 94) u125 125),Z2342,Z3384⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R u121 (R u81 Z2529 81) 121),Z3774⟩,⟨(R u81 Z954 81),(R u37 Z1908 37),(R u101 Z2732 101),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1044 u5 5) u17 17),(R u37 (R u7 Z1973 7) 37),(R u56 Z2807 56)⟩,⟨⟨Z441,Z4146,Z441,Z441⟩,(R u57 Z1251 57),Z2219,(R u128 (R u126 Z3198 126) 128)⟩,⟨(R Z623 u5 5),Z1564,Z2382,Z3501⟩,⟨Z782,Z1773,Z2594,Z3925⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4071,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u30 Z1093 30),(R Z2061 u120 120),(R u56 Z2860 56)⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R (R Z1364 u59 59) u155 155),Z2263,(R Z3263 u125 125)⟩,⟨Z683,Z1586,Z2430,Z3632⟩,⟨(R u81 (R u65 Z840 65) 81),(R (R Z1844 u44 44) u164 164),Z2647,Z3953⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4104,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),Z2135,(R u57 Z2927 57)⟩,⟨Z525,Z1401,(R u101 Z2304 101),Z3323⟩,⟨(R u7 Z722 7),(R u30 Z1609 30),(R u128 Z2475 128),Z3706⟩,⟨(R u81 Z897 81),(R u37 Z1885 37),(R u84 Z2683 84),Z3974⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4122,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1197 56),(R Z2167 u122 122),(R u121 Z3038 121)⟩,⟨Z577,(R u30 (R u26 Z1501 26) 30),(R Z2354 u62 62),Z3390⟩,⟨Z759,Z1726,Z2551,Z3824⟩,⟨(R u84 Z999 84),(R u37 Z1912 37),Z2753,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),(R u56 Z2813 56)⟩,⟨⟨Z447,Z4152,Z447,Z447⟩,(R u121 (R u81 Z1279 81) 121),Z2250,Z3226⟩,⟨Z635,Z1569,Z2389,Z3524⟩,⟨Z790,Z1799,(R (R Z2615 u59 59) u179 179),Z3937⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4076,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1118,(R u57 Z2074 57),(R u56 Z2866 56)⟩,⟨Z493,Z1384,Z2267,(R u128 Z3297 128)⟩,⟨(R Z699 u94 94),Z1591,Z2435,Z3645⟩,⟨(R u81 (R u65 Z849 65) 81),Z1856,(R u56 Z2652 56),Z3959⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4108,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1163 71),(R (R Z2142 u58 58) u170 170),(R u121 Z2937 121)⟩,⟨(R (R Z540 u67 67) u73 73),(R u26 Z1410 26),(R u101 Z2317 101),Z3328⟩,⟨(R u71 Z733 71),(R (R Z1631 u64 64) u160 160),(R u57 Z2490 57),Z3750⟩,⟨(R (R Z938 u17 17) u20 20),(R u101 Z1892 101),(R u84 Z2693 84),Z4000⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4130,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1209 84),Z2185,Z3050⟩,⟨Z587,(R u30 Z1508 30),(R u126 Z2361 126),Z3427⟩,⟨Z768,Z1730,(R (R Z2563 u58 58) u178 178),Z3868⟩,⟨(R u84 Z1006 84),(R u101 Z1933 101),(R u56 Z2766 56),Z4036⟩⟩⟩,⟨⟨⟨⟨Z141,Z4060,Z141,Z141⟩,(R u81 Z1060 81),(R u56 Z2025 56),Z2832⟩,⟨⟨(R u26 Z454 26),Z4159,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u30 (R u26 Z1299 26) 30),Z2254,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z652,Z1577,Z2404,Z3601⟩,⟨Z797,Z1818,Z2630,Z3944⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4085,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1125,Z2086,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z499,(R Z1389 u92 92),Z2274,(R u128 (R u126 Z3306 126) 128)⟩,⟨(R Z704 u94 94),Z1597,Z2450,Z3663⟩,⟨(R u81 Z859 81),Z1865,(R u56 Z2659 56),Z3965⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4114,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1171 71),Z2147,(R u121 Z2944 121)⟩,⟨Z557,(R u30 Z1450 30),Z2330,Z3359⟩,⟨(R u71 Z742 71),(R (R Z1653 u92 92) u94 94),(R u121 Z2516 121),Z3755⟩,⟨(R u84 (R u81 Z947 81) 84),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u37 Z2712 37),Z4005⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4134,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1222,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3095 128)⟩,⟨(R Z595 u92 92),(R (R u30 Z1524 30) u62 62),Z2368,Z3446⟩,⟨Z773,Z1749,Z2579,Z3901⟩,⟨(R u84 Z1015 84),(R u101 Z1937 101),(R u126 Z2784 126),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4047,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R (R u84 Z1021 84) u92 92),Z1958,(R u126 Z2799 126)⟩,⟨⟨(R u1 Z398 1),Z4141,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 (R u26 Z1242 26) 57),Z2214,(R u57 Z3123 57)⟩,⟨Z618,Z1560,(R u126 Z2374 126),Z3475⟩,⟨Z778,(R (R Z1761 u66 66) u97 97),(R Z2591 u122 122),Z3918⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4068,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u30 Z1081 30),Z2033,(R Z2855 u120 120)⟩,⟨(R u26 Z460 26),Z1353,Z2259,(R u128 Z3245 128)⟩,⟨(R u30 Z668 30),Z1583,Z2420,Z3610⟩,⟨Z803,(R (R Z1839 u44 44) u164 164),Z2644,Z3950⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4097,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1135 7),Z2117,(R u57 Z2924 57)⟩,⟨Z512,(R u26 Z1395 26),(R u37 Z2290 37),Z3319⟩,⟨(R u7 Z714 7),Z1606,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨(R (R Z887 u17 17) u20 20),Z1870,(R u84 Z2677 84),Z3971⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4119,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1182,Z2161,(R u121 Z3029 121)⟩,⟨Z573,(R (R Z1496 u94 94) u125 125),Z2344,Z3385⟩,⟨(R u71 Z751 71),Z1712,(R u121 (R u81 Z2532 81) 121),Z3810⟩,⟨(R u81 Z958 81),(R u37 Z1909 37),(R u101 Z2736 101),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4053,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1046 u5 5) u17 17),(R u37 (R u7 Z1974 7) 37),(R u56 Z2808 56)⟩,⟨⟨(R u26 Z443 26),Z4147,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 Z1254 57),Z2220,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126)⟩,⟨(R Z625 u5 5),Z1565,Z2383,Z3505⟩,⟨Z785,Z1787,Z2601,Z3927⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4072,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u30 Z1094 30),Z2064,(R u56 Z2862 56)⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R (R Z1365 u59 59) u155 155),Z2264,(R u128 (R u126 Z3291 126) 128)⟩,⟨Z685,Z1588,Z2432,Z3633⟩,⟨(R u81 (R u65 Z843 65) 81),Z1846,(R u56 Z2648 56),Z3954⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4105,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z526,Z1404,(R u101 Z2307 101),Z3324⟩,⟨(R u7 Z723 7),Z1611,(R u128 Z2480 128),Z3742⟩,⟨(R u84 Z903 84),(R u37 (R Z1888 u5 5) 37),Z2687,Z3975⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4123,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 Z1198 56),(R Z2168 u122 122),(R u121 Z3039 121)⟩,⟨Z579,(R u30 Z1502 30),Z2356,Z3412⟩,⟨Z762,Z1727,Z2557,Z3825⟩,⟨(R u84 Z1000 84),(R u37 Z1913 37),(R u56 Z2754 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4057,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u81 Z1054 81),(R u101 (R u71 Z2000 71) 101),(R u56 Z2815 56)⟩,⟨⟨(R u26 Z450 26),Z4153,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u26 Z1291 26),Z2251,Z3227⟩,⟨Z641,Z1571,Z2392,Z3545⟩,⟨Z791,(R (R Z1813 u67 67) u97 97),(R (R Z2616 u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4078,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1121,(R u57 Z2076 57),(R u56 Z2869 56)⟩,⟨Z494,Z1385,Z2268,(R u128 Z3300 128)⟩,⟨(R Z701 u94 94),Z1592,Z2437,Z3649⟩,⟨(R u81 (R u65 Z851 65) 81),Z1858,(R u56 Z2653 56),Z3961⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4109,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1165 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨(R (R Z541 u67 67) u73 73),Z1413,(R u101 Z2320 101),Z3351⟩,⟨(R u71 Z736 71),(R u128 Z1641 128),(R u57 Z2493 57),Z3752⟩,⟨(R (R Z940 u17 17) u20 20),(R u101 Z1895 101),(R Z2694 u120 120),Z4001⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4131,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1213 84),Z2188,Z3052⟩,⟨Z590,(R u30 (R u26 Z1511 26) 30),Z2362,Z3430⟩,⟨Z769,Z1732,(R (R Z2565 u58 58) u178 178),Z3871⟩,⟨(R u84 Z1008 84),(R u101 Z1934 101),(R u56 Z2769 56),Z4038⟩⟩⟩,⟨⟨⟨⟨Z152,Z4062,Z152,Z152⟩,Z1064,(R u56 Z2028 56),Z2843⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,(R u30 (R u26 Z1300 26) 30),Z2255,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z656,Z1579,Z2408,Z3602⟩,⟨Z798,Z1819,Z2632,Z3945⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4087,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1126 u94 94),(R u121 Z2093 121),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z500,(R Z1390 u92 92),Z2275,(R u128 Z3309 128)⟩,⟨Z705,Z1598,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨Z864,Z1866,Z2661,Z3966⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4115,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1172 71),Z2148,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R (R Z569 u44 44) u140 140),(R u30 Z1451 30),Z2333,Z3372⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R u121 Z2519 121),Z3756⟩,⟨(R u84 Z948 84),Z1905,(R u37 Z2714 37),Z4006⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4135,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1225 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3102 u92 92) u122 122)⟩,⟨(R Z596 u92 92),Z1553,(R u126 Z2369 126),Z3449⟩,⟨Z774,Z1750,Z2586,Z3905⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1938 101),Z2786,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4049,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1962 7) 37),(R Z2802 u120 120)⟩,⟨⟨(R Z410 u137 137),Z4142,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 (R u26 Z1245 26) 57),Z2217,(R u57 Z3124 57)⟩,⟨(R Z620 u5 5),Z1562,(R u126 Z2375 126),Z3488⟩,⟨Z779,(R (R Z1763 u66 66) u97 97),(R Z2592 u122 122),Z3921⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4069,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u30 Z1087 30),Z2055,(R Z2856 u120 120)⟩,⟨Z462,Z1358,Z2260,(R u128 Z3246 128)⟩,⟨(R u30 Z671 30),Z1584,Z2421,Z3612⟩,⟨Z806,(R (R Z1842 u44 44) u164 164),Z2645,Z3951⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4101,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1137 7),Z2122,(R u57 Z2925 57)⟩,⟨Z515,(R u26 Z1397 26),(R u37 Z2291 37),Z3321⟩,⟨(R u7 Z716 7),(R u30 Z1607 30),(R u128 Z2467 128),Z3691⟩,⟨(R u84 (R u81 Z891 81) 84),(R u37 Z1875 37),Z2681,Z3972⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4120,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u56 Z1186 56),(R Z2164 u122 122),(R u121 Z3036 121)⟩,⟨Z574,(R (R Z1497 u94 94) u125 125),Z2347,Z3386⟩,⟨Z754,Z1723,Z2541,Z3820⟩,⟨Z961,(R u37 Z1910 37),(R u101 Z2742 101),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1049 u5 5) u17 17),(R u101 (R u71 Z1988 71) 101),(R u56 Z2810 56)⟩,⟨⟨Z444,Z4148,Z444,Z444⟩,(R u121 Z1274 121),Z2221,Z3211⟩,⟨Z628,Z1566,Z2385,Z3506⟩,⟨Z787,Z1788,Z2606,Z3929⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4073,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R Z1099 u150 150),(R u57 Z2067 57),(R u56 Z2863 56)⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),(R (R Z1366 u59 59) u155 155),Z2265,(R u128 (R u126 Z3293 126) 128)⟩,⟨Z687,Z1589,Z2433,Z3635⟩,⟨(R u81 (R u65 Z845 65) 81),Z1852,Z2649,Z3955⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4106,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1149 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z529,(R u26 Z1406 26),(R u101 Z2311 101),Z3325⟩,⟨(R u7 Z725 7),Z1614,Z2483,Z3743⟩,⟨Z917,(R u101 Z1889 101),(R u84 Z2688 84),Z3977⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4126,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1202 56),(R Z2169 u122 122),(R u121 Z3040 121)⟩,⟨Z581,(R u30 (R u26 Z1505 26) 30),(R u126 Z2358 126),Z3424⟩,⟨Z764,Z1728,Z2560,Z3854⟩,⟨(R u84 Z1002 84),(R Z1931 u166 166),(R u56 Z2757 56),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u81 Z1056 81),Z2011,Z2817⟩,⟨⟨(R u26 Z452 26),Z4155,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u30 (R u26 Z1293 26) 30),Z2252,Z3231⟩,⟨(R (R Z647 u69 69) u73 73),Z1572,Z2394,Z3551⟩,⟨Z795,(R (R Z1814 u67 67) u97 97),(R (R Z2618 u59 59) u179 179),Z3941⟩⟩,⟨⟨⟨Z287,Z4079,Z287,Z287⟩,(R Z1123 u94 94),(R u57 Z2080 57),(R u56 Z2875 56)⟩,⟨Z496,Z1386,Z2269,(R u128 (R u126 Z3302 126) 128)⟩,⟨(R Z702 u94 94),Z1594,Z2439,Z3651⟩,⟨(R u81 (R u65 Z853 65) 81),Z1861,Z2655,Z3963⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4111,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u71 Z1167 71),Z2144,(R u121 Z2942 121)⟩,⟨(R (R Z545 u67 67) u73 73),Z1447,(R Z2325 u125 125),Z3352⟩,⟨(R u71 Z739 71),(R u128 Z1642 128),(R u57 Z2499 57),Z3753⟩,⟨(R u84 (R u81 Z944 81) 84),(R u101 Z1896 101),Z2700,Z4002⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4132,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1219 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3083 128)⟩,⟨(R Z593 u92 92),(R u30 (R u26 Z1512 26) 30),(R u126 Z2365 126),Z3443⟩,⟨Z770,Z1734,(R (R Z2567 u58 58) u178 178),Z3895⟩,⟨(R u84 Z1009 84),(R u101 Z1935 101),Z2772,Z4039⟩⟩⟩,⟨⟨⟨⟨Z156,Z4064,Z156,Z156⟩,(R u81 Z1067 81),Z2029,Z2845⟩,⟨⟨(R u26 Z456 26),Z4166,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u30 (R u26 Z1305 26) 30),Z2256,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u30 Z658 30),Z1580,Z2409,Z3603⟩,⟨Z799,Z1822,Z2641,Z3946⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4089,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1127 u94 94),(R u121 Z2096 121),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z503,(R Z1391 u92 92),Z2276,(R u128 (R Z3315 u120 120) 128)⟩,⟨(R u7 Z707 7),Z1603,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u26 Z881 26),Z1867,(R u56 Z2664 56),Z3968⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4116,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1174 71),Z2150,(R u121 Z3026 121)⟩,⟨(R (R Z570 u44 44) u140 140),(R u30 Z1457 30),Z2336,Z3375⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R u121 (R u81 Z2523 81) 121),Z3757⟩,⟨(R u84 Z950 84),(R u37 Z1906 37),(R Z2722 u181 181),Z4007⟩⟩,⟨⟨⟨Z386,Z4137,Z386,Z386⟩,(R Z1232 u120 120),Z2198,(R u57 Z3116 57)⟩,⟨(R Z597 u92 92),Z1557,(R u126 Z2371 126),Z3469⟩,⟨Z775,Z1752,(R Z2588 u122 122),Z3907⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z1939 101),(R u126 Z2788 126),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4050,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨Z440,Z4144,Z440,Z440⟩,(R u57 Z1248 57),Z2218,(R Z3129 u62 62)⟩,⟨(R Z621 u5 5),Z1563,Z2377,Z3500⟩,⟨Z780,Z1765,(R Z2593 u122 122),Z3923⟩⟩,⟨⟨⟨Z185,Z4070,Z185,Z185⟩,(R u30 Z1091 30),(R Z2058 u120 120),(R Z2857 u120 120)⟩,⟨Z479,(R (R Z1363 u59 59) u155 155),Z2262,(R u128 Z3247 128)⟩,⟨(R Z674 u142 142),Z1585,Z2424,Z3613⟩,⟨Z809,(R (R Z1843 u44 44) u164 164),Z2646,Z3952⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4103,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1139 7),Z2126,(R u57 Z2926 57)⟩,⟨Z519,(R u26 Z1398 26),(R Z2299 u173 173),Z3322⟩,⟨(R u7 Z720 7),(R u30 Z1608 30),(R u128 Z2471 128),Z3703⟩,⟨(R u84 (R u81 Z894 81) 84),(R u37 Z1876 37),(R u84 Z2682 84),Z3973⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4121,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1191 56),(R Z2166 u122 122),(R u121 Z3037 121)⟩,⟨Z576,(R (R Z1498 u94 94) u125 125),(R Z2353 u62 62),Z3388⟩,⟨Z758,Z1724,Z2548,Z3823⟩,⟨(R u84 Z997 84),(R u37 Z1911 37),(R Z2748 u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u81 Z1050 81),(R u101 (R u71 Z1997 71) 101),(R u56 Z2811 56)⟩,⟨⟨(R u26 Z446 26),Z4150,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u121 (R u81 Z1276 81) 121),Z2222,Z3225⟩,⟨Z629,Z1568,Z2388,Z3521⟩,⟨Z788,Z1791,Z2613,Z3933⟩⟩,⟨⟨⟨Z247,Z4074,Z247,Z247⟩,Z1112,(R u57 Z2070 57),(R u56 Z2865 56)⟩,⟨(R (R Z492 u66 66) u90 90),Z1381,Z2266,(R u128 (R u126 Z3294 126) 128)⟩,⟨Z696,Z1590,Z2434,Z3644⟩,⟨(R u81 (R u65 Z847 65) 81),Z1853,Z2650,Z3957⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1158 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z538,(R u26 Z1407 26),(R u101 Z2313 101),Z3327⟩,⟨(R Z728 u143 143),(R u30 Z1620 30),Z2488,Z3746⟩,⟨Z935,(R u101 Z1891 101),(R u84 Z2689 84),Z3979⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4127,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1203 u20 20),Z2170,(R u121 Z3041 121)⟩,⟨Z585,(R u30 (R u26 Z1506 26) 30),Z2359,Z3425⟩,⟨Z765,Z1729,(R (R Z2562 u58 58) u178 178),Z3866⟩,⟨(R u84 Z1003 84),(R u101 Z1932 101),(R u56 Z2765 56),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4059,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,Z2022,Z2821⟩,⟨⟨Z453,Z4157,Z453,Z453⟩,(R u30 (R u26 Z1294 26) 30),Z2253,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z651 u69 69) u73 73),Z1574,Z2401,Z3599⟩,⟨Z796,(R (R Z1817 u67 67) u97 97),(R (R Z2619 u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨Z293,Z4082,Z293,Z293⟩,(R Z1124 u94 94),(R u57 Z2083 57),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z497,(R Z1388 u92 92),Z2270,(R u128 (R u126 Z3303 126) 128)⟩,⟨(R Z703 u94 94),Z1595,Z2444,Z3661⟩,⟨(R u81 (R u65 Z856 65) 81),Z1864,(R u56 Z2658 56),Z3964⟩⟩,⟨⟨⟨Z334,Z4113,Z334,Z334⟩,(R u71 Z1169 71),Z2145,(R u121 Z2943 121)⟩,⟨Z546,(R u30 Z1449 30),Z2329,Z3353⟩,⟨(R u71 Z740 71),(R u128 Z1652 128),(R Z2511 u17 17),Z3754⟩,⟨(R u84 (R u81 Z945 81) 84),(R u101 Z1901 101),(R u37 Z2703 37),Z4003⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4133,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1220 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3084 128)⟩,⟨Z594,(R u30 (R u26 Z1517 26) 30),(R u126 Z2367 126),Z3445⟩,⟨Z771,Z1735,Z2573,Z3897⟩,⟨(R u84 Z1012 84),(R u101 Z1936 101),(R Z2778 u62 62),Z4040⟩⟩⟩,⟨⟨⟨⟨Z159,Z4065,Z159,Z159⟩,(R Z1073 u69 69),(R u56 Z2030 56),Z2850⟩,⟨(R u26 Z457 26),(R (R (R u26 Z1312 26) u58 58) u154 154),Z2257,(R u128 Z3243 128)⟩,⟨(R u30 Z662 30),Z1581,Z2411,Z3604⟩,⟨Z801,Z1824,Z2642,Z3948⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4091,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1128 u94 94),(R u121 Z2102 121),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z505,(R Z1392 u92 92),(R u37 Z2278 37),Z3317⟩,⟨(R u7 Z710 7),Z1604,(R (R Z2459 u64 64) u176 176),Z3668⟩,⟨(R u26 Z882 26),Z1868,Z2675,Z3969⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4117,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1175 71),Z2154,(R u121 Z3027 121)⟩,⟨(R (R Z571 u44 44) u140 140),(R Z1473 u157 157),Z2340,Z3382⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R u121 Z2525 121),Z3769⟩,⟨(R u84 Z952 84),(R u37 Z1907 37),(R u101 Z2729 101),Z4008⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4139,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1235,Z2205,(R u57 Z3117 57)⟩,⟨(R Z598 u92 92),Z1558,(R u126 Z2372 126),Z3470⟩,⟨Z776,Z1755,(R Z2589 u122 122),Z3909⟩,⟨(R u84 Z1019 84),(R u101 Z1940 101),(R u126 Z2796 126),Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
