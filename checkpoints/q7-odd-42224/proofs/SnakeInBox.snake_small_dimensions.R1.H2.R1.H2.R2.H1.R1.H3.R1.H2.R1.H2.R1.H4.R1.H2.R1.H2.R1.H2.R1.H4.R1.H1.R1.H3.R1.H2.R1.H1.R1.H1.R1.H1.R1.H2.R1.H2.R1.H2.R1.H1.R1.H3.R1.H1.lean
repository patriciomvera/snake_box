import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274936360) (lf 155653) (lf 155653)) (lf 8560118009301034123428) (lf 1712335) (lf 3424517)) (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 3288703017) (lf 6241869851) (lf 3326251)) (node (lf 86871620378758) (lf 11585104749883086422042) (lf 195720318058532) (lf 3178845)) (node (lf 106113677893777) (lf 117111747322053) (lf 1144045712696787118) (lf 10470088732))) (node (node (node (lf 188423) (lf 117659287601196) (lf 188423) (lf 188423)) (lf 10994736881380318601250) (lf 5704933395) (lf 3293455)) (node (node (lf 11879587985) (lf 17046683727) (lf 11879587985) (lf 11879587985)) (lf 864788446912512144) (lf 6241820749) (lf 3506487)) (node (lf 7969822190145161576596) (lf 139100906021021) (lf 136355080093896) (lf 3375461)) (node (lf 24741763391523) (lf 1477224663142154308) (lf 136904768684216) (lf 14228185172))) (node (node (node (lf 79790579942186610048679940) (lf 139650057355316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130304007577765) (lf 118761551593620) (lf 3195163)) (node (node (lf 15944596496389) (lf 139654889193596) (lf 15944596496389) (lf 15944596496389)) (lf 169328347742228) (lf 139103053717661) (lf 3227973)) (node (lf 51129237020685) (lf 140200551866543) (lf 7315742765) (lf 3375473)) (node (lf 88253503491431971867082756) (lf 1695949) (lf 208915598770268) (lf 105563317338136))) (node (node (node (lf 42334217805837) (lf 116561118134336) (lf 42334217805837) (lf 42334217805837)) (lf 11879702699) (lf 136903762043093) (lf 3309861)) (node (lf 98966516727957) (lf 136902151184565) (lf 1144036915530088654) (lf 3391821)) (node (lf 2080595991) (lf 12953526433) (lf 138554371817676) (lf 3391869)) (node (lf 127004935774371) (lf 7315496973) (lf 16980582593) (lf 10469531676)))) (node (node (node (node (lf 1327238) (lf 126455112319016) (lf 1327238) (lf 1327238)) (lf 8560118009301034107016) (lf 1712209) (lf 3547567)) (node (node (lf 1187857) (lf 138551887888456) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3359023)) (node (lf 1261021641035644936) (lf 104466222637210) (lf 1892455) (lf 3211615)) (node (lf 1335331) (lf 56630687899719) (lf 202317522370640) (lf 11543830572))) (node (node (node (lf 1237127) (lf 139649520484396) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 1744981) (lf 3457297)) (node (node (lf 1543675923) (lf 16644735060) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 6241755165) (lf 3440955)) (node (lf 1269787) (lf 106115557073053) (lf 7315742763) (lf 3506533)) (node (lf 3020202019) (lf 1477224663142154248) (lf 8389615675) (lf 15436144742))) (node (node (node (lf 110512261243017) (lf 12482895930) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486564) (lf 52232641372183) (lf 3375389)) (node (lf 46730922074117) (lf 103366442524836) (lf 1135028616360984732) (lf 3375433)) (node (lf 88521223397525) (lf 1581121) (lf 1024109) (lf 3482023)) (node (lf 99517413531813) (lf 1925327) (lf 2089087) (lf 13892780056))) (node (node (node (lf 112711552966797) (lf 138551351017536) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 136903762043033) (lf 3260711)) (node (lf 1237015) (lf 106115288604825) (lf 193520355475536) (lf 3375445)) (node (lf 12819112095) (lf 680003) (lf 8523735147) (lf 3506557)) (node (lf 26940786663461) (lf 15906513101) (lf 16913465536) (lf 116558702215196)))) (node (node (node (node (lf 1409392645) (lf 98967589650476) (lf 1409392645) (lf 1409392645)) (lf 32438613270563) (lf 663625) (lf 3178765)) (node (node (lf 5435957257) (lf 14362001487) (lf 5435957257) (lf 5435957257)) (lf 91880723694654925561987088) (lf 122060556427418) (lf 3424565)) (node (lf 153933305774088) (lf 106115557187765) (lf 196819494158374) (lf 3342687)) (node (lf 10699336765825203077155) (lf 127008023060679) (lf 202317387923504) (lf 12483354682))) (node (node (node (lf 22541129293829) (lf 109963242962996) (lf 22541129293829) (lf 22541129293829)) (lf 26941055131685) (lf 1531274456545771588) (lf 3211543)) (node (node (lf 5570256915) (lf 16644751446) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 68725718556701) (lf 3375425)) (node (lf 50029859659795) (lf 139100905971885) (lf 1941739) (lf 3424615)) (node (lf 3020234789) (lf 128107668971721) (lf 8255266875) (lf 16912539772))) (node (node (node (lf 1155085) (lf 126456320278586) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 1540282755446259734) (lf 3522845)) (node (lf 46732801187861) (lf 3422871575) (lf 6376087583) (lf 3490121)) (node (lf 121506572181645) (lf 21475369008) (lf 8389500973) (lf 3391859)) (node (lf 3154452519) (lf 5436448837) (lf 210015244730462) (lf 16644243480))) (node (node (node (lf 385041) (lf 14227767363) (lf 385041) (lf 385041)) (lf 26941189365801) (lf 136903761928345) (lf 3457321)) (node (lf 2080579607) (lf 864792845361676440) (lf 23623073872) (lf 3490133)) (node (lf 14966579355) (lf 5704851525) (lf 8523735087) (lf 3408255)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 3227907) (lf 138548935098396)))) (node (node (node (node (lf 4630683653) (lf 109962706092076) (lf 4630683653) (lf 4630683653)) (lf 58827831894059) (lf 114912791199944) (lf 3162383)) (node (node (lf 11879456909) (lf 2031695) (lf 11879456909) (lf 11879456909)) (lf 97318390276241) (lf 6241869853) (lf 3359031)) (node (lf 101715094446217) (lf 103916399665309) (lf 136904835915977) (lf 3473761)) (node (lf 11476983971) (lf 1646665) (lf 203417839091762) (lf 13422878792))) (node (node (node (lf 22541666230281) (lf 117659824472116) (lf 22541666230281) (lf 22541666230281)) (lf 11068532859376786292748) (lf 1531274456545656852) (lf 3424537)) (node (node (lf 46730922074131) (lf 138553901154406) (lf 46730922074131) (lf 46730922074131)) (lf 169328347856932) (lf 121510733455517) (lf 3506497)) (node (lf 120407194837147) (lf 106115691405471) (lf 1925291) (lf 3359083)) (node (lf 29140078338053) (lf 8560262138234951729288) (lf 1711436586065690716) (lf 92369177608216))) (node (node (node (lf 42334217707533) (lf 12885450816) (lf 42334217707533) (lf 42334217707533)) (lf 3154468903) (lf 118761685827734) (lf 3359011)) (node (lf 99516339658901) (lf 170427658059798) (lf 105785658223678075989245982) (lf 3244363)) (node (lf 8117414157133615939732) (lf 12953575601) (lf 7315497005) (lf 3449251)) (node (lf 6912532515) (lf 6241755205) (lf 140203706269886) (lf 94568469331996))) (node (node (node (lf 1433745) (lf 16912449603) (lf 1433745) (lf 1433745)) (lf 3288719401) (lf 1117012018962432152) (lf 3195179)) (node (lf 5838659603) (lf 1414162721943142426) (lf 15705358498) (lf 3424599)) (node (lf 106113677910173) (lf 46734412128261) (lf 140203773485287) (lf 3539327)) (node (lf 1333091880732508168) (lf 663631) (lf 3293443) (lf 102265856147496))))) (node (node (node (node (node (lf 286739) (lf 13892911144) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 1695943) (lf 3449251)) (node (node (lf 1695903) (lf 117661166649416) (lf 1695903) (lf 1695903)) (lf 35737416605713) (lf 6376087635) (lf 3391789)) (node (lf 117658348609670) (lf 11585104749883086422042) (lf 23891312676) (lf 3244381)) (node (lf 106113677861009) (lf 13691846853) (lf 7449976881) (lf 11274616839))) (node (node (node (lf 319495) (lf 126455380754476) (lf 319495) (lf 319495)) (lf 96218878664867) (lf 6107619411) (lf 3326223)) (node (node (lf 14027071633) (lf 17047347326) (lf 14027071633) (lf 14027071633)) (lf 434227) (lf 8389369941) (lf 3522871)) (node (lf 7969822186296669536392) (lf 106115557138605) (lf 136355080093864) (lf 3391845)) (node (lf 29139809902627) (lf 12101424440460528091144) (lf 8523849851) (lf 14362001415))) (node (node (node (lf 79791760605864921497911300) (lf 105565599039546) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130304007577741) (lf 120960574849172) (lf 3244315)) (node (lf 29139004497941) (lf 103916265447573) (lf 139103053652125) (lf 3211591)) (node (lf 10478164980977407000588) (lf 140200551866527) (lf 8389501035) (lf 3408241)) (node (lf 95119098552483) (lf 1794253) (lf 16980484317) (lf 10201096216))) (node (node (node (lf 9887797112474236461060) (lf 117660629778496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819243183) (lf 119311441764505) (lf 3326245)) (node (lf 116558702772373) (lf 101716973658265) (lf 1004422578034032798) (lf 3440973)) (node (lf 6375596059) (lf 7121298999747529801888) (lf 130307833036972) (lf 3416479)) (node (lf 783718705347707014) (lf 100344827939109294114897932) (lf 17047716088) (lf 109961632350236)))) (node (node (node (node (lf 872488965) (lf 16644374568) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 5436448841) (lf 3178761)) (node (node (lf 1140957193) (lf 139651399532616) (lf 1140957193) (lf 1140957193)) (lf 4362477609) (lf 14967087323) (lf 3178801)) (node (lf 153933305790484) (lf 855787295844155546) (lf 61029808136231) (lf 3244383)) (node (lf 2617548835) (lf 98530627489893313900199942) (lf 202317522370608) (lf 12080021511))) (node (node (node (lf 1368199) (lf 102266661453876) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 51132995624981) (lf 3490065)) (node (node (lf 1812111379) (lf 138552693194836) (lf 1812111379) (lf 1812111379)) (lf 483379) (lf 8389369885) (lf 3506491)) (node (lf 32437673631771) (lf 139101174472877) (lf 7449960491) (lf 3539301)) (node (lf 3557072931) (lf 1477224663142137864) (lf 8523833451) (lf 2031623))) (node (node (node (lf 756688309946753158) (lf 13893058618) (lf 756688309946753158) (lf 756688309946753158)) (lf 8707655931444491223180) (lf 1540282755446358086) (lf 3391773)) (node (lf 46732801155093) (lf 103366442524820) (lf 1826911) (lf 3408201)) (node (lf 121506572230805) (lf 21475369008) (lf 893005) (lf 3506545)) (node (lf 94569275629730) (lf 1925339) (lf 69827243663455) (lf 116558433779736))) (node (node (node (lf 112160656195725) (lf 139650862661696) (lf 112160656195725) (lf 112160656195725)) (lf 16040583343) (lf 136903762026697) (lf 3375401)) (node (lf 17044108140563) (lf 136902151184553) (lf 23623090268) (lf 3391829)) (node (lf 14966595743) (lf 1613893) (lf 7449960495) (lf 3539325)) (node (lf 22542605918217) (lf 14832738501) (lf 3162371) (lf 117658213859356)))) (node (node (node (node (lf 2483134469) (lf 102266124582956) (lf 2483134469) (lf 2483134469)) (lf 58826892337187) (lf 5436416017) (lf 3195149)) (node (node (lf 5436219409) (lf 14362992726) (lf 5436219409) (lf 5436219409)) (lf 97318524526761) (lf 1810525) (lf 3473717)) (node (lf 84122774184073) (lf 106115557187757) (lf 1612349146650951718) (lf 3375457)) (node (lf 11208532131) (lf 963883583378350214) (lf 1007699) (lf 12885426183))) (node (node (node (lf 22541666164741) (lf 12080242740) (lf 22541666164741) (lf 22541666164741)) (lf 59926403915789) (lf 1531274456545771540) (lf 3277079)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 3959840787) (lf 68725718491165) (lf 3408193)) (node (lf 10404368998033204142098) (lf 139100905971869) (lf 15906726059) (lf 3457383)) (node (lf 29139809902597) (lf 8560262142083443769540) (lf 8255135803) (lf 17046683655))) (node (node (node (lf 15944059559941) (lf 16644522042) (lf 15944059559941) (lf 15944059559941)) (lf 1433647) (lf 122060287959238) (lf 3359007)) (node (lf 46732801122309) (lf 170427658059798) (lf 8523604055) (lf 3539273)) (node (lf 121508719730837) (lf 21475369008) (lf 7315497005) (lf 3424627)) (node (lf 56628003282983) (lf 6241787981) (lf 210015244632158) (lf 138548666662936))) (node (node (node (lf 9961593105864873607174) (lf 14362001475) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 1117012018962530504) (lf 3506473)) (node (lf 47830836387863) (lf 1116998273120764072) (lf 1925351) (lf 3539285)) (node (lf 12819095703) (lf 46734143692805) (lf 69826438324327) (lf 3441023)) (node (lf 1333091880732508196) (lf 14832738445) (lf 3252619) (lf 139648446742556)))) (node (node (node (node (lf 4630814725) (lf 11543371820) (lf 4630814725) (lf 4630814725)) (lf 10994520702001000833058) (lf 114912791199888) (lf 3211535)) (node (node (lf 10805715081) (lf 2031823) (lf 10805715081) (lf 10805715081)) (lf 106114751766673) (lf 68725718605909) (lf 3408183)) (node (lf 119307280490633) (lf 139100906021045) (lf 136904835915945) (lf 3490145)) (node (lf 1368227) (lf 44535120453701) (lf 16712016089) (lf 1695751))) (node (node (node (lf 40133852274697) (lf 126455917625396) (lf 40133852274697) (lf 40133852274697)) (lf 11068532859376786243596) (lf 120960776315076) (lf 3473689)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (lf 169328347856916) (lf 139103053766813) (lf 3522881)) (node (lf 120409073885339) (lf 140200686117051) (lf 1941613) (lf 3457387)) (node (lf 3557138469) (lf 8560262142083443769480) (lf 208915598884972) (lf 94568200896536))) (node (node (node (lf 24740957888517) (lf 109964048269376) (lf 24740957888517) (lf 24740957888517)) (lf 7449468971) (lf 999917878962077846) (lf 3391779)) (node (lf 117108525703317) (lf 20804059158) (lf 140202699612375) (lf 3260747)) (node (lf 8117414157133615939724) (lf 12953575585) (lf 68726792233005) (lf 3187075)) (node (lf 6912598055) (lf 7315497029) (lf 17114833145) (lf 98966515908636))) (node (node (node (lf 1695889) (lf 17046683715) (lf 1695889) (lf 1695889)) (lf 4362477615) (lf 1794139) (lf 3244331)) (node (lf 5838725143) (lf 1414197357163462698) (lf 7315431461) (lf 3473751)) (node (lf 106113677910169) (lf 5167947781) (lf 140203773452463) (lf 10200743943)) (node (lf 1333091880732491784) (lf 647239) (lf 3326211) (lf 105564391079976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 1827023) (lf 3482023)) (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 4362477613) (lf 6376087579) (lf 3440941)) (node (lf 1253401) (lf 855787295844155546) (lf 195720318058532) (lf 3277149)) (node (lf 864779649745649808) (lf 14228750533) (lf 7449747505) (lf 11275395112))) (node (node (node (lf 581639) (lf 16644407340) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 5839151123) (lf 3375377)) (node (node (lf 14027202705) (lf 117661971955796) (lf 14027202705) (lf 14027202705)) (lf 3959857203) (lf 6241820701) (lf 3359035)) (node (lf 7969822190145161576584) (lf 106115557138589) (lf 1925227) (lf 3424613)) (node (lf 2751766563) (lf 12101424440460528091144) (lf 8389615723) (lf 14362402902))) (node (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (lf 130303739076749) (lf 1761367) (lf 3277083)) (node (lf 46731190542357) (lf 103915996881045) (lf 1135028616763703452) (lf 3227975)) (node (lf 1279072873654468628) (lf 1144019871287591070) (lf 7315742765) (lf 3441009)) (node (lf 99517145063587) (lf 1925325) (lf 16980353213) (lf 109961363914776))) (node (node (node (lf 9887797121270329483268) (lf 126456722931776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745452199) (lf 136903762043081) (lf 3211559)) (node (lf 116560313385109) (lf 136901614280873) (lf 1144036915530023070) (lf 3227987)) (node (lf 6375596055) (lf 565315) (lf 1957999) (lf 3441021)) (node (lf 1035923583015338118) (lf 14027432133) (lf 17047716032) (lf 10469629980)))) (node (node (node (node (lf 2483101701) (lf 138549740404776) (lf 2483101701) (lf 2483101701)) (lf 32438747504683) (lf 663629) (lf 3211529)) (node (node (lf 5435957261) (lf 14227767375) (lf 5435957261) (lf 5435957261)) (lf 3288670225) (lf 14832853147) (lf 3375413)) (node (lf 1261021641035644936) (lf 103366643761306) (lf 196819964190790) (lf 3277151)) (node (lf 2885984291) (lf 98531217785703672605851654) (lf 1657385143260282928) (lf 12080701492))) (node (node (node (lf 1630343) (lf 105565196386356) (lf 1630343) (lf 1630343)) (lf 1053944579064422562) (lf 46734814781461) (lf 3178773)) (node (node (lf 5570207763) (lf 139652204838996) (lf 5570207763) (lf 5570207763)) (lf 417827) (lf 68725718556749) (lf 3522875)) (node (lf 32437539397651) (lf 139101174472861) (lf 13355992209000642732074) (lf 3359079)) (node (lf 29140078370853) (lf 110514274869385) (lf 8523833435) (lf 2031751))) (node (node (node (lf 900803498022609030) (lf 116560715481146) (lf 900803498022609030) (lf 900803498022609030)) (lf 8707709976289488486540) (lf 1540282755446358038) (lf 3440925)) (node (lf 29139004465157) (lf 101167217803412) (lf 6376087639) (lf 3424585)) (node (lf 88521223348365) (lf 21475369008) (lf 892973) (lf 3539313)) (node (lf 1368103) (lf 128657491869900) (lf 1720444884832075870) (lf 117657945423896))) (node (node (node (lf 112161729937549) (lf 13422362691) (lf 112161729937549) (lf 112161729937549)) (lf 8781505959783715651750) (lf 119311307448473) (lf 3408169)) (node (lf 1677910035) (lf 136902151184537) (lf 193520355475536) (lf 3424597)) (node (lf 10671579287) (lf 46734412161093) (lf 8523735143) (lf 3359103)) (node (lf 26940786663433) (lf 15906480325) (lf 3187075) (lf 126454307012636)))) (node (node (node (node (lf 4630618117) (lf 105564659515436) (lf 4630618117) (lf 4630618117)) (lf 58827831877675) (lf 5436416017) (lf 3244301)) (node (node (lf 10035389090457605734408) (lf 15435874383) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 106114751783085) (lf 6241869909) (lf 3506485)) (node (lf 101715094462613) (lf 106115557187741) (lf 16040911047) (lf 3408225)) (node (lf 11476967587) (lf 1035941177416278150) (lf 1007667) (lf 12886007872))) (node (node (node (lf 40133852209157) (lf 13893009460) (lf 40133852209157) (lf 40133852209157)) (lf 11068532859376786292772) (lf 1531270608053633044) (lf 3375385)) (node (node (lf 15944596496403) (lf 139652339056726) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 105181121517887267174711324) (lf 3440961)) (node (lf 10404369013426501148690) (lf 139100905906333) (lf 1958123) (lf 3506535)) (node (lf 3557105701) (lf 7969930299079227113608) (lf 2072701) (lf 17046757502))) (node (node (node (lf 24740152582149) (lf 138550948364346) (lf 24740152582149) (lf 24740152582149)) (lf 3288719399) (lf 999917878962077846) (lf 3440927)) (node (lf 83418980732527781374738436) (lf 20804157478) (lf 6376054815) (lf 3162443)) (node (lf 6936696433977169445004) (lf 21475369008) (lf 8389501005) (lf 3539315)) (node (lf 6912548903) (lf 7315529805) (lf 17114718431) (lf 139648178307096))) (node (node (node (lf 1187975) (lf 15435874371) (lf 1187975) (lf 1187975)) (lf 3288719405) (lf 977398781112287384) (lf 3522857)) (node (lf 5838675991) (lf 1116998273120665752) (lf 1892515) (lf 3359063)) (node (lf 14966579351) (lf 4899512325) (lf 69826438324271) (lf 3473791)) (node (lf 10920688686960707141640) (lf 15906480269) (lf 3260675) (lf 94569274638376)))) (node (node (node (node (lf 78582687194285503361908741) (lf 13892943916) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736874783114616866) (lf 5839167571) (lf 3244303)) (node (node (lf 11879456905) (lf 16912449615) (lf 11879456905) (lf 11879456905)) (lf 106114751733905) (lf 51133398294557) (lf 3424567)) (node (lf 119309428007061) (lf 103916399599773) (lf 128108608430249) (lf 3514795)) (node (lf 1400995) (lf 44535120453641) (lf 16712016057) (lf 1695879))) (node (node (node (lf 40134926016521) (lf 16644472884) (lf 40134926016521) (lf 40134926016521)) (lf 95119232770189) (lf 990910679573102740) (lf 3490073)) (node (node (lf 46731190509587) (lf 16913465468) (lf 46731190509587) (lf 46731190509587)) (lf 1387137825643986964) (lf 139103053717709) (lf 3547567)) (node (lf 119857371906203) (lf 140200686117039) (lf 893035) (lf 3506539)) (node (lf 3020201989) (lf 8560262142083443753096) (lf 208915598884956) (lf 98966247473176))) (node (node (node (lf 42333143932933) (lf 12885549120) (lf 42333143932933) (lf 42333143932933)) (lf 7449468967) (lf 122060220711062) (lf 3424547)) (node (lf 117110136316053) (lf 106115288703145) (lf 122610245099679) (lf 3293515)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 139104127639725) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 5167947789) (lf 17114833089) (lf 102265050841116))) (node (node (node (lf 1302663) (lf 13422420040) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 6376104027) (lf 3260715)) (node (lf 84023517438318590189256710) (lf 1414197357163462682) (lf 23891640388) (lf 3490135)) (node (lf 88521223381137) (lf 5704818693) (lf 1144045712696983758) (lf 10201653272)) (node (lf 101716168319113) (lf 778319) (lf 3350935) (lf 11274838056))))) (node (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 1958095) (lf 3514795)) (node (node (lf 927837191354318982) (lf 16644636744) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288702993) (lf 8255135771) (lf 3522861)) (node (lf 13745439023113) (lf 104466222637226) (lf 195720318058532) (lf 3162463)) (node (lf 864779649745617040) (lf 1630279) (lf 7315529777) (lf 11543085063))) (node (node (node (lf 1122439) (lf 138550008840236) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 102157552558725185994768402) (lf 3408145)) (node (node (lf 7674638256168252833928) (lf 126458065109076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187619) (lf 8389369933) (lf 3391803)) (node (lf 7969822190145161560200) (lf 139101174472885) (lf 7449976939) (lf 3457381)) (node (lf 29140078338083) (lf 1477220814650114056) (lf 8389615707) (lf 15435874311))) (node (node (node (lf 110511187435657) (lf 109963645616186) (lf 110511187435657) (lf 110511187435657)) (lf 6936768500368374268044) (lf 47834326425623) (lf 3326235)) (node (lf 29138736029701) (lf 846777897163456660) (lf 1135028616763637916) (lf 3342663)) (node (lf 1279072873654419468) (lf 1144019321196232862) (lf 68726792478765) (lf 3457393)) (node (lf 99517413499043) (lf 1794255) (lf 139104060407996) (lf 10201194520))) (node (node (node (lf 95118293082253) (lf 16644571200) (lf 95118293082253) (lf 95118293082253)) (lf 16040452267) (lf 119311441666201) (lf 3227943)) (node (lf 116560313417877) (lf 136901614280857) (lf 6376104017) (lf 3277139)) (node (lf 1288081172555055126) (lf 581699) (lf 7449960551) (lf 3473789)) (node (lf 1384489) (lf 14832771277) (lf 17047683264) (lf 13892812828)))) (node (node (node (node (lf 4630585349) (lf 139649252048936) (lf 4630585349) (lf 4630585349)) (lf 58827026571307) (lf 5436448785) (lf 3227913)) (node (node (lf 3288473609) (lf 14228774996) (lf 3288473609) (lf 3288473609)) (lf 4362477585) (lf 14967070875) (lf 3391797)) (node (lf 153933305790472) (lf 104466155389082) (lf 196819964190758) (lf 3318163)) (node (lf 2886000675) (lf 98531217821735768159698950) (lf 202317522141232) (lf 12482723847))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 51132995510293) (lf 3227925)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 417811) (lf 51132995575837) (lf 3350935)) (node (lf 50031738724379) (lf 103915996946589) (lf 16040960235) (lf 3408231)) (node (lf 24741763391493) (lf 128107668906183) (lf 8523833403) (lf 16912449543))) (node (node (node (lf 900812294115631238) (lf 117660227125306) (lf 900812294115631238) (lf 900812294115631238)) (lf 8707709974640019669132) (lf 1540278906820018198) (lf 3490077)) (node (lf 46731190509573) (lf 103366241058964) (lf 8523604059) (lf 3457353)) (node (lf 121506840682645) (lf 2621505) (lf 8389501005) (lf 3359091)) (node (lf 2751782947) (lf 1679437) (lf 210015244730478) (lf 126454038577176))) (node (node (node (lf 253969) (lf 1695811) (lf 253969) (lf 253969)) (lf 1450033) (lf 136903762026649) (lf 3424553)) (node (lf 47830433718291) (lf 136901614182553) (lf 23623090256) (lf 3473749)) (node (lf 12819095707) (lf 5167980613) (lf 7449927727) (lf 3383707)) (node (lf 26940786647049) (lf 13758931085) (lf 3195139) (lf 16644276252)))) (node (node (node (node (lf 2483200005) (lf 11543273516) (lf 2483200005) (lf 2483200005)) (lf 58827026554915) (lf 663569) (lf 3326221)) (node (node (lf 10805715085) (lf 15436734566) (lf 10805715085) (lf 10805715085)) (lf 106114751766697) (lf 8389369947) (lf 3522869)) (node (lf 101715094462601) (lf 103916399665325) (lf 1071984270166769830) (lf 3440993)) (node (lf 1351843) (lf 1035945575865442438) (lf 679987) (lf 13422362631))) (node (node (node (lf 40134925950981) (lf 116560312827956) (lf 40134925950981) (lf 40134925950981)) (lf 90673421184014633310388236) (lf 12544200348022960848916) (lf 3408153)) (node (node (lf 29138736029715) (lf 16644882534) (lf 29138736029715) (lf 29138736029715)) (lf 29140480991253) (lf 139103053766869) (lf 3473729)) (node (lf 102815008792731) (lf 106115691405487) (lf 16040943787) (lf 3539303)) (node (lf 2751766533) (lf 8560226109437932765320) (lf 68727732019293) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 139650460008506) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 122060287959190) (lf 3522847)) (node (lf 83418980840616371454885892) (lf 20804157462) (lf 8523603999) (lf 3195211)) (node (lf 8117288054694580748428) (lf 12953575609) (lf 8389500973) (lf 3252619)) (node (lf 3154436131) (lf 5436448781) (lf 17114587327) (lf 92369446043676))) (node (node (node (lf 1302673) (lf 2031683) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 1117012018962530456) (lf 3162411)) (node (lf 2080563219) (lf 1531963) (lf 1925283) (lf 3408215)) (node (lf 14966841503) (lf 5704884293) (lf 69826438291503) (lf 3506559)) (node (lf 1333088032240467976) (lf 1695823) (lf 3285391) (lf 98967321215016)))) (node (node (node (node (lf 73735) (lf 116559775957036) (lf 73735) (lf 73735)) (lf 10994736881380318609451) (lf 6107603027) (lf 3260687)) (node (node (lf 14026940553) (lf 16913129596) (lf 14026940553) (lf 14026940553)) (lf 864788446912544912) (lf 68725718605853) (lf 3473719)) (node (lf 7969714099905612644488) (lf 139100906021037) (lf 136904835670185) (lf 3539297)) (node (lf 1351717) (lf 44535120437257) (lf 16711884985) (lf 14227767303))) (node (node (node (lf 40134926082057) (lf 138550545711156) (lf 40134926082057) (lf 40134926082057)) (lf 130303739125901) (lf 120960776315028) (lf 3522841)) (node (node (lf 46732801122323) (lf 17047683198) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 121510330736797) (lf 3178821)) (node (lf 1286173) (lf 140200686117023) (lf 8389501035) (lf 3285391)) (node (lf 3557072901) (lf 12175328519692063703106) (lf 1711436586065690716) (lf 102264782405656))) (node (node (node (lf 42334217674757) (lf 13893107776) (lf 42334217674757) (lf 42334217674757)) (lf 11142328842871013457958) (lf 119311441764553) (lf 3506467)) (node (lf 117110136348821) (lf 106115288703129) (lf 140202699579551) (lf 3342667)) (node (lf 8117414157133615890572) (lf 12953526449) (lf 139104127393965) (lf 3375485)) (node (lf 96218610196643) (lf 7315628109) (lf 17114800321) (lf 105563585773596))) (node (node (node (lf 1433735) (lf 13893173320) (lf 1433735) (lf 1433735)) (lf 26941055115281) (lf 6241869907) (lf 3309867)) (node (lf 118208171548823) (lf 1414197357163397146) (lf 23891640356) (lf 3359067)) (node (lf 106113677893785) (lf 97926090784102505085681668) (lf 1076488969238724782) (lf 10469212167)) (node (lf 6789194545579406164104) (lf 909391) (lf 3416479) (lf 109962437656616))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2620883ab158f0d4c562c9090d992b0e20884f08db31b641df49c993922ad24a9c6710e9218ea375c9530dd52b064f5866c957f0dc42834abd81a22aee2528ab49573153427f4ab785160d5255ac37108712ace01f81109563032c21a46db835e07ea2fbc3bf0bee1b6a557c0e914152ab60e882d4955707542884aa98e3a18f2553c10b154b0d2c551c9090c712a8618f822b049d2a7e1528938953b10441d44a9b83aa0b5254cc2850aa22a5254bc0f5116928be2d48a2f0b752a562d48a8a9527008401182d8952328b42de47238e4613fa547c1d503e525e62ca8978951b07540fb4a8b931616ea544c4b708852a1e06582c08deb1dbc37a462d86220b2206ac00501aa17ac3ad862c92a32544352476d8eda1dbc3464a85921a1d7a541c4f500112a063f186d58722114a2f6c5ed0daa0efa53fc56d09a6174a53ec2d705aa03e40ed81d9120929ee1478a79882e164253bc309091e176253ac5a30b7529ce49485ba8a5f1d643b2426b8a5e16041358267060d29c62b688d494df023c1a94a6d82e2123c2724a6b883a1132534c5af05f5299e2ca85d094cb165428188f991f20ae2531c1b5107929862d48a5f931616f252ec7650ddb1d643764a45852e291248cc919059d296e113830694b316542de4a578bc21fea52ac269040d294e2b6858894a3003c0068502949f14ec2e34a4d8722117236bc6d7077d193e06f8a1e8c0f181c3274a4b86660b2a524c2a5057d291e1a08343010d29160e181fe948704dc1864a41844e0c3251fc0db143d17f622c87a4867317f436f4337866e0ce251ec4d30ba128ee149808694730b8c51bc0d9059528d61a083069467155c2e0496d8efa25b246dc51f11b528c6242848109d928be2e88a2d92de1d7a515c20703260822514c4a309e1265e4cb872c944f115c3e64a2388de288a512c94f0869288e06d81229443089c1244a1f898210fa50ec4f70799286e4a782be943317844064a17866228560e382ce9427071c4db464b8ec6192a508c1c9136d240e160868f92061a3a507c13f01cd28361c283b4924324842814a0b87221162504c5a3140f155c2dd4a059242141a501c4b1140316a42de49fb93f6275a4ffc7490ecd27f623585a093f70eec1dc8381083527e62f0888893ef091c12483f500d50ce619c808693eb1c9c3a486ee93e71c743b449f184c605a404349ef8c0a1a4a326c40108060eea301c4a5028e193430186910dda0afc2cb84368ca3182432849ed8e8627ae3b1872293d3071416449e78a0e279639185ff0e8616424f1c2ab05a927862ff871509e1277e17189dd88e2276e28f85a093b311c42d049d787760ee41f2838493ab180c38b49d385da16824e8c6310c831d7432049cf8d661a0e3b18682939b1e5446e49cb8f5a00224e4c4f112ff25fc37549c7892610fa490c9210e4527160e482cc938726fc15e49c18f1a00224dfc6930c0a1c9c28149bd892610ea4ddc8df0d6526e63c480088cf318c43ae8678936f0cc416449b585de0b8c41e49b38f42223c04349b188e211b445449af8f2a0022392c7590e4926b63c880088cfb191439f867c9357180c37684389353180c3928504934f20b441f85e11079269617382e31015268e2388467116119a639f866892f325e41a649a192de1c4a4cfc90d0cd526761f58382933700244ccc1970591265e3b78740932b042c34cc6990ede18d24c9c56f0ace264603983bf0c361d7436b498f8796131a4c6c36b0881262e48e8354931313ac4c3c6b90e371c7438d498585ce260e23785a093031d844bfc7630e2925f648d874292f725bc3a0497992b2173a4bbc35312b325643b647318eb21cc2351c6090d4525d625284ea92e71714165497182520bf24b7c76f0ed925b646e82c892d71cc43ac877292d31cb4287496782da04024b2c13b0921258e26984ea92c3132c2e6495f8ee61a763ac869c92bb1dcc4adc7590df125663b786b092af182434b4955821a1a3c4a9c7630c6d1d3e2cc85bd0e9e25463b7875e929f249c34a494d896216f24a5c19f041125263a78598928f01cc02186190eb6182a4a2c0df059d250e18c82ce92830aac16c493f892616e249ec6c70c4701cc2fe8622927712ac2754939835a0ae249bc1bb057106660cc81e4926b1a7c30287330a1d24ce05982ca92630a94497c1b5057124b62ab84fe925711a4441492991ca1d92493c6070de1249615282ba924724741a749218ec61aca48fc34f0b7a2476359891b8ec61d8248cc1c70011245e0d881d509fe143c39089158ede1cb2489c27d122307541a582d5121f1ac4486c76f0d31242e0cb84f892131d6435a4907828e051402d812d0256241600280730bde1d7430d49038bfe2406359834a91ff0a8c15f45f3800a17c62f985f091fb0ae447dc4ff11f31a4c47bc7490e4d23d639386050d2623c2479c2a5057123c615182b891df09bc10148ed85460aea35dc6090d7523ae3b186ea91d302cc16748e7800a0efc2f887570db12396301869091c716a42dd45fb800a17f42fd48e18d320b5a46fc7630d1d1a2e30c875b0d1523760e2800891b70b942d048d9908e21341b8843091af065400448d583aa143a469c0f5089d234625d84c30799233e0ed856f0a1d233607d84d5119711342cb82d69193103425484f0918f126426684ea918b2094461c2850699) (ReplayFast.packedGroup 6 0x3145cac34f0d621acc35a890d0c7e042c0888033007e00e4436887d1032211c3ae82ab15f618a60e781a1042218a25c9c7bb0f8a09f4568c34d155b1ae438d84a515851e862a685908eb7213441b88ab0eb622a23cec4d90f0303a45c8476f836207ea3adc81f0eb620123b1c1cf034207c23adc2ab01c61c3c3ad8861122613d4453475d85562ab23adc32705c20b2a3acc8010ffa24120b6c16d02051d5e13d853f13211c4631187108eab0a5c17483628ea70a8c3a482bb11be1a6a14dc2a7055217ca14ac313052a0a6c182c337060a021a3a8c48d06191d2615182d68e8f0a8c16a473f8be6155436c473d844e26ba39dc1b115a11ce615589128e671ec4004471d8efa0022387c7a100111c1e3d280088dff1e0400446fd8f6a0022373c78500111b963cc80088dc700b40044199805606621cbc403072d0e4e2018392872b100c1ca46af8f3a00221c7c3fb071d0e361fd838c87170fec1c5438f86ce0e3a1c6c36707190e2e1b3838a8cc71abc33146478d5e191a30bc6af0c2d0efe38783be80e71c3c03940058e1e00122fac73f0be9109e3ab84268ccf1d5c333462f8eae18ba362c7570d891b5e3ae86d68bdf1d742f746138eba184a300c75b0c0119de3ad86768d7b1d6c38341678d7a059a33ac6bd0ce91a1e35e86868cbf1d6432f462b8eb218aa00ec75900391b363ac86cc8cbb1d8c32e46558ec61952314c7630c511a9e3b186a68c3b1c7430e46e18e3a1bf2368c71d0da119663a486588c431d2431046dd8e921d1a367c7490e651a263a486ce8cb71dbc32d44898ede122212fc76f04bd194e3b786528c4b1dbc31245998eaa166232fc7530b3119763a885988a5b1cf4296465b8e7214b232cc73b0a59122637f8488884f1b9421346578dce109a1f1c6e307c5195637083e2877f1b741df425f8d12097a0c8c65f0321194e32c81908c5719740c846298cb606420b3c65702cd189e32a81668c4b194c0b340958c4e0252310c6290129187631580948c33189404a40738c4201ca300c61900e517e630e8072803b180400e40058bf200122fac5f500092bee0108afa8c070344301426b880e09aa4a3c01f128d2e462328a0a9543157455044d985560b5a0eec02303b9109e1b4842688370ff426c437f86ca0dfa021c01f0085010600f8040871f00941c7438d804a0e321c5c025071503f601080fc809f009c027404b804e012a026c02700991066200841a84cb100420c41038052040a080c0290201066613281988aff101c2bf41e38056078a0f2c02b03c9139620284e48afb101c2be4581880e1602271c40509c5138620284e094db101453649678052259a5c7cafd0b792e3620e80f50899187e30f80729717128c2de4b8985520a9c0d985f2970f032c4924b858252056a5c1c0f5109d17be2f78004970302cc0ac4b7f8b1216442b4828d13212df626585d88d5b1af43564b7b87860f2c2b046a58ede1a924f8c0a113e125263b7894896f302fc4824b778f2a1a060cb80088be304cc00285f10c850ce610e83bf06721a025bac4cb08a5000e099800304392bc657882ba87e70fc41f9824c96e724a4160472d8ede1cb4286469190961a425b8c2470a76067c27f4b6f86760c1a5b6c41f11cd2dae5a9843096d30e1c22c4b678aca17625b2c4e90736112a470c76f11c12d8e2b6850e96c3168c2de4b5f839a0b5222dc39108b5187e39f861e96bb07345adc5650a2d2d661518a9a96af215c269884e967b168c1518b3c92d31dbc4b44b55857a19c40f946978d7a1a5c4764b53885a140a5a8c41d08652d3e20384030a2d2d363d480088a5f168c2974b4b8916114a1d9c36b07652d261518938968f01140534937854624da4f9c1bb09fd1bc637889f30b812d162de8b438b2610c25a0c41d089d2cfe0148008899310442c844c589920f0c2624b3d8a5e0aea59dc0e908ad2ce6014802d08b91a463c880868a5f1a4429785bc966f03a42658456966b070c11382469667108c266844a9663168c2e845eb8eb617ac00246c18eae1b02597c2550b152cb602482068c1f1d5c30749e188e2147c02483bc93ab03d422684eb0df3275437c476193c21d82595c2bb1653253c2194b278d760d3a592c5a9164712ac2de46df8dbe0efa590c90f069d2c7e065863c963b0c5c1674b1b954a043a58cca8f15832b0427f4b17836a07ea31ec63d0221042631e8108962b0a8c16c463d8c7a1c7434a82ba9627117c21f4b11896e1242587c41307512c36059811094bb2c0c52e85bc96171c5c2784b09864a0b1a583c5950b7e1c9c27f49f593ea13f2582c4710a3e01241dc4b03894610ca580c2ab06962bfe4878ae295d30eec28b802f15d12bf62c9843295f703c4076890495f306d447f4af786e213f257ac32f05912bce15e8af18b2e10ca577c0e913df132c22e467193de19c2576c5bf14ba10ca575c72509f92ba60e681f895cf16ec572c97d0b212b8e07a82d6860b04dc182468b87121442148c2910d1601ca570c5bb13ff13f4393c9ff0e4d18e631c87590e2e2b0a56fc9f30c792b762a485ba8c7f1d6431c46098c1218fa30dc61b00e52b6e46f86ca95b30e242864ad781ba0b2a56ac0df05952b4e034824e95a31534567c5ff0d65181630286708e4715342ffc5ff0e4519be3ac866e959b261c2784acb83f624261a989090cdd)) (q (ReplayFast.packedGroup 6 0x9f41a682fd0d4e1aca4b8c2ab103e22b413e85af069a2e5435880b30d4a25c40ac48e9833e23a25e5c27d06992f0e4b785ce976b17842ed886b094a2f0c5d04a5785562ed426c4679869219e45e58a570fa61ef45e7c59f177f284c38e4a5794ae2efc3f88855018a0aac1a786b10d6a243431f8ae3156622cc2328888977f2efc415859f142626b25dfc59f177e1f6c5e6ca130dfd295e117884d10e2223445587e905560d3c35886b90bb62434352896f0e3622b446485af14d20b5417e85cf04b614ac0e7812f067119e61a48a570cf22f2e45e883d17930bd43adca13139519e6117875b0fa61efc3db82ab0bb61f542d7828b069a1ac448686a512de136416a82fd05f6173c2e881d1039e04b4095852b043a134c33c80fc8eb71d6c3ee8855018a176c42b84a505160d4c35886b30d6a1ae448a88eb0c7e1c6c53884391566044427884eb10a20dac423802f08122d5c5e3c39107691d6e1558bbf0fe2176c3f985af05160d4c35886b5121a25bc3668ae3153613642e887eb0fda03a42658b9108aa1d6c3f14bc5955e042a5dfc34f0d6a18fc15586b1121a1ae438d86b311d62ede0628111021600cc01c84a509e210e41fc8365176b2e9416a4b97966e13aa52bc84d0f9622ac45482ab069e1ac435a890d12de1b345718a9b114a229c2ed88ad0b5e13642e880e909962e4422a88810eb70e1c257c03f1539121e3ad84af090e1fe43eb880d1016295c3dc80c505560d3c35886b30d6a1ae448688eb0c7e1c6c5718111100e11943ff84a509e20e7c21c4487895e1d6c2438825104e1eec5de87d9018a2e5c1a784650d6a208431f862981ea042a243c4af0eb6121c3e987bf0f6e1f443148b938bc21f02314c2ab0f8e1dec3e1827d069a1ac435c890d0d4a1c6c3ae85db0faa129426c8a69119213c42758215082e05942678990890f1d6c3148b9310ce21dc45e87ab1132214c3f782ab018a177445f84a517760444085803300722edc3748ba505aa1a6c3538a690422121a5d2c1d117692e4e5d28b930bc2176c3ef84a5177e21ac5e1c46510c6275620e89d497272e943f887af10f222740628b9308ca22cc25280f51776042a4eac4d313a92e4e5d088890f5e21e444e803f018a12945c94bbf894a03143c9885910ba216c01f8b93956618d431b863b121a192c302814700ae2e4c3ae89068c5309f431488771132214c3f780c5069a1ac435a863f173304445db810a8c5309f45df84650c521f7458087ea8c5309f406283550d621acc35a86b90d4a23ac31f871b0222042c019803901ea213c155862917312efe13e8b970fba1dfc3f287e10fc60aac01f834d0d621ad435c890d0d4a25bc31f866f0e362b8c3ae8b95021e02e406480f1175a1d8e3b180f115f617cc209870b09e213bc24a841a975b0aac2d78a6905fa174410884850be119263218132895f1d6c2578bad177e19243fd8bc1901a17844054bbf904a209c5dec5e110292eb63e987c1174717843e8464997462eb44338877117a1eac44c88530fde03142ee88bf094a0a045dd810b022203a407a8bb71162192433587130e82051c27584cb08aa0e4445b81d50ada07cc119858a97770aac31a8637121a192c16a875d028e073c02b8906976708344824bad974a2eb43f88879113a21a406285df118212941408bb3177614645d888b89767044431d86050edd2eb62f0885910ba1f7c06284a517522eec28c854d17592ea65d48bb301ea218a5ddc02f177224345db84d897731ba4389843909e20dac20483bc976f00e401982ab121a0b543ae8bb5839e2bea5d9c2ab175204440748635121a2a6c5c88864976315b448bc54d122d2ebe0d884fe975b0a044328bab83622c625d1cba3110e1fbc5cfc0c5173d2ea6086869909b12e8e5d187df174f17843f84ba59086178442a4ba3818a2e845cf8888974303142f0885b173f12945cec63915652c2e31f8b0a97371644337874484e300fc33586c917260ea41d5836707f60dcc57d81d104e207e25ccc0c5094a10e41b284f107f200842434b93839e06840fb4ab987f624f41c744af895e1d6a528c1b115711e7614285908c5716bc2e844af972612bc3ec87dd0fde1edc3eb827d05560d34358890d15c62a6c3f5879d0fd912be1cc84af0fea1fe440087830ffa1ee4155834f018a1ac435986b5121a1a9432588eb13d618fc085811101e218ac5288487128e075c16a462b80ae12940a344af895e1eec3e987bf0f861dec3e387d104fa0aac1a686b10d722434352896f0e361d742ed84a511921f5427884eb0b5e29a426b84cf0b9e105c2958990895f031424e881305560d3c35886b5121a18fc5718a9b021620845578822893b031413e83550d6a18fc0858111007200cc00f86b311d61a0c358890d0c56127415681cf05a91276424884501da09f40628afb0be6074416a8597086612bc24e86d90362083c2a282348c57031413e83550d6a18fc08880390066042c35c871b0d6623ac358890d05561d745cc81cf034208443154b99818a1294278843907f20d9457d4b9397261f643db87d70fc609f401f834d0d6a19bc3b74b9397261fd43fc88010f061ff43ff87b9069e031435886b30d6a1a94475863f0216044401a803b090e0624373448781da031415585fb15f6083417c82fb090e164c2d88433095e1b7a5c9cb93172f) (ReplayFast.packedGroup 6 0xcc0fb427f84fe015c11d4781855617841b988610b5e2e8442d8ae915c62a6c26c88630f0221925d4c42108652e8615580cb15b700fc20881b506e20af456d83aa86e71784119c5db10d5025604a82ab0bc2176c430879310b2217440a886b050216bc0378ae915c62a6c26c82d510c6219407480ed039e2e4442d803f08220dcc5c286050dba18840fd82330b212e1620887190c761dd42788ab30b9e125425080c90ad2239a574c69f0d421a743448aa90e361dcc5ed85d10b9e216c26584d30ada218c5748864812b269c19885e110c217842ed885910ba21ac2d78ba1055616bc037885d10b21e4c3ef8ba915c62a6c26c886310ca03a45c8885b007e10441b9828d170a2acc059815902be04a402882fd0d4e02525c2c6350c761a9431082fd00a22e121b9c03f09b203c41b94bb58cf204425d4c5af05561a6c350869d17921a9c55487730c8a0bf42e88163090a2f42001c5af0d361a74353877305fa29a42e885cf090a14ac0014ba1974203145da84a5175200bc019803914ae243434e8bb90ee614642e7856d10c92f26350869d0e361dcc2e885cf09ae133c2b4861f0bee105c25084f080df07442b882d512be173a025c04b11521f444298beb0096214c1a482f511321f4445488bd10ee20f4037882517961ac435a863f17921fbc0628b9897932f2c35a863f0d62226443b833312662e62037c04b117a20f41a48bc88097012c03788ab0fa621545f5c0cb179f2fac492406f979e0a8c0378bef17d62fb449c881e97df1eec5d6cbcb0d66237c49c406f854601bc5d68beb17da1fa406182ba97db032c15d4beb91be1acc55b4bad80de08bc151813f0bb62e044568ab70b5e1ac448686a512de13643a38a6905fa17442e780ed01e207440e7852b090a19f6099867d04392e0615180cb0ec501be15187cb00de1edc06887638576127646f84878d660d3a037c2a3066a176c3ea85af05160d3435886b30d4a237c17e82bb02522e02025c48711561f4c42a883f0096209c037849d0fe101be3e982ab17961ac44868ae311661a943ae86b90e361ad4337863f12de09f444e88790f5e22ac09f8bad08ca222401f810f022203b4064806f0ec52eb65d687d297d3153455f4bad97961ac448686b90e361ad4366863f11562eb45ed8888975b0aac5718a9b117222cc28c839108b203a4087802f13ad01be5d6806f14ad012e02588aa97cf22e427a8732978b00fc1458ac8958b2b141d5404b85561f4c02587f1018a0d3c35886b5121a18fc5718a9b156622cc45c888908ca2f12025c32f0096167c3998a27838e0b22025c32f05561f4c44f8bd715c62a6c45988b905160d4c35a86b90c7e1b3438d8bdb111214641c88bc50166057c033804b13f50dce52b8ab901920dca33cc6890c75121e2438679144e2f3e42687bf0bb6215c14583530d621ad435c890d122a25bc31f86cd0e3629c45ed8851108e2f7453384cb16ae2ba623286d4944f2ba43de8bcf0bb61f542d78a270d3a1dcc2ed87d50b9e15b45f2c7cf09ea1c72513c28b0bb61f542d784d901d225dc5134be38d760d4a513c5db0faa174426584d3144d2ba6574859f05160d4c358890d05160d4c5f182ab15c61ad435c863f0d9a1c6c5ed8be508ca20e4509870697cb20c450986e497c720dc5f0ca130e1d2ba619a8ae917af24343588ab697a304cc05580ed02152ba62ed82ab15c62a6c5e888ad116a22ec14585c706a614ec35a86b70d7218fc33786cd0dba1c6c2c58bdb0b2215944458409072214645744bd185562b8c2d784d905aa2a4c07480f103a22f4455b437382220dcc5eac63b0d120e9a5e8c6b10d6e25bc36e85cf0ba2132c26785c707fe14ec145856908ae21cc2c88a7b172b10344c849138a561e26002867f043919e633c84868bfb1b3438d8bda890f121c2fe87891026213448987be92e3176c42b491384fa176c42b83530d621ad435c890d122a25bc31f86cd0e3629c45ed8851108e11945ee8b5714cd1e2609f82ab0f121eec5ca8bca8f130aac2fe87890666204441b8bcb0d621ad435c890d0c7e1b3438d8ae3107211945ed88308f130aac2ed8ab70d621ad435b86b9121a25bc31f86cd0e362b8c4898bd70f1220645ed8970922722b445a846517b6222a3c4c75d055616bc26c8a930b9e174407680f117a917f65e88913005200b43c4879104fa0aac1a686b1121a2b8c2fe4bdf833e0b225e8c13f0f761efc13e82ab069a2e56358890d12de176c3ea85af09b217445e8816509a6133c05789d18266274407e49138bb62f7c1558b95156e204441b86b10d6a1ae413e890d0c7e1b3438d8b01122613645ed8839107603a45c8883097bf204c426885704fa0d4c35886b50d72243448a896f0c7e1b3438d8a7110a22f6c4238bdd14ce132c36a8b5697bb2b8c16b8781109d2f6e01f841115660eac5ecc42f09e12e5619982ab156e1ac435a86b7121a25bc31f8ae315362e545eb88b511760e445e280b302b2259c536845497af0aac54d8ae30b5e136454982d50b9e174407480ed01e207445ea88211722208a5eac3ff0b5e04fc13e8bd1025212140ad813300a2191430f8039082e18825cacab70d6e1b74358890d06662e54414888b0b8e09f4208853b0b212e562d782ab0666136457180e917aa20845e8812917022e525eac45917a70e5427a86e297a3))) (q (q (ReplayFast.packedGroup 6 0x173a646c19f1859322e0ce82469913159c2864c87834217cc36dc0330db506860d081cf03e5321616a8ba505ad320e01981b703f5320607884d898ff152c29e84fb0dbe17ec21080b9086931f626585d098f70a04145881498f3069427f4c77831226b263ac13f01c531ce527837898e3067c0f943798b220de420b861a85670acc210865c98df0aac1814c6d83e600340fc4c6b85563102634c49509d5319e010801f021d31960cf82ce98c70c9c19987de98c30fe41ff858e98bf1aec55b4c5d87a60f4421c4c5b86620ccc3ec4c5995521ae41a74c578dbe17ec158894898ab0fe41fe84ee98a7103425084e898a317bc3324c4f86d20d9421a4c4d84ee0d32625c1650215312620f847d0865122620f8495099e1222622c4851889311e2d781650ba1311605785f098870ffc1fe85cc98830da44a44c3f80720a3420b861c987b16bc61dc4d70ba130e60d28b5312910de62c8858b081a0de261bc5af186b15c42e74c2d982e140c1bb86d68007000c3fc8805101a202c3dc87fd0f0620042f085db0ff6203c61686689867285c3734c318eea1b3c2864c2f8cbe1dca616c5af05560314252834f0d621acc35c890d0d4a25bc325871b05aa29a42e885cf028e2324278825d0a5602341f14bd181ea134c5e846698b5e0aac1a786b1121a1a944b784d905aa29a417e8acd0ba2173c07680f104ba063c242813303ba19a43224c2b8a961b62614c1bf0a05270e1b889c2984f255c0dd82be984b2e144acc959069d308e5cc858e984310444e44c1f904e071c3994c1d8ada173260dc4ef183316142e94c178a7a13fa60ac0e90215304e20f8495086530462b4853d0b1519ce38d8672981f020403b82a0981b25ec2c54c0b89ea272a604c02f0221301e0d6854d11f9301614583550d66237c4984ab18a061cac3948957124e0af42cb8ab08c2b1b0430a4c0390be0f32600c021003e04325ffc1b509fd2ff601f8b168ce319c40fd4bfb8d1e24925fcc49d12492fde19a85c697eb2aa438d8465172f2e5c0854bf38b2a0af25f8c6c505360e2c15e850d0d9e1a4a5f7c1ad12052fae4f586ca97b720d41e64a9f85162a7c1a94bd1883a042c5dfc44d0dea18d2391c1b10e4517f6208858f0e9a1d143a586090bf92eee4f6858a976f293c27f4b998e361d2a5c9c0c5094a10ca5c2c5af14792b6e0d88820959b16bc02c4a9f8d721c6c35a86cd0c7e2f6a4f3c1fb077300bc1dc836b0a0526de140854d0822279a499c49509421b7a3c0c5af069a256402c46198e3613c2301c19f136e15060d887ba87c32b341a843798ad21b5a196c4650a32168202cc56d0b9d012e5df87ba8007012c02c88ab0fa6000c42a42718bf21b141c6417781ea1a54554810a812b1b343a24055836a0dc4281401d864a0b2a001c8bd10d2177c02a89a7003a0c9400180c50fe10156460889d10f2015406582ab15c62a6c26c88b3117203a45c88adb1111015606582ab0b5e01bc34d86a111be2aa415e81a303662ba200ec8bd10d2269c1708933000721a415585df118216bc037889d10f21ebc001809515c62a6c26c82d5116622e407480ed039e2e44444841102ee25bc2e885cf099e15a400e80550aa60f8a0bbc635035e09c204ac281113a21e43d7869f0d421a7436e8aa90ee606bc2e885cf0ad20f8c2a9840d0b21000e43485df118216bc155889d10f21ebc0018ae31536136416a88b3117203a407681cf1722222401f837108220eac3448b8480070aac2d7806f0d42243434e8aa9176e1dcc0d785d109ae000a02cc04b00b2210c2f0885280bf10242c840598096025402c405d82de05dc24840598fa222643d588a910ee219c15585dd117e16bc03786190196017402f8a9f0fde1a3434a832d00b225bc55485410aa617440d783e280bb032c15585af00de22643d588770f022434352896f09b21d1c2e885cf01da073c267856900ba00e41468417035e2e4c31b863b11be188415e83e10026239a02ec4cf0e8e073c26c80f101da16bc1558a5707c608740d9805d06f2180a5c9c28d082e06bc31d86dd0b210876039861f0cfe191410e813306051e0606582b505561a3453182bc8c3322a43e888670bba22fc44c87ab10ee20f41938b9300be1fbc527805887c7133c26b8990835f00e4088405f8b5e0aac06284a5176e2eec5cc405985020aac2d7806f11321eac43b8619121a25bc26c82d50ba2173c07681cf099e15a400e80b30192041c0af8a570bf6014420b86df0c42128438c84f0803b1364076805514ae06bc00e4055850200e420b81110c76188402c805511cd007626c80f114ae188c01986df081a128402f8379003a0f8a30cc281055616bc03788990f5621dc3c080b3017203240af815900a204a430c869b0d4e0c0c10882150bf617cc5e8461989b2295c08384170c312f4634f869d0ee6174426784d70dbe17e420680390c411e0631a82ab0b5e01bc44c88770f0206bc0d08ae8979300fc0fd4b9390ce20f41938b930b8d2ede252806f0c6a1ba43898bb7119213ac278869d099e1dcc2e7856909ae105c4c84b93904a14ec433883d0bba22fc44c887705562e8405989cb1726243454d84f5116d2e8650b89ca972718d415585af00de1e040d281b715d1000e039861f0cfe19140014ae98222042c01c8afa8f031c8427f409580962e4c3c0809483ef) (ReplayFast.packedGroup 6 0x10c2344c6890822105c423847108ca11ac3df884f109a35dc3588d8b1b0e24f44ad877318320d4a49ec84708ca213c235884d08e21efc3c78849191a29ac1c680f31279361e53f87770dc22e326bbc411108e1194427846b109a11c43df84170f1e212437a896f191a29ac0798d7714fe0e326bec5ab1af935de36386230ae2174a344c4ef0e261c5c48686f512de1b346bb85650ada214434487910a2e0e1c646884707260e84230837110993236232846b109e2134564c41d08951a260e68a6705a917f653785db16ae11942308847109a0dc442488450f1e176c42b8a6f16ae11944238461109a178442184690f7e166c5648d870822133c26b8d890bfa1fe46c7868911ee1b741d5858f005e09bc13d8209191a186a6c7c4110f1e211442486b70e321dd46c584f1094236026c6c3a10a1a24543644d89909221143c78d870822135c2698d890d6e1c6427884a11b162ae41f183a10d9a1d1429e85889b1709ec1a94d898d121b741d0858f04f62ae26c3c41109ae134c2b685710ad22ae41f184a106da13c4696cd2d07412b26147803b06e22b22615c53d1855308e20b8c229b0b13ec2c84d8381d20492611c28f184613ba6c0c56d00b2174c2d583e29aff27b427e4d7d8b5a26426bdc36f09f92a7626983e315720dbc1d04a6f8bb6178442185a114de142428c851b0ff20a2c4bb828b108e215c54e8d749af324343588352953b15a414584110f1e21144248d790ba228f426b84cf17c61044369874d0b22152c61a86d9007a1b141c78a9c9af30a2c2e58be30e3e13ba6bac8470822215c2c785d30b9e1d042658b570b2a24346b9cb3b05ad29be2ed88570b4221442b68a6f0a3e1fe40ea850f0e6e1cc435187731536165402c4a6f8bb6215c428856d0bc2210c3c88847072a10446b98d7514de345c2658d778ba626842774d758ada1cdc39886a30ee601642e9859509960b5c074845494df213442384110ada1e3c4228849119e143c0e681d50ff20dc46ba80590ba616542c985ab0996115407482d70d361a7c48688eb0d121ac446c83ab094229bc1f14d758ee21ddc3ba89eb0da21b7428183ab0b1e067c017826f03fd35ce42b856d109e35c653f8389186135be05980dd105606d44814d6d896e10fa6b5c5ad0b992e5620b8b949297252c2814d6981ea359e5718597089935960dd8abe9ac70d3c35886f512de358622685931479357e2cb8c84937f06d44df892e9abb0d4c6adc90f0e9135664c383529aaf1acc46f88ec9aab10442c74d538a9a162a347c68f125f0a8c4974d51882216446a7c74313d62bda6a6c8eb08652b0656081fa9a9715b45298d49932e14326a0c1bb0a9a35024e4c411018a12944e44d47836a140a6a2c9270d41350e13e8baa9a8323ec1604d3f8e5613f269ec36b087534ee2ae83cc8a6314c42b14ab181962ac247ac8f50a0534e614589109a6f166c21d4b99894a10445cc4d35851600fc5528110926b07542b6893505b134ce4678afa99eb066c2d08201040a11ac04e804c92e30e2467a45fd851617f42b689709a63257c02c4953807e07ec4a9810e9a5f03d40874b9989e22e642c84d2d8d121c62695c28b179134a668e8354933b267421f4d2788da1102692c65f0ec9348e1a7890f0e8d34864a782ba9a3f0d442c88d1d8dba1ada68dc2850aa22a2a68cc90d05a9345e23084529a1b0b946864d158d860e2a689c1bf0579342e006800f1a15344607685ef0c1a34441a986b50d7218fc38d811109de024420880429a2309541478afa9a1f2b8c6688b8c9a1b072418b82c89a17289415e4d098716341e36286d8956306d455841d38a1e14340e98d06972f2aa438d8b969a0f24f41c54d0581b610fa681c6cf0d3d34061c1843a99ff00cc060811099fb16542e74baf8a8a2eba67dc423084a239a077c0f301de241267cc1b10502153458c4cf7855a0abc2f74cf583aa144439b87350d461b8454d8597089533ce2dc85a50b4e1b7a4c5c98b0b8133c619287dc99df104401f854906e213f45f583aa99db1734675c97b0b1133a647b87670b8132f62d1851910a215242dc875f0eca1d9c48a87250dba32f427f4ce794ea25f42c54ce583aa07e2671c63f0e2d33862a485c099bf071c3874cdd8dd6155c66dc8f70ece16ea66cc4d30b99335e2dd897d0b1133562a481b50b7624a415c4cb78a9232da61cc4a30b7a1d9439286ed0ebe0dc455a8af719aa10c42aa85430b2e10845a986df187206dc2fd49ab818a12c44d58a028dd7155c5d7410d8dd6043266ac41f093632ce65985bc99a715441408ae699a31b843504ccf92f6163a666c4a3135616e2665c6890ddd332620b8a28998f04ac0a249938b22162c20b840d13253316251896299870aac5c2895f15c5330625184110b720eac3668764997f071c4d74cbd8ada162c0f4850e997720c428c883a923f128c48f4cb985562a6c4af8acc94bf16a41458a5e996f16a465ac28b151512260978488935726ac3b24cb38eca1bb42184cb1884210d2503c5a9140d32be0b284ea884f109c4a44cad8562197261acc35132132ae3dd8a270e3932a61be8ca7836e140a652c91b194716a456e4ca185562a6a64fc0f1021d327619283230fb1326e1fc83fd09d132661b483650861325e1fc83ff0b1132566008c4f1321324e14287f4992300ec0884c8f8ad2)) (q (ReplayFast.packedGroup 6 0x21446ba8be397c61cda6bac37910aa37fc3fc8e0110860a2c3df8b19036a20ac1738d1f081207544fa884708e214441c38e0709fa0dac6ba83b5109a00bc25181f90b82246c3364e0797c61caa702c4970b81380654e8dff0ff227d4423837910aa168c700851910a215240ea856d0a1e1cbc701c91b0b7538063df82ed13ea27644234dff93ea211c3df8dfd8a3e37ee17789d89b5325bc02c4d9f945a01624fac7bf13ea1fe46cf8da90bbe0d3c4214beb89fa2fac1d04df986f236b442a4ddd8b4e2ccc6ee85bc9bef27fc2e04df58bbe210a6d4c2ef06f2215442b85a31b52368453a875f12de37d26d4c37910aa11a42378da91099367e3df86b31236367a6fac5cf0b42146c2b688509b3f0de442a8da10b82128c426846f1b3d37ce28d85a09be305fc06d812097171acc48d8b8a9bdf125c6f6c5a70b7937ae2538de98a9e17026f3c5bd0b760f7c24b86d89b4b0a2c3474d7b85aa07a415c4d6f8da20ea261cc8eb086129960da837114ca30e24fac7bf13ea213c234837910aa35bc3c78845109210442a48ae50b820a2c14682790ebe1d943b3884312de1c9436e85df0b12215c2b48d7b07c62cc21d2c3a503de141a4bec5a30b7225f45294d6f8946367c42649f59bce0de442a89f5109a15242088da50bbe210c1458d6f15ca16442498743087a27ac6464da5888a0de442a854910ae168c6d249f586f227d442a4de786f22154237884d13eb10744fa4de58b4632d62a48cb49bc734e42b6828b12f137862ef8b569bbf1b3c2884ddd92361bda6d1cda309d1376e26a84cd1321271e05989c69bb30b0415c8dd7818e0a6a6eac1b51595374e30d85f90bde0a6c05b82ba9ba327ac6e7c54917fd37361aa86b70dba15242c84b0b96160442572cae50b81372e2518b2893eb0dc41cc85490852128c4fa88d89653032c594876b0eca255c3768af09653032c52c85bd17da164c5944dc9836a07ca6e3c675162d007600e87dc9b8b0dac2214dc388d610fa6e0c51f13f936fe29f85a50b7536f62b8856913212e261608b89057536ee20e84a314b936e620e80cb16052a8e1a78aa3021d352e1bc88550a92146c28f8851108e10441c48d4a9b6f10445294db58a36145a665cccb075535366a687149b67152457349db88ca276a6d8c36d074136be1bc88550f22147c42383950a9236b44268453099617f438a89eb123613f42e0836b137936b62a4841115ee28a438d872899c31d946704dab87120ea26d4c84f083a128c42b8b570b4616f43af87650ed21bd43768b658e362d942184da78b7226042744da58822213c1bc88550b762b9c3af828b12de210c2ef8a3d10ad368e37c844a9b430de42a488549b3f124c255843f01b61f7256cc56d15b136761e1848b1a01366e059843e9b330b9c4ec4d9599d213fa6c9c49306f2215466c84a30956213c42687dd08c2037c21f4d918a9229d26bac19f059a02cc06e80df0f7e26b43ee818909f60de442a8845109212ac00d898b0b820a3c13d876b15f618240854d6192461702688c0dd059932361b584fc953b177c42b49e789ea26b22fec41109dd0de62f088430bfa167c1bc89e710560b9417387f90f7e2a7c5e2884d06d634d4059844093cf0de42fe89e70f7e0bbc3fc85e11086176c2cf828b0546215c20883990f1e2114424891106a61ac435a86b9121a25bc33786cd0e361d1c6ba84ef03a215a458b84d7007a2a724cac9950e9130c622c8d9308a5279e2f088430546279c3b14bd98abe171a4f3c5fd0b3e02cc06580c3109a287c3ee4379908e17f42cf859d0bb6215c2f088430f1e21144248c8d17b220ac17282e70ff21efc14583530d621acc35a86b7121a24544b788eb13d619bc36e8a711b2221446ca8bdd109a165453382ad13ce320c2e784d7099e31fc2b8837897b317844218847191a2f642fe859f0b3a211c151828b12220d4c42886b5072235825ecc5fd0b3e176c42b85e110861e3c42288490ff20bbc3df82a3186221340658bd90d621acc35a890d122a237c31f87470e92364415e811101d2062c0068455099634425ecc3531b160a3c5ec4c318bb6215c2fe82ef0b3e36541c3839110a215b4618839110a215b46c887370d46365e2e98b370e91365622c8d171b2705d40804d91870e0e444288d778ada14325ecc78f108a21246bb871f0e9a1de460d84cb09ae133c6c784f11b2215b42b4885107c60e442508bd89b23173c2c485ab07be0f8a6c7c585172a16ac2e74d778546211442489570c121a8c3a3874917ba21440ec8afb018e0af4006811099a31bd44ad87130ee6306a646c8470bfa176c2f08843109e2d5c64683871aee0a2c3fc82ef05ca1efc41580f50e9233442284d779aee211a6c4c95b1a5d35de42785db16ae32341c385db10ae17844218d2f12b6112c2c989770ba132362ed8857109e2d5c2fe859f0b3a17844218c8d05de0b9c3fc882b051634bc6b0c28b0cde1c940da89e69a5f1ad41a94c8d8f7e323414587f905ca20ac15180f515c6333e350869d0dc21dcc6b04c8d86aa1efc35a86b90c7e1c6c2778409077600bc6974987930e13ba5eccd17109929be14783548d130d4c68e858c87471044147803b06a61ad435c863f0d9a1c6c0888bd9074517f6537859b0bc2210c2ed88570bfa1a22629c57104f6333c2e94c1989420db4629893d92fe) (ReplayFast.packedGroup 6 0xa8c41582e5050a204c0e48af50fba36843abc4ab1ac10f5659083d506f221544fa88d30ff20d3c57186b3109e237c3ab82bb109a20ac23082e517ad2126358834e908b069c6e9478f88c210fa1eac9f507aa0422317c5a50a8e16ea06bc10913ea0de442a83510d621acc486891b01ae2134251875714b20f5608382d681af0de442a89f506a21ae438d86b50c7e1acc48d86b1121a0424422884908520f54230846b109e211c07a8035021603d46df84110bfa13c426684ab094e1b643178d5d15c60abc06b43d587aa0de442a83510d66246c46f86b1121a042446987f913ea1e3c42288490b420b944158dbf05460ae415d8017016e041c2a48a8b0b82169c25382d90db2062c2f943d591a61fe46d0851f1a3e1044423410991b2210c08489f506aa1ad431f8a9d06f2215446c884313ea234c3fc8109108a212422283d5109a11845c1851b1b5d2e0e424884506f221544fa810911b2210c46987f9088a0f54426846106aa1acc46f85a105ca20ac15182bb016610fc2498a2887ab0d5435c871b0d6a18fc359891b0946387c64f84f1131616f41ea85a30b4a169c2fb870d08352b7e48686f512de11342288cd90b2e0e1c2b282d9039a142c28b8850953b2e0c087495591a61fe41758dc10992211a46cca9d0f2227d408288d30ff20bac46c884d1546387442748d993ea0de442a84a30bbe215c2d188d9165220aa46cc9f506f2215400e8da102222b7c2dc410d88ca0132084c10913ea043441583791b962152393c72714e91d5e48d88eb09462e3a086c109021a213c46987f905ca276c6fc8846821b04244fa80f50eae210c46c882b003a043400e841d06f22c0c42a401d91a61fe4175801d13e9236607a82a3019625545f64109909a1e444fa810511a61fe408488d910862a8c2ef884f1c3a215a5dfc8d30ff216842ef8d4b10ad2a8e2308bbe91b304243ab884f08c22f5a3abc9f501ea2a8a084c8d30ff227d4172882b05460424230884f01ea043c4e38634821323643ab810897bb2564598475791a61fe41bc885505d6210c3c7884510920a3c13d8bdd18ee37bc3ab4bdd8ed6255c5ee4c778b7617046df85a7094e26425eec8d30ff20b9441582a313ea211442482b90576005c63b8afa821327d446987f905d6210c172882b0546236408480b3087e124c5ee8cb58c6e043a5eec2a306f221543c788451092237c48d89350b82169c58fc28f0eaf153c3ab48d991a61fe44fa80f111b20bac17288431056279e6ad834e91b323644f3884f08ca211c230884d13ea03c4087863f0e2e0de442a84a3158523664fa89e7109e03c446987f906f221545eb884d09462c7c087882b0c6e236c475884711b236841b8859319812f5e46987f913ea04143c88bbf9b82168428d83951c252c7e1518b1f13e9279e4f3859713ea03c426a8bbf021d279e4fa80f113ce18d408749e793ea271e4868ae2920b07440e7890491a7234c4f349618dea114249ac2bb138e16f200ec0b3018a0072469c8d3108627d41bc885503aa2f5c49a846b08ca2134427841d094603d44b0882b05c232d437486f517b932d62198b93016600725eecde10899258607a82a31b72351416c493591a6210c49a882b0bbe215c4b08bd706f221542d181d50ada32f428787310ee6364a4b0c8d310860b842d0493597ba0a8c469884306f221542ef88570b4615b40ea89350a1e03a439884570ee625825eec2a303aa27d41bc8855109e03d416c8dd10d352da60748b6897af27d40ea88470df6213c1bc885517ae1184677884c97af27d442381d50df6213c2848791072a041461846fb81ea0e2437d844f0b2e0b6468185108df7377c37d4a298a92262a469cbdd109a2f5c1c38e0f108e27d4145835114521ac423286f5109e10744694b979c420162514c28b17ba21345eb83871c1e211c65a89f506f22154422884909460d4435886b30d6a1ae448686f511d619bc38d8cc9145210245cb80c91abe234c218884f06d60e441de8851005e33925cbcbdd109a27d41bc885509460d4435986b911d62e5c5a8884e97bb383c4238cb5069227d40f3810506f2215423585a105e20a2c1a986b10d6624344f5891b1c4a037c3ee84ab14b22a6c5ee88509c4b38942204e278ba2317c3bc4e218eea1b3c5384bd793ea04145eb884f1c262134710885706f221542d18bd7109e383c423846508a6132c2e887770e36387a712c36b1c47152427e4e2197ae213c707884708ca0de442a828b06a61ae438d8e21109a2dd470f4e2193ea04142328d1708b2137c0804e1f894613aa5ebcbd713ea03d465a837910aa0b6c0e681d510a2145c2b28549051634a42c54e1d86f221542d185c913ea03d42228b571acf28f43bc87770d461b846b34e0f8516383a70dca3d021e386630487789c2f165c2274bd597aa043a70ac5d1134213aa709c4611861384657784ea9c1f27d401f890903aa279e4f38850921324240fc4e0d8ee227ac27e4e0b933e0b6a704c0b9019217ba04ac591012a0eaa65accb510a20a2c1bc88550a9214644238dff956e1adc36e84c89af716542dd4cb5851632d42ca8910996b0de465a8854981b01642b68549181935d615186bb12ae1a8c6bd834c93eb36846ff87f913ea211c3df8d751b3220ac0da88fb125d380606d843c9aeb38044218dff0ff20a2c4fa88470a32)))) (q (q (q (ReplayFast.packedGroup 6 0x20b47608dce82973b3c237814a9db70a2c3fb4ecf863a296c18e8ec7044e3b3c76bc197049d3b4e2d18a3c9d9f001c29d8ed31db205bc13180870532089c14a826f1db63b147678ed710c53b6e2308eba9d9f0d3435b86dd09923b3a76cc227063a0c3276bced71d9f3b3c3ff4ed7882216443a0874d121a1aec1a687c1105a3b561518ae29da73b1c113831d1da3065c1234ecf9062369442d4ec794823b1a766c16f010d3b2e42d886b1ae2219269dc55f1a753b261458b189d8f01a450e4ec5838e251204bc7ff100e025c4044ebb9482052c75d8a1c9d87016441d4ad384c62b4a760c2a31d462a6a569c2950689052e113831d133a2b4c21d814b06192b4e113831d07060fb40cb8ad29d7f0c7452d4ebd8a92141a75dc381097e10ea481c0c312053ae6234847107253ade1ff861b0bde0a2c6364eb5807a2c3a04bcd71101d01b60ac815d012e01b2759c8df1236296415d498f878a263a758c0cd0535290618e813b14812ea605c8ba89d5f15b45dd49b786e226da756c039021d2efe475891b177d375e46f891b05820ae46eb8e629d5712ac2698e149d5306cc0d185f29d4f2a7c4444ea594ce2a6a34cc10f0d320b6a04dc09b04053a8e351872a91d31bcc395843511d2140a750c4a501a210745954d8f87f2363a4dbc1b1136d3a3601d8e8c9a130d9c6844e9f894639ae2d18e6b0b79325e1b28c56986b310c61a4b7f992e2dfa2c2c3f90b09264e63089929ac7134c6b14cf5832e33d272fc3651cbd2a8e1758aa29b7b0ffc6de4b9587f22e526edc3fd1bb5241601189049abf0da46af40ef804203ba685c0d31a150f8e1fe83e293f719344fd4d0987fa34226fac5af1be917ae1b285ea99f70da467d4e9d83ce000a182c31506091d663c18758891316cc2444ddf85de377a55cc02515713a6e06f870e9d33036438e4e9791360f321cbc02d072d0e5601683949d2b107c21085fb0d8e1b7c1c58c889d0b0c947424e93851607ca748c7210a053a3e61c86ca9d1b104c1d48679021d3a2e20883a09d13152447d4d938b52364a614c1c70df9040e03b8045020604921bac37518513a1e45183cc8b0f20c46b888388b0b161c2c24e8585ca3a0e4f486fc9a1f134c6874c0b981622da740c307044e272a675cceb0ba50ebe22e83af08ad39fe10081c31395342626984cf1a1139f62a682750b1539ee2498a4e8ec310442d185490ec216e273cc029005a116273bc7310ee62b3273ac54d13ea27b45294393805a0e4a739c3210b8d39c6394871b0bf939be26985fc9ae315b46b84e6d945a2b32735ca2d147939a648d85c09cb70f141c14ce599ca396a733c41309e1399620984ee9cc736fc6f34e6188260eaa72fc36f06ea239a72ec4d3147a164c2254e5b809a081272cc5a30b9916fe1b885be9c870c647214e57883a12c40628aec99970dc42088ccb156939562a68e538822347a728c9e90e6527fe20880d68b7f27fc2df4d499a9216225a2c8eb12362d12727c19f1c91390e72185ba9c9b110421f836b092637da4cec99d0881035e25580d69c97067c1664e498a92336e66d8e1c932f265c2c54e479b8220da722c5770b9d35362528d4c981b168c6064e438b5200724e6c9cd059139064f684fe9c7f07143834e3d838a26e271dc31905951bc606284b10de210ca71cc1c50df938de18d801d12ef25dc5c24e358b5e2e141558c2e870b0fb41c24e3386e621a2718c8270bb620a2717c861050a207a716c865050a208a715c9270eca2efa393c5490e4e3872714c36304da2132712c8610bc222aa70ec54909fd383e61d861a9a9b35342754df9945607924b4c5490b4625a26fac0f51282257c51e496992d216e26f6c32f058d25a62b689690ebd378614287ba9bbf147c02482088b0b2e542c2865a9b8b187c3228991026616c417e4daf81b611b421e4da1818e00d40884d9385562a6c54285bc9ab7013c0924d4b8e4a13fa6a2c69511ca249c3b28b8e9a0712c45a84ce5840202741024cc181a2030c3e54b238b462c8a65ec0291505327e3f383cc927b24f42744c7d8a3a0e4428b4c778b2631f42484bd7859e0b3419182f4977f2bf42dc4945865e25125c1c1b5055202dc15e4b578932133c27546578db2195c2d58948965310442744af58b8e14ec27e4ae5991a10ea56fc0b31b892a760ff8a8b839a1d1a4fac54d13e5127e24f8dec92fb06ec2ab8d7b057117ae2f586bf06fd255612b82550a1d234e0d581bf053617bc05d82ba90a706ac2f9484f836a141a426c181109911de1c88476909b05e40434847811e02442c84791803a214a1bcc09109dd04e609c8490821327ac37540d78ec2170200ec8d30ff227d4084801d05d60b94421882b0546279c0838762803b0de406b85c911a61fe400e851b1b42147c2cd8851108e179446987f913ea04141bc88550f222efc208884f12fa2a8c251884c803b0de442a854900390f5623085a0803b234c3fc8109005e00741378209033e0de442a80d70b4616ec3b589570ebe27d4082879107aa2a8c4268a871bf220ac42388d988ca236a1eac37910aa035c2d185c913ea213c5ab80f515bd00761bc885501ae168c2dd87690e361d9c36e876b0d76042446987f913ea0d344218955109a3314251884f165220ac00e89db199a211c1cf8ae481af215c6fa80d711a61fe41bc885507aa) (ReplayFast.packedGroup 6 0x246c1e3c4ab0b810f065d588970d5e0f1c1e483c119a6212c2d48cdd103a0cbc64f84ab1b25334e18b8cf910392eae3578cd3103a0cc444f85491755334e2a68bab93e2217c14581e719a51abe357881d13e2217c14581e70a9a2eac44b8cd3810a1464729887e97c710742698d4c8d5f334c44f85db114627c442f828b0d5e225c0ea856d17c6143a357c1e7010a16743574cd393e2217c14581938a920f1c1e483c1069a1acc4f5891b0b8213f424984ab09460dac64f8193111d27c62ef88a30bc2227c2d181e719ce225c042851910fe1044669881d064627c2673c5df1146178444f85a319ce20741918e4f05a5339e2b682810aa2339a6abc41107c134561a886b1121a1bd46b449f193e20b4a659c37119652c2606c8b08946f0ccc51b4cf59a3a163a15ec4d314ce0af4679c42f0a05318618d82ca978f09f454746af944e1aba5ddc19f1a21250e06f8942847b08f40aa4b4f83aa0b6a041c40301061014080845c95a706c40f94a3b818e0b024f8c1c70d5d078e2ca8a9a810b02145a784f503c516fe25185be909b0784357464d809219322bec1bb11f9158e0e286ae87eb0c6c0a542d385c20b22119c2af05a504de0da88f917fd039616e89e8813713d4426809b01ca178442f40e58bc208cc2f088650ada15f4416885910ba1e4c053881509ee2b4c1e789f507e61c84143827512de360204dc84d09ea28ec190857d0136171c26180e50b920d240418085106a0d143318a5b1039026e04d8321010a020c1e483c10b920d241a28a5b0ac5026e04d80e589ee2b4a04dc0a7064215f426185c70a760fd41f683e90336065c0ce8307061a04dc04d843b0b3e166c2378cf481370d245dd80070a3e2784072815f030e27c404d4bbb86922eec2b68bc7050a38bc40c8af70e4a1d146db4bc78b161d0c4f58bc707e6207c57b8818978f20dc57b88309777208c41d8e2d114e22140dd8abf13cb10444f24b71850a0fca5b7c2a30ec52b4e19083cd027606741864a3b909a29040538a3a9483176c4514a3b909a15f42ed88410cc620a250ec9f5037623e21f9c54d07e521362be883f113e029c413866393ea1cac4ab89368afb0c640a543f3977627d21c2c3d513fa0e4a182cabf0e4a1d1414ac4110b1109b6251898a8327037c21e859f0595052e17289e8814f13d4023409d9d5e13fa023ca1d078a09040a5831d000e089c763809d052a2dbc59a824d048e0fcc29d83e9033e071c2be8193066e0604053815f01660394023838504da20ec420856d09fe168c5e1872084db2be43468693121a23dc5ac8507114e0dc44424193844e0c747638007052a091c0e38193143a09341f483f3029638a41368305109a029c0af811901c90e1640788050fee168c27f82a30e421cac392894912ae1d942dc842b11fd027650e831d000e089c7638ebf148227c404e81c31476093c09b8bc6813b001c75f831d1d8e090450e809d148227c40a588050ff60c74520826f079e089c11781890a92065c12783f102be02cc56989010ffa20044f5891b09fe13f400d81c10cc60e12569cd57069929061138ed0813b079c50e83cf0482052c18e8007044e3b1c0c4809d038e091c127826f181e14ec58e8307016603645698a47011229043e0886110ba216443281d5163206dc2518bbf0d361cbc69982da9483290470384fe94832904453890109462efa520c1b703aa0d3435886b30d6a1adc48689eb123619bc36e8a9b05b613f40fc8c610b220abc010839f06ca17ac2fd8385894633ca04ec241000e089c7638a411d4e354414581b5013a3034420409d863a001c1138ec7148235441208ea7036a07540a58837143a067c12783e907e20e1429d8247060e27c4523815f013a02cc072883d094634544188471076a0e1c2888bbf0e5d243e55b890f16b1290618e82271d8e0904520824d0a763aec7604a41863a001c763824114b609bc76489f11d822adc35988df12360ae41608b7114b128765208a1c9d9320ec2a48b189d7b165416a4ea7863a067c1238295036a20b26a8c1b51075345641b854905163542579c1b706fa3af2169c0ed05a507d612e825703e9290e3b885ce91d3032c25185b90ed61d944ab86ed15e5090618e82271d8e3b4418e80071482089c763814b1d9a34ec45e853b052a09044748a42978f0fc40ad48e984de22ac18e8ee5107e2c7405980d90fa613d445c81d510d23a9c68a826f03f200e476481b710f222740c488e90d3e1a843678aa909ea22e4699810a91d300e4017883f03ce21a41378879113a357c16d8afb01ea094c45982a1014a0d2c35886bb122a23a4699836b178e22e268ac26f1d9206dc1cc88790f5e19ac486891509ea22e40ea8a9b0a220b6c67b80f51a293b2658c8ec89dcb06d427a899f11713b8e48a896f1aee30741c38b749dc3253c57c4edf921a25bc3a48ed9966e17425e3c465178d3b5e06587d0933f2a3c4cf8b589d9b089c763831d1dad290e4068a4314753b2627a88b896e302cc249815e829713d418e814b14b528ee0038b35053228ea131cb710499052e763831d044e3b44131831d000e089c763814b1d8a0a540cb824f0a763b7c76442639d8e0c740038b350532098c7668ed89dbf298c4054edd8a9222f2764c867116e3b244054ebb959e2ada0a5c14b08d63aea760cec110c93b3e1458d1e9d83)) (q (ReplayFast.packedGroup 6 0x35c43f14f1b924e1dda783c4d31e3610747838f3b08221c542774f5f904235c440c4f5d89e610fc714c4b71c5120ae4158b8510713d6e4118047808e2d3279acf351075231e1e988c713213d665e588209eaf0c6c1644f5589a611325fbc4c117ed351e1b58d469ea70f6c2f54f51899e31a27a7c0d11e9b12941a78af10d653d2e2b6872c9e9315247344f47838607fc1498299010d3d166b88f1a9c8b071438745738b9e39142b983e29e87172c2874a438ae619745214f418fde11bc3f44f3f97f21e42578c8df11d62bc279ec8b108de229249cc27d1271112e2f784d70c350da61b3836910e6134c2254f3b8fb61fa402a87e29e7312ec0ac4f37894a03445a84f3589ea2702799c5a9129109c61388ac989a62b22138c3fb04e13cc63da8857167e20a2797cf27103d3cb64b786f506ce39744394b41804200945a087a287830f0415c4f2b8fd62e143ee4f29894a23ac55d8ab5017a033c0d285f29e0b12dc7824f27814e1c3a792c96f17092dae272845c956b0dc44f588eb16d62ad2791c8ab1d57168c7554f2189a62e144ae8a6a9e3f13d40e54f1d9d3e222278dc8831e1e1f8a78cc807100a1f5c787c4d31e1d3b3643588630ff6218442d8e9f10d20cd47664f17900e1ffc402880d066a0c843fa801d03762e143b889eb17d135fe41b8831107e3b6c2088371127a124c2e3853b1afe164261cc37118712d9620e87710eee23ac3708b64957f218420e84d310b610440da8371127a124c2e3853b1ce22afa78ac569126524e61a686b10d6625bc46f8a6712713c4e4108f11814e1c1a532c7a3112221cc4418a6511493c3e20e8f0697df09f45f749bb835a23cc4dd8bca9e1b16bc15282fd0d4a2122785c1c513953c264f489ca9e0f03446a6405593d60152782c4bd09e60f32781c2410e0d3c0655c83a88aa7154c030823a9dff1e4477dcefb10493bf626d85d89df71f243f74ef9830605ec0434ef79d7e1fba4f0c88f0b8d017e0cf84fd1bbe0dac137805f13c13bd617789da9de7048409380ff008a021a778c6dd1dd9045e08b89d69c03130470046bd93b61f12308c6bd0c213bbe02489d69ddb0a2c6aa4eeb8a36147c1ca4ce5833e3392774c08f07c53b9e24984ab087e036c3f74b5b839a0e1c5ad4ee590ca3b4627a89ae9d9f1fec712885b1d9b26dc40a4ec984821c72763c55f0986171a30ac61506fd3b062ae8e969d7f12ec2618e969d770e041e64eb189aa17f2757c36b0a762faa753c4a315d93a26445851f101d3a1e73d84f09cff22b42ed88aa9c9f09644c841378a9204da714c4bd1805353e0598d4e930f261c1a74e19837606d43fa4d3b91ca34ea6c3c39116e9353e249878e9a771d9456e4d1b814e1b9a422c1b9108933d60da8e89125d234605386fc80f701ec46840a780f6029a023c07b008d333e03d8d3a848301ec12043cd80f60f32523c07b148d0cde03d8336810f01ec0434b3f80f6029c0044a4180f6029c4d749ed8aba3a1a451c8bb09ea1bf244fc2791571226e1b5843c912f39fc412489382162cdc2fe488f896e12f474b487f89ea1c3a437c54919ad027e04f80a5040d217e1c88c309007146c28c87fe8a5f14bc15c47c980f6029c4e5464d916e13cc74b4407915e1e3c453440591521fbc26088bc87a713ac1e984ee880722cc3c788aa816313d422f8b3f141501ee44d88030806101c03d80b1112d100628d82ef1305020e2698cce80f7020c03d8803080610046b8887f0a3e10143e4864d111e11ac1dd802f01ea043c70c8a7e8c9b01ec0418d7110fe10143e484d31b0d1016401851f08e21932041c403080a224c041884d88d2114a425c9ed0b1120d66a785888107020c449481d99ea0d4a3f3c9eb13e91e6e4b78a7e8cc30c7c2e345bf851e09ec29e854b07c501ee03d8a41113d158e2d782fc86bb105c2784209801a251a0e0c5fb0d8d064e4b3845c80f701ec44d410d883a32ca042c5490b7d01ee401808510be100c203807b106a043444b8db5039a15242ef88a314ea1d7c4868746821b021442f80a90bbe228a054c5490b4602a203dc07b0ac6200a03dc803010a217c175862d109601ec28d8897032604344514193810a177c42f410d8b521524054cd9f14e901ee042885f0a92177c4518a750ebe25bc042885f10060bac2ef88a30b4218b442585a900f60b24166835d041228f408d810d1125021644d81c10b52212c042881d050a02a42a4834d03260f2418c87e68383021468d881c816321346da4085900602a444d8d0d109616a415585490b761d7c35282fb05fa1d94392822f056a0214437879b1c3a13f44a4801b031a02c4002c0050cc20702401c0851005381e17282cc809b01340ff4d938b521524698c9230b750fde1c4844a815320d41a786b10d66243446f891b11e223b400b8dbf10de1e6c1fb87490e8e02a40c585f31bce169c6f586d8810b021444d4cd3920a0b62487c13f02790f0675882c0810b0f0441a8085113e17846d2885e810b079c4878897010a14642a4887f0822334c767885e99cf02cc57c4cd38bbe228c1e08835193f0a8c64f490f878220d4487885f0bbe228c2d18d3116b1243e1e0890f1069327e2d18cd49757164c60e4b07851635642fe49f1854a3352357cb07057d0f064f8885f05161abc5d588970782227c2ed831b11461e0442543c98d66) (ReplayFast.packedGroup 6 0x256e79a89398ada38842e9481b81b20e3208bc5e7006e045c151881b12b625c449c4b178e8e2b245ad85d292e30fec1ff8891159225742e9495b92e21e8a49ccf11036a0e741b28f2d1d21206e49c88170f0e206c410839d883a0a8c1458d591a5e19bc472869d12b6372458b8af9119a07440e78d0b06f22de208bc39d19be2c1c0538f750dc62d341968519022e282a1cec9391c322c1c40c839d104632f665e8a0a99bf2d642b6869d0ee6174a653c05506e2104436587430756163c1d0803d0ae215b455c4c3981b2306617382ca949703641738a4a971703641738e3a96cb10845954b538daa216a575cb530cb92afe67e82d49443071c510462189a625d2018c0310c412a4654888bc955f29444124a658d62243459d84d8946f16bc4ddced909b124864b7890d0722116c07489208a1f139c1a9828903da3c021cec1d516b21a6c34f869d13d61b3c3b98bff0a061444287839d0a4e0ddc684499f87222abc490c2d716ea299a43fc87f114d024604884f0873b15b42e94037806e11bc433803708de202c01b846f08c611b444388b103eb134c58340979426002201bc037012e1fec43087df10ce11a4238886310b6267c41682e709a612943c9885910ba3e0c5b2892110d22e1451e85d30dd21bcc37688430dea19d438b831b159229ac2748e65059232bc205839d033e07d46be499f90c21fec79b80d11dc124867c18869083a134c2528b65170a210c79b8433105a02cc1c6c2e718c1025e01b8097100a1f5c252880b08d211c478c88070ffe1fdc269841d1f060b9c70a880d04bf16bc6a6801d0166318204bc037012e11a4238825f071a248479188a49243129406788b309a6119e4ba8c5f0e3d0e367a087f10fd63e0c3f1425f88e211a412f838d073721c444688a51102134c1a786b10d661ae448686f512de27ac38d88cd1cba299c73284ef1efe0e6c653438d894a0d3c35c871b12ea134c561888285e70344476425f88e211a47a087eb0fc6134c20e837104be0a2c20889b71a5e24f462d8e7b15d5097e3f58f070fb5025e01b8097115222f43f784a5019f248c5b04097806e226443b88a90fde129404b88b109a610744ba8e150e261c7c2ca890d0dea1aec6a688cd06a6033c1448f7e812f00dc3f7809708ce221c45484a50f5621dc44c82f30d621acc35c89eb0e362d5c4ba84f11cce135c2058f2915ee17e436c85270a5209dc0e8825e85e70d4c13e8825174204743ad41c18042008c16d4097915220f47a787ee806f00dc23785e6806f179c75c847108d20bcc01b8805100e1ffc7c1880d012e070451b87f683831ffc40288071f0620341b8841109a6107478b893d0926171c29d8ceb0aca166c28b81cd09fa3a8c3a340378bce11c423482f3006e2184431885b09a607047c08868857b30e438a41c18bce11c4179803708d2070451b882c8383218c7668abe806f11c423480370382036415e892111563b4c1c6877892430af478e82bd1f060b2c1978920857b229445985a309460b2c19785bd1042337c3b541c183820af47c58836857b0af44188f83107d0af620e84d305463a7c4b88879113a222402a869b0dee19b43b88747119a28f41458c19162e074401e8d7c838320e453288b2806f3ae42388469146e070441b8871111a229444082a3051634bc0da866f0d3a256c0fd88cd007a00dc7bf41c183820c8419a801d1f1220e44dd8820838316d45c584d3083a35fc20e82a312e20af443681b5051634bc4cf866f11ca256c58b8dc915f22b2468581cf017e07024b8c02101062a4a15ec4d312e23bc420e84d31aa201541b8828b082234bc3b8893d11ca1c9415e4ef18b363df25c5c83911063bc4457859b17153bc65ac856d1de21a7a79ccd1b0fe933ce6798af899bf1aec5e5438d8d762f2c40f832f19be0b1a0e0c1c107190e9e7338caf15720e9c0f6835298db05a41a2450787be141a318c13b1e7115de48a890d03aa2a6c5468b4f11aa0ab415781650aee03f4318863318da17ba179c59f05e53e2e4558d750ef23b4a7c4c3211f0f309400e4f85864200727c1c4d31f03128c5b28ed29efb015434d87710e8e2d742e949219242209a5c5c8391106015434d87430e8e073428b85651dd90bce179886688e7171c434444b902a32fc16742f390163df4222847308960bcc08e89b117161f243c88e35883a38d25c5cb8b1e3e0b3a7bfc2d505ae03e44824f7d85e604744d188a9110e2e2c7be892186e209f40d8892106993df641282cf1ef7071c4e54b8b86320ccc1978791117a20942d78b8b17953de650b87069eef0df42814f75814e1b92752c3711031112e45b88670896202c2698c6590922a36486896f1d49112e45b844b1346221a225c11d05e6202c546832f089606c44124a8d98ca112e44c88770f5622a41b885030e421cac486891512de19d454d88d5151a0ab41578a670aee00dc01e844a98db187c1448c6c98e307541a986b50cde31c41674f739b8226727a9c4ff0b06143200cc2c10572140c27f82a7055200647a94f718a16163a46ec56d0822153441a4123824601247b2412381ba048c166802911b93dbe0c281249edb3bac2d04bab975611325b8c56d16e13dae01381229ed3161c41d4f679ebe208a47ec59511f93d9606e899c9ec70c7c4084f61869e1ac4359896f11be299c15c4f3b8fda))) (q (q (ReplayFast.packedGroup 6 0x7344774631864218c23acc56d07e5144e0be8102875b06ec08fc54d050a27945f441178cba0dd45b6403180621792029ca59153500de49488ec8063045c02980310ff600dc08f8863075a20b406e8513130a14644ce451394ca21921d6c031006e045c3fd8ed110ca2d6434d88df13d6339c6a3844084e3134c594411f80621fec01b811700a6144c416811f016626bc27a8865075a266a08fc0310ff600dc08b80530a2620b40f18f5d10c9014e433803180621792027c8790b463102018c031022e09c401b804f100e014c3fb838d1f0d014e26987830ffa200451f87d7069e348c35886b30d7224344b788df0e361d2451e85d301f203ec2d585ad04ba23c4476818b002e17cc3ac86d90952103c276404f8a26013c3fb4031823e09c408b80371b4a00c400e8053184a20e406e8f7880a7014c6128839104222bc4c2827d1796146435b88830dba153426440538556075454d81a3121a134c3588f5880630e3441c878b105e20cc2698a3f069e1f6c35886b70d7224344b7871b14ce28f42e982d505ae16ac2d685710516073c07c80fb172a13b42548dbd0db217cc0298030871b03741c6413d860e04f4186411f84e2045c08f851381ba0b9c4b9878e823f00dc08f834f0d623cd41d6c90d151a2cdc5a7411f806e045c138804f869e1ac4359890d11be1d2447680e90166116422b878f0882122c272807702d6047c1d6804e84e309c428988bd116225664ac8ed284e309c44054577832e1b9a138c513022e09c401b88bd107a168c7738a911662132c06e87ab10ee2264222810516c226743af876b124219d42bb88b695030abc48245139016045c01b82710a25292e782843e8a2720f406e843f111e144c44fc4f3116d144e06e8513104a03745d0479580f20d12289c27d0e7231c41cec31b0f2109c640582b5069e1acc46f8a6311e1045e08b85e483c7078c66f41178bce16d408b88610f2a1fec01b889f04e220b41738a4b09a6218c1ce88430a2621941968ecf142626ba289c4cb03aa15b45758acd12821dd407486cf08aa0e1c2894a4b894a292a532ce2114fd292e17387950b420e7442185af0ba21ddc3ba871b0d9e2ca442d851914e221924cdc68d15f1227e2f381170fbe09c44168c63187109c601b811704e21fec26584d310c6078c44f8b5310c9227e43087fb03c6104426984d700aa0dc465386cb07420a3444f493981061d22287c90d0dea25bc58b4271822e1fec3ca8cdf1506219208bc5e7006e045c40282711e9e1fdc2f282e7100a12943c187fd0a1e132c26784d709a6201c2d08939003a266c4018809159a1dd43678d77070e114a4cdc5af0556104456187130e3e1c5c352896f0d761b3453480590b9e30dc1a8852b051e30d455c8db092730e7400386e68a1f2014173825f894a38542c9825e84e3179408b87d70bce00dc13889390a1d256e1b88e8f074124e626584d316423424403481b9b7a35f42e742718bce045c3eb82710a1f292c3fb4271822e09c43eb43a78ba617442d68dbc84e3045c2f383a7100a202423388030a1e128424a82710d42243434e871b0d621dcc347cc1b06a509c63ff88090f061ff43a480e91722201c07d82710d621ae44b7871b0ba613bc20b8dbc84e30d4c6c58cd1051e09c2287ce1509d616bc389871f003a24344b786bb0e8e174c46181cd0aca1fd44ad851688cf17f422dcb270e3d0e9e2b689590ba5045e2f38037022e17941d3845b069e1adc36e8da5106e0b9c2d081e30516229c28c8881082216442a68be1103d116e1d384d3099612947a781e308b6129414583530d721c6c561828b06a61ae438d86b70dba1ac44b7890d05ce1684287851910da119a287c87508cf30440e084d7099e23242788417172a30d40e88ebc88b720ec41c8edb06a61ac435c89210e362b0c41843a788ce0d3c35886b9151a1c6c453828b0d1e20dc17385a10a3217f4440439d8636266a09ec16f0279074e2b6828b09a6135c1a9881d0d62104420b891503a5045e2f38037022e1fa41ce85e509a61fac1d387db05ce078c3f6832d0fc626dc5e687d883c72bac0f18b96874f132c26987eb0a1e1fb41d38a80873b045c2f38037073a116c3ed467d838e1bfa22dc2e712721fb42d08519160e1f8a1cec7e90fc21f943bf845b073a1faa22dc9390fda2c1c65e87e2874f134c26b837100aa1acc34d86cb0e2a1d243a381d1074d045e08b85e4834716bc4f1895f0ba1045e2f38037022e068c00e85af18be1de42e88b85099622945328ab68347045c2f3881b106e0a8c5d68f2e822f179c01b8117034619f4269845b149620e222dc01d051635e465c84d901d2292c2658455070e20ec22d828b106210441b88ac7074119f60d181170bce206c33e8aeb1e6919f640d867d1e692bae34e87730d3e1b3c0ea8f4300b119f62848a9b14e2165439887731d85068e08b84d309ae133c2f381050546342c00e85af1aea1de42e781a309b2166421089d11e19068e2d782a3175a1a6c48688df0d4e1ac449288f105fa0bec62680bf034614ac33e450f836a0a8c0ea8b590d361a7c46f89eb0d9e2be47a18aea874f143c1d34d0b85462eb42698f13006e0a2c2658d791a132cec3a4495b814e1b8a08bc5e7022e256c00e4b798a3236625adc333066a20424adc5af1c4d045e2f381171036256a4b8c0a71381) (ReplayFast.packedGroup 6 0xe741f2c2e302450e7615e809f085200c42318f3d107a0b8c612839d1e110f0641e82bd813e00c42f3846f05de10047b6817d04820eb415e834f1a461ac435986b9004624344b788df0e361d241e084d3147a03e42d585ad1ec223b40c580cd12de25cc79683d311cd0f061a786b112de25cc35b86dd0d66237c0118873115e220c0ed856d0822174c2c784d7051e045a15ec4011e760af21d6c46f147d0af62378a3f0fd50906177807988de012428f8b0507760e0403c417d9eda276c68b845902ea13941e184b71a01045e30d85f911a60f02052c6471265027e04f85e4814726d4784883c813f027c43080310bce0bbc05180a51be6229c7b6817d106e0c6c198811682fb15b4430834f0d6224344b787490ba629fc07484cb08aa229208bc01d1c5e1e02052c88d10e21e7c2348471114a220426980a5106e0ccc18d83310fd2007440f85af05562e1471b87790eee0a0c13986ad0e3629a417e82150256231a052c4d3111a21c43cf82a3127203ec0528321066a007440f8b850ef21aec356834d14d208c44cd40a3813e21842f3803105de2a4441b80a31be6229c2b6834f0d6224344b787490ba629fc07484cb114a3db422a40a390c22a4441b888d10e21e7c2348471114a2204269893901f6028c052c7e9069e348c35886b912de1c6c51e85d31cca16ac12e88c6814711a445288611f0e16d404d870e813f179c01882ef014621643c980a502fa027c6f9882d10ca0c6c1988c63108620542d782ab00b21de43bb86ad0e3629a417e820d042a04ac0978b95094a13c2052c0a30bce00c417789cd105a05f404fc0a30062179c1778df3022e218c1cb8ecb0092147c58283bb07ca01e620c8079014a37e404f4117814600c42f382ef1be621942b6879310b2276c42d8411106a39d429e854b102a045c3ef84a501a22af466586e90dde1bb448a86dd0e2e233c2c78ee91651045e01882ef1be621944ed885b05461e4c42c885d18e2210c4d785af031201643b889eb0566045a0bec0a30bce11a423888631da23b2a051c2410062179c17780a31e9e05f46f982bd075a097c18d833109a6007441088af050a1e021d6c8390a2620ea15ec2ef1e9e12944ed850f072a2dd412f417d9e9e1294177846908e20af412f833109a6208454688828147090401885e705de27046f983ad072e028c0be87eb0fb6316c1428e3682fb0bbc199832114d620e400e80490a3e2c1479083bb01d20f9420c817d0249028e0828bcd1f0a028a1d6c0310bce0bbc12089c11be6276c51c83ad0fc61f6c3f688dd18b50eb619983ad107528e651c8321063e198c3ec4a39888a041457a49c1820a11a42388eb9138229ac199831b18b61f8c51c8f2a94d71f6c4188b5b064220ac51cc7750dba1e762a684110f3927065e6801d06420c7c3f58be90fb11a7641c89db106109062f3803105de09040a586e314721bfc12f84cb09a6213438342418bce00c41778241094a3d3c15e8df31076143c41c851394fe2684310450f93b620c456183710e261c544b788eb16863b0a15ec4a508d211c441c8831083a0af431042418062179c177850f1be6090441d87db075a0e5c41c8f6909a629fc024851f160a1ddc1dd86e107ca1064535817d1b050eb6177856d106620bc3c589db1062104441a83710a9a14f42a5881118e200744e085af05562b340c487710eee27ac159865d0da2140c20f83ab0dbe00342fd42418062179c1778df3020a1a7405182411899028e1cb82ef0fd61fb449c8f4501d2012428f8b05024a0eec05183e50831090601885e705de37cc1cb82410092147c58283bb07ca144c20c424184820e4c5f483ad110509061c985b5175a1a8438d8b6509a62a2c1208be0975b0e4c2da8747039a2d9454582410dca134c5d687130bf92eb626986f512de2b242e983890aca2eb25b2c5b501361c1a34ec5e7020a111434e8af596ca007234ec0310bce0bbc2d08eeb0a36276c57a877f0fca1f843f187ed082215b441a853b0a96171c249845901d21d2434f86a10d3a1b3c38d8773119e399c6c04af585de1684775851b13b6116407487490d36237c638893715e931c617785a11dd6116401485b50482002257ac69d0ee62434752882300b2164c57a450f88d211c42878839083a134c418841106e224f424985c70a7639c427e450f820a143c626c01d179b38d45b2c9d11091143e75c847108d22d942698be9179a1f8c7a287ed0822146c287871309dd2fa65f4868d126d2fa6269890d0dea25bc3a38ac90ba607342b2850b1b6a0eb44424bcd89a63ae423885b5151609045e6871317c317f43724bcd8b6a09042698eb9121a1bd44b787471592174c0e685650a162eb66da8b4c9517107440c8ea515ea24345458bac95eb1ba4390843109262bd25d6c4d30dea25bc56485d3071215946da882296cb11a43f5846916ca20845d0c1bb172f12744784b6d8d6a0d3a5b2c5b51e052d4e1718f08958f16bc424896f147a27422b9c96f105e1e2c2ca8a670ae6132c490883a93a316bc151890d0d4a25bc3a482fd187a1744057848513a12896069837d144a2b1a59bc4d709d52c5e1a984f104ae363a4a7c0d306fa2b1c4a7843895d70a8c05f8b64958f034c6894a9185c627a43874a8d850a355a532cf0b058d279605f8cb0933723cc3b68b8492e70ffc1fe85d291df)) (q (ReplayFast.packedGroup 6 0x28fc3dc4901866624043194a3f8062034c3de825f094a1edc51f8a879d3229ae6f184f50f9d28fe01880d30f7a179c12f84a50f6e0ccc24a84a1092629ac3e2828b1bc61f3c51f85c7059614ec5434a6b85161dec3e18411160e0d4c40e84d70d6a36f4337803d03f51af63dc8de310be1f3a244cde30f9d097e06985e700621ef43bd87c30f8e122405986bd0f720b9448087b704be133c26b84d30f9a276c3e28ac30e261c7c38a896f0d7623ac1a98d8b08720a3c1b6881a92030ccc0a58e988d7b12242f3803112021f14059828b0d7a1f342328de30f9e28fc61846bd883a34bc37684328913034c2f380310f7a12243dc82e518c2007431983310f76309408f86bd0f9918ce17282ca89131dec3e18a6b06660cc418d86330f6e1eec00e86b10d661ae4244854d0b5e25bc341871b119209fc07e4a6b94d60b3a480c28b156a2402535ca6b142e1c72543c59d0b3e275c0178ac094d7079c6f18f1f0f9d28fe1c383910f9a36245644633866237841a640d381a6218431980310f82372c4344a398abe300a34bc5690db118ce01880d314d61f0443080cb150e18cc2508495036a1fec34b8843054a2e1c3468695121a25bc5548a388d2f1fec51f863381962bc438a87710c661a5c3794a3f894a28fc3ef4a8f81fa010c2d585ed0c1528fe2da8a3e95170dc442d4a8781a6219a535c0d314d62182052c1330a560292535c2a315161fec01887c10196219c54386950e361a344b789270c6612943ef84a118262aa448685b514d628e65c2886316be28e2545c0310f82032c54386950e361a344b789270c6612943ef84a10926304c34988f715521e4c42c81af01fa16bc4218321176d29ae4218a3f813626ba51cc79310b216bc56685cf01fa21942b28c7d022200ec42d463398261e4c42c84330b2617442e784d70ae215a45ca84f081fb173c07e85d081a700c406986330f9628e445544278536109a51cc5a3111a21c43cf834f17ba1ac435984cf12de237c48d85cf14ea2d8429383df0db2376436c81ab037e274639f829b016e1d8a2bac5750db1273601981108c67034c0188b810fa6033e25180ce81a7034c01886330f961fa44e0c0c316dd25e60e98c648c6704fc06980310f96179c319801d180a19a249cc0f5127118ce31980d31e4d256e35c871b0d6225bc1e9895b09d5234e0f386688c67034c5d0881e8c6306ec48144c391ca1ad4461422b8aba08ac12440d39702034a21bc37708710e9e26589648583128420684f0854f36f440d83a704f6139c34441699b160d4c40d84d7183503f626b8dbc81a700c40b487bf01a633045fc40d3858206ac06982a71249034e3bd87c30f8e034c05f85f50be618cc5938779170a30f461b80fd0bf20a3c6ae42c191e60a9e318868c82d300c43bd87c30f8e05a43db8cc1094a0d3c35886b312de192c46f88eb028e0b0415d80130b2a165c15382a914ce173c21b85fb099e15a41ee86de82d300c446980311e9e1edc0b48321098518c679289d082d300c47a7816909872b1c3df4169806205a43db8cc11e9905a63dd88c30d66237c142877b0f861f1c0b48af105760b0415382a912f206e42fd8f1482d31eec0dd80d305ee1dec3e1834f1ec21ac435986b9099e25bc34188df11d61c6c15c85950b2e0a9c14d85cf0cf605a42e3853b050a15a42b88221046905a63e187c70926130c25d84f108620f341e885250db1057609d863102ba019c11f818702d20c2a4dac49d05811a3e31a863f12de1ad438b868e8a5b2aa42964961962e173a4adc8d1096a1c142fb85ab0ba2173c26b85750c3d234e2da8ec891a316b426785d08a0f0f64283403180621792463c46f087d1e0661482c88a1f03646f6434b89f617020f0cf310fe502b64688828808302b44a44031806221ac020884103c20b9c1a588ad08de037456b839d8b8a10fa1a5c34b101e090419983310fe620a414284a506a21ae438d8ac313be222a1a5c39d06660cc418d87f31052215c252827d0e720d2c45d86b90e362b0c5bc888a873b0b9c61c87f3183202cc37e8a13059220a40cf827d06aa1acc35a88eb0cde2aec547888b16f222ea120c2e31d050106018886b114221ec3d9810503c20904237839d03ce0bbc200817d130622ec45a8e890712104433188290a1e1fcc289827b051e1e040df88c70bf2045c3078695008235ba463c34f01f613544b086b08f0323c447a868d0d260dbc48686f511ee23345998c171321144e20883550d661ad435b88df0d9a1b744788d851d15143e7008eaf17ed090601881e110d60a8c43d87b3020a22b4120839d03ce0bbc2d08df31d1222ec208837111ea06fc35681ab0a1e104414785128d5b02fc69089e48a2717bc3068041158a0d3a287c34d0d621ad435b890d0d9a1b743a38f7107410e764078da510d50906456886b054611a423888b511163a843f98411174220a419a88a306e210741c4895b1cf62faa101c1d51d25078601888be8247070c0f08202813f1c8427e40318bca048c04f80310a1e218c1ce846f05de10047b682411d95143e04f803108c60e74177817c873b048c433406b8aba0c7c1158aa104920a6403541238246179215ec68d0ebe24d2091c09f00620af41ce846f05de10047b6817d0482048c7b444558b5e0d3c61286b11b5222ba1e0cf3b0fd50e761e0809f0062) (q (ReplayFast.packedGroup 6 0xd141a8440b8b5e0d3c358896f0b9e1ae438d8f51187a1a9448683a3113a21e43d784f11cce102c1a280b90556278c12e8dc491c30e8c3f848d986323942038c5c9069210a40384699838e1b9a144c289069d19162698d0f171a190e4ae8a668b971c4c38f890d12de1aec30483510b3209da038c0710bc915d6640895f18790a2635886b50aea18fc2cc4277851209dc0f84599819227322bac96f121a32140f88595055e0ab42e785f30ae90ece053871c84bf25c43ed408f966e2582038c3b304be01c404785278746104e199877f0fc21f9462d831b003a16bc1a786b10d722434352896f0e3630f42e78f51055613644f180ed14d20bf412e818f042a04cc32186450c8e17cc30f893301920242047c3b300e2097c19983a30fdd01c62f3825f0766023c03883a3818a1294083c34f01220d12038c071003a0d3c35c871b1ea21ad431f8c670b5e1ac44b785cf170a30f44b986a5121a0aac26c89e314d20bf412e8215020e03b409981110c8a191c30f8091154a00ec1d18932820f0d3c35886a5055629a410a890d13c6063c2d7896f0b9e097417e86b90e363d4435a863f18ce2e1461e8973019202e40998b5f0c86191427881070be6187c20983a38ffa21cc46c886c80e301c414283530d6e1b741d1836d0926171c29d8a7a881f201c3ff8b9110110e8e059823c868b1ae438d834480e30e8c34c8c6105ca0a141a986b10d6a1adc35c896f0c7e1b7438d897302163d44078823d00e20db455284930ffa31ca11ec6b50c7e042c07886b90e360b047a886b112de25cc35988eb0d320d1424985c70a76313c15341f192e6321457885951c1d041e13e83530d721c6c7a886b50cde18fc35989eb0d6225bc35d8699020e00e475681f109e2399c07480f503aa103c5a1823c820f166434c80c904fa0d4c35886b30d6a24344b788eb0cde25cc083861b19322bc21d1cc6105ca0a141a986b10d6a1ae44b7871b12e63d441608af5092610ac2e3853b0b3e149c20b868909de15a42b684cb09a6172c47087fd1012201c36b89210d861ffc1c783a291c319bc31f80391d5a07c4168865e8a4f2bd41a986b90e360b047a886b50c7e319c358896f12e6243429387fd01fa0a9c2ca80f105ad149e1a986b90e360b047a886b50c7e319c358896f12e619bc48680c9153e378c470859514ce28f426584d70a4d2bd61a986b90e360b047a886b50c7e319c358896f12e619bc486836d166e13ac56184cb09a6149c3fe88070ffe03f440d84650b2a248416a81db1011149e4b78973121a041c6f1881b10e621b457a8874811f179c12f83b3011e2c2c2934aa5835e0a245524b5f892a128406480b9085631ac62b4b0b8926171c29d828f082e347a57ac4651241149e12f83b30bce023c24a84a10a4e2bd42d7834f0d621acc35a896f11d618fc4b98c3d0b9e30dc2b48c9495eb124c00e85c70a76129458583530d621ad44b7863f18ce042c57a80e912e612542508a9f17a203c46f182a7168721d44398b9110d92c2e00e84a505162bd657a83e08a4f097c1d985e7011e149c1a986b10d661ad4486896f13d618fc6338973092a128424985c70a762c2c16b80f1158a0a9a585c595158a03f2470cae305ae3214074887310da282c43a4527816618cc21584950942149c2d7828b0f061ff41558c2f01f9149e31984a5003a0a2c1f0cf390fad023e1b6808e81231ad435c863f0e360244088436d851e105c1f0400f86ca003c1458dbd06da010a047c08f003a0d3c35886b30d6a1ae44b788eb0c7e1c6c63381958b5e385426782c1193203f2047c1950a4e2384049808f16152ca626b8b371c2a1c5458bc8eb15f92bd60a58d0d137123860ca845b0a4e0d3c1a2c4f11ea21ac435986b512de23ac31f83448d33008400f80230d31166626b8b3701e23854389859511c1149e05982cb05ca0a2c61987f4832b0d4c35886b30d6a1ae4486896f11d618fc337871b166e13c420b8194847b02e4064897303e2073c16885f30db216ac2e785990a4e10b4282419589e23d446338973068a02cc064823d05960b3c64c830705ca06543738af1020e186a1a2cc6708722bf462e836501f908f67a889730166031416582cf05ca326411e82c1103508f60598253068a31b40b7830d020e1fd411e87d6820f07440f8810705b52bc667b8c84959f34643744ac99e12202a562c3650a092a8678582ce8767097c06983b315422b14563c7f7158e1f6c22d8620958f04fc19086690039188625280c51ea225d43108b3709e20b0456184cb1072105c41884650a3e15cc31a8c0917712b160698aa112f2124c2e3853b159e0d3a560c96f121a11944cf497988b63d4459b84eb09e20b0456184cb09a6105c418883908ca21242b9c833105e1e2c486896f0ae6248440d82d503b620ea0b4c353051e05a2204c831003a20ac2d784651d86361c2e841d381a6074a1d9caa104be034c1d981e71db620cc3c58351153e1ac435a88310dea25bc3378979107632ec20481f3039a145c2b2881d09ce174a204c38707222b2441c43b381a6097c55081d383ce3b6c419882f0f160d4454f86b10d661ae4418896f11d61c6c7a884f109d61024206841709a6074c07e8839107632ec2c9846507220ecc2184aa181a620f24b6c31b12d928fe74c87b684bf00c406987bd0bce097c25287b71202) (ReplayFast.packedGroup 6 0x12c3dc80eb1be607d43e9896d0f7e05f422a41f581d6012c3dc8df301521f3a075c04b0f7211843e680eb0fa625b461287be81d711843e68ed31d561dc43db891b01be03ac319404b9bca1f4c24487cf051607d42d085190f8a10441a986b70dba16442a6804a83eb118423587cd03ea1f12244c50909112586230846b0f9a35c43e2495f8b4633724aec025004614422aac55509f914e655b8c9306a913e629c819d09f1253619985c6920324344b78cfd15c5023e04782c691c3165416b48d992de24342b881d1157d05864b7890d02c6058453382d68147202c05187d090370c8418f87d88ff3107474a46bd8b56290a356c5491a951aae4b9881a8d4f070453e4699892e3772035c3c500d505f6230817c80f70cd403d468985ca2362154c2a90d5919f60038f468c930cd4763422b863e08aa322c3171441039619380e48c430b7c58443ef87de0e0a305c04503fd180e18d8f628bcf02fc2e5c2a9057515d674088248ae7031408545419896312464a45279c1a0162217c4fd01e210bc085410785c6041a287cd1b0fad143658682ce89770b2433e87d8886b06ec410442b818a2a9a209c2ef05ca1ef2207c90d12de0b6c2e781cd0aca36d2204cb691aed0f861518bec874701644b58ad8868b06dc28242a78a9e262a14ac251049e08941504289808e1fb213bc91d1299074e1978632832b01140934169850a354a0aec3770861041e0e4850e81fb0d9c28640eb865e28243dd40cf893616f205cc7f906321f5a047c08f014b072471e408f8d321fd2038cf7b1049003e0ce8248801b0d242e4842901a6029441e83490b9200c421480d3014a1ef4419882f0f16033c41f807101d62b1c007834f050a1ac435a86b70d7225bc31f86dd0e363d44160808f0926293c05c8111001a03f420b803b06f2163441884d30ada20e4560883a81fb03f415385ab09ae17b42fe860b008502e61a485c9006210a406980a50f7a032405c8071001e0d3c35886b90e36023c35b86dd050a20cc417878b02ba105c2c68569020d05761a485c9006210a406980a50f7a032405c8071001e0d3c35886b90e36023c1608f5112de20cc417878b01fa16ac083c933035217ea047c2c11ea20db413b84ea801f02942e483490852034c01887bd01d601c4419882f0f16023c083801d0b5e003c24a84a102ba1ac435a896f0c7e102464880fc82bb16bc419882f0f160d4c6c5828f01fa1de43ba86090d461b74088800d190226446de89470a7a0a52007cb29001d041e04780a50b920d2421480d3102201c401887bd019e20fc0758ac703a61f6c419882f0f163b1c0838493092a12842e3853b0aba2f6c09d834f0d621acc35a86b712de23ac31f86dd18ee044421a800d06e229ec547408f814a17241a4842901a6204403880310f7a03ac0e98833105e1e2c05980b90192057400e85af011e1254250842b000a32b435987150ee205a2047c36d011e1ac435986b912de23ac38d8194811f16bc70a84cf09ae0db405c8d8b0c36190470481330562063418186ab0d4e1c6c3b8808e82bb02942e483490852034c03880310f7a033c41f80eb158e074c3ed8ec70512124c2e3855d02ba2f6a144c5c9069210a406980a512f109de59b8ac30996134c418883908ca15ca0e9c7f7106620bc3c580c5094a18845948715162e003a075c3490b9200c421480d300e20294067883f0f7a09dc3ed80eb03622d6a075c0a50b920d2421480d3019e20fc01887bd00e2079c419882f0f163b6c1a886b10d6a1adc0e9896f0c7e1b742498495094216642e3853b034a304453d8933054e17ec05c80eb154d09de06284a5069e2a941a2423d8b56323a052c0a504130d240f7c5c90bcd029606780a505ca12ec0f7880d04120ccc1d187d6841307bc25d8209003a0e8c3344209814a12ec17281ef0c8a033c4068071033e0b3c05983a307c20a14553835301d21ad411e863f0122105c08884930076171c207853b0ada1a22007c36d068a362c300860b06a6385426782090e261c7c38a896f0c1223ac2e78111001e10e2104c36d068a362c56182c102d21de43048209022107be25d80cf03de0d3c35a86b90c7e1c6c63385991ea209dc00e83a3082509de18d88e083df07bc25d8071033e0b3c0598aa5047a0d3a0f7c0cf097621e43d785cb1ea22274038819f059e02cc55281ef09420a220f7caa503de0d1408883510c6a18dc486896f11d609dc00d84388977029417280cf00e20d242e480310fa61ee42a083490b9200c405282e50f7201c40cf85270f6e2a1c167407b82a212ec03d8ccf0452093a293c0a505ca01c40cf82cf016612941a485c9006230845f187c50f9a119435e40a580e2067c05282c8881726842fe40a5819e257400e86030692172401886490a4e0e8c2d78879113a203432282ab0aea22cc4ed8889069e102c3588495121a1a944b784d914d20bf42e780ed014919263e987b912021edc1a78c25094a1ae43e6871b13b62b0c3e2460392ba007406786030746257c1a786b50d7218fc38d8c670b323d44209c413069e1ac44b78c3d0d6a19bc352890d0b5e21e43f88277065e0aac26c882705fa03b4643864892bf2f7c038454186621502301c3490b9200c406787d30c0601c24aec0cf00e2067c1a485c900623d5c16487d311c30c6447049218e3631520f7caa503de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4435b86dd0d6a19bc35888d912de243435c87a310e60a2c1a48c8303e2022401c8c3f14f61a9c56580510a7620840cf824f04a2098415043a386a2273c11a429b802e0e8c232861d05360a2c1a886b1121a25bc4cf43a3802218740068a3711490c8600b8011020a0d242d683a308ca103c46d800d0b8a10543c78e1301660e1c1c884351e7e0c84070443590763d2c424440f802e16b41d18435069211940068415081e1e442d7834f0d621acc4b788df159a11542e884cb08a60e44498880888ab02c441d440f8022005c18f83210162115420787f50c621f5a22ac6031076230c68e856d02d110d600b83a308ca16b418d87910b5e0d3c358890d12de26ea14dc00d05350e8e2d680110746141c244826b172e0cd421a43a3801a005c1d185ad06360b943c88c25114a11ac6f98454874716b400883a30a0e174c321c489100d174e00885d3180a1e422e9c31f0642122432143a3802e174c23585ad00220c6c1988791184a27344108739115e14644fe85c50745103e18f83211c32103a321c82113a21faa2e9c475002216b418d868f0f2116fe35886b3121a246c52c8ae2881f0a2c481881b16e21fb21d9c0b311d90e9e39d8ab687470b0c21f439b87361f6c18e881087370c6418b87d8802f005c10443398b5e04ac26b8a6705f9020e0418ae30c8635a2077cf0b1285005e0088105081e0e6c1d1840f002e16b400880ef0f22079c1d38339027e19a21d3c831105626845214339927209ae41c89c10fd503be1c983a70766146c07784d30bfa0ce438940ef8b92224443987a31072104407787eb09820c842e3853b04d610446da81cd0e8e1a6c34f86a1121a27ac36e871b0d6213f42c48a7b0bfa362c1b7856907c50e9e1d383b3906224e444143a7874e24e47b443a7912221cc3d18839115e1044331856d01de208440d87eb0c9213042e3853b0aba33ac1d383cc8747103c00b85ad0b920b940be85ad002e00441d987910746330c44143a385ca0e8c28488d3082216bc612834f112221cc3d189870d621ae440e84cf12de1c6c1c785cf11921b1434b43a38b5e16fc509870707462d322dfcf6707eb15341428e5287670b941fa8f571c7e0ecc372440f881e11d61a4800d0829103e00b801108ea174c33887910b5e00343cf888d10e210442df88a7081e0e1c40ec2ab082216bc1a786b10d6a261c48686a512de1b3426789e309b229a42e783a101da063c2b48e5e881f16bc1a786b1130e2bbc20745bf882215b402c87770eea1c6c36e85fd1b6e16fc2c7467186923434006881f1c5e395223ac01705ca004408285d308ea37cc00688a51ae2229a14dcde3114d03be061889b164e261c3b181bf0e3e1de426785950536232434b85ce802f03bc00b800d100a11843ff8411069e261c35a86b909961b3438d845315860e1c2498d3d07411876006880481df004400b810501de0e6e2308e79124103be2e9803f001a0a2c3cf887106a210445e286b715962c1c40e836f09f61b7426b84cf14f636f200bc5ad00220e6c3c8801701de1ffc4188883036a266a20ac5c901a620da205c1b50ce224c2077c01701dd0ece20884d3130d005e00b87ff11060a2c4bb4017802e201c269840b1709005e347803f002e0ecc0cf828b15950ece06f8333059d05062cf843e802f00fc2d7828b15960d4c58d86b10d6a1ae44b7863f0cde1c6c4b9811103f2005c1d98ba501ea105430e87eb028213c24e6c80712b70d3c07a86b1121a1362347c00d198622922e9c00d11010e6e1cd8a09085216d407787ff106221f4436879711060a2c0da84d306a2240c565803912b503be4e688010ffa1fdc40384d308221a3c2fe8c531b421c4c38f87150dea25bc35d89eb147a174c1a98a6f0b26160c27f844d035603ba4e6c28b06a61ae438d89cd148739bc41c4a0994121ffc4418a37851628862698d149413282440380f509a6020c6b486f98df217f2504c03f05162c1c69a8acb09a602cc0cf8b1d15b50e6e006839b100927460618bee8c630a1431849cd851600fc6ea445d88ba25e64b38490928b25143f745478ab6151c36f449b8936107c52e46a783621a9a4b6c5a3107203d42698d668cab03d448686f50ca925ae6ec8ea9016e2e224acc0b3133924865e98e12920324844ac8873120206ac0df85a310e61e8c1a78bdd0d66133c48d8a751cc636fc4e849218b46310c49087769203168c3d18dd7090d226e06189b48d7b25bc4868a368d4f09f456546559c2e2b8a2d6c3490b921792283c839091303d46b1444786322b521d9c87301ea386a19cc0f5121a24045ae82da857b029c74d424b87de0e0c1f6824a802300442444157831e096419c40eb87de055a025c0b311350046075804b0f7a0ecc15e87d300221f3c00687cb149602cc5b74011801a1f2c3e387c30ef625ac3e684d3054615b453f87790ee21dd44ab86a313d61b3c3a48d77119e03ec2238c230d7a197435385ad1afa06fc6898011172a152c283837b0ca925ae70983870ada35dc39b87310d461dcc6cb49619dd630c215ec7bd076600343e582a30b4625643e68edf05790ece00687cb12c22f921cfc3b30f7d012e025839f091303ac3e8439f85ce0b943dc8a6b0e3907d62a681b10d661ad435b89eb0cde1b7428081fb073e1642025c04b01d717241a48030809700342e487cb0fa2) (ReplayFast.packedGroup 6 0x18bc0d381b9016e17cc2fd8de70b4e151c47384a713150f6e00988a907b603bc405450d950a2b72268c84511e1122647881b91ba50f8615183e088ef06ec724442f86320b941648ad51c890f862ab857c864306fc42942c1831613fa157c4db08ad010e55a8714802708240098043101e2a7c445834f0d6a18fc2cc866f0d62245437a890d117e21ec45087b3020a0abc2e988bb116a119442f40438412004c1a786b311be22fc0f383211182010c3f9842b07c22102021c34f0d721c6c16086b50c7e1acc475864b0d620824009887b114203142528435028e25d40888c4b06da2b0c57e84850016010c4a3860d0c261b5c0328545041e15ac32d442b85ca0ccc74143bd86920ee62da85e483af3bac22c40af923a170200ac6b10d66243448d82d70b2a2b72009c1d7002a004c06280af08ed075e00a842f0772005400980c5077a122423285db1416075c074828b0855122625284890ffe21f41b6834f0d621acc35a890d11d618fc5c985991abd1226252834c8773004c06283b9015e005423bc5db08bb22cc21bcc590c510ee61dc8015085f004c06280af0bb616b21dcc015085e176c1dc43e989960fa2217c3bd002a004c2ed80c5015e075c44e887905160754252836d06a210ac48489110d6200cc15689151a650ef600a82e513b60ef21f4c989069d0ef600a80130bb60d3c556832111110ee619088b8842f18dc47581fd818a340a0ebc80d015f12c41a781fd162e1aca00ac015002502460c682fa802b21dc44c87ab018a08241a786b10d661ad435c864b11d618fc38d8573022225d446484a50c52024421a80af02ca051c5618439090a106c00a870b0e121c3430785f319ee1b5c30f8043042e075c0d2865284ef016c13541fd84ee0d3a009c01303fa176c15a834f0d66237c1dc43b7894210da0fec01303fa176c41e43af89b611720fec01303fa176c3f741fd80260d2408285db069e1acc4f581fd10160bd43ad8aae83fb004c2ed834f0d721c6c35b86dd0d6a18fc35989eb11d61ac437a890d0f5621dc199810503ce2b2430e88870a82171c29d81fd076e3bec41287910c9215740e482ab1d2e2b8c23d8603116212444b383af149a22dc64082d511de264a1dbc53b085224543d5887711320414117842f116e147429883e907da0ef423b83b6885f0a14160842f091205a45d484eb0ace13420fec02f03fa1432217c495085e264a2a0c2c1122a243443b889909263afc1b68ba909d614943218efb0f220aac44f826b119e03242a046438a4a24543d588771132227c268c54d09fe233c0de81a90be6239c26885f88c3b2b0c2498a4f15ed180e26584db1ad222c2009c013064216b65c0883e87730f8441e41eb8f3a2222009c32110f222743d780130b5a0a2c54f834f11121ac435986b5121a1bd448a89eb0c7e19bc2cc82af117214642e988b308ca0e4422c80e905b62c6c0f583b88ba703d457188cd05b63ab454042af8516075454d8b4f11aa242415782ad01e215bc01c8eb68b5b0c8400987f110f22274104880d0d120b9442a82ab069e1ac435986b50d7224344f5863f0d9a1c6c57182c11166276c4448411158612542d6850906e22bdc1d0853d1a0e0e3a2d6c5fd05562b8c43c889d0f5e22e464082d5083607640ed870908ea3824088455b82121aca22dc54915290d3622d8ac286430d3419045079af62b8a190c34f0d721c6c62a83208027141c00945378eca1c943754507917a1fbc18c832f104a0f6e54c8790802722f4009834d923e0d3c2ca8afe802722f400985a9123d08e612c82da80271e4411c801311790c8610483da80271eb444c88770f56291c0448efb050a15441a686b10d662434341891b019e0c846df85bb0dbe165430b82d705aa004c0788e4e87b7128c48f834f0b2a169c35886b30d7224341ed871b05ae1c3470f80f1083508e674088c504121ac435986b9121a246c38d88bd113221dc4128239019e18bc36b87090946387c52c841b195e0b5a282ce391ead12b62d8894888eb17f401d847480230b3c00882ca8913105c7438a7a88eb1c4420d42678a6e099c2bf44558b661972229c41f086510d62528144882b3acc3594239895a1052009c239046a004c03144158ab61702207c1bd0a090f6e48d80cf11d616f42e08b45193216941ed85f6864312b46f440cf8b4e033a158cc430b462272108c2b1042229a20e2c1c5059d0a6e27b83cc852b20ec1c8883884130034104426b85aa0b5c0ed81d915f509860d88bc683e327043f7401781c235b2008c1c905e9003600b800d002204140f8846504c216b47098391070e236c21a834f16de1ac405980c3122a287c6bb87ec84c307c4006801708ca236c23a400d802e003413081f108d6236c008808304d620e415184c11b361d8a041c0f501050986008801703e2003423588db04c222cc49c883e84c324044b6408389a6020a006c00d114a122400841f1802e0044082829b04c2384c1c3839103e220243fe8783100235dc7a587310d621d043b98a6f1b163604206854b14a507c6008829b002e11ac13081051c260e441c38321051607c41a887910d7a1ac20f8c34905160d4435886b50d6e1ae4486896f1e9619bc36e88750f4e320c46c81f1011200e461f8a7b0d4e2b2c028853b1046067c14a42a1832e2d32130c3210022190c1458a210516)) (q (ReplayFast.packedGroup 6 0x1194545448991d6246c5c742d5956e1ac4359890d1236296416a43cb85ce0b2461c813d0796242a243c53b15c90e7e3dd839f0f6d09a62608e7281ab09a41ab81fe8083010406a4475818a18a2233c209115a004c3ea445d959e10c2207c12d0bd5101617d825b0b9d0fa672488fb17e50d0e230843a86830a04569430f89a61c7c2fe885a855f255c13b428384122ef44124043894a010c56141f188de3dca0dcc0291ed505960d887fa82af05943a4410185462a4a008c0110bb60056055880d002a14c2035c12f0956170416a854f0a7e055a00ac0ab101a0044035801502021fdc0dc880701ea2654061850e837315240dc8486820302ac406801100d60054080880701ea069e2a4828282031e1408284611a360c5c004822714b604f41a18101055d02ae0f8830f06821e4405581a7116502ae4f3802101ea224443980aa868307c41a0830f16de030c0d387ea879315247264341861e07c400a80a7034e1c1a187c1f1002201ac15184610ec602cc3c7849313ce03a41f4845684ab136c4bc82ae843323b44728ce083e301ac008801504aa07c43c8830f080a02cc10c430f820a0ab46c9883e855b11841e441f1802201ac00a8d0d107e07c44b887db107212ac2df834e83e3041422e81f084ab0044035840f061e14c40088015020a34341a083430f1620cc417878d010e022422e883901ea2a9c08586350c6e18ec48686f50caa246c36e8ae31196233416d8595055a133412a85f9163e199c2dc81dd09ce142c2c4445d868611842eb810108ad103e41f82e51b82222422e846707aa132c7758d16861f0c3c298440592b620e21e4c2e5074725841ea430f802201ac00a8d0d03e210dc41c41f19a1a11840f8878f08820fac4b8898f098e136c77e848d1a2e0c3c28a82250afd07c6686810512e20382035c06b0166004c455880510e21e7c4468011002a04141d18cc10fd207c40098f268747004c41b821985ca27120f8c0ab0f2107ae255861880d7004c45580150022004c4028b6f0026172441b82e51a1a1e442d48013055601ac452850d15c501ae15585a9002621c43cf888d088a276c440841108ce0d3c35886b50d721a9431f871b05fa0bec0888c4b09e228c420d84a708ea1c2410c86d6802300541d18011107a01ac0d388b080d720f400988a90b6a04140358791069e1ad43668bf90166030c3f78405066a07aa035c7c903e100461d1801506920414198806b016600420f5c5c7087e110c240845f06d60ebc44383871d1501ae00a801311520e8c40581c906620d3c35886b30d6a1ae448686a50c9618fc38d806b0f220aac57188b103d612242d98c8105aa0b5c074840f116222643d585c9055e0f2422f81290222221c17c825908e9122617e82fb0252082c1e484810b8e093c2498051028d12062af8ec0881f0cc44e58ccf09ee27821e4c4db162107ae0f5880a80d70cc40e48105128601ac31489cb111e22c427a8227061a04f44b382af075e117c1ca43a3869217a2168c5a91a762492055c2a50b520d3c35886b30d4a237c48d82fb05fa24944798a010b76063429480ab0902031c39f4277818623b20f5c1eb115108e64918b2483d707244a240c1940224a449240158182005440685db1015005600a80c10fae1fd42a883c90a7103060f585db03d6005441287ef018218c441e40c191861adc36e86b50c7e1acc34186b10dea2434142889904ee22c407a86291602233458d80b301821e4418d82cf033e15343ce83a30476015c11c894684ef230c35b86dd0d6627ac00988a90a9a1e74443845f04ee02cc646844084ef09dc46186b50c7e042a13bc0131152230c35b86dd0f3a221c22f854d0d66192c3588915121a0a1443b88990f5603a4078845914160e1c45b89930a2229ec24c82d104ee051a0f5c015081e12242a0882703d618c441f41eb91861adc36e801311560b946e081ea8a8312ac0578541138220422a0c4ab015e004c40f82e51b822064283c54913fd02be2a880af1185122600987e90fe21f843bf87e50fb2134446187db0d6e0b9436e8dc10f3a1f8a207c015104a1fbc45e84038aae0a141edc4ab13150a0e1a786b10d66243448d88e10b7509ce2d48e488383155c0e040ef8db2169c6f34015802a176c00a880b104a03bc5d0883c81df004c45488c3050a1adc36e80ef0f222c04458864f08be1e7444341c189fe23ec392876512f900561ed80130806005440f882710220a8c1a789e70d6603a407a88df1236208423081b908ae24d42db83e88373237c48d88ed1a9e170200ac3db080600545d0883e834f03d44f34015869e1ac4359890d11be246c0d38015126e20e42ab8506802b1acc46f893708c239e4359891b0c5e1ac448681c113d620cc41785570b82124c2538497002a10ec00486df01da0dac0c4840f0bf5069e1a786b1121a070435988df0026223443888370e9223c40dc80f1034e0a0c13984888807004c20188270fea10bc298c34f0f2232943594403802614c4455880d0d12037c17287911b8222241428a8d1602124c201453180260d3c35886b3121a246c2988541140e1e422a0c0df085e155c2e085bb092616543c78ae3100d14c6402842f19461e421edc7ab113221dc41288bd07b620f4268c2a303720a0c1398b2105ae0d3c07886b311be13420dcc3510d66237c48d88f111da) (ReplayFast.packedGroup 6 0xa242ef88bb006e372c20388a70b460bac2a485bb086e370444244378ed20d2e38d8e6e85a315241684289858a22e4035883b02421f3c44a88750f4e219430f84d10796208c35988df123625ac6df8de70b2a16a415d885101860a22162c8b70bc21a5a090c8b7006e048446388a6824322dc090817d82c622e2090c06b10760a8c251834b116e00dc244849b0fda10dc1628b611d3e1d7c45786a50d3614bc176817f08d2048407484d910a20c540be8158886f128c48d84030b8221442a88f5a869701ac41d8865086e22e42518b6d11ca23c41a786b312360d2c5a2449b9a8a23b2244c0d11a8a0bca21bc70d0061100e2518a0085a301ac41d88091aa215aa15bc06b1aa218720bec12900d620ec0dd82b71eb6158c4284037916e00dc453817d05a211c4201851f00923bd41cb89d68807229c035883b02c622e425180b3086e21441528a010ed6255c2014437901201ac41d81631172229c25180b3086e011c4118551035a2dcc2e0443780d6039a201c06b057620ea168c06b1076058c45c84a301660b442ca859316550b4625188850822122438a84e909960e546dd884d115d07ae2d3849a82fb00dc45387cf00d6004c43285e11172372c41d4037916e0b44035883b006e214415280b30806219415d88e50eca177c457806b10760a9445d85af03d62024175817d15ba22e20f5c06b107633540f54403880622da168c8b7006e214416888650807082445d8709016601ac41d840301b61fb425580c0880701ac41d8bcf0c310b4601b8851016601ac41d84030f9e0b4466185dd1175100e45b80db0bbe1fb445d8eab03d50b4616888b887972adc30f4339964a08664c08ac283d7178445c403780d620ec0f58823043222e42a880370f9e02cc44a88750f4e23b426888b711ca21943b28a75058b177c45d421983d600dc05988230f9e22dc035883b0bc221945f7861e806f07ac41180b300d620ec06d87ed116e00dc10c88b8806f00dc2df421980d620ec15185db0062208c035883b0fda178445c85bf184e1daa0f5c8b7008e1fb403580e102c622e425580b300d6086441d41c1836a07020cbc463087d02be0e18b4c80db04ec036406b916e01ac0f58865015e229c00987cf05ce065c16583170f520f2c45c8b8b0fda38b4323419783d6219405788a700261f3c3d4806b05ce065c164831710461ea40f5886500d602bc45380130f9e0f2c45c8b8b0fda12947168338832f0b140cb43cb85ce0c6c7ab819791ae0f2a057c1eb10ca082445d85db117202bc0cb84ab0fd9065e03587a90d02250a057c1eb10ca02bc45787a90012065c20180b301ba10dc3e7440383d6219410488bb00d60b3458e82e7104618641c6c55704fa262a19cc55103d6262c43240af8d7a22e40f5886500d6082445d80af0c320a2c2a483390c860f6c3f643398a92118472640af85ce03745c5838d059a1e3c4c7890a80d722dc334806b130a0ce477580ae8673214436d88b90b5207ac4328add0ed61aec38540af88de03741738079133901ae057882303d6219442886db117216a4155889510ea0d3c35886b3121a1a9448d82fb05fa0ce403587ec86730ce433440af83d621943e78209117622dc30c88510db622e4334827d160222bc20180af0fda124c321878e8e1b176c45b46698cd222dc0f58865041222ec384c5db117119a64538709116e07ac43280130f9e21442d485bb0ed61aec334870b956e2022384c6db0a9222e236dc8b70d7b07ac34bc8650412176c45d41eb83d60b8445b468f85021b6a309c0f51ea90ce606f8612854303c408541eb83d622ec2ef88b683d70a841918823064e22e418888510b520aac19287ed10ea1e9c2df875f0d4a25bc19c8a69080a0bf410a812f172a16fc0f587688d1312ac27844758dda11d2338c55709f90a8615082c8821b043445745378a6e16fa334c4a313be2214329c3710a9237da323c4ab1451184e19786128c87037c06c88a700261f3a318c2fd12a216ea0b1c5e102c5187e10480111175187645d88090a3e37ec30cc0110f9d184e3d489188c1f0a8c603460d807213c404981fa8c0712fc1c08dae8b9702dc2e545d38dd2243476a45bf895628ca2dbc5af05fa29a4095812d176516b623484588b33036c2204079880201e22aac425084633ec72f85548aff3aec220457d8a72205214dc43b07020a6a2acc55904760f74280440b807e102a2b9c6f512de2eaa2a1c5c90a86218c04187c08ad723f466d41f9851a07e221acd710869151e2d785ce8a8b176c069454388c2034a087c03b021d150606186288a73157451c45318556320466944758e2e258a069c0d310d5085e10b84748a5300043ef45159d8a26ba287c3190fbd14360a589ae886b384c43140cf819e218406e846f02c60f244344135851a09e44c840cf85ce1e4c42e8859086a0e644ef8b790ff621940b188690946152409a875f0eca245439286eb15e613f463c881506ee033c3fc88430b520aac3a7443590b6058c6d6886882c7176c01841358b7617042d484ab10862e2c3ef40cf862e32fc164408d8b4a150c2dc40018962031442e885909121c54278893b0a1a1bcc37686510eca10d40a38a03019e17042de8163011a0f5c2d286df0c2e191c09a80010aa20192286c0c5096210e424481fd10ce1c5449d84cb0c6e031460a886308ae))) (q (q (ReplayFast.packedGroup 6 0x21403c802b004e1eb41758207052e26e409086fd0bc21ccc2d18551021a1164372410d800e01e4042871d02421bf408680830e0d116600381850ada00b401484111ae21c1c4f78cec810b01e40f380070109061603c81e7000e1eb403f802d00560e5c1f385350b020484042c9af030a030438e40798f5a01d40168027000e131404286e508d601e41c289fa80f3001c03c8209135e131422c870709a61eb437381d50bc215b43998e590eea1b3c5b141a78556244203cc0070f5a131403c84590e0e1c7407a86fd0bbe176c4d781a70e6501e600386fd010a1b9426287ad0bbe26bc0dc859d00f1021600384c508b21c1c3d684f30e6617840b180850e3913ce26280070732116438387ad008600b4015841109e626bc2ef86fd0b4635c426983830a92369c2498ced0aca34dc16a44598f5a00b4014846108b113ce00384110dce0a2c6e644d188b21c1a262c0070dce1eb403f807d00ea26cc26286e509a226bc10486fd0bb61ccc251828b000e355c4d744d18f5a00b400380290bbe178437e873309a21c747c184e18b5a1c1a268c0070f5a17846778732898b001c3d684c5135e177c37e84d108ca11c438380830e3913460218075083200b40138a0c898b01d403f807d13661eb4021802d004e001c009871d08e21064506449b8a1213e2133c50904cd00de5bc8036816302c401b44898daa00da22ecdf3006d048e0918036878314241e04437950600da200c803006d0fc6200803687db293401b432d865a00da1f3cdb5006d0e461c88036879715ec01b43c58af200da1dac4f5006d0e5e28d8036872b147401b43858a3200da0ccc5090331079628481e485ab145c01b42d18a12242a162c4f3006d0ade2848396853f142429142058a1214820e4c509072905f61f683f10875021600389af01820a2c01f817c8097177c37e40438f5a001c0218785009626bc10486fd01821df417781850a36147c01b87990bb61ec40dc80850e1d06e63d6807d00ea009c014846f14463dba042c3710822128c2a4808517d620d42ca85930a1611720c2c7ad05de001c4d7807f00ea00ac0138207040a0a7c0cf81c9172e1e32060c0070412004437e40798f5a01d40168027000e27ec23580c08097001c02187850f5a01d4016802700f21e940c287990a3e27ec238871d0242012a0c2c0790f4a010c3c287ad078a177c3d6807f005a00ac3da85811ae236d43d440798f5a177c03c410d8f5a01d401680270a3e11944fd4079878601f4016802916d5010e08680430f5a001c4d781b90efa11c403a802d004e27ec3d68519006e0754003818500f21c3a0c2c7ad08e201f403a80270052180c0c2859d024906e63d6807f00fa01d40168027002626cc1c0846b076a0f9c21d4043800e04344d7828b005a00a43cc8043007e0adc03a807f00fa004c4d987ad08c206e215bc45903731e940bec0f51635010e003810d0f5a01f403a802700521df4021817d05ce04940dc8e99030905f63c682a302fa04dc3d8417d800e04344d782090dfa176c3d6404380861e6203cc0070f5a26bc10486fd0bb61ec425182d48087001c3d6846908de1e9438789b7137201e43d682e7000e05f418b8b8b05921bfc0cf804282fb001c4d782090dfa1eb44d6817d0bb61ec203cc37100f105f620e84a30b5232ca086c10d0243177c3d6410d87861eb4090810d0f5214643cc800702fa1c743da807d09ca2ce404187a482fb1eb43da807d000e13942088b390f4a134c15b846f0e1e0dc420e893d094605f215bc0070f5a00a401382ed024a058c0bf87b10dfe168c2a484ab1b4d05f62f087b0824301fc1e28581005a00ac28b8037021b1ed40ea8b630e5e27ac39b86750d461eb403f807d00ea001c1a089e313721a442f083130f6238746e7819f05a61e32060c70f08e2004c38e4079937e1e32035c0c71a25012e04187b4808f012c1d54037806e0b1416888b8806f22dc09087cf02fa00dc249804710a216a409087cf116e01ac237847108d2229c086888480d701ac41d80370926011c4288a010eca0a9439280c10b5202cc01b84930e9e388c216836b0882229a023c1210f9e011c6fe88b6808f22140238079006e124c41185510b821da438d87670dba1d9439281210f9e01ac41d82b71aca229a15bc8b7056e1e7443242b788de00dc25c82ef0bbe0e146f8817509c901e601b8493104615442e087690e361dac35d85b502421f3c26282b705d222dc2ef846f00f20e141ca848b09ca05d422c84e0870b0ba401b84930bbe22ec03c8395110a345c13888ae80f3147c1c28078856f21947168354815f15246b04047808e04843e780310b92219401b84930a9217043b4871b116e02bc15b8ac3110902be035883b0a9215aa023c1210f9e011c057829706260ba43d48249044a3be43aa81990c160cda023c5b5006e0fc4023898f0ac104860908865116e00dc249806b1076225443a87a70412187c1e588bb0d66176c46f891b117217044b5854f0a7e16f42d386d8824310dc4538105006e124c2448121117222dc2ef88bb093639ac457449b8f522a8c1684489806e124c035883b116e17842ef88b9167a22ea21bc06b1076004c6e588651172178445b440788be115a144c417051a1642090c06b1076030c06588a709821fb201bc2c511720b4416288b902421f3c035883b116e) (ReplayFast.packedGroup 6 0xff60438c2c877f021c1df43fb810e17b21fcc0870dad0ee604386de861f021c3114269810e186a039c08700e5088e0438600843b021c36c4187810e17e20b5c08715d1053e0438a56829b021c10e4149810e2bea09fc087128d0286043890680f73b5c454400f8bc21512001c0d90156003c13480870ff626bc0538843038e062442c80d90f821e4c05984290446000c03d8223135e071c06c87c1065e029c42180b3027e14e443485a909463a9c6d688670b72107442d876917ea218a03dc9af038e0cbc06c807b029205340a7849102d6061c0508c8a80f7021c11187fb135e029c42181c70312216406c87c10f2602cc2148003800621a42d484a31d4e10842dc8bbf0eca1a6c31b872519021d740d7861b15e617ba001c0a700f616d4001413f829a094409f824e844726bc0e3832f0a76088c2a48472827f303c050813e84d3036400780ab065e26bc0a58866801f0364055801304121f5400787d30bb61f42007c00f01b2004c38e80a70f7e0cbc13487b90b5214ec1878e030d350c3e15582b195360ed2134c01302961f42007c0d900261c7405387bf001e09a43e9826f08b509a60e3807b1299088e0a8819d049d04fe111802c801f0364009871d038e0cbc00740ab8f76004c40a4087913202ac446813f113a0ffc043887d04d2128c28d8c9b10021c4c38c896f0dba0ac445085df1dda2172134c30f0156223409f889d093a0ee43e34087810e20cc055888d027e2274134849d1b321f1a134c26907090c3e04388330156223417082e70a4502ae055889107f20c3c3e343f987fa2264043883307530374237899c8157226423083fd10fa021c41983fb07f202ac06e81970882124c1b58d2d193502ae44c808710661f1c05582ad100102ae1fe887d007e0ff443e83fb07f202ac1d443fd9132021c41983fd0f8e09a401b43fd8a6a2244187c3fd07f60c3a29ac10504d22264235845889170b8c6884379891610ea134c13f06f2227209fc899027e0824134452390ba004c3e34521858a15fa28ec5a90c6110162d784048a370de41cb419585d20652086c18302190f7e23588da87a712e44b240ab8d9a1c5c62a4087810e02ac67a88008157021c0f385b507a60bbc17587c710ba082405588a087a70f4c1ef87c70a361274446451b872e0ff41fd83d511220c3e18786f50e26315224ec5b50026128c42e8c9b0bbe1c4c450896f05610f7e1e9839707730ee42d043d386f2021a1dcc3fd07f60fe42378469111a2244251841d1b450de61ff83fb07f215246a4430f81ea1142134c5e110b904fe2ed88a081a7072470940879132227400bc5e10bb6005a018c39719ea203a00bc0170062021a058cbf70c9227b2043c209114500c600b8209117e00c423380870faa21ec45085e501620a3c13d82a3093a23c403581ab15f6279a058c5b508521ecc1aa86b30d6e237c4f586dd13ea172c71880b10a762fdc13b87f28163164427e84ff081a006c0d585ea810f005c01883b91742082445f88c108221f54233842910f6228471880871aae0d5424986b70d721b7438d85910b1e17f429d83df0ace11f433085f70f221c145fd80c30969021e10488bf08ce09ec1478411073207243ea887b0f66228406981ab1c2622d41c4813f01621c4c38f87150dea1cb44ab89eb1666160c2e58086827f14f42b38d4881a71044069853d182e159c42540d384f60a3c43d87b311361fcc26089b501661e3c45a838901621c4c38a891513d63d4a058c4110bfa2b0c6ed83d907be2faa04dccf51181005e2f2886b10ce00c406980170f220a942d7809b0162118450f800901660aec3468ee3076902c63e08cc310c5026e43587c10fbe030c04d87c101860a9442c879310d60aec346869515521c6c09f80b110c504fe06182a505761a344b78c3d0d2a1c6c2d784d319b218f45ab83d306f236f2058c7c110d616bc77188930162216a04dc46b08c2218c18786090c51005e2da8867002e290400488150136183c3fd4017827e034c433886b00620ad43ef851b002e15f209fc0d3027e205413487df0a3700c43e080c31a8104fe069831f17ee04fa00bc543002d04fe0698661096e04fa28cc4f7001104fe39e813c81c304fc07042998b5227c2149c299052600b228bc2ab1e6506560c181948a130e142d043c385d22cb2036c3c3097201b227cc2e715ad13d66748af689e70b240cf8e1c89c30b9422e44d1821219b2262c1e7002111661c88c30842308442db44378ae20cde5978746857f278c26c81dd01da314214ec7e70e5d075e2328ee3065906e601d8b0e830b11840eb83d482431a344868b58821b0a745a340c1844e029c09e409794b60022043ce5f09f9001e0038096810b001c59f407f800e10da03ec0071df101e60038ef280eb001c551404b800e291a021c007066d00b60038086805711ac22040298186042a004c0070011009e25880d1004e0afc34a88e51c55009e2ca859715d9001e00387ad00f2079c015871d018226bc01380290095009e3d6859b004d00ae3d680270b3601e43d682ef000e009c28f86e500fe01f403a80290dfa04842ed81b90e6636b44d94029800e01e43d680270a3e1b940c2802d005235c42684027830a001c3d6802d0052021409086fd0056009c3728d7109c1009e015804300ea10643d6802d004e11c41dd402b800e)) (q (ReplayFast.packedGroup 6 0x304c2bf444f89ce1622223ccff02d505c60b884e28737245446742a781e2058426b816683d32be456f884e81a7199c0c340ab8b4a169c10e40938b16024c2c4401993d60062049c093052101b605282cc80bf209402f81050c7a209c06982b5054e177c40a80ab0c46113c40f87f5088e1f6406f854903d232dc40c879108d6250c1cd806d033e2c64290444780be209415385df102a188c3fa863d104e12ac55b8f490d6510563168790854f034c412863d0bca0b84414882700be0a9c3ec84150926128c40f80df088e1e3c4098cc31041105631e882701a620942f282e1054e32742a487d91052168c40b87870b721d7c3b2876912de1bb4392871b15aa0b24165881f033e02cc1db84531992305c61d8c34854f0a9c31e88270956034c41285e505c220a43af8769122a1c6c5618963103220844ed832d14e21fd2153c63d104e12ac5b0882881a72044069805f0c7a209c40b8787102a1794227801106a21acc46f891b12d636fc04384a7054d034e41280d305d6204431e85d3104d034e02f8811020a209420a87f50b36192440f865301a6191a329c05f0c92207c41285df1052117423080831041192631e88270b3636b440c459b8c7a209c412805f0c92207c2cd89db104119266e088248c8711ac2844631835e338c66445d399ea1fd22cdc5d31b711056408863d19ea209a141c54911be27ac48d8b8318f2213c60b8e050af107a602f86230fea0a2c31e88270a9237fa02fc283104a166c40a85df1052168c3dd82ed082a207c251805f0fea15246d685b910321d7c3b2876708e2245439286dd0a1215b45b18e1d03d2162a2cdc7bb00be1fd4141828b082a207c2518a28882b1eec4128283082a11bc1e44283904a209c1418e30882b036c3ec80dd102202cc412805f0fea105440a85df105212ac591876b12ae38642a486ae882b12ac20a8ab680bf209402f851f103218c4718859b082215246d6881f0c8636b41e4881e8c87036c06b87d88c63190c412805f0a3e3bac10488150ada20642088f5f08d2178441385490b462dd4676405f904a18c4413882505de260c40f8dad0a92128c40c85c10eca1d9c39286dd00be13fa323c5df1ebe20a2321c82505de190c40c847108b9190e41283f1103e18f46d688268c7b2094318c5db050620a2311c209098a20a202bc05b00ae084615582108c43202c16e8f0880c3016c03086008c3f39b450345999e6e034450d450f98b61fc2282cbeb01ae0dac2cc87da85ff04bc095845a85f30be42ca82fe89f715242d48ae0895f268c4958886878f1fa44558549078d113621280f9089911b623683110a1d11b6678884288930c6c1938842824f012423681268857039400441d783ae1d7a1e9c3d3118109063ce854d04821d0a1e9c3d3101e041c205c01710810f4e1b983d30816210421588290892119c173878088932104145841109f21f5401f85050b22317c369871f095e0eac56184ef06d613ec249834312a6112445a4505851634a2215c9b70f3a06c4456874d09f219d469587d488170f4c420837307320cc42e28829136e22b4282839d0fa90f4e30f837307a6058c3ea43d3836a0a2c5838903081610ac26587f310ae20a41e980b08c3f0dcc0b18466836706cc51d461d811a31e427e8ca906ee15fa30dc4a3019623a42ca8a1b15f907de0db81f68c333b140044505820e203c13e803f06aa2c6c35a863f156602cc3c78a9689eb1e0441441f9807207e2120c9eb13e5041e27a88ad0a0a041c43582dd04823a0c3f98323105222fc6e0855113fe222a083c1070faa13d445688bf05ca0ab445a895b10ae111c68687f31052186422783548c331414359891b0b7d1416460850505ca22fa282c1070faa13d4456861910d6141442b82ab069e1ac44868ae3116a0ab445f461985ba0c9c74144f589ea0dc444588bf020e1f54009886b05ba178474289db11821fcc10b88b489eb041c3ea801309ea23041b988be89eb1864376876509ea1fcc08387d51356215c45f8d0d0b7e20a230cc1070faa13d43f980c5094a10e227ac1070faa004c4358241864a0b747414107917e186445689df1116090427a8829020e0cc43f988c10962194a27ac4f510d6277c1ce44f59c72090430c89df111622b4310832706461fcc46088290962155c27a46199c72122a1d7cb4b075d182e529897b1599180e316819f0e4d1806096812f0afd17e635687648bef0aac69c413591aa264c2b381348bdb126c18643fb896a0fec380452f895614ba2dbc29b0011167609680b5028910ae0d683ad850210445e4866f0e8a1e821cec88b069217941d687f30b3a22b427c80dd08de0e721d6c5e5075a10ac45689b7101d16b6375880e8b3b0a142a68b98801b0bd400687fa8b1f0dfc360821c89ab037450a422984521574124400b80160f5c032444f84120a2c1428011105100d61c484110da21b846d5844f08a200d421284d501df17cc0c34087810e03ba108c0870421155604385548b07021c6154135810e04d2298c0870a6115fe04388e684d7021c1354117810e045a2bec0870ff10a4604382908af7021c32b4579810e397a2b1c0871265153e0438e0e8a8b021c6c04543810e379a29fc087120914e60438d5e8a6b021c6e94523810e33ea28dc0871a6512760438c7e88e7021c642445b810e26421ffc087192d) (q (ReplayFast.packedGroup 6 0x16c62ed85e10b610cc6198805e8ba70a046a94097812e017a2decbb100fd16c63ea82090f8112162d8860087af0c5c04b40538956014a045c90d0d4a1d1c12c82f880172aa4303871b0222051c0a284eb09e2022c00583d7090a174a297cb770591095e2c882570b11059e26b8caf02c2059a28ac45f08b1141623682ca810b021402f44c7854614ba00ac01500bd10660ea81f703f2152463c814904f215bc2c543d5922a07545b1890d03aa176c45a80f505b50eee2b68294875b06c41d64381888a0adc2ef88c11ae2222428f8381077611c477743bb81061f4a1c0c889088a0e041ea87d2870311ac28f8b0500920e041dd84190306040a1fbcc2f18390f56444851f07aa020c45943eb9102128c44441e5945607921d7ce9f0f9a0bac4ed83a39b5a1f1209ac461074500ae77583d4802b00ac09a801d002a18641d783eb09262adc35c871b15862224145810508d6161c0d3845887d7124c52f43af8c320054282802b075e0e1c3e943af851615241ed83870f6d074e00887b8802b141401581d3002a1ee41c3c2e71a21074e282802b026a007426281d3070e1edc11c87d2870f0b94688402b87ee21a409a801d00561fec17283870fbe074e06f81d2870f3704283885a826b0c5c00482270ea20302015c3f710d215242d484930b721dac304875f122a179406785150fbe141c42d802b08d639343e080b30c52002443183b5075e0e1c555402b819e1f0443485490b52124c2dc87670dba1dac32886090ebe245442c87930fbe131c28383cf07d6216c235802b016618a40a28cc710c604bc09a84588b0f11343e94505838e002210cc7d30f8a16a410c85bc89cb033c3e0444d92b61fac11c88b287ef0c8c1708a27001105b641e804789ca0fdc3de816d008e11bc22644e581d6210410489a687ef03ac4208209134e05b41fb844d9b5a20da1fbc0eb10820fdc230804687ef020c41c425f894616e20b6c25f1062119441c83f70f7a03ac041884081d705b43de80eb02da1ef41fb85db1b5a20fa1fbc83108e2097a075c83708de03aa0b6c5df02d90e960848742806b0e2436881b90df603d40ec81db006903ce1c48c8912aa376c07943458a9213220b6c82d002620dc023846b02da20c2189c31300bd011e12f844d0a9203ac3de8dad106e05b441685df1082168c2c38761008e1fdc175845c808f124c12f803f068a00fc20885fd0e3e1c5c30486cd008e2aca1a2c49304be132c26988391a2e115c21d838701d20dac5ea416d889a15242da83490bca13141fb40eb84be113407585df105a0d1426583a502da097c6d688370822139438a85050fb6036c0f84505895613b2272cdad106e15244f5891b1c460dac2e08493095618b421e43a584be10442a4810507490d1607585df105a097c208844d0a9204141a283a58826188a1a2c0eb0bbe097c2268dad106e10442a483450b4205b422e8eeb1a2e20e41c48b671a9105b6282882c81d7097c2268dad106e10442a485b5073221042f285a30b0e0bb422e87f7074a20e42698da7092612ac3ed817f1be2036c0b680eb08790e961d2825e80ef01dc0bacd9d09c901de03b817b02ea356a282c54907ed0d1612f8345089b20fc2ed89a704120f4a1a2c25f105e1e2c282882d05da177c42085a30a9210442c3845d0fee0e9441c8a3d09a61dc43bb8da719da27ac37084a7092e15a463c844d0af20d142bf43a59b5a20dc2a485a3105e1e2c1d28771123616e424984ab032e18b606d87da874b10442a485a30b9e2cc42b884cb099e135c68b83870c5a16445bf836f094e16e43b286cd0e4a0e92316cb3109ae133c2d185cf0ae21d0c3a2891b0d9a16e42538eb50d55161e12f83991b6e161c2adcee30e81014e1a786b10d66243448d80528a0b0824420825f0a92156c2d085d71b5a104441b862308ba3bac68b883907121412311cedb1a3d156e082825f08260fde3fb8edb1bfd097e418825f105a082442083f70bb620fc76d87f70a922a543c883db0fb602141aa855b00bd18762ad8bca8ba7185c1dc439b9b160e6c35843f78a3e131420985a0852b265c46a425f8692269c1fb82eb0fee0a5467c805f0a92075430e88370ba627ac27e836b0c461e442ef884112d212ac12f4623923616a449f843a8ba71cbc53885d28c3b0fdc17587f7052a075425189690ba50a5614a85d38bbe21022aac4a311d627ac48d8ba91c0a187214ac3f705da1ef4418808305da20e414a8c3087ef20c428485df108215b41a489a70b4620c41fb88390d3a1fdc0ea854914e225a43978493094627ac41b84fd06d60d0a1fbccd90eea1b3c2d0851f14e21fda1bcc1e705d6174c2a485a90692188c15288e304e61d7c3b28767035606fc48a896f1882252439286dd12ba13f41b5842307ee22b46e081c91116104466b85670aaa22d40c28d1708c205d41bc84e48c470bac2a485a91082188c3a0875f1b6e16e441884a31c8d188e420856d12de188a1fbcdb707ed188e2a388408ba7187c2d484771081120e66287f286570cac02f44518bbe1fca211c37106ee15f21fbc95d187a16bc2b68c371aee13bc66c809307161b142c140f387120fdc228842301e6116a23ec47d09e111fe241847f09d113be2678d6a88fb11f42774495892a10c22d3c8bd101a138441f459b850e29e2290c40d0a89139e5cd8bc889c7) (ReplayFast.packedGroup 6 0x3ac3eb82090fbe178409accf50fe103ae07582ef05d61edc3ef84c504121fca075c1350fbe08243f984c50f6e069c237823907ca03aa11cc1350fbe08240d38dc10fc61fcc26287b70bb61fc42a4846f04820b0c15e84fb09fa1f7439287650e8a1704264826f137a08e412542c383861bfa15ec36b0fe215244de82b18b821dac4ab83b31c99069e09a87df04121fcc26287b70fd2069c4ee87e2834f36b42ed87f0826b2e9c22881a70fc636b43f485490b4604d43db8f4107e20f042ad8db6826b069c3f18dad0fd2041404181350fd5069e4ed85df13ba1fcc0d387b6853718e40884295864217d42bd4239844e1bfa103c2dd0ccd079617a829a826704cc3208268834f020c3f5418d81f60b5a09ec7d3002622aa057c1e5040d005621080bd0865001e25180ae8007001c00a800305c204f42ed818d11560b94402886105ce31d43f482bd196e1e420c6c00700060b9c17086bd002904f6003800305ce0b8400a86bd07ad01b623a8b508007000c3c88053862e0a6a001c06d002a001c0d384e500a6176c09e87cb0fa6000c11c413d80da069c27280530bb6001c00a80d9027a06344ef80370bee20120c6c7e9115612ac0c6871512360f1a0c6cac3110104f603681a709ca014c2ed813d0946100c3b587690d761c6c55b818d0dce2b0c4ee86e4831b01b40d384e500a6176c09e818908061dac35d8ab70b520aac3af86a505fa0bec48a8765002a036415a8dad031a21b43cb87e3025a392427d837d000904f600a80d901661ccc3f8869d094a04f440689dd11122b0c4bf8aba834f01b400a80b3000e0c8c2ef85e10d3a3a640d3870f0dfa16bc39986e30dfe280c6dd875f0e0e25bc2348b750c55069e1918caa81c727e442d406d820a005400380e3065e0a6a00ac01505c21b3200ac015000e01b40d386b91009069e10480071cfe32dc0a0c791011f0c5c10c406d802a004c0a0808f062e0cc40d387d3101a0b9c03641a7802a004c0a0808f065e1e4415584030b521d7c3b286a5122a0bec0d3818d047308e43db418d8e4a277c01b87fd0f06152432f84ff09fa06340e3c37d0845069e00a8013074600540a082e700da05c66d687fe811f18cc3dc82e7011d050610c813d862e0cc41978791027a143c2fb80130fa600dc444828b15a104f618b879104721062029c209000e119c17384f5062e0cc41978791118208e43f94015800e1394430844b06620cbc2948868800f014c09e831706620c8c197879110d21f7c25580070672216a003c13d0662001c00a8dc3027a0c8c029817110b611ac029813d064605c442d89af03120b0c1988869065e1f7c25583170f22168428f81410ff505c6029813d06460cbc3ef833102df141c4344141816616a43c984290732152456e8e490ed61d940db86510e4a051c0a284fd07ba103a09ec007027a00542ed8006827b086400385db09f2014c05980df027a177c00484e510d21f7c0a584ab0ff62e7442d8549028218a4431817108b1050625586350c6e243448d85b90b2a0ac209ec0df0166014c235813d09ca21a44d787df10b610440a586890ff6338c559413d88d6037c170813d0d3a12ec60f85070dc9001e0048053087e069c19883d50282001c1b984f905ca00340e385c7076a067429d856d19720a543c8826f0bda0c1c316816f0f290f5621f81a700a638a427b843f07a9001e00381a6887f17840d3c6af034d0f5602989ae86a7330c3c841a78bca04f619182d280a704f41048107101e069c46080090d02014c3f942d184721e42029c05307690a6e34e8008834f04f410483310b6a0f4c445846b0dfa041c407828b09f216c41da81a70f2217b44b38a6d06a6115c1ea86b084ab18f40044141865e037c0a08ad484331a5c004413d80fe176c00a82d101ba002409e817188c2384c0e48255053504f603f85db002a0b44004819d038e037406f821908760dac21f82e50586074c2268171027a012c5bd86190132093a226c5f70f2110fe34e83170f2213ec2c3421981ba037c2ed846b0b3e1a7418b87910b0e11343db84ab04310b4621f844308d6167c1668e5b05a110661978cb70a1d0b6620c82d88d9b0c8c16546bd8006038a35cc0a51c0d1abe0e3800887af119c430405f87ae017a15ec2bd00bd1ab65ec805e845308a402f44d589aa017a355cbd700bd0306060805e816302c402f422f845e38ba149c29300bd1a76513805e8247048c02f4007800e017a34bca1500bd1206240805e8497092c02f46618cc2017a115c22b00bd1a463ad805e8cfb19f402f40a7814e017a340cec500bd098e131805e8cd3296c02f46679422017a32bc22f18f5194e39e805e8c931d5402f4647966a017a322ca4500bd18f650b805e8c5b27dc02f406780ce017a11fc23f00bd090e121805e848b091402f455d8aba017a113c22700bd0cd619a805e852f0a5c02f41cb845e072a127c24f00bd0936126805e80d301a402f455f8abe017a124c24900bd0946128805e863f0c7c02f4317862e017a0e1c1c300bd071e0e3805e86530ca402f431d863a017a197c32f00bd0c8e191805e8c47155c1ed46198c8a017a14ec29d16c505ee73b8b6281030ba4040817b00f10896112805e840306ac0df878883ff07fc10080490409181e12e8746848f091c02f430997461f4a0b8c309060e099c53b81710bb1))))) (q (q (q (ReplayFast.packedGroup 6 0x62c058880d136e069c44440b18316082443482ed04e202c40f0418b81b6011c0dd854d041221a42b6829d17620fcc18281cd101a09bc444851f078501e6018820910d20bb443c87af00ee036c023818b17ce15b416b82b10a3e222406b841106e220d429d853d0a9601e401783ab0e661b24365818912de23ac4f584ef13ca039e1ba857e80f310a414b8733038619140cc81df049201f403c832901cd0b5e238846901ad0ac610489d310d10786459846908b9062e018820910d20bb40c589d903c109c6104886903db0bb40d341e1901a21e43d7803100ee036c023888900ab01543978a7103c1062e406803110f21ebc03b80db008e062c1c2888903c30154365837108220eac01e83a10e2a1a6c0f085710ad207b41878ab90ac609c20f6c1570bf9078602a86cb06e210441d587430d3635540f687468317078c40640ff8462135c2c240db8006153406d85a304be1d94392875f01fe36b425782e70b4236a4528840081b703fc001854d056a22cc23480db111210444db85a702eb15b441a40db81b6000a07fc0031d3e02c406dc9df006e2ec440640b1888a035c5f3409b9e6e1e6c3744077806202c406d80770136011a06bc8891ae222ca04dc00305020b9c2a683a90776190a03bc0d70732036c23780b10062026c0b18077116603fc4ac8af881ff0d2c34a40778136058c01880d70732036c23780b103ce082443482ed00ee115c07482a305ae1a6c4ce88df19cd035e06d809b006203fc10480e30c860bb406b4107858a38a207fc0b103c600c206dc09b0062082471240b1813600c41048e25013600c410480b101af058c43440b18bc2026c40683f105da11bc04d83811166276c0c2802b01fe05d2056c8b313b6222204dc031013611c4237846911023cf46b8807e813716d401885e5013602b43c880d7041202c40f3879f05da168c2a48d910ebe1d943b3891512de1c9436e845d0ada30744fa88cf09ae024a06bc0310b6a179404d80ad0f22201464f80b185da180c02340ad8062026c2da85e5015a011c00180b112be2012058c00315221384192856d01d6151c2558a2d146502b62da85e5015a0ad4176837908b902b604d8805193e00c204dc5b50bca02b4018809b01ae011c17685a3016215242dc87690e361dac4ab875f0c86168c06d8271125e3b7c40340db925e1ffa06bc2ed0c863d92058c4930956341407540ad8062026c1f8402b8056345a04dc56d0b46152404d84fd0e421c944b787650e8a173422785b8813715242d1836b0136367c2dc409b892612ac21e808781b603aa018c8bf020e210417888ad013611ac23784610faa22d41c980ad0062005c460403181ea041c420808711da172c0638030810f0a8c4e3868c806322fc083884100620a8c43d87b3057202c458a869b123636fc6f58321010d02c6083884110f61ecc0e6818b05aa17bc16286650b0206d412981dc815b0bc445688bf013611bc3ea8461116a03d4235888b0822041c420887b0f660e2401a86fb1d1a1a8439a87690d2a07640ed8c89015a230434c88ed0b96031c2f985350afe150c0ab84a70b26368a056c8bf020e102a04dc2f1115a026c3ea80d71182041c42082a3143a02c4083884116de02b2058c107108202cc0618d6d016203aa06bc3bd015b0bc445688bf020e21044358373118202b440782eb1b82117444585490822035c1f0837903c102b645f8373073a230204dc0ad0136203a056c8bf05e222b4083884105460bbc1f88dc111160f4c2da85490bca28741bc8857015a03ac25582b087470ca4075439d820e33d442042f1873a1f5445f810710820bc42da83a3111615241f08cf50ad6203c0cf8ddf052e17921d1cdad05e323041ce82f10fa90e7645f801310d60e742f088c0873b041c6e5884086ff0a8415e8111108e04fa1a0c84702210ce605380ea866f15241f442f58b2e164c53982ba8137041c420809b05e3058c45f425d8502154426441ad850206b42a9422388fa1272042c08501d5041e083880f117e000c11187d505e2033c2a6825d1a8600da12ec8bf0006088c3ea82f1073a033a111c105117e000c083880f05ea21ac233822301d6187446083d3111611ac327422385ea21ac083880f117e000c43d87b3016b0a041aa86b70dba1ad433786b313d61a0c3258013036215343ce8c830ab214041a085d3046a09fc1bf825d031e14ac35f85eb0b1e19dc11180b50932331c11042f5917e0b0c45f82e101d60c944cc86fc85e30b0c075832518710b0e1a482c306e62302161c0030b7e1d943928003020e16b215ec607066d090621b82910b2104de0de83d906fe163c36087030c5e12d209ac45f0b6d04262668c6881d71fbc07587f10bc2176c3f982090fbd03ae09b8047000603ac3eb81b102123874395867517621fcc2ef82030fbd042607587d7026e011c0018551050204d43db80370fc604243a184c8826b03ac3eb8137008e000c2a881350fc21dfc12087e30c860cb43f487eb002615543ef87150bbe120a120c0eb0fae04dc023800303620a042688bc88473373c2518ce8834f11c42844135834e0bb417380470fbe08243f985db026900660da801305162adc56586b3007e237c00c413581d604d43eb41a7834e03ac3eb85df0bb61f7c17887f10c3a000a09bc2a301d604dc3eb41a78fe608243ef82e1008e) (ReplayFast.packedGroup 6 0xd14711836f01e6376c37c41078ada151c3bc87750d461b3c20484d8812b025400b882c819f05f46804095819e0dcc000820d03e60e6404a81c90869025627280cf06e602544318107001a330c0b2410783e613941d68002812b13940f9841100061534000820d08c213843fd8657007e02541b58107068507ce27280cf06e60004106885b08d607cc041845910c507ce1b98001041a11ac00188db06790596224852e82bb15cc31a400182ba1fec000882d02ca21a42a4823882bb10a4000882d02ba216c6d6800f10d10576000882d02ca21a46fe815c82cb00044168429001d05766e587c0821301a412840c991b2111a000cee50002032428687fa8193139400181e70cae032443181d501ea04240b281f282130754705400180020326199846506690006431841d09ca000c3c9833b10d21544251818b00021d7c3b287670ed211b4376871b0b522c0c5d4843101920574084821482bb218c20e855103161d9437684a302b908561ff82150ace196219dc33b06e50cf65d887fa867715b427283330006020c431846511b6245c3fd43358006236c67c87fa86670ccc42d8dad1c650cce42d88dd00050556061837e81d70554075415b82b603aa0acc15901d50cbe19780ea86530cd4075417982f203aa033c06701d505460a880ea82a7054c0754181830203aa0bfc17f01d50c9626080ea862b0c54075431d866603aa18cc32501d5036606c80ea80d301a4075430d897e03aa09dc13b01d50c162e485e285ff17241a340318bb200c217bc3c500610bc619f803085af0cf401842d389b600c2164c4df00610b0e1e5803085630cec018429f8bae00c214ec5d5006109c62ee803083cb000c0f2426180061aaa100c1bb040100060098000834f12940d3425b86ca163a12ac41f092903561ac80d4845f000c77d400d85ca0032113c31105a5029e0538e24800b000c002420d814e21820eec4c311e1006612d89128023077400c8209006233d4008401984121ebc0188019002107f65be803083eb07740f7c5b10fa1077610480310bb600443d58018828f12f435641458bba2b34018406190ee1eac249888f028a051c2928060834f03140a3412d825a00c209bc5670ade2e52099c31d01d5034e06981dc82330c6407540a7841200c41a480a7115208bc09b88371cfe176c08c88810f3a10440d387431b6606c448d85a9100a0f1c2178790823322a410481371cfe00c40538871073204cc3368119100a131420989dd0f9504660538261023104de33180a6823322a410480310bb6029c4548209006222ac09b81bb19ea201426287cb05de04640d3c54d1c821e7209bc8a9014e15341048031106e04dc40284c509c21f2c2388a9111021e74283874301d6246c7214137874e029a099c91b13d6155c33884ff146637bc0d38136825b089451a40a7915208240188e7f0bb61524387812d0f22029c49183c6825b16a4698411993ba220208ac5a9054a310204ccd250b7501c6202813305f9015e476816c8097015c0a3401b84fa07d41aa4005800a269416f88670036012c45484d51395012e00282df10ce04b400289a500e20cc416f88670516012c240853b08520b8c12a89cb022a046408e8efb044e0c3424783b508ae0a7c15b8b9913ae221a038c0710f220c5c0258b7b012303044e54071917a00144d2809100fd012e00282df10ce2694025801b862e0cc400d8790809701c4025401b8516006a025c00505be07bc01881fd1396089c3348619049e026402541fd800a0b7c433812d934a1e442fb8c0a8123328434d891b0805006e45e8edd1529001615a88770f561a4445e8c0b03fa0cbc075832310ce0c5c3c882ab0bee16a42a484fb1c922b7428e801b0ebe04b43528091000907f603882c882bf057c075413981d612e409c41d7897203aa0e9c0e50dc904f609e886883970bec17e820d05fd05c642d825d10d1037e40681711009036e06f80ea8173202c058c0b105ce0032058c1d3100a02e400180db0162203425185c10eca1c9427940b1816202e44cc81d70396000a0ebc0b905a5074e05c84f9001a15dc164400d85c200340e987fa81b7154440685db0bc200c410487fa8173202c0eb87fb041200c405c85db101902e60fe80db100a09c405c87910b522eec72440b99016036c402827100060bdc05c83870b7e067c2fc427183ae1fec10481d383a600c20fec1d70ff60824018880b05ce074a0ebc80b00060b8419383250622203407587910b5207f43ff85df0062077c40381d70b7d07f64058003064e20342a8832513fe03aa0f0c5df0061077e2a884d3145d069e48d849f0c5e27ac2ab8a33125a12cc0de858f09f9036e06d880d0946069c40587fb00060a1440685511315069e0d387ff1016036c40680030aa2128c2e087650dda1d7c1708325062203ac3c885a900ee1ee40fe880708ca0cb42ef8ee3058501de2ef8076834f036c6d6880c81b7036c405418b8946170206dc32701631fec10480798bb600c203bc077085200c41048079001e1784067804680f301dc01880790b46152412f875f12de016401880790a9201dc2d1825f0ebe25bc6d680b10316036c1c28a3d1105062e51e84ae81b7274c2f240b1806201e403b80db008e02c42f2846913a502c62a485a304be1d943928dad17fe100203cc03100ee082443482ed00f2)) (q (ReplayFast.packedGroup 6 0x107407d8a25094202fc09184ad109102fe20e85e7017e03e434641138822044c2b3883482470a8c20e80fb144a17ec2b140fb8546253c575836d0be6061c07d89e682270dc415488f5037e17ec2b1834c816b26c41c140b18246272a026c4791a0101062b38578806f14f42a585830a461152015c2d31ae50046000802b002205b400185e880570c0401b88bd008e00043e98007008202c41778dc111120fc443c87af07362c9c38f873700560e242fe88c90a2632241478dda80570bbc459804d0056061416487330226066c33e40b1917a021c026c46f05de3dca020c001006e001c1068301117a011c3e988790f5e0134444837100820aa4593809986e21bcc39582550666160a026cdfd117901061b88b271a7d00de00080370a921d5a01bc30102da15240268429006e1f0c3bd8041073d00de003804d060205b42a4856b035606fc21480990f22238c3af8915022a00dc01280230f5614441f84099810e152419c89cb08de3932026c30102da1524106818b0ed6255c179820d060205b404280990f21007e128824900ce06640264007803e202c03c800680670be44648600803f02c4000828b039606c42a6803306aa1a9c359801f13d62b1405a40338002153414581b104ee004c01941cb800202c400385b5002205b408281e4816300041d383010679001e00380b10ff6004405c87f68163001c05888690f5e21e40e580b50162001c4348011107e000c45e41cb8162001c4348105027a072c10188bc80672adc56586b3007200cc34189eb047614042ac861500c5080e0d8854d04fa004441f80db0406140439586bb1185080e0d8854d04ee2224235898c839721a4082813d002220fc06d832f039502c600380010162080c13e8622840700440b6810505ea0b42058c00701620002046ce0509e2023410884fc8163187400dc013041a00440b680db065e0862003c01b000220342a48757000e006c40587b908de021c1e4880c808315ac0df81ab006f0a942d488e30ebe1dac4ab80410575006e01b87d3000e00040588301117a0b9c0d8827d06aa006c35a88890cde080c32140b19b4a20fa01bc2e506760002003c007000200dc405820d117a128c1c68300806f08340588003136e0cec444813d19f200da003c20d00020cf4003880c867b00046d2816c867718741804335838e10e2199c3210a050c5e1918620862b0f840b6410385d2040a186c311060d0c0e1f088bc8383070445e4301800600143e840f9854625244868753095a278c2d980f903b215fa131c0a505c60cbc13141e58006079419888bc85eb0c5c0f242f191c60e7a172ccf502d902662d482a50a9213ec04c842d05e90b5e20b82d5860228c42f84283830205e4096802c82b7135c70a41098abe0422055c13b0156056c021823f061509e606c82ca80d30c34034815e84ef1044273426381b20b1a12dc57f0c0216cc17e42398622394210ac31506c508461e8825a83e70c9406d8b12838b036c0e280088397307c167416f87de057a0a9c21106f6072a0a8c2f105ae00b2099c1bb01a2286c55d410f82da0c9c05140f38b5e0c0c62285d08003000443340958bc20252055c06702b500fe26580e907d900d6043819680030004772400d836a23e44274001812a21a401a882d001a00041068549007e03cc6fe87c107c202ac3b587650ece255c39286dd04ee387427e819f06d6043c1e7840d0b2209bc21d844103ae05440a98c0304c614cc128410f812a21a42a48035105a02ac3b2872509fa38740d5803f000203cc1518dfd0f821dac4ab806b07321e4c2e585ea815700fc0798001012a21a46fe87c10732152401a882d10b21e4c702816f0b4a043c4868915026602ac28881d903e6387427e81bf04b507ce151872b12ae01ac2bf817d81da1d22099c0951bd621a2087c09510d205bc2d28001041a00fc0798549006a20b44718843001a38141518dfd07c21f041cc868d0e421d0408782771c3a13f42068133033e0dac2c8826f087611040a88653048d02ae05586c51daa0e2a0b7c09515ba21a2087c68d0e4201ac12d84fc81e71fec04a8869006a33d4416403f935e00fc42d809502dd00fe01a882d054602544348549001a0004106803f013216a442183e1067100fe4ce80b305e900d601a87fb001a236c42d8001041a0254434899d0a0e036a01ac00319f201fa006c001041a118423788630f8203d401a8001041a11ac42d8411012a21a423787c108c2218c1c9879301e6152401f87fb072e003441683e11daa1a7c35086dd15521c6c2c8810f1d620a42006c003001a05c43af87670ed2243436e871b0b121a242b280db05aa14140e6894082e3281c2df8164807f02544348001041a11ac01f816d00060e940b8416581b6141201fc001041a11bc3e0846b10b600fc04a88690f2606d41418cb481e70004106846b10b611bc3e080f30ff600fc13c81650e9a19d40be816d0ede000a0bec001041a11bc3e0846b17fa216a0b2c001041a11ac42d8095068a21a2079c0f302ca0b943a4882c82cb03cc0b281cd05b503ce0798001041a11ac42d84110d3e1b7412b416580020834237846b006a03cc1cb885b0822095c3a189eb19ca13fa079c0950a9221a201ac001041a1184431846b10b60e2404a886908de1f0442c879301ea1bec01a8e8d03b61cd43a587291912) (ReplayFast.packedGroup 6 0x78414c8efe80670284003816d0146001c04580330012001c026879105620c4c03c404d800e002400984ab0a9217043b4871b0ece1b743af86a50b6a16a415281e10f5602d4443804d0822095c2c480890aca07f427640b5895615242e087650e4a1d7c4868049052e38740cf8a9c81130d240a882fd011204ac14840a383c21f42050c009000e028405140af80ce0432052c3a30505028e1d1808b03c2202c3e888a9052e05fc043801106c601a4132815100ce2d1a050c009000e004c04581e110161f446d688870092272c0cd8644811700843dc82eb0fa101f610380b880f31924096807c80c7042c07681490be60d0420b847d0b050186068805f82422be2009c013000d014647f86950d2605dc49388f7076e304c60b8f7717e20872009c1e1002500ae16f831904f1009e0dd8027054600ac2cc8465116500ae0dd8133004e2222010c2e905da202a004c07f004200ac004800700a206c40f088770fa222f476e86eb0a6e0a0439587250d0e19d43b28745140e38142e9859b0b221e442b3840d05620c341dc820b0c2e08dc347806280a301440f087d100be1e44188862080bf153443b87ab117a16fc25585a905561d7c3b587671c92245432886dd035206f4467859d0b3617bc28e812b04d1014618c81e10c41010625280c5002a138a015c00700420784181816c80130024010802b0082221c45e86eb0e4a1d1412e404183c2001a015c0510172001c00480510042153416f834900be10440f087ab117a36b4454802b01ba05c41888e4d0ebe1d943b387690f22118c48a85170e4a1b7438d88b10d1613f42c4847f084a0764020405f83c2221a028c00700a200840b68077038101460b6800713ea1c943b280510b7e008402ec077117901464fa87250e8a1d942a68009000e05fc010803305d2078444388bd068a238c137879105620852026c887068a22f2004c009000e33e4019c0771015008613880068037060c081400983ce1534003800903c20ba408288770f56006c0b6810f117a16fc3af8765122a1c9427f84fd033e06a424588a9038e145c20a401b83c200244fa87250eca16fc009c271117900460438126801309c4174817f03c222f4004816d063200ca004c54d037627d439283370eca02cc0c581271151001e000802100220024003854d050a0f6c1428e551111001e004801b00420044003804d0a9a0a14028820d07be004a028c42904da04f2026c011050a1534004801b0042001c4ef801387b622f2004c011001201e41fa88868013004400380210036013403c87d100260834028879106362a8400d80110042013403c87d10026083402887910636230c35a863f0166002431488b1076a17b44b3819d080e0a7c18340518fa2230c35989eb050a153458088b108be014458984410b8a0dac167819f0a01014614287d1160222c422f88c30d6e1b74359864b0d6224343d588770a9a02cc0048459031201840b48591190204d423d8136809b0044142804d02c63954443404d80220a142a6801b000e0b8c010804d041a0374693836b059a067c5028350809b277c43b87ab16a60c6c3c8807f050a0d4435b86dd0d6627ac32586b1122a1a9415584a50a9a13fc46784fd035206f40b4859b06ee159c05080bd04b500de52a80ae80430084003800100360c7401b8013038a083201bc31d056a079c051814b001100ce0f389a501b22992010c01b000200440038021006617a406d82ad0c6604643c88a990fa6256c4594033803600840088001000e079c4d2802b02321e440198a99117900ce00380db03e100ae27c8b528043000400882850a9a0834009802104da1f4a010c20d003600040088285000e036401081190f2200ac45e84a314c100ae0f389a513be392c08f82731111008600d800703ce269413c401b802205b40dd81dd000100460008011003600ac198831f0f220aac0b68f4f069e279c691820d0d621acc35b802103ea058c48686a511be1b7443b892511e202cc06680bb03560c84026888f032e22c40c68037006609ec303808b04b2163417d840d090901364f38021069e1acc46f88f11a46149402681db058901361a786b311be249405d83210d6e1b7435886a504020be4097812b0b0600ce53d81168057000400d8011000e00cc05a8147001213dc1e6814703ea05b40018301001213dc44783b5009a01443c8834f12b60aac35888b1121a117c015405183ea05b418080a5059e00241da849b028e000c27b888f009a171c29d80b300be17b402e829f0252259c1498407048e22c402880f50c5218d431b863b121a1bd432a864b0dba35a416d850b089e050a026c1c9009a0b4c0c98b10816b083400980be8067000400d8011000e00140b682a3016a0e6c7a7820d02c621dc3d58b270e3e1cac3a680f90b8e223c29280c10f220d3c35886b31a461a9446f81d911e20aec0df80bb0f1200ca060c5c7096e03040b189ca81f3058c29d84810b8613f44e5836b151210ec4d8811d0236221c1028a2b04de132205ac011000a05b400b8c0a8037000400d801100fe02d405fc0790fa102d60088329017e0c940a385c700f2021c21484811ada02d454440bf800e098c0088329000208340b6851900f23bdc2e387ab10ee14ec2af8e971df61e4469181d90226221c05f88b113460b4c59d89e6817f348c0ec839b0546))) (q (q (ReplayFast.packedGroup 6 0x1c01f80b9001a08240008009014e003c011c1d31111003e003800d04120004208800f0bc22f9a007c54d02ea001a004c00704120004006800f0012168c01184770c860b840b64009804e33e4013800f085200340158399000e082400086430bc20b843d78879001205b2013c00704120004007800d016a01dc01382e10172276c2f0803111660d4c3e94027800e15b41cc854d015205b2007c007001e168c56e87650e4a1bac006800704120004007802303da168c0158add0ed21c6c3b586510c121d7c1cc854d09560c5417080b913b6059c0138eab1149009e37a836909560d744b785a3075e1bc45a080c5034e107c464811100b636f461a813f041e196a011c0070b462b743b386dd0eca1c943af896f122a15342b68e49181a30744ae8cd701fa39f427e828704620f4432c83e2801f0034053800d000e0824000800f176207b401584a5004e05b417085e106120cb40628022804f183c007402380da22ca007c00d000e0824000802b001e0b8405c808d0bc2276c45588b3094a2752007c00d000e08240008023005615340b68065004e003c406402785d6005c0138508815306ec4fa8e750eb21c8420b840d04ea24544b7895d1aee03f42778033071623f466c4023801a001c10480010bc221e4455866302da001c0068209000215340118791044e067c04e84ff04ea0a1c3908725122a25bc3a2895d0a42294a011c00702f6008c05e404b818a12c400385a315ba1dac328875f0d4a012a039c0a9000d003600680070b462b743d58877014a01fa006c007017e06c42a68281013a302a004c281036215345a482a30012352c0068693019a02ec3428605035a06842f540098a9a06c41408d4b0d0a08ec02d823504fe06b43548b4905462d5447e800d0d1a1a4c0e881cf121a23dc5d78009044219ec33f85f300e60efc07b813102ae189a05fc8bd000e0824000803f064e188205ec2ab000e16bc2a68acd02f6149c3b8877503b2197436781c68057001c01585a30412000405f80bd08ee05b406d82e10a0a187c32140bd800e16f405f800700560824000854d062a0c641708077017227a44ed80bd01b2229466180dd8f22391411340d98b460824251825f0ebe1dac3b287690dea1bb438d8b411752332466280d912de1a942d182a7145e0aac038c4cf00e1036600087911c7e089a05fc0070056257c0158007041200040098314814b001c3b386dd0eca1c943af896f122a168c2a6856d1c3a3074467858b0b1213bc07f402b800e082400080a5007e036c01582e1017e190c2828cb9017100ae0038209000200fc05288bd03e622c401580830fa102d632182eb14310046405808b0fa205fc00840a5816a029c0038209000200fc05a8077017e02e418482e117620cb42f088b3083a029400340bf800e082400082e1063227a43998007041210ac00040bd947e18ca05ac0070412000401f85bd0025029630987230ded023e4b788d0811b0ad404680770b621f4a046c10f117901a6558837d05462be45aa869503a2073c554816a80cb005c455403f80fe05b40dd80070a9a39d42b684ff0eb2105c206872104ea24544b7895d01fa1512019c6c30d8e0fe418785ab09ae3072018c2dd047100664b7890d0c5600fc26c401386321882004c153000f00cc03480130012006400180a5000e0c8c0188065043212ac2a4810501662e7444380890c5218dc31f89eb123617fc38b81b70119022645485151161019600c80090006001c0098033014a01a443b80650f220ac424d830c80cb0aac05e8b248063152400187ab10ee03146d682170c62155444388b10c6e1c54085893b119203a426580650f220ac4186803104ce0fb2034c0a50066002400c8003002601a405f88a880d3002400c80db011e002400c800301b6001c19180c106c201a41af83570d2e004c01980a5016a16d406c80310586022417b822d00ce158412640d981b601a4001864d03ae123c0ac40c18d5e0b1a05fc0bf045e1e4205fc549094639a438a8cc90d36079c08285a904be1d943928af30a723a9c27f80b3033e098205ac003017e22a405a80db028102fe0ea8549094639a434d872f0cda07dc0fc81d50466000c43b89cb045e06243c8851b0a6102d615585a90a9202d205ec1d50ebe1dac3b28767121a19d439286dd05b102d60018a9b0d3627ac48d84fd04be16e41b588a90926036c22140a5800e002400c80a38646000c310406589462efc38a893b0b522c944d581eb1cae1dac1be8651198e069c20d861100c900ce0048301003305b401980190026013625585490b820abc3b54019809a0062050c549036a390200cc009000e0e8c0198013014200643c882b1014a02d200cc54907460d242d482a511c61d7c3b587670ed22434352811512ae1b7438d80a3016a05e40c0802d03c21eac12982a500ae320405b80c7057206ac00c8534816b0d8c0f082971015028e1d181510a3a019c0c0812901d602cc02b40a1806602843c8800906721b9c0048339000e0bac4e54019882e024c00c82d48143004c2a488e30ebe243408080130a92238c3b589570b960a9415c81ab00d61d7c08a85ef0ed21c6c3b386dd0d4a24342d4800700120d2464082bd012609a400c82d681130a7416182f7005a04e474b4033806605b40da8013009a12ac03cc5491b2901360098009000e) (ReplayFast.packedGroup 6 0x25bc4f184d9047a23440e780ed172a053401c828d09e219cc0fd405b800e16bc0ad82ab00de19ac37487130e4218345d48f7704d214fc1fe84cf0345016621480250026012c0828877036a01ec151806915622be4146837d00a31a34486847280970094004830102da10a4009804b00c201fa025c009060205b40038429004a004c53187ab10ee01540288efb0f2232e402588df13d633ca025c0070ee2012c31540518852009400988770f560024180816d00a2015602a800680a30024180816d054610a4012801314c60ae43468695121a1c6c5ac84eb0097221c3e880070996134c45884af091101160da8078807f056409d8090806f136462380f2806706bc60088d90542116a013c1ab004e001a018c009000e15b44678092805f0024042402d801210ec06783ef049d007e1048000800b001c00280130b46007c05c87fd0f0620143dc854902da097c065875f0c363334753896f037e06ac1bb841f0842009e11e857e803f007c0038009000600141048001002605b401687cb10e21e7c2a485a3006210440138761092e129c01780c7016e21bc2b4821d064213fc3908083084d00be3cf800710e21d842538497005e111401985710ad20ee41fc86c3071e00dc18780f1132900de01d8bb5037100ce2088549000e168c2c48bc30e81009e2088549000e168c0134031803e001c0048003000a0824000801302da00b43e582eb1102276c017c00701062292016c549000e168c1d7825f01961d7c3b58767199a3a9c4b786090dba0d941bb841f180230ec1a08dbd0b9d007e00380130b6a0c12009c007041200045e080090026000c0b6801f002e2f9a00fc0090026000c0b68007041200041758005005a22ac3e9801f1e1e2724056401f8012000c0b687d300020bac14b83a3003e00ba010c03b0041007e20880070ada20d429d839901960024151801f033e270a017c889000e0bac04189db116500b600382090129004e0098c0a8043044433c83aa802722a400287d10f5621dc0038209000215b401083710822272441a801302da032c02b82a912ae0262010c007117a15b40048209000200143e888a90f5621dc14b8021005a01f40b6402d894a03141518051129e06ac0174021800e15b43e88009117a0cac3d58877002605b406582a301060144458819f037e06ac08480210f2208ac77b8e970276124433084dd015606041ad802d044a0c2a017c4a5005e2e4c21c8c13093a071c39b89150c121a8c3a08154805f1ba437986ef0dda245430486dd0e2e233c0314021800e15b42d7854700421dc43ba84a10cba1b3c2be4021800e15b42d785470ee21dd4475865d0d9e0cd2002c0070412000400285b50b46008440588050a92097c06f875f1b5207b2010c007000a08240008021005e00c443f8549000e168c6d6825f0ebe25bc0038a3d095e1172018c073000900be00288a9004b01fc00385a30a92367c12f4005800e08240008bc100fe0014011c0a711510016011800704120004004800502da00841b8802f082215b441a8d8d0a9614f401283670bc200c42528abd0dd21bb448a8717119e0d741f184e88063002414b800502da0e8c0bf836300621e4402180670c8e1cca018c371000e15b42088d8d06ce009441a853d0a9616bc0bd854703b21dc447589eb05660954073402f80460dc400382090002002414b8399000a05b401088bd040a104401880d1094a2af466586ef005e23dc4a5403186560a5c0bf8363006e00bc02283ab00861b243c8896f0289008e003820900022f040038209001e00240188023000e0824000829700920e540f680b0806322a40b188aa8047001c104800f000e08240008009052e00140b680210092008c23889a3117a1074269809b05460cac1fb817f0b5e0d8c3c8803700860ec405740238092001c104800100120a5c002816d0042008c06880330a3e377c4eb819f013600c415b4033800e0824000802100461294004800502da034414b809b116200c40cf81ff039a2d8c397873111d61dcc57e80588063001c10480010042008c004856d000a05b4015853b0062147c45e832b00661e445078081032a00b402182250616171c246890e806729243b685468063012400382090002002414b89d714561b8a015c0070ada13fc04e87210e4a24544b787451aee03f44ae895509de294c1c5840d082e00ca011c00100120a5c00383a302fe19240078049024a00dc0b9851f1396070c06a833905fd003e0718886801b278c61b80d28013001c2de800f000e00fc006820900020b8401181710ece1b7403b80b900121534156802b1b6e01fa015c20900020b8444181df1d560592013c56d19ad008e00780231b5a1e7c4388411007e02e40068007041200042a68761092e129c06e85a3145e2b9c66b84d7050e36f2011c00f0b6a002444083eb0a9a001c00785a304be1da438d87650dda1d7c4b7800910da1e5c01f80b9001a082400082e1014a117459b80230f8a33245d480270f22089c18882cb033e02cc4d483b708a60df46de8c350cb6083c10980ee804f153400385a304be1da438d8cc90ebe25bc3528a2f0556012c03840239d3e12ba007c03f0172003400380090a9a003c10480010046104403b82ad0726009c2f080310fa622cc3c884d30b5e37d467681cd0aca0f9a013c0231ae2035c0728706801f)) (q (ReplayFast.packedGroup 5 0x241d1800301b60304458844306c22c4c0b7400d802200740048033006a14ec051816d001e003400b87aa801f001c1528acd0c161de420b89570d4601ac135400d8012007400a8033000e00440518cc3006a15742af853b02da0a942da81050692000401b800f0822003434686c90e261c843a0806b04ae00843bc86a3005d008600384110b1215a42c882570002002461e88d109e20a441fd884707b23982006c411000e16bc004890d0d4a25bc64089e309b230dc31588d1047a03b426583cd162204a4637818f0f1200342bc80c70041003e1a4800e806f02d404440198b6a0d242f0800f003222c201ac01d0012005419283a30b8d00ce1a48791012a3bea017c9e305820afa012c1ab052900760088007004a00cc45e8be7005e007466188b308c2041a019c07300fd00960008009000e1e7c45588a9000a168c00180470a9206d415180a100de0a240228497094e00946e881b30d3611ca012c0070d1a1a4c4b788f70a9e305c1fc4011802201fc01287d3000e168c00485491b3e0bc2012c07700470c14003401183de00541928009060205b41d1800702fe021c03b815f007e00d43c888b10b8e2e1429d8481047e091412187790ee22a24125895713d607a400840158b6a00040114013851a0a2401e8dc70e99002e02e87d2800300042148025002600240058003008e2ac41be8365019606d4151806915f20a3402840018016001c10480010bc200240058003008e10a40128013000e082400087af10f21f4c02a888903c607b2005c037009610a40128013173e221c00380c5094a01b445887ab10ee002c2d782ab197201bc00c863500b60694223400b88520094009804b006e1294062800700da22c45cf888700661eac43b8039001606940208afd0029010637486f30c12032200ac1a5036e03142528009000e00541db8433008212742f985970ad219ec037821b0a5a111a019c0070e422454538839100c1002e01980591e36002a019cc17018a12940038afd09fe1ba4379854b0c1200ca030c72b0e52182438d8e1102150166062800707fa002c37486f311b218240d7854e8017305c06284a5000e002465483b7086601041df8597039e19fc037821f0016064201cc0071826023c3744037809604140048007085208240008025117a1eac43b801300b205b41178791006e124c74e83610d2100de01c81b7034a00dc3bc87710eee1dd435188eb0e361b740a78289082e088a01bc039034a06dc00385af055601bc004823d11a2018448686a509b200dc076878880c306940db80070dd21d045d4849d0bde0a242a74039800e16bc0ad82ab00de002402d890d0d4a) (q (ReplayFast.packedGroup 4 0x111400a8721003212dc0484019801200044d884870cc10056003856d003e002414b891512de35dc5b184ef0716073436281ff0b06067c015401380fe001c011856d0f5600440b6800d0186005c45880190f22005444380130c6a1a3438987410052368447f8b57119236dc07681ab0a7a15fa00cc00d02da030c00385470eda015a00bc007001a134c2a080f502b900561cc8009000e007c2b6880b052e1eac1048445002a1a34349891512de1b746bb84ef07161b142c1803109ae03c40b08624802b00340b680c3020a002447f819f0456223c0708b128027001c00f800908220034061880b052e1eac104890d00262b0c14d871f0e3200ec4ab82a70dba23fc120819f0a7608ac4478660802725bc486800d01860a8c004849309521264330853b002618dc46f806b11fe05f40134013921a104400680c3000e0a8c10480010012042c08882a11b4203b401d82410e9a255c01288fe8023001c00f800900060c5c191807f19721e440298357012d0036006801f000d0036006800f90ee17840048003008e0a8c003836510f2013c2a4809e801b001c00e800d0012005401985af064a00441d182ab00de32e4661800f02da171c29d8017121a1a944b78019020232044f184d911a208f400981cf01da053200bc68d0e4207a2007c015064a) (ReplayFast.packedGroup 3 0x3801f001e0004005800d000e00244548003008e00140da84c7014d002e03f801102da001c00f801300ee002c2f0800d000e06d426387d30186017a005c007003e1784003801f001a005400585a31b3e2c8a00ac007003e01dc006804d002e203403a88b2802701fc008816d000e078c03f8007003e0024405829700460cac009808b0fa2005444382051ae222c423189cb0386225c1148199111e00b200ac0130fa2001c00f808b00fe0024011880b009200543c8817b039a19144e54015800226c40048007003e0cac03f80150036010c2ba40158012001c00f832b0732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h31 h44 h48 h50 h52 h56 h58 h59 h60 h64 h66 h73 h113 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3988,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1018,(R u101 (R u71 Z1988 71) 101),Z3332⟩,⟨⟨(R u71 Z330 71),Z4105,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1195 56),(R u37 Z2285 37),Z3525⟩,⟨(R (R Z540 u73 73) u91 91),(R Z1472 u30 30),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3742⟩,⟨Z798,Z1749,(R Z2856 u120 120),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4009,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1049 u5 5),(R u57 Z2074 57),Z3388⟩,⟨⟨(R u71 Z368 71),Z4130,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1233 u120 120),(R u48 Z2340 48),Z3578⟩,⟨Z595,Z1536,(R (R Z2694 u114 114) u120 120),Z3775⟩,⟨Z865,(R (R Z1839 u44 44) u52 52),(R (R Z3102 u122 122) u123 123),Z3922⟩⟩,⟨⟨⟨Z162,Z4033,Z162,Z162⟩,Z1115,(R (R Z2167 u105 105) u122 122),Z3443⟩,⟨⟨Z451,Z4167,Z451,Z451⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2374,Z3635⟩,⟨Z670,Z1594,(R u56 Z2757 56),Z3826⟩,⟨Z885,(R u101 Z1889 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3945⟩⟩,⟨⟨⟨Z267,Z4070,Z267,Z267⟩,(R u71 Z1158 71),Z2252,Z3495⟩,⟨(R (R Z487 u66 66) u73 73),Z1433,(R Z2429 u112 112),Z3672⟩,⟨(R u7 Z716 7),(R u128 Z1651 128),(R (R Z2800 u114 114) u120 120),Z3874⟩,⟨Z947,(R u37 Z1915 37),(R u128 Z3303 128),Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3994,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1022,Z2011,Z3339⟩,⟨⟨Z334,Z4112,Z334,Z334⟩,Z1199,Z2299,Z3536⟩,⟨(R (R Z568 u16 16) u44 44),(R (R Z1496 u89 89) u125 125),Z2594,Z3752⟩,⟨Z811,Z1773,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4016,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1056,Z2117,Z3395⟩,⟨⟨(R u1 Z389 1),(R Z4137 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1245 57),(R u48 Z2344 48),Z3593⟩,⟨Z599,Z1540,(R u37 Z2710 37),Z3782⟩,⟨(R u50 Z871 50),(R (R Z1843 u44 44) u52 52),(R u57 Z3112 57),Z3930⟩⟩,⟨⟨⟨Z187,Z4054,Z187,Z187⟩,Z1124,Z2188,Z3451⟩,⟨Z455,(R (R Z1336 u89 89) u122 122),(R Z2381 u112 112),Z3652⟩,⟨Z679,Z1606,(R u56 (R u50 Z2764 50) 56),Z3830⟩,⟨Z901,(R u101 Z1896 101),Z3211,Z3950⟩⟩,⟨⟨⟨Z293,Z4077,Z293,Z293⟩,(R u71 Z1172 71),Z2259,Z3503⟩,⟨Z493,Z1437,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3707⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1677 1) 37),(R u56 Z2808 56),Z3878⟩,⟨Z971,(R u101 Z1934 101),(R u128 (R (R Z3316 u112 112) u120 120) 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3999,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1028,(R u56 (R u48 Z2028 48) 56),Z3372⟩,⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1203,(R (R Z2325 u105 105) u125 125),Z3566⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z1527,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3757⟩,⟨(R Z833 u49 49),Z1799,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3908⟩⟩,⟨⟨⟨Z153,Z4022,Z153,Z153⟩,Z1077,(R (R Z2138 u44 44) u58 58),Z3424⟩,⟨⟨(R u1 Z405 1),(R Z4144 u60 60),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1253 57),Z2348,Z3614⟩,⟨Z612,Z1544,(R u113 (R u101 Z2732 101) 113),Z3787⟩,⟨(R u50 Z877 50),Z1861,(R u57 Z3123 57),Z3936⟩⟩,⟨⟨⟨Z247,Z4060,Z247,Z247⟩,Z1128,(R (R Z2195 u44 44) u59 59),Z3458⟩,⟨Z459,(R u27 Z1355 27),(R u48 Z2386 48),Z3658⟩,⟨Z696,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R u56 Z2768 56),Z3835⟩,⟨(R u27 Z922 27),(R u37 Z1906 37),(R (R (R Z3234 u31 31) u59 59) u64 64),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4085,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1183,Z2269,Z3512⟩,⟨(R u27 Z499 27),(R Z1441 u91 91),(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3713⟩,⟨(R u71 Z746 71),(R u50 Z1726 50),(R u56 Z2815 56),Z3882⟩,⟨(R Z991 u28 28),(R u101 Z1939 101),Z3321,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4005,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R (R Z2058 u112 112) u120 120),Z3382⟩,⟨⟨(R u71 Z363 71),(R Z4126 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1220,(R u48 Z2333 48),Z3572⟩,⟨Z586,Z1532,Z2681,Z3761⟩,⟨(R u65 Z849 65),Z1818,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3916⟩⟩,⟨⟨⟨Z158,Z4026,Z158,Z158⟩,(R Z1100 u30 30),(R (R Z2143 u44 44) u58 58),Z3434⟩,⟨⟨Z444,Z4160,Z444,Z444⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2362,Z3618⟩,⟨Z629,Z1582,(R u113 (R u101 Z2745 101) 113),Z3801⟩,⟨Z881,Z1868,(R (R Z3179 u58 58) u64 64),Z3940⟩⟩,⟨⟨⟨Z263,Z4065,Z263,Z263⟩,(R u7 Z1141 7),(R (R Z2220 u105 105) u123 123),Z3477⟩,⟨Z478,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2408,Z3665⟩,⟨Z701,(R u128 Z1641 128),(R u50 Z2772 50),Z3861⟩,⟨(R u27 Z932 27),(R u37 Z1910 37),(R (R Z3263 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4099,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 Z1189 56),(R Z2274 u112 112),Z3519⟩,⟨(R u27 Z509 27),(R (R Z1468 u30 30) u31 31),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3719⟩,⟨Z787,Z1730,Z2843,Z3886⟩,⟨(R (R Z995 u28 28) u52 52),(R u37 (R u7 Z1962 7) 37),Z3325,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3989,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,(R u101 (R u71 Z1997 71) 101),Z3333⟩,⟨⟨(R u71 Z331 71),Z4106,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1196,(R u37 Z2287 37),Z3528⟩,⟨(R (R Z545 u73 73) u91 91),(R Z1473 u31 31),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3745⟩,⟨Z801,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u56 Z2863 56),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1050,(R u57 Z2076 57),Z3390⟩,⟨⟨(R u71 Z369 71),Z4131,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u27 Z1239 27) 57),(R u48 Z2341 48),Z3579⟩,⟨Z596,Z1537,(R (R Z2695 u114 114) u120 120),Z3776⟩,⟨Z866,(R Z1840 u44 44),(R u57 Z3106 57),Z3923⟩⟩,⟨⟨⟨Z164,Z4050,Z164,Z164⟩,Z1118,(R (R Z2168 u105 105) u122 122),Z3445⟩,⟨Z452,Z1326,Z2375,Z3644⟩,⟨(R Z674 u16 16),Z1595,(R u50 Z2758 50),Z3827⟩,⟨Z891,(R u101 Z1891 101),(R u128 Z3198 128),Z3946⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4071,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1163 71),Z2253,Z3496⟩,⟨(R (R Z488 u66 66) u73 73),Z1434,(R Z2430 u112 112),Z3674⟩,⟨(R u7 Z720 7),Z1653,(R (R Z2802 u114 114) u120 120),Z3875⟩,⟨(R Z964 u91 91),Z1931,(R u128 (R (R Z3311 u112 112) u120 120) 128),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3996 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1023,(R u48 Z2022 48),Z3351⟩,⟨⟨(R u7 Z335 7),Z4113,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u56 Z1200 56),(R u101 Z2304 101),Z3545⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z1497 u125 125),Z2613,Z3753⟩,⟨(R u1 Z814 1),Z1787,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1058,Z2124,Z3397⟩,⟨⟨(R u1 Z392 1),Z4138,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u48 Z2345 48),Z3595⟩,⟨Z602,Z1541,(R u37 Z2716 37),Z3783⟩,⟨(R u50 Z873 50),(R (R Z1844 u44 44) u52 52),(R u57 Z3116 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4055,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1125,(R (R Z2191 u44 44) u59 59),Z3452⟩,⟨Z456,(R (R Z1337 u89 89) u122 122),Z2382,Z3653⟩,⟨Z685,(R (R (R (R Z1627 u16 16) u28 28) u30 30) u31 31),(R u56 (R u50 Z2765 50) 56),Z3831⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1901 101),Z3225,Z3951⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4078,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1175 71),Z2263,Z3508⟩,⟨Z494,Z1438,(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3708⟩,⟨(R u71 Z740 71),Z1712,(R u56 Z2810 56),Z3879⟩,⟨Z973,(R u101 Z1936 101),Z3317,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4001,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1030,(R u48 Z2029 48),Z3373⟩,⟨⟨(R u7 Z344 7),Z4117,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1209,Z2329,Z3568⟩,⟨Z574,Z1528,(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨(R u65 Z840 65),(R Z1813 u97 97),(R u57 Z2924 57),Z3909⟩⟩,⟨⟨⟨Z155,Z4023,Z155,Z155⟩,Z1095,(R (R Z2140 u44 44) u58 58),Z3427⟩,⟨⟨Z440,Z4145,Z440,Z440⟩,(R u57 Z1254 57),Z2349,Z3615⟩,⟨(R Z621 u5 5),Z1545,(R u101 Z2736 101),Z3789⟩,⟨Z878,Z1865,(R u57 Z3124 57),Z3937⟩⟩,⟨⟨⟨Z258,(R Z4062 u60 60),Z258,Z258⟩,Z1129,(R (R Z2217 u105 105) u123 123),Z3460⟩,⟨Z460,(R (R (R u27 Z1362 27) u28 28) u31 31),(R u48 Z2388 48),Z3660⟩,⟨Z697,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R u56 Z2769 56),Z3837⟩,⟨Z924,(R u37 Z1907 37),(R (R (R Z3236 u31 31) u59 59) u64 64),Z3958⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4087,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,(R Z2270 u112 112),Z3514⟩,⟨Z500,(R Z1442 u91 91),(R u121 (R u113 Z2525 113) 121),Z3715⟩,⟨(R u71 Z748 71),Z1727,Z2817,Z3883⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z1940 101),Z3322,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4006,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1044 u5 5),(R (R Z2061 u112 112) u120 120),Z3384⟩,⟨⟨(R u71 Z365 71),(R Z4127 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1222,Z2335,Z3574⟩,⟨Z587,Z1533,Z2682,Z3762⟩,⟨(R u113 (R u65 Z853 65) 113),Z1819,(R u128 Z3095 128),Z3918⟩⟩,⟨⟨⟨Z159,Z4029,Z159,Z159⟩,(R Z1102 u30 30),(R (R Z2164 u105 105) u122 122),Z3436⟩,⟨⟨Z446,Z4161,Z446,Z446⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2365,Z3619⟩,⟨Z635,Z1583,Z2753,Z3806⟩,⟨(R u50 Z882 50),Z1869,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3941⟩⟩,⟨⟨⟨Z264,Z4067,Z264,Z264⟩,(R u7 Z1145 7),(R Z2221 u123 123),Z3479⟩,⟨Z479,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2420,Z3666⟩,⟨Z702,(R u128 Z1642 128),Z2773,Z3866⟩,⟨(R u27 Z935 27),(R u37 Z1911 37),(R u128 Z3291 128),Z3962⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4101,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 Z1191 56),Z2276,Z3521⟩,⟨(R u27 Z512 27),(R (R Z1469 u30 30) u31 31),(R u50 Z2560 50),Z3721⟩,⟨Z790,(R u50 Z1731 50),Z2850,Z3895⟩,⟨(R (R Z996 u28 28) u52 52),(R u37 (R u7 Z1971 7) 37),Z3327,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1020,(R u101 (R u71 Z1999 71) 101),Z3335⟩,⟨⟨(R u71 Z332 71),Z4109,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u56 Z1197 56),(R u37 Z2291 37),Z3530⟩,⟨Z546,(R Z1494 u89 89),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3746⟩,⟨(R Z808 u112 112),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u56 Z2869 56),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4014 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1051,(R u57 Z2080 57),Z3392⟩,⟨⟨(R u71 Z370 71),Z4132,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1242 57),(R u48 Z2342 48),Z3589⟩,⟨Z597,Z1538,Z2700,Z3778⟩,⟨(R u50 Z868 50),(R Z1841 u52 52),(R u57 Z3110 57),Z3924⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,Z1121,Z2170,Z3446⟩,⟨Z453,Z1331,(R Z2378 u112 112),Z3645⟩,⟨(R (R Z675 u16 16) u30 30),(R Z1604 u91 91),(R u50 Z2760 50),Z3828⟩,⟨Z892,(R u101 Z1892 101),(R u128 Z3200 128),Z3948⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4074,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1167 71),Z2257,Z3500⟩,⟨(R (R Z490 u66 66) u73 73),Z1435,(R Z2432 u112 112),Z3701⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),Z2806,Z3876⟩,⟨(R Z969 u91 91),(R u101 Z1932 101),(R u128 (R (R Z3314 u112 112) u120 120) 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1025,(R u56 (R u48 Z2025 48) 56),Z3352⟩,⟨⟨(R u7 Z338 7),Z4114,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u56 Z1201 56),(R u101 Z2311 101),Z3563⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1498 u89 89) u125 125),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3754⟩,⟨(R u1 Z817 1),Z1788,(R (R u56 Z2883 56) u64 64),Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4019,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1075 u69 69),Z2126,Z3412⟩,⟨⟨(R u1 Z396 1),Z4139,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 (R u27 Z1250 27) 57),Z2346,Z3596⟩,⟨Z605,Z1542,(R Z2722 u49 49),Z3784⟩,⟨Z875,Z1848,(R u57 Z3117 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4056,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1126,(R (R Z2193 u44 44) u59 59),Z3454⟩,⟨Z457,(R (R Z1338 u89 89) u122 122),(R u48 Z2383 48),Z3654⟩,⟨Z689,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u56 (R u50 Z2766 50) 56),Z3832⟩,⟨Z917,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z3232 u59 59) u64 64),Z3952⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4079,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1177,Z2264,Z3509⟩,⟨(R u27 Z496 27),Z1439,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3710⟩,⟨(R u71 Z742 71),Z1723,(R u56 Z2811 56),Z3880⟩,⟨Z976,(R u101 Z1937 101),Z3318,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4002,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1032,(R u56 Z2030 56),Z3375⟩,⟨⟨(R Z360 u16 16),Z4122,(R Z360 u16 16),(R Z360 u16 16)⟩,Z1210,(R u48 Z2330 48),Z3569⟩,⟨Z575,Z1529,(R u113 Z2632 113),Z3759⟩,⟨(R u65 Z843 65),(R Z1814 u97 97),(R u57 Z2925 57),Z3910⟩⟩,⟨⟨⟨Z156,Z4024,Z156,Z156⟩,(R Z1098 u30 30),(R (R Z2141 u44 44) u58 58),Z3432⟩,⟨⟨Z441,Z4146,Z441,Z441⟩,Z1288,Z2354,Z3616⟩,⟨(R Z625 u5 5),Z1546,(R u113 (R u101 Z2738 101) 113),Z3791⟩,⟨(R u50 Z879 50),Z1866,Z3158,Z3938⟩⟩,⟨⟨⟨Z259,Z4063,Z259,Z259⟩,(R u7 Z1135 7),(R Z2218 u105 105),Z3463⟩,⟨Z462,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u48 Z2389 48),Z3661⟩,⟨Z699,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u50 Z2770 50),Z3841⟩,⟨(R u27 Z926 27),(R u37 Z1908 37),(R u128 Z3245 128),Z3959⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4093,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u56 Z1186 56),(R Z2271 u112 112),Z3515⟩,⟨(R u27 Z503 27),(R Z1445 u91 91),(R u121 (R u113 Z2529 113) 121),Z3716⟩,⟨(R u71 Z749 71),(R u50 Z1728 50),Z2821,Z3884⟩,⟨(R Z993 u52 52),(R u101 Z1941 101),Z3323,Z3980⟩⟩⟩,⟨⟨⟨⟨Z61,Z4007,Z61,Z61⟩,(R Z1046 u5 5),(R u57 Z2067 57),Z3385⟩,⟨⟨(R u71 Z366 71),Z4128,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1225,Z2336,Z3575⟩,⟨Z588,Z1534,Z2683,Z3763⟩,⟨(R u113 (R u65 Z856 65) 113),Z1825,(R u128 Z3096 128),Z3920⟩⟩,⟨⟨⟨Z160,(R Z4031 u60 60),Z160,Z160⟩,Z1108,(R Z2165 u105 105),Z3437⟩,⟨⟨Z447,(R Z4165 u60 60),Z447,Z447⟩,(R (R Z1312 u28 28) u58 58),Z2372,Z3620⟩,⟨(R (R Z647 u69 69) u73 73),Z1588,(R u56 (R u50 Z2754 50) 56),Z3808⟩,⟨(R u50 Z883 50),Z1870,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3942⟩⟩,⟨⟨⟨Z265,Z4068,Z265,Z265⟩,(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),Z3481⟩,⟨Z482,Z1431,Z2421,Z3668⟩,⟨Z703,(R u128 Z1647 128),Z2788,Z3868⟩,⟨Z940,(R u37 Z1912 37),(R u128 Z3294 128),Z3964⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4103,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,(R u37 Z2278 37),Z3522⟩,⟨Z515,(R (R Z1470 u30 30) u31 31),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3722⟩,⟨Z795,(R u50 Z1732 50),(R Z2853 u120 120),Z3896⟩,⟨Z1010,(R u37 (R u7 Z1973 7) 37),Z3328,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1021,(R u101 (R u71 Z2000 71) 101),Z3337⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4111 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1198 56),(R u37 Z2296 37),Z3534⟩,⟨Z548,(R (R Z1495 u89 89) u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3750⟩,⟨(R Z809 u112 112),Z1765,(R u56 Z2875 56),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4015,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1054,Z2086,Z3393⟩,⟨⟨Z386,Z4135,Z386,Z386⟩,(R u57 Z1244 57),(R u48 Z2343 48),Z3591⟩,⟨Z598,Z1539,(R u37 Z2703 37),Z3780⟩,⟨Z869,(R (R Z1842 u44 44) u52 52),(R u57 Z3111 57),Z3929⟩⟩,⟨⟨⟨Z185,Z4053,Z185,Z185⟩,Z1123,Z2185,Z3449⟩,⟨Z454,(R Z1335 u89 89),(R Z2379 u112 112),Z3651⟩,⟨(R (R Z678 u16 16) u30 30),(R Z1605 u91 91),Z2762,Z3829⟩,⟨Z895,(R u101 Z1895 101),(R (R Z3209 u122 122) u125 125),Z3949⟩⟩,⟨⟨⟨Z287,(R Z4076 u60 60),Z287,Z287⟩,(R u71 Z1171 71),Z2258,Z3501⟩,⟨(R (R Z491 u66 66) u73 73),Z1436,(R u48 Z2437 48),Z3703⟩,⟨(R (R Z728 u16 16) u31 31),(R u37 (R u1 Z1672 1) 37),(R u56 Z2807 56),Z3877⟩,⟨Z970,(R u101 Z1933 101),(R u128 (R (R Z3315 u112 112) u120 120) 128),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1027,(R u48 Z2026 48),Z3353⟩,⟨⟨(R u7 Z340 7),Z4115,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1202 56),(R u101 Z2317 101),Z3564⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z1499 u89 89) u125 125),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3756⟩,⟨(R u1 Z823 1),Z1791,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3907⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,Z1076,Z2135,Z3415⟩,⟨⟨(R u1 Z398 1),Z4142,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2347,Z3613⟩,⟨Z609,Z1543,(R u101 Z2729 101),Z3786⟩,⟨Z876,Z1852,(R u57 Z3118 57),Z3935⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4057,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1127,(R (R Z2194 u44 44) u59 59),Z3456⟩,⟨Z458,(R (R Z1339 u89 89) u122 122),(R u48 Z2385 48),Z3656⟩,⟨Z691,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R u56 Z2767 56),Z3833⟩,⟨(R u27 Z919 27),Z1905,(R (R (R Z3233 u31 31) u59 59) u64 64),Z3955⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4082,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1182,Z2265,Z3510⟩,⟨Z497,Z1440,(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3712⟩,⟨(R u71 Z745 71),(R u50 Z1724 50),(R u56 Z2813 56),Z3881⟩,⟨Z982,(R u101 Z1938 101),Z3319,(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4003,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,(R u56 (R u48 Z2031 48) 56),Z3380⟩,⟨⟨(R u71 Z362 71),Z4123,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1219,(R u48 Z2332 48),Z3570⟩,⟨Z580,Z1531,(R Z2645 u123 123),Z3760⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1817 u97 97),(R u57 Z2928 57),Z3915⟩⟩,⟨⟨⟨Z157,Z4025,Z157,Z157⟩,Z1099,(R Z2142 u58 58),Z3433⟩,⟨⟨Z443,(R Z4159 u60 60),Z443,Z443⟩,Z1296,Z2361,Z3617⟩,⟨Z628,Z1581,(R u101 Z2742 101),Z3792⟩,⟨(R u50 Z880 50),Z1867,Z3166,Z3939⟩⟩,⟨⟨⟨Z261,Z4064,Z261,Z261⟩,(R u7 Z1139 7),(R (R Z2219 u105 105) u123 123),Z3467⟩,⟨Z465,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u48 Z2392 48),Z3663⟩,⟨Z700,(R u128 Z1639 128),(R u50 Z2771 50),Z3854⟩,⟨(R u27 Z928 27),(R u37 Z1909 37),(R u128 Z3247 128),Z3960⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4097 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,(R Z2272 u112 112),Z3517⟩,⟨(R u27 Z505 27),Z1447,(R u121 (R u113 Z2532 113) 121),Z3718⟩,⟨(R u71 Z751 71),(R u50 Z1729 50),Z2824,Z3885⟩,⟨(R (R Z994 u28 28) u52 52),Z1958,Z3324,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4008,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1047 u5 5),(R u57 Z2070 57),Z3386⟩,⟨⟨(R u71 Z367 71),Z4129,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1232 u120 120),Z2339,Z3577⟩,⟨Z594,Z1535,Z2693,Z3764⟩,⟨Z864,Z1831,(R u128 Z3097 128),Z3921⟩⟩,⟨⟨⟨Z161,Z4032,Z161,Z161⟩,Z1112,(R (R Z2166 u105 105) u122 122),Z3439⟩,⟨⟨Z450,(R Z4166 u60 60),Z450,Z450⟩,(R (R Z1313 u30 30) u58 58),Z2373,Z3632⟩,⟨Z652,Z1589,(R u56 Z2755 56),Z3823⟩,⟨(R u50 Z884 50),(R u37 (R Z1888 u5 5) 37),(R (R Z3183 u30 30) u58 58),Z3944⟩⟩,⟨⟨⟨Z266,Z4069,Z266,Z266⟩,(R Z1151 u31 31),Z2251,Z3485⟩,⟨Z485,Z1432,Z2427,Z3670⟩,⟨Z704,(R u128 Z1650 128),Z2799,Z3873⟩,⟨Z944,(R u37 Z1913 37),(R u128 Z3297 128),Z3965⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4104,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1194,(R u37 Z2281 37),Z3524⟩,⟨Z526,(R (R Z1471 u30 30) u31 31),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3733⟩,⟨Z796,Z1734,(R Z2855 u120 120),Z3897⟩,⟨Z1017,(R u37 (R u7 Z1974 7) 37),Z3331,Z3987⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
