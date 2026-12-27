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
private def s2296215 : Store4 := (node (node (node (node (node (lf 286739) (lf 3288719403) (lf 6241820749) (lf 3359079)) (node (lf 14027202705) (lf 136902151184565) (lf 8389501035) (lf 2031751)) (node (lf 120409073885339) (lf 46734143692805) (lf 210015244730478) (lf 105565196386356)) (node (lf 99517145063587) (lf 663629) (lf 3391797) (lf 139652204838996))) (node (node (lf 581639) (lf 35737416605737) (lf 139103053652125) (lf 3391859)) (node (lf 46732801155093) (lf 104466222637226) (lf 138554371817676) (lf 117657945423896)) (node (lf 6375596055) (lf 963883583378350214) (lf 3252619) (lf 116560715481146)) (node (lf 1035923583015338118) (lf 1531274456545771540) (lf 3375425) (lf 1035923583015338118))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 761937) (lf 3408255)) (node (lf 2080579607) (lf 139101174472885) (lf 202317522370640) (lf 126454307012636)) (node (lf 204817) (lf 12175328519692063703106) (lf 3244303) (lf 13422362691)) (node (lf 8560118009301034123400) (lf 999917878962077846) (lf 3539273) (lf 8560118009301034123400))) (node (node (lf 1695889) (lf 169328347856916) (lf 196819494158374) (lf 12483354682)) (node (lf 119307280490633) (lf 1144019871287591070) (lf 8523833451) (lf 138549740404776)) (node (lf 2751766563) (lf 15906480325) (lf 3178785) (lf 14227767375)) (node (lf 26941055131685) (lf 6241869907) (lf 3490135) (lf 26941055131685)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 6241755165) (lf 3506535)) (node (lf 5570207763) (lf 106115288604825) (lf 68726792478765) (lf 17046757502)) (node (lf 121506572230805) (lf 5167947781) (lf 140203706269886) (lf 13893009460)) (node (lf 1368103) (lf 114912791199944) (lf 3522869) (lf 139652339056726))) (node (node (lf 1630343) (lf 4362477613) (lf 1826911) (lf 3449251)) (node (lf 83417800140907063963435012) (lf 104466155389082) (lf 8523735147) (lf 139648178307096)) (node (lf 12819095703) (lf 44535120453701) (lf 3350935) (lf 138550948364346)) (node (lf 26940786663433) (lf 120960776315076) (lf 3522881) (lf 26940786663433))) (node (node (lf 900812294115631238) (lf 434227) (lf 1925283) (lf 3539327)) (node (lf 84023517438318590189256710) (lf 139100905971885) (lf 1007699) (lf 94569274638376)) (node (lf 1335331) (lf 1794255) (lf 3178773) (lf 15435874371)) (node (lf 58827026571307) (lf 122060220711062) (lf 3391821) (lf 58827026571307))) (node (node (lf 1695903) (lf 846777897163456660) (lf 136904835915945) (lf 13422362631)) (node (lf 972878684850667668) (lf 12953575609) (lf 8255135803) (lf 105564659515436)) (node (lf 29140078370853) (lf 15906480269) (lf 3375401) (lf 15435874383)) (node (lf 103915728511147) (lf 6107586587) (lf 3375457) (lf 103915728511147)))) (node (node (node (lf 2483200005) (lf 8781505959783715651750) (lf 68725718491165) (lf 3285391)) (node (lf 29138736029715) (lf 864792845361676440) (lf 8389501005) (lf 98966247473176)) (node (lf 990878240020267148) (lf 13691846853) (lf 16980582593) (lf 16644472884)) (node (lf 6912548903) (lf 5704933395) (lf 3473719) (lf 16913465468))) (node (node (lf 40133852209157) (lf 3288670225) (lf 6376054815) (lf 3391869)) (node (lf 117110136316053) (lf 103916399665325) (lf 69826438324327) (lf 102265050841116)) (node (lf 253981) (lf 12101424440460528091144) (lf 3482023) (lf 12885549120)) (node (lf 1333088032240467976) (lf 120960574849172) (lf 3211591) (lf 1333088032240467976))) (node (node (lf 42334217805837) (lf 483379) (lf 195720318058532) (lf 10470088732)) (node (lf 1253401) (lf 106115691405471) (lf 16712016089) (lf 11274838056)) (node (lf 11208532131) (lf 1679437) (lf 3227927) (lf 13422420040)) (node (lf 10994736874783114616866) (lf 136903762043081) (lf 3424597) (lf 10994736874783114616866))) (node (node (lf 139273) (lf 103366241058964) (lf 7449976939) (lf 1695879)) (node (lf 1269787) (lf 869299194305118384) (lf 208915598884956) (lf 13892943916)) (node (lf 3557105701) (lf 778319) (lf 3522857) (lf 16912449615)) (node (lf 130303739076749) (lf 14967070875) (lf 3490145) (lf 130303739076749)))) (node (node (node (lf 1105927) (lf 3288719405) (lf 139103053766813) (lf 3457393)) (node (lf 29139004497941) (lf 1414197357163462698) (lf 8389500973) (lf 109961363914776)) (node (lf 1302559) (lf 98530627489893313900199942) (lf 16913465536) (lf 12482797626)) (node (lf 88859811084653856798556166) (lf 51132995624981) (lf 3391803) (lf 88859811084653856798556166))) (node (node (lf 40134926016521) (lf 106114751783085) (lf 1144036915530023070) (lf 3506557)) (node (lf 116560313385109) (lf 139100906021037) (lf 1144045712696983758) (lf 10469629980)) (node (lf 4362313753) (lf 7969930299079227113608) (lf 3227913) (lf 126456722931776)) (node (lf 6789194545579406164104) (lf 1540282755446358038) (lf 3408201) (lf 6789194545579406164104))) (node (node (lf 9961593105864873607174) (lf 3959840787) (lf 1892455) (lf 11543830572)) (node (lf 84122774184073) (lf 140200551866543) (lf 8523849851) (lf 116559507521576)) (node (lf 1400995) (lf 100344827939109294114897932) (lf 3522841) (lf 126457259802696)) (node (lf 129204227498147) (lf 119311307448473) (lf 3359063) (lf 129204227498147))) (node (node (lf 663569) (lf 170427658059798) (lf 15906726059) (lf 14362402902)) (node (lf 10404224882845128286226) (lf 1613893) (lf 139104060407996) (lf 16644407340)) (node (lf 3020201989) (lf 1827023) (lf 3440941) (lf 117661971955796)) (node (lf 8707709976289488486540) (lf 8389369947) (lf 3424613) (lf 8707709976289488486540))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 8389369941) (lf 3408231)) (node (lf 936845489248239752) (lf 101716973658265) (lf 7315742765) (lf 16912449543)) (node (lf 119857371906203) (lf 4899512325) (lf 210015244730462) (lf 12080144436)) (node (lf 99517413499043) (lf 663625) (lf 3424565) (lf 126458199326806))) (node (node (lf 1122439) (lf 26941055115281) (lf 1135028616763703452) (lf 3424627)) (node (lf 29139004465157) (lf 104466222637210) (lf 130307833036972) (lf 126454038577176)) (node (lf 10671579287) (lf 1035941177416278150) (lf 3260675) (lf 117660227125306)) (node (lf 1384489) (lf 1531270608053633044) (lf 3408193) (lf 1384489))) (node (node (lf 110511187435657) (lf 106114751733905) (lf 193520355475536) (lf 3441023)) (node (lf 5838675991) (lf 106115557073053) (lf 202317522370608) (lf 16644276252)) (node (lf 532505) (lf 1695949) (lf 3260687) (lf 1695811)) (node (lf 8560118009301034107016) (lf 122060287959190) (lf 3195211) (lf 8560118009301034107016))) (node (node (lf 1302663) (lf 1387137825643986964) (lf 1612349146650951718) (lf 12885426183)) (node (lf 119309428007061) (lf 1144019321196232862) (lf 8523833435) (lf 139649252048936)) (node (lf 29140078338083) (lf 13758931085) (lf 3309861) (lf 14228774996)) (node (lf 11068532859376786292772) (lf 6241869851) (lf 3359067) (lf 11068532859376786292772)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 8389369885) (lf 3539303)) (node (lf 1812127763) (lf 136902151184553) (lf 1024109) (lf 85772107743256)) (node (lf 121506572181645) (lf 5704818693) (lf 17114833145) (lf 116560312827956)) (node (lf 2751782947) (lf 114912791199888) (lf 3359031) (lf 16644882534))) (node (node (lf 1122313) (lf 3288702993) (lf 6376087639) (lf 3187075)) (node (lf 83418980732527781374738436) (lf 106115557187765) (lf 8523735143) (lf 92369446043676)) (node (lf 14966579351) (lf 44535120453641) (lf 3416479) (lf 139650460008506)) (node (lf 26940786647049) (lf 990910679573102740) (lf 3547567) (lf 26940786647049))) (node (node (lf 24740957921293) (lf 3959857203) (lf 7315431461) (lf 10200743943)) (node (lf 118208171548823) (lf 139100905971869) (lf 1007667) (lf 98967321215016)) (node (lf 2617548835) (lf 1925327) (lf 3195157) (lf 2031683)) (node (lf 32438613270563) (lf 119311441764553) (lf 3440973) (lf 32438613270563))) (node (node (lf 1695919) (lf 103366442524836) (lf 128108608430249) (lf 13422878792)) (node (lf 7969822186296669536392) (lf 12953575601) (lf 2072701) (lf 11543273516)) (node (lf 24741763391493) (lf 1695823) (lf 3408169) (lf 15436734566)) (node (lf 130303739125901) (lf 104576584825608357357961242) (lf 3408225) (lf 130303739125901)))) (node (node (node (lf 4630683653) (lf 1450033) (lf 105181121517887267174711324) (lf 3375473)) (node (lf 46730922074131) (lf 1116998273120764072) (lf 8389500973) (lf 102264782405656)) (node (lf 990895282651873428) (lf 14228750533) (lf 17047716088) (lf 138550545711156)) (node (lf 3154436131) (lf 6107619411) (lf 3506487) (lf 17047683198))) (node (node (lf 40134925950981) (lf 4362477585) (lf 8523603999) (lf 3416479)) (node (lf 117110136348821) (lf 103916399665309) (lf 69826438291503) (lf 105563585773596)) (node (lf 253977) (lf 1477224663142154248) (lf 3514795) (lf 13893107776)) (node (lf 1333091880732508168) (lf 1761367) (lf 3227975) (lf 1333091880732508168))) (node (node (lf 9887797112474236461060) (lf 417827) (lf 23891312676) (lf 11274616839)) (node (lf 1677910037) (lf 140200686117051) (lf 16712016057) (lf 109962437656616)) (node (lf 1351843) (lf 5436448837) (lf 3277079) (lf 13893173320)) (node (lf 10994736881380318601250) (lf 119311441666201) (lf 3473749) (lf 10994736881380318601250))) (node (node (lf 3288473609) (lf 170427658059798) (lf 7315742763) (lf 14227767303)) (node (lf 32437673631771) (lf 565315) (lf 1711436586065690716) (lf 116559775957036)) (node (lf 2751766533) (lf 909391) (lf 3244331) (lf 16913129596)) (node (lf 6936768500368374268044) (lf 122060556427418) (lf 3514795) (lf 6936768500368374268044)))) (node (node (node (lf 73735) (lf 35737416622121) (lf 139103053717709) (lf 3482023)) (node (lf 46731190542357) (lf 1414197357163462682) (lf 68726792233005) (lf 10201194520)) (node (lf 253979) (lf 98531217785703672605851654) (lf 3162371) (lf 109963645616186)) (node (lf 96218610196643) (lf 46734814781461) (lf 3440955) (lf 96218610196643))) (node (node (lf 40134926082057) (lf 106114751783081) (lf 6376104017) (lf 3539325)) (node (lf 116560313417877) (lf 139100906021021) (lf 1144045712696787118) (lf 13892812828)) (node (lf 237593) (lf 8560262138234951729288) (lf 3326221) (lf 16644571200)) (node (lf 8560118009301034123428) (lf 1540278906820018198) (lf 3424585) (lf 8560118009301034123428))) (node (node (lf 1187975) (lf 1482805) (lf 61029808136231) (lf 12080021511)) (node (lf 101715094462613) (lf 140200551866527) (lf 8389615723) (lf 117659019165736)) (node (lf 1351717) (lf 14027432133) (lf 3195163) (lf 16644636744)) (node (lf 129205167038635) (lf 136903762026649) (lf 3408215) (lf 129205167038635))) (node (node (lf 5436219409) (lf 20804059158) (lf 1958123) (lf 15435874311)) (node (lf 10404368998033204142098) (lf 46734412161093) (lf 2089087) (lf 138550008840236)) (node (lf 3557072901) (lf 1958095) (lf 3522861) (lf 126458065109076)) (node (lf 8707709974640019669132) (lf 6241869853) (lf 3457381) (lf 8707709974640019669132))))) (node (node (node (node (lf 1335431) (lf 7449485359) (lf 6241820701) (lf 3424615)) (node (lf 1543675923) (lf 136901614280873) (lf 8389501035) (lf 16912539772)) (node (lf 1286173) (lf 5704884293) (lf 210015244632158) (lf 109963242962996)) (node (lf 99517413531813) (lf 5436416017) (lf 3473717) (lf 16644751446))) (node (node (lf 1237127) (lf 3288703017) (lf 1135028616763637916) (lf 3539315)) (node (lf 46732801187861) (lf 855787295844155546) (lf 1957999) (lf 16644243480)) (node (lf 12819095707) (lf 1035945575865442438) (lf 3293443) (lf 126456320278586)) (node (lf 26940786663461) (lf 12544200348022960848916) (lf 3440961) (lf 26940786663461))) (node (node (lf 110512261243017) (lf 864788446912544912) (lf 1925351) (lf 3473791)) (node (lf 5838659603) (lf 139101174472877) (lf 202317522141232) (lf 138548935098396)) (node (lf 532497) (lf 1794253) (lf 3293455) (lf 14227767363)) (node (lf 1400875) (lf 118761685827734) (lf 3244363) (lf 1400875))) (node (node (lf 1433735) (lf 1387137825643986964) (lf 1071984270166769830) (lf 12886007872)) (node (lf 828746454143238280) (lf 1581121) (lf 8523833403) (lf 98967589650476)) (node (lf 3020202019) (lf 15906611405) (lf 3211559) (lf 14362001487)) (node (lf 90673421184014633310388236) (lf 6376087635) (lf 3244381) (lf 90673421184014633310388236)))) (node (node (node (lf 4630585349) (lf 11745452199) (lf 68725718556749) (lf 3359083)) (node (lf 5570256915) (lf 136902151184537) (lf 893005) (lf 92369177608216)) (node (lf 121508719730837) (lf 97926090784102505085681668) (lf 17114833089) (lf 117659824472116)) (node (lf 3154452519) (lf 5839167571) (lf 3408183) (lf 138553901154406))) (node (node (lf 13745036271621) (lf 35737416572945) (lf 8523604059) (lf 3219847)) (node (lf 99516339658901) (lf 106115557187757) (lf 7449927727) (lf 94568469331996)) (node (lf 2080612377) (lf 44535120437257) (lf 3424517) (lf 12885450816)) (node (lf 1333091880732508196) (lf 120960776315028) (lf 3178821) (lf 1333091880732508196))) (node (node (lf 24740957888517) (lf 3557187619) (lf 23891640388) (lf 10201653272)) (node (lf 86871620378758) (lf 139100905906333) (lf 679987) (lf 102265856147496)) (node (lf 2885984291) (lf 1925339) (lf 3277077) (lf 16912449603)) (node (lf 58826892337187) (lf 136903762043093) (lf 3375445) (lf 58826892337187))) (node (node (lf 927837191354318982) (lf 103366442524820) (lf 136904835670185) (lf 1695751)) (node (lf 972878684850667656) (lf 12953559217) (lf 1711436586065690716) (lf 109962706092076)) (node (lf 3020234789) (lf 663631) (lf 3424553) (lf 2031695)) (node (lf 130304007577765) (lf 14967087323) (lf 3440993) (lf 130304007577765)))) (node (node (node (lf 4630814725) (lf 26941189365801) (lf 139103053766869) (lf 3408241)) (node (lf 29139004465171) (lf 1116998273120665752) (lf 7315497005) (lf 105563317338136)) (node (lf 990895282651873420) (lf 1630279) (lf 17047716032) (lf 139650057355316)) (node (lf 6912532515) (lf 5839151123) (lf 3522871) (lf 139654889193596))) (node (node (lf 22541666230281) (lf 91880723694654925561987088) (lf 140202699612375) (lf 3441021)) (node (lf 98966516727957) (lf 139100906021045) (lf 140203773485287) (lf 10469531676)) (node (lf 532511) (lf 1477224663142137864) (lf 3547567) (lf 116561118134336)) (node (lf 1333091880732491784) (lf 47834326425623) (lf 3342663) (lf 1333091880732491784))) (node (node (lf 95118293082253) (lf 417811) (lf 195720318058532) (lf 11275395112)) (node (lf 1677910025) (lf 140200686117039) (lf 16711884985) (lf 11274936360)) (node (lf 11476983971) (lf 6241755205) (lf 3408153) (lf 116561655005256)) (node (lf 102816082665643) (lf 136903762043033) (lf 3490133) (lf 102816082665643))) (node (node (lf 5435957257) (lf 20804157478) (lf 7449960491) (lf 14228185172)) (node (lf 32437539397651) (lf 581699) (lf 208915598770268) (lf 117659287601196)) (node (lf 29140078338053) (lf 1712335) (lf 3260715) (lf 17046683727)) (node (lf 8707709976289488486564) (lf 1810525) (lf 3375461) (lf 8707709976289488486564)))) (node (node (node (lf 188423) (lf 3288719401) (lf 121510330736797) (lf 3539313)) (node (lf 29138736029701) (lf 11585104749883086422042) (lf 139104127639725) (lf 13892780056)) (node (lf 253975) (lf 98531217821735768159698950) (lf 3195139) (lf 12482895930)) (node (lf 127004935774371) (lf 51132995510293) (lf 3522875) (lf 127004935774371))) (node (node (lf 79790579942186610048679940) (lf 106114751766697) (lf 778333) (lf 3359103)) (node (lf 1237015) (lf 106115557138605) (lf 7449747505) (lf 116558702215196)) (node (lf 237585) (lf 8560262142083443769480) (lf 3162383) (lf 138551351017536)) (node (lf 8560081976655523119240) (lf 1540282755446259734) (lf 3457353) (lf 8560081976655523119240))) (node (node (lf 1302673) (lf 29140480991253) (lf 196819964190790) (lf 12080701492)) (node (lf 101715094462601) (lf 1144019871287689390) (lf 8389615707) (lf 126455112319016)) (node (lf 24741763391523) (lf 15906513101) (lf 3244315) (lf 138551887888456)) (node (lf 1053944579064422562) (lf 136903761928345) (lf 3424599) (lf 1053944579064422562))) (node (node (lf 11879456905) (lf 106115288703145) (lf 1941613) (lf 15436144742)) (node (lf 102815008792731) (lf 5167980613) (lf 69827243663455) (lf 139649520484396)) (node (lf 88253503491431971867082756) (lf 1712209) (lf 3178801) (lf 16644735060)) (node (lf 8707709976289488437388) (lf 68725718605909) (lf 3506533) (lf 8707709976289488437388))))) (node (node (node (node (lf 1327238) (lf 7449468971) (lf 8389369933) (lf 3457383)) (node (lf 1812111379) (lf 136901614280857) (lf 7315742765) (lf 17046683655)) (node (lf 1946378261) (lf 46734412128261) (lf 17114718431) (lf 12080242740)) (node (lf 94569275629730) (lf 663569) (lf 3506485) (lf 138552827412566))) (node (node (lf 1368199) (lf 35737416605713) (lf 1135028616360984732) (lf 3252619)) (node (lf 46732801122309) (lf 103366643761306) (lf 7449960551) (lf 138548666662936)) (node (lf 14966579355) (lf 1646665) (lf 3326211) (lf 16644522042)) (node (lf 22542605918217) (lf 1531274456545656852) (lf 3473729) (lf 22542605918217))) (node (node (lf 900803498022609030) (lf 864788446912512144) (lf 1892515) (lf 3506559)) (node (lf 5838725143) (lf 103915996946589) (lf 202317387923504) (lf 139648446742556)) (node (lf 10625612833327407104016) (lf 1925325) (lf 3326223) (lf 14362001475)) (node (lf 32438747504683) (lf 999917878962077846) (lf 3342667) (lf 32438747504683))) (node (node (lf 1433759) (lf 169328347742228) (lf 136904835915977) (lf 1105987)) (node (lf 972861642219094152) (lf 21475369008) (lf 8255266875) (lf 102266124582956)) (node (lf 3557072931) (lf 14832738445) (lf 3227943) (lf 14362992726)) (node (lf 11068532859376786243596) (lf 6376087579) (lf 3318163) (lf 11068532859376786243596)))) (node (node (node (lf 1409392645) (lf 12819226791) (lf 68725718556701) (lf 3457387)) (node (lf 1220629) (lf 136901614182553) (lf 892973) (lf 94568200896536)) (node (lf 846763051944411276) (lf 117111747322053) (lf 17114800321) (lf 126455917625396)) (node (lf 56628003282983) (lf 6107603027) (lf 3424567) (lf 139653412798566))) (node (node (lf 22541666164741) (lf 4362477609) (lf 8523604055) (lf 3375485)) (node (lf 117108525703317) (lf 106115557187741) (lf 8523735087) (lf 98966515908636)) (node (lf 4362330141) (lf 1477224663142154308) (lf 3449251) (lf 109964048269376)) (node (lf 10920688686960707141640) (lf 118761551593620) (lf 3227973) (lf 10920688686960707141640))) (node (node (lf 42334217674757) (lf 3557187603) (lf 23891640356) (lf 10469212167)) (node (lf 117658348609670) (lf 106115691405487) (lf 203417839091762) (lf 105564391079976)) (node (lf 2886000675) (lf 128657491869900) (lf 3211543) (lf 17046683715)) (node (lf 58827831877675) (lf 119311441764505) (lf 3391829) (lf 58827831877675))) (node (node (lf 1187857) (lf 101167217803412) (lf 136355080093896) (lf 1105999)) (node (lf 972878684850651272) (lf 12953526449) (lf 208915598884972) (lf 11543371820)) (node (lf 29139809902597) (lf 647239) (lf 3457321) (lf 2031823)) (node (lf 130304007577741) (lf 14832853147) (lf 3473761) (lf 130304007577741)))) (node (node (node (lf 78582687194285503361908741) (lf 35737416622125) (lf 121510733455517) (lf 3441009)) (node (lf 46732801122323) (lf 1531963) (lf 8389501005) (lf 10201096216)) (node (lf 990895282651824268) (lf 56630687899719) (lf 17047683264) (lf 105565599039546)) (node (lf 6912598055) (lf 1744981) (lf 3359035) (lf 6912598055))) (node (node (lf 40133852274697) (lf 97318524526761) (lf 1144036915530088654) (lf 3473789)) (node (lf 116558702772373) (lf 103916399599773) (lf 140203773452463) (lf 109961632350236)) (node (lf 1946361873) (lf 128107668971721) (lf 3178761) (lf 117660629778496)) (node (lf 128104447402121) (lf 1540282755446358086) (lf 3375433) (lf 128104447402121))) (node (node (lf 112711552966797) (lf 3959840803) (lf 195720318058532) (lf 11543085063)) (node (lf 1261021641035644936) (lf 140200686117023) (lf 136904768684216) (lf 13892911144)) (node (lf 1368227) (lf 7315628109) (lf 3490073) (lf 117661166649416)) (node (lf 102815948431523) (lf 136903762026697) (lf 3539285) (lf 102815948431523))) (node (node (lf 401425) (lf 20804157462) (lf 13355992209000642732074) (lf 14362001415)) (node (lf 50031738724379) (lf 680003) (lf 16980353213) (lf 126455380754476)) (node (lf 3557138469) (lf 1695943) (lf 3309867) (lf 17047347326)) (node (lf 8707655931444491223180) (lf 6241869909) (lf 3391845) (lf 8707655931444491223180)))) (node (node (node (lf 319495) (lf 4362477615) (lf 139103053717661) (lf 3359091)) (node (lf 46730922074117) (lf 855787295844155546) (lf 139104127393965) (lf 116558433779736)) (node (lf 2080595991) (lf 127008023060679) (lf 3227907) (lf 13893058618)) (node (lf 783718705347707014) (lf 1531274456545771588) (lf 3350935) (lf 783718705347707014))) (node (node (lf 79791760533807327459983364) (lf 97318390276241) (lf 778321) (lf 3383707)) (node (lf 1677910035) (lf 106115557138589) (lf 7315529777) (lf 117658213859356)) (node (lf 532509) (lf 8560262142083443753096) (lf 3211535) (lf 139650862661696)) (node (lf 8560118005452542083208) (lf 122060287959238) (lf 3490121) (lf 8560118005452542083208))) (node (node (lf 1433745) (lf 169328347856932) (lf 196819964190758) (lf 12482723847)) (node (lf 101715094446217) (lf 1144019871287689374) (lf 8389615675) (lf 16644374568)) (node (lf 29139809902627) (lf 14832738501) (lf 3277083) (lf 139651399532616)) (node (lf 1417261) (lf 1117012018962530504) (lf 3473751) (lf 1417261))) (node (node (lf 14026940553) (lf 106115288703129) (lf 893035) (lf 2031623)) (node (lf 120407194837147) (lf 5704851525) (lf 1720444884832075870) (lf 102266661453876)) (node (lf 95119098552483) (lf 5436448841) (lf 3375413) (lf 138552693194836)) (node (lf 1433647) (lf 68725718605853) (lf 3539301) (lf 1433647))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x924470495b8e5610bc391494589b209244a247f98c7e1fe22b7c2630ade06b22c4c5ab0b121eba4acc39b08a5255e1c683a092ab0dec1bb846492a719f4003458389b2160a4a8c2490fb9253e02080828fb709243ed494d82ee113a4a5c4f1129313241cf4947871a0eea213c383098d108e2138345084525162c18260928702f41e14941804a00a41e448b78cc201b22c1c583116e13c249fc0bd08520f0a49ec17f03ae07ca49dc39308560eda49cc4d90a05146e315851b000516be31385ae926f080c2614935808a070229cc6270a710cfe1ee846d008a0cfa2eec32f076e17642db452f8a5e1772499c26112631f9c1d045c7881613c21a0c5c7068124be1588270925b234c47bc8f7089d24ae0b881b49253092413c492787960eb2492c41507e50e161c283329153247445484f092470afc1344921899613cc2fd844e90af215c226491f87ba11b4022833a923b100c1d0491b89920e8248cc0c1017e1f0248bc1710f7d245617f844c92270b1c135491184c6243e26683a090ab10a41e4456f90aa15ba486c4f311520e82485c5f90899242627789079002131a482c0c304ed0a7e07e829e8afb0c5c2304235846a15f402c490389de218622685fb90c217ea2acc48b09dd14d629a85588a7f14fc02c49018f4a16e247fc0b104d923f6059826c91f716942c788e091f3015c0fd47eb891e14ae29585a28a6314c42b745f7891e14ae29585f68adb18a42b645c58b8a0d022e7c7eb0b9d23de427856a91eb0bfc22b48f3814a23c620288ec91df123c227483985fe20e2476c2ff074d23ae05083a291d305ac0da48e7831a09d22abc5f30aad239612587dc91c70e0c19948e1832209d246fc22909262372442c4df110a13ba46ec4df11b713bc46cc7cb05cd235e00e801f04f1235644184f08bef17dc22748d3832206b23fec4cb0ff923460c881b0919f10541d848cd8142099a2ecc63f0bb11526155826a8157000c055851b0c5615223f4c7e90b2d18f631e863f0afd232e2c5862e91931944463c447000d231635b88c3863e0efa460c4ab085e141245fc27704ea03140cb81950f8122f61c384c69177136427748b98baa13ba45bc6290c6922d6255879c91670e341dc48b189ca0a62457c4cb0a0522b626584530f731ee412f48ab82e21c42454c6350ba318a42e84897847a225a453c1d70541229626584f09147083c0e048a18956130244fc47d09f1227618f83c88b87170c1a0489b859609b244cc24b04c90b6616c82db00d9225e0bf81b8912b03f4153489383ae0a9a168c0af10f90b3e16782d0912310bc281488f846e01b2446c283111702b41364889893213d2443c0af01cd1e8623687a0910b140c441c7fb0c5d20260e0815103851806404860091030f0c350487f8fce0e8a43ec41f075921ee224834e90f31f9c13248778a221b8243ac2c910e7060c138487183062092437c105017521b618983388f9b1f34229486b863e0f12434c4d910cf12642774865881e218e26f84f090bb217441e48618c3618da42fc3d709ad217619e833b061e0e2a42dc5110eb92166124882e85a30b4403648578bf6186c2e948558a621612429c37506ee0cf2428c615109f18cc2fb484d830209aa425c457109317dc2958615098d211e1288274908b0a0c421c3dd108311b426b483f87ba135a41ec33d06760d6c189452f8a5e17b241dc28d09ad20e61c683a2906f153c2adc62d0ab520d633287a290671a0400348039006173a418c3f507591f363e685f6905f20ac131482d8cba001a415c5850a6217ec229482987ea0ea2413c7a50b45196632c8006904b0b241354823851e0a0c3884821851e0a2439d481f8cea1d8c036481d87ba0f643be481b8cca001a2fcc6290bf1206633080068aeb157c3088574902f14bc2e883a688ab14bc2fc8454902b1c0438985110e21204e14382830dbd0f4e1ee83d30f091ff63fe82e6902313fc3fd85e8901f162c2b4435f86be0c42406c0071017054c13548098c7e184a212c059068214fc31685c2869b0d3421245f18be617c2403c287100b0f6c26b46318c62200e31985ea90031f2430a47ff8ff6184a3fec5010fdf1fbc31e46058c5218122cac5350b2913de27b826c8ff718fc31e47f98c02117a3fbc42909fd1fd6321858f8c52163a3f9c6430fe318a42ee47ef8c7e16823f6c5350b11160606b85810fd718cc2aa461f899e13c430f87e98c7e18ba3f3c5330b0d1f9630f84ce8fc702cc13847e184a209e23efc3f509d9151e2da852980b214a42a347dd82d2097a3edc17704bd05560aa81a08fb31644298860708bd1f5e047826c8fab05c412f47d38932113a3e8c3d50ead17563d486348a6714cc2ea47cf849609823e6c6330b451f2e2d187c98c6618c23e3c16d0322113c22f85f50f8b18fc30047c38b42162e31f858a8f83000c02c851d0c5a14fa3dfc24904c91486001851f8a42147a3dec25f0f77113c3dcc5850f6f186c2fd47b58bf614c42c287b08f67092c12f47b18492097a3d7c24904c116a629a85a88f5b18cc2e747ab80060d0428f86270b891ea629785828f4f137c2774527800614a429347a58c6616022bec53d0c5615f23d1c181000d1e8614284d68f3f1c6c39082ff073d1e760c8845e8f371064210834e895b065c256845e8f33031c21883b9099a09da3cbc22905cd) (ReplayFast.packedGroup 6 0x140421684a901a6013e0a089a702d60e2406089a70a5200bc1a083810802013c183801706b12726309822509ca1db43a589c902d605044d3858f0c86140c21f84c693b300ec0da49d78e761c4416084f9027611f439d850d0f261db433f874b04a220cc4eb858b11c2111c3c549d784a213944bf89c902e604cc0a089a7000301642a185770abe00024e4c5f5089d267e18089c9133d275601781b08447088c02581e693a70e441d0490180760e0c0b882ff04c6240419a49d18a22273e285873e93932724288850b0dd21cfc12884e512fe0894398872d0cc604cc0a08529139e24144708389134e1cdc4c98739017a03540b5838b0e5e238c0da85710b81273e11287310e5a16442c785e30c86140c280842d087e12a41a08495098d27260ef85110a161cfc12884e512fe1cc4331813b026605042a180590a52157c2bb85b50002241447083890e6e0c7439c80bd017e03541c5872f11c616dc2cb87fb0536140c1f380fa800313942c6858f0b32190c14d88b10a0614041f38475000125fe0c684af04ea1fd428043018602050c3524301860225fc3bf86a70e5202844e487ce92ff26f4124897f139e27244e587dd0de5273e34789cd936e168c3d287dc9397028413049c98f4a271e2d189c5845e0b9a4bfc14312fd15d607d857503a125fe4bf89c3827e1a2a4bfc249059a142c35484e5045e0b9c2d085a30b2e1e9414d826101e225fa180c3011101270624788f493631e3422386209317060c135488182861a9a180c98b137a050c348869f1362142c35484e50602163c321850b0d52140425584738d46111c30d4301845e142c35484e50d36192c34b825103be23841c482750d4602f40c6818b1102192432386450b3a16fc2f085e3028a04d402c85430a5214942bb85530b6a11cc1c680c5085e14841db831b070600cc180833488e702f435080c90716022c34c829d0706074423984c69103142c3548503085210bc44049bf870210924dcc0030aee07424c5c9b9131526f60a186929373050c082868f0d26088412882e70b42162c3fd850b0d5213941c4850313720484217842d1377022c41bc0fb106e03224dcc22105ce0a6c2cc85a2936f088417349b58ff614024d9c80f0359269e12889a7071126c626a88710c3526be438860e935b21c4419413982721ac24d3c99704e9267e2888694932f06344cf498b9316265c4d349ab8dc2144436f49a98a221ba24d3c6a70d2a269628886a49347071c3e049a182761aca4cfc18b1231267625587c7891e1f1a4cdc16d089d26660b6892c932f265c09d86c2932f04ec35989958a221b1210ac03b0ad216dc4ca8333066a0bd41b783011232063410a81b2932b062c0ae81b093270dbc2a3831c91df05b447749918452131a4c7c4e50a05262e4c7813f0d5a1ac4361868b0d56088412882e70b42162c48288e10d7e262c360498f827e1ab434586ab0d6e088401d82e70b4a15b43f5498d891e131a4c5c38911cf02f41c547eb82da06d233ac25111cd194636a86d10f81048e09180ce8c7f087c24084248c6708f414482f08c5b092431582610f4a1632120c24d049e148211cc2ad0472090414fc2cf053e01b2315c24904ed18a612482748c4f07540eb859f00d918960eb881a8c4705b43f546218d0a001a30dc64d000d186633a80068c2319e4003460f8ca2001a306c689000d181e32a80068be719ac00345e78052001a2e1c667000d05560138154864b0ddc192432186ee0c82191c3770645167e3388006863b0dbc18e431b86de0c6a18cc36f06310c7617a831c86370bd418d431985ea0c6229dc59f0a7501662f380588007179c00145238c22148a2b3c6270acd154631385508b67189c2d945ab8c5a170a28ec62d0a39152e316854a8a5b18ac29645718b5615c22bdc5ab0af5172631485c8802f18a400b45bb8c5216ea2a2c6330a8914f6319853c8b3318cc2cc45e18be617822dfc5f30b7d150630d85408bc7186c30c45cb8c36181a2dec61b0b7911de31f847687d718fc1f544cf8c4a133a2e4c623099d151631084ce88ef183423b45418c1e11da1f5c5e307d50d662e583588a7b17241ac40598a8a0162296c53d00b114962a08058802f14b400b40038a4a000a291c5230005246600e891887170f44435438984a209da0ccc01f03310c36179830c807f006c01f403d803600f218ec02106390c6e010831a8633008418c40c9803a0322024c0230091011e011804686eb0dd41c5420d86ea0e22067c025019d033601280cc82ab08340aa419f804e067a0d0c027034110e61bc843889730dec25c44bb86f612ea21bc379086d262648d84f0930f0e3406183b8930b154c2a1c54300b1260e20184f0930302843e7451d8a3a000a4bfc08f022525f626084c7095208c4212497b894a08424bcc2ff065d16762d5859c8b2f18fc2cb47e58c7e1f922aec0970f81147e3328153000d0b7e07d80030a3e157216ec2df00ce0b724bbc429077d000607d800103a1243e487826086cf0d941b381f892eb175413348b78e3e22da4b9c1710d1925c60f9847d02b6113a4b7c2d3054125b61c787aa92d725641cf4969862a0f12194c44306520eda2b0c08f01cd051e02c81470a7a18ac2b0496780be017417149658956117a4b1c4d909e10f1e18f83c68a8718442a149618312257e252846492bb)) (q (ReplayFast.packedGroup 6 0x105432483ad0b2a02c45674ae1815e04fc3584adf882a0eb256ec4e309fd26fe1c389be95b7030c56cc905099a0ee256bc17711e92b5620f86b095a70ee4264889095a313344cb482b82e220ac3ea4acf8c561bfa566c5a30f4a1eba565c38309892b2624784c28fab09243ea4ac7828604fc34986b107b62a5a562c383098e2b0e30a884f122923de47b81b4958312ac4508abf8c02117255ac177091e2ad255ec17108a52aee2998592957302843164ab78442266255ac7bb04cd2ace2ff844c956312741a745478142151a3dac7b508a52abe11788fb05cd2ab626883a88fb3064425587d904f12aae25689189553055c26b81bb037e0f5c03e804695130c5c5444aa78fea05aa552c5bd0bdd0d7e1af83ac9547172431a4aa18fce098254fc58b04e92a761e683be95370a1454d4a9982f6098a006c00b001a2a6254dc185056209aa54cc87f04c523ae18c85b30b89151e0b888ea831f117c22e818f0a8e0c6254bc0af07592a560c888e108c62a4e2e5859095230c441d4499b89961402243c48713352a3e1c983950f552a360b68225091e24b2545c25304aa1472544c19108c2182c30485950bc2238426683b6950f13b426d84dd06812a1615f86b095070e0c01d848b05fe11344f28334950313fc53fc7ff098129f63db863709e9296626c84670e4a122c276862f0c6a18dc3e285f90bc629642274a7b917620042614a79891613d253bc1830c3129d6535849914e71edc31b84ee94e310bc27f4a6f89de20042604a6d891605c427785d504bd29a61d389ff05f6109250ac40309e218d42fc85d10c5e0bfc476891514d20e7c24b8485099a0e444ac8341142a05cc2934a6b8932266a2e7c5cf01ad29a61c783fd14ab29542784a67892608944844a658bc2164a531c7ff098920464088442902f100c40b84ec94c316f42e94a5f871a10bc48e80d30771297612889db0fea241252dc1831035296625584c3034a117a52bc25111c21fd44eb4817902e18d252ac6350ba20e7a529c3910745219e26f88668237046c14d4a518c9e1ad42124a1194221092527c68f1316186a526c30b02e6114a525c7c90ab1292615f82bd0d59291e1b683710885291617b82f3073d290e1b68373098128864f88a2108492906254850091d3129c22e402f805e23a20aec15d031606b24cbc275132e09da060c0c1071128fe246847f08960d04293839101260e8a51ec225045e1ba251dc161089d28e6271850291cb131c47283870a7d096612c83910a8928de2d482e6946b094414e4a33835a002c0d94a3182b609c2517c2c105961aca516c36d06e61312515c5a9138928a616482cb0d59289e1a0852704ae1f92512c3810802110a511c51d0ac9288617b82f30745086e10d82e687d70e3c1fb842d07d50b7e1f382de943f1394090850285bf022c16f4a1d86e60dc427f4a1b85ee1f9250cc4e5142f10cc2814a1582c225643f248e5898e130c1c088e494271394508c4af0a01283e5008453060a16aa000c0010dc21b7c346851102861b3a506c6450b961172505c5c90c85282624685c4940f05ec229482f85fe20ba502c7ed02ee0992501c4ab09fd280623f844e93ff0e3c1fb83a093fb131421f850493f712a423f84c2848f019c02e824693f31ffc26149f7888e20ca4fac169091e1ef2475c4530bfe17f43f6853304c6133447549f38e660d3a4f8c01d0036035a4f7c171089d27b601d892a93d70b3427c49e98996098a4f3c5b304820c64131845d0b9616124f2c84f0b71278e24684c68bef05b42fb49e190a2130a4efc89f089d277604d84050741276e272889093af13940b5433b836a00ac19d82f908a5212e112848f0706212a4e4c3f708020d023f7c4e505ce1fbc0b5499f828a057c0b7855c930f12bc292482582b62094480c16d0d1d239625485aa86030f4423384d682d712ac2804001860205ac3bf86a700021ca23ebc5250b660c6a1c5c38d0afe161c2ec85330715157e2dd86168717261c21e83a0842b05c417f8452809f0afc13640018f221cf42878215102a013c15f800101361b1210ac7950ee21a0c1c5858d042a1e94472438b8142094448288e107121e1c3c680bd071624043ae421581420944272897f0b1a163c3d285990f5a04ec32182630282140c280815f086610b425481d1087a274a027c7910e7a205414087d700031cf4128850f0f2a13944bf87710e9a1a0c000855f120a23841c487870f1a02f41c5875d070608543fd85030a0210b4254804f028212541ac4215828208522afc2250ee21d3434185910b1e178c32181410a0614042548359092a0e0426340018e7a143c3ca84e504a21dc43418001120a23841c487870f1a02f41c5875d00760bfc1c183350b6e16e43fd87ad0a0610f41d3400184a213944bf858f0276190c0a08503086600020b5c30102d61c5c288872689070df4263416b8602267c352876d0cfe1df43a5873b04a214343c984e512fe27242af88e50afe05ac3fd8483092a140c0a083588abf0944272897f0eda19fc4eb858b0b2e1fec281850109520504216862903160e2406080bf09ca094409d81d180b2150c2bb855f03a203ec14e49d78142096c128857f1156098a4e4c77d0d4a1cec28687930e220b044eb889f02d50d662168433084905ae12884e512fe1db433f874b1392162c3fd83890a06) (q (ReplayFast.packedGroup 6 0x2be457a88bb0c5e1fec59c4af980121ca41ea83db15f21c8259cc50109ae2cde23484ab0e492bce004872915ea13d4201872107b62bca59ac46909ad2cce05780e89307168c3e4898296630fe4597c4dd09e12cb62038491892213d2595c4f109de0d5c1fc85c4965308bc5924b2784ea069412f4b2585ce168c3d287d495ef131c51b861c942b1eb41cf48e382e20bfc4568a148f3f1a4c3cf872307aa00243948ae10cbe1c6438e83830916241c27a822f0462087431786350c6e1c5c3fd85f90bc6143c260872b0952238c1ac893886630cc40d5845690031364276880111412b862018af30e411e7e59280090e521e7c390848b07062bdc2878717045e2b8448384c707ea18541d5884f06752bde1d980090e52122c39584d915ed1e7e004879f0e512c96004872907b61c843cfc38d0f3d2c8e26c848b045e236a590caaf095608bc3fe4b1f8a1e256a58ec02b01c92c6e2e5846096331f242ed452f8a5e110a418c08f10612c5e29f85250a3a09040488260962b213c589c48b13dd241e48384f490af100c498479f85fe0c9c24583970806215c3cf4931814224c431d86350fda174448749318142229427889cb099224c2588c17103592c3e2b8892a809f013c3584b0d85f20ec2585c46d10bd12062408b0a8c7f087c31f84251617136c2774b09895e12a421248a9871a100c4544b07871a028448e4b05888a12ea560c0090e52122c234846d0e4a1c6c1c1831715812c0e1c188a0960311a42324a6194c20cd257fc38315fb122c484484187a2210253cc63514f12bee18b833295f31c8c1c684030e56256c26c84f10c5e18d431c85d90ba20ca62f88329073d18c6276863108852bde1c1872300121ca427789090c5e08bc3fd87170a1e2244395452f8a5e0eda57ac00909161ca2579c3f508160eb405786b095db0d141f68a9095cf0a1c41f4ae394fa113a56ac3f500121ca4538840308161c8c39086b1079a02cc1d64ad3891622ea4d9c15b04de02c405981390d251586058826e86770be4226418f8a1e1caa06dc44710310026288871700120cec285872b0a221c5c00484d3031e26cc1d9838309aa197c5698693051e1b341178561017a036c3158135027e05142c886b10b7a178c56584ab095e264c43e89790e4115860c7800915a61a4c14786cd0a221c5c117850b0e56134c4d983b30706135432f8135028a2b542c685910f4a16f42f18acb095612bc4c983330056158448b4ad58492198447088c70e4929961e28a65077d2b4e2888a9582861c5a4dec49f09f126ce395872312b62b4c366822f064e1984190865f0e321c7418e8ae30b1e1fc43928adb0d260a1c37f86290312119425288e58a0a1ffc565418f8012144438b818f06771bfc14389bc831f144438b88e515aa002426a84d30a1608bc38d872b0cbe1c741248135028a2a5419d86170c86063c392817113fa12942328189136609d20c7c3b309562b9c0c74a95862a0c7c39284ab15292b5600485110e2e1b34569c28f13792b1e282893f0c55299609580cc94c712ac22e48e58e36002428585110e2e1c8c4ad88e5062a298c11786cd051e0a1434986ff018618ac53283bc94c71c6c47283150a161cac391895b0a221c5c32f87190e3a298c390838d076e1fc418e4a638a221c5c09f8ad5158d2396285872b0e46256c00484d509a6144438b865f0e321c744de828f050e1b3437f822f063a0cee117856d0bf205c419d431d8bda185c3218505112204d40a284af0952138c21288e5137e0d5c22140f98b26163c2f0864315a5002618e85110e2e142c395865f0e321c745768135028604fc0a2869307ba0f541ed871b0e461c841c1838d07d6200c292853f0a72156c00480f90b55200e257821f14c614121f5c40105f628941d1c803073d03e627183f7088617a42ec83eb1166022c07c4009871a0e0c27084a914e2190432386450f5a16fc2f184c505fe08bc19a83a3001200f251cc4e114712bc62da8529095e1412577c38d076d2bb6285831d12b6144438b83d513792bae197845d0f8a16da552caa5065d282623f8a0895d302f40764ae5895605ac28284e106b12b3e428844c9473138c21248e385fa11322e0c42f06b2264c17e832e863b142c288871709ae2b3c22c846708d21b34117831d146e192218ec22f0e360e0c395865f0e321c7457284af09520c742c885e3098e123409a814506b228e4212431d895208bc1c1865f0e321c745748503112210cc2168a370706170430e84c7091a28442e280390b660c744714ae9895212bc117865f0e321c7426584e304ee02f4574861d098e04d40a2848d08492ba63f681430d2604fc07486b1011e02b448b86fe95cb1c6c1c1872b098a141428086130852256c265858b128609da567c50b0e56135c39284ab159e11b4366819108be182c30285950c862384265816a959f142c39587250956144438b86610e360c8c5718ae715ca2b3c4de4ae78956182c30285950c8605ac28284cb085209dc05e83c095cb1c8438d83830956197c38c871d095a117c0c481910d9a0bfc572816b0a0a132c26484e108520f0405e82770b1a16443d685bd0f3e0cd4200807106b12b9632086470c8a213c2df85e308a60cd4262815b0056084c0dc4ae38e5612ac3918a0d91820c5c5064acf8a161cac1e28a9d017a032c21484390a0a) (ReplayFast.packedGroup 6 0x285c29f4ab9901206823fcc48b09b21fe254ac0c30fc21fd444847f98ff213b2549c2c704d129663e488688ff312ac3fc862e93f311b402281c2874b0bdc17983a4897b26fc25e84768403051414c814d04021f024e5c0af07b20eaa465c25111c2232c2784049809203b24b3c5f9089d256e2c387a90a6618d44c44931881e255a489c1bb00fa06fa2e3c4d90b8d216601288c690031aec1a743a38746110a14ac27104de0af414a41a7834e09e23f1c91b09d91ca616387e28e4f05c4127809104c51c8e1c184428e4313e423e844c86770cec1d4471d811e2c3238dc1b90e3306243144661891e25321ffc3ff165d16b60bb84991682097a1fdc3fb085a110a28dc51b0b5a0c3232fc3ad0752023c17c88588b9f0814101845e87e7059c0bd82410a3a0254130437d82ce148209cc17108ad01d60398075098d03fe004872681b703fc1f9404f909e29aa004c0db0d9a0df452c80090b9e13ec06d86cd009e11a457a846d09a21c9438d851501b61b341be80d100121ca43308a9507061c8c40089dd08061c82027c0090e52122c0274119879a135a027c0db0d9a0464015804f0426070c0ad80090e52173c26c84ef0c761fb4317837d01a2198409c89dd0e42233459f86ff0e360f443d0413980121ca42e784d909f60df4391895b018604e2027c0090e52173c26c84ef0c6e178c31a85d10c7616a431785d90232036c366837d05ce1c5c4b3872114be100c39189310dfe013c42088170e360cb448345cf8e562c9c59c423b879a0eb20c7c4db091213ba08cc119164e1c5a08cc18f15ea046209cc58b0bb21fec1dc83bd14e2133418a84a504f2062422d84650e490466004872902321364277863b0fda18bc2c5837d02761ac415f86ff04920984069862a8233036c366828b06fa034400487290e3e198432f87190e3a173c11e823b04861b9c03684930232143c39584d912261c844ee872312b6030c09c86130c2a17643fd87c9077229c42768393095205042038a108273036c36689130e42002439485cf047a1b9c249813912cf036c366828b1616109c38d491381b61b342e7837d00121ca4330871f0a1e1cac26c823d0dce124c20184ed028218bc3fd8243047601b408c865f0e321c7448989390a0210b458480d3060a205a489c37d0c5e18ec2c585350c56035c02786fe8b9f036c366828b02720bc4287872b01b61b341458ad90b9e1c8c4b3891310122062489c0db0d9a0df40688841008d17ee1e880468b9f002439484d901b61b3457a8b3713f104e6549837d02721bfc00488570e5116062fd88ba82732a4c09c872301b61b341428841167e1c6a09cca9306fa030c09c87170b021bfc02785cf009e0e34004891d0e51013e06d86cd0516013c1be4581818609240508581139504e6549837d0186036c36682290dce2ae437f8285030a244c09c4a938e4219841be80d101b61b345498b270e2e2774287872315b21caa54ac0db0d9a135c2878ac10e5527761e689dc9527036c366837d14b30a2c54a49dd9616135c2348323169d20c62c589048fb306340c587c081b71f6406d41a7834e035a3fbc261106213c2027c08f0136013a3eccb270e2e0df4004872903222a4c3ec83d707a21c84391838d0806030c3fb86ff050227742e685d914b127761d089dd011e013a52ccb1f07711fde0618249160e2aec13c47d9964e1c5c3ec86ff0a1e1cac3fb8a9300121ca426c81910956296422f86050c862b523fbcb270e2e0a0426b47d996360924593871700121ca4287872b09b212ac0c887d908be02f430283c30c861fda58dc24903220df400487290e46030c13c8b150b1925a605e896895270df40c8871b0bbe1c8c004872915260f34541872095270df438d81910bbe1c8c22c86610646034453245df81860c5c2ef83bb099a09e454984608bbf2c6c2ef4b5796a605aa5aac503145619225a9c6450b9622d25a8c48b08992b66004872909b213ec1be80c30766256c44886490c8e16542f08ad8969f0f3453240db81b61c924fcc9f90a012d36320884f08992d2e0d98b49901e09ea2afc4c70abe0cd25a1c9c50b4e178c2134b41899613ba593c14306f928de0b584ab091627e24d9c79f0c7613c23cfc2490b521fb42ca8b2705cd0df657a8b410d9a1e7c38d869306fa2b9c37f81710f761f521becb430e2e00243948b410d9a08bc3cf871b08ce1c9457b837d0c061f2422084f486fb00243948b410d9a2d0c38b822f0d2624b40b886ff050e2bdc1be81910f3e1c6c1ee8461062a28dc22682f913660ce4390802b080606cc27a87c90ad528de51b85fe968f0fe427a4b43831e2d04366879f0e36002439484d91686119c392848b032212ac22f8603168b1f242774b438d260a343cf883f0e352d063cf871b0d262be62368af3851e20fa570c7fb02d524ee441816a8f3f1a4c3cf86cd051e0c9c00487290cc2197c38c871d15f22bcc37f850f0e2e0e0c09a8b3f0e420f6c26b846915ea1c941918af712761c8c57083c509ea02f4317858b0c5524ee10f82330a4a14e41c1831713ca0bf4181803d066616dc2dc85d90f9224ec31f49e5889a27941974b3f80122cf43944b1989ba24ec58c84f0967b122c17f84031677218427a4af395f22bcc59cc50f0e2d2bce579828f0c6a17e457a8915089e26cc3904af9851e0024394872b09b2)))) (q (q (ReplayFast.packedGroup 6 0x1be5cc844e808721ec1a381ed02120adc00281d7175601bc11c896f127a07e40f9836708fa0d740ad81830972037c1678083022e023c05c804300fa03f438787150956113c26c89b50be903f648b857f0b0a162c3db895d08ae1dec17f875881bf075c15b8bab000a08e40f9818302a221ec0fc835d06ce04241788211053e020c08b80df017101f637186d90d96136422782490bea17fc2fc87e50fda18d427683990f7d01be43d82b703ae2eac037817f111e07ec07e8bc680df2eac43d806f0d9e0adc03e821303ae054c0fd8365022e023c12386cb015a0b660a1868c848f2b34173407d83ae2ed2037c1a310f60d440f68109056e00140eb8bab029201f40c181f303f6084c123847d125e0a8404780ad11f20b6403783130d2a1cd4398872d0e720644496817308061f8c2c68603155609ea189c313028624b4351431386260ce60a186a2862705cc0c882e70b42168c2d285a70b16213c3e4856d0bc6238413d844d036628b42638255003a0cb4179851b0a4e100c543407d83da00140eb8bab0a562f0c5d2822f02e201f451b871480fb0adc00281d7175614ac5d281ed178605c40c881090e1621ec0ad81fb06ba0d94189847d03e60a8416c811700fa023c05c871108062b1438283dd06720c5423087e30c051f0e4e287c312b914ae15b81d7175607b444981f908fa14ac5d34893856e2eac0f6821317922e9c4e285a30f4a1f2412f826712e2229243dc89310f52f26387848b12592f0e15b815b03e608e40b88700974b05c43874ac58e16122c1178ac4974705cc1858ba484e702fc13941af841208140d749118c82140244ac0a1080613b431d86350fda174448841ed856e075c5d58bb5056e001444981d717562e8c558823903da2f0c44a4bc786ca04525e1c21317861c4c49780ad178b1a9c0a1873c978705c4223880f0f192f063e287fb14c6280c18a8976977b1f9c48b4bbb8b161fec315893f0a052ec605086a493fb185c4fe480f91a6203c4ae4ba383ae2eac15b8bba912b1b8444a888e92e3023c1fa81168213111c15b8109114d223e002893d047e223a105c97103f104265d582b703ae2ed410582b7000a075c5d581090e5208e40a981fb08fa2f045d1420b97560adc002893d047e082c5d88bbc978322ac36f4bad89161e425d1c73b0f162eb436f452b8a562712084c10907ae2e8a5d3cba70e712ece1178af6974f1c045d38b1282132ecc1ed8108977f08bc3654bb3856e229c15b8bab03ae2ecc5ddc15303f52ede26c88909767001423e8bb7177a0494105806d047e075c11c8213177e1ca45d98bbb0e6d2efe1e68ba297670b9c2d385e3084e2eca5dec1d7056e0a9a5ddcbbb17672ecc3694bbb8706131c309861d0b1616a417386950e022ee61248904976f2eac0eb82b7176b054c0f94bb38e0a2ca43974bab91262eaa5d8c12500d92ebe397873f141a1ce2558c49f15612eb6117892c9757015c43d472983061ca25cec6d30db62e7436e4ba3912604245d1887a975305ac38748f9841623e25d3c2491726238247cc23905c104260eb82b706be23e41d48109054d23e60eb82b706220d840a988f8974b122c22b4ba3861e10741d44ba187aa0f741904b9f80720e125ceca0d0dc50d361a3834c9737028c1204893856e040444940938126274a5ccc4ab13c1212e17f884a8fc71eb43e487e2972f05bc0af8520972b22bc4704b938b2a17fa5b7c405014a0e34499484b82da212a475c2f511d529a62018a4389b22dbc278431d885e0c72513c2f3144d18fe119863e94232874508497d948625f225ec36d09790e961d28a689553054c5544b6d85e62db24eec28b13b92c261b98b08937f0db44df47d9803e1f62568c2f715a10036053800c86b30dc41ac485d90a62172475c37111d52a562728a948a370bcc28d4a8f85ee2a3a528c6b914a12e460d18000853f0abc14f46518ca619424fcc28f13f1264e0108992971f02b430d4b8d8ede0d3a192c02906490c8e0148322971705142924b89871e0e4429385b506820c644744b7f857e2dfa5c3c22f03592e162fa8452942b28542dc4b8389161eea465c4df11952e060c1860c819f017402080cf01d9281e1818a06897f1c14506870c897b12fc25e4b7f850a2df6426860c93ef27dc3c54b7b8542075c4194a7f94fe14125bcc1bb02fe20ca475c42f085a23aa5bbc48f0432130a44fc3f5113d17061c184d9091613b431886350c6e10cc2dd85e3098212a425781410b812dd6302864313ad2146247866110a22282190c02906412dce15d84f8941b12ac5064b719106275a52cca590c812dbe441889096d31f2427a491392262da25b6c2fd06061eaa5b5c42f112213241db4b69808e06fa5b3c4d909fd218617f886096b30acc5ac4a6185fe0e0c53088ec96cb2134310486190c213ca55fcabf0981252e3d687c912952d8e0ad8b5c96b32d642774b61875e0eb417c83f516750d7e1af83ae96bf056c1374b5d891629ce5398ac08c0318042614b5b96161c2a51bc4d9146d2d6626f8008906b20d41354b4190a2113a59fc1810c212ce60c08658966f0acc1364b2f83021832593c4e513b60944505431386c20c4a58fc9d10e792c6e37d850b0df92c3639a82290de52bd639c82290ded2b6629986350fc51606245858115812b5639a85110efd2b06245844e9577) (q (ReplayFast.packedGroup 6 0x20ca543c84d10650856427821494f7106c222834e892b07b43084051892a01440f34a5581fe28b637c82ed0d85108621086c289070bfc4f2433f82b611344fc82f90426120c19f49e1851e21024e7c0e901de032c020806c9333178c4af4971815e0d7a06ec0dd107925be022883c840304d4100495f845e2b2a4aac46908da0c8a489c15b122501ce0398358925b0fd420583ad015e1b0a491c189062a257a46dc7391003111c40d47c38d9e2b54397879b90961ba23bbc1ed0c351dce24e8b8c884310642108b8c8edf11f44f2476b880624323b3c75f08da1b8a3a9c7810a161dfa123c48b048d1d0e20d89f28e6705dc0b886c88e3f1ea431a85588e1301f430346f182e22e0c3ea46d780fa1832030c0610f3501f6030807c8087018402146bb80c22ac20f6c06103d90d3e030834e859f0184167406d80c201b234ec06100fa001a336c06100fa206a2fdc21f05cd160e3c784470c19158e10e89928a572de437c44a3882a106c5c6437b888e18621bcc47f084901fe03f808103810dde23484670da50da62c1825e85db018403e883282371e2c2228b8c811b1e0c11d877a80c31dbc08d837706f60184046876a81f311a41478804819b10bc07c4061819a018439982ed141a1d4c1b481430d390da608d846d07ba0da2066c37706f21d9c066836b87aa0efa1b3cac309810336066876680c3018428887728697213c33043498ff62302189c2b909f10bb603083670ee505f6272829a81c3149c2da406180c21dba06fc38d11a501a6245852a80c3046c034873306ee0dec030870901be1dac58081890916143c3bb88bb0c5e162c31440df80d21ccc035850f0eed01ae24584d900d5018603083130235018608d80690e660a2c2a4871f00c211a43b580e101be1dda070c0690a1e1cca06fc4df091601ae49d88ba80c301a4399848b0a1e1ddc45d862f0ff601a4399811b0516143c3bb84d70a921c7c26f806104d609bc17681c3112203842fd876680d31dbc0be84df0e3e01ac378822900d2122c17380df12460acc35d417d80d61bc4114848b11b502362518b0080d7046c034876f15361c7c26f8251091613bc317859705320a6c31a85f903be096c03587430cda2b0422687e5002a053404680038006158c0be411b80d61b5a043c28504dd011e02381b880d31c24034871f09be122c277863b0fda18bc2cb824b0e8619b41b588dd0f5e1ec408d829b0466087c0088167010e1f02034c7090f860b9c11486f1042613ac034434382961f02034c343069612841a18349069604fc40082b700d601a436b47c38b42168c2c587a50f921ec43d7801109021d0c336836b0c5618a4042814b0a422cac26e8b2d0b8901ae035876e84f31f6413c4105820a040a2cfcb9b04cd01ae2cf870900d61dcc2888b290e6501ae0d187c30ed601ac233848b0ea60e0c4968bb30e6524be0478916925b143c3bb859f0e12248612489208f87167c38487c30e66143c3bb84d9154e25723e1c59f0f861c22490c4d914d921261258a6c8ec72484132459f86920d2c1a188490e66167c3b18773059604fc40049238b461f24465c40b09e91d8e3b1876b0b3e0d241a5834312461c7c26f8a750de20b1c400840b1195248e1588a8d0de11d8e2cf89230de20b243b9848b0ec5248e247876390921ccc11781a30ec5167e2cf86f110921ccc11781a3091e26643b5876380d6119c3a9838315ed167e3b187730a161ddc4248733045e167c3b581910956117c30288f98c8627f22cfc1a300d6134c2cf476390921ccc11780df89160d241a5834305ce168c42787c909ea11341fa840b08060be440080df0ec5212628787770a221dcc26c81a311f21dac03584670ea60e0c53386f1057a212247cc50f0eee14443b984d911f21bc415e8b6305c123e62558225092629ea424c84905c1234e17f8a54914b02b4491488b8596222a449c0ad04e1098e21788af04c60e761ce8452911f0ad4136487b8442234a2cfc98b0b3d21860ad85608ce305142944627832209ea034c67100d201842cf862702fe07d2066c37700d20de406683c890bf05b40d64853813a099a424c1830b3d067e26588e080d701ac4aa8447033d14ae2018860894706742cf4399810a09e21b4c04510a50d760bb87bc862706042cf42e1850209aa139c25504e5091e0b887b913dd084613e884c8173111c12380b90422144439942118a22273c288873909560844380872d0e62198c03e86e908920e641a8866102a217d411582190ff62b9205cc247088e0c4c15d8211017213e4210835d09f60b94034806b0e120b8411c88a70de102e605c82bb00d601a41a5834309f60b9417088a7094502e605c835d88920e6205cc07d0576084421084f908fa0da41b0835d01720ea426a84d107b62aa205cc52b067e02e408b452b85ca14ac255884904522c3437689150bf2185c581484989861854427884902a21bcc48a86ec90931c2c48a87048a571bdc3878af50ef61d640bb88f509730e0c424439985760d3c0808159054d0c4e123836700fa0c4a1b3c50b0eed0c4e12382110a161c5411c86fc853f19840bb87b882a3123c0a8424784221c4c3b9807d0df608e633085ff0fda1f6a108c2b3010505464f086608213046442f832081fb23d42fc86170706130206fc0b3075613541364083850a213203ec4470085) (ReplayFast.packedGroup 6 0x1014331872d0e622fa4194880f0e7a276c44885050b9a175c2e887170bb215c42f682b515de22cc221813d04d604741bf832b02b606bc51c48278e6a1b3c5e480a51779203e5f4873d071a10bc202832913b61c5c5e483a10e02023c3e6c287111d15a601985690bbb04fc3554569806615a41ea83dd0bba04fc5ea86c50d7e2fa435b45dd827e17723cdc0a50f5d17761ee83d517aa193c35c86b50d7e1adc217838d05fe1774117838310960c741d18a29113e242a338c1350ce117764fd86be8ad300cc1dbc13f0d85098e4a4850081c7007400f827a81c30b2c47e403380660f6c28b40338a2e2e841ee83d501c600cc36c86db0da62fa43708b9d01c2222c36540e18da61b6436d8be90dc20bfc1c1842f071a2bd41d183f509f211f453f84a509a211940c4844d172618a2019c51707ba0f5407180330e6a1cdc397842f01c2260c39e40e18a2e0f74071803307aa0384445870081c31cdc3cd88f480670f741ea803301c202b413183b70efe2edc4768648876f098c5bc826317d209b416387cc84c71de43c384d9080609b416384f10dea26cc31d40e181c2098c5f8870a84c7098c3828be90e25098e1c6842f049229a453b874d0ee21d7410a858d0bb615ac32086290f32224411783eb1256063401c8a3881c31c34471878680672e841ee83d51116038438586730e8a1d843bc8755049208bc18e81710ada163c3f881b50f3200e40198bea81c3038415d82cd0012098c4ed86490c8e16a42f089b7076e267a131c70d104e1bd2070c4eb0ad210bc1c68acf071a092453b82630e821d440b8822f063a203c2b687a90fe224ac588891715de00340c5809701c1098e1248a77071a10bc4b085dd04c529de00e80cd11ad25861b9822f11c9177617a82f307061772131c42f151225841c6842f174a085417f822f07060c7432083a30f5217e4131496189a225822b4c70d0eae26643c184d10ad126664ae84ab133216421cec39d122d26ce2d489b691db16a44db86f3058e29dc13440e181c20c6a2a6c4d9080626ca259c145023a264c197837f147210fc281445785fe1eb44b588ed073e05840b983910a461534054435786ae115a129c101179508b63e2858b0322238451886270f3a094c12a8121096603242a78553045a1472071c4d501c52fc63bf879f0c922eda5f7cb950dd9267e15d82cd00121b9432b86ef133d2fb615d800897d310bc4c1c40306522eda4b0c2150b1a190431489610a091f363e686fa8ad31c343ab82150b1a1854314818908ca12944af40e381c61cea1efc4f90e790bb63748a5b04e1038e07186de852708240cc40e397d20ecc1ef85690526038c40e898305da03fc593c38d164d260e4c18b8304e12fae13a8277018a1f625f4c29301c60f4c3be875b13062fa43e6c2ff044205b43e682e697d31be41388be7830620ca4c1c2b305960b1c07f87910df213944c189b697a30c2c2294b9580fa17ca519c2ff087e0cba468c2ff0dd915a63c5873b11a21b7c1d983df05260c9c21780e301a21db433f881d14d2064451887910ad216842fa82cb026a086c138814502b614940d884530a720c2c01f4a318b161fec5ca48d18f1623441e9875a91a3038c14986df14620b1c468816d0df128c651888d18eda1d2c33f877d05fe114c2fa85ff0b161f143fd857111c21e74468825304aa22bc259803300722f42116c543045a28ca5f2cb0b06bd2f8e22d84c497c312ac1c1848f06cd03ae075804516c51e8e047883881d702c4075826f004a1e8a5efc95509ad2f3625f870e8f7b132c3de4b6381620d7a57fc6c1141a1ada528c22f15fd27ee2178b63071a0bfc09f8bcd045e0e0c1f585b90c2a0e8c19a880313f60fdc038813514a12f7637a8a0d0dd92f6e22283ad0e8710543a146ff8dfe276c3864bd98dee010e0218952978f2f1c38743b9885e0ee24f5c41f13d52af617c8abc97af1f242e34aa9849616a43f6859d1551267e4ed86490b521fb410d8135133e1eca488ca0d16c506060c0861889fb13f422f44b1896215144884bd58d860f6c35e490f8f4a1eb44874bd38f0a0f6c3bc47dd84421f725e8c51d086614fa1dbc2f505ee1d1c21783b6979f10c41de4bcd8d5e1af410a86b6979710640894bc9880a02944ab4bc7888e20b25e1c4df0fc92bbe2178aee8faf0dbc3eb4bb58d121cac34e86fc97572eac3794b6b8ff6176417a8b6b0e8d251e00e8021128e19da2cfc59f04bd2ece35f89db0d6129ee20a8a7a975701f430c4ba78ff6276a5cdc0af0c312aa63d987cf05ce05bc55443c988720f224cfc99f0f9d2e6610082e692d70bfc42787ad12d623b25cbc42f13b61fcc4594b83888e061a5bcca690eb92d8e09f86b68f371cfc39b86cf0e6a1cbc534873d059a1e6a57ac6db0da61b6437082cd05761b24004817713b6190442789c0959f1c2c3828713177e0e0c17f83a307ea13e423e8acd959e131a194c38d0c82191c3d685e1065123d639a838d085e1cbc331872d07060fac0b882ff07460fd41fb84f908fa03f447a84af0bea17e42ec8617116604744be4ac5895227223eec2e70b42168c3fd87a5115e1f72561c6f5156301f430848e38cee1d943a3875711c61de2413c169104d2aa604b8200904f1ecc41389b6954f1394125829b0b36165c2cc87a90b42190412f821b14322e5c5c54a9b8302))) (q (ReplayFast.packedGroup 6 0x1b7a17bc1530c0d08b606e800d020600cc3c8871109b224b41bf8939085202c433f874b0eda0ecc068896306be18bc31d832b0ae208b43c5415f94f60eb2081c0dd0dbe1e440af879f06e210b4219863b12c6101c3a5867f0c7e2c9206ec13f001a00cc16886c2801b003428a407181ba23b2006c51709d6003439a86650d9e00cc18d81030e020a1c21f842f0e6e01c438b82f70e720c043e1887110350bde214819109560bdc4eb87e10c8a02f42e583c1062a118a21fc405087d115e5a988c0887f0a1c33284d700e21c5c27285030c8e19142f885cb0e461cbc23388b50e710efe2bf89168637145c00686b302061c0451788e2820700cc00681030d9e10a4217873701ba0c6c407873886371cd436780dd070610bc219821505fe23ac2dc832f0462158a10dc0cd0c55067e2c585d90ff61bba081c00d0d9e199447688c70e71003609f8515001a1aac28b803304360c6c214842f0db61b64068843f077e1b4c46186dd0206162c2c785a10c861e5c4eb86c90e120022081c43d028a10bc21986530daa18ac3148197032a19c408185b50b9a1f140cf43bf8db2242c2c885bd077e0c544bc43c785fe2854197437b961228e4280421b8a2e0034355821b0637226c365421b8a2e003436c821b026a051432986d1078e0c6c2c9858f0be2190c512845686371b741bb86d30ca61b4436a862906f6062436d831b0bd2289422b86470bc22bbc18a87d708ca07fc582431b8bb21fec5778af10635115e282850309c62c221e3c6530da21b541c183c70c8e17c4512872307ee0de6584880306f229fa1e3c5050a0612bc26483eb14710dee473862a8437003436c82490ca61b4436a80d10956141432486410c8e16542f8862b0c52065c09a81450a4a15440928a25147215120cfc31914c504961c683910191040e32986d50a4a154408186510192029c4ab4103812e274a006c13f001901c615a880c803b0494081400d8a2e00cc03886bd001a145421786bf003a1abc14380dd0d820c0435b884b135e1ab206ec2f7033e2d5a00ec429085e1afc35a864f08e21b0410d88c4801b01c435e85170066003435782870d6a1ae4327801d0d7e0e3417d86c109ae08bc233831d0d6e163c3f887990f99007614386b50d72193c1d9822f05f61b0418080dd0d6d003635e86b50d72193c00e800d0d7d007612486bd139a1ab435c86b50c9e209c004854d0d8a0ae417d86c101a20ecc00e88590d6d086e217837105fe08542c685b90c8212ca038c0710a2906be27288470fea140a0afc79f0c9224e2038c517006601c40af800909ca28ac324850313b610a43bc837b1389057e0388517035e1c2c12489cd175501c628b803300e2057c10d842f078e226c38643c780120944272897f045e10cc2168371078e16442c5858f0bc6168432189b70a0223940a2843f0952238c32d870313c610921e3ca5701a2038c1c480bd113610a41e083150e1e0f1c381870507060bfc19785b9087a115a10dc15f00e2145c0d7821b05ee2f1a10dc1af04362f1a17bc58f0c8616442e5819109fa05aa10dc45911c222d426586050c862ea20afc071085e10cc21683710a2e034412488f9001213943cf86490a02057c0718389099e0bdc1c88837154d057e2728249139a16342c587a50b3216843e787b105360a6410d809702be11d42ba447182e209240c8895d0b1a16443d2884f0b96245c27e847091f309244e6842f158610a401988f9118609244e68bef0ede08bc21784330852242c2c8858f0b7a190c4fe84af028a264c519490b928618aa47cc76f049227345ec476f845e2574255858f11f101c628b80710ede002247ac46715cd239616582cd0dc91dbe2728b5480e3145c03881af0edd21ae03e882c8f9b0e0c17f88e507d605141d183f716111dbe5e382fb89562d4c28240dd8706239409a8145100612ac254899301b906be05687cc81bb14a41c189c90e4617a42f687fb0b76140c19782fb147101c628b803301ba0924038855d0cee06ba377c62915de248c282467786de0dcc3b28aef0fe614122aeca770ced06be5588171001a0bcc5b58b8480e31f7437586570dde1bd4006c38d049208bc18e856d0f52163c3f88b111256245c3cc818d03160034038855c81bb06bc47680d105760ecc00e807d172a179c4a9830108ce0374435401d845e1dbc00e801b003e2d2a3b7c999028a04d41c18803132608bc47284a912c223d433883f5139213e4179876e835f0ecc3ee873312161bb40d786f710b32164435490b8fba1bbc32b86eb05fe08542c685b90c822574259c62b0c52063425948ed91da257247ac961045e0e0c39188e5026a051440185e90bd612a42a1858b0f5a154c31583a5012e0322476c4ab0b1e190c28248eb842a0bfc1c185b90c2a0cd4262832f007212bc255899291c702b4143826c913702b4143889a91ab04d429f488f815a0a1c59b488b872224ca413c4e50a062aa4324480f91861cba2b4c8c30e7111c64ac854488bf266c13a437f91aa1e421bdc5a10b16250c1c4432b8ff6162c18f83c7017a0caa0d7c19112ba16342c8858f109e172c32189ef08a6118422f81af08e20c14475432b84ee25dc457432986f61dea0d7c4ab0a0900ce0d783db0e7606bc0198397027e2f520d7c0330ad21b3c39a86b30e760f541ee87370e5e209c3808287085e) (q (ReplayFast.packedGroup 6 0x2f416e875481bb002c35e800d0a2e0a3c59a877b0e161cd442084d70eaa0e0c42886f306f206da03fc73504c61c2c1ea87790436031403f80c9827e1af203fc3d50ef21cd4131870b04921d843a2867300fe00244ed837f0c9205ec040c5a90fda16741db407f89d602e430c40738f521ec2005c517001a0a3c00587310e5a198c03f80c900e62cd43808739056a0b2451784ab0e2e1ba4272825102d61924320859d0f5a22c414d81c70396073c07980f501ee26fc2028811027a041c1ac8525074e0c1c290407f8016145c006828f106a1c0406480738016003428b828f166a01cc39b8325175e0114236891f067a0d6c02fc37500be020455c807e80e7002c0068517051e2cd439c84ab0cc61cb4420872f07060d9c428847f091a1ba406e86b3080a02944798a610b9a174c2e887c50bc617b425684c500e61c8a06ec00d051e2cd439c88410e5e0924331872d0e620de438b881b09ca05240b58641109e096406e40c98016145c1ea83dd0e6e20045d7400b827e03240068517051e058c59a800b0326115c35f86af0d820ad4506800907d61ada22bc28f05960aec231870d00120fae0228ae9172d064e068819317da0faa005c00d0a2e0a3c0648163166a210422b800b0d6e1abc3608be11451002e165800b0e1d115e14784d7036e0aec15c82390d5906de12483b3051e03440db416381a20f541ee8ba102c6118c16582b514521adc22b8bb288c71abc38288e505761bfc22bc6450bc6080624783831321058e124855d0326002415d82b90d721ad435f86ad08ea058a0f6c70d10821c12064c517001a0324041888d033f04fc30740c9827e003428b828f01922cd40cf870f0d5e002c3868bcd085e230402286470bc22ba4459400b851e12ac38387030cb62104382838306ce0bfc247847f091a1b941bc8009105a139412889d702921904323884f04b215142df8453071e0cd41a0800b0a4d067e0068517051e2cd4068820107d607b40cf43eb851e1afc360821b122202f416ec04501d907b60068517051e2cd419281ed008a11b448f833d06b60a9e067837483db07b41908495054e1d5a0f6c28f064213ac1f5858d0f5a0b7410d8457017a07b423185f287d70c84275862b0c5202f40c482dd08ae07b42f9828f07d61734231c7a301d10fae21785d90ff62bbc2828317094a11c216ec4eb01721842100c2490a2e003414780d10766135c10081b785ba0024272808b0afe16843e782e7011e084c07780e9004606dc05e89cf0c5616342c785990c860a6428081c512f508060068517051e135c4aa84691082080432786b90d6a1adc360838309560d9c24683c5017a18ac2c8858f0b96190c256814515c9080614784d712aa11a442083c5017a18ac2c687a506f21f6c1004379851e135c4aa83c5004a13ac0f680068403163c321858b11a21bdc0b584c908c503261ea83dd01921c341c6842f0e0a1c1c381865b07060fac17f83a310060fd41fb84f908fa29fc2548671068103261ea80d10192067e0048193964e1394124855d0eca1d1c045857f0b421f3c3d9813505ce029c04b81450402166c2c7862b032618a2064cba107ba0a3c064842f043602f424a83790d6e2444360838308d2067c2db85cd05fe20e419a808f1639125623a857f0fb511d6217858b0bb21fec3148aef0a0a0624252845b16020a9c3ac43798436031c1ea842f0cee0e34124855d17420f74275845703da11d42f485c30be60e0c1f582fb07ee05141bc447589d607b42178ba10b1617643fd862915de14140c484a508b611c6580895288af0e3437688d108c6162c38c845688c717342fa839f07ea1c8222bc42f0bb21fec5778505062e129458086f681930f54124855d0eca1afc3a380c90c56162c22b81630de903261ee83d50eae1d9406884570dea05dc17f87b10b0e1ea429985a5077e032222bc4eb09290f9e1418a86815309d4054827681171394124858b0b2e1fec315829b1432140c04583e7106d058e2bf87af026a025c0b1443f814e0c2c43f83c0876f13945cc87b2844f029c18583c10fce0e9a10bc249076d03261738135044e085c4c280c8876f025c4454193876e03240c989848783029c54c42638506213430c4125953609a2054c32b01520e8426481250a02154c104854281530cac04280c90a9e154c2a58543015208240098262877f025c52943b78a46154c08e80c886ff1ecc31e89da86570dcc1b8850482c715fc2d087af0f620b9c0538163044e085c3e042538576094a18dc4ab02a10a9e0bb822d891e08a425c89c081bb1514503896c801b003428a40338baa1eba006c00d045a03743678033054e1cdc18d870101620cac403846706bd0cae22b873886370374019800d0d9e200439c895d0b1a1e94427892f157a0eba17dc42f0e450a9e06e86cf00660034116832b0e020a9c047881b088e1ce418d83be854f03743678033001a08b4195870100e22f6c39c422d8e76037606e851482071d3426c8a1a81bb0374006803305a2177206ec0dd001a00cc168813f0d7e10bc17d8102803b0a8400e82a681bb0374006822d065702c414384f7047508b6006803305a208b409f86ae8637162c518893f0c4d08b6019800d0ede04fc168810391921b0206ec00d020608b406e86df0f221e143888bb70c9216a41db89b70df21ca4419422d845a) (ReplayFast.packedGroup 6 0x1252070cb230d4e04fc070868a8b3f0f341eb86a1141a1a622cec4d914e91666010801f08c1162612888fb136d125e24b844c8b070b2c27c4419883209a222bc4570d15047608e8a17099609da22fc7fb0b1612bc0c6845e80ff1b7c03f86a48aeb0e345c444b189c212c21bdc48b12cd0cae195837a81c7038c45f43b787f22c620b1c3cd02c501861668060849f093c1db41db8572076a108c2c1042115a613f88a486c70d8c1884563808206e22aec0970aa7093c130455196f61be22a7cb4d02d50d0e14183428a9b0a3c14286908a87150c3d7454b92d2298a097c5a90fda04ba2a1cbbb0afd149e179844c8a47223c3604517808203ba27ec305073d0d0e0c2834288bb0bd422e44f1858e21a434743fd87fa13c227bc6cd05661aaa267c0ad04dd106620c84c5830a2ce220cc4c50d910c765f386f884e305640fa408b85ca13ec00583970102022c0a1869081531384520408b81160b9427d85168117050c26782850152022c17284fb00161a9c34684f705ca13ec00584cf050a1a34045815b027e1a2c18e827080c3042c20c80610d7607640fd44cf8152133c17284fb0016050c353868d0897112c4e144cf8286133a27bc2c91201133e17284fb001602a43538825011502a60a184fb05ca0e5c04080a8811713ec1728397011513160c1860689731fcc457408b81161452259c07d0c3511d643586ae88e32a7c2e6408b8286022a15dcb8f0d15022e00580810d22145c15d84050d16112c045868c88970b2c23884948117002c040869105761014345808b063b2e3c129cb21088e1a8a045c00b01021a4428b82bb080a1a2c16583f504a61a641178b210d46022c27c826d08fa112a129c1a309d6212c347825300010aee040851700161a4415d831d0d1a270c238c2cb01062e3a18ec2bb0a2e002c23886990d361a5c325808f045e0c7435083d116421a8c0458a64863b0e3418e85d107410aee040851700161a4415d868d08ea1256142826c85770aec23ac2cb13850aee15d827088e308bc4b585a305cd0aee15d88750c35112e26984d5107a00ac47b42bb83462c845c186a28117192c34b869b062a0c7c3508aef0fe20c72040c0810e6a022c005869510ae1cf2133c49f13e5022e005808101161a5439a82bb04ce05c42388717130215fc3fd844a88e31b3c23882678142243c32082670b12175a238c4050d6613ac23842bb81021cea045c0810e6a002c34a80a10e7623342c3857f0ff614cc13384050d6610041fa89ff0b0a1edc331872d0282022c27287170576277a238c0b91035112e272843d0a05099e3318731074213242818501086612bc25482670e5e05041d2408b8a02022c28142678742255c26487370a0605ac1e884290ad10206005824d0102002c0a1869b0d2e192c35384d90806258c317863b0b161fec2d487ed0a0610cc04440818102002c126c1430d3d09063d485a50f2d076e24e81db03e902060a1808082eb0c141d3408b88662c22040c00b02ea1a4c09f824102ce020404587ce8103192c34b869b014e025c29080810c9228645098b8a8103092c04042418f66022e045857e82eb002c4e1800b089605d2045cba7011505d6005868f0f2e168c3d282290c961a5c34d8241121e0984133824d049e1ff40ba85271589090634781770481118e05c861a8483029c32586970d3604d40a282290f2e168c3d2825f0482261c3fe425389f2127c24e8253069d115e347844b89d61dda1f9c4e3085a140a1abc35506ad002e005851487d70f6c1d643c784a217221bccb81068702b454941b7889613d2044c7b100221eba042cbb50d8d01de36b86fc80230044315808500ed003604487e48017002c39f800d0e2a06dc1a182cb04050d0e471820285a30a0c5be400d801606dc00683db0e7e0b44101c13f0d8d003600581b70e7e09243ba874f0d0e1e04006820303460a3c26b8b350ece1e3c1c182ff0f6a05ec1db81670686087c1198378876f025c55083be86f3148409a852486870b9c2d085a50b4e162c2dd85e30c522f8c19742038dc62ca439f400d8f021cfc12483d507ba1e243af8b6f0d8e0e0c00686fd059a080c2c142938526087c11988d485270b9c2d085a70b16178c31482930989080e17f838d062e0f1c44f89e4837b06445c341b780161e4a03bc2e70c5201dc1018342825f0b9c2fd807701bb04bc06e419d82fe06740de41938bea1132006c7970696168a005c515036e002c00683b70e6e0de41ed828f01f22f7c0c98bae876f002c00683cf06f20a3c0b143798e7606de0db851486b715fc31787f6860f2bfc35f40eb850603aa0dbc00b001a145c1ed828f01f22f7c0b1819305ba04fc07c8aff036d0b761ed82d0836f0f6c16886be83270a3c02fc3db008a11b448f833d061e017a0b1cbdf10822a741e2812b08720d1420a8a9081bb14fc29283f30b3d02a609f8a690806258c09a86350ba2291426c862f0ff61404195863b0b52162c07182e7028a0814054853f099a2a2c48e8013073d002e005851480ff208c54387108017002c39a800d0a2e0a3c03f80dd166a1dec39a80c90e6a0aec1668009161a1fba06ec3d50ef2037438582cb0191037612480c905760b3400486f313b619242d4859d05ce22c40f0837e80ff002c39a813f0016003428b828f00fe2cd43bd82630e1603743bc821b141a))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c454836b0f0502d6019877b0d46041c0a187390a221e3442b870e80671e2c24b81070e1e00cc392824b011e0ce439c82610f5218d42878783020e1c3c125878f09ca02d436e828b02c615643c640b5820e1c3c53680b486730ce43c544978f1600cc39284970e720ce6007878f0f46023c083870f067202bc360840b0a79125e0198725011e041c38784970d46167c52e850d0f1d125e3c580af0a1e1b043c784970169167e2cf878c816b14443c64033820e1c3c05a86f70b7a1e3424980330d46023c3d781430f161ea439c863511761eee287878e8b7b00cc351878b0a22148e0a18738806702d437b808f020e1c3c05786c10f1600cc291878c806700cc3b34523820e1c3c124850b00161bdc083870f0d8214443c68767140a18ea05ac78b00861b0408380b50d761e34205808f020e16f438744e382e2138a1d6c3cf07590ee608382490e1d0e960bf8952820f1e2c0838739074a050c09f85230d450e963c583b90f9a201c1d289550f9d0e9639283a50f1a137c08387390ab218ec2d487ba8f9f0f6c058828700be0d7a3e6c1070f870ce439c47c18a161e2a1dcc3b90f16041c39c800f0f1e1e8e285878c87731dec1dc878b020e1ce40a186a30e4a137c277863b0b521e8c3ddc9c50db90ee61d2848b0f190e963c5810702bf1ce4007850b0f1d041e08382810f1500be112802e82a7030c1dc410782be041c0a982bd0dee0b043c682bf0d821d9c4418bb6820f041c0afc78f0a1e1e2a083c78302a60af437b82c10f1a0aac39284df04a20afc36087490cf61d9c31785970ff6057c4588207053624e40e780f7085226fc3c587670c6a174420587690cf61f043bd87bb0eb204f408383a48f7721043dd47c182322a744aa87bb94ce1b723d9c4990899054e0a9826a81bf037c3c143fd87fa1d9a3d1c403108a1d643cfc2ff0f33122c59d4011826a00423cbc29b0fd213ba35dc5110d751dde36e846d15e60ce23b9c24913e9154e04885528edf17342c58bb88ecf102c444474789ca0a6c45880f301ea268a391c3d507891c8652c8bb6892f2edc5eb864080bf03e402f4393872a0e4c5478b6d092d1c7e37886ce84cf099c37442a389f60a8c39b80cd0d291c663de8a72836708c40d946cd941a1b32384c4e50a010aa6285808085470f340404267893a099a13cc251018209e20f4c2a303d20aa2040c0810e7d1bfe394881a8ddf0acc35946d78106206a366cb4f0e6d1ae655184f28cef19dc39a80b107b61aec2e1873c8cef0a1c33187310e5a1b34193884511ea1b3c39c86bb0e7a100c24586b90c5e18d43e285f914d62e8c2268a3b0dd20c1433b85750e2e137c128861e8d9b1cbc35d8b3d0e791aee285800a8d7313bc27a84df08161c5c44786b28cef0ac452d826a890b136c24284ec8ce31eb43e48988867711f419d437f8d1e0dfc345420f883e2dca055c20f05d206e2006c00d0155199600781430d5111c6238839e840f0a6410385008cbf2d743dd89e88c8f0f341d4463f844a217a313c7ed0a85188e00789a90df117761ed8be48bab05b43674121824218aa2e9c24911ad170e2458b608b7b1ebc3d48a788b5b0f34142835b86b604622d3c49f0ee5167e26f871f0f9d150e04c87ae8a7b218c2ea87ce89e3137c5ae44e38932138a273c5c509ba2caa271c44f0f7617e431a85ac86bb09241ae44b982ee2d72259c2b3050a09ac47e818086bb12641ae437d82f60df2258c14b089d126e14282cb16f912464aa83c48913026c4984473829a0a62231c40102e9115e24588dc87fb18d42fc8a6a876b0ff41da863e88a3139c3f2444b871e0e82206c50b0e250ff62068490876b13741fe4257943a13643b841cb84ae072c45843578e1e0c7c386427584ea09dc0cb819512310cb60b6887a852702d456f40cd818610bc066415382a6254a129c08f0f5d086e31189c483ef292c2d1415f89ca03cc21988af05350336066890509722b6a007c143001d044624d84890681038e047835e8037008400d833281c30acc47e408b86c60c441b081f6801f003c196408986c60442007c44b01c21a44129868d0436022407186a7001e1a8c045869f02be023c3d7857f0ff6276c09f869308c61a2a071c0e101121a9c10d82530d22022c34f800f0d461a845a7831f0d320e0c34d86970c96115c11d83a9011e0be41888543115a0d4427084e302ce17142d585670525003e045869f0d361a5c32584510d42092446086490c8219143f68595109e172c3158a63095a031c1da81450962151407184e3147205ec54c800f137e12341ab83090a7911465a783150956298c30586050b2a190c563435b92aa2992044c6910436022c34f824909b202243508bbb06b5086e045869f0b3e11ca044c6910d361a5c325821b176e031c32485a90fda165404442538d22094c59186a701161a7c2288457883e270a228c08b0d3e068c4b9865e86ff12cc34942538d22068c4b9808b0d3e0f34350837f0d2610bc1eb869904a61a9c3ee813f08ad094e26c8a5081c30384129832d88961a92129c287050a1a34129861a836b123c0b685a30b4a169c427856d0bc611440da832d098d0386070844b89f60b9400540e181161a7c35280e10d1a112c27880e10d1a2cd403586a289e3038434684f10897112c35344f1879a1a845db813f0c821a2c3e480b309e2) (ReplayFast.packedGroup 6 0x221a00cc0050c0e1a04032806300b6008c012881f07d617cc1fd881b001e050c306861b0a160f24308838d0032039c26a80e48033001431084031036199c3378019011e0e842e883b481cf008c01280e68793001440d81430792186a1fdc68100520014012850f0a22183431083fb0c362fa4204c7230c210fee00286810a222a0c31043eb800a1a041f5881b0a1e18341fd83d107ba1844066861a87f700cc02d83750052008c43643eb80b61a040198029004600140a1861b07ba0dd443643c98d0200a40128722802323d400843b9918600421d2cb35002106760ce8010860f116418343a3918e00421bbc377002103e607c801086cb22740084301860200421b0cb0100210c7e18f8010869b12dc0084347896a00421a2c44700210c962348010864711ac00842ad88ce00420aac45902a9068622c81a084bb11940084245888a00420e1c459064906fe22c846e830b1164191417d86c20d941d44163800a01a60a1881a80bf143c30640338d02001402f86550066206c007860d02861934147807308d211b4008866b0a161a1408380690c31041e3408023004a0f6c076406985fe0e0c201848b00d227941b384cb0992116c23840738d020a3c002881b001e1834032805b004e008c333866f003220140e081bf0a161864122815b030a1a1432e80730769037e340805b0052008c00280df10b900ce002805f0caa1a0402d80290046041c33c81630cd611b442e83dd0c3604240194163820e19e402f86550d020d1c287868100ca00a4013868909762834580867c820f1a04287810682bf1a0402d8029004611b41e8885c820f0d140318029004a0f2202fc10700be1a04002881b028619341ee805b0052008c42e868107ba008c01284d301d9017e00281071036050c083868100460094326805f02be0a1c076415f8cba09240af82470d09057e00281071036003c306850b0d01017e33580050d020f541ed86790c32017c34080051036057c447819e82bf001440d800f0c1a1a0440c815f0a161a1202fc2ff00bd057e1c6840309be234a083c1070213143c3404107868a1a0408481070cfa119c335800502be186c344806308722504066867882bf1a043448063000a10e41c189410cf210bc0b183db0c320bfc1c683a30806057a0b1c681004a008c14680ec82bf1444342410980ca0d1c25d8029004e119400881078d1206444b28603109e182c2b885950d020194031805b000a18fc4238659116e1444156868515822c4c0ad82e10cb9037e1ee80dd8286186a02fc82b0cb9010e04e8a988067033434440118022057c12e878c80231e2c01986a302c600441fa80430e4a137c01986a30f16017c1ed83dd07aa1dec06f875880bf041c387801107ea010c39288630c6a092c2fc853d09be023c00883f50c3e2d441cd82f9075e1dea021c0330d46010c57c878a80871d64021805f00220fd437b849309ea18e42f886370bc618d42fc80330d46041c38780dd15ae1dea06ec78b01ba080439c40dd87b6004420b828f0a1e0424599812b0871017e00883f50dee124c27a86390be213ac01986a30d82108c06e82890f16143c1ed805f02120c8c1f6843902560f1421b4109851200441fa850f0f1e017c1918759153a0bec3c1405f88da042402f40dd827e1ce2021c04302fa00cc351828f0f15010e083870f00661a8c1a6873900220fd43b487490cf601143ac8383091613d4483863b008608cc10f87ed01ba1b020bec34d07d6041c38780330d461ce400883f5091613d431d87ed0f160e940be87590706241c10981c30772098404784d101dd0e9608383a50e1d0fae083870f02b60e962458718869b00cc351834d074a08f415682890cfa07d431981550ac60b3a1a6c4eb00220d94021834d094100ce29183eb0ef6034400883f507f600cc3c6878b0a1e1e3c2048a430f05102633e89dd04b90fee00883f5020e1c3c3c585110a1e1e344a2878e87d7041c387814310ae1ce43c685110f1506de1c38231098d02362fe844e8067041c387809901421dec20f86c08023057c3c6825d02be1e3400886a3020e1c3c3c581b70a1e1e3c0198857011a1dec26c87490cf60a2c24584ef07d62c2c3ac43eb89b218bc3fd8a710c7217c417d840707f20dae0a0813316110976245825c836f00443e1415f8f1614440af40118f1600cc00883eb0ef500463c5801102c71aec3c64011820e1c3c124840300221e2c01983fb08121b040db87bb12c629a431787830b2e16341b4828d07aa03a405e83890e4a0abc0b18112836f100c3e4833909ea1c942498bd88023041c38787690e9219ec39c836b0f1a100c20483b50f52163c3d880110b461f240db894a8023041c38787690e9219ec00843b58b4a18d409a83b505cd10264ad87ae87f702944ad879a86d71f0400543398806218a12ec1070e1e1b745d2871882fb041c5d2877682c703c4083870f02ee09745ec817d0e4902d61c183fb05f610bc204813d02622c2428240338f1600cc3bd80b502c60f7419c846d008a2784192883c86731dec083870f0d761e34201808f06d61c9412588630c761fb419c436b8dba041c38786bb0f1a1dec201808f06d6010c37b849302d225d427a436b820e02ea19cc10704c21c3a0b1c1070e1e1aec3c68403011e058c26584c91265058e2018759070619c42f584430852)) (q (ReplayFast.packedGroup 6 0x11a4422875f0f0215a416082bd0d8e1e5437e840f09320422234cb2f0791119e45087ff13ad0dee2a4815b0b010b6e1bd8634846f12041b741e984a22aba093c23705b6142409381e886d3102c1b442dd844a0e0c4ec856d0c2e2632101c75f05ca080c28a82dd09361e0442586e2886329ac37143bd801e1b3a1ddc30d0b5e0a4a0ecc1d9093a07d2018c317070616fc2f08afb07760ef40188395086211962908270817302e427340dd817203721c9c0b90725116605c8a0884f302e413c411181720442224c0b90f5509d605c8274825f02e409741478172051a223c0b90ae908d605c8234888b02e45b6443781722722212c0b90b81108e05c8aba881302e457243fb81722caa1f5c0b90fb10f7e05c8ad0874702e458b43a181722a3a1bac0b915550dce05c8a3e86e302e44cb436f817210921b6c0b9144d0d2e05c8a0e868b02e45104341817216aa18fc0b906810b3e05c8528855302e429f405981720162151c0b90a590a4e05c85c484e302e429242678172269a0e8c0b903a1095e05c891882b32ec43be40618a220aa2000c0ad04ae099c13880b90d9e206c03e87170306052439680ad0d2a198c047839702b2000439e84df08061dac1c884ed0fc618d42c685f9018219d40a0853f17461472000c07d00c213ac00041599036060c163847d02b2122c1ef4271815a099c12b82c71036020c39d4267815a095c0a1800f0d52099c353850b0d49099e13380ad0286186c03e8693058e09c434684df08fa0a4c5a2858c85270944470834484e3050c04186a484cf02b40a1861b00fa1a4c13382710d4e084c22b4271830601842c14159821605640fd4267815a050c30d8183058e09c212bc68f01ab050c37440b98eda03543b082670ee20dcc05c87510526100c1d18a470daa17a42f787fb0bc6095c3ba850f12be1cc2149c2a301aa1d84133877106ea0b3c34d40b981721c1c06a876104ce1dc4149837515ce1a6a149c29305590a8e05c870705020a1c1a540d586e20dbc18f875107d61d943b6826707f61a6c1d083bd0ee20a8c1b680d506650fee18f876d01721c1c1f6c0b107b60d7a1f5c76d079a0c7c3a880b90e0e0dbc1b683eb01620eb41d783f505f22a9452343eb8eda02e4383869b07d616b436a43eb863e1d4401d831f0ea21db4133877106de0db41518332863f1db405c8707063e1a6c1498010863f0fac3b680b90e0e0a0418f43eb8eda0f5c14981ca87930a0c2b042b987da0ea2149c26705721dc2133c76d04ce003c149408d891602321dac4df0f2d081e272820687470ae419243858512145a151c37106e616dc3fd8b67070902e605c82a30de21b52151c0b905460a3c145834b8d360c7e0a1873085470c7c1a5869b09d60a8c1ba876085470c941b8836f02321d9415183a18fe2190c12b838582861dd4287873086eb13ac0a184030e62291c28785e90eea1fec12b434b863e0c94167c2cf09ad0c7e15c80b8859f0dc41b7836d07b60f543b0876508060e3429742b986e60dbc1b6848b157d0a8e06183bc8527144439842678a161dd2107c185169d02e63b6877100171444285800a803b0c9437886e280170074005866481031bc43ca401d8a2a1cfc39d800b0102007407f824b09ca026405c83cd10fa001c04782610afe2f041a240b98d2a297439b40998d6604ec34a401d89d61cec00e866d000e1ba405c87730d9d007600e80810e761cfc005825b0d6602641498266803b020400e86e9041e1acc04cc00b0d2a026455a401d81020ae44f5801c85270a8c149401d81020c4c20a801c84cb1124003401d8c4a007211fc4df109108de11f82370045090e1288bc283970ab426b4163851224d20afc28711fd042653e8914820f09ac0ad8ac081cf0a141d240e5809e15aa06fc31f14c903760e5874680e724dc314406d908e0e240cc80bf144501a61a58602806f00dc1c24065879a124408c40638afe162c4ae405f8486253a02dc1d700fa0072019c8a7000d0016002869c805300141d14027800a273a012c005059d008e002806c800f00140034019881e029400c82650b0e1ea456c4019899613344864005800a1a0400c861b0286206c011802900bd008e34084d1004d0066340802709a20064340828f004600940764029800a0064340802708da17cc0328029004a2834072402780ca00143408029004a018c084860d004e00cc2f98a0d081100ce013803300b60dd4340802900460f7419e4027800a018c00c802700461a0414581c1047a1964084860d0a22188426c849300e601a42f94073800a0064031861b021218340af80cd0c2101a60028065095600a40128383141a184442a8a8080c70064002806280cb0064002868100ca00a4013832506c211ec25d810900c7206c03980dc80331a0402d80290046001400c80630be60f5c03482ad10b901a60028069001e206c00c80e70c2210bc340860703221444255862116ce19142e5896480d3001434080df0c361834287806881bf001430680630be60064340850f1036041c26980de80c7001434080630c42144435d81630c35018e00c8005064e039c3088681006600a4013838300c6206c287860d09b228342178311091618c41fa8a81094a2ab412e40e78d0200a401283cd0789018e031801881cb0f143084063800a1a040118025027e050c307861b07b6) (q (ReplayFast.packedGroup 6 0x33438a408982561a44044812b0d220a442858b3d0e250a4638283dd03d9022638583db011104ae287812a806f013c30a4031862e16fc01b85df018606540cb803083ef122c213412b82861c02091c1ed0656122c04486910e06196c0a187010a1e1c5426c840d084a101c1fc81ed07061c0c32d843d06d62a02044c1ed0656022428787010256048c0f68b3d0e1604fc35780af0bb904ae0f68383091603442a68290824707dc380408983da0cac59e870b0706122c27583270e2a145426c840d051a0e94365812b0e1a10bc31883f508161abc59980af024602241d5412b862a07b2024c04900bb2bb421c404980ba04ac02441f7891607da195c7130a1620540078470862b2cf4385848b09b21c0c32d83150c821f2427683f508160eb405786ae862b0e0c24584d90a0224e42578429085a10cc54e83150656131c4be82fd080e13b431a85bb0bf20cc2195c939086610b426c8501095e185430b87c90b7613b42038b9f065510360f68327160612fc1f2cbc10c250a465df8af683ef1b2c5df8b4283db07b4380800f0e2a142c38981f70e16100c382846b0d96122c1f241f78e0a07b4380800f0e2a11ac0fb81cb0522142c3898bbf0d96122c57b840d05f211043cc440d87ca0fd420589cb0d5d07de0f68701001e1c540fb840c835717ec0d585a088d711b40a1854d09ad07de0f6870108d6135c0fb86cb028615320fbc1f70e0111ae0f687010e0a11b436581f7955e271426581f687cb13d43e589c486af18043ce41ed85ca20540f6828b0d960d5c54680d509160644235870b07ca213c22682f90a2e03fc28787150ff2102c23a45178f92137c3ef83a887cb180c45a83e488d707b414586cb06ae064420187f907c90d5e1ab83e58a1e1c521c9c4030f5a213c3e48093168e11aa1abc1ed051a1a4438280cd051a1c341ab8a6483db1c140e5850f0e2a12ac172881509b21c141c9870d03da1b2c0c8848b116a1fe430183f50806213c385844d05f2191a1c9ca710c8a172c26b846d116a1b2a15cc1a30516145c24584df05ca148c12587a709e218bc31a863702ce05ec3e287fb14361f942fc85e30b32113417c84dd07ca1e0458581850ebe0e0c53784a707261e240328a9d079a04ac15c84388a470a2c24584df0e2a148c309862f160613b4382840316b5148e38a84ab0ff6148a1f2cb0307c9148e38487148a2f134c26f84b90e29141652f86c6858b0b1406a44e78a1e1b1a26ec2ff060a111a1f2c599143213942558a1314c610ec538807b063216cc22c43e187ca0f84221443b885a2b721fbc135028a0aa21ccc3f7073d0cce3c886e101ce1c4a151c22b117909be1c0840884ab10ec2604131827a04c411a41ab8f8a12b2063c9170e3a04e203ac56704e100f61c184c1040a0ccc03a81ab007a14dc15180c7179d08ee26d84dd0525069612a839880f7130c260807b04690386262826e81ab1be40d280e10a1e0352107c54901fd038610786f90a0a145414086fd0df6069427386ad0a2e0fd420186f30166038411d86e714ba1bd228bc5050df6083c37c85150502139c524848b0d5a1bf426c81a50dd6195c276862f0c6a1fec2e885f911fa09ac13686f302b6023c231844b0282280450b8a1089cf04ec0d2420f841e03540d2420f8df2083c14586e50a0a149437d420f834a1b9406886f909ce1b2428b852d0de614f410785228a7b069429686f30df2143c37e83a5079a033437a452d8a0a1bec28b8b3d0dd9145e28286fb0df2069429686f30a2e210437a452d96161be2294c3d70395149637886c88a2f1dbc58344e78dca141437886fa867f122c3d2884f0f921c9c51d813914022d1c22241a58a2e1be429286e90a1e1bf426c868f051a139c3798403067e1b242458b3d09da1bb431786350c6e0f743e285f90bc6072c25589651582069426145258d1e0cfc3648517045e1be424588dd01fe1bc4372813f111e1ab2273c68f0df2145c27383db0b85145e37c86fb0c462c6a273c0af0d5a02c4372808f0df20cfc09f86e90a1e1bf420585c70c761fb4399848b0ec50cfe37c833f08da1bb427386fd0a1e2c6c2688b3d0de6145c59e85c30de5145e37480af027e1ab2273c5170df20cfc2368955001e1ba425586ed07062f741ea85110df6122c26c897715010cfe37c84e70df61be414788050de62cf424584030dda13d431a86370bf2178c19f844e8a47143c5ee86fc8a2f1be414785170dda0f741d245178df203e43798505167a1bea282c6f909cf142c31186fc8097013402584d584a203721f4c6df04fa2a1a1f1c4d505360f8c1f486b889ab166c2cb85c90c5e0f8427944d396e2219a25bcbc9014a21e225aca290d89126e07b80f306dd125e24584df120512461e987d10eb5051e35e877f0916232a03cc079028d121624282ab0ddd12165428716856b0ad4160871687b301141ec80ee88f70844003407980f2110a238c46f0f290b46100848f05a218521a1c3430df911be4e886bb0cc905be0b7885288d7121451d844d149a0c1422444698806028444a84cb10f2246a1bcc17313a90d0e0a1813f0d521b1c143837883671ca40034035806a06ca168c84f129904263c981090d52050c39f8b7f02761b1a084c79308d21e04422875f05a2042437e834305921b1c3ca840f0f3d0426084873f108a080a084cb2f05a2) (ReplayFast.packedGroup 6 0x1e5203bc07701021b8a03bc793029a1e040728715049203e423884eb0916145414f82b90e5601dc044840b03050826097863a84070b0c04441d781ca1bc438a414d83ae1aa43c980e50e2a053427582030ebe122c1ae86f10e321b8c0ad89f9047a1452101cb3d029b1e540eb814d0d51075e3c981430e7e075c288879483af039442b8714838301f404441bd862e122c3d384df092e18bc17e87c50fca23a41d041a18916197a0b4c4cd099222e4130408181ca1c54040814d8d761e4a084c2250926109a028c22502d20142002c0050111039608486e30f2600040a686a901ca19dc24781a1156e00420d0c7930002053435480e5040619da0cfc04f138d0536068814d0cca1cfa0a6c79301321e4c1408089057e202c30640e58132022415f88e281330b9404c89d10f29026600087670c6a17e40008109086101ce1048072811b05e41aa830d077616bc2f2818f0825022636180890d8a144428586c7001e1aca044c14d0246000404486ab02da023456085ff0ae22674363850f037a1aca046c0890d560534091800109260894046868b00221adc0278615084d023604486ab029a048c000816d0926026435a864f01ca1adc29483010d7a1afc0a183930d6602342ed850f0a661412072c0890d560534091800102da089407289d882232c4c2018a7c81d70f740e5409981320a3414381230d66003c363850b011203ac355409982221a2c2878098829b092404482470d550446363800f0d660a0409180890d56003c359851101d71bc4362408981120a3c145868b0133050c359408981321acc00786c702861a2c0a683db022203ac044411181321acc007814d16161adc36381430d16142c362848b07b60b440d0819f092e113435885f90c6a185c27a8427042620a4088808a834305fc307419f85f21b142458829030713d431d87ed04a62d820a6c0990d66003c36381430d161af40a688430d6d053659e850b0d8902664ca84e701321adc59e86bd091613640a6868b17aa03e418383e51605053604c86b7167a1af406880cd06561afa04cc8410a1e210c36380990d1504460eb860e81f703ec2ad82a8816f0b3c0884099819a1afa043c1a1038100060438099016e0a1c140814d0d3e000418a414d813202dc140814d02861cd20a6c099016e0a1c1408183010d02de05b80ff01930ac42b140b7816e021c04c824d062a032434f80018002270a064c0b7049a0c5404c8087015a032404380ad016e093418a819f016e093418a83430a160bb40a483390c7616a44e284df04a218bc2cb829b05321f1431a8087015a096c59e814d0e8219a435b80f516ba125c185800285db021c056813f0d89093605b8087011e026415e850f0a2214fc5c7824d0c32183427286210bce183c43288a90c5e18443fd83d512ee263a126c2bd149d038642d872e816f03440438099016e0b1c2b14087810e0a042b0408785da0264070824d010e1b62126c0990662093222bc0ff08330ac425a4331801e0264117875309160a1c46e80ff056209b2070c2ed0286115c20c82b105920cc435386e1050e0382198c2ed0286115c20c82c701fe094419c84df0c5e18d42cb87c505320cc44e1814d8bf2211400886d10ca6122c2e4844f089a053426ec30b09b90cc6176814306620bb422b828701c215a659e86d28833125434682870831115e25a82b101fe04fc22b42ed862a0bb416389a08acf297407f45638a7e001a1a1c00f068512d629e800688af0b1c25a822f08ad158615e826c8307000405b4087898a021a093c183000d035609380d48a9326f406a41d983b2035214ac29501a9016e02d80d483bf077c586453f931603520cec19d01a914f643980d48a6f169c06a408b81160352189c31301a9076e0ed80d48a5b26b406a407d80fa0352105c20b01a914960ef8a3c8a47189406a451f8c66035228bc93d01a9132e44b80d480ab015406a41eb83d603520f7c1ef01a907c60f880d4893b127406a41d783ae0352166c2cd01a908f611e80d4830f077c0c341fb83f603520fcc1f901a9015e02b80d4893f127c06a41f583ea03520fec1fd01a90ac615880d482ff05fc06a418383060352161c2c301a90ade15b80d4858f0b1c06a42bd857a0352034c06912c912fe5ba896480cf0a24033802683ab075406a4475837206ec02281be8413082431441f383e60352235c9a50d4d0fde285851107ed0b2616480d48883089456442e7828a04d4138c2e7043e09c2019c03301a910f64ce802887ef1aa40078694879714741fb43698a3e09aa102c4c7040a13021abc3cb01bd0cf6242826c800b001406a430f84920da204cc09901a90b762558356854f05b416e41198766070c2878795141a1d742368119054e0f744b742a7819a1a9a08cc75d07660a9c08c86a6854f0f5c236891f008a0c3c153833c8873282c50141198eba11b408c80cd0f0d10363aa84030eb9068640481a086b729a4350828b10820cc659e869886570f341ad41b392aa046204cc099028606cc1958099027e1a2c148c2870ac1026614886ff0cee0262195c183000d0c5633b869485230af4140898b000d04ae388812386560a44348812b02460f6c18a429181121c54007881502560a4418acb3d0e150a46044871505220f340914291819a1c320f6c40309d904ae0f6870507a21c3414886910112)))) (q (q (ReplayFast.packedGroup 6 0x13ba07ac20701f60a6a06ec7af0255016e128813701b9005602d88328007000c13f873b102603d415882c9002a03fa07ac31d01e90056117801481eb000c13f873b027e224c04440158f222eb446e400384b61d2c33f852d0f2227dc09082c701120af439d82b101fe09440f484df0916125c5ae8559076a005431780f50b2e11cc0014121863a09aa08bc1170111046607f84df103a0e341e340db8112105c06d4107882e022207ec2110be503de14c829b038e126a079c72f02121cf2059c6e10ad21b62034c0b30111019636f8027804e0a1c075402781e61b64013800100d20194370840309ea18d42fc810680cb0194013880b01ee061c00040f7804e0b82079c02702be03ac17b826a81d70a04079406989261b842858511077a0072013c6df004e1b3c007801d00d2142c370406981d601a436c80f701fa03fc26f886116b903f636f80690db203dc000829709ee0a443b3815b05b503de01380f385b21b3a075c0270d9e1b7c14382d8804f1b7c15f808901ca13ec013813b0d190396287801c816f124c2178884816b1f241ff818f109e126444487d3082205e41dd844c8133137c2cd863505320a6c27981c701ee03cc05b40698dbe000403486e10926100c27a86350bf2026436781430d1a204c560815b016a133c04440b5827e1b3a04cc0b50da61b7c03486e10002124c20184f50c6a17443178281057e0aac04480ff09be032c34684890db60f44180850f17820262065c50f004d02d60348b3d0dc101a603486de8103100c27a406985820196367800f0093142c00e402780920e5c00e800f004e018428886770245009e024801d004e136424581ed0c5e1fec0b5801d004e122c02484d903da18bc3fd8b3d00ca020403482ad11221d5a040c891092101a641d851480cb007401380490102048c032851507aa20ea032c48b09b207b431a85f9167a27bc1bb4027803a0124007873d051a009c03480650dc2212c075875c80cb01a4007873d051a039403280ca80d302040918177091e003c39e84ab00d226740a880fd03121b84109875d08da058a013c01d001e1cf4146874d0d0601240408123016a26c42558121023211b43ae807b07060bfc1b3847d08fe1234013802b066a18842db85b902921fec3d6884f08760efc05dca070891009e1cb823d0c4205fc2658155033607d401382c3017504861ee83d500f50466007883b0e79032e3c383d5074902d600e800f0e7a0a3405a883f01950396007873d01c70a3407540cb8dc21d34341801d00920204091875d0173085430188b5017102d6370801d0e9a1a0c0248081024602d4156875d017308542dc82ff07060cd401c832f0c8217ac2c680b9095e12a408e82cf132610dc17d40b9842a16e417f8383066a18542c68acb035218a205ac0710dc102160f0843309790206000848f010213640f686350bf218bc0428b3d09220a1c26b8ae111de0dda040c0850002123c12d878707aa02043ae838310960ccc057c4ab06cd02060408000810b0004534806501032114008899d0dc101961d9807b136101765e483490b99012600e805d01020124032812280f71d74506878680cb00041128287091e0fb416e8528809302040328049064e0f6c4b8404981120194193808107b6017400e807b0d761d3434180490f0e02140718916810b15fc2c387fb0be202d2024c07b0d760074032832701020f6c02e81a3001e1cf41468049078602f412482770b1a0d7c3d2892e80cb020403d801d010a003c0708529051a019204ec2450e85021602e80710039020603d801d001e2b5202ec07b003a003c56a807b003a003c02e80658d761cf202ec51100f61b8407c828d07b601ec08c87871082019404280cb00b901ee00e807b07ba0f6c1ea875517a62834014407b89d6007428a8081013a03fc05c800f015e068c339828d09b2122c569862f0c6a18dc3e287fb0bf2178c1d284ab14061984256843300f502e600e84eb0a2a020404e80ff0db22484057c28d06f6048a04ec01d010213ac28a809d02460004057859d0db102be000826301ce0afc25580890e12102c4418888813b13ac28a809d04b60a3415c83a4813b020436c8921003902062758515013a007404080b902460a3426c80af091613b431c85f10c761fb4317852909b2039417d87d517761b6a072c7d50da502e6146852916c502be1fa840b152e022204ec01d010203e2042c1b31539020625584d90916020422685f50bf21fec31a861709fe095427640818916136417c8081127613b201ec383062e279417c8303010213d4483862f0c6a18dc2ec85bb0bf2178c01e844e81030fd420583ab00ef02bc044401d8f26039438a814d0f0201dc1eb83db079a1aa43c48321010200740058794803b030c0728715010a1ebc2a9809d0039021612488310afd00763c980e50e2a0074124874f0d0e097c04289290b1a1f242408b2d06fa02e2042c0e50e2a1d3c34381890296097428e82450aca12ec0b881ff033102060a687810f2601dc1ed86a9079a1e241eb875f0706039438a874f0d0e0c5c01885df0282164c30486390b0e06540cb88e901021e541db87af0aa6027429083a308920fec0908407099214ba040c46f0f2501de03b86a9028601dc354879301ca1c5439f89d10f2a0204371828b074a04ec1ae82b9010902063c989d103ae) (q (ReplayFast.packedGroup 6 0xc60b887b90271004e04e873d00621c04009809f026e122c01e809115f21a541ae808d0c7618d431b87ed0bf2178c2a18ac1089a056c17c80c306a20e04263821307520ebc083810b021a27cc105847903f9030e04e873d091600c4380808d0c6a17e42268ac102ce00f404f809104922be434a863b0fda010c19386630aa6146a046c03d0122027c04e873d15f21a54193848b00621c043968663168e035c26d808d0b161f1406180d908c206540758ac1089a05ec0b140eb849217fc3f68043089202fc31540c3813a2cb439e408d813a1cf406b84db013e04dc01e8091091600c438087a70e2e004c5a3824915f20d7434a83270afe17d430980c30a862b042268381011a056c17c84c704260ea41d7810b0a4607ca06cc23b0b662ee418c40d7813a156439e40c38afe17d4021816308990246367809d0e7a00c43788700807b027439e80310e021c7c40d8091030a1cbc04e873d0916004c04f81370cc60e0c205813b09ea241c34a86350426208401e85f90e6e2b041e2815b06be03640ab81b8812300c43808249013a1cf42458013013e04dc04880fb09be1c5c1ae81c081230d7c0478168806300c436780130f42027c09b831506be04ec034403180022a340144013813e04dc1e683db0e6e1a540618031013e04dc1eb872f0706027439e83db0d2a0f3439b83210cc6043c24580130d9e0c94048870106ba2ee42c885e3098e050409982348123000407580370c5e18dc2c585e3098204ec252806904ba0cf40c487e0806f219c3b3803a8027027439e809f026e0f5c009812b000200dc079403b80d20cf2009c09f026e0f6c34a83d70e5e00ec04e873d07061cb4331817102820cfc2aa856b0b72035c0d883350026024409983ea821f027c09b83d70e5e0f6c34a810f0d9e00ec10e81110c3a15c40be812b0fd600020bec09f026e0f6c34a83d713da1cba088c09f026e0f5c397809d03ee1cf2087c10f02220a1431587008223043c088818904f5043e087809f026e0f5c39783830b22178c1024111813e04dc1ed83d70062043c192872f0706081430a884f1226113a087c09d09161cf2018c09f026e0f3439b83d70e5e0c5c04e873d07b61a5439686630bbe00c40a081970c1218e42fe88e909162d445a382fd02660dba073c4ab0e12192432285950b96152c1c4409d813a002c38040df82fa2a4204ec67713a2027c09b80df064e02740c286cc813b0c5433b89d1013a1cdc07380eb14ba043a073c0df062a0a9c000409d862a037c1c18001091e027c09b83cd01ce1b3c292803b0abe0be404e864681bf0c5433b89d1013e04dc39783d70222033406f87368223274404f813707ae00043d08244821f0ad41b4409f821e1b3c04f8701035a1cf42458110821f0e5c04f8701021e1cbc59e80610e79043e04f8701035a1cf457c810e835b027c380839700c1043e42b869481a7015c0fe409f91b6027c06986d70d9d034e18a80010346149406987370322030c08785d50359043e0c88b48813f027c069c10f07a208da04fc737071a0c54000866304821cf42498403010204ec31786350c6e12142ec85d109be2474049839f013e0934123842b01a622ca126c737071a124c04086350ba2100c27e424786da073c2538540848309044e84245933a1b3a120c4ab062a043c00080cd0e6e0f443d087c70d9d08de00087a1151a1b3a087c10f0e5e2cf458f410f8e5e2f84000403d81a200f2044c10f0111045608a80888227044c0444233858e0222117c2cd0111015602a80888217042c044410d821a022210fc41f011108561578088840f0b2c04441ff857e0222056c0ad0111015e02b808883d310740444101820202220efc4fb0a25075e27d82e2803b142400e41c7868e00720dec2d7003906d616a801c836710d400e41a9869a00720cdc2d300390666283801c831f143400e418780020a520c1c2250369058e17983ba82a30e3c1cc40ab85d602aa0a6c001145903ae14280ea828f0aac170404f809e2b52001c001000504de0278734823f09043d840e987ee1a9206ac41b0a9102d628689d70039023615b808880eb01d40cc407d85660222027c00f003a0b9403e877d03be035438587530a16013c3aa8201070602d430a8afd02da1f2426f86d9028e12cc07f404f8efa003c06a875300fa1d14193808d0ad6013c36c81430a9a210c34f404f80fa0cb402740d5847201f2027c77d001e0074285807d0efa1dfc02781770de21b640a1869f051e053405ac48f16820802027c77d00fa123c385804f0db2050c073869f07ba098c3aa8201027e185404487c916b1013e3be870b00fa0b940ef804f0286185434f81f700221d52046c7c9109e12643d9844f11122cc405a808c80fb1df4000812302861a7c03e875501aa1bc457c86d881ab003c3a9407d8efa003c3a9807d094a13ac09b407d8efa0004091800f003a050c3a9848b0de21b6406a877d001e0e0c3a987450ce62bdc10f823300fa16343e48135168e2cb411b407d8efa0004091800f0ea61c640b3817b02b6092434f86f10db20a3c339862b0c5202f40c481bb09a20c9408f80ff027e03a4044807d1735047e26f83b5027e06f41f1811f137503561c1821315fa137c06a80fe829b210c3aa41378efe122c1c184c114de185426f87c901fe2eac0a3412189be092c50d40fb9546) (ReplayFast.packedGroup 6 0x2c43ad80810706081409840b18816122c27a86350bf218bc2c58045047a2b040ad871a815b039435240a78022001c05380ac80bf015402f40ad8406025c07286df0d4a1df411e8077008e0bc402b820d01ae01544a740a78022001c024809701ca1b7c3528b3d0eb6011441981570995025e017868d05161a92041c14108c627fc1a28257034e2802031c0a500c6245a024c049000d01f63df85870b0a0e2c29987b708c627fc5008bd113ce0a4a024c0e50091014e13f81ff022100660bb80190492014c25b83d10f0d014e0bb80c300321d72017c289051a1b7a008c02900fa020c0088007012e05b4072874b0d4a1e445d68a6b07fa08942ff85f90af615c431a861710ce2d1c22082a3098e03fc25383810336065c18f81c50a7607940178052812f025c072813b0d49025e0ff80e507d1020e003807d01ca06140954011802201f404180970eb61e4453585f90c2e042204bc0e5000d020e0418065000e0044041807d091e09fc17280a70706039433f8791167a1df404b80b1006e0aac5b0862f0c6a18dc31c80ff079e1f1412185f90bc617c43c2857d089a13041f08395032a03e2053c0e50eb5020e003808300fa04ac065817c810704ac00386610bf218d4041876700fa021e0658790810719842fc86170c6a123c008800700fa01fc14480e50eb61e440fb87a7042603fc0cd810a81031d6c0fb8790802300440038a8d00ff032c36f407d831e001a008c1a3091e001c00880e5051203443a5867f00fa04ac05e87910ece18bc31a87c50bf2113c226815b02ca0f243be84dd0486083a03ec0e5002219842fc86350ece01260c78790808f01dc1ec4011831e0a240728791002204ac0ff80488023123c0bb86610bf2068431a808f01020f643be4007802604fc003400d9146021a003c00d0022004c0238143040e096c0d1807f0106001a024c1a3102602b4092400d808e004c00680110092029c28c8069092a01f407f88df1101029e023804900d2003424780130022068c409809700fa03fc05387910f4e18dc2f1820107b21d6a053c01100d2177204bc15f07cd0126009800d0452123c09b814300921a9c46c8080809304dc0238013001a123c00881a3102602b4024807d01fe025c3c887a7167a18d43ad804501de046424840978346204c4228b5f045a13c43ae4049808e00440d188130221011e006812b02ee047c009400d802604fc0098143001a00a402380490d49011e006822f008e087c06a84f9009201dc1cb853715be045446740478022043c006822f002604dc09582650092108427c867f0e9606ac24f8b8d145a03fc0238195026a1d6c062878507a606cc4a1862d014e025c1e540c5808e06540d58249071a051421f840107960e342ae8097018a15fa0a2c249044e085c1e5413583560bfc12787b502f60f2a08ac81d0621011e42381450b1a162c3d285a10f62157402340fb833a20ca07cc4a7088900360098143001a004c353801101f204fc3c8807707b60a3c5f240f980260034008813702d21e4409186a70e9a1a0c07c80fb022a1d7207dc2ff0706093c3da837d01f604bc2d482e681f7092448a848306ce17d422d8a9e81f31e44147874d0d060c9408a875d05fe03ec127812f0b521fb40a280f8825f0bfc2eb85ff02a206c422c411595f21e4207dc2ff070603ec1098acc81f70bfc3a68683156616a417387ed0b2a1ebc3d8815b06fa058c0dd40f9808e1ec2006c01302d204ac006848b081613d431a85f90a4e18ec317858b0ba604ba006c1690256122c07d8397001a1a5c325811506fd003600880fb02d204ac245871902ce05ec1cb813501fe1e9c31787c502420034010801f0cfe118407c413580ee122c0e0883307b62d8207dc1690256122c09b80810c761fb43cd813702d204ac00280fb01fd011e09a837d04e1009e0fe81f500aa05540234011804e1b7c0248010804f009c009821b02d2067a008c011004f050c00940118022019400886cb00261b8432986d10916009c205820909e9009e01380110dbe1a341ed80770b861b8208ac71902f6059c006c24b09be1e9c317863b0fda00341304011822a1a9c0138013029605a43c8815f002204fc03e40118f2203fc2c489b70022060c3ae414b96521c4a08ac11502ea004a013c14b0026009c36f81370f22100c0b4822111b22222013c137004e000442581750eba2f145468010829704dc009812b033e1b84245840309ea0924317863b0b1616a43f68629028a17ec09a87b1078215740a58650833f004c594812a82eb067c0b440f789ba0e9a04cc49904a2137c04d840f013213cc2e8862f0b2e0a640e7817501ed06c61be8452835b0af41f441a586ba04aa067c289019d065e15582a0830b0d743c8417d89c61e420b4c00100061a92062c2490fca162c3168451108e13a406281950891043e26282830466043a0b1c189034904e63d3837e822b1bc409540fb89be092c245849701f60e6c0b440d3893e034a048c1010122045401281eb05490446056826c80af07a402b8116821f02b4134410d85562d92085c21505e103ce10f8069124d03ae1b1811681b3135418480f681af06f40da8022818705dc052887911e102f609582c100fd027e272829d05be140a009c0130e750276288809c8123015408a408d885202f41b2403d80ee0eb2009c01311b5))) (q (ReplayFast.packedGroup 6 0x5c01b86370bc6032c0328019091e16b40168b03005100b6007801301960a0434c8757016e04ec01d401f895629ba00bc01d002e2cf43398745070601fc0328031000e003c009848f003e00b434f842507f2101c06b84d9110a2424537843304562c22016c031000e003c009807f0502019400f83a5003a005c59e83d50e422f4a00fc01d002e2cf403f80650062001c007801309a6035a00bc01d09d600643aa840d091e001c00e84d903da18d42e8862f0ff600643a0866900fe0194018800f00260a0404283a5142e007c34c81410126005c07f8147055609b40ad808f08aa118c225830b1612284423b81c9039a119200bc48f000e13640f681410c5e1fec2cb888504a2005c06a401f94d2124200ec07f00ca00c40038019091e00740078013003e0e0c06585ad064200b428880570d4e1e1c07f842f09ca2a545408189094a0d82016c01f141a01ec1088610803b001c03f80650062003c0098019009e007400fc0fd0eb900760038031001e004c1c1801d0a2226c200ec48f015e001a00cc007001e004c0188019003a136400f84b90a520a04095401d805a2a340168019072e00c40298327000e003c00985290a220a04341874d003a04aa016c007001e004c00c8031017a032c016828100ca210428880570f0e159c353402d800e12ac193848f005a04aa00cc007003213642ac86350bf229ac0188007001e004c00c801f01c6014c0d28065009604ec34f404b82760d6a00fc00709b2156431b85e30c6a17e431787fb0f8a123c2558b5d146e280c2cc8a6f08ba2ddc226822b03c20d4c2a08358803300c4003800f002600644ce80e300a604ec2354019800e003c0098053003204ec05640198062001c0078013003e014c247812b011a006403086e080330a2c0058019039500b60bb866110a20c6c2fa8387070208643e287fb0b32298c22e843b00e60c643de8a70803f00c4003800f002614443a6877f047204ac0038031001e004c247801f01fe051c0ad806f089e086411585f50bf21f143fd86170b3209bc450401f800e12fc00f80b0802f026c00384d90ab218bc2cb863500b602640258179061600b400b403f80d6001a018c031000e13642ac867f0e9602140144031800e030c0b6848f044a01bc4fb401d844a05b42478951049200744b380310b0a028c04a85790a6201440ae851a803b123c0b6822512ce15e40f3804d03c6088c2cd8951049215bc3de80310b0a06340c585310f6e24ac243801d03a615cc2bb853900b204b401f40c38f22001c007801300fe0b041f440b184a2001c272848f13ae12fc2a786410c8a06542a285cb09b9014e003805309b2003c00980b1018612e4095806905020cf426985288187001c21e80b1000e014c0078013091e06940ff8281019601944268841018603143bc8a5d01af03fc0c08146818b1364007840303da18bc31a85d90ba2251c049814114be03143fd859709b204cc442825101ab10b407a40c5802603fc59f81468163001c029859d00a6001c0078013006a0692042c0070c6e178c31a85f90c5e1fec3e284d9091e12ac5608a03095a130c260843b0109014e003800f002602c403f806900a60a040628529067a295c0324053800e003c009807f01621e44079878500a6033435240bd8a520a2c43b40478dbe025c02386a4816302f40278007001e004c03f80bd01960314032846b0502267418085110f0e0e340588006818b001c0078013050207fc4268621000e003c23d801281870aec24a40bd800e003c009807f087a00d2058c1530bee176a056c25b015a032c1fb86a6815b02f43c840838a8e0c2c12489170ade15fc2c38585031a062c2c585570a661edc0998082811b002c3bf407f805204ac0bb8007091e2144255844f06360e1c1c085f504321f143fd859908ba1022039c5b10b6a0d0416784e10866280a02bc27d021901263fd858b131e02341c4403583fe0fa200ec0d9000f01fc09d800680231df41ab8784800f02c403f801100e60004024800701861df2003c01100e601a420c801100e600040348007057a031402b82ef05d214f4024807f016200d427580d5003a06a405681c703ba015425081f881ab01a402b80010236041c1f88112818b049c13440c38186053407f40c38916100c5b481410b1a068c06884df03da18d42fc8ba307be1dac227808f02b6061a01ac001006a1df4061806908ad00d60c8848b08062da42c686030ad60de401a819104e600043a58833029a052407f837504f1030e12884df09160004470858d109e1f2422681ed09da0be43be83f500d20ec2058c007002201cc040c2bd00020fa203fc01102d201ce095807f00e60124205848b09ea189c31d4073810201ca044c48b02e22d02039c011000e080c0248073011203fc0cd80b08113122c101824b0f4e18ec3f6808901630bc4072823d0dbd022610180d7076a01540788089011e0372039c07f00e603fc00881c10c0e00440e08007051620ca039c04909161e9c317858b0ba6012424587a70c761fb42a9824b04be059c021862f0242147431b85e30b1603040398141055102b60cc81a9038e008c06d8b8c80ff01fc09581710092020420580a789162b8a040c0490022001c072823f14a901fe0538007025602b4003809700fe001c00880490816122c27a86370bc613ac17280e50cfe) (q (ReplayFast.packedGroup 6 0x13ac06882e5001e004400e8383003215fc2db85f50c26010c10280090c92165400d4009800e0e0c50c80088033001c272858b0b2e1fec0608847131e10a41a7892501e228d40a7814100310076172801c802302f4008403589d60b94288801d00921e12017c005002e003410f820309f100b617280ff013a28b200dc847096201b2004c017040a131c0a08235003619a2002c023000e00b40178791136200140048a5d0f0e0f34073402f807e00a2016c00f002e001c339877f0efa000c26c80010246122c0b88249011225fc0db802f07f2101c0168b1502de16341b8402d800e15fc2c287fb0f6e108c50083408047008c014802d0d4e001c26c8017091624ec09c402d819600ae0ef8006804703a4006821f002e05a40958203000e01dc0658117005a00f407f878509f2276c23e853703d607c40f786490c82233c04587ed109e031c023400d89d6003c0064021846206dc01c8b0f0c39004e04386a6801f003c1cb80210046005c01580010246151c18582f3014205c41248083122e08c401b400f8056001c00780130a22005c015800102460e5c0108023000e003c00986830e9a1a9c01d875d00e2038a015c02b027600d2015c03501a2005c1cb80210cfe1d2c01180410256053407f802b07ea2e42015c04b02e600ac32485950282099a015c04b02c205cc00384e504a225fc00b80a907e601342c58597071200ac05f89b8809b05840b980070b9a184c04983730a3a06dc211404b800e1394099825112fe005c025858b0b2e1fec423838901520fcc0c580bf02820742025c00709ca04cc128897f0b9a17d40a0809317a20aa41f5834b085a06ba020c3970042008c01a80d10e9605c40ac82490106151c48b8231061600de2bf858b06e100d6010801702d204ac1cb8023006a018c0144035802e05a40958007072e008401188ab0cfe1d2c01d8037145a03fc52b80350f4a213c1ce4035800e190401a898e806f0e5c01080230e9619fc00b8169025600dc01dc0b9000d00de00b8169025609241cb8021004622ac33f8007001e097c2bf85870b161fec22f85f112ba00d408e8078806b1d6c3528007085210bc3c28491077100be0b880a6805b044c080801480570e2450f809e800b005c0024027802e0ea406f836303f5007e00780128007001c001802309b2007c03286d10ca61b64346848b025607b4050862f08d2205c3b587fb02f6059c182838f072202a4224401f804e001c00b80010006003c0098023025600ac34f802d003e19cc0038745084a101c1fc836b0706122c00384d9098226d4309401f8706122c00384d9003d00b60138007002e0004001800f0026008c095802b0d3e0a2c3aa8841000e03343bc402b8916001c26c835b03da0284317863b102e1dac3fd853505e60c141c789f1142e05045848500804f001c01184eb03bd008e003800f002626ac00b8023000204ac013800b1361009e0118007001e000c015877f0d4e04ec00b800102561a9c009828b047a080c0168383000e12ac1b3847d064e028400b8249004e056c417402d8eba001c14580cd10821e1a015c007001e0272011c9f70efa000c352867f0e96001c00780130956008c17f838302760d9c01a812b0142037412787ed025d008e0038017001e004c00186a50efa08f409d800709561a9400b8791058a19fc3a5803502560284124807d02b605ec0b380d3004603fc0ed8421171a02441894023800e12ac27287090046190432284010a8a172c2234023800e12ac27287090c8219143d685450b9603da001c007001e004c00184eb09b2008c36f86d9091607b4059862f15c2038a011c0070006003c009802f004600ac194848b000e136459e81ed0c5e1fec003889109220e92015c03f0005008e001877d004300a400384d9091624ec0f64003800e003c00989ab0052000c006c04f0ef9000e0118007001e004c00b8003025600bc17f800d070612ac1b38aeb091a11fc01082f50a2200ac20288f30b9a17443e285ed095a04f41ac84428057005c11e80030256080c178802b01fe009402a85170c4100ae17f800709560e0c57582f500420d9c23f848d09ca12fc38481950c821eb4427825902a202ea006c02305fe001c0078013002e0c9c0178791037e0e0c162823d05e200340158041066a00942db80ff0ff602d2011c007001e004c4d58007001e007400b802d0046001c0078013047a011419180e301f500b63be86bb0efd008e003800f003a001c0078013002e08f4001812b005e011401183dd07a61e441c6842f00ba0924162843909ca0bc407f800d004a0cdc02f4023808a001c0078013002e08f4001812b005e00b4052803708da27e441e815b00ba008c0e14037800e003c009802f005a101400b80030256029411e805d0f0a008c0ad84750312259430186050f5a190c48d816a8047001c0078013005e00b400b84ab000604ac018847d006e11b43c882c5007603fc4378067070a008c01281d5054a13e41f781048077226431e8708806f0114003800f0026005c11e883d1012179a018c0070956113c03785f50bf21f143fd861714c611742cc85cf0876228418c8381070e01ca016c013002e08f400382030a3e007402280ed001a04a4236883302fe02ac0e081d6803b03843ad4019908e284c03a4017800e10f400e800700fe00c400780130502) (ReplayFast.packedGroup 4 0x3801f0012003c0058005000e005c3be80010246000c0b8830f009d002e014800b000e007c2888007003e0014006801309b224ec2e3400b8052002c095800700e200a4003801f002e1b7c11e802b058a003404b86a500221d6c0df8a0d0f0a0f3c419817f0a5607640aa84a3004d004600686a5000e007c04b8029002e00ac36f8045002203fc25f8189099620ca008c00f103a005c003801f058a00a400880cf004a1542008c017000e007c1628327076600442fa8019082a005200cc017001e207419d83128023001c255801f002e08f43e287fb14c6259421d8319031216cc23a845902b600c2006c13b0009002e003801f002e00040d682bd0052295c07f80c905d200ca002c005003e001a002c00500131d2c28880170002048c124800705e61d34081848b0325001600380050012005c006802d09ca087c011820304a225fc52b8a5d001604ac27c847d0022162c2cb87fb006a174c060884707120fcc0548021031602fc0e840118afe17d4063400b801a087c00b8203000201a43c283b1124e03aa004c023000a005c016802f08fa020409580110012002c33f4011800e092c4eb84670c920e1c3f68595008609d2004c017000a003401680070046020452e802f093a127c23e812b0496))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z758 16)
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
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1132 7),(R u48 Z2340 48),Z3784⟩,⟨(R u71 Z370 71),Z1433,(R u56 Z2755 56),(R Z3934 u60 60)⟩,⟨Z635,Z1727,(R (R (R Z3233 u31 31) u59 59) u64 64),Z4019⟩,⟨Z892,(R u56 (R u48 Z2025 48) 56),Z3564,Z4139⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1193,Z2375,Z3835⟩,⟨Z456,(R (R Z1495 u89 89) u125 125),(R (R Z2800 u114 114) u120 120),Z3952⟩,⟨(R u7 Z723 7),(R Z1813 u97 97),Z3322,Z4056⟩,⟨(R Z969 u91 91),(R (R Z2140 u44 44) u58 58),Z3614,(R Z969 u91 91)⟩⟩,⟨⟨Z184,Z1222,(R u48 (R u16 Z2450 16) 48),Z3882⟩,⟨(R u27 Z499 27),Z1539,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3975⟩,⟨(R u48 (R u16 Z776 16) 48),(R u37 (R Z1888 u5 5) 37),Z3385,Z4079⟩,⟨Z1021,(R Z2218 u105 105),Z3660,Z1021⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3908⟩,⟨Z587,(R Z1604 u91 91),(R u57 Z3116 57),Z3997⟩,⟨(R u50 Z868 50),(R u101 Z1937 101),Z3469,Z4114⟩,⟨Z1077,(R u37 Z2281 37),Z3722,Z1077⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1148 7),(R u48 Z2344 48),Z3791⟩,⟨(R u1 Z396 1),Z1437,Z2762,Z3938⟩,⟨Z685,(R u50 Z1731 50),(R (R Z3263 u123 123) u125 125),Z4024⟩,⟨Z917,(R (R Z2058 u112 112) u120 120),Z3570,Z4146⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u56 Z1197 56),Z2382,Z3861⟩,⟨Z461,(R (R Z1499 u89 89) u125 125),(R u56 Z2808 56),Z3959⟩,⟨(R u71 Z748 71),Z1819,Z3328,Z4063⟩,⟨Z976,(R (R Z2164 u105 105) u122 122),Z3619,Z976⟩⟩,⟨⟨(R Z190 u66 66),(R u57 (R u27 Z1239 27) 57),(R u121 (R u113 Z2532 113) 121),Z3886⟩,⟨Z515,Z1544,(R u57 Z2924 57),Z3980⟩,⟨Z811,(R u101 Z1895 101),Z3412,Z4093⟩,⟨Z1027,(R (R Z2222 u105 105) u123 123),Z3672,Z1027⟩⟩,⟨⟨(R u71 Z331 71),(R Z1335 u89 89),Z2682,Z3915⟩,⟨(R Z595 u80 80),(R u128 Z1639 128),(R u57 Z3124 57),Z4002⟩,⟨Z875,(R u101 Z1941 101),Z3508,Z4122⟩,⟨Z1104,(R u37 Z2294 37),Z3758,Z1104⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1177,Z2349,Z3823⟩,⟨Z443,(R Z1441 u91 91),(R u56 Z2767 56),Z3942⟩,⟨(R Z700 u80 80),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u128 Z3303 128),(R Z4031 u60 60)⟩,⟨(R u27 Z926 27),(R u57 Z2074 57),Z3577,(R Z4165 u60 60)⟩⟩,⟨⟨Z156,(R u56 Z1201 56),(R u48 Z2389 48),Z3874⟩,⟨Z482,Z1531,Z2817,Z3964⟩,⟨(R u48 (R u16 Z762 16) 48),(R Z1841 u52 52),Z3335,Z4068⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2168 u105 105) u122 122),Z3644,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z267,(R u57 (R u27 Z1248 27) 57),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3898⟩,⟨Z546,Z1582,(R u128 Z3095 128),Z3985⟩,⟨(R u65 Z840 65),Z1905,Z3425,Z4103⟩,⟨(R Z1046 u5 5),Z2257,Z3710,(R Z1046 u5 5)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z1339 u89 89) u122 122),(R u37 Z2703 37),Z3920⟩,⟨Z599,(R Z1653 u80 80),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4007⟩,⟨(R u50 Z879 50),(R u37 (R u7 Z1973 7) 37),Z3515,Z4128⟩,⟨Z1121,(R u101 Z2317 101),Z3762,Z1121⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z1186 56),Z2365,Z3829⟩,⟨Z452,(R (R Z1469 u30 30) u31 31),(R u50 Z2771 50),Z3948⟩,⟨Z705,Z1787,(R u128 (R (R Z3316 u112 112) u120 120) 128),Z4051⟩,⟨Z940,Z2124,Z3591,Z940⟩⟩,⟨⟨Z160,Z1210,(R Z2432 u112 112),Z3878⟩,⟨(R (R Z490 u66 66) u73 73),Z1535,(R Z2853 u120 120),Z3969⟩,⟨(R u16 Z770 16),Z1866,Z3353,Z4074⟩,⟨Z1017,(R (R Z2193 u44 44) u59 59),Z3653,Z1017⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1254 57),Z2594,Z3902⟩,⟨Z574,Z1594,(R u57 Z3106 57),Z3990⟩,⟨(R u113 (R u65 Z856 65) 113),Z1931,Z3439,Z4109⟩,⟨Z1056,Z2264,Z3716,Z1056⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2736 101),Z3924⟩,⟨(R Z620 u5 5),Z1712,(R (R Z3209 u122 122) u125 125),(R Z4014 u60 60)⟩,⟨(R u50 Z883 50),(R u101 (R u71 Z1999 71) 101),Z3530,Z4132⟩,⟨Z1126,(R u48 Z2332 48),Z3778,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1135 7),(R u48 Z2341 48),Z3786⟩,⟨(R Z386 u80 80),Z1434,(R u56 Z2757 56),Z3935⟩,⟨(R (R Z647 u69 69) u73 73),(R u50 Z1728 50),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4020⟩,⟨Z895,(R u56 (R u48 Z2028 48) 56),Z3566,Z4142⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1194,(R Z2378 u112 112),Z3837⟩,⟨Z457,(R (R Z1496 u89 89) u125 125),(R (R Z2802 u114 114) u120 120),Z3955⟩,⟨(R u71 Z742 71),(R Z1814 u97 97),Z3323,Z4057⟩,⟨Z970,(R (R Z2141 u44 44) u58 58),Z3615,Z970⟩⟩,⟨⟨Z185,Z1225,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3883⟩,⟨(R u27 Z503 27),Z1540,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3977 u60 60)⟩,⟨(R u48 (R u16 Z777 16) 48),(R u101 Z1889 101),Z3386,Z4082⟩,⟨Z1022,(R (R Z2219 u105 105) u123 123),Z3663,Z1022⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1312 u28 28) u58 58),(R (R Z2619 u52 52) u59 59),Z3909⟩,⟨Z588,(R Z1605 u91 91),(R u57 Z3117 57),Z3998⟩,⟨Z869,(R u101 Z1938 101),Z3495,Z4115⟩,⟨(R Z1098 u30 30),(R u37 Z2285 37),Z3733,(R Z1098 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1163 71),(R u48 Z2345 48),Z3792⟩,⟨(R u1 Z398 1),Z1438,(R u56 (R u50 Z2764 50) 56),Z3939⟩,⟨Z696,(R u50 Z1732 50),(R u128 Z3291 128),Z4025⟩,⟨(R u27 Z919 27),(R (R Z2061 u112 112) u120 120),Z3572,(R Z4159 u60 60)⟩⟩,⟨⟨Z141,(R u56 Z1198 56),(R u48 Z2383 48),Z3866⟩,⟨Z462,Z1527,(R u56 Z2811 56),Z3960⟩,⟨(R u71 Z749 71),Z1825,Z3331,Z4064⟩,⟨Z982,(R Z2165 u105 105),Z3620,Z982⟩⟩,⟨⟨Z261,(R u57 Z1242 57),(R u50 Z2560 50),Z3895⟩,⟨Z526,Z1545,(R u57 Z2925 57),Z3981⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),Z3413,(R Z4097 u60 60)⟩,⟨Z1028,Z2251,Z3674,Z1028⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1336 u89 89) u122 122),Z2683,Z3916⟩,⟨Z596,(R u128 Z1641 128),Z3158,Z4003⟩,⟨Z876,Z1958,Z3509,Z4123⟩,⟨Z1112,Z2299,Z3759,Z1112⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1182,Z2354,Z3826⟩,⟨Z444,(R Z1442 u91 91),(R u56 Z2768 56),Z3944⟩,⟨(R Z701 u80 80),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u128 (R (R Z3311 u112 112) u120 120) 128),Z4032⟩,⟨(R u27 Z928 27),(R u57 Z2076 57),Z3578,(R Z4166 u60 60)⟩⟩,⟨⟨Z157,(R u56 Z1202 56),(R u48 Z2392 48),Z3875⟩,⟨Z485,Z1532,Z2824,Z3965⟩,⟨(R u48 (R u16 Z765 16) 48),(R (R Z1843 u44 44) u52 52),Z3337,Z4069⟩,⟨(R (R Z995 u28 28) u52 52),Z2170,Z3645,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R Z269 u5 5),(R u57 (R u27 Z1250 27) 57),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3899⟩,⟨(R u16 Z547 16),Z1583,(R u128 Z3096 128),Z3987⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1906 37),Z3427,Z4104⟩,⟨(R Z1049 u5 5),Z2258,Z3712,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R u27 Z1362 27) u28 28) u31 31),(R u37 Z2710 37),Z3921⟩,⟨Z602,(R u37 (R u1 Z1666 1) 37),(R (R Z3183 u30 30) u58 58),Z4008⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1974 7) 37),Z3521,Z4129⟩,⟨Z1123,(R (R Z2325 u105 105) u125 125),Z3763,Z1123⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1187,Z2372,Z3830⟩,⟨Z453,(R (R Z1470 u30 30) u31 31),Z2773,Z3949⟩,⟨(R u16 (R u7 Z707 7) 16),Z1788,Z3317,Z4053⟩,⟨Z944,Z2126,Z3593,Z944⟩⟩,⟨⟨Z161,Z1213,(R u48 Z2437 48),Z3879⟩,⟨(R (R Z491 u66 66) u73 73),Z1536,(R Z2856 u120 120),Z3970⟩,⟨(R u48 (R u16 Z771 16) 48),Z1868,Z3380,(R Z4076 u60 60)⟩,⟨Z1018,(R (R Z2194 u44 44) u59 59),Z3654,Z1018⟩⟩,⟨⟨(R u71 Z319 71),Z1288,Z2613,Z3903⟩,⟨Z575,Z1595,(R u57 Z3110 57),Z3991⟩,⟨Z864,(R u101 Z1932 101),Z3443,(R Z4111 u60 60)⟩,⟨Z1058,Z2265,Z3718,Z1058⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u113 (R u101 Z2738 101) 113),Z3929⟩,⟨(R Z621 u5 5),Z1723,Z3211,Z4015⟩,⟨(R u50 Z884 50),(R u101 (R u71 Z2000 71) 101),Z3534,Z4135⟩,⟨Z1127,(R u48 Z2333 48),Z3780,Z1127⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u7 Z1139 7),(R u48 Z2342 48),Z3787⟩,⟨(R u1 Z389 1),Z1435,(R u50 Z2758 50),Z3936⟩,⟨Z652,(R u50 Z1729 50),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4022⟩,⟨Z901,(R u48 Z2029 48),Z3568,(R Z4144 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1195 56),(R Z2379 u112 112),Z3841⟩,⟨Z459,(R Z1497 u125 125),Z2806,(R Z3957 u60 60)⟩,⟨(R u71 Z745 71),(R Z1817 u97 97),Z3325,Z4060⟩,⟨Z971,(R Z2142 u58 58),Z3616,Z971⟩⟩,⟨⟨Z187,(R Z1232 u120 120),(R u121 (R u113 Z2525 113) 121),Z3884⟩,⟨(R u27 Z509 27),Z1541,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3978⟩,⟨(R u48 (R u16 Z778 16) 48),(R u101 Z1891 101),Z3388,Z4085⟩,⟨Z1023,(R (R Z2220 u105 105) u123 123),Z3665,Z1023⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1313 u30 30) u58 58),(R Z2645 u123 123),Z3910⟩,⟨(R Z593 u80 80),Z1606,(R u57 Z3118 57),Z3999⟩,⟨(R u50 Z871 50),(R u101 Z1939 101),Z3500,Z4116⟩,⟨Z1099,(R u37 Z2287 37),Z3745,Z1099⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1167 71),Z2346,Z3801⟩,⟨(R u1 Z405 1),Z1439,(R u56 (R u50 Z2765 50) 56),Z3940⟩,⟨Z697,Z1734,(R u128 Z3294 128),Z4026⟩,⟨(R u27 Z922 27),(R u57 Z2067 57),Z3574,Z4160⟩⟩,⟨⟨Z152,Z1199,(R u48 Z2385 48),Z3868⟩,⟨Z478,Z1528,(R u56 Z2813 56),Z3961⟩,⟨(R u16 Z759 16),Z1831,Z3332,Z4065⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2166 u105 105) u122 122),Z3632,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z264,(R u57 Z1244 57),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3896⟩,⟨(R (R Z540 u73 73) u91 91),Z1546,(R u57 Z2928 57),Z3983⟩,⟨(R u1 Z817 1),(R u101 Z1901 101),Z3417,Z4099⟩,⟨Z1030,Z2252,Z3707,Z1030⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1337 u89 89) u122 122),Z2693,Z3918⟩,⟨(R Z597 u80 80),(R u128 Z1647 128),(R (R Z3179 u58 58) u64 64),Z4005⟩,⟨(R u50 Z877 50),(R u37 (R u7 Z1962 7) 37),Z3510,(R Z4126 u60 60)⟩,⟨Z1115,(R u101 Z2304 101),Z3760,Z1115⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1183,Z2361,Z3827⟩,⟨Z446,(R Z1445 u91 91),(R u56 Z2769 56),Z3945⟩,⟨(R Z702 u80 80),Z1765,(R u128 (R (R Z3314 u112 112) u120 120) 128),Z4033⟩,⟨(R u27 Z932 27),(R u57 Z2080 57),Z3579,Z4167⟩⟩,⟨⟨Z158,Z1203,Z2420,Z3876⟩,⟨(R (R Z487 u66 66) u73 73),Z1533,Z2843,Z3966⟩,⟨(R u48 (R u16 Z768 16) 48),(R (R Z1844 u44 44) u52 52),Z3339,Z4070⟩,⟨(R (R Z996 u28 28) u52 52),Z2185,Z3651,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z287,(R u57 (R u27 Z1251 27) 57),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3900⟩,⟨(R u16 Z551 16),Z1588,(R u128 Z3097 128),Z3988⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),Z3433,Z4105⟩,⟨Z1051,Z2259,Z3713,Z1051⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u37 Z2716 37),Z3922⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4009⟩,⟨Z881,(R u101 (R u71 Z1988 71) 101),Z3522,Z4130⟩,⟨Z1124,Z2329,Z3775,Z1124⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 Z1189 56),Z2373,Z3832⟩,⟨Z454,(R Z1473 u31 31),Z2788,Z3950⟩,⟨(R u16 (R u7 Z710 7) 16),Z1791,Z3319,Z4054⟩,⟨Z947,Z2135,Z3596,Z947⟩⟩,⟨⟨Z162,Z1219,(R u48 (R u16 Z2439 16) 48),Z3880⟩,⟨Z493,Z1537,(R u56 Z2869 56),Z3971⟩,⟨(R u48 (R u16 Z773 16) 48),Z1869,Z3382,Z4077⟩,⟨Z1019,(R (R Z2195 u44 44) u59 59),Z3656,Z1019⟩⟩,⟨⟨(R u71 Z320 71),Z1296,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3904⟩,⟨Z580,(R Z1601 u91 91),(R u57 Z3111 57),Z3994⟩,⟨Z865,(R u101 Z1934 101),Z3445,Z4112⟩,⟨(R Z1075 u69 69),Z2269,Z3719,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),Z1431,Z2753,Z3930⟩,⟨Z628,(R u50 Z1724 50),Z3225,Z4016⟩,⟨Z885,Z2011,Z3545,(R Z4137 u60 60)⟩,⟨Z1128,Z2335,Z3782,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u7 Z1145 7),(R u48 Z2343 48),Z3789⟩,⟨(R u1 Z392 1),Z1436,(R u50 Z2760 50),Z3937⟩,⟨(R u16 Z653 16),Z1730,(R u128 Z3245 128),Z4023⟩,⟨(R (R Z913 u66 66) u114 114),(R u56 (R u48 Z2031 48) 56),Z3569,Z4145⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1196,(R Z2381 u112 112),Z3854⟩,⟨Z460,(R (R Z1498 u89 89) u125 125),(R u56 Z2807 56),Z3958⟩,⟨(R u71 Z746 71),Z1818,Z3327,(R Z4062 u60 60)⟩,⟨Z973,(R (R Z2143 u44 44) u58 58),Z3617,Z973⟩⟩,⟨⟨(R Z189 u66 66),(R Z1233 u120 120),(R u121 (R u113 Z2529 113) 121),Z3885⟩,⟨(R u27 Z512 27),Z1543,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3979⟩,⟨(R u16 Z779 16),(R u101 Z1892 101),Z3390,Z4087⟩,⟨Z1025,(R Z2221 u123 123),Z3670,Z1025⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2681,Z3913⟩,⟨(R Z594 u80 80),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u57 Z3123 57),Z4001⟩,⟨(R u50 Z873 50),(R u101 Z1940 101),Z3501,Z4117⟩,⟨(R Z1102 u30 30),(R u37 Z2291 37),Z3756,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u71 Z1172 71),Z2348,Z3806⟩,⟨Z440,Z1440,(R u56 (R u50 Z2766 50) 56),Z3941⟩,⟨(R Z699 u80 80),Z1749,(R u128 Z3297 128),Z4029⟩,⟨Z924,(R u57 Z2070 57),Z3575,Z4161⟩⟩,⟨⟨Z155,(R u56 Z1200 56),(R u48 Z2388 48),Z3873⟩,⟨Z479,Z1529,(R u56 Z2815 56),Z3962⟩,⟨(R u16 Z761 16),(R (R Z1839 u44 44) u52 52),Z3333,Z4067⟩,⟨(R Z993 u52 52),(R (R Z2167 u105 105) u122 122),Z3635,(R Z993 u52 52)⟩⟩,⟨⟨Z266,(R u57 Z1245 57),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3897⟩,⟨(R (R Z545 u73 73) u91 91),Z1581,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3984⟩,⟨(R u1 Z823 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3424,Z4101⟩,⟨Z1032,Z2253,Z3708,Z1032⟩⟩,⟨⟨Z334,(R (R Z1338 u89 89) u122 122),(R (R Z2694 u114 114) u120 120),Z3919⟩,⟨(R Z598 u80 80),(R u128 Z1650 128),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4006⟩,⟨Z878,(R u37 (R u7 Z1971 7) 37),Z3512,(R Z4127 u60 60)⟩,⟨Z1118,(R u101 Z2311 101),Z3761,Z1118⟩⟩⟩,⟨⟨⟨Z61,Z1184,Z2362,Z3828⟩,⟨Z450,Z1447,(R u50 Z2770 50),Z3946⟩,⟨(R Z704 u80 80),Z1773,(R u128 (R (R Z3315 u112 112) u120 120) 128),Z4050⟩,⟨(R u27 Z935 27),Z2117,Z3589,(R u27 Z935 27)⟩⟩,⟨⟨Z159,Z1209,(R Z2429 u112 112),Z3877⟩,⟨(R (R Z488 u66 66) u73 73),Z1534,Z2850,Z3968⟩,⟨(R u16 Z769 16),Z1861,Z3351,Z4071⟩,⟨Z1006,(R (R Z2191 u44 44) u59 59),Z3652,Z1006⟩⟩,⟨⟨Z293,(R u57 Z1253 57),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3901⟩,⟨(R (R Z570 u28 28) u44 44),Z1589,(R (R Z3102 u122 122) u123 123),Z3989⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1913 37),Z3437,Z4106⟩,⟨Z1054,Z2263,Z3715,Z1054⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R Z2722 u49 49),Z3923⟩,⟨Z609,(R u37 (R u1 Z1677 1) 37),(R u128 Z3200 128),Z4012⟩,⟨(R u50 Z882 50),(R u101 (R u71 Z1997 71) 101),Z3524,Z4131⟩,⟨Z1125,(R u48 Z2330 48),Z3776,Z1125⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 Z1191 56),Z2374,Z3833⟩,⟨Z455,(R Z1494 u89 89),Z2799,Z3951⟩,⟨(R u7 Z716 7),Z1799,Z3321,Z4055⟩,⟨(R Z964 u91 91),(R (R Z2138 u44 44) u58 58),Z3613,(R Z964 u91 91)⟩⟩,⟨⟨Z163,Z1220,(R u48 (R u16 Z2444 16) 48),Z3881⟩,⟨(R u27 Z496 27),Z1538,(R u56 Z2875 56),Z3972⟩,⟨(R u48 (R u16 Z774 16) 48),Z1870,Z3384,Z4078⟩,⟨Z1020,(R (R Z2217 u105 105) u123 123),Z3658,Z1020⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3907⟩,⟨Z586,(R Z1602 u91 91),(R u57 Z3112 57),(R Z3996 u60 60)⟩,⟨Z866,(R u101 Z1936 101),Z3446,Z4113⟩,⟨Z1076,(R Z2270 u112 112),Z3721,Z1076⟩⟩,⟨⟨(R u71 Z367 71),Z1432,(R u56 (R u50 Z2754 50) 56),(R Z3933 u60 60)⟩,⟨Z629,(R u50 Z1726 50),(R (R Z3232 u59 59) u64 64),Z4018⟩,⟨Z891,(R u48 Z2022 48),Z3563,Z4138⟩,⟨Z1129,Z2339,Z3783,Z1129⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
