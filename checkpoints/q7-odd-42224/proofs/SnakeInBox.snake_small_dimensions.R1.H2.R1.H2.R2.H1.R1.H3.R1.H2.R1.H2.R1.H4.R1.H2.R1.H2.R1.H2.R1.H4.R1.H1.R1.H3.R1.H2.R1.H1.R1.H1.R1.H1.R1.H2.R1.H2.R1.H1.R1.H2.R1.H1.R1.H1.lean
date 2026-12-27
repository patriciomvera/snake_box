import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2292802 : Store4 := (node (node (node (node (node (lf 155653) (lf 1035923583082487942) (lf 120960776315076) (lf 3252619)) (node (lf 1187857) (lf 1450033) (lf 139103053766869) (lf 3342675)) (node (lf 119309428007061) (lf 105015911211163) (lf 884804) (lf 131951596797976)) (node (lf 53328528744465) (lf 876621) (lf 110620845065368920025317422) (lf 109964048269376))) (node (node (lf 319495) (lf 8560118009301034123400) (lf 999917878962077846) (lf 3293455)) (node (lf 14027071633) (lf 62126769446929) (lf 9298154428528259072156) (lf 3342703)) (node (lf 120409073885339) (lf 532528) (lf 128108608430249) (lf 16912711708)) (node (lf 123705863938193) (lf 7315496973) (lf 62129722499121) (lf 16913072200))) (node (node (lf 79791760605864921497911300) (lf 1053944579064422562) (lf 1008925627905638552) (lf 3326245)) (node (lf 10182981046450943836164) (lf 106114751733905) (lf 123710025162911) (lf 12885426183)) (node (lf 990879889489084556) (lf 5704884293) (lf 1925291) (lf 12081004588)) (node (lf 11476967587) (lf 1827023) (lf 1007699) (lf 131955623329876))) (node (node (lf 112160656195725) (lf 1062946280693907620) (lf 14967070875) (lf 3293509)) (node (lf 84023517438318590189256710) (lf 409638) (lf 123710025212113) (lf 2064519)) (node (lf 14966579351) (lf 40136939708425) (lf 139104127393965) (lf 1695924)) (node (lf 99517413499043) (lf 132505178546321) (lf 69827243663455) (lf 99517413499043)))) (node (node (node (lf 1335431) (lf 22542605918217) (lf 120960574849172) (lf 3326211)) (node (lf 2214731785) (lf 35737416622121) (lf 139103322218709) (lf 3277149)) (node (lf 7969822190145161576596) (lf 106115691405487) (lf 7248314404) (lf 94568469331996)) (node (lf 87046200935750735069642768) (lf 1794253) (lf 140203907735787) (lf 117660629778496))) (node (node (lf 1368199) (lf 32438613270563) (lf 122060220711062) (lf 3277077)) (node (lf 1812127763) (lf 97318524526761) (lf 53332690034719) (lf 10200743943)) (node (lf 18143888187405) (lf 4362469408) (lf 131957033337000) (lf 102265856147496)) (node (lf 123708011454617) (lf 14832738501) (lf 62129655382064) (lf 14362992726))) (node (node (lf 110512261243017) (lf 26941055082509) (lf 1794139) (lf 3244331)) (node (lf 117110136348821) (lf 8855234388183685070992) (lf 8265145767599913156766) (lf 1695879)) (node (lf 6375612447) (lf 13691846853) (lf 7315742765) (lf 13892943916)) (node (lf 1400995) (lf 62128917192781) (lf 8523833451) (lf 126458199326806))) (node (node (lf 385055) (lf 1433647) (lf 53332555816989) (lf 3162443)) (node (lf 1253401) (lf 3355754518) (lf 123709622460577) (lf 92369177608216)) (node (lf 35736342749213) (lf 43985364631560) (lf 1135039063399170220) (lf 15436513382)) (node (lf 25841275035683) (lf 5839167571) (lf 8523726942) (lf 25841275035683)))) (node (node (node (lf 4630585349) (lf 22542538801160) (lf 52232641372183) (lf 3227913)) (node (lf 5436088337) (lf 26941055115281) (lf 139103322218653) (lf 3318163)) (node (lf 1269787) (lf 140200686117023) (lf 7382818886) (lf 109961632350236)) (node (lf 123705863954589) (lf 1925339) (lf 140203773485231) (lf 16913006656))) (node (node (lf 40133852209157) (lf 96218878664867) (lf 123709622509769) (lf 3326231)) (node (lf 15944596496403) (lf 132503030849705) (lf 69825364451415) (lf 11274616839)) (node (lf 414348759850500108) (lf 106115624206496) (lf 8255299691) (lf 13892911144)) (node (lf 8265006124671624773784) (lf 14832738445) (lf 132507191877809) (lf 16107044943))) (node (node (lf 24740957921293) (lf 486415151055323148) (lf 6241869851) (lf 3244337)) (node (lf 1677910035) (lf 3959840803) (lf 53332690051105) (lf 14362402902)) (node (lf 423355959239458838) (lf 12027664488512367419398) (lf 7315497005) (lf 126455380754476)) (node (lf 3020202019) (lf 62127843385361) (lf 8255135803) (lf 131956428636256))) (node (node (lf 1433745) (lf 7449468967) (lf 53332555702301) (lf 3293515)) (node (lf 18143619751945) (lf 106115288604825) (lf 1013431976714698912) (lf 105563317338136)) (node (lf 53330676293663) (lf 128107668906121) (lf 62129856929839) (lf 105565599039546)) (node (lf 56628003282983) (lf 5839151123) (lf 17114710206) (lf 56628003282983)))) (node (node (node (lf 2508919334607006007301) (lf 6789194545579406164104) (lf 51682885550102) (lf 3162383)) (node (lf 10805715085) (lf 62125695672337) (lf 139103053652125) (lf 3211631)) (node (lf 50031738707987) (lf 1144019871287591070) (lf 16040911047) (lf 117658213859356)) (node (lf 88521223381137) (lf 7315529805) (lf 1974385) (lf 116561655005256))) (node (node (lf 40134926016521) (lf 129205167038635) (lf 123709622493337) (lf 3178785)) (node (lf 46731190542357) (lf 132503030833321) (lf 105785658223678075989245982) (lf 1474567)) (node (lf 121506572230797) (lf 5167980613) (lf 1941739) (lf 126455112319016)) (node (lf 2617548835) (lf 778319) (lf 8892402629997261095088) (lf 17047347326))) (node (node (lf 9887797121270329483268) (lf 130303739125901) (lf 6107586587) (lf 3350935)) (node (lf 5838675991) (lf 12349513876) (lf 436900847076114464) (lf 15436144742)) (node (lf 10671579287) (lf 1035941177416278150) (lf 139104127639725) (lf 12483723322)) (node (lf 3020201989) (lf 101553901350691461298487312) (lf 16980476124) (lf 16913317990))) (node (node (lf 1433759) (lf 16040452267) (lf 12839352759550854397980) (lf 3244369)) (node (lf 17593863929864) (lf 1531963) (lf 1892515) (lf 116558433779736)) (node (lf 35736342732817) (lf 8560262138234951729288) (lf 69826438324327) (lf 126456320278586)) (node (lf 6912598055) (lf 50583239802948) (lf 3187075) (lf 6912598055))))) (node (node (node (node (lf 286725) (lf 1035923583015338118) (lf 990910679573102740) (lf 3260675)) (node (lf 1140957193) (lf 26941189365801) (lf 121510733455517) (lf 3178845)) (node (lf 119309428072601) (lf 12752216234) (lf 884772) (lf 16912678936)) (node (lf 53330676293657) (lf 876635) (lf 110621361578709332567638062) (lf 12885549120))) (node (node (lf 581639) (lf 8560118009301034107016) (lf 122060287959190) (lf 3326223)) (node (lf 14027202705) (lf 91880723694654925561987088) (lf 1826911) (lf 3252619)) (node (lf 119857371906203) (lf 532512) (lf 132506789159081) (lf 139648446742556)) (node (lf 123708011454621) (lf 3984911095072614285324) (lf 62129789829200) (lf 14227767375))) (node (node (lf 92919001391241) (lf 1417261) (lf 977398781112287384) (lf 3211559)) (node (lf 99516339658901) (lf 132504104607913) (lf 140202833862815) (lf 12886007872)) (node (lf 990878240020267148) (lf 5704818693) (lf 1941613) (lf 102266124582956)) (node (lf 1351843) (lf 1958095) (lf 1007667) (lf 16913170516))) (node (node (lf 112161730035853) (lf 1062946280693907596) (lf 122060556427418) (lf 3211591)) (node (lf 118208171548823) (lf 409622) (lf 123710025212065) (lf 17046683655)) (node (lf 14966841503) (lf 44535120437257) (lf 1135039063399415980) (lf 14228553812)) (node (lf 99517413531813) (lf 132506252353681) (lf 69827176546398) (lf 99517413531813)))) (node (node (node (lf 1327238) (lf 26940786663433) (lf 990910679573102740) (lf 3350935)) (node (lf 3288473609) (lf 62125695688745) (lf 123709890928797) (lf 3211615)) (node (lf 7969822186296669536392) (lf 106115691405471) (lf 7248314404) (lf 12080873500)) (node (lf 87046201075363972919820304) (lf 1925325) (lf 140203907735783) (lf 123158187999296))) (node (node (lf 1630343) (lf 58827831877675) (lf 123709622509781) (lf 3211543)) (node (lf 5570224147) (lf 106114751783085) (lf 69825498701911) (lf 10201653272)) (node (lf 51129505521685) (lf 106115691389105) (lf 1925227) (lf 105564391079976)) (node (lf 123708011454609) (lf 15906480325) (lf 132507192107241) (lf 15033172047))) (node (node (lf 900803498022609030) (lf 59926672416805) (lf 6376104027) (lf 3309867)) (node (lf 116558702772373) (lf 483379) (lf 9371954918371161129118) (lf 14227767303)) (node (lf 2080595991) (lf 14228750533) (lf 7584194637) (lf 116559775957036)) (node (lf 1351717) (lf 53331750395921) (lf 8523833435) (lf 131955757547606))) (node (node (lf 9961593105864873607174) (lf 3288719399) (lf 51133398294557) (lf 3195211)) (node (lf 18143619768341) (lf 106115288703145) (lf 1013431976714764496) (lf 94568200896536)) (node (lf 53328528793629) (lf 43985364615176) (lf 1957999) (lf 16107602032)) (node (lf 2751782947) (lf 6107603027) (lf 69827176546398) (lf 2751782947)))) (node (node (node (lf 2483200005) (lf 26391030841352) (lf 51682885648454) (lf 3326217)) (node (lf 5436219409) (lf 62125695672361) (lf 139103053717709) (lf 3342687)) (node (lf 17044376608787) (lf 140200551866543) (lf 7382818854) (lf 10469629980)) (node (lf 106113677910169) (lf 128657491869900) (lf 140203773452463) (lf 139650862661696))) (node (node (lf 40134925950981) (lf 102816082665643) (lf 123709622509721) (lf 3195163)) (node (lf 46730922074131) (lf 132504104607919) (lf 52232909938719) (lf 11275395112)) (node (lf 414348759850450956) (lf 869299194036617376) (lf 7449960491) (lf 116559507521576)) (node (lf 8265006124671624773776) (lf 15906480269) (lf 132507057660081) (lf 16107823216))) (node (node (lf 24740957888517) (lf 486415151055273996) (lf 6376087635) (lf 3260721)) (node (lf 47830433718291) (lf 3959840787) (lf 53332689952801) (lf 15033171975)) (node (lf 10805829787) (lf 12027736546106405347334) (lf 13429734148749316948012) (lf 131952938975276)) (node (lf 24741763391493) (lf 62128917192721) (lf 16980476124) (lf 16913268832))) (node (node (lf 1695889) (lf 12819243183) (lf 51132995575837) (lf 3342667)) (node (lf 17593863946260) (lf 105565532881064) (lf 1013431976446263456) (lf 109961363914776)) (node (lf 18143888220177) (lf 8560262142083443769540) (lf 69826572574823) (lf 13893058618)) (node (lf 6912548903) (lf 12470404365078758055954) (lf 17114579134) (lf 6912548903)))) (node (node (node (lf 1105927) (lf 8560118009301034123428) (lf 122610110881943) (lf 3211535)) (node (lf 11879456909) (lf 35737416572945) (lf 9298167940976811344076) (lf 3244399)) (node (lf 10404368998033204142098) (lf 1144019321196232862) (lf 1071984270166769830) (lf 123155772080156)) (node (lf 106113677893785) (lf 6241755205) (lf 62129856946257) (lf 123158724870216))) (node (node (lf 40134926082057) (lf 102816082649251) (lf 119311307448473) (lf 3211553)) (node (lf 46730922074117) (lf 106114751766673) (lf 123710025195735) (lf 1474695)) (node (lf 121506572181645) (lf 5704851525) (lf 15906726059) (lf 131952670539816)) (node (lf 2886000675) (lf 909391) (lf 1085498367919390896) (lf 117661971955796))) (node (node (lf 95118293082253) (lf 130304007577765) (lf 4501428942933745877018) (lf 3178821)) (node (lf 2080563219) (lf 101167217803412) (lf 53332622934048) (lf 16107044871)) (node (lf 12819095707) (lf 1035945575865442438) (lf 139104396091597) (lf 12886376512)) (node (lf 10773096719422698307588) (lf 132506252353741) (lf 16980476124) (lf 16913399920))) (node (node (lf 1695903) (lf 12819226791) (lf 123709890978005) (lf 3342673)) (node (lf 84122774184073) (lf 67074169126954) (lf 1925283) (lf 117657945423896)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 61030076833839) (lf 131953878499386)) (node (lf 88859811084653856798556166) (lf 50583239802900) (lf 3195139) (lf 88859811084653856798556166))))) (node (node (node (node (lf 286739) (lf 1384489) (lf 120960776315028) (lf 3285391)) (node (lf 2214731789) (lf 35737416622125) (lf 139103053766813) (lf 3195229)) (node (lf 6789122479188201341064) (lf 12752216218) (lf 7248314404) (lf 139648178307096)) (node (lf 53330676293649) (lf 1486246157188972620) (lf 110621361574202983892762670) (lf 13893107776))) (node (node (lf 1122439) (lf 1400875) (lf 118761685827734) (lf 3195157)) (node (lf 7674638256168252833928) (lf 91882494582086001678942224) (lf 53332690034775) (lf 3187075)) (node (lf 119859250970779) (lf 4362469408) (lf 131957033582792) (lf 94569274638376)) (node (lf 106113677861009) (lf 14832771277) (lf 62129789829168) (lf 14228774996))) (node (node (lf 110511187435657) (lf 26941055131685) (lf 1008925627905540248) (lf 3227943)) (node (lf 117108525703317) (lf 132503030800529) (lf 140202699612375) (lf 13422878792)) (node (lf 990879889489035404) (lf 11953868503918762827780) (lf 7584194667) (lf 105564659515436)) (node (lf 11476983971) (lf 1712209) (lf 679987) (lf 139652204838996))) (node (node (lf 253969) (lf 1062944631225090188) (lf 1810525) (lf 3227975)) (node (lf 86871620378758) (lf 3355754518) (lf 123709890961617) (lf 17046757502)) (node (lf 1318945) (lf 43985364631620) (lf 1080994218401956012) (lf 14362771542)) (node (lf 94569275629730) (lf 8265082710607389065360) (lf 8523825262) (lf 94569275629730)))) (node (node (node (lf 1409359877) (lf 26940786647049) (lf 1761367) (lf 3178761)) (node (lf 5435957257) (lf 62126769446959) (lf 139103322218701) (lf 3244383)) (node (lf 7969822190145161576584) (lf 140200686117051) (lf 1892455) (lf 102265050841116)) (node (lf 88521357631641) (lf 1794255) (lf 132507192058031) (lf 126456722931776))) (node (node (lf 1122313) (lf 10994736874783114616866) (lf 119311441764553) (lf 3227927)) (node (lf 3025491222364862709779) (lf 132503030849709) (lf 53332690001951) (lf 10469212167)) (node (lf 144131132739452940) (lf 106115624272048) (lf 7449976939) (lf 109962437656616)) (node (lf 7084274890716363292816) (lf 13758931085) (lf 132507192107217) (lf 15034081376))) (node (node (lf 900812294115631238) (lf 216197523944275980) (lf 6241869907) (lf 3178801)) (node (lf 1237015) (lf 417827) (lf 9371950412022486253726) (lf 14228185172)) (node (lf 6375596059) (lf 1630279) (lf 7584194605) (lf 117659287601196)) (node (lf 24741763391523) (lf 62128917192777) (lf 8523833403) (lf 16913186902))) (node (node (lf 1187975) (lf 7449485359) (lf 53332555767885) (lf 3244363)) (node (lf 13745439023113) (lf 106115288703129) (lf 8302034753247350751392) (lf 12080840728)) (node (lf 35736342749209) (lf 119311039013063) (lf 62129856929895) (lf 2064564)) (node (lf 56627600613411) (lf 5704933395) (lf 140203773386943) (lf 56627600613411)))) (node (node (node (lf 4630683653) (lf 26391030824968) (lf 51682885648406) (lf 3178765)) (node (lf 2951695242168969035784) (lf 35737416605713) (lf 121510330736797) (lf 3309933)) (node (lf 32437539397651) (lf 140200551866527) (lf 6912786470) (lf 13892812828)) (node (lf 123705863954585) (lf 5436448837) (lf 8855513644349823500462) (lf 13422420040))) (node (node (lf 22541666230281) (lf 102815948431523) (lf 119311441666201) (lf 3244315)) (node (lf 46731190509587) (lf 106114751766697) (lf 69825364418591) (lf 11543085063)) (node (lf 121506840682651) (lf 106115221553312) (lf 549499634927362090) (lf 117659019165736)) (node (lf 8265006124671490523280) (lf 663631) (lf 1085498367919587536) (lf 2064463))) (node (node (lf 42334217805837) (lf 130304007577771) (lf 8255168603) (lf 3309873)) (node (lf 2080579607) (lf 101167217803412) (lf 53332555735073) (lf 15033491552)) (node (lf 12819112095) (lf 12027736550504854511622) (lf 139104396091627) (lf 16912842796)) (node (lf 3020234789) (lf 101553310987325458780586000) (lf 2072812) (lf 139653010145376))) (node (node (lf 1302663) (lf 16040468655) (lf 105180088500219139439820828) (lf 3178833)) (node (lf 13745371906056) (lf 101716906541208) (lf 1013430876934635680) (lf 10201194520)) (node (lf 35736342732825) (lf 7969930299079227113608) (lf 62129856897071) (lf 116560715481146)) (node (lf 3154436131) (lf 1744981) (lf 140203706269886) (lf 3154436131)))) (node (node (node (lf 73735) (lf 8560081976655523119240) (lf 122609976533143) (lf 3244303)) (node (lf 14026940557) (lf 62126769446953) (lf 8265136760400524181660) (lf 3285391)) (node (lf 10404369013426501156891) (lf 1581121) (lf 132506789404873) (lf 126454307012636)) (node (lf 123705863938201) (lf 7315497029) (lf 62129856946225) (lf 126457259802696))) (node (node (lf 79790579942186610048679940) (lf 129205167055019) (lf 123709622395033) (lf 3277089)) (node (lf 46731190509573) (lf 132504104607917) (lf 140202833862875) (lf 12482723847)) (node (lf 720662262378037388) (lf 46734143692805) (lf 1958123) (lf 16912810024)) (node (lf 225203073663139875) (lf 1712335) (lf 1085498367650955440) (lf 123159530176596))) (node (node (lf 112710479126669) (lf 130303739076749) (lf 14967087323) (lf 3195205)) (node (lf 5838659603) (lf 12148048020) (lf 53332622835744) (lf 16107233392)) (node (lf 14966579355) (lf 1646665) (lf 139104396091565) (lf 13423247432)) (node (lf 95119098552483) (lf 132506252353737) (lf 16980476124) (lf 139654083887216))) (node (node (lf 1695919) (lf 16040452263) (lf 139103322218715) (lf 3227987)) (node (lf 119309428007063) (lf 67074169126938) (lf 15705358498) (lf 123155503644696)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 69826438324271) (lf 16912957498)) (node (lf 96218610196643) (lf 46734747664404) (lf 3219847) (lf 96218610196643))))) (node (node (node (node (lf 1161947396767268868) (lf 26940786663461) (lf 118761551593620) (lf 3293443)) (node (lf 5435957261) (lf 62125695688749) (lf 123709890928845) (lf 3244381)) (node (lf 7969714099905612644488) (lf 12550750362) (lf 557092) (lf 92369446043676)) (node (lf 87045020344130017658339344) (lf 1695949) (lf 132507192090855) (lf 116561118134336))) (node (node (lf 1237127) (lf 58827026571307) (lf 999917878962077846) (lf 3227925)) (node (lf 1543675923) (lf 91882494649641645491191824) (lf 69825498701915) (lf 3219847)) (node (lf 1286173) (lf 4362469408) (lf 128108541313192) (lf 12080971816)) (node (lf 123705863905425) (lf 15906513101) (lf 62129789599792) (lf 14362001487))) (node (node (lf 110512261177481) (lf 24741897609229) (lf 1008925627771322520) (lf 3309863)) (node (lf 117110136316053) (lf 132504104607889) (lf 140202699579551) (lf 1105999)) (node (lf 2214846487) (lf 117111747322053) (lf 62129722712109) (lf 109962706092076)) (node (lf 1368227) (lf 53331750395977) (lf 8187953202) (lf 123159664394326))) (node (node (lf 385041) (lf 1062946280693858444) (lf 53332555817045) (lf 3342663)) (node (lf 117658348609670) (lf 311318) (lf 123709890961569) (lf 85772107743256)) (node (lf 18144022470681) (lf 40136872591368) (lf 1135037413930401964) (lf 15033860192)) (node (lf 1368103) (lf 8855446076609906966672) (lf 8523825246) (lf 1368103)))) (node (node (node (lf 2483101701) (lf 26391030841380) (lf 52232641470487) (lf 3211529)) (node (lf 3288604689) (lf 35737416605737) (lf 123709890863261) (lf 3277151)) (node (lf 7969822190145161560200) (lf 140200686117039) (lf 61029808136231) (lf 105563585773596)) (node (lf 106113677910173) (lf 1925327) (lf 140203907735727) (lf 131954281152576))) (node (node (lf 22541666164741) (lf 10994736881380318601250) (lf 119311441764505) (lf 3277079)) (node (lf 1220629) (lf 106114751783081) (lf 69825498701855) (lf 10470088732)) (node (lf 414348759850500116) (lf 106115624272032) (lf 7315742763) (lf 11274936360)) (node (lf 8264866511433774596240) (lf 15906611405) (lf 132507192107185) (lf 15435874383))) (node (node (lf 1155085) (lf 486415151055323172) (lf 8255152219) (lf 3211569)) (node (lf 17044108140563) (lf 417811) (lf 1843297) (lf 14362001415)) (node (lf 6375596055) (lf 56630687899719) (lf 62129722466349) (lf 123156845821996)) (node (lf 2751766563) (lf 53331750363153) (lf 8255266875) (lf 126458870415456))) (node (node (lf 1302673) (lf 7449468971) (lf 53332555767837) (lf 3260747)) (node (lf 18143619768329) (lf 101716973658265) (lf 1013431976714764448) (lf 102264782405656)) (node (lf 53328528793625) (lf 128107668906183) (lf 69826572574827) (lf 17047126142)) (node (lf 3154452519) (lf 6107619411) (lf 17114710238) (lf 3154452519)))) (node (node (node (lf 4630814725) (lf 97318121808009) (lf 47834259308566) (lf 3244301)) (node (lf 9731940489) (lf 62126769446957) (lf 139103053717661) (lf 3162479)) (node (lf 50031738724379) (lf 864796144299262110) (lf 16040927463) (lf 116558702215196)) (node (lf 123708011454623) (lf 6241787981) (lf 9372026984762365821102) (lf 13893173320))) (node (node (lf 40133852274697) (lf 129204227498147) (lf 123709622493385) (lf 3277083)) (node (lf 15944596496389) (lf 97318390276241) (lf 105784551419033653416149022) (lf 11543830572)) (node (lf 121506572230805) (lf 1613893) (lf 16040960235) (lf 123156577386536)) (node (lf 1335331) (lf 647239) (lf 1085498367919587504) (lf 2064591))) (node (node (lf 9887797112474236461060) (lf 130303739125925) (lf 6376087579) (lf 3326257)) (node (lf 47830836387863) (lf 12349513892) (lf 53332622934096) (lf 15435874311)) (node (lf 14966595743) (lf 127008023060679) (lf 132507057873069) (lf 139649520484396)) (node (lf 2751766533) (lf 101553901283135817486237712) (lf 2072796) (lf 131956831289446))) (node (node (lf 1433735) (lf 12819226795) (lf 12839366271999406604316) (lf 3211601)) (node (lf 17593863946248) (lf 105565532782744) (lf 1925351) (lf 13892780056)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 69826572574767) (lf 123157785346106)) (node (lf 6912532515) (lf 46734814781461) (lf 3162371) (lf 6912532515)))) (node (node (node (lf 188423) (lf 8560118005452542083208) (lf 122060287959238) (lf 3260687)) (node (lf 10805715081) (lf 62125695639569) (lf 9298167940976811278492) (lf 3309935)) (node (lf 102815008792731) (lf 4362469408) (lf 132506789404841) (lf 131951865233436)) (node (lf 106113677893777) (lf 7315628109) (lf 62129856716849) (lf 131954818023496))) (node (node (lf 79791760533807327459983364) (lf 1053937981860438178) (lf 1008925627905638600) (lf 3309861)) (node (lf 10182728842672787832836) (lf 132503030833297) (lf 140202833862871) (lf 12483354682)) (node (lf 990879889489084564) (lf 4899512325) (lf 16040943787) (lf 139649252048936)) (node (lf 11208532131) (lf 1695943) (lf 1085497268139327664) (lf 126458065109076))) (node (node (lf 112711552966797) (lf 792728653582860428) (lf 14832853147) (lf 3227973)) (node (lf 5838725143) (lf 3422871575) (lf 53332488618016) (lf 2064391)) (node (lf 12819095703) (lf 44535120453701) (lf 132507057627309) (lf 1474639)) (node (lf 99517145063587) (lf 123709085524113) (lf 2089087) (lf 17047715966))) (node (node (lf 927837191354318982) (lf 16040583343) (lf 123709890977949) (lf 3277139)) (node (lf 119307280490633) (lf 549471593488007194) (lf 7315431461) (lf 126454038577176)) (node (lf 35736342700049) (lf 745549) (lf 69826438291503) (lf 139650460008506)) (node (lf 127004935774371) (lf 50583239688212) (lf 3227907) (lf 127004935774371))))))
set_option maxRecDepth 524288 in
private def p2292802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a301c603000d218e0138862926b24d449e490d803e2432335c3bb0cd5054e03d8152903f007440f48b985960b8a0fdc02103f5160e1dd858287af0ed41eb4581877616022c2c3bb0b0912e61dc84b8896f0ee425b4041803a010201fc01d007d00f600e803c86ab008c1aa435380460d4a1a8c02306a10f561da83d487b30ed41ec40e1803e03821f3c3bd07cd0136012804c8097009402543e5877a0f92073c02701cd039601380e4840300a4100459587861652101c0290405132e1e084ca8b2f0f0c2cb44cd87821332264c3c1099114fe13c853e826f04dc45c48a587822292414c0271051260643e84c3129f17d44a784f092ff10a43d4497d897e13ba4bdc3e901b210521bcc35706f1187e30f806a92f3036417245fb8bf6001a4bbc33b06cd25d62d185a90ade0a7c41849738ad6144a4b8c33b06c916c626184f10b6217d2156c2bf055a01fa31ac6c30386002a2ffc11b000e17fc31a466b870a160433586a70d31194e329869d0c7925be251841e92db11742f9496b875e0ec413146bf8ee61afa4b4c3a5075e16ea4b3c30d0be92596066842892c7097c2a189618396140a4afc30d0605257625a84b11061256e1fb83f892b30d3421246398c7201aa4abc4d706be104a4aac6d1094610824a9c06b030e18e630c86a50c712546038806f0635253e1e2856b0b4d25360f382e0884f0d5c213461f8d3a187a4a5c4110a290f9e1d283e69293079c2b5851a928f117c182494580b604f24a1c51d0b1616f2250c127094125061788334855721f403f82ab06610fde1fb8506927f1b64005493d8b7a16fc1d78537072524ee22e841e87530ea41d2837290c70cbc19a815f10c524e61608862926f010c052493587860ef42de49338b820fe2498c3e9082d24be0668422925b009c01584288d7f1afc03f492b819a24a625184228a7f14fc11f41dd83ba08d412f492787de129420945f78d4a17dc003465f8d46197a492c26b05c1248e06c80f492430124110491f81a203d2308c6a30c2124762ad85d292370ad4196491985d60b52339c6730709245e2168404922b12042314913879e0da2488c0af01f10de60248378921f17041fd490d81aa0344403490b86761402484c3cd06d5241e2518428920b03641714903869e1452480c2bb055601fa326c2a30c9a01aa47fc17709bd23f614b83288c37186c03548fb869e144247cc28f065123de06482d891eb102419b836691e701ac33a86a50c3123c60be832891df03e407980350bf923b61f483fa91d70bac16b48e98172234a473c3cd09bd19b6336838491cb05d419148e387d20fe2470c33b0a15237e0c180f291bb11bc46a48db8a9a140a46cc29d0651235e19d885c91ab0cec1ff48d382ee234601d80f8919f148c2df48cd83a60852337c6890c0b0e14302866e9197033443445fd8596034406a80070bf617f430d806b119307bc17048c783e61452462c03b01e9230e0f982e09183007c01082e4917f07cc10748bd83e6084245dc481081122e622f8122916f059419148b5856201fa459c4f9001522c616382b300fd22be18785f08cd3156c1c945f98bf219a41c248ad854222ae1e985a8836b15cc3f941b1836201bc0da48a98116022419348a78a5a1402452c15d08c2132a451c3e9082922861b3808d06c9227e2e682fa913b170c2f3489b83520cd244cc2350605225e2b985a2912b0d5c21448938cd60e12448c5430ba5223e17782d8911b0c4c18a807e911712fc2f94889846a0c1a43cc0c510f121961848864910f12ac2f3415382a621d6182830702aa21d2154c2a900fd2216177888381860b62297c3130605093612682530a5e08ba440c4910bad21fe1ee843d09e9201639088050e1121f6187831100fd06fe11081bf044521ee11a826090f3125c202487789f60e4a43ac27700fd21ce0f082dc90e3078416b45dd8aba1772437c4650ba521b60f182b9044521ae2c585f090d30d5c212486783c60b5a432c30b00fd218e157807e90c3077c16b485f861a0c1242ec3e907f9216e2ae85d490b318ac319c6a70c65215e36e800a90ab1b0c3fa4853856a078c175821890a3214415a82b90f1d21463a282c30ea5213e35d800a909b003c008850690971adc005484988de0ffa423c2ef05e21d6a422c2ed05ad210e2ee876c90831b343d2807e907f1b0c005483d8d7e002a205c0c7081520ee17682ef0e5520e625f85ee906f0b0c2de483582ba048a419c3a9069115d62ba856d106301ac1c2861b0d4e19aa402c5d50bae1564402482f892e175a416c0c705b120ae237817d09b520a60ac80e4904f04842314825851e208e0ba83289043150c2ea481f80d6010430c86a50c19207608f83049037032416e481980b6099a40bc0c70ff5188e333860b80d6182c3114815866e0ff2409c3e90b8d2046133826303820902407c183064520361f184f0901705f4191480983aa140a403c00700d617ec353861a8c03001c2ffc6010bfd201624084930725200e2148801819a0b8a3ffc0af05b91ff600383850bfe1a8c33647fb85de0b6a304c0070c1618223fcc06b054a193630c86a50c991fde0d0819100fd1fd60ef800a8fe707cc28947f181b2105a3f7c48509320e4a3f6c1f90aea144a3f5c0df095a1fa620a85c505c51f9e1e487e588e2137a3f1c469094a136a3f0c2970641) (ReplayFast.packedGroup 6 0xa740e782d306fe0fac1fe8a4d09fe1694479811904250b4e0f48476815b28ac5378a530c162a7c50282d307d6075c0564a9f8b82173c2e88a3b0ce50b4e5378a530c36181c5158a0514160b4a54ec167153703540794a99842a06e41094a9782da0c9a54ac29b05122842549c6830bcd2a4616582fc95170c7417b4a118c16181c30081cf1422141c2e785d1068219ca505c1cf1516282a2fec2cb0c0e17f40f782e4940b181c30d8a05016602ec5088600951f035445c4a8d8a9619fa067c0b3019e03ca503c7b50dbe2a344fb820f042a00d4503854b0cfe07bc30d4a8d8f6a1b7c0eb81cf03d216a41e987b50dbe16942d483c90ae20fb405983fb09aa23ba523ca4705a70fac05641198ba20dfc01d803507aa19e433a86010c320b4c08c826f05fd07a62a5854509fe19cc30483ed01660ff2056c5d107060dfc14e89c7041e08540178035151a169c1ea86790cea18640f4832714ca180407782d3023202b2546c27100d6181c34f858503da171c545c2d30c0123ce2d285a904e223cc1ea4a8989f6224a523ca070a9619fc33b861b07aa291a503c5a5140e09c430d44778b4a16a45288477137e15c2543c7b707252a1625185e69507016c43e4a818f4a0e4a53fc291042929f64f8855b0f1d29ee1ed84f082e700d40b980f894f315742b087b3072528fe50c85e70bca287c25b856f07d228fa53bc183065129d63a085610ab22792539c1eb059a0b94076821294e3073c2814a6f806a05fc07c4a6d824e032a535c17b09bd27562d489d507a6186a534c29d0641299e50f83fb147328ec51c400f841e003c10945718bf6180430d85710cd9299610a80f1064d298e0db883e94c309b42f24a5f8076084252ec46709b5296e00f801d01ed295e52b875684bb09740a24a5983960b7252bc8730d4929561da83bb0b4d294e0b688d894a30e5c1ca83fe949f1a7c2c2447788ee1a2430f85710c09293614585a70b5209c427f820e94970b442e3499d830627d430c861b0c3e181c33a868f133a28ec52585cf0cfd26762e2899c949727d451d83d709ba12e4524c5c701a60b443004a4784e2169a522c27105c1290e0f78212948300bc00b8214942f27bc4fa861b142e17042e78a3f947619fa50bc9ef0c3627bc50b4a3d879211b426b4a3b87f60e6c1fe4a398c0a1a2423b4683943e186430f86830d1e12dc1f4885d07f60e6c23b4a33830628ca51bc03501f2023c4e48a2513de085416585cd141628d63458a30946703e4017899e9373173450c88c31371116e1f5811708d6287c22d4a318b9a24142f38a2f943e12da516c9ef0c36173450b4a2b83062362514c16d0645289e1448320944b17342ff8a1b01e5288e14d817f064d28860b6814f01e5287e1f5844b07f528761698a08942f27d450244578302285a054c4570151286e2e6814f0bcd17fe0a485e6831718e40c540a9815217fa50cc3bb0772178a50bc035053e0f4c04a4a1185a2284250ac5cd142712bc2f34a11839e0fdc2e349d58b5216941e489d4941f1734506c5770bc9281650285c505a20b4c1fe83430bf5281650589f7140a141a505c1cf03ae17ec504c3ed0b8d281e4fb850b140b0d0433f4a038e620e4a500c8730d4527fe2a5866c93fb0cec1fe49fb8eaa078444949f989ba167c2f449f78a8a140a4fac3eb08ce0fea4f9c56f0a8a16924f8c785072527be00f801d01e9266e4cd80f293db0f5c2fc867493d70f644f4c6090cf5279e2a1880893cb1d841c949e386760daa4f0c18302ea1c6a448c8910a05277e05c846f07f527762e6888693b717344e949d988ce11b433949d7879e0f1c4e549d58ade19fa4e9c5730bc92746303866506a5273e3d089cd8676141a4e5c4a7095e20c24e4c035030203e24e3c03b0429271607c80f3006a24324e1c22903792706017821084a70fb406880ac80a30a4402882528cd31d243348752937f0fb41fd49bd88ae046a4ddc7d909f2224a4dcc5cd0bca0bfc1378533136f01ac34f8580936b1bfc27c86cc93670cf41b549b190e2215a4d7c8710da926b643886c89357033445c49a9879220c24d3c4a3069a1082325c533045b001c325822c934b072c16b48598152046c42c80e09347072c3ff49a1851e0c824cfc2cb117226764cc82e0933724ac26d499983de07ac486499783d607341084623876e188c1aa499583aa236a4c9c2970b5126462a18502931f01bc164498d83aa08524c5c2cb119126263d586d3100d261e30586928d231a444034985875a10224c1c3af0756102249ec2350d9117f600f85fc900b1c54402415380ea054a36ac6d50015224e370800a8d9b1aac00546c98d9a002a357c6d100151a9e357800a8d4b1b9400546a38d66002a34ec6c500151a5e36483928d231b1c00546858036002a340c02b00150d6e1df835a86b30efc1ac46598d92002a1aac3b706a90d4e1db835286a30edc1a846578cb2195a320c6590c8118c632c86308c27196430943858d220e12035c69100d5001e34880068cc31a4433046038d3a180a1f9c6a307e5191635186448c5b1a8c31646278d46189a332c6a30cc919fe35388928bf71a9c2fd467d8d4e1a1232ec6a70cb9189635386248c331a9430c46718d4a1a5a1f9c67d07e5188634083f28c3b19fc1f943858ce20e12035c62100d5186630c806a8c0f187403540078c0e)) (q (ReplayFast.packedGroup 6 0x187c31b88310236173c17e4b178e2a0e4a58ac52106ae146a340c00b0d5e1a04013842896270f0c1e085ee95f32be4172446988d2129c26d4b1183ce086256fc3cd09ad2b465688400915f2b7c283465b88d2129c26b45f78bee196c1a245938b2622ba587c49912392c362c588389613067c5844b0b85860bac10d4b09831e01fa583c42d083d2c162aa85d49607022c04685a88b2b11744b685950bdd2c062c585ef02c617c257fc08d0112137257ec0b911d92bee0c080f6900f07bc0f5880695f3082407a495985ca1454066895895ef03641a784170b8a0b9257ac3e90fe12bce512861a95e3117449a4aef81ea2bb605980bb0bf52bae05980f495d302c43004ae7872a20c2572c1f3117a0d8428a4abd85362af2571c4ad094a20c2570c46507f52b7e19b840895bb15dc2b7883095b70f3444b4ad9815e266a56bc34f06d12b5629885c695a7031c16d4ad1866e1402567c3cd09b92b262128ac9083d2b362b085da9597134c2d34ac982c20392563c5730a212b162cf89a90b92179230ac3270bd2221c0b881850aee15bc2e5883113aa26a41cf84d680af186430a80569573172455c4ac387d2104a560c89d05c12afe146832693ff15144ff4abd830a0ca255dc57313a617a42e489ca9573172c4184ab786720d92524c507005a292255ac92f05c52ace06684209563120420245e38b96178a4d4c3d313512abe06c89050b8a1052556c5c504e92aae2a685a4955312042eb4aa78aca2a961d785d6954711942eb4aa19042140a2cac30f0b292a5e05c88dc952b0b0419a4a938ab20e4a545c7ed12192a0e0bb80f294e70d3c463483390661012537c43b080d29960b8832294a70fa41f68515149b17ec33183509133226444948b5858a22d2524c33706e9291e1a88a438cca19b2520c0c5080928fe1a48400946f00bc05b80f8946b170c2f24a338a922022518c3ef07e21ff2516c66d0966181a514c1d5052622fa512c2cd059e17ea511c3450cba183a510c0d905cd287e06382dc943707843644a17857a0cd2508c1e10da915d62d485a507a60f242ba4a0b83c220fa503c2cf0b8d28160a3814f09b5278e00a80130a0d26e6138826d041d26ce0a380f4933b16242f749818396141a4beca590a0d253e506883091e70d0c0eb85068d2b0b2c4614385870a1a5246fc16f01aa03da466c56f0bc919be337847490bb0ed41dc84d6902b0ed41dd85a28bfb258416e45b193de20c223bc0af10290aae02785d70e79082e2b68510815b0a84194404f8bae1c0c3e1877d015a013c10582ab144a17342cc87b50dbe0b2c45c85e705c2034425181eb08ee00d44e480f90fa628d4047809109e217ec52083dd06d61e8223bc2cb05c207bc0f585cd0bce287c45c80d11372243430d861f005e18cc34780f9023605dc518420b8e062a3c3ef87910dc21edc3da820b01760b2c2d887d3133e020401a818110fa03dc19880d9050222c43e68213098e07cc2fa858b0fb1082e10587de85a700bc466420b8f221ed436f82cb0b621f4c4fa89c905a60b84171826b0416034430d860b01f218cc54f817708ed16c637087b70b6221f4482880d097e1f322d8c3310b6222c223bc11b05f90b4e3da89c905a5115e0e681eb041d09d6170899905c5013e38187c30fb6013c2e68275143628542ff85e70fa603dc25184b5007613bc3e684310f4109d613a82ab815e02e4390813f0222173454842758f6a1b7c5078a370c3e1a3c30d85cd147e283c3da8a371459013e3ed87910e061f0c3ef8477015e02e43908145059609d402780d505c509d637087b705020a4c1988a830ea9013e05c8721015e051402780bb01661f6c37087b70f6a1b7c53986010bfa020422b887d0fa60cc415582c904ea17c223bc703151e1f6c38187c308ee0a7c14587df0f6a285c3e982cb05c22414171820b0f9a26644be84bf086213c43d083c5136511de3e187030fb61f7c23b87d30fb61e4438186e10f6e1ed44ca875505560204169c2cb05c60b84169899885572604155447793ea281a056c5d70e061f0c3be80ad14521c0c05d80b30eda1ed436f8a95015e1c0c52c8a64823305fc30340ad8bae1f0c05687030efa29bc08c8a2102da2a5c51280f301f20a043ef80d7041a082c3e688d10a0e0d0442e84dd0fa611dc25f84f090bb1e842cc83c507ae250c33c87d9104719941d0c3510a2904662eb87c3015a1c0c3be87b50dbe04642e685e70bca128c1d0828904e229dc10987d3007613c41ee87a0874317342f388e514de28cc34141198bae1f0c3818119015909a61d0805682331b7c3da877d0b3204643e987df14de11dc27884bf0f9a21741a18a2704d111de1e283dd0f4200ec4f142698f6a1b7c30586070c362a7c50589cd0f420f7427884a3097e1f341f48a4911450466537818311be234407c802f133a0a2453b40ad8e061df43ed829d10461c84529876d0f6a1b7c05680af016602ec09f8145132a1d5402d8a2b0fa604643ef8a0f1446284208cc703017602cc057829d0dc21edc3da86df023201fc1348a11006a08540e58a8b05a90466261815b129d02b6381877d0fb60a744118a530f6a1b7c53780ad0b9a283c5158a92815b1c0c3be87db0f6a1b7c515829d015a0464169c02f03ae085208cc29d023200ec521411994de0a744118a53023227dc523820e8233) (q (ReplayFast.packedGroup 6 0x1360378155009a0412212c4f903c903ee10c80fb08492ebe24c805d02892eb62498bab89ee0e4a5d4c1a5032601fa5d3c3c506d52e9621788789747066403f48b18e0e22c43924b9d97261d3a5cac5b50147028c2db4b938ab20e4a5c8c04500fd2e1e3c684f9107d2d3e2b08b4e934f03344d34b7789260e4a5b1c3f500f601f25a9c373068f0d1c1c94b0989022d4a57dc43109e52a4e0e5821094fb16241c94a6b8e7213e435149678f1e155453e49398f7a124438b49018bae15642428a80916b16642ea85d70b5615545bb8668916312142ac8a028e931d243a2489b890a0e4a446c49313e1222634984b890fb137c22584b890eb077435147ef83ba1a92039c0730fdd2196039893890c701cc549482780e62c220eec07303b9200e03988b48fef01cc480439380e60e4a3dcc07311191ede039887c8f5b01cc43142ad80e60ab23d4c07311611e9603988748f0b01cc432407f80e601fa3b9c0730fed1d8603981dd00151d2603981dd107d1c5614683208c7f01cc0ee8892824b04f40a2845f02490f0e27c86c8878311fc41343bf89f2215a1cbc4f70fb10c6626d839709b901f63e18721092a120c543407b892e12042498b1680e701cc2eb87b680e70efc31f878500e61f843a440738ec201cc0f1863f00f61dcc38a87a508ca0b7405788ed05962e4a03dc78500e601f403d83c107861ea43a481e305ba04dc18285ef06311ea63f083be8e2b1edc24b87150f0a122440587ac8f2f060c47e4731866e0dda37bc3d314d5196630486668c7f1d845c880728a17012441943bd800e18fc0ed407380e61cc21c7c34f08250e361a08500870f0cdc28540e5900e0b92039c38d071e0f041c383c3173a1e143b080730f5a0ef45b189670f72196437b8b950b86221c3d480e50cb30e3403d838f05da220c16b81230cb207060e08304877b01cc44487ac80e71edc3b08b9d0f0a1e5c3d285d708ca0e1c1c6838f07820ef45c38b17040a01cc37b80b911da0fec3d485c5100501ce1df859900fa01cc17682d71136196416447978f6e0ef41e0848909d610dc57d8796905b0bb44164ba1824e048a5cfcaed0d052e7653483be9737030c16a4b9982ca0aaa5cbc0c305b92e564828b9390061ea2589c1850c1525fe0f982e68f67078c48c43bf8f6617543db40e5877e01ec1e080e50851200e1df83c11005222644483bf078222e44ee897e8cb3078432c47b396261ecc4f387488f672e4c3d94afb89122bea4bfc0cd12fd2bee1de83c109d613c4215843902ca1ea457d86f696271ecc5898b93871a29e450c4b8d814e0b92589c7310e922c4c1c783870acd2e2e33f8285052a186a589cb8b171a2e4c3c287730596150c58987b90b9a0bec19082450a052e4e3b08b91970219625c6c761060e2e340ef8658971b01ec16e81370bad2e2e03e838f1716072411f4b8b971a2e2a5c7c2cf01a20b925c6c2350cb12e2e03e838f039209025c4c2cb05c12e1e0d1849109e12e06175886092571214413488987860f042f787b890ef030c3b542b79256179a0eec88903ba0adc5498a190fb50ade11a88771701077615b8235060621dc18a81dd12be22245c38a9317012e1e3c88a690e790ade11a887712c60a040e18889046a21dc132854315261f7c2d2857309f21f62154c0a7100d077600481dd056e0aa24b1c96304c52e163b5829d0e4d2e0e39b829d0fa12e060e1826495f7036457d4877911221da549c561152521de02f887696ff078440d4aa5954a17525bec039122522260908888937f02cc4df4b7b948e14425bcc5bd074e16da0a0c12102812dde22e85ee96eb0bb416c4b7380d61a7a11ec309047a0c0a5b8c12106092dbe29d830296db12142eb4b6b8192102257dc03b01ed2b8e01f86130ccd18e631c8188958b22744614a559346141a50cc55f0aae2a1a4bac4810ba50ed61da8ac48ad300d457d42538166094a2b1c563071615a230ac4ab0c29253e50c894e902b20544ba468387721a0a2baca550ae9299e1dc8a668ae30eec2b8402f803a00ba4ebc3b913ad16561c8859495bb0eec56e49a9876a26a2516c3b915c5201e010880692bb0ee451646918772257222dc5d108b51a16342869093970ee44e54a478772291a027c205009d270e16889c284a70b3c12946238046188a334ca790cd1054e037815296d303243644b6781861b3253cc55914f12d963a4839296c71dcc1c9435b80560d6a1acc02b06b12d861f583ed0c12199c3398b5f86a2082a579c29d041d00be01a802f15e52d762e885c696b708e41834b598ab21752541c0d915052d5e0f086a496ab01bc02180e702192d4e3dc8392883b2184352441b883a106c1ba41c186120c1c0e0823e86df10a41b78422948f12ac2538a46850f153414385a496a3009c0158424969f12642ec4b4d869210225a5c3cf030a137a5a4c3cf09b92d1e1e7836a968b0ce419f87fc968712ac44385c108252d06430893e967f15b4115853496130cd4196830f16112cbe1c58b2e967b218444948339066101a59dc1cb05b52ce62bf85e4966f02bc16d4b3583be1b32599c85505ad2cc643086d4965f0e4424e4b2d85ae2cae0ef86ae96530b5c593c1df10952c960ef86a49647077c42b4b2183be1b5258fc1df1125284e509861a8a130e5428442e985960ba258ec34b06e52c6e02482229633) (ReplayFast.packedGroup 6 0x23dc0748c128aa719ac36788d8870b140c2838341070a154a144c5e70bd217042e485cb0afe15cc5e48171181903f6144842f01fa1cdc3e3894b0fa62d0e5d687ce863312045bb40fd851210bc21d80fd06321e0c360872b0e1e1e243c084ab16921fa4443889d0bd22b7c06f82e104e211c455c4319851210bc21d80fd10161c1c35687130e321c442558a730c2a1fac5a18887113a17a42e485cb06320b8242ec87100150a26144873701fa1c6c3de86d30fa62d341ae84350f8e12d642e84b50f161eac36987670fa62fdc55188ec97ef2fd405780bd016a201c6054bf585362e8e0bc832690bb252c1f4889d08260b841a985d703d6198c232885d017a23b25a6c7bd0f361d9c589c33b14ab175c2328a5507fd0a2607e82890e561e1c387846f0f06134c21a878909560fa447184db113a0fec00a817b02d6300a269c7870e1e11bc3c08b1315be134c19d895b07f20dac2e2820905c12b7e2f38ac5113a17a426b8adf0b92172c17083c717ed2c4e3c38781169a11bc3c184db09be12bc1e7833b11ba0fe405a8b12969b02f419e88489627171440382e0851303f414487a790161c1a367c17116250a2607e8bc501fa0a2420684ab087e0d7460387a30e2e05f41d9c8d90bce17242e58bc8851303f41d9843f0f4e1b3c3dd871906ba11bc0be8bf511b21f2c1938ba309be1474140829b05120a3c25783c50e9a182c2ae867b0b720f5c2b58395126724cc2f243b390160eca47bc01f00420b9a1d9c43501d21c4438b86ad182503f607e8b4d0fa503f6602879101fa30141d988f70eb5301607e8b4d0e7a3054255894b17972f2c3f58887168622742f487b50b92172c60282e0982b10bc3e64c058c2a0c660f788c1030a0c625a6c82f01f90ece24b80c50876040c2ed814507662d3207ec0fd180a220c3b3487590ea1c92602c0fd11063014393409189b6024426b4c0581fa220c3ad8c05182a1d8c21a8c168cb319641a94c1786ba14345218764982b1d8c3b6875d024e03a435c8c139546304619d895b11aa0fe40e781d707da303e3018629017d3016602835d086a2fd4603879d0f7d30360c2860b1572276426b839507f1301e3ce8a4297eb2fd43e44c05887e10340748bed0ed104065a58a050c36181c42e862d0002038207ec10101fa0bcc6028c070fa5302e16e81cb1815301e21a8c070f8d302e1708c0b1139301e603873698170b8410785c30a06141c14d82890bca14b41a08690980f252c60387ce98130b2c2e685c6980f175c55284851755252e0f98ac5129625fa602c79b17d21ef25f5c1f311862b144bf87f3059a0b3c0a7857f01c218ac3178beb0bf510962aa8a0281fb0bcc07e850d084a1e0c3958787180a10fc3c4835d15860d4c33186650d36301a5efc08f17bd301e2558887113a17a42e485cb05c219fc0f78a3d0b01301608084350f021e1c50d8a0b8e8a282c16e4bf183aa141a212c0fd0a1a10943998bf1081a290c1ae843e9803275c1b24bf1884a1cd421a872d05e604045f84425884a103421f8c0101f9300e17082e301ba201a154c2a907f53006286835d14861e8c36584ab0bce170c2e0861505c2104c2f487c103ce0d342b5851d0a35290e5618887076e0d4c2e485cb1486198c236867e884b03f421282f297ff0a7446046af90e61aba4dbca2505c123062f3889d0bd2172446083bb136d109608080e9084a10fc3dd835d05ba1b3c3d381cb17f60a3c3a681e10d5d2ff61a1850697f70c9c107821502e206140f786070c2223cc01f4425820210d42124bf38f42286e0ea89cc884b0b745f98a1b08492fce16e842503c21a740e589cc90bb17ec51283ed05c6029c1fd46d786761d1a154c85d113a136c17082e302e2061415440fd81fa1034255843f06ba2fcc36b87af0e721e343df85e714862fe630a85c30b92172c23685e905c22fde0f7866a97e703f43ce8bd189561ccc452c5e70b860b84561850f0bd11e762558ac481fb03f4081810117e61f243df843506b21e7419d8bd107f21194452813e97e72fcc5fa8781086a1e225fac0e917ea10d45f6873497eb2fb43964bf385e604045f98be90f0d2fce17980e917da2fc65f4873297df241c44e4bed83e6230c4bf87f3059e227400f83bb0afe12bc070862b0c5e28945f5c61f0536003a5f4c33b12f9042e08587f580922f82085c0c702160b6c01387f497cf175c240839297cb00940854be3935e1d3a5f0c0c710652236240888c92af0fa44ab88e297bb0fd427b8bdd08092f065e0876897bf024c26e4bdd80f61c5a5edc3c509bd29762538a5c97b3241c4154bd786460c8404782850c712e8e3dd882b0e3106360c68ba297a317045e84b398bca2ce42bc89ca97ab17342f34bd38aaa226a5e8c9070bcd02460488952979f0c84191829b0c712f3655c85c69797007c011841886330edc193831917920a241a7866a97930c9c18c84dd053627b25c8c0251721185614e8614978f156c4f248a5914a10a2092c12502b604f25e2c32302fa1c825e1c80b0d4d2f0627c884e969305ec5a44bbf82d205e43034bbd83ba1b52561c4ab158527461db89d09777007c01189310d9d290e25588871686238c26b85c90b960d4c1ca8a4297730a3c4784bad975a175a5dbc1cf0c012eb62408bac976b0774364495b8676256c46a4bb3867a0fe25d8c17109b5)))) (q (q (ReplayFast.packedGroup 6 0x90c1da846f0e160004165894a80031d943af86b905c20b8c066862b13b218c4320887b01c21e8c0028001014e076c1fe833b0eba19ac2518385156519ae23385e904e219aa43dc46700d212bc335462b8b9224a42f343b584861d7c35c8205118218ac2e182cf113a179449784a702fa0ed2315ca4311820b84312817d08d20c9c45284de896b12ac43d8ac086f31d045a5875f0d720244074862b14ba11b455a82e105c612d405383ed01b60ff419b8ac30ed214841bc4ac383f22f3225ac0cd081a1d043af86b910d21da40fb84b5068607642834ab58d72170c44e8b3909462ace213876894bb10343a08b4b10161ae407488c10c4a0b3c497462585c21894171492f8b8a0b341fd83f90686303a460c4af17610ed619384df04da0ed2452c26b076921ee1dc88f7095627e445287eb158617a40c2834f04e224bc460466b8bd20ee44ec866b0cae1b3c2b9832717be0a92335c46d0bd20ee44ec866b0d9e21ea521c185064e024c26f4101812204044ebc76312670bbc43cc8610d91040604881010bc3211c599875a820321e40488101087e0d74452876505de24cc4388bc2820321e404880fd077223dc43c824301220814080870b02fa11bc415832714ba178426f4101886a1d74206887901d22734080894b89a61d62080c33b077223dc2e68b89142a179c2f281b904e2229c08089d713b20dac454860a90f3024443c843f06ba22943b2893310161c62499c2ef01862cac16a48a5895622945214879886a18ae048862b10f20bbc4308bc291970bbc2e2886105b202bc1fd846f0d4d18ae20680e90c5622141dc88f70e821d7419d89cd03a2076425a83ed014e0ff2315c88505c6227425383b911ee1d043ae862b06761f1e280824b064118ae56f875c8c4b0ee431283fb0b821e8c2f2862f04e2187a312c3b9014e0384315862f0c4a187c05f8271002a24ca25ac6090c0617ec31780e100d201945028a130b9227621dcc3bb077217a207ec2ef10cd024604887d301fa024425a8b428f3715541c944b581221e2c39b86d30f5603a43d340fd81221f4c04880e90f561b4c39b878b0f7a1e9c3e780fd0ece1e6c3e388cb015e030c46b84b50e35232e04887370f162684048874f10e61b523cdc8cb16261e6a3d3c94b17d5024604887a701fa1d6c52ac0c71363101c4bec33712f9048e1818123060d21e6405870a8f4f21e43d3873d01d226c43e684ab179527e625585e70b8617042e485cb05c21fac20985e909ba09c428783cb9352160433586a10796182a43cc7a70e7a1e9c04880fd0eda03a44d880c71066232c3ec47a7812203f44fc88790f4d27e604880fd01d226c440588790e161c740638bdc9363252c5f6441f883e0d344b8496f95ba2ae42f249578bd2179c2e58adc925f17a42f38577147a2ae243dc9f9064d1e8e1f483ed01c11e764d887528247056c091478381c61082357c1dd10ad19563a084d383ba213a154cb0f0bae1754242855513c9024607e82a90e56134c0484615869a2aca269c787024e1b043c18615094612ac3c4892f0f1a109c269461588de179c44e84db09ae17042e485cb05c205ec0b583f903de2b9a048c2a90e5603f43c380e90122128c2558789125e1e34213878106761d6c52a879081231e1c36087830bce22742e482e105c623cc0f781eb0c2a037406f860913b2024230ac7870f22227417180cd158a1e343c488690f022c4c3ad45e1895e0ed42a9c26b04da0f0e51a82e0876b024c03583b50caa0a921d9c1e110f50aa640583b3178a0ecc38b870705521c642558552855303f41d987070e161c5c074840d17da1c7415484a3084e2c4c38842a98bce17044798aa305510ece1d983c30e661cd42558bd10e7a290c551895687870ecc1e180c30bc21b2c3d187bb0956221c2f485c90b960b743ce81cb0c2a140c28389b9073a19aa2f0c3b30786030c074855305ba12ac1dc88f7039627345fd828f0d5e1d322a9c8f70bce2b1444e85e90b8217242e582e1077607bc47982a913b211b42a943b387860ecc399873d0d621cbc06180fd12de128c16e81cb070a1ce42138ab4870b129c283833b068217842f289d3167215e41c28b4b830a2d2614a83268bc317242f08b7a92df1ac439785e7113a17a42e485cb05c60b8413880cd05ba072c4b7873910d22ad64e6872c92df15cc28183850a8615442ed867308ca1b3c26d492f83e625fc0668421069a14523e4c92f11710ece1e183b30f8603a420687c9018603f44b742b78b9a0adc45c496f8f461b2c16e81cb12de128c2138799094e128c55a8adf8b860b3416785030bca141c2968b4492df227417180cd0a0621a42a187990bb6119456f47c997da1efa3cac213001e00fa1d9c3c301fa0ecc3ca442786ae25bc21343b386ba23dc074840d17da030c16e81cb07660ee446587c892df03344b747c983962fec147875110e624fa1d9c35d11ee10345f6889d0bd20b841dd81ef07662fec0b8818517fd1e5647b87c90f2a030c07482dd03962fec147874710e61a723e4c0c317d1040647b8b4b0202186c1718a250b8a2eca1e1c7270ec60f0c47b80e90f921d743b2875f182212ac443879d17f11f26074835d182e301c5f687c887871db4393840d01fa03a45f683c30ed2232e1ab88cb12df0b8c4b7889c87872d24074840d17da0f0c3df4b498eba) (q (ReplayFast.packedGroup 6 0x15040e484fc8aef019c0ba8a5b077218521c6c68d0c22010207ec1e305b901a651a890480cf038426780fd077219140338069051a2afc2bb81890bca169431d89f30719191607084cf01fa0ee447b832106460a840dd8638871b172c54641bb828e17fc2e182e281fb29a41c6832106461c5414b81bb01fa1d620ddca6911ee0ee45df864513b606ea07ec6ef0e5203f43a141bb859617340dd8b88878715dc0f783c28d2705340a5889d05c5167e0dc83bc884f1da458a875c871b0c84191828105420a3414e829702d226ec14b828d054203845358ac111ee109c2f489570b3a0e32213c8f7099e2cac21385cb0b3e1792213c4a3099e0ee447b860b0d26295c3b48b2b09621d943118433084e25c43ae4b2b8772182c349896f096e11cc1a088e295830bbc4944a6b87720a7414682a101c2133c358860b0d2629ac52bc5731656274a4ddc5991376038435486ed0dd21bac0f18a571582176c2a18561072611241c6896e967f0fa45b04019816e00624f0c547167d25be1dc896e80330cfc00c43cb87760f2a0afc20513c101360af804c967f173c59f4b3385de2cca458c3af1161274601189d09673030c4274b3585da2e6a50cc55d14312cc61d68348870b0e1416c4b298a960e3211dc23b109d2b062468ac095370a845d149bb88221f6c36f87b50c2a26ec05d83230e2a22440758a2f944a0b8a30ac0ad01c2133c0ba80b90c2a2afc06c80d50c3e1a3c51785e712ae11cc48749bb815a190607084cf0c8205b454d46418c822ca230ac175017203ca208c7db0e0603844dd8573158e17942f485c309460b8c20887cd08661852595c5e9158e170c2e582e3082212da056c17f0159220e066893090cf0bbc44188670e1128e62e485cb14712ca62f285e70aee1a0a51cc5c11471134e2698758964f244416e4b218a7213f230acac70c2a0b8a448c16d11212c4e2488b9895e7159429d812295cf218c3a34adf891a2b32562c5d50bae2a942aa8ac188fa0e4a555c28f03aa22fa533c47d162d04660b6811883770bec0dd81fa89a7134c3a040538076084a00cc05303b200c400c4a6181c6108a4fcc297155527860e580f111b62c8a430c8610d3926be239834107f125a60bc8b488deb078c5cd457d87d20e3a078c0f1046f078c59340f192d21c92070c0e1063a177c00086fd0dea1d9c3e980f1039608dc39b8777024e1b4c3d582dd015e29840b6817f0af91dde4f083228deb038411b87370bbe0c743b380010dfa1b4c3a781e30fa603c437a89f90eee173445c8b89151e17942f380d1037209c41de8ac5002605fc341489182fe186a11bc9a1063a177c00080e1040a1d9c3a782f7135d038640788910396177c18e800115820c742ef80010e0602bc55183fb0b8a0382039c13b090a01cc431823704c9262617085c507f122462ef831d1121261e4fd82d692d30784351492990ce2ca2454c3d70a130e6428444d389a61c2a448c00101e2224231fc63f0e4122464078702902315344b0427992d60ec44b4827910210a260f7802e81e30a2447280f08deb05d405c80f301f21b4c3d585d708ca0fec48788ed0b8a0fac06a85e705c222a42f284b704e2261a078c6f50512000436987ab11222b7c0788a6102fe05b44c4857d8c8217942f3868304e215f417085c514cd19062e185c112520b8451d86410bd1262605d80b301d60b8c17385c3059a1794138898894c31b4c3d58327050a0a5453080af0daa03e407981b701aa243434180110bce17041fe4a6196420b72078c6d30f561cdc17b828f064e05fc0b682d901e202bc4948a610bc903c62f385c10b92172c10a80f1147328e44874adf8dea0a2400086d311221d3c4fc87770b9a2a3c45c8b890bca179c13889af05ee078c562817f01d61a0a562c6d305ba02bc07c88a90d05298610a89b901e21a0a4dac3b904ea26d42e18a1290eb21d43834a0194021c924daca2504e9263653087f8929b0a3c4c648918ece1bd64078288870b21845b3428980021bf414489b50dd20e142328890870b02bc35486f507f617142e083e90bce179437d895b070a15ac37986ff129a2c524dac0010dd21bb459a8ac08513000437e86a90dea273414489b495870bdc16c4289870a0a22560c2dd0dd929462b089f08c270ffc26f80f9011a29441b183d70082184c33d4ab5893212144f84ab3879215c252ec3eb07da046a52bc559047209824fccbbd0e350506242814093270d041ff494b88da0f2426f492f8bae2f4c2ea49298b82172453348cb8b96129c2f3487b94ca21ea452cb5705ad21ee5c583208fdf1fbc3ab400180021dbc43d888585de107243dc0010e7e00043c987d510f6202c391487b80021e4c3b780c31342295a3afc1f315e519ae01c88068123198c1a94001800202441dac76705de2cc2000c091000212d41da875a8c8309c455c46218c121882312c42f10650ed60008091076a189431582ef0dbe1ed43e689f902fa220c390462b885e042a312c3b50ed9042e177810a876b202c0488001076a1c2c25ac0c7111d0ed6417800086f31db41bc872101862c7c16a437985de1db20edc54d079a264a000c09113ae024400085e0800b06e40fd400180020244074800501c211bc080c2ef10c2221435340e191ee12d44608a4310161892002c885119500060808091040a03a425a876506f2) (ReplayFast.packedGroup 6 0x213a492c9250e892636404872a930312242eb4005841200124bdc03912d30a7c109492b8b9a1792492c55914a103961658a8f01c92406387855515691d263a4870e919f0a7c1458830916f197c33c489987c216f2448c0c90289223e17e814d0bcd222e3c28b6e90ff0bec13785e48b3b167445f438987120e442b2486387120e442b3465987d2228c20980dd0cb1218620a841301be27423fdc0b101f102ee43080c90ff602ea430c1e50192223c0f280bb81761b3241cc43b080920d60138be48f7703243dd82da9033075439547bb96d60cdc4c0448f83aa271a1d3c39b0a010aae1dd8b730b0502ee3b680bb064605d40bfc721163e206a0b6c285064102ee033874b101e1f8403387bd01d21f0405d8775059624143dd84bf161a267447283230e2e0594247817f15020d6423f816c8177019c3e087bd05561eec06c832302ca05d438b87bd0f7602ec18983150fd20e9c42042ab80ce12fc445883906260c54420806d0556203647287168fab2d3c48085d48f6b10a4368414392ba25ea04cc143013204fa334ca790cd215543a9411b96f20e4a033c06702361f7c40783230faa05d444087228eef27a41eb477387c2233a08dc8e502351c4e48587a08d0318cc2ea463f80121a020b6c4c510c5046e0b6877702da046c2eb85d5154a121431f832106460a5c0c18b9c8c7f2a942ea880f072615543e846338a720e4a228c54d0a061fb40ec81d10c021ff4254860682db046c44087130d5a05b42eb871908fa12fc31f85ee8237046c3b643c18a2614cc0de417f87ba12fc57d41258136049208dc11b0dbe1ed40b6c0d911462414173832306420b34135816d02fe060c5cf8890874f128c406847f10c1046e1d386df0f6a0b2c17182e1151e0c8c19080d101d609ac0bf88910c1618cc54f82fd0236297422883fa874f1df441a881906261b8439087cd074e203c3e943a78ee612fc2f783c10a6e0e4c1d383af09e1206641a872106420a04191818306261b843e687d30f7212fc2f782ab0fb60a5c14e875510ea078c40c48618bde16241c9848f891e29ea155c773101a11fc1558a7c906b0c8c0c187cd11161f4a398c02d0e611fe62ad8b168f63173c2e346af817211bc476468385ba295c16c463f954a175429b83928c730fac1fd45538e42123c3e9453f898a24aa208c8990ea90ee6237812e85a311b44c942ab8ee6123c40640e188c220d205dc5f10606072429f4067864605b40ba8321011e0aac03387b501c2133c36f877d0b9a17942f3826d0aa6046444880b30176180431982d1137a0bf2155c067064605d436f816d0642023c3da80e1099e18fc3aa82850d05019e47b841105562394190806701c20814191808f02da133c31c86af050a0ee4341472f85a208a444f45538772154a357c3b910b61d0c35a85cd131918e604783b90db61dec2e685e504da154c07588b888230aac07084cf00ce104447286390db61ec43a9832106460a14047816d0d0722442a980eb15da0b34171455394721a0c2f34411840a090c42d86af0aa61c7a155c0e100ce0fd4208872f01d223943fc8707092222dc15547f993420c8c58987088e5f03a4472832302ca0aac248885b0e3d18e62ea85d7154a2204533441181c2019c2088ac50ea6268439d441180ce216c357818991ca1c7a003c0070df206243b189330e650a9617785231519062600389a10e961f0c534885b0f81001e15280071656133c208806711ee0ee41908323011e06240dd85c3124a18e2208c2a51656133c47b83b9064606ec5eb42a5800e019c2a987f90822001c5a48b2b0e5e0a9419083230502059443083dd0a4621fa430c75d05de2182397c72f0d620a94396843d07ba25a243fc87f08fa24d24b4c321064625a4142816502d213cc5a68a848ff3001c033873b0ff22d22152c2a506411fe603386f58ed60bbc350cb2305ad10460038b491656104435084cf0e7a0c8c39086df0f6a1db40dd82ef17ae1bd43aa4189811e17942ff826d03111a86033873d0d42154e1dc88f706420c8c0bc81690aa61fe2350c3210d421db25a6cab90f4f0d042a885008d430bbc14082a5096f1e842918049037e224a003cb2b099e2d5c59583b9099e2fd447b87a7000e17942f485c30b960b8c17088f3029e07bc30f868f180612da003cb4d11ee2fd41dc80670b86172417182e111e607bc0f585810d421a7c30580db000d2d3626785e711ee2fd41dc8067144e0c8c0b4861f00d6186c347869f0b020e0c25b88f316990e5e1cb8a8696af23dc1dc8a27064606ec5e74b4d944a300a5a4c0670e022cac562870294cf15545334b438676235c09588e28ca7148c2de42a59216092c4e64189854a194c0c44b2b8bbe0c7400080e10df12a36024886c94d70b8417181f903ee243252dcaa309b5295e0f182f686330c642eb4a3589562aba506c1c3127d27ce204898393060d2229dc53b060d26ee1d585d892e30b2c4824957954a17542eb8555090227924a4c48115e6156418c4863885220a4231466b8812072c1c3464596621022320c6190cea0f6231dc33f06cd01a606c806912920b9a019c0330cd50efe1df87d68c2b20bc3734577892612045828392815b218c2ed40238046008428a406791ee15dc056806701760c8c1dc80eb05c628942e18a0d112102b603389ef00ce02b41dc864089fb))) (q (ReplayFast.packedGroup 6 0x1b1c0e0800901761b2436a80c108de20fc01480011056128c0f183fb002a05f426f81070d7602bc03a812700da06cc0128027020a0bbc35988f9125a1b4425280b5066e0f14015843f06ee0d7407482dd0396006c28189ff0dba22d437041e38056009c1f487b48383002405d86c90daa0304237802b004e070441f88e317b21b420e0c00901761b2436a80c1005221240578b750d75030637080090d4e00a459c80c100121a9c01481070382040c16c86ba838300a40128027020a07040f182dd05e5078e0148025004e078c08241c18052009401381050382078e17786ba8383002441f86b303ca072c42d8b4f0dba1d7c36c84f70d2e121412e85da8183002435380290336009400480270d762ce417681048117083c04582108037006c308860103d6083c108808b007d02ee35d802900ea01b40128009004e031c060883f00020704177810505aa06cc0f187bb092e02ea0e0c0c100121b5441f80290002031c083842f0da210ec362807700ea01b43598a730db213dc10f86bf05b2040c5e186b30382051409f81210d2e017c4d086b6843f1b6427b8009107e01dc03a82f9062e202c3708b6310d6176c36e8543079a0a742d441c18906125434b40c1905a00a600486d500ee01d4036802b004e1b3414486d10052171416586bf03821a94060821f108210a437084a300120f9c41f818314b50f9e42f882f01c1087e49f83fa818301d4036807700520b2c35f800903821a9414486d10b8a1b3408386d5018210b4364806713be1b0c353895f061a2dc42e289df00121a9c03b85410d2e08fc5a786e0818300a400482890da20b3c16686cd020e1b54015801b004e111c1fa84290946278c3018629018205dc49f84da838300a42e185e70512128c31f4029805224bc00486d505121b44015802708ca241c26d415f807622f2077c03b138e22f453d82108053002436681070daa05940bb86a705c603bc35d8029088e03240af84830c8a22420afc16500121b3436a81830d8605dc3538107088e057c1f386b30d2e206c0e588bd09ee1b620afc0c9092a0702014c6bb00121b3417180eb0daa060c361816f03020a2436881070d8e10b436480290d6623cc13a402980520094175821f04320884291815e843f009401488530d6e0bac4fa828105861b742068811043d103600d852100a215342ba43e780120fd45b482eb05b10a2600486d50d9a041c206844101b20a2407b800902ee1a9c41786e08513002436a86cd01b2041c206844508820f9c20a84a5095a1fc451a86a507ea241417382cd059e0a243598451109a1a140c0808d127e137a228c35d005600a413881f90db20d4c29086630cca146c32e845085131b1c14444518b161b741ae86c713fe213428085a3072a0d121f3c5c5120904d628180170a01041e09a893f0012041c36686d50d760f9c368802b15910f9e0578009150623b45b486a6826b04d45a886d0826b01b403b8075026a210400481070d9a24fc36a86e10d8e006c0048ab10baa175c249882f0d2e1a9c29585590aaa13dc0bb8a8301621adc36e805109b6137c3f383d308a104d600481070d9a24fc36a806d0056009435788e30d4e0cdc49786e10baa126424286970aaa0f9c09a493f88ca24be2eb86e0906b03540b780f2820f041c35d413586ea0cec3624107801204d436486d5004a009c08382ed021a20d40b2819b015e1a9c237802b004e23b44aa84da820f002409a86c90daa00ac0128027107e24bc08380af16721a9c415846f094623b421086d0925f002441f807500da05940d98b39106a0bbc359893f00122ce441a82ef0d6620fc370885b11b21b7209ac07700ea01b40128009004e1aec063892f106a041c35982ed02ca20fc0d98405092a120c09a893f0d2e13dc028869516b61afa49fc8f90d6d24be06382ef10691f660048a5d0d911f5e17889bd065e0b043c247cf885a108a3dfc3d3053e16a23d7c46f14cd1da619a832f05761e12028c0510ed11e36587892e8ef30cbc19a82c70f091d4617889bc8e731204334471d885e101237fc5d7154a1754240863280a301443c687d90e3a1f3c54687bf00ce1bfc39c8ac50fad1ce6028878d06420a7452887388e3b01443c6880b00a21e343ec871d13d21de42428499072624fc3a887e1160a1f5a3bcc5d70fb1014602887d8838326144484051941a0bac39c85d70baa2a942a18051090a0e4c2ac81c080a3283417587390baa150c028855d038320243a84051941a0bb437f8a790f9e175c2ea8aa505d61ce438e80510ef2252453c87cf141a0bb437f85d70baa2a9438e817708ca1efc59780b903821592028c1770a861ebc4c58a3700a21d442ac839314e2120453e89c480a305dc2a187af146e262c0ea8a7100a2271448680b101c929e650682eb0e721f6453c875103aa2a4c46d87d6953f04541294a93958a1f62546c9810fb12a1654982dc94fb02e43df4a7b84d6188a53ccadf0bae175423e8b9283831ebc07c83ff07f6137c01680110b8a0234170827503ce214c39c413785b20b5c18581370a760702533c16b09b523fe23788fe94bb019c00343878a860e1a506ca0d05ad295e0be88d894a31da41778b4093d327a45cb86fe93d31e34033881b0f7d24fe0f0893e93a3077c40d43ad875a0d2a4dec335065a06943c2499d834a0cd24c9c9e509f6) (q (ReplayFast.packedGroup 6 0x133c2eb409982420262265c47d1501042606382ed02110dce23084ca86970f74060843104ba1b0c1b984f507520d2a361c1ab032e1b0a36ec25d160e030436e412f822a02c409748318196216c3ab4827954a2bca40fc3450cbe19b2408ca230081201e063887280630d3c1e68ad7082e106401883f1095a0ede3008606811302240c54119876e0462401c3b713fd1ff61db88ce81cb0edc07247f7876e27b23f8c3b70ff919061db86408fb30edc5354033876e00ca3ebc3b714711f4e1db887a8fa30edc55c47bd876e300a367c3b70d9d1eee1db89528f730edc59f402f876e00ba326c3b70c991ede1db8b448f6b0edc4ec47ab876e2c623d4c3b714251e961db8aba8f170edc4034785876e2ab202bc3b700ad1dee1db8a308ef30edc54541e9876e07a23b9c3b713a9062e1db818a84eb0edc13a4769876e20c2337c3b70cdd16c61db85b08bf30edc2fc4605876e181233fc3b70cfd19ce1db86728c170edc305461f876e187a30dc3b70c3501ae1db806a8c330edc30c4767876e2662336c3b70cd9181e1db86068ec30edc4e2475f876e267a3a8c3b712191d3e1db88ee8e6f0edc40f471d87b613d238dc079131d0b7e16f89028dfb0f7c1ba46e58dd6019c3a2468d89720edc346868b0cca2d7c33f46e187be06ac039437384ba10c41b946dd87ba10dc25d825d00522d4a36cc47b07251b561ed848709d5028627780a109d51b1e24686c68da70f742df43b7876e1032368c29d138d1b2624484048d8f11f41c946c58912175a361c07f0a2e087c2de46bf887a06a427a46518b9a21fa2fec5cd111d0936291824c89e706942fe44cf891224e2223c4cf088d06be26781ae8367133c0d9449f899e127a24ec4cf0939126e267849a87cb133c1f241b1899e06c2265c4cf0995132626784c880e713cc03944ed89da01ca278c4f100e513be277807289d713ac03944f589ea01ca0d3c1a700e506ae0d58072832306440394195832a01ca0cbc19700e512ee25d807288ff11fc039447d88fa01ca23dc47b00e5139e2738072835306a4039442b885601ca219c43300e510c62188072887b10f403944e589ca01ca274c4e900e50f8e1f1807287bf0f7c03943dd87ba01ca271c4e300e5138627080728983130403944c3898601ca25ec4bd00e512fe25f807287b70f6c0394487890e01ca246c48d00e5122e2458072833b067403941a1834201ca248c49100e510e621c80728913122403941a3834601ca21bc43700e519261618592877713f4181424d858609321dbc3b707761442286caa50bae1564584445789f6002a153c87300150466047865102320a9a1dacae50a0d0c6606c897e85a726443b940998132143409f41ff8a462c6a0efc1df03fe078c585426983be2462127c395068a22dc1ea410b8876042a126c2f1124108be29c85d480e71f4c03987d110b608bc3a741938326145a117c3190e6e1f4c065c9e70ba901ce35f87bd06321cdc3d586c308ca0ed437e80730526032c38d80b902e60b4c55683fa81971b0c3e98499090a0e4c295812706321cdc0398293076a1bf435f87bd08ca1b4c3d5845705a626fc30086170c9207541698457041e08540f7803513320394117824d04d2093a039c74f0ece28443a783b50d861afc3e987670daa21cc03980ca876b1d9c1da878b05da2f8c18c89950e6d1b0e2eb87d28d7f1bfc3e943b5876a1d3c18c87d310b62e0c19046bb80da17ba1dac31913421cda18cc3b506311ade216828886331b543e986b70f161bf403387bd09f60c6235bc76717021b52359c59907111aae21684008d2f0974564431780da078c2f885ef0b6e2e540b1851b04e60c5a342c281117d19761e886228c8b2d6418c463f818e1c72314c037122517f61608936824708d40ee81228ac7090c2b144f98f1e1dec27c895e800300043eb45eb80021da22cac0010ef1164e00087508b1b000442e458b8002222a0c6c0010319161e00089bc8a8300043b0440d80021032293c0011751149600088648a430004413451f8002200a28ec0010fed146e00087b88a3300043db42ad80020ab228bc0010f51143600087a489fb00043c2407f800201fa27cc1c910ad13de0ea88e0892b07fc03a4451895e17fc26d444585d60cd2220c4a30bd5002e000800a887f143427e405197560142034c06900a110862868b20881b22cc02843e7912a01421b3cb1500a10d6e2c9805086b314342ca435790d6014219ecb0100a10bce4a18050851321a402841ff83fe014212ec35700a1087e2c680508407161c02842018a3201420f2c4f900a1078e28f80508383148402841078a1a149a060c51d00a102ee286820080ef143410140758a360142036c58b00a100ae28b8050805313dc02840278a1a0d6a012c50d0a49006e286835880130eac1d7840080031aec036807700ea0024420800113021b82004c0010056009c1fa801b0da2002403386ab0866108425f87d90dc9002636180250002002435388810dc10096000801b0da2002401286cd07ea049c06580b916a210c43628a9d05b20b7417581cb0d6605cc46280d100761b1c077821106ce0cf44034025804a009c21981a905da043200dc6e10baa175c2a1846511da02bc2fe40018d76002436a80bb0d9203042378029020e000405788ed0da210d446e86c4800300045ba80288003) (ReplayFast.packedGroup 6 0x1c2416586b50dae0b841fc83ff04d617041f680bd07ee0bec0dc822c910b29cc014437382ba0dca441c2eb125122060c188ad0ea203ca009c6690bb100360068013042121fe1678b8c8e8f242c3a3487b87ba10f40394477859e2822086c32f10f60cb2022c3e9087a01c4022810d08ee043a43dc1970a2d21e61ce839906d5212e425858290d715cc563850106be168a432c42b0801212e13683208e73175c39c85d48387070c4254861886e1012420cb8110951bf6240840088c72f7c326415982b2118a086c07f1722069c37e810d069a220a411c049087a0432406c24307111f460d3819500fd1a9e33485d48d37069c1ef8072870f0e1c2e94647852a0a1430346198922175a306c4310511160621b852787ba13d2278c6c309e112ae5c086a688270f742da40dd87e2037420a43cb8cca19b2157c2af0a4d0e7e16b838590761bc417586e886a72e0441e41fb88f2136a0bdc6ed0e4e1d6c324876a810f04041c286e680cb012421d810e806727440054003946a12ac47b87e9110e17a444e80df01ba17042e585c905c2104c138850f0796135c032861900d621843e8860d0c8e0e6c1b58033007a000c0fd40658956221c2e588f70bd217243f480df113a0b8413885c10826143c1e584d709ba019457f817b06d60e6c3028689067611e2042c085010e1372032c0650956221c2f4880d0b82172c2e4841307960d4c26b86630cca19fc34d839f0b521602199c1a9066520362558bde811303cc04480f48bf317e4306437781b203544118606812f027404b83768ffb289451782e101a207ac2fd47f783d60b820dec2cd03d606f23eac3410fe11e663c582108f0f237c3c5450d8a1a17523bac1d713811d3e45287568d9723cc3c3820f039e2e3c3a786cb0f321dd44fa479983d216a455985a48f0f1d3c10689f70eea27d416888350ff91dd607682e68e9f1b2c47988df0b36084c0e7828b0e471d44577861a8d9700d44b4457183d623cc3b386cb07060e044fb8545040e08242d288df01ea02cc2b846cb83de07ac365878b0c1205bc3da84db129612a43f846cb87da02cc51d89f5106a16c22cdc8df042a0844145829f03d61d44575878a883b10742cd469f87ba24d22cdc59b0f8a1a7c3918b2510351a7e442870511ca1e4a330c5d50a86187617582c88b37221438280670f261076175841c8afb0d3c19d857d1262240c288890b11420d940a78271114e166c15545858aa215242c245fd87f20ffc1f583ed017a0fdc2c2c1d10fe1148624485d28997299455e8a270c0d0fce023876286c71ffc07a42f9897a1aea13bc7f709bd04160cb84c100e5011e02383630df21ccc0828277101e1e1a082c1050b320be21b1c9330e66011e023874b03aa2a843e143019492085217cc4cb0f850b264d2850284af02043ec412588fa111c49d4105808e1d2c3e081050eea095c399812505d60b2402387c30baa04dc2eb42c985d60cb419781530a49095e02389950e95085e514829303aa153412b85a90b4a08544dc8a330a0a0f341e480110b0a0d14330869e820b085c082873304ef0bac43c41058f82041413b4117822a045c3f84277808e095c3a5425985d60cb419781970a49095e2a681d50526085428285a9160600441b1824e842f1f0402381250e9504163e080470e960414092c7e10f0d041612c87c105f2011c17681250bbe095c38b819b01862cd419a832f04e6254416487ad042e041212bc0470e961b2c4998733052617342a682cb119217f417e81170ee5049612c82f90f8a095c176819b0186148419781250a3109663e080470e961be412c87170f2e1e1c3e1830107e61f142eb85d5154a11942b284db0a6e128c2fa8519033e09da1f9c0470e961b2c5078a150b9a15341658bd513ba22e44e982e1094e03443b982930532187c035861d0c8e292c0fd4301808e1d2c3e086f90f2e1e1c3e1854d0d9605bc0c083010b9a283c03586070c8e0b2c5ea89dd1172274c1708809094e03440fd83f314950c060b287c1008e1f142ea8aa50aca14dc2f88277808e1d2c2a6831110121ccc292844484b3049c12bc0470f86175c2ea8aa50aca0e4424e4047808e150c2ea87c284ab055413b40478f86175400bc0470eea1b2c3e1855d0ac215643e08a810892175c3ea846508fa1c5c12b86f902ee239c40587e709be136c3c383d304b227dc2808255002e1ccc408884101f1096654782cb13521814507868f120a12e212bc80b0f0e0bb44d64255951e262c53881d70c361d3c05885fa8363097449d40f1886213aa023c0f10f0e011c3e286cb0f8621942ea85d70faa216c4a3845f08fa1c5c3e084fd060e020412b82d705da0bac37c873302ee0f0c51b89b481e3011c3e28007176a2032070c47d0bad011e023885b0f85011e07082430f8217cc28d830d0f0e011c38b81dd00b60c8c190816505020a74435830101e2097a023c7c101c217cc18687870a36090c09387c310ca17542eb846508fa117c0be88e7060e0c9c3cc825504b20a743998ac1008e06c45ed80a481c3038449e8306855b0ab42dd486b96d22512434c197035601fa070cbb501c121963e185d5154a156454044cb8f8217542eb8aa50aaa132a42ec3e300e521360f9803b02be014c4cb81d305060a443a8427784ee01fa369c5230da50876023821c908302bc3d98762899f))))) (q (q (q (ReplayFast.packedGroup 6 0xa8a01cc22f063a1bcc1e68039036a15cc56d81850b4e1fb42a185450a9a152c33f864f0546023c43784de807308bc37983cd0b32000c18e86a90aa608141e18529007212bc0dd84dc80730f340c380390702151440a4039879a0b4c1e68b7d053e00e42d4418786fe0e0c0c281870ad62df44bd834d03ce01d206bc0d706a9091e12380050c8a0db21b7c5410dd10db612380050b9a08bc2ef84c90d52216c38089d317aa283c50a85e51196128c2b789a906da26ac1f3436d8df21bcc223841e848f08bc35485770df2091c380878d06d9091e2a6853508da0d041e483a30552091c282436d845e177c26485d7154a127422e87c9045e111c2e685df099222e42f280cd0ad60dbc1f384290d2a0db441b86e88aef15ec38085770bad15ee4ca85538dd21bb42a0cb810d990cf619d833d0a0114d62a68a0f142a232c4b782990ee512ce22686f0830f0f3430f89cb0ed218f4567865b030d0b4e311860b156e19ca10ec52305a6072c10e448d90b60012117c5d7045e1b1a22ac3dd01821b0a229c0bf05c5113e3418004889b1c0c2268007105e202c373444d8e061b14003444b90e2001220bc5dd0009103e31a82d6879f16a413685a2857b0f7415e42278af6089c29a403986aa188c331803910f219fa1c7c4af140a1a4c0dd8150829311fc0a4436988ba01ca1b0c42d0d2d0d7e2a08004869f2bc4039433f87ba1afa192c5690f0d0b7e0df807682930524246855282932a1c2488b16828f05240a387e8857b1f4403942a98596227a138c78b05cd00c61a7862915ee03640fb81f9006109460e7821084970af400242458aaa2f1a0fdc2a90e1506e6249891c82f700ec4bb865d06d505b617681a9065d037e19d83410f7101ee2eb8b5900f5035e3328802815705ec3ac403d80ae0a3c14b8285015607640e8824b0a02008c1a78339007a0da432080d707b2053c5178676807b0d3c288801d007a035c06f8ad505be105a06fc5c5081e0b8a06bc34f071e10641f8860101be181a01ec01d06720d3c3bd803d12ba0e3a01ec01d0c22180401e80d3082d02ae28380ab067e0ce41428297051e0d3c01185110a060da42a4816d007a035c348884b05561a64259809481af0d3c1c7841907de035c3b4416d8a920ce43078611012a25741f7838e8157015c14b833907b219d43388677050a0d3c01185110a0619042a480950b0612cc0dc40958a92154433f4057901605b40118057012a0ca453282950c35021605584de80af008c2fe833b0672015c042851106be07ec1b0894d067e28942e382510cfe152429a8503048a072c53b85c283f719f40fd867f0b9211e426f84d702e21b3c444425188a6113426b41fb88aa113c26b4185894e178a042c1db004602141c1832302e2061446582aa8373172c2f340ab8896137204ac171030a186a042c1db0bfa0ce419d8023037215240ed80230bfa0cec19c81b90af2015c19f850303a2021401185fb144a28bc0558ad4810b008c3458a650972186c0428295030a0f3c57f8094837319fc30283250d321a2414a858308f223043b4405792060d3c2888271124e17f419f83390676008c02b829504a206e428185490c0a19cc51686890d9e07ea128c34f0a2209c449380230fd61f4c30d85fb144a0fc456a405792060d3c2888271124e17f419f833900460c942a4853304a21fac194818500ad0c9633986cf064917f63e385068bd3119c1fc45c38b8617042f4870b096a1c5a2f4c9d70bd2206c3b645e9974a04043b245c38e7a1cd43748707174a1cca2e0c7030c2a1be22a7c5010a0e092c194433d8aa2152419d85fc862f0cf403681e3062e14942db42b788560ada1f2c3eb08d60fe2051c0a307c9151e14c88aa89931c1400186fa88c7202439340938ae60d443328463112e169404983c90f49118e2a3854f148e178c336443f95b62f021b1c6290c990b962528658855f1e2c172422d80522a9c2ea4001855e00020e1c4630ae904ce2b989d30b862b1c17189a70bd100163a080050ea9020e0b785c0800b175421f874b03860014116870901720d8c1ae86b50a8611bc0bb80b910920d041a180f9026626fc04180590c2e140c3088601039e01021b1c6d7109108b62eb8485093208bc5b240058e9617542a187470baa150c3a5835d045a18342ea854309921c94479835d045a1ad43fe82e70c86140c0f781cb000a0d8a306c0cd01b218343a6422d845a1d14375861d0e491bae35a88f306321aca0e1c6eb03861d0a3a9c43d0352043a3a1c22d108a1d1239cc43917c11b960bb8a370d67231c1a887fd0cc5132611688410e8910fe21f875482bb11840ae84c8887f175c2ea8aa5090210fa116c22d0ea9189e0b88326845b1754116859907122a9421fc53916c9082e10587f085f72814171422d8ea60bec1fa8067000e1d5c11687430bae1754334845f08ba0c1c21f86ba85f70bec3a545c181aa1a4c257815085f7175439c8599045a1d0c41788270d661ce2116c22d0ea9019606382ef00c908b6116880b0e1220bc116880b06420b2c35a874b05c60b841358aa3017f019c5218a050c0e189c31687a307f20fec00a80a7017d08b61908281063a175c232847d091a12242488b650e961b9452e8757045a0bec3a986690b120f742dd42fb86420b2c14e83230e4a05943a082ef1002208a116c74b0a56) (ReplayFast.packedGroup 6 0x15543ee8319083a1cfc514802888eb1dbc5ea875882a31c0c3e689710ef9021e18e82f110761c9a03dc721010e1c5c38584750e3e01ec0a8854d0af50546255815088eb021c38b8721160a2d8c2eb43f18a4622621cdc54102190d1626a836a82a31c8441080870e2e1c3c2c383450736103402b87111012140c280870b0e0e076419b815116c614ac23c84750e3210b41f84479810e1c5c0b2818300ca1b9a23ac4df09b60e54252881e87e3021c38b8407015e031c373818313350546206870f0736140419b80870e2e161c02b87110d560e6c3878587081a015c388850303b214044048345010e1c5c1f8843b0dce05440c180f709be0e54046881087e31c3c2c3839b0e16140419b850303a2076439080870e2e100c37e80af018e16342bb86e68737021c2678720868b11942c9859708f211942c3840d010e1c5c35685030a0204d40e8833707360d14432866f08ea1c6434388fb0c0214c41f88a0688f3161c206870f010e015c281850103b20d161cd83450cbe1a1c23c45978a86174c39045958a0614040ec81d10bed164e22484650b0e1c3c2c987e10e3d164e390858d8ba615543fc4587810e201438b45778aee1c7a2bfc1cb115d15de0c18abf11010b9617287f080d701ac527456f8ba21f542834087881a15bc38787210aee021c3838321051e12322bbc71f0aee021c38345778ade29a438740878ade1c3c03386e70e160bbc0434045808a01fa2b7c56f0e41041608285168adf1c2c2bb856f0e3e175c2ea8aa5091a150c2aa8b17128e04dc175857b90121c1a2bbc5770d2a1c322b7c56f0aef2a8438381cb11d61c2a2b7c6ad03e61fcc514856d11e6159c0e785d50bae150c15d831908ca242c2808b1714a60d0422487f110fe0fea2b3c7f30b3a140a2b2c44b107d15762ae87de8ac310ac43284f5066e2e9a1c0c3810d49157e0a784b88abb1dbc20e88310e7d053635981f30ee904c60a681308ab317dc28340d381a602c4079455781d2154e17b83be859b0b343fb454189fa06ac2ca42c78a82161c16384fc8a830cbc0c9858685730ae41c942df8e06019c3e1422185be088229ac0330e750bee16582fa8a530fb405a83fa8a3b13542d4436d86da2dd441f40df8686037a28cc36d0015145624383928a1b048c00544f9883e1b1a26ec2350015132e01d891082f70cec0bd41c987ea003a002c1c90009061e0c3800484871914002422d848608b203dc07b000909e613c800481fb03f400242ad855a0012264cacd0009005e00b8004895f1434002444784861c6a091c123000904de1218136883f2d6400243c98bd600121dfc58d00090ece1218862815b02b400243a796b60012152c2a5000907760ee800487131ecc0024383943200121c0cb7f00090dfe4b1800486ef246c00243738a3a00121b7c96b00090db6439800486b721b4002435990a6001202dc05b000908c61188004857f0afc00240638486018a11cc2390009096e12d80048633156400243098486159a169c2430ac908d611a8004856b0ad4002426584ca0012131c2630009017e02f800485771584002426184c20012133c26700090ae62ab80048557157c00242a78aba00120f0c1e100090a8e15c8004801f003c3ed408b8fd61ef2007c3bf001e022a12fc56b0fe5022e019873b0baa175c2a1847d101219a2007c0330e76003c3e0808b04be1e3a045c0330e7623cc0f9870105da1e7416c81d51466202405789cd0a0e0844045839d13ea17e401f425f91e600cc39d86db11860b341678601099502662428098801f1f043ed83bf00661cec03386db11e607cc0e68aa1171e072c0e78601001e1f7427c825f13162a3c38f8607017205ca007c0330e7607cc5c786db0c02231c3f9857f05ba02bc18c87610232003a0e9c03514fd07360f987f30546073404589b906ee25fa0e6c1f3171e074c0e685fb0cc60b9c28a80d906a10a8e426897e852710c456442478166247a019c0330dea1c020c4c3b3000900ce12380330311091e3c782470ed500ce3b586a100660bac3b5425f96da1a9a019c78f0ed6097c380806700661f0212fc25f05de1daa12fc8770ed62c8c16a42479702215a119c2330009000600085928483086410d8049004908fe12f80048403172446641c9818e0a9a0ddc02b0e05061e4038892830b0a4c14882aa82a31b9c06c8718824b0fac3d186310ce5036e0d482ed012f285c002405390fa1372007c053001e2932049c3d50073182c33d402b824a175c01c86ef09021be422e83910baa150c06d82470e0a1aec4b685ef06b60e2428c82bb12161bcc0f2802b040209042808963066e025a01cc45f0722251c42f830706120724382823f10b61c040498038824b2a9434040db8baa150c2eb80db0e021574002880906dd036e240822f0b320d6438284c90126006c092409386ba11343788093089a1bc42ef822f0b32036c26486e90382091c377844d0de2177c0a8825d0bbe0c24014859700ea079c17382e1019a2fba06dc44d0de2177c11786a90992091c37783610df2036c0a8c30510520dcc1f340db878613f404080db0792152c1d3834105a2252c1c783a302521eea06dc8cb078625bc25786930376179c44e81510b921fdc06d88f30fe1024e0da822f00060c74354808f8ae62b1c3f6818506a2024c33386650cae200c2d185a507a6)) (q (ReplayFast.packedGroup 6 0x86a1a7c0db0b5a16bc2d5834f045e15ac21c8433087a011c1ad806d17761fcc39a857d0e5903fe3f9873c8177036c29b83af045e03fc05d839300da11ec1adc5c30f2103fe3e885ad0a6e16ac1d7822f06e20d6c16a80c7018603fc1b484a0812f21a404b4371861208da195c45d07010ace0d1833482730b84162807e821b148c1ee883682130a34189404d83520ebc117804d066a145c2d98109087204e42504109835201cc22e816102121282026c1a9021a0cd4159804d0a2d0c2e1d78632847b0f74060837c8273043411781550766025a026c163043a030c02640a58272117c1c8823d16de162c434830b07c60fc4052807282730bb41178150814b0bb422184e509ce0ebc117845f072214dc5b7858b0a76128419581390b7a0dc4052445f875e08bc1c9845f0a3a0c1a296c8ed0f9914760058309046905660b0815888e324ec1d4846c80ab1544238805506720e8a1c3c481070e22ea28dc2f103360cd226ac46f06790bfe060889880af015c20640a98b9a0bfc05485e689a308bc3c84423885612fc21144cd93760d22263c4db01e6127625180cd07cd104e0608412881710e4263848b0e3a16041a443a7890a102c24e415b84720e441d3830302b62e82241c483080913262458404898f03142458402898b0a045884009801228fa261c56b097b128c1c044998816126224fc03b1366234224ec02913e1126624289f0892f0d3412e8af50f111246242855c88ff147c3294475851a0c520d7c28d00fd049e09381ae8367049c0d9446d824e12720d6c127093d04f609381ac80c7049c0314061824e018203dc13d00f504fe09f807a8323064403d41a1834201ea233c49100f5115e23f807a831f063c03d405b80b601ea09dc13b00f5067e0cf807a8333066403d419b833601ea229c49700f5030e061807a80bf017c03d440b893201ea090c12100f504e609c807a823f047c03d431b8bbe0c6a1f8c5df09990e062f78380862f17cc1c043158be20e02189c5f507010c462618380861f16441c0430d86260e02179c31507010b861888380858b0c3c1c042bd898a0e02150c4c707010a561868380851b163c1c042858b120e02036c06d070109e62f68380808b1f44022408993de0222137c8f70ff909b61c58278847723dc517418584da061201ec295007908ce36e834a843b10f415e41f987d617a20fac0111021063616283f082e310f434d40178a86005a0a7c4390815024e2a6829711fa242c28085a902d20d04049414184de192a053c4bd0701026e24984c8802b1b443d0400787e61db40038759013600540538125891a161a053c2cb05c20b8c40580a704d62afc5228aca814f053c35c8067017e119c23684d1064e0a8430f87690c5e1e8c3d8401581361db4003875907e6050440582cb05c20b8c35c8475014e161c51e8015051a2f7c05f8467064605c43d587690b9e2872053c80b054e105c18b846503f202fa00ac32705960b8c40586b9147a005404ec6cf013a02fa00ac067064e189c16582e105c61ae452281f50b4e169426a8545024a0fec1fc8015014e13fc2b785c68283026c3b6848d170a0c8204ec4d50f6a169c29685a881370fcc003875914ca019c35c809b08ce11b419082cb0fa6191c17187b10c5a1e8a04dc759064605f435c832105960a142294007800e202c03d4099840a06dc2818135077901be479878b0f2901761198380800f0fcc03380070702195402e8313013101761f98067000e0e043b686ed00de01740c6814113260fcc03386ed031a1db435c8499175e02bc4fa88430a86156c2c382970c4e15d4206406f80fe146c40e405d87e6019c04d805d00de047c18280070a360e0204dc3f300ce01c400383810a36026611d830280bb01fc04e809b00ba016c1f980670dda1db4003838108ae279429f809902421d940578b39060e23b446b81c50eba08742c382970a9a1474193421d85e608745558726846708cc297414b829621622fcc1cb041a2c9a00ec01d0042084225fc4bf0701166e161859a8147028c2da4145828a01ea163c2ed058d12ee21884bb00e517ae176844a890b121403d4149829201ea2f1c22f0f41120e241807a8a2b11ec28a45dd85be1e422e5c5bf0b76041c10f40f1897603c2115c0b90ec508a6114822b0fe1170e52e83f28b3b1b0428385010b0b07642c2459b835225022cbc2c30da5164e2a4850288b702e422d4333810e0cca2c6c72b00ce1cca2c3c00f0ed5052609381488193032403d457b8a2e0cca2bbc0af0186237403d4571815e030c476846f00f50d5e1ab838085f30be41c0455d924a17522a0c61900f506760ce807a8a63226c03d4527856a0cd227bca4100f50316062807a895f1cdc07a418183022c0c07c41dd83ba01ea255c82f00f5122e245807a87030e043b744a58a8613da23cc0af019223440ba807a88ab10e452a441d886e11542934381894a0e043ef855d0baa2a9423c82d287031e4c3ef84ab0e0a12bc03d87ef0efe10741c087c4883b15743ee841d0e7e1b8c30c88f3151e1b2c0f58571030200d414f83d30b3616a404281e8895f1e4c3ef8531095e1f12298c4ab0e0a107439f80b911e605cc3c28ae10bad068e0d1807a899f10dc56844ab85da1d3a252c4a5083a1cfc2558a690fb912ae24687de86bf0d7c03d44a5883a268439f44798baa) (q (ReplayFast.packedGroup 6 0x3ca0a0c1410151098e0cf807e83ff06ac54a41fd858204e20f2c80d08d9047e179811e835b17542eb8aa5063214c208fc11f060906560308262801b07cc00683a1136e198a0b0c39107162c140d640e787c216ea071c17709b5024e09c835680c7018c0ff87da80c7024c3c882ef1126031c3e180c3015e038c03187cd11da119407388d70f41039e0d4843d1046039c0b084ee81c706dc36f846f10920fec06f81e480c7024c3c88b1f018e224c06181ff001e065421981a905de012441181e501c6149412081fd00fe0f7c2798063075a0ec420d84ec83ff024c3c882ef058607fa0cac0c70f861e840bcc54d1215024e06180c70b860bbc3e186df080206542c38297065205e438a8092856310cc1888782832b031c3e180c3015e07fc28f82b10622065410e87a10dbe0cf419d846507fa13bc1f484330f9907fe58f80c70f86030c05786df03fe1e8419e833b08d6141c1fe83ed0b0a242a200c80b0185084e39e8401007610440e581d70eda1d9c10982dd0bf205dc06444118076034406a80d9042203bc31d878a880303643e680cd0dbe1e840a686b6878f1cf42b48035150a036406681f304de198c3e686b706aa2df43d042518c3e15a401a80d10c0607ac1284055878e015208bc7f1022e174417e43f783aa074c13a43af812e158a10fc9fb05a9019602d84fd0821015e032876d00ca170c10f82430eba015c117421f845e170c032821f089a0fdc1218183075e10b420083370a9d0fde0018764843f170c1d7843b101613da032c21f00ca0fdc2e180c908a610244c185da87ef087c195c80b045d019610f832b07ee170c18e8323101e059403284b287ff114c064891687f3032416c432b843e0cac1fbc5c30a42150c24484ce86570cac10f43a9819219ac16e432b8656203c226432b8b8610ec06386c90656170c00183a90c7e0ebe40584528753268439a432b800a170a10fc5c3043e1cf419589a1030d0cae19585c30e061e8440784370e0623941cbc0c909910c0601383008657170c10f873d06561c0c23c821f0e7a0cac381803b129a0dc64fd82dc86d315fc16e432b86ba0cac39c85c28657170c06380030c4a1f3210fc5c3096a170c10f832302ca1c0c407817509160324185c40904f32cc40a2421f8b860c8c0b2821f00ca03243818183086e132210fc16502ea01943814109845e042406d4073812e01cc2dd845d07e209e206dc0db0ed904262cd8105820a08bc39e8109043e1e8450d87c30872041c11787a10e7a025c07f8a730ad61f342da85b709c2298428b421f86ba0c2a082c22f043e07c43e1848708f6041429e8a86843f08bc39e87a114361f0c117870302121cf40ea80ff0ad604140af87a0820b025c1ee821f086e0412185c22f0f4207c43e1848708f62a1c1178a88843f0424013822f0e7a07540f887c3086e0f7404b83010502080c2dd41f1845e042436f809707ea07c421e85dd0e06165c0e6873c83e308bc1fa81f107160e4425083dd0212025c195830b004e0da42cb821e86d308bc3c885dd0b86067425f80728657148c1ee821f845e1cf40ea821f045e080a0f8c3f507ba04241178465029207c42b58511069a0cac185852301fd0cae21e84310e062bf43e6430b87522c720f8c465012e0c2c1178149021214a41ee86df0b3216d42dd852305021cf40ea880911e628cc107855103da07c43f885fb0c721a6405c85830e06144421e834d06010c2e1fa83dd021208bc04b85c30f22165c39e81d50406087e34285ba840715ac07f4109845e1b7c04b846502121f0c10f806d0406170c3c88149067a1e841ee80c10466165c2df87cd0e7a0a040ea88ed015e02e43b6870305da08540168752843f08bc08487c30dbe025c23284130f420da419d83f907fe0fac1f6858507ed0426117848708f60e5a082c1050b75025e1858097014a11ec2e1845d045e1e4408481a910f5042623d8543045e0da204bc47b0a8608bc1b4847b045e1f0c052822f043e1c0c1ee845707220ebc2a18465045e02e404b810d021216f4184824a821308bc39e86df07ba0d74060852d0a0612ec47981cf02ca03e41fd820914a5025e11780970ed9029611780a506560a341b8845d08f6087416f832b051a02941b8845d043a115c23d809707ba1d6c08484bb07e611943b28afd0dd90dc619585af0b561a7c052432b86560c2a084c869058a0422052c22f014a150c1b4c7a112161f0a1adc4bf07010ae614a8b6e8213138c084886884fb1a543be40bb88f60ebc05d82b8809b09f4176859b009909f6117827d07e611ec245835b075e150c38186df0f422a1c39e83830a06006429582eb03a20e6c3be85010b9a0ce408b8a9086b7150c404838284fb150c1178712817708bc29c8308814b14e405d4097812e09f417585ad0a6e16ac2b583af0a8608bc54380ff08f601b43618047014a12ec389427d812e14dc2b583af045e09f417786d90f2203fc2e1806c84fb14dc1d7822f06d1087e25980670f2102ee1d786d8812f0ebc29b822f061216bc29b85ab075e08bc05d821f06b609f404b8369872611ec2ee421f817614dc1d7822f043e025c1c9847b008e1e442b580670b861ba41a7c7f300d9087e2b5822f01fe087a05dc5af0a6e16ac2b583af045e02ec13e821f06b603fa05dc5af0a6e16ac1d7822f0fa202ec1a7835b86e2) (ReplayFast.packedGroup 6 0x11406580750de2011400a875b00b200fc1f94059808a031c04d897d117629bc20389f1085e064201fc48d0f1e1b04237852911e600fc0e785fb0c02183c02c84ff03f2200a02cc61708de1bdc4798529121614041a0805900fa181c145806e80fb11bc0b581310f5d00fe237848d0f1e1bdc47985290de21b0401f85430bb61b04283833712b61e044fb856700fa1e2421a825d005206c44f8850d074a1dc41ba82fb005a1e6203ec341059a0b9201fc46f11e614a4283834113ee256c37b8a710bf61fc4307803f04221e2c25487ae80eb011403a899500f71e3c2eb89010ba901d6378806b8eb6030c50540458e7a00543c8806b177201142ab876c80d701143c88015030623e407485dd0eda017e064837080a300ec20880f6808b1cf43c880450e061db400a805102fa23e40c34051818e00140ea8aab07ea00a403e88ae808b1cf40228165002a1e4447c83f302ca1b7c2ee807b065201443be832710160b2c34a8b8913160a6c17181e7017e017c3d080c100ea09743e688f301150146194816500d60664237805109bd01ee0b288d90b0d01ae08f81530365017e19d8507040e08241a2832680a30f1423788f30a5205f436f859917ea0c9c14080510f42017c2a183990b720f5c0608677144a230a02fc50114e20d043bb405192b60cec1038988808b0054022879100d61cf400783f30dbe0ca4028828f03aa28cc10781ef0702128c5a583270d9e19ec3da895b1152135a028c3f30652014425e882a80a30ca436f85dd07e601ec061877d05961a544c582e3017e119409f814500be0e040ae82bd00a101ee08f81dd057e01ec06186cc80d7005439e8791053a1b7c31380910a9a27e40ea8aab0b2622b44dc806a81230fcc36f829d11b205f41af877d0596262c04e82e2808b0054003875a802b08bc00a8045012209643b640918122005402281ff027102963e186df0f421c4c2c289cc8123005402282eb0ed902061788b5480e728cc0ea80d901ba288420c841503d607cc1f788090a0e02543db8090808b011439e801500e6020418b40a18f9a10c421587a102f61f0a040c29502721df404082cb120a1f3413a82e303ae2ff406684230f8501ce25184bf155e1f32022c0150e7a0ff402280a10fb60ca418982ed0ed901161fe873d00e60054170813901421f6c0828329008a145c1f1833f087216ec3d084a50f85028603989950e7901161708517008901ce00a83fd0eda06a4176837280c7121c38e404583520b8409c83e3034e12fc039403d852a0aba00ac0450d8a134407f80e9008a0054031817102ea05fc05087cd01b200f421b852307ba046c013837b005a03da01ec7cd02fe1e8418f8281007a02920bfc8fd006505c600a804502d305fc3b6406389a203fc3b680e9008a2394031411b87ba01b4209847f075e0c4427540ff8e061db40228439002a0bbc063850b080a043c28a87d109c60c3c1c040a585f201b40f180290235018e064844e808b08bc022405d8eca0bbc596404589a20fcc03383fd008a00543b682ef163e018c16d404589a2083400a84d1008a0fcc21984bf00ba00cc052835b034e0a34036807f00360ac202ec4bf035e1db411b82ef02d21e84024817101fe01720b4c6df0676242c1f285450a9619fc54d8715064605a430d41a7834e2172022c045041b0fcc03383fc808b0fcc02287cc814b0a8c21e83dd014a1b4a022c1af0eda08dc177820d03420124022805d8efa0c842628b88808b0174022831105e60c5a106cb43064506be433876c82b3215416e40ff897e0d6c13f8316816b081441d8ad2814f030c41d82d4802b0054117873c80f30c645014015802a134403c80a70aa620941fe40a791ca1bb203cc07908aa04f203cc4d107e6019c1fe83f309a20054534822f0b0e01e41ad856b01fe01b203cc7cd016a1e8421e83dd00f20ca405381d5051e0854016830102b1029e15680a5814a0e0c05384ea816b0fa44d786df0676235c47180b5017a04ac28381cf0c0219e418f829b041a0f641b541a18f4217542eb847d15cd0566036823d0052104c1d58308827b08bc3b640a1897e108c21586d503420e4c23d815909de028409e41a1850a0d6a0cec2f7081d06463c488850f0101e603c821c802b00540ce86e90e4e16340648ac2802b067400a83df051e0ff403383f3091608bc3b680c9091e21843d04015833a0f841f986c5002a1db424580c9080a09e421b84e9032206844f981af055900560ce83df07c20fcc36283fd07e6122c3ed876d0192101416e8437039600521fec22f0e050f861fa822f0bb90f7e2a08790875b25c43c4419d833a150439e419d875a06741ef83e108160fca1f0c3e1087a0f740f884f487c308bc5f943df8a820eb41d8c9950fb50eb62a0876d01860dc21b7c5030396030c16e411f80ba047c03f427f84fe0bcc03f42ff861a11d2049c2ff01250876188821c824304e418a407b80b6051403d8121093613741b74373866a0cbc17083728743120c45d843b09990e5e0fb89c2826f0a5418a40ed8bae04dc2ea402f81da00ba1c8c517133901ce03984f48717030c16c434f85da066c197833505c2145a189c313062215ea12fc5bf0b76097c060433d862a0ca62b5834e84f303241cb848b081210dc13c42af80ba047c1b9807f033e0cc2017c035005e0aba044c0890bfe)))) (q (q (ReplayFast.packedGroup 6 0x541028007006614d4013804900aa236c0e588170f8501562a6846f0a0607440ec86df0a021fb429483410dee17ec331861b0f5e02fc2548351041501263308004808b00141788315062e15ac15085130a4a079c1204027800a005410280330a6a1534003804900021d6416580450ec610ec02a81cb00ce009c280833706ea0f142d1856b024206940404067800a0bc40338241038e213a033c2c10a4a04e40334055840a00cc46d8534808b1ae42a6846f0a0607440ec850113c2037c294834116ba1fc2019c00500920bc41618523044206fc14684210b6d00c64b080a6800f066c178832f03fa146a002c015000a00c40038045006601ec2068781079a153436085030396074402a85011216151c2d185a9079e0fcc2b6824900fa1bc40bb80850f6e1da40588113025901f605a875a80f7011400380330f02026400a87910de22a5c03e4033808a001c0188005002a01ec01940ad817211bc0bb86af01c603cc24e878880f710341ae86c1040a023403d86f0811b15340bb850303a214043f38547011a16540fa87fa811b037c4ef407b8eb61b04423807b0a9a11bc28181cb03a2140406f8b3707f500ce022800501321bc4046803300da0d5c0c6838102c601fc186827b0ee20d9c1d6408d808a1e44022807d000a0114018800706ba026400a82050de202e423781770d821abc4248341068603e454e852907f627d42e280410bf619fc0e881f707810106307868b008212e404684d88133001404c804516650266022875a80f7042c1f9406785420c5a022c0151016001e0188045000e1d6c03d854d00ce02b41f94067808a001c03d80990de200c4002801501a6236c0e881d902f215342a386c1040a1e0424b80fd0ea2019a07ec1c1050e15ac24a883e81bb1cdc39140d38a9a1bc436082050a06242c0e881d90a8e03163f6877900cf019c576860f0c36010446f4067906a12ba003c099008a00c40028205002a001c03a85350a9a019c056c4530751019e10280750a6a0a5c2a683f300ce1aa4313840d0a0615d40e587ff13e9001e00a80450956001a04cc00501322ccc3ad8099800a040400a804500620014102800708a6031404c853503b620e43ae4099808a00540038453018a174c2ad855508120d24062843b09060d1a022c0050f2201140b482de808b0de400240318062005440581ad008900c600280450062123401940318236005406e8b8702ee1f9c07e83f30d82011400282050eb602643b882cb015a1e2401889791506034c0fb80b7077a1562056c237040a040c3c0842d05ba02bc079899b019a119405682bd0f9d02663ad82370d820b7441f815b015e223407985db01a2150c04c411b802a03745c3804501fa0fcc3608005040a114c2ed8543124a14042248337117602bc0c087ed106a19342ba41038d82239c56784650946176c2a18925122a0f34074882908520d3454785a9079e0d8a07ec015008a001406e80fd02ee11bc54b80b915062a744a580e30c721e0407987890d1a128c24b896481fb1d243b882cb120a1d243b88a8f0d8208145c387ed020603f4057883f13ea0b4434684fb0932176c2a181c281fb03f43ad41038676242c0fc89090a8a152c01b876881ff0cec1e681f912120d9401b83550c46199440183ce81bb00142f086f0817f281425688a2808b01143c8880f002902761e68acf0986168a022c005008a1c0c3b6809b846e287a022c0150e0600143c88ac1000d001600a8045000a026c2c6809d01ba1e5c395409d800a026c2ab8726813700143958045002a1ba404d80bf013a037629a80cb955217545528424813b1ba404e8726817f1cac003809d0a6a17542eb8aa50aaa280c1958484813b153414b88f106dd026e00280450136123429a409b800a1cac00a86e9008a026c04e817d0e4e031c50f81cb0a06141c2a183370bb629bc23288e70e5902763748453018a176c1d080788137001439580151016001439580150dd2001c0618a0080f30aec03c40918baa22c42eb4005808a032c002407d87e61754554896680b3075405c8507068211bc474817702e627d42c98276800b00140748045002a024404d806707e6154c3b582a712ea174c03e8058813712343c74091800a00545158005002a0114048809b02ee1d6c04e8789017e11942ed8543124a140c28081cb066e0b7437e80af085a23443c040bf82ee239c3c0842d15b226c204ec1770fce28dc1fa86c10fc6034c04e85db0a8629c42818501039617dc26582dc813b1b041fa8465111a239c29587f1103e073c283409b88a6176c2a183a90eb50246002801507e602440bb87e7017223a4357846f13ea03cc3c0878901c6033450284a30d1a0f9a048c04500df12442eb403f81d20bdc2b2875a800b005401f8005177201ba045caa50baa07942eb406f808a01bc00281d5132a022c1fa8453019217042ed854307f2141419b84030876040c185408b8b0e01d62eb8aa50baa12143cd406f807e0014147801511e200140ea803f008a0054003845300de1dac2e986ed048a03141c3406f800e0fd410b400580de0fcc03a80050aa501d6022806f07e600fc00a84ab00ea1dac15389750ba601f6249816113c901d652b801480df00fc022801507ea12342c3829d11e201bc2a9806f01861462037c3f5007e001c00a40598baa175c2428668807f) (q (ReplayFast.packedGroup 6 0x57c003404180821032029c1cb03aa001c16a40418082014c01e8023002a01c40e68077800e0b62020c053007a005403880410396075400382d68083224c0db80af13ea008c00287a701060102029c01500a629645504053800a00f401187a7015e27d455081d103b2020c0294071807a001402b80150f2203a40ce807107e60324229836880e301c45c3407597aa127445c407182b200143d380830d8202bc41f89f5036e01040ec805380a601c42e485790bc901c630287f10c6e047412940538b9a0b2c50e88b9045202a2020c0050b262ff430287f10c6e094c23b85cd023900f601e80750e0500f600a8027000a015c00a879109661b04599872b1032000c3c48593007a0fcc3d380410a8600341d385da801b2734463800d06a227d41e540419666263201ec4530c7d00ce25583f2802f111419680ed02aa0c6c0388126802b04f400b86ed000a103435c8015000600cc39381d502be1b92019c76d040a2a843b5876d002a005c37681d9006600c60bb846f0172184a00bc0e9000a103400180170e4e00be0ea81f3118e22fc28383b504220d44148801115c5005e00280e900ae1d6c3b5840d0d72005410280ab0b9a0b2c154865117122f5449588cb05fa1cbc29981e70a1e0454126875d0f6e300200ac76b03f61db2003c2eb0e7900160038005002a00c400b804100ee081436f802f02ee28dc02987c300da02bc05883c7007a084c3be80f7052a0c0c16e803b044a072c2838503073a06f42fb406d840a272410980f280a705dc51b86df08de02e447486af137e2a744e487a10dca1e2c03686cb0fb500f610283c704260392017c03d0efa02043ed86df010a2a3c4c582cb11e61b2c128890503d61a3c04380b3005e0c943c580eb00a5021e4e482d113ea16c43a88af913ed020601e877d0102021602f804681030b2c36f807d0f4224140a6806c80fb23cc4c5833b139a00ec0e78247168e1d440724077800e00c400b80050e06010e1768986808300c400b873d008a001200bc007002a1754246841f154a010c02081ad17ce05dc2a18017001e02e451b81810f0a277a029c3d300a5010600285d500820bb40154043800e001400a8077008605dc20f848d0a6a175c23285d50a862a9407186f711ce01f45f3801680fb05dc05c86af0a0227d407980f906860e342af40438086024203bc31d070a112c01580810d4501062a182c8806300c43b68007048500c6018808500ee1d8c00a8005081a11bc01185290dda08ac0bb8afd01f22a5c4ef8a9d109227d400885c5008201f42fd831503ee25ca042c08500ef01dc2064085800a001c393808185e2149c1bb81a5027100c6018876c80fb095c09c406d80da092c049407b856a146a03bc0050fe61a542b581370eb1019e07f81e7084d00c600381ac804f0bb41c54025819a036435b87cc800f10340028015000e00c401383b1004a1c0c033877d052a0cf2033c177146e0b2c1fb4025876207cc3f981d50dbe1c0c404820f0a920a040c28025151e1df2013c005004e00c4024c73d008b0bac59e404385d6010c16085250272063c1974043865a010c19a40318baa150c4048005004e2a942ea8015000e011416980450a6a175415c85430cc21ba43948547006101162ea8543101217542aa85d708ca150c5528045005605dc02486b1140611242408503008e07440ec80b90d5e2a5c54e80f9137e019a024c5d50a860bac5c082c3088a0cb409c82c5013e01dc4b08218808b17542aa8aa50bae121450182eb058611141968043833e04e2013c76d000a009c0ea89950ed6141c0ea8ae500921d72013c007002a010c35c86ed02ee009c29a854d013a0232013c015000e001402186ed02ee01ec0138759052a0c144ab811107e608ac1dc40278aa2150c39382c302ee2a3c03e87630372009c291875d003201140e8839680fb05dc2378a970d5e02e4424845b01f20d0c04a804080f7005400380430dda05dc35c850303a207644ab83f3045611bc54b86af0a5227d407c8a9d00cf17ec020404585961ae44ba85d313ca1194295812f022d009e2db8975004d010e35c86ed03f614d42a685030a8e04d40e884ab07e6242c0624031826a0b2c3ec4027850a2792012c29505fe0cc418b815704c5001e0028015004e001c01280310f42265436f87db069e0b1c3be81f314e6135416587cd07e610bc4ac4031804a1cf40128005000e0bb40138015008614d42a68045079a140c0e5890b0b520a0412081e712061f0c01887cc808b009401387a0808700140128007004e00541a787a10dbe135402380c704d2224a018c42f17c10096002800705da00940188043008e28a40e44043905a0012018c007000a0bb401285d50a860c7400a80310116140c0638b3a804b019c1968193065d001e3b68027000a005400385990a9a00943ae83cd132a140c3938087039616a4140821b0446079c0218903027201143b24007804e00540038205020e1d743b58a1b10120ca43b185430372028a003c005004e005429a80070eba1ae426a803392ae1d8a003c0070e4d009e019854d1012009a019c005004e075455080490fb5009e013873d000a00cc2ea854312c22112033c2e1072204e202ac82d001d00ce01380330a9a118a019c033000a1dac024c32903aa140c2a1831505c204e428b80e680671c9c013c35d000a) (ReplayFast.packedGroup 6 0x26002805709a1001e0008007105a0032003c01b0002003401280090fb6001c125800b07ba025c12f400989122aa4009400787fa000400680250012001c00240098036178c01d803100021b1436f87db001202bc05880b705ba20cc0e5842b138e297c3e6826b03d60364300811901ed0026000824b0d8a001400d803b040a248c3e68009009a062444940258002003401883fd004a00ba018c1a304f1009600d8005000210dc36281b5004a22e43be8893046a048c1dd830708c21b82017c3fd0002003400d80050d8a1e841e1802f015e02c405b82dd0396271c52f829f0f16059c028402f93de05cc4628a9d0822034430381d7176d008e11a8892801b1db42448aa914ea1762005c00d04961604005886903560784118823f04c20aac030401b845e001402b84d10e7a08bc000802e802f0fcc29a80050b86000400b848d0e79005e29a800110a2006c1ae8017004600b4381876d12162a5c11b85431126099c13081c500b6012c1ac40178002211c2f080170eda15dc1c4401b8002214429a801b004600b4017c8830ed900b6000848c804700044288535000a1e443ad84b3054e08dc133803105ba04ec2ed401b908e178400b87a1054a1db200bc2a7002d00660008090802f105c324826d00f60ddc29381a504aa0652003c77d056e0542000c001081a001c002854d10d50006003899500021cf401e801a8003006c0118001000e16640028017003200ba00bc01b004600040038599005a0ff400b822c805b0bac0ff8b8103521eb4411869c8037008c016801b081900b6002802d00460ff402b872b0f02005c0e08497052601a43c4402d800a015c0008b330e55008e01680050006015c003854d006e00cc39686b10e6a1ba404780830a8e0d84399802311961e9c0e881d915ba0a1c06e4033806600f600082eb134a008a01bc00101d2001402b802303960e7a019c0050006015c00386c100510006000876d006e00cc3628762806f001c2a6843f000900ce0bc800680030004016c995000d006e00280070a9a15cc28185a50036168a000c00500ae1db40168001005f0ff400b80070b3208b200bc007000a15342b98503026a16942d1850103a20a641ca83d50ef208ec33b40018e4e1d6c0008759002e1032016c007132a00140018057000e1ae4014c08f0819008e46d800680330bb400c80ed02d9006e28081d90532093a00cc1a905da05b419a844704e60c6a00bc00713b6001200ac08702de1d82004c42b001228fc38e83db032e21a428b85ca80230d54311866315da127a006c1a309161602003c007002a003400786c50fb50036002800700ae134400a822f001a0044082873d0032011c00b841d0f420014519848f05220a0c01d81d50dbe015c028841102ca03d42b087cd028e01cc30d818b09621a44094812b012a0ce428483a28033001c11780110e7a07544e78017001a001c11780110e7a001402b84d1020a1b7c1ee8233018213c43e684a300e5005e003822f00221cf400686df03990046003822f000a015c26880150022011c00b87a1001a0bac1cd82c305661df436f80190b9a0b2c4828c0911721cbc17e845901a2188200bc007045e00141ee810d0b2e02ec21b83b30a6e16042758347032e21941f84011800e001402b84d1002a0bac16182b3001a08bc1cd877d07ea00142e6822f059624143e68a9f0b8e0fac05283dd021a07c4218856b088213aa006c007000a015c268801507fa06a4176800d008e10e40638063021e1fd4082833f0692053a006c005000e08bc02b84d1002a0ff40068105067e1e8419d8bf10e790036002822f058e1df42e6802d045e0b1c3be82cb001a204c3e6400d82120cfc00d822f0f420814161833305da06a421984f509de0f8c260807f04f60cec28381cb01f60b6a003c015000e003c1fa853503aa00143ed800d0e02074c0088177002e001429a8701000601443e583610f3d004629a800f0192114c00180830f960ffc040879e801b001c00280570f1e015400a4007801a001c00a80290022011c017840d002f07540bb8005004611a451b8016805f032c39e40179466202428385510cda207c52f88d303da2ba2008c029002a001c00b8010805b077c449401781d2001402282c305d6005a008c00500ae00340038029002a10340ac800502ee11a400187890d820fcc05780f301f220fc068802d036e167400885fb005e1e043db80370a92172411387a8805f0cdc1ae8523085a0df42fb83c50fc900a600a800d005200cc2068005000600bc374882d0e6500ce00a800d000a015c1f984b3018e00140018789085e26c2014c015001a0fcc0148661000a1c0c001862b0f9900a60028057002a2ccc259400d801a001c02c8030801b00cc00a81bb0066001c00a803d05da103416382d9015e15c442489f5068611bc002852900461e9c014872903aa28cc006403d85da0b0c33086df09aa12da019c00507ea170c3c8800507ea170c0038033007a0164395403d800e00cc1028031817221241a180308067005400283f50b86001c36084d50f0212cc59988190e561e9c5198003001a1e24060825d086a11c42eb402984520aa2003c005002a00f40748071008200cc3e180c900061f340298007010601dc0e9836100521e845b18081807603bc47a4007800a000c3e68507066e101c21682d90f42))) (q (ReplayFast.packedGroup 5 0x15ac2b98066802b003c0008015003a0d4c394401d910621d200ac00109a5004e00780490ed9003e006800f13de1ae44d1801c801f0014003800d11e6232c04183c30d9607ac00780b3059e0052007c1eb000e1e2c30088030f7d0036007800507ea170c000800d0d621ae411b839e801b003c00280070006004c0038005001a11bc465852900020f3446e802312b602f42b9859f0a25003e0128027001e1c0a012c005000e0034479846f0dee14a41fa85c30d820092013c001004e1ae417683be804f001c002800d08de23cc37b8529004b0b341c783c3076d008e19d890b01ae0d92009c005000e000c1fa85c3005100360068007000a173400182cb17aa22e4253814b05f90036006800507ea170c000806f001a00040078013107a17ac3ac401383ba009c427400f80561bb2006c00507ea170c3c8800b801e1c0a004c0010359001e00383f3001208bc005800d0002036c3ed400b801a002c000822f0fb6004c00dc24b00ca008c1bf401380360ff400388f3001a00043be87db04fa0544137875f12e20d2c331803506aa25dc0d0400d80260032008c76d05da030c10f400f8002010c3b6400d8016068c00d82050002003c17a83c90019003e1fe800b034600342a086df0002002c007801108ae1432008c0010022242c0d0400f8002002c032800500360f0c0da88f30a86003c0d08011029208e44fd8264802300040058065000a006c1e181b50346001c2e18011028a02bc3eb80888023033406a80d901420a243e6400f8a8a152c19d803b12ee091c1b585a107a22a64008860102850036002801b07fa23cc00580070002013c2328467137e1b7c3be88b917120b2c547892b03d60502005c00707e600bc102813d004a0024003800107fa02e447981730062002c007822f04960f7454e800d070600cc04b80f10f9900ce48280d9059e09c2006c5bf0b76080c060400b804a0ff405c802f11e6003448785290c722ca4005400d800a00941fe80b9005e11ac239800d0a8a00ca006c47308d60014018835d004a0ff405c802f02e627bc479800c806705cc4f783c3153a1da2018c02507fa02e4017817313de23cc00081a1067600ec4e688d5121627f41b58879039e00c41f689ea806300941fe80b9005e27bc479800108ca11ac01889cd1216073c0f440318f42038457385d8805f0024000813d005e13e407085d9110601e2017c73d027a00040048389004a001c536400b800a05cc4f7800b153a253c2a28a70801b29c40068add0b4616941ea828b007100960048013800204f402182ed035213e42ec833504b60b5a005c00b000900360b380cf001708043f84007800e) (q (ReplayFast.packedGroup 4 0x255c39380030ed6017421781331781003e0008009030e1db2006c5eb01361a8a004c00b07e61bfc00380050012002c3e187030f221db40bb80450e7a020c51b806d015e02c41e3878b04260b9a004c009001a1db4000805e801b1f0c005c007001e11bc00283f50b86002c360800d002e000c3c4801111d205dc05c87810dca131a008c00507ea170c005800700061e240068017001e11bc47985290002161c3c882a70d8212cc53186090bb6199c009878106a2231c0084013800a0fd42e1800b000e003c3ad846f0aee29644ad401184ba030421a8470801f000400283f50b86002c003800d002e081401f806b0965002e00786df0015003e00083f5001a0492005c3f5001a001c00b800f0b0e001400187cd001623a40bb80b911fe1b943d080f910920f1412e80c10e61003e1fa800d001e00b42c3400f800e0fd40068017000a000c3e6800f00221df413e807d00ea1e82008c00d0002006c3ed400f80020044381400d801e0034002800707ea170c00080130d821e44001806f152e1e0404780ac8027003c00680010026007c01082e90d7a27bc35c80b90039004e0068005000e004c237817701721bdc48787e708a2001c00288cb15ba1792009c013000200540118883001e0062011c005000e2854007800d0e4e000c4958b890eca) (ReplayFast.packedGroup 1 0x2015c002400180160fcc00480030eb6031c000836c800700240078003081a20b40028957036a1daa001c001001e00240038005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292802 : (runProg 6 (evenMask 217) (s2292802,get4 s2292802 0) p2292802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h31 h33 h44 h50 h52 h58 h59 h60 h62 h64 h66 h73 h94 h113 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2292802 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z968 u91 91),(R (R Z2164 u105 105) u122 122),Z3322⟩,⟨Z334,Z1182,Z2361,Z3706⟩,⟨Z588,Z1487,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3956⟩,⟨Z776,(R u37 Z1876 37),Z2829,Z4067⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1021,(R Z2218 u105 105),Z3388⟩,⟨(R u71 Z369 71),Z1202,Z2380,Z3825⟩,⟨Z635,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2683,(R Z3978 u62 62)⟩,⟨Z799,(R u37 Z1915 37),Z2875,(R Z4112 u62 62)⟩⟩,⟨⟨Z164,(R Z1075 u69 69),(R Z2272 u124 124),Z3496⟩,⟨(R Z465 u26 26),Z1225,Z2415,Z3909⟩,⟨(R Z702 u94 94),(R u50 Z1729 50),(R u113 (R u101 Z2745 101) 113),(R Z3999 u26 26)⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57),Z4136⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1124 u94 94),(R u101 Z2317 101),Z3639⟩,⟨Z515,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2463,(R Z3936 u62 62)⟩,⟨(R u71 Z749 71),Z1822,Z2799,(R Z4024 u26 26)⟩,⟨Z895,Z2056,Z3225,Z895⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z973,(R (R Z2168 u105 105) u122 122),Z3327⟩,⟨(R u7 Z339 7),Z1187,Z2367,Z3746⟩,⟨Z595,Z1581,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3961⟩,⟨Z780,(R u101 Z1891 101),Z2834,Z4071⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1028,(R (R Z2222 u105 105) u123 123),Z3417⟩,⟨(R u1 Z398 1),Z1209,Z2386,Z3895⟩,⟨Z663,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2699 u114 114) u124 124),Z3983⟩,⟨Z803,(R u101 Z1936 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4117⟩⟩,⟨⟨Z187,Z1088,Z2276,Z3521⟩,⟨Z485,Z1231,Z2430,Z3920⟩,⟨(R u7 Z714 7),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u50 Z2760 50),Z4007⟩,⟨(R u113 (R u65 Z856 65) 113),Z2025,(R u57 Z3116 57),Z4142⟩⟩,⟨⟨(R u7 Z314 7),Z1129,Z2333,Z3661⟩,⟨Z546,(R (R (R (R u27 Z1367 27) u31 31) u59 59) u155 155),Z2479,Z3940⟩,⟨Z761,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2805 u114 114),(R Z4029 u26 26)⟩,⟨Z918,(R u57 Z2067 57),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z918⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z994 u28 28) u52 52) u148 148),Z2188,Z3353⟩,⟨(R u7 Z343 7),Z1194,Z2371,Z3756⟩,⟨Z599,Z1589,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3968⟩,⟨Z788,(R u101 Z1901 101),Z2847,(R Z4077 u62 62)⟩⟩,⟨⟨Z156,Z1050,Z2254,Z3430⟩,⟨Z441,Z1215,Z2394,Z3899⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1656 u94 94) u128 128),(R u37 Z2714 37),Z3989⟩,⟨Z807,(R u101 Z1940 101),Z2895,Z4124⟩⟩,⟨⟨Z261,(R (R Z1100 u30 30) u150 150),(R u37 Z2285 37),Z3547⟩,⟨(R u27 Z496 27),(R u57 Z1253 57),Z2439,Z3924⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1787 u33 33),(R u50 Z2772 50),Z4012⟩,⟨(R u50 Z871 50),Z2030,(R u57 Z3124 57),Z4149⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1148 7),Z2344,Z3668⟩,⟨Z557,Z1437,(R Z2485 u128 128),Z3945⟩,⟨Z768,Z1864,Z2810,Z4050⟩,⟨Z924,(R u57 Z2080 57),(R (R (R Z3259 u123 123) u125 125) u128 128),Z924⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1017,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3382⟩,⟨(R u71 Z362 71),Z1198,Z2375,Z3820⟩,⟨Z618,(R Z1604 u91 91),(R u113 Z2632 113),Z3972⟩,⟨Z795,(R u37 Z1908 37),Z2859,Z4105⟩⟩,⟨⟨Z160,Z1058,Z2262,Z3469⟩,⟨Z453,Z1221,Z2408,(R Z3903 u26 26)⟩,⟨Z687,(R u50 Z1724 50),(R u113 (R u101 Z2732 101) 113),Z3994⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1973 7) 37),Z2908,Z4131⟩⟩,⟨⟨(R Z270 u5 5),Z1112,(R u37 Z2294 37),Z3613⟩,⟨(R u27 Z503 27),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z2457 u44 44) u176 176),Z3930⟩,⟨(R u71 Z742 71),(R Z1814 u97 97),Z2788,(R Z4018 u26 26)⟩,⟨(R u50 Z883 50),Z2035,(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z4160 u62 62)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1171 71),(R Z2354 u62 62),Z3691⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1447,(R u121 (R u113 Z2529 113) 121),Z3951⟩,⟨Z772,Z1868,Z2817,Z4060⟩,⟨(R u27 Z935 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318,(R u27 Z935 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z969 u91 91),(R Z2165 u105 105),Z3323⟩,⟨(R u7 Z335 7),Z1183,Z2362,Z3742⟩,⟨Z591,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R Z3958 u62 62)⟩,⟨Z777,(R u37 Z1885 37),Z2830,Z4068⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1022,(R (R Z2219 u105 105) u123 123),Z3390⟩,⟨(R u71 Z370 71),Z1203,Z2382,Z3854⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2692,Z3979⟩,⟨Z800,(R Z1931 u166 166),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4114⟩⟩,⟨⟨Z184,Z1076,(R Z2273 u124 124),Z3500⟩,⟨Z478,Z1226,Z2418,Z3910⟩,⟨(R Z703 u94 94),(R u50 Z1732 50),Z2753,Z4001⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57),(R Z4138 u62 62)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1126 u94 94),(R (R Z2325 u105 105) u125 125),Z3644⟩,⟨Z526,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2465,Z3937⟩,⟨(R u71 Z751 71),Z1831,(R Z2801 u114 114),(R Z4025 u26 26)⟩,⟨Z901,Z2057,(R (R (R Z3232 u59 59) u64 64) u191 191),Z901⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z976,(R Z2169 u122 122),Z3328⟩,⟨(R u7 Z340 7),Z1189,Z2368,Z3752⟩,⟨Z596,Z1582,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z3962 u26 26)⟩,⟨Z782,(R u101 Z1892 101),Z2837,Z4072⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1032,Z2250,Z3424⟩,⟨(R u1 Z402 1),Z1210,Z2388,Z3896⟩,⟨Z665,Z1637,Z2700,Z3984⟩,⟨Z804,(R u101 Z1937 101),Z2886,Z4118⟩⟩,⟨⟨(R Z189 u66 66),Z1089,(R u37 Z2278 37),Z3524⟩,⟨(R (R Z488 u66 66) u73 73),(R u57 (R u27 Z1248 27) 57),Z2432,Z3921⟩,⟨(R u7 Z716 7),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u50 Z2765 50),Z4008⟩,⟨Z864,Z2026,(R u57 Z3117 57),Z4143⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1135 7),Z2336,Z3663⟩,⟨Z547,Z1431,(R Z2482 u128 128),Z3941⟩,⟨Z762,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2806,(R Z4030 u26 26)⟩,⟨(R u27 Z919 27),(R u57 Z2070 57),(R (R (R Z3237 u31 31) u59 59) u191 191),(R u27 Z919 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3359⟩,⟨(R u7 Z344 7),Z1195,Z2372,Z3757⟩,⟨Z600,Z1594,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3969⟩,⟨Z790,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2850,Z4078⟩⟩,⟨⟨Z157,Z1051,Z2256,Z3443⟩,⟨Z444,Z1217,Z2395,Z3900⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1657 u128 128),(R u37 Z2716 37),Z3990⟩,⟨Z808,(R u101 Z1941 101),Z2901,Z4125⟩⟩,⟨⟨Z264,(R (R Z1102 u30 30) u150 150),(R u37 Z2287 37),Z3548⟩,⟨Z497,(R u57 Z1254 57),Z2444,Z3925⟩,⟨(R u71 Z733 71),(R Z1788 u33 33),(R Z2777 u62 62),Z4013⟩,⟨Z876,Z2031,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4151 u62 62)⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1163 71),Z2347,Z3670⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1442 u91 91) u124 124),(R Z2486 u128 128),Z3948⟩,⟨Z769,Z1865,Z2811,Z4055⟩,⟨(R u27 Z926 27),(R Z2086 u33 33),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u27 Z926 27)⟩⟩⟩,⟨⟨⟨Z88,Z1018,Z2203,Z3384⟩,⟨(R u71 Z363 71),Z1199,Z2376,Z3821⟩,⟨(R Z621 u5 5),(R Z1605 u91 91),(R Z2645 u123 123),Z3973⟩,⟨Z796,(R u37 Z1910 37),Z2862,Z4107⟩⟩,⟨⟨Z161,Z1060,Z2264,Z3470⟩,⟨Z455,Z1222,Z2409,(R Z3904 u26 26)⟩,⟨Z696,(R u50 Z1726 50),(R u101 Z2736 101),Z3995⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1974 7) 37),(R Z2909 u128 128),Z4132⟩⟩,⟨⟨Z287,Z1115,(R Z2299 u173 173),Z3632⟩,⟨(R u27 Z505 27),(R (R Z1338 u89 89) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3931⟩,⟨(R u71 Z745 71),(R Z1817 u97 97),Z2793,(R Z4019 u26 26)⟩,⟨(R Z885 u26 26),Z2051,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4163 u62 62)⟩⟩,⟨⟨(R u71 Z331 71),(R u71 Z1172 71),Z2356,Z3696⟩,⟨Z574,(R (R (R Z1469 u30 30) u31 31) u157 157),(R u121 (R u113 Z2532 113) 121),Z3952⟩,⟨Z773,Z1869,Z2819,Z4061⟩,⟨Z940,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3319,Z940⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z970,(R (R Z2166 u105 105) u122 122),Z3324⟩,⟨(R u7 Z336 7),Z1184,Z2365,Z3743⟩,⟨Z593,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3959⟩,⟨Z778,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2832,Z4069⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1023,(R (R Z2220 u105 105) u123 123),Z3413⟩,⟨Z386,Z1205,Z2383,Z3866⟩,⟨(R (R Z651 u69 69) u73 73),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R Z2694 u114 114) u124 124),Z3980⟩,⟨Z801,(R u101 Z1933 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4115⟩⟩,⟨⟨Z185,Z1077,(R Z2274 u124 124),Z3501⟩,⟨Z479,Z1227,Z2420,Z3916⟩,⟨(R Z704 u94 94),(R Z1734 u33 33),(R u50 Z2754 50),Z4002⟩,⟨(R u65 Z849 65),Z2011,(R u57 Z2928 57),Z4139⟩⟩,⟨⟨(R u7 Z304 7),(R Z1127 u94 94),Z2329,Z3645⟩,⟨(R (R Z540 u73 73) u91 91),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2472,Z3938⟩,⟨Z758,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2802 u114 114),(R Z4026 u26 26)⟩,⟨(R (R Z913 u66 66) u114 114),Z2059,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),(R (R Z913 u66 66) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z982,Z2170,Z3351⟩,⟨(R u7 Z341 7),Z1191,Z2369,Z3753⟩,⟨Z597,Z1583,Z2594,Z3964⟩,⟨Z785,(R u101 Z1895 101),Z2839,Z4074⟩⟩,⟨⟨Z141,(R Z1046 u5 5),Z2251,Z3425⟩,⟨(R Z410 u137 137),Z1212,Z2389,Z3897⟩,⟨(R (R Z673 u30 30) u142 142),(R (R Z1654 u94 94) u128 128),(R u37 Z2703 37),Z3987⟩,⟨Z805,(R u101 Z1938 101),Z2888,Z4119⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1097 u30 30) u150 150),(R u37 Z2281 37),Z3545⟩,⟨Z493,(R u57 (R u27 Z1250 27) 57),Z2434,Z3922⟩,⟨(R u7 Z720 7),Z1765,(R u50 Z2766 50),Z4009⟩,⟨Z865,Z2028,(R u57 Z3118 57),(R Z4145 u62 62)⟩⟩,⟨⟨(R u71 Z319 71),(R u7 Z1139 7),Z2340,Z3665⟩,⟨Z548,Z1432,Z2483,(R Z3942 u26 26)⟩,⟨Z764,Z1849,Z2807,(R (R Z4032 u26 26) u62 62)⟩,⟨Z921,(R u57 Z2074 57),Z3257,Z921⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3372⟩,⟨(R Z360 u136 136),Z1196,Z2373,Z3816⟩,⟨Z605,Z1595,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3970⟩,⟨Z791,(R u37 Z1906 37),Z2855,Z4103⟩⟩,⟨⟨Z158,Z1054,Z2258,Z3445⟩,⟨Z447,Z1219,Z2401,Z3901⟩,⟨Z682,(R (R Z1658 u94 94) u128 128),(R (R Z2722 u49 49) u181 181),Z3991⟩,⟨Z810,(R u37 (R u7 Z1962 7) 37),(R Z2906 u128 128),(R Z4128 u62 62)⟩⟩,⟨⟨Z267,Z1106,(R u37 Z2290 37),Z3550⟩,⟨(R u27 Z499 27),(R (R Z1335 u89 89) u94 94),Z2450,Z3926⟩,⟨(R u71 Z739 71),(R Z1791 u33 33),Z2781,(R Z4015 u62 62)⟩,⟨(R u50 Z877 50),Z2033,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4152⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1165 71),Z2351,Z3689⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1444 u91 91) u124 124),(R Z2487 u128 128),Z3949⟩,⟨Z770,Z1866,Z2813,Z4056⟩,⟨(R u27 Z928 27),Z2117,(R (R Z3262 u123 123) u128 128),(R u27 Z928 27)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1019,Z2214,Z3385⟩,⟨(R u71 Z364 71),Z1200,Z2377,Z3823⟩,⟨(R Z623 u5 5),Z1606,Z2679,Z3975⟩,⟨Z797,(R u37 Z1911 37),Z2863,Z4109⟩⟩,⟨⟨Z162,Z1064,Z2267,Z3472⟩,⟨Z458,Z1223,Z2411,Z3907⟩,⟨(R Z699 u94 94),Z1727,(R u113 (R u101 Z2738 101) 113),(R Z3997 u62 62)⟩,⟨(R (R Z833 u49 49) u145 145),(R u101 (R u71 Z1988 71) 101),(R Z2910 u128 128),Z4133⟩⟩,⟨⟨Z288,Z1121,(R u101 Z2304 101),Z3633⟩,⟨(R u27 Z509 27),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3932⟩,⟨(R u71 Z746 71),Z1818,Z2794,(R Z4022 u26 26)⟩,⟨Z891,Z2054,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4164⟩⟩,⟨⟨(R u71 Z332 71),(R u71 Z1174 71),Z2358,Z3701⟩,⟨Z582,(R (R (R Z1470 u30 30) u31 31) u157 157),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3953⟩,⟨Z774,Z1870,Z2821,(R Z4063 u62 62)⟩,⟨Z944,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3320,Z944⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z971,(R (R Z2167 u105 105) u122 122),Z3325⟩,⟨(R u7 Z338 7),Z1186,Z2366,Z3745⟩,⟨Z594,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3960⟩,⟨Z779,(R u101 Z1889 101),Z2833,Z4070⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1027,(R Z2221 u123 123),Z3415⟩,⟨(R u1 Z389 1),Z1206,Z2385,Z3868⟩,⟨Z652,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R Z2697 u114 114) u124 124),(R Z3981 u26 26)⟩,⟨Z802,(R u101 Z1934 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4116⟩⟩,⟨⟨Z186,Z1082,(R Z2275 u124 124),Z3505⟩,⟨Z482,Z1228,Z2427,Z3919⟩,⟨(R u7 Z710 7),Z1749,Z2757,Z4005⟩,⟨(R u113 (R u65 Z853 65) 113),Z2022,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4140⟩⟩,⟨⟨(R u7 Z305 7),(R Z1128 u94 94),Z2330,Z3651⟩,⟨(R (R Z545 u73 73) u91 91),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2474,Z3939⟩,⟨Z759,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2804 u114 114),(R Z4027 u26 26)⟩,⟨Z917,Z2061,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),Z917⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z992 u28 28) u52 52) u148 148),Z2183,Z3352⟩,⟨(R u7 Z342 7),Z1193,Z2370,Z3754⟩,⟨Z598,Z1588,Z2613,Z3965⟩,⟨Z787,(R u101 Z1896 101),Z2841,Z4075⟩⟩,⟨⟨Z155,(R Z1049 u5 5),Z2253,Z3427⟩,⟨Z440,Z1213,Z2392,Z3898⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1655 u94 94) u128 128),(R u37 Z2710 37),Z3988⟩,⟨Z806,(R u101 Z1939 101),Z2889,Z4122⟩⟩,⟨⟨Z247,(R (R Z1098 u30 30) u150 150),(R u37 Z2284 37),Z3546⟩,⟨Z494,(R u57 (R u27 Z1251 27) 57),Z2435,Z3923⟩,⟨(R u7 Z723 7),Z1773,Z2769,Z4010⟩,⟨(R u50 Z868 50),Z2029,(R u57 Z3123 57),Z4148⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1145 7),Z2342,Z3666⟩,⟨Z551,Z1434,(R Z2484 u128 128),Z3944⟩,⟨Z765,Z1852,Z2808,(R Z4033 u26 26)⟩,⟨(R u27 Z922 27),(R u57 Z2076 57),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u27 Z922 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1008,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3375⟩,⟨(R u71 Z361 71),Z1197,Z2374,Z3818⟩,⟨Z609,(R Z1600 u91 91),(R u113 Z2621 113),Z3971⟩,⟨Z794,(R u37 Z1907 37),Z2856,Z4104⟩⟩,⟨⟨Z159,Z1056,Z2260,Z3446⟩,⟨Z451,Z1220,Z2404,Z3902⟩,⟨Z685,Z1712,(R u101 Z2729 101),Z3992⟩,⟨Z811,(R u37 (R u7 Z1971 7) 37),(R Z2907 u128 128),(R Z4129 u62 62)⟩⟩,⟨⟨(R Z269 u5 5),Z1109,(R u37 Z2291 37),Z3551⟩,⟨Z500,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3929⟩,⟨(R u71 Z740 71),Z1799,Z2783,Z4016⟩,⟨(R u50 Z880 50),Z2034,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4158⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z1169 71),(R Z2353 u62 62),Z3690⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1445 u91 91) u124 124),(R u121 (R u113 Z2525 113) 121),Z3950⟩,⟨Z771,Z1867,Z2815,Z4058⟩,⟨(R u27 Z932 27),Z2126,Z3317,(R u27 Z932 27)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1020,(R (R Z2217 u105 105) u123 123),Z3386⟩,⟨(R u71 Z365 71),Z1201,Z2379,Z3824⟩,⟨Z628,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),Z2680,Z3976⟩,⟨Z798,(R u37 Z1913 37),Z2869,Z4110⟩⟩,⟨⟨Z163,(R Z1072 u69 69),(R Z2270 u124 124),Z3495⟩,⟨(R Z461 u26 26),Z1224,Z2414,Z3908⟩,⟨(R Z701 u94 94),(R u50 Z1728 50),(R u101 Z2742 101),Z3998⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1997 71) 101),(R Z2911 u128 128),Z4135⟩⟩,⟨⟨Z293,(R Z1123 u94 94),(R u101 Z2311 101),Z3635⟩,⟨(R u27 Z512 27),(R u27 Z1355 27),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3935 u62 62)⟩,⟨(R u71 Z748 71),Z1819,Z2795,(R Z4023 u26 26)⟩,⟨Z892,Z2055,Z3211,(R Z4167 u62 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1175 71),Z2359,Z3703⟩,⟨Z587,(R (R Z1473 u31 31) u157 157),(R u50 Z2560 50),Z3955⟩,⟨Z775,(R u37 Z1875 37),Z2824,Z4064⟩,⟨Z947,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3321,Z947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292802 ok2292802)
