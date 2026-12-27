import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2368752 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13422420040) (lf 286725) (lf 286725)) (lf 127555161342116) (lf 123709085556937) (lf 811091)) (node (lf 1695903) (lf 3959873587) (lf 123709622493337) (lf 9445881518900173848766)) (node (lf 118209782161559) (lf 140200686117051) (lf 140202699612375) (lf 3211631)) (node (lf 35736342749209) (lf 57729796874311) (lf 15638257893) (lf 117659287601196))) (node (node (node (lf 1409392645) (lf 15302516836) (lf 1409392645) (lf 1409392645)) (lf 1053944579064430763) (lf 14430134419) (lf 17114783959)) (node (lf 14027202705) (lf 34088551858214) (lf 14967070931) (lf 3293443)) (node (lf 88520954929289) (lf 4362584112) (lf 8302034753247350751392) (lf 12886007872)) (node (lf 123705863905425) (lf 8560262142083443753096) (lf 1941613) (lf 125356540198966))) (node (node (node (lf 1122439) (lf 138552827412566) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 121510599237829) (lf 16980599019)) (node (lf 1677893651) (lf 549473243359428634) (lf 68725987057741) (lf 3195163)) (node (lf 102815008776339) (lf 1728707) (lf 57731139264549) (lf 15301927012)) (node (lf 12013854883) (lf 5436448837) (lf 130307900350637) (lf 139650460008506))) (node (node (lf 13490135177) (lf 35737416605713) (lf 51682885550102) (lf 17249050845)) (node (lf 1237015) (lf 69823350956091) (lf 1135030266232520916) (lf 3178821)) (node (lf 6375596055) (lf 125907571875973) (lf 1062975421309026468) (lf 116558433779736)) (node (lf 1368103) (lf 647239) (lf 140203773452463) (lf 1597519)))) (node (node (node (node (lf 1106053) (lf 123158724870216) (lf 1106053) (lf 1106053)) (lf 127555161325704) (lf 941365585509941392) (lf 2056439)) (node (lf 2214731785) (lf 12282388627) (lf 1008925627905540248) (lf 141304358772929)) (node (lf 7895918115861830975622) (lf 140200686117039) (lf 9371950412022486253726) (lf 3252619)) (node (lf 6509830169) (lf 468414498119122952) (lf 7449960547) (lf 138550008840236))) (node (node (node (lf 11074084997) (lf 16913129596) (lf 11074084997) (lf 11074084997)) (lf 26941055082509) (lf 46734814781461) (lf 16577650871)) (node (lf 1812111379) (lf 105015642841255) (lf 16846119067) (lf 3211529)) (node (lf 119307817394325) (lf 12953575601) (lf 9445746396616225063072) (lf 1597575)) (node (lf 1008911880453079184) (lf 876635) (lf 68726792478821) (lf 105565599039546))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 990910679573217476) (lf 17114816731)) (node (lf 5704425491) (lf 9224227823600260169882) (lf 6241820749) (lf 3195173)) (node (lf 119859250970779) (lf 55531042054213) (lf 59930162274341) (lf 16912539772)) (node (lf 3020202019) (lf 7315497029) (lf 130307497500845) (lf 12885549120))) (node (node (lf 112161729912964) (lf 11215908654132681342992) (lf 8191327264458147414166) (lf 69827243532351)) (node (lf 47830836387863) (lf 69823350956079) (lf 53332690034775) (lf 3227975)) (node (lf 12819112095) (lf 125908377182341) (lf 9076870068535266394310) (lf 15436283928)) (node (lf 15503515811) (lf 1695943) (lf 7449976881) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 139651399532616) (lf 1204359) (lf 1204359)) (lf 10994736874783114616866) (lf 5704933395) (lf 2056419)) (node (lf 5436088337) (lf 3422855189) (lf 8255152219) (lf 141304291655872)) (node (lf 144128933447761928) (lf 140200551866543) (lf 53332622835744) (lf 10201653272)) (node (lf 35736342700049) (lf 119310502125765) (lf 4501501009324950700074) (lf 12214362166))) (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 46734747664404) (lf 8389615707)) (node (lf 12013707411) (lf 1107989974220161190) (lf 68725987057755) (lf 3162383)) (node (lf 972861642219094152) (lf 1153027620231053472) (lf 15504023779) (lf 1695879)) (node (lf 3422855203) (lf 1794253) (lf 7315693613) (lf 12482895930))) (node (node (node (lf 9740205138888510980100) (lf 139653278580836) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452267) (lf 990910679573102740) (lf 2072701)) (node (lf 5704458261) (lf 16980123821) (lf 139103322218715) (lf 3309863)) (node (lf 50579682574356) (lf 97926090784102505085681668) (lf 486445941139210276) (lf 100065759117336)) (node (lf 6778298373) (lf 15906513101) (lf 1135037413930401964) (lf 123158187999296))) (node (node (lf 647215) (lf 11879686289) (lf 9076798001593970114710) (lf 69826371108926)) (node (lf 84022336846697872777953286) (lf 69823216705591) (lf 69825498701855) (lf 3195211)) (node (lf 14966579355) (lf 1630279) (lf 9076870068535266164902) (lf 102266124582956)) (node (lf 127005875298467) (lf 53331750395977) (lf 60480388137040) (lf 15301640259)))) (node (node (node (node (lf 873787397950718084) (lf 14362992726) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 14430150867) (lf 1859763)) (node (lf 11879456905) (lf 3355738132) (lf 14967087323) (lf 3195139)) (node (lf 17593863929864) (lf 9371810785588751483038) (lf 141302345490593) (lf 12214919222)) (node (lf 106113677910169) (lf 7969930299079227113608) (lf 16846282987) (lf 13893025846))) (node (node (node (lf 73735) (lf 139652204838996) (lf 73735) (lf 73735)) (lf 3288719399) (lf 119311307530389) (lf 8523833403)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 8389369947) (lf 3293455)) (node (lf 3959676955) (lf 680003) (lf 15504007331) (lf 14362402902)) (node (lf 6644129827) (lf 1794243) (lf 68726792429645) (lf 123157785346106))) (node (node (lf 13490004101) (lf 1450033) (lf 52232641372183) (lf 8389492828)) (node (lf 117108257235091) (lf 1564735) (lf 139103322218701) (lf 3326251)) (node (lf 4228128799) (lf 125907840344261) (lf 130307766132901) (lf 13087473688)) (node (lf 11611185285) (lf 15906611405) (lf 69826438324271) (lf 139650862661696))) (node (node (lf 1433745) (lf 450611) (lf 123709622509769) (lf 9445881521099734106334)) (node (lf 100615582834835) (lf 69823216672799) (lf 123710025195735) (lf 3277139)) (node (lf 8191210140627843104918) (lf 7896134315035445444742) (lf 7047258185) (lf 109962706092076)) (node (lf 11879637129) (lf 53331750363153) (lf 59380607877168) (lf 16912449603))))) (node (node (node (node (node (lf 548869) (lf 13893173320) (lf 548869) (lf 548869)) (lf 1044931881714614408) (lf 123709085556881) (lf 811059)) (node (lf 1695919) (lf 3959840803) (lf 119311307448473) (lf 9408965512754617893054)) (node (lf 118209782145171) (lf 106115691372719) (lf 140202699612319) (lf 3244399)) (node (lf 53328528793625) (lf 57729796874309) (lf 15638257865) (lf 123156845821996))) (node (node (node (lf 2483200005) (lf 1884239) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 14698569875) (lf 17114783927)) (node (lf 7674638256168252833928) (lf 34088551858198) (lf 16846151899) (lf 3326211)) (node (lf 119307817394327) (lf 4362584096) (lf 9445746397716005191840) (lf 548871)) (node (lf 123708011454617) (lf 647245) (lf 7315742821) (lf 15436529718))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 121510599237781) (lf 16980599003)) (node (lf 46730922074131) (lf 549471593488007194) (lf 6510321741) (lf 3244315)) (node (lf 120409073868947) (lf 1859779) (lf 59930162520133) (lf 1884167)) (node (lf 15235080355) (lf 6241787981) (lf 139104127639725) (lf 12885450816))) (node (node (lf 7379382255801213173892) (lf 4362477613) (lf 119311441748167) (lf 16980484317)) (node (lf 30238247673875) (lf 35738356211759) (lf 1135030266232520908) (lf 3195205)) (node (lf 6375858207) (lf 125908377247941) (lf 1062977070777794724) (lf 117657945423896)) (node (lf 1324083581831888902) (lf 778319) (lf 1076488969238724782) (lf 1695939)))) (node (node (node (node (lf 1204357) (lf 125357748158536) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 1728595) (lf 2023651)) (node (lf 3288473609) (lf 12550824099) (lf 1794139) (lf 141304224555201)) (node (lf 7896026205551489900678) (lf 140200686117023) (lf 1843297) (lf 3187075)) (node (lf 4362346513) (lf 468418346611163144) (lf 8255299691) (lf 139649520484396))) (node (node (node (lf 13221568645) (lf 17046683727) (lf 13221568645) (lf 13221568645)) (lf 130304007577771) (lf 51132995510293) (lf 2056315)) (node (lf 5570207763) (lf 105015642841239) (lf 9224371956933029675162) (lf 3227913)) (node (lf 720660063086346376) (lf 12953575585) (lf 1859683) (lf 13422878792)) (node (lf 1335331) (lf 12175328519692063703106) (lf 68726792478765) (lf 12482797626))) (node (node (node (lf 40133852209157) (lf 139653010145376) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 990910679573217428) (lf 17114816699)) (node (lf 204821) (lf 12953542829) (lf 8389369941) (lf 3227941)) (node (lf 2214813717) (lf 55530236715013) (lf 486445941139456068) (lf 17046683655)) (node (lf 6778298403) (lf 7315628109) (lf 139104127393965) (lf 13893107776))) (node (node (lf 385041) (lf 11879702701) (lf 9076798002144061571222) (lf 69827176546398)) (node (lf 47832447000599) (lf 69823350956063) (lf 69825498701915) (lf 3293511)) (node (lf 14966595743) (lf 7822338331541218279556) (lf 9076870068535266394278) (lf 138548666662936)) (node (lf 12282355879) (lf 1827023) (lf 7449944145) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 14227767375) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 6107619411) (lf 2056403)) (node (lf 5436219409) (lf 409636) (lf 6241869851) (lf 141304157438144)) (node (lf 17593863946260) (lf 140200551866527) (lf 53332488618016) (lf 11543085063)) (node (lf 53328528744465) (lf 110514274869385) (lf 16040960235) (lf 13087719478))) (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (lf 8707655931444491223180) (lf 50583239688212) (lf 8389615675)) (node (lf 14161191059) (lf 1107989974220161174) (lf 6510321755) (lf 3211535)) (node (lf 972865490711134344) (lf 1597507) (lf 15772459235) (lf 14227767303)) (node (lf 6644080675) (lf 1925325) (lf 8389501005) (lf 13893058618))) (node (node (node (lf 9731907717) (lf 16913318012) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 1761367) (lf 68727664902236)) (node (lf 172037) (lf 12886425772) (lf 139103053766869) (lf 3326247)) (node (lf 50579682574348) (lf 97926681079912863791333380) (lf 130307497681093) (lf 102264782405656)) (node (lf 10773348923200854310916) (lf 14832738501) (lf 1957999) (lf 125357211287616))) (node (node (lf 9961593105864873607174) (lf 12953460881) (lf 123709622509781) (lf 141304358985967)) (node (lf 84023517438318590189256710) (lf 69823216705583) (lf 69825364451415) (lf 3244363)) (node (lf 12819095703) (lf 12027628456416746422278) (lf 9076870067985174806694) (lf 105564659515436)) (node (lf 127005875364007) (lf 5436448841) (lf 60480388137008) (lf 15302418532)))) (node (node (node (node (lf 1089541) (lf 15033172047) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 14698586323) (lf 1728691)) (node (lf 14026940553) (lf 294932) (lf 14832853203) (lf 3227907)) (node (lf 88520954929301) (lf 9371806279240076607646) (lf 123709890961617) (lf 12482723847)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 16040943787) (lf 116560447045686))) (node (node (node (lf 188423) (lf 123159664394326) (lf 188423) (lf 188423)) (lf 4228259887) (lf 121510330785989) (lf 8255266875)) (node (lf 12013756563) (lf 279255615845777434) (lf 53332555767885) (lf 3326223)) (node (lf 3959644179) (lf 811075) (lf 15772442787) (lf 15033171975)) (node (lf 11208532131) (lf 1925315) (lf 68726792429613) (lf 125356808634426))) (node (node (lf 10268844169) (lf 35737416622125) (lf 51682885648454) (lf 17249050875)) (node (lf 117108257235077) (lf 35738356244535) (lf 139103053717709) (lf 3178801)) (node (lf 6375612447) (lf 112713432342661) (lf 1062977070778040516) (lf 109961363914776)) (node (lf 15369347237) (lf 15906480269) (lf 13503584176538449985582) (lf 13422362691))) (node (node (lf 1302663) (lf 483379) (lf 123709622509721) (lf 9445881521099734106302)) (node (lf 118207768879251) (lf 96111964126363120197550110) (lf 140202833862875) (lf 3162463)) (node (lf 1318945) (lf 8486430125394151096454) (lf 7047258185) (lf 11543371820)) (node (lf 15637815463) (lf 5436416017) (lf 1007715) (lf 16913031292))))) (node (node (node (node (node (lf 548899) (lf 116561655005256) (lf 548899) (lf 548899)) (lf 127554490237064) (lf 123709085524113) (lf 679987)) (node (lf 927837191354318982) (lf 12550856883) (lf 123709622395033) (lf 141304359002337)) (node (lf 118209782210711) (lf 106115691372703) (lf 8265145767599913156766) (lf 3285391)) (node (lf 53330676293663) (lf 44535120437257) (lf 15638241481) (lf 125355869110316))) (node (node (node (lf 4630814725) (lf 1884367) (lf 4630814725) (lf 4630814725)) (lf 26941055131685) (lf 8043744303020015894674) (lf 16577781975)) (node (lf 1204243) (lf 30239925518358) (lf 14967070875) (lf 3350935)) (node (lf 119307280507017) (lf 35738289045536) (lf 9445746397716005126304) (lf 1597447)) (node (lf 123708011454609) (lf 745551) (lf 8389501035) (lf 138550679928886))) (node (node (node (lf 1368199) (lf 125359358771296) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 119311307415701) (lf 16980598971)) (node (lf 172051) (lf 12819325107) (lf 8389402717) (lf 3277083)) (node (lf 102265185853586) (lf 1613893) (lf 59930162520101) (lf 1884295)) (node (lf 8338730055520019054755) (lf 5436448781) (lf 139104127590605) (lf 13087801408))) (node (node (lf 9887797121270329483268) (lf 3288702993) (lf 118211661586583) (lf 1153060609606910172)) (node (lf 47830433718291) (lf 35738356211743) (lf 1135030266232471756) (lf 3342661)) (node (lf 10805829787) (lf 117111747289221) (lf 131407277777095) (lf 123155503644696)) (node (lf 11745419427) (lf 909391) (lf 1144045712696787118) (lf 14227767363)))) (node (node (node (node (lf 1335429) (lf 15436677192) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 5839167571) (lf 2023635)) (node (lf 5435957257) (lf 12550824083) (lf 6376104027) (lf 141304291885280)) (node (lf 7896026205551422750854) (lf 105015911309487) (lf 53332622934096) (lf 3219847)) (node (lf 6509830161) (lf 468418346611146760) (lf 7449960491) (lf 102266795671606))) (node (node (node (lf 11074117765) (lf 17047347326) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 50583239802948) (lf 8523849851)) (node (lf 10134659219) (lf 135802505322647) (lf 1810525) (lf 3178765)) (node (lf 7969714099905612644488) (lf 17248559295) (lf 7181475939) (lf 1695751)) (node (lf 2617548835) (lf 1695949) (lf 8389501029) (lf 13087752250))) (node (node (node (lf 40133852274697) (lf 15436906596) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 972894631594852500) (lf 16846250171)) (node (lf 5704458261) (lf 16980123835) (lf 8389369933) (lf 3211559)) (node (lf 6241345557) (lf 55531042086981) (lf 486445941139456036) (lf 17046757502)) (node (lf 3020201989) (lf 14027432133) (lf 1135037413930598604) (lf 116561118134336))) (node (node (lf 647185) (lf 12953460911) (lf 9076770979996205891734) (lf 69827176546366)) (node (lf 47832446984211) (lf 34638576148527) (lf 69825498701911) (lf 3342663)) (node (lf 10671579287) (lf 8412634141899923931268) (lf 8781695141208057757862) (lf 139648178307096)) (node (lf 15503581351) (lf 1958095) (lf 7449747505) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 14228774996) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 5839151123) (lf 2056371)) (node (lf 9731940489) (lf 409620) (lf 8255168603) (lf 3162371)) (node (lf 13745371906056) (lf 140200551833775) (lf 141302345490653) (lf 11543830572)) (node (lf 53330676293657) (lf 128107132035271) (lf 15906726115) (lf 109963377180726))) (node (node (node (lf 7231862348606289805445) (lf 15436775508) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 121510599237843) (lf 8523833451)) (node (lf 10403111059) (lf 1107986125593821334) (lf 68725718605909) (lf 3244303)) (node (lf 972865490711117960) (lf 565315) (lf 15369789603) (lf 14228185172)) (node (lf 2886000675) (lf 1794255) (lf 8389500973) (lf 116560715481146))) (node (node (node (lf 10268778629) (lf 17047535742) (lf 10268778629) (lf 10268778629)) (lf 16040452263) (lf 52232641470487) (lf 8389607532)) (node (lf 696341) (lf 16912957612) (lf 123709890928845) (lf 3195179)) (node (lf 2214846491) (lf 97926681115943859833552900) (lf 125909316706469) (lf 105563317338136)) (node (lf 11611185315) (lf 15906480325) (lf 8523735147) (lf 15436611648))) (node (node (lf 1187975) (lf 864788446912544912) (lf 119311441764553) (lf 141304358887615)) (node (lf 84023517546408279781031942) (lf 69823216705567) (lf 69825364418591) (lf 3342667)) (node (lf 14966579351) (lf 12027664488512300269574) (lf 1908841) (lf 11543273516)) (node (lf 8486322024707295297670) (lf 6510223437) (lf 60480387940400) (lf 1884227)))) (node (node (node (node (lf 2483101701) (lf 15034081376) (lf 2483101701) (lf 2483101701)) (lf 837765199746654370) (lf 14295916691) (lf 1126035161941164210)) (node (lf 11879587985) (lf 1499191) (lf 16846135515) (lf 3252619)) (node (lf 84122774184073) (lf 1581121) (lf 141302345441489) (lf 12483354682)) (node (lf 123708011454623) (lf 8560262138234951729288) (lf 16846250155) (lf 117659958689846))) (node (node (node (lf 319495) (lf 125358687682646) (lf 319495) (lf 319495)) (lf 7449485359) (lf 121510330785941) (lf 8255135803)) (node (lf 7748434236364146507923) (lf 549473243359494186) (lf 68725987057749) (lf 3211543)) (node (lf 6107389979) (lf 1614019) (lf 1876069) (lf 15033491552)) (node (lf 11476967587) (lf 1925339) (lf 68726792233005) (lf 15436562490))) (node (node (lf 110511187435657) (lf 3288719405) (lf 51682885648406) (lf 16980599021)) (node (lf 83572884127876) (lf 35738356244527) (lf 9298167940976811344076) (lf 3277119)) (node (lf 6375596059) (lf 125908377215173) (lf 1062977070778040484) (lf 10201194520)) (node (lf 15369281669) (lf 1695823) (lf 140203773485287) (lf 13423370312))) (node (node (lf 1433735) (lf 417827) (lf 119311441666201) (lf 9445881521099733975230)) (node (lf 100615985504407) (lf 96114251522628260181950494) (lf 140202833862871) (lf 3244383)) (node (lf 4362346527) (lf 8486466157489704943750) (lf 860233) (lf 13892943916)) (node (lf 15637717129) (lf 6510223377) (lf 1007699) (lf 17046683715))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117661166649416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127555161342088) (lf 1008921229322191048) (lf 67076786634802)) (node (lf 1187857) (lf 12282388643) (lf 1008925627905638600) (lf 141304359002305)) (node (lf 6715326495144419672198) (lf 140200686117047) (lf 9371954918371161129118) (lf 3342703)) (node (lf 4362346521) (lf 468418346611163204) (lf 1925227) (lf 15436447788))) (node (node (node (lf 10000343173) (lf 16912449615) (lf 10000343173) (lf 10000343173)) (lf 59926403964965) (lf 1744981) (lf 16577781943)) (node (lf 1543675923) (lf 34088551759894) (lf 14698569883) (lf 3178761)) (node (lf 88520954912905) (lf 4362469408) (lf 9445746397715736690848) (lf 1105987)) (node (lf 864779649745617040) (lf 876623) (lf 7315742765) (lf 139650191573046))) (node (node (node (lf 1630343) (lf 15436873824) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 121510330671253) (lf 17114816747)) (node (lf 5704425491) (lf 12819325099) (lf 68725718556749) (lf 3178789)) (node (lf 119857371898002) (lf 55530505183301) (lf 55531981545509) (lf 16912449543)) (node (lf 1351717) (lf 6241755205) (lf 139104127590573) (lf 109964048269376))) (node (node (lf 112159850864772) (lf 4362477585) (lf 9076798002144061571270) (lf 2089087)) (node (lf 30238650343447) (lf 69823350956087) (lf 1826911) (lf 3211591)) (node (lf 10805829783) (lf 125907840311429) (lf 131407143297191) (lf 125354526933016)) (node (lf 12282290339) (lf 1712335) (lf 1144045712428351662) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 138551887888456) (lf 1597573) (lf 1597573)) (lf 32438613270563) (lf 6107603027) (lf 2023603)) (node (lf 3288604689) (lf 837769598262853778) (lf 6241869907) (lf 141304291885248)) (node (lf 1253401) (lf 140200551866551) (lf 53332622934048) (lf 10200743943)) (node (lf 6510092321) (lf 114912455614661) (lf 7181459499) (lf 105565330604086))) (node (node (node (lf 11074183301) (lf 117661971955796) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 50583239802900) (lf 8389615723)) (node (lf 10403094675) (lf 855784546461073558) (lf 53332555817045) (lf 3195149)) (node (lf 972865490711134356) (lf 12953460897) (lf 6778806307) (lf 1105999)) (node (lf 2885984291) (lf 1679555) (lf 7315693645) (lf 109963645616186))) (node (node (node (lf 9739988966106397196292) (lf 138553766936676) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819226795) (lf 990909030104334484) (lf 16846119099)) (node (lf 1677893637) (lf 16980074669) (lf 123709890978005) (lf 3227943)) (node (lf 6241394709) (lf 55531042021381) (lf 468429893160960036) (lf 94568200896536)) (node (lf 6778363941) (lf 14832771277) (lf 1067481769849749676) (lf 117660629778496))) (node (node (lf 647199) (lf 12953460909) (lf 9076798002144061472918) (lf 69827176415294)) (node (lf 47832447049751) (lf 34638576148511) (lf 53332690001951) (lf 3162443)) (node (lf 12819095707) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 100067101294636)) (node (lf 15503646887) (lf 1712209) (lf 7315529777) (lf 15033983072)))) (node (node (node (node (lf 1597603) (lf 14362001487) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 102157552558725185994768402) (lf 1859795)) (node (lf 10805715081) (lf 3355738132) (lf 6376087579) (lf 3187075)) (node (lf 17593863946248) (lf 140200551833759) (lf 123710025113761) (lf 12214255623)) (node (lf 53330676293649) (lf 114912455598217) (lf 15906726059) (lf 12214460470))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 3288719403) (lf 119311307530437) (lf 8523833435)) (node (lf 12013723795) (lf 1107989974220062870) (lf 6241869909) (lf 3260687)) (node (lf 1269787) (lf 581699) (lf 15772475619) (lf 14362001415)) (node (lf 6644097059) (lf 1925327) (lf 7315497005) (lf 117660227125306))) (node (node (node (lf 110511187370117) (lf 139654889193596) (lf 110511187370117) (lf 110511187370117)) (lf 16040583343) (lf 47834326425623) (lf 8389607516)) (node (lf 5704425477) (lf 16913006764) (lf 139103322218709) (lf 3309867)) (node (lf 2214846487) (lf 117111747322053) (lf 130307766132933) (lf 10201096216)) (node (lf 15369281699) (lf 13758931085) (lf 8523735087) (lf 138551351017536))) (node (node (lf 1302673) (lf 1466419) (lf 119311441764505) (lf 140204310257855)) (node (lf 87421443301523) (lf 69823216672815) (lf 105785658223678075989245982) (lf 3244369)) (node (lf 14966841503) (lf 127008023060679) (lf 860261) (lf 13087637548)) (node (lf 11208532105) (lf 6510223433) (lf 60480119504944) (lf 1884355)))) (node (node (node (node (lf 4630585349) (lf 15301640271) (lf 4630585349) (lf 4630585349)) (lf 1053937981860438178) (lf 14698602707) (lf 17114783975)) (node (lf 14027071633) (lf 34638307680295) (lf 14832853147) (lf 3260675)) (node (lf 119307280507029) (lf 35738356162593) (lf 9445746397716005191888) (lf 12885426183)) (node (lf 106113677861009) (lf 8560262142083443769480) (lf 9224444023324234498218) (lf 123157516910646))) (node (node (node (lf 581639) (lf 15436791894) (lf 581639) (lf 581639)) (lf 3154468903) (lf 117112149942421) (lf 17114833147)) (node (lf 1220629) (lf 549473243359494170) (lf 6510321749) (lf 3277079)) (node (lf 10404369013426501148690) (lf 1630403) (lf 59930430972003) (lf 15301640199)) (node (lf 11476983971) (lf 1053962173398220994) (lf 139104127639781) (lf 138550948364346))) (node (node (lf 13490069641) (lf 4362477615) (lf 47834259308566) (lf 17249050861)) (node (lf 116558232961156) (lf 35738356244511) (lf 1008927827197329612) (lf 3350935)) (node (lf 4228112407) (lf 117111478853765) (lf 1044961022799544484) (lf 13892780056)) (node (lf 1026915284114751620) (lf 663631) (lf 131407411994799) (lf 1695811))) (node (node (lf 1433759) (lf 417811) (lf 123709622493385) (lf 9445881521099197104318)) (node (lf 118208171548823) (lf 106115691405495) (lf 140202833862815) (lf 3318163)) (node (lf 6509830175) (lf 1646665) (lf 128108608659657) (lf 116559775957036)) (node (lf 96768164659336) (lf 101553310987325458780586000) (lf 1007667) (lf 17047249022))))))
set_option maxRecDepth 524288 in
private def p2368752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fe34086090cfd285606a89ae942714cc2ae445f881a117a508c02b03fd283e1fb85f889cb07b42f0856a89c313941d884e092bf01644af4a0d8b6a1962505c62d0cad282638e8084940f03444df4a05925e0a52501c59b043d28060ee855c93ff084c0e249fd80be081a4fdc41309d2116a4fcc62d0cdd27de3858695000d27d633e82d9054127ce11c85f293e307bc4f7c061040d1aae38486aa93db187c29c861c93d711b4237841f0a0d27a606a89bf937e0a52244c44f08a2106424449e78c66279626286568deb1bd41d549e384f22786068829493bf09e415249dd89a612aa470c2b50566094c47049db8c2e15ca4ecc2d90571275e19182db0f812756068811893a716b432c49d1838e07fa4e7c60905612736030839c939712f421749c98bfa10ba4e3c0e701c621f24e2c3f70719270614b89bf8c0a10ba36dc0eb054509a613486db00e5245e0c485128cb7196c4bf48758c7e20b432087ff130a20e443a89170c8a1f0430989c092ff18fc4bf89bf0ed91ace35980729387098c4d8497f8c7e20b432087ff130a20e443a89170c8a1f04309897f10a227061b189b992f2113a4bfc63f12fe1f64168878b0c8a265c3e0497f8c7e190432287c10ffe20b448b89b9130a20e443a897e936725dc227497f84f625dc3a687ff0c2a184c304844f06ca0c8c16c82db0f4e0ac415989b312fd26e631f86450f8225e431f8985107227043b686410ffe20b448b887502f626e4425818f0fb2184c225844f09060d141b1881110a215f4168878b1193073c46449c18c7e26fe32287c1137b09ec4ddc0cb052926e630984810a520f3422449b781f602f24dac187131126ce0f081e70f4e0a0416d82a09363063c19349af881a10ba1ebc3d70ac126b61fb85128de71bcc1d549ab830e0c8a4d4c40d0859269e080846c934b0d242bc8550934703440ca8112933b03544ce48cd919a153a4d0c2db0645267e1a488d4933b12fc4cdc3490865266616c82b0932f073c43d49958c2216142ae4993838e0a5a4c8c1030569263e0688430931b0354443498b82020aca4c2c0d5130926261318326930f073c14b49858c7e19144c1c8870f81260609081fe92ff03e400c497d890a24624bdc1e7056125e613d8977817e0a52438c6110a6621c4332497586c2157a4b9c0e1022525c62fd854c929314c42c0894892df255c0ee82050aba157c1ea802b06d522660cd889892db040415a496b8a6218941bb857f0add25a62da886a92cf1604100495b89a6256a4b2c0d10535127e24f814692c7067c139833085fb01cc17e86dd8d6e1c1436e49618b5a19524afc1dd040925760b5809d0109256e20d844e92b314c41ae857f0abd255e0ee83690abd255631f85310bba16fc2b5867b0b3e15740f481ed0602076c10e495389f2107c233495181fa02124a7c17b0645253617383209297106c224494983ae15724a3c5330ab5251606d844c8ddf015c1af839c8d2f1a5c37783aa92871c3434c494186fa160c1bc493f8c5a19520b8c171094a141a49ec40d08b924ee1c4808d070d24e614a89378c0a10c249ac639057924ce2ff866e92630bc4151492f8bfe195a496c4ad089d24ae1ae855a92530ddc23846f18de20eaa493c31106260212492c685124713f4310867c8d4b1a9437a492184f60a6248fc4ed0cdd247618782b29237185c2254919880214a248bc6410c860efa48ac30906160212489c20703760822488c2ff0565243e0f382b4921b07ac042490b83ae0812484c5310ab5241e2e3855c920b14c42af490387aa0f4c332490183de081247fc63f0cc923f632582c891f70ddc312846c91f3022c044832691ef132c47ac6330cad23ce305855c91e30d742af48ef83ce0a1c15a48ed860e188c33d48eb803223a619e833f0739239e13c829691bf07ac46f830311cb183c15b48e383ce0a1c1574249849223860b4808491bf0c0c15748dd84da07ac10348db84da021246cc41b08950dbe1cf839d079a0dba46bc1a3025922fe30b8535117e113246ac40d0861234e265865891a3188423548cf86ee15ba360c70d0d8123363008430919716c42bb8550919316c42a848c78aee153a462c48301b204c2461c4bf08651b5638686d48fcf1f9c00c48c18e6a205404248bf81b200623d6c7ad0e3a006245ec6850fa122ee3e981a3108922e624281a3026522de3458528916b05c40a348b385e219ba458c07307561acc38686f089c70ef427148af8c2e10dc2af48ad89ae112a455c41908d922a6322861c914f14c42c0856a914b061c19348a3883211aa450c41b0c39227e20c8466913b168432a489b81b2107422548998342021244bc1990109225603980510d621c2c35348938dda1aee03986a50d7522460e38292911f07840ff488d839e0a4a445c19d034a0212444c3450861221e13d8294910b0654191488385b622060c7832290ff108c30e487d800e01cc34c870d0d651a76003869b8d3a1a6a43dc27b052521e613c829290ef09e414a487589a6136c1df4873860e0c3c169487189a213641df486f800e0eac34d87090de521b626b86648d47001c35286a290d718cc32a486981aa0a5236dc6b10e161b6a1ddc3bb0031219e075845e90cb03bc27782e510c7117430282a290c30fd4261851290bf12cc274850e90bb0d74224485b8aee213242cc2630641) (q (ReplayFast.packedGroup 6 0x20543f04aeb85f20bdc3594ae983062b9e0af811295cb06342894039807600e408b4ae38d0e1a2c42548bd917a1f62570c3df07ca17da56fc3410686187256ec3df07c6144256dc82b0d0e1f2256cc42f078e10c256bc339066a10c256ac18105be0c8a569c4ed01e92b462068411159f250c07a4abd8c72058455e415b82b2056c3374acd87ca0f8c3354acb86720cec3034ac98c7213c455e4ac78c720bcc2eb866c958b16bc3794ac38b4614b42a64ac1881e12bc2174abf8baa168c2f94abd85ea19ba55dc3590afe156a55cc13709ce12aa3f0c00f0fc12ade2f982d90ba619ea54bc7cb152d2ad601d803902292aae555846c95670ba417586a09563164c2f14aaf815a0422556c799002e003c00a87349557041428384669553033425f842e954f02e430e4aa58c72247a551c5310bf217dc2d085d30ab615a4550c345153f0dc41c34a9d8d421ba41b94a8d801e2a3254dc3ef0bf1276e4ed8470951f003c5474a99882210ba54bc017002a003c3924a958b622692549c3f511612a462c686d7800e1b5c1084a8f802a005c37f4a8d802e00543d647e1802e1f82106c20d10f9224e1f0889306e92a2e13185f89513157c2ae83d506d52a1e30f85dd0ad12a16309844a950721140e58a818fda206c39d887c949f097c2d288b09477078451d82a49483177429b859e93bb0ccc378887c938f09e42b8829501c229024a0c41b09f625024dbc27104d6293a4aec285042607540f381c50c160ad415880fd061a021402d827103fd250632784aa91fb11a4235862506f523a6299861c8fff0a1418788fc8ff70a3414583b88fef03644db47f384fa09fc34e47ef80a6028a3f5c52f0c0d0506146841d01ee050405e47e78cb2195425c84cd0c5e1bca3f1c61b089d15c613c82a28adb15b430585708287050c1dc47e1802a1caa3eec61b05161f1619e844e8d8f27dc34e86c70de616e40e947938b0223a200cc73d00311dde3a487928eb31c443ac47358e321dda392c7210e491cae39a87e68e1b1ce4386470b8e8a1c2a384c7410e111c163a687048dff1c5437f46fb8e561bea398c64312b91ca61f48940877f1cc41df46f18e5e1bc236fc0370dbd0cfe023833e86671c9c199437d87d20df21bcc3e906f10dee1f4837a8df31cc437c437587c20dd21b9c3e106e50dd619b837486e70cdc1b943bf8e520efa00bc017077d003e00783be802b00541df40198fde00623c9c7fb00311d663ac80188eef1e4c00c47258f8a0062386c7eb00311c2e3fb80188e131fcc00c47058ffe006237fc77700311bee3ee80188df31f8c00c46f18fc2006236fc72500310ee61dc8018867f0cfc00c4333866600621a0c34100310ebe1d78018867b0cf400c434386860062369c6df0da501ce37f8072800f1bfc00346eb8dfe1baa34fc7050d3d1b3e38486ce8d971c2436546e98e121ba2371c70d0de11a6638686988d731c3437146af8e1a1aba358c70b0d611ad638586fa882f1be420b40738d7201ca358c6b100e51a8635a8072800f1a84003469f8d3e001a4b7c03b138d2556007896e91d3187c4aa48bf868622fa1b7c8e906dd225601c889490e30d0c43844e58c3e13924aec41b13b91bbe24186ee92830cfc4a04931850224c2078c03b01e1078e01e81e2882f0ce420b4353866a0d4a2edc3e50bb513de1f184f686ab0cd41aa4351866a0d42028c03900a1013e01c804e86eb00fc1ba4373807e0dca1ffc3df07fd03d601d80f481e700ec07946dd861e1b72204c3eb12b90dae19e836a80c7010403143e787ce1022203c3e7080d04260218108821b010c08641078086041a085c0430215178e1f685e283eb01140fa450787d6141a212c34108490db619e836c8bcb0fb42f245e787da179a284c3eb0a1114161f5850486fb0cfc1be4379867e0de21bdc33f06f5280e1288a0282e30fac0b84a6b87d60f9c5354a7f880a021253ec68909fa148a53dc30714f31a241984a778c4a0ddc2b44a75881a03ac22e49cd86ee273235bc6b700e529ce0798943800e250c35e46dd8c46192c34142fb8dba0bea482c581120929c6068888694df14c42ae46998d32001a536c05303fd29ae290881c94d318cc15f4a6784f20a82124c09d049112f625e865694cb14d40e24a638c061532530c0d10996281234ac00703a61a5438586c694a7132c5294a5f8a9a297630182968db3292c3c746c381c2078415246a5842a071234dc0070d361b0a1d5c21107561a9436c4a5b80aa04ca52cc629020a0aca52bc49d093219f252ac0f901bd294e06a8a0494a304042344a4f941202141428a4e94131ecc5044a4f8086011415749c181a22702526c0871161292e06a88769493016c0954a47860219fa522c4f509e622c2521c4ad13d110a6214842c948302fc0964a3f838e21e2293c5dd0cf511be1f583e70a4d11a6234860d08dd28f60e986cd0d931c343644a3b81c204ba36ec6dd00e51ade38286b6947307840e38202946f13b44fc4a358f721f0427687b69467076410444298c0210a42a74a3181f611aa517c5a10ac528b60ed8904921b0acc15880fd121928ae07c812a945315f44064a2785b2174c3364a25893612642334a2380c204d2510c043008222e250fc3050606021250ec6130cf1236e13988da94370c5418b8084943310142934a17817e21da340c05b0145) (ReplayFast.packedGroup 6 0x26dc44c8b5a967f1ecc38e81eb03ce226459f813497571c6c3d587b104f20b941718295018a1a743508ba783162d7a5d1c08b05f92d6e07e813293b304d40b3813087eb1ecc38e827911f21e340f78207049204d21e4c4f506fe0fd438d87ab05260a6c13e827f01a627dc3708577084e153c2a683c906a113d65ad84f50f5e15ec1fa871b0f560a4c14d854f04fa09fc05f80d50196034c1a283470d3a1ed43a9871b0f561ec44ec87b9031e0c8c5b284b316db2b0c3794b658476144c287809302c61a825adc4f50f5e15ec1fa89b10f720a4c14d854f017e035406583450f6a1d4c4ecc48108a212b426b892f0f7d1b3e36786a089eb07440e581c70f5e1c6c3d587b10f7a13d412c89d9018a032c34e869916b60c8c0be818b04be1aca5adc7bd16b6187c3138ba30f812d6e11d82d90ea609640e3871b0f6229dc3c682e5165f099c3504a7783de0adc15881ff01f20a1c02a87ac93b31c6c3d5829504ee09e43f9878d03de189c53b8753030e044c19180e113b129de13c878d0c4e07bc13b871b0f6223e416c82b503fe0c8c07e805b02fa062c50482350d4113d627a87bf14ee0c8414a82d911f129de0e781d103961c6c3d587b1018a1a7419387e7029e16a45c986c689eb15ec4d887b903a2072c1fa871b0f561ec4193818703161d4c19082d909ea1edc5d287b50902135c47c8295017e031454284510d3a0d14559854b0f821684342866491f309dc13c878d0a8707bc2a0c627056113d623d84f505b21c6c3d587b10a821ed426b844b017e2d945b682948a830354297c349127113d620584190f6a03541a4843087eb1c6c3d586030a5e0fd427a87af0af60a5414980c50196034c2a386990d520e3447c804e89eb1ef42c184f48a7f018410444f587ea1ef429686030a561c6c3d587b10aee2eac14a82930e06032c0e385450ea617c42fc80610ba608f412c826714ee1a842ed82030f6e13d45ad43f58c060fd42a0829287eb0fbc29f87bf0f7a14b4301852b0e361eac3d88bab052a0a4c05f80d50196071c0e787b50ea61dc42a187af0906160c03083a1073e0d5c1af83770f6e2e9c22584d70f72063c1fa8b2e974f160c3d9871d0c36107420d88eb151a07a435245438a7e1efc301829501aa1ed406587530f561c6c5d582930a8a02fc381852d0f620fdc1fd87b909ae12042288ba7064217cc55982450bb514fe2fd86550a7e150c30182930a8a2e1a5d3c25f174d2ea60e581d10fe62ea25d8c0c505292eae301852f052a0314069869c974f0d145d387b90af61c6c3d587b1175605f42f783230a962e1c16c815f02c60bac30087bf08ba1f043db86850c7e248a5d7c2930c06153a5d5c093068a15ec5d586b2975b072c34e4bab8bde152c2a88603036607445d4c295018a1a625d3c18f135a15ec4d8818f06461c6c3d587b10966130c1fb823b0a220e340b1808b1162168c5894ba581aa267a1cdc1f707352e8e173878c9743022c04685f8970f2e1c32a4089811a02242884b9f84f226ea5cec62f0b5619525cdc5ad127d293e13385b3149d2e1614a8b850cad041e27e846708d2184c210810702e619f25ccc56f03c2299a5cbc5b311612e562588b938c62195a5c8c4c1171f16cc32c4b8d8cae19541e584b10de52e2e1908327166a0b8c0cb88b09713065c19344e989de13a44584b878bf6152a5c2c0bf095a112a5c1c29b0526033c3f94b818d661a8434c87f301820a525bfca6305252df62d486f296f702fc09a4b79838e0a6a5bac5a516e92dde12f8a4f11622dd6317865496e7175c2ea88b096e3009c017820496df19d412b831896db1fcc5594b6b814e03c25b4c0e108bd2d9e29a855f0aba17141b54b658f82196c4924b6388da119c0ba80ad020d27ae234846d13d6186c0bb8a5896c30fdc288432584c60c925afc267064d2d5631a8b5496bb103422d4b5b83c207bc3c682e712660a825acc2e904be0c92562c5a315892d5e20c844896ab18dc4584b538a6e18725a8c0db089a00ac0984b4f89a6112a5a6c35f12892a4e1fe8a92969703ac36d860508b92d262d885f2968f17f45904b458b621dc25a1c2570bc52d060e7829a967f036c06c87ac967b14c42b74b3b81c2139c47e4b398c36112a59bc4830899008624b815302a200840324b3585ca09360c28322837f09340df4b3383a20a5a0dfc1bf043d2cc613c82e7054524461428910965f217c3794b2d82ce041a595c44908962ca6018836c964f02dc0864a7f8a4614a427f8a7e92a3133c27d8522882b17fc33641f3943e0ac415981f312a1104e209841510dd2c9610d81c481d30a1c144833c81cb03a4072887c96470d742af861708992c86276866a963f040c21088fa8b1316243034b1d85de0bb43504b1b8996282a58cc41108612c5e0ab81610a1d055616f815506452c561f7852882ab055415f4b138a5a152a588c6f30a5e1a7236ac6d50d652c3e178866c8bb317643364b0d8e961ff4458419183220c9a585c2590be52c262ea866c960f0f7c1f1850c960b0ce419a842c96070f7c1f285f0960314c42bf855c95ff02fc4444afd903e1fc439f88b095f7064c0268118925318944944af983221a8257bc5350ac12bd60c0832295e706240894af185de0a8a380c7010bb52bbe2d785a30a921bd43518411018610c2576c829002e003c00a87768fc3))) (q (ReplayFast.packedGroup 6 0x15ac1be4c0f84f21b6a606c2f10541138e1d984e29817134c26d8aac9533034c3f947af81a22ccc3d782968187030c54c4c09879a114244bc57b0692225a603c66f048a19aa602c6110cf928c62108a3098071adc35f80f4980305cc15881c5049e0c625ffc4fd08f6148a4ffc28b0a7207544ff4bfd8c9a165c1644ad186722b424aec01312b922b620c88ac95c714ec5714bdd8c96191c3248a8c97930fa41f6856c96ef099c5bb459187be16425b6cb7d16d92d9656e8b6496e70cd45ee4b6787ca2dca549c3df152513a61f184e881cb00ec0724a4587c6291253fc46f14fd277636f89dc848f185c1234351866a0d42586c00d16cd104e19c841295a300ec5684aab90562c324afc629155523865e988e092ab257c4aa49c78b02271a3eec28d0fb91e4e343879294b309c452c4b258b0a2f224d3c629134d2b8e1458b24957714c455d4941899e2502449c03f11251fde21087f6932318a44c848bd95c622f2520c64714812a1e29b8a86951f1df45474a8d8f662a320a0c0d902811ca6023872886fb011c1be437b808e0dea5fdc321064e0b740cb86a097d320b40078be897f318f43034bf793b204325fac35d08992fce0c789ac97e303ac57949d7831e275a5f7c3f7070d2fb62da8bd097d701dc02d810d02650d2e1a581d10a9d2fa64168017002a1c122c8c5ef0b212f9e1e683e697cb024404785f48d1b0cc4166868c97c707bc313888894db09cc5364bb785fe0a141584a5983b229b2136c5830c4e07bc1bb8bb70ade09cc1368a58976f07bc2c18bb7119d257e2c2895e976f186430581ef0b062eda59ec32d0cc9251e1ae8585128d22262c08b3c8c0314ac30088890abd1ebe0e587ae94b3186452c4379808e0de252cca1f14b20212031c09900c60812186c28503d60c3415842478892112c01880ad0685014e1398053041107d6006802716e200c4104855f048e14c40fa4be18a7207a42b543f987f2065c2894bdf87f214425eec347069621ba5edc4ed123e17f422d4173856a05cc1584bd98c960c3c33d4aaf82ea2aba5ebc67b0cf205dc2824bd5889a112c1e9836c97a7010c02282b497a3131432c4bcf8402026413a4029840200a4103497b850e25ea5e6c41d015a113a0b6c5b5127d02d605a816c976f2edc158820700be287a5e5c1ef0ad60ac415a817316dd2f2602c81dd04112f1e2d0893e978b174c2fa4bc38f9e098c3c04bc18f9a098c3bf4bbf8faa098c3c34bbd850e0a243924bb986ee0e725dbc041008a081a5dac4f10cdd2df61f683eb0cf12db60428915066205ac33e4591952617b42c84237832e0c7c15e81af046e21f20b6c16d021122b623988ac962313ec324867c95df0a1c0f882b494ef0a1c19f4099840202641024a3581aa032c3b04a1d8c5a27924c8c2891321271e29881dd03ae0cfc2b748e590a220444ce8838855f23941574253849e094c0e243db87d20fac1f68621143a11c21ebc3db07ad24be00b892e936f108c05784aa925f005400783bf051e2b7a47cc62f0b52195246ec1cf16fd225e21886010a951ebe2a48aef081e10c238ec279111913ae25984eb0a1d105e37984170c6a181a34dc3f70a19125e2968b10822324bc3df81110f522edc2bb89c70f72125c26184b30e361eac3d8869b0536034c3f98b6c8d3724bc3df8111136e1ea224bc9c70f721c6c3d5871d0ea6032c0c489bb0536044c0a8850f04fa09fc0e88b17092e1a6a38ec1110f521ecc38e8bb90f1a1ef40f78627056e1ebc02d8a1f11f2224453b47af8e3a1ecc08887a917721e343de81ef0c4e0adc4e387b913d21ed444b87af03fe071c1fb89ad052614340bd88f9176a0c1c51a42b784e609b450f808501fa0ada44bc1ef0f661c742c18061090623741038273112e2df25ddc1010c5211dc4554bb982221ea449787bf04f22ede4db82928d371a6c09f4bb5820204ac09980bf08fa11dc3d7899b0f6924be4e387b9098a1c6c3d587b10cb2195c49786310b5216ec1498bb3940a072c0e880c50d8d2eae26280cb14092df63d9871d04e609b450f808501fa2d6c471812f00aa07e43d680b1055d0fd630f83f4938f1c6c3d587b1138e1efc59fcb7d0396074459f8295018a1a743f385b90b521bcc5c9c4b917252cfe2ff892f0fe62cfa5bec29b0526031406985ff04fa24bc34e8b3f8caa12e42668b7c965f073c2dd8a5d852629562ff8654938f15dc52a89c70ea5295608887a90d160b443b881cf05260a6c30180bf01aa15343da85a10902135c5428664938f04443d480cb053626de0e782d10ee125ce25984eb0a1907ce31381f289eb11242258345017e29742a7435193ee1b841a843f58bc20c2433d41118f7a04443da80d507ea1d4c0c3829504ee09e4191878d05b207bc313897305710fd627a80610b0604443da80d507921ee4242829504ee09e41fa878d03de189c15a8b7114a90f2625f89e8822313d438d87ab0792071c0e581d10f7a160c088875300c224043c68279052a031434e89b70f72063c480878d0e361ec459a8323064e0b8c59749b78792072c0e881c70f7a13d42c181110ea60184480878d039e1dc424189b7129e271a088c0cb052a0f243de818706460c9c12c82d9019613d42c181c704ee09e43c681ef0c4e0ae410180e1009204424dbc06108fe1ecc38e82d917561e3459f81ff04d6) (q (ReplayFast.packedGroup 6 0xa453b4bb98c8e23a25c7c5810a62255c467861c96fb136c5234b29861e0a1415c4b0f8afa15dc40548cf83de29dc444414f829e233a53bc28914ed2b966048528954b135423f8918820f0ddc0834a6b801e005400b870c948f00540078017003124b6309888711ea02fc4964a1f86d20d8c1df8a1b802a005c19e49ed802a005c007870a93d7136c2e288fe93c314d430e49db86c617242b149cb86be0cf248ec2851239234627e841908e6135c45688d10e5a02b406e498b86be11424afc64b050a18724aec363089d24be0218045055d249e0ed8786922b057c08b491185121caa46dc34511b5243611d8b8091ef02ec25548e189b62a5a46dc4ad08a1227e19e84488877185c21d85609133155c332488b851a0062246c513091a13da1f5c41907d502060408c1284db0204136487d8102236a15bc081056d21c6040892e905b02044f541f3810207ca007c081001d00560408014905302044ae40178102005a412c081143d092604082489043020450d481d8102249a40cc08112292056040890c9007020447047df810221c23e5c08111311ece040888a810b0204042479984be0c8202cc05906b62ee23bec64b051627b21b2c36508a11d7e4e3896689471604251472d889200c422546f98892112c4818b28894714c44e3895500c511be058828b0e690fb6251861c87d711d442e43db81c224421e1c50f078614421dbc2e10645091e07081b1850a0ad20a7c5390c2e0ddc23a88fb113e257c0218499048d052631c8b0e81070b6c190408181021f2c0a788290362020c3d9814909ae20740c783b7064d05260d8814901061ecc04087cb029e20a4167877d04c60c9c0bd818f030e0f6c53543dd832a26221dbc263076d0f6e241875e8293020c3d980810f9606c44018149029e20a4167877d04c60c9c4d8817b030e207453584810ebd05260a78829095a135c0a443b7859e1df20a4cbf31039020e1db82d901021f2c0a7882901060b840a48798876f06c404087cb029e20a4191817b030e063c3af881d0902135c53541b181021f2c0a78829102a06c442c877d059e26343d941b1829e20a416c81b1105a30a452587988363053c41487df0e5a0f7417082e905d61ecc167877d04c6035419382950536062c0d8827f039a21f21dac9e112ca18140d88431004a2e040c8c26703210eb6314828513150c6e0cb8b5e829330a4416408381021f2c443887b05b60c84133825f171d02060a7882907d60fb41d682d9063620b460b83070f661e64140857114ce03840f0808110d22052040c3070f320b640a7882907da0fac60b87b3050218fc5be862110321b6c3af860d0c1e182c1da808301020edc1ed82d110ee21e41108149017e071c0e280bd0df10fa61fe8ae487b7015406d832b02550c6e1d680830102199c1f48819148e0c6c41281ef13b604041ed43e9875a0fa4237879905fe1ecc4128627183230e42c188211006053c414868b137a2e943af88f7102911be0a7882901020eb43338083053a0b3418d43e9875a0b640a78829103a2a944e543ad87b611bc41683ad07d2189c412446f829e20a41f583ed18290fa63cc814f1052291c3d98c3107d218e449881e10cde038441289db1792160c40c8581100613b4410881d0d1611bc2408ba510290eb60a788291396053c41483ad0f320a0416882930efa073c4108c391049291e0a782cd1051272e16687b287d3053c414828118620a821d6c3ad10490f6e3af814f10520b344de87b2875b0fa41f681ef056218642b9414f875a20740a787cb098a279c3d986590b6a0b2c3be43ad875a205461b882d029e1f2c34483db0ebe23de240846e87b730dc416814f0f96291c3d98c230f320a041f583ed0cfe0b6436d82a3103203841ed43ad986e20b40a787cb075a30dc416814f0f96188440c840d11ee1ecc5238689103a03544e543ad91ee0eb261cc3e907da14c42c08568986f18b44128c370c5a0fa41f685310b0215a460c8799147e22744794c358caa16cc249c2bf0642055432b849316ed053e0a787b30c6630d461bc961104130d641283e907da16042988bc90ad207840f7861f0f32307c4164c1b8c6625820a7c14f105a306c1738799105a30d44124c1b829e20b44128c350f3224fc53385ad03c2306c4104c3587d207bc31388891736208260dc5811791053e1f683eb0dba1e640a7825f04ce21e443b8b8f1836187c4124b8f80461f7c39683dd064615c453380a702ae1aee0d6887c829f0c8419382e305ca21dc0c58b750fbe1cb41ee86bb1726053c5c786f497bb16cc2668658875b0edc1da83ad151a0fac1f68bdd06021a0a619c5b50ca9276e1f483eb07da276a618c3eb07da0b641788c15105930be0c68510985b13b449e4c2b8312143a54cca99053530a61f583ed0c7e188c3414c27883a0d0260dc3eb075a0fb460d4ac981f20ad211bc27b159221ec44382e10c720afc0118321064602a411b4b8984c22e2260ec259183930960cb86ba981b0a0460641078c42041a611c3eb07da308a237c1a308dd308e183867e984309844584c1f84f20b9c1504c1d85b20c8260dc2d905b62f743414a4787d60fb45234c1983de2f224edc62513b5305e1808c158d0e19fa5bec68716f9304e0b9830d01093046206886696d7092c2f2494381ae03244a18b6a93ff07a44ff4395872a) (ReplayFast.packedGroup 6 0x19ba4e8c7f90c5a2b2a4d7c539051622a24cccb6716aa19b243fc28d10fd0e761b780330739253e2698b7c918b0614612489f807600f4153482d869a26a41e585508dab023c64243b78ba607842b6416985ce0b843c6409f97aa00cc226405780ae1f64425818f013e189c0f7832704b20c8c16c8c4d12f60ac407c870504ee01544e88292813f215402bc6d500ae20b439e89af113e20ec0f786270fa2319c4048379111221145d2883102d203e407e83b702f604d405f80db0536027c00c43b7876e0c8c4cc87b882d305a4099489f83de189c39e805500b6227c07c80fd003202145a8897a913f189c57782b505120062416c057108d17b616787828633253c099409f986e316202bc09f00ae091e50e87d680af1b5418c809f0daa015c41684ed048e018463d4247905a13b4123889f01c2117430285fd052a2c8405f813502f60c9c2f68510913f04c409980bf01b603640bd8295110209dc16c850f125e0acc47184ad0c1a227a416ca1d1081015e36a86290202015c41688ef06f6018412388c501b60cfa123c3c918e9027e36a809f0e421f544d782469397036c392409f9396027a592c1ef0c4e16044e3890093971b5418cc627063226bc4e58b2496a314e46354b2583de189c0c787e90e6e205c11b87b7064626661428998939713b436a8627063226bc0f78c690bfe17f414a845d017e03840b4812e935f07bc3138101105a264462688ef18320cfa04fc09f0c5226bc2768c7318de208c0c785110786318c193832301260ba46438b550baa2c824d7c09f0c52205c39b87e9031e08dc3db8327059e2f0a485c06108130d742c2839c873f02fc4d7436b808204c20e1ca0106d6156a04fc6d5013e31f40e18c8906320df403087430fea208c41f823709da063c08882850646144416c83ef12f60acc1cc80f91395070e0808c7d00c223bc2048c8882d306c40b482ae813f0c6436a8c7d03860df442680610b0a242c1cf839d06c223ac07480f90266027c40141c380c21b54080805711de070c20483c9106510260808419118a2d420e1c061020204cc18c840902d209246488b25118a070a204c061020204cc15982af0c3631e40f5846b08122c92648c58500c2040409982850c8a0eb44018249013e2c9410483a101be1554059861c98fb1b541bd882d18f90c66021804500f601f449781b10631323e25f850c905b040441648e189a62382646c20b0389322e0af845c99130f2441a4c878786217c45840578c5204044168c870262015c1bd41c38c8a0a143148101083206c45e98adf038622a202bc05714ed321e3148101026204bc04b8802990b024c2884c798c3629dc4d346d598f21b5442a4c3783aa07fc1358271010905a60b48c370631320e0f581fe990318e43364c7998f21b544234c7998f21b543ea4c7f839a1a7263ecc7b09da20fa63cc3c90daa31e4241883498f30f2436a8c7d09da31e441f4c7d8daa31ee406818f16c131e623b818f076e0c8c3da82d907591f161a087c498ef09641904c75943a20da639c33706721fa4276845a98e313bc2304c6f807600fc2304c29808230a2635c25718251b5636a87d90fa231ac1234c6d897e2852123c7cf09da07bc3138c690bfa18e422e82470f5131ae0f78627020211dc23e82b50f9a1f1c467899b897e03544cd87d2988f1f1c1bc857b11121f4a36ac1ef0c4e1b54425881b0fda1cec62387b918ab09ec31c82e1076e221c0a582be988f0a140d882b1024a0b64191832104b2097c0ff8c65038e2a6236ac1ef0c4e311c633837911121b543a587fd10862044428818f0af60c9c191886116c20c6c12f825905b213a46268ac3024a274236ac62703de311c63383791112063c1db832305b20ac4142852d82221eea108c607057e0b0c29682dd0daa0842623c10118aa31340c28c4698d313b40f78627123e19ac16c85d3056218646094c6783de189c03085831202081c0e3825905260c8413b899898ab07bc3138453020211f44c88c4d056a2bbc16c827706420c8c14a817b032e02fc095804900aa315437d4bdf831a2f7a632c17d03161a825d8c27f17611bae37586d098c70bac1264a9d87c22a72630c03b007e117c39b4a9995320a4a62fc50708e1317644387ac95df189c5774429869210a44cd4c558afa0fdc12f8c54987f19045a941f18a7207c2491c4fd020211ec235861308d2011c3428c151246095c61f8820921f040423b8bbb06f60184462813101b629dc487870a98b71aac027493b871224ec0274c59839e1e0a5a8c10108ee2eec5a8833e919f18640f78c23119d315e26d8c45801e005c6224b7183de2dc44448a77056925161b4894498ab224c1c54c5383de0ada293c6470a4d31460f782b7040d313e02a806117a931360f782ae9897016c0994c49833e06640424c4785b20c8a483c1db120d311600a875881ff04bc09a80ff00b602123ccc2e30f31310e0078015002e1c22620c5e1182530fe3e58a18987b171c2b04c3b8c92287a0f8c1f10add30e65e988211029242e0f3890a986f01e40d44c3191d2287a614c05d01092dc602a81ef055e0ad40148b71049204aa611c58112a9306602a8a5b0262092401781fe982f19043218a1e820f11e40834c158c7e1a1433c4c138ae61ca42b54c098afa0e1a5f9c5dd0a6e15ca5e4c5bf0ac100a630c81ef0ade)))) (q (q (ReplayFast.packedGroup 6 0x103c2174acb8c9e287a20ac639159624c21dbc1c504263002153c0eb082a0edc1534a7386ba16144788a731645262e06d898a96fb0da406d845096b300cc19e4b1b859e1d4a463c84102021daa15cc62703de0ae21d6c3ad030e0c8c1d680cd15ae061c01c8b5905d60ed414a85ff15991b6e19a833b118e1fc220ac4150db52b7e007801715bd1f7e0ab815b0bfe0a8a1d6c3ad10b20eb463480d50fbe0eb458d88770ede1e4438b87a308121e84483c581120d25b60f786270c2218544b68c128fbf2f541d6832104c62c6c08b831d01aa221c08887710f761ef42c08b7d0fbd1ade0e686b696fb189c5be4c258c4e31425b8c62716e1020614280809833188c61c49cd8b0627320a8c23b02a12666634899898030a1c6004b7d8b022df224bc33b092d2f4e0048c18971f189c5c74b718b022dc2040cbd3010107d60ee81f49847004c61b4c218c4e314a491c623124500a6307802895cb135457249cd88fa273254ec5311845243e314890e80b3160c02c4395872a0de2264c1a1099100fe01f8a9c969b120c5a648cf8c1e233a4afc62312bd28b62c08a2c9493067c524446b8c5211aa4a7c4d7129d2ca63118b28923b188c48e45278c3e149a5f9c61f17e507c631381f088df0a1423749f18aea216c4f88b0e920f14c44834bd596360eb418e8c6906420c8c131826704be05f406a82950bfe19b42e982cf17a9300e02d81fe97ab1c4c3ba8bbf045207bc31388a70f0924de13f8294875b2c6c1d68ba701aa0a5417382e10f1a1c5c3c8879715662a643f981cd059e1dba1d6c2e105b203541d6829504ee150c3de43ad926e0b8416c8285075a2f545d382d90a86035414a85ff159a2acc06a8c031842235441f4937974e1c3c3ae8ab30e1e1d5c06a8295184224da082c043020a02120c5c18b064d308654c8bc905292c6e58d8ba91356209c3fc874705d20bac1dac0d107692ea658d8c21104e1fe43a38c250f4a2cc6598832310ee2ea443c4c258e8e209c61088530ed61fe408b81ef0646319c0bd8c2506f22f8c204884e984b11ec080899115de296c3bb4c2185b20b8417387bf183f1e94142854310a529be2c08a6e9807150c3fa4b4f8c5a2d3a5eac70f18c20eb438d4bcb8c5225b23efc5c70fbe241a204c3210646099c12f840895f31714547418183022be20dac1b503c5277600789dc979300943f94ba982ae1ab250cc05b026913262428a18869b13241a6842c94a311ec5284ba5815e0b225ccc92f102a016c0d08134940f00ec60141178cce0c74213811688d71084081846a822f045c3e687d1097e281a5c5c5cb152d2df629888cf1795281e02b8a070ea92d3e33683210bd224fa569c8770f352b461a684328d7709fc63a411780ae045c3b2881b0fda1cec41880d1052a0a6c302898f004a1fcc0c38323064e04640458ab2822f015c35d89a318c60f243b08813032a221419382e9022e032c14a811904fa1b56045801d1701045e173819505260a6c5c1827d04fe033c559869901161b5435e8ad3022d28be0e58ad093470ce419a87e5131e1d5a35dc03b0e66268c38740ed838e28ba02bc0ed0fb2015c3d3884b0d76215c262884b04f220ac3fe874b052a2cd443c88f50cae1ab431882e3169d2d9659a8b9d18422e2a5a7c18f1762054419346ad804615c405386ac94e7036c45f46bb81da1f6402b87a70d760b6c3e082e305ca212c13c882b0ffa1d2c14a8bb101a621e435b86c5859e1e2a35dc88110951ade0e48b7c8d5b0c841918a67011e08e435d440982fa08a21e2c1e9067d03b607687d100ae1e7c13c82e710f215c460f832106460a5405381ad047205f404780d31501091e42281718a662f220b4ca4b0f3d03b60b4824702d205c43e784ed174a015c3c7871f0f861f2436286b7078a0bc417c82f70f5203b43e3840908161134225835d095a1f4c286850f012208a2204c0570f1e09e4149806108b60dc420486ac8fef106c5a743c582d205c43e780570f1e13b4533891f0ce207842fe85d308b60dc43ea856d0b060f12362c057142e1e3a35bcba5090605a41e2c7c701db05a402b878f02e21f3c27682790e3e1f0c3e482950526008c07682f105f20bdc3d48bdf17621acc34c81c9059e1dca076c02309da299c2b88671035a03b407782430d322f7c359417180ae05a43c7827912ee05a45d284770832015c3c7844b09a6136c54b864102e201845a6813113b203ec0a386c50e4a0b6417887a904360a2c1644171974a106423b844b09b605a42698a970c82015c256878f08a609e4390871f0f86043c14a8bb101a60a4c1e281c705e21ea435b817117aa1c942df85331292086c571859f03ca179a362c6c50faa18941bb853717311b162c187d482e3106423b828d01f605c43fb46b7883211dc4a286ad8fa60b3c0e78772878b299c2b881ad162e29ca0b4c05702d2309450e87a482d3309402b818f06460c9c0b482cf04c61dba114c6b30d422ea454c41518a262d940498a990d6e1ac436286ad027e05440a980d3078a08a403245798af216c41fb8a8a98b315e42a54ba5974a0f2462c417182e223f263ac0c9052931ae06b8b329633032458c4c6987ca0f8c3384c598f9a30961738880978707640ea8734974b015c5c4c3c90f352df634c8b890d652d463f981c90525272e06c89ca967713b434d4acb9676) (q (ReplayFast.packedGroup 6 0xc241958a7e837715440e381cf0dfe32643c3412788fe196c26b802708a20d5c225861b16860d7c1ae8345083a246c4288705024e15dc5d781c7039e1e2c10a86a50b3e09540f485e6824f11fc26b802708a20d7c225841d0e0a196c1ab861b1686183448d88ad0b2e164c42a8c9901bb06ec609402788fe196c4a88027017e135c06e885110ba185c09385bf0b8a2e2a093c35d16f2158206ec8870f822d04362409789ae11fc4818919080211245ab8236804f135c23f868510da0b14013889b012e0b4c06e8b8b120624642008c4116ae068409383990742011c1be8565103a19ea06ec685062205ec0cd81a1028e037416c881d0e420c9438a43118b2616545ff85290a46101425280dd0cee2074022839517e61d1206ec5930cf6183c5fe409789ae11fc342886d03462a945c5859308fe068c26b8a7d0d0a148c27f889b11da04342948405144204cc40c8397188219ea013c4d7017e11fc04b802706222e2a013c8d109ae1a1423f8903123210046208449065e069420e80dd0012009c5b6839907ea0df2188c685059a21b42c988ed18f60a5204bc8d108fe1a1443682c5017e025c439829504f21dba162c68509ae263c2e18b8a834f2b2c3b940af8aee237204bc22305a61a1443684d708fe025c307860d18821cb41ab80dd171600440578bfd0cee147c40e40978d0a234426b886d08fe025c1898311058a069c224841d01ba00240138a7f010a145c28fc4050a3d145e23f85170e51069e1ab843f1716165430e40978d0a21b426b847f0cfa19ec27f85931716240c48c8401034e01e404b8ab1074215941cc48738c460b4c439891d155e19f24a8c0bf09ae11fc20d885d12a21a144288577110e13d43e081cf0d89254626b847f0836217439683bd076202fc32d886d0b9e0b3c4c184fb12a21cc44db80dd033605125c5c3bf002e003c00a833d068211225a1c7f70896183464843b7850e0eda20ac2f108292c46319860688c7118c1bc4acb8b862e2a559c0cb0535278e3268aca8def0b845a744658c9a1872230c53112b221744ab81d7184d08de28f816b192d053e0a7875105ce1d743ab870f1661053e11b84650eca1bdc33386270b0607bc0a7856f0ada1d8c30c85d309da2c8433885fd05b2278c22e423788ca1d943ae87570e1e0dc41bb876309da08dc3a9846117b6038416c82e718fa1d42232c7650eae1c3c3ae82370ea61d6c0c78a1d11020c9c3b582cf0e9e11941308a991565053e313814e8def0eb43b04541850a1502337c6230ded0bd614082a1057a0784646415d85ea0afc0ae866e849f093c5a18b1088cb1dac1bf850b0eba1d5c3878bd5039e1d9c11b87530c8a216416c82e70ea20a143b48be3171e0ae4232837898af134c62b4c15973a196426086f2858f2e4c190832302fa2dda127c4fb182908760668bf0837b290429381bd058e093c10e42f38b5a2972120c2f3057a09043364ca1817e2de2620c60d09ae1122466c45d08b603bc01f44298cd619c411d8b548507079c61140c9869215ec46680c901ae0a0c2144bf797ee04c21b5c04306d51f1602080550f8930ee0f68c408a331a0c28c867a9707113c5dc8c3b0c392d4e3238b52892718cc24942ef85de05860b08570922b056448a499987e60fec4cc4af585ca2bd2433c3370672219c3f444bb897607345c14a1385c6096c19047ff80d60c745e088a48707188c32583830ffd17062e08a12993f13144d64ba5851a2e9264ec0cb17e1326e0eb8200975b1bcc3188b8c89771fcc14a80c116a110ae0e88bac850712ec257842b050532660f481c4992f12842844c938bfe2582394c3a10e520e62645c623010a20842f0867a80d7061c0354c8590ee1e7a4d2c783101221140e789a495a312ec5684c7b84f209ec3c6406b80d60c8a5e4c5030cf91bde18782b080d703441d6806b10561d2c14a8279030e1bda4f1c0e10571263e26c85cb11fd261648185c5121101ae0c3806b13c6321437b83b587c20f8c5ae406b830e01ac40b873713c61bda035c06b13c600e456e86f680d70ed414e82d9075a01ac4c2892510361cec37bc0d1075a1bda1dac2d9075a01ac4c2892513c61e7a035c0d114c201ac4438c8a80d7324c14e806b01a2103463d818714c2209c3a383ad052a229413d823b076901ae14e8a61104e1d1c06883ad00d621240ca86f7852a0c9c13d823b15ce0ed65d189d480d729844208623053a1fe4413874701a20b6428584fd0d060a542e9860504fa09fc4c78ad912ca2b9c5e48025076a1bdc34c89f7047601ac35e86e10a9203d41a981150afa0e142fb4c9590ee1e92649ca6113c61e92648c3bf002a2b7a645c63f0c961efa643cae30e0932162298c6098fb0a1415c4c7b82c6322a573c15915cd06de0db860687ff205c1ff4c7587c222d65ae88168beb065456e44a5894a22d22f1c5430bc50ffe3f4873711610e0e501867a80d701ac12285f50be60e0c1ff4c678b7a19620dbc1b705492f265e489648a9f2b3431688268507125c2a7420f8506083c49a41e583ca0712629c1cd05352d465a8869c986f0eb461b88330fca1ccc409840898a3035414d4c39802200243ac4c37875a20cc3f287331026300617482eb174e08a25eac667063a015c08b8760969713b45a549af935e22a437ac28d067d16ae0e486a30b7a16ac37a44b5896a) (ReplayFast.packedGroup 6 0x5c20c2c4d309b627b40c28171038e075c0ee829b10f21c2c05f8a2b0f4506162208447026905064f4883481af013425680d711ea1ef206bc04d095a127432885510ed20134256850b0e8a0b2c3ea865301ae0f6427184e1031e1734346838481af05042a887690a160b2c02b87d501ae01843d1880d009a12b441187f50e8626b432b8197030a18c43178799172e19620a0c2cb0ca615443b4850b00ae1f54328804d095a208c3fa87430cee1a4c0a085750b0a20341fb89ad0cae0fe40c2865916ea18c42d98a4f116217dc122832082830134285874511e608242b1827107a6050440e8a5709b919de02684ad13a62132329c1c703b60bcc4264595839e297a2a8c5510a3e1f522a8cbab10a6032c14a827b059a1ef206bc05b01ae0a2460c404d809a3222214c6a10d8a22c2026c04d109a0d5442984290ed2032c4de87bd0ca61a5a214c6770bce20fc2a884830b2a20320bfc3f712e62cec27684c30a222f7c0bf8b67085217da2cac7430fea208c026884d0daa1f541aa88530b2a02bc24446d5831e26c418d8b6104be13bc1144551809a216c33b884d06aa214c41187f50e8611441a285510faa063c5d88baf10c2217c21581d1092e2b142a545518b2a15440e784888b2b16c4244c2d10f0d0d562d68bd0809b0d54429804d13ce1ef2026c35510a601345f682cb0f0d0f762ca8b75127e196426086e30e0101361aa8853079220d43ea804d06ba20340c78c9e863f097c18f89ad16c212c40b188b0809b0f2441a835510a6013428586930cee114422786170c1a106c20c83dd101a28a424486d507ee015c5eb85d30be216840ed856087bb120c5d5876886ab0f2441a867706aa1f5436b8451089e185c37087870daa0f7424187688dc3076c61e46d786aa1f541e4883510461d0c1a2835d101a28a41fb838d0daa0b3c3de8887110226f416f82dd0636034c62d86a08dab1f54514880d07ee142c41187430f0e2efc42c83dd151626242fb82450ed2169c46280570e0e199c2ed41239892048c46f4355859a1ef433b83c9106a1b5416887870a7a208c3fa87450e8609ec4de8293052a1da40e380230392031434686a30d3a27dc4068a290dca1a9c1fb86d70bf2097413286a1009e05fc1c6886106a91b5e41187f50b42169c2db86650de61a1c4b988548dab184c4ae80cc81af188c3a2805500b61c2c410897a804b035c49c802505351b3e0fe855a8cef19dc41a80bf097e26fa362c42b15851ad613d898710991a362418a728cef19dc4bc87bc8cef02fc33b87870d1a214c352c5b514aa0a52346c6770d1a1e1c3b483dd0d2f0b343ea468d817e1a3443b87a28d1b036c06c870b0a161d1414581e70cde015c17f88e301fa046c43e868c8cef02fc33b84c5140919de16788528ca7062441187f50e860c9c4d58517052a064412f8ae904f20bf2117c22f005a077a305c1e71935179e20c84770895176613d82c28b77033c629459d852a09f414d819502260464191832702be022c00e890c8b2f208c3fa87430621165631884b10ca5163631c88b2891705b442a43c18c1630121c2c9ad10190336321864113d90236319862d0f7a0c0442a401f897e033408c811311862b044e4850f09160e1404680e7003e0f041a986e10d6a1ac434b84f705ee176224eca0d0f0d122e25f891686f7040423d84fd08d2248c1bd422d850e079c6018c1884270b6c59a86ac836b1f545df826704be208c3fa87450e860f2441a84770832243c3d18881166a08a443b82db109a02fc3de89450b1a0dec2ca408f8c660b6c140808306460a8415e81550472023c36781b483f70bc415f404d8c56184402687bd13c619542d085b5124e1582026c04d06c624b2026c27b0c56184441187f50e86084c42a81fb009a27b42c3859d0caa1bdc2d985b50faa1e1c0ae824103b609bc2b0823306d2019c5c98a4c809b084c42a81fb04f618ac30486130c2a184441187f50e8a1d0c245849d02ba0904443829311ea19545ba80bf038e0f2c2da88b1089e15744ca83250656021c1a28575101a1e8c16c83fb102a0e3402687688427192432389ec83f718ac44e414184b20da43a281db04d609c404285970ed20504385853504260a2c0e281fb045a15722cbc8a50fa9165623b862108320d5c1be844d0e160a2c618458d83b629ca2b2c27b0c6630d228fc8230fea1d0c06581870a2e26ac14a832715ce09ec13c823b1746046228bc187019626ac14a832705d60ba413e829b0daa0462252c2e71661123e2d68c588803187c5a940c1818224da1e2c0610b0608121cbc48f0c0d0e5632c85bb0cae18bc5c98bb286fb107c23389530a02015a1afc27b0c72181a029c1dd00a50d5e21080fb08d9083631c82bf126a04e409d820c865f16840e140f3854a0a840af80f2865709040118935057e19b42c681af01521b5a192c24100460bc44988c0d126a19b405381ad15210c4e3d98a7e86231e645ee818b05ca0b1a0c5cb7517262f744588b7703150b1608d80ad165908de63d829283770d7c1ab8a1a824f29cc2c2890b12ae075c19f40278cb6009c093847f09ae246c225860d083a11441ae835f06ae186c5a1868510da164c11b867b0b2e11fc26b845106ba1fdc162835f068a112c20e861b123606ea11bc57510b62a1c1e2856a83770b642d0868503761d043c288590fa6))) (q (ReplayFast.packedGroup 6 0x9e412740f186e61bac0f140478306004c0788c390012004400c804700860c6439c846909ce30aa18cc01301e230e404b80090022327400c4235819e2cca0a3c147093e23620c1c0130012004400c80f1187208d439c80cb030508d600980090022006411a84bf0e5508d60238043011a22aa0c1cbf1012d039e0738183022506e64c4871481e3025c13c8295017e0daa04bc719012e0336313804c812f1c640098009002203c404b8705060e24ba04bc0970c7203c413d80cd0e3206e40228043055e0cb40218045055e0ad430a80470082004c00489bb0e222eec39c8235025604cc221866505a20ca410381ff0ab2077a11ac2d90026002400881a3123e00620dcc09704f6004c008800910d21caa078c0130022002411a8724819b025c3a482350e42033438c804500860abc16c83070e9a1ce402080130012010c008831901e204ac09980bf146e1cf4240872b081a12d421784c704f618cc393872f06be0af412081b90b1e248432a8227075503c600980090022068c078431984f6093e00989bb187108d602287190086025c020887b038e07fc60e82ae819b025c3a486330e32011c00980090022033439582350e4a01ac3888ba90e0a12f439e84fd14a108d638c8047008a010c15a82af0c360b6418384710e9a139c4fc40cd8e32011c0098009008600444558bbb08e630e45d58018812f1c64021804500f601d403e8a091652025c16c82ff019903c651b8018819b1d34009801100121c9406680570469033600980cd01e208d64d58c3881e301040218481063103360098009002202861d6872a812f24bc38c408d8c4a013607887d5011a01342208834809b013442380f10faa0234345824f07f2068c26b82d10f0e025c3fb8a8515ca27b433285bf059a13843de4097809a211c07887d5011a1a2c1fc81a309ae0b443c380bf0142009c4be8667019a025c42682cd039e24843de40a1817e03c43ea808d05a21e1c127804d108e0fe40d184d7116e1a2c05084490c26106c33283d1059a27b43de85bf0d690286026884701e21f5450b87a307f2093c04684d71136036c38581a3116e0f3411a836d07ce02843054235809a211c07887d50d160f34066889906d90236429832509de0cac3d1827910ee0a4c05f8023038e09e4127804d108e0fe407887d503461d1451d81ff011a04bc02d85b50b5a038404282a5046a06b451e81e28657214c19284ef009a211c1fc80f10faa068c53d8855173621342a8883510a6013442380f10faa0fe40d18a7b10aa18b412787f50e86282c04684ad0b6a0dec3c3828705960f4c3de829505262e1419580bf0c1a0b645cc4325864a12b4429849d064a12b442980f10faa23d41c2432590a6093c026884707f203c43ea81a30fea1d0c28f88550c5a0c943de827b0916158c3d182f109b9158e03b8551106a093c026884707f203c43ea81a30e8a209407e8a5b0ac5122e429804d108e03c43ea83f90346093c2454563825e238c06c870a864b013442380f10faa0fe40d1824f0a3e2154429832501e20b2c3ea455194a6214a245c48b0a3f1a2427f8522811b013442383f901e21f540d18655127e023453c885483f307e415744ef81e21f543a2887c849f0fe40268847090220d407887d5049e214c220c2cd131a1ef2127c3f9009a211c2408a53106903c612787bd01e2214c41187f50e86159416e82df0315093e078885309de0b6422087a3061e093a1cac8f9172621dc43c80d3018a0e540e584cd10dd13be22087a3050a03c418e82d707f220a4078885307f2013442388230fea1d0c5298835090213bc256837b167e2132277c0f110a60fe40268847140a282c05f88550c462e62220c0f10b2e214a1b2c0db06c90dee1fc804d108e12045be889b0e15093e5a7885481e3093c22080f1109a216c0cb40f1809a211c07884d707f2120444d8b7d0e1606ac1bd82630d0a215441187f50e860c9c42c82e909c72ec46328c7f15310dee078804d108e135c1fc8481049e191441187f50e8621b42d084e310aa13bc426837b012f0134423886d0b7e135c1fc8481012e217420d89ec89df300442c44e381e20134423824f0c8a21b42d084d707f21204333802706f701344238989145205ec58a8a8a81e30134423883507f2043c1d688550d0a093c32287f50e862624434827904fa09fc3d18859004a0dec311830f02b21a7c41f867d0d7e139c078893c849f1ef41278223063a0b4a270c9971099093e2708855009a211c342878710461fd43a184e30b8e170c2e5884d13da093c31187a305b61022271c4e110aa18fc02688470d0a21b44c6883489c30b8431c827b0fea1d0c26ec887065621ea244c27b088f221c43d82e10c7221641954441859e1e1a1fcc3f90faa147c3b443f987f20e144de876887f31da43c380cb052a17fc13d87bd059a30cc42943d384f60e1616587bc864b05b43c341b58b6216520a0c6230c7e0c1c343867c81af18e4192404d809a12b406b8140830b0a4c31c832a81af061442680d710a6013426d80cd070a1f540c785510ed2142c02b804d095a208c3fa874308120c6c4d8823b036a08a441f84ef0a1d0e1606b8853030a213442d8489032f22340e785b114c5061606b8853009a322426984db13da16fc4a3880d07ee14cc2a88769095a28a44d6817b030a01241c683450d9e) (q (ReplayFast.packedGroup 6 0x7d6424852f0fa220c40fa876514e21c020fac8490a5e012445e41c181c215c20a4c6030532071c30040498fa220c41e286190c1e1bac3cf8049030607044aa85270ba6052438c41c1830618640f081c103da1b5c0fa806103ee015454441f58f3e09dc60682a50f720384146812b03ea0062024c7d1009207843834049908a15dc30786190092018403d86f7040e010c3c182590ba62d22024c8450aee183c30c87d110121c541a486f7009201541c48371008207f417787198f721c46145888a8def1f4413781ff038e035447346eb8a3e0a1c14480970a620064014805500f607fc0ec8714878b1f4438586f70dd621143e888310e221e7c51f83c510120d2417787008e2b21143c185b113490bbe56389970b1a24c43c182ef04de07fc0248389071a11641fd88928e2320c439d87ed03e60334298808700b60ad45db81ff01c204043dc81c710762b1c561882d148a24f2375c7d1106200440c186eb0e1612d454481c703ae006443c879f01f212f2385c1e1012e1e7c383cc0d0e030b343dc46eb83061baa37bc8310aea15f440486eb8fa2018426381688a5f20c4424852f108a159c3c186eb04ee21a2375c85905b2292c2a1879e8a5f20c4035876501aa3144525852f038e1e7c40486e5812e0f12356c0fd0109055e0ab86ac8433289c15841e5851608640f2427384e61a02091c419011a1872004c00902451a36004868c88c3002423041bb801206ea189c0090625105600484148dc300245ac41278012049a2bfc0090afd1b7e0048ade8a63002429846d78012312207fc00901fd131e00484c6897b002425e426d801209b215bc009056d03a600480e88d9f002453f41f3801207ca0a1c00902851b1e00487fa8d8b00243ee433d80120cf21a1c00906850ee600483b88d7f002447543bb80120eea1a0c00906810ebe00483ae8d6b002447e469780122092124c009049119de00488208ca7002440e462780122062312c0091029187e00487ca8c1700243d945e1801222fa042c0090109177e004887c8bbb21e443b87e7039a03145a845cd801213f449284c9103116ae0f4804489e300ec567415b89e2056c287459788ea119a2cac0cb15e50286004831d0b1e1d643338057075e0ee41dd85950141163e18e858e8b2b142c240894f1715163e0658c5d00121c94065834106861bc436f83330a2e1c144af88770e69150631489a7020211ec62f404d8a820132230c4610099160e61d804c81bb0374026458194de01320a7c14f00991006200804c878b0f1402641bd837a01322bfcc8b009915ce4c2804c8adf26bc02642a7854e013215cc2b9009915b65f0804c8ad725b402645438a8601322b4cbe30099159e483804c8ac724140264559988e01322a8cb25009914e6577804c8a6f30fc026453198420132293c8a70099147e467804c820f041c02640298052013228ccc4d009913be293804c89cb2e3c02644e1945a01320f8c1f1009913764e6804c898f309402644bd96e2013225aca9d00991296609804c80b3016402644a38ebe013224fc77d00991276251804c84db09b4026448b92520132238c9ff009911a6444804c8883271c02643f587ea01321fcc90900990f4e480804c83e707cc02643bf963e01321d5cabb00990e56580804c870b2904026437b950e01321bbcaa300990dae272804c865b2524026432b92b20132194c96700990c964b5804c86331e4c026424f91f601320f6c1ed009908ce2b3804c83d307a4026421386ee01320f7c5e1009906e62ee804c82a3177c02641478a72013204bc1ef009901f630f804c80f7160c02640758afe0132033c573009901162b6804c808715ac02640418ade013201bc5690099004e29b804c802314c4026400984260c740a8809704f2011403e807b00ea0104393872f006e004c004804300220a542528a4b017e032c38288c10e22192c240812d02f60c8c16c8147049e019c28c860f0c1a0b24225821709ae0b5a033c0750012093c1d98067012e084c13c829501961c440208043017e011403e807b14962304240812d02f60c9c12c8293038e166c2c982330371093e0228151012e09e410980090022004c14a80bf0e5e00dc39384a50e0a01d403e807b14962304065871109020104021812d02f60c8c16c81471282192c1df84d508a2112c50f861b0c1a1d041648519072a280c167874884271c84022809704f20a5405f807d00f601d4020804301aa032c46087110902235a0a8c09700260024008815114961caa0abc15706450546004801100261eb404b8279008a01040098009008600444de8711052a120405f812d02f6068c4d08724828f01ec0088146808b004c0088009008a1cac5258096808f285c0954045812e09e414981c702a21d24023804500820b4438a888d0e8208140c1c5810099054604b8279052a0a4c01181c7008e004c0048011003201142628b93176219640a886ff0306072c3a0826f12ce1d120c1c09704f20a4c14a802317262ec4262865902a2195c31787270e5e00dc36341518e4e1cbc01b85aa808f025c023818308ee1ce40098009002200643928865049e1d2401b87270e5e025c13c82950526084c43286ad031e26c442f84c502a1093e03d807500fa00dc393872f012e09e414a82930426282435682e3059e1c545d886b682a32ec40a84183812e) (ReplayFast.packedGroup 6 0x207c0c18387068a0fe225dc4bb14a6204a25dc5d70bda1f242be84bb00322c0c2f7881f030617841fc877b0b6a209c3458c1710d917be2d885ad0ef60b4441345ed8afa0f841ef8b0315c21684131877b0bc2207c2d68827059e1ec443d8549070d17860ed85808977142c25d866700ae153c566863909d30b343d844bb87c20f7c25d8345181112ee27484bb103d175e2d085658afa2c0a274c82b07c60f941ef857b16c214342f884ad0b4216b441388ff031e2b6a25dc18300220f941ef855b0b4215f42f844b1895a2c1a251c3ad1025118e1738c68863f0654193831f0cb20fc62f78512863f0c6c25884c1032a2b7401c8327110a16745d6831f16ee033c355805112290bee289850f012613a20a7c3f10982144a02bc0570032053c3aa87d90f861c7c3e48089818216544de80cb03120a5408c829b10ee17fc13e801d087a13c4276891f0112301c17d443d95ce2ed20a7c019029e065401c8add087a1ff4065859c887b00640a7819515ba318c4428327018208ec173843d18e6165406584530232022c503443d8032053c0ca803915ba145a0a7c057029e1db217ac2f105e909c61ae84830bc1073e138826b0109057e36b81eb1302237a00cc01902be1ee431981cf0446206c3f686550b5a16cc2d2865717261bcc365863310f6221c069814d087a074a0afc15f0fa20b2c0e742ef811a084c5b1415f863a057c3b280570032118c40d87ed0e760c443cf82a3850a0bba0abc27910f20a540ab82a288c700643dc863310361fb439d827b0aca055416e818a88870a24564443d835e17620afc019030e032c39d87ed1036044c502832706462e4c266815f16ed10e60668bb6886b174c03343898b0a25d21b2c28116210d5e0cf8a18839f1e0c0e7884b02da0062181c07b055b018426341cf86060ab43cf878306ca03e41ab81cf108a15a42a8806106f10d96156879f06ca146448e83070f720e243e8436586060ab425e879e86af04040e784bd1089073e0e780190b6a2972181c76500321e0c40d87ed0e7616d425d87e6855b1e0c00c85b510361fb439d85dc841f0d7459188af089d0836008861c822f084c1ab40498c2e158200dc475049d00664248049022e175c00c87830fa2006c16687b904f6223443d884502d3071c2c0401b82d2006c3cf412192ee1fda00dc7d1077a0ec42e7801b0242083420384d30526071c43b80bf12b6179c1b4855706f2190c1de83b10fa2083c42588bd00fa0fd403486d704e6189c5e48084841f199c385820116d60112106cb9f0ec905a61d883bd0b9e106c32184e4824304843e8401b86ba256c05f81688033045c4248019003507d62df818307f1006e3b280cb02d21f4200cc5d7022e2124024878300320d140fa8a1f003621120fac019068a1f443c1864103ea1e7c29881f9108a27c446441f9819a025c272841d094507d61a28279003621142df80359122160200dc1cf119500663e880350f06253c2f6801903ea1e7a00cc3030886002400c82470bbe03f40fc812a8033110c04a894f0e761fb440d82d9060e0bfc34b884b0f72021c524827b055a03e4155861d0a76006400d820f04190c0e04a894f089a036406d80190a760a1c30e836506061a5c15686d718950d9647180fd0236177c123c6610661025630d860d086a10f404a813500b604a634b8624812b183430d86d7033e0c0c31240358fa21e0c01a8a4703ea1e7c094860d083a091c241898b003201ec04a424782521074306840706ca114406d8019048e046c4774365880e1074306861b087200241238055025603f42ef81f3012e1fbc0168a6c848f01a400c82730d2e25ea094c449089e120c09480d901b6047c20380690032238c1398696824f120c09341f584f221e444681c7048d00d63e88783076607d430b861b0c1a107420c8601075e0d9406d80550906118c307879f10f2071c0e7803507ae2112307c009025603f4282814103e6025c03c85e500cd18061d98601108a1c743cf81e712f60c1c18182b78bca129204ac1e712f60adc181869712261b5c04a809b0d0107d63c18449089e047c06c80db075e07d4300c5c503ae2bda0fac845039e14e40fa45ed8c261904322894f13721ee22ebc1170fa20b44424456f85ee175c4f98a668a5f051c06682870c3913be3118bd883eb21e43cf41178092212408b87b90712159c3c1827b174e21641e28293110e0b740e681c903e90e2613d873b0fda206c4228887081203140698ba7078a0e241494117863a045c34884ef0a5e211405785ec8a5f004c03e85bf030616041fc832d14020dec370841d0add13be03e86450a5e0b3c3c180af108a060c00883f912ae13bc50f40af8b6202ba297c65f022d13be38888a0822f191418e852f0b420b3c3c18263064e13bc0c3894f0eca015c03e81170aea15f42bb8809108a15c624184608a5f191416786650f06253c277c263063a216419382d9030e13bc02b8764878b0b7c0be832287130b7454141f5818a2a0208bc263156e2162024c83100921f4408b884b03ea0a54642827704f61ee4177c0970cdd07d606a88308093012441880d1109205a614a812184f61c02024c1f510921d9402481210a621e7a090ca4b106101264188169059a1ee413d883101aa0c740908331060e012442541218dae237c0f58121132607fa0fbc5bf11fd))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc2bf8a59132e1dfa116c32110f609640e385d70f36025c11681ff00b601544888c188baf1ccc3f28156830310ac0c08b5f0749111e3da827b0e661f942234185830a221a2a8c4bd01f215422e6c2db02ad05660ac8320872b0af43cd41bd8b7e06f41ca459d89620e7c3f0413d873e199209dc13b027a141a126c2df0499165e0468213144915c60ce81a50109159631083e10cf9153e215854504fe181c0558294857b033415e45298836128c42e43bf877e128c5f4405786ba015c4ad80148a0b023420c850482b30c9c0ac85b50be609140c545258bce226c5fb40898ba600da013c0270111055e01381568a2f009c28b417f804e05fa188c0270621138e01384e287bb009c1ee401f804e007a047c027011d10a601384288a47009c2ee4521804e1b5228ec0270b39146e0138c148a2b009c562418b804e062a163c027058d124e01384928a0f009c4374409804e10220c0c027030108a6013822889ff009c35b44a9804e2d92253c02716a9125e01384968423009c10844a1804e3192230c0270f5d09a60138268883f009c5fd4417804e105a209c02716e50ffe0138b8c87f3009c5c043ed804e104a072c02701c90f960138b1c87c7009c57543df804e22c21ebc0270dc50f3601386b280e7009c03943b5804e1ac21d3c0270de50e9601386a08747009c3f34399804e25ba17ec02705f90d9e013889486b715a404b899106f1082e10581c7032e1914149827b07320a6a15ec0970a4d082e0cb86430c82082c3f086450c8619044c68a8c841718442e28561068a065c322820b052a181413d84310f69082e0cb8645041609ec1cc420b8c2217142b08367079a0f5c1ad819710ea191405f862b0c2618543088399146a09cc1d1820b05790e8e304861502510af606a879a841724c41788c0d01c20afc15e81e1026e082c0e280bd075d0e6606a87b486b70e64321864106b62a5a1ccc19710ea190c32083ad0fc20d6e2e28580864b136c22740a1952e005400b800f0141065e3208643143e18440c1865d0ab501c6202839880df12841f6406d894e12a430e40598e9e01ac3b9402786b613fc03a83a7074a0e8c038806f00da0ed41ff808d04260c940f4802708f2141c415837b07c2119c20f8421068201640cb43b587c60ed44094027804e0f7c413435b86b6207a1f1c027104e0fe41efc3e307be1314286435b804e209c1f283df0b5a0d6a1fcc027104e0e9c1d283a300e201bc03683f91002041c28a8b030aee2bf4230832b095a076c506877a8a2b0fe44008027104e0e9c1d283a300e201bc03685a10b5a2bf4285c075002224aa283c0270a9d1416109859689ff0fe440044fd828e07a413644fb87c219e200fc189003d090631c824082bb18e40ae40c987f2032227cc1590fbd11860c1846087070c3c1c1411788fa045a139c19f04e513a6241898a890f142c24341a98a1606a226fc50b09bd13662858692880f142c20344d78a16141a26ac50b0a090066290801889a3149400c44cf8a460062264c529003106860d08018834b069400c419b833600620cec19d003112ee27c80188963134400c44a3899e00620d1c1a3003111ce239801888f711ec00c447988f20062242c4850031120628d80188807100c00c447f8a3a0062202c4050031118e27f801887eb13ec00c43e189fa00621e9c51500310efe26a8018873f136400c437d890200621b7c4d700310c66342801886271a2400c42ad8d160062083c47f0031015e2df892a804f0fe44008057004e07d408382ad032e190c189881306560d7420d81c712b6139405f88e70f2d0c4e01382cd131a1ec2156c01100f60f8c1ef85bf0c8224ac33288130d16323c00c410787f2200402b81f5004e12b4083881306de065c18c85bf10560e540e389c10eba0c4c156436f895a1344156cb07003107d62e283aa820f004403d832b06ba255c26d84d303ae07d400a86f0804f1f24013801909620fe440087c9004e00642fa875d00ae041c1e48812820f01ec2b8402780ae0fe4400807b004e1a1441584a309ae11fc230402780ae0fe4400807b020e009c41584a309ae1182013c057020e00441fc880100f6199c1b58027102601ac3ae861f14861b3a0cbc017002a003c378410787f220041f183e108f211fc40b8b5d1025015e083801907f2200403d80570f2e0ab43e485f50eba01840cb87b105b6020c12c8a67147221ea0cbc81f0aee065c167877a855b13a440f899705a21dea02bc3f9100201ec04b8057055a10e41b7875c80af041c00c87c900ae1ec41fc880100f621ec2fa81c70eba01841e94057820e0a8c02b41f1850a150a083c3f9100201ec1f183e1020e0df43e48463159a1e5c31585fd0c72033404b845b0f62205c142821308f209b41df895303e2004c37880590dbd0df608383130eba0b341b7c9bd0f610d6e2bb85f086270fe4400807b00c20ab43cb88b9059a038449887b084db02341098040820f0fe4400802710260f8c1f08107116a0fe4400802710261f24035875d00c2121441586850c7e01f403d821309ba13f4492892306fa0dec1b7835b0992194c438410787f22004013881310561a1431f83e307ea0c4c63a826d020d0c4e3058027102620ac342863f090a01842e68313026a205c256839e87f317b43e484bb104e0b443bd857d07c20f7c2b285a10b62) (q (ReplayFast.packedGroup 6 0x13943bf41b1813201643bf86170361081e29a81d712be06c62ee841902a1026616981b10f0a02060668183012e110c0408441013106c616982850ee606c43bc8061012e01ec2a18c1d040d06c6018857b05a60a143ba8713060a180c302827d04fe0d2c34e80cd012e0c0c0d8866f038e03843c58b7f08ba13cc28a43058526071c181c2d3050a1dcc06680970a86020416c805b18ee07fa160c2dd0451060616e8180857726f43b842b787e226c215ac07b09f90aae29a85dc8553004c23242998b7e2be2135c4d3129500ce0198a10848f0c1434b85df13f907f6009859e83e701b425540218966008428741a186f2019a038c08518520684038813306e22da20cfc097019a00c42298c190cee186415785830d5904a630d860d0c49046e15d85ff058100c6080812905b222040184101823611ec0808c79012e2f2a0afc05b034204ca080c11b08f604a4314810114b62f4c0d082a9100504a60f9811a8063046c314810111de00240af819f0e4a036c3e680310f8e07f423d8009025108be273869a83fb002408d8629020223bc0cf872503e6025c5e941f382021462018c15f006213720cfc19f0235057e314810111de00240af8725033f025c4c8415f8012040402a813108ee1f3423e87c708f604a625e899a8237046c3c0815f107a04a404b81f30cde067a0f9c285033f265c3db411b8252188c04b84430236186414385830e1a296433b808501fa146208dc1290c46110c08d8c1902e62964141870c825304a441e815f894e05461bc8568825300243e788430fd21cdc04b8c5508121edc16c804c8237015402d811b0e19049606a8838823f09ac641411b850e306206ec055146502560d1837d026900be0308485026500b624c84d4805320dc06d877680130c0c06680970a6200240ff832902be015402d81f30d2e186430d8289050e146438483bb0df60ee41d780e101fa040408e812514d60f9c0428c4f0b061cac0948509069210342168c2d07450026298800900b607f401481f28013002403c81c7012e033408d854317960ad416c830701f200b40ea814701ba174c2f283bd0b26166408f8095098e15d42a884390bfa00bc5cd85d6805f00bc42b40958a86033429b80951679047e212852e805f19b44b88639168900b604b811b1796150c18380cd056a03e416c8009033e01e426385750aa2071c298843906061b8408f802f005a07643f7813507de05442e985e50766101c1be85f1045e214464087ba845f08bc2d8866d0c721dc2117c81110722a543c54151833e04d42a88097019a0c0c2b584a50a56004c0a885cf080e0df423f84810cca131c2ba85510872043c2fe822f0b5a1532117c857118e20dc3df81df8c72103413d860682a3185c1e78403089e121a08fc3bb06860ada08dc009033e01dc30d8289050e046c080851902560c1c0178a770772150208dc28705121864004819f00f2025c06684a502360c1c15585e5025600bc1dd411b819a186404b84a505120a1c3708009033e01e42a88531060614644b1822f0d02046c09a802f07760ebc2f284070625046e08f847f090e101c1e787e2801315440e385310872025c066830303e61a5c30c861b05120a1c28c86e101fa040404284a50b06054408d80090dc209dc14c813503be076412382d48bfb213c3dd89690f09091e15682470fc6121a0efc70907720ebc0ef870517360b445764299838e02fc14c40098202038426385750aa20c0c004411b8a32040407084c70aea15442988303066200260d1811b0012113436d88e50bfa1ccc402817f105d17f66168807133a20f2082c5690aa20af425e851f0a860de402d82570209026e2288be7013604d22f5cae705f9083e2c2820e8a1b2e740e6850689db28ec261c1a103360212253c0610aa1116e20e8340874712b400c425b90f609340e4869d04b6107a130c22305a5096e130825b074906ae32c83a3095a131434e837d0356112c44d8b7d06810f5e07089de87971a7425043c386fa0dbc44d4381890a288a17cc6e9074d0246008818312ae16ac1dc40458906217201fc03f008a0bdc17c84ed0c020ff4617403f808a0bdc17c84ed08a631cc637850d164217f431b863508b600fc048857d06e61b9c1eb83c307962f9201fc03f094e0e04261450d89da0114637845318e60bdc17c857d0bd600fc4fd850c8bd713b42f58c2e871307741c440918122143a304c0110ab918062768c6f08a631cc300803f119a27ec5a3850d8baa2d9c54984c389861432300c4ed18de114c639817e878f060c3e9407380c2120c09a4045969613b4229889f18e6218c48f8671126603bc2fe86370c6a174c150845b03c2090c1b88045152615d42868601076a01cc46684a70d4e1b441e3838d009e00040f1460189da247c31b889f08a631cc338863510c603bc49982a104862a4c6174091812214322fac2e7169d0a9644782a48873025c21c45ef937a0b343e045ed8e96104e2d682f3039607442bb86550bfe17ec3178631052a152c32c88d3018a0f1c20983508bbb161447841f9819a025c27282bd030607e428f8173083a092c0e78441179d0c7e3fe8b75063d175e60d87c0888f0c443ec4129888e04a22bfc36f0cc9111e14382890e0908b63da8447107201f44de8761045a0b6416d879b012e150c28c897b0c2a0a2428f80fd0e56) (ReplayFast.packedGroup 6 0x72454c42eb85d6062a155c419083a116c1bc844105550d6e62a8b1b00150bb6363861c847f0bb4533823f023508f62fc823d0be1076e2c281db0a7d0d2e00b800f002a0cfa194c14706850c960ed800a85eb05c4343836905e9086615e80cd012e147c10c4305972a284c25484c118cd0c0e14082f112690bfe1ad809709390bd61d983bd09be07da165c2cb00150b96167800a85c728d414a42db85a2002a14cc41905310b5e4de852c85a70b2c16887be854b12bc216429988e610520b4c51b0caa2d442ff81cd052500d61528299054a082c14e8665006a0b3c0b482368533198414c42a58cc6285c2df85c5152e106c2e3820b089e23641b4855305ae0b4c36288a9024601f415242d786fa2e7c3aa404f9742013a152c7d9007e1f3a14cca3f0416199447085330aba14f41e340358cbe09fc3e9829904f200d214cc78f05a6197c040875502d22aca143c63905e909fe057800a83f709ec31c81fa8377184c32086430376113a123c1d7055508be417803f0f3504c60f681fe81130fec2fc404988c2034444b40218dfa062413c886100422d84259827f09ed01160f689ee8017002c022877e805b0a041788639057e2ae42c64021831226b2005c0210ee6002c016876f04f221dc05f80cb0e9e0a4c24181c700c2276409885df01c20a92005c0490f1601f40058789005a1dbc13c8293038e022425688f50cae19643b8862b0b4216b43c28011087618742b0849f051a0b5a044c02d0ede091c3bc400b8ef201243c5802d0ede21dc065874f0016134c26d8a8f06de12b431f80210ee61a1c03e81b9045e19e2024c02d0ede09e4149802d0ede21dc024878904f21dd438980d70ee200841668772809300b43b78279050e1e1449f88770b420a4c50581c7095a01241ae87790112032c3a74049809226ca143c02d0ede09e43ba87130c5a24fc2d485b90526282c2a78545072e0e9a128c5ad0aee2e1a010c0210f1200b43b787750e260c420a9c41908e6112a09fc1070a5101962c5858880430084022c02d14961dba010c77f053200b43b787750e26055c02282db0e9e00b43b78279050e1c4c17382e505c61e2c18c818f052a0c9c5d880d304ce0f3414988610d5e1b040e38065004204fc34681530ef212b412842db805a2e7c3b742998e261dd401682db0edd0116016876f0eea1c4c16d82870ee21914022857f031e199425689ad0ef2134c26d8947151d0116016876f0eea1c4c0228779173e087c3a787850016134c14c4045805a1dbc3ba8713008a0a6416dc785043f10245d3879905ca08a2022c02d0ede0ec41de84d30836173c022821e85af0da437f42bb8c660b6c14086550b66124a143c02d0ede1dd438985cc84ff125c20b4251805a1dbc123c089043f2e7c3a7421b8a6a0a2c30e420d8afa2fba0bbc3f70be208f41c58ba1009e1a9c1da80ef18e102260058789043e02243c285ad12c219642fd848f068a1144262837c8113002c3c4802d0ede087c123878102ee0da40448a1f083623641be803f0f16004403e8b830d8a279c3b8408982ee002c3c4837f048e0de410680890b01026e04d84c8841b16842ab893f06f61e2a0bbc00b0f1215f410f877508a2113c1be861707ee02242b085a1141e17c411e83dc811300b451f876e801700b43b7800b0f0a022410f895b089e0a6430b8a3f0ac1022600587850416091c3c0802d0ede087c044878b007e0df43fb8299050e1992044c21f0112002c3c28369005a1dbc3ba8713083a106c37f8299143e23fc34387730b9a1dc410d83848113002c3c28369041615f41bf824706f200b43b787750e26112c1be83f700fa003410688ff0d8a1a1c3b885cd0ee500362d085570aa602242f8400b86fe091c016876f0a7a0aec3c5863f04fe1dcc34382cd11fe21dc05f817712060db42e7800b001a09441478437080105de2be845112b6113c1be860d07ee05da13fc57d05761e2c31f853d06fe091c3c0810f00fa0b5c1a282ff04fe23fc48183f70b9e0ef40bb42ff805a1dbc2be87990e260c641fb886506360e341d2887903a2316a16bc21f048e1e043ba871308a214841be41778c7e168432f85f10ba619e433d817709a90b2658985da857714f41bf82470f0200b43b7803f04fe0a1e156877305ce00b43b787750e26055a13fc37d043e2a1422882518df200b421f890306da00ac2924247805a1dbc50b85e6843f00b450b876e840f035c43d41bf8c5e061631883a6816b17cc0df85f0805f1614030802f0d860812038c0eb13bd0176105820c80b31034242807900ba01c457f8134805b016405a878b005a0b6417f877104f61dd4389818483bb025c03d8246837f024c13441b1819a025c28f82b082870a1c4f040b5805a00243a78543050a0aea02cc02d060e016404cc6150a85016601680090e9e0aec311802d060e25ec004874f123a0b343c48bab0626159405a8382805b026414e87730e9e00b43c280590eea032c0c38bb113560a5414d811302322b9c193827d03a213c404580e480b3097c452402d805a02643a787730eea1c4c28b402d813201643bf874f05a60a143b9878b0c460c3c3258207036207742c7841d12be2ee42aa8143037e087c1288b2900fe1b742778103179a00b41e941b1836209fa0a1c00b05922e940a18c31151e0c9416b427f85a61e2c325809900b2))) (q (ReplayFast.packedGroup 6 0x1cc13c87fd0e9614cc0a8837d07862df438281d7052a173405f87c103ca13b45714151830a20e20a7c47d011a0ad209cc0e500e60dbc525883881cb0544428807304f21ff43a581851072053c5d888770526034c0e381c90d1a1a7434c881107ee15f407287c1023617e42db85a7074e18f4099411b84ba099411283e5079a04e408d40e5829e039442b82cd13861f620a7c07301ca053c42b41a984f20a4c59a879909fd0616525807282a3039442b807304f222340a7c14f0fb20b944eb414f81ca0b6c42b40e581ca1f6426281258cb223d42da83c681cb01cc5ca831b0f322cd45ba8b91155501ce039885701ca04943ec87a70ffa1d2c0c2876d0062054440889e5031e26c444084c50c5e053c11d82fa82a31e9c0c2876d00e6215c2538150830b04943ec807310ae0c7c072412580e6215c07287a700122eac3b6408785ca0b5a039c0730eda03943fe874b019626f43e082cd0a3a1f62039c1250f4e01cc253885080e704943d380090fb203943fe874b0792220441c82d900e607c43e04073890622044d8823b00c2221c1e280bf045201cc4ec8087035104960928851030a0b341e987c0830b0494428881101ca1f643d387fd0e9615e417282d70a4200c43b641258f4e0334080c56906f2114c01882fe81db15a40c1809700220334272895705550396080876d01ca03b409281850bde1f620c2c20b00d620e42bf89b504890496080876d01da1d2c45e8191019626f44d588a515ce08ec17e410181da039410587a701eb00240668011012e060c0fc84b5094e110c2208a8881cb214407687a7015e03943b681010f82221c43d80bf038e0494004836f06fa0f0c201844b123607ac08f860d07461f12072c85101ca03d2080c0af05ca03b202cc48500c2016207ac0ed052602bc13d82e50f81039642881d103961ff43a580c10d321af407680cb0bde1f640c3819113560c9c0898ae70476039407a40ed8ffa1d2c42b81010eda03b440880c116ea105c42882f304a2258421583470309105e080876d10ae2dd43fe874b01962e4c5ee829505360e9c2ff87f30caa07342d083b281db04043b688570bda21442c280cb14c20a5441c85ff06ba1954076829a8823294c41c41518bda2142080c7a710ae17b442884a710ae1e9c2f688510202114c0a84403898604d4097805b0d59100606a8ac087ff058c2f982390476299a134c56f04d217e2006c345153e00321f8c2ad0afd0fbe06085bb02d10f7618d83de87b30c642bf401b8832006a005c26f00150ad603d8061056a045c35f43d5868a13721e9c99705b501665ad8059010906ce0d984970d290f3e0eb81e9040505a60b48b9d16a202541ff43c785961f021e0c00f038614041e043bb8ed601ac41b439f8e1e1c5c004871e801f005c00742158a7608542cf42d38b8a0e7c47f428185022c5c57840c78822031c217400f802a003c2c7875883b70f541ec84488017076c00540dd81ba002a111c2d30015047e08f800a837b088c0de43b784461ffa1dac2231781073e0e7800a8767178400543b189c2002a1d2c47100150a0e141800a87470edc00543978b82002a1c6c56700150e165e1800a8707308c005437b93b6002a1b6ca59001508ae115800a80d3088c0344217842e002a10ac21500150d6e11185d085eb170c005426f84de002a13ac22304e90886111822085d3172400542d58b96002a168c22305a909162e3800a846308c400541d983b2002a0eac1d5001506fe31084fa812b16f45a881be80ab015404a419988f6133a07fc07f033203fa121c47708322d5c44d872d0679058e121824514cd05860b18160859f023408b821300c201ec15a86ef0d7d0b0e018878e84ff18d45844133844e16dc09d82c2815b04cc056813484e3185c5a6827084b7123428842418c4606c210cc0cd0361081e103829483ef303433681e1086906c60d88755059e06c43aa82cd0ea60b4400581f7132e1d9a0fbc1b10eaa0b343a9827b04160864144841d0c3a23a462b81f713661db42a986870cc908660d88755059a1d4c13d808903ee1db414982950d0e0c1c0e380bf13d625ec3ac82f506d2256c62241f78c7208620d8c1b10ea602240c7832704c60b920eec41f04be0e920d8c27b01121c3c3ab818f064e0c8c14a823b05be034c062825b00161c3c3ab82670452159c3b3408981120c64156876d02bb05f43aa41418976133a09bc1dd0361022617481f7026e1994166820b12fe1d4c1688767001616c4044413785d207dc3878757059a0b4432e8753001609ec0ae876d041e1d9c2e285bf188a0fd40a0887b052a1d440e681c9146a03143988699026e1b3411f807d03c627d2107c2d104fd05762d0808984f61c3c3ab824102ba265c43d82950ece071c0e681c9017e28d4062820f0d321d6c1e6857d04ca0222174c1f706de0b3e51a82cd110e1d4a0fbc1f7095a0dbc4f4876083ef0b3c3aa817d12fe1db433281f70b860d6a167c75502fa25fc3b6870f0eae0ba433285a106da31141fa837b0016171c16787670ea62e9c20482c1878a0b021bdc263131221640bd82d909a219fc1f78bc486db17142e5835b84fe1d9a174c4b1073e31120bec35b0ed605f40c5c2e9169d05f63ab870f06b61dac0be82eb064505f61ad876b0e1e1d5c0be818a86b70d6c387875710b2262417484e30942) (q (ReplayFast.packedGroup 6 0xc9c12f80390322199c5cf82fc81eb032c57340b980d6001408781970149000e00180cb156a02e2067c3f50041030628b80208117022c3f8873f0171022e0c38327030e032c4d5829505b208ec13b827902322b9c0898ab5011608a407082b90f2102e65cf818701960c9c0c8851713560a5412f827b0bd5029605c80a5048a021a052c2e5014902e60be802104821d443ab870f05ca17343a940a5814a0f6401089bd0f561c6c28b40a581960a5413d87ab0e36147204ec00500d6023c04440958632008201ec03b007a277c38b408f87920012041c42907520f341ef8699081e12543f5408197222dd45ca8b3507b901d63cc8877064e21e401181c9018a0f2a015c279142e28ea002c081005601d404a8011000a008403e8389013a023c3f080830ada1cac21182ed019d023e040802b00ea023c1928396811f00ac0408011071201d4002802100fa06e42b6872b014a0af43cd87e50e66023c0de81a90631023e015808100220e2403a8005004201f40dc856d0e560af43cd836b0e6620dc1db80fb011e1d8426184850f6a018414682a9017202cc096409d810200ac03a81f507560d6417483d1076e1d8403083a10aa203ec2424083800a008403e8081018211a40158011071201d41b58095063a020c363861d00de108c24d84410e56157c1d2839107260e3c1e78275013a270c00c4083800a008403e8081018211a40dc802b00220e2403a836b0f6a033c220872b0b02157c1c983cf04b2020c3cd8a7714ca088411540cf863a04543da809501020044002802100fa1f9439980a50846187414480cf0f3503060028021037200ac04080110712025403e87e50e660c7411981e9012e1cac3cd80a501821f84211861d051a1ed408a80cf811e20dc18c81a90719030603a801107560d641e8839b0abd01562d086088057201418e8005004202040c5857d002201f40c1805506f200dc2e9802b076a05642f9831905a60cba015c08100561e6c3f2873301e9015600280210102060c008836b0316033c3b084c300561e6c3f2873308f6030418c82d300aa059c3f040cf900a02040c18005004201f42be8181100a00ac3cd80810fca1ccc1fd80cf01eb0e3406040cf8f361f94399827915a60a4c3cc8af5019e07241fc402b8102060c0c58805012a0014010831d057a025c2b480f50ba606e41bc857d00560ed40ac88590be60c6416982d90b420f02015c18300220c941d88581151200ac2d08b0b0405062e4028005004201f4040818307ee15f40c0c37704c60c941d8800d0b01025618e80050042192c08a86730102082c41b87b50fca1ccc15d8394810320cc04080950aee056641b82630fca1ccc0ac4095812a0604419409581020014010879b13860c64151822c810302043b08833000a008404a879b03031f94399821e81830c4441b409580fa025c0cf844300ee016c1b682830e5502064198081106e0b9441b800500421f94399831d0f6a045418c81950646030443d8ad5030102060f88832800b1ccc3f2851702fa001431686510fca1ccc32a809503161e6c04082eb0641020600285b30b4a18b43f2873304ce17a43358a450061001618e80050f6a07e41da81fd02fa30dc04081f683fb07e418e83b5114907e600287b505ca20da0fbc94d0f35074e10b81fc800b20dc61b82e110b20e32001c00500061c8c0f88191030e032c4d5832713120a6c573823b03a61b241e641f1992626ea0f2c3e1004106fe31987ba835b120c16741ab93ce1eea0ccc615139d040e18e873f0fe20b343dd80270ece00243d0830310f2089411385f8817b106c1be84a3089501b6081841900da01bc05e844508d5064e2bf85c50b7e04820c2c60d0c2e18e40fb41678c8e06e40df416187761f5a0a9c4a311b1050625d81988217059c1628153021504e62b685ab011a0de2092c36f0b3904861b7837d1715045611687cc81f71e6c41b87330fca0c12073c0af0fa503963c783ad0f3502561d685f5106d01ce26e879c80a3058427c8b60805f016c0568bea804301cc13c802f0529007613c82970312046400e859501c6327407381cb009210ac34c869f0dfa0084354825b07fa0142024c0e704f20a5c11a804908c2072c1ff809507320d9c08a409583262e844ea402f805e032c3b6405589620502017c0fb030a21440f28839024207c409c885701ca01cc13c829310ee071c05f802f14760de402a80950c1a11a204ac07304f22e142258633077e2b8c3e040558242215c039827905260494347818510a207c409c8877017e04bc07089df035a079441c80e500aa008c3fe874b08b61c145c280a50d2a02540d540fb830a21440f28839024207c409c885701ca01cc13c8419128a0a4c43b8b85038e02fc3198153025e28ec3e083bf01f6321a0f2c12114a6215a0c2c1210bda215a092c12110ae03940398279027207c40f28061052a02fc0c2883903f21f6409284ad013507e603987fd0e960c420f8c12110ae03941be841083cb04e4039827916f60a520a8c36109b9049e1ae812701b2107459b41398242215c07280730ffa1d2c0d1844682430484428807304f21ff43a58139043e1f6209cc88d05b50486072807304f204e42df85c517d205441be8120827305440f2813901ca01cc13c837d07862df438281d715ee048450f41e5841604e40728665117a) (ReplayFast.packedGroup 6 0x1fc439f81198b6a148a081c1030fa609bc43b87d303e202fc06580d50ece20cc45d837d06620d5c0de410380ea213c3f8873f0621026e03a884f0bea1f4a03ac10301361f4c4e1809b0fa6000c3b381190f7609ec03a87a1024e2c3c44886e4824f194404d87d3018201d43d0815902321eec13d810304c6025432d80030ece1fc439f8327110e05ec05f885910f60b6416e82df039a07240fc85d3070217dc2f9880b07e60fec2d381270c7a0f7a08cc65101361f4c06080750f420a140c5854280eb026c3e9810304c61fc439f80748207026c3e980030ece1fc439f8103031e0b943dd827b11061e84018887b17620c9c14a826704be034c126885f10c21a5408c83df035e18ec2ec8591029a144a081c65101361f4c060865b00061d9c04a810310660dbc1be83c30afe0b9417a82d51886106c06784ab0367133c0cd814482070354172810281371fc439f809b030e0ab416d80270ece00243d08279007e20f41e48833083211dc0db82928237084c046807b008200dc0f68593042d026e04d8767059a26f43dd4103910e1eea04dc09b0206168400482cd18f61eec16d8663036620cc00487a10fe21cfc14a8bb1017e034c14981c90d321a7408d81bb00c2120c29241bb90162c3c50741b3859a002463d88688137040c16686630f76026c4de8766813700240d187a110ee02fc06a838110660df404d413b8962068c0a04103859a1eec13d810313761d9a081c1b3059a1eec08186410cca12b416d83f10b0e00243d0827b0fe21cfc4438bb101a60a0443d83e903921a6434e83cd07ca08fc09d814b10c106de43b81c70046072405f80c50d32313c07f86bd0bbe223c07941b3836e20ca081c1b710660b343dd827b0366310c26d86650cb60b6c14a80bf019606ec542876710162c3c1be83f7020506de166898d0f7506ce32182cd0f7609ec33284d310d220ca0a8c15903160aca0a7c1b3056104ee283813b0c7a0afa075c01100fa18241ad81b902fa00dc102837880e3064c0f88330805700243b589bd0b2a0f6c3df401f901e213c00f81510055011e0a7883680570044407858504da21043b5802b106e058420681370f4a03ac4ef8a7508be0dc41b980410dda01f436982a705ee19a40f1829f036d00ae19581c700061f5c08e8292803f213c40781e1012e1e9400f8841008e01c404b87a503da015410e84c3005501c60388055043a1212038c0970f4a0784023c0710ed5007e04b87a5109e1fe43a380f10ed6011c23a8479003e20da023c0970f4a00440f4824503c20922000c5770afa213c008880f008e08e43b5800103c207a404b87a500e2210423c824504930f5c127424588420e241a042398afa203c2bb884f02a3015441b80610aa2053e52587a481e305440a740018aee213c00885750afa203c1368841008e1dac00187d7026e04743d28001106e091c4ab810708b625dc5fa400181d6004420680d115b22354608837106e60104373807d0d720a9c1a982f713be000407840478afa203c2bb884f002215d4023826d108208e43b580030fae04dc64e87a484730044136884100aa08766368836808f15f44078577109e07840f680970f4a087402a8061011e1f5c36b89df01c2011a10ec76b043a000c3eb421d8ed604744dd401f843a007a022c0450dad08ae03d853e81af03043eb80d7023b09ec13c87bf08721e9206bc0d713761daa06bc84f01821f5c3fc874700121e9413c8877111a0a4c06b822281830304427811d0f7e08ac3a387f9081108ae16c82e7183d04763fc87470911030608e80af05ca030208ec73f0fe2055c62a87a10f760a14172822710b1030662a811080df10645a6811d0a0a030404686c7065201ba113c2d90a8508862cb811c82af0b9c0ab420583ca059c10141e782b208e20e2c05b037b074c0de8084801f003c54b41b582b2064c0fe417180fa18440c0817d069600da0a1c4750455047600d82270a0903f61ba893a80cf272c03380fd0a71019e03382450f8d019e4e581e701b62ef414e82c308a60364650837f06f2047406685430652019c0e282530b36085a08ec9cb03ce036c5de8ca1017e056415888ef031606cc08e87a9040a15d44b487d70cb6050c0da87d28287050c532843f02e20882122cca10dc903f607e811d050507fe0f3848300c20e0c0ff80fd16b60924157412d883211cc0b381e5025a1ad2120c4e701c2122a11dc5a10b6a0c942ae4239831607e2116c2390bed08ae20c801b0a0a0bbc0ba82258fee0892114c46d044f05d411241d983aa076439240a3880a028a112c66709ad085e33385e480431a0c01042038cf200820fec67d004107e633d802083ef118c01041f1862600820dcc1b9004107be281802083a70c2c01041bd861200820d9c315004106a618b8020833f1404010419783de00820cac3010041064e1838020832319d4010418b861e00820c3c687004101f603e802083031924010417d8c8e00820b3c6210041056631180208267192c010412d88ea228a093c5a7026501b6144806c82330cec0d9403b8076250a013c003004d045e1058192822b15f44e2410d881e0a9207dc64f10fd03d632681d28183023408b4005875a001205cc0050f99022e0868b27154d0156138812680730a4c32c81c700a9000e4d58187137a000c045898901721fe401c80c101ea)))) (q (q (ReplayFast.packedGroup 6 0x119a026c96100e901265cd80068057084c178858d1262061412040278e8e1fe4013876a804b1f0c38f802702b900760b38181033e07f200ac9d300e9001e085804900ea1fe43a38015004a001c00e802a800f0054041804d009209bc03a87f90e8e109c18e80250ed600243d28279009e071c0e881cb013208ac40783f717621a6435e86cd00ca03cc003822280cb078c0b1822c809f012400a8009008721e43d2401380fa004c0dc8042809b00540248837009a1dac012801500ea013c015c7a502b200aa027c7f90e8e0072026c0d500123252024c08305b60052022c03d009100ce23b809f189e03fc09a85df02621b5a010c06100f6008409a403180121e6a010c9d90bbe011200ac02101ce0052010c0151386009200bc0030ea100560268031004a01d402780150cb602940474015831e023c193832304b2097c13382d905ca044444382df10f602fc06980c50396005c00a80210a86025c3f1803301d1008638b87910581005626d84d30029005e03e865b077a0bd400981b90076085401086610486139c26a84a502d605d404b812f16c2120c3ca4015802e00544ee404f809a00940188075031e0b944d08110809b00c4043804c803b15dc065801c809b013c018802500ea01342298755017215dc3e1871f0cb601f417287a9000e1e3c0338097014e110c3e383f700ca12942e981b90bee17c447082590b4219940c88543177a00cc3f14065812e01f430c81470686049c0b9836d0109001e13d857710f22ec40e881cb0856001c38186d101520ffc03281e313be0a8407783e5016a0634164886106a102a62d185af0a8a14541f68bf880cb0fdc1ff85f90be2078c0bb85db13be115c032404d8062013c05c80750aee1d543e7847708320b0c3e1871f035a1f1c02687a910f621dc5d881d1039602fc35189f7089a1bb4353834501f901361d2804d11c2090a027c075004a013c3e1871f01a2012425f8c6d0b2a230c4e080c3162e0d3c0e584f0809303442bb8048809f009403a8755009e31b416140a7812e110c0ec86e4809f1c7c3e1875504f231ac02787c7097e31b406a843307aa1f3a027c5770692032458c810d022a072c21589f70a2a1a9c027404d85ea03d2018c0f9000603e4012807502161dac26c811f0f4a00c418d81590ff21d1c04b804d0f7e09ec443824d10f6071c0e58109015602a4053821108ba18ac273820303fa095c0d481cf0331042e012835500e90426126842b03b903e6012807506aa1f5a07ac1b901e901c630b8419034100960128071015f083c03a40998aee01d2038c02503e202bc0c9810900e2177c0fb8099036902be03a80af0216009407c81f104de0b2c19881a302a5042e01280f9037a065416c87a5021605440a9c2d70ed5054623d81c102bd042e3d28841181e026c0858a4b106d053e0ed8b2a81f3009403a80f9165e0b2a090c9690ea5042e0d2837d005d03e660d811080d70604251841b02a626dc0a284aa807701f40be81b903f100a623981e5025a042c267402580ea053c01280290cb602542bf85a1007601ac4da808880d70dbc1be82630aee26240bd8a9b099100ee32d80a50cb602542bf82d505ea0b9401d4029829e000c03a80290ed61c3c2094029829e01ac012837d00ea109c09087a502b21fe43a38409174e0b644bd82c10f7e0c341428151080603e40144121804a0df403a825112c2274c1a285ff095a25dc228406b829e01d4035811f8e8e1fe410f406b804a0df403a825113a6285c46d403b8242033c0ce8730804b01d4057803b029e02e40358089012a196c03a811f02b200c4229840d18c21aec0128a15069a035462884b7110e0a5456b81cb0a0e044413b8587061a062c2f181e6823f02e401d8a4b01aa221c172878c8077020c01d4103820601d2041c0af00e900ee01d814f017201d40358082807701d40a7803b08a600c40d78103017100ee05c806b0076020e081809a807706cc01881030076203c02cc06100b231440e3811e80771aec3fc8c610aee10340ac829d0692267c4d48baf0522025c215804d0f7e06ac2bb8349175e072c4cf8291004a1aec630806b0a9614ac2fd84a502aa174c01d85f30be224f4133825f07e6020a0d9c103035f1d1c3fc821f0f4901662618059006106ae28a85450922181a0cccc030109053e03a80af029d049e0ac8126829f053c3eb80950cb606642bf82e5034e033c398819d05ae1d520cec36f06fa0f0c0d94199829e1f5c05c8199010e1d520ccc14f0fae01d406a8a4b0f1e0b0c2068a15086212b41a487c7012a196c33282310dc9053e03a871f0825049e0f5814e8207132c4e9409b81121daa03ac103013601d44278bed00ea213c04d82cb0355040e03a884f013613143e9818f056e2f4204dc09b020601d442787f10e7e049c3e980090ece032c5058bb1052a133425c827b04fa1eec14d850d0595049e0d7809b8f42049c3d08075109e040c04d827905961eec17888f510ee05345344109832607c40048159033a15c40f588df0562066414481b503ca0422026c18b0099040e08181b70fa600243b380cb037e01d4352884e837f040c0db87d300121d9c0ddc2cb05ad06de08181af80ea213c001876714a620cc1be81af00ea213c3f8873f17ba089c16341af80ea213c13b861b050a06fc5c241038f42040c093c075109e) (q (ReplayFast.packedGroup 6 0xd943d580c1074a016403880fb066501ee01c8791147e03a2033c03917561d5a01cc6510072018e51f8751038e2aca01cc039002a01ec026c0a500fa0044060807100c6019c0f4804d08b60cf40408379046604b40b880b70c390206060807d0022026c01b401b83e20294060801a80f700e400a80a500fa0044060807100c601640f481810836008425180cf11ee0ee2027c1f100fa0044060807100b2060420d80210946033c36381fd0956074c024c0bb028900e600a80390e2e1d4402780f90091013e5ca83ee809302943ca807d0afa0fdc079800d01d5010e3cc8080807309e426280c10071005602180150f4a1d1c0ab87d68087009c00a87a5009e01240e3804280931e9450b87a5018202f405281a306fa09e400880d300ce01240418593147604e409782010eee03dc2ef404f807e210423b808d00f6203c00083f7142e013a03dc22100f5013e23b84190bce1134550804e8137030400880ab00ce164c026835a80b3019c04d8082804f009c02c40f181560034033402782da009a074c93f0b4202aa013c02700b31e945cf876a8063193c074400f8106003c02c8030800f08ec003401f81e2001a004c009003d040608b800681fb041400340398072001a006c00d000d03b6076800680ab015400340f9864a001a005c00b000d03d61c6800681e70ecc00340ef86f6001a075c3b1000d03a610d800681cf091c003405d80ba001a071c50b000d00d601a800681c3082c00340db857a001a06bc13f000d0246048800680af015c00340d38c12001a064c551000d031e1c48006818b052400340c383ea001a060c183000d02d62938006815f15a400340ab8b02001a008c011000d02a61968006814f15cc00340a58656001a04fc563000d014e029800681370e5c00340998386001a049cb7d000d023e5448006810f25140034083943e001a03dc3eb000d01d6220800680e72c34003407192ae001a037c5bf000d019e2af800680cb075c003405985d2001a028c5c5000d01361b1800680930da400340458ab6001a019c55d000d00c62b080068057001c06681370201009e0038bc7076500960038183064a09bc10481c5066100860c080cf0946106c0f9401b800e00442af836301d500560038011030608ec49f40098a7a001e01280210f86006c00380090ead001e01280210f860cec19c8015000e2eac3fc835f059a1eaa00dc02500421e4400d87570f8601143f28007002a00fc01387e8803700940108007002a1e4401f87e9008a1f9419a83370b2a038404c801b17de1f6a012c007009a0302010c045004a008405c8031002a01140108025000e00fc417802b100a0fdc03a80990e6601444b980490a2a1ba41ba83870a9221e2015c0450172020c23e806100ce084c03d839c804300ac01280210e3e0a7400a8007010603341618097014e114c3e3855902fd00ae010800900490086010871f0f1e01943eb809f00b21ea2010c025005601bc00a80070106026438b80210f2a05fc3ce841900e200cc63d89768043120c033802101b20e12038c083074a106404681ad048600cc60580db08de0aa2037c02b00ea00f402c809f0221016600382790106081a013c015000e020c03a841908ee023401384150066044406d80d9074a0cfc0278242805700540038a1d01ad009e00a800700ea01bc0158110804b00540038059004a009c10c82cd05ad009e0038015143a009a02cc015000e01640124049802a0fdc003803f010617c4024826880b3020c16d8015000e016450e876a80b30054003807503122eac06587470f4a09e414b811309d608d4071857710c201c2024c5d5174200541fb8075071604541ba834705f1011600a80750092011414e80d1097e2aa4461859513820d3c58b8a2e808b01240038075002a109c61b80590f860114072405980b2012408784271345016604182db002a01d40248103008a1e92024c00700ea00542bb84bf07d22c140638427186e100406a8c6d15a227240ad8049053a0e7c2148ac7022210e4161815c809301d42bb8015000e12fc06a89c902b610cc1a28ad118da267420083e9160a031c01e8b67085219b417b875100e61e5200ac007002a012402c804d106d0166057805880ff1e6c03cca3510ed005608180150136016404181ba802b01fc00a8059010601e203fc0590106132c03cc00914960b6c3d2406784de08aa02cc0490172019c06a887700b101c603a81cb000e10ac34c85070a2a175413f8abf0be2024c1f14059800e01d40248c370172020c3c782c3133e01643e34067800e012461b80b90106057452987d7137a0b943d44049800e01d402480671736001c0478107010603043eb836f078613a439281d5013e1ea40ff87250f1e21dc05f832916720a1a033c00700ea2e6c047800701821f5c043815c8093029404780750092001c587837d010603043eb836f05ca1ea4055800701821f5c1b7808306fa02a417280670806112c54280cd012e01e403f81290afe2dbc03840ab800e01d4563827b0c721f1c38f87c30f1e0bc414c89310b1a0de43e78abd08aa061427984590c0e13d44cc8547070d02a604181a70836053a047c0750092023a052c00700ea02945cd80c0814b019404787d70136021e0418086813f020c172408f800e020c16d80d6809b18b40264065809201d2027ca250452) (ReplayFast.packedGroup 5 0x13240a0826b005e2f9a007c00f0006000402a8c7b004201bc00a801b0e2e1e443ce87950afa05fa00dc03f100e1edc0fd8295029605344d6401581820384008808d0246005414780650035008605581c7046d005600080d908ee023400a401b8ada07a400bc2170496080200aca3101fe0892007c2cd0005003607a80038012000a003c1ed0169000e00182d1000d000e0038003026601f400880c100e2003404d81b900ca116c30e86c7051a020c1d7835b00890036008803700020154038856d001e0de2003c0070f4a1fe43a38003002a1efc2e6800d0fad00560018016800f000c00380148033106c07d8031010e0ee200ac00106fa01f40088055018203e400a80ef00b2106c0c080cf094601ac255807702ca0f9c00c40078006003400b80110182001c01e886b0f521e343d58042802f01f400ac011018201c407c80eb074a016407d833c8027033c25184ce801f1bd4091400d80fa000400880c100e203e413780590412080420d818100b607b40f4861d037a021436b83b9017602dc0f781788013002400040038002000c004c0fd00aa0002001c0150f2209e44e8400180020034001800f0ed6002400080ed02660482001c0090002000c00780170fae03b409989690f51003e00b80090002004404b80c101da03e40098181001d00260008009001b038407640098002002400080030036033404b80db018203a405780ed00ea16645e380cd0022038c022800d06f1006e01587d6802f00ac000400d80da020a004c02b02b9000601c80010ff21d5c3c8800d00120dbc04a802910cd003600080390ff2005c000879100721fe419a8337007e1fa40a1820d0fb50006006807d002200040708009011202542bf805100de000c01a82cd10e2033c01081fd0e6205bc024400980121d4403e801b0eb60fdc2be8879038e009a00dc011018201c43a882790186039c14a8759017e015a004c07d0012032c43b829b0f2a071c1fb857d004d002600880c100e2029407381c708b60a4c13b805c8003003401c876b0f4a000c13c87d700020024448801a801303e401c876b0006013c3eb400180721e9413c800d00fa0024407800100970fdc448802781820044078400986fe0022006c027001a005a019c36f01c6035c08380c300de2e2a00bc089173e005c065878f052a0b3463d400d80c6030400880a5013e00cc02587510eb600fc2be83f7001a1d8a025c09f0182004401985a1068a029401e8b9f0f2a032c2be83f7022a0a5457d823d009617fc13e843d07f100d601a878e801b0234006403980721e4451f808100f6019c328804c810301ec03e80390f2203e419d83390022))) (q (q (ReplayFast.packedGroup 4 0x1b6405c40098016294c0b6826f01f2030400080110f36002403c400b82da002c529800100fd002606e808e80070004004800300022e22001c003001e09e403e800100260f24006401380020b8c00386d700fa000400880c7003e0184009812b01be02c4059805c8027061c070808b03a605d40fe400f8002003c3cd8a530f49003e525800e800f01f40cb8006801f000441b827900021ccc3f2800f172a0a541498023176205a2007c0010596279c3da4009879202e2001c3c900021e6c1178279011a000c004800d900a15f4025400380021e6c13c80028013004408d4003912202aa000c00900060004008800d00fa00541be80950202004c0678019033601aa006c00f00060054019800d06f200041b7837d01260f0c00880c1002e006c05580a90dc2011200bc0c1077a0ee404881e900ca005a006c00100060dbc00680e10022048c121828b04c1006e028806f014100560068003001e270c01a400f800600040078187002a0df40d180130201005600780150006061c03e800d01c200040088055018201c41668379014e01040348037080e095413981b9037a021443881ef03f90056007800108ee10640438003030e01f400680e100aa030416680a7080e01a413981bd003a00ec438400f80060004007836f06fa00cc15681a30202) (ReplayFast.packedGroup 3 0x177c009800b013201bc43884b1019e014c1dc842311ee0172009c0c700d2017c051400f812a01f407081fd0076033c438400980120004072800d949602e2005c06500e500260018005055a000407080110182029c00481a3059a002c04c806f001a1e6c556878d01aa04ec06281df0f39003603781a3055a292c0708001024a1f843da814105e20de40c2802c8017000400880c7090a01841c080ad01bd002600180050112032c5cf8887059a1e32002c0050002011c00180090002294c3cd400994a600043f287330232000405c80070ae207c40128078800b00240008837000a1f5c06a811d0529002600080050012)) (q (ReplayFast.packedGroup 2 0x1c004c0fd00c20322003c001000a02e45298160800b00ac001c003000a0024003809501ea000405c800b00fa0384006878f01aa098c190829505b209dc0fe803b019e3242006c0010019001e00180050012001a005c0e100a204f2003c2db012a01f407080010022030400380a70ae20b3400781d3037a) (ReplayFast.packedGroup 1 0x180090002001c00180cd013a06c400280b901a226f43d4828500ba102c218834512ca071c04f40078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368752 : (runProg 6 (evenMask 217) (s2368752,get4 s2368752 0) p2368752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h30 h44 h51 h56 h58 h59 h60 h64 h84 h90 h92 h94 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2368752 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4103,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u84 Z1018 84) u92 92),Z2048,(R u57 Z2926 57)⟩,⟨(R u71 Z331 71),(R u57 Z1248 57),Z2262,Z3262⟩,⟨Z529,Z1583,Z2420,Z3820⟩,⟨Z764,Z1824,(R u84 Z2677 84),Z4009⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4121,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1073 u69 69),(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨(R u71 Z370 71),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3325⟩,⟨Z577,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2483,Z3910⟩,⟨Z802,Z1870,Z2753,Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4145,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1145 7),Z2154,(R u121 Z3136 121)⟩,⟨(R u26 Z443 26),(R (R Z1471 u30 30) u157 157),Z2343,Z3443⟩,⟨Z637,(R u101 (R u65 Z1703 65) 101),Z2545,Z3928⟩,⟨(R u65 Z851 65),(R u37 Z1906 37),Z2786,Z4064⟩⟩,⟨⟨(R u84 Z187 84),Z1196,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u94 Z3200 94)⟩,⟨Z493,Z1557,(R Z2378 u78 78),Z3632⟩,⟨(R u7 Z723 7),Z1754,(R Z2592 u122 122),Z3951⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),Z2850,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u84 Z1022 84) u92 92),(R Z2060 u120 120),(R u121 Z2935 121)⟩,⟨(R u7 Z339 7),(R u121 Z1277 121),(R Z2274 u124 124),Z3300⟩,⟨Z541,Z1588,Z2434,Z3854⟩,⟨(R u14 Z771 14),(R (R Z1842 u44 44) u164 164),(R u37 Z2712 37),Z4015⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4129,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1088,Z2126,(R u121 Z3041 121)⟩,⟨(R u1 Z392 1),Z1378,(R u101 Z2322 101),Z3352⟩,⟨Z585,(R u94 Z1634 94),Z2487,Z3914⟩,⟨(R Z808 u78 78),(R u37 Z1885 37),Z2758,Z4050⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,(R u71 Z1163 71),(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨(R u26 Z450 26),Z1499,(R u14 Z2347 14),Z3489⟩,⟨(R (R Z649 u69 69) u78 78),Z1726,Z2560,Z3936⟩,⟨(R u26 Z869 26),(R u37 Z1911 37),Z2798,Z4068⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1203 u20 20),Z2218,Z3227⟩,⟨Z500,Z1562,Z2383,Z3645⟩,⟨(R u71 Z739 71),Z1758,Z2641,(R Z3955 u51 51)⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1997 71) 101),(R u56 Z2863 56),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4113,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1046 u5 5),(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨(R u7 Z343 7),(R u26 Z1296 26),(R u37 Z2284 37),(R (R Z3315 u120 120) u124 124)⟩,⟨(R (R Z567 u28 28) u140 140),Z1594,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3896⟩,⟨Z775,Z1846,(R Z2722 u181 181),Z4036⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4133,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 Z1120 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u65 Z421 65),(R Z1389 u92 92),Z2332,Z3382⟩,⟨(R Z596 u92 92),(R Z1657 u92 92),(R u121 Z2516 121),Z3920⟩,⟨(R u1 Z819 1),(R u101 Z1891 101),(R u56 Z2766 56),Z4054⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4157,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1171 71),(R Z2169 u122 122),Z3158⟩,⟨(R u26 Z456 26),(R u94 Z1541 94),Z2358,Z3505⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1734,(R (R Z2567 u58 58) u178 178),Z3943⟩,⟨(R u26 Z884 26),(R u101 Z1934 101),(R Z2803 u120 120),Z4072⟩⟩,⟨⟨(R u7 Z316 7),(R u84 Z1220 84),Z2222,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z514,Z1566,Z2392,Z3663⟩,⟨(R u71 Z746 71),Z1765,Z2645,Z4001⟩,⟨Z958,Z2022,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4117,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1060,(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨(R u71 Z366 71),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u101 Z2304 101),Z3319⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1603,Z2471,Z3906⟩,⟨Z790,Z1866,(R u101 Z2740 101),Z4040⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1135 7),Z2147,(R u57 Z3118 57)⟩,⟨(R u65 Z428 65),Z1393,(R u14 Z2339 14),Z3388⟩,⟨(R u14 Z602 14),(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3924⟩,⟨(R u1 Z830 1),(R u101 Z1898 101),Z2770,Z4058⟩⟩,⟨⟨(R u84 Z183 84),Z1182,Z2188,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z470,Z1553,Z2369,Z3525⟩,⟨(R u7 Z713 7),Z1750,Z2580,Z3947⟩,⟨(R u84 Z902 84),(R u101 Z1939 101),Z2821,Z4078⟩⟩,⟨⟨(R u71 Z321 71),(R u57 (R u26 Z1239 26) 57),Z2254,Z3258⟩,⟨Z522,Z1572,Z2409,Z3703⟩,⟨Z754,Z1813,(R u56 Z2659 56),Z4005⟩,⟨(R u84 Z1002 84),Z2029,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4104,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z1019 84),Z2052,(R u57 Z2927 57)⟩,⟨(R u71 Z332 71),(R u57 Z1253 57),Z2264,Z3263⟩,⟨Z535,Z1584,Z2424,Z3821⟩,⟨Z765,Z1830,(R u84 Z2683 84),Z4010⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4122 u51 51),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨Z386,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3327⟩,⟨Z579,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2484,Z3911⟩,⟨Z803,(R u37 Z1873 37),(R u56 Z2754 56),(R Z4045 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4146,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1148 7),Z2156,(R u121 Z3137 121)⟩,⟨Z444,(R (R Z1472 u30 30) u157 157),(R u14 Z2344 14),Z3445⟩,⟨Z644,(R u101 (R u65 Z1704 65) 101),Z2547,(R Z3929 u51 51)⟩,⟨(R u65 Z853 65),(R u37 Z1907 37),Z2788,Z4065⟩⟩,⟨⟨Z189,(R u56 Z1197 56),Z2198,(R u94 Z3204 94)⟩,⟨Z496,Z1558,(R Z2379 u78 78),Z3633⟩,⟨(R u7 Z725 7),Z1755,(R Z2593 u122 122),Z3952⟩,⟨(R (R Z940 u20 20) u51 51),(R u37 (R u7 Z1973 7) 37),(R Z2855 u120 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,Z2064,(R u121 Z2936 121)⟩,⟨(R u7 Z340 7),(R u121 Z1279 121),Z2276,Z3306⟩,⟨Z544,Z1589,Z2435,Z3866⟩,⟨(R u14 Z772 14),(R (R Z1843 u44 44) u164 164),(R u37 Z2714 37),Z4016⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1106,Z2135,Z3105⟩,⟨(R u1 Z396 1),Z1379,Z2325,Z3353⟩,⟨(R Z593 u92 92),(R u94 Z1635 94),Z2488,Z3916⟩,⟨Z811,(R u37 (R Z1888 u5 5) 37),Z2762,Z4051⟩⟩,⟨⟨⟨Z156,Z4152,Z156,Z156⟩,(R u71 Z1165 71),(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨(R u26 (R u14 Z452 14) 26),(R u94 Z1528 94),(R u14 Z2348 14),Z3491⟩,⟨(R u14 Z653 14),Z1728,(R (R Z2562 u58 58) u178 178),Z3937⟩,⟨(R u26 Z873 26),(R u37 Z1913 37),Z2799,Z4069⟩⟩,⟨⟨(R u7 Z305 7),(R u84 Z1209 84),Z2219,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z503,Z1563,Z2385,Z3649⟩,⟨(R u71 Z740 71),Z1760,Z2642,Z3958⟩,⟨(R u84 Z948 84),(R u101 (R u71 Z1999 71) 101),(R u56 Z2865 56),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4114,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨(R u7 Z344 7),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),(R (R Z3316 u120 120) u124 124)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1595,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨Z776,Z1848,(R u101 Z2729 101),Z4037⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1125,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u65 Z422 65),(R Z1390 u92 92),(R u14 Z2333 14),Z3384⟩,⟨(R Z597 u92 92),Z1659,(R u121 Z2519 121),Z3921⟩,⟨(R u1 Z821 1),(R u101 Z1892 101),(R u56 Z2767 56),Z4055⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4160 u51 51),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1172 71),Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u26 (R u14 Z457 14) 26),(R u94 (R (R Z1547 u78 78) u90 90) 94),Z2361,Z3506⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1735,Z2573,Z3944⟩,⟨(R Z887 u20 20),(R u101 Z1936 101),Z2806,Z4073⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u84 Z1225 84),Z2250,Z3239⟩,⟨Z515,Z1568,Z2394,Z3665⟩,⟨(R u71 Z748 71),(R Z1788 u51 51),Z2646,Z4002⟩,⟨Z961,(R u56 Z2023 56),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4092⟩⟩⟩,⟨⟨⟨⟨Z35,Z4118,Z35,Z35⟩,Z1067,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨(R u71 Z367 71),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2307 101),Z3321⟩,⟨Z573,Z1605,Z2472,Z3907⟩,⟨Z791,Z1867,(R u101 Z2742 101),Z4041⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1137 7),Z2148,(R u57 Z3123 57)⟩,⟨(R u65 Z430 65),(R (R Z1468 u30 30) u157 157),Z2340,Z3390⟩,⟨(R u14 Z605 14),(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121),Z3925⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),Z2771,Z4059⟩⟩,⟨⟨(R u84 Z184 84),Z1184,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u94 Z3188 94)⟩,⟨Z481,Z1554,Z2372,Z3545⟩,⟨(R u7 Z714 7),Z1751,(R Z2588 u122 122),Z3948⟩,⟨(R u84 Z903 84),(R u101 Z1941 101),(R Z2832 u51 51),Z4079⟩⟩,⟨⟨(R u71 Z327 71),(R u57 (R u26 Z1242 26) 57),Z2256,Z3259⟩,⟨Z523,Z1574,Z2411,Z3750⟩,⟨Z758,Z1814,(R u60 Z2661 60),Z4006⟩,⟨(R u84 Z1003 84),(R u56 Z2030 56),(R u57 Z2923 57),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4105,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R u84 Z1020 84) u92 92),Z2055,(R u57 Z2928 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1274 121),Z2267,Z3293⟩,⟨Z538,Z1585,Z2430,Z3823⟩,⟨Z768,Z1831,(R u84 Z2689 84),Z4011⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4123 u51 51),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1077,Z2112,(R u121 Z3039 121)⟩,⟨Z387,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3328⟩,⟨Z581,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2485,Z3912⟩,⟨Z804,(R u37 Z1879 37),(R u56 Z2755 56),Z4048⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4147,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1149 7),Z2158,(R u121 Z3138 121)⟩,⟨(R u26 (R u14 Z446 14) 26),(R u94 Z1474 94),(R u14 Z2345 14),Z3446⟩,⟨(R (R Z646 u69 69) u78 78),Z1712,Z2548,(R Z3930 u51 51)⟩,⟨Z859,(R u37 Z1909 37),Z2796,Z4066⟩⟩,⟨⟨(R Z270 u5 5),(R u56 Z1198 56),Z2211,(R Z3205 u122 122)⟩,⟨Z497,Z1559,(R Z2381 u78 78),Z3641⟩,⟨(R u71 Z733 71),Z1756,Z2626,Z3953⟩,⟨(R u84 Z944 84),(R u37 (R u7 Z1974 7) 37),(R Z2856 u120 120),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4109 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨(R u7 Z341 7),(R u121 Z1280 121),(R u37 Z2278 37),(R (R Z3311 u120 120) u124 124)⟩,⟨Z545,Z1590,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u14 Z773 14),(R (R Z1844 u44 44) u164 164),(R u37 Z2716 37),Z4034⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u94 Z1117 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u65 Z415 65),Z1386,Z2329,Z3372⟩,⟨Z594,(R u94 Z1636 94),(R u57 Z2493 57),Z3918⟩,⟨(R u1 Z814 1),(R u101 Z1889 101),(R u56 Z2764 56),Z4052⟩⟩,⟨⟨⟨Z159,(R Z4153 u51 51),Z159,Z159⟩,(R u71 Z1167 71),(R Z2167 u122 122),(R u121 Z3149 121)⟩,⟨(R u14 Z453 14),(R u94 Z1530 94),(R u14 Z2349 14),Z3500⟩,⟨(R u14 Z659 14),Z1729,(R (R Z2563 u58 58) u178 178),Z3938⟩,⟨(R u26 Z881 26),(R u101 Z1932 101),(R Z2800 u120 120),Z4070⟩⟩,⟨⟨(R u7 Z306 7),(R u84 Z1213 84),Z2220,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z509,Z1564,Z2388,Z3651⟩,⟨(R u71 Z742 71),Z1761,Z2643,Z3959⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z2000 71) 101),(R u56 Z2869 56),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1056,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨(R u71 Z361 71),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3317⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1597,Z2464,Z3902⟩,⟨Z777,Z1850,(R u101 Z2732 101),Z4038⟩⟩,⟨⟨⟨Z87,(R Z4135 u51 51),Z87,Z87⟩,Z1129,Z2144,(R u57 Z3116 57)⟩,⟨(R u65 Z424 65),(R Z1391 u92 92),Z2335,Z3385⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3922⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),(R u56 Z2768 56),Z4056⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4161 u51 51),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1174 71),Z2183,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 (R u14 Z459 14) 26),(R u94 (R (R Z1551 u78 78) u90 90) 94),Z2366,Z3519⟩,⟨(R u7 Z707 7),Z1737,Z2577,Z3945⟩,⟨(R u84 Z891 84),(R u101 Z1937 101),(R u56 Z2808 56),(R Z4074 u51 51)⟩⟩,⟨⟨(R u71 Z319 71),(R Z1232 u120 120),Z2251,Z3246⟩,⟨Z519,Z1569,Z2401,Z3670⟩,⟨(R u71 Z749 71),(R Z1791 u51 51),Z2647,Z4003⟩,⟨Z969,(R u56 Z2025 56),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4093 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1070 u69 69),(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z368 71),Z1341,(R u101 Z2310 101),Z3322⟩,⟨Z574,Z1606,Z2478,Z3908⟩,⟨Z794,Z1868,(R u101 Z2746 101),Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4141,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1139 7),Z2150,(R u57 Z3124 57)⟩,⟨Z436,(R (R Z1469 u30 30) u157 157),Z2341,Z3424⟩,⟨(R u14 Z609 14),(R u101 (R u65 Z1692 65) 101),Z2541,Z3926⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),Z2773,(R Z4060 u51 51)⟩⟩,⟨⟨Z185,(R u56 Z1186 56),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u94 Z3193 94)⟩,⟨(R (R Z487 u78 78) u90 90),Z1555,Z2376,Z3610⟩,⟨(R u7 Z720 7),Z1752,(R Z2589 u122 122),Z3949⟩,⟨(R u84 Z906 84),Z1958,Z2843,Z4080⟩⟩,⟨⟨(R u71 Z328 71),(R u57 (R u26 Z1244 26) 57),Z2258,Z3260⟩,⟨Z525,Z1579,Z2414,Z3753⟩,⟨(R u14 Z761 14),Z1817,(R u60 (R u56 Z2664 56) 60),Z4007⟩,⟨(R u84 Z1012 84),(R u56 Z2031 56),(R u57 Z2924 57),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4106,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u84 Z1021 84) u92 92),(R Z2058 u120 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z334,(R u121 Z1276 121),(R Z2270 u124 124),Z3294⟩,⟨Z540,Z1586,Z2432,Z3825⟩,⟨(R u14 Z770 14),(R (R Z1839 u44 44) u164 164),Z2700,(R Z4012 u51 51)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4128,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1083,Z2117,(R u121 Z3040 121)⟩,⟨(R u1 Z389 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3351⟩,⟨Z583,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2486,Z3913⟩,⟨(R Z805 u78 78),(R u37 Z1880 37),(R u56 Z2757 56),Z4049⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4148 u51 51),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),Z2161,(R u121 Z3142 121)⟩,⟨(R u14 Z447 14),(R u94 Z1475 94),Z2346,Z3488⟩,⟨(R (R Z647 u69 69) u78 78),Z1724,Z2551,Z3935⟩,⟨Z864,(R u37 Z1910 37),Z2797,Z4067⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u56 Z1202 56),Z2217,Z3211⟩,⟨Z499,Z1560,Z2382,Z3644⟩,⟨(R u71 Z736 71),Z1757,Z2639,Z3954⟩,⟨(R u84 Z945 84),(R u101 (R u71 Z1988 71) 101),(R Z2857 u120 120),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨(R u7 Z342 7),(R Z1282 u90 90),(R u37 Z2281 37),(R (R Z3312 u120 120) u124 124)⟩,⟨Z546,Z1592,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3895⟩,⟨(R u14 Z774 14),Z1845,(R u37 Z2719 37),Z4035⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u94 Z1119 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨(R u65 Z418 65),(R Z1388 u92 92),Z2330,Z3373⟩,⟨(R Z595 u92 92),(R u94 Z1646 94),(R u57 Z2497 57),Z3919⟩,⟨(R u1 Z817 1),(R u101 Z1890 101),(R u56 Z2765 56),Z4053⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4156,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1169 71),(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨(R u26 Z454 26),(R u94 Z1535 94),Z2356,Z3501⟩,⟨(R u14 Z665 14),Z1732,(R (R Z2565 u58 58) u178 178),Z3941⟩,⟨(R u26 Z882 26),(R u101 Z1933 101),(R Z2802 u120 120),Z4071⟩⟩,⟨⟨(R u7 Z315 7),(R u84 Z1219 84),Z2221,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1565,Z2389,Z3661⟩,⟨(R u71 Z745 71),Z1763,Z2644,Z4000⟩,⟨(R u84 Z952 84),Z2011,(R u56 Z2875 56),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1058,Z2086,(R u121 Z2942 121)⟩,⟨(R u71 Z365 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3318⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1598,Z2470,Z3905⟩,⟨Z778,Z1857,(R u101 Z2736 101),Z4039⟩⟩,⟨⟨⟨Z88,Z4138,Z88,Z88⟩,(R u7 Z1132 7),Z2145,(R u57 Z3117 57)⟩,⟨(R u65 Z427 65),(R Z1392 u92 92),(R u14 Z2336 14),Z3386⟩,⟨Z599,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3923⟩,⟨(R u1 Z827 1),(R u101 Z1896 101),(R u56 Z2769 56),Z4057⟩⟩,⟨⟨⟨Z182,Z4167,Z182,Z182⟩,(R u71 Z1175 71),Z2185,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z460 26),(R u94 (R (R Z1552 u78 78) u90 90) 94),Z2367,Z3524⟩,⟨(R u7 Z710 7),Z1749,Z2579,Z3946⟩,⟨(R u84 Z894 84),(R u101 Z1938 101),(R u56 Z2815 56),Z4077⟩⟩,⟨⟨(R u71 Z320 71),Z1235,Z2253,Z3256⟩,⟨Z520,Z1571,Z2408,Z3691⟩,⟨(R u71 Z751 71),Z1799,(R u60 (R u56 Z2658 56) 60),Z4004⟩,⟨(R u84 Z999 84),(R u56 Z2028 56),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4094 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4120,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1072 u69 69),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨(R u71 Z369 71),Z1352,(R u101 Z2311 101),Z3323⟩,⟨Z576,Z1614,Z2482,Z3909⟩,⟨Z801,Z1869,Z2748,Z4043⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4142 u51 51),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1141 7),Z2152,(R u121 Z3132 121)⟩,⟨Z440,(R (R Z1470 u30 30) u157 157),(R u14 Z2342 14),Z3427⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1698 65) 101),Z2542,Z3927⟩,⟨(R u65 Z849 65),(R u101 (R Z1904 u69 69) 101),Z2784,Z4063⟩⟩,⟨⟨(R u84 Z186 84),(R u56 Z1191 56),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u94 Z3199 94)⟩,⟨(R (R Z491 u78 78) u90 90),Z1556,(R Z2377 u78 78),Z3613⟩,⟨(R u7 Z722 7),Z1753,(R Z2591 u122 122),Z3950⟩,⟨(R Z915 u90 90),(R u37 (R u7 Z1962 7) 37),Z2845,Z4082⟩⟩,⟨⟨(R u71 Z330 71),(R u57 (R u26 Z1245 26) 57),Z2260,Z3261⟩,⟨Z526,Z1580,Z2418,Z3756⟩,⟨(R u14 Z762 14),Z1818,Z2676,Z4008⟩,⟨(R (R u84 Z1017 84) u92 92),Z2033,(R u57 Z2925 57),Z4102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368752 ok2368752)
