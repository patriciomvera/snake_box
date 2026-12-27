import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2292763 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123157516910646) (lf 155653) (lf 155653)) (lf 106113677910169) (lf 128106595147913) (lf 140203907735727)) (node (lf 112711552868493) (lf 1384489) (lf 6107619411) (lf 69827176611934)) (node (lf 117108525670547) (lf 11216124835161333678096) (lf 69825364451359) (lf 3195197)) (node (lf 1270031589472165906) (lf 12953510063) (lf 860263) (lf 126454038577176))) (node (node (node (lf 2483101701) (lf 1695939) (lf 2483101701) (lf 2483101701)) (lf 1335331) (lf 1925325) (lf 132507192107185)) (node (lf 1433745) (lf 8560118005452542083208) (lf 122610110881991) (lf 3187075)) (node (lf 47830433718291) (lf 132504104607889) (lf 6510329936) (lf 3342667)) (node (lf 86322065875085) (lf 4362567712) (lf 7047028777) (lf 131951865233436))) (node (node (node (lf 7231862348606289805445) (lf 14228774996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517145063587) (lf 15906611405) (lf 1007667)) (node (lf 10805715085) (lf 130303739125901) (lf 123709622395033) (lf 3211535)) (node (lf 6715326495144419672198) (lf 64874877435942) (lf 9445746397716005126304) (lf 3187075)) (node (lf 423355959239458838) (lf 5704884293) (lf 130857723322538) (lf 1474732))) (node (node (node (lf 92919001325701) (lf 123159664394326) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 53331750395921) (lf 7986667575)) (node (lf 10403111059) (lf 1450159) (lf 123709890928797) (lf 3326235)) (node (lf 101715631349911) (lf 106115288703129) (lf 1892455) (lf 15436144742)) (node (lf 53330676293663) (lf 8486430125394151096454) (lf 69826572574827) (lf 13423247432)))) (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (lf 106113677893785) (lf 7969930299079227113608) (lf 9372022478413690945710)) (node (lf 112711552966797) (lf 26940786647049) (lf 5704925204) (lf 17249067231)) (node (lf 117108525703317) (lf 106114751783081) (lf 105785658228184424395685918) (lf 3326269)) (node (lf 14698127515) (lf 17114341535) (lf 7047274569) (lf 11544002588))) (node (node (node (lf 4630683653) (lf 15436636262) (lf 4630683653) (lf 4630683653)) (lf 3422871587) (lf 1925315) (lf 9445818464107210014928)) (node (lf 1433759) (lf 96218878664867) (lf 118761685827734) (lf 3260675)) (node (lf 47832447049751) (lf 8855301943827363070096) (lf 123710025212113) (lf 3293521)) (node (lf 121506572181645) (lf 12953526449) (lf 132506789159081) (lf 100066832859176))) (node (node (node (lf 1630343) (lf 15034081376) (lf 1630343) (lf 1630343)) (lf 99517145063557) (lf 1695823) (lf 549504032302579762)) (node (lf 14026940553) (lf 1062946280693907620) (lf 1794139) (lf 3326223)) (node (lf 1253401) (lf 531454995955236886) (lf 876643) (lf 11275395112)) (node (lf 10671579287) (lf 117111478853765) (lf 893035) (lf 13423181896))) (node (node (node (lf 110511187435657) (lf 126458870415456) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707747) (lf 101553310987325458780586000) (lf 8523833451)) (node (lf 46730922074131) (lf 1433767) (lf 1008927827197329564) (lf 3293473)) (node (lf 119309428007063) (lf 864792845495992472) (lf 4353900032388126785574) (lf 92369177608216)) (node (lf 35736342732817) (lf 40136939708425) (lf 69826438324327) (lf 14362771542)))) (node (node (node (node (lf 1204359) (lf 116561118134336) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 8560262142083443753096) (lf 62129722499121)) (node (lf 385041) (lf 468400752277372936) (lf 14832804037) (lf 141304358904001)) (node (lf 99516339626117) (lf 97318390276241) (lf 123710025195679) (lf 3211591)) (node (lf 14698111123) (lf 2089135) (lf 7584161865) (lf 13087506460))) (node (node (node (lf 11074084997) (lf 13893173320) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 5436448837) (lf 9445818464106941382832)) (node (lf 1187857) (lf 11745452195) (lf 119311441764553) (lf 3350935)) (node (lf 87421443301523) (lf 101716973625493) (lf 141302345474257) (lf 3318163)) (node (lf 990878240020267148) (lf 1153027619828400288) (lf 1925227) (lf 11274936360))) (node (node (node (lf 22541666230281) (lf 16107823216) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 909391) (lf 974951)) (node (lf 7674638256168252833928) (lf 1433647) (lf 14967087323) (lf 3277077)) (node (lf 18143619751945) (lf 101167352037526) (lf 7315677221) (lf 12886007872)) (node (lf 14966579351) (lf 954875284410613892) (lf 132507057873069) (lf 14362706006))) (node (node (node (lf 7379382255801213173892) (lf 139653412798566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875314855) (lf 132506252353737) (lf 8188166204)) (node (lf 46730922074117) (lf 35737416622121) (lf 53332690034775) (lf 3211559)) (node (lf 119309428007049) (lf 1400987) (lf 130857454854342) (lf 105563317338136)) (node (lf 53328528744465) (lf 468414498119122952) (lf 110620845065368920025317422) (lf 17047126142)))) (node (node (node (node (lf 1597603) (lf 131954281152576) (lf 1597603) (lf 1597603)) (lf 123708011454609) (lf 1486246157188972620) (lf 508966138500743216)) (node (lf 647215) (lf 128105521225897) (lf 531476438915366982) (lf 141304291786944)) (node (lf 7822230218758660702340) (lf 132503030833297) (lf 9371954918371161129118) (lf 3195211)) (node (lf 33537319477269) (lf 1144019870683611294) (lf 7047028777) (lf 116558702215196))) (node (node (node (lf 13221601413) (lf 126457259802696) (lf 13221601413) (lf 13221601413)) (lf 2751766563) (lf 14832771277) (lf 974931)) (node (lf 3288604689) (lf 97318390292645) (lf 119311441666201) (lf 3293449)) (node (lf 118208171548823) (lf 101167217803412) (lf 141302345441441) (lf 3285391)) (node (lf 6375612447) (lf 5167980613) (lf 4501501009324950700074) (lf 123156577386536))) (node (node (node (lf 9740205143287027277828) (lf 123159530176596) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 30239724216359) (lf 1958095) (lf 8523800663)) (node (lf 1812127763) (lf 7449468971) (lf 123709890978005) (lf 3277079)) (node (lf 17593863929864) (lf 106115288719529) (lf 59380608024644) (lf 1695879)) (node (lf 35736342749213) (lf 1468229558850879559) (lf 130307833036972) (lf 17047060606))) (node (node (lf 86321394720901) (lf 6715398561535624495238) (lf 8265082710607389065360) (lf 2089087)) (node (lf 86321931657363) (lf 62126769446953) (lf 53332690001951) (lf 3178801)) (node (lf 7969822186296669536392) (lf 1581239) (lf 1071984270166769830) (lf 13892780056)) (node (lf 87046200935750735069642768) (lf 128106595147973) (lf 140203907735787) (lf 12214460470))))) (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (lf 123705863954585) (lf 119311039013001) (lf 140203773485287)) (node (lf 95118293049477) (lf 26940786663461) (lf 1744981) (lf 69827176546398)) (node (lf 117110136283283) (lf 97318524526761) (lf 69825364418591) (lf 3244349)) (node (lf 1270064574955216914) (lf 12953510047) (lf 7047274569) (lf 131951596797976))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (lf 2617548835) (lf 1794255) (lf 141303419363537)) (node (lf 1695889) (lf 8560118009301034123400) (lf 122060287959238) (lf 3195139)) (node (lf 30238650343447) (lf 7084346957107568115856) (lf 6510329888) (lf 3178833)) (node (lf 121506572230805) (lf 35738154827808) (lf 132506789404873) (lf 139648446742556))) (node (node (node (lf 1122439) (lf 14362001487) (lf 1122439) (lf 1122439)) (lf 99517413499043) (lf 14832738445) (lf 811091)) (node (lf 14026940557) (lf 130304007577765) (lf 1008925627905638600) (lf 3244303)) (node (lf 7895918115861830975622) (lf 64874877435926) (lf 9445746397715736690848) (lf 3219847)) (node (lf 10805829783) (lf 5704818693) (lf 1941613) (lf 12215222326))) (node (node (node (lf 110511187370117) (lf 126458199326806) (lf 110511187370117) (lf 110511187370117)) (lf 10846928735012546469922) (lf 62128917192777) (lf 1040507)) (node (lf 84672462880915) (lf 11745452199) (lf 123709890863261) (lf 3178785)) (node (lf 119307817394327) (lf 101716973658265) (lf 61029808136231) (lf 16107233392)) (node (lf 18143888220177) (lf 8486466157489704943750) (lf 69826572574823) (lf 1474639)))) (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (lf 123705863938201) (lf 8560226109437932765320) (lf 1974385)) (node (lf 918820095555379332) (lf 216195324652584968) (lf 46734747664404) (lf 17114718431)) (node (lf 99516071190661) (lf 132503030849705) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 10671579283) (lf 1499311) (lf 7047274537) (lf 12080873500))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (lf 3422904355) (lf 1925339) (lf 9445818464107210014896)) (node (lf 1695903) (lf 11745468587) (lf 999917878962077846) (lf 3285391)) (node (lf 10256632915856673923090) (lf 3691405347) (lf 123710025212065) (lf 3342673)) (node (lf 720662262378037388) (lf 17248559289) (lf 131957033582792) (lf 105564391079976))) (node (node (node (lf 1122313) (lf 15435874383) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 663631) (lf 1745077)) (node (lf 11879587985) (lf 1062946280693907596) (lf 6376087635) (lf 3178773)) (node (lf 18143619768341) (lf 12416639143) (lf 811043) (lf 1409159)) (node (lf 1302683) (lf 954875284611965122) (lf 925805) (lf 1409103))) (node (node (node (lf 110512261177481) (lf 131956428636256) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774371) (lf 101553901283135817486237712) (lf 8523833435)) (node (lf 46731190509587) (lf 16040452263) (lf 995415378645057692) (lf 3178789)) (node (lf 119307280490633) (lf 833265998702641304) (lf 4353927053985891008550) (lf 11543969816)) (node (lf 53328528777233) (lf 57729259986953) (lf 69826438324271) (lf 15033860192)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 647245) (lf 508967238281003088)) (node (lf 647185) (lf 468400752277356552) (lf 990910679573102740) (lf 141304358772929)) (node (lf 117108525670533) (lf 132503030833321) (lf 140202833862871) (lf 3227975)) (node (lf 981871590655615122) (lf 2089119) (lf 7584161833) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 7315529805) (lf 9445818463007429755056)) (node (lf 2214731785) (lf 15772016811) (lf 119311441764505) (lf 3178761)) (node (lf 100615582834835) (lf 12416622757) (lf 123709890896033) (lf 3342687)) (node (lf 990879889489035404) (lf 1614019) (lf 7449976939) (lf 13892911144))) (node (node (node (lf 40133852274697) (lf 17046683727) (lf 40133852274697) (lf 40133852274697)) (lf 25841275035683) (lf 1712335) (lf 974935)) (node (lf 1204243) (lf 3288719403) (lf 14832853147) (lf 3326229)) (node (lf 17593863946260) (lf 106115288719541) (lf 6644342821) (lf 1597575)) (node (lf 1826975) (lf 1630279) (lf 132507057627309) (lf 15033794656))) (node (node (node (lf 7379454313395251101828) (lf 139654083887216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 100617059360931) (lf 123709085524113) (lf 999484)) (node (lf 46731190509573) (lf 62125695688745) (lf 69825498701915) (lf 3227943)) (node (lf 6789122479188201341064) (lf 1392794) (lf 130857454854310) (lf 13087473688)) (node (lf 53330676293657) (lf 468418346611163144) (lf 110621361578709332567638062) (lf 105565330604086)))) (node (node (node (node (lf 873787397950718084) (lf 139650862661696) (lf 873787397950718084) (lf 873787397950718084)) (lf 7084274890716363292816) (lf 1695949) (lf 132507192107241)) (node (lf 1216014783430770704) (lf 6789194545579406164104) (lf 531476438915366934) (lf 141304291655872)) (node (lf 7822230220957683957892) (lf 106114751733905) (lf 9371950412022486253726) (lf 3244363)) (node (lf 144131132739452940) (lf 1581121) (lf 7584161865) (lf 117658213859356))) (node (node (node (lf 11074183301) (lf 131954818023496) (lf 11074183301) (lf 11074183301)) (lf 2751766533) (lf 14832738501) (lf 974899)) (node (lf 5436088337) (lf 130304007577771) (lf 123709622493385) (lf 3326217)) (node (lf 118209782161559) (lf 1499191) (lf 9445746397716005191888) (lf 3309935)) (node (lf 2080595991) (lf 5704851525) (lf 16040960235) (lf 126455112319016))) (node (node (node (lf 9740205152083120300036) (lf 126458065109076) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 56628003282983) (lf 1712209) (lf 8523800631)) (node (lf 3025491222364862709779) (lf 7449468967) (lf 123709890977949) (lf 3326231)) (node (lf 84122774184073) (lf 106115288719513) (lf 59380608024612) (lf 14228185172)) (node (lf 53328528793629) (lf 1468229559387799623) (lf 131957301805228) (lf 12215287862))) (node (node (lf 95117487743109) (lf 8486285992611741450374) (lf 5839167571) (lf 69827243663455)) (node (lf 99516071190675) (lf 62125695639569) (lf 69825498701855) (lf 3211569)) (node (lf 7969822190145161576584) (lf 1581231) (lf 130857387475110) (lf 116558433779736)) (node (lf 88521357631641) (lf 119311039013063) (lf 132507192090799) (lf 13893025846))))) (node (node (node (node (node (lf 286739) (lf 131953610063926) (lf 286739) (lf 286739)) (lf 123708011454623) (lf 128107668906121) (lf 9372026984762365821102)) (node (lf 112710479093893) (lf 22542605918217) (lf 46734814781461) (lf 69826908110942)) (node (lf 86321931657349) (lf 106114751783085) (lf 105784551419033653416149022) (lf 3277117)) (node (lf 10671595675) (lf 17114341559) (lf 7047274537) (lf 139648178307096))) (node (node (node (lf 4630618117) (lf 14362894422) (lf 4630618117) (lf 4630618117)) (lf 2885984291) (lf 1925327) (lf 141303419347177)) (node (lf 1302663) (lf 8560118009301034107016) (lf 999917878962077846) (lf 3227907)) (node (lf 47832447000599) (lf 8855301943827497320616) (lf 53332622835744) (lf 3211601)) (node (lf 121506572230797) (lf 4362469408) (lf 132506789404841) (lf 11544100904))) (node (node (node (lf 1237127) (lf 14362992726) (lf 1237127) (lf 1237127)) (lf 99517413531813) (lf 15906480269) (lf 811059)) (node (lf 10805715081) (lf 130303739076749) (lf 1008925627905638552) (lf 3260687)) (node (lf 7896026205551489900678) (lf 531454995955236886) (lf 9445746396616225063072) (lf 10201653272)) (node (lf 1319071) (lf 11953868503918762827780) (lf 7584194667) (lf 12886310976))) (node (node (node (lf 110512261111941) (lf 131955757547606) (lf 110512261111941) (lf 110512261111941)) (lf 10847144912193109418018) (lf 53331750363153) (lf 1007723)) (node (lf 1220629) (lf 1433771) (lf 121510330736797) (lf 3244321)) (node (lf 101715094462601) (lf 106115288604825) (lf 4353927054535982596166) (lf 17046757502)) (node (lf 35736342732825) (lf 1646665) (lf 62129856897071) (lf 1695924)))) (node (node (node (node (lf 1335429) (lf 12885549120) (lf 1335429) (lf 1335429)) (lf 106113677893777) (lf 8560262138234951729288) (lf 62129856946257)) (node (lf 918828891648401540) (lf 468400752277372964) (lf 5704810516) (lf 140754603065566)) (node (lf 117108257235077) (lf 132504104607919) (lf 123710025195735) (lf 3178821)) (node (lf 120407194820755) (lf 1499295) (lf 57731273269289) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 17047249022) (lf 9463472261) (lf 9463472261)) (lf 3615787041520735256611) (lf 1053962173398220994) (lf 8892402629997261095088)) (node (lf 1695919) (lf 11611234467) (lf 122060220711062) (lf 3293443)) (node (lf 10256777031044749778962) (lf 3691405331) (lf 141302345474265) (lf 3211615)) (node (lf 990879889489084564) (lf 17248559281) (lf 128108541313192) (lf 13087604776))) (node (node (node (lf 22541666164741) (lf 15436734566) (lf 22541666164741) (lf 22541666164741)) (lf 774711505958748292) (lf 647239) (lf 1736884)) (node (lf 14027071633) (lf 1062944631225090188) (lf 6376087579) (lf 3195157)) (node (lf 13745439023113) (lf 12416639127) (lf 6913024035) (lf 1474695)) (node (lf 14966579355) (lf 918844288368394372) (lf 7584194637) (lf 1695916))) (node (node (node (lf 110512261243017) (lf 139653010145376) (lf 110512261243017) (lf 110512261243017)) (lf 100617059377319) (lf 132506252353741) (lf 8255283261)) (node (lf 15944596496389) (lf 1958063) (lf 1008927826794610844) (lf 3309861)) (node (lf 119309428007061) (lf 864792845495894168) (lf 128108608413863) (lf 12080840728)) (node (lf 53330676293661) (lf 44535120437257) (lf 69826438291503) (lf 15436513382)))) (node (node (node (node (lf 1335443) (lf 123158187999296) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 745551) (lf 508967238281003056)) (node (lf 385055) (lf 101716705222823) (lf 1761367) (lf 141303419248833)) (node (lf 117110136348821) (lf 106114751766673) (lf 123710025162911) (lf 3342663)) (node (lf 1286173) (lf 17114259631) (lf 860233) (lf 10469629980))) (node (node (node (lf 10000375941) (lf 117661166649416) (lf 10000375941) (lf 10000375941)) (lf 93469629776035) (lf 7315497029) (lf 1007735)) (node (lf 3288473609) (lf 15771984035) (lf 123709622509769) (lf 3211529)) (node (lf 118207768879251) (lf 12416622741) (lf 141302345474209) (lf 3211631)) (node (lf 1302559) (lf 1630403) (lf 7449960547) (lf 116559507521576))) (node (node (node (lf 40134926016521) (lf 17047347326) (lf 40134926016521) (lf 40134926016521)) (lf 30239321546787) (lf 1695943) (lf 974903)) (node (lf 1543675923) (lf 3288719399) (lf 14967070875) (lf 3211543)) (node (lf 13745371906056) (lf 101717107974313) (lf 7315726405) (lf 13422878792)) (node (lf 1318945) (lf 56630687899719) (lf 131957302051020) (lf 15436447846))) (node (node (lf 7379454317793297612932) (lf 127005875298467) (lf 132505178546321) (lf 8188166204)) (node (lf 10182728842672787832836) (lf 62126769446959) (lf 53332690034719) (lf 3326247)) (node (lf 7969714099905612644488) (lf 4362575901) (lf 1071984270166769830) (lf 109961363914776)) (node (lf 53330676293649) (lf 468418346611146760) (lf 110621361574202983892762670) (lf 13087719478)))) (node (node (node (node (lf 1089541) (lf 13423370312) (lf 1089541) (lf 1089541)) (lf 8265006124671624773776) (lf 1679555) (lf 141303419363565)) (node (lf 1187975) (lf 8560118009301034123428) (lf 531472590289027094) (lf 141303352131776)) (node (lf 1237015) (lf 132504104607913) (lf 1843297) (lf 3260747)) (node (lf 88521223397525) (lf 35738221944865) (lf 7584161833) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 139651399532616) (lf 13221666949) (lf 13221666949)) (lf 1315073083908046852) (lf 15906480325) (lf 1007715)) (node (lf 5436219409) (lf 95119232770189) (lf 123709622493337) (lf 3195149)) (node (lf 118209782145171) (lf 30239992635415) (lf 8302034753247350751392) (lf 3342703)) (node (lf 6375596059) (lf 46734143692805) (lf 15906726059) (lf 131952670539816))) (node (node (node (lf 84122371432581) (lf 131955623329876) (lf 84122371432581) (lf 84122371432581)) (lf 56628540153895) (lf 53331750395977) (lf 7986798679)) (node (lf 10134659219) (lf 495422350444281894) (lf 121510733455517) (lf 3195163)) (node (lf 101715094462613) (lf 101717107875993) (lf 57181181870116) (lf 14362402902)) (node (lf 35736342749209) (lf 127008023060679) (lf 1957999) (lf 12886376512))) (node (node (lf 95118293082253) (lf 8486322024707362447494) (lf 6107603027) (lf 572024230805094494)) (node (lf 117108257235091) (lf 62126769446929) (lf 69825364451415) (lf 3309873)) (node (lf 7969822190145161560200) (lf 1581215) (lf 1908841) (lf 117657945423896)) (node (lf 106113677910173) (lf 128107668906183) (lf 140203907735783) (lf 116560447045686))))) (node (node (node (node (node (lf 141839281831940) (lf 139650191573046) (lf 141839281831940) (lf 141839281831940)) (lf 88521223381137) (lf 8560262142083443769540) (lf 9372026984762097385646)) (node (lf 112711552835717) (lf 26940786663433) (lf 5704925252) (lf 17249067247)) (node (lf 99516339658901) (lf 132503030849709) (lf 105785658228184424664121374) (lf 3309885)) (node (lf 10537361555) (lf 17114341551) (lf 7584161895) (lf 92369446043676))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 1794243) (lf 141303419314353)) (node (lf 1433735) (lf 163834346430498) (lf 122060287959190) (lf 3252619)) (node (lf 47832446984211) (lf 8855301943827497287824) (lf 6510215200) (lf 3244369)) (node (lf 88521223348365) (lf 35738154827808) (lf 128108608430249) (lf 12080971816))) (node (node (node (lf 1368199) (lf 15033172047) (lf 1368199) (lf 1368199)) (lf 95119098552453) (lf 8707854109071898083468) (lf 679987)) (node (lf 11879456905) (lf 792728653582860428) (lf 1008925627771322520) (lf 3293455)) (node (lf 7896026205551422750854) (lf 64874877337622) (lf 843875) (lf 10470088732)) (node (lf 14966595743) (lf 117111747322053) (lf 7584194667) (lf 1597612))) (node (node (node (lf 92919001391241) (lf 139652339056726) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196643) (lf 62128917192721) (lf 1007707)) (node (lf 15944596496403) (lf 16040452267) (lf 1008927827197329612) (lf 3277089)) (node (lf 119307280507017) (lf 864792845495992488) (lf 4353927054535982596134) (lf 85772107743256)) (node (lf 53328528777241) (lf 44535120453701) (lf 69826572574767) (lf 14228553812)))) (node (node (node (node (lf 1597573) (lf 13893107776) (lf 1597573) (lf 1597573)) (lf 123705863938193) (lf 8560262142083443769480) (lf 62129856716849)) (node (lf 253969) (lf 468396903785332744) (lf 14564368533) (lf 141304358904033)) (node (lf 117110136316053) (lf 106114751766697) (lf 140202833862875) (lf 3227973)) (node (lf 14698143899) (lf 2089143) (lf 925801) (lf 105563585773596))) (node (node (node (lf 10000343173) (lf 13422420040) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 1679437) (lf 9445818464107209818288)) (node (lf 927837191354318982) (lf 15772000427) (lf 123709622509781) (lf 3326211)) (node (lf 10256777044239291965458) (lf 1378131176212152338) (lf 123709890961569) (lf 3277151)) (node (lf 990879889489084556) (lf 17248559265) (lf 131957033337000) (lf 109962437656616))) (node (node (node (lf 40133852209157) (lf 16107044943) (lf 40133852209157) (lf 40133852209157)) (lf 810740302977712260) (lf 778319) (lf 1040503)) (node (lf 14027202705) (lf 1062946280693858444) (lf 549490837693284378) (lf 3227925)) (node (lf 18143619768329) (lf 12282290327) (lf 7315677253) (lf 12214919222)) (node (lf 1302679) (lf 954873085387358340) (lf 893005) (lf 14228488276))) (node (node (node (lf 6198790635083801870468) (lf 131956831289446) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338443943) (lf 132505178579089) (lf 999532)) (node (lf 46731190542357) (lf 1450033) (lf 1826911) (lf 3326245)) (node (lf 119309428072601) (lf 864792845361676440) (lf 131407143297191) (lf 100065759117336)) (node (lf 35736342700049) (lf 468418346611163204) (lf 110621361578709332567834702) (lf 16107602032)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 123708011454617) (lf 876623) (lf 508967238012370992)) (node (lf 647199) (lf 101716168335497) (lf 52232641372183) (lf 141304291786976)) (node (lf 117110136283269) (lf 132504104607917) (lf 140202833862815) (lf 3162443)) (node (lf 33537051025429) (lf 17114259615) (lf 860201) (lf 13892812828))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 14027432133) (lf 974947)) (node (lf 5435957257) (lf 1053937981860438178) (lf 123709622509721) (lf 3227913)) (node (lf 100615985504407) (lf 12148056213) (lf 141302345441489) (lf 3244399)) (node (lf 2214846487) (lf 1613893) (lf 8255299691) (lf 117659019165736))) (node (node (node (lf 40134926082057) (lf 117661971955796) (lf 40134926082057) (lf 40134926082057)) (lf 56627600613411) (lf 1827023) (lf 8523800679)) (node (lf 3422724115) (lf 7449485359) (lf 122060556427418) (lf 3227927)) (node (lf 17593863946248) (lf 101717107974297) (lf 7315431461) (lf 1105999)) (node (lf 18144022470681) (lf 1468220762757857351) (lf 131957302050988) (lf 16107536496))) (node (node (lf 1207006482650996740) (lf 127005875364007) (lf 132506252353681) (lf 884796)) (node (lf 10182981046450943836164) (lf 35737416572945) (lf 69825498701911) (lf 3309867)) (node (lf 7969822190145161576596) (lf 173727132655644) (lf 127558852591782) (lf 10201194520)) (node (lf 87045020344130017658339344) (lf 119310502125765) (lf 132507192090855) (lf 109963377180726)))) (node (node (node (node (lf 1409359877) (lf 1597519) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624741008) (lf 1794253) (lf 132507192107217)) (node (lf 1302673) (lf 8560081976655523119240) (lf 531476438915268630) (lf 3162371)) (node (lf 30238247673875) (lf 132503030800529) (lf 53332689952801) (lf 3293515)) (node (lf 88521223397517) (lf 4362567728) (lf 62129453998121) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 14227767375) (lf 13221798021) (lf 13221798021)) (lf 95119098552483) (lf 13758931085) (lf 1007699)) (node (lf 9731940489) (lf 130303739125925) (lf 119311307448473) (lf 3162383)) (node (lf 118209782210711) (lf 30239925518358) (lf 9445746397716005191840) (lf 3252619)) (node (lf 6375596055) (lf 4899512325) (lf 16040943787) (lf 139649252048936))) (node (node (node (lf 92918464454789) (lf 139652204838996) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137507) (lf 62128917192781) (lf 7986798647)) (node (lf 10403094675) (lf 11879702695) (lf 123709890928845) (lf 3277083)) (node (lf 119307280507029) (lf 106115288703145) (lf 59380607778852) (lf 15033491552)) (node (lf 53328528793625) (lf 7896134315035445444742) (lf 62129856929895) (lf 1597620))) (node (node (lf 112710479126669) (lf 8486322024707295297670) (lf 5704933395) (lf 69827176611950)) (node (lf 99516339626131) (lf 11216124826914795094032) (lf 52232909938719) (lf 3277107)) (node (lf 1269787) (lf 2089153) (lf 7584161895) (lf 123155503644696)) (node (lf 123705863954589) (lf 119310502125705) (lf 132507192058031) (lf 117659958689846))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x295e4c7867294ab11ec092849a93270f744c946c58d8a026a529c47f0c9129462ea82ce9187141420c88c30e591a8e3518006949f13bc4d84a4d80be0a6a525c3bb07e129261288a1c948f178c33f4a45816e0a4a521c3bb07dd29062ce855a91c7032c4714a3f8c8a156a51ec3b7139928ee18880ae947327b42444a3786320c1c05748a580d2229251ac4ef0d011c6620c85f10e321d0c39a4a33898211c429e4a3189de128a517c44108860b2a516c13b094928ae036817c8a6318ac298862c9453198c3374a27887211043174a25818e0102511c32108ee18ba510c50309fa231250fc25104ba28762bd884c943727ac2434a198d2217f43154a119422026a50bc52107ce126250ac2550459284e33f85dd0af5284635f87410dc5283e50182ca941b122431f8a049417190c24444ab87ba12aa504c11d02ed281e3318a058b9619ba362c7390d89125e24b85689407170c33749678c9e259a500c44109cd27fe20d842309cd27f632986550ffd229623a88a493f701f40d549f98ba618ba4fbc9b10eca23921e8c3b307a127d62d185fd0c6127ce0ca84ea93e30f7425149ef839e038a4f6c63f0cdd27ae32184850ab927a609a84a693cf04ec25349e5893a04740b949e38bba19fa4f0c4d109452546327895093bf047424d49dd887610e420349db87060e0405749d988aa269a4ebc047009215e2458c7ad11621e1a455c8ab0b4216243dd48ab91561eba184c31b061127561ca8397015d274e09d817a93a3019c06849cf88b2114c31849cd8ce6272e31f8486939311ec24e49c78856139a276c4630c3113a6276841f09d1271633186729387047427784a68b7f16fc15b49c1847e0ab416349bf855a08d24dec187035926ee13785ff0ae526e618f806b054526de2fe85a30ae5120624084f1093126d61a089b38c8219ba4d8c6630d0126be03e820703651a7e3a0869f000d1c3e39f870e82ab04940aa49ad80da0a8a4d5c11d093926a608f81548d6f1cfc35b49a78bfa15c24d2c6f905fd268e1af83388e431c8420c49a18c96217a4cfc5bb0c61267623283f291c30d4417488e09337129c1ff84ac9333192c3f8499781ca05624cac3bb0915264e036840c93230f742b8498f8c7e12224c6c123023e1a9a4c5c25106a126261dd8962930f191c244498589de12b24c1c2570ad126060928661068525fe1ea8568860b0c5418280ae92fb177431746c18d82026a4bdc5470ac925e604d87230e821afa4bbc1ed074d25d612187d892e711ec244497181ca12224b7c0ef12a925b6231852692d709441e9857692d304f41a849678caa201a38dc71b0831259623d848692c7151c2ac4961827612a24afc3bb0b22157a4aec1f302a5256e2ae8643091525661dd88dc92af0eec246495583ce254e02b815892a31944438471d8b5218ca355c4190d561c724a7c547129b09442b4494b81120b3a4a4c25d0ad1251e02b8154928b18f42ad4943855e0b32456c2031159250609d8350927f197c44f493d8cb224ee33189049273156c31e8670926f09742c6828e926b037c26981929267172c3384931838e032c057492f8272129a496c1d507410c2e18580ae9257018c1e4840c861b0c8418680ae8e2f11d405746a18d421c5c20c492989061932493c5e309ee1a0a492c5470ab5248e17e84670c3124861f185a707bd247e3318670816702d405983a4923b16cc2da8558839b073426a8518923711ec24d468587e202dc1f746838d0a18d434149198c761904340491780fa244a483c4c1120d2456320867292270e2c1c680ae91e70d7c479491187ba12b2487c18701c5243638c841891130e44444490b81120b1a484c2ad06e5241e105817491cb0dec472490589ee1a0247dc373038a23ea481c387071202ba480c2a3045e0a9247fc2ad059123f618582a291f70b9405748f9848a0c4c15248f784e20a8247ac3dd095123ce18788f1848a0a92477c26906a123b62a385810ab923ae00d88e987660ed420648e7858e0b24222808a91cb0df405748e385c223860e280ae91bf114c22a840e86130c240574437881e103421b83d091bb11ec24548db86ea19da36ec7430db92366187824506be0a6a46bc8d7061e0c4c40c48d78f8a0c743eb48cb8fba232c40848d5897e03f40bc48d386c60d943ee48239046006a468c471081d233e3ad8841015d2336260821702f5232e08784bf02f123261b083630f55231e18e8630918b026c20c86c111871d0c38c414386a2073c0a148c1823a038a45fc1ed0a4522f612e858b051922ee0e480e1028122e627b8522916f13bc33e48b584e215da459c1cb09ad22c627184db085922be11b82a4915b085405748ab8b1620e2454c09b00b61afc3a086b2914f170c33b46c98e2a1ac604d86b10d91229603e80d0914704c407148a1846609fa44fc25d068122761db848a9137197c43e48998096034244bc1f30741225623b8540912701f4167489183da0e82353c00701361a8c3a186c08d4b001c35386a4911f04741a1488d800e1064352873f0e35222e23b831f0c6122261c980ae910f026c17f86bf0e821be2442c3710595220e10781ff015d22062d28271054521fe1dd8486885310a400d487d84ba159c43dc645068121e6092849c8bcb09842f28566825304a427c849b0c8e0d0a43bc4f10a4521d62c7858110dd) (q (ReplayFast.packedGroup 6 0x18e423d847f0ad22d26351871107ad0c2e18f830a968f0edc2044b4587ae2d0e37f871a968311c42084b3f809a03b40ac4b3d8c8219fa59dc35706a12ce615a823489ff1c6c27f86ac966f0cac19686a2966b04941a349498b1a2524322893e9293197c4a449f9863211bc4fc4b338cde19943338720966309741484b2f8cc62cb632d868096570c5c1d84b2985d609e2593c3bb0b322c962ac8643090d2c8e3c681110f592c860f885268b6b16d43244b1f906e0f744304b1d87ba269a58dc1f30a4e121c218846a96330c544494b1780fa06ca58ac36d06712c4e0db81bf0a452c4608880ff0e8d2c3e16d82d705192c3616b8718961715242ac4b098c8615a2583c0ff02221c2a582c3ef105d2c0e38d854b0d492c06352870306ed2bfe178839e95fb1c6c37f88c50a060f5a57dc5a304ea15ca57cc3c30476256a57bc47d090d2bd617b81ef074d2bce12c829095e31e7407f81110f8d2bbe2e6866e95db112c227852095d7112c228861295a7152c5694ae98bbe15921c1c35307060ec2573c6f9060129a61a08a6906852b961eb856895c7013411d829295c3020c0204adf8526088c1484add83ce054a56dc089088d2b66074848a92f3185430c82db12f211a2410c8411041078e02881e302b12b5e4288019001e005c00d491b8ca6246a56ac6550fb52b4e11c855a958f01445634021851a00841484ad181fe04443b94acf852605441d24acd80ae0a3a2a6c54d0ad12b2e27a8522959311ac2934ac783de056230bc44b08a2185a562c43109192b060f98ac0958701340ac4ac18896113c2924abf886a123255ec45f0a412aee553850495731cb42824ab785ee07bc1d24ab583ba2ace0df8152956306e43404aaf88a2113c33e4aad89160f0c3514aa98f662aa2555c24b06712aa60078019002e1cc21c1c383061917162e285490ab52a9e23e8488954b185c28f8682954702a404f8326954301f40374821801e208253bc80f14ed2a7e23d8a9694d7003c535413f827e12a254ec46b0d421c8a53cc7e514f12a6e0f981e50f392a663fd8019001e005c3d6413f827e14642514a9781de122254ac2e904f52a4e1dd855c9523119422e8a80951f19644824a8d8cae291a545c6ad0dfe0f62544c65f04ba2a1e2c28a858a8e15a2541c5990776256a540c4f309f6231253fc05103e205622cfc0570b3e0a4a53ec04d051d036e23f811f01b529be0078a6e94f711fc2444a798032005c007875a94ef006400b800f0f2129d604d873b0be129ce22f88c494e316645254a6f802e00643944a6d85f20e92535c019002e1cfa410c019104129a612c825513191b2622686c907b5299e2cb87b883930724070814694cb01f41634a63908e1a9a530c2f50b8e2312399c6b10e65297e30185c094bb0ab411f8269046920a607e8133105205cc1c58067015d295623980d092a30dc41d682ca924301a423a80d0921b0b0415f804091d3193c4a882750e7120b618a88e49057172c3de48298262062c071482789a60dca412c17d02e612cc0a3482390820ab4157800f1043005c3a3481f86fe24ec42a481d85560ab438980ae90131a942e7871a849f0b2c16385d10032003c12747f5901e0abc007880f055a0abc00b87908fbf198452a401b8ec6006a3e3c75f0fbd1dce3a287728f5b1d3c3e347918ea21eb23adc74d0f211d1e3ad88228e871d743a147418ec21d0239fc7470e7d1ce63b287388e631d2439847298e961ca238fc7550e3d1d4e22a8920885b1d64216470b8eae1c2a1dac04907691826023860887c711541f143df88aa0f7a1f0c45507c11c4e3ac871287b711341ed43d9889a0f621ebc44d07ad10b63a9842c80330064216400f801e10b200bc0170859006e415801a8fbf209c00d47738ee6006a3e3c7f500351eb6404801a8f231f7c00d4743904a006a3a0c82900351cfe3c8801a8e7320b400d47318f5a006a394c7c700351c7e40e801a8e27208400d470b903e006a213c42700350ed61da801a883b107400d43b38766006a357c70b0d5d1c2638587088deb1c2c37a46ef8e161bba370c70b0dc11b6e38586da8da71c2c36946bb8e161aea20cc7310831026e398809a800f1cc400346e98e621ba2380c7310e511ae639886b88d531ce435446f38e7e1bca36bc73f0dad1b3e39f86ce8dff1cfc38946cd8e862432351c7430d451b1e3a187008d871d0c36646bd8e861af235fc7410d7d106638f8418865f1bfc197409b8d8e026a35fc6bf01351ab6361809a800f1ab400346a98d52001a357c6af000d04a633081288e33114438c443791d210da2f2c65f0bc926e62d489b891631ecc458492b897e24aa4ddc581124924861da89208be711442f9446b889611aa2f8c4510be117d622885f48bdf11442f7450b889e142a282c44f0a09141e227850688d3112c2344509889e1422498c5a51375228622b893080e7010c039406f808601ba038c04300e111e62298478828f01140a34141808a05020a2c0450289182617188a084fb011c13e427b808e09ea13cc04704f109fe023827e8a33115c28c43cb87660f2a1e6c3b307990f3e1d983ce8c0b1164302460788b2181a28dc4570a350f8e1da83e287bf0ed41ef45bf88b218221f0c3b507c101d6021807485cf0b9c2df4935834624d20e6c457039922ee02288ba94b7178c52cc5470acd) (ReplayFast.packedGroup 6 0x4fc52f8019088e0edc1e38c64827f0dbc1cc86990286123c2a2813f07ba167a63ac99d058a192c1568251045e09d416685c30fb626d632a89b4986709ac6194c6f8c961e9a634c58f128928ee0098a3a8ab70b2c16385c3046e156a4cec2c5002624240e5899d147728ec4e0499d8c960b144848c690396004c15682210afe31bc11b82c705de0b8441680af01621fbc2f2c7a70bbf1f743f68bed0ca2151c3f883a5071e1f6c49f889b0bca097419685df068e06dc4ce4c6f8c9631a463785cb0fdd31ae63a838f18d61f7263acc73137621ba639c7ed18e32fb43f84c6f8afe25164a2866e98db1ef43df8bed0f7531ae63587ef05f21e9a635c7db0f4e22f43f64c69855a0dcc0e582c50026317c51b8c69049d167e3b687ef0fc2167c3d342c5855a004c62f808900fa0064472888906e6072c489839917860bb416285c098d30ab4009823f14ca0dcc5e181cb015d093e16585d3049d319e1708c668aff15fc2c2859310dd15fe3de857f0f75319e416839898cb31943d787bd0b22318a632cc650b26166441d4c658fde318e2e5855e933b1144360809b0d461cec01082f90be5015602a899c98c306b40d880c10119271e21089c698bf06244844a7b81e22be2378c0e914f5099635186f104c931762e58c5b96d228e42ad8c5981ca315e11b8338948b02f45224c55856a0dca629c59518a30eec5de4c4f830a06aa626c083059d312e19c82450f8531263908c478e120dda622c64b0fb5310e04d873a98830ec4190890288f318bc31585a908f130fe15582c6987b198c5014c3b87960102097c0d5025d30e636286d9025d30de2e78676942328440fc4c35923224fa619c23f137d30c612e865f00ae24fc1a3893705220cac11d82f705e22632617c2af0ba217dc2e04b8b8312135a5b8c36500ce05ca307c44b0c1d20a60288b8a8bb7004441440db81d2036a2ebc45508b215d2194c5d70842176a192c32501420ca25b1c4f716c525e617e8b708c2f185c4bc4b4b8c862d2a57ec44f15f92ea62d28ba89523113c5484c2d8cb230025b7c45116dd29ce2258a7296ef113c5bb4b358cc22cd227fc44f09fd28862278a209857196433e482986ba20a2540c44f15012d6e32e8b5a968b113c5a24c298022276a613c84f1189305e3ca88c491c32fe44704bd5818a305a5d0c5d31741036e19680da949b0c4452649898b06262246fcbd511bd23a64748966974b168c5d24b11822a2c42568c10715a129be3e68a6e8adb011c2b6475380921d4a1f1c04907c50f8602483e0984b06cc0d68083030e1ce260ac855001e3052611c4c116812ba623e847f0d5e2ba2610c23304f52ba638a872107ae2ba260fc2e507312a4e2a3858315253076072817898370abc1b94c1988b6149a60bc1c504392b760928adc982b215400c80170e712f960c8801508562f941b94b5b96b61272609c31b17a129361238a4c982312b41fe84a6968b13dc2798b44981f044c080875a82872fe40a143df80920f7a606c0ef12ad2a162c18a84981704f42564c0988ca07d42934c07830e06c2602c58312ff151c4bf4c0387720efc4464c0189ee2a3c31f849897ff073c1a84bfd83a612b25fdc1cd09592fe6022804706a12fde0f3852697eb0c4402f8bf3848e0a92584cb0909392fc623a840a8de709c41a845b98bc6172c2bf8614844f151c32b8663118a1ab42e485e90b721bcc2b5822704c52fbe32b85ed0cfd2fb63318a8c97d70904124873897d310f41e84be78bc61a0a5f2c2e5056d1336266818297c7172c5ee4be18cb61b045efc4fb0d012f762a3857f0ab52f6e32b8a5a97b3116422b868c97af151c2bf856697ab106c22984551792101a5e9c06d05492f4603582a4979f15cc1fe857a979b09d41a84bcb82ee00bc0bd456d8ada0f825e4c03307a12f1e14e80c7054128ee1708a3a94d71e5c5354bc585f20e7a2bcc5a707ba15e25e1c2e505d208d25e0c01700320ed43a18513095a128c25b8140977f19942e48670977b122c3218558977713cc2914bb988c61482581c54916052ede09d84b309512ed62e5867693eb1a444fa847512052ece1dd89cc976306642934baf89e6148247bc35d11ed2eb61ae813702f52eae0be81c302f12ea61ae8271054605f40bc81c306152e9e16b82d50acd07f610681fc974b17dc4c84ba3863a0d7c14e4ba18626252a0fec1fd015d2e7e331867e973b12c42514b9b835a06ac221808c8e2f27d45ca8716973302d405b8618972f144c347868c972b17f40e9868c97270f5424c4b91862618aa5c7c6ab0e5e142a530c2fd0b9a29825c6c72d0a0d2e2e0f881568d4f096412a86a6971307cc2914b878c8e12725c2c5c9047222325c1c65f024a0f544e44b8181d203c43514b7f966e0d125bec43111892dee333867296f30bdc0fa83a696ef13e427888c496eb18f42ac4b7396d215625b8c2f514c22314332867096df179c2f088c496db079c291412b81aa04aa5b5c3d507e5296e2bf8a5a96d318f43374b67876e15625b2c4630a49183e3078a730cd219fa5b1c3a50d062a3c0f085e70bc219ac539852096bb19a45ae4b6188f612625afc91906812d7633588c496b7190c2b24a7388ce29ca5acc6470c7229a25abc3d50ac92d560f983a496a7083418d83b096a310cc462494987aa25225a7c24908512d360f083a09697))) (q (q (ReplayFast.packedGroup 6 0x1f942e186070d1e2262303c7791082170c21180ab0146109420d8a01043e19bc303863f152e29aa46fc7b30b0a2104407854708aa108c051842508a6106c4c485590fca20c41db88df0816283c19c817106da0e3c42a869b123e14e42968375036629aa507c16b005e01ba4ecc8510b3f170c2cf49c190a216a441889890bc926d6196811f068916e62e185b9071e2262492c45908aa15c22dcc84d10a2170c2dc87b30b4a276444cca2910a9181e0d781b3030e044438945e59082176632587e48b73109420d85d910a20ab442685c3015a0a0413c85d70b3f1894514842f97b2215216fcbff071602ba162c2c300260034057818517350b0e28d8c7d141e30cc00982ad058a04fc16182df072616e421785e50c0e201440c87ef04860b1c166823505de238c22082511132167a303c13f0c9a172c15682c5027e0b0c28d8c33141e31f416f83930bca090c631823504a226d22f2c0130b721e9c4158243058e0b34471844118da06ca217c013055a0b1416183930b72146c619858f0bbd0b7e28d8c7d141e30cc16182ad058a10bc2478243058e0b3411a85d305be2a8c1cc45df8b2e1ef2247c5970f4d10be217860b091e146a217c51b18fa283c619801318be0ab416282c3085e177c3ed87a70fde1f743f885d30b72093c331865b059a0614177823711c626c433f8293035e2c3c05984e30cde1fac2e48a808bbf090c16382cd046a0bbc22085d304a220143de881919062264065859f8f06041c0d9451b80260ab416282c30a360e342cf85b9946e174c165459f858a0ab428d838f058604fc1bc859f04860b1c16682ef0b8611042dc8a2910be0e940ea8c848b73205c40d8bed1031167e63987ee8a370b0c00982ad058a146c41682cb058e170c2e9823704861fbc5ee87ec8a370b0c00982ad058a167c2dc88e30a3608fc51d82cd030a31d228dc2c5055a0b0c2cf851b0ba60b3412187a68b730ab44e082cb0ba6146e28d87bc8b3f16e42cf82c3055a0b1416582c70ba6090c3f745b98b3e0b0c00982ad058a238c2dc85df059a11042e981b3020e1fba2efc2ef046e090c2ef45b98026238c177859f058604fc00682ad058a00542dc82cd046e090c08c89250356061451b45b985de0a042e9857f103221bc402878304ba22622cfc281055a0b142cf8243058e08d416f827c8b3f1fb46388013055a0b142cf8c810502182c17c857f0442222405885e48b3f1f7417c85de8587004c62f82ad058a00641b9818505860b3416585c1046e090c1778a3705c2167c2dc8607071e177a492c86f117a20122efc7ed117a1f6a2dcc2c3055a0dcc0c28c7d14bd167e1568373030a0b1416182cd048628ec3d342c3858a0ab40098373030a28ec161859f0b721eac4168a0f058e177c3dd45b9858a0ab4009892504860b1c41682ad124a090c11a8251058a0b1c17782c30b3e170c2dc89b5936a1fca2dcc38f04ea206c2dc8816924b167c2c98924990308dc163882d0fb9249616187dd0026170c16282ad105a2da42ad459f8586004c62f80190ba2170c16282ad06e6061451d8819105a283c163857f10de08dc49242c398be00642e885c3058a0ab41b9818514760b0c3de859f0026317c15682c5046e0b1c471801906e6061451d839b0ba2320c067823505861fbc09f885d0b8632041c7834b10e61a6419c86630c9e24d4643886b146a1502640c2ad058a317c00c8373030a28ec1cd85d1046e320c058823504a20b1c17782c30fde1ef42e1813f100a320408387830b2e2262640c2ef0f7a2174427839b06720db40a4859719110b0e62f80190ba2170c16282ad06e6061451d82c30a3631f43d487a704863232636cc810f6931ae08383388a371eec28d85df846e2f8a28dc2ad046a2f0c13e838f18d90b0e16182f90736317c00c85d10b860b141568373030a28ec09f85df0ba20e6c2e182ad06e6061462f8243058e08d46418bc30196033c13e838f06961a6419c8935001a0054474851b1452217c643886c8a3715042a284ef0a3626c425a885f10e2262441e45df8afe0ab41108c6b046e320c05885de8587004c62f80190ba20ab4162848f19160b0c4444c638c16283c61982ad058a090c1668c83091e0b0c6454899874a18ee19f814f05210d1e2c9823b0786318a19fc3470c760cfa161c5cb05f2164c1d281d511320b0c646c23504a226d2645c013055a2224058813f0b960be42c98c7d141e30cc3fc87fd0fb6090c11a825119020ce41b6814919132da414880210ab22c9c1e080590d762cca643c51d138e32160d98c8181ca28e2247c5cb141e30cc16282ad1902123c641c2c7046a0b7c193448f8486123a640cc7d141e028404f839898ff0bbc1cf4c7d855a09d411a8243027e193263dc5931289283e15682c50026317c619882d058e090c1278a0f06fe18f433188730f7e164c2ad4c798b2e1ed263bc6590fd1297e15682c50596004c62f801914be319a63ac441035d21e623d887898cb191431b8340954b2a941d2499d84a208d244cc2cb058e170c11b86190526116c44c413f933a30cc1628c6f055a31d411a8237027e0b2c2e1859f8b2e251209fc2ad133a31d411a8c33058a192c0098c5f05de20b416188e305c224240e580af146e033c09f81b309ca167c52f80188b3f1fbc2e5848f94521fc209fc1cb046a08dc00a8109126a) (ReplayFast.packedGroup 6 0x108c212841b0baa29b40f28a6b030e17963e688e7059117663bc800b08aa11641bc837f0ff622ec42a8663151a21345cd857b108a094459a45d784ba296a229c1990a4510be0d5802d00e50ae60cc848884671adc02c408f846609e2005c2b908b2114c0058851011e18b421787cd10921de4177831716aa203a217c7cd001621442298459011e18a43478855085e27122cfc5c90d9910be005885108a61164047862d062618a434a880f05721de4211842508360dd43f28a6b18c60db42f2845908a6002c42886290d2a203c217862d06261ecc34788550cc60bbc22a844908ae167c4228925109a2fbc5cd811d094612d44188057128e055c55881ef11562b7c5c086c08b3f0cec21783130f661a3c42a866305de115422c847b0b3e20c42ec845508a6162c57185470c92189c14682910472012c2eb840b01ae2272313c2570de2175e354832e8b3f015c2d0829104a2175c426850587aa292a15cc45908a6002c428808f0c5202b405582b90d2a1a3c282839908b2114c00588510c521a5440780a30c5a02b419182ef0b3e0e7a2ecc5711099167e211842508360dd43f28a6b06ae318a282c45908a6002c42889cf0c590afe1dd896485731f34428808f0016114c22c862d0c520ae43fd88490fca0c5c40783130f66052417784550846109422b841b073e0e941ba81f514d6041c2828237057e0ce44228b9b02d2128a282c597117a0a3442682510bad0afe2cb8455089211642ec88410ae22594426855704ba322215dc13306a10ae61c782bf0d35023e3f2885113fe21243e6808f0cc60aea047c59f13fe212415c87fb0c4e19bc28285cf011d14164ff8849084a108c20d859f10a210bc15c862714d6318c28289b1057514163fd839b099614143d9836d0dc6211427e82ba8dc7115422b8459096e129408e8a1f067d14162d488310bb221fc420408f90922144217800b0892114c22c8505012a023c37183a505de18bc34788550d0219fc0df85b3161a0cfc350825d13491b8e55882ba8a0b21242128423083629ac6318851085e15f4389850505770aec42a4505874a1124340867f0b661a8435586e30e5e1414551809105b62cd40fc4aa3874a112438c88c5016607bc3bc836316621eca389c851109210bc2be800b0892114c22c82ef0c5e1a3c42a86810cfe16cc16b8b0d118a1aac17b80bd016a1cbc3d985050b522dac418462786ea2a8c4e28854857321444ff88490b3e002c3ac84230156028c212845308ae106c62683750f9a29ac63182b9066203fc088881d05920b3431381a9034e150215ccc6300160ae41a68c6d06960dc411a82cd01061c4a636c7590156028c1b9881d010606ac16781d505de0e921a6c18706990ae612582430e26061c15c8372869b0d3407142b98016214422984590571318e005885108a6116446f83390496090c389818706e60ae615c82bd0c5e06ac29a81b091bf1d6405580a301fe044440e87130486237c166442f8c9e10bc3478854989b283c3394aa38016214422984590d1e31fc31749ff8016167c28e8c4d10aa21446318aa313fe1ecc33986770cce19946364c7383ea1ac2636cb4d08920e841cf81f505e2173c46249ff8736108c212841b06ea1f34535838f18da192c4ff4c6d98da090c125871301fe061c6038c71857a0dca636c7590156028c16782c90106207407f81870672038c0d6816106d92a8e428885518c614741cd857d0016108c05580a3084a106c2d285a9109a20c43288c6d06ea1f3453582450bb20b3c42089ff0106255c55180e5030e0ce40d68363043d31b65a68bbf0a8e112433b86731812173c33388c5174e0e7a631c62717b1313628e859f0736002c428845308b219e434d8c4d0c5d317e12e833e989b15f417787cd06261ecc62681f50749313617783a50cc6193c22481f313622a3c33f84f30a3e28a42e785c915021c6c5f78b0f05b61bfc35b83db0476155c14883ef00b1273e18987cc8b3f21442cf87b30b4a16a442688310f66203c4e785e497bb091c6264aa38eb202ac0518713103a08fc1644a5f848a268a4e7c3bb12ae23b4072823713461f922cfc80f001621442298459139e167c42449cf9546273c3fd8a5f108a2e6c08e833e9737115422b84ac94bf203c1bf8a5e9547273c3fd825104ba213422a84590af5297e49e88549383077c29148e78486092c389459f8d2a0afc317400b90a2167c005442f8c9e10ba44fc34f0af50afe18b87cc8017002c2e1885108aa30f442a82bf134e213215fc6510cde1904507889f0ff50aee3478bd8801721443d987cd00160afc42685c313760aec428831308b2114c4e0863085770aec3d988510f9a0c4c11b82c70016028c312829f005a239c1b98187147708d43894a0f8cc60e3c42a49d9846e26ea4e7c379101d002e42887cd0f66170c00587e50626116422986310b5220c42d2884d13120a5e325884080171ecc42887cd05761f943128313048a108c05580a3058e0a5c473800b03260dca14bc2450b861154229864b010621045f48373030e0684389833904d60a5c426840b131220c246fc1a106e5181e06a83448b7319e41cc42c1871e1fea15fc5a50bad0aee3e685b910a2170c15d89d9139e0afc3488898857f0aec4e782c1057e0ab42ec85c311be21042a385c308aa114c2c089890ab220c41db840b00da)) (q (ReplayFast.packedGroup 6 0x219c3d181ed10a621dc1ba8523074e19cc33b852709f20bdc178866516a1325e1ba8672992b27141ba87990f36324e27b891a991f31b4641842f0ac2323a648c0fb021630a439f4c8f973e114432584c3138a0f941ba879916861e6a646c7a3191707b4644c3750741320e217813b06ae2f3425c84b318da320a643cc290f39320e1ab813b167609445fc838d17220ce411b8c830f6a1ebc3c38c8586ea2eca641c597051e012c0b981d507420dd43cc8b1d0f252e4607d810b172131de0838357067229243e3824b0fa531d639c824b0fb131b6636842f18ee12fc63a4c81823a246a63ac275069e31d263ec74304961f4263bcc7714a210ba63bcc6d04ea10bc09d84b318eb0d5c51b810702e62fe41938a49017e01740d9841d084e139a636c42f18da2cec0998357020e287c19c4c6d885e2cec09d864b09862e7c2ee8bce93bf204c27b827113bd10be21787ea93eb29343ad442f885e27d43f84c4d820a1d6a4fac35d04e227d43f484f713bf2a3c31f89df06a110be3ee87eb0ac20cec0a4842f07ca12e425f87f10fd21f9c27b8c6712360f6438a86db189a148a633c4f716c12a2e2268a8a98c70b0c43288a5064e00440048742968713dc5478c2d12ca1484334866b07b210c45a14c4d88f607840958488885f10bc3f88c418f1630a61ba89c497b3255c58e80eb01e62f0611c86a4885f10bc3f887e709662ea649e87e8935f020c3a3442f8906130c09d842f02da03e40828bcd0eb510be24184c3027628ec2178171135d2e6e28f8b0d07492e461da84270a3212b25b5c3b5095926be4d78b3585861f024d7ca490f4e120c3f0875b0b42002419387c100f226bc0d589c709a629e421d8041166708dc58ec3bb1436255a56fc3bd090d2a8e0f08522885f120c261813b17f228dc1a8817304ee09d421780af14921b2e02e875a8d3f1a7c365442f813e072c2174a5b91ee169c528c64b0985292e13885a50aed28de0b18a36949304cc4874a3b82de28de1038448839b04f407181cd1815287e3ec8a1d8486092c39c4a0f827a033c0714143802a050a4ffcc770fe127de26d84e3113927d609d86f293e3229419349db8876139a4eac213040202ba250c68d094215c24e7c5a5172126960bb817d0272019c0574947840e02ba3d9c00f0f6522061858880924b0d7448148a58632081c452491784ea15da489c05d02f9240e5fc85d891cf01a447348fb80d202ba473c20702f91bce1ae86f291cb01845e581790c4e00ec14d48e38a1a3052470c57b0ea615ca46fc5a50bfa15d2407c5a5101d087e2c785951075070e0d681b10386030410f48ad80fe06ca44fc4b50a852276007801700321d0a44cc46b0a41180e301857a9113005c00c83b29107005c00c800f0e81215625a89f090a3012c204484d8bfa2e5a0a1c275028521262fe85a30c51211608e81569083168c58e483180321c7a416c045009212a240fc8690cbe2002407c5fd0ae51fee110801a85bf201432f886e8017002c16f42c580160b12161c00b0585146e005851a8613002c184424f8016093a3f2c00b18cd1f360058c40827f002c09f47b380162f023cbc00b13e91de60058c288e2f002c38b471380162ea20fec00b03f90c2e005830a8707002c1c1400f8016003a00bc00b002d176e00585da860b002c18246ed801620b200cc00b00311b8e00589da8c4f002c47145d9801627522ebc00b11111166005890288af002c4fb4455801628da224c00b11c10c36005830c884b002c48b4423801622b220dc00b11f50c9e00589128583002c47240af801602ba14bc00b11050a560e282c705560e62067c1cd094d032604482c7145e00ec0d94033848e0a7c019802f092502b606480cf054502ae26d8b8a81470a1c0ab40738dfe0f5a005c2c110aa002c1bf880e800f001c376823c80171764005860b084a106c2ea839b00e60dd43f287cd0f2e091446f833906aa0d8c05180ab06e231b2055c00b0c16115405680ab08ae11640c380e30732051434684a30d3a14b429c81ac814701cc12288df06720dcc16482cd030e0a540418a3a80e701cc3d9407180e20a6a039c7e50f9a028c140800b0c1602b42248327101e0a5c0398423084a106c47386e306ea29ac3138372889302b414084490e26023c1bf885500161fec32a845508b2175c50e471380e60dca338c111010606c2224c7e5141e002c140860b015a028c2e58379101e0c9c338829700e6108c212841b06ea29ac3e6837311ce189a14bc7e501a60a5c005859d0892172c56983470cde1abc31e8b3307821562371c00b0b96002c48f885506fe2f1440745e58b9a19da039c00b0b9601cc211841b084a29ac2ec8375101e0dfc44c45d9976a002a039c0730fc90b0633187130cdd01ce2ec81070582002c22a845900e617941ab8339046e2f8c44f884c8bcb0b0403985e510aa04743fd86630016115422c833f151a29222f2c00b0bb2182c1c787fb03922f641bf86e30d390b06327865505822152039c42508360dc400585d9020e061c140860b01462e6c2ea88450bca08241b0881f067205cc0bb88490062130403945e580160a0430580ad01460c9c2f247598d521b4407b47138b96002a2ecc5d90fc9189e005860b0eb202ac0518425083620740418a508bb31de400582810c1602b405183710bb2203c193800b0c16) (ReplayFast.packedGroup 6 0x239e08e8ca491cb3274379c35d020e2cd4647451b8fd61f74067835d02c6146c5fc88e50fd21bcc08e8a1c8a3731045b180cf06ba058c5fc835d0fd213dc3f68be70fc21f04036838b0a362cd46318c4d026e239c0574c6386ba23bc59a8c4d02f12d8e067816316c6310246ac8d5021a0ed21d1c2ef07452396138835d027625844b488ef11ca0ed2600c3d312992d8e1ae8a5101f22d8a5d4c3d518012d8e1ae813b14a22584477810507692cd609980f902f12a961288b3a819f058c0678815166a321c1ab81070fa60ce412582430f8e04cc5524b35819e1faa543c357027629442548bcd120b03ec139c10b0769033e06781630cc6241409d842e819f033c1398163150e0d5c07d81070216043c5b18b35192a04745e68c9096c730a43cf4b35827612a45e683b4950f033c61488e18f16041407c8b350eb5033e0b188e1019e0d5c5288a1792761eda505c47b142e2592470c163019e30a41ab8a5112760d5c3cd86630c960ce442b82370cde165c58e85cb106a318c3e840cf985224ec3c58163019e1fa2465c18516c5033e1c6813b09520e2c02480af040e05d405f80cf035509ce0b18273102a232c3f58107190d232e46588610fd60d5c3318bef067208dc331875f071a0e2c4dd85cf0b921a0405780b11441232e52883570fd509ce5438ca704e6204c3ee80e5021e25cc4084273994e2a1c470856102c604ec25483d307c204ec07287ab0b1615841a88c9f04a209cc1c688fb1196282c2b44a87994e23840b18a871752041c49d8c9c950f158409d84a917f20d4464f83d307c20944139838d015e23ec0bd8207150e32ae6148786994f23840b18a51175229442b0893b06721f441258243193e04cc3a14aa582f205dc02181fb02f205dc1c580c5015d294609d8a3b82f205dc062844891c30d5c470811d02761fa450ec4f7093618fc54748e186ae058c5528a4f094d10be51a84a682c7058c21788e11036287443387f114a212fc42f847b12e223840b187f106ba28ec0998a3d97d60ce251dc8e102c61fc41ae842f10362874528806d02e6058c470835d085e206c50e87f114a212fc42f806d14761e8c1f18449019a0dd46538a3d0815329e2d48bb510e528ee1ae8a3a99271cd42f94bf1847e0a6c1818311015d2876436813b09720f843f88a1d0f4626164c288be926709b414d416391c20d740b18bf1126604cc0af8ca9067124ce5f8816311c20d7449980fb18ef042c47787c69267058c21788e1102a2fc463b806d06ba05cc653879d06ea324c3af86270cc624cc15285a910d532a612082490f8d31de1f08c7714a1324e12287d298ef0d744778c7701f6042c3e34c77839a1f1c124833897e3058c3f54a5d8a8e2e9a524c10501f21f1a0b1c16314ba292408e813b102613dc5f88c76949329740b188e11926204c52884bf102211ec4b8806d09ee0d745244ca786ba01b451d4c93885e12cc25c881107c2202c610cc2110fd29760b188e114ba047409d813302be0d7452884bf192532961ae8c93991e324c19c8ca3848209243a34c8f8672320e12082490e8529760b18c8f11c2320c52e84f700da0d7451d8c9d98521e6a52ec06d06ba28ec49d8a5c9477041c51d8172991f058c5288c83885e320a50ec10714392fc648d881282c7058c3ee4be787aa126451bc63f0d01058e0b18a37154b26c427b87e8951b1bf417f4a5d917e1e6a524cc8f02e528de25987e6928f07ec4a3416391c2292451b8045026604dc21784b9023a2a340b18a5c951b324c4314a5d97ce13dc036835d071602bc5f888650b0e178c27b835d151a2a9433d82ef0fa2094414d8a5d048e1d0a5f3c35d17ce0e2c0574be792362fc45f3886497e301b42d4830b1242240415280370e8528de52488e1085e12e41f1806d06ba2fe41a8826905d228dc3f487ed09ee32740b980e5117e0e34057892711ba1e841db85a917e1327627b8c8f83aa148a51bc35105d22fe425c8a3702e603e408287430e820e340578927003622943944a49890610bc52480e5098604ec1f087e1132a308631f8c9c97fb19fc5f785e9150119ee31e867b0acd2926470835d0906130c09d835104d210bc1f081cd0eb601840b981d5130a148a50ec13b06ba2fe41a88a3705d205cc0338bfd015d23866108c8f1342308440d886d191e2384433847b09120394646835706721f645248a1c98ef192c4084c219842205433188e112092a5654a8b3a984330842178c8f138a1f4c1ba879d0a3631da63ec64b0f692386647842f11c1308649e89c5191e0d5c21788e106ea1e6c3e881070a36292463e833891c304ec25c8b3b07c20ba461088e0994311541674c9f952a0d42482c905102532764c28680991f323c3f54c9b938a21b264cc39f07420bdc5084c8f885e1fc45d4813b190712e45fdc3e1130a26c25b1c1fb03552d46226847b09ee1a0c2f6852303c207d436284890db204aa5a7c2af0b8123ee02188fa96670be45b14a5b8022061c4fd80ae91c32fec1b9460580fe0062217c42f06ae2fe4599827116762ffc09d813302ce220447082ed0c0a296c1208b4e94b709c459d81670276296a599cb51102a206c3d5842f16662e4649e881296670d5c5fc813b096612e45e6881110160e342d08b9116660ce2636c0fb02161e425a8cc6d16a21e74614886c96a3320c6368c8f0f7e)))) (q (q (q (ReplayFast.packedGroup 6 0x23dc331866f13620bdc1788be10b92173c27986cc975305245cdc19516852dae0ca87f7168716842004a1d87ca158451e87e88daf198c5778b6e8a0b07141cc440187762c744ab8487047208ec23f81718d521b4407a416f8a0a28f2000cc0916261b0435689270dae000409641698802033c0b4817102de05b41b387d3143a0b0c48787c696530f044b2497f868224641a08c65051a190451f855d05ee0bc433f85b307822882379c5770ae208bc594449784ba162c61a8c5f18ca125a139c25d127e30d462f889b06560cb40df85ed025a1b5436c82730d4510060678367080205a40b8816f02da243c379879105861f12379ca1d0f89100620085610de61ed44bf8495147a0f94261497f8de61edc25c87af019e0d9c3d4840102d205c40b7816d02921ec43da8595163a0eec0ca8b430f4a25fc331866f0b92173c279895716c7121c38d802708fe2d4636780f4968728743d24a8783ea148a379c6f3092a130c20080cf150d2cd61a08343024e1a9a552c5dd04a215d2543c3e50ac228f43fe856107ca28f441f84f7165a190431f8b3306821264341885d04a20f4c2ee85a30ae928f6633844d1685287612589708de7100406786f306cd282659686830cd2114453a46f38ac21bcc2618b9f0cc619bc4d885dd0fa2172c2e485cf09e62f3c161871905a209e24efc597108608dc47b82f705e21f444d8824b048613ec3a186ad0d82034c36b812d0686191459b89db8786157247bc597074a0a3414981e103ea096435686b700b2007c57c46f38de605a40b8816f02da12e419988f713621f3c277890f058625c45b548f78b2e23dc4b8897f09de12b41e989db121e0b0c38f49db87760fbc1f8851f074a0a2458e497f92321a0c1a085dd04a215ec48782c3076925c604181b30356010426989da91ef26c427784ad07a6165c3e488e511ee0fbc1f8851f05120e92493c6a3166e11fc1a180d5091123de2cb8b1d0f91239e24388e587761f22379c56102d21ffc3fe84b90fee0eec2d089b109de13cc25683d30cc628a42e585c90b9e0fbc5cd867e8803100424a84c307ca1bcc4258b4310b51bce20084f7019e1bcc3f98c350f551bce067840111aa033c37948d589ee1ea428d87b48de70524282451b965a19041a08c670ac61a0a282c4f7151e30b448c863f127e126c5a887fc880305a4200886310b612e41f08c211071100606784010a0a202c25c88128a0b052428284b90ffe1edc1f3c58b07cd14163fb87af11560f9a200c16907ca130c1f28bfa87cf097449f8c5f11360cb448c84510bda13ec09686d50db22cdc139c6c505ee0082095c35d02762edc52888ef11a9033e095864b019e1fc2095c0cf0256217a0b1c40107c104ae067881b10da1d940b183e706ba04ac3d181ed04e6019c0368bd5107a146c29184ef13ce219c23d83d5091227240728a0884e7033c3f883e702c60d7459a827310ce11ec4b880cf0fe20f9c0b1835d166a28f2095c7f106ba1d9419d8149032a041c52888670a0a019c036883d0256146e4728870825711ec1ea849d0932122424381bf01aa00a409580f50d861b52282c10706ba1d9459a817d17562fac10380af04da189c14d43e7819e21b440d81630f7e1fc41ab851b150e219c23d848912ca03941f3804b191a165c37943e7876e05e40be811d03aa127429383d307ce141228dc86d191a1efc438858b06ae21b40838a5110ce0f8c23d8965076e146c02586f3820e0d5c19c8237143e0a3c0998aa48a3705e40be811d03aa127429383d50a0b116c204883c819f146c3258505102a033c1ae851b02c61bcc54389de8de7141440a80cf02c6205c379806d10160f845d4896110251bce0b180cf06ba146c59a8505102e20543a8827307c6204c27b8be7101625fc49388188a0b146c067835d0de6010c033864b0a0a2396138800a8a0b033c37980670a360d740b1850501f604cc22481768a0b058c06786f300da0f844b0804b0a3623944348859106e21842c0850491cb01b40338061008623dc1ae88e50e8209a400548e589ee0d745f3871f11ca239c47748f780c20d743a188ef02b6323a379c51b019e0d740b18b350c961bcc5fc8a1d0b4e22d447b824104920ed250ec35d04e22cd4543864b143a216441b886119520a6c313817d01ca256250ec35d04e22a1c59d811d166a192c50e8857106a320c14d862702fa237607289568de723740b180cf06ba146c59a8bf904e60f8c4bf86f310d621a465485e317ae094414d800b06221f4a379c93b0de525fe1ae85a912fe10dc12482a48de70f8c1f2835d166a210c43188570a8e16043798c8f0f36039408581ed086e1d0c24685a904421224293843107862ba4432427386ba04ec528896111de09ca472c10716c523761f08163019e0d7428d8b3512c223744348859106e21841ea89c9023a31dc0bc48dd82c6033c1ae83e112c22fe428d88dd11ca13dc5d68839177221ba5d6cba9124e20ea46ec35d166a23744bf82a512020924641874117521c7a59ac0fb026605e24bfc35d06160c7c09b8449175923761ae897f10c6216c41c84f70776246c46e811d183925fe2be88e509ee2cd44bf8b63917e1e4a4bfc35d188203ec4bf8137180a0c2c5b1497f967609444bf4c4186ba2eac0bc830b026630145b1c251053608dc5498ca2966b0d740838b3502f2) (ReplayFast.packedGroup 6 0x206c645800110a621b440d80cf100e217c3ec87f10b2e05243d18401020e0b0c41e88f705de05c439c824b00c6020c14a8970911f0aac282417181a6061c0b8888f01c523de2cb83a511ee158c0f0823b0472249c35a86c100b22bca4bfc0fb02161ce21f3c9c90e220f62000c3e7102a25fc000448f86c60dd424781070f3925fe614879d0fd60d8c083848f92f61f4a230c23f04d60a7a1f3c4610c961f74230864b019e123c067846112fe00043ed8c290f16042433187e30f822eb4161875b003a0184123808300820edc1e487e10b2a2cb427983e70cfe1914195832d123a20242ac448f891e1f6a230c00108c2204461487990fce209c3e744618002033c23088d30fba1f14122833901f6042c3c882ad06e62f0c0e5839888c330a423087f30cd3198c3348c970f19270e072833892f7091419c482786c61b661228c6a88c30a040a484610d870cb40b846698cd21f6c0838c4a8cd30d8c3ed45258b0225ea28dc5951639118613984610ac6179c1a0852503da2eec1d2851b0a4d118627b846116bd14961a08525068505c6323832b0912121c1e181708bcf13ec551409b874a149c16b809a8a370b5404d446184e613dc230851b0252319c34181f507aa0b6c2f38a088ac707d41d280bd0a4d146e27b851b147914961398525091218fc497867f0db20b6c362452584e6035409686d50db21b0c36280f505b600a4543427388a2113c3414169860630fa000c16900022e6a0b4c00110b220543dc80cf100205a43f58a6704e630a43ce810710c21f4c42c82c30a4a158c3e3818701c60dcc0e78c1e8ac7041c125808300c601041db89648a4b218415f8836850b06ac0d68089057a209c2734273936213bc0a48847027e21a446a883707760f9c25184a70c8a0f4c08e855d07e20a1419f413f8b16125c1394001827e2e44000419383260dca24ccc351386317a09fc001019e04fc622864b091f2cbc3f4446189ee2cb4320863f0cd219ac1a0812909321a0c29282db0ac629cc2f887190e7a1184358413f800231bc0008169019e04fa1f3c343138626c209fcc451852192c0a483e70f161f8c3f6848f0f8226c41de813f09de13ec3ad88d50946129c00e87e107a6047402a833f0686276e19686a687cf125c1f345e78d061a042f38abd16b924be23d847f025923fe03180408327072c0c941db82162aaa09cc139094906660c38c1b002d00060b480010f5623fc40880cf0fe620340ed84ef09e613dc40989db102e23544058663138a19bc33f85b317b206644ab41db8d02246429185210c7e19a4335834103d6076c243825916f923fe00087ab02d2204406787f30292165c4d884ef09ee204c4ed881711aa1004405460f967a0d0204dc0bd0136183c546416f848623fa000cc2902d205244ef80010f0e1e6449e89b1193a0f9c277879f11aa2ee2000c0cf00022dac00089df019e05240b7893d10ad05be4d884f309ee0f9c4318b9f0b2e198c33785dd0fa210042e585cf0b920b0c41a88650e32168c16882790ae500060b781690002198c33789b10b8613bc3d283bd058620ac39880090496020c49749db8a8e161412e8c5f023a1294359c3d30ad1059621b803f0819058611d89da800312540b7810713be05a40a48001107e1acc63c89b109de1f3c46a883315be0ef416182370e8e0ce4253816502c225c256fc4f309de2b7c505834295bf1904322832b065a28fc33f855d0b66300a359c3e710b500064ef8169029226c4279844f092a0f9c2cb80010cc619bc2e585cf0cfe172438c86a1161a024412c86b30522284e0108058800313ec277849500020cfc505c11d094d23561ee84ab023a284a000c44f04b2095460480010d820d0c59b864715bd05be0678b3302de1ed43db84f711aa282c51e416f8fce277c599814902de2f5250ec2db068105be067814907ca28740b783e710c52cce3d389df0fce052424a83e702d22ccc5eac59708021f82599c7ed07ba284c08e88f494270cfc1a182510c82284a4efc93b019e1e343a781690ffe198c33787db1362170c3e184ef077a0b0c3d685cb0496020c402892f859e24bc22a43bd81f22eb20b4c3bd17360ef45c880cf02d20ef425984bf18521e343c387950f361e4c27b8949166604a448c89df06810ef61de881502d2321a1dec16917aa1eac3c78811019e1fcc331866f138a203449e89b10cfe204c27984fb0b6612e440583bd17b207ac15c864708fe2f825ecc5a10a4e11745ec871a877b03cc1de848c97c31a9c1a04bd582d22f546554bd783c231ca5eac169185205243cc893b193a12e45dccb430f252a1e4e5867e82d305a45438b9b8c961faa5c8c64b0fb92a1e0b480cf150d2dae3d48b2f0f6d2a1e325897f8fb62cbc4bf49df84b22a1c504497f89661fa21e6c039079905a64ef8815019e20043dc885902d2198c33f85dd0fd6041c19c823716d6299c25c8861092e25fc4348251179d2dae42c8837150716841dd8a1b1505277e0b480cf13be2dac26187a7020e1e9419c8bad0586092c3984b6b8f6a0f9425c87b711aa28f24efc9df102205245cd880b09722e424efc169019e19345b584b913be1ff442b8b2f89ee2cba4efcb6b09720f94083814902de1ffc4ef833896d7041c2618b6b0f9e0ce412582430e8e2eb609a890e96d705245b5810702920ce411b8ba9105e)) (q (ReplayFast.packedGroup 6 0x1a0405785e9016213bc32785470f62140455581070672108c11b8a93144220d2555ca210f35140625b8aaa8933198c614864f155e026c28e8498884b193c13d84250ed227141ba8500884b198c327809b0b16325c3b3876b17f20e341c584250586151c22a82970ab62b445f041198b9e156201dc18706e2046401d8a64895712d42554b3d8cb62cf44c04c25896a0f8258bc297162d08be1178350966b182c558c64f04f504f609e890e923323ec20441bd836e2ac43208342837706f40dd89190685133e23e84ce94230e841cf80b914212ba623d8ae88cbf01b461245858cbe16124c9c5a713251cae576872a95d318e457449618ca6258246ac6611669196632d88d4892f196424b4c258c9610da525c4c1149524161ab890480172fe4005487d8586309233dc6350cf516162c2887c97e3004c5f849938972264a3e6c6910f9923c632e88f0980b19746024b7184262dc2511c695144507e608381f8879b0d8463542e3887e0f32047c2e3011d30860fc8bb897db019c14d43f58a960eec2ac861107e92f562ce8290874f07a41d34899966e0d0a199c4c1113109ee50387ef140e198c13d809b18521e844d884ef0fae09141618333171628242bf81d5074a0bbc5018bd18592252c15582af085a0a5a3f2c7e505912d7e195898c948f2ad455388c4931704744e449698b862d3a44cc06d15e514063b687670ed60d54122889884f709ec50387bd0fde30a43d0884f0cc6026c3d887d70cfe1a041618a09066615fc0ea83a505e20bdc33785c90e3217c42808c4286670b0c199457f85862f5224ccb5f0d010cce26d84e316d619bc00d85c30496020c4a1800e851706cc041873084f7158404d857f131609ec52387bd109e201461884971076219425a849884f715843318bed0f7a1fbc3eb8c290f422fbc1618a09071609ec3d88c2d0cfe17a414582ef1452170c4b48333069a2f441674969867225a4610428b8f62213c1d281dd03de309c23e8aa70cde121c0a88557051530b65f787bd10ca19fc34085e9156e28824c5c98b148e1ef4427813f1009291e3318a469317026c4e2837513162fb43f787830f420d5c25b813b0416041c0bb498b86ea026c5f687ef10ca1e0c3d0835708f6041c4c58bf90716108c41d4c2b992e1e824d5c5c30c51262e1ea89ab131525ae23d8125067e25ac24e488f83ba223a610c24b003520c600b800f1061307660e8842983f01740684c1d88a2113c6154c01841e106a5fec2db0e312fee603808903312f861b881aa97b31d341ba878b0586082c0fc8bb909b6138c5b58a790eb60abc041824f0356061422a4a11837228425eac1ad0366061c5e8c08300352ee616181b3035a020c0c3875a975b061c5b581ac96fb015c1484b6f80fa106a5b5c4db09c606625b1c0ff16452d7e57f83a1037232625aec5a906162ccc136829c966716a41858bd1015d2cbe134829c949712dc1ef8a4a963b130403688d102f204ec1f14af38416041c0be498b93162a120fcc0f91899024604881f892c315ec1e9849c88471304211817702fa04dc47d46d98cc6325c3cf86d90fa9241625b813b14a22584477890492c312dc4b04adf8f261b643e448d18b522342561c3e1145a20d255ec3bb11da08dc63542278f360eec4c483d509fa140c2e78685044d2aae09d8a2d18022cea478c47b172511e6017803d168107360e683fb848a09041248728839b1e9412582430e61026e04d867907361fac0e687b90fa6198c33f85dd0d36321c12283fb074a0bbc51485c30b96224c4a5847910d50fee04d81cd0f7219e41cd87eb0fa60914000877f1852321c1618af106720d5440086630cfe26c442381dd03de0fec5538a2912e6173c2d988c2911f07bc36041cd81361f4c1cd86790002026c24187eb0cc6321c61489b10cfe19e41cd828105862bc451481cd06da0ce412587c7030e0a144478372839b0a0453382c30bba1d7c33c85c30b9e172c2d9886b11e208dc1258b0f0f8e061c14281d5074a0bbc17b81cd1442218251ec11d121d0ff6051833e8137198c1fe81f3147a026a1fec3fd0cf20e6c0008777145230a420085570b92173c551cb6309192a3611b866f0aae2a1e4e1848c87fb19e41cd83fc94eb03c456145cd827a129a1fec0010d3617341fe489986720b0c56845cd850217340f9866301371a04279844f013517363b586630cde170c4d8867f0ac610042f385dd0b9a1e0c4e785cf113129ce02b85a10525298e2e4866e8f63173c33743fd80020ff40f98a3d0f62198c34084f3013528f633186810cfe2d5417882f703e619bc2d98a810866149a507cc190c5d0ff63bb87690cc619bc200867f0ac6179c2e685b30b2e146c2e78b0f0e55026e2f3809a87f703c4074814b06860cfc320832b0cfe0b6c531428b85160a4c16d859d0b1629d20e6c1cd141e131c1fe83fb0c59282607f81110035277e3c387a5058603fc088873093332cdc5344025804a0fb2493c15900460fb244ccbfd0f011cae3588a810e5622622e6c5cd16dd23de2ee862c87db12342938159016e2b141f6846b00b61aec39548f1864e0c64449409b813619fa335c0830ee5100633580cf89e61a02000c0011332000440d885f0fe2033c3df8363052a19dc5d985cb107a0e7c3ec887300da16a417788f0852b0d8c1ba87a30db21f62067c00110da) (ReplayFast.packedGroup 6 0x19fc2ee867d0aae0eec587871f051611c40728acf05de18bc29a852d03562a8420446698586193c13d89290cd21b640c48185030e19640e6873117420c4c1648893055e10b440e46d98cc60b0c327809b0ce226c433f84ef0bba1b9c0e687310db20c4c07281ad17162f42373c01101fe301c5b78bac8db31cc4189813f12ae1c7a334c6631252193c04d8149136219fc27785dd0db210943348b8b0dce03fc5fd46e78ce20b0c2418741185e1b9c33882810fca0dcc03e82c3076a0aac19382790af51f960d7820f03fe207422a82ca8cd3193c331867f0bba0b0c04d8483031206140c386590e8230bc33486e7885a275c48285a3079d19a60c28659030e062432786630cfe17744d884ef05021154334819d03420b2c40e847701a218b429e840500e91b6632789b109de2e2c07880e901ca193c331867f0bba2abc14082c31252026c24181490db206c433881ad011201f40ea819907a201bc1d283b505de165c3d8867d07761c7c23884090a7218ba36cc64f0cc6061c1618929030a19643d88597076a03c407480e50cfe26c4557809b029219a4021867d076e0eec38f8a2908e210242e48557096a2c3c3a18a2100a20bdc149467d95ee2474581871b17821572334c2c3030e061432c83b50c9e198c33f85dd136213bc22a841d085219a4165807d015e0c9c1748a99028215ec2568741092e2272334c2ab162e207232cc0090106092c65044258c9e198c4d88bef0515108e0ff81aa8517193c3318aaf013614745638ab50d8a1cbc4b98aba84e723dc33e422780162f1c3bd8c290f32082c33c86630f9e1f9c08382c3175a1d1c0048083049606cc0d58c6b09b6138c0c283570cde208c2e187e482e30d8c2d48b86827f11c42d4862c81231fb41ee87e88017108c005813f02e22f1c61482270c9e09ec04885810b2a1b6413987a70f4a1eec3c38c2f13be082c16188b1175a0a2a139c8d10f161f0459e87ed09b6138c6178a788123089c331864f04f6147413989b10cfe1ec427785dd0cd2109436c86e7098216a40368c23076e2474468878b0f822cf43f6809109b6138c32c8c2f1139234603685a906c60ccc47c87888cd31774331864f0f62151c2f486690dce25a426085a900da234461183d3076e15a44768251046e0a8414f836306261f024b4c7e106c62b7a373c7a50f5e1e1c2608471041614f450888b08cd30eec5498af71545089e28e86630c9e09cc4d8867f044e0e7a211c00b027e05c433487a8827f05c45e3864f04f630a4211851d0c9e165c4b48273027e109436c84c10cc619fc2ee89b109de1ec414086e717b22d3c32c8bf90f36082c61789f714652fe628e864f04e604fc4d886630cfe1ec45318090969f1e7c105810705862eb4519874109b6138c0078a118ba22d3a373c4c109de14743c487d50416196451987d109b6138c04885b114dd1b663c987e10f9220e4105810705862eb4617871f01061b640d944258c9e198c33f87b113620eec48e8af70c9e19fc59a8425012309cc59a84fd0a061aac58687190dce02441d2413f8c9e04fa4b4c2730c9e2bfc1d081bd1931108e614864f0f1a198c105867f0f861f6c2ee810705862eb43d680830366136c271866f12d22a620b8c76f084630a459a81710ed519ae501862c82e31db43b482450f060c4c331864f02e219ba212cab9012a1c620b8c76d0ece0b0c56885c3059e05c4335442387360a041b68bc70cc6325c3b6876b0ece0b0c5688be10672092c3b98bad030e3002113c2d71421002e6148bf90c9e09ec5e3800b0e9a1e2c4e287c1167a2f6416184e316d60d740fc875b0716108c0308247010630ea005cc2917f20cec5e38357044e0cec212864f04f60d5c0054bf98eda30a43b386630c9e09ec5e3876b05862b441c5838d17c2115414b80af00fa06ac501888497c3004400487728cbf0164149400b8016197a5e3c64f0cf20e6c000809b0ef510961ab822708492e1e03688f8967b0dd459e4ab9955e1b3455c8680967b1f043c5820b0586308258ec3410686098412f898c93070f5c4c14adb8aae2c3a55ec1e519112a9600d82430fad292e03e8be114c927c6128833e9117222c0574913824a244a4f1c113036526fe08081130f8d2586171849292272e1c4c0490588da174c56d43bf877e0fc2473c125167a2a9419f471385862c421d3c2f7074d1b6626d84e3001d14060868912822f139426e81988207045c081877286530ca42e0400b8db22fe42808a4b04e21c4c033800a8db3041c07d810b0f0e1cfc2d2827104822f1c005465f8db21eea212c64f04f61094614864f0136197c48288e7096e2942473c64f120a2fe43318281013626fc105833911ce0b0c5d689f104961c7c15f874291cf0ce432787d108f6239c1268bcd04ea04744f1896091cf0ce40188af30982239a4dfc64f01361e6c23d838b084621fc3c94905820e03ec08587890e7e09d412189be8cbf1f543cf8c6b0586041c105824b175a1d0224cc0fb0e8111e6085871e884b2fe4327809b18521d9c3b582c315a20ce4125838d064e0e2c3b9820f14b5089e21284990c9e09ec3318c970c9e026c2b08bef155e140448283e308f22b7c2c48abd0f36089c47845018f0e041c10583390f4a2eb40e64479963a13042d484790cbd126624c86630b160dd45f7864f01362fe41c5838d0cfe))) (q (q (ReplayFast.packedGroup 6 0x3940888935033a062c3948471002601bc3d281cd061616a404687c3165a19fc27785dd0a7a04fc5f4821a811b0d545ae406f8c9e026c0c5847107ca198c3d8851d158e26c433f842509de2ad455385dd0faa14f457d84b50f861f440378a8b1225021632781870312026c0a4808501c229bc271846d0366058c3948009052e189c1c582ed136222ec2778a290b86111c31783b70a722594046416383aa05fc494864f01360524009829705a20ac41c582e90f8622ec06d81a7074a058c2e48a28833f19242a7866e81c3193c331867f0bba0dc407041638c9e198c33f85dd136213bc3d887a50b2e0bdc0b18a21011b129c3e84085830e06140c4817f1252193c04d81a5033e0234236844500fe021439482c505620b841c582e905da26c431687c309de15f406d853d02c6069e120823482c71f0c32786630f622abc04d87a514f623444728bcf096a1f5424b87d0811b29bc046800900f202bc2fd82b301c330f42e0408d8c9e198c39482b50cfe177450185c080df19fc16d85eb067e049455c402d987a193c33180870f622abc13d89290136147433c839b00de1e94046800d0222092419c835506e61f0c1728b2d0a0a0adc1cc81ab0b6206d401c802d01c2239457b89651185038623885a902c62d02046c0870c9e09ec03787a50cc624a404d808d01c2039407f818b0e52004c62a867f0bba04fc31381af09b6138c53740e1836206ac26d84e3041e29bc62a841b00221ca2046c0870c9e09ec03787a50cc624a404d839b011a039407f81a703521ca40098c55136219fc27785dd01c211b421f853d031604fc2d4821b06160e343e1421b896a1f440b1804b02a9062e472848c82c712d420587d107a6244a070c4d7003102363d2864f0cf203840e680110cfe17740b1808d09c6106c0d641638142027c18f8399027e04f447289650fa1038619c835506e60b942828399035a027c271808c80df24a4327809b07360524140806f001204440708c01035503860888009006e01e436c406f9252193c04d806f01fe1ca40098c5502c603845e18297035e136c271801881c301bc0d4892901fe1ca462a80130c9e0394563859714f6198c557809b073626c433f842509de17743ea8bc301c201fc26b8a6e81c30a0404680af064611b41c6862d0f86168c5ac88e5091501be327859714f60a0433187b1155e24a404d8483029203840d881ab09c614cc107852f0de20f4403788d111ca106c024840881c30e6c070824d02c708c41b940e186720db41a6838d07160d2c3948b3900260a5c05781ad00fe136c5374087987a108c327827b125203843c3824506260b3c16482ab055e058c043867d0022062c0c880af010229aa043c00900f6021c057818f14d5058e3c383131252091416482ab059e193c331809b0736058c33480110436020405789ef01ca19fc2ee813f12ae1e4a10dc011048a19e4045809f07320d54599833911ba1e4a0b1c7870626091416482af05560b3c331864f001201ec04380af14d614440e7867f09ae1774298813f0b4a1e4c1f082bf095a1e6a070c64f0846198c3d8879504f624a404d84830292165c53d828b0fca19f400880d301c2062c0c888d108aa0edc1dd879308e2086c16782cb046e0aac15780af14d602c4223866f0b9226c433f84ef0bba2c3c513862d155614d429685a301a2058c252421b88e2004422a864f073621142218081043602bc1c582ed13621e3431684ef0b4614f43cf84b5092e1e6a422c4710cc6193c0458a6b09d602c406085b1185e1e7c4d88bef09de2aac25a853c8fcb0a2c14089290736052412587e50496002401a807b06720db41c581cb015d19f639f801302de072c22a428b8c9e165c53d86630f621e5404d884508da22c433480d30cfa23441db83bb088e1e4c33785c90aae26c433f84ef0bba2c3c1458acf05de0bdc298862f1556168c29685cd0f3e1e3462f80e51181234657b8b030aba2e142ac467d829224a43ca8845116219a406980110c9e026c236859714f60a0433187b1087e020403788d101ca03744d8867f084a13bc2ee867d0f3e0eec3c985a3122218b4205879b08aa0f4c1c689130f192346008839b18e21b62458c64f01360a0433187b1125214741cd81490012092c04382cf08aa06d445880e50cde25cc24485c908fa2ae2458c339071a0db2422cc1b0c9e165c53d86630f621e5459a8a6b099226c433f88450cd2034c581867d077619bc2e485570e362c3c352828b0e32095c567856905ee2bf2422c64f0cc624a460d8a6b0cfe13242cb8a7b05021ec43ca839b029200241258845059e0bbc22a86f10cde0e940da867d0b9207bc56d8c16908b092c004803500f61b6619c832706d919a6484873e884730f4327827b1252026c3348b6b0db2073421181a50fcb0dc416644238c9e026c211864f01362dac0e6866309c6136c1618731076a0c4c1648893055e10b440e81d3039e19fc25685dd113a04fc15f871e8db3193c378809b16d6138c16189290906198c5148aaf0db2061432c83d1076a165c53d87b10b9226c433f84ef0bba19f42ab83bb161e1c7c1458471159e0bbc17b839d0c5e288429687430812129402588448db324a4327809b0db2108e08880830846196236cc64f0cc62abc51482810de2026c5b584e30586120c0a483d1076a165c53d87b11362) (ReplayFast.packedGroup 6 0x109c1db819c8187012403fc4ad0eb901e61c983910ebe02bc0588311112629942e185bd06e20d342208a390cde17540788641163a0d044348251101d01d60728af103e614c41d2405f806e1f4c10f87c30516017c2eb80b10caa07cc3d28a6d14ea26645ac8725090e0eec58d405f806e1f4c3e1828b043e0a041c883930bae02c402f822103e60e9432a85310a4e1bc40788b810a662634003872505ea0b5428d8b1b0c8e0d0202fc4830736052402f80ff030e038c1b983eb0385017e0a483fb02821ca4088807900be01041db87d3090605245c4896509de1f4425381a7098d00de09f8037071e110c161839b02920e4413c8075162a08dc12581cd0f5a1c2c32a859714f62adc5ac8a690c8a0cac51f855d0b960eec244801b0e3e2b3c4db82f10e82263462f4075832a039459189df160e165c53d8ab7084900de1c7821f027e0e6c0a487c306da14e41c882970726175c0d08339046e00dc1268015044208c40a0837302fe062406d807f09c6069400c85b1016205243d287cb0b2e29ec352826716b2012c03a899b090e0a4c3e883c105e213fc3ef407f836601fc06180190a821a3c3438328806f05241cd836d067208dc3e1801d006e00c4133c0b10f4a1f2c5ac85970912121c56788e505de29520d0c21f02920e6c2eb839307220a5c3e18337022203fc39481410532099c11a837304a209f40d0833f024a1f4425684a7095621342b6856f00ea0c94250853701a1099e1b882b504cd0a6627184db063d099e0d78b8b0c0904fe1c7813f048a110c16182810292099c19c83910726050419a80090eae011c024874f0a6a0dcc0bf818901b6108c3018577085a0a6448544238e82141c3a1847b024a26045c1833f0656098421186b5111e054c0ab80f10166016a283c5130a0d14d615783710a6a06c4044842d0a1e2e2a29ac4e309b610b219ac0af052e0c445254267848a110c16180e5066a04441c8839304ce010c023829b0626283450442c58c2e0f0c2348341166e1c92133c2c3084e02bc133831114c9099e15782ab0586107440e87b306222564449871f1666175209fc38f0a3a00b40a487c30caa099c00a80ff030e038c1b98393023a05141a184950c8219bc2e5813e84cf087c3e1853907220a5c0a483fb0a6a15ac162809f028217ac3e88125067e094411a837104ce136c1a645eb8156141c133826b046915ae1fd821f0e520e4414b84830726175c0a0807900be06cc02084e3076e0f2c4b281a70fa114e627785130fbe1f4229ac3fb066a039410f818b07220e4c5998a0d0fad14ce32a833f0686226416a86410df619bc30882fe8a63149c2468a3902b2008c30883ec8a5b29ec212cb5909110fae4e382b6869b06c406081ac863f044407f81a30e52315400c430b86160c4c10fc0110012004c39441a7894e0fdc256419d80be091c020414f805a053c429819d069a21ca0cec4830c9a053c0168853034e1efc1d0821f0fb207740f780e5029609140ce8339073e0b541aa833f100d087e016814f034e1efc429821f10e214b43d1889710da1f641228ba112e6219c5d9883d10aa2e9447141a7805a053c4298530829f0fac0a78653112e11ec01683a103ba0c7c0d3891b029612220d3cb7b034d0fae0a7884307d60d3443243eb829e210c10f8863112e21843ae83eb0d1e17645d98b95014220d438b84550fa10fae0a783eb112e21844238801024a0e840ee81ef033a0cfc16a839e87d7053c4fe8897005a0e840ee81ef063e0e7c5bd842507d61d3c0ce834d043e0b44178880510061ea434785fd172a16944454425873e0bbc0a7875d069a087c0ce886510c62ecc168868f0e2e20d216fc6ff057f0f644e4421f8ca2151c2c083a103ba07bc1cf8ba70339053e1c78897029e087c423834d10d5087e289814f057e215410f82df176620ea15fc14f10ea0afc5e28805109e21bc44d893f18be0e7c57a8a7b05ae2d7a15fc875057e0b7e2e58aeb06990afe1cf884f10de0b7c52e8424829f225c0a782bf0f72211c298c3a103ba07bc24bcaff0339053e3058897092a0a0415f84970b4a17f44d3857307a62c7c128814e857f213429682be829f20042ca83bb07420cfc0a783f0892f225c2988847103e151c2c0839f174e109215fcb97057e24b424b42bf8c02144c347849507c212b402281cf015e0afc5d987928a63225c43445078a0e12b2297c4ad18220f82296c1e50741141e61284a68a0b198448944cf89de246a24bc68f08e2144c44f4467824a2604094833f1052276a221c18716d61b9a212c3a1073e07740f7888688472e0455643eb824a244c3ef833f089a141c16a8732869b0e841cf81dd06990afe14b889509b60afc2fc87b2869b17945bd89788647119c293431f889e0aca173c56b0ace0fac1eb42e19086231215fc29709c62252159c44d16c2210a042c30b01090a2e560884684f7194c5b0426785620ad400c8297015e138c456422d8cce19220d3c507034e1cba0cecb7b177e0674462421b8cce133a0d4cb7b122a08b444641a796f619cc33b89cd0cca10d4355419d878227320b1c7a30f3a1e843cf884d0f3504fe3ec87d30fae1f441738b9681c31e2c046cbb90f81021e3318aae805b27141ba802c810b01ac068406f84ce08d2016c0870f12021c327827b005a061c0c289290c9e026c2418663010a)) (q (ReplayFast.packedGroup 6 0x2a5217fc2d30fa90bf61ae826917da249217dc33902161d02179c3b706ea2732173c8270fa9045608a810710b600b43c042d38496090c3a042898106278a129c1a1035d07a664481e903b20a24129885a85130dd4425849684a7192c3f642338b9616442ac41b980d205ca000cb91102200040ca880d0cde18fc3328667090e19dc1e08c4880031f145c88811101a00042d08ba90ee22ecc53d866d0de20b2a000c5cb0b9206e42e780008373165c5c88811078606a611d81519436256a000c8191016000433c8b91102205440a488a50b2e08cc3f981a90b4606e440b42338ea217620dcc58504ba06e411c85571696121a0dcc25d117a2c3c14785f3016a08cc39b41a9972220443ee880b0b2e14742e181a9114a052400081950ea22034161879101a623442ab85d90fe6195414481b9051a22f41288255102e15d444683d307ba120440941b985de2034144862d08b6148429381b901721a9c0fb828f04661b920d4c10700c6092c32c81fb12e105460008679172220440ca880d0ee2165c37888d10a9e155c02881a904a60c0414982d308d62a743918aa70d7e054456542d38a4e077c17342538df21bf435f870103be2b220d4c0510de2025412982d305aa0a3c173846b0e4a1b1c1bb81a885cf14842938151154e25cc5c7425380a21bc4146829304a622343528aa70e4e054456440019722204428e880d1036193c33180010ee21bc42cb8a7b0f6209342e582cb11a2155c02882e7161e19fa173c72b15022702028c1f100a2149c05e829285971ec41dd88d085430d5c52840ab830e02aa0b6c06d0b4e0a82095c06d096604aa0aec16d02ba12a201cc039087e0f42162c13509510ade1d8821305810ad62f281dc85330f241e38888824f0f6409389c8852f0f4c428428b8b1a2df2144c5dd0bfa161440b426785f60bcc462424d8cca298a118c4750c6107765bd839f074207644bc41c3855e1bb416541a186f607f20c0c0ef15b905fe3c882430f89058e1348bf0829f035c3244037830e00da0a2c5770af617f42d7413f842a275400040db8ca60f542c48568818f114462185f281570d3420d407584e2237a039cb7b0e3500de1c882b706e500b601680370fe200dc0a7802d00e60dd43d14073805a00dc42987d9058601cc19d807510da07cc03c80a30f7e165c53d8b55156e1bc45c482f1015617242e78a4716ee04fc06d8156815707cc5368597147219bc5698b270c7e2e043928b1a81470d544bd4079822203fc39c407585861d9422187390496020c088833906aa0c9c3df820f0b2e06ac43e818909c6305415782cd058e170c0638b6916ce0102039c037005a1f64429839b0292201c4b3807910da07cc03a8a7501460cac0394075805a00dc403814907361f6403c886d171213bc2b181f30a4e0e94161819509061efc03a8531048a03c4299811d024a219c253890f095a131c39c83f707fe2b8203cc2c30eca110c39c824b0106044458a8169052e06ac0c28398806f00dc1c7814f06ea1e243c5848302921e3432a80ab0502091403c8a9b0f3a0e945c482ef0a62158c29384ef01e214cc08e81250f3612b425383d3098e266c4888c110f3e0a7c2c0894e81571e3432a8795029e1e1c55b859714f601cc196832b014607741ce86a70c75028e55b83a505e226341fe40798a3a053c1ba878d0caa1e540168281014602ac07480f10296226419f8343111e09840a285cb0b1e01e20a2c79f0f42058c2d2896a8157053c1ba878d014619540a2817f029e0e740f781dd06ea147408e81250f36144c0d085cb015505163c68655028a05fe4c38342828b1e840a2878c8147053c1ba82810caa1e541d280a301d203c40c082fd05ea172c2c7807913020d0c58e879b023a05344c6879f0a260fd40bf4181874a1e840a2833f02ae226416a80b30df60bfa0a2c11d024a1e6c42685068147053c1ba83a50502147432a8795005a05640a980b3023a048c08f81250f36144c0a282f50d8a1cbc36f85090302086c53081c3009e028c3c941c38f2a0a0462988a88343161c2cd879f02ff12ac3c941458f2a058c44382d705aa31941a082e70c8e1c442458023166d04fe17886f103e629b45c4828900ae27ac58d84870e4e1c9439183c10d4a1afc56984f50b3d036e5898c388157186432a8c53177a2b1416240a3896a129a03cc32b000e28fa039cab714d100de24180370c99017e28780aa806f0e3c01b805f00f20b0c1cd814907220e4c13c80a310021d3c3d480db03e602bc5368597162a02c440282370496146c3d687f7030e038c5aa89b7023a0514401895d02ae1254328854713d60a1c58d856900e61c9a051c2c3032a0e6c0a4828b027e2c5412580a303e62e241d285630a4e13bc0bf818701c6047419f895d02ae03c4143853282ff07cc0a48141039a0ed453a84ad08ce1d0a051c2c30f721f1c51e8a5b067e075405183a4827f039457889df091229fc0f98a7516b101e602f803707260e4412282c3090601e4400874f0ff202bc0588311112629942e185bd06e2036c1a68a01088213242ea860b0cde18fc332848707820eec35087231635036e0ca8b6280f30e4c1c8824505020b0c0ca84830caa0a2c03a807903e62e241d285630a4e13bc177853101e214cc08e8125018602bc03e889314ca170c1b8866f069a038c31f8a01090e) (ReplayFast.packedGroup 6 0x234210fc21f03e20024008801307ea1cfa10fc3810caa004c00480110f8e1e4419a874703e205242b183fb06860d0410f8b1307fa00a41ff421f87ee004c00480110e9a0cd43a3873f03e205744b2875d043e12e4413875515061d221ffc3c309190ff63a680090022004c39f83810eae0ffc244847f07f90ffe3a680090022004c39f83810eae03541fec6a70e92209c10f43fb8d860e021fbc0090022004c39f8381066a1d1c3e387910e9a07c40fc8563029205743ab823706720d8c3a4823b16861d5425c875d0252259446a855713650fd61048043002601143a681f906c205ca05ac28d016a0a3a1e8c3810d6e1a9412a828d051e02d402c41f1814e029404e81f10c8e1d341e8848903010f460f88013001200441fb875d17c205741e884b10e8e0e0419680f10c8e2a5c01683f487a31d341e8815c83e307c400983f7001200443e38045018613bc291414d80ae29cc49b814d051d07c60ae874d03e20f4632584c683e31d340098be10702002400887c703e61d440f883f70eba19540ae875709621d1c1e887490b2e29ec53443d18086011c1e843f782ba125419a84c4805726ec015855882bb0574416875c82bb1d3404e80a7014a05740c0c64b119d0576009815d17c2002400887c7070206044b9802d01d203c44c083f587020fae1958b011229057600483350022010c02283eb02ea03940bd80130e8e01244b9815d0eb90fae009801100120cd43a387c70092010c02281d50a46149c277845b094a1d744b283b708120eec3aa43d191b21d2a1c0c74f008a011c1c08b3b0e990e060098be1013a029c0528013002200241bc8791005a233c19ac64b0e990ca600980090022002c3a343258a3a1a72179c6670e350b9e104836500da12e40be42d38702275215ac06d06ca0a920f4c4b913a5045637683b08217068404dc3f50761017e3f6810b102e1d8404d886900be21bc08a879f066a052410587d50586110c32582270e8221c404185d708ee0c6460f41158216205c08a81e90f750456085881706ea192c42d802d0f020d8c52b80e506520ce202fc325022a017c3dd41158216205c42582850216205c01682e70f01017e0858817166a21c40168781013621a442587610b3a0a143cf811504161f5416184430e820b4c02f85cb010606cc271866f110618f41578559058e0edc51285d6850b0dd415a409b8216205c42582f31006026c43782850f760be432a864b10b616742e58347049a0f445698a3907521864320845f111a0eae06a8342866b042c19a8816850b042c40b83350faa091404d886f06c6192c19c885b01ca283204dc32501360a140858817109600b433987810cca199c4e683630f762d345bc8677086a0fac1cf409b864a042c40b83750f3e1f54142851d05e6200c32a8761013600b4438878106c61eec5d48839114a175a142c51d05e6200c32a810b102e1d841d583750f3e1f5408a864b0672216c169809b005a061c43887810722251c14243ab8faa0eac08588171096192c42d802d0ce61e043328667139a2ecc1e08839169a05c43dd8b7907d70bc446243ab82160e7c40b43a98cce19ba17dc6650b8e19ba018c03101a1042e08583ab07520fdc1798803021619541f5886906be1d8417d837f058221c405889b10cfe13cc27d85dd0dae21bc315862f08ea16b21d4c3a902150fde2e182fb0cdd0fae1f5886f05e6200c32a876105f60dfc438867f0bba0b0461e8a2287d70bec50243338246075c0a942ff8e3219fa0a6c2d50d91042e19282fb0216165c3dd83eb01ca0cca085c2f31006042c1fb879f05fe039419c823713d60fec19f811d029a0a3c48781cc87f7195424382ff01e20bec1bf8871145219fc12685cb0a9e0b6c2f88649166e1cd217fc6550de20bec3b0897309121234431864708fa0f041dd83c306860d0441c811d04a20bfc3dd83fb10e20e2422c830916a601ac344852f05450fee514867f049a172c5fe42ff8caa191c1a0884b04aa0bfa1fbc10b05e6200c42580ef07f61eec2cb83f7016214b21fdc10b01de0bcc401865507ee1224246864707760d0441c825100d623643ea43eb8cde1554246410b8ec21e0408582fb07d60ada1fbc76105810bee33182fa87eb0df4186410b87ea042c17dc37f10e1042e28e82f31006192c42d86790cc61a5c305810b0f762a3417d43ad81ca1232085c663075a1e0433785c30faa297c0b7810b09310bee33186550b2e19bc2e785c9136219fc27982fa87eb21a434a869310e2281c43743eb87a20c5c3ea43d1940a21ba19bc3c30d490bce1bc82f28667297c3ea42ff849a223217dcb0f0e310bce40b82fb10d20cdc325885b005a1e04179813b0a0d0bce40b864b10b600b43c082fb10d2218c23d82ff05e6130443f883885cf0b9c3cf42ff902e192c42d802d0f020d5c3dd831f03d21e7c08382fe85e7192c42d8817005a1e041ab833705f621a4492806705e62bcc41c8c850f3d0bce016878100ce0f8c19984730f3e0bcc20443a38c96089a19bc871102e192c42d800b805a002a17dc81705f61474327809b06490bee438881705f60cd63c0802d06490bee1ab82fb0f3e041c173831f05ff0bfc19c42fb902e07a43dd82fb065309143ea42fb86ae0bec193c0fb06710bee40b835703da0dd40f487bb05f60e8c17e43258c96216a18fc0150266))))) (q (q (q (ReplayFast.packedGroup 6 0x25c201dc38105fe1fac3ce82090fa60c5c1b0803b16550b2e53a895301d20b2a1c0c8590efe00b43e982ff102a0c5c3ce82c303421fac57883810aea06ac0d9818909cd15d63e9807d05810e063e982c30ba602244a581ab0496061c3e342ff87020dd440a848f0fa60e041ba8815062e1fac42c860b061e1ee4331864f05fe162c33785c302de15dc0a483610aea076c40087c70a8e058412e858501f617b419c823705822a4c45e828f01620c0402c86b90df915de18787b90b16211c3bf80ef153e123421a84a18912190c553848d049a0eec26686cd07d7095c3888ae485ff193c33188590c161ec412683eb0efe03bc54f8aa71572025417f43eb8fa60e041ba8815062e1fac42c8663061e299c33785c302de193c3dc884706c2076c3e380d301f60dec29c82c107d620dc4ab80f305950fae1c087eb06ea20541b083390fa60c5c2ba8859061e0f940c084a107a60fac49080bf08f627921c0cc9b10b20e043f5457180920fea1c0c5770efe15c41f2830f0f72211c52b89cd0cee2dec33980f301d610d433286cd111a299c2ab86b50af220541d38059051e094412b83808af30d841094577805a20544e2848e8aeb0de440a457386220c0c05744819386295a187c481102a1f4c18787eb048a297c1af864b01ca21641bd82c1013e15cc1d8837f0d2e15344ab88368ae7120440a87d3061e1fac12282c101820b3c2e18a29091f0dfc436434d869a106c0d644818fd615cc43584810efe123c5da457389021dfc3e987eb0c96123c0b888590ae32ecc41b44ab8b522f4a240c02d173621621fec24104d609f45d143f584d612aa109c535042611621acc38707ea0c341fe407586ba01d4240806d07bd094e1388359137214ba106c365135900ee1bf879d058208341be837b058601f401d82530356296c1b884d30f8e2994123824b049e1a5a129c79d05862bc43f5403b8f3a0b0403e82c3041a06cc1298af1149226fc01d456f86520b122b6c28d04a2320459d42b180921a32100c2f5074904ae0958011176d0026004835b07620c84297419387a60ca443c8864822b045415b8201060901be158806e802b005415682c3032515ae14e829b00d6004a2b0c64b0fdd0b4e1bf881880130024169411580120452085c0090215026e004809a84a70024129413f801204fa0e1c009038502ae00480aa834300240d0429980120a622aac009128d0ade00482b6810b0024042454d80122cca29cc00913a914de00489a489030024240430980120c2229ac0090f990ffe00483fe87fb00241fe41fd801207f21c1c00907050c160048304876700241d944278012109a299c00911d510a600484288a630024376441d80121072297c0090dc514b600486268a1300242ec45078012175a22cc00908b111560048454861b002418644ff8012228220dc00908350b0600482c0815f002405744f587ae1532266ca7b154e1bc444644c58b962172261c02d0e8e192c3ad40d981b213321e8c27d07a112b62e5831f93da21fa0b6c561063d017e0b6805e8957203c02f407580ea017a254c8e700bd12962b08ac288c3118402f44a18de6017a24ccbcd00bd050e0a1805e892f273c02f44819102017a233c84900bd117e420805e88af245c02f44439326017a21fcc2f00bd10b6488805e884b30cc02f44238af2017a1ffc79700bd0ff638b805e87f7264402f43f7974a017a1facb9500bd0fae58f805e87c7286402f43e19262017a1eec56111550f4645a805e870326dc02f433591ea017a13bc27700bd09be137805e84d709ac02f427584ea017a194c3dd00bd0a162ff805e84ff17dc02f427184e2017a13ec5a500bd087e2d3805e83e315842d641818b46017a0aec5610c1105162b0827c8187158413f40a78af6017a052c57300bd02762bb805e80ff15c402f40498bfa017a022c56107c5010e2b085be802715842d540118ac20f82004c74d013a029c052818100fe0124022848300121d74008802d0e8a12dc252851306521d92008c75100fe0e04004875d0caa027402280c309de144c22b400980260044004815d0f22010c023c02d0906089a021c0130012004439c815d0f2200b43a28381043e1cfc5688043008a01fc105817306c61d240f887550092011c4a481450ec1087e03f81f1190a1d520f8c02d0e8a012402187570026002400884c103e21cfc14283750ec627342388b4683e31d140218013008a2b44483415d87360574009800900221cfc1fa8be10de225cc078838107d626020aeca9f0e8a01fc0218045042e0d840b988cd01ca25643aa407f8e9a004c0048011066a1d1c0f8815d00fe03944b9875d0972255c3aa407f8026002400887c700fe07c41b083f7076e0cd43a3821f029201240218757008a05cc19c81d5046e149c291824d08b610c427783bb0786030c3aa897309e2102c075871b0afa0f440e6407f866a05740f88013002200243a383f70f8e087c3c8874d117e13bc03f848901ca07b40528195013a0874021804502e60d8c3a483fb09860f943ae84f10a4e10c43ab828506ea09341d38a9c87f7012402284ac80ff0124022847b00fd0fde009801100120cd43a387c7043e012402283f70f2225944c2875c87ef004c0088009066a1d1c4e580130022002419a8747043e011c02187570e9a1ca446c87490b2e1ec424680eb01e6) (q (ReplayFast.packedGroup 6 0x1e641e5c375068e21746458c7f0c761912166c34d030e01f43a3824b059a2994220831109ce1ed4301808687330e3c06285068347061c09e40c5828206240c380c50292041c3e782c3069a01f441387470f6a092c02e8041010e10ec27340c5818a068c0d3c34d0f9d05063e7813d8fce04f41618b11018a0524113885f0a0e01f410381aa827b0b0c1c6838f0716217c057807d0fce2c4405181ab0f6a07541078a6d10ba22e442b813d0e8e30f432c40c587361f3c3f382c3069a03141b881cb030e06943a3824b058e0ce42b9836c818b1f3c161837305560314057841b039e06ac07189ae818b1f3c3f3839b06e60aac1a682c30ef61ff404f807d073206ac0ea852d041e031429184ef0cae1d1c0a0824b059e01042e18441079619bc0d386411302215a32bc65501c604741a186570c82131433746578caa1f3c32b85c30cc326cc1a146578722141c3bd807d08aa296c16781d5067e0e940ab87e7050e09143da464d88e2103a322c4770c5d18ee2e985d1104118de17280ae8b7f16a42df443d861618c21a6c2c316220d343138bfb0e8e092c3388083030a18dc29682cf058e10f4155890d018a02ba31bc8230a5a0b1a313c2c3035a06cc0c389ae869b06241a64617850a18b2304c6530c121fc4433821506ae04ec22446098ca61fc443384b70c111846034852e8c13259c1ab8941027629445e580fb11d116b62388181096a0ca42d685bd0a8a103c4ee8bc88b5b167c10c82050b590fde1948b9d03020fda302c3c50e1e1132301c14910420e6c16181991046306c26181a504960b3430185c307f328a442f408789c21f9c27084e309b6208414087cf07f2208c60d823718f2069416685c3010e19bc1db8b7487f3208414082c30332208c60d82270e8e069442f824b059a0e3c1c885c30b7609e44dd8087014a029c1fc83ca8c070b0c588838f1629021e41082270ef6217c08382c30332306c3a38507034a01740204073810e01ca165c0870595128604384a084cf021c13345ff810e2a720eec08703b917f604388d08bef021c44645f3810e2c0a2f5c08717ad17660438ae88baf021c601458d810e25e22bbc0870d4d15d60438a688ae3021c4624419810e106227fc0870d41133604386aa891f021c366446d810e1c82233c0870d61114604386c0889f021c35f444d810e1c6a225c0870d59105e0438808882b021c4c6441388da1512187c2190a5d0b8623984088567049462f4099810e165c4c7824d0f62133204bc107012600b408880ff05861dca049c76b005a1f12043c30f08a2175c41f844d0896021c247882e810f025c04c80870bb20acc417408785c2021c2eb883f0c6e193c0498853105e01242ca83bb13561562170c5d7107e1134225857d0302290c4174099889a112c1db8aed013215f40c08b048133021c2eb883f01320f2c5e4841305c218c420a84c10eee00b440683170f9510562eb883f089e113420783290aed0b8602485bb05c1104e043862908ce09fc170c8530b1a198c60e850d065212d42514099810e175c41f843b087a18a43198049050a214c3318c1d0aea20bc25a854509fe14ea04bcaed08e1024e0c08417082a104c04c80970126193c32988530ae20b82159caed08e206042eb883f089e0acc2dec329096a101a2d8c3290945021e2d88aed010e11422d8c5d9105e2bb432884170126026404b8413082a194c17083290caa1fe432788530bae20fc25a85bd0b3628b42d845d98bae15d441f40878b46021a1fbc4710976143419483f70532101a2dec417082a104c04c80970126193c32985bd10a50c3e2c085470ca20c3a2c3c47708b1114642784510896172c2c345d78c961f8a043c08710a5171e1948b9c8b7f11c431945bd8a260b822d8c80d005a1dda2d6c0af061a0a1431845ab8982085c2a241dd86ea07722d3c65717cd06ee32d81ba8b4b19745c94085813e02121f4c5a907d115be25c856e827f028409f451d8a3a1a5a2a1c51d0d35131e28e84c6843b147410e44e78a3a139a28cc51d0a3113a628e84e88077150c01d453d8a7a00ea2a0c541007514fe29f803a8a7714ec01d45458a8a00ea10ac2150075086610c803a83ff07fc01d4203840600ea102c20500751436286803a89b7136c01d44d989b200ea10bc217007512be257803a896f12dc01d44b5896a00ea260c4c1007511de23b803a88e711cc01d447188e200ea295c52b007514a6294803a8a2b145401d45178a2e00ea288c5110075143e287803a8a27144c01d446d88da00ea26fc4df0075138e271803a8b471a3c01d44e189c200ea105c20b0075083e107803a8b3f1a5401d44bd897a00ea2cdc69300750846108803a897712ec01d458d8032005c007870a8b0f163c309457b865202722bbc27b108515d6226844b091f165452143e9863a0832187c44d08a2159217fc8ed126e0fa454442f38b9631ea01dcb9b00760c3c3dc886b0b3a123c3ce803b10d6172c42c82ff102a00b43bf87d30586292418787b9108e19bc31e8a410ab208dc1db83bb078220dc17980d30f8e020c47f448f807621ac17f8815068f172c46d42ff85fe123a179c5cb15a60d1c126866f0d4a0bca298c36103b50e0629882c685ff00ec503886a80770e0417f879d007620540a48bc710da1fac08387d305860e4c1c885070aaa296c3e3824b00ba) (ReplayFast.packedGroup 6 0x32c355835d002612f45d5817d042a02bc18187c0827f123c5c640ad924a1fc203ac06d09821932009c12b00261fc427b8653027e047451b849a80272494009813f00ea09c4056407582560aec09f8133092a011403a87e1180a0944056c5090f8101d6033835d097e24ac207875b04d202b2009c12b057604fc09b8133092a0d743a9801300da12fc10f892500ea1404065c3950eb501d625f806d0196033420483b7079223b43ad823705f9004e09586530afa19e409f8137023a12541ae87e100261fbc03a830b180a0f541288b5b093e13e449280b100ce175414d85b313b1004e09f860b00261f0413889250a1304dc099835d00ce29340b1875a857704fc099835d05760d3c3e089f50576019c09f813706ba0e560b187c0857704fc09b80af0292089c1ca87f08547160452c413f871e04ac15d82710cba09b4363813f02560aec138865d04d209b41ae875b00c204341c682a302e50aee284835d0d72072e15d875a827f03f407181cb015e04fc2ed450986ba14241ae8061025612544ff86c7021a1a6a284c509149a1f02363c7e700161fc2362c38f0f451b0e03386bf842a05ea095c6bf06ba04ec477837902561b0c63680a30f891b0e09583790fb904ae0a4812b0c96089c1c7805e82570d7409d8149071e0d44138812b044e1fc2360c47701a11afe1c783791026219c0a483a30fd11ae61ae88ee86070c0c49946b180c22fca356c47700251aae12387c08bab2c242ea8b5a8d4f085410180ae8d430854239803a81f303e428383910726081c52d426b84d615ea34ec47705811a5625d85e188e215121ccc78b0bc21d9c49e86550c961e64016878914521e3c33185c30b960e62349c4c1145517863c585e10f1e19660a483a28bc324f43c589c506c2085c32c87a10cc62bbc1cd8655136219fc27e85e10cfb311c23646598b3e2cac3c4419f8b2e198c3d8819f0bf90e663d0859f073118362388628800300043c745f18c961dea2ecc8c90ee20d7c3b444f589ea148a2a4c5b30be1113e2278ae689eb02ec29042f785ee2cc2225c2c1136219fc1a080b10b660b6c540442b8fb201e43d14415824a048c22584150dfe13d21c0cb3711320d0408f82550d450dc612681990b9e08ae22685f7038608ac182c255068107f60798af883871a942f98239065628520ccc24d15a619bc31e855902c20f042fb4079858601e4210842b055e066439c808303860e042e88237048e21cc17987be80f30e6c03c40c9847629f203cc2c310360b0403e837b03fa0df4182807906e2061c0c487390192305203cc2c3035601e43f843ef89c21e8a02fc9a107de017c3ec431b86360b0202fc05f0f0a00b440d83bb107a15243d18a5f058601e22a4c05f0f0a00b440d835f01de28e42e587d910e6091416085a9182514ae2c785cb17791126077848c87df017c3c2802d10361234072852a852b167c595421d87aa151c1dd88f1139230142b289890d0a0fbc0df82db123a1834063405f852a20f4036867d076e1a5410e863710e6017c325885f07860f0432c80e512fe11244b984890442152443385d90885196614a883d0d2a017c34946378b5211c4208421d852a20f434a864b10be19f41e183c100da18dc1b18659049a11245d5817d027e14ac10e444981ca25fc5538489044211fc2fb41e983d204ec2244695852a20f4325885f0972219c34a897301ca1a4a34dc173089304fc224469386c61a5c2e586928d2f315c4a24695852a20f42c7869390e605c43ec467d852a20f4325885f0cfa1a4c02fc36300da15f42c0858f10e61a5431b805f04d625fc5d5817d054704fc057405f8b1e21cc2c0857d00da0d8c02f82a317d60c2c07d8baa8d2b09bc47e469389721a2e4b288668cfb192c42f83630cd3121c24680e518ae27aa32bc3bb16490a56325885f0776195c40d82951399196641387d88caf192c42f83bb0fb2192c42f83ad14bd18de1b186510ca6259c138894110cd175616d80c68b13123c649452b94be1f6228ac87d0fb113ae2c48b5688b3083c057441f8a1e0ac2102c2050a2a00ea062c0c50f9d0fe61c48459061208641d843cb887613aa1a6c24506aa09c413e831305390716189871c81830b3c16480c1038a18da166c41f0856175209ec32913c10316062885f14520d343cc813d10220b3408a877b018a217c1bc87fd0cb6170c3318317073219fc0f385dd141d0e661be82c10cfe11dc2ee8686869b04f440882cd018a217c33182c30e2619bc2e181a106fa0dec32c8a5b0e8d0b3626282cc822b0d8408a42cd818a0fe209ec0c510be04f40d1c4c5145104f6062885f0cc6089c55e879905861c4c33781a30b861d1c32c8083038a313a062c0c5027a0ac41c9850706fe0e3c22a88110ffa0b343cc8375069a1ed412283a103aa07940f6877b08ee0d8c033854106720a6c49a815d06e50d361ba8915127d0b361bf839910210316283837f071e204416680c50f310b3642e837f068e204209ec2cd069a195c09e850f002a141c33e87990d1619a41e58810869b19a4408813d0a560d343cc868f86ea24b209ec66910220b3409e468788aa18ba33ecb1113f504f6645813d0f3119c61028219015d19a61bf885f06f21ff432d84ef1362217a166c2cd0caf13bc42f86458cc6180e3278680859b1a2c28384d5002a0dfc1b88811059a))) (q (q (ReplayFast.packedGroup 6 0x88623682210d5d0cde52f80368177040439c405380a60fcc05d8156866b12bc251432380261db20fac1e103ea1142181c1ff08b10836571857683bf09bc10641cb83be072a173c4c1042e05f216fc65515120f5c1c08710857f182c46b85a90c550aee2a286890a7902f605e85fe856716dc2da427796260d0a12dc1f5064509265098bd48397048c0dd84fb0381008e1e28029004605620cfc4710c5d02661bd80ae806f00dc12d404f8b2a195449e8a8109e619fc22682db0bda1bfc4da834107b60cac35285d7009e0fc2049c24d0cde173c23640378f82024c1cd81cb0f8600dc3d2809901ca19540cf8237004e08e412484850782154c2ab82770d4a0ce41b0876b01de0aa432482b30ce90aa63328667089909de07480eb04ee1daa124c099033e009c01b87a50b2e08b624382098c8611fc08c419f806e1e942cb809913d6121c01b87a50b2e251447283bb0782026401480370f4a165c0e587c30caa27ac04985cb0b92153c3eb819f045a03a4075818b0ed61e243318361041214d43ec422d806e1e940e587c304b209543eb822d0caa1a9435785f70e6e1c54333854907b2192419e867f13921f6422f87d0833f08b447285cb0fae06042e183bb013200a401b87a50b2e072c3e1865513d6024c1cd810b051a0a3c05a82ef07c61f640cf89c5166e0acc35a80ef00b108b6049839b03961f0c01b87a50132195412e858b0216007c2a38585023212141e0824917c622f44dd80b5161e172418086fb091e2cdc1164119823217f2124c1cb0f8600dc3d28557136624fa00fc01f004e0a3a085c32d0c0d024e0e587c3006e1e9432a87c50b2e024c57b84870c8611fc0b08370812700dc3d2810b005a072c3e18655049a165c04c809300520f04109866f15a6190433383ab0bed084e24280290a9e19b40c5864901ea0cac34f410b83961f0c32a859701322dec48a89cd00520eac1b8409383961f0c32a809906ea03cc0758b7b0b2e0dc201bc09902161f140498037068e0dd43eb89cd076e23940368891098218da01bc09306c61f14016828101ca120c3c48339044e073412082490fb2120c01b818717ca0ef421087d1072231844b2855509ce0aa2085c09901ca0d7c08585cb0b1e1a5a085c35f0502026407287d704261e2419c8237039a042c06987890736026407281cb0f8619542cf86910fb2198c49e87d10a361f24173876b01e219cc51485cf0566198c22542b383961f0c1958b0084270e6c46b87d706be0a0404c80e501de1dac10987d9056e268c2cf81cd127a1f4409a8b710581084e04c80ef0ed61f5c1af821285531a4c4724283936213bc34e8540813328e42e585c90131062e1968a52813302643d281cb0f8619542cb8af9154e122423f837081330aa4241809903961f0c32a8aa7157e089c3e2844d05061f5c3b5818b07d209441a042a98fb21f5c0e587c30caa2a9c55f848d091225cc22683bb0786191c23f87d10f921a941a081cb0f86094412a825f0f4a012421142838c8e0cac1968337091509de1e68788813317245538149012600b42e180990f4a172c3eb88d704ee098c0c54277957e172c04c82770cc61064383802d091a19cc1e183ed03ce0dda04cc5cb03961f0c55f844d0dfe19543eb80990506256409282b3057d02662cb8af90caa026453f832b0ae90a0e0a480930b3e1f442cb81cb0f86120c32a848d094216b447242778fb205241bf809284db1684566426b8b3e0e0a0e5c3790395098e2cf85be82f312c40bc425b8f9e192c3e041cb8f82072c32587ce845f09d40c0857a842b11c429d42038bda096c5f7867b0d05074610f826a83971f14023838f0fb105e619483350946074428c4167816214ba0adc2830c29021623a808480eb16a403a4137807a05f2086c313095502b605689a081970d5c25b8a50815b0d5c05680cb071a02b408683570c1204dc41e815b10ce25941db838b02c702bc47d821505c205ec1e9898a82bf0d3c17480af11f61afa0adc357128207a417488fa826f0d5c1dd896510ce0eb4528410d821a0eec09b84b70d1504de1ab80ca821b0d5c41e84c1019731ac64640ad8f7e165c1c68237021a20f40ad84b910ce194c05689bb0b86057c0658357026e1a6a0afc04b11f6100c202829305de0be443982ed0c5902b641e84b910ce13041ab80ad02be23ec0b3827706a1057e329883d046e0d5c0af887303021a6c329811d026627241e9845718e9057e2cb8b290ca60d5c17c85c502be15b40b984f1023a0b7c226415b8196056a0afc1d514d9056e04f813792ea25fa086c2371505032e0998a1e815b0d5c0af822f12fd027e1ab8a3a80270d7400980ad0f82032c04f86c2819702b43e08013042a019c065812b0fce11ec1ae84c10fc2027c0b980e51329027e033835d013e058c2b98215026614243ad827117ea01ec0e580d0815b052406582270159032e1ae80cb021a03f43ad815b02f204dc1ca41cb88e61ab20bcc15b0196043407e875b002612f41ae817b04060e520adc0cb021a03f43ad8221025612541ae833b0502012c036806702b61f84492849913fe1fc42a3858307aa169c27e8a850aca0fc42f685e90772098c37a846c8197004c25e835d0196019c0bc80af026e080c0bb4179819601841ae826d0f82072c136823f055208d2065c013097a0d740bc8bab0266) (ReplayFast.packedGroup 6 0x149643384a10fe2017c3df883d019205e442f802d152e10ac40d40c98b2e0b7c12e80c889431fc4325885f09421e8c10cc02d043112863f8805f0f7e03bc4b9895309121234433883d0c720edc1a7858b0782128210cc0791035026e160821901350ade18b82b684bf11bc273425784be095c3d445058eea00b4419449782de1ef2212c019084912162c0858f069a006a230c305034a061422a819288bf165c1dd85fc887f11fc0758488885b1fcc3fe802d0edd109600b800f07f3130c3b94103821e040a01bc525006d0fce22f8036872b0e5401b43e78d6200da086c10d006d01e603c803687b318ec01b40f981f200da1e5c713006d0e163138036838b071401b4115822a00da1a6c34d006d0306060803683b7076c01b435b8a6200da00ac015006d0c662b98036862b118401b4313884a00da188c43f006d0c1e24b803685130a2401b40a3814600da0cec19d006d05a60b48036822f045c01b4305983600da173cbdd006d05c60b8803685c3296c01b42c3858600da019c033006d093e127803685af156c01b42d3949a00da167cbf5006d0b2658c8036858b208c01b42bd8fea00da156c951006d0a2e5178036849723cc01b424591f200da03dc07b006d090e15e8036847f0c6401b422d860e00da041c083006d08ae15680368113022401b4081810200da109c2c9006d06a616780368327221401b41778ba200da0b1c23f006d04f6121803681730c4401b40a1862600da028c315006d006e42e805100350266194813d07960b8200dc1930f06026440c8ab110e605bc3de8597006e028440286550516052c3d082c301f202e400d85c30496020c1698b7282970dd40fe8a5701d60b1205cc20b058603e40a5801b09b6138c125808312862b5a050c357072e0a2c06588650ca625941db83bb107613040b180a1120502660c9809906f2201204cc78306fe21cc33187b10c9e05bc3de859706c228a401b8531013206a40b787bd0bfa02e406980e5154a0ce204cc5c90f0605bc3de83c30776153c41d818b013208aa098c32b0609026626080370a62085c1b08aa701ca0ce41738177154a01a409880988327064c40c878306c205bc3de85970cd20eec41d83c30896093401b8531042625cc553848910ca113431c847f0d4a09143fd42138f060d840b787bd0b2e316c01b85310cd20eec41d83c301ca0ce455280d3045a091443282d704262014162cb7b06e109160b787bd06b615bc25c82c507e62012109c4850f060eec41d822d01a60b5c4028213048a0ae443b42d7870a24f4439422d8ca2194c2b7886483271e0c0b787bd156221cc0c9828b006e01cc1ba87a1058603e400d801d0496020c11682d3876e0eec0208063107501ce126844b176619dc4e68b7916f601cc2ff85570786123c35b852703ea0164178829285170394083898f1855064e0b785de80a321740288805005a0de440c41558ca2162c24785f70df6095c2b380b5051a2c3c18040b98412122a028c85d02de1ef402883ad02de1ef432a825d0b1626d42c2893f18ca0cfc1958569024a048c1eb828b0e220b5c351802d14ea008405c844e8297154c2bf405180a205bc3de82d310e6217432a83d9107605540c98865096a03c652784a280a30b4c42e805107b220ea028c87301e21224323805081e324f443286f10cc605bc3de865517be03c41f3811d0296148c277842c87cf20a42bb833e87b305bc3de83ad10b90cce07489a880a31bc432a816f0f7a165c53d844b070217f42ab80510ae90556092898113920cac19683d907ce1c440aa804d0d45091632a816f0f7a165c1e1837082df14d43d0816f0f061414122881906f2201432a856110ba03bc3f78a3906be0ccc4b98abf154e263c1fc8873049a2ae2282c5350f4205bc3c187ef03ce0a04325885d059b03bc493848c848b05bc2a4418f8a0a0f4c254416f8fde0d8c01b824503b605bc19c82cd01f6005400d416f86c609140ed833901f6006c156801502de0dcc188818e8b07170c2b6c16f006d14f612280368a6b14d43c1853d006e1fbc52f855385862822169c85d005a0b4a03ec07d006d14f629e88188a931e0c29ec02d0ac22172055c0ab137914d63f7852f904e00da155c2ab006d149607d8a5e858f0b1c01b4247848e00da28cc7f302561eaa23ec47d125e1b6c236450982f603740be445588aa00da280c21706c20a5614a803689f31a9c20944ed818a1f9a145c28b00422d22157c2af006d0fe62cd83f8813b0ca404e83fb04a2177430744bf87461dc2258c3d5084112ae2e98036893f27e401b449b83020fea24ac24b006d117e1c98a5a88b31954109444b8782272c3d844378c961db21d1c3a30ed9063e0c7806f015d109e26c8a788847229401b44218ca214921f6c47107d910761a187da83831a1c01b41bd80261f6a0ddc4fb162606ec0de81c080ab13ec02a846686b31a441ac43e7824a2e041f3440f89a200ea206c4710b55101600c800f002e0ed2201c77d005a215a1f9c3d315110fc620e842709cd0fb6353803a87c716543f0435b86b607a61c2861103d10f364b98965005203d21e2c64f0a061a02067c64f019e024a1d6c599077629ec11643ab8b9613b218bc317006d0e5622a824e826f303c3c540cd881e10dc20680cd026d0e063788199875206621a8c0510bfd0d3e23881810b79)) (q (ReplayFast.packedGroup 6 0x2fdc5dd8a29049a024c2e786bb0dc2016c08f8183037d05e633180290cde170c16482c0822f0d4c055c1b70f5500960e680d3066208dc0288663015600a464581e716da2fdc3d58bbb09f613dc514824d06a6024c3db85cf09fe1ea435d86e10e1a060c01287b500b604740718191009e1ebc01188ed02f1013e232804e80b7079c0a9815701da02dc027805a8157061c0d087ab005a1ed408b80aa834306840d5807d058106e60dc837f0f5506fe63e802583ce03bc0cd848d141a00920dcc769036f00b463e4199877619a20bdc38f00a105b620f805082a3082c0144109821200a209ec5e503b902ee1618028808f12e4023405180a21fc2056c4e10051017e15785c080a3268402f87bf0b2e014441e8079877601ce0a8848704760822028c0731036017c1bc864b10be01e41b08051027a0ce4072897310ce12e4115837b002a08d41b9814509aa16c2028c3790c9601e41ad873901a60d844bf833910be017c3df859706f614e4160810b00a201a4439817d02e6248425c81c904860dca03cc85f00be1efc2cb8785017621cc03c8029087e042a04bc211005101ce02f87bf0b2e0e6c325885f005a1e140398873015a00a404b85cb05860bcc5b98199046e0edc0698739010623fa056c073068e21ca039c64b10be017c0168785015a259c40387bf0b2e01cc0b6814b005105b601687850736025c105851509c6136c60a817708c101ce02f87bf0c16192c42f802d0f0a0e6c03983750052025c21182c302da1ce404184951196115405782ab058d05b60c3841b06e6038c15581cf05c104fe1cd836511921e9a014c0290f32192c3c5409b8b3e026a096c203150102662e18212805704fc24e40298056281c3c5802b0f4604b43c7802d0ece0e3c3c686550b96163c01483a9124619bc17d8c5b089619041b1846d04ee1e1c1338467143a1852014c7a3025a1e3c015802d0ece1e2c04c83630f0e0be42ce838f0f1a195401485cb0c2a05b4196847f143a0acc2fa873d0caa141c05883a5068606dc233416d805604a62ce810b8b96066204cc12d0f1e00b43b3838f0f1600a40ed80990f0e14f41898128813300b43b3802b0f16172c08587930982163c014848305f2186422d83910a0e1a9c1c98069057605ec2848099028d04b63c5802b025a3174096878b06be0d843c3876704d600aa096c58f0055042e2c7895f18b23142023c21f00da07442b7853280571e2c085878f008e1e8c015878702161e3c016876706c600a43d0827d07ea02841f3853d02530c9c39f410b8432198c337878b00561e1c1af85c30f420c74014827d0a7a09140d480bf058100ae01487a10056042c2cb83170252170c0b687a30c9e04b42cf867f0bba1a74317416d862e167c02485870c5d04b63318218825300a43378b730cc60eec3d183ff0f25042e3c5802b07361e8408587a3022b198c067c9c5188e033a085c0290af20d643b383ad0f2500ae3d0802909061e3c00587a300920c4408a84e9005629ac2838081895608fc23780810c5a111c0d48181007e0f3a015c7a10f1e00a4241800b0f46165c08a824d089600b43b3802b0f1a13242268419091e1bfc37b873b0ac617bc08583db025207d460b83a50a4e2c4c2ff833f050e29c2094c2f104b20b741468225054d042e22686cf0caa00b40948973079a15c412c810a822b0c4402485a30562141c287849f14d501ce2cb802d00e5016612e858b00420a4449f8b370daa1ad41968c5f005a0e9405981b700b2252409640f5814216fa015c0f50f1500a608a878f005a1d9c0b6878d0f1606e41b1878704ba162c01486510a8e15640158ad3078206fc3338665131e042c2fb41bf805219ba0dcc0290f16067e2c08c5a82db1e2c08a878f005a1d9c07ac6590d8900a608a878f005a1d9c014878b01ea1e1c241800b02da1e8c1c7878c82db162c33686510a8e05840c583710232116455340f58b8605b2014c78b022a1e3c241800b0f4600b43b386510ce6273432086670cca295c21a84cd00520e3c36885cb01ea1e343d080d5068a2ecc12e879302e21e1a09fc1bf027d05b629e83630672172c0ed80fb0f421cfc050856c822b1e2c10c811506be0d4c1b087870f1a1d9c1cc83ad019105562cf840c822b04545148218822b04542e587a0822b04543b3860b0b8608643c5839b0ca216042a385c90b9e0c5c0b6833706721e1c11b8495027a29ec549873f0f26034c0aa86630cfe10042ee859f033d05b60728aa708321c1c072839b06ee295a08ac5c30f160d6c18b811501f615b439f41158f160d6c10c8337067208dc09e873f02da1e341cc879b1526045409a8793075e06e4160426b8b960e0210cc37f0f45079617686a6816b11941368a7305aa113a026c58b04ba1954587828f016a0a340268301082a2dfc37d40bb81760b2c0f9881b03ce10aa05dc7f105960fbc3df80bb1036167c2cb81d50c96217c53d83ad107a08643d1826b153e201c43382df0b5902ee0ea81e506a21e8c016885f0a2a0b0c14480ba87df017c3f84351805a07941f7885e8597093416584a10a4e10cc218866f0c7e121c26542cb8c161fc4250805f0f7e0b2c2658a750a4e1bc42fb8597075a08e41a844cb93421fc2165c7f10596201c325885f005a0de440d42cb899212843f8805f0f7e199c29184f10996165c29282cb1341) (ReplayFast.packedGroup 6 0x5ac14e825105d60a5415d84d9085a19542ee8a29054601220b5c1450b7618742ee84410b8605ac14a82bb09b2031421682d10f56161412242d18bba00b400587690597161402441458b8605140b5ca2903110516310861b0d4e05140b5829d8a7a0a720b5c5010c3e16ec30e85dd0882170c066803b09a22a645548a770b0a196402440cd8bba12f425b84c1018a28a402483dd019a16144c487f6819b1edc06687ae828b170c0b58145048b28a4024416b8d4e187c30e861b088214f41228339021e041c0b5840f13e50a563388294836706cc0d380ae859316a4238859f118d0b1613e80510a52074c21e42b384da05b415942c384da014215dc42514ed0ade238818108210ace202807e82d301240b482b3062e289a159c04902d2023c02881a709a209e400c81770b81063600b818d114508c60c082308563192c04341af80fa06ba0d5c80b1272172c40c818108e227140d542a7852201f411a420983fe083c10442a58302183214dc2e304690a6608480ad0925091e2ee84ef00a106de0c38790820b061c182406380c604140be418580d611cc02dc07d01a1005600a837305ca016c15e80890486091c0d7405b844e135c0db85b900b900560c2818703920c6400a879100ca020c02d80af041e11cc0684291822203fc3c8428d87a60ca443c8812850f07fc05742699722021a131c20f044e150212fc177038109262558a76838f11c434a85a90a76071c02e830b133e0a62123c20f083506ae13680490c5106560ca84e8811706540454029835600a20d7c1af005106c60d8802883ff07fc014420f841e00a2121c4e30051089e26d802883f707ec014407d80fa00a2041c0830051041608280288227044c0144111822200a2103c20700510406080802881ff03fc0144107820e00a210ec4e5005106960d28028830b06140144187830e00a2105c6790a3907e633c854283d319e434c40438cf2010a028c68d00a1074628b805083770e4c02841b3871201420d3c38700a106761cb805083230dfc02841898c0201420bcc5f900a10126024805082d31a4402841638cb606ea0afc59d049105362d0814c819b197410e406980d203320a0c34b02bd04ae32e84ea82370fdc0b940f986ae07a206bc5910755034e26083ec81830c74131409589821a82046c52d0181003603d819c8017002c0064087801a2042037c4e103a219da030c303005101762878050803b0e4402840138026193c0bd8ad480270034016806106ea00a43b682c303f201743ad8083003a232c126801309920ea42e1824300de172c0ee406f858607e404188cb02d21554037808c80bb1db401483bd01f21fa449d8050803b112c006401380c20dd4014800d005a1db416181f908da1b4c043875b0106232c00e82d1002615540d9401d8106158c2f584670a4e0e942f3845b05de01441c88555183e02ba009c06106ea00a4161800d005a11b436980870eb6123c39686b50eda07e404a82d1002601bc00e81dd00ba1482043c76d0052034c1de83cd0fd101be2aa8083119606ac05784550312097c60f405d805a2cd4028850b12e60f341c780d701aa107200ec061073a0dd4014800d005a1db416181f90aaa02342b1845b0a3e191402880f90eb6007404188cb035602bc0c4805d183e139c11f80b9087607743d380410b3a118c11b865e802700342b1802d0eda149c1d282f105ea0b543d385ff00261f6c1a0864710fd0186006867316f619dc4e686410cca10d41d0839f091e018401681f505e21e9c19187da80c30d0416a81f4801b0e6c0bc877b001a1ed40a0806100521f9c2768107064a082c043838480c305041a381dc801b05e43bd8287034e0a340ee822700a20a44095806102c6043441982c30456046c42b806f0019046e4ce8c04801b089c028800d00ce141a006c0a102c60a9400680290322046c06286250ad90646645819080c30774050874700c2091c14d82e9018504ae050854706ba04ac134874700c2091c14d810d04a2036c41941a782f2069c3bd426986ba058c13482fd17fe0c62148c7e706c60a42143c1790ef60a1c146c3630fcd0a1e1468061050e1f9c148c53d064d0a360d381dd04fa09143f34289814209f41f3428786261d1a0d3c7e70a5e0d1c0144193848e01020bcc141098a13b41cd832503ba1f9c11380510a0e0e3c1c8839301621ff432a83470052069c1e582c3041e01f426d84e307e619bc16287470c8205e400e85750f69050627687e7044e01442d18c8b0052069c283823f00fa050426983d90325089e1cd867909da1a64305854303ba13b42d180510cc6280c0ee84ed0b46014433187e7044e05241438c9700510a1e0d384db09c61184212426d8b460142135c51300a1090e18c82e68373198c327859f0cfe177451485c3037108d60d98028844b0d8415b41738b3e16b205fc0bf02e506b60d68028843312d4286803a8423167c18783828413115430b80ae8113022401441dd80361fba0e8c3750051073e26e80288397138461480288393062401441bf8ffa1ffc54f876e837311dc190862e836f144445941a1897a13e20c8c6a7096e14da0c1c019001e005c2128aa9076a01d20bcc319048e0b1a0b4c2ab0729045e24b87b5095a1eba000c0010f55016e1238168804b1da40dc8051004a045c3d4836d0396198c0bc81e716da)))) (q (q (q (ReplayFast.packedGroup 6 0x25602c808701560254409897301d625941dd880b0252130440c847100c602a429d81330d4d025613584b70a7e1a9c04a818902d102ae02c80870156204c4b980eb12ca0edc1dd880b098204a440c800f08e202a40e081890092011448c40a9815208aa055c7dd04d612dc05587f306ae25045288a2d18da067413a8141002102ae1358087012a00140b44095903212b440580950481018e26085e080b3018c02c80a78ed2027e05587a680c7016403180a7010e192c04f80a70eda021c05680e10202044c05d84c281a300740dd80af00fa083c0d7823502260952053c02d014e1e0c0a3809f017606ec120845500fa11dc0d780d1046a037c01783f8828f00b4053878304da120c1138243084a05e40b4840312ca0eec282847104be074416140a7805a120c2e58597014e0f94337863502f60a0c21640a78b2e195c3ba406380b2029c3ee82b100c609b41138243001e0aec0bc8169102625941dd880b08e206ec0e0413380ba062412f82490381029e099881880c7018c04fc1ff041e0862031c0bb054e090202dc2450ced016602c80870c9604240a880630055016604f81510906016402d84c1028e077441580a6828f09b4238803b0a8a074402e8243001e060c0bc81c0814f1e9c0838c69046e0ce41ab827f0f51016e02c87af0776112c57b80a702ea0eec2ca8c530abe016c2ac40a787762bdc2ca848303ba20ac4af82330a56016e58580270a9613fc375823c80b3054402c826d014e130423885450076003c0e884550382062447d805b015d029e4948107028e08dc19c835702ea09cc3fb8989014d09ce002826d014e09040f88477047e18c20a3c14702eb170c13680a7048207c423b823f0c65051e4dd80a7809209b400e80bb02f60c44120827902da127c05340598906027c0a881dd00b209cc08382f3046e0a140ef810706720d5c2e58597044e090c54c810706720d5c2608151003a02ec0dd8105060a23ec21481a502ea01040a383b704d6128c4b18328850b172c13fc65504fd0a0e17c85cb0c3218545b9824d0cde0f043208667143a123c392873508d217d45cc82f684ff041c2608151003a06ec47d8175023a1982139c09f0906077402c88e100c7054403180e084ab02ec0c3875a80c713040a88227048629e4031816182f61f6a031c33b06ce018c05d81050eb501662e582f90b2e16bc0b0810705e608dc19c835704aa1fdc00e80bb0c2a09e42ee8059014909562e58b268483007412041618b96165c32b87e0813f1eac0a887dd020e192c0438133103209b40b084c108e2027c2a2803b0fe6003c0e880050381058640583bb0f56165c03941198c8611fc0b0811882671f7432580870b9604cc33b41df846a05fe00e81bb03bd04ce2cb85cb0489027e1ab809f03b60ce4099817e848b2dcc337824d0782199c33e4241837602ba0e3c0f500da003c0e386368457074406941fb840e07ec10cc01d015d00c603e8235005207240c384e7051600c411583f0805702b425e8109005508562a0800f0c5d03de0268584800b177416540038006001407b420584aa17da04ec1810139046e23884b5023608142c2830d12f9022e222808a829b05341eb41df80fa02ba0d9c5dd0cc6193c45b87e9090617742cf8219048206cc33885fb03ca08540ef41b38b3e06cc01d42418b3e0a1413f867103ca14fa10cc7e9090617742cf84bb03be0a1413f867103ca06cc2a041df89621f820d9c5dd08ee06cc3278b9e834f193c141416b8a0613f42338092803f162c12e801f029a0f5c43d8568829b1c4459b8340828b116c28f8272827312dc0e881388247041c19c40d580ae047c0918125051e05341df857680f70f5c210403180f6110421c8031035103360ef853880df258411a402b85360a6200cc4310c09005e1208b2e801f30f400c822702d609b400781890056006426880d3044e136406684710fba005c10c84ed0fd22a7c3b64019801e03342dd844114f1003e136816904da0914220800f02ee2272007c177001d005e0d38670801f00ac238826d0882003c2be81810b522aa40a285470882170c15d8a77098226ec11c823b14f21564037866f049a03141e089f30cce25cc2fb815101aa133c01d400f8032005c00783b3080a11c43188407062e130415d41e5884e13b2015c26d005616042ca859700920b143d7402b82ee00ac136844103ca20c4122c4d100a1079601580cd0fc100ae015826d03ca0eec27641e58b862c94276416984d60142015c02b015a13642208177080a003c00c80171062067c3a188a706ea29e453b821102d2252454c402b815a136413684410b8605dc202800f0032005c4188aa9033e1d0c2ca81e50cea18f431f86650cce15640158049058907961ba8a7914ee0d7c04d402b8ca60f541dc802b0b49067e1358334814f1014053416982ee084422084d9080a03342e18a290566029c13e8168819b03340a2c5c314520642066c64b028a067c1b183570b76177422081e5019a089c54c8585155103360cf814506c60d5c22089f309a203320f2c5c30489033630f861d0b8603340f2803a833f16ec30e84410b860aec26c8227018a05ac3b880ef147105ae2e188da828b0514108864b033e18742e180c5001605aa0cfc5bb0c3a11042e18a7709b20314514816b833e01220a2c6210b76186c22085c3028a) (ReplayFast.packedGroup 6 0x574038405b802a0014140808700ba016c03fc1e70599016e04387dd02de016c2be84850b0216543f9804910161954146807e80b7021c46b87dd0a7a025402d405d8146172c2c7805a808b0a043b88045010e1f7429e88c9021e0ce2020c10900810116140804502de1f7429e88c902e20172040c1d5040101060fd81de800b010404f8081000a322c00a4005808202040168087002a192c0bd81f30fb606ec12080b100fa02142e185cb0b92173c3f785270a46001422a845b035218b411b80af0fc217fc0c084f1019102be2cb805701aa055a042c59703e600b45698085128a08ec00c408b8202044c26140198752149c126801916e502160f98597005a015c4a98157023e035411d87588103010400a80010fba0ac4033c1e70a4e0934077896f0146112c55381e30bfd0106020864b00ce010400a817b06ce1db464581fb021202ec0dd824100fa00a40c386cb1049019e5c880418082019c3b487ab002a322c0fd406782f6019c02081d5010e005400985970116006c225824d0a4e116c040842d06da0b44120865500e6316c058823f0776170c2ff85050c5a21dc553801f030102060ea85270896090412680b1040e0dd45bd8bb30bfd019e00a87dd01020212020c17b0082019c040801501a20c92040c087002a00043d587f3064a06542cb8005089601cc21f81fd049a0eec4058081127e036c48a4081803a06ec22a80af08ea020406940db887e195449f86470656122415c85f710ee007a069c5970622060453b862d0992170c56985f68083005403380850082006c068cc8b014d032e12e814d1511029e12080bb047e00c407f8111020e1dca020c01500ce0214043860b014e045c4158769068e163c6348107046e2c9400e824101760edc0dd88fb00fa010401481870e61029e042808701170be42c984ad0b96112c126866f0752096c30a82a9091e1adc0af82db03ea29b2042c08700021eac3f985970896007421f81fd08be04a4405801b000a06ec22a80af08ea08c4317893f0b8626ca033c01500261f7200ac191002900ee26f8412802b005401d8067157a02b432580d08077019c21b80150076022c04281bc8117192c0334085802a00ec0458375010a09b409e816e810b0054045837500ce00ec1a3816f010a1f840698c370a8e00440cf87e901b62efc5bd812b04c21622045c06700760544045802a810b12f40e3406780760054043806704da05bc05383470109029e1a380c7014d019e0338087010a0dd41a38bb30cee05bc28285c301e90216016876d0a7a032c0b780a10482083c03e8085035214142e1831e8197172c18f85050482083c05c818480cf021c0338375019614f41b184808197019c1ba8bb502de02845d986770fc2170c2df4067818e029c0b782410142054403e80670d81031e29e83630245029e2e5831f0fc2022e0a881bb003a0c64057807d08e6274200ac7dd0c96005202ec80b07762a1a02cc1db0426022c1634015810e005401d805904da05bc053808700760164136816f008b163c02287dc80b31f7404380150076016440c80ab101611c407a8171001e05dc255877114ee03bc02e89730a7612d440940ab85020eec05484490ee102a62ca83bb12ca146432a831f090e123457b843f0b92191c07989eb082e088c1a040598fba021c00a803b00b2029e3b880a381de283202cc58f008b0a044648c5c802b021c01d804504da00540b740458076011440c88d70fba028c40585a908e203d4318800f00b1028e043853d063e02562e1806382fe06a202cc1770956062453b805d04c60a1c2a04045810e00ec00ac4ad10161f7402280a30029011605d8290807700ec053803b0f560164022805198de021a022c04504da0d1c24b404586ea0d1c5d984970f5e130423880a90196115433b85c3015618bc135805d02f206240228aa90d4e246421d80628077025401d805100b2192c55e876c80a300ec32580950076016402887ef04da05841ba8bbf074e0e7c17880d30b0a031c06fc1d91911034e0b68311003a29e426f81a080a30dd45e2403b812a0164043805101a60254043802d00a201641a3878306ea2ecc282847104da09ac25a868f0075034e2cb84030ca6052c0bd81be80a3034c04a805900a209b41a3801a80a3034c043809500b20dd42cb834703ba014426084710152032c32885470cee170c22a81c10bba0624353856511f602bc1e9840900722482065c049114e0a92028c3751766037c41a826b096e27a402887f706ae032c09d84a5093211e2028c00500a1037e1ba85971766194c0a5817b0fed034e04a805901a60dd41368bb503b9034e04a805901a609ac043837517661f8433b8bb50b8602ac0ee40d3812a016404380d306ea13045d987e081a7021c1ba8bb30fd2259433b87e1176a0edc2e181dd015611c405484ef038209ec0c483d3123102ae23880a901a606240e0409580b202543b8826901de283440c826d12e6204c13583ad101612d4506881912e6204c1d6880b08e200ec0ea8a0b02a502563ee864b00b21f74043809504da20642e584ad1016037c055845b08e6172c2cb801d16e619bc1268619015e0f0433381b504cd037e2cb897301d6042a055c80b0982204c05587f306ae25040ce81408157204c40584c10b2e00745b9866f076e0f0415486ff07ae2a2419481391231)) (q (ReplayFast.packedGroup 6 0xca01ac64b0069014e02480ad001e001430581e90b9600442cb864b0fba0be430c845b0a8a07541d240498b960014007891f00770dd45c8400f809212f432582170022001400a837900a61f6c3f783170b3e00ec0aa8471001e18bc08d81b280a700540088049097a192c10b84830fb61fbc3f083170b3e00ec029800f03ca0abc1888213046e0bfa029c59f0092085c0d3800480930de43258011002a0a043f7836b0135011e2cb80050bc626ec0ad8bda808b02ec09b403f817608d424981ad0106061c1d9403794520012019c1ad046a061c04183f880230054008402b846a06b404181b6802b281c002401198de125c00280a1002a193c00884bd006600ac2d4806d00ea18dc1e983b7078e0f2401b8315076603f418883e1031a16e201bc5470b0223b411b894d053d00ae0088037005600f64e2800480570dd40154037802a2e42015c151005500ce008864b067600540de8b908023125c050801108e216a40194035897e1fa40c787da806700143278663173e177433540178bba01ea008c015092e005c00880350c9600ca01ac005097e120c01e40118c96004413e84af000a193c33187db165a13bc5cf84a70bba04744f880a48023192c0028011095e198c3ed8a31165900ce13e83df000a12fc3f484a90fb5005e00a8497006e00d41a6827d014212bc13880050c9e198c3ee8313039600cc00b875a806f001425f8483006e00f632580038fd2160400285470cc61f743f08bef07aa04ac2f48abd1452173c01e84fd02d613340f780b300a61a1436881590242000c2eb403d8c8a001201bc0050c9e004425780f0806b0f7c1e8402f8716018200bca350b99005624b8013800a06e41604007800a198c24b864f008a001c00b87a7002a009c3d780130f5200dc34084f70f6e0ca401f8329045e060418b81cd0e620ce4017803d006a102c0d4861f093500fe5278c0a806f0014331864f0cde17242e784010d0213ec5a284210bda059c2b84013800a193c01387af092e24f4009809d0f6d005e0038045000a193c3d3813f004e1ebc00b87a901f2285a013c5950331005e0038005127a1edc19d80450f4e04fc24b831707ca12e400981810ade0ca40e68069024615ec047805880270cec00286630c9e151c2c0866f0cd217242e7868107862d14200818b0ad2095c2fb4007808a0014331800b000e004c1dd8bb312ae2bdc0728093066e1c243b68c0d06ed004e002800b008a001c33184970c9e004c00b87e10fee131c1a680110d0213bc27b84a31069005e18b85a9002e009c12987db066e14f41af824b07fa03945d180650f5a09bc06e8973007e1ffa013c0050cc6193c33785c30b92173c3408b45084217742f6862d1502116c59040178b520c5c3b6876f0a7a0d7c1258017182601943bc87728027125c18b80050676004c3f08775066e14f41af8a2900fe170c02e811101fe0ff438f4013892e004c03f8115000900762008046802716a4002893d06760c5c3b6877d066e14f41af824b005e2e8c009801d04de037401f4013800a198c0ae80990cdd001e02280050cc6125c327814906ca0de400980370b2a0eec28d866f0cd215442e485cf0fb62f7c4ab84870316009c323847d000e088c1a44037862e001433187e106b600dc38f85830cdd004e1b28317000a193c0b885a900da0fa408683e71202094449e875b0fd215bc25c80130a8e1acc0b24045800a198c24b800b0f5601141dd8bb301562bdc023cc4701250116002800b03f2202c002864f1452170c15f80418bba2e7a01fc54d03a6266a018c7f30542204a016cbaf0ae1003646984430972011c01e800c804b03946368aa7044100763b483fd0ee5004e2c083e3008e004c01f84428033165c5fb81e70a462cfc4aa8a7f02a62c4c00c85cf08d61c9435e86dd00ee03640cd401586be0092009c21f056900160c88004801b01b410f817d17560c240664005808a00340168087002a00140098c8b0c96058401680870292192c0b780a106760da405d82410116007403e80410a8e160406182d705a60abc018404180fa09f418882cf006309540d8821d039e1092009c045002a0034016808703e600143058c8b064a192c05d81bb0482007418c817b0c160524002801506d2004c5f180c3046e15aa009c58f0b96004c3f08945043e01ac457401388c62d941238612801b011400280150062004c00684370b0215f402081ed02de012405088db0b86306431640418b0205bc0638041043a073c1888a78801b003400940298c9606f2006c4371916031c00685c302de010410e81cf14f205e402f400d890600342f8876c801b236c063810916e60edc12081fb00fa003412a80288027021c009805b0b8617242e7853d02de0284038806303da0dd44bb852716f602f2038c3bb1766146c4ab848715ee0dd4013847f16a2113202dc087002605bc225831f075219dc12683750482029c05881d50bfe149a018c045002a001402d843700b6163c2e5808700262834072844b18b619dc33783a9049a0d5412d83750c8218d4247876f048209dc05c80310102114202dc58f0b9601c402d8347018e04243f0806d008202ec10e81cf14f212440828305085206940c9405b8b960ea406b896d03c20e7402d4071810e004c1b18c5a80b717942c64045800a01145c8805a80bb06a4109807d0106) (ReplayFast.packedGroup 6 0x2c002801b067600040438011001e12fc32580050cc6000c54786450fd213bc25989e6801f001400181f31172148c279800f05e22d52009c0290025006e01b80050b9e172400d8663000600243228bef0ac62a0200dc0051452002c00d8001010e31142e785c90b96001432780030b2e2e7c2008b0d0e32113450e825905b20cb401081c2803700dc008c5c30b96125c0058005000607e4327801100270004005805080230104183400d89de192c006400f800a193c00186630cde173c5ef824d012615c436d8829025e29fa006c7e90b8e1f82005c39b0013001433180cf0005001e3d387e9001a1f82000c00705020014241800b00060024007800100ce12fa007c009000e000c0078067001e0de40018005000e165c3278a2900e6155c03c843f03fa198c5ef85cf0b9219cc50280130edd003e00180050c9e198c339848300160072004c0070502000c00286630906002c0a4800900021f743278a050b2e28a433985c90b9e07f403c80730d0210fc405855717be13dc01288130972004c0184007800a198c2418003140a001a004c149000a198c2418a050022003c0ee8009044a000c002864f087e165c0fe866317be28a42e785c90ce628143ed8079005e004e00b801a801f05240074011800a000c10583790006001432781490cc6165c339800f087e07f418b8a290b9e17242e18a0500261f6c1ad856d00f200bc20085f30f5a2a3c3fb8017002215bc3ff401380060014327843f0b2e07f4331867317be28a42e785c9140a052449e801b01ca004c1b08339004e08dc00b4013802601e4065401b954e1224323847d040a0d1200bc003000a114c5d884f3148a17fa009c7e900f201cc3f083b70122060425c84070c460fea007c003000a193c3318bdf0ce628a42e785c90906002c1bb8003000a120c00587050e0e133437484f3177613d40fb40038006003c04380050026068a007c0051452006c002800300161f7400f800f020e172c0ee86630c9e005c3d88151005e02ec0158243044e29dc1888105060a2a4c4768791034a202c1db849511fd00be2cb823b0aa2155c08c85fd029e122a00fc00514520014001800b003600bc007801503ba170c3ee801f0fe602ec0158243044e0aec0828305071a1e440d28455092a06a2015c2910055007e00280170006002c00d84bf089600cc2ab83bb002a03dc00f40338b2e29ec08c8ad90bf9007e00d80050006002c00b84bf0b2e29ec22580331016170c007801503ba0edc2ab834f0356204c1bb801f0e0500ce02b833308bd00be001801b001e00540ee820f005e12ac0bb82bb0392106a017c00f00c2000c00d80050016005c25f85970c9e00540ee822d14f6112c0ea802f10160aac1098033046e0e2c5cf804d085900ce2388181041100be22f80e912a5006e00a80030026077200bc01b000a000c00580170fb9006e0028017001e000c00587ab002a198c46b853d0cde170c10981a90112006c11382bc803715b41098291055601840154017801e00143278097002a125c18b859f173e26c42ee84ef0d3a0852007c01700061f9c00280170006003c062859f0345005e0078003000a00cc01780170b2e005400d83170b3e084451485c30b9e07f401a876f00721dd421f845e807311c431786330bba16140c04035800a28a42e785c90cc6193c0778a9f154e2ae434081d71565005e01a800f005e00cc00280030016005c3b485d9002a00e200bc03507ca0014007800301de28a42e185cb0b92173c24b8a9f154e0c5c2cf847101821edc247862f02e61c4400b4035806600bc00780051452170c2e584970b3e00d43b48c0d0f5d00e624b829505da0b2201ac53d06360d7c04683b08067003c001802f0a02005400d401f800a193c37f8127003d00be002800f0c9e005451485c30fde167c160837d08ee2e7c2ee81c0803f001432781310d49003e00780050006002c043801f0fba1eac0a485d90a7a02a4405810d002a125a00fc0050006002c3ee8015000a000c00d8a290006021c00286630016193c2cb867303fa173c2e4800f087e117c2fe880b076e153c2ab84c108e2007c0c0834f056e101c409804b07a611ec149828f1392192416a8229067a099200fc59703fa10fc2fe83b708be0014331864f002227ac0cb8649003e08a414782970ad1007e32786a90bee0cbc10d84fd003d00464b98aa70bee123c1f5400f800a000c00587dd000a000c00584bf001e1eac29e80871452170c2e5849711ae02ac0d48213153e202c01c82ab055e204c23885a9069e010c316400f8006021c00280ef0016193c2cb80a312e628a400d88130b92173c53d83ad0de22a9c246880b0be6123c2fb83b70e22260c1a74003807602b4001810902a212f401f4003802200142cb8049050200ec331800f090612fc01984af0976192c1b787e900061f8402b803d005e1f6c0928981156e0f1419f8157065a0e74106402f828600ba019c035001e00ec32587ef002201241408005097e02b40198045092601bc1718061036208b415581c9049d00ce32580ad017604dc0198493041e0f2420d8187098501260078b908077004400780050076192c3ee891f186e172457f83a716f6037c2b840478bda2e7a01ac0050022003c140860b0b96012402984af097a12ec2d783df008e00d422b864b005f02b43ee8137005e))) (q (q (ReplayFast.packedGroup 4 0x2c32587db000e00540048003000a28a42e786630c9e04fc3258163049a24f43f487a7092e0034007801103d610045cf85ed0ae1004600180050c9e09342918527008e2a42007c5470006001432787e10d020fa45a2894c801b12cc002864f05120c4c3ad8135085d001e2ca85810006001449e800680170034005800106f2021a006cb9106f2002e00082690012000c002866300020054005877b0ffa1f9c0f38a290a4e17242e78b6d1776003402785ff0f6a02dc4cb8336801700140058a290b92173c0078c45086e1604002864f0006002400a866303ce149c2918bbb009e024c377844d0e1e000c00481e70a8e00040028b450bfe008c2b480b70aba088c0ac80ed0479002e002800b145217242e7800f886e003600180050012193c4e28597002a198c00081e700322cfc2938bbb17be039c2fb8239016a005a005c009000600540028663092e00340f3800b0a4e28a422e85c916da013c622400d8ed21db419b83fd0205002e0048003000a079c5b688b90019002601b8009001e002c00180050b02080c2e785c90b960044604812d0c89004600180050bce158c395400b8012002c00d833b0002021c009800b0b96125c00780090b92170c0028663000607e40008087074607cc5f785230a4e116c548864b0f4e07143f0400f8012) (ReplayFast.packedGroup 2 0x2e4400580090006005400286630c9e001c1408a29049a2f7c2e185cf0c961f6c3f7800d062e2a242c285ed001e0f9400881f103d60514016400f800600143278b450d01003600180050cc6193c2cb87db127a1fa4259842f023a00343f0860309de13cc251809307a6015412c833e801b0014327809c800f)) (q (ReplayFast.packedGroup 1 0x1461480088003001c0058001010e1f9c1ad836109da0014001893d10ae082c18b8a290b8615b43a380fb026a038c1d782c1017e0ab2003cb9106f2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292763 : (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) p2292763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h22 h26 h28 h33 h44 h46 h50 h58 h60 h62 h64 h93 h94 h95 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4043,(R u1 Z5 1),(R u1 Z5 1)⟩,Z790,Z1854,Z2841⟩,⟨Z289,Z970,(R u57 Z2076 57),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z473,(R Z1206 u22 22),Z2398,Z3599⟩,⟨(R (R Z620 u5 5) u29 29),(R u95 Z1584 95),(R u60 (R u50 Z2649 50) 60),Z3955⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,Z811,(R u101 Z1892 101),Z2889⟩,⟨(R u71 Z321 71),Z1020,Z2201,Z3318⟩,⟨Z497,Z1228,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3670⟩,⟨Z683,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u60 Z2667 60),Z3976⟩⟩,⟨⟨⟨Z87,Z4115,Z87,Z87⟩,Z892,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨(R u71 Z362 71),Z1112,Z2267,Z3384⟩,⟨Z540,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2485,Z3866⟩,⟨(R (R Z728 u31 31) u143 143),(R u50 Z1729 50),(R (R Z2748 u113 113) u125 125),(R (R Z3999 u22 22) u26 26)⟩⟩,⟨⟨⟨Z181,Z4140,Z181,Z181⟩,Z935,Z2026,(R u57 Z3015 57)⟩,⟨(R u65 Z424 65),(R u95 (R u71 Z1163 71) 95),Z2368,Z3449⟩,⟨Z578,Z1432,Z2594,Z3930⟩,⟨Z768,Z1814,Z2808,(R Z4022 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4066,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,Z1866,Z2858⟩,⟨Z293,Z982,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u95 Z3247 95)⟩,⟨Z479,Z1213,Z2407,Z3604⟩,⟨(R u93 Z635 93),(R u95 Z1589 95),(R u60 Z2655 60),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z825 1),(R u101 Z1899 101),Z2906⟩,⟨(R u71 Z330 71),Z1050,(R (R Z2220 u105 105) u123 123),Z3323⟩,⟨Z512,Z1234,Z2463,Z3694⟩,⟨Z696,(R u95 Z1637 95),Z2692,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4119,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z904,Z1958,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z367 71),(R Z1124 u94 94),Z2276,Z3390⟩,⟨Z546,(R (R Z1367 u31 31) u155 155),(R u57 (R u50 Z2493 50) 57),Z3900⟩,⟨(R u71 Z742 71),Z1753,(R u62 (R u50 Z2758 50) 62),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z185,Z4148,Z185,Z185⟩,Z945,Z2033,(R u57 Z3116 57)⟩,⟨Z444,(R u95 (R u71 Z1172 71) 95),(R Z2378 u126 126),Z3473⟩,⟨Z582,(R Z1443 u124 124),(R Z2618 u179 179),Z3940⟩,⟨Z772,Z1822,Z2817,(R Z4026 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,Z800,Z1870,Z2875⟩,⟨(R u7 Z305 7),(R (R Z995 u28 28) u148 148),(R u122 Z2160 122),Z3299⟩,⟨Z483,Z1220,Z2412,Z3644⟩,⟨(R u93 Z644 93),(R u95 (R u93 Z1594 93) 95),(R u50 Z2659 50),Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),(R u37 Z1906 37),Z2910⟩,⟨Z334,(R u93 Z1060 93),Z2251,Z3328⟩,⟨Z520,Z1328,Z2475,Z3756⟩,⟨(R Z703 u94 94),(R Z1658 u94 94),Z2700,Z3988⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,Z917,(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z386,Z1129,(R u101 Z2304 101),Z3417⟩,⟨Z557,(R (R Z1391 u89 89) u123 123),(R u50 Z2548 50),Z3910⟩,⟨(R u71 Z749 71),(R Z1763 u114 114),Z2783,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z189,Z4161,Z189,Z189⟩,Z952,Z2054,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z455,Z1187,Z2383,Z3500⟩,⟨Z592,(R u95 (R u93 Z1487 93) 95),(R (R Z2641 u113 113) u123 123),Z3945⟩,⟨Z776,(R (R Z1842 u44 44) u164 164),Z2829,(R Z4033 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4075,(R u65 Z33 65),(R u65 Z33 65)⟩,Z804,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z316 7),Z1014,(R (R Z2191 u44 44) u171 171),(R (R Z3312 u124 124) u126 126)⟩,⟨Z490,Z1224,Z2432,Z3663⟩,⟨Z664,(R u95 Z1604 95),(R u50 Z2663 50),Z3971⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4109,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u50 Z868 50),(R u101 Z1933 101),(R u57 Z2921 57)⟩,⟨(R u7 Z342 7),Z1103,Z2258,Z3357⟩,⟨Z526,(R (R Z1335 u89 89) u94 94),Z2480,Z3823⟩,⟨(R u7 Z714 7),(R u50 Z1724 50),(R Z2722 u181 181),Z3992⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4133,(R Z163 u3 3),(R Z163 u3 3)⟩,Z922,(R u101 (R u71 Z2000 71) 101),(R u57 Z3011 57)⟩,⟨(R u1 Z398 1),(R u7 Z1145 7),Z2356,Z3427⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1425,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3920⟩,⟨Z761,(R (R Z1788 u3 3) u33 33),(R (R Z2804 u114 114) u126 126),(R Z4016 u22 22)⟩⟩,⟨⟨Z284,Z964,Z2059,Z3211⟩,⟨Z467,Z1200,Z2389,Z3545⟩,⟨Z596,(R u95 (R u93 Z1580 93) 95),(R Z2645 u123 123),Z3950⟩,⟨Z780,Z1847,Z2834,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4045,(R u1 Z6 1),(R u1 Z6 1)⟩,Z791,Z1862,Z2843⟩,⟨Z290,Z971,Z2117,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z476,Z1209,Z2401,Z3601⟩,⟨(R (R Z625 u5 5) u29 29),(R u95 Z1585 95),(R u50 Z2650 50),Z3956⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z814 1),(R u101 Z1895 101),Z2893⟩,⟨(R u71 Z322 71),Z1021,(R (R Z2217 u105 105) u123 123),Z3319⟩,⟨Z499,Z1229,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3689⟩,⟨Z685,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2679,Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4116,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z895,(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨(R u71 Z364 71),Z1115,(R Z2270 u124 124),Z3385⟩,⟨Z541,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2486,Z3868⟩,⟨(R u71 Z736 71),(R u50 Z1732 50),Z2753,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z182,Z4142,Z182,Z182⟩,(R Z938 u3 3),Z2028,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1167 71),Z2370,Z3469⟩,⟨Z579,Z1434,Z2613,Z3932⟩,⟨Z769,Z1817,Z2811,(R Z4023 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,Z1867,Z2859⟩,⟨(R Z295 u69 69),(R (R Z991 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u95 Z3257 95)⟩,⟨Z480,Z1215,Z2408,Z3613⟩,⟨(R u93 Z637 93),(R u95 (R u93 Z1590 93) 95),(R u60 Z2656 60),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4096,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z828 1),(R u101 Z1901 101),Z2907⟩,⟨(R u71 Z331 71),(R u93 Z1051 93),(R Z2221 u123 123),Z3324⟩,⟨(R Z514 u3 3),(R u57 Z1250 57),Z2465,Z3696⟩,⟨(R Z699 u94 94),(R u95 Z1639 95),(R (R Z2694 u114 114) u124 124),Z3984⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,Z907,(R u37 (R u7 Z1962 7) 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u71 Z368 71),(R Z1126 u94 94),(R u37 Z2287 37),Z3412⟩,⟨Z547,(R u95 Z1372 95),(R u57 (R u50 Z2497 50) 57),(R Z3902 u22 22)⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z1759 u114 114),(R u62 (R u50 Z2764 50) 62),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z186,Z4149,Z186,Z186⟩,Z947,Z2034,(R u57 Z3117 57)⟩,⟨Z447,(R u71 Z1174 71),(R Z2380 u126 126),Z3488⟩,⟨Z587,(R Z1444 u124 124),(R Z2620 u179 179),(R Z3941 u22 22)⟩,⟨Z773,Z1828,Z2821,(R Z4027 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4071,(R u65 Z26 65),(R u65 Z26 65)⟩,Z801,(R u37 Z1873 37),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u7 Z306 7),(R (R Z996 u28 28) u148 148),(R Z2165 u105 105),Z3300⟩,⟨Z484,Z1221,Z2414,Z3645⟩,⟨(R Z647 u69 69),(R u95 (R u93 Z1595 93) 95),(R u50 Z2660 50),Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4105,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),(R u37 Z1908 37),Z2911⟩,⟨(R u7 Z339 7),(R u93 Z1064 93),Z2253,Z3351⟩,⟨Z522,(R u122 Z1329 122),Z2476,Z3757⟩,⟨(R Z704 u94 94),(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3989⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,Z918,(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z387,(R u7 Z1132 7),(R u101 Z2311 101),Z3420⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1421,(R u50 Z2551 50),Z3914⟩,⟨(R u95 (R u71 Z751 71) 95),Z1765,Z2795,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z190,Z4164,Z190,Z190⟩,Z954,Z2055,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z458,Z1189,Z2385,Z3501⟩,⟨Z593,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z2642 u113 113) u123 123),Z3947⟩,⟨Z777,(R (R Z1843 u44 44) u164 164),Z2830,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4078,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z805,(R u101 Z1889 101),Z2886⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1017,(R (R Z2193 u44 44) u171 171),(R (R Z3313 u124 124) u126 126)⟩,⟨Z491,Z1225,Z2434,Z3665⟩,⟨(R (R Z674 u46 46) u142 142),Z1606,(R u60 Z2664 60),Z3972⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4110,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u50 Z880 50),(R u101 Z1936 101),(R u57 Z2922 57)⟩,⟨(R u7 Z343 7),Z1106,Z2260,Z3359⟩,⟨Z529,Z1341,Z2482,Z3824⟩,⟨(R u7 Z716 7),(R u50 Z1726 50),(R u101 Z2729 101),Z3994⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4135,(R Z164 u3 3),(R Z164 u3 3)⟩,Z924,Z2011,(R u57 Z3012 57)⟩,⟨(R Z410 u137 137),(R u7 Z1148 7),Z2359,Z3430⟩,⟨Z574,Z1426,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3922⟩,⟨Z762,(R (R Z1791 u3 3) u33 33),(R (R Z2805 u114 114) u126 126),(R Z4017 u26 26)⟩⟩,⟨⟨Z285,Z966,(R u57 Z2067 57),Z3225⟩,⟨Z469,Z1201,Z2392,Z3546⟩,⟨Z597,(R u95 (R u93 Z1581 93) 95),(R (R Z2646 u113 113) u123 123),Z3951⟩,⟨Z785,Z1849,Z2836,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4046,(R u1 Z15 1),(R u1 Z15 1)⟩,Z794,Z1864,Z2856⟩,⟨Z291,Z973,Z2126,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z477,Z1210,Z2404,Z3602⟩,⟨(R u93 Z628 93),(R u95 Z1586 95),(R u50 Z2651 50),Z3959⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z817 1),(R u101 Z1896 101),Z2896⟩,⟨(R u71 Z327 71),Z1022,(R Z2218 u105 105),Z3321⟩,⟨Z503,Z1230,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨Z687,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2680,(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4117,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z901,(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨(R u71 Z365 71),Z1121,(R Z2272 u124 124),Z3386⟩,⟨Z544,(R (R Z1365 u28 28) u155 155),Z2487,Z3896⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z1734 u33 33),(R u50 Z2754 50),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z183,Z4143,Z183,Z183⟩,(R Z943 u3 3),Z2029,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z440,(R u95 (R u71 Z1169 71) 95),Z2373,Z3471⟩,⟨Z580,Z1437,(R Z2615 u179 179),Z3938⟩,⟨Z770,Z1818,Z2813,(R Z4024 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,Z798,Z1868,Z2862⟩,⟨(R Z296 u69 69),(R (R Z992 u28 28) u148 148),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨Z481,Z1217,Z2409,Z3632⟩,⟨Z638,(R u95 (R u93 Z1591 93) 95),Z2657,Z3963⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z833 u145 145),(R u101 (R Z1904 u69 69) 101),Z2908⟩,⟨(R u71 Z332 71),(R u93 Z1054 93),(R (R Z2222 u105 105) u123 123),Z3325⟩,⟨(R Z515 u3 3),(R u57 Z1251 57),Z2473,Z3752⟩,⟨(R Z701 u94 94),(R u95 Z1641 95),(R (R Z2697 u114 114) u124 124),Z3986⟩⟩,⟨⟨⟨Z155,Z4123,Z155,Z155⟩,(R Z913 u114 114),(R u37 (R u7 Z1971 7) 37),(R (R (R u122 (R Z2998 u114 114) 122) u124 124) u126 126)⟩,⟨(R u71 Z369 71),(R Z1127 u94 94),(R u37 Z2291 37),Z3413⟩,⟨Z548,(R u95 Z1373 95),(R u57 Z2503 57),(R Z3904 u26 26)⟩,⟨(R u71 Z746 71),(R Z1761 u114 114),(R u62 Z2767 62),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z187,Z4152,Z187,Z187⟩,Z948,Z2051,(R u62 Z3167 62)⟩,⟨Z451,(R u95 (R u71 Z1175 71) 95),(R Z2381 u126 126),Z3495⟩,⟨Z588,(R Z1445 u124 124),Z2630,(R Z3942 u26 26)⟩,⟨Z774,Z1831,Z2824,(R Z4029 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4072,(R u65 Z31 65),(R u65 Z31 65)⟩,Z802,(R u37 Z1879 37),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u7 Z314 7),Z1001,Z2170,Z3310⟩,⟨Z485,Z1222,Z2415,Z3651⟩,⟨Z652,(R u95 Z1597 95),(R u60 (R u50 Z2661 50) 60),Z3969⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4106,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z859 u89 89) u113 113),(R u37 Z1911 37),(R u57 Z2919 57)⟩,⟨(R u7 Z340 7),(R u93 Z1067 93),Z2254,Z3352⟩,⟨Z523,(R u122 Z1330 122),Z2477,Z3820⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),Z3990⟩⟩,⟨⟨⟨Z160,Z4131,Z160,Z160⟩,Z919,(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u1 Z389 1),(R u7 Z1135 7),(R u101 Z2317 101),Z3424⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1422,(R u50 Z2553 50),Z3916⟩,⟨Z758,Z1773,(R (R Z2800 u114 114) u126 126),(R Z4012 u22 22)⟩⟩,⟨⟨Z191,Z958,Z2056,(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨(R Z461 u26 26),Z1191,Z2386,Z3506⟩,⟨Z594,(R u62 Z1516 62),(R Z2643 u113 113),Z3948⟩,⟨Z778,(R (R Z1844 u44 44) u164 164),Z2832,Z4037⟩⟩⟩,⟨⟨⟨⟨Z35,Z4080,Z35,Z35⟩,Z808,(R u101 Z1890 101),Z2887⟩,⟨(R u71 Z319 71),Z1018,(R (R Z2194 u44 44) u171 171),(R (R Z3316 u124 124) u126 126)⟩,⟨Z493,Z1226,Z2435,Z3666⟩,⟨Z679,Z1620,(R u60 Z2665 60),Z3973⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z885 u22 22) u26 26),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨(R u7 Z344 7),Z1108,Z2262,Z3373⟩,⟨Z535,Z1355,Z2483,Z3825⟩,⟨(R u7 Z720 7),Z1727,(R u101 Z2736 101),Z3995⟩⟩,⟨⟨⟨Z178,Z4136,Z178,Z178⟩,Z926,Z2022,(R u57 Z3013 57)⟩,⟨(R u65 Z415 65),(R (R Z1151 u31 31) u151 151),Z2362,Z3443⟩,⟨Z575,Z1428,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3924⟩,⟨Z764,Z1799,Z2806,(R Z4019 u26 26)⟩⟩,⟨⟨Z287,Z968,(R u57 Z2070 57),(R (R Z3232 u64 64) u191 191)⟩,⟨Z470,Z1202,Z2394,Z3550⟩,⟨Z598,(R u95 (R u93 Z1582 93) 95),Z2647,Z3952⟩,⟨Z787,Z1852,Z2837,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4049,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z795,Z1865,Z2857⟩,⟨Z292,Z976,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u95 Z3246 95)⟩,⟨Z478,Z1212,Z2406,Z3603⟩,⟨(R u93 Z631 93),(R u95 Z1588 95),(R u60 Z2652 60),Z3960⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),(R u101 Z1898 101),Z2903⟩,⟨(R u71 Z328 71),(R (R (R Z1048 u5 5) u22 22) u29 29),(R (R Z2219 u105 105) u123 123),Z3322⟩,⟨Z509,Z1233,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3691⟩,⟨Z689,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2683,(R Z3981 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4118,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z902,Z1957,(R u57 Z2928 57)⟩,⟨(R u71 Z366 71),(R Z1123 u94 94),(R Z2275 u124 124),Z3388⟩,⟨Z545,(R (R (R Z1366 u28 28) u31 31) u155 155),(R u57 (R u50 Z2490 50) 57),Z3898⟩,⟨(R u71 Z740 71),Z1749,(R u62 Z2755 62),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,Z944,Z2031,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z441,(R u71 Z1171 71),(R Z2376 u126 126),Z3472⟩,⟨Z581,(R Z1442 u124 124),(R Z2616 u179 179),Z3939⟩,⟨Z771,Z1819,Z2815,(R Z4025 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4069,(R u65 Z23 65),(R u65 Z23 65)⟩,Z799,Z1869,Z2869⟩,⟨(R u7 Z304 7),(R (R Z994 u28 28) u148 148),(R u122 Z2159 122),Z3298⟩,⟨Z482,Z1219,Z2411,Z3635⟩,⟨(R u93 Z641 93),(R u95 (R u93 Z1592 93) 95),(R u60 (R u50 Z2658 50) 60),Z3965⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),Z1905,Z2909⟩,⟨(R u71 (R Z333 u69 69) 71),(R u93 Z1058 93),Z2250,Z3327⟩,⟨(R Z519 u3 3),(R (R Z1256 u26 26) u29 29),Z2474,Z3754⟩,⟨(R Z702 u94 94),(R u95 Z1642 95),(R (R Z2699 u114 114) u124 124),Z3987⟩⟩,⟨⟨⟨Z156,Z4124,Z156,Z156⟩,(R Z914 u114 114),(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z370 71),(R Z1128 u94 94),(R (R Z2299 u46 46) u173 173),Z3415⟩,⟨Z551,(R u95 Z1384 95),(R u50 Z2547 50),Z3906⟩,⟨(R u95 (R u71 Z748 71) 95),(R Z1762 u114 114),(R u62 (R u50 Z2770 50) 62),(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z188,Z4158,Z188,Z188⟩,Z950,Z2053,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z453,Z1182,Z2382,Z3496⟩,⟨Z591,(R Z1446 u124 124),Z2639,Z3943⟩,⟨Z775,(R (R Z1839 u44 44) u164 164),Z2827,(R Z4030 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,Z803,(R u37 Z1880 37),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z315 7),Z1004,Z2188,(R (R Z3311 u124 124) u126 126)⟩,⟨Z486,Z1223,Z2418,Z3661⟩,⟨Z658,(R u95 Z1598 95),(R u60 (R u50 Z2662 50) 60),Z3970⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4107,(R u65 Z67 65),(R u65 Z67 65)⟩,Z864,(R u101 Z1932 101),(R u57 Z2920 57)⟩,⟨(R u7 Z341 7),(R Z1072 u69 69),Z2256,Z3353⟩,⟨Z525,(R u122 Z1334 122),Z2478,Z3821⟩,⟨(R u7 Z710 7),Z1712,(R u37 Z2714 37),Z3991⟩⟩,⟨⟨⟨Z161,Z4132,Z161,Z161⟩,Z921,(R u101 (R u71 Z1999 71) 101),(R u57 Z3010 57)⟩,⟨(R u1 Z395 1),(R u7 Z1139 7),(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1423,(R u50 Z2560 50),Z3919⟩,⟨Z759,(R (R Z1787 u3 3) u33 33),(R (R Z2801 u114 114) u126 126),(R Z4013 u22 22)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z961,Z2057,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z465 u26 26),Z1199,Z2388,Z3524⟩,⟨Z595,(R (R (R Z1521 u22 22) u26 26) u29 29),(R (R Z2644 u113 113) u123 123),Z3949⟩,⟨Z779,Z1846,Z2833,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z809,(R u101 Z1891 101),Z2888⟩,⟨(R u71 Z320 71),Z1019,(R (R Z2195 u44 44) u171 171),Z3317⟩,⟨Z496,Z1227,Z2444,Z3668⟩,⟨Z680,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2666,Z3975⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,Z891,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨(R u71 Z361 71),Z1109,Z2264,Z3382⟩,⟨Z538,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2484,Z3854⟩,⟨(R u7 Z723 7),(R u50 Z1728 50),(R u101 Z2742 101),Z3998⟩⟩,⟨⟨⟨Z179,Z4139,Z179,Z179⟩,Z932,Z2025,(R u57 Z3014 57)⟩,⟨(R u65 Z418 65),(R u71 Z1161 71),Z2366,Z3446⟩,⟨Z576,Z1431,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3926⟩,⟨Z765,Z1813,Z2807,(R Z4021 u26 26)⟩⟩,⟨⟨Z288,Z969,(R u57 Z2074 57),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z472,(R Z1205 u22 22),Z2395,Z3559⟩,⟨Z599,(R u95 (R u93 Z1583 93) 95),(R u50 Z2648 50),Z3953⟩,⟨Z788,Z1853,Z2839,Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
