import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2287668 : Store4 := (node (node (node (node (node (lf 286725) (lf 101167217803412) (lf 53332690001951) (lf 3219847)) (node (lf 5704687637) (lf 4362592289) (lf 8255299691) (lf 116560312827956)) (node (lf 1318945) (lf 7315628109) (lf 1007699) (lf 123159664394326)) (node (lf 102816082665643) (lf 51682885648454) (lf 3277077) (lf 102816082665643))) (node (node (lf 1122439) (lf 1531963) (lf 140202699579551) (lf 14228185172)) (node (lf 2214780949) (lf 5704851525) (lf 8389501005) (lf 126456320278586)) (node (lf 1008894837821505680) (lf 1695943) (lf 8523833435) (lf 1008894837821505680)) (node (lf 1433647) (lf 136904298930389) (lf 3244331) (lf 1433647))) (node (node (lf 9961593105864873607174) (lf 1423205656265441332) (lf 8302034753247350751392) (lf 13423050824)) (node (lf 88521223397525) (lf 963883583378350214) (lf 62129856897071) (lf 139650862661696)) (node (lf 11611185315) (lf 132505178579089) (lf 69827243663423) (lf 11611185315)) (node (lf 62126769446929) (lf 1810525) (lf 3227973) (lf 62126769446929))) (node (node (lf 5436088337) (lf 8523341871) (lf 7382818886) (lf 1409103)) (node (lf 2080595991) (lf 8560262138234951729288) (lf 1974385) (lf 15033172047)) (node (lf 15637880999) (lf 51132995625029) (lf 3260675) (lf 15637880999)) (node (lf 16174817457) (lf 123709890928845) (lf 3342675) (lf 16174817457)))) (node (node (node (lf 1327238) (lf 4228276263) (lf 69825364418591) (lf 1409159)) (node (lf 14228357269) (lf 106115691389089) (lf 1941739) (lf 131953475846196)) (node (lf 4362346513) (lf 14832738501) (lf 2039929) (lf 138552827412566)) (node (lf 102816082649251) (lf 122060287959238) (lf 3326235) (lf 102816082649251))) (node (node (lf 1122313) (lf 4501284809600976371738) (lf 1843297) (lf 15436144742)) (node (lf 1476558856) (lf 46734412128261) (lf 139104127639725) (lf 139650460008506)) (node (lf 2885984291) (lf 53331750395977) (lf 2072701) (lf 2885984291)) (node (lf 4228243495) (lf 1117015867454570708) (lf 3211569) (lf 4228243495))) (node (node (lf 1695889) (lf 4362592315) (lf 1013430876934635680) (lf 14362574934)) (node (lf 121506572230805) (lf 44535120453701) (lf 69826438291503) (lf 15033172035)) (node (lf 98967590576290) (lf 132506252353681) (lf 69827176415294) (lf 98967590576290)) (node (lf 106114751783085) (lf 53332555767885) (lf 3227975) (lf 106114751783085))) (node (node (lf 7674638256168252833928) (lf 106115691405471) (lf 136905372803303) (lf 15033794656)) (node (lf 6375858207) (lf 1794253) (lf 62129722499121) (lf 16107823216)) (node (lf 828759099600830600) (lf 50583239802948) (lf 3350935) (lf 828759099600830600)) (node (lf 3557187619) (lf 123709890863261) (lf 3211615) (lf 3557187619)))) (node (node (node (lf 2483200005) (lf 4161159206) (lf 105785658223678075989245982) (lf 12885426183)) (node (lf 188435) (lf 106115624206496) (lf 1925291) (lf 105565599039546)) (node (lf 10625756967207516225552) (lf 14832738445) (lf 136904768684216) (lf 139653010145376)) (node (lf 97318390292621) (lf 122060220711062) (lf 3260709) (lf 97318390292621))) (node (node (lf 13490069641) (lf 12752216218) (lf 53332622934096) (lf 16912449543)) (node (lf 1270046982769172498) (lf 13691846853) (lf 139104127393965) (lf 13893107776)) (node (lf 11476967587) (lf 62128917192777) (lf 68727664902236) (lf 11476967587)) (node (lf 11745452199) (lf 1794139) (lf 3244349) (lf 11745452199))) (node (node (lf 1695903) (lf 8523358271) (lf 15705358498) (lf 16644276344)) (node (lf 990879889489084564) (lf 40136872591368) (lf 140203907735787) (lf 116561655005256)) (node (lf 6912598055) (lf 5839167571) (lf 17114710206) (lf 6912598055)) (node (lf 132504104607919) (lf 12839366271999406669900) (lf 3260747) (lf 132504104607919))) (node (node (lf 5570224147) (lf 140200551866543) (lf 16712016103) (lf 16912842876)) (node (lf 12819112095) (lf 1925339) (lf 62129655382064) (lf 17047347326)) (node (lf 1044936280432230536) (lf 50583239688212) (lf 3326217) (lf 1044936280432230536)) (node (lf 417811) (lf 139103053717661) (lf 3342687) (lf 417811)))) (node (node (node (lf 73735) (lf 12953526453) (lf 140202833862871) (lf 1695751)) (node (lf 712727) (lf 680003) (lf 8389501035) (lf 13893058618)) (node (lf 106113677893777) (lf 647239) (lf 8389615723) (lf 138554572243056)) (node (lf 1062946280693907620) (lf 123709622509769) (lf 3227943) (lf 1062946280693907620))) (node (node (lf 112710479126669) (lf 8389140539) (lf 123710025212113) (lf 12080873524)) (node (lf 120407194837147) (lf 98530627489893313900199942) (lf 1957999) (lf 126456722931776)) (node (lf 1351717) (lf 101553901283135817486237712) (lf 16980476124) (lf 1351717)) (node (lf 16040583343) (lf 14967087323) (lf 3277119) (lf 16040583343))) (node (node (lf 2214731785) (lf 4228341791) (lf 557092) (lf 12483657786)) (node (lf 2214846491) (lf 128107668971721) (lf 140203773485231) (lf 136352864600136)) (node (lf 15503581351) (lf 5839151123) (lf 3162371) (lf 15503581351)) (node (lf 106114751766673) (lf 123709890977949) (lf 3211601) (lf 106114751766673))) (node (node (lf 5704425491) (lf 1144019871287689374) (lf 16175145161) (lf 12080144436)) (node (lf 14966579355) (lf 6241787981) (lf 8892402629997261095088) (lf 131955623329876)) (node (lf 1342104577880973346) (lf 120960776315028) (lf 3260687) (lf 1342104577880973346)) (node (lf 3557187621) (lf 53332690034775) (lf 3309935) (lf 3557187621))))) (node (node (node (node (lf 286739) (lf 12349513892) (lf 69825498701855) (lf 1277959)) (node (lf 46732801122309) (lf 4362477601) (lf 7449960491) (lf 117659824472116)) (node (lf 4362346527) (lf 3984911095072614285324) (lf 1007667) (lf 126458199326806)) (node (lf 102815948431523) (lf 51682885648406) (lf 3195163) (lf 102815948431523))) (node (node (lf 1237127) (lf 4228341803) (lf 8265145767599913156766) (lf 14362402902)) (node (lf 2214780937) (lf 46734143692805) (lf 13429788193594314408012) (lf 131953878499386)) (node (lf 1008911880453079184) (lf 1827023) (lf 8523833403) (lf 1008911880453079184)) (node (lf 3288719399) (lf 136903762026697) (lf 3309867) (lf 3288719399))) (node (node (lf 1187975) (lf 173731159212090) (lf 1013431976714764448) (lf 1278031)) (node (lf 88521223397517) (lf 1035941177416278150) (lf 69826572574767) (lf 1695811)) (node (lf 12148056227) (lf 132506252353737) (lf 69826438225983) (lf 12148056227)) (node (lf 1369129474381430800) (lf 53332555817045) (lf 3260741) (lf 1369129474381430800))) (node (node (lf 5436219409) (lf 8523341855) (lf 7382818854) (lf 1695916)) (node (lf 6375596059) (lf 8560262142083443769480) (lf 62129856946257) (lf 15034081376)) (node (lf 12416491657) (lf 51132995624981) (lf 3285391) (lf 12416491657)) (node (lf 16174686353) (lf 139103322218709) (lf 3178845) (lf 16174686353)))) (node (node (node (lf 1409359877) (lf 4228276247) (lf 105784551419033653416149022) (lf 12080021511)) (node (lf 14228553877) (lf 869299194036617376) (lf 15906726059) (lf 136351522422836)) (node (lf 6509830161) (lf 15906480325) (lf 16712007896) (lf 131956428636256)) (node (lf 129205167022243) (lf 999917878962077846) (lf 3178785) (lf 129205167022243))) (node (node (lf 4899020805) (lf 105015911211163) (lf 53332690051105) (lf 16107044871)) (node (lf 2147663880) (lf 5704818693) (lf 139104396091597) (lf 12885450816)) (node (lf 3422855203) (lf 62127843418185) (lf 8389615725) (lf 3422855203)) (node (lf 7449468967) (lf 1117012018962530504) (lf 3309873) (lf 7449468967))) (node (node (lf 1302663) (lf 69823350956091) (lf 1925351) (lf 15033663584)) (node (lf 88521223348365) (lf 44535120453641) (lf 110620845065368920025317422) (lf 16107044931)) (node (lf 1368103) (lf 8265082710607389065360) (lf 69826371108926) (lf 1368103)) (node (lf 132503030849709) (lf 68725987057749) (lf 3342663) (lf 132503030849709))) (node (node (lf 3422724115) (lf 140200686117051) (lf 132506789404873) (lf 15436447846)) (node (lf 3468267126628559306774) (lf 1925325) (lf 62129789829200) (lf 16644694136)) (node (lf 1044936280432230564) (lf 50583239802900) (lf 3178761) (lf 1044936280432230564)) (node (lf 3557187603) (lf 139103322218653) (lf 3244383) (lf 3557187603)))) (node (node (node (lf 4630683653) (lf 4161159190) (lf 123710025195735) (lf 12886007872)) (node (lf 5838659603) (lf 106115221553312) (lf 1941613) (lf 12482797626)) (node (lf 106113677910173) (lf 15906480269) (lf 136904768684216) (lf 136354877866086)) (node (lf 130304007577771) (lf 123709622509781) (lf 3309861) (lf 130304007577771))) (node (node (lf 109960827576454) (lf 104466155389082) (lf 53332622934048) (lf 16912539772)) (node (lf 1270064574955216914) (lf 14228750533) (lf 1135039063399416012) (lf 116561118134336)) (node (lf 1351843) (lf 53331750363153) (lf 16980476124) (lf 1351843)) (node (lf 12819226795) (lf 6376104027) (lf 3277117) (lf 12819226795))) (node (node (lf 1695919) (lf 69823350956079) (lf 7315431461) (lf 16912711804)) (node (lf 990879889489084556) (lf 43985364631560) (lf 140203907735783) (lf 117661166649416)) (node (lf 10847144907794593103878) (lf 6107603027) (lf 17114579134) (lf 10847144907794593103878)) (node (lf 12953460909) (lf 12839492374438441861196) (lf 3293515) (lf 12953460909))) (node (node (lf 3025491222364862709779) (lf 140200551866527) (lf 15638257865) (lf 17047060606)) (node (lf 14966595743) (lf 128657491869900) (lf 132507192107241) (lf 117661971955796)) (node (lf 1044936280432214152) (lf 121510599237781) (lf 3162383) (lf 1044936280432214152)) (node (lf 3959840803) (lf 139103053652125) (lf 3309933) (lf 3959840803)))) (node (node (node (lf 188423) (lf 16711622837) (lf 123710025162911) (lf 1105999)) (node (lf 5838659603) (lf 1613893) (lf 8389533805) (lf 116560715481146)) (node (lf 123705863938193) (lf 778319) (lf 8389615707) (lf 139654083887216)) (node (lf 1062946280693907596) (lf 136904298930391) (lf 3309863) (lf 1062946280693907596))) (node (node (lf 112711552966797) (lf 8389091381) (lf 123710025179297) (lf 12483526714)) (node (lf 120409073885339) (lf 98531217785703672605851654) (lf 62129856929895) (lf 131954281152576)) (node (lf 3557072931) (lf 123709085556937) (lf 16980476124) (lf 3557072931)) (node (lf 8781505959783715651750) (lf 14832853147) (lf 3350935) (lf 8781505959783715651750))) (node (node (lf 3288473609) (lf 8523341883) (lf 7248314404) (lf 12886310976)) (node (lf 2214846487) (lf 119311039013001) (lf 140203773452463) (lf 138551887888456)) (node (lf 1035923583015338118) (lf 6107586579) (lf 3195139) (lf 1035923583015338118)) (node (lf 132504104607917) (lf 139103053766869) (lf 3342673) (lf 132504104607917))) (node (node (lf 46732801122323) (lf 1144019871287591070) (lf 16712016073) (lf 109963242962996)) (node (lf 14966579351) (lf 7315529805) (lf 1085498367919390896) (lf 136353669906516)) (node (lf 1342130966160039970) (lf 120960574849172) (lf 3293455) (lf 1342130966160039970)) (node (lf 3557072917) (lf 69825498701915) (lf 3342703) (lf 3557072917))))) (node (node (node (node (lf 9518817198302440767492) (lf 12349513876) (lf 69825364451415) (lf 1278087)) (node (lf 10182981059645083369476) (lf 35738289045536) (lf 549499634927362090) (lf 123157382692916)) (node (lf 6509830175) (lf 14027432133) (lf 679987) (lf 131955757547606)) (node (lf 129204227498147) (lf 47834259308566) (lf 3244315) (lf 129204227498147))) (node (node (lf 1368199) (lf 4228341787) (lf 9371954918371161129118) (lf 15033171975)) (node (lf 2214764553) (lf 4899512325) (lf 139104396091627) (lf 136351925076026)) (node (lf 1335331) (lf 1958095) (lf 8255266875) (lf 1335331)) (node (lf 4228259887) (lf 136904298930377) (lf 3326251) (lf 4228259887))) (node (node (lf 1302673) (lf 173731159162932) (lf 1013431976714698912) (lf 1695900)) (node (lf 121506840682651) (lf 1035945575865442438) (lf 69826438324327) (lf 14227767363)) (node (lf 99517413499043) (lf 123709085524113) (lf 69827176546398) (lf 99517413499043)) (node (lf 1369155862660497424) (lf 68725987057755) (lf 3342661) (lf 1369155862660497424))) (node (node (lf 10805715081) (lf 96114251527134608856825886) (lf 6912786470) (lf 14228488276)) (node (lf 4228112407) (lf 12175328519692063703106) (lf 62129856946225) (lf 15436734566)) (node (lf 15637880997) (lf 46734814781461) (lf 3293443) (lf 15637880997)) (node (lf 132504104607889) (lf 123709890928797) (lf 3244381) (lf 132504104607889)))) (node (node (node (lf 2483101701) (lf 3422871575) (lf 105785658228184424664121374) (lf 12080701492)) (node (lf 1237015) (lf 106115624272048) (lf 1958123) (lf 138550545711156)) (node (lf 6510092321) (lf 13758931085) (lf 16712007864) (lf 136354475212896)) (node (lf 1053937981860438178) (lf 122060287959190) (lf 3326241) (lf 1053937981860438178))) (node (node (lf 4899086345) (lf 104466155389082) (lf 53332689952801) (lf 16107233392)) (node (lf 2147647496) (lf 97926090784102505085681668) (lf 139104396091565) (lf 109964048269376)) (node (lf 2886000675) (lf 62128917192781) (lf 8389615709) (lf 2886000675)) (node (lf 7449600047) (lf 1117015867454570696) (lf 3178813) (lf 7449600047))) (node (node (lf 1433735) (lf 4362592303) (lf 1892515) (lf 15436316774)) (node (lf 121506572181645) (lf 44535120437257) (lf 110621361578709332567638062) (lf 16912449603)) (node (lf 3154436131) (lf 8855378520966094717072) (lf 140203773386943) (lf 3154436131)) (node (lf 12953460911) (lf 68725987057741) (lf 3195211) (lf 12953460911))) (node (node (lf 5570207763) (lf 140200686117039) (lf 16175145191) (lf 16107536496)) (node (lf 10805829787) (lf 1794255) (lf 62129789829168) (lf 16912449615)) (node (lf 1044931881714614408) (lf 46734747664404) (lf 3211529) (lf 1044931881714614408)) (node (lf 483379) (lf 139103053717709) (lf 3277151) (lf 483379)))) (node (node (node (lf 4630814725) (lf 3355754518) (lf 140202833862875) (lf 1105987)) (node (lf 253975) (lf 565315) (lf 7584194667) (lf 109963645616186)) (node (lf 123705863954589) (lf 1695823) (lf 136904768684216) (lf 138553901154406)) (node (lf 130303739125901) (lf 119311441764553) (lf 3326245) (lf 130303739125901))) (node (node (lf 1155085) (lf 12550750362) (lf 53332622835744) (lf 17046757502)) (node (lf 1270064576834289691) (lf 1630279) (lf 1080994218401956012) (lf 117660629778496)) (node (lf 11476983971) (lf 62128917192721) (lf 2072812) (lf 11476983971)) (node (lf 16040452267) (lf 6376087579) (lf 3309885) (lf 16040452267))) (node (node (lf 927837191354318982) (lf 69823350956063) (lf 884804) (lf 17046929534)) (node (lf 990878240020267148) (lf 43985364615176) (lf 132507192058031) (lf 123158724870216)) (node (lf 11745419427) (lf 5704933395) (lf 140203706269886) (lf 11745419427)) (node (lf 11879686289) (lf 123709890978005) (lf 3342667) (lf 11879686289))) (node (node (lf 1220629) (lf 864796144299262110) (lf 136905372803273) (lf 102266661453876)) (node (lf 10671579287) (lf 1679437) (lf 132507192107217) (lf 123159530176596)) (node (lf 1400875) (lf 120960776315076) (lf 3211535) (lf 1400875)) (node (lf 3959840787) (lf 8265136760400524181660) (lf 3211631) (lf 3959840787)))) (node (node (node (lf 319495) (lf 16711688377) (lf 140202833862815) (lf 1695879)) (node (lf 5838725143) (lf 46734412161093) (lf 7584194637) (lf 117660227125306)) (node (lf 123708011454621) (lf 909391) (lf 8389615675) (lf 138555109113976)) (node (lf 1062944631225090188) (lf 136903762043081) (lf 3326247) (lf 1062944631225090188))) (node (node (lf 112161729937549) (lf 8389140533) (lf 123709890961569) (lf 12886179904)) (node (lf 119857371906203) (lf 98531217821735768159698950) (lf 69826572574827) (lf 136352327729216)) (node (lf 3557072901) (lf 132506252353741) (lf 2089087) (lf 3557072901)) (node (lf 1450033) (lf 14967070875) (lf 3178821) (lf 1450033))) (node (node (lf 5435957257) (lf 69823216705583) (lf 1892455) (lf 1409091)) (node (lf 4228128799) (lf 8560262142083443769540) (lf 8855513644349823500462) (lf 14228774996)) (node (lf 15637733541) (lf 102157552558725185994768402) (lf 3227907) (lf 15637733541)) (node (lf 132503030833297) (lf 121510733455517) (lf 3227987) (lf 132503030833297))) (node (node (lf 3556941829) (lf 1144019321196232862) (lf 1925227) (lf 12080242740)) (node (lf 14966841503) (lf 6241755205) (lf 1085498367650955440) (lf 138552693194836)) (node (lf 1342130966965370923) (lf 1761367) (lf 3326223) (lf 1342130966965370923)) (node (lf 29140413874196) (lf 53332690034719) (lf 3252619) (lf 29140413874196))))) (node (node (node (node (lf 1335431) (lf 12148048020) (lf 69825364451359) (lf 1409031)) (node (lf 117110136348821) (lf 106115691389105) (lf 16040960235) (lf 126455917625396)) (node (lf 53330676293663) (lf 15906513101) (lf 8187953202) (lf 136353804124246)) (node (lf 129205167038635) (lf 51682885550102) (lf 3277083) (lf 129205167038635))) (node (node (lf 1630343) (lf 8254873627) (lf 9371950412022486253726) (lf 15033491552)) (node (lf 2147663892) (lf 5704884293) (lf 132507057873069) (lf 138550948364346)) (node (lf 2617548835) (lf 1712209) (lf 8255135803) (lf 2617548835)) (node (lf 7449485359) (lf 1008925627905638600) (lf 3178801) (lf 7449485359))) (node (node (lf 1433745) (lf 1564735) (lf 1013431976446263456) (lf 14228357204)) (node (lf 86322065875085) (lf 1646665) (lf 69826438324271) (lf 14362001475)) (node (lf 12148121765) (lf 132505178546321) (lf 69827176546366) (lf 12148121765)) (node (lf 11879702701) (lf 68725718605909) (lf 3211591) (lf 11879702701))) (node (node (lf 11879587985) (lf 106115691405487) (lf 1071984270166769830) (lf 14362706006)) (node (lf 6375596055) (lf 1695949) (lf 62129856716849) (lf 16107044943)) (node (lf 15637880969) (lf 51132995510293) (lf 3326211) (lf 15637880969)) (node (lf 434227) (lf 139103322218701) (lf 3277149) (lf 434227)))) (node (node (node (lf 4630585349) (lf 4228177943) (lf 105785658228184424395685918) (lf 12483354682)) (node (lf 2080563219) (lf 106115624272032) (lf 16040943787) (lf 139650057355316)) (node (lf 53330676293649) (lf 15906611405) (lf 16711876792) (lf 138553498501216)) (node (lf 1053944579064422562) (lf 118761685827734) (lf 3227941) (lf 1053944579064422562))) (node (node (lf 9740205138888510980100) (lf 12752216234) (lf 53332555735073) (lf 16644104312)) (node (lf 1269787) (lf 117111747322053) (lf 132507057627309) (lf 12885549120)) (node (lf 225203073663139875) (lf 53331750395921) (lf 8389501021) (lf 225203073663139875)) (node (lf 12819243183) (lf 1117015867454554312) (lf 3195197) (lf 12819243183))) (node (node (lf 1433759) (lf 4362592287) (lf 1925283) (lf 16107405424)) (node (lf 720662262378037388) (lf 43985364631620) (lf 132507192090855) (lf 13893173320)) (node (lf 6912532515) (lf 8855446076609906966672) (lf 17114710238) (lf 6912532515)) (node (lf 16174686383) (lf 68725718556749) (lf 3244363) (lf 16174686383))) (node (node (lf 1812127763) (lf 140200686117023) (lf 136904835915977) (lf 16644407416)) (node (lf 10805829783) (lf 1925327) (lf 62129789599792) (lf 16913129596)) (node (lf 1044936279761125512) (lf 414377900465750036) (lf 3227913) (lf 1044936279761125512)) (node (lf 417827) (lf 121510330736797) (lf 3318163) (lf 417827)))) (node (node (node (lf 1105927) (lf 4161060886) (lf 123710025195679) (lf 13422878792)) (node (lf 5838725143) (lf 581699) (lf 68727060930667) (lf 12482895930)) (node (lf 123708011454623) (lf 663631) (lf 8523849851) (lf 136355548954736)) (node (lf 792728653582860428) (lf 136903762043093) (lf 3211559) (lf 792728653582860428))) (node (node (lf 95118293082253) (lf 4362559541) (lf 53332488618016) (lf 1409180)) (node (lf 102815008792731) (lf 56630687899719) (lf 1135037413930401964) (lf 123158187999296)) (node (lf 1400995) (lf 101553310987325458780586000) (lf 2072796) (lf 1400995)) (node (lf 12819226791) (lf 4501428942933745877018) (lf 3326269) (lf 12819226791))) (node (node (lf 1187857) (lf 4228341807) (lf 884772) (lf 12081004596)) (node (lf 990879889489035404) (lf 128107668906181) (lf 140203907735727) (lf 131954818023496)) (node (lf 15503515811) (lf 6107619411) (lf 140203706269886) (lf 15503515811)) (node (lf 16174686381) (lf 139103322218715) (lf 3178833) (lf 16174686381))) (node (node (lf 3556941843) (lf 1144019871287689390) (lf 16712081641) (lf 105565196386356)) (node (lf 12819095707) (lf 5436448837) (lf 1085498367919587504) (lf 126458065109076)) (node (lf 58827831861283) (lf 990910679573102740) (lf 3244303) (lf 58827831861283)) (node (lf 1482805) (lf 1826911) (lf 3285391) (lf 1482805)))) (node (node (node (lf 581639) (lf 136352328261812) (lf 140202699612375) (lf 14227767303)) (node (lf 10604437638) (lf 5167980613) (lf 68727060930637) (lf 123157785346106)) (node (lf 123708011454609) (lf 1712335) (lf 8523833451) (lf 139654889193596)) (node (lf 1062946280693858444) (lf 123709622493385) (lf 3195179) (lf 1062946280693858444))) (node (node (lf 253969) (lf 173727132631092) (lf 1013431976714764496) (lf 1278019)) (node (lf 119859250970779) (lf 127008023060679) (lf 69826572574823) (lf 138551351017536)) (node (lf 1315079680977813508) (lf 123709085556881) (lf 69827243663455) (lf 1315079680977813508)) (node (lf 62126769446959) (lf 122060556427418) (lf 3195205) (lf 62126769446959))) (node (node (lf 3288604689) (lf 69823216705567) (lf 61029808136231) (lf 13423181896)) (node (lf 6375612447) (lf 8560226109437932765320) (lf 9372026984762365821102) (lf 14362992726)) (node (lf 12416589991) (lf 1744981) (lf 3252619) (lf 12416589991)) (node (lf 12953460881) (lf 139103053766813) (lf 3277139) (lf 12953460881))) (node (node (lf 5704425477) (lf 1581121) (lf 7449976939) (lf 13893009460)) (node (lf 8191210140627843104918) (lf 7315497029) (lf 1085497268139327664) (lf 139652204838996)) (node (lf 96218878664867) (lf 47834326425623) (lf 3227925) (lf 96218878664867)) (node (lf 101716973625493) (lf 69825498701911) (lf 3187075) (lf 101716973625493))))))
set_option maxRecDepth 524288 in
private def p2287668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b603386130d62064c11980ed0f9121ee0fb88428f53020430986b110fa0d7c0fb87a102721d4c24988bd032e210c0c0872f0d6e15761e5887b108106be30986b110fa0d7c0fb87a9035e157402a803700ce210e04580d68f53091c3d481010102079c108814b10851ea6123808103ce184c35886af0d56184443e88310422084c3d08095027222e401d80370faa1b0428b854710b20fdc3d483cb0b991ea62988493033208ac0c387a88b9b06ac09383c7079e102c2f585e90bfa18042cc85cd05ca13140a948bf832208ba0e5c1dd039601523e6c6130f9922f60ca822e8abb03c407b80d3032208d213cc0b3000a15742c2427784f2013c13b48bb85ca132c2e686010be922e6069822b032d22de1fb8388916b0ee42a948618d322182459c5170a6122c611d869e915f08ec35148ad84761aa2455c081107122a611d8690914f020441048a5890e154205ec0bd0461228e13585549143065c249889f8272115a44ec26b045d226e20484050ed92266249883a912f0d941b4489587ee12e42ab489389a613da2c5c0410ae617fc2c547538ea60662448c4b909ed223e418869c8b7314042dc488d847618ea445c5170b73126c298426584ca16e402045798bee15e2444c081027220e2443c14b0972119a188c0cf062200f2442c1db0525220e12388590c6a1e7c3544881848e0a4243ec3c1010221f243fc26b05211d663ac863a90fb1e841b8836b08a621ee280853086cb0d9422c48798a62140422b81fb06d521de192832108cd21d6314800890e713f427f830f090e0bca438c18b046921be012802708cd21b61358231052202dc0e8486b88320e223ccc1df0f3121a6192831f09f9219e280836890cb0d441c24863866213c2430c60f00a9217e04683f70719123e247818c90bb0a8422c485b8282060c0cb48598a2e15222acc5ff0ab200122e0c5fd0b81215e0d184ec90ab0264054456f8bfa15ba429c1fb08ad214604c8382909f12ac299484d83a60a32032c0650065080610c82008bab1754172484b88ea1e9a28ac21d0a2921260f382148f6f0e543db484786660b4a422c0810159210e05681fd005204e40b4484187960daa41fc50106d520f604a80910e7d20ee1508454907307f441bc50506d520d61fb839090670e6c28748318132084a116c0b7045920be15b8464905b07640e480548b4f070c2d380409057021c32a45758aea0102414c2b708c1209e0438204904b03e405f446f88de142a2ebc0410bae17fc2b948238962202a410c35106d5207e10c8202903b0cc416a481b866210da2e7c5cf05c920661a88368902f10ac0534815821a029a409c2a10f2920461508370901f02041b6480d88f213fa2e8c5e70ac70b942b185d0901700ec0cf480986620b4a403c01b003a08521ddc3bb017916e62bc85f70b712016079806700a9073e0e780549007113400441d183ca074402a4801894a1ffe25582f28ffb0afc1c447fb86c211523fcc4bf07fe152a3fbc1c1066a13c23fac48709be06e40da822e8fe7016c02c82848fe311fc22a47ef81f20ef421247ed85a2017416747eb8a0615223f4c25b04251f9e0c1822e8fcb0f041bd4173843205ca3f1c4bf09d51f86249853a8fbf0afc1c847dd843a1f6e23d850c8fb3051c04482068faf173417247d584e209cc02a47d38832154a3e8c18304691e7e133879e8f9f0ffc2a447cd8ea608ba3e5c0ed0f6308c411a80f10f611f260e380548f8f0f0429b47c584e208ba3e1c4750a151f061f585368e531ca4103472788f61c9a3dfc2370cb11ef6136826f00a91eee0c181988f7308f433847b787e20de23dac44f05e51ece12382308f6306cc02a47af828a081a3d6c14504051eae24983c10a650c2618583090a651ea61df82f28f4f0e9428547a5895a14ca3d1c00d001e1162182c2bf071d0b86170830482e7074c0a38172869f05040e3815502d90b8617182e1055e0d3a3d0c1e703f91e7e13480548f3b06bc07880548f370c7c19082e28f33073402a479784d608c2288c47b0a210c1617182e1060a0aca3cac35106d91e4e25685348b0718042c147918c5a00223c7c62f00111e360e98147043205a23c5c78b03a6075c35d478b8cb6078433647898c1a00223c3c60900111e160a080088b3f18042cf478383a605a23c0c6210dba01523bfc61300111df630780088ef7078427b477983c205c23bbc1e109f91dd607c80bc8ee70e5c28747718266080a3b7c25b0a911db602082e50aea1dae30085cc8ed30fc429b4767848e1d961fb85528ec708bc09b800881eb03d404f476181760efa3afc3ff08651d761f8853a8eb7124c29a475987d20f641794757808200bc2b985ff0ad51d5604382068ea7060c0044751806e067a2bec5cb0ad301042b4857c82b704d40ad474f83b60a423a6c21d0e811d2e03a82048e9311dc3a14747833e066c098818e8e8b09d407b83be8e87086c286474188ee143239fc0050082156c30085748abf00142aec55f0ab91cf61c8808d04251cee022804704e91ce603a82068e6f0a9c39ac00505ca15742fe85ce8acf00142b485668e6701040e285a78ae617fc2d34731828e080a397c11b022a0152396c11d05211cae26b85508e53050c004472784361442392c09907091c8e1ef83f305e513060a884c108c5093e04e8401049e1c861c185050425) (ReplayFast.packedGroup 6 0x264604a80a6931f07b44c4498d84761a024c5c239047619da4c4c25b045117ce17285f2930f0494313498586a60da24c1c105012a02aa2e8c4bd0a8d0f462e883d093030f3c4bfc49f0a6125f618b831b086125ee14c829506d125e61b38454913f227c1034977921a24e43b649758732110a4acc7f312b125ce0638137032d25c625d846092df096c2a34259812a07b412c8212811f01e404780a692db127424a84530baa159c1aa807906d9175e27684f10356175c19b496b8dde0bca4b4c6dd05e5259e19e844492cb12b425889638dd20bca4b0c3430889257e32b84b10952242a4aec26304c215d24adc0e5014d256608480ac83eb07d42dc4957925e0dac4aac93f0bcd254e0f6850692a3069c2a3494f83da24a24a6c3c30865006600d80190155252e09c820692930c5c18e84ee928f0be417b8370928b04344a04943800a16d20f9c1f30a0d250618b831b08690bfe17f8370927f0dac17e836c8bcf158c2f383d28bc724bc2b985790bc617b420583510f2a0dac17e83d2927b0b6c2cb493b925e102a49cc299052a0db249bc2db126b17a42054933824a1e22498c10301ce029a497c35307660daa496c0dd01be15222c5c58b022124ae18e831b0a8924a614c850684bf148c201825e84bb148c12e89278986151a492c91908b20a9c2e94923893a173a490c671123f05143eb491d897e151248dc43509ce152a48cc49508ad245e1a983c306d5245625e849509d9097e12f8548922711343c749118d3608dc340490f8d620bca486c01b003202a247dc8fb0aa1095612982550ac9242e33f82f29213121c26e490785420b52482c10d0c95240e08682849203148c3e748ff8fc2115a47ec52311ed23ee25c84ec91f30ccc19488ea91ef12fc2a348f58aca23ce2e482ba91e302040fe48ef87ee1522476c0410af2168c2c3817b016608a2475c3fb08061db2474c355012201ca3ffc6630ffe19b2473c35506d5239611b86a691c70e6c28548e18ea61a7246fc3b50166102c2c485f091bb0e7428548db8e2a11343eb48d9824a1f5a46bc7ad0c4d2356196876c91a700142d1817a91a30b0c22685de919f1eb43be48cd8f5a1802465c2470aa5232641887678ece1d4a463c58501650a8e15183708afb0c642be82bc918b00dc0cb48c1837e125c3b641eb8bba17bc39f41e983d207ac2af422d861a0dea0e4c1c903b208b245dc3fb07fe158c2bb8506845b1e7c11680549173079c10948ad83ce0842439c181030616ec02a47cb80961f2a313c62700111f5e31980088c43188400446058c460022300c605001117fe31a80088bfb185c00445f78c3a0bca2f7c61b0011178600b80088bbf009c00445dd8c2a00220adc02502b50b1619082c485830c8416042c386420b0a2ddc61d00110af618c82bc85770c6415d42b986320ae215ec29705790aee14b82ba85730a5c15c45b78b7616da2d2c5bb0b4916762dd859c8b2b16ec2ca458d8b7616322c4c5bb0b1115c62dd857085cb17bc17240418bde0102002c5ef000915862fb85608b8717dc2e145918bee16421aec5fd06b916662fe85988b1f17f42c7457f8bfa15fa2e4c5fd0b91174e30087d685b7180416d45bf8c0216fa2d7c6010b5d15ce2ff857286bb17741ae457b8bc20d722bbc5df06b90b962e982e4808315ec02045738ae601022b2c577008100162b280048ac31584002483d90d221ca402c01b10791fd618e88ba8fdf0c943fa47cb80a21f2a3abc0190ead1d6634c87588fd307b43f44153803a054a1aec29906b9133618e84cc86730c5c19c44cb863a132a208c31b0821102e18d840a881b0c6c20642ad852a0ab2017c019005d0af600f82bc8577007c15d42b9803e0ae219bc317066d103e18d840e89bf0c8c4024033804200ca1a6c31f06990d2e18f834a813f008c04f415b8362056a26ec32509b910961918424891f0c9426f44278646109a211c323084506d60da848e80cb008403243bb81920eea0d7c3230fdd03d601180f481db06bc076888c90870c8c19087a987221b7a2e6c419088503b60d785cd01d91d4e1a888508b9b02043d081e710fe195446085cd108622ca2e6c51703ce190c31f86030796173414845798af201022dcc3550a0d06be43e81af06460c7c040823b0d321e842dc84450dc517361238831042221642e685468b7304e44208501117a124c3a941af8b722314076887d035e0a44076476b82b206ea2adc40b05ca1dac2f442db8ab600120d7c35f03ee06bc1238529118e1ea401d803703ce0844456814b10b20fdc2218445069a0b6416d816d027222e43d048c783ce14241af8211115a145c2a3885907ee110c222834307560df411d831d03ce230440384290d261a5404087a10b9a20422dcc0ed10fa16e2462c0ed10fa16e411d869f01021e161e5879d10820dc42808453117906be0d787bc8b730d7c0fb88c506be07dc3c285b8918b06bc3cf48c385420b42460c2630426039c42c48bf830a066245ec3cb0a6122e611d86a90d46126c459836708b51ea606987a901ee02fc43dc2e905e212ca421c45306e11ea6069819b01ee06cc13e479d879620e2033c0670f3916e63a988bd108506be01b884281db18f428481f7043e22a443e835f035e1ea445f887b0d62184c45f80810f4204e40eb86bb01da06740c0872f0d6e064e1e585b91081)) (q (ReplayFast.packedGroup 6 0x1bbc3da8670916f277c3cf8a768f93086c3b847b58f6a001c0c18aaf0fce216c03381410f92067405b88b68fa30fdc3a947b58fa21ed255ac3cb111522de18780d29143281448e82b5116d217e42f854883371f440cd88a113a626c438c48a183062abc55a419b8336060c1178aaf04e61f220cdc183155e066c0de81330fa2060c557819d0926274c38f84ed097e113438a47c9800e216c0ea87c8833722840cd4ab7847a1a2255ac13303392ace3448ab183ce20c2557c7d1155d274e25889d2955f00ec3da4aad855e0fbc1ba4aab84361432554c9ef0a692a9e12d82108fa302ec3e8496d8102272c4b681fc954b02041b54aa380f2239a271c52107f6151427184309543099c1194a9f932a118254ec17f032d2a6e1e58370953315240d68544952f01042fc4a9585260a3c0f287bc952702ec1184a91891608ba501c3df0a6d27061ff89b3086610d425e83c511a911d6418870888d3142c23a8469058603ea4d8c4af094e25aa45dc92911750c5e18b8a028baf00742eb49579272255a423c02d108d265614b89c091d301e447448bb863622ea4a4c92b1329139e18b84e686df0dbc4d845d79292175a2f1c31b0bc5255e18d8956951f079c4784a75852a29d247cc31b11f127a617889e8942f086439848eb863a285a46ac31711a9226e18d889a83d717840f5479b863623aa170c79b05c1270618d89c08ab30a542ac499b8c86266a521c4af148523a60f888e88afb007c2be47ff92ca1ffa3e5c0450f952a36043862092cb12a44b24a8b8cc60bca544c69905e52a1e37582f2858b009c16242c3804e0b0a352c1b70d4925c615c8970950b061c11a4a83895214d2540c6f105e529fe33d8a0b0d05139e27484e692271dc42ff471392261c4a4e0c3ff07f6270253ec517079a0f1450b854494f7008c013838e92db04ec4b642c1804e0b0253cc3f30a7129de146828f039a290253ac29f054a1cd2539c5170a8929c6149828d04da2902537c7710fad29b61ec83be81fb153c07e842294d719c411d865694d3094c264854694cf145c47b4a6588f60e9428a4a6384060c2e0a1878685670c2c159472b84da1caa530c95d0aea100c2a449e393c60e0a1b7c299052a0dba273c8d509ce121252fc64505e52976280854494b70e4c1f189bc90031bac4004a5988e60afc23348ef8a0223bc1df4a5786420c8c1c84a55801218142ef8023072122fe25388be94a720fc298496d88a625b41a9836c94a3173c2bb8a4f8a3e141a50cc331086127864f0853a8b7b286422c45598ab216f41564a4d8936115a525c1a70346118a524c13b0abd213e1f9884e948f134c50f4a41823229020b5c1e1043205aa522c6990e45290e0eb880a9483044c02a4389872a0e22188c31101a128f625285349123121423c8890945b00bc510c05b00ba13c24f4c3b9116a27a42a74a1f8832153a460c05d00b210d2307c503106112ae0eb84f6836f12ac3538a1f036e074c32c41df83be073410e87bd051e137c2a941b79182087434c860f051a0a4c07881b70f7a277c31d41b7848e1aa413e8a2d008e06dc34e8a210a2605c41ce8032944312ac35385171442151a460c21d118218ea467ca3d119d28fe41d869491830474149449f8382127c4604a1f8d22287c51ec21b139928ee04a80dd015528e615b8386946f042c0554a3581320852519c69d0eca1d4a518c10d145f0f2c2194a2d89561a9c28b87cf0d3d28ae282838494530e5c07d486581320adc4324a278a2e151a512c49b08a9288e03c807f05b5288623884770d4212fc3514a1f8956233c35347c387461f0a50ec1e90a0d286e0bc848494330a6c1bd4a17898612f43b64a1586a202044204a1386621f8a508c1970916063a507c47108cd14461ce8510941b0adc1694a0b897e20a2240c4810a0d2826198843481f70e3c07d8388940f12c429d40fb81f6027a502c4bf08c1280e27388d50a3e151a500c1c1050927fe28f89fe84ab172c2e4856904aa130c2a5492384a606fc1424495892a248a4ffc5210ed927f6046838a93f700a40de816893f30f6c1bc49f78a42151246ac33511a9275e04c87208957275c35186990a6a14dc25284ab095a0bcc1ef863693eb0ad41c349e585422792286c4710a1927ce2a783f7086927c61ed853693af18ec29a848913e21a6429b84b113ad27c629a848909c212d44f7c30f0a6d27b604089eb8f8e20824f4c26d09b9279e3ad845693cb0adc16749e38a0226ca4f0c49308a9277e08c89dd83be0a4a4edc537078220424ecc21d0a19275e1ef82f293ab12a431b49d389520bca4e8c4c11009273e18482b0939b08f411c8674919f08e446741b184361cc209ac1b10269272e09e81fc93931f9c3eb4135826a06320e7c1e3039d271e29186a6938b079c128821290d70e6c43549c384a20a124e0c2b90b92173a4dfc49d092a1cd2077c0ef013d26f61588374937707bc0f882da93730ab42df856c936f126c41d49b584a21522467c23d0cea233c32c49b387fe15124d8c371122e0a743b649af828a189a4d6c25b120126ae22282d9088526a60ec8750934f0d541b649a5893622f24d1c3f710b123861fb841911c12686268854e933f01fc2af499d827211624cdc6030c7e1db24ccc2b5072125d620c8974932f076c07648378a5e20da4cac5d312ba249c3b64993925a) (q (ReplayFast.packedGroup 6 0x12453b41df8092077a378c0491481073e02481ce8ddf012441641c980920722179c04905e5019e02480668dd701243ea46e580921ef2371c04910d91b7e0248882839701240e541d18092074236ec0490f611b3e024879e80ab012402a46c380921cba358c0490f6a002234cc0490f6a1dfa33fc0490f6a1f5a331c3df09522a02322c7b90cb5187611e89c88c33194c307c23d0c7916ee29b8aa90a6a1f041eb89d514bd164e02486550f6a17fa2adc08110290c961ed83ed150d0c8e4e7837486430bbc352431f84761a92176c3e305da0dd2184c3d90ec10bbe02487b50f1d0bb61848a5a85cf1c74387839b0e1109ee17883db026105f637d865107e21c720b4c43305f210d20b0c47f08ad04c637e865307de0f744b5409b87e20f6c1f68a5e80cb05f409740538542203a028c33109d50126190832500921bac0b0869900ca1b945078471029627640b48abb0a7a1bbc02980510d6209ec564867f043606c404d81310a75019602486eb157601941908323097e0bb410d821d0cfe1ac40f389c504a220c404686df07160e741cd86cf0dc6043417342ed80ca01243758abb097e05a437782ed0dc60bbc36f85110d9e0cc43ad84ea85df01243758abb00ca0bb437183ff0ff2282c12886cf05de1ac428a83a30ea61b72176c06500921bac55d84bf10661b7c18f8a6505d90c7e02486eb10661b7c0328abb097e1ac412883158c1e151a177c06500921bac55d84bf08f60bb62dd846085cf05a43778065066213ac3d5843682bf12fc04fc52312dd012602481691385027600787568137019427082ef05ce1cc425a40498cc6012433f81470136027c34c809d0dba0f04358820700ea208412481ed02bd027e029805106460c943318147040e0eec118854f04f502760b486ef07e21912024c645009205a43b486ee809318740288049013a1a6404f82470e79027e36e80650d86186418a8081013e0db4282835306aa07f44e58455027626fa04fc6dd013e020436f809b0d620a8415586cf0f4207e409d845305da1b9403286c306420c541918213011a0e2c1cc86e30fee2742176c32514b2063e0a588ac813f2ac4123809d0f5a1a6204ec09b046e1ac204dcabb013e026c36f8abf0cfe091c2c988b88137156c032809f048e05a437786c30c321b8c3e783ff0ff2140428f85210a961b941c184c3013a026c46a843107822afc33f88ad029621dc23986cf0fc2186418a845708aa04ec53a41358b6e090a04fc051013e058417686f102d21bbc09a8509063e0c8c3f286e514ae21dc239818f0d9e1b7c03282e70dc60eb419883ff08621d4c1e089bd0db91f960b082ed0de2210c03284bf14ae1b7c2ad86e307fe278a2adc1690ab5063e557864482c30c8419181ed031e20c40b08212826b052c17788690d321f9436f8099042a079c117867f142e04d2434c1ed031e08422c9c08d14ad05a62c986f102d21ac417681690d6208ec55f867e8e5b074c076459390d2145c03281690d621b0c30c8abf0cfe198c32281d3013222e4123826304c20a44396810113821b8a002c0050b2604fa0b4c06509c20bbc1738529096608e411e86990cfe198c32281470c3a0144024820710e608d4063819c806700cc0b448a3854e1152176c2ef05da0b9c4518a889573160404248698fca1b7a421c0991085063e1918325048e096c0c7455b8dde0bb4177831f06460b9c43442fb8a3e148417d855a954f01d405449c38a6e1bba434caaf14bd1eb630e805100921cf611788730cc51ba615b83808b770adc367425387d614e20c7c5550de1057e39e86de80cb057c37780650a6904c6029805105de08bc118818d077604c4103415f82be2b0c12986e302be019430e82ed00a20124177831f06460b9c11c86631512297c2dd818f03fe21cc0ce80cd019611120c7c18f040d16ee3d685ba84a72aec0af80650dd20c7c19284fb037a094c08789c284a70bbc17682e714be198c0de85170d861864086828504a6063c3aa8ab90dba128424c879b145d080609c820082bf1ac403286e9063e0c940af84fa86ff0dfc23247e58642014419187a9813e0e4239ec32106461cf20c7c1450b75058604687a882bf076c331415d87fe1d4a032c6e9031e198c1768965136205740eb849305de0c7c173832508ae04e40cb8455053613f423c86cf10761b740af86b100ca19fc11d8a8914be228c37881610fca22ca0b0c0c70469057e37481d7064a0c7c56384fc82bb1ba433182ed12ca26c424981610cfe075c192831f09fa05740af814b115a091c553828d0d6105860eb8325063e13f40ae820302bf05840af88689593079c1288210957f22dc2dd418f80a60bbc0c781370319063e55f818e958f2a9c37448a386460c944514ac583e2024410a4ac3847a19fa553c4790d9e20ec5534abf830616ea55cc8bd154f1b7417682ef05ce08f433f875514bd063e02982ef026e063a442c1ed154d01960b582190f1a11e40328884955f04741f58444916f08643b840c589c22abc55c88b705ce0bbc358821d0a6a14dc25a818303a608d40628292916f001c45b87b50cb522de10e88b695732abc55f8ab895830f7c3b04abf957e014c028853d04fe09ec3f38662957f2aa422782f301762af609b823495732aec3da8ab895770c94191854f0de12ae655784e1155214d422784b4955f) (ReplayFast.packedGroup 6 0xdbc128810d0032071428b83cb020f15241fd831b12f6041a0e2c10d00321b34376884f07920f0c0e28549050a128c201873700b602b403f807906c61fee3fd895304892a3e24c853092af128429841c58a2e1b3442783c90ab5041e08381c492ab140c2808957042224fc581854a91ff255441f436f91fe18941b785290cd20944543869f0a4609643f488850a8e15240d5814712a2042405085e292a318941038075015a246e3f985e28e6f2bdc39b490182ea08a247fc251031e23fa43bc537150621da47fc10d00321f1c294884f821a10dc083897b129a2bdc0e2882d92f61404570855a8ff716c42af87cd83de141a39bc55b12a21cca2adc5230a3e148412285b70ba90dbe0c78685021a253433e86790c160dbc344832d04a2128e14281c112350dbe0c78639031e1a14086825106de1a144a6867d0cf2182c294810708660fdc25186870896156c33a85230389156e560884f1215063e2ad818f062d176e23d88dc867315a43cd85db1059063e0c7855b0672156c3e6818e8d5f12c448745718352118a1b7c3c111fd0ce612d8690831f156c0c78aee859b0dc421b80ad00ba251c1668339005e15c42ed429d8ff6141a0fcc13b0e6d063e2ad86b70d662a3c14e83c90782020448b85290a72124c0fc869112021ad40c78ac883f307e435b83c90102245c35586af0442090c22a85b306c2293c2b1429d8102245c30886ab0d5e0dac41085010d6a15242a388f707ee100c26184bd0d720cbc21b810b06de0a7435680a9011a1f7a564c6110d56148c47e85490a8e2b2435c842b09722964056802d0d592a3e2ad8a8f0d652b262a38ac90a912be61e48af891832304055461d8c3a191258ac55f0bca0f4a589c4a9030e0662588c19504690a76006808106d60dc428083530a8e130c475829d0ead2a1e543864a95f30a9c1b84aed87ee1d82196c3c9065a10da48dc923050a2bb4201891a9593100c475455b8ab625bc2ad823d01021c3c36686ed021a20540568a8f03f20034128821112061fcc57c493785b615b401741c5838a151a2adc55b0dea1f1c49b49578a02147c4ab49fb815a27ec1424937810218943648aa311562a9441083710a020d4c00a8ac9138a02544da8127126d2c3e2b385f095f3049c0d188048ab71f1c2ad46c7824e20122adcb0b0ab61b1c1288ac9021a041c4be8af8961b14841fd854896170a6414a880f0d89116e17e845a8ab7006c2ad861e8d8f14841fd86c70a912c2658486728b271aa42c9867296131f9c2ff4b078282055c0b64b058a6e012451e870a960706ac4ff4b018ace15ea57fc63915ae27320bec17d0a6d22a6322869911512bf63e487d68f9b091c3e64afb824e054a57cc28515f210da083c403020d07161428437034e071257cc1a30389043e087828500c610da041c0831395269e3b8862080f701ec4d34af7863a0c6c2a54af5852a1162494c3ff1431217e42f88b88f9b1f3432d48d58d9a145c494432f91aa132c3fa85fb065e15a2579c71d06430c843284af18ce208e432c4aef8d761e4c32d4317862e18f2576c8eb13fe151a575c54b0a9214844754ae982962b22473c07b11cd2336466863692d314dc554853507be12944b44ae38cda2a7e3d6879093fb195c3c4c7ad0f111eee42785370a6a0f7c252890a8b570ad44fe431795c623920e2c06300820c5c2d581c48a7f05143dd44a387f6116415082a70a7e151c47b84c5094514fe28f853f153d0c863378239064129e611c8a790d35271e291885f0fd117ce1288859138e26d2251c45708b20a9c2f984a295cf006c00e821695cb08e434f4ae38d321912570c2f706d1116e180845a8f9f14d425887ce95a7017c569478f828a1e3a56fc9bb04212b76150865e8a83141c2a0846295b714d425884a90a6e0f6c1794a7f94fe1a1a56cc3f7048e1522565c6670cbe282c3364aaf955e1ada4e1cacb13862b5e3c487ad0f712b5633587ad10e92b0e561868695a7018c21a4ad18136191a4a6c3fb12992b3e0d784250772034253fca7f0d112b360a18620959718e411e86528d8f0a042194297852e0a6436383ff07012b1e00d801f070d2b0e2268788957f14742834abb950e1a7a557c2370d3e2ab63258a958cd22a1e3d6862691eb0c6447a4a818d3629e433243ed87b60fb253cc7ad0c41270e4e187b98f72195a3dfc7bf0cad225e15088971021041e083843294ef2734472868c94e32a643fa854494b719fc3384a578f5a1812520c7710f1d278e09d82da93b327642a9419b8336189a1f6c3ed08960bca4ecc42100a90bbe352866f05de1942255c46d0955275620f854e93a721dc32849d189520bca44ac2471129273e35c844d0efd270e11e867e8cc714dc55485350caa198c33949c1896229e22e6c393023a0f942e6498b8276159a472c1f711ca262c11e869091cb239435f49bf8c7a08dc31d418d896206324b7c6b3047a1bf2441c23d046e194433786a503361e3a43bc3df07e62a1a436c0bb05e50b7617e82ce855f0b7415782f290d30e5455648438732111a416c33908611fe61cc87fc8fcb10641c847d58f7a1a423e7c53709520f7c4b447bd8d32196a3dac3df05e50c8e1f183228f6310dc1d984108e471eb42ff404980921c8a3d6c0490f691e6602487988f5701244e9479f809229c239ec0491529066e024819a8e5f)))) (q (q (ReplayFast.packedGroup 6 0x21d2191c75d0c950bb6179844f001106c623d850a80df01dc03780a682fb0bb41af81b1063614a40be42ed83620bb408386fa85db06c418d836f0e2e071437d832307260bb2191c1b10e0e0c8c38683ff04a2275a191c31b03621b64383836f0e2e282c38941b1831e26c4503818f04a20c6c0d883230d4a08dc34189ad0d090c8e1af832311fe27fc558864886470b04191854b12f2113436989770c4d1b4e29e86830c920fc429d87ef15d2283a191c32312f1152e33d8ab10da50c8e1918ab114fd0c8e38184bf0cce19244e083f10a7612a42a58aed05e506c60c783230635063e0d8831b04fe063a0d8c1b1137d2806245823493ff1eec31c49cd8f2619924dfc0530cc926c61cb88d194f623424c8c2370d0926060f6883092fb014c37a497995661c124bbc3ff021a28220c7c0530d0216ec0c7432387420c8a462c0f5077d08ae01b822b11890c6e18d8af2924f0ac41bd47f981321fe2451c7fb10950316062800886370c6c45182370ff61a92491c1f7109523464688a28914708f418d4887895e13fa18dc31b15fa1a323fcca2b10610c6e11c86a5140e0c6a3c4c35707050e061d983570701139653c86468947026418a8887042d11d62568252880f128c4e6432b847218ea00fc01f003a119217dc4750e3a014c08381c506de1c5a0e2c251038a020419541c584a21e2420386790cfa182c33a8523020e10a412e854911c60cac2728103038a15a451185f103e60d4417d44e5880e1e2412881070cea148c2a384bd11c6152412e88f70d0e0a14272883b0cf60fdc3fc88a28f13101c128832b01021e22203c25115ce101c128832b129e01fc4718923037e249a4a7c6930a46253a493c07515ee081c03f8139028e196429187e906ca07cc4024901815e2402491c251050a02843f48af70d26249a3f5c30b040d101e128832b00ea081c09c8af515ce1fac128832b00fe238c57b822103ee14a44bb8923048a16cc2bc80e1080e0254075497795ee0284493c2131376140c49381c48657243449c88e315ee041c21487eb0a520caa04ec0a70152115441d8109013925a60a3820692af21c400447eb89c20952154c9bf0c71036e06d892d0a06084a071c2a906e1038607180e10fd6084a203c46f080d25563438a590cf5101e57b840701ce084c10b850303de151c47b84bd14b50ede1a983b6914719e430586831146226a19cc97d0671148628b8520865f0c7419748ff8ed225a247ac01f11e9212e13f8a7684f70d7c13d45f3895a26c2158c30d056111be24e88a284ab041c214846f0c621b34376871904aa020412888e30655165e24984ec84ab11bc38c86ed0d9a18c412888e3109601fc12a809910621c8428189bb0812151c261857484ab18c436686ed04a2212c03f88e3020e10a412a80950142248c2ba85790b5e26ec2f682450442148c2f9850705f70d4c20542558c621b3437688e305f6212c03f82170426052c0f789bb04aa165c0df8152918726ec109484b91c6041c214832b8656040c4c8432b92aa212a17dc4bf11ee118c281850102a2053c1098805012a01fc49f89fe84ab0a14081871511c61bb43668631020e1c2417d85490a962bac12a8501097224fc15e8a59014a1b6c19582d285f71c2438a86ed0d9a10a41fb87f90db6230c2a384ed05f613ba461c631098615f42f180a5118511be23782510a2e24ac42c89810a8e12f426188e311fe126c4bc88b291ff24c4497897691c7042450045218a3e1484400484b8a8e152426185e29003140447f46a190021a823fec7890ce911d6029832088df19b43278239153e1a8a234c3cf12ad014e08385bb00a50b9e244845080a7041c029846f08d20b9c23b87430d1911be11e805308de041c3a4868704a2145c23b88e310961a0c1608099042e151c0a584b9141d11be02981070e9211dc471884b0d06219433d42e783ce09444184053940e014c55b871880a7281c13f8a77140e041c251868d04a20b9c38a84750a02014c36d83a508dd11d60838a630db60e940f3854907ee1ff423a4a6383ce1bb43668631054216ae4b6845485cf094428484bf0a96079c083842907ee2ac41738709140a16ac1094a5b8ba6165c0a941c582060712503c21b0e61253631b83e70a6e253429a43e787ce281a4a8c5350a6e2aa425283d705e52536254894b87ae297a258c6570a6a12c4254853707ae242a234c50908520b9c2348708905b046c36e431b86361ee2400cad50c9908ae11580ce8ff7296c32947ab852a11523c7c1810e6f1b0c069455b952625aa251c7b9047a0c6a1b7c5370a6a0f5c400436385721182185c147061506163c7866e820f041c13f835f031e1a1436486250cd2051c12881850e1e0dbc543869f0a461fa444282590a8e15240488127035600144a880110212178a0c2c107030a2b920e2c1090ae9067609b8198830b2ab4083c27f06be063c53181850c1619e433e8251021a041a0c2c185129607120c2c27f06be063c5318251021a006403a8af712720612083c18500f201fc08383c906c6156c3fd4107820e20b421b4185821a253414280ad0fe606141e4855b094615242018736830b20fc0834049819a0f7c02487ab030a0672560c52915fd298e1e58517021a006412881068e631cc4531484f95c6193a0e2c27f06be07123c4c65706371e2431c41c5831e) (ReplayFast.packedGroup 6 0x18e43e48aab05cd03f618d84510a6e1f041ef847508f6176c3a1824b04ee03f223ac31b08a2281c29b83df0f821eec34282770cf61a24086833113e51146441868b08a211d43374451863621dc337444191e6173a203c347101903c6078853287cf0dbc36d4341868202b21dfc5250a4e20021a6c00714a909d6013886a81e31f4c20c834d01e2153c0dc8274869b1f4c20c89750e76153c22284f5060e0d321ddc48905e50ede1a1841910850dbe1cc838c868300b401583208627015c01742b38832287c26b82750d8603dc53682b2861b1dc43c842f58a7e10642a78a4709a21142159c54f09a20bcc1f48966817300e405c8635048e09243b186a88173091c12a80b88497280c12540b98172091c12481b50d4d0aa606a855684ef2aa429a8487121509562a88537116a2aa429a848705e5094e1a9836a84972aa429a88a51215077602085a30af217b42b2856f015a245c0e2841102f22824000802e838b15e42f68917015a24e4208843514121d5c007836d0a02139a0dac9c90ce106ce4a286e083131894086801882ff0d040ee888682ab03744ad41078a52101a05cc0b9020e00e411c86a8820f08e408380b9048e1a7c3b28a30820f08e408380b9048e28ca083c2470fa5032e0e780ca81ff08c4071c55301ab0ef43ba40b9848e00e405c8b08819f01d406740b98172232c1fb8a30819f208430240b9848e00e458482470ece00e458480b90fce18143f387d30c4d03162a8822f026e06d2061c07f01c502e633487d30ccd027628d83c7076d019e32a864b0c9e193452386488073041c01c80670c7608e44a6865280cf041c3e0803904a62bc4033891f013a00e4578825500ce075c12987d712e625a204ec03900ce1a9c291824b0a8e12e42a4863315e20954083842904fe075c04e86c30d4e148c29e81ed110a1fa412c82771062052c04881bb02ea237c114409d80722bc412a8253028e290c0eb80670d4e148c12585490a8e18c408384290fae22fc4b583d901a201d4498888503560c32033c03915e209541298107047202740a381d700ce001c05c80c3018902e60a38a4303ae22fc17980b912d2031c0cf8197092605fc41d88610d2a0d24065c03100d1027601c823915e20954129810700ce001c0a281d7117e1d64103809d0196031654e86c2813b094c578814504aa290c0eb88bf05e6081c03a83b1000e145c11c84690d26041c21481c50a7a09fc069803704a209dc42c854707ee24c425c80c5013a023407f805502fe05540dd409d90b224c428b892b042620dc04e40678db200e608381c50072019c1b7864e80cf00e43e0810680730f9c31b83e704aa00e433880b7020e0d7c28b806700ea0eec06082a90f0e0d0c00381cf08f209444da854707ee12e4220854b056612c2033c2530f0e050c1034039820e10a403386ed0d9a18c43198039019e01d43eb852110e206241238549126203541f480d302021b0c05681a112350356319896b046a0f640d940cf905a033a01cc3e700ce18c436686ed020e10a40e2803900ea1f5c066852101aa0bd411882470a9224c449780c5061b25642f140c58a8e13240d584c7042e026406240d590e2156c56c83be807318cc08380d507d200e436e80d081ab18cc083803d023603441ec895712d5019e1f38067092622cc1e08a01096e0c4c069810702361e1c00386dc80cf0f9c12a8517020e0c3406a807505521e1c00388710312091c2a384b90a96019c06983d907d22a2a06ac0d507b20fa454588710f0d0c361f3825504a6041c3f58075019603343c388710462091c42c83f7077e0cf41868441055211e4258c3990cce12c4014885485532b74154865e89630e6416f8667056a1fe21dfc3bf05e506264388007152608cc179818907d21cda1f3c3e704a611d61af87d887cf09541f384a7095e19fc436849311660f0428b892b0f5a041c0e284750bc2091c42c85471622034c06a810100ea0a140568931034e016c3994475952608cc2fb81950f1d0f9e12a82530cfe0f9c05d80b70616290c0eb81990ea2061c2fb887287cf145c3d681070f66151c25c830b0e72075c2a585fd07a70a84154c83b0a5e0dc2129c107038a09fc129884b05521efc1f58475046e1e943514253820e10a40e2835f138614a42588081161624341f386e70c9e19b429083eb04a6259405d87b307a5094e129864e87cf0f9c3e0863687cf12b40eb853907ce0f0444444b18962041a1e9c3b106be2c2c04088ef101e2a9449f82ab07a628742f2447588ea1a220d9c1b30e6d1b6611c877c8da7151c2a481ab0bc5152e1a1847909f111d631c84750cad063e0c789228a170f1c4c243e787ce2c4c29c825312950dbe29a8aa90a6e12944a54325846e213c35142fb88f213f20c7c23d0ff5031649585d3126a29c2029c053018a063c17d8325150619ba190c211042605440a7880485f714dc062418f80a60bec37d40c580a6031438e417d88be085a062c32100a705f4029839d031e0dbc51482bf056a1f0c53d87270a1608dc35280c50c9e1ac433640c58a5229ec50280c50c99142e3438a050d110dbe0be8053073a29ec393827f06de08f432988e50d621ee21b7c17d00a60e7453d87270d1a18e432b86b1119d014e029817d074606c2029c0530de609441b7897d089b0ffc4eb436f82fa11ec3d341338266)) (q (ReplayFast.packedGroup 6 0x19c3918067007219ca033c067011e18dc04e8793129a241405c80390c7618fc30186430c9e051c325408f80ce027413f80c5011e04340c480f10205023e03380c50072027405c827f01620a144718019037e0624078808f046e19f433c8685026e07b412c8213042201fc2ba80c1100903c61f580f0831302e40bb823713021a0a0bbc67515621a72081c9910d3d0316033809d01721f040bb810302120434141869f160a1b24370862503da19a44e082130422028404880c507820f7c1b5837105e60d4c23e846f05561db40a6873482ef02c404e80670f8206cc0bb894101720a1400c88e3007225a403a8939026e06220d9c09d00ce1f0405880b90a521a7c36486e10c4a07b4108828511c6068c4c3827282ef02e401c86690c0e19743308659028f07b412c8211050a238c0d181370aea288c060c127124a0d9429381f280cf00e404e80b90182051c0818109021a0a0c482863f0c06190c0e086390366020455888ad03ce05440bb80668383180c31f89510a6a193c24982ed00ea227a0a3c221013a051c0e081c5011f02e414281bf11c6023a0e0c0c1129a02720d9c63f0c8618e445c81e7010222b43d080830d8d06260e081bf007206240d980a7012a02640ee41c5813a03040cdc6370f26193a0a3c0c106be1f6431b40c1818204340a38a9482ef25b417641478f820272062c6250d921f8417640c1818a02e414280b111c606fc06040fd801a00ba060c221013a1f04047c01901720d7c0d9808f010222e442288ad0f422c2c04a8091024e003439f408f836602e400c85290cf21a1412285b10b6615e404a808f0426030440a40c5813a1f040fb82210a5202e406287930f5a09142d9896900ea17bc0cd87910bc2238c1428815037e02542bc40c5816202743e081f7044214a405c8285017206fc0e086690c0e197433082450b6216cc2bc8095042620540f880c183de267a058c09d0a6e0f7c1258534813b030404e832b0ca50276060827f0c32194c31b86390172051c04e8905018a192a04ec6370c72051c39c809d020202e405882830212040c21486030c7e02e424d82ec816318e431b86030c7e193c0eb80b1042602a428281f106d60db4297800f043d02c632780990c920edc320889905e9027631c8637028e088439c80b9050a10a432186030c7e00e405680a70fe6023404a80910132192420c80fd037e15e42f68587081e02c404e849f02ee00ac1b7864082ef190c41d875681fb190c301806714961cca060c0c115e2212c05c803901fa1bb436686310d4e07b4115870f021a0964418821104260a1404882290d4e07b410881a30c621bb412c85750e1e1b34399813711b2288a09bc32d03da08440d182590082166c2b285751062245c0e2876d02ee120c09b4229821a02e41428039021e1fcc56983c9078602b4208807f0bd617a42af85830ba604b40598525045108ae060884b15e203f435381ed017220c41098709011a106411580a3066e1a9c0f68213011a0aca19bc41907cd0ace150899905a108ae0608af1109609fc07e80b9050a08ac35381ed0422068c4188709085218c431986cd0dda1f5c09282b30e32238c139c2590082166c2b2857503da084c04882111446054c09b83bf0976141c1a988ec845703044258af101fa1a9c0f680b910621f4c38441378b9208444188a2302a60d041b140fd847202e40a380fd0d3e0434062c2850e72031207ec239045603f405c827f04e604040818109050604da176c4f1107611544a382ec826f238421481470a120d7c1038075066e1a8c24d8a5309e20f041e783270892103434e83ab01320b1c09b440d873228fa139c22b028e09ca19bca431342153c544875909ae1d12139c23901720a1447086970d2609fc103877d00ea001c09280a7015a023404c87f30d3a0acc35181bf100a00ac1b78694845708e44708552843f07bc00284568183030411e80fd0a1208ac387810d010207dc05c827f043e22b43d0814b027227ea115c0c1047a09fc322808106be0cdc319827304e207dc3d08139011608aa19bc0c104fe1872184c3e907b217da115c0550d86075411542ed8bae0aac19b82111376176209bc5d7042d03161e5843706e2294c056800f09d20b32060cad7018a03043d68147040e002431385df0fae008c08683cb019e031e41a8a2e81831fac334810d05ce02e401c80750f0e06240d98285102a02b448b81bd00b6025401482ed0a0a084409b81a3045e08d42b486eb018e03042f88069064e10d404c841085db19a44208670819307c400240c5818a0fa41ec82f305da051c10380c915090bb606282ed07820b9c333882100ea1ca2176c3d907d20bcc20c848d0a9d031621480b900720c2406287ad028e295c10385dd00ea178404c8753106202a44988795125e07c40f7800f161e1032062c0fd0a120d7c06282e704e21b0c37582ed07560d1422283f70ea6199a176c6eb04e21b0c2218449082a0cfc176430988321f4c13983090f5a177c3d443098fa609c420c854f06120b9c36186eb088a0cfc24682f285cf001c3c3424b92ca1ffc252866c81fb0c6c05c84510a6e0f0407e85bb049618dc32589050f26193c55886490bb6206c320424b8a6a14dc55480b907be092c2ed89d104ef2ac4333424b8a6e0f7c04083c10a6a274456e837081fb0c6c22880fd0a6a) (q (ReplayFast.packedGroup 6 0x172c23682bd101218b2035c00b0c46001c309804d0096010c03581a504c2095c0d685ff10c2107c3c3889d0f4204e40c385f703a6290c40585970c5901ae123804d0096010c03c8635035e096c1188860806b001c3138601021a041408581010016188c00c85090096009c30a861b002e008c1098215035215e402085b30b3601ac30b83af00e6183406f80a50f422bec03c86350fd20e441fb8acf035e10941b983b101a600d41218a73098a1db419483cd053e128418140798c36005c03c40df800e189c109821500d6142400581a900320ebc039860d0c46180408681050216040402580270c36005c01180a900ea0e4456780798a7a1da4132823b0c6501ce00386270c020434309800706be2a34102406b8c36001c313810b002e04140d485790b66091c300810d0c260404005862300320b1c1ca862100d601cc120861b002e15cc2b58081015203f43d04073800e010c11087e90bfe154c148828f06de086404581d3062101ae0868613004a0084003806b047618343c6878680d70f2c55181050c36042c00b81a90af216cc2b2810d0c2a08fc03388aa8017001c00c86270a12186c00b837d01320eb41d4835f00e6002c03a80df014e1804085810d151a18343b481e7156218cc10a823b0381002e00386270a1200641be83ad00e60ea404c800b070601ac05580070c0204343098079156218340c6c219104d01ae00386270132142400c837d075a0ea4005838307f2100439280730bfe0d7c30a8017031a20c455882170a0607bc0f8821f0f4607ac2b0810b0b0201aa10fc2c7004e00940d581510c520aec23985c70b92119c2df84d30c5a0b1c30a861b092a1e8c22a84eb05ee0ab20c6c0070c4e0264284801906fa0eb41d4800b07060fdc03988cb0bfd002e003862700e61414418800b00f30fdc12380070aa617fa005c5051062026410a81a906ae0d64003862700e617fc163837d070e01e40a78189001607ac3d180a902ab004400984588017185400b81551476002c49b41898216230205ec457002a115203cc1a9048e0b1c00c86150c3618a415d85cb0b92167403c84d30c5a054c093849508ad01e6025855710de108c16b818880e702641ff821f0706141428082151366117c25c862908e621ba00cc019094a01cc03c8075000e2084546860080e701d400386270c36005c30681e70f4202f429e8a7b0c46026406f8ab1042a02a405381a9024e0164006810d04ca07ac112835900e502f625280070c4e18d419780788033006403cca7b0c45006625280070c4e013402580430c2a186c00b809900f21e04273810d049e1d7c05380ab086610dc00583f900ba006410b88c3050a068c2ba4019809a012c02182470492093443080190c6627e40c680bc80fb01f44e544e78c26001c31384a5040a183419785ff06fa010c026804b00f21e04558824709ce108c2a944e7809a012c021800713f218cc11d886115261802197cab10132079c10a81a90c2a005c1ff821f04c61d7c2188383021614041ab89b308be0cbc47a82c90fe1081610c820480f3001c2528627000e1d4c1ff85ff1042020401c807900fe232430a801703de07b42af85b1047d1296003862714f6188c273807507820de431083cb094902f602580bc89cf0f04026804b0086001c04c80df096e02a405386010f02016421583830e4214141ac821503520de4546860d0f42003409381ea896f1d4c04c88168963025408280a6894b14dc319418d809a001c3ae822f15262a440c685f6893f009c01188310c460e4c2e6838b134618d2207c1e105210f4e04083d282f3151c0d2809f090a16840bc41f990720dc412988e7027a07e21dbc3610a0d04ce0998687081e0eda0c9c49b10a6064a246c7a113c6257223ac24300ce16c206ec0670b9d036e50480dd01b50766149828f03b21b3a206c6e513b10f6e29b83bf955214d41ed83ba826704cc326840d077e19aa237c51b078a14c2228c5230edd08b626585fb07f6100c19787f5079a10dc0858568824308b410d4047808e013c090440f8a6e14d4554864d07be0bcc254866a8267086409940df812a029c0aa80df0e41080e155855e826704cc101440d8d7200e43aa86f687cf1bbc02a8037142226a21dfc14510e90ede38a823b0d41035606a838c83e707cc06940c988ae115400a80c9064109ce15b827286df0ef44124317862e19da1b2c6130c1a08f431943418c72223432943378566196a18dc25b138d0bd60f6825b10610bb61fb8a38859700b451b42b389521aba151c07f05450a0e3de863c84971aec12587490ced09ce04c87f908c222541c3424b95de239430c869915de1912122c51d0d2108ae28c8a8e84530d1c27e421f87fe0e1a10dc08701ad07ce37881811541077611d8670838b0ba417884b4838306a413241b385fa0b52035c0a70156002c042806d00d6141a00cc10d086603a44a080190af217b42b2857f0ade10dc01c8411047a026405380ab001602141ac8725059600ba0c4c3b906f5051e07388b8826f0bf422a4103863a2a5c26640f186161d52047c08f06362b6c01c80c58f9e191a060c3970bb6234205cc8351411023e31b8039011e1da4332408f8cde1ee401c808e816312e4414408f8436080c4138acc80cf04f452440398072019c04786a904720276331871e811f019c01c86550072) (ReplayFast.packedGroup 6 0x18ba01ec03d0c5909d622e89088267128c099424f960e04ca124c3ed026508964018132843f12ac09942098fbe04ca100ca59026507ae22e89e88383283c09941af8a1a04ca0c3c893026505f63b5813282e70c14099415982b204ca0abc157026505c615f813282df1354099415b89b604ca0aac4cf026505262368132824711c4099412188e604ca088c46b026503f622e815a81c7119c09940df89a604ca068c44b0265033e22e82c4818f117416140af800e01e200cc007003201e63bf80258016023a00cc00b0c5e006430b847b00430094010800b0c5e08740b881d302de001c3a181488033005c174804b0032108c311800b0c5e087401e82eb009a02bc03c84dd0a9d02be316800b0c5e013401380250c6a123c5058a0f0c51006600b803d015e006430b40af801618bc0218027004211ec1ce82e080f3002c286862e8033002c317821d000e1dcc31082a1004a008422c81390f061e1a00bc00b0c5e006400b863500a6184c10e88328033002c003862300f20064005862f074208742874079801618bc003862100f20e9430b80af0c1a02e60408812815f185c005862f155602ba03cc0070c42002c31780790c26299428a861708e202be432813280f3001c03c407f84d6154203cc0390c4100f600580070032002c3178477004a008410e87788033023c3bf4017801609d4317400b8016006400b803d04fe1f041b24017800e180400c860d03ce002c3098043009a012c00b87810f8218cc003849f023a1e1c123807383a60a4200bc019002e0d7c045406b878e094a00bc0190c1a02043d081390016184c08e806b0442001c039887d01a2035c3c380af017600ec47485f7030e005c0e98198802f11f430a861b002e124c52983cf078e0372039c613023a18cc1f580d1015e23a4063406b800e180400c860d0016001c3be823b0f8218ca00cc019000e18040038a8d12d20b9a01ec0070c0100d613580e30f2d006601c8613003201d41024019800e002c00c8623004e008c01a87e50bfd00d630980070c02002c00c84290c2a186c29080350f82091c31988591326002c311802700460fdc1c583990c2e10a430d86150a42151c00b893b0bd217b42f8858d007a04442bc80ad035600ac56f403d8016188c013802307ee0e2c1cc8617005a02b40308906806b002c0038601023a08641474019800e006401c877e80330d441be835f001614240038601023a02643a9838507ee00643e08633088611141d582d9058e00d43a983b307ee185c4b0862d01320d4400383cf007a17fc2228327093613ac25c886f0aaa04cc123817c807b18b40268027004a185430d853d0a2e00f418a806b0c520aec23385c7091e11f42e9406b88c60824283403d8c2a186c25e84bf088100d60058019000e18043a983f7023a185c1be80cf01ae26ac40c829b0c2e002c021802700420b7c19d81730079006600580070c020f04184881907d618cc00c862d06fa033c24d820108ad006614d8019054211e430b4019804e009401a861710ca00643144035804e00841a182de8033133c233400b800e189c026804b0086009c011800b0c4600d428281e703da183443080b90bfe006403c87810722107c300875500e6227407e8491020201ac2fb40738096010c026803503ce183400386270a0a006403c87810efe0434039407986d6210403c4019806a001c00586230032037c1ca86210c2a005c0f881ef00fe157c2d8803903ce07b411f40df806a079c0f881ef0032142430a8017075e0d7c0aa8561157102e60258043009a00d40f3860d03e207bc28285030016188c00380190c4e02e454c854904c6082c0c481eb01be01fc00987810c0226743aa40df809a012c02180a90056003c30b836d072a1e0205cc00b0171031e30a801708e901e63e38632806b001c31380790c4200d40058623004e008c06f80c70c65037e0038627006a002c3e3843301730fdc1a640798016188c00c83950c2e00d4003862701be01e405c862d095a182203cc00b0c46001c3138027004601e429d40df81be00d409080070c4e183431986010016188c00c83950c2e0134025804306ca08ec4308787024606bc0e080b90c5a12bc10f85f68173009c01180b88383185c31180070c4e009c01184a7017218b20d7c0070c4e002c3118019072a185c0258043009a218409181c10a5e087c0d78617037a076c431862c843f012c021804d10c21d841fb841f0dbe2a4a0e0c1230866206c1fb862d0ec2076c0d7c80b0332061c2fb412387820f741f7881b0bee18b4253818703b6066206fc035000e002c31181210c4e009c01180790c1a04e43d0807506f60a6c4ce40738096010c091800b0c4600641ca80070c4e037c0398600824300d407e80070eaa180207ec0fd000e04e430080870b7903f600386270016188c06fc027004601e61e08835086501ce0438927043501ae04383ef024100d601a860d000e189c0868613004200943c68608806b001c01a80a10c4e0434309810b02020064284802500421e8409c806b0c420ebc03980df0c2a186c239813301060c82039c24700f20a42035c00b0c46009c01183910016188c00c83950c2e001c01a80a10f4204e405180910c4e18040868613020a042c012802100d601cc06fc16d00f3074c3044073915a049c30a861b002e272c19085670c52))))) (q (q (q (ReplayFast.packedGroup 6 0x54c0938161141206cc052824082c305842654471889a0ffc04c820b07060e1c10a850108be26ca105c50504160e0a1bfc21506fe1502120c7a1048111b6030843083670cc450c81b311d5055e0538157015111ae1e783c704b620c412c8859013e24ec25e83eb0bd9016602c826488cf08ec2c9445d80460a420bec16f02f9112e22589690ce5112e225882b0dfd10f6043843c889700e436082191225112629181ed11a6157c4c48585076a02ca223c0c512210d261fb8327071d09a60898269052103be14980fb01de0d241c8444580ae0c82062c0c50cc90a3e10c828d051e045c0ef43a58a6e14d455484b505e20e92221c1d71019031606284e5142e1aca062c0c50df900f601e84fa8883045c08f8020887f0cf402343d5939a1bf21dec11d05210e7e23c83d482db0c242a94031806205b21c4c96f018a19920ecc1d9051a047c01142af877a0e7a0b8c17107120444157443d85d60de221dc11f03ca0a4221cc2ad080317041ec402f937200ba1c2c2b7066228341c2838700560d64200855f07ad055e02c83f481bb055c06e422d82ae08b2214c157091903260ab80c8884b055c24a442382ae179a210c1570e690c860ab8320883b055c290441b82ae1cca20cc15712d9105e0ab85a6882b055c528441382ae29d2206c15714f90fe60ab8a6084cb055c13243f582ae162a1f7c15712b90fb60ab876c87a3055c1e842e582ae0b921f5c1570ac50fa60ab85d287cf055c2ea43e582ae15a21f1c1570af10f860ab85748083055c02043dd82ae15ca1ecc1570b9d0f5e0ab8564841b055c40241f582ae1d5a0cec0810df505161068464809300e413a877f028a0124249819d09360f5c35f419d8efe05143c5819c809300e413a877f00921afc3d686910a3a0494355861103ee115c22a81f5002a0012024c03904ea1dfc0a280490a6d0f5e024853a84eb00e432d41cd82ae17ac2f485c912e2174a012c2190a6a0a3414781e1039a009413a8554855f0cbc076837302e2034415743af947a0eba1eac32f09fd055e0ab8224875f14dc1d6caa906d60bca142c2850a6d0ea61c7838b01e6047c010802702de13f2003c27f000d0afe13f82be8197012c36f407984d601e2022c04501950d061108340874f10a41d743a588520fd21d0c42907590d2e214834a873f10a4212439b8852108a023c447008d0e6622280468727110c023438f887e011a1c5c449008d047e08f8046822b04540234117822e011a1b9c413008d0dc61ec804686d70f5c023436587aa011a1a6c43d008d0d2621d8046868b0e4c02343438732011a19fc33f008d0cf61a4804686770d14023432f8686011a191c439008d0c7620d8046863310740234313882e011a188c415008d0c2620c8046860b0cf4023430387c2011a17bc3e9008d0bae1f280468237046c02342e787d6011a142c3e3008d09361cd804683f30e84023411d823a011a076c39f008d010e021872b01d907561d28046838f126c275415786320c7423041418c1e14a445440ff83aa071c01040478cd207e433480ff0d6e011c342821911ad011e11d804681ff19a40a080390dea192c3aa8685008e2a5445840798e5601e407f41438286055c0a4816a83e707b455f407981da010a02ac05500f2064405b81f28113122429a40478cd2011c34289af0cd20a14126870f008e1a1431387af00920222142c5370e1d09361ed870e837f06fc1268284858b05240714249872a05ca023c669008e1c3c12482e68587098426188571159093e44287e902a6024449e424989520c8a0fccabb0c9505e6124853a828305043134047955e1bd438780470102078431286c90dc21e8409c86690f4a12b41e0819903f20dc441f81750542114c44886d4808f1bd4387870b02f2011c123826f009609b4135805703be079c04086250d921b84334864b0b561e8404182a102720c8436a82c3024200c412741798e22189436486e10f8e020441f88e70f42079c4b6813b03f2019c25e81791229011e04082eb01021e8409c85510aa6108420f81df058a0a4426c804705e6208c33442c583ce020431286c90dc20a44080896d0f42020c42280a7107604ec04c80910e020b6c162856d06250bae4f5870085d302044ed42e7813614da170c21d035d0b7e13f878b03a10b6611d868885af1f9c004428b804600843e5828a800f001c4cb41d9800e0762162c00708190b0e00383e683e7001c0f942bf800e1cb2065c00701950aee00386b0844b001c11241df800e1e620e8c0070f3d073e003873c8397001c39741c9800e077a076c0070de102be00381ce80f3001c3774055800e0722028c00701d9013600386ea8097001c3724043800e1b8a01ec0070395009e00381d0804b001c26f4023800e1b3a010c00700a9006624d86f8802f100c49684328013001c004400b89ae09b42aa4007800e002c012877f043a143c0058007002e189c01e802108f617f41988027003212fc02184ea80330084005800708f617f401385ff0032008c13986048033001c01e80190087124c24d85350fad006600385ff0032002c010847b002e189c2fe805100790066003800b004211ec2fe8043009a012c3c08017074e006425c89d50bee20ec003803d09361f5c5418786804300840574027800e002c091802100f1008e005802700460e5c1c7400b8016) (ReplayFast.packedGroup 6 0x199415881e700fa04c428b8275045614c400b849b094219b445d820f086210cc54c885914e60f941f080a50bf60b6c09a8215029e212213ac3c50a5e09d2158c1e7000601dc5628091096208ec11e80a711720b2c0d483e5008209942cd851702a6141c1ad828f079a10ac1f684c514e50a3e115853109420f9a052c1e700fa00b4052842884eb145c2838457131615ea09ac1e700fa0d7c32e8607012209d4050828f0abe1584106813502de19cc54c83fb08290a3e0f3813b08ae05bc24c852b0a5e19cc45d843284eb02440f3807d0cba181c3d080ad02de04ec033842d0ce6083409a8a9883a3086439840cb83a2032a139cafb037b16641eb40cb8a6e19c432b82730cda126c30386450f7218dc065866701322ac442482470352061c33983bd037a23ea0c3c0990936098c42981568197195c29b86710c6e1914139866d093608ec1a28187151604741c9838b07ee0c9c19f84f1019606f41de42738cae14dc322827300be199a139c187068a2a2c18282b10715090608687f7041a029a0e7c1ab0fe223e416a82cf005a117c2be41bb910a06ac3f4809103da01f412c87a1024e1124262824e830f0d141b988c50719017e338815d03ee05bc53586450c6e017c339416f8c6e14a413940ef82de06ea005c0ef0cae020400541358a32146c1ec40ef84ea08643a5800b81de157413a8135039e19cc28b81f704fe002c33680ef0cba181c12088b3047e16c45128187076d09060f6846b1165073e10c828f0096277c31b417789da090427541358cae03bc529852d03ce0a72005c275001619cc07782b103c214a445983c105220a4c123821910b229ac1fb8659026a0e62005c1cf0cce0d4413a81770882002c1fb885082ef073c333835f02ba142441083c10fa205da0e7c275061214a4005844100f2073c32c821914d5009e013888084e708ec32280430cb1080e0f885b8830f14140f781f104060db2077c49900d609d401c8493093619b43c580ef073e197c1e98657043218dc08e829281df0bfc32e849b01de145c17285b507d200e43038a9b10820f2c155845306aa0b343d08421021608fc1fc814d110903be33980ef093619b2077c2ff0cba0f6413a849303c203bc0a4818681df09d40f0831508f2197c56e80c707a609cc54d86570cce0864077431584ea07842c785c909ee13fc25c832708c611840a7831505420f4c42e82d5001a04fa18ac65f05720cbc25b882085ff0f3c17f42b1823a18da120c063082d086e1a2837483a303c431b41cb8cca0726078865682bb19bc0ae866d011e1d3432d415d811e196c337821d0392197c047865b0cde11ec28983a3073a199433386370436072c4ef804b02ba19ca0e4c08f0cb6138412086710cde0b1c10e89b70cca1dcc1708acb0ce607240e88636852f126c4314241848209d4134c2690cc909061208657116e1e1a120c66f0436079c31b821d05c2072c4ef804b0ce6090433385110e82197c33683310eb61f8a120c66f043a072c123883084370904337821b03f219940ea865f049a2194333421b8cde143c337821d043509a63b48636848319bc170821b811e196a038c07101320d7210bc219148101161a3804484170cec010418d85ce14da0b9c34302e505de1cc8393065e0eaa09ac33d0045045e076832f0715017e29e837d0262017c08e81170e9e196208bc53d06fa04c402f811d01320bac1238117010e086c3fc8315042e0ad422f837b02660444158411786fa05da02fc2eb023a0784207826900460cf41cc842701762af4004405d826202643f4863b031a18e44e288b9109218f4123814b00be02ac014805d03c2103c21d828d022e008431b8181037604d42798165033104d61a7860080bb026402f80ab031a18e44e288b904c6180c130820b10921fa4327813500b6017401684ef0c8212e42a184bf0242038a09ac3dd0b5a115c24d824280bf04c404c818d0c72271431e88b904c6180c13081571092091c3f4863f020202941fa805f00c2103c32784f109de12e42a184bf08fe0e0c07183570242190416a829f093604d41f3420b831a18e409886030132271445c826304c207ec0ab418d8132063412887f9062a085c22f8224831b18dc50b863c831322dc30040558c9e19b402a86a282c32a043234131831a079c40381b311aa1134130826307fe04c453980990312082c4248383070e0104120835708be166c2fc83cd02a623ac0938160826306340f3880703661134130826307fe0df428480990ea606244248383070e1bf402085010b3617e44d9820b08be0b1c1d0813106f201d457d87a082630f04098892908fa132a0c6c3ff0ea60ffc226825103660ca414b818d14e6082e1ff80990312082c1c3418d8d7e194c0c686fc84170ffc105826104c623d422f837e852f11b4466846d104e06cc1ff82970ea61bf214bc3ff158e0df414b8471089a096c12083cb150111b610c844d08e20b1c0d9825106fa142430886ab0d7e11b431e447187fe26cc280885088db09041e083cb018a021c1d083788653113431c825b13fa19d2120c44d04c2098c1ff88b3041e10c423f832901321e241f6420f88da10ca071c14b041e27d4071421588fe132a0d9c3ff01320e1c226820b042a11c41c18501136609841318ac7031201042fc859b07de16bc47a835706fa0a5c294825b04a2)) (q (ReplayFast.packedGroup 6 0x37458683fb01ca06b40bf820f00820b6c2fc8065029e132a06ec3d903d2005c1f4817f01ba22ac45d41eb83d62232194c44b08ce1a3a0aac1550ef5039e0738410864b0d141b289bc863b062432940fb818e03ea17fc6a504760bfa18ac38901890c36270874d01b2092a17fca07024101b60368576845f042c1f74049809218f2005c22f001500f601e800a83b3076400542e78886002a07fc0ff0015001e003800a843f087c005407380e6002a172cb1300150b7e2f9800a85b31f9c00542d7909a002a028c05100150b5642d800a806f00dc0054195832a002a0c8c19100150b46254800a8307060c00542bb8e8e002a01dc03b001506660cc800a833f067c00542b3894e002a134c4af0015075e0eb800a837714fc00541b3848e1114011418d8c9e0aec1688719031a0b5c159871b05a21c64365862b04be027c22881b303f606ea0d9c1b30e0a2214365862b0f4201d404086f907e21edc1bd82690dad0ace15982d50df200e416f86ba85770aec34442d585aa0b5e57186a285ab1da438c82bb05b10b36040879d0796211400682cc85a3074c45742bb861a0ace15982d10e32086434482bb0df2079c29b86cb0c560f0417383f307be0bfc4b142d195c61a8c159821905b101be04085010a3e0db449f801500dd0afe20e86d285772b8c3b486a305660864344823b0e310ace35d83250d1200e407886f885630afc00541818302002a157c1ab035a22b20a3c0e9028d065e0cb800a853f147c2e8402787ee0c740138548820702641138437019617ac2f483cd079601c408142978ca611bc1e6899a84ef0cc4065424d81321922117c5350a6e0dac15940c5818a1a02113c7b10869082e1a280fa83f312b400541eb85ae002a044c0890759077600585350a6e12a41d641db854e219c23441a789e2069c27541d38576002a0e7c3c509c611ba0e5c3cd12fd016e19883e907da171c15e82d300b60a5a0e4c345114105fe54c820f07c10486090821d0a1e05fc126868303aa19ec0fc868110ca0b84090417f82fe19ec3ee812082ff048417081c90d020e5c341817f0d1219e430582b7108e20bc04c814f02a20e120e4c17f0d1226dc41d875b0d1907160ed800a83131e4c005417f8a121d34047867681a30344485416f8a2e14c4275854507820d22094c129027d048633b80d98a12023a05cc17f0015012e1078a99067100c6018804b0ca20874466404b8062194410e84e10c72048432982e102de062432a850f009602e43b985350a6e2aa41d284a903d6297a05cc651043a0b84287804b0662138432489e50c8e14d429b8adb038a2b4424380d88097012c1268647017219220c4c5230311062e0058adb0c8d062617084bf043a002c42682470a8d05be10e87db0c81048611d8638809707e42874031806206241a0403182ba05bc32a81ed0c7e180c03e800b03a62b6c32388f10272062c02181010c820a44123804b0422015c0a58321024200c20c5c8f102760204301863f083201f40c58845014e024416d856d1459062e31f86030086191c14287c7103505be0b7805d0c92096c0f6863f0c0623f404f84b90422052c100864100b2191c021883b0c72124c10c853903160d3418d418b8526061e0e9800a82df0174324825b0a4607b431f860311ee03843f4821108a2027c048814b097212f41008641039e0a8414f88ba82bb062431c4061805a0b4c03080aa812f0adc374838706ae025c1f6410389020fa2065c0cb086d03961fd89f681970ecc21a40b587860da2052c1ad0ae1017e00f846508c206ac3cd84cd020617d41fe83e880b30d1418d404f83560832021c4191075002e16886710016072c027865f00860294336816f0ce5010e027865f00160cc433881cb03ba0394303849b0086218c2758853034e12c4056802d082d002e31b86710016199417581cb03ba1964072865b0196062c123826b0ce6145c0e581e70016199413b883110be199a027c04f03ee0abc33281c90c6d013e168867102ba013c05a866702620abc33280e50c0e195c535805f0cda2ac404c88490352126c42984b1014e0164054404f85a219c415882d10ce2089c0278673055e199405a866701ca181c02f866d156209840c3404f855e199407682d10ce20b5432c80e50cb609ac105804f0c6e077c1de4227855e1994175863681b3153c2a8826f073502d6117839505c901be21083e711d21624113806f01b202d217fc47d01060204478813b04a62a8c57c8420845f08bc172c665055f0b4415742d584760ac6158863685a30b4431b422f8c6e1da431b81c903ee29ac32c822f0c6e039432d81c903ee29ac32c8671048e09ac33985170c6e217c0e4422f952621a4545818b845e062c3c340e1820a098c07042d18a6e0f7c1f98089151509a614d81ce841711041c9838b0632082a075c4e10f1611e427b40e581d619c400586650c6e03c43dc406583ce212445680e507c20f5c2cf82db00ce0192075c03904d1038604a80e1080603aa009c2ad0026003c0564277868a09da158c65700161994076843c855f002c33840f981f20aba021c10d0cb618dc082810b0c0e19640e580a50ce6010c336849b0662218c10ac4eb034e105a0e5c6370016072a09ac1310f3609841fd854707b206ac26485c9158a084415e81ef0abe104c01582d0814b181c32e815d0016) (q (ReplayFast.packedGroup 6 0x4460888228846b1aec1d786be84630d1407f838c843700dc004420987ee023410441918012064411941d581360de20e1c48b033d06c624d81cb08de08ec275833509da036423181c3029e16a42cf8a1b07d103a6503867701d20372071c09907fe038c1c184b914b9038e04c83ff089a038c42440e981d206c44f883148017002c35f41b1940e19dc0d886ad049626dc17486be8363281c33b824b03aa1afc24d81b1079621e20eac47b140e19dc46e89ed0d6906c60ea81b0807700ec0cf4125824a03a208ac1150041083e25c809c8237046c0f58398815f02bc17d403d856600f20ffc1a503b5034e0d280208013034c0044115822a002208dc11b001107f617b800883d70dc400441138226002201bc03700110336066800882330464004403b8076002205dc0bb001102de05b800883d314f413e41e58a7a109a04ec54f0139078e2a9809c83b7154404e41d98aaa02720e9c31901390736138809c838309bc04e41bf84da02720d9c41f0139056e0ad809c835b09ac04e41a589ae02720d1c4d10139037e06f809c8337153404e4097958e025a0bfc01702fd055e4868156831f2b9c461418b879e076a05ac295087100be1a980b4801f003c0174055838a01520c2c1e1073d060e0f184068303281c0c24179875e06320b6c311013900760c78009046e00d400e8a450a6d0076168875d01f1006e00d801d1091041e08388a281f300e407c415982b202720aec5390d1905660c087c481f30024540827f044203e207fc3090139009e28b833d023e10ec01382470732151c1e084b91166124c07f40d781ae00220a6c34306e6011a092c3df001104761d786da821b0604220807281ff0cf40f284fa81f3111c35940f782421a2a07ac30d031903c60f6840b0bd2160c1f480b309062622074c3370a69036e0a380da81cf1ed400440e58faa0022052c0a501d205da06ec8e503a6186206aca2103e9032625881e703fa01f4021841902760364064820d03ea02a2064c10b14422112058c10b144202b204ec3290139026e1758008810f04e4032c755001101760438008809b0474004403583a60022018c0f10011009638489810d4d002604d800903ce01f2004c04d0c9e0024018863b00ca19440128647006a091c13580b10caa0174324834510be145c1428652806b00d406440b180ca1944026864f001200c431d827f004a191c31f8603048e09ac011865500ae0174070829f161a079c0d988ad1172192404680910492190419880b1093a0fb40a6842081930024026864f00620322060c4bd00b500d607a80c1009a193c00480310c76019432880250c8e00d432a805d0c920d1406a4035806a0022060c04d0c9e030432a82550ca6126c06c80dd10a612c206ec04d0c9e002412a8653093609fc301817709720aa206cc2af09da068c0d288ac818303d4026864f00120194328827f004a191c301853d00ba038407c864907220e3415a8395140a190419888470162124c24d81790ca502c6161841709e101e6220840e809b030431c804d03d60c72026c0650ca201e432a831d016218ec00480250c8e008c02683f700ba192406c8345023e10fa06cc0b10c760024011805700f2195418e804d028e180c28b82470a8e0abc1eb83e51172079c29480250c7e2c34147852f052e01c452740c9846218ea058c31d0476026a03cc0c10c7201e405840c183ee026a058c63b04760c7204dc15d001101e603c8008809b0024123826b10b21952004c0c10ca6013424d864f0926036431e82390c76075c0dd8008809b036431e80c10ca607dc112863f0c0608e431d8009024a026c32a82d9048e013402b80c88137009432380650ca2030432984550536026c28b85310782086c02e86488137009432380dd0ca60024227809b0a76039431e8009024a01d406e86530c7e124c0fc80bd0162193a072c7eb01b1037606c87eb0c7a0cac06c8009030604940868075015a23340ff81f7044a18fc30182d9046a091c07b87f301fe0324249819881b318f431c823d0182194a061c38107a20be416e40c1804a062a058c10d037e0902028c2cd02020142027c8b9012a22b4093829f057e2c3403789490a8e0f24061804e804b089401280390c79023e0eb839e80ff08fc2db83e680d7115c22a8203017a0d843e68004804b05740328651004a194c158810100d6145c03f844107960b34219881b117a0cb45028497132901fe012865300fe18ec13381ea80d7019432880250ca60ac40408101014e01fc31d863f0caa09ac035816d049901ae040806b07960b3450a843310360cb40e680e680ff009411d8652804b066c01889e70c7601fc231814f098209fc31f86030272009432a808f103e18e40f384191172098c0bb408f84fe180c04a875b02ed00960c3863b0a5209fc31f860304d621fc01281010c72020409e80a7048602444a1407f897212fc03f865480cb1424032821d011e18f2032c06501b218f2032c30d0c9e00c431d8065030e0762032c30d0c9e00c431d87db00ca194c170875b016200d432a40b1861a193c509864080cb1f6c320830d0c9e26dc32380310c76019432a82e1018201fc058864880cb0c3432780310fb619044db86470c7618fc301818700ca1dcc32440658a2e0df450583ff089a0b04445854504c612e420681c100ae05641454041802e) (ReplayFast.packedGroup 6 0x5b410980a70156095c00880d4807b130405e845502ee12ec05a403b821610bc03f40218d12028c0e2867901e619d40f68021092614bc24c84a100d600f433d803f08b204e40cf8037047200ec14881a5032100fe15281a30522040421b843306660b2402f403d838a060c1738239064e0a440808436804304840e280a301e619d412c81ed0a3a182c45e846f0a621a041e083cd007a0b1c22b8139007e04040898119051200840d081a508aa141c01d81d9053601cc13482b300ea242c12a837680e702b4053802d013202441f18576807f07140398247047200dc10d8901032d00f633d811108ae02f422a8507055a17142e18595027e000c0a78a350aed003e0428039000a00f4051800f031900f60028085007200f4007c01b04fe126c3d581930476079c06c807d08ae04ec047803f028e04144c181691412003c512408f82ee023c08583351442040c055408f841a046a01ec18d003608ec04e8101022604641448021034a07641fb8435064e04640898021034a071427d8269007a0a240ec80f31512058c05781b3019e1a54047869c813b07141488247035a08e434981e700ae00dc45c807d008a0c8434a80bb064e028404e403b89f613dc1a581650075028e0e2811e810b02140738125007102760f3807d0f4212c404e884911720b2c0d48272813b04ec04c809100ce0b6c2f585c7044e0af405182d2810b00e40df83db030e001408f80b1013a1c64065811302320a2404240cb8d1a079c03e86cd00e6091c0d68239004a22e402b8037011a092436d833101421e8409c813b033e083424980d8814301d405080ff01ad02760c3816701be02ec03580f3058e0c1c16f8163069609ec118809c81631a340f386cd0c620d7c03e81a300e604040898119004206840ac86a701a61c6405884590f4224640e0804900ee09dc20940b183ce01f409d81fb014e0244106855f01620cd406584248383079c03e845708b21e84024849d00ee1562069c68d03ce1b3403e80d2837f00e400280e70d1a1bf43668631019206340df8167113201aa0dfc68d03ce1bf436688f1027a034e0d180730226046406941a3848e111411c419182260082088c0df022103f607e814b12a9063e00d80c883031c74186871882db023404c82490d05059e06f86db0223078408841638232092a092c21914dd047e1468293023208e208dc265031e0f82079c1ad03220a440f180f304d5034e06981da820f274c29b403981ce00e207fc3c1086d03f61508331005e2074167802d057a15f42e48425034d032604080c88093079c09d814f025e088c108403980720122019c19f033200dc07e803280931afc0248031062d01fe10a84f08093001418a807f01d20c543c580510cee0c2c024407f8796064c24d86ab00fd02fe0928536817301740f2403980720c54018810681171004009406980ba060410340438116035a002c1dd02c6010c10f800480870014021811e808f061c08a4043800a0a1c1448239048e011c10c868d03ce00dc021833d106201a4384816701fe068c05c811b12d5010e0028287051208e4123804704321a340f386cd0c620634418870901fe02fc19d86db0426010c0e64047808e058e002811f822a077c0e981e2808f05b40028239023e07040ef81bf035a07fc01b804702c60cf40d1839903d60aea0b1c005038208e40b68267023e077c0c6849b017e0c9c10784ea817f00dc1cc806903fa058c0cf8197091612ca023c1df006e047c1238509017e0cf402280470732026c1d540bf806e077c0c6849b038614c41e0821b017e0bc443d82ba82db001411c816d04cd070e281851d111d05b6002816d0472047c0e081df035a00dc118832303fa01a40b181c305e508c61b7821a842f2ac406241ff83fe085c0f1421f84ce08e210bc00503fe074c0ef811483ff00140d686a503fe08ec10b80f683ff06b417f41cd811a08c437e4127810e115a08ac04d052101962ac8454800b01941428005022a019400e80310d1904560028065003a00c456040bb81be052427e4065800a00e418a400b865e02ec1cf40058016073418580650009023e0f38831146a0264123814b03b20bb4162406b81be087a002c06b0d761e2c0e680050d5a11e4197808f09fa07ac08a4005862a0a840fb86ab0c2220ec29788190d6a03fc55182a306d2078c22c80050a0a091c0938210822b0acc13481a5121e05b408d8115073101ae18a86ab093607340fb807f0506091418a81f70d56184403541cd828219da0d1c1a3048101260248206832b077438e40e981d21af203fc4550a6208ac153851b0a3a01fa0c8c1cd03fd0446088824a817707ac1c740b7816e0642004c0bb043600240118195046509be0448538808f011c1c5426d873207ac27d415b8a2e0f141fd8016810b00840ad81da80030004001808482af055c49680a684d704640104267823e2772073c5350a6e2aa416880e684c70fdc2a24137905219ea025c409080a226c1f284a1026e0a3a00bc0170095092e11c824a8387070c0cb425583660e82126c6b5003a1a0a125c0df03b506d601b80230369066e0cd88a307b603e2114c4bf0449075602e81d483cb2484103419b806203e2023c1eb008e13ec1dc81e5033507ae0f58228848303fc04e423d809a0a4a11cc1c1037e008211bc479065e1dda114c30f0775)))) (q (q (ReplayFast.packedGroup 6 0xa9c1558523110a2b9c127812d00dd01ae002825d129e18c4346808103ce057c3d089cb0276093a033c005000203e4353826f008e124c4f782d10486091c22a8a890b660a7c15383b107d5016600281d1000203e402c82350316145c3c5830b0d5601ac2988493033205d403780670d2101be2288063076a263a035c1d10002001407c8059046a062c28b86ab078e018c072406783761dfa02cc00503a2000407c861103ee019c28b89b70936062c35688b3078e28940308367047e0974016805880cf0014185800101f20a0c348825b110a027c4c088fd00ce052c25c86b504021ab439c881080cf001400080f90d56096c44284511302096447e825d053e0ecc20584230bd6116c2cc8afa80c70bd412c87e908a2027c04880f080c31eac00285b10b66163c1f5891908aa12f424280150251014e55180531155017e249815c80ab05e434640538276001403382db0842109425e829f122a13ac03183ee80a3008c207404b8442008c02a8290804b047436b400b80a603a2000c00b00020094002849b01da08a40b74029806a0c7a005c0010052066c00e8031001500a60148025804a026c29b87fa804b00141428024805300a400081d100a100a6025802880a3184401689ce8097000400d8033844a00b6002849b0a2e12fc53380a5123900a6000800b958619ec002851714160724341400180a2002c0c681d7075e0004163832f08f200b4014822506be00ca014c9cf0d6a026407680cf01ba0b8c33b8029154e1faa016c479065e0b1c0eb835f02e200b4019c0050a2e26d41288a270972131427c84930a62115405e83b305fa02d2016c0ed075e03740ea86768003002c0288033044a00141af802d003a00c4000824c806700cc112402d8d5a1ad415b8829013201ba000c005003e145c33b86790cf629a415b8829098a030c45984a1005a150c202804b07d604243f980610fda160405680930002104a016c0051052131415b851714d22164374809705020d641ab802d0fda0fac05682a51571002e0c681d7000a014428b805f01da08dc00584b904c5017e0c6805f03a2001433d806b018e082c3418099056e04dc037c3870a861fe2035c1d7000a0524035868305820bd40998675048e01e4086817c80d705241a2806b064a034202fc051031a001404d8047009a08ec123885915620fdc1c98399068a0cf4011869c80a306340cd8235075e049434681c5000a079c047805100be1c244188a3505ea091c0a586a700f20434077405f82920d14035832500be0b7c0aa406b86060c141d4405f875e0c944b54051875e1a3400286db03ce00cc3848099056e20a44188543070d00ce1a280fa802f00140f3807d002e0f141e6852f08ae214c22a813b016a15642628091102e29ca00bc1e7000a145c28388b3045612840ad801707b2265403884610a86084a017c06f00760f2c04680050a2e03e402880330542225c4bd8811005e01d4008828f040a1654499813e806703e4046803b00de01440c681c50796001402f867b061608644598493006601aa02fc051031a07141e5800508f222cc070818b092612644bd8aa3012a028c155845300be0814185807502d6066448689171082052c0ba84210a0a04ba02fc3cb12f600144598499031604c428b860b0d06056c02f807b051d028e1e5897b000a04c428b8a9b005e01d414782050b6e1a0c02f823e812b0f2c4bd80050316145c00f815b002e0a3c4ca85890b4a16dc2308465016608fc264814f02f6263a028c18d038a0142037c03b079602340028517031a142407c86ab0f16014403782c705420e9c40c802f0d6a0a3c18d807b8b6e08fa037c0f90c221aac35683cb000a22cc037818b09261264085815b07d203ac1f784b9144d01be1e58005116610dc249832705cd00ee0c683d501f200ec0c6806f03120744346406f8f16063435f867703f20c2c0cf8207019a14ea01dc00501f21e2c04681e70036020c01d82a110ba00bc03d8139027620ec2498b0b0332157c0ba85b101c201bc1218279131d00ee585822503ce0014041801b026202044788af9122e04ec037803a811b023407a8a0700ba03dc05180af0176048c30f80050d8a222c1e683c501620df406584c3097a0f9c1f485c7057a211c1f783e5012a22e2065c331038d02ee24d8a13000902be04680f5140e03e4074805d01ee028c10e86d108f602bc28880b1800a038c37940af81ea0014362851701f212fc0d8408d81f203a404681d101ed023637d805d033a1e1202ec0f901d2023410e81af011a03d407c80e9043a0b5c1238005030e017447e86a4811b1c4c38e8189031a03e407486fb030e02bc046805d0d4902be0c3821901ee02043d08139011a1a94172810681472ad400240a185aa1f5a046c15f000901660ab808d013205cc35a40258d4e096c02c8024813b0fbc42c408f809a026c08b40858432078411e407f81222c02039c52312a501ae0a185fc80bf114410487e880bb0a4c1468119004500fe562809102a60b2c0de403d898a121201dc20305b610842e384c506c500e603883d8804309840fa400580720744002400f80ba0812002c00500720214007802104fe1ff424d86790c1614740f682590a6200ec01e88630662069c27581030596105a01ec60b0936096428e85310076269434081cb03da11bc33d8a4d007a) (ReplayFast.packedGroup 5 0x14000823b0a2e22cc11584a1008100a600080050006024401f8261117100860f38005000201f40708029079a14bc429802108ad00a6002800103ce01f411d8517116608ac250804102b601dc04883e9014e08bc45c4019800a00040f3807d01c204c428b849b0396006452681fb004304ec0104025800e00943408219134d009600386fd04760582010c001000a009404880a7117202a40858020804b001c0324023800a008c38e818111b600d40af81b68047008c014806901ed008e04680008033001428b800109360cc40e780d90396036c06084ea8013001428b8001116608ac11f84a10b6616bc00483ea800f00041af80070076001c1af80f9003202fc35f40198002008c00c818f03a2182a011c35f1616074433c4019804600940e880050032000412f8131013e221434184b9097e03f2012c1d10ffa008e064800080330d7c003805c80130fec0bf4007800a145c1af8001134a00ba000c00101f2002400c800701d2281c01b802307820c34013818c804701340128033004500960268025022900de003801905fe0022013c88b0009009605b81de8033001c1778007000203e4074804d030e0a4c10c80f704760026003800101f203a40268009030e08741494009832a001e003800103ba009c01283150012001437e861f01f222cc1e08019009a0144019c0370085009e000800703ba1bf434d898d004b000400381dd0dfa0c5430f80f9010a006601986f880130014003800103ba1bf418a804d0032103c06282470476085c34d86f3004e008a003c059000203e400386770282000407c8007046a016400080f9000e19dc0f380830c221aac040841908aa01bc153825300a5001e00280090a2e013402c8025031a071400382910cf2091c0c58a2710b212e41fb823704da19ec19e82a100a2142c0318674804b002424d80050f5622cc1e783c700de126c00287ab0a2e000407c806100c608fa004c04d00b200240c68055038a020402b83c1008e013c41d804b004a00dc022405781020ebc45388110e1200941a1832f08f20e2c0a6883c809f0714040804d052200141e08047107600941978237030a0e640dc82df062607a2023c3af0d9a18c42498301030a1b6c150885d06da04ec09e835306aa2c52004c05900ce01d4002897b030e013402f8455054e0aac035808908ba011c0048057048e006c040804f115501ae4bd86310d1a014c1a98aa480bf017c044863100d61a3203ac00107820024585805f00dd0026026868d0a7200244af406f800a02040f3841d0539017e02f801b00d7079c20c4067800a01644a780670a460974035826f008e124c12388f708aa)) (q (ReplayFast.packedGroup 4 0x96c3f481f3161a00e2008c0050a2e1264262803d08ae02f4231809f025a04fc11f85910b65003600083cd078a00140988517000e0fac1ec83e90b82172400a801b0a0e07bc0f8855f001a0a94015801108b1003600280010262001c15c8013028a116400680aa800709fc00c8002803701c403680a6802b0004002810b08560272001c01b0002009c1e28021079a00140988517000e005424c8a7107b210ac2e085c9057a000c00988470269000e1f38595000a145c538800308b20034008c0110159000e00280010a2e001c22c813f000604ac45d4015800a00040708131047e16c42d985af002a17241f582bd108e0f8c1f784c7144d0086002800101c2145c00381ed013e1fa40108483090202444c78071118d005600385b10b82115422b80150559009e115800900430014000809f110a11440d5822c8037001400080e10262145c003849b004e073c0e58061047e096c12e845114ce0a7c57384550856016c045401984fe005e00d80050002145c003813101c2079c03e8019005a005c2838021078a0f34297845710a604ec5808091158a029c165815108560fb426285448043079c00285170002141c003801700fa0384459822b005e12840488ac506b60b2c0a883ec80330064002800103ce01f40708131000e00840148275005f) (q (ReplayFast.packedGroup 3 0xf6c0018011001e08940008013000600440028007062a22cc018860b04a200342628a268027000c0038315024e19da000c0030022126424d8225000a145c000800f003e004c5348251001a0384481810f0835004e0018007062a00c433b401183361afa007c01d002d000e00380030d8a0a5400783bf13c1003e00186cd000a145c00180070d8a0a5414c850703ce002622c80870cf1000e0738023004a000c05c868d000a00040f3807d026218c4112800f00121a9a007c0070002001412d87e900e60124586807e8013061c0da80a080070064001800f0c15000e0028001003209fc00380030022003445980090942) (ReplayFast.packedGroup 0 0x50006002c00086ab052a001c18a801d001100060038003062a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287668 : (runProg 6 (evenMask 217) (s2287668,get4 s2287668 0) p2287668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h22 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h84 h113 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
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
  have good : Claims4 f s2287668 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1335 u89 89) u94 94),Z2389,Z3868⟩,⟨(R u12 Z456 12),(R u30 Z1609 30),(R u37 Z2714 37),Z4025⟩,⟨Z758,(R u37 Z1913 37),(R u57 Z2924 57),Z4140⟩,⟨Z1051,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3417,Z1051⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1447,Z2427,Z3922⟩,⟨(R u12 Z547 12),(R u50 Z1726 50),(R u50 Z2770 50),Z4060⟩,⟨(R Z806 u76 76),(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57),(R Z806 u76 76)⟩,⟨Z1129,Z2261,Z3521,Z1129⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 (R Z1523 u14 14) 30),Z2483,(R Z3968 u14 14)⟩,⟨Z679,(R Z1813 u97 97),Z2813,Z4078⟩,⟨(R u84 Z891 84),Z2053,Z3226,(R u84 Z891 84)⟩,⟨Z1202,Z2329,Z3635,Z1202⟩⟩,⟨⟨(R u7 Z343 7),(R u27 Z1571 27),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),(R Z4006 u22 22)⟩,⟨(R u7 Z716 7),Z1868,Z2859,Z4118⟩,⟨(R u84 Z1005 84),Z2122,Z3323,(R u84 Z1005 84)⟩,⟨(R u84 Z1226 84),Z2366,Z3706,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u27 Z1352 27),Z2401,(R Z3902 u22 22)⟩,⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z1638,(R u113 (R u101 Z2732 101) 113),Z4030⟩,⟨(R u12 Z775 12),(R u101 Z1936 101),Z3052,Z4145⟩,⟨Z1060,(R (R Z2217 u105 105) u123 123),Z3449,Z1060⟩⟩,⟨⟨Z141,(R Z1473 u157 157),Z2435,Z3930⟩,⟨(R (R (R (R u12 Z570 12) u28 28) u44 44) u140 140),Z1730,Z2788,Z4064⟩,⟨(R u1 Z817 1),Z2022,Z3158,(R u1 Z817 1)⟩,⟨(R u7 Z1146 7),(R Z2272 u76 76),Z3546,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z322 71),(R u27 Z1554 27),(R Z2487 u128 128),(R Z3972 u14 14)⟩,⟨Z685,Z1819,Z2824,Z4089⟩,⟨(R (R Z915 u66 66) u114 114),Z2057,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z915 u66 66) u114 114)⟩,⟨Z1210,Z2340,Z3645,Z1210⟩⟩,⟨⟨Z386,Z1582,Z2678,(R Z4010 u22 22)⟩,⟨(R u7 Z725 7),(R u101 Z1891 101),Z2875,Z4125⟩,⟨(R u84 Z1017 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328,(R u84 Z1017 84)⟩,⟨(R u57 Z1244 57),Z2370,Z3752,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2408,Z3909⟩,⟨(R u27 (R u12 Z496 12) 27),(R (R Z1656 u94 94) u128 128),(R u113 (R u101 Z2745 101) 113),Z4050⟩,⟨(R Z782 u14 14),(R u101 Z1940 101),(R (R Z3102 u122 122) u123 123),Z4152⟩,⟨Z1105,(R (R Z2222 u105 105) u123 123),Z3493,Z1105⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3935⟩,⟨(R (R Z620 u5 5) u14 14),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2799,Z4069⟩,⟨(R u65 Z843 65),Z2028,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z843 65)⟩,⟨(R u71 Z1167 71),Z2276,Z3601,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u27 Z1560 27),(R (R u113 (R Z2537 u97 97) 113) u114 114),(R Z3977 u14 14)⟩,⟨(R Z701 u94 94),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2834,Z4105⟩,⟨(R u27 Z935 27),(R u57 Z2067 57),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u27 Z935 27)⟩,⟨Z1217,(R Z2351 u14 14),Z3666,Z1217⟩⟩,⟨⟨(R u1 Z402 1),Z1594,(R u84 Z2682 84),(R Z4015 u22 22)⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4131⟩,⟨(R u84 Z1021 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3359,(R u84 Z1021 84)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2374,Z3757,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u84 Z1431 84),Z2414,Z3918⟩,⟨(R u27 (R u12 Z503 12) 27),(R u37 (R u1 Z1677 1) 37),(R u50 Z2758 50),Z4055⟩,⟨Z798,(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57),Z4163⟩,⟨(R Z1124 u94 94),Z2254,Z3501,(R Z1124 u94 94)⟩⟩,⟨⟨Z288,(R u30 Z1504 30),Z2463,(R Z3962 u14 14)⟩,⟨Z629,Z1787,Z2806,Z4074⟩,⟨Z864,Z2034,(R (R (R Z3208 u94 94) u125 125) u128 128),Z864⟩,⟨(R u71 Z1175 71),(R u101 Z2304 101),Z3610,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z339 7),(R u27 Z1565 27),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R Z4001 u22 22)⟩,⟨(R u7 Z707 7),Z1861,Z2847,Z4111⟩,⟨(R u84 Z950 84),(R u57 Z2080 57),Z3317,(R u84 Z950 84)⟩,⟨Z1222,Z2359,Z3690,Z1222⟩⟩,⟨⟨(R u12 Z444 12),(R Z1602 u91 91),(R u84 Z2692 84),Z4020⟩,⟨(R u71 Z746 71),(R u37 Z1907 37),Z2908,Z4136⟩,⟨(R (R Z1044 u5 5) u22 22),(R (R Z2166 u105 105) u122 122),Z3386,(R (R Z1044 u5 5) u22 22)⟩,⟨(R u30 Z1293 30),Z2383,Z3824,(R u30 Z1293 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2392,(R Z3897 u14 14)⟩,⟨Z460,(R u30 Z1620 30),(R u37 Z2716 37),Z4026⟩,⟨(R u12 Z764 12),(R Z1931 u166 166),(R u57 Z2925 57),Z4142⟩,⟨Z1054,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3443,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u30 Z1449 30),Z2430,Z3924⟩,⟨(R u12 Z551 12),Z1727,(R Z2777 u22 22),Z4061⟩,⟨(R Z809 u76 76),(R u101 (R u71 Z1999 71) 101),(R u57 Z3118 57),(R Z809 u76 76)⟩,⟨(R u7 Z1135 7),Z2263,Z3524,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z319 71),(R u30 (R (R Z1524 u14 14) u22 22) 30),(R Z2484 u128 128),(R Z3969 u14 14)⟩,⟨Z680,(R Z1814 u97 97),Z2815,Z4082⟩,⟨(R u84 Z892 84),Z2054,Z3231,(R u84 Z892 84)⟩,⟨(R (R Z1203 u20 20) u22 22),Z2330,Z3637,(R (R Z1203 u20 20) u22 22)⟩⟩,⟨⟨(R u7 Z344 7),(R u27 Z1572 27),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R Z4007 u22 22)⟩,⟨(R u7 Z720 7),Z1869,Z2862,Z4119⟩,⟨(R u84 Z1010 84),Z2124,Z3324,(R u84 Z1010 84)⟩,⟨(R u84 Z1227 84),Z2367,Z3742,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u27 Z1353 27),Z2404,Z3903⟩,⟨(R (R (R Z490 u66 66) u73 73) u76 76),(R Z1653 u94 94),(R u101 Z2736 101),Z4031⟩,⟨(R u12 Z776 12),(R u101 Z1937 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4149⟩,⟨Z1067,(R Z2218 u105 105),Z3469,Z1067⟩⟩,⟨⟨(R u12 Z156 12),Z1487,Z2439,Z3931⟩,⟨(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140),(R u50 Z1732 50),Z2793,Z4065⟩,⟨(R u1 Z819 1),Z2023,(R u30 Z3167 30),(R u1 Z819 1)⟩,⟨(R u7 Z1148 7),(R Z2273 u76 76),Z3550,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z327 71),Z1557,(R u121 (R u113 Z2525 113) 121),(R Z3973 u14 14)⟩,⟨Z689,Z1825,Z2829,Z4095⟩,⟨Z917,Z2059,(R (R (R Z3236 u59 59) u64 64) u191 191),Z917⟩,⟨Z1212,Z2341,Z3651,Z1212⟩⟩,⟨⟨(R u1 Z395 1),Z1583,Z2679,(R Z4012 u22 22)⟩,⟨(R Z728 u143 143),(R u101 Z1892 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4127⟩,⟨(R u84 Z1018 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3351,(R u84 Z1018 84)⟩,⟨(R u57 Z1245 57),Z2371,Z3753,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2409,Z3910⟩,⟨(R u12 Z497 12),(R (R Z1658 u94 94) u128 128),Z2753,Z4051⟩,⟨Z787,(R u101 Z1941 101),(R (R Z3103 u123 123) u128 128),Z4159⟩,⟨Z1106,Z2250,Z3495,Z1106⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z1497 u94 94) u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3936⟩,⟨(R (R Z621 u5 5) u14 14),(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2800 u114 114),Z4070⟩,⟨(R u113 (R u65 Z847 65) 113),Z2029,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u71 Z1169 71),(R u37 Z2278 37),Z3602,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z332 71),Z1562,(R u50 Z2560 50),(R Z3978 u14 14)⟩,⟨(R Z702 u94 94),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2837,Z4106⟩,⟨(R Z940 u20 20),(R u57 Z2070 57),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z940 u20 20)⟩,⟨(R u84 Z1219 84),(R Z2353 u14 14),Z3668,(R u84 Z1219 84)⟩⟩,⟨⟨(R Z410 u137 137),Z1595,(R u84 Z2683 84),(R Z4016 u22 22)⟩,⟨(R u71 Z740 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2886,Z4132⟩,⟨(R u84 Z1022 84),Z2156,Z3382,(R u84 Z1022 84)⟩,⟨(R u57 Z1253 57),Z2375,Z3816,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z1435 84),Z2415,Z3919⟩,⟨(R u27 Z509 27),Z1712,(R u50 Z2764 50),Z4056⟩,⟨Z799,(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),Z4164⟩,⟨(R Z1126 u94 94),Z2255,Z3505,(R Z1126 u94 94)⟩⟩,⟨⟨Z293,(R u30 Z1507 30),Z2468,(R Z3964 u14 14)⟩,⟨Z635,Z1788,Z2807,Z4075⟩,⟨(R u50 Z873 50),Z2048,(R (R (R Z3209 u94 94) u122 122) u125 125),(R u50 Z873 50)⟩,⟨Z1177,(R u101 Z2311 101),Z3613,Z1177⟩⟩,⟨⟨(R u7 Z340 7),(R u27 Z1566 27),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z4002 u22 22)⟩,⟨(R u7 Z710 7),Z1862,Z2850,Z4112⟩,⟨(R Z969 u91 91),(R u57 Z2083 57),Z3319,(R Z969 u91 91)⟩,⟨Z1223,Z2361,Z3696,Z1223⟩⟩,⟨⟨Z450,(R Z1604 u91 91),(R u84 Z2693 84),Z4022⟩,⟨(R u71 Z749 71),(R u37 Z1908 37),(R Z2909 u128 128),Z4137⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R Z2168 u105 105) u122 122),Z3388,(R (R Z1046 u5 5) u22 22)⟩,⟨(R u30 Z1305 30),Z2385,Z3825,(R u30 Z1305 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2394,(R Z3898 u14 14)⟩,⟨(R Z465 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2722 u49 49) u181 181),Z4027⟩,⟨(R u12 Z765 12),(R u101 Z1932 101),(R u57 Z2928 57),Z4143⟩,⟨Z1056,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3445,Z1056⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u30 Z1450 30),Z2432,Z3925⟩,⟨(R u12 Z557 12),(R u50 Z1728 50),Z2781,Z4062⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),(R u57 Z3123 57),Z811⟩,⟨(R u7 Z1137 7),Z2266,Z3525,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 (R (R Z1525 u14 14) u22 22) 30),(R Z2485 u128 128),(R Z3970 u14 14)⟩,⟨Z682,(R Z1817 u97 97),Z2817,Z4085⟩,⟨Z895,Z2055,(R (R (R Z3232 u59 59) u64 64) u191 191),Z895⟩,⟨(R (R Z1205 u20 20) u22 22),Z2332,Z3641,(R (R Z1205 u20 20) u22 22)⟩⟩,⟨⟨(R u71 Z365 71),Z1577,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R Z4008 u22 22)⟩,⟨(R u7 Z722 7),(R u37 (R Z1888 u5 5) 37),Z2863,Z4123⟩,⟨(R u84 Z1011 84),Z2126,Z3325,(R u84 Z1011 84)⟩,⟨Z1228,Z2368,Z3745,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u27 Z1355 27),Z2406,Z3904⟩,⟨Z493,(R (R Z1654 u94 94) u128 128),(R u113 (R u101 Z2738 101) 113),Z4032⟩,⟨(R u12 Z777 12),(R u101 Z1938 101),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4150⟩,⟨(R Z1072 u69 69),(R (R Z2219 u105 105) u123 123),Z3475,(R Z1072 u69 69)⟩⟩,⟨⟨(R u12 Z159 12),(R (R Z1494 u89 89) u94 94),Z2444,Z3932⟩,⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),Z1734,Z2794,Z4067⟩,⟨(R u1 Z823 1),Z2025,(R u30 Z3168 30),(R u1 Z823 1)⟩,⟨(R u7 Z1149 7),(R Z2274 u76 76),Z3598,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z328 71),(R u27 Z1558 27),(R u121 (R u113 Z2529 113) 121),(R Z3975 u14 14)⟩,⟨Z696,Z1831,Z2830,Z4099⟩,⟨(R u27 Z928 27),Z2060,Z3257,(R u27 Z928 27)⟩,⟨(R u84 Z1213 84),Z2343,Z3663,(R u84 Z1213 84)⟩⟩,⟨⟨(R u1 Z396 1),Z1588,(R u84 Z2680 84),(R Z4013 u22 22)⟩,⟨(R u71 Z733 71),(R u101 Z1895 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4128⟩,⟨(R u84 Z1019 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3352,(R u84 Z1019 84)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2372,Z3754,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2411,Z3913⟩,⟨(R u27 (R u12 Z499 12) 27),(R u37 (R u1 Z1666 1) 37),(R u50 Z2754 50),Z4053⟩,⟨Z788,Z1958,(R (R Z3104 u122 122) u128 128),Z4160⟩,⟨Z1112,Z2251,Z3496,Z1112⟩⟩,⟨⟨Z247,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3938⟩,⟨(R (R Z623 u5 5) u14 14),Z1765,(R Z2802 u114 114),Z4071⟩,⟨(R u65 Z849 65),Z2031,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),(R u37 Z2291 37),Z3603,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1563,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R Z3979 u14 14)⟩,⟨(R Z703 u94 94),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2839,Z4107⟩,⟨(R u84 Z944 84),(R u57 Z2074 57),(R (R Z3262 u123 123) u128 128),(R u84 Z944 84)⟩,⟨(R u84 Z1220 84),Z2356,Z3670,(R u84 Z1220 84)⟩⟩,⟨⟨Z440,(R Z1600 u91 91),Z2690,Z4018⟩,⟨(R u71 Z742 71),Z1905,Z2888,Z4133⟩,⟨Z1023,(R (R Z2164 u105 105) u122 122),Z3384,Z1023⟩,⟨(R u57 Z1254 57),Z2377,Z3820,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z1438 84),Z2418,Z3920⟩,⟨(R u27 Z512 27),Z1723,(R u50 Z2765 50),Z4057⟩,⟨Z800,(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57),Z4165⟩,⟨(R Z1127 u94 94),Z2257,Z3506,(R Z1127 u94 94)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u30 Z1513 30),Z2474,(R Z3965 u14 14)⟩,⟨(R (R Z647 u69 69) u73 73),Z1791,Z2808,Z4076⟩,⟨(R u50 Z884 50),Z2051,Z3211,(R u50 Z884 50)⟩,⟨Z1182,(R u101 Z2317 101),Z3632,Z1182⟩⟩,⟨⟨(R u7 Z341 7),Z1568,Z2594,(R Z4003 u22 22)⟩,⟨(R u7 Z713 7),Z1865,Z2855,Z4115⟩,⟨(R u84 Z1000 84),Z2086,Z3321,(R u84 Z1000 84)⟩,⟨Z1224,Z2362,Z3701,Z1224⟩⟩,⟨⟨(R u12 Z454 12),(R Z1605 u91 91),Z2700,Z4023⟩,⟨(R u71 Z751 71),(R u37 Z1910 37),(R Z2910 u128 128),Z4138⟩,⟨(R (R Z1047 u5 5) u22 22),Z2170,Z3390,(R (R Z1047 u5 5) u22 22)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2386,Z3854,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2398,(R Z3901 u22 22)⟩,⟨Z485,Z1637,(R u101 Z2729 101),Z4029⟩,⟨Z768,(R u101 Z1934 101),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4144⟩,⟨Z1058,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3446,Z1058⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u30 Z1457 30),Z2434,Z3926⟩,⟨(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),(R u50 Z1729 50),Z2783,Z4063⟩,⟨(R u1 Z814 1),Z2011,(R u57 Z3124 57),(R u1 Z814 1)⟩,⟨(R u7 Z1139 7),(R Z2271 u76 76),Z3545,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1553,(R Z2486 u128 128),(R Z3971 u14 14)⟩,⟨Z683,Z1818,Z2821,Z4087⟩,⟨(R u84 Z901 84),Z2056,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z901 84)⟩,⟨(R u84 Z1209 84),Z2335,Z3644,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z368 71),Z1581,(R Z2645 u123 123),(R Z4009 u22 22)⟩,⟨(R u7 Z723 7),(R u101 Z1889 101),Z2869,Z4124⟩,⟨(R u84 Z1016 84),Z2135,Z3327,(R u84 Z1016 84)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2369,Z3746,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u27 Z1358 27),Z2407,Z3908⟩,⟨(R u12 Z494 12),(R (R Z1655 u94 94) u128 128),(R u101 Z2742 101),Z4033⟩,⟨Z778,(R u101 Z1939 101),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4151⟩,⟨(R Z1075 u69 69),(R (R Z2220 u105 105) u123 123),Z3491,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2450,Z3934⟩,⟨Z599,Z1749,Z2795,Z4068⟩,⟨(R (R Z833 u49 49) u145 145),Z2026,(R u30 Z3178 30),(R (R Z833 u49 49) u145 145)⟩,⟨(R u71 Z1163 71),(R Z2275 u76 76),Z3599,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u27 Z1559 27),(R u121 (R u113 Z2532 113) 121),(R Z3976 u14 14)⟩,⟨(R Z699 u94 94),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2833,Z4104⟩,⟨(R u27 Z932 27),Z2061,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u27 Z932 27)⟩,⟨(R u84 Z1215 84),Z2346,Z3665,(R u84 Z1215 84)⟩⟩,⟨⟨(R u1 Z398 1),Z1589,Z2681,(R Z4014 u22 22)⟩,⟨(R u71 Z736 71),(R u101 Z1896 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4129⟩,⟨(R u84 Z1020 84),(R (R Z2142 u58 58) u170 170),Z3353,(R u84 Z1020 84)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2373,Z3756,(R u57 (R u27 Z1250 27) 57)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2412,Z3916⟩,⟨(R u12 Z500 12),(R u37 (R u1 Z1672 1) 37),Z2755,Z4054⟩,⟨Z794,(R u37 (R u7 Z1962 7) 37),(R u57 Z3106 57),Z4162⟩,⟨(R Z1123 u94 94),Z2252,Z3500,(R Z1123 u94 94)⟩⟩,⟨⟨Z287,(R u30 Z1501 30),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3961 u14 14) u22 22)⟩,⟨Z628,Z1773,(R Z2804 u114 114),Z4072⟩,⟨(R u113 (R u65 Z856 65) 113),Z2033,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u71 Z1172 71),(R Z2299 u173 173),Z3604,(R u71 Z1172 71)⟩⟩,⟨⟨Z334,(R u27 Z1564 27),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R Z3999 u22 22)⟩,⟨(R Z704 u94 94),Z1858,Z2841,Z4110⟩,⟨(R u84 Z947 84),(R u57 Z2076 57),(R (R Z3263 u123 123) u125 125),(R u84 Z947 84)⟩,⟨(R u84 Z1221 84),Z2358,Z3689,(R u84 Z1221 84)⟩⟩,⟨⟨(R u12 Z443 12),(R Z1601 u91 91),(R u84 Z2691 84),Z4019⟩,⟨(R u71 Z745 71),(R u37 Z1906 37),(R Z2907 u128 128),Z4135⟩,⟨Z1041,(R Z2165 u105 105),Z3385,Z1041⟩,⟨Z1288,Z2382,Z3823,Z1288⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1443 u76 76) u91 91),Z2420,Z3921⟩,⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R u50 Z1724 50),Z2767,Z4058⟩,⟨Z804,(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57),Z4167⟩,⟨(R Z1128 u94 94),Z2260,Z3519,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z304 7),(R u30 (R (R Z1521 u14 14) u22 22) 30),(R Z2482 u128 128),(R Z3966 u14 14)⟩,⟨(R (R Z651 u69 69) u73 73),Z1799,Z2811,Z4077⟩,⟨(R (R Z885 u20 20) u22 22),Z2052,Z3225,(R (R Z885 u20 20) u22 22)⟩,⟨Z1191,(R (R Z2325 u105 105) u125 125),Z3633,Z1191⟩⟩,⟨⟨(R u7 Z342 7),Z1569,Z2613,(R Z4005 u22 22)⟩,⟨(R u7 Z714 7),Z1867,Z2856,Z4117⟩,⟨(R u84 Z1001 84),Z2117,Z3322,(R u84 Z1001 84)⟩,⟨(R u84 Z1225 84),Z2365,Z3703,(R u84 Z1225 84)⟩⟩,⟨⟨(R u12 Z455 12),Z1606,(R u37 Z2703 37),Z4024⟩,⟨Z754,(R u37 Z1911 37),(R Z2911 u128 128),Z4139⟩,⟨Z1050,Z2185,Z3415,Z1050⟩,⟨Z1328,Z2388,Z3866,Z1328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287668 ok2287668)
