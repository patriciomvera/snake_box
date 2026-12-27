import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s2288038 : Store4 := (node (node (node (node (node (lf 286739) (lf 15772016811) (lf 794715) (lf 3293515)) (node (lf 1433745) (lf 4026941476) (lf 1071984270166769830) (lf 13087604776)) (node (lf 1677901832) (lf 35738289143856) (lf 132507192090855) (lf 123159664394326)) (node (lf 1351717) (lf 663631) (lf 140754603065566) (lf 1351717))) (node (node (lf 4630683653) (lf 4228243495) (lf 105784551419033653416149022) (lf 3342703)) (node (lf 1712273) (lf 104465886920854) (lf 7584161833) (lf 15033794656)) (node (lf 981871590655615122) (lf 918844288368394372) (lf 141303419363561) (lf 981871590655615122)) (node (lf 56627600613411) (lf 62128917192721) (lf 3227907) (lf 56627600613411))) (node (node (lf 40133852209157) (lf 62126769446959) (lf 123710025179345) (lf 15436144742)) (node (lf 1946329093) (lf 532541) (lf 7449976939) (lf 12885549120)) (node (lf 12819095707) (lf 468418346611146760) (lf 811059) (lf 12819095707)) (node (lf 127005875298467) (lf 1761367) (lf 3178773) (lf 127005875298467))) (node (node (lf 7379382255801213173892) (lf 97318390276241) (lf 59380608024612) (lf 92369446043676)) (node (lf 47832447049751) (lf 17114341567) (lf 132507057873069) (lf 13893173320)) (node (lf 15101075613) (lf 1925325) (lf 8523833451) (lf 15101075613)) (node (lf 101716705222823) (lf 15101272279) (lf 3211583) (lf 101716705222823)))) (node (node (node (lf 1597573) (lf 130303739125925) (lf 6510190621) (lf 3227987)) (node (lf 1695903) (lf 1499191) (lf 1908841) (lf 117659019165736)) (node (lf 14563877015) (lf 141300197744825) (lf 140203907735727) (lf 126458870415456)) (node (lf 2751766533) (lf 1712335) (lf 140203706269886) (lf 2751766533))) (node (node (lf 10000375941) (lf 11879702695) (lf 140202833862871) (lf 10201653272)) (node (lf 3422724115) (lf 106115288604825) (lf 7584161865) (lf 105565330604086)) (node (lf 86321998758028) (lf 1468229558850879559) (lf 9445818464107210014896) (lf 86321998758028)) (node (lf 30239724199971) (lf 132505178579089) (lf 3293443) (lf 30239724199971))) (node (node (lf 40134926016521) (lf 62126769446929) (lf 17248821465) (lf 92369177608216)) (node (lf 10537312403) (lf 35738356211759) (lf 16040960235) (lf 126456722931776)) (node (lf 14966841503) (lf 8560226109437932765320) (lf 974951) (lf 14966841503)) (node (lf 8486322024707295297670) (lf 531476438915366934) (lf 3227927) (lf 8486322024707295297670))) (node (node (lf 95118293049477) (lf 132503030833297) (lf 1892455) (lf 13087506460)) (node (lf 100615582834835) (lf 140200686117039) (lf 1957999) (lf 131954818023496)) (node (lf 15101075601) (lf 1053962173398220994) (lf 892989) (lf 15101075601)) (node (lf 8560118009301034123428) (lf 123709622509721) (lf 3350935) (lf 8560118009301034123428)))) (node (node (node (lf 1597587) (lf 8707655931444491223180) (lf 1826911) (lf 3277149)) (node (lf 3288473609) (lf 531458844581576742) (lf 7047274537) (lf 139649252048936)) (node (lf 119309428007049) (lf 1630403) (lf 8855513644349823500462) (lf 139653412798566)) (node (lf 95119098552483) (lf 1712209) (lf 141303419248833) (lf 95119098552483))) (node (node (lf 7231862348606289805445) (lf 12819226795) (lf 122610245099679) (lf 12214919222)) (node (lf 10403094675) (lf 12819194011) (lf 132506789404873) (lf 13893025846)) (node (lf 4228112407) (lf 8486430125394151096454) (lf 9445818463007429755056) (lf 4228112407)) (node (lf 10847144907794660253730) (lf 132506252353681) (lf 3211529) (lf 10847144907794660253730))) (node (node (lf 9740205152083120300036) (lf 11216124835161333628944) (lf 811043) (lf 13087473688)) (node (lf 10537312389) (lf 69823350956063) (lf 1941613) (lf 1597519)) (node (lf 12953313433) (lf 647245) (lf 8523800663) (lf 12953313433)) (node (lf 26940786647049) (lf 122610110881943) (lf 3227943) (lf 26940786647049))) (node (node (lf 253969) (lf 450611) (lf 61029808136231) (lf 117658213859356)) (node (lf 118209782161559) (lf 17114325175) (lf 62129856897071) (lf 15033172047)) (node (lf 1335331) (lf 7315497029) (lf 69826438225983) (lf 1335331)) (node (lf 8560118009301034107016) (lf 14564270233) (lf 3260741) (lf 8560118009301034107016)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 53332690001951) (lf 3211631)) (node (lf 1187977) (lf 855785096552431766) (lf 7047274537) (lf 13423181896)) (node (lf 14698127515) (lf 1459208065542299652) (lf 508967238281003088) (lf 14698127515)) (node (lf 94569074278532) (lf 53331750395921) (lf 141303352131776) (lf 94569074278532))) (node (node (lf 1630343) (lf 8781505959783715651750) (lf 9371954918371161129118) (lf 1105999)) (node (lf 1677893651) (lf 12752076954) (lf 131957033582792) (lf 131953610063926)) (node (lf 1302683) (lf 44535120453641) (lf 1007715) (lf 1302683)) (node (lf 127004935774371) (lf 5839151123) (lf 3244303) (lf 127004935774371))) (node (node (lf 110512261111941) (lf 106114751783081) (lf 7315677221) (lf 123155503644696)) (node (lf 30238650343447) (lf 11732696719620923834398) (lf 925805) (lf 15436636262)) (node (lf 12953297049) (lf 1486246157188972620) (lf 7986667575) (lf 12953297049)) (node (lf 468400752277372936) (lf 122060287959190) (lf 3178801) (lf 468400752277372936))) (node (node (lf 647215) (lf 3691405331) (lf 4353927054535982366758) (lf 139648446742556)) (node (lf 7895918115861830975622) (lf 140200551833759) (lf 69826438291503) (lf 16107044943)) (node (lf 11208532131) (lf 15906480325) (lf 572024230268092478) (lf 11208532131)) (node (lf 11745468587) (lf 778331) (lf 3162443) (lf 11745468587))))) (node (node (node (node (lf 141839281831940) (lf 1053937981860438178) (lf 6510305309) (lf 3342667)) (node (lf 1695889) (lf 4026941460) (lf 127558852591782) (lf 109962437656616)) (node (lf 1677885448) (lf 4362584124) (lf 140203907735787) (lf 126458199326806)) (node (lf 2751766563) (lf 647239) (lf 140754603065534) (lf 2751766563))) (node (node (lf 4630814725) (lf 7449468967) (lf 105785658228184424664121374) (lf 3252619)) (node (lf 14027202705) (lf 106115288719529) (lf 860233) (lf 15436447846)) (node (lf 1286173) (lf 1630279) (lf 141303419363537) (lf 1286173)) (node (lf 30239724216359) (lf 101553901283135817486237712) (lf 3252619) (lf 30239724216359))) (node (node (lf 40134925950981) (lf 35737416572945) (lf 15101321425) (lf 16107233392)) (node (lf 10182728842672787832836) (lf 4362575901) (lf 7449960547) (lf 13893107776)) (node (lf 14966579355) (lf 128107668906183) (lf 679987) (lf 14966579355)) (node (lf 127005875364007) (lf 52232641470535) (lf 3227925) (lf 127005875364007))) (node (node (lf 95117487743109) (lf 132503030833321) (lf 57181181870116) (lf 11544002588)) (node (lf 10256632915856673923090) (lf 106115691372719) (lf 132507057627309) (lf 117661166649416)) (node (lf 12953264273) (lf 1794255) (lf 8523833435) (lf 12953264273)) (node (lf 128105521160359) (lf 14564384969) (lf 3244351) (lf 128105521160359)))) (node (node (node (lf 1204359) (lf 130303739076749) (lf 794653) (lf 3277139)) (node (lf 1695919) (lf 34638307680279) (lf 7584161895) (lf 123156577386536)) (node (lf 119307280507017) (lf 17248559289) (lf 140203773485287) (lf 131956428636256)) (node (lf 335909) (lf 1695943) (lf 141304358904033) (lf 335909))) (node (node (lf 13221601413) (lf 12819243183) (lf 123710025162911) (lf 10470088732)) (node (lf 5570207763) (lf 105565532897448) (lf 7584161833) (lf 13087719478)) (node (lf 1302559) (lf 1468229559387799623) (lf 8892402629997261095088) (lf 1302559)) (node (lf 56628540137507) (lf 132506252353737) (lf 3326211) (lf 56628540137507))) (node (node (lf 40134926082057) (lf 11215908654132681310224) (lf 1153045214564909264) (lf 11543969816)) (node (lf 86321931657349) (lf 35738356211743) (lf 15906726059) (lf 131954281152576)) (node (lf 10671595673) (lf 8560262138234951729288) (lf 974935) (lf 10671595673)) (node (lf 1384489) (lf 531472590289027094) (lf 3277079) (lf 1384489))) (node (node (lf 112711552835717) (lf 132504104607913) (lf 61029942616135) (lf 109961632350236)) (node (lf 118207768879251) (lf 140200686117023) (lf 62129856929895) (lf 139651399532616)) (node (lf 1008893188419813520) (lf 1679437) (lf 8188166204) (lf 1008893188419813520)) (node (lf 8560081976655523119240) (lf 119311441666201) (lf 3178821) (lf 8560081976655523119240)))) (node (node (node (lf 1597603) (lf 1062946280693907596) (lf 53332690034775) (lf 3211615)) (node (lf 5435957257) (lf 531458844581576726) (lf 7584161895) (lf 12215222326)) (node (lf 7969822186296669536392) (lf 1613893) (lf 1974385) (lf 139654083887216)) (node (lf 95119098552453) (lf 53331750395977) (lf 141304291786976) (lf 95119098552453))) (node (node (lf 1122439) (lf 16040452267) (lf 140202699612319) (lf 12886007872)) (node (lf 10403111059) (lf 12752076954) (lf 132506789404841) (lf 117659958689846)) (node (lf 6375596055) (lf 8486466157489704943750) (lf 1007735) (lf 6375596055)) (node (lf 10847144912193109418018) (lf 8265082710607389065360) (lf 3227913) (lf 10847144912193109418018))) (node (node (lf 92918464454789) (lf 97318524526761) (lf 7181492323) (lf 10201194520)) (node (lf 1237015) (lf 69823216672815) (lf 7584194667) (lf 1695939)) (node (lf 15100797081) (lf 745551) (lf 8523800631) (lf 15100797081)) (node (lf 216195324652584968) (lf 122609976533143) (lf 3309863) (lf 216195324652584968))) (node (node (lf 647185) (lf 417827) (lf 4353927054535982596166) (lf 123155772080156)) (node (lf 118209782145171) (lf 17114325167) (lf 69826572574767) (lf 15034081376)) (node (lf 2617548835) (lf 893005) (lf 572024230805094494) (lf 2617548835)) (node (lf 58827026554915) (lf 123709622395033) (lf 3211591) (lf 58827026554915)))) (node (node (node (lf 2483101701) (lf 4228259887) (lf 69825498701855) (lf 3244399)) (node (lf 11879456905) (lf 104465954168998) (lf 57731273269289) (lf 1409103)) (node (lf 10671579283) (lf 13758963909) (lf 508967238281003056) (lf 10671579283)) (node (lf 94569275629700) (lf 62128917192777) (lf 3162371) (lf 94569275629700))) (node (node (lf 1122313) (lf 1450033) (lf 1843297) (lf 1695879)) (node (lf 1946329107) (lf 1392794) (lf 128108541313192) (lf 139650191573046)) (node (lf 1302679) (lf 468418346611163204) (lf 1007699) (lf 1302679)) (node (lf 100617059377319) (lf 1522266157846519826) (lf 3260687) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 7315726373) (lf 126454038577176)) (node (lf 47830836387863) (lf 12953575607) (lf 7584194637) (lf 16107724912)) (node (lf 15100780697) (lf 1695949) (lf 1040507) (lf 15100780697)) (node (lf 468400752277356552) (lf 118761685827734) (lf 3211569) (lf 468400752277356552))) (node (node (lf 1216014783430770704) (lf 4094058533) (lf 131407277777095) (lf 11544100904)) (node (lf 1253401) (lf 9371810785588483047582) (lf 110620845065368920025317422) (lf 16107823216)) (node (lf 11476967587) (lf 13758931085) (lf 572022031244836926) (lf 11476967587)) (node (lf 11611234467) (lf 745555) (lf 3195211) (lf 11611234467))))) (node (node (node (node (lf 1106053) (lf 97318390292645) (lf 745501) (lf 3178833)) (node (lf 1302663) (lf 3355738132) (lf 1071984270166769830) (lf 11274936360)) (node (lf 101715094462613) (lf 4362584112) (lf 140203907735783) (lf 131955757547606)) (node (lf 2751766563) (lf 778319) (lf 140754602934462) (lf 2751766563))) (node (node (lf 10000343173) (lf 7449600047) (lf 105785658223678075989245982) (lf 3187075)) (node (lf 1204243) (lf 106115288719513) (lf 860201) (lf 16107536496)) (node (lf 4093878293) (lf 56630687899719) (lf 141303419347177) (lf 4093878293)) (node (lf 56628003282983) (lf 132505178579145) (lf 3260675) (lf 56628003282983))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 17248821471) (lf 17046757502)) (node (lf 86321931657363) (lf 499741) (lf 7449960491) (lf 117660629778496)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 549504032302579762) (lf 12819095703)) (node (lf 6715398561535624495238) (lf 47834326425623) (lf 3326229) (lf 6715398561535624495238))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 59380205125668) (lf 100066027552796)) (node (lf 10256777044239291965458) (lf 106115691372703) (lf 131957302051020) (lf 123158724870216)) (node (lf 15100747921) (lf 1925327) (lf 1007725) (lf 15100747921)) (node (lf 128105521160357) (lf 14564384921) (lf 3277119) (lf 128105521160357)))) (node (node (node (lf 1335431) (lf 792728653582860428) (lf 630813) (lf 3342675)) (node (lf 927837191354318982) (lf 34638307581975) (lf 860263) (lf 126455112319016)) (node (lf 119309428007063) (lf 1153027620231119024) (lf 140203773485231) (lf 139653010145376)) (node (lf 2751766533) (lf 1827023) (lf 141304358904001) (lf 2751766533))) (node (node (lf 11074183301) (lf 16040468655) (lf 140202833862815) (lf 11275395112)) (node (lf 3422740499) (lf 105565532897432) (lf 62129453998121) (lf 109963377180726)) (node (lf 2080595991) (lf 127008023060679) (lf 9445818464107209818288) (lf 2080595991)) (node (lf 56628540203047) (lf 123709085524113) (lf 3350935) (lf 56628540203047))) (node (node (lf 9740061028098951421956) (lf 11216124826914795094032) (lf 843875) (lf 100065759117336)) (node (lf 10537345173) (lf 69823350956087) (lf 16040943787) (lf 139650862661696)) (node (lf 12953313437) (lf 8560262142083443769480) (lf 974903) (lf 12953313437)) (node (lf 26940786663461) (lf 531476438915268630) (lf 3326231) (lf 26940786663461))) (node (node (lf 112711552966797) (lf 132503030800529) (lf 57731273252903) (lf 10469629980)) (node (lf 100615985504407) (lf 12819292335) (lf 69826572574827) (lf 14362001487)) (node (lf 1008911880251736208) (lf 663629) (lf 2089087) (lf 1008911880251736208)) (node (lf 8560118005452542083208) (lf 15101272265) (lf 3195205) (lf 8560118005452542083208)))) (node (node (node (lf 873787397950718084) (lf 1062946280693858444) (lf 69825498701915) (lf 3277151)) (node (lf 5436219409) (lf 531454995955236886) (lf 62129454243881) (lf 12886310976)) (node (lf 10671595675) (lf 5167980613) (lf 62129856946225) (lf 10671595675)) (node (lf 94569275629730) (lf 62127843418185) (lf 141304291786944) (lf 94569275629730))) (node (node (lf 1237127) (lf 12819226791) (lf 140202699579551) (lf 1597575)) (node (lf 84672462880915) (lf 1556650) (lf 128108608430249) (lf 123157516910646)) (node (lf 6375858207) (lf 1646665) (lf 974947) (lf 6375858207)) (node (lf 96218610196643) (lf 8855446076609906966672) (lf 3162383) (lf 96218610196643))) (node (node (lf 92919001325701) (lf 106114751783085) (lf 6913024035) (lf 13892780056)) (node (lf 30238247673875) (lf 69823216672799) (lf 7584194667) (lf 14362894422)) (node (lf 15101075615) (lf 876623) (lf 7986798679) (lf 15101075615)) (node (lf 468400752277372964) (lf 122060287959238) (lf 3326247) (lf 468400752277372964))) (node (node (lf 385055) (lf 417811) (lf 4353927054535982596134) (lf 126454307012636)) (node (lf 118209782210711) (lf 17114325151) (lf 69826438324327) (lf 15435874383)) (node (lf 6644080675) (lf 14027432133) (lf 572024230805094462) (lf 6644080675)) (node (lf 163830319898658) (lf 1008925627905540248) (lf 3227975) (lf 163830319898658)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 69825364451415) (lf 3285391)) (node (lf 14026940553) (lf 104465954168982) (lf 925801) (lf 1695916)) (node (lf 14698143899) (lf 13490495621) (lf 508967238012370992) (lf 14698143899)) (node (lf 1368103) (lf 53331750363153) (lf 3187075) (lf 1368103))) (node (node (lf 22541129293829) (lf 35737416622121) (lf 6510338129) (lf 14362402902)) (node (lf 1946361877) (lf 12752076954) (lf 131957033337000) (lf 13087801408)) (node (lf 1564831) (lf 468414498119122952) (lf 1007667) (lf 1564831)) (node (lf 127005338443943) (lf 1777861) (lf 3293455) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 132504104607919) (lf 7315431461) (lf 131951596797976)) (node (lf 47832447000599) (lf 12953575599) (lf 7584194637) (lf 17047249022)) (node (lf 12953297041) (lf 1679555) (lf 1007723) (lf 12953297041)) (node (lf 92919941079177) (lf 999917878962077846) (lf 3244337) (lf 92919941079177))) (node (node (lf 1187975) (lf 3422855189) (lf 130857454854342) (lf 100066832859176)) (node (lf 1677901844) (lf 1581121) (lf 110621361578709332567638062) (lf 17046683727)) (node (lf 11476983971) (lf 1062963875027648652) (lf 141304358756543) (lf 11476983971)) (node (lf 15772000427) (lf 14967070875) (lf 3244363) (lf 15772000427))))) (node (node (node (node (lf 1335429) (lf 130304007577771) (lf 794701) (lf 3211601)) (node (lf 1433735) (lf 4026826772) (lf 130857387475110) (lf 13892911144)) (node (lf 10268893321) (lf 4362567728) (lf 132507192058031) (lf 139652339056726)) (node (lf 303139) (lf 909391) (lf 1153061708313116862) (lf 303139))) (node (node (lf 13221568645) (lf 4058562945784431853606) (lf 123710025195735) (lf 3219847)) (node (lf 1543675923) (lf 101717107875993) (lf 7047028777) (lf 17047060606)) (node (lf 10537361549) (lf 1468220762757857351) (lf 9445818464107210014928) (lf 10537361549)) (node (lf 56628540153895) (lf 132506252353741) (lf 3285391) (lf 56628540153895))) (node (node (lf 40133852274697) (lf 62125695639569) (lf 15101272273) (lf 85772107743256)) (node (lf 10268876947) (lf 1564735) (lf 4501501009324950700074) (lf 123158187999296)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 1040503) (lf 14966579351)) (node (lf 8486285992611741450374) (lf 531476438915366982) (lf 3211543) (lf 8486285992611741450374))) (node (node (lf 112711552868493) (lf 132504104607917) (lf 59380607778852) (lf 105563585773596)) (node (lf 87421443301523) (lf 140200686117047) (lf 130307833036972) (lf 126457259802696)) (node (lf 15101075609) (lf 1925339) (lf 1007677) (lf 15101075609)) (node (lf 6789194545579406164104) (lf 123709622509769) (lf 3326271) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 1062946280693907620) (lf 1567305452923486236) (lf 3244381)) (node (lf 1187857) (lf 279253416822489110) (lf 7047274569) (lf 131952670539816)) (node (lf 14564139161) (lf 1614019) (lf 140203773452463) (lf 131956831289446)) (node (lf 303109) (lf 1958095) (lf 141304358772929) (lf 303109))) (node (node (lf 13221798021) (lf 11745452199) (lf 140202699612375) (lf 1409159)) (node (lf 5570224147) (lf 105565532782744) (lf 7047028777) (lf 12214460470)) (node (lf 6375596059) (lf 7896134315035445444742) (lf 9445818464106941382832) (lf 6375596059)) (node (lf 10846928735012546469922) (lf 132505178546321) (lf 3178761) (lf 10846928735012546469922))) (node (node (lf 9740205143287027277828) (lf 11216124835161333678096) (lf 876643) (lf 105563317338136)) (node (lf 10268876933) (lf 69823350956079) (lf 130857723322538) (lf 13423370312)) (node (lf 15100797085) (lf 8560262142083443753096) (lf 8523800679) (lf 15100797085)) (node (lf 26940786663433) (lf 122610110881991) (lf 3211559) (lf 26940786663433))) (node (node (lf 918828891648401540) (lf 132504104607889) (lf 61029808365639) (lf 13892812828)) (node (lf 118208171548823) (lf 12819292319) (lf 69826572574823) (lf 14362992726)) (node (lf 1008911880251703440) (lf 630853) (lf 69827243663423) (lf 1008911880251703440)) (node (lf 8560118009301034123400) (lf 15101272217) (lf 3227973) (lf 8560118009301034123400)))) (node (node (node (lf 1089541) (lf 1433647) (lf 69825498701911) (lf 3318163)) (node (lf 1187981) (lf 531458844581478422) (lf 7047274569) (lf 1597612)) (node (lf 10537361555) (lf 4899512325) (lf 62129856716849) (lf 10537361555)) (node (lf 92370051022980) (lf 62128917192781) (lf 141304291655872) (lf 92370051022980))) (node (node (lf 1368199) (lf 16040583343) (lf 8265145767599913156766) (lf 13422878792)) (node (lf 1220629) (lf 1556634) (lf 132506789159081) (lf 126456051843126)) (node (lf 423372451913875478) (lf 40136939708425) (lf 974899) (lf 423372451913875478)) (node (lf 100616656707747) (lf 6107619411) (lf 3211535) (lf 100616656707747))) (node (node (lf 110511187370117) (lf 132503030849709) (lf 7047241765) (lf 117657945423896)) (node (lf 47830433718291) (lf 11732417495893667069982) (lf 893035) (lf 15033983072)) (node (lf 10537345169) (lf 876635) (lf 7986798647) (lf 10537345169)) (node (lf 468396903785332744) (lf 999917878962077846) (lf 3195179) (lf 468396903785332744))) (node (node (lf 647199) (lf 3691405347) (lf 4353900032388126785574) (lf 131951865233436)) (node (lf 6715326495144419672198) (lf 140200551833775) (lf 69826438324271) (lf 15436734566)) (node (lf 3615787041520735256611) (lf 15906513101) (lf 572024230804963390) (lf 3615787041520735256611)) (node (lf 163834346455083) (lf 1794139) (lf 3342663) (lf 163834346455083)))) (node (node (node (lf 2483200005) (lf 4228243499) (lf 69825364418591) (lf 3309935)) (node (lf 1450129) (lf 101167352037526) (lf 7584161865) (lf 14362706006)) (node (lf 14698111123) (lf 13758931077) (lf 508966138500743216) (lf 14698111123)) (node (lf 30239321546787) (lf 62127843385361) (lf 3195139) (lf 30239321546787))) (node (node (lf 22541666164741) (lf 62125695688745) (lf 6510329936) (lf 15033491552)) (node (lf 1677893637) (lf 4362575901) (lf 1925227) (lf 109964048269376)) (node (lf 10671579287) (lf 468418346611163144) (lf 811091) (lf 10671579287)) (node (lf 127005875314855) (lf 14497120404) (lf 3326223) (lf 127005875314855))) (node (node (lf 110512261243017) (lf 106114751766697) (lf 59380608024644) (lf 139648178307096)) (node (lf 47832446984211) (lf 12953575583) (lf 893005) (lf 13422420040)) (node (lf 15100780689) (lf 1794253) (lf 1007707) (lf 15100780689)) (node (lf 128104447402149) (lf 122060220711062) (lf 3326257) (lf 128104447402149))) (node (node (lf 1302673) (lf 4093943829) (lf 130857454854310) (lf 105564391079976)) (node (lf 13745371906056) (lf 35738356260913) (lf 110621361574202983892762670) (lf 17047347326)) (node (lf 93469629776035) (lf 1695823) (lf 140203773386943) (lf 93469629776035)) (node (lf 11745452195) (lf 14899962010) (lf 3260747) (lf 11745452195))))))
set_option maxRecDepth 524288 in
private def p2288038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ea001c5a9000516962d280028b5716ac0014775854e1dd22fdc3870bf51c662ab87188bfb12dc2fe405787e2015a3d1c48d0f451e7e188879e8eb30a8c3ac44fd870e13f21d1c381074513ee1c384fa89ff0e1c27f4425870a1092210c3850841108e1c28422900712cc401487985e21622116c38f04590186019806087670e241d943b587120ed207cc03501f103de01a80f6839308bc0e441c7806e071a288c38f0a21071601b81c488730e3421c4321861e0c8221bc38d086d0cce1888332865f0c44197433186220cc2407c233101d1d2601a874890ef13bc43ac44d08e91fbe19687ee8b7716ec03d47a180061e842e3487384ea09cc0c485a290e315d428d823f0ae6146c09a82470f6b1ed416b486f81ba0a52272c4e5042921b60de82388b3f167c001486b882217ba434c05303cd219e277857490cb069c0eb486389561182115c09f045521862a0846090bf11842a0828487cf10a41d583e70895217608b82b690b709a412b808c90b307e415a485783f60ad22fdc35909f617ec313861890ab10441ea4853854a0a72428c035006e0a82427c08d109b00d401b82989097140c2c1484983161922423c2e10b0d211617082b4883f107c20e874c9087121c37b484189d2162241fc50b0b0520f610a84cb04190f7619683dc8f6b1ed403d45bb8c3a16ea41dc4d104291f462a387d08e6f09c439b48398a961534359483784e20a4241ac4e30a5920ce16385ef0c8a0b7a418c4b10a0a14ba417c18b0f4520b61388734905700ec1a6482983fa0ad2413c2c5050520960c5828490470b1c15a4775853a0a6c07687748f8b151c3e2482181a60f223a3c4e90e8d0b9617282e30119207e1c58800890b00dc01c84848e831d0425784970d191d063a08682903b18b4257863685f30bdc17c808c90370e3c1c4852e90330e6c28f4817837a143c23f48158a6e0a0a409c0d3102310441ec480f899a080a406c1fb02fd200e0de850708fd17f6136805d03dd104e1db8413078d17be2ad85768b43055c3c9443d8d8e1b0436584d910060e6c1cb854b093a20342b58401087a168431185fd06b2113c230845f030e063c13d83190a8a17ac1dc859b8c4a166c00145a18a9617d42d085ef101e061c0c7800306320ee422f83c7089a0ca2407c54b0f461184194853f078d203629c855f0aba118422f8359031e17f4405c3191013188c2f748078432146a401c6cb09b21b1c2cc849d0a3213a4401843e900b017c0f748038822105c2c086cc8b67188c2d948018a0a11f23adc2a30eb51ffe16086cc8c07180c1ac47fd817a0a0a3fdc19d05411fe613882948fef03740804139827204f415b47f585820a023f9c39d067d1d7614f829d046a1d723f8c6450dfe1e4a3f7c05f06951fb622984550e511fae196847c8fd3036406a87308fcf062c39547e588220f7a3f1c0dd0ab20a4a159c11505651f860ae82de8fbf0c9423b47dd84ca0954046472384961c8c03d47db81ba03f22dbc5b700f51f6622684728faf0e8c03d86050c4a16d23eac1bf05351f4e079829e8fa3153435d47cf8bfa0d623e6c0f107b51f2e078829c8f930b1c14d47c78096040a3e2c5490e211f0e07882a705391f0608381e68f7f12dc2984611836e0a6a2ffc6110b4f0d642d385fe8f7b01b410a474382a61d0a39bc5570e6d1eee2a8855b0f051ee623087b78a7215aa0cdc1a70936075a0cac2db056d001e0ca800703351ed62dd861d0bc91ece26c856a8b83000c061859b0c4a17023d8c2e10b051ebe21383d48f5b0b34180425b84b6023202bc057063a0d2a3d5c5050f5306fc23f47a784de097404645f9875e0232116c09f045a02322cec59d0bf20d623d2c0f10ed51e8e22684608f43189c2cf479f866612d4197479d856e0ff42c4479b8ab615aa3ccc4c10986117a2bdc33d01260cea2bcc57b0a6615e23cbc5370a7a15da3cac50904b614ba3c9c78b011a1e4608a82ef056d1e2e0fc878a8f1f045c05a478d8bf60d623c5c2ed05691c9e17987268f1310a42c2478783f60aea3c2c2ef05390b7e16e82de8f07105c2bb4771856e0aec09e87708f030bc414e477f83f21df617982b48ef706ec176829885d70ba4175808c8ef307bc0bc81f08eef0b6c14e4775837602323b9c2c7056d1dc6118808c8edf0244183476d837e07b23b5c32d07b51da60db829e8ecf06dc0f3476585ce160a3b1c44d091a118a3b0c015061e0c441a542df85be02323adc1bb0eb51d7e0db8298845708ac3aec13d01191d6e17182988eb309640dd81ee8eaf0b8415b4755865a120a3a9c75304be098c36547538d2a09ac352475187e2031c08945d78c4e175a3a7c143024113c627884eb0e9b01ec1ac85b70c4e17ea3a5c1a7093207523a4c13f016603da3a3c4110ae51d160df84828e870594046474189321b9a39fc07b00a216d431285ae8e7b045415b473b8aae11d42a082948b7f17dc2d6c07b0b5a16fa0e4c17d03911ce60aa816901191cde0d382908e6b062c140473380ca0852398c00300f6167c31385b68b47000c2d185a08e5f09c4141472d87be034c149472b84e20a12394c00306b2168431185fc8e4f0bd4046472580f60934391c5b50c4a1762390c2b104251c7e0af814f01191c7625981bf03dd1c6e2ac80dd07951c660d684f108e91c5e1e4854305251c5624e848d0e1d) (ReplayFast.packedGroup 6 0x15da4d3c44d091611824d2c54f10ed268e1c7838d0b012686226848b08e9267e02f81f0827f01740f840f9827e03e21a1c47f0686121a020c0bf0082040a21ec43d0d89026e0f4809b03d9221e3378886846b0c942a8841708e614e42b94231846208d40bf499d831609d405c82849337157426b856a93331f3c2dc85610a8923a622788e8932f03a43a8499581e20f941ed4993858a0a1c14080bb018214f413985a30ad61014206893a9323166c2f58318931f143c17485828edb0a9c3b6498d833a07aa4c5c13b0225262610e821908e9261e2a0873492ff061c0c786d712fd261605d828293070a042a084629303061c2d1497f850602ec2cf497782ba25da4bec5010fd525ee280847e92f3098c3de4977829a02324bac3e307a917e6418896d0bf125ce04880930a3d08b6173830d127a08b24b8c9470ad525be214858b0b0125b628285810292160a4b5c093087d25a647583c68ffb09c43fe4967864a0f1a4b2c2710501258e131852892c305cc140495f85920b2c2da85d90802101c497824c92bb09c43f1495b830e0a0243dc24909ba21ea398c3250799051e0d1819f0e6103de0a380f692b309dc2db49578a860f2a4aac2770529254e0d38951859a154c41b494984e22524180494f89821ca24a6c56b06e6252e20087ce92930a440e68280928f14e422f4945817a0a1a4a1c2870502250605f86d6927f16dc2d4859f0dae02e4141482f89b220ba49ec13b053924ee26b87ce927302841a349378316119a49ac4a11267062c0ea493183020a1a496c2cf05a21d3226ac4d5125924be120887b0e9a24b62ae856a925713cc276874c90e70a1c43982829253067423c4927814e038a492c48b0a9e13bc3ec4877891621da491c0210b812486189845e923f0704150491d873610fa48dc2bf0605245e2b0891689a7134c4594919862e1b5a48bc5630e99245606983d6922714fc239488d87422232488c0dd0fc6150c1e448a583162292487c32307992436192847292170b2c18143a5874a0df2483c22f120d24260c78284920b154c482490782fa080a12dc26d04b5241613882cd0525240e29e857492030edc1dc872884ef09dc13c859e906b09a41d4883491ff10a41ea48fd8ab623ee16685530aed23e62a884170ae523de079876a89e3091418344c3898615121cbc51f0a360e841cb84f091eb0b1c2c348f3865a2002478c223043a0752477c21d0bf523b6227845e91d714fc23b48e98f9e11442d144c7848e23120fac1f5098d239e168830291cb08f4167830091c7093c0ec48e184860c1a46fc0d90201237627685748bff17fc20748db85ce0a7246cc04b067d235e1c083870a31230622888c091ab1a6c3a648d385ce1e22468c2c70605233e2ec824e91030a444408292919b00fc465c18d03b52326036837c918f1bec009800900220052462c2d505a616da461c18b10bd23060c28460917f04c407e48bd8096075a45dc381070e147245cc381070a10fa45bc7a101c922d61c383850ae522c634388b09167136c3e748b18012004c0088616915f13bc2a78572915b134c2278460915700ec08148a981a60a82448c6c31121221e0048886914f0b3c16885a8914b1134248846091470e8c2ce86048993132428848a18d62004c00480110c5d227e35987838aa21e0a433c54f10cd22762d485f50651226e2ab81a70922113423b4899882a106c3a64897808a040a44ac04b095a076a449c03f03ad222e004888a9123004c00880090c55223e3a483d8911b0e5c3a6488b8022004c3064889848a0c12443c0130022188a440c1a3110122162088584910703743624881833e1fa22dfc3830b7e0caa43fc50b08f921f6032820c90f7090426a874c909f17a4398479f84c2094c427478d83f606440db817e8dbb00bc27246db9052004215ec2f105791b6608c81948daf09cc13a85a28567151c3e281c10c39099617882b484ab095413282b28dab105420b86030b4e16e42d584510a89039e073811b01690ace16f82b301191b4e2b58405081a15743e746d183161982367c27105251af60fc81fb0c120232355c5a309be1f3a34bc213041a13840098009032d1a0636181fd00121b0c0fd81fd002218aa00ac643002919a631f86968ca318a4328462f8c621a02315c6330cd1189e31e86268c4b190431246238c56188a30ec6450c39185e31686168c1b18bc306460b8c6e182a31ac38b0f3d0da631d83688bd318e42f4431180720c420e4c03703910cce1c58332865f0e2c197433187160cc2304c63b0c110cae1c1832a86530e0c194432787060c9a1b4c63506d1004e0098368801300241b4401180220da200ac6db00291a5e36b80148ca3194400a46818d560052334c6bd0029189e36a80148c4b1b6400a46238cd2005230ec6dd0029185e34080148c1b1a5c00a460b8d9e0052304c6d3002917a6368801486230c4400a435d86ba0052187c30f002916ae2f485aa8bcf17a42f345df8bd2177a2eac5e90ba917362f485cc8b8b17a42e243598c2e0d6203dc61700f5000e30b80028b4b18742d245f18c3a17c21ddc6230775174631185d08b93188c2e445c38c46170a2fac6230be91806313878c8b3f189c2cf45ed8c4e17b22dac6250b690eee30483ba8b7b18341dd45b98c160eea1acc60106b101ee2de807a8b6b16d403d45a98b72)) (q (ReplayFast.packedGroup 6 0x28e637d84e709a2149451c86c314770e341c782c10f361bfc46885869473134410385250ff61ac42ab8489089a0dfc42386ff0ab628e425b86e104e215143d1845f13ce1e6c0c3827f062a0fec48f865501fa035406e83bb0b4a266251cc6870912113423484bb066a1e8c22f88c1031a28e2423c38d071e211a51cc1a70aae0dbc48f8655132228ae13c893381aa0a523fdc38d071e21e437f8a310d8626c415188a50d0d139e37d86f709ce207c24484b109661b8434389330d860b6c48f8655009604040c580d30ff6075a499c38f071a21e437f84d11461207e1c7838b08f9139e35886f70df60d941ad84e70412081c515868709660e3c1c4852f103e1bfc4af819d07160e3451b82cd0d860c2c48f81f10caa00ec4994a378a9a20da515c36506b6139c37d81fb0d621bdc268808b039607144af85251456268e4d186fe94571bdc37d895f09621b842ad856b145628b616086c294570e2c1c6891f0caa012c499c10101a603741ef86ee923f0d8c1b2835b02ce056437988998816221a43ec14513b602323f0c39b0a311e86252868e852f216c2718212851f0a5c29b828e838308ec18041058382247c082829a8f0f150429a82908d2f204c2bb420b8b3616ba0bcc7a1124d05c6006878703f6082c43e8a2f145624cc34b885702f205fc0c0821309a21294163846902e21f842ad85470bde15d44788a21126e0fe4227836f0bf51f8616387130fc209943658a370d7105c60fd820b10fa28bc515893310ae05e40bf8181094a0b1c234812302e2156c2a385ef116a15d427984ed07f2084c2688a21126e15041b782850c021f3c2ff80210be620243dd889906320cac3f9417190fa28bc1058a2b001a07ec42b817902fe0604499821309a21294163817102461f8451682650e4e023c44486c10d521534138872b0d9e24dc053802111021702499c857001a08aa0bcc87d145e082c51581fb033a05e4106823b126528de160854d129124ce2528932946b0a1c3958a3385821aa2105c20b10ad28be0dc880c945700340fd8a2b0f0e07ec34281710426083434b84d103021a3c24e8a2f0d2228c433f8a2108ce22b42a0836f050a00840b081590d16192420080b9139e2642517c84504ca289a515c23b04aa19fc16082b514530b1c180487d90fa215a510c213041a13440c0846092a7062c347487d801a1e1c0fd820b045621f4109820d0d2e13440c087e1058e254c1788a21144f19fc512867c9443288436586b9144b0b044b24a21892a28a24a9c2c7144a289c38f82ed12a628ac35d86cd14421c42513ca25027a0b1c5138157011a0bb4517895310ce1b24518c2c10f35289e5128a27145f1c4c516c8890d99289e5128a271457219c514c8890d91289e2ad86f90e161b2c4a0865c944b1a3c4d6868c92a71c4c365870f12a61ae2511c1fb056a0aec0a0820b001a1e1c42d887d0d2d133e34582450e150bee1608300846303744fd420b83f600343c3806d00ca004c16f8727057605043c982fb046208dc10584ce90fb07ec006819110fa0aec118814101192886122874a8d2f084c2718696913f227c35a44a78942129c3744a1f89b2119a50ec5330ad51fce02487f280df04a404b806e94370afc1838303050e0a0412188a71433030436b478782321e1a50bc0910205269e255804b112a075c4d38467118208fc18b859f0b9e06ca50ac2dd0571284631886b102ba0b7c5084a1386ea0efa508c6b10c6205343d389770d2607e415c8119024e084c27184e11141283e16385ee941b01a410a4a0b8aee08942b9420185ba080415a4a0983f20832503c119056d281620b88f9087e13b4200888c940716ec2e580e494030b044a149ff8a7a0a024fec99b0f36137c200874c93f7012c080494185820a1c140894113a127e60c481830b4520360c8880c93ef046409449f583fa138428084ce93e704641ff49f1893a14724ecc04502011b7618f86dc939b011c3f9495f87160e3c24046d5870a1b52438c8b510e124be124892e85ff0bfc4af439791760e5a36ec02b0db915462a889cc92570e1c495488d8702223238bc5590e2d24462ac8910883f0e1420f4899870a2262489c555122526ee15189ba905f0a8c4ec4495892a20ba4f7c6fd0e9927b6336874c8ebb270c3ae49eb87d61e924bcc4e312f121a61308868935f16344d742b385661f424bec4b112f9222e34e888a81cf031c0734635807218d2199c03906650cc601c833093cb1bfc00489e492b3011401f895893d307f415d49e7862e063c23149e58dfe004c008861c93c7007c061448f889a123c23049e180c600bc104837c84070b7415d817b0405244e48983ca93bf0b6c14d4869832621a24eec1bf0eab12d43aa49d993b20574172432f80720cba4edc1bb05da0a6a4ecc30d04b225da4ebc0f307bd27561ce843e93a7045c09447df891e11343ef49d1933625324e7c315062e1ca24e6c4170f0614ec1e34145853e051414d49cb8582193a4e4c55b0ae50dde294852f06ee02841d949c785e2160a4e2c02703cd270e01a8037053d27061308053032607c24dfc2610e6526f60df829e81f302cc07c49bb85b60a6c0dd89769373153c16784f90ae9219e2ad8866936f13643cd49b5807607c24d9c5df0c0526c616d830c935f0ba42848582935b13644d349ab8aa623142db89a98836) (q (ReplayFast.packedGroup 6 0x1b0c11d830702221bec1c4838f0006149c2c88a2c8463099c2cb820704ce1b0c11d82fa840f0e341c78208810703a414f404f812a1d32014c04f0b6616a2001c69d00520b0437d837f040e10ec11886070dfe28c41b980030106063c14380c1103d020e160836306ca0d6c202888702b6195405f810300360a1a001c2c10c0e1bfc51883730ab6247c35886fb106e1224088863b07160d8c044808306ca0e341ad859b05060a1c2a0827304ea1b5c0c080030c36174c49d8357080a0fe44438a0b0ae6062c27d8687035e083c10a84b708ee01a437083250d7a275c377493b86fe24ea2f5c6d712b6168a2cdc2c10c0e1bfc51883730ab6247c21d848912be0d5c1fd83f90bde282c2b9859b04fa11642a2459b816e181c37f837f0502150413982750dae166c001861b114e17ac2e984fb11c2118c0d78313063211dc1df832507c21bba4afc37305820dfc4af82810dae24ea4afc37306fe135c2ff80bb030e1ca240fc4d70bfd081e01482c1022218ec1b1808901060d941ad86f30816221c103853d05020604183823b041e085403486bd11a22172103c02909121bec37982c112be1a1c25984b70dee1b8422689e7040e207a4afc02905821bec379837f12be1bdc4e8818b05020a1c3b189a380421b5a4afc4890de60dfc25886e113a2062c4c389e70dae0a0248fc6070dfe226616683028463151c118858b0dfd20de11d83068c0f044437d8389071a0e3c2c5852d0b0e123e11d8a28808b069c14740298912044437d8389071e1b0c0228687096612dc13586f70dc214b42c685910dfe1bcc2ad844d0d0e0d8c1b2835b091e279c34e80290816221c40f88370c0e211e0c98a0c906f0d6c1b183650816221c226854906fe029408b80b501a620dc14281870b46169420084071332105c398483784f615a4430481f86fe274436b828280530d8c1b2835b0052181c06488988053064c01482148c0f18ec04480830c121af40c8820e891f156c103c401089a15241bf89e7040e27444cd856b0dae0a042a2818701561aaa103c56904fe123a022c6c302221bec1c4838f008a081c3794045808a1ac42a686c309121bec42386ff0ab6181c40f8655106e037424486c3008a1ac42a686fb108e1bfc2ad881f0caa20dc06988230ddd20de1bf8295051e276416982d51356256413b81d7003e03fa411c38b071a0f7a40fc91f0d850f161e284768c0f0114358819d034e181c37b472d93ce1702303c38b071e121a0f1c38b071a1cb2022c6c30df60a2448f8655103e1bcc41186ef0a96078c37f841710361eec4e48a0b106e02e420b84890c0e01c402282d7087e178c04a89f903b5181e20b86fb06fe257c06d843f02021004203804b0dc20e8c25886070dee13d4300495f86fe1ed241bc37f112e22fc3da41e3871a0e3c2c681e290471b0c48f865507160e341ea83df07c6034c4fd86e0903f1bec1c48111071e081e2c882068ff70a94292c0f10eed081e3fd852c8223044436186fb040e14942688a3a8463151c4d14125882e1e0c1e483c7051a0cdc0eb411189a2044441182070df612c437084d10222149409286b104621bcc20082070df612c437084d102221224460837f03161184233844f103d08c61c4838d08960f841f786ef04621952092c1251047229437b4125891212c4370882310360d8c1b2835b0ad6247c0b08655110e012c092810290471b841bf86f3031623042308467089e100440fc9cf123e267432a42078222134445282068ff7099c34e4207903e1bda0f0c18b03ad044637d869d0222078441b86870ff61ac410386f7091a152422684d106fe1e8c2b5855f0aba117c1b787cf0046061c39785a3014e208c36748478b1a211a41bc6fb02221a1c34e836303c2081c37b826309a20d941ad87a303020834162888700d20aec08b817f0c111fee10386f704c613443fd8525103615ac3d1818103d20a8c516481b871a0e3c2ad88790dfd1fee131881b0ad61b5616086c3054626c20f0c6fb0d3a1a1c13184d107120e3c36a852f09661bdc3fd81e09037156c4d141e385ce161a0f0c263071e07840f1819d071a1ac441b82c70b0e1bfc518830d0d851b5634386d503c715242a681e28dab067437d869d06c61a1c131811109a20d941ad881b0dfe1e6c16082c50d86221c4af86d50d61257e0df82db0dee0ae4226848d024e288236ac4d10df60d8c34e881b0dfe1e6c16086c30b221bcc1ad8365058a221c292868704c604441388837052a0b1c16982b9022e1b54227895f07160e243d1846108ca1bdc2518313145e1b841a480590c111b561ad836306ca1bec34e84d10f360b1444381110572045c138855b080e1004343826312be1e8c14286f70bf6029c51785730c12005c36a495f8302049c106481b86fe0e341c7858d0b161b0c37982c10ad6266c29e855f080e0a041418603030e063c43c85ab0d62139e053829483c71bdc0df86b083c3078c0f0881a86170b1c3dd4209858e1622103c4b312bd044634e84e70df6134410482071472206c088858d0dfe1e6c185891f0caa1e8c13f88a5020626d43434111840e1134104846909a20dfc36182c1091a1ee422f856b1336063c1b7855f0f9e202445283190d0e0dfc1c6838f0f72117c3cd856b1336061c18986ff0a7a157c43c8283139e072405b80b903d207ac1df81110ca9) (ReplayFast.packedGroup 6 0x153401383630566102c50c8665144718c4511869304be064c034820d03f21b82511c69305c228bc42e862e9433022c159481b837e205617382a30535022e0df808a804f0d8c15985490a96153401386c90d8a1aa40df89dd0d7e275c36384a30a9a1aa4365859909b20e6c28c87a989d2271a013c5490a66009c38486f50f51009e2a68533004e1ad435787a9902a02fc05c82c11035009e1b180270a0a0acc25987a8941b07ac01d833c804f0b042998537050602fc05c82810ad6009c502c7b30e15009e16084011172009a4fdc7b30e0a275e25986fe8f5712cc3d549bb89661414240897707a621e21b2c54b0a920d924dac49d09461ba24d5c4b50905269e08c893a92ef0bc4150436590721c0c0df82f106ca0ada40fc1bb011920561608814871f04a409d809702dd0d9607c82a086c70acc3e887c5037e022c2a3870d0a8e1b3416086fd0a6614dc40f42b38a8e0d8c15986910a961534344867d05ce0d942c7878886cb151c15983630d16102c33086910a9a19f4173867b05d3065408a878b10a2057404642b386c60e3c159836505ce0ba42a686310c110d961b1838f0566163c3c4854b06ca02f40b0867092bf163c4af4827817a209a4afc2e10f11256e00480110026189a49dc0110012004c33444a78da20a021c7c549071e129c48fc7090f5b102c33a44a7871e0f44159854d06c6129c35a87650e15129e1b188b30a9a102c3d684a70cc90e3e159854d0a920d8c48f86b705ce12941c7870f135e2144370491f856615341b183d111661eb425388f794221ae2253c36305ce1d9425389530dd2012c0eb819d115322a408047ad8a6a14dc3d684a512a623ce140856908c122ce2a588390eca1c1243ec389001121de0088013061d1d962c685050ec92186008801310b7002431248238a161d923cfc0bd0cc50ace2a387d106c60acc37584af0096062c0eb819d02020b6c45442b38a8e0f44389854b0e0e1f143e883e3065a12c447b848306ca0acc05b87a687a312ac1c7c535071d0d8e411879f0a960f4434485490d1a0d8c419868e86c70f441b1867e90870cc4419c50512dd20be28284b10a4d20961608282904714cc29b83d10cfe1a1434582c1103f0a0c05f80b9103725044c089d087a31e7c07d82af0a6a15242a5854d0fba1b2436286a9031612941b280b708c6118418984d90d960bc4282829d0b120f441df47dd858214dc39a47ad896223ca3d3c31d077d1e7e2a386910f27151c29b87ff0e691dd601a803907b51dc617c85850b0610d4284808c845b08b43b2475d826204023a1c0b706d91ce610d893e8e4f067416382988e3f14cc3d946ff8a0a11fa37dc18b0cf503de07b83d48007000c43e429780060a5a37bc003144505c600181708de7000c4dd46ef800620ba2fcc0030bf11b86001897684b7000c12d400980060022008c00300211b6e00186da8dab000c3ee46c380061e7a12ac00304a9004e001801285cb000c172422b800608aa17cc00305f11af6001872685d7000c17546b1800620ca34ec0030ee91a1e001885a8cdf000c3ae45a18006168232ac0030f4d18ee00187428c13000c39c460780061dc22cdc0030f250b7e00182de811b000c04644e580061c7a263c2c10d910e3e0c5838d89b211821c5c2c10d290e26068831f077d0dfe16282c10ccd0db618983be804f266c0c386aa804b064c0f58027004a0efa1b2c53710490d8e29982c10f650d6e1b6843e86af092418342098e920ada045c2a313bd022605c80bf0b55000e00186ff0116082436140038006144c2b680890b26022c36184d90f360b140b0866e8113000c2ad808b0d8602241ab86b10f661b5412f869c86af000c26c83570dde151c2ad808b0d8615ac162866f02b20a241c5838d07be034c3a4835a86af151c2ad800301161b0c04487b3058a1a74337825f02b21b5432a86b101ba1b3c16a82d302c22814379408b8582022c358800309b20dfc24e856b0a72157c22f830306de0b2c103c92f060d0226044868680c301840f3408b90361ecc001408980060d8c35880890d86091416088890f5a081c37f40898116072c1b18365038a02243ab86ff00061ac42a6838b071e0d5c421436581120aea1b1c36300061b0c26c82c1103615aa1b1c08903290d6e3b986ce83c7060418984668113078c0444209871a0e3c1708588811302241b18121014a0d6c1b2888700060dfc1c6838f058a135420282090dfe21e43588271050227e445986d2841326dc00141e38006078c361824505820c1a0f1c159000612ac32a837f09ca0e240c082090dfe151c4ce8a1f10c2230442f836f017e167c4c889a7112a131c0f144e589b2000a1c4c655000612ac10486ff0ab6151c289838b06c60d941ad838f0d3a28c43cd86c3058a221c08b838905120b6c438885709de182437b8069090e06740c581d5047613921c4c35b06c60d9400184ab0caa082437f879b058a221c08b869d0a8e0dfc358874904e2078c16388570c12005c41186ef01ba0a540cf83890a36147c276857106da24041e44389839e0402104c38d071e21e4358854d04e208240f1420384060ada1abc1a710ed0bee50c8286846311440bb41c582fa07120f1c1e30fc61bba088c0d30799000e1c7838902221bec00185270a560bec118869c85f7044437d8389071e000c29585270b22)))) (q (q (ReplayFast.packedGroup 6 0x694180822508f121fe1b2887e846b08d436f487f81f6043c09183f1061621fa44ec9c909ea1d340c5824312d6076a43fc2c10d461a7c34c84170306259a424c4190799071e098873082fb05f40e348218cea206e192866a902b1bb41f48670901b1e0c2bc85610ac60e0c182835b101a08f419285fa901b0c141ad843f0486228a0bec2a102fa0ad20e3c2a1056a08bc0e34237846e18d2396c55b0ae9043e08782a70e5a1b3436388d30f8b1b1420b81bf0f891cb608781bf0e5a1fd440a472d8e5a043c066863f054e06fc1bb80030d42203443486688e5b043c39687f5037e205615387c98f920c0a3fac2a7037e0afc331829f101a270c00180e910d2188a3e2c7f50a76208414f472d8246043c160872d019a191415381bf06ee000c353880d0f891cb6469872c8feb06fc3e487828e5b06fc3fa82a701f60a7c4e1829b028a042c4af82c7136a0c0411d81e703020a04143853d0a8209cc13a87830e5a1b8a3fac2a7037e017c25a81ef04761f2418047c590d21872087c10f0d8e1f143f7c40b0ccd1f163e2810f0d8e1b3433f86c1051203ec09183e507e21b1435f8417087e0e740c183c90fea04c43f787828feb02b42e585bb0ab6282a0c1c54307720a0c1408189030617023f7c55b0d991f161bf810f07ca1b1c366830b0715043e08786578e1a1bc434582c10cae1e4e339871f0eca0c1c1818243114d1d964fc82fa8e3f09d44c24657819a1c3434586f106ee0c1c18182430d42229c0b88669002e1b5c39a45378316076a29ac401080e130442485fa815b249c07180ad050511761c1889c821f043c1bf845d0a67102c33c445d88ba1496205866088bb11a4472840b07ca156c518867111f2100420384c109e217ea17dc2fb05010fa60c58a1a876713043a6835707a1043e087869107ca0c2c33d410f87d21a9c0ab810f07650fa623482c107ca0fa4185c0cd06ee05c42d08035000a00dc313830b05410fa634f855b1462105c47c8401080e130427883d086cb03c41b243d1941617ec2b943b39386166a174c10905d10dde074878e8387070c17682a086cb043c174c1570cdd009e1748a190a92153435b80270cb61fec1748a190a92153435b80270cb603c43e28365054e1e021b2c2e90a921a340c587f50d910ba62a680270f260ddc17488390c9a20cc35c816705d21534519871e85d30ba40df83d106ca03c4153829e86cb1e4c1bb83d108520d944198027076619721b2c58f06c90ece01389cb0e3d0ba61bb82e90f26152c013864907d21a221bbc2e90f261534013845d1072193433e87650766149435c858d0a0a09ac25983768a4b153422e879305d219f41d9853309b215ac511881a8767153422e8a330d6a1e4c41c80270c9a0ba433e87650a6614dc3d986b90d260f9428284b304c60a04205856b0302199426883b30a5511763c9845d037e205422e83d10a6a03c42928a288a6b11740df83d10f26009c29989cb0f6626ec32e445d87a20ba401386490d1611743fd867e88bb0b041748685004e192429a85330a6e27ac34184a3132a0c8c14089e70ad6274422e85b30af70cf42bd804c87a31e4c17880270a960f4432b47dd942616123b2c3eb065a017c25a87ef10fe0d341ba88a1085e0f52292c2f10f250f462a582e90d1206fc15387931452184407486270a4e21a434f42e98a6e0ba439a87dd0a9a0b143328a1107a21ae2174c2e90fba1e4c173852501e2214a292c5330a4a1f743c987b311651496174854b0fba0a9429282c502b219c2174c0270f261f742a6864d05d214cc3b287b30cb90ba617382c50c8e0ba432548518012004c4de484986ae1d323eec8490f26153429b87dd03160a04354837f07160bc442885a08feb14dc3fa48498396009c42480270a6e272c14047d183261a9a3c9c7930a8e009c32f854b0e0e1fec3e848d381e2234a3c9c547004e197c2a587070fa203c43c988d30d2128a615381bf053128761d78830942710d40464a0d87a616224fdc16302a2042404681c3053126fe0b181510119258e2598962876703344df8a13076526f6008865084830b24120830092df055c046495f84b61c72293c2a712bd0fa607883e908520f62051c527014614a24afc9c305f21a72477c2c709d210442c348d3854e26f239ec055022608ac01681e685ef08ec29542b3898223ba045c42f0b09009e01382f70a921534045858f0566286446986b685670acc17b808b004e257c39e481b858a199239ec81b1071022e17b82b30fa2022c3e2436585ce161217bc2f7004e1f1450c842907c20f5419883650b160eac225436585ee15241b2871f0e1d0bde17b87d106ca009c299854d10721ecc41986b885ef1cf415981bf06ca009c29b89fb12de141438f82f692df0acc39e8365037e27ec013853712de283417bc283017a0bdc33b4a0d86ca1c7a4fdc54b056614cc4fd4635890e18d423f491f896614142404755830e16aa39ec3650a8e152c38382b3037e1d5437581bf0a6614dc25187b30e261a9c2598263050228743a2818108ba0c8c506436586ca1524263436586ca15345194365804e0acc2a380fb0ffe0d941bf82f787c21dd4214873d0b120bdc272473d8a1e13921b1c73d0119009e1b185490566009c2a686b7123e1bce15186f3006e277a50cc5490a961c0a1b1c0270a9a0d8c50c86b486c7) (q (ReplayFast.packedGroup 6 0x1b940ec8a048a6b017c15381130ea2033c4104517857e0c160888325092e207c06989130ae20c0a0e3c84d0d41043e31f82a702261b9c0ab814b021e1d7a027c105054e042c02786330b961fbc364855b0c660414153810b01960ccc36284170b86044407480ed0d7e076429a404f820a013c15381bf05821f22027c1050c2e0c14292841706fe17bc16782d10396071c06980ed009e0f241e683350a760e0c47c816d060e10fc1ad808f0a2e1f5a0e3c2a7038e17ba182c105054e270c18280ed054e19be0ab87408c2f0414153810b01e205e43e687690662017c2f0c751019e0c422e5c5330f8914d645786ca8a6706fc15380f10f9a1f4c51487690e7a0c42065c2a702f2031406541d980be12dc12d805703b1100e019811283b31de43b040cb854e03c40bc87cd0ed2032c1884111892e0c9408885e0821f0bb404641058a660414087867f03b21fba185c13107910766364810b0ab60764185869483b318cc360828901e20f6c3d281c306460f6435f8411095e15dc50587f30f6a04ac4b7418392d60762082c403021e1a340c180cd019e031c3308617057e0412201c183021e102c06680cf018e100c31182c1020b234408244038dea0fa433a418383061a1408784030d12105c1608534880703c40c1810b081619841ed80390b4219ea056c5cb0159060e205828901f6100c20b81830cda0dfc1b241838806060c1e0830a83070a2407d82c111ce105c34d855b1462060c4e443658ab628c44e488e70307060c26083650791100e087810b080619d4336867101e20dfc47388e507b60c8c196866b095e1fcc4fe44038806042c07882c1077e0f6c18980390b421bec25285e5930e118a087c10f0a6714cc363459d8e3e1d92292c40b0ce105e60788113013219ba087c1790816156c360846902160a24333810f0d8a105c3dd88f9141622bc27a8407080216742d386050bca0b5c0388131087e0f3419283a2821f03c408741ed86e226420bcc1790a4a05e4342810b0582129c34480f103d9129e2ad8417080e10044dc89c911ce13d43a68307034b025421f417981f605e406980f1034a0dfc2058671082e060c1e44409863a00c20d2c2c10349100e185869e834b0c2c0d242e98996256a0bcc499021605e41bf88e511ce102c336855b0ad60dcc20082e90ce2105c44e42e989320f6c19183d9082217bc16382a1033a11e423b83870a820a040c484a70e3e100c1ad87ec83db11a4087417988d2042c0bc810f061505e61608179034b239c47284990d361a7c2ad856b082e0dcc200889c82f3239c47284990d36156c2b583730802204444e410f87b605f401c82ef05da25ba085c2e90d9a1c3408781a507ca1c1c38883f10dd605e438883f10dd60c9424b8645054e034c07480ed02160f2c29f8477033a07b43e8887a83db19140f381ed04b612e20bcc325092e0a9c14480fb081219e415f871f06060b1c14c819d08ee150429f845505060f1c1e580c1083205e243fc3b9014e0f2a43dc61d0d4e21360c881e704a6098404644098c8a10222e4c1bb03cd0c1615381570ef6172417789c301190ba618286c7021e069408482e89043213433442e98e120ba441046e781961b9a426c78d0d4120861f88701054e1b9424b83250e4e19cc15f85e1103f0c0c163857112520a6240ac2ef0ebd1e162cf85cf035d1c9e31f84088dcf031433442e98f860ba4163891b0ce51b8e0ce87de860b043c18286e30822105c36280f107d60cc41ef46e3860a043c36486e301a603c436283f10e621afa371c305021e1b240d282a707ca1b141f886bf092e0c942f0c3c70a7614fc2bb872708ed170e3198409854e2052182c1a50396043c07d83f1060a034c01a80f108120e1420a841b082e1c0c2ad82c10ad60c1c18189b910f60b1c2e1808f0d39170e20d83850e491026027812308121bd426385358ab627243cd88e7141614d2204c40907920f342a1853b07720e0c2b984f50582253414082830b86278a204c6ed0dc6156c16089c91372239c203840109ea27543a64305834a043c182840905820c0c16385c8860b17843d682a7038e0c122f0ca0f0b930a9c0ab87850bc1013e02786f50dce19d415f830711ce0c0c4ea891d059e1c92027c5c907920f3429d83b7070620842bb857313720afc16884f5060e10fc1ad804e8b931b8c33882bf13aa239c18182cf0b91102620b8415070a0a9c1f287030dc619c424b82bf0e3e0c0c16385710532067423a85410506030420487ec8b930d6c45c8671122e16b4201857309ea180a182c1cb0aee15e42b08563070e13bc27c8305087e0d6c04a85c8902b052c0ab877b01191e4e0a5896e8e83276c04646578f1a1a7a2f0c84d103e0a622e4c9b304990ba615382e8846b08d433941c7858e0a720d2c10f034a1b34363855b0d921b0414483e50d8a105c3dd88f9141613d420384010c0217841f882d7038e1afa0d2c1a50cad14ce378868b05821e4c11ac63f0b421a820d2c10f034a0dfc299852507e21d041f288150b920e1c11a86f48b93105c47288e70816101c200889d0ce90696087828901f60694348868d0d0a0b04473855b07ca0fc43448683082e23e419284f5079a0d964a685c901590696091810f051203ec1b2887f0dfa1ffc38887070932060c1f886eb064a0f1c1e587f3083202b42e585bb047a) (ReplayFast.packedGroup 6 0x164204409b813616c40f4488d837e247a3f2c7e5123922263e7855f129921f6183835705fd21ee1f088fe90e7063c4c0485183020c12426c03907be18f2410c0970251207e4f0830480a7014c0c980308f7f086418043af875e1efa3bcc72f0d7115662ac877887cf162c1f348138c82166c35147a58b521e94392481185e20a6a406c2af0539133626682330a21084603182108feb050c1fe84368f330ea413487988fe314142c447ef826a0c2a3a7c6ed0e9914861fe874e89cb14842cc43d789ca001401c862708521e2422483d68fdb21e43ce874e8463203c2c141f783ee08c23f4ca17060d06d62ad88b482ff06d40bf411d823a221a3efc2c7140d1f660b886248faf002c00286508fa7043c2f2c18b0bc90a4e1488293035a06ac3f447d1882e24422a8c6a302e2154431247cd920e0a823e4c74907fd0ace3cd837307f20aca3e2c3730bfd0a3e0ce828e8f4b0b043d247a788a611ca3bcc0dd0ef11e9650089f9017221ca3ccc4e30a611e3e06480d10cd11de64ab87e28ed30fe41db83c6825f0e9c27188c882170374097810b051d1d9e06787a68ecb00bc1874049808601223a8c54305011d064148a0710a11cf606480d10ca11cee3c584e48e67137c22f4727837e0a82097c55312061f8a096c12f025a1e5c14946f78c8225ba373c27f0605145e2ab851687d3155c1f44141804e05021ccc3870731170e2aa85c2820b153c08246e3854a27ea001c9c300051b3e002879287d312441f44697801a213233ec0270ff10dde06483768a6b15543ef437b804e1b3a117c37b0a69071611781c48cdf14f4141461380b6079a2f0c2750505172e01a80f5011916c6129808c8adf14cc272425b93a601b42a8413f896e096c09f808c894f13443d1438f822e0e3c05a443d809612bc0ed4425844211d220ac96b02010ece36b83bb0a890c162cd82690e650aee2cf85b100a1071e048801b127d04962b184150aed02b61b781c6809f02b4366804f0d761ffc386882d0816101c20086790d2209c437e80fb0506242c4b2899b0302063c0c383030d4e0c1c30085c1059208ec17f892f0b9e184c05280ab014e0694389829502e210940ce81b10c3a0f2c02a832503d612dc37540498092051a056c0ad0d8e013c2b786b4818b06044b240ad809e02b435481250c66172c21e80c50816199c3dd82c708020efc15d831d0d2a215c42e830e85771eec16a855b082e282c47c86bf060a0eca062c43d0d8a0aec163840b0cce031434a42bb85761b1221ec3e507e21b1435f832f082e1eec4e4830509d21b2421e84b308f90ece360831307660e6421f43b389461e62182c497064a0f341e3828d11d508de2d585bc815b013c056804f046e04942b78a330ab6102c33280cd077e1e6c18284d10f661ae434986f704c61784317802b042908de1f280ad81f602b41608236815b1abc51986b30ab602b420b84a7080e100416882cf11f20ecc3cd4237859a09c41418951120a246c4b280a7046d0bee2db85a912fe0bea056c8e70d66105c357889f0af20c0429d821d034a0f242dd80ac8c7f01540894617891a1f622f0c193032218ba299c2531411049609286c70d16013c29986b48b9702dc066837f0e5d170e24d832512d1050634b86ce824b05043f7804f028219fc3548125019a0efc18984a5031620b42b48466818b0ad415b80c503fa046443e42bb84e2170a062c0c502e218aa090c2b502420aea1ccc88d09f617ec31083990b59170e14988130bdd050602781410cfa15be1608898828314cc3578a330ab612940c589870ad6135c4a68281146a268c231410589de0412090c1410241154608b89e90021145e0d3849908f21cec191891487d3069c43a436591d2118a062c0c50609049609283650d1619cc36386f107d10d9609287ef009e04941f2840b0cca198433882cd082e22244068550824b013c09286b50d1614cc363412587e20f9402783650d5219fc36286bf095e156c416818b0ad2119c230853f02490d961f2804f06ca19f428b868886cb048c1f283650a670b34299436581f61abc359841714660d9229ac02b064114ce16089488a2f105c47e430581d61e3a0e3c37308cd042e274819d0901032e2a2856f08e9013e02781c7054e1b341828679057e032c0df87c88197013c366810b038e0c1433c82bf054e145c02f853306660c1c11d80cb016e031c06782870c3a06043b340cb80be0a9c3228113131603a40b680a1068e0c7435380cb0c3914ce02f8179854e03c44ca81790ed2178228bc711057e0a9c3758331132a1c1c18182c70dc60a6a182c04f0d4e055c3f84237803e05cc2e041c7809e1a4411b81c70cf108de205870c838f013c3ff81c7066a12940ecc18b130e0a04143846308c209cc13a802103d9071e02787ff024603ec37584af0316261c140828713ce09cc13a85c0821f0a04143827304ea248a082c4750a7222ba065c1b71099013e082810b009e032c31f8533046e06fc36382a7021e1fd43e4410f837e18fc153810f03b203b40e386e6846f06fc31f82a700aa016c14f80e901da19a404682370c21076631f82a7131619ba065c04f0d8e18fc08282a7021628c40658673060a14d407880e901da0ccc0ec84d90e150c1638486e50662145c4ca870081970b042ad87090c7e0a9c06587270e020ccc07480ed060a))) (q (ReplayFast.packedGroup 6 0x9c18382831236086c2a187ef05f509a62d082690e1115462d087090cb6154405e867504d313c413482ad02be204a2a8c66f09e3168438481610cea13c435b8271104e196a278c5a10e121904304878b0d4509a62d0870904d223f434684f10e1e196c320878903161b242c88287017a1f7433a44f18b421c2437a88fd09aa13c436488390cea1014206859d0f9d09a632d85a10e121bd447e82690a261c5445084d9031e061c2b585390abe15743bf845f06de1ca2134c5a10e1223f432d864104d214f42ad8711050602f433a82810aa21a8c0c0856e84d31c3c2d0870911fa196c37a891f09a21a8c13182690cea189605e84d709be1dfc141828704e6063c202872884d319043ec8171108e09a4312491f8b421c2447e856a922b03c43ad89be920710ec2cc46f780b6149a2d0c5a10e1e1c5420586750dea136420086a312061b242638a310f72135438881810316063c0c384070d1a1ca42a8877f027214cc37b865a9207168438789030802102c33a86f5122a09fc0c7818709aa101c0ac87290efe196a48ac5a10e2a1c3c48184d90802102c33a86f5143e1184010840711d202e40ac865a920716843878715081619d426c89030c82217c351818103161a343708197024e14ca481c5a10e1e19be263866f0f6523fe0c9853290a316a4428874c8c33100426a879b0c31218602f82a903e1214643988ac903f21cc3e7477785461dda3ecc0d101921f622d0c81f0d1a1684364818b0dea264c33a88398d461904481436385be227c1b147dd82ba1b8416f88fe85d70bac3ee481f8b421a8c20586750d9209ac3208787032e138c270811910c116fe3bf85bf13a11eb60b185268f0f1b840cb81f9024e084a1d9c027076516862d082fd098d16862d0843b05fa15b4013804f0cb60c0c37a81c70cea245435b8641146213443c388510d45168648a86f50b42196c39c80bd0cea1c4435b82fd0876190435188130aa20e3c41c817100fe0a5c27183a9103e18922d0c9150d6e1eb432085a10d451ce61418273050e03f40818303060e04c4048801b0e71245644c87110f5a09c41838281050608ec0c080b70d4615444fb89148aa31a8c320806900ca01b42a886bd140d245610a84e309c22182103c2c3040d186627f8619080e18020d1c32908ba17cc0d189549223036407e4903913e1b8247fc25d061921ae43583de8c270a9c0db86130a4d23f616284c702c219d2441c0bd10b70b14397483982e20bc4414885d140e216a3c4c2fd0dea19040c584c712ca1adc35189930e7619d20e3c0bd12360a0c18382d1059e09cc14381c702051e1e16686b70dea2804453808f10251a064398a008b87156c4e8887312810bee05e87e905f516fe4398942893f136424f845e88f3152424b83250d0111562df81a714050e4e257854b034e0c942e183e7082611e420c854108aa114c3c38295044a037c1c9477f81721782097c77f0c9e1a540b888390d2a05c4319812f0c5609a608b8788825f062c252869500d204a408c8017133a1b04056812f118211843d184670b3e264447483130b9e012c21e8401077e075c08082190d8e0f8444181b2825f062c25286950d8213642b485650d960a042f2882d0dae0c4c35489d104d204bc363477f804e1a54319815b0f261dfc02747f387f615120bcc05f07ca05e23d7c02707aa1ebc217804e8b7708fc12385ba81d703ac1ed43938fe61d342db83930b3e010c19f48ef861a058c16f48eb8a8a279c399c3b9076e24044e78732840f242c202840d040d21de18e831b10ed239e160863291cb067451b48d38a0a271a464c047020122d60c0875303e122ce06e854d094a062c3f380b9017e0a540cf81a70b3e17cc19483cb0a7e11840f68462808b069c02283e9052a08944ac468181ba156448988ef079909a631988910d02138410982690b3507360e682948e7b0ad426685828a2b1cf40b8864a8567156c2a385ef0aea0c043cd85150565228e20b83cc913f0b7442c489d940e1b6a442c4070f9d1e9e27587a6832f1b840fc8a14805b127450f4007805a02dc0c08885000e227c0cb4885805a02dc0c088850c56032444e48a189b2210a44fc171113b0dfc143488583221a5243ec5150e95210e4ff856a90730344064862a871f03241c74697836e1a5a3f8c4b31001100e01a84028dbb120c2438505097916c6246862489bb04cc1bd442382ca26fc02743e78a960c9424b8476879f1a4c1f383cf0582153434f80dd0d3615b441c890b0876162c3528357048213542dd8615084615ac26e85b111a90f3e16083e705fa1a6c3f885990d42144c18383030dba0b1c17f80d3034a10441ec83df07c60f3a3f8c58b08520f8435283d901a61fc241ec36f08bd1fc634d854d06ae242c12085b704e20a0c4b28295017e02e40b9859e879f0f3c3f8833087cf0f9c349483990721a6c350887d060520e634d869f01ba1b721f3c3e705821a8434d8303060e0b1c17f888503491e26410860687cf0f9c41c82c10d361a4c34f827101ba0a0c05f895d052a259416482cb02e624fc1ab86dd82020c1c181809105920b2c39245b1876e0fe41e444238a76157c21183c887cf0b0418182c70f110af643d83e7108508c611882bc8813064c0348533000a0c7c0298139011901660348058806301a4018883d0db908460c9821080b3) (q (ReplayFast.packedGroup 6 0x14b217dc2c10efe1a044cd85e9110a001416084cd0c5a266c18783bf0c3a17a4188866910f60fb4313860b05f6128c2ff831509be25c2316c5e9016e1ce2266c0050bd228c4160862511321dfc30686230c5e170c39d866886cb09a41b240f781ee0f6a234c4690999071e46981c68c531fc40e3460988d21cf22fcc6dd038d17de3d581c68b7f275c0e345b18dfe071a264c4690991168644681c68217042c0e345518e4e071a291c7d5038d05f6234817c8387070c0e34511943a071a287c963038d142e4af81c68a0f20fc0e345059046071a280c82f038d12ee41981c689731b8c0e344b58c6a071a1eec3dd038d12ce4ee81c6896327d40e34487945e071a242c98f038d120e2fc81c689031fac0e3447f92fa071a23ec97b038d11ee3b681c688db25b40e343d79006071a1dec86d038d0e7640b81c686d320c40e343658e8a071a1a4c801038d0d0e3b581c6837b06f40e341b98372071a196c32d038d0cce28381c68663143c0e343298a16071a17fc501038d06fe0df81c6855711ec0e342698966071a0e6c4b5038d072623484ba834712c40e3416d88d2072207fc4690a21021e24381c6810b12040e3407d88fe071a028c483038d011623e81c6807311a438a40378a0a071a01ac469066500ce23484b8801b11a4198400b8e3a071a002c00d000a002c134854d008a00e402882c111321874138828103020bf41448087006e00cc01a815b06060c1c3eb82ad058e08ec1eb81e701ba07343164051801a0014005862304d2011415f8639098d01160068005001601140b6863302c200e2022c63304d209c401c800d000a002c1418045017a059c314404582c2188a01cc04500720034002800b05560034002800b081619a2022c0450c5a239c4168268808b0034002800b0cd209a4042803907ca18f4315827107e218dc473828305021b9c0c08307039609a401b80330c7208ec17f81eb04920e7404884890c860cfc2598364807309a41388051001a1f5c002800b0cd200e414080450c7215942df40458efe18e4200856b0aba101c40f4039800a002c00686690816188c022863d010a0f8c31b82690a9a239c30680ff034600e432184e300fa0da201cc039006a1f920d1c637001a00140058669006a1384321891d0822213207fc00d000a002c33482690a9a011431e808507c615a403e80ff0c6e08ec12f8267103a2064321407d80fa27cc208842f0d62281a07fc7bd041e07f41b44051801a1f5c022863d010a0f8c31b826900820014005866903021cac14080b90c7200d4426841106b6128c200856900a1024e025886480a323a42304045801a09a43eb80dd0202003413487d712ba0034002800b0cd209a42a687d701ba02141e083f500a20f2420c871b066a011432080930c5a276401f81a2812700e401b89aa808b0034002800b0cd209a42a687d701ba02141e083f500a20f2420c84110e36121430e863901fe011422685510ff218b416383350c720884238873f0122024c28e8643096e0ef401c803306920aee2c285230b1103fe234800d000a002c2d8405184d215340068005001619a4242861d066a03742a183b90fc60a5416380ff082210641e180510202024404982bb038e16c44208912857702141a184e90a0a27c43214051844209a431c85b50b5e03f40808019028e014207fc2690a9a150c3f180dd052a08841db83b90a7e0034002800b0cd2121430e8335079a0ca423681a70356105415d884f0aa203fc00f802108c5154600d801d08c50aee45f875d00320aea278c7a30046117a194c221066a021431c8641065217dc2fa85d50686141432184f1036205cc24e84d308c113c62fa85f7044209a431c89d9033e16a42d5803f0eb90d0e01b8342890b0cd413480dd082e1f4445183c905a60b542a1853b052a23e423884e90c82117424289d9096a18b2201c0bf12110d9619281c6810b003404287d7000a002c33487750c7a09a42a68403016e037431c800d000a002c1df831304e2257405e80bf0172101c20088e9052a0b1c311860d140e0ad40fe8369063618dc251836508be05cc26b86aa89cb16342c244038fb609a2042c00d000a002c33482690a9a0214027840b05570564311408584d209c4006800500160214278828282db0b143114085801a001400584f1016e100c134808500fa0aac0b682a9105a18b2155c26904e20a040c08033016e100c2a8800d000a002c144803702b218ac1558307060608ec16381eb0b0a13942c4455184d2153413887750c7a03ec0068005001619a431c84110aa20a0c140801f06b6102c0c3899b0b8224042b7c0a7079115460068005001613c6162862302b2239a134c631007200dc01a89770c8a0a84163854710d600d401b89770c8a0034005800505420b6c315855b0c7a151c16380390aea13a448d862304d2121c3204269806a00dc4bb864505420b1c2ad85470aea13d42bb841d0f0618e409182690f8a1e6a134c035006e0a8416d88e6838f168438481c704d2059c36444c7933610143978965018202ec0c3840d0e5109a613486a2857b160c2c282bd101e0ad215ec00f0a420ada134c269038e1684384864110b218ea134c5a10e12071c0b282fd098e190416386bd05661c420e3c6f50cb613c436482c104d219d417d87030b421c242a8870f057a071c38842fb817a) (ReplayFast.packedGroup 6 0x954018868b0a921bc4363859705820c1c181803f0cb201d40c582c100621a2c24c81d712ca0a1c0ce86b5016e25dc408810d0a4501d616084990a9207440e78281050e14f42a0827304ea00642b584750b821034202894e807f08f412182c10f4a036c3ae8135079207443a8402985c60954018868b0a921c2c1e080290dca003401f8289132a19640258075033a068402081010206034c05383df116e10443ae85ef0e1a16342be82af053101d6018868b00521b94006803f132a1964025849903c101c608088b700ea01c43ae8303049d00fe018868b0d6a00a4372818b03361d8a014c0310d161bc419a803f01f60614191899500521ad20c2c03f00621a2c378889b0d6a062c4c98234807f00c43458335078212642a48659060a1ad40d3889b064e17cc2f681850ec61e8c0eb8371007e0c620c2c18d030a167c13b8932860b0ebc18287a309a21bc44c98673040a0e3a182c255075e1e8c268870b0d421bc44c983050ce50ebe018818b0d150b8e1d7800d0dca1134018868b0922095438586f10a9207240c588a513ce118c26884df09ae066c35a82e303b6075c11d81a10a5214c42748473064a1c044ca8659133a1ca41fb855f0c761c3432dc3f90ae518ee12a870b0a0618ec1d4893a85c700c434583af0dca062c248844d08c6066c35a854900960cdc32c84730f520b8a0cdc19b066e226a1d7c3af099302dc018868b03160a1c35082c509910ebe12a870b0d42196c1c782670cd20b141d746698cb619641c786a104aa1c2c13380310d160154339818b12890e3e32c83350de21b1c334838f0d9219ca1c7c0310d16124432c838f002e062c4ce88a50502179426f8273132119a616086c68cb700c434583f10a47062c1b6876285c7095438586a1009e099c15282e28997062c4c94029831612443b1872b004200a212ac2550d8e1a8426582c50ce6144644f8636899f09c40c58027133a22542cf8247118a2202265c0310d16129e26c818b1085095601882c10a26133c18342058d42196c102825485d71a8410a87bd05d50ebe02a867285d71a840b8806900ca19a416f889c832f0984129808c82d718f40dd87c10eb504ee1d784a70a2103164d782ea806300c436380c502760b6c1518197127a18bc0b5419780621b1c35082a304be0b6c186852310520314339808102c6025c32c80bd032e1c342c688db0eae03fc05987ec832f031433982c50d4200c4363825f0f3613444988214827700c4363813b0c7a1a84018889f0d8d04ee35a80c50ce60b143fe8658818b00c436386a102e218dc0cb8117024e23fc33440558d42196c0cb84e309c2269a018c6a109961964062813b019a1bd40c9805500d200c40a5853304c2023237ac6a102e219a4373c1170d8720842f4459985e2182209dc02705fa132c32c804f018a1c2c35086f10ce6166410386b5054e0bc43c0878d1022276c36a81bf01da149c4e386690d8604ea370c4d910e6210a263c2a70da90316265865905821b8415386b5018a132c32c86e1054e1ad416084c7058e1b8e13889650dce0a0a263c4cb0cb21b8415386b505821a8437884c70ce605c437146ef858225940c3801f098e1702370c02705fa132c32c804f0d42098c37086d30dca1bbc35a82f110221f2c0ff819d0a6a1c02377c0270dc20bf42658659009e0b0437884c70ce61a840b881570c621b8e42e86690d9e01a429946e1804e0bf42658659009e0b0435081810322064c33486d512ca1ad236ac0e90f011b4e25b899e89970bf435080fb0da6132c0c9838e89970bf407d86d30d421b54385826312f2132c1c7c6a102e20e3c33444cb8d4201a40688847041a132c4fb893a8dab1b5419a86dd893a136416088a10ad6063c0c3853908be1dfc1b789908dab1bc437282c111421dfc26a87b3030e14e42af89cf093d1b4e33986f10d9302f416182830a7a18942b542bd8b1a26bc31b82bc8d7b0f542c3800d006d1ade24e856b0a72117c230840d0da6008c40545fd837e0a8c2fe82e50a451ac611284fc8d470674028469d85522012346c0370b051a1e17181510c0d03ae19680ea8c8300dc2c0463587c60d0a279c2d309e6201c51b417982f200344ca44c98ce605c43c740a3806e09a42c180a30c610b8e18682e30c7908a6076829884230b1c47241ff854e148a09dc4690992084204fc9b1045204ec04f808c8053069c1388027052a1cdc098874b03c2086c048802883f719040a8863482ff07fc0bf4121801e07ec0b881208ceb03e43e6466f910619da002c00512290d8e002836285d70014175465b800a1e1a211c0050845065e00281968cab001443b4645800a1e4a321c0050ec9190600288ee8137001404d413f800a04fa182c005060918f600289be8a170014285422d800a08b231dc0050ee112e600284b8852f001414b4639800a1bba241c005090518de00286e08c6b001436a430f800a0c3a319c0050ec10956002825486bb00141ae42e5800a0b92115c00504550be600282f88c63001435e462f800a1a72316c0050d0d181e00286548bd30014303459b800a166a16fc00505bd0236002808c899b102c33b446d863e0df2220c6a911ee199217dc0050582009c1878311099a187431683bf0c1a0bec2af84010ad61ecc33484d1002a21ec1f6858b0c4e182c3b48325006e11b42c086870882))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc47c404389d21f8201ec4170a9a12bc1c980430f061c5c2bc87970ac6158407080df0522088c0cf804907320d041b785530b1617ec011803c808712bc20b854d059a0b5416980430792150c29d83b9076e0a5447c804903061b0429b41838092066c0a385d903060e6c495836f0681060e12788ca80870b3433382d305aa0e4c257841701ba037c145828d0c8e060c0cd807b027224741ad85d90c3e154c47c833909f614fc26288e30086168c4fc817686731e0c16a88f90a8e105c505833507820cbc17e8967078e0f2414686c30cc212bc0c1819b087e176419c88e28307105c36081828d8719dc2748269010a06f431e46c1882e069235ec2e306191ade42184d70502260c48c85ec8d6b0a8c0df89de8d430b142fec6a70a2219e20c4c189017e1caa0c6c18d112516d62fe85b50d9917f616286a70d561a840c0818b030e063c348825f0d5e1224251849d091a1bac38985fd10c21aec3fe865e8d5f0b142b5853d0a7215742af828308be02ec1b784a7132116d62da86ab893616ee26f84d7058a101438f85c28b6b0b1435081870b761bac22285b50e2516ee16284a30ad614f429c855d0abe0a0c22f80bb094d16d60c58691057e16ec32f80bd050614f42da856a8b771a9c13184b701f6017c2dd86bb054e07c40c0849a8b770afc39780bb0b751a8616288428d3b0c9443f85c08d37020404641db80460084143403d848e00f40ed468b90e60d5c09c4687892e2432014c411072200a2342c15f01190a4e04782928223105c0884673865e0112336c5470bdd18b6316852c8cd305540b4808c8cb30eac1a6444b896e112a329c31f0b0918ee02e81ea8c4b0c340b482de8c33009c439845904ea151405582828c070464361460187fa10aa03bc32d12ea068c03b45ff86320e3e404818480e70bac11d862d06020e3c47a405580e601522f6c0731111170e039881e899701cc26544cf80e6133a2ddc0730ddd16de03986c8888b01cc22245b580e618922d6c0730f49081e03982068b5301cc30c45a780e6170a2cbc07310a10e4e03983928b2701cc399459180e616ea269c07309a5163e03988ea8b1701cc394429380e60a4a2bec0731259012603980488aaf01cc392455380e6245a2a7c07311d114a603987b48a4701cc391450180e627f2264c07313a112ee0398998894f01cc4e7449b80e6264a248c073125d1126039894c828f01cc0a3438780e624fa1c2c07312010e0e03988a686b301cc3a6435580e617fa1a9c07306b10d4603985a6848b01cc300420580e6180a0e7c0730b5906d603985b680f701cc03d419b80e616d20c2c0730f9d04e603985a880f31aac039c8b900e6091437e82eb070d01ce09c8073039e066c10286df0df20eac03c8685030a0da42484079839e1b7c1d5819b00e6062c0da86fd071e0da428086070c5a13441c5884280ef0eac12a8427065a11fc32a834480e70d541a9835100f201dc03985470a96112437e4139870e04e41c183ab00510e0e0e786de87030c140144139870e0e141c1838107c20aec12a86ed0ca61b7c197854b094604e41e681b5067e037437e804b0d5e16843424139894604e21c3c6f9040b0e1c1c084d9040912460da86fc88c70cb44ba4455814200a209cc555070a0e0c09c444b875614c2224c31f0e9d111e2a3857286970d341a58375001101d62a98074888b136435b42938aae0a4a088c54f0221110e1c18454879f072c1e740938936024a096c553025905ae154816a857b0b8415e443b854a1a1a211c55512cd08c6178823082df12dc0b740eb87d603aa040c081084510e61f88766886f10ec2c9442d8876165a1dac43b076910ae21d8438885310ec21b4029889600a20b2c165005105a60b48028829f053c014415382a600a20aac1550051109e213802882cf059c01443e187c200a21fac44900510fce1f9802887df111c01443b1876200a21f6c44300510eb61d6802887570eac01443af885600a21d3c44500510e3e2168028863f10a40144305874e00a2175c58b0051056e0ad802882bf057c01442e38b2200a215dc3ef00510abe2c7802882c30584014425587da00a211ac9af0c6d081624e851880a30cb402841cf839e12a426c88d6839f22e401481cf0d0a0cd40cd86f904d2091437e84bb065e0d220e7c33507060e0425781cf0ca60cec0138313070a0e0c12286fd04aa00a41f78205078e150c0c58281058208d212ac383070a009c12a86ed078e14fc2a1818b11e509de2b4828084ab0f9420583bf019a19b2122c02703690816376842907b2034c07886af06f60b1c10286f91176091411ac1670d810816214858b0d79073e25788d882730f1c29f813883371134013848d02710616131869a82df09ac34e413987060e1c239410d9172101c4a5405593362212027c26312f2211c27089e4807f1ffc2534031917e26a2014c6f10d4200c434582550e1600a42648027021a132c33984b10dea01a44fb8129027200fc49d87f50c5a1c841c4831f08da01541d282bb009e0fd2086c0310d16132401482550e161a8437884cb0ce612c437a806913ee04e401f893b0c5a0e24236805507ca02840b740758aea15cc169841e807f095438586a109c2138c49d4029805200c4345818b0d420954385826700621a2c3788993114a19cc268820505d500a6014870105c6) (ReplayFast.packedGroup 6 0xd40ce81b7134a183435284b700ad016e33d8033078200d4001869900be0a9c36a82f10a4e1844040860c80070e2c013867b0066128c153828902d615042a1827304ea279c2d181dd037e05f414f8003028a20440c080d300b6142c35387b907921a9420e84d282d7009c33d803305120a0c140801f0302061c0be844d0a6a0c94343887f02d505f633d82a70d2a06fc0ff8003058e016c0e081e682f310741aa416585e205f20a9c1cd0371044e175868c82132674250810710c6119c46089910a82100a083c4d9095a26744608937115a100425340f1854a192a076c0af01ba0eea074c1a50a45033e18684370cd102d61f083da810700bc4e24039896e00e2040c3f1063a24e202cc2630da501462ea82048073017c1f9865880171f0c005403380160a9c078829f02f206fa005c65701020a9c36a869f0066020415386f70c860c3c00581e710d2065c17c822880171a7c04086f7054e033c00586450ce1002e34f80810dee002c0df812300570bc415a82b70a420162005c03300560c4c153826300161234226883b08bd00ce04082a7016a00cc38282690d3e00e402881df0326020c3134051810200e404082a7020e059437b86270ce2033c3674039832200e2019c69f006606fc04082a701061bdc293814510d21a5c31340338a2602d4019805f01020a9c293807f0d2e0144263862700c6014a05ac081054e149c03f805b016a1a7c34b89c1020e189a05ac0810a4e016c15381bf016a07ba063c035037d02d6130869e8103031c04086710d3e033405a837702e203b4313819700d20e240c98847041a27dc17440c7821202d2040c08108160aea040c00501021b1205ac2a70f021dec3838547016a01443af82ef0d3502d6153877b016a0aec089805b02a502d629282a70ef60ddc0ab86cf011a20543134081854e020407480c70226026405a4081804e0afc153824f01da02044ed808c849f0a9c12788d10ebd093e31380510c7d0596293840b02c9077634383e702d7088c3c24107854e03a40b580c7016b041c05a416b8a92131c040410782361dec04640cf84a6172202cc46910f100e6309826d0a4d0016002810700b1001600287590c79001635a8039054e077c0678005096e00d421c83f1132e05ac1a381dd02c60b941da861106b9077635a8005006a0fc41a382a7075a0b9414d416b854e265c01c864302f6058c17282b4819f033c0ee816b049e1eb430e424f807206443d686a682d7077406786b5001a26540b58039049e189c0c8869e849f059c35a82a7022107760b5816700721eb40c986a70d6a00e40c9800d132a0a9c088869e819f03a4067416b8072077c153808302d6182c0c8869882d700e40c98698819f1d6c31e405980720a9c0ee805b05ca0a62028c0c7019e189a01cc25902d500561608039049e1a3c00a853d0ab61a94028828105061c4c35c8181016e0bc402c84cc802b0b0401c825d0dd2093c34784c90ad61a940288809080e1ae4146829508b60054500865c852b18644c1428d83b60c6212ec4a3080e15ac26b86b70c321122127c1cb00720b044a9824f10860dc426b828103b61b5c2f64039807219dc35280510d72057c2cd4039807216dc32e41d382ca054e0a9808c807300e44da80e703a500e60ad8038849f1a3c3d085e48073014435c86770d4a00e400a80e78936063c0c380e6807319dc265868e802b122401c805f054e11ec4cb8193032200520e9c15b0ced04f618f84550b0204f4286808c80a31a94138805105821cbc14086e3016e06040c3818f12a60b1c02c867701cf16ec357405982e2217400a8069081227dc46381fd041a0ae408a819680a3014438289b50f4200e424486a504e2121c0e9865d00be016433b82bf0e5e0a0405d818110e610e400a80e7032e07ac0ce81bd011a023c33e8a3701c20b2409c41d38d4a074c33b8059858209c43978281016e060402c86e70029074e15f87fc80a326d41f18489007226d41a180d300a2067433e41b9837201420aac05107ba0674069867c825f00f40b040cb807a032c32380dd120a199c0b48155011a227c33140cb807a059c333837f113102162b084c280930b34159403d882e1eec16a82d30196102c2038401087e0a5404281590cee0124368803c8093102c3dd80cb010a05642a6841713920b5416984070802198c31e81f9087e0a5433b825d09d20b1c02440858f760b3416a82d30a9a09c406580fb082e102c2038401087e0a544e4833909d20b1c33386cb025e0e2c322867f04c607e4024c28d077900f62a68417139213a420587bb007a1984024866b049e25ac36081a3010a074a19cc28105061e6c00f84c1040a171406180ab0add0a5620b83a1052a154c47c40cb88161eec16680cb0c9e191c0ae83630c95012616982d5082e0124209835b0671032e2a68417139213a43dd80dd019619f41e68325033a0c8c04343418a2a191a0c1c12f0ccd032e20b80dd082a0f34024c41703060b4c16a845d009211ac23880ca807b00f4330425984b218f2146c54d082e1eec0c18049091a032c146847107990ce620b819b125618141d1843e849f1eec20b854d049d02160ce828d121e021214ac35b12550a4626084fa8517066c467424f834e126402480cb0307150c14583c88197032c14a4049882e14fc02483c681970f1406540498a72)) (q (ReplayFast.packedGroup 6 0x12a400186930736146440c821d0b52100401e831501c2113c27f815186a6187a070c31709b212a400186930a9a206423080e1123a000c349854d0786159c138854481c30e6c28c821d067e25cc0e8804d0b5e066c070884881bf113429a8325093e06ac3d38313062e0efc2c982bb0796104c06f84a6816b117c476844d09fd02ae077869f01f6000c349854d04e204bc3978281003e061c0a886a7016a06740b1840b0cc6170405380aa82c7000c349854d01de1a7c13884a3025e0a040a886a7030e1cbc00f80b7105a19ec19a832f01f60aec1df831305d6077c3148663064a02ec105857a82a3061c251855b0f36266c22c858e825f000c34982c5032a0e2c331812f0d4d03be1f28335094603bc0a886a509b207b41df8313064200b424f8017030e14e435787b30cc605641c5415189460f9419a81ed077e0c4c0a88231049a093a0a8c4a3045903be1f280ef03da0efa077c36b06be0cd425183e507820c4c1bc8375045a08c40b186a5049e05441ec83d501de0034303852d055614c20b1c4a309b2127c1cd840111da113419d81850bea0caa0a8c24f02c605442154163886a26bc0b1808c849f000c34982710d2a0e2c07388251132198c0ef86a68463000c34983e5094609c42a6825904621044132819504ba14e429d824e84cb2474352423180061a4c19a83d907aa034c191800d06f60cec163839b04621a9212cc42d049b102c0ac8662846300dc2c4422d82b6039c33141ed80061a4c05b80cd10b6198a055c6fb0b7e061c0c58195004e02ac34f832507960ee40f640ab889a061c0c584a3032a000c3498271004e1cbc0f680b7049a02ac32583e506da093a05ac0b5032b0b140ca8662816b1bec11680030d260cd451b867d058e034c118800d0a6a02d434f423185d600dc134858706920c7c197422d80061a4c138854d0506070412e88730abe01520f6c0030d2609c4141801f024609342e041df80061a4c138828103da08b40ce81df146d08b62df86fa83db1a6400186930a9a09c414081ed003e02dc0918497045a1a7c0c38231034e093432585c107ca02ac1df8313089a093e2a2856508bd093633d8003079e08d434a4231892e09c42a68281003e07042d1840703ae17b42b58453098211d2116c01f00061a4c2a68479064a21fc2e081730a6907b611886fa82eb007c116817302ea194c0f64231800605840ad8695079e192a116c0030d261534329869f08f21a72114c0030d260f8415d869f08f2192a0f6c3e70d3d077e163868c83af15742af81848033006400f81d6838309e427340958a36025428c41b981ba19f20cac235071505ae2b9857505aa108204fc4af117901060b086628007010416d80028083027c352800305fa01043a9800305461af40ef800281e30b8c225404181e20104353867b094a1bec265866302d6156c0ca856904b906560b0800282d715a40a240f181e2000c252848d02d503c602086a7013e03c43cd82c50cc6000c3d186f30df503c602086a70ab6000c013879b058a1ad433d86fb01e2230405684610ae6150422783f9050a0d5410288f90112070434f40f18cf61a9400186fb118202b423088f10a82113c27d85fb050a1884200808905c610ec325409f80821a9c001802705fa0a24289849d09b207b435a867b0df6218c49b8195015a150418984e9050a02dc1df81ff086e06e432580f110a6027c14d41ff84aa0f8425e867283db156c00182fd0512219c27788af026a21c428d85190436025604a8522832b156c01388708083010400182e70546184400286f30f02198c20582af0ca603e41184041832a010435280030cf607b444586d90cc60646206819083db010400183670d4a19ec25582e7092a136426589370a0a0ca4331836f055e16243c881b9085207063fd864a832b000c0ca81c103bf1bcc20586628383000c02086a5032a0dac1b082e704ca241c14d80f1037319ec37d810989b204220cac36100060abc1738653032a08b413282a50ce9064616284050b3a13540c2416b8d6a19ea020c2bd0007010400184a503160e2c2f28281050e076c139827509961702020c0030d2a12940c5838b0bca23840a2828103b6012c21e8273047a0e1c3ae83028007000c325816b0d32128c1c5899b0efe01043d988a109b214e42af8187094e117a020c2890d2a000c325816b0d320e2c02086a705e2009c3bf86810c36266c251867b0d4a01c40be8977032206dc2d08037141a0cba0dbc44d08ea2624110830082fb067443a81be80e305f427e4041804e1dfc340861b0c1e17744cd84a301ce156c4db879b0b4e137c20783f907f615cc50585ef09f60e0c2268423060e0104048854504e601c20b5c3350006192c33d869505120b0436e86a5096e1dfc340816b037e0644183821b06050696175836883231774001864b0d2a0c1c181824d058e0244454416b804e0b043bf86810c36266c19a86dd091a11340a2818f030e167c2e7816b08ea13a40be84fd060e1e6c2d3823b09a20eac295417d844a0874180416b835e08843df408188e611dc11181ae80b71dfc3c2827312c1000e33d82a70d2a000c34c805f0716016c0df81cd03fe123c0f7405b871619ec001869900be0a9c34a848d00b61a9c0408145030220dc0f341458502260c3dc827304ea076c0f6408180be0a9c4cb80330782) (q (ReplayFast.packedGroup 6 0x102c3cd864709a2000c18182c7059a19341a08171140e1d0412d806d06ba11b4050859a82b3056417e89ca82b3000c3cd84d102b2191c18182c706821d040b8860304b601b4328838907de11b20b5c55b13720b3c15941598d561e6a09ec4d9093a0e6c09e821d0a3105562a48616828718b4001413f913e18f209ec4a9103104de20c830a826708142f382d6820f0e6c12283590be60cac19f8091020d04be1048634825b20a4001410789b22062082c267000500a62ad8519005215ca077c799000503a60e6863a8127097c00140758a920c94239822301021e142e983b900f60f2c099896680df08942124041844206ba007c14f0d09000e02080e9001e1a54037869902b2192c03a8003020e1a940ca86a6800701bc34c8041073612a4001869300ea09c4074800f0d2a056432580930806136440c84010a3203dc10e89110206011c291406f808201bc34f80030d2601d4007869504e20b1409786630d4a056432580dd01de100c26c840101fa03de13f80b908c2101c2a740ef80de1a7c03a812f093a1a92020c04100e901be1f180e90006003c34a815900de03bc50382b5056e04543a483d902c218dc21582330f6103be0078695058e0b84353855b0006050434940e9827a198a037c07501de0414007869500de1a9c2c686a500ea000c34981590c960b8442e82b701ee1d24191832d07b2124c226889b135a1364208871904fe100448880e9025901be082800f0d2a000c2b6813d0cc605640378309056e0544447406f801e1a5409b86a500de04f4331814306ce27cc08c8a070862080c16e813e8287003c34a806f027a198c00186930286195444583bf071202dc064872b0c1a06040bf86368287080431b413d858a01d2037c67b001e1a5403a82c500de198a09bc56d020a144c21b40d9926a070400c824701b104161e0800f0d2a000c349854d055e0b8c35386a50ab604dc2448105065a073433d84d9027a13a40a185ef058e021c00181c50569050e1968854827b15cc2ba851b026a0fe42c8861502d5041624480030d2613bc09e81a7020904f62778489001e000c34984d910ce0b541698094826f04dc007869505c61a9415786a7027a0c8c492413d826e0f54007869505c61a9415786a70ab610444574137801e1a5415786a70ab6000c349854d09021d1c0aa402f85aa00ba05ac143085101d60018693016a1a9426a827105060a0400f8075066a003c34a87b3088a04340c3855f0cc60dbc2c581590172192a05ac51300061a4c138828103020a0c03a81370d4e003c34a86fb0ea612dc430864b017a08d43314075826e1a9c09e80750d4a003c34a858d05c21a3203ac1370d4e04f434c800f0d2a000c34980750c9605ec15780b50a0e0ca4163858112ba0c7c34f417b80061a4c34c872f00ea192c05c84d504e20664140413d8d3204dc35380030d2609c4007869505021cbc0bd84d5027a0abc03a864b0172066209ec0030d261a640bd84d50e5e09c414081370d4e01d432580bd017204f40ccc10d04ba05d60c3855f094d04f6001869300ea192c23c869f016a08a409e817482f7000c34986990e5e04dc353800f0d2a1a942c6807503be1e7c325413780061a4c138854d0263156c3cd84d709be0a0430c84590fe60612086c4d9093a25c2007c2c1060e04c4001869302f60b343538199048619ec1e7864b019a0924352823b0a9a266c03a8699096e04dc1f8805f021a1cbc4b28873001e26340e0419980061a4c4cd817b05920b2c0cc87b309b2127429c855f08be0dbc46a419980061a4c0bd82c9059620b42ab417b80061a4c0b1c2c10dc504de1d582eb0f2a074a098c66300061a4c10386a50816246c16382cd0d4e0bac346848d01cd04b6249839681b309c433e8a37026206d409c85d70b3e21cc0fb402f81b204b420d8136803b0c64010801d0205003e00780030d260604017864b02b20e2c4b2402f877e0c4c001818101f600bc07b8763065900be34f83bf0c8605ec0018693056a0b1c4ae400f877e00bc007819880df024c03781590c9501be34c81cb0df6000c349872b016e09c407d88b30d3e0f8c1df831306360c743b1806f0e920d0a049c1cb02b2192c0498160820b0414208851682a3050c300410780061a4c0a882710a9a100c251803d0ab609742008569020d054605c814781aa03f2083c55b080e153c2a284610eaa16f2070c54f0975024e001869304e2100c251867b0df620b402581e1133a024c08388df033e167c0a386a50be62734097832a81bf174409c40b580ea192c25180b50d4a1364020899b0f661ee43bf85390abe061c253849e816b000c349827100ea192c2a684a3066a02d406f8041858a01041c540df89be135c201877f050217ac22c85c303ae1fca05ac64b01be093c05a869f025e03842b5836f128d02d600180b507c2222c1c0831f0d4e05843cd80ef858a198a070c0030d2604bc4cd856b0ffa157c1aa40df85d60b8c3538a310d2902d61f084270f920f62055c0dd0e6101d600186930a9a02ac35284a903da0cd4077832f0d3e136406f80b505760efc189849f11da14e407084e90a320e541cf80750d4e0cc40e940e1808a021c25e81bd03a502d600186930a9a03bc34f80ab0d4a12a40f680df09b203ec01e839b1032100428c821d01c2136425480b511da101c0a840e189b2) (ReplayFast.packedGroup 6 0x2c00f844d091a1184278845f0ad621cc18985ff0a76029c1df833507ca013433840818cce0b044cd8039003e1134246808101c6117c1b7835481c700e404086670582266c26f83548103002c33382c1003e113424685490abe0fe41fd854504fa1d8c0a2831308460efc1f08670807302dc005c667003e1134246854905821cbc14182871336199429e854304e609d4368818b031e1ecc439859f0cee01c422485c70b9e0c0c04082c705a20c8c089864701c6002c01c804c8227007c33382c10e5e0a1c141899b0a7a1ecc038827510e60c0c06dc7e9070501362a4881b0795012615a82b703c2047c08d808d0462065c0338214803f199c013801f06fe266c1408965114214f433286770ad60dcc0248489094a128c330866b0bee06fc259867900fa19c4274857311f205e2024c281114219dc14380b712ca199413a82730a86150429e899b004e05144c1833504ba279c25383130b820fe41df83e10ce20cbc1e383c906ca0cdc06d86610a6e238411e85ac803f012433c801f08b61224333818b093a128c36886770cd608241bf856b0a7a0a0c09e8665004e0e742d88483033a0bac0e08873036d012600f845b1462199a00fc66702a60dfc00f8187031e1994026813c803f199c397801f02a6009c02486e30cf20b1c1648187009a19dc0898137036d04f633081bf030219dc134820903d20a9c323877f10e6186c0c781871336076c0bb80270ab605ac51884fb0cb601e209bc5d110e606c40e0404d804e13643d9899b021a14ec2af836f0b160d5412285ff0efe04f41ab85a9073604dc026415383961b4203dc55b0a8e05ac168857d00f60fe430f84fb0ae503ae0e6805f02a603ac319419f8b1a1ec20bbc67905d6071a001c00306fd03660c5827108a2067c51b8177043e036209bc3070606086c09b81b481cb124418340e187d221f43d140c7850a1d0c49b401b84f609fc16280030c8e156c01382fd01fa040c00d80e10cd6101c02380c708020392063c55b007a105c06387ba81cb034c0e582fd01ca15142a780d50eee11020e7c2a30539039605785bd0b7217342ef85ab039e0d44072825103e605cc16984f7044d038613f82c50cee000c3238103003600ec07e827b0302041401382fd096e07c40c382a30802110420380cb01aa21cc2d280e083b3086414541d585461ad414e87a301a609fc07e41b9894a03dc461410984920232078c18b0211031e505852880db17f4366405b835e016c205867900da02260fe86cc80db076c02dc05b0d9a0b8c08285fd017a095a02dc05b0dd60c1c18182c701f6144c04480bd0cf204b4503814f001e00240f0806d0485022610d87c7020622fc023855680b7009c07d83350756022402d83c100ee1234226877f028a06040c58187031e1a442cf82090be6173c193847308ee0204274819d051214bc0f482e30559022619a8489096e0764348405b80b609541d58089017a19e40b086cd0fbe0c0a044c72f0d760a1c0818181031600ec3488209069a031c0f5405b8e0e09541d5805b011219541a78259115502261d582ff08fa06740dc86bb037e1a44252818b0f72075426882f680b71c1c12a83ab004e144c01a848d089a0d341a2803b062619543b184bf0316061c0c7877f0206040434880890b3e088410480dd0c42173c078805b06061b3212cc0b7077d095e39782870d76062c31282a30d21076e3bf8681036d075e17e8271088106de264840703ad059642585830b0a00242848433011904fe15b80f902c9039e0c082148153005434740718316061c0c7844d091a009c13a86d70b3e186c2e7830300b71ac402084748027009c24682c1133611344b28763050e0a040ed827301521b5c073861b0b8205140388687036e055423a833700b60c0c080875d11c2110a004c01300110046160850300e6088429683b10c62160a004c01100120bec3284003827e000a02cc059000501ce039800283f707ec001404f809e000a090c1210005065e0cb800284a7121c001424f8962000a126c50f0005092644f800280a7014c00142478a66000a04dc09b0005090e14b800282e305c40014025804a000a11cca21000508d642b8002846725e400142318db6000a116c78b000508a62cd800280c7018c001422584ae000a111c253000501a603480028427084c001406d80da000a035c06b0005019e0338002841f083c0014215842a000a110c4e10005082e13080028413098c00142038f420056105865d0412005436586b50d72080c337421d8ab20c8c085420d80f21aba104c2090cba082e00a86cb040619dc2058166841315241018677058a0824098879b093609d426f84d7080a170a104c0150d96080c33b82c508161c4c1578599040619dc05e8778840f0b1c14982de840707f4100406580ca000a100c0150d9507f6288800283f30b8418641f789d207b611c81e183f2000a0efc223044a28da0e9c13509b9030e2e280c283a30834001405781d60cb402f81cd02a6015c31941938326000a019c6a9006619fa0e2c56111b906be35087fe834f100420389ec8337191c06e8670803300640e085c0833307f400140b58f3a02d42c4404d8a32147426985f50b660cac19d833f062e024402641958142193a09dc4b70276060431d417f89c6000a0bdc83500050566175831f0c81028617e89cb02b2)))) (q (q (ReplayFast.packedGroup 6 0x4041c8882a8017002c16081da80170044412800b00590046160899b01f60bf429e854104e609c43d9856b0402134426f8011050e02f41aa83f707f2005c002801305d600dc039852d060a093c0044017804e0b0414380bf0ad61ecc0b5866d0ae60b4400b88e1070d005e01382c102d60a1c05f877f0d020e1c30d8291060e12340488145020201bc45b4011858214f42b5827313361dfc0c7827d0d0201e41fb83f90022001406d866c80230b0429e856b0316134417e87b3040209c44cd856d05d601c401b80a3002201cc29683051161002e160802713361dfc09182fd0502100c0c580930a72156c2af8005014e0d541b7845f021a128c2468017040201cc0ac82eb009e002c04582290d59029e0c380788127266c2b584df08b21fcc1aa408b84e203ec16082fd105a209405c890b0502060404580dd0d120c1c181868104360b1c09c868b011e080411982eb02c9022e1bd82c904e20b0414081871216209405f83870ede040202bc3f100ad02265038002810b156c47c4081804e04c203ac119000501be29a84a303ba01d406b88c880db1544406406b832e064c0e8405f830619fa02dc193048d013e1d581a480930fac02f84b708fe0cb407587af0695008e0e9891c803f01bc09a80948037102c1df80cd0005001600f865f00b61c4c0028271035e006c26c810d0ad622841418023062a157c2ae81870172162a00fc049003e1a42024c04f009101560b88002809f16d400180890b6a000c06680050b6a000c0d781cb00aa259437180a902e20604163885d0c3a01a44fb804e80ab06bc002840106ae090448584d5080e27ba002c055000a102c0014005800a197c35d81570451001600286cd00aa06bc0ed400580aa007c35d8691000a197c02d8437081618e40014055803e06bc024865f00b602a402a86eb0efe1354450810d02ea1eca02ac01f0092197c02d80a9066a006e36e801a809316d401fc15b000500b605e8002803f006c00f865f00b600b4389401f803616d400f402d85fa00fa00fc0fb05fa1ffc0c584a5021e260a00dc5b500d900660b08002802f123424e80370151002e244848d093a129405483b1006e14ba001c0190cca005c3688661000619dc24e800b092a136401688c110c60b6c1b78541018e0a14010801b0972191a00dc99d0b3e26442e7809f087a08fc0d94019800619dc24e80170da222b4330802700161f9c07080190c8e26740c4802d01b20dbc0788991003e133c33c4019800619dc00b86610da209c424e80190cf2032c33883e509b2031a00cc0170cc21f9c0018677093a03ec01386d1115a036400c819d01c2002c00d84850c79006e00b86610fce02dc00186770da203840168313077e0aec1f283f1086e0cbc2fc40178006002c00b8647055207ec0b3863d010210da00bc0030cee127400b8403031e15041c640178016006c16382e105b6005c33c8665019619c41f0855b0281006e00d82b6802f000c33b800b0396009c24e82fd058e0b8416d82df0cf2199404780cb005e07140928271040e28dc1bd867101a6035431a866b0736005c26d83590352162a015c4ed020d006e001800b00361ad4151829b012606ec0678781016600aa00dc0fb0e92199400d80030cee002c04980490cf2032c33883e107b20f6c1fe8521064608c4058892506860efc189822f06f2039c01640498006002c1578609003d006e33280030cee127400d867909b2100401c8049122202e407b86e100a901260018677001621140cc81e109b210040e5849d05fa025427480b50b121e7421a8521110e0234052836b011e165a01cc1df0a36086410d8a36803703ec3a48665000619dc00581cb093a0bf42b680cb005e054433883df07b20c8c1f1866b0736273426c801789e6148c28f40038016144c0458679049200e415b866902a20124001864700d6198400b8569080207543328749019600bc33883d907c619ac25180f700361caa00bc06b0cc201240018647007208d415b85130016005c042840280d7002c12486690092000c323808b0cf2156c2a3851305fa129403580bf031a233444b803103b101ae02480030c8e002c12486690ad210040dc404980160924334808b0cf2156c024825d0cc21b4425281448093022c33c855b0ad6134401c82b5033208d415b800b0492041405382150092188c031806b023a0232053c039046a0adc289800b0302064c14080858c46075c05981ce8073002c16f816900160b7c04782db0cca022c33c85470072074c2ad82c70aea077c09c837b0a26075c09285010006191c0d380ed0109022e0538037091a13a404586710a96113423a819d00160b84062866513be0a94151813e818b029c01b848d09d2022c338854b089a11d40ce815510361424005858d0ada0bf413883e9035a06ac330826b02de191c0cd87e3080604ec046812b05b2178c07e80b90b45029e0cf800a8117002c170800b0b1a1a342c184e902aa0c8c425808b110e03141d4826f014e198436888a50ec61344189853103920f8c04c8346814f002c135858d014e212c071842f018a221c0fc817f01de019c0f2821481c7139400540a785c2002a040c1e1108900e600582c705c217bc33c401f855e1214334400b8072020433382c103b6191c2038401036e007c246800b0aca0974026c6190289002e33382c11336) (q (ReplayFast.packedGroup 6 0x340298289096e09541d582090d8a00d40df8253009e017401282c7012100d600185470ab611342468035068a0c4c3b1845f09a2135c26f852b09d21cb423a857302e61074028804080a701dc246844d096e09541d580030a8e0824027805d058e04b4029832308ee0674150802501e60154188405d8006151c39684e9001e06ec033405384aa25d41a284270ca9003602180a900ba00340358003032a11340058052801b003413483e10006151c2ad8065002a23ec16684110e5a0f6427480d3051e01f2032c00d000601940ca400d800600341f0855b00e6005442a88fa80e70f84001855b0d520f6c0a087490ee501ae134832f0006065405d806b002a0b34085406b8006065413486a904e21a8c05e40538a8e1afc36286a9064a018c06e805280cb1aa444183d7001d017602180a904120174035848d0006151c2268195001a156c1fa83a707aa019416382ef05da02ec3968577011a13e427a808f01d90176054804300ba01ae0df820900d3013c007833300cf0bb40f6405d8006151c246800d089a08242ad805d00ca0b1c17782ed0e5a15dc04684e908220ec404b810507fe0ac411c4065800611340ca80bb00161afc027853500c6003c0ce81f680bb000c1f0806707aa10441f68427088e13a429680d90201014e1e685710ab1010e1248668806f000c1388403089a12340408401080e15a43d180f708be061c0a38990805b02bc07e4027945603540d888c901bd000e00180cf081603d200ac00b0c99004e08b86be800b0304065808c8007000c00580030186033c00280130232005424680370912009c32681bf00f9009e00a820905120ab416081b70582009c3978a25030221cc08981e88027005410480130086013c26882c1005a0512021c2c1108615ac0c78407080214e42ae80e080270054104801309be102c26882c10d6e00b60c080ee802704642058055068210041608843030e266c20387b70302063c2c5845f014a0c4c0298650800b000c06781190a26240c24e84d90582210c086856b01ca063c2af855d080e19342ff804301c5000e06180cf00061d4c00a80c901f6102c002848909461afc01680130d520ab40f881ef04220262002c40b01f61d4c00a80050d7e12dc016840100261aa4156805d04e222d413b401381d6022400988910caa01940bf83a480bb03ec35482ad04e222d42018060805b017400940058816011400280eb0112004c448817f075200b2002c0fb008a100420382ad000901162b4856504b9001607d80270d5209c42018335081601840c08005008a05fc110800700ea0ffc208808b01561b12002c24f000901863dc80f710bd001601b826904e2009c0f881e9033a06f451b80bd14560b1c362854f000a117c03f808b062602344488065013a041a022c215041e0194034816d00c1000e06785131206127406180c9004e102c00186bf008a01cc07580e3045a0264274801301fe05f410580e8808b072c20386bf09b2100420580fb093a1aa415682710072100c022844d08be17fc2ae84eb01a1011635480fb039a01ac3628463065a04bc03c804480d7072c3f180bd058e067404c80a3013613a409580948007033c205805509b21274061839b0a3213a407186a90146029c0a480930006023405a82b100ca01ac31540c9809e0324327411780921b12044c07301110426005867e8187030c0058116803b10042338461080e113c1c7801c8187045c061864902120322072c7b302c6157c20382cb01c9030e08b811b019d008625282c10316210c26b84df0e6a0a1c4c1840104ea0084102840b0185046e20580f08233102c0644117809e017a08ac49d0405033e02780ce822706740e0404f858a013a04cc0550326024604c862a80a701a40298247012103be0778214821f009c13d85670a890426161804f881a126c0c3818f080a266c2c5804f0bc1041e0bf837c820b03640bd8006820305fc00340f1894a0b040c5800b0fa5033e06780cd01e1004e009809181220232077c013012203ba064c0c1019603c2062c0c50192042207ac0c5019203c6009808c817b15344374091812202f415b40ef80ca0232076c41f09be20f205dc00b0d89026605a82b6801315044f3400780122242001c2c7146e06741448091011a000c162849b10b610144cd818f030e02ec106400380ca0304001822b01320ab402f800703cd03ae039812c81cf13a404a40c7864a0cf205fc0bf018e18aa071c073014503862ff845e81a313642038401091614641d0848b0a36113401380391342092c0d585db0bae07d4122405b81a202f405a8075024218ac034805b019a023206dc455019e023206cc2210285034606685e8800704a400140cf829e000a066c15f0005032e0a5800281930534001406580ca000a034c0690005031e0688002818b057400140c182ae000a05fc0c9000502f608a8002816f049c00140b5822e000a059c56d085902c62b68594800b162400240a78b020012051c5830009024e179800481230bd4002408b885e001203fc435000900de01b800480f315fc002407385e20012038c18b018d01be22684f080c71554343405380c6014a007c00f0005019e07a83af07b1013e06080bb0b1500b6033837d03c6085200bc07f032e018c0c98214802700140f0877c80230f8c0d18463065a0d0c20880d3087e) (ReplayFast.packedGroup 5 0x3406280050306008406280050016060a002c0c5001a000c0098025032a00a401380050d521b2c08a803d0d8a015c00786be805328c433f400580060314012819507ae0012013ca310005004e0628003004a065401184d901521344251845b144e000c00680b3049a13a40428013144a1ab402486b2804b0314000c00b00021aa200fc003001a11342a3848d0ab6100420380230ad61e8c03780f7030e043c018801f088e17bc50584f50265008e00684070802000c2ad84d7008a15a4026818480130024201401f801a000c20b802d046d006600684070802000c2ad854709b2135c02283d10d0600340018411082e118c3444001800600342ad8547007a09c42018001089a123401b85450102100402287a301ee061c00f400184e200340008401080e006422d82768033128c001800d04e2100c01e855b0a8e1e6c00c818704fe115c2a2801f828e08da00cc003001a09c4201803d0a8e1cac05c854f0766119425d85f106310006001800d04e2100c017803d0a8e020400c80010802101c2b480610a9e061c439801e8003000c00080d5004e0b4c1bd401984e2000c040800d08061004203856901ee01840c38018803f169425d4019828e00562a7899108bd003e001800d09b20e6c2008039080e008c0158518801b0034007804f01e1003e027803f0086013c00a8003001a065400783e104aa1b1435f804b00321fdc2204019801a010c0c58003032a003c12a86bf013e067421e823b002a0f84362899d003201a4365400f809e010c00680150d96129402a80bf077e0c4c00780cd126e08940f085e909a202dc109401980961294001844d00c614d406384f503420c5c2538315070a10742114015801a1294001855b0316151c0e5851309b2064424a88ad015a218c1aa854107f201c42b984e903fd0036001800d002a010c33f84d91461005600a80030032002c0504019801a127400184d90ab61ecc1628019032a007c12980bf001e033410b8223037a078401286a9055a00a41f086c512ba0b1c16a80e7077900a61df8083061e02d42f44025804a0f840f081c305da03e415c4025837e000c28980b1058a12742a384d9005213a411684b5010e036c1e98411141e01b200cc0030ab600343d982c50031007e0018547093a13642ad844d09de219c00f88ae801b0054006864900860422006c00d002b013c01f400d8006010c0548209001a0cd41d584b7004a014401a8041032a02ec00a82cd0439014625b83ab066a082403b80350083000c246844d0a8e156c00a88fb059a1cb427484f50a56134422f806f07f20dbc2ff4035809e016a012c0030086065400580a90086))) (q (ReplayFast.packedGroup 3 0x8ac39681eb125609a43654007800600343cd84070802007435f8187031e09fc00a80fd01a6035c31a86c4800b00340628003032a017c0df855b0912128c08a847d0d7e0014008817f0d8a001c3c180750ee5002e06280010006003c005819500461234006800b00420b0426f84d709b2000c15982c700f6023c3178018801f000426880c509b208040078005818a003402f8003016609342748333018a003402f80030a8e021436282530e5a0b1c2a885cb01e6005c31540018006031400980011462060a000c013000a123422680c5001a000c0008a31032a1aa401e86c507ca248400d4013800a003e2468022800b) (q (ReplayFast.packedGroup 2 0x340c1805f000a1e8c0c0800700660a9c20b8111115e1afc02c86ca800f000c00f8194800b0314006805f0306000c2ad8001051206fc00280330782105c22384e90969001600080c5001a017c0df800b0006156c2a381950802101c3cd8005000e002403080f7030200c407e810301a600ec023806d058e) (ReplayFast.packedGroup 0 0x4f0006002c518800b000603142ad80010512))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2288038 : (runProg 6 (evenMask 217) (s2288038,get4 s2288038 0) p2288038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h22 h26 h28 h33 h44 h46 h50 h58 h60 h62 h64 h80 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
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
  have u106 := (R (R (R u122 (R (R Z2998 u90 90) u114 114) 122) u124 124) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2288038 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u93 Z1064 93),(R u62 (R u46 Z2332 46) 62),Z3668⟩,⟨(R u71 Z321 71),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R Z2643 u113 113),Z3986⟩,⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2833,Z4140⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),(R (R Z3258 u123 123) u125 125),Z864⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1146 7),Z2404,Z3825⟩,⟨(R u80 (R u71 Z369 71) 80),(R (R Z1393 u89 89) u123 123),(R u50 Z2660 50),(R Z4010 u22 22)⟩,⟨(R Z647 u69 69),(R Z1761 u114 114),Z2890,(R Z647 u69 69)⟩,⟨Z921,Z2031,Z3321,Z921⟩⟩,⟨⟨Z156,Z1191,Z2466,Z3930⟩,⟨(R u26 Z457 26),(R u62 (R u26 Z1513 26) 62),(R u37 Z2703 37),Z4068⟩,⟨(R u71 Z745 71),(R (R Z1844 u44 44) u164 164),(R u57 Z2927 57),(R u71 Z745 71)⟩,⟨Z958,Z2170,Z3412,Z958⟩⟩,⟨⟨Z189,Z1220,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3960⟩,⟨Z512,(R u93 Z1583 93),Z2783,Z4104⟩,⟨(R u80 Z800 80),(R u101 Z1892 101),(R u57 Z3116 57),(R u80 Z800 80)⟩,⟨Z1001,(R u106 Z2250 106),Z3608,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1109,(R u46 Z2344 46),Z3701⟩,⟨(R u71 Z331 71),Z1341,Z2647,Z3991⟩,⟨(R u80 Z579 80),Z1639,Z2841,Z4148⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z1988 71) 101),(R (R Z3263 u123 123) u125 125),(R u26 Z878 26)⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1161 71),Z2414,Z3896⟩,⟨(R u1 Z395 1),Z1437,(R u60 Z2664 60),Z4035⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z1788 u3 3) u33 33),Z2907,(R (R Z703 u94 94) u110 110)⟩,⟨Z928,Z2053,Z3325,Z928⟩⟩,⟨⟨Z160,Z1202,(R u80 Z2480 80),Z3940⟩,⟨(R u106 Z473 106),Z1558,(R u101 Z2729 101),Z4074⟩,⟨(R u71 Z751 71),Z1867,(R u60 (R u57 Z3001 57) 60),(R u71 Z751 71)⟩,⟨Z969,(R (R Z2193 u44 44) u171 171),Z3425,Z969⟩⟩,⟨⟨Z290,Z1224,Z2594,Z3967⟩,⟨Z522,Z1588,Z2806,Z4110⟩,⟨(R u80 Z804 80),(R u101 (R Z1904 u69 69) 101),(R u62 (R u46 Z3178 46) 62),(R u80 Z804 80)⟩,⟨Z1018,Z2256,Z3613,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1125,Z2382,Z3746⟩,⟨(R u7 Z340 7),(R (R Z1363 u28 28) u155 155),(R u50 Z2651 50),Z3998⟩,⟨Z592,(R u101 (R u65 Z1698 65) 101),Z2855,Z4161⟩,⟨Z891,Z2011,Z3310,Z891⟩⟩,⟨⟨Z87,(R u71 Z1169 71),Z2421,Z3906⟩,⟨(R u65 Z418 65),(R u93 Z1487 93),Z2679,Z4040⟩,⟨(R u7 Z722 7),Z1814,Z2911,(R u7 Z722 7)⟩,⟨(R Z940 u3 3),Z2057,Z3352,(R Z940 u3 3)⟩⟩,⟨⟨(R Z164 u3 3),(R Z1208 u22 22),(R u57 (R u50 Z2497 50) 57),Z3947⟩,⟨(R u106 Z484 106),Z1563,Z2753,Z4083⟩,⟨(R u80 Z790 80),(R u37 Z1873 37),(R u57 Z3011 57),(R u80 Z790 80)⟩,⟨Z982,Z2203,Z3501,Z982⟩⟩,⟨⟨(R u7 Z304 7),(R u57 (R u26 Z1239 26) 57),Z2613,Z3972⟩,⟨Z529,(R u93 Z1592 93),Z2813,Z4118⟩,⟨Z811,(R u37 Z1911 37),Z3231,Z811⟩,⟨Z1022,(R u106 Z2264 106),Z3637,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1135 7),Z2389,Z3820⟩,⟨(R u80 (R u71 Z365 71) 80),(R Z1388 u89 89),(R u60 Z2656 60),(R Z4005 u22 22)⟩,⟨(R u93 Z635 93),(R (R Z1734 u33 33) u42 42),(R (R Z2880 u64 64) u184 184),(R u93 Z635 93)⟩,⟨(R (R Z915 u90 90) u114 114),Z2026,(R (R Z3316 u124 124) u126 126),(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1177,Z2432,Z3919⟩,⟨(R u26 Z443 26),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z2694 u114 114) u124 124),Z4046⟩,⟨(R u80 (R u71 Z733 71) 80),Z1825,(R u57 Z2923 57),(R u80 (R u71 Z733 71) 80)⟩,⟨Z947,(R u57 Z2080 57),Z3385,Z947⟩⟩,⟨⟨Z183,Z1213,(R u50 Z2548 50),Z3953⟩,⟨Z499,(R Z1577 u29 29),(R u62 (R u50 Z2764 50) 62),Z4094⟩,⟨(R u80 Z796 80),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3015 57),(R u80 Z796 80)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2219 u105 105) u123 123),Z3545,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1251 57),(R Z2619 u179 179),Z3979⟩,⟨Z541,Z1598,Z2824,Z4124⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),(R (R Z3235 u64 64) u191 191),(R u65 Z840 65)⟩,⟨(R u93 Z1051 93),(R u46 (R u37 Z2278 37) 46),Z3661,(R u93 Z1051 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1072 u69 69),(R u46 Z2333 46),Z3670⟩,⟨(R u71 Z322 71),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R Z2644 u113 113) u123 123),Z3987⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2834,Z4142⟩,⟨(R u26 Z866 26),(R u37 (R u7 Z1971 7) 37),(R (R Z3259 u123 123) u125 125),(R u26 Z866 26)⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1148 7),Z2406,Z3854⟩,⟨(R u71 Z370 71),Z1425,(R u60 (R u50 Z2661 50) 60),(R Z4012 u22 22)⟩,⟨Z652,Z1765,Z2893,Z652⟩,⟨Z922,Z2034,Z3322,Z922⟩⟩,⟨⟨Z157,Z1199,(R u80 Z2470 80),Z3932⟩,⟨(R Z462 u42 42),(R u62 Z1516 62),(R u37 Z2712 37),Z4069⟩,⟨(R u71 Z746 71),Z1852,(R u57 Z2928 57),(R u71 Z746 71)⟩,⟨Z961,Z2181,Z3415,Z961⟩⟩,⟨⟨Z285,Z1221,(R (R (R u50 Z2565 50) u58 58) u178 178),(R Z3961 u22 22)⟩,⟨(R Z514 u3 3),Z1584,Z2795,Z4106⟩,⟨(R u80 Z801 80),(R u101 Z1895 101),(R u57 Z3117 57),(R u80 Z801 80)⟩,⟨Z1005,(R u106 Z2251 106),Z3609,Z1005⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1121,(R u62 (R u46 Z2345 46) 62),Z3703⟩,⟨(R u71 Z332 71),Z1353,(R u50 Z2648 50),Z3992⟩,⟨Z581,(R u80 Z1651 80),Z2843,Z4149⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 (R u71 Z1997 71) 101),Z3298,(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1163 71),Z2415,Z3898⟩,⟨(R u1 Z396 1),(R (R Z1442 u90 90) u124 124),(R u60 Z2665 60),Z4037⟩,⟨Z705,(R (R Z1791 u3 3) u33 33),Z2908,Z705⟩,⟨Z932,Z2054,Z3327,Z932⟩⟩,⟨⟨Z161,(R Z1203 u22 22),(R Z2482 u110 110),(R Z3941 u22 22)⟩,⟨Z477,Z1559,(R u101 Z2736 101),Z4075⟩,⟨(R u80 Z785 80),Z1868,(R u60 (R u57 Z3002 57) 60),(R u80 Z785 80)⟩,⟨Z970,(R (R Z2194 u44 44) u171 171),Z3427,Z970⟩⟩,⟨⟨Z292,Z1226,Z2600,Z3968⟩,⟨Z523,Z1589,Z2807,Z4113⟩,⟨(R u80 Z806 80),Z1905,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u80 Z806 80)⟩,⟨Z1019,Z2258,Z3632,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1126 u94 94),Z2383,Z3752⟩,⟨(R u7 Z341 7),(R (R Z1364 u28 28) u155 155),(R u60 Z2652 60),(R Z4000 u22 22)⟩,⟨Z596,Z1712,Z2859,Z4164⟩,⟨Z902,Z2022,(R (R Z3311 u124 124) u126 126),Z902⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1171 71),Z2424,Z3910⟩,⟨(R u65 Z424 65),(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2680,Z4042⟩,⟨(R u7 Z723 7),Z1817,(R u57 Z2919 57),(R u7 Z723 7)⟩,⟨(R Z943 u3 3),Z2059,Z3353,(R Z943 u3 3)⟩⟩,⟨⟨Z179,Z1209,(R u57 Z2499 57),Z3949⟩,⟨Z493,Z1571,(R u50 Z2754 50),Z4084⟩,⟨(R u80 Z791 80),(R u37 Z1879 37),(R u57 Z3012 57),(R u80 Z791 80)⟩,⟨(R (R Z991 u28 28) u148 148),Z2214,Z3505,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z306 7),(R u57 (R u26 Z1244 26) 57),(R Z2615 u179 179),Z3973⟩,⟨Z535,(R u93 Z1594 93),Z2815,Z4119⟩,⟨(R u1 Z814 1),(R u46 (R u37 Z1913 37) 46),(R (R Z3232 u64 64) u191 191),(R u1 Z814 1)⟩,⟨Z1036,Z2267,Z3644,Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1137 7),Z2392,Z3821⟩,⟨(R u71 Z366 71),(R (R Z1389 u89 89) u123 123),Z2657,(R Z4006 u22 22)⟩,⟨(R u93 Z637 93),(R u106 Z1749 106),(R (R Z2881 u64 64) u184 184),(R u93 Z637 93)⟩,⟨(R (R Z916 u90 90) u114 114),Z2028,Z3317,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z141,Z1182,Z2435,Z3920⟩,⟨(R u26 Z446 26),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z2697 u114 114) u124 124),Z4049⟩,⟨(R u80 (R u71 Z736 71) 80),(R (R Z1839 u44 44) u164 164),(R u57 Z2924 57),(R u80 (R u71 Z736 71) 80)⟩,⟨Z948,(R (R Z2086 u33 33) u42 42),Z3386,Z948⟩⟩,⟨⟨Z184,Z1215,(R u50 Z2554 50),Z3955⟩,⟨Z500,(R u93 Z1580 93),(R u50 Z2765 50),Z4096⟩,⟨(R u80 Z797 80),(R u101 Z1889 101),(R u62 (R u57 Z3106 57) 62),(R u80 Z797 80)⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2220 u105 105) u123 123),Z3546,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u26 Z1293 26),Z2626,(R Z3980 u22 22)⟩,⟨Z546,Z1604,Z2829,Z4125⟩,⟨(R u65 Z843 65),(R u101 Z1938 101),(R (R Z3236 u64 64) u191 191),(R u65 Z843 65)⟩,⟨(R u93 Z1054 93),(R u46 (R u37 Z2281 37) 46),Z3663,(R u93 Z1054 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1103,(R u62 (R u46 Z2339 46) 62),Z3689⟩,⟨(R u71 Z327 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2645 u123 123),Z3988⟩,⟨Z575,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2837,Z4143⟩,⟨(R u50 Z868 50),(R u37 (R u7 Z1973 7) 37),(R (R Z3260 u123 123) u125 125),(R u50 Z868 50)⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1149 7),Z2408,Z3866⟩,⟨Z387,Z1426,(R u60 (R u50 Z2662 50) 60),(R Z4013 u22 22)⟩,⟨(R u46 Z671 46),Z1773,Z2896,(R u46 Z671 46)⟩,⟨Z924,Z2049,Z3323,Z924⟩⟩,⟨⟨Z158,Z1200,(R u80 Z2471 80),Z3938⟩,⟨Z467,(R u62 (R u26 Z1519 26) 62),(R u37 Z2716 37),Z4071⟩,⟨(R u71 Z748 71),Z1865,(R (R (R u57 Z2929 57) u58 58) u185 185),(R u71 Z748 71)⟩,⟨Z964,Z2185,Z3420,Z964⟩⟩,⟨⟨Z287,Z1222,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3963⟩,⟨(R Z519 u3 3),Z1585,(R (R Z2800 u114 114) u126 126),Z4107⟩,⟨(R u80 Z802 80),(R u101 Z1896 101),(R u62 (R u46 Z3166 46) 62),(R u80 Z802 80)⟩,⟨Z1011,(R u106 Z2253 106),Z3610,Z1011⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1123 u94 94),(R u62 (R u46 Z2349 46) 62),Z3706⟩,⟨(R u71 (R Z333 u69 69) 71),Z1358,(R u60 (R u50 Z2649 50) 60),Z3994⟩,⟨Z582,(R Z1654 u94 94),Z2847,Z4152⟩,⟨(R u50 Z880 50),(R u101 (R u71 Z1999 71) 101),Z3299,(R u50 Z880 50)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1165 71),Z2418,Z3900⟩,⟨(R u1 Z401 1),(R (R Z1443 u90 90) u124 124),Z2666,Z4038⟩,⟨(R u7 Z716 7),Z1799,Z2909,(R u7 Z716 7)⟩,⟨Z935,Z2055,Z3328,Z935⟩⟩,⟨⟨(R Z162 u3 3),(R Z1205 u22 22),(R u57 (R u50 Z2490 50) 57),Z3943⟩,⟨(R u106 Z479 106),Z1560,(R u101 Z2742 101),Z4078⟩,⟨(R u80 Z787 80),Z1869,(R u60 (R u57 Z3003 57) 60),(R u80 Z787 80)⟩,⟨Z971,(R (R Z2195 u44 44) u171 171),Z3430,Z971⟩⟩,⟨⟨Z293,Z1227,Z2604,Z3969⟩,⟨Z525,(R u93 Z1590 93),Z2808,Z4116⟩,⟨(R u80 Z808 80),(R u46 (R u37 Z1907 37) 46),Z3211,(R u80 Z808 80)⟩,⟨Z1020,(R u106 Z2260 106),Z3633,Z1020⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1128 u94 94),Z2385,Z3754⟩,⟨(R u7 Z344 7),(R (R Z1365 u28 28) u155 155),Z2654,(R Z4002 u22 22)⟩,⟨(R u93 Z628 93),(R u50 Z1724 50),Z2863,(R u93 Z628 93)⟩,⟨(R (R Z912 u90 90) u114 114),Z2023,(R (R Z3312 u124 124) u126 126),(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1172 71),Z2427,Z3914⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2683,Z4043⟩,⟨(R u7 Z725 7),Z1818,(R u57 Z2920 57),(R u7 Z725 7)⟩,⟨Z944,Z2061,Z3382,Z944⟩⟩,⟨⟨Z181,Z1210,(R u57 Z2503 57),Z3950⟩,⟨Z496,Z1572,(R u62 Z2755 62),Z4088⟩,⟨(R u80 Z794 80),(R u37 Z1880 37),(R u57 Z3013 57),(R u80 Z794 80)⟩,⟨(R (R Z992 u28 28) u148 148),(R (R Z2217 u105 105) u123 123),Z3506,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z314 7),(R u57 (R u26 Z1245 26) 57),(R Z2616 u179 179),Z3975⟩,⟨Z538,(R u93 Z1595 93),Z2817,Z4122⟩,⟨(R u1 Z821 1),(R u101 Z1932 101),(R (R Z3233 u64 64) u191 191),(R u1 Z821 1)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R Z2274 u124 124),Z3645,(R (R (R Z1044 u5 5) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1139 7),Z2394,Z3823⟩,⟨(R u71 Z367 71),(R (R Z1390 u89 89) u123 123),(R u60 (R u50 Z2658 50) 60),(R Z4007 u22 22)⟩,⟨(R u93 Z641 93),(R u106 Z1753 106),(R (R Z2884 u64 64) u184 184),(R u93 Z641 93)⟩,⟨Z917,Z2029,Z3318,Z917⟩⟩,⟨⟨Z153,Z1187,(R u46 Z2437 46),Z3924⟩,⟨(R u26 Z452 26),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z2699 u114 114) u124 124),Z4066⟩,⟨(R u80 (R u71 Z739 71) 80),(R (R Z1842 u44 44) u164 164),(R u57 Z2925 57),(R u80 (R u71 Z739 71) 80)⟩,⟨Z950,(R u122 (R u106 Z2157 106) 122),Z3388,Z950⟩⟩,⟨⟨Z186,Z1217,(R u50 Z2560 50),Z3956⟩,⟨Z503,(R u93 Z1581 93),(R u62 Z2767 62),Z4102⟩,⟨(R u80 Z798 80),(R u101 Z1890 101),(R u62 (R u57 Z3110 57) 62),(R u80 Z798 80)⟩,⟨Z999,(R Z2221 u123 123),Z3547,Z999⟩⟩,⟨⟨(R u71 Z319 71),(R u26 Z1296 26),(R (R Z2641 u113 113) u123 123),Z3982⟩,⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),Z1606,Z2830,Z4130⟩,⟨(R u65 Z849 65),(R Z1957 u110 110),Z3247,(R u65 Z849 65)⟩,⟨(R u93 Z1058 93),(R u101 Z2317 101),Z3665,(R u93 Z1058 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1106,(R u62 (R u46 Z2343 46) 62),Z3690⟩,⟨(R u71 Z328 71),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R Z2646 u113 113) u123 123),Z3989⟩,⟨(R u80 Z577 80),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2839,Z4146⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 (R u7 Z1974 7) 37),(R Z3262 u123 123),(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1151 u151 151),Z2409,Z3868⟩,⟨(R u1 Z389 1),Z1428,(R u50 Z2663 50),(R Z4016 u22 22)⟩,⟨(R u80 Z680 80),(R (R Z1787 u3 3) u33 33),Z2906,(R u80 Z680 80)⟩,⟨Z926,Z2051,Z3324,Z926⟩⟩,⟨⟨Z159,Z1201,(R u80 Z2479 80),Z3939⟩,⟨(R u106 Z470 106),Z1553,(R Z2722 u181 181),Z4072⟩,⟨(R u71 Z749 71),Z1866,(R u60 (R u57 Z3000 57) 60),(R u71 Z749 71)⟩,⟨Z966,(R (R Z2191 u44 44) u171 171),Z3424,Z966⟩⟩,⟨⟨Z289,Z1223,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3965⟩,⟨Z520,Z1586,(R (R Z2804 u114 114) u126 126),Z4109⟩,⟨(R u80 Z803 80),(R u101 Z1901 101),(R u62 (R u46 Z3168 46) 62),(R u80 Z803 80)⟩,⟨Z1017,Z2254,Z3612,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1124 u94 94),(R u46 (R Z2351 u42 42) 46),Z3745⟩,⟨Z334,(R (R Z1362 u28 28) u155 155),(R u50 Z2650 50),Z3995⟩,⟨(R u80 Z591 80),(R u101 (R u65 Z1692 65) 101),Z2850,Z4158⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 (R u71 Z2000 71) 101),Z3300,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1167 71),Z2420,(R Z3902 u22 22)⟩,⟨(R u1 Z402 1),(R (R Z1446 u90 90) u124 124),(R u60 Z2667 60),Z4039⟩,⟨(R u7 Z720 7),Z1813,Z2910,(R u7 Z720 7)⟩,⟨(R Z938 u3 3),Z2056,Z3351,(R Z938 u3 3)⟩⟩,⟨⟨(R Z163 u3 3),(R Z1206 u22 22),(R u57 (R u50 Z2493 50) 57),Z3945⟩,⟨(R u106 Z481 106),Z1562,(R (R Z2748 u113 113) u125 125),Z4080⟩,⟨(R u80 Z788 80),Z1870,(R u57 Z3010 57),(R u80 Z788 80)⟩,⟨Z976,Z2201,Z3500,Z976⟩⟩,⟨⟨(R Z296 u69 69),Z1228,Z2606,Z3970⟩,⟨Z526,(R u93 Z1591 93),Z2811,Z4117⟩,⟨(R u80 Z809 80),(R u46 (R u37 Z1910 37) 46),Z3226,(R u80 Z809 80)⟩,⟨Z1021,(R u106 Z2262 106),Z3635,Z1021⟩⟩⟩,⟨⟨⟨Z35,Z1129,Z2388,Z3756⟩,⟨(R u80 (R u71 Z362 71) 80),(R (R Z1366 u28 28) u155 155),(R u60 Z2655 60),(R Z4004 u22 22)⟩,⟨(R u93 Z631 93),(R u50 Z1728 50),Z2869,(R u93 Z631 93)⟩,⟨(R (R Z914 u90 90) u114 114),Z2025,(R (R Z3313 u124 124) u126 126),(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1175 71),Z2430,Z3916⟩,⟨Z440,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2692,Z4045⟩,⟨(R (R Z728 u16 16) u143 143),Z1822,(R u57 Z2922 57),(R (R Z728 u16 16) u143 143)⟩,⟨Z945,(R u57 Z2076 57),Z3384,Z945⟩⟩,⟨⟨Z182,Z1212,(R u50 Z2545 50),Z3952⟩,⟨Z497,(R Z1574 u29 29),(R u62 (R u50 Z2758 50) 62),Z4090⟩,⟨(R u80 Z795 80),(R u37 Z1885 37),(R u57 Z3014 57),(R u80 Z795 80)⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2218 u105 105),Z3519,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z1250 57),(R Z2618 u179 179),Z3976⟩,⟨Z540,Z1597,Z2821,Z4123⟩,⟨(R Z833 u145 145),(R u101 Z1934 101),(R (R Z3234 u64 64) u191 191),(R Z833 u145 145)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),Z2276,Z3651,(R (R (R Z1047 u5 5) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1143 7),Z2401,Z3824⟩,⟨(R u80 (R u71 Z368 71) 80),(R (R Z1391 u89 89) u123 123),(R u50 Z2659 50),(R Z4009 u22 22)⟩,⟨(R u93 Z644 93),(R u106 Z1756 106),(R (R Z2885 u64 64) u184 184),(R u93 Z644 93)⟩,⟨Z919,Z2030,Z3319,Z919⟩⟩,⟨⟨Z155,Z1189,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3926⟩,⟨(R u26 Z454 26),(R u26 Z1512 26),Z2700,Z4067⟩,⟨(R u71 Z742 71),(R (R Z1843 u44 44) u164 164),(R u57 Z2926 57),(R u71 Z742 71)⟩,⟨Z952,(R (R u106 (R Z2165 u105 105) 106) u110 110),Z3390,Z952⟩⟩,⟨⟨Z187,Z1219,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3959⟩,⟨Z509,(R u93 Z1582 93),(R u62 (R u50 Z2770 50) 62),Z4103⟩,⟨(R u80 Z799 80),(R u101 Z1891 101),(R u62 (R u57 Z3111 57) 62),(R u80 Z799 80)⟩,⟨Z1000,(R (R Z2222 u105 105) u123 123),Z3551,Z1000⟩⟩,⟨⟨(R u71 Z320 71),(R u26 Z1305 26),(R (R Z2642 u113 113) u123 123),Z3984⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1608,Z2832,Z4131⟩,⟨(R (R Z859 u89 89) u113 113),Z1958,Z3257,(R (R Z859 u89 89) u113 113)⟩,⟨(R u93 Z1060 93),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3666,(R u93 Z1060 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2288038 ok2288038)
