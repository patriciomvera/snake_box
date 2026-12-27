import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2486094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15302418532) (lf 155653) (lf 155653)) (lf 16040583343) (lf 140202833862815) (lf 3195163)) (node (node (lf 10805715085) (lf 139654889193596) (lf 10805715085) (lf 10805715085)) (lf 140200551866527) (lf 8121032805) (lf 3318163)) (node (lf 10404369013426501148690) (lf 15906611405) (lf 69826572574767) (lf 10469212167)) (node (lf 10773348923200854310916) (lf 123709622493337) (lf 141304224653501) (lf 100067101294636))) (node (node (node (lf 10000343173) (lf 15034081376) (lf 10000343173) (lf 10000343173)) (lf 1532087) (lf 1585320401323032608) (lf 3309873)) (node (lf 46731190542357) (lf 5704884293) (lf 8255299691) (lf 3424615)) (node (lf 8117414155484147122316) (lf 6510223377) (lf 62129856946225) (lf 15033171975)) (node (lf 15637815463) (lf 68725987057755) (lf 140754603065566) (lf 1597492))) (node (node (node (lf 1237127) (lf 126458065109076) (lf 1237127) (lf 1237127)) (lf 991287) (lf 13134568226422340206660) (lf 3547567)) (node (lf 100615582834835) (lf 8486466157489704943750) (lf 68727060930637) (lf 3359091)) (node (lf 6509830175) (lf 1531274456545771540) (lf 9445818464107210014928) (lf 10200973336)) (node (lf 102816082665643) (lf 123709890978005) (lf 1157564758855909600) (lf 13893025846))) (node (node (node (lf 112710479093893) (lf 138553498501216) (lf 112710479093893) (lf 112710479093893)) (lf 139100905906333) (lf 13208364209916567142438) (lf 3342673)) (node (lf 119307280507029) (lf 1925327) (lf 139104396091565) (lf 3375485)) (node (lf 1335331) (lf 1540278906820018198) (lf 8523849851) (lf 94568469331996)) (node (lf 8707655931444491223180) (lf 9298167940976811278492) (lf 3178761) (lf 123157785346106)))) (node (node (node (node (lf 1335429) (lf 16107724912) (lf 1335429) (lf 1335429)) (lf 7583703087) (lf 8265145767599913156766) (lf 3522847)) (node (lf 11879587985) (lf 1144019321196232862) (lf 136905372803303) (lf 3473761)) (node (lf 1286173) (lf 647239) (lf 140203907735787) (lf 1105972)) (node (lf 15369347237) (lf 1008925627905638552) (lf 140754468831420) (lf 116559775957036))) (node (node (node (lf 11074117765) (lf 15436734566) (lf 11074117765) (lf 11074117765)) (lf 1532051) (lf 141302345441441) (lf 3473717)) (node (lf 83417800140907063963435012) (lf 6778560517) (lf 16040960235) (lf 3441003)) (node (lf 6375596055) (lf 132506252353741) (lf 13577312605488510992432) (lf 15435874311)) (node (lf 96768164659336) (lf 68725718605853) (lf 140203706269886) (lf 14362001460))) (node (node (node (lf 9739988966106397196292) (lf 139652204838996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 991257) (lf 130307766132933) (lf 3408201)) (node (lf 118209782161559) (lf 7047094341) (lf 68726792429613) (lf 3506547)) (node (lf 6509830173) (lf 121510599237829) (lf 9445818463007429755056) (lf 13087473688)) (node (lf 1053937981860438178) (lf 139103053766813) (lf 3195139) (lf 125356540198966))) (node (node (node (lf 1302673) (lf 136354743648356) (lf 1302673) (lf 1302673)) (lf 1564735) (lf 127558852591782) (lf 3473749)) (node (lf 119307280490633) (lf 1053962173398220994) (lf 139104127393965) (lf 3473789)) (node (lf 6644129827) (lf 122609976533143) (lf 8523833451) (lf 10469531676)) (node (lf 3288719403) (lf 69825498701915) (lf 3178765) (lf 136351925076026)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 7583703057) (lf 53332690051153) (lf 3227941)) (node (lf 1543675923) (lf 175926021586976) (lf 16175145189) (lf 3375461)) (node (lf 10478164982626875768844) (lf 1695943) (lf 131407411994799) (lf 12483354682)) (node (lf 12282290339) (lf 8255152219) (lf 69827243663455) (lf 126455380754476))) (node (node (node (lf 13221798021) (lf 16644694136) (lf 13221798021) (lf 13221798021)) (lf 12819292327) (lf 9445746397715736690848) (lf 3440955)) (node (lf 86321931657349) (lf 1026937276964839618) (lf 62129722712165) (lf 3309935)) (node (lf 10805829783) (lf 5839167571) (lf 13577312604388730732592) (lf 16643981319)) (node (lf 127555161342088) (lf 68725987057741) (lf 141304358969585) (lf 16107044916))) (node (node (node (lf 10268844169) (lf 131955757547606) (lf 10268844169) (lf 10268844169)) (lf 12819341499) (lf 129757741613220) (lf 3162443)) (node (lf 1253401) (lf 1477237857751449608) (lf 139104396091627) (lf 3408249)) (node (lf 88521357631641) (lf 120960776315076) (lf 203417839222866) (lf 117657945423896)) (node (lf 24741897609229) (lf 123709890863261) (lf 3293443) (lf 138550679928886))) (node (node (node (lf 1433735) (lf 136354877866086) (lf 1433735) (lf 1433735)) (lf 8523341871) (lf 62129454243941) (lf 3408215)) (node (lf 972865490711134344) (lf 6241755205) (lf 9298240007368015970476) (lf 3383707)) (node (lf 1400995) (lf 999917878962077846) (lf 8255135803) (lf 123155772080156)) (node (lf 11879702699) (lf 69825498701855) (lf 3260687) (lf 1695939)))) (node (node (node (node (lf 1409359877) (lf 14228774996) (lf 1409359877) (lf 1409359877)) (lf 11879686289) (lf 12986944728738600452128) (lf 3326247)) (node (lf 10403111059) (lf 811075) (lf 1925227) (lf 3506533)) (node (lf 121508719730829) (lf 6510223437) (lf 9372026984762365821102) (lf 14227767303)) (node (lf 127005875298467) (lf 14967087323) (lf 1720444884026638398) (lf 139649520484396))) (node (node (node (lf 188423) (lf 17047347326) (lf 188423) (lf 188423)) (lf 104465886920854) (lf 6778806307) (lf 3375425)) (node (lf 954848892909928580) (lf 6912925767) (lf 59930565189677) (lf 3457393)) (node (lf 12819095703) (lf 5839151123) (lf 141303419363505) (lf 17046683655)) (node (lf 32438613270563) (lf 68725718556701) (lf 141304224751841) (lf 102266795671606))) (node (node (node (lf 86321394720901) (lf 125359358771296) (lf 86321394720901) (lf 86321394720901)) (lf 855787295844155546) (lf 61029942616135) (lf 3293515)) (node (lf 1677910025) (lf 1679555) (lf 139104396091621) (lf 3506553)) (node (lf 123705863905425) (lf 990910679573102740) (lf 17181909224) (lf 131951596797976)) (node (lf 130304812884133) (lf 139103053717661) (lf 3449251) (lf 12482895930))) (node (node (node (lf 3288473613) (lf 138554572243056) (lf 3288473613) (lf 3288473613)) (lf 105015911309487) (lf 7584161895) (lf 3539287)) (node (lf 32437673631771) (lf 15906513101) (lf 62129856929895) (lf 3506559)) (node (lf 29140078338053) (lf 136904298930391) (lf 208915598884956) (lf 136349911810076)) (node (lf 11745452199) (lf 105785658223678075989245982) (lf 3195157) (lf 14362894422))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8781505959783715651750) (lf 140202699612375) (lf 3244315)) (node (lf 11879456909) (lf 140200551833775) (lf 8121098345) (lf 3375457)) (node (lf 102815008792731) (lf 15906480269) (lf 69826438324327) (lf 10470088732)) (node (lf 11611185315) (lf 136903762026649) (lf 141304224522429) (lf 102266124582956))) (node (node (node (lf 11074084997) (lf 15301640271) (lf 11074084997) (lf 11074084997)) (lf 1499299) (lf 123710025212121) (lf 3375413)) (node (lf 46732801155093) (lf 6778626117) (lf 7449960491) (lf 3457383)) (node (lf 8117414157133615890572) (lf 7583965201) (lf 62129856716849) (lf 15033491552)) (node (lf 15637815461) (lf 53332555816989) (lf 140754603065534) (lf 647220))) (node (node (node (lf 1368199) (lf 131955623329876) (lf 1368199) (lf 1368199)) (lf 434201) (lf 13134568226422340206628) (lf 3227975)) (node (lf 118207768879251) (lf 5436399685) (lf 68727060930605) (lf 3391859)) (node (lf 53328528777241) (lf 1531270608053633044) (lf 9445818464107210014896) (lf 100065759117336)) (node (lf 102815948431523) (lf 139103322218715) (lf 1157563659344281824) (lf 116560447045686))) (node (node (node (lf 918828892453732493) (lf 139653010145376) (lf 918828892453732493) (lf 918828892453732493)) (lf 103916332482716) (lf 13208364209366475784230) (lf 3375445)) (node (lf 119307817394327) (lf 1794243) (lf 132507057627309) (lf 3391869)) (node (lf 2617548835) (lf 1540282755446259734) (lf 8389615723) (lf 10469408796)) (node (lf 8707709974640019669132) (lf 9298167940976408625308) (lf 3211529) (lf 125356808634426)))) (node (node (node (node (lf 1597573) (lf 16643981379) (lf 1597573) (lf 1597573)) (lf 3288702993) (lf 9371954918371161129118) (lf 3211553)) (node (lf 14027071633) (lf 516145) (lf 16175145191) (lf 3490145)) (node (lf 18143888236565) (lf 778319) (lf 140203907735783) (lf 12214255623)) (node (lf 15369281669) (lf 1794139) (lf 140754468700348) (lf 117659287601196))) (node (node (node (lf 13221601413) (lf 16107044943) (lf 13221601413) (lf 13221601413)) (lf 3557072917) (lf 9445746397716005191888) (lf 3506485)) (node (lf 86321931657363) (lf 117111747289221) (lf 16040943787) (lf 3309933)) (node (lf 6375858207) (lf 132506252353681) (lf 111225344864161882050265136) (lf 15436144742)) (node (lf 127555161342116) (lf 53332555767885) (lf 141304359002361) (lf 15033172020))) (node (node (node (lf 84122371432581) (lf 123159664394326) (lf 84122371432581) (lf 84122371432581)) (lf 1531963) (lf 129757943210180) (lf 3424585)) (node (lf 118209782145171) (lf 1477237857751449668) (lf 59930162339885) (lf 3539315)) (node (lf 6509830169) (lf 121510599237781) (lf 1007715) (lf 10201194520)) (node (lf 1053944579064422562) (lf 123709890928845) (lf 3227907) (lf 126456051843126))) (node (node (node (lf 1433745) (lf 138553766936676) (lf 1433745) (lf 1433745)) (lf 4228341815) (lf 1071984270166769830) (lf 3490133)) (node (lf 720660063086346376) (lf 6241787981) (lf 9298240007368016167116) (lf 3506557)) (node (lf 10699552938607316860963) (lf 122060287959238) (lf 8523833435) (lf 13087506460)) (node (lf 3288719399) (lf 53332690034719) (lf 3162383) (lf 138550948364346)))) (node (node (node (node (lf 1597603) (lf 17046683715) (lf 1597603) (lf 1597603)) (lf 11216124826914795126800) (lf 53332690051105) (lf 3326245)) (node (lf 1812127763) (lf 565315) (lf 16712016101) (lf 3391845)) (node (lf 121506840682651) (lf 1827023) (lf 140203773485231) (lf 1597447)) (node (lf 12282355879) (lf 6241869851) (lf 1720444884832075870) (lf 131952938975276))) (node (node (node (lf 7231862348606289805445) (lf 16912449615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819292311) (lf 9445746396616225063072) (lf 3473723)) (node (lf 117108525703317) (lf 954875284410613892) (lf 68727060930667) (lf 3375473)) (node (lf 12819112095) (lf 6107603027) (lf 132507192107185) (lf 16644104312)) (node (lf 127555161325704) (lf 53332555702301) (lf 141304358969569) (lf 16643981364))) (node (node (node (lf 684626317392527492) (lf 136353804124246) (lf 684626317392527492) (lf 684626317392527492)) (lf 12685107355) (lf 1062977070777794724) (lf 3195211)) (node (lf 13745439023113) (lf 1477237857751433224) (lf 132507057873069) (lf 3424633)) (node (lf 123705863954585) (lf 120960776315028) (lf 2039929) (lf 123155503644696)) (node (lf 11068532859376786292772) (lf 139103322218653) (lf 3326211) (lf 139650191573046))) (node (node (node (lf 1433759) (lf 138553901154406) (lf 1433759) (lf 1433759)) (lf 8523341855) (lf 66527500755045) (lf 3424599)) (node (lf 972865490711117960) (lf 5167947789) (lf 9298226494919463764140) (lf 3408255)) (node (lf 1351717) (lf 122060220711062) (lf 2072701) (lf 125354795368476)) (node (lf 11879702695) (lf 69825364451415) (lf 3293455) (lf 14227767363)))) (node (node (node (node (lf 2483101701) (lf 14362001487) (lf 2483101701) (lf 2483101701)) (lf 16174686381) (lf 1585320401457348640) (lf 3309867)) (node (lf 1237139) (lf 1614019) (lf 7449976939) (lf 3539301)) (node (lf 6936696433977169445004) (lf 7583965261) (lf 9372022478413690945710) (lf 14228185172)) (node (lf 8486322024707295297670) (lf 122060556427418) (lf 141304358887615) (lf 12214255668))) (node (node (node (lf 319495) (lf 117661971955796) (lf 319495) (lf 319495)) (lf 450613) (lf 7181492323) (lf 3408193)) (node (lf 1237015) (lf 98531217821735768159698950) (lf 68727060930661) (lf 3482023)) (node (lf 14966579351) (lf 1744981) (lf 141303419347121) (lf 17046757502)) (node (lf 58827831877675) (lf 68725718491165) (lf 141304224686305) (lf 12214362166))) (node (node (node (lf 95117487743109) (lf 126458870415456) (lf 95117487743109) (lf 95117487743109)) (lf 103916399599773) (lf 13208364209916567371846) (lf 3342667)) (node (lf 2214797333) (lf 1794253) (lf 132507057823949) (lf 3539321)) (node (lf 1008894837821505688) (lf 1761367) (lf 17181909208) (lf 136349643374616)) (node (lf 130304812884109) (lf 139103053652125) (lf 3482023) (lf 13893058618))) (node (node (node (lf 3288473609) (lf 139654083887216) (lf 3288473609) (lf 3288473609)) (lf 105015911309471) (lf 8121032807) (lf 3277149)) (node (lf 32437539397651) (lf 14832738501) (lf 69826572574827) (lf 3539327)) (node (lf 55528894341157) (lf 123709622509721) (lf 1711436586065690716) (lf 138548935098396)) (node (lf 16040452267) (lf 140202833862875) (lf 3211543) (lf 15033172035))))) (node (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 140202699612319) (lf 3277083)) (node (lf 14026940557) (lf 140200551833759) (lf 136904835916005) (lf 3408225)) (node (lf 120409073885339) (lf 1695823) (lf 69826438291503) (lf 11543085063)) (node (lf 15369281699) (lf 136904298930329) (lf 139104127525053) (lf 11543273516))) (node (node (node (lf 13221568645) (lf 15302516836) (lf 13221568645) (lf 13221568645)) (lf 1499283) (lf 123710025212065) (lf 3391797)) (node (lf 46732801187861) (lf 6778691653) (lf 7181459499) (lf 3506535)) (node (lf 1302559) (lf 62128917192721) (lf 62129722499121) (lf 15301640199)) (node (lf 15637717129) (lf 68725718605909) (lf 140754602934462) (lf 1695796))) (node (node (node (lf 1630343) (lf 136353669906516) (lf 1630343) (lf 1630343)) (lf 991285) (lf 13134550210374361710628) (lf 3342663)) (node (lf 100615985504407) (lf 7047012421) (lf 62129722466349) (lf 3424627)) (node (lf 2214830097) (lf 12544200348022960848916) (lf 9445818464107209818288) (lf 102264782405656)) (node (lf 129205167038635) (lf 139103053766869) (lf 3162371) (lf 117659958689846))) (node (node (node (lf 9961593105864873607174) (lf 126459138850916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 138551150198956) (lf 130857454854342) (lf 3391829)) (node (lf 119307280507017) (lf 1925315) (lf 139104127590605) (lf 3416479)) (node (lf 2885984291) (lf 122610110881991) (lf 8389615707) (lf 100066027552796)) (node (lf 8707709976289488437388) (lf 1826911) (lf 3227913) (lf 126456320278586)))) (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (lf 7583703085) (lf 9371954918370892693662) (lf 3522851)) (node (lf 7674638256168252833928) (lf 516129) (lf 16712016103) (lf 3514795)) (node (lf 51129237069845) (lf 909391) (lf 140203907735727) (lf 12214919222)) (node (lf 1368103) (lf 6376104027) (lf 139104060407996) (lf 123156845821996))) (node (node (node (lf 11074183301) (lf 16107823216) (lf 11074183301) (lf 11074183301)) (lf 169328347742228) (lf 9445746397716005191840) (lf 3522869)) (node (lf 117108257235091) (lf 125907840311429) (lf 130857723322538) (lf 3211631)) (node (lf 86441664369572614550798358) (lf 1080987069898670284) (lf 13577312605488510795824) (lf 16107044871)) (node (lf 1044931881714614408) (lf 68725987057749) (lf 141304359002353) (lf 15301640244))) (node (node (node (lf 9731907717) (lf 125358687682646) (lf 9731907717) (lf 9731907717)) (lf 1414197357364863018) (lf 129757943210148) (lf 3457353)) (node (lf 118209782210711) (lf 1477224662940811272) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 6509830161) (lf 119311307415701) (lf 1007699) (lf 13892780056)) (node (lf 1417261) (lf 139103322218709) (lf 3252619) (lf 131953610063926))) (node (node (node (lf 1695889) (lf 139653278580836) (lf 1695889) (lf 1695889)) (lf 8523341883) (lf 130857387475110) (lf 3539285)) (node (lf 972865490711134356) (lf 7315529805) (lf 9298240007368016167084) (lf 3539325)) (node (lf 11208532131) (lf 122060287959190) (lf 8523833403) (lf 116558702215196)) (node (lf 3154468903) (lf 69825498701911) (lf 3211535) (lf 139650460008506)))) (node (node (node (node (lf 873787397950718084) (lf 17047249022) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702701) (lf 53332689952801) (lf 3211559)) (node (lf 5570256915) (lf 581699) (lf 16712081641) (lf 3424613)) (node (lf 121508719763613) (lf 1958095) (lf 140203773452463) (lf 1695751)) (node (lf 15503581351) (lf 6376087579) (lf 1720444884832075838) (lf 136350985551916))) (node (node (node (lf 1105927) (lf 16913129596) (lf 1105927) (lf 1105927)) (lf 12282290327) (lf 6913040483) (lf 3522875)) (node (lf 117108257235077) (lf 1026932878448541828) (lf 62129722712109) (lf 3408241)) (node (lf 14966595743) (lf 5704933395) (lf 141303419363561) (lf 16912449543)) (node (lf 1400875) (lf 68725987057693) (lf 141304358904033) (lf 16912449588))) (node (node (node (lf 1155085) (lf 138552827412566) (lf 1155085) (lf 1155085)) (lf 12819325083) (lf 1892455) (lf 3244363)) (node (lf 1677910037) (lf 12175328519692063703106) (lf 139104127639781) (lf 3449251)) (node (lf 88521223381137) (lf 118761551593620) (lf 25233924200) (lf 125354526933016)) (node (lf 11068532859376786243596) (lf 139103053717709) (lf 3350935) (lf 12482797626))) (node (node (node (lf 927837191354318982) (lf 139653412798566) (lf 927837191354318982) (lf 927837191354318982)) (lf 69823216705583) (lf 7047274597) (lf 3473751)) (node (lf 1269787) (lf 7315496973) (lf 9298240007367613317292) (lf 3441023)) (node (lf 29140078338083) (lf 136903762043093) (lf 1711436586065690716) (lf 126454307012636)) (node (lf 12819243183) (lf 69825364418591) (lf 3326223) (lf 14228676692)))) (node (node (node (node (lf 4630683653) (lf 14362992726) (lf 4630683653) (lf 4630683653)) (lf 16174686353) (lf 12986944728738600452128) (lf 3457325)) (node (lf 1220629) (lf 1630403) (lf 7315742763) (lf 3359079)) (node (lf 8117288054694580748428) (lf 62128917192781) (lf 1974385) (lf 14362001415)) (node (lf 11879637157) (lf 1810525) (lf 141304358756543) (lf 12482723892))) (node (node (node (lf 581639) (lf 123159530176596) (lf 581639) (lf 581639)) (lf 8120623157) (lf 6913024035) (lf 3440961)) (node (lf 84022336846697872777953286) (lf 963883583311200390) (lf 62129722662989) (lf 3506545)) (node (lf 14966841503) (lf 46734814781461) (lf 132507057660081) (lf 85772107743256)) (node (lf 32438747488291) (lf 105180088500219139439820828) (lf 141303956250849) (lf 13087719478))) (node (node (node (lf 112709673787525) (lf 131956428636256) (lf 112709673787525) (lf 112709673787525)) (lf 139100906021037) (lf 13208364209916567371814) (lf 3211601)) (node (lf 1677893641) (lf 1925325) (lf 132507057823917) (lf 3187075)) (node (lf 1008894837821505680) (lf 1540282755446358086) (lf 16712007896) (lf 138548666662936)) (node (lf 6936768500368374268044) (lf 9298167940976811344076) (lf 3514795) (lf 116560715481146))) (node (node (node (lf 5435957257) (lf 138555109113976) (lf 5435957257) (lf 5435957257)) (lf 140200551866551) (lf 66528037642341) (lf 3211615)) (node (lf 50031738724379) (lf 15906480325) (lf 69826572574823) (lf 10200743943)) (node (lf 55528894275589) (lf 136903762043033) (lf 208915598770268) (lf 139648446742556)) (node (lf 12819226791) (lf 140202833862871) (lf 3227927) (lf 15033983072))))) (node (node (node (node (node (lf 1204357) (lf 16107044931) (lf 1204357) (lf 1204357)) (lf 62125695688749) (lf 140202699579551) (lf 3522845)) (node (lf 10805715081) (lf 860289795624386718) (lf 15638257893) (lf 3440993)) (node (lf 981886983952621714) (lf 663631) (lf 110621361578709332567638062) (lf 425991)) (node (lf 11611185285) (lf 1117015867454570708) (lf 140754468831452) (lf 13892943916))) (node (node (node (lf 10000375941) (lf 15435874383) (lf 10000375941) (lf 10000375941)) (lf 1532067) (lf 141302345474209) (lf 3424565)) (node (lf 46732801122309) (lf 5704818693) (lf 109412288176133265261609002) (lf 3539303)) (node (lf 2080595991) (lf 101553901350691461298487312) (lf 13577312605488510992464) (lf 15301927012)) (node (lf 15637815433) (lf 51133398294557) (lf 1153061708313116862) (lf 14227767348))) (node (node (node (lf 1122313) (lf 138552693194836) (lf 1122313) (lf 1122313)) (lf 8120606745) (lf 13134568226422339960868) (lf 3375433)) (node (lf 118208171548823) (lf 4765294601) (lf 68726792429645) (lf 3473779)) (node (lf 53328528777233) (lf 1531274456545656852) (lf 9445818464106941382832) (lf 10201096216)) (node (lf 129205167055019) (lf 121510733455517) (lf 3187075) (lf 123157516910646))) (node (node (node (lf 1187975) (lf 131956697071716) (lf 1187975) (lf 1187975)) (lf 138551150198940) (lf 130857454854310) (lf 3424597)) (node (lf 119307817394325) (lf 1925339) (lf 139104127590573) (lf 3441021)) (node (lf 2886000675) (lf 119311441649815) (lf 8389615675) (lf 102265050841116)) (node (lf 1433647) (lf 53332690034775) (lf 3326217) (lf 131953878499386)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 62125695672337) (lf 1843297) (lf 3178789)) (node (lf 1204243) (lf 401441) (lf 136905372803301) (lf 3539297)) (node (lf 10478164982626875818004) (lf 1712335) (lf 140203773485287) (lf 12482723847)) (node (lf 10846928735012479320070) (lf 6241869907) (lf 2089087) (lf 125355869110316))) (node (node (node (lf 13221666949) (lf 16643981391) (lf 13221666949) (lf 13221666949)) (lf 1499191) (lf 9445746397716005126304) (lf 3359035)) (node (lf 117108525670547) (lf 125908377182341) (lf 1941613) (lf 3285391)) (node (lf 10805829787) (lf 1008921229322190992) (lf 13577312605488242360368) (lf 16107233392)) (node (lf 127554490237064) (lf 53332555767837) (lf 141304359002337) (lf 15435874356))) (node (node (node (lf 10268778629) (lf 126458199326806) (lf 10268778629) (lf 10268778629)) (lf 1414197357364863002) (lf 127558718357668) (lf 3490121)) (node (lf 7896026205551422750854) (lf 1477237857080344584) (lf 132507057873125) (lf 3375481)) (node (lf 87046200935750735069642768) (lf 121510330671253) (lf 811091) (lf 116558433779736)) (node (lf 59926672416811) (lf 123709890928797) (lf 3285391) (lf 136351656640566))) (node (node (node (lf 1302663) (lf 131956831289446) (lf 1302663) (lf 1302663)) (lf 8523341879) (lf 1908841) (lf 3359063)) (node (lf 972861642219094152) (lf 5436448781) (lf 8855504637150434525356) (lf 3359103)) (node (lf 11476983971) (lf 118761685827734) (lf 8255266875) (lf 117658213859356)) (node (lf 7449468967) (lf 53332690001951) (lf 3244303) (lf 1695811)))) (node (node (node (node (lf 1089541) (lf 14227767375) (lf 1089541) (lf 1089541)) (lf 16174686383) (lf 1585320401457348688) (lf 3227943)) (node (lf 10109185061857406386195) (lf 680003) (lf 1117024664621465828) (lf 3457381)) (node (lf 121508719730837) (lf 1712209) (lf 8855513644349823500462) (lf 1695879)) (node (lf 15503646887) (lf 6107586587) (lf 1720444884831944766) (lf 138550008840236))) (node (node (node (lf 73735) (lf 17046683727) (lf 73735) (lf 73735)) (lf 105015642742935) (lf 7181475939) (lf 3350935)) (node (lf 117108525670533) (lf 1630279) (lf 68726792478821) (lf 3441009)) (node (lf 10671579287) (lf 6107619411) (lf 132507192074417) (lf 16912539772)) (node (lf 32438747504683) (lf 68725718556749) (lf 141304224751857) (lf 17046683700))) (node (node (node (lf 9887797112474236461060) (lf 139652339056726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12550758555) (lf 61029942616163) (lf 3260747)) (node (lf 2214797335) (lf 1695949) (lf 139104127639725) (lf 3473785)) (node (lf 123705863938201) (lf 120960574849172) (lf 141303956185305) (lf 126454038577176)) (node (lf 130304812916909) (lf 121510330736797) (lf 3416479) (lf 13087752250))) (node (node (node (lf 1187857) (lf 136355548954736) (lf 1187857) (lf 1187857)) (lf 69823216705567) (lf 66528037642343) (lf 3490135)) (node (lf 17044376608787) (lf 14027432133) (lf 1957999) (lf 3473791)) (node (lf 55528894275619) (lf 119311441764505) (lf 208915598884972) (lf 131951865233436)) (node (lf 16040468655) (lf 105785658228184424664121374) (lf 3522835) (lf 14362001475)))) (node (node (node (node (lf 9463472261) (lf 15033172047) (lf 9463472261) (lf 9463472261)) (lf 1080961229026328720) (lf 1585320401457250336) (lf 3522861)) (node (lf 46732801122323) (lf 1613893) (lf 7449960547) (lf 3408231)) (node (lf 8117414157133615939732) (lf 7584096337) (lf 62129856946257) (lf 14362402902)) (node (lf 15637733541) (lf 53332555817045) (lf 140203773386943) (lf 548916))) (node (node (node (lf 1122439) (lf 125358553464916) (lf 1122439) (lf 1122439)) (lf 450585) (lf 1876069) (lf 3522881)) (node (lf 87421443301523) (lf 1035941177349128326) (lf 62129722662957) (lf 3539313)) (node (lf 1318945) (lf 1531274456545771588) (lf 141303419314353) (lf 94568200896536)) (node (lf 10994736874783114616866) (lf 105181121531399715726917660) (lf 1157564759124345056) (lf 12214460470))) (node (node (node (lf 95118293049477) (lf 136354475212896) (lf 95118293049477) (lf 95118293049477)) (lf 139100906021021) (lf 13208337187768711561254) (lf 3244369)) (node (lf 2214797321) (lf 1794255) (lf 139104396091597) (lf 3219847)) (node (lf 1008894837687255184) (lf 1540282755446358038) (lf 140754200363224) (lf 139648178307096)) (node (lf 8707709976289488486564) (lf 9298167940976811344028) (lf 3547567) (lf 117660227125306))) (node (node (node (lf 5436088337) (lf 139654620758136) (lf 5436088337) (lf 5436088337)) (lf 140200551866543) (lf 7584161893) (lf 3277151)) (node (lf 10404368998033204142098) (lf 13758931085) (lf 62129856897071) (lf 10201653272)) (node (lf 10773132750418740527108) (lf 136904298930389) (lf 141304224653533) (lf 11543150636)) (node (lf 16040452263) (lf 123710025162911) (lf 3277079) (lf 15301640259))))))
set_option maxRecDepth 524288 in
private def p2486094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaca029c03f00a50cbe187832e865b0c3c19640cf8082033a28bc3150a2d066e021819a88170c4c20542b185360ac215ac29b0569146618a851888130c4c204440d86261032160c29d05810af614e82bc8a370c5428d42bf853a0afa0e4c1fb039128164cf85788be317c40324941800625042fd45c98b92000a501c04d0351280609489bc8de3093c31ac6410c6918be378862e8c0f022430345c5800606042e286dd0c1d27fe23d85548beb1bc42fa4603814e172e07f80030b96180a4fec8cb0d9d27ee02780f093f30f941b549f7830e06a21b8c0c906e1271611087db138927d625485a293e7120c2aa49f1866622524f7c3f507e617b219ec33d067d27b620b82c306b91abe0c484528be31abc2f849eb87da26f24f4c7e10fda0fb43ef4545830e06ca284c50909a615124f3c5610af10cf62a7833d088927960c4844e93c703241b649e186620d02162c361058a0cfa4efc09d01d9277618a831108d5276e01680b893b30e641b549d785060a1403a49d585720cc42aa83610cde1b3a4e9c05101192746267844c939f0c54187854688ef11dc2aa49cd8af2272e2a6833e93930cc41b049c78992130c43346e3804a06a2314c6290dc50f8e18f853087bf0f8c16d83de938b1c4403a41c9895607224e1c18b0899270611b81b0937f0cdc1f3835c937b15842cb49bb8dba171400149b988fa15522f2c6cd0bc926de23c82b9136b0b2c1ae866f0c8d23ee20d867391f619ca47ec8fd0dc526ce4cd875e9363228437049af84761f4a4d6c4950ab926ae11d87b691e3125447849a98ace0ed42bc465b8cb60b52349c6e50d25269e1e2839a8cd719ac4d049a586620a941a189070881268e21d843d112926861d68340933f15341a0499d8b7a22724cdc2430f6d25c6152897093330cc44cbc3410cd719ac34686eb0af126561bc855a932715dc4c8c8d10a61263e249844e931b0ae422f498b8d2e1102486c45b09ee151234bc90d0d2d26263438972930f12ec2bb498586fe156a4c1c2b9130310d422d497f848a1eda4bec357053e0b3a4bdc63f052125e617f845092ef16dc44e49758b72218a4b9c31f0841195632a82d491eb23d44b24971886a1102455c2430ebd1b0621a8331068622ac33186f10d8125be064836e92db0a9423f844692c302644b0496b814a259a4b4c2a511f1259e1d78965854a0d1a4b1c37d0ab5195e1c2855a8b9f19ec0fcc2d50b9e195a0b7c1f902de072a4b0c137020d078e12e81c503c5252e243894a92bf25340c581af089a113c17e8025056522ce0a988b292bb11bc2208447086a05ec246879092b7165c495c92b0af11a4e34986e312b3110c2a5857692af0f141ab495589fa0fb4297835d0d6619be378866e92a7124c4a8c18b035d253e09a808900e925360c582af089d22e645c862e929706142264217842e01d24a4c19708d1251e05a83548ca302240fb80748b8f171c32882d4928b13f41f68598928710d422149418dbe17220afc5610aed056e0ad806902bd24fe0b1818e893f126c24f8440927b0cc41af407d859e01f4165493b83fe07dc0d849398dce199e36a86668ccb13f429346538ca60b522ebc5ab0b150a062eb8665068509fe13f828100e924de0c181a8926b02cc1ec8352926713f4297493187da165a497c2450ec524b613482909257232c3704929836205b40d948df875a108234ec8df0d39249e1c180b301dd249610d81890365248e0c281ae9243139c226491f895e0e742c346d3843606ca2ecc5d90da6155248ec2fd05f6161a48dc197035d23be1c288ee923308ec3e7491784761f0a48ac561099215da489c8a308bd24462b38578921f16dc2ac490d8d761ba2485c4450bb7176c34b4909847a1f0a2eec66b0aaa177436c49078d2e1aec33446298bae1b442aa460783ea04cc03a45db845a176c31445df8bbe181a30ec6bb0c39241622389038d6a2406372869291ff1a4c2eb86b50a6123f62eb8685084123ee2ec868691f30cc41a148f78bf6180636f860091eb1084469c8d30cc923ce312863a91e316dc2af47f58fea0052477c5b90abd23b638d881900e91a5636a86948faf1f5c388801491d71764333834691d320f442485b31089239e249855891cb164c471c8cb0d0523861ba855a91bf1bc435945ed80ca0b542f686df0ca5237614f835491b70f642c5468b8d1a1a2a46cc3830ab9235e20d88d58dc6234e372868491a3229c35a48bd91961aca377c595117a1bba350c6d50d41233e249844c919b0ebc0a4841a91971bc437748c98d421b5437a48c78daa1b4a462c48708cd230e45086ce91831bd445fc6d50ce522f637886388c5b177c31648bb8aa215e436088b98de21b8245bc0ad06a522d61dc85789167056403a45f58d8215422eac0650baa17d2458c18d035122be14f8342915b087402881b091570cc42a848a98bba19aa453c6e50dc522961c1855a91471a44450c6f10d39227e00180650b921b7c2f6489d892a15622e6c0030b9717342e5489b8d761a5a31fc5df0c7d226613e8262912f1b94332489580060b542e586cd0ca9189e2ec86268ba7000c2ea85d29127159c2bb46258dca1892448c50d0b45223e2458197036122363f187dd054a0cfa172c2e50029222e18e83b3084122261d183e70835221e23e847310dd221611d82410f65220e11d823f0e81) (q (ReplayFast.packedGroup 6 0xd5401280ee8a93228422d451b8a9215040fb851a891f123c2ac4aa580620aca54bca97113a1f9a54bc0a10fc20c7c55185590ab61f9423784930fc62a9c3a288a506fa1f743ef82a505720cc416589b70c922a5c5524aa784861e72552caa30a3a02843f083e507da2a9220ec14908392a963f685a10b4a161c2c2c4a90b0925ee4bd868e954712342ac4aa1953214ba54fc3e50b412a7625f85289537225c1a04a998d3a116a54bc39d112e223254ac4f70b412a4e22d86a50d4219dc37a835d1523153452f4a8f86620d041ae8a8d912e19c2540c5b90ab51c6e2dc88a4814316e4050855881a711d406945858402145a050c0a1095e16e423789950fbe2a043ee85850e361f8c24687e501a710d419880d3054a0e74545c4411513241c19f4585950a02842c28a810fba16e44ca87df08de12bc0698a8789261f8a069c2b9066210d415289a508821a4434c866f0c9e0d841ae82cb059e0f9418b80d308560e143a24a818b722612050c5b9014226143ee40a195022a0c2dc855b070a1d140508586950b12343f240a18b7226543ef846f0fc60f4c3b380a1091a1f9447c84950fcd2a0e2dc8558950316e44734a0f875e0c7c0a48a0e94ff19dc3524a7d8b56168a38dc58b0b120f0c38d4a0f8842283c2984a7b8b56156a53cc60d0d11298e53185a08e371f6c26a84e50e3529de2f986e694eb0dd41b541fd83fa07fc2d14217843a085a539c2b907da116c20f868b0d4923e615284350572269447c86630cd22284306845b0a3e0b2a538c49310d50f3e1c083cf01660d4a537c35106a629b601782b48137026c0674a6b866e0ce444a4a698446089414d4a678b2622f645e852694cb144c2d148d182be23442944a6389ee116a530c89b0dd215da52fc3ed0b2529762bb88d10a4d296e1a38a2b054217b252cc4410a9e0cfa52bc333074a293c2bc4a5587ca0d7209bca09026e113a529c8bd0a5d2396472841691d70eb4475857494a30eb418f857505a6192c37348eb91d61b9a527c6e70cce0cfa526c3350685292e19a85ee8d57140c22d45cf8a9e117a21cc65508721732266c4cd05aa1aaa1dec5cf07792926183830b082d291e14b8293067d291641a8013001600443634a4387ca165a365c8190d95290626c8586947f1384274882d0026002c0088014947b1ec426c87ac8cf70c1c185841e863b0c741d5841685e30d041788342877f07e433d83be871b0ccc1c6834085330a5c14c85f484ef15b41f8827684eb15b413a85010b2928ee27b8466947312bc2c34a37897a195251ac26d0b2d28ce13689ba9463283c2974a2f89fa164a516c41f0a461662515c333073e0d0213bc2770b2d28a607a83e50735289e45e8528944b13542c646cb80161b2a511c1d503a6015c0dd85c70bd10336066836e944313dc2324a1f9202192250ec6691136111250dc4e509aa186a50cc56d04da24c230dc7a50c35285e2548516942b1f04009800b00221aea509c9030a5103360668a1188160daa402c8050a5d283e34586bc941b02841d78340941715b44984a09890a11324ddc56d1001268e49887c48a33119423481ff0a31227e2c988c106b92056152844490230e7c1d5865a901b13dc294480986420c643fc48058d7a1a2c210480189fa16523fec43508bd1c6e005871a8e2f002c38b47f987d20fc42f647f5882a14c23f8c33506811ef645e85308c37004c008800b0d7106fe25f896c8007000c30d81be8f4316dc3b5c4890ab11d2646585948e37004c00887d68d97004c3654717802600443614713837206dc44f4703841a14c2372c4850dbf113c226813785fa0aca04cc1370132033a36ec209096617b2275c2af006213ac0f246d58452089c17146cd809a0232365c0110d51183e4dd85cd0c1e19542638180802b1cbc00a46c98e461b2a363c7370d911b1637f86c68d871ccc36246bb8e1a1b0a35cc7090d751aa638d87f48d471c7c35c468d8e561aa2340c7030d45194e393868c8c6f1cec3404035806a18da14ec04505390b0618882c0857b0c4415e42bf86220afa174c7170ca50aee18482950575004e00982e88017002c174401180220ba200ac80900291b2e3fe80148d93204400a46c78e920052362c80d00291b0e3de80148d771e8400a46b98ff20052354c80500291a8e3b580148d1b200400a4681902a0052329c7f1002918de389801485c70b8c00a429d853a005216cc2d900290a6e14d80148c3318dc30c46138c6e184a2f3c6370bcd0b5634082d480cb1a0403240038d02000a30bc6cd0c2d184636686108bfb1b342fe46438d9a190a320c6df0ca5172636f85c88bf31b7c2fc45eb8dba17aa0b5c64102d504b6320812c812f190404b461f8c82187a2f9c6d50be5192e36a864a8bdf1b942f746778d1a19da327c68d0c9d196635d86b88c9b1aec351460d8d7619322a8c6c70aa1182636485508bef1b2c2a845f38d8a15422f7c6c30aa1129e35484a685ab196416a416b8c1a05aa096c6090259025e2fb809680cb17cc03245eb8bd601922e8c5ef00c9000e2e8800292bf002c4af493f8532268a01bc037127d078e26b81e2928711cc4a14925892224920c7c03b031d02f601c80bc8a0f0c3428343f986160fe21fbc30b07ed012601b8048857700f415d4327860e0c9a503c27d0b51194618a8650929f0c4c4a742b38536) (ReplayFast.packedGroup 6 0x65c23483670472088c110829d14a2061c034821e961b065c24684669617062c0c2863b853a11a22cdc48d0aba0de41be83751546065c58283670472088c110826908ce0a7405084f70b36257c01181ab040a2c2431d873d0ddf090c3b1463b82920a4431d8897161615b43774b0b90da21244b587b696131d4c583c2430f551bbe0a486ef05212c160cb8b03891a11a2513c8d3082d13ee2b084bb08fe289c27d85010aee1f64370831b0646232c4f7859695270ae41f68a930a96153c44f497990621354272871686070c0c4bc4b018ac612dc2bb4aff8686153c2204afd87460fa420d4439863e105a21bc43708712bee062823895a703241bb836e87530ea45694af987460fa420b4af7818a03c2098c0f3026203ba57ac2a506852bce05082450fd1137e1ed84df0b192bc60f281dd09a6072a577c8c308c12bb647e857c95d70dd42ae4ae9831a06ba573c37506a52b963c184c90fc52b8e33e83f691c7165c471841a944f289c2ca4ae1874a17b256fc38314e52b762d88558863b19bc4e440a181420c7256dc441143f287c1654ad98aca26fc563cac70af1262e2be854f13152b5e2d8889c95ab16cc32b4ad38aca15e2568c69f159f225c19f4acd890a15723eac4fd0fa92b2e09d80ce9593027402380f2958f229c33846738ce6105a4c8c3ef07ce17b2475c64d0cd11f7645082c787ca298a050c79d01421f7416388a504861d12446c1350b49028616380a111ce1f8a3f5c9910af9034e261857c814302843f58ac90fce12ec56382a501a60df41bc87450fc2028c446854d11d5034e56487e701421fac25d82c70fbe0cc444687e11546034a446c2a508fe12ec21f833b075a2234334866711361b9c220854b0ae92b26163889c958f0b1c2ad4ac5892a157a069c0d30fc90cde19b83f309fa0ae444f4ac384e617b2560c4b315811b7610486dd0bda2b062b18576957b140427d85ec8cd70cc41d6866a91af235c2bc4aa7953600841ab48d591aa15e2010c021005a06ba54dc025006206ba543c31f08f21992528c59b04020a2251bc8a70af90b1e1638abc93d30c642f649b189760a9423f88eb01ba29424aaca9b0d091f6625d847f13251c4614f870f873a0d42163c2c7070a157455382c70b7a1f9c1c2855d08de02843f585b30fda1c3c3f28711150d1f5640088c908c11c4625d89831362057a387c2c70bfb0e1455f42c781421fac3f0895507061f741d6837d0fbe1c4415e855701a21c3c3ea87d913d216c43f3831f058e152c2b185650bfa1b9c343857d082e108425784bb0982130c1f7814d0fc6196c3c185d50dba2aec51b87e4957711e415c84ff154117f619883ad045e1f543ec8667117e268419f82a10caa17f44a487e505720d741b083ef154b024405e42c7863e0cc41d685790dc21b9c375866f0c96199c34589a1067e108404e813f154a011c16380eb01762722552c31f152e25243f24a9788f20ae416849e98fbe0cc43f083ad0fda27a42b085790dc21b9c375866f0cce2a1634589ed067d25562ae8aa50aba25545424a318aea235420b49558fbe26b43f387e101421fac55d854b0a9a15842b185650aba11bc18f82b914621f744aa82cb054a2a1a339c67306b928c615c831f0fda157423780a10fd61f6c388870f0faa1f6454b8a31073a0ec41da865b0ece02cc1ac829f136e2ad41f283ef09ee13fc2d485d500ee275a518ca310af92a5e2ae80a1152e1faa55dc7e70aba11bc3f080a10fd60c7c15c8ac30fba2b042bc86e70dd6192c34582cb08420a7c0a48abb06a92b0e1d683310af228c637086e70dd619bc325868b06c20b4421080bb008e28c2560c39d076a0d4c55dc0b30ecd260623884fd13012a9e3ef8aa581920dbc388848d057d2a5e25d8a86930713f44c14a7389261572529c6970af928c609f80f092ab02843f587dd075a0cc4324889709262232472c2b309ca0bec2c644999002152c22d40a181420c763dc823b0f3902860508a970b5616dc3f3831d0fca239423784990e220afc2ab836f01922af24a2c3e5083d239654b85ab063a1f942db87e70142157423c879d04861d141be8499928a0a3423c87e1063e1fb427e87df128a0ae4539828b0a9e255218ecabb152e16ac3f685b70fce02843f0870f0faa1f6418f8abf0aae2b0455287e308fe2a9c3a2837d07061f7c4f487dd0662294c18e84650a3213dc24c8a310bda15ac1cf88e4954b2a5c2ab85ab0b6e11a4232851909522a94504844b07060abc0b687450fae08fc11287b895831c4415e837d157b2a9c3a24aa585ba13542f4ca09154a112a02bc5eb0bd2015a55dca970b561fb42db87e701421f8413983f115761a0c465859909fa1f9455e8abf891a157255ec7ed07e209cc2cc84fd0fca13dc2ab84670fda0fc4139859909fa1f9427b8abd06fa1d1411f81970f712af638882bd08c92aee05087e102822a5c2d587ed07e216dc3f38ab9863e107a529c2710a0208245298598863b0eac150831d11a7234c19f4ab18ad22ac255bc33106b92ad6165845b1142191a51bc1891411190e32184b1146d28c6192814d042228c420f4ab389fa20042cc85690ff12ac62b585ec955f1bcc37c86f71202193c32c844505a614bc556c173008e08140d449458fda13f43f087df13d2251415c86f90dee19dc326835d1557153c22d4aa9816a))) (q (ReplayFast.packedGroup 6 0x86402d808c95db036406a8a9711f20c7c5a7837f160d28ee1e980af0a3a0d6c5518b4d057210d42ad855908de239c1f28423160e0c7c51d818d08be1a943278677152e03641b14a3b94762bb2211c3e505720dfc2118b4f0b0e0cc4257835d153e25c2576c38915da102251dc28514752bb616d82e7078a255c2c58587056a13bc0eb81870dc52b865b583d2953f19dc34c4a9989ee2a7a2edc4bf02f6176c5904a598082010c11c4a3b827608e2470c57b0dce199c34a8a58910705ec116452188fe0a9433386950a422bfa2c2c05902351486115896c87a702bc55187570ab622743ac855908de239c3aa8a3b0eba0f4c2c58589095e14843a984230b4a16142d04521886a103c18f8a2312e21d3c47083c50ea20ae453184f715c10f4e3aa84350eb2156423783d30ea60c7c44184af097e161c39f839d04c21d0439e814908421a0c3478685114218fc44b896b0e9e23843a882b908b613dc290892d0b45220e3ac8753063e1d5421a855908de1d3437f8a2312e21d3c47087510572298c27b85a30b4204f41f2840905b60b9c1e2832d0b0e13bc13081d703b6220c39e815b0e8605244eb8ab9011a2d7c3434a639532149a511c31f0d321a5434585718d6e14c4293828f09ee2a7c55c43d3886a156c2ac846f0e8e1d2c1bf89950e9e1d4415283310572298c576873d07a6097c13087410b0e028439f822b014e12bc1068b2115b61a4434d831b064617d430f857114452bb6052874094c70ae419882a5086a26941a184af0cc6161c450842314c52b862d185a1027a102251dc0af113a1d64473875509762a8c3ab84350ab615642378a3b0ea60c7c592874f11c21d4415c8aad0aee15342b380a115c216942d183e509ee0d7453f845a95c309f45184aad897610d437086e70dd2228432586950cb2117c1688b230a6206345564a3b897610d43a386fd0e960dfc4ca874f0ea20a944b8833105721a4434c869515b619bc45088a90dce0c6c191836106ba116c19f8ac1025213fc570434d876a05245764143863e0d32057c1430b661d4c2d88759063e16ac3ae80af0e9e28ec2378493164e0d3251dc5b302861d4c2d5875d015e1d3c1d688830e8616c43ac831f0dfe2d5c0cb8b61168215f43758a3b0d160a3c46f4a3b8afa1ba432c8a3b0a592d860cb8a9b14d12d5e2d981430ea616ac3ae80af0e9e16c43ac831f0eae11e41a684af098612ec39f8b570ea9273644b88a713990d361d687eb0afa0a3c375868b11bd02be0a188830e8616cc3a985b10eb216ac3ae86ff16c22d9c2ae8375069a0af45a089490eae11e40574b678286220c3a18b610b661d4c2d887590b561d7423784930eaa12ec057cb75076a1cf405780b716cd2dd618f8b738fd615f414788fc96c32d841128b6784461b125b0c5b30ea616c43ac831f0b561d7437f8b670aba0dd43a882bd12921d5c4a6875509760884050856716c12db61eb83c700152d9e2378557092612343aa87570d3b12ec21a8b6e828716cc2d885ab0d3a11bc2ab8493091a2c1c5a48b4d086a2dac58f831f16ce12ec5a78b6d028602dc5b74b71855600ca5b7c35506a60a7c1ce8a530881050e12181430ec52db61a2822516d90bee1aa835305f60ad25b6c34504462c625b5c2430f692da60068005001e2c620a1c143076a2bb25b3c4bb08e22c96592897096cb152c2a6845f14fe0d825b1c4bb086a117c34f86a5114e19dc2bb854d06c12d865aa817308f2264c2bb82050dce06cc5afc64b008e2a5a5aac4bb14c22c8a011c1ab004606c234ec55d0b662c1c1a285b10b56090c0a587b50f620c7c34e8375169e0eb446f8685114e2d542bc4b5d84461ae25acc219009a151234ec3450446090c2d587b50b621ec42d98b070f522d642ae838902961a741ce8b5d0f5a11fc1128b19154e06340cb87af086a0ae422f869f114e2d542bb4b5d844625345adc2250d71173e2e7836096b312bc26184bb0efe1eb45abc18908991a7618f84210d0a1a1c453864b0afa12bc26184bb0efe1eb40c48a0908a61ebc14f847905720b2a294c69d0a512d562b38b53844202825a8c26d02960a425a7c2430f4d2d3612187ae969706345894b4984861eb25a3c167031d2d1613885050b292d0e0c581b2968312bc26184bb0e7e1abc3aa495582920ebc4aa4b3989fa11c459c49a187da268259cc4bb11a12cb627b852c93430cc459c80db01ae2cb44d04b3f851a235a59eca1901412ce61d68b38967721e42d5887a9673106c34186850cde225c49e80d513c12cde42385b710852cd6106878a96671e5c2d58798966308343c44b2f841a1e3a596ca8d12792cae1ce88e2965316ac2ac4b2789761d52592c3ad14a52c8e25d8b21886a11c4221495592aa106a518c8830e8514962b083ed0a4a297c29185211461149637986f9114e1a2c2ba8525082d2c7e12187b0963b090c3d44b1b84861e921a2c24306892c6612186b8962f0c5418985a0962b22845894a9187da13f458986a50d4219dc37a8a9106bd2c4e21a847108b90d16441879a85270a5c149834483d30c2c2e485cd0cfa0fe4136824d052207a403c85d0962302c4030811c8e93158427e815f11a21b841458748961f088c14e436786ce12340cb846914a3011415e459b829214e62b083b511ad0d9e112848d0aba2c3455181970b3606bc0d8893b0a72) (q (ReplayFast.packedGroup 6 0x23d60c684a691cb013c4a981b303e6066a46bc691088923561158444917b2b3c32448af8262033a44cc14912e520561da857c8ffb0c7c23c82ca8dff12542de855e8ddf0aa40be84448d7b075c3d4464383ae213231dc43508ea110a2f5c66f11422aac1b040cd848603322f4c57d10f9151e11286c28a87065c15e4519917a166222cc1871405033606683b184921eca1a2c2af08a10af62438468852b158425d83b107422af4533414b8a9e22bc2274137846a0dca066c2430199035e232851905ba12a42f440cd859a0af4066846f08f211fc57587af0f5a065c4af8225161604da066c14b0f5a035c27e82cd057a1c2418f840f0b1e03343d382a5052a151a06bc14b0f5a0b3415e835b0e0e1e7c3d1831f0f5e12345868aeb09ee1e9c06b86870d6e1bd4297852704120a2c108828f096212f43fc8a2c857b1c243d482bd03ae2c143d7414b8e120b34249814b0f520af40eb89490f5d052e16688e709260c7c57587a7068a15342b0856d0f6a02840a584590bd62d3427e85430a5e0814106877f0312097422988e5004a06ca2a1c6b50d7a225c3458a0d08421bbc1ce863a88b3052c18f84af0afe286c273877f041a283c29886ef0d7a0414345894507350d162498aeb0f4e239c18f83450f6a052c2a184590afe286c273877f041a283c29886ef0d7e1af431f868b083e0f941cd810516a2028222cc14b063e0b342f58b4d0cca1164359842111960e741d78a330dde028431dc25f0b1917ae24985ea8a870b3424984af0a862d342f5c1971296257c112863a8a8712bc166849315d61e9c1a2814b0f6a0c7c27e845908420e741d786ef0a861dfc106852f0d66232c2a3ca3316a5150e130858c88b313f4341868911961964400828b0a5d0d16473840f0a3a163c2b985be85f305ec25f8b20819b2bac1ba8493091a0afc53a80cd05b60e645738a6d06a10b3606880de852b10d437b8aaf0c9a2d2a0ebc47909fa2a4a06ec1d7095213c206cc02f089d035e152831f08fe192c333869505a60b2c06e829506120aec57f8a2b0c8502de06f82cd113a16f42db80af068a0be45838b1d13362dac15e89a107da2d3c11180d9044a2c6405b86ef076a035c58284591699129e23a87fc81b3088c16680d9044a2c6206cc2cd015e266c44e85b716d616f45838345163a26845a78495129a0b3424a834505f20af4057899b113a16dc5b585bd160e2c744d08b4f160a2d341f68b4901b20e7406b84598ac20fb415c8ac706c5035e2b080d711ad036658e8aa7031a065c5a682b908ea10d422f86a50c9e19dc1b180d912f90d16166849515d62d3c166889d0b6e2dac16680af1336150c166889d0b7a2c1c2b083ad12560d1220aca4306e50d161a284f7161a0c341668561082a14142818597075a1584121814b0f3e1c1c40488d5084110565a682cc868b15842ca40cb81960dca166c89d0b7a16dc24a80af0ebe1d743a9856101be1d041a286e10dce1bac465864b0cce1a2c25385470a8616541f6875115d61d3c1d6832107e20f942b087470dfa1d2c27b8b0d0eae1bfc5a28503082a17ac2f68a5b0bc20a840538049059a116416946ff8ac21d1c37f86fd0e961d5c15f8b4514ea16543a78503075a0c844f484208c4b11d421a88148a8f227406f83450dc2232c057875f0b6e1d742b085970a8709b45a944a7913a16f43a983450dc2232c2db875d015e1d7c2b083a107d2235c146859686430c840a68420868b22742db875d015e1d7c2b085bd0ea61d1c37e874b092a15dc2bc83ad07620e843a7855d06ea1d441f683450d0a1bcc4988a5f04e60a34138849b0bda0f4e190841e868b2274057875f0b6e1d743a083450b7a1d4c2b08579075a1d3c06f839d0c4a05cc1118225045a1b1404e803106ad0d1644e85bd0ea616dc3ae80af0ebe15842bc83ad0e9e0ed439e839d0aee12bc06f84950446089422686c50eaa02dc48a83570e7e0094369432f88ea10d44c6423f8e9a08fc3e0431d87da24c42a6835c85f32da437f415b96361d3206fc3451461036e2a1854705f2022c19740af815e0f4c56b8b1e815f0f4c05788e71692036c057855b0ab211bc1e9831d06f20dd406f8221160e02842b389b1169d037e25d80df02b60eb44d882a50a961534545442384fa168a18ec0db015e156c18e837f097615642378aa307a62d345838b1d086a0ae418f8aad14c615dc27b854d0b42226452a431d87a602bc06d8b4f163a12ec2ac846f15462d344b888f905721a4406a831c87130d8433b8608869713e40dd84a681b702bc47380db16920f4a06dc3d315c2036c1a2415b847e1f1a06fc23f0f85036e0578aa307a6056c2ad855908de2d3458e843506f20dd45838b4f063e0a9406d82d301ba037c1a584af144625c21a5c31f0b0e0e7447a40db854a0c7c324864b112e24043438441095e161c1ce896501b610820adc0af0ab615642378aa307a60d6c5a684350572056c1f2842314762c1c1c4831f0696161c257889906c60d7401c8aed052e191c3248adb1142240415182a908b6117c590830d09f2058c5354899960e0c7c1f286750cde18343418a9701be2ae20adc3d3015e14745518b4d057210d45b48b170ab6156423785a50b420a0c4eb84f70a2e116c16e84a90d4a161c2c4864f0cee088c11282e5009a2bb44e48b4f06fe0f64196889902b6) (ReplayFast.packedGroup 6 0x275e24682be93031484373450b94a211b2235c48b0a1611aa4bac50f08d9252e1e483db1429244e26a845091a3065c2348023105122ce243894d1069120e241848110cd20d60cb883190520af2416c19300e920a61128b0e904b004400580130d912086008801300161a3240ec58b14360f1438b48198446151a365c58b09ae0f2436547ef90da16cc42c47db831a09a411c47a58f4a25d444047a58b5616cc4304787909216ac423474d8a16119a266ca390885127624e84cc87b309841ec858d09c70c441a884e90569014e02984e2842f014c10b400b80a6002a008c0530021004e02980128c0f014c303442b80a6275a13fc05304fd0f5602988b280eb014c03a4315853e0d62189c48b147d0c461a8802f06a50c3e1e283d50e2d0ba61a88353123a29b216bc89b088108fe539886482b7106c175841e814721c424a886e80a7014c11f894b05ae20d41878313062220842dc80a310320dfc17440a385ae20d418888210b722a8c414815b0622208405182d7150620d2051c3150e9a014c249882511f2028c3d2431585ae20d42dc8a0700a60c3c189838511de2a8c215849310520e741e682b9104a20644c082a506622b42188c311062a1e1c46847c1891a23623c3c15b1226281a0adc311062620740ad871586fa0daa182c9711206149a11fcaaf106208fc414882d155508fe0298aaf1062281c27e8a670fb61b5c32c86d90d161b4444b86cf11961fbc38a8311060a0c4c55387c1047e208455e881d14ea206423c831f0a5e09bc3c38211041216542cc841315661534150833e957b2abc4188a0700a62af411fc2d7106a2abc41885b9132a207455387c100a6281c27e86cf119609bc2ca854b15c223bc11f4ae180a62abc4188a0709fa1b3c450846f0572116a563c38515012af60eb88208f0f0b5c41a805308f20c7c297852708420834257839d0f0e2ab612e858c954f299c11087da94cf2abc4188a070d9e232c0298311062a28cc4684a0785ae299c41a49f3853e277615c87fc939f0cc40528340929727cc418493986fa29ca489c1d700a52346414848d08c920e627e88d08bab13f410684c311a113762ec86f485af1e9416b893885bf0ae41ae42d790721e942ea87db0ace014c2b982df05ae091411d815b10621f0426e881d1226209425d8471086a15dc37086e70bea1a54198844110320a7c45283830b662dbc1a880b307c1244e3d28245106208ec3e0815b09ba207441c85d50fb6159c0298715060a239c53985b30706208440c84790572050c1d683310cd6130456c88bb014e027c49f48398baa1f6c0298839122628ca2eac7a50baa20e455687a50baa20e42b080531226200449cc829154e20b45634913907215843d280530ae6147437988a70aee09140ad84bb106220944738a73070a16fa416c197091a27722eac3150626281c55345bd80be0482279c4c30aed1376188831306fa0dc2170c2a509760cfc49c857480db02ec1b1405380da20b424a806d105a0c5418780530a8216dc41a85b1107216f441080b70aba0e0c17044d3829a1752174c3cd08550b861be881909ea20720b6c4350572244c4b84053895e20b416f805309ba252c269821b104a2abc4188495139e16c441c87a502da057c37386950dc222840c6823b0f82065c414832f103a2bac4b8881882db086c24a8aa70356008c0c1822505d1032e240855480a7014c036caaf1061014e55e882d00a625dc41a40538f4a0b8416b857309e61254473853b0b7a20840b681b300a608ec3e0819105d2013c05b4053954e001c56b8839062201b418980cb14e6207427a88190706014a0b6c16d031608ec57382e8957b20b417082d715c213cc55e818503160ba43d2823b15cf08943e04abd8f4a0b8416b84f30922091455e883095c320b43d28ae10b6e2b1a570c89d158f09144184abd835614ec4734aaf848a1e92556c26f04421f02555c7c104761e92553c23b0f812a2e3d6823b0f9123fe23f831f11fd29ae27e8a6b0f561e341068a1294d713f435e8a6b1426075c3c54a6b83ae2cd2321c8650c862162533c315062620e42d585a094b708ec3e54a5784761f42509c4bf05f211c4509437986f2294252ac5bf1545280e5018b20948b1bcc2ca49f99142232c4c08a2f056e27e2521c0a7013e25064a08aa4947f21a443b84bb10f927ae46589ea94771ec440087ae9347268c3e34a318976111a516c37d14a1288e2d58a1b8b120c042c54a0d90fe217c2da8876940713f450946b18c522452032c0650d6107060e081dc93df13442c449ed88de15724ccc3b9133119162f3864489c70d4c5b682fa89a7138c2698a448dff0e1437f439b820a0e6a4f4c3c50b0d26c62388b6289d70aac27544f5875a15842bc86e10cde0cc41f686e70cce0cfc375868b13d913b627682dd09e91b7610886dc85270a4c52d44eb805613aa404c30b101126861868abc93230c2c4c847f9861627ba2b5c30b0ff10cde2b58336931b0a5c53548f988f223e24c1c487161525f62388982911b0a1444645658aca295a22cc21908b1037629980dc92e311d44b8494b89ae28fa38bc8310e2d0b0602282c0857f011415f47e981421fa24a2c39d067d24c621a833105720a9422f88eb91d60d0a495c2b9066210d423a82a5088a1a4434c866f0c9e22a41b082cf068602ec023809d01dd)))) (q (q (ReplayFast.packedGroup 6 0x1a2c36c41eb83d61f7c51a86828427166c3b641eb907623343b741798cde22841ae854d0a9e165c3ed845e82eb013c0588ba4824f054403a4035806a1374093412d917e1bd446d40f785720fb41b188bf0dea03da093c84506ee2e7c03d887105721cc4405882f045e03440938ba10f7a03e60a483ed057215b41368a1911c61bec37c86f707660e8c31f86350cee1a2c3268291049e0d8c1ae814701f2024c2a780bd0bf617fc32085f10a0607ac23140f782920fb40eb82b906c619e4337868315fa051c20d815b01ee09cc13840f78c5a18fc2cb8599052215a428282d50bda1954310812d01ee084c086822d02ea05e42e6427184e217b4558850314bd049e1f6822f01a2042411087e90ada09b450c86fb0df218d433b824f06c626fc049812701fe23dc05e4ac384422edc3eb44dd80f62ec43eb431d8e0e1e7c3d187630f520ae423d814909ba155454986cf0db2140c282866f0d160c744df814702b62b0a5d8c035176208845dbc245176b1e743d4847b09ba28625d9c05102aa03aa5d8c377175f09143d34a35919628d25d6c4f50f692e960758b2582a22c92523c173035d20b60068005001e27aa20aca59105a08e20e7c22104620a240fa81b0806b0cec1c380c900f60afc0e78035013a08841b983e5082a1ecc3bc87e904da2ea220ac41504da291a20ac2bf174e11ec2aa86cf0da2232c44b8415174a0d0220ac54d082900d603d81cf06760e1c06482bf044a088c110837307ca00d41d78bab925e1de25d4c3af0292238c2a68644974f09143d74ba5875e24ba0e7c1cf174702ac058822313d62062524c9eb0d85073e19d838701920afc112822304420dcc1f281cf0faf1ebc221c24510e1073e3eb87330d861fa4027856d04da03ac58b8597027e054437d86f30df201d431f863512021a2c0c98291049a2ae41028877036206a4248846f02e6061c4348795086a073c22147d788f6155436788cb14921f5c51ac56d14692926002804f01d605540a88075032608e413485970ada291e122879c806b291c01a83198fca0c643464035806a27fa523c6c30fd20c66027856d04da03ac09f88e2806b1b4436c88970d16291c20d8a49027e03ac02780350fae09b418c4a89886a0a94544844491f70ae40a483af11f62ada522c43b0a0617bc5224ba18ef20e0c3b64b9f90a60e0c41d43198db21a2c19086cf1196106c20b85970b32050418c850515612e760a8811a96ef0f245bb4b9b807200f41b14b97848a1ea24e7c3c9023d17761d789ce852b12042ee407b852a01ec5c8c2450f5501ee0cb829500f62e443db876302922e6c3d483ed14a22e5c29287b0973705240648377044a088c3d388350d720ebc3d68005090223442aa848b0db21ec4345897297331b3c2aa4b9794a22ae415e86870f5a231c4dc46db88b21ae203dc295032e2e443db807b172e1ea215dc0b10d7101ee22a80d106b603241bb822516c2088c3d386b904d220d4002801711a202c402787ad08de122c07582a50aaa1ec409f86db0db20c7c31f864f05a60a4403d82ba972f294415e87ad09022e562aa86cf1727232c50c82210f392e4612282948b270fb40cb859307a713dc2854147828e0f4a55bc3ed156d2df601c803d13921c7250fc0b3170527ae12286b892cb0f6c0308122867b0a944808897067a2592469c3ed066213d43bd886b02920ebc15288d3083523061f68a0b118224f214ac1971606217c43f8a1f06ee214c52883ed057a149443b82950ef2052455c86831196236e50c87bd84421fa2292c197091611a214ac86910be21fc1f68731101620bc43b85c1063e11fc3de85610fb212ec108852502be0a54370827313d51ef643b886910fa236c130825f0f2a1fa410684bf0f7a286246dc8db10f9287e58187b3143e1de4581885f108a0ebc0a48733070e032440c883511a221a4245896b10ee26263338988943f2c0c422885f0e66065c5c880c916c22df440c8223106a23440278b1710d211bc24580eb054a21dc0a88607063e01d40d4820102e6061c2368795056e287c0df4b91870e2c0e0cb8a2d16052e3e2b08998971b21544238b890ef52e2e426877317130fb45bf4acf854a2b3a542c3310de61be444b86771509035e24280d6970f02ac05886c6970b02ac05886a2970702ac05886a897031ecc4228b7f866219125bec0b110312dee156803292bf048c01983db05612556167807d009120d60cb895f10691916052895485770b2c16982bb0c8a01220f2c4e903c92d06005801316812de6165807d064d2dde1ed800a96eb0c5c1654831832e23444184947855e251a5b6c04f05f52d9e02780f296c7011c04e80ea96c3065c11c4b5f86aa009417d4b578c920b2a5a8c18b030a1b0a490c18912412d2e1bb8934968300443624b2780a201d2592c15500e92c8e2d885b310b92c6e00580110026194a412c78d09ae209258bc15501d62c3e05880ab0d85223e10b888e96171ccc11c8a8310312c1e28a850a926f116410c89370d852bb60ab877895cf0f2c38b4ae189ce11420ccc19908d1248e0c8892295a3062c02c8032957b0af45168acc955f0df44b74aab80d60572553c0b10097012c07948d1809e065c11c88d10042181c075495f890e257a541c04f13f603bc303802d035129b61c28a3894cf0afc4b74a39819228561b78a078aba) (q (ReplayFast.packedGroup 6 0x11ec18e46ab93861a26159844a8cf70ae41b14621816a1b0a29cc2210a7208e218ec2b907da0996310855481f3099401a82bf12de199407c83ed0f660c743d740f9845e03441108245105e202c39888710fd203e43bc4665972e214a144c06f00e2296411082888c87030405580ee8c5321a412287ac8c4301b43674265806a0afc4b78221126a09943d98bb50f5d09963eb8179048a211413287e887d307ac3d74179848a214a036c66f00da05e2080c79d14321ea2074c103173903965c0877880f720a44b7403580f600d4431887501d2215c1f487b705720e0c424822f01a204043be80e5016202ac093c2230c6d039615c83831092049c05d80e5139219c433a89010c1a19342a8862110da10d423a82a5065e11140c68a468c4303044918637046a254a30ac29f0ff91546249849510da21ec15287fc82030cc40a480a5075e19141a083e707de198c33686670cde177c37386871392043c4b9809310f602f424a890f0bf6220430089110201049e11182b9024e013c0e7c2250c6d049e5d982230706212439d80eb039e049c0a8846f092612541128193082a21b443d86370c0e10d4152831f03522b6c0c384bf0f310fa601a83e90f6d14a6314857887d300d4164c24510fd0a5e19c809106c106760c181a9042a086403a40e986fa01e64bf887e806b00d403c807b10b6088c1be884b070620f415c87ab033a0274074827305021dc45c78861121e217423c84fd05ea216414b822501710a5e010802d005e06340d9845308c208142578528833b00d41c18079107a01ec42d82c904460df442582970ee202941408b8f10c2243c42e82f510b20674191c2250d910676027819d01d50bd619882a511d625f20cec9530316064c0ce42818662124c16188590d3e0a9414042c986fa212c15c8383107a1c8c39087fb0176030406280e5139219d445f864d0cb21bd416182c9040a085c42e847909fa116c297854b08760c8c18d8b450ff228ba164c929036206cc364818d03160cbc42c42c38926125442c897d10b90a5e112803504460e0c03c883d06fa212c198807b10b61b24110804f0fc2073c2b68493092a216442e843512fa19342a840db84461a8a03cc03500f6036c111838306fa01e43d78841109e0cc41f686450eea02c4055868c80f30e0c1be807907da07a419a83190c421db40eb859b0c86210a0f4c3ed013a2e0c05880ab03ae0ae400a8a8f092a243c1d68b8680f302741c1837d0aa62e7c40d87a90e3a1fdc5c2876f052e05241d781e9171a243c4288479063e13f44b986830d1e1a2446585df0cb20444332852f00f20bd41458209156507a61d781490ac2166c4f389970dc21b9c375854f1142232c333868b168a0d1c210880905920b0c35540db81b600d41c1837d00f60fa40f480bb07060df419a86150632188440b87190fe603dc3b6462189ea1884321c90f17190c6624a83190c430fb4198864503ae1dda30ac0e5018a0304020837d0aa62e7c3b78149075e0a5c11186a30b9a06cc102821710a211e418f84fd10090a5e1be876f02920e0c2498495052e12921f4c0db017600d41c1837d0aa601ec1f48841109e04b619883ed025a0d7a1f4c0db01ca03140608041017600d41c183e907da18540eb82b910860d8c24a82170cea24a40d881b30c9a1aa40c6818b065e20fa30ac3ed0176154c096893c87d30394060837d0aa62e7c1f482230d4608d40d785cd830e1e2c0b9818b109a137421a8475054a111434a86e7122a243c42a43e988de155c2498495109a1374428831f09fa0c1425784bb10aa09842c441cf81d62ecc0a881cf0829036e11280da866b1ea43d3876307da23ea18cc1d710850a5e1be8553173e1dbc42881f5875e26244b541eb8d7a1ec206dc03504460e0c1be807b03ea067c02780db03d31ebc420884f17121dd20cfc6b90d461aa45c4868081b707d401a822307060df411780eb0442028413685390472064c0cf80a104da15b409f838306fa034400b80db033a129421a81e907da286437986f90bde19dc345829706622e6c33d80f90ed907a61be8383094a10d4050856d0aa62e7c3d4871d0fee07ac3b783e907e202941d7831912d605dc331866d0c5e17d431f85df066a07a4088419d91ce124c22681b3011214ec2df8921043d036e0ce80da8a7304cc5558288833f1ae435186a90d020fb45d440db87060df40b9818b030e067c18c84a514d6036c3d3876308ea0cc41d78a8881b70fb409f85cd10861db423a8a930a7213dc59b80da8b9b0fb44698ba9121e1dda252c7ad171620fa18cc37d0aa62e7c3d4876f109a11d4152896b086a28720fac03504460e0c1be807b044202842b6826d03ea1ca440188271082213c346833111820fb450c801706321bec37983ab073e18d42f7824f049a12940b48093112907d601a82210142088c1c1837d03ea013c35186a904cb286415c86f90cee2ada0fac035044608840508bb306fa01ec075813f02a2105414481cf046207d42378557092612540d4856904ca1a8c266c1d70029099621a817304da15b40c3802909ba0fb450c88e30df61bcc1ce86351202093c07a8121099a09922b4c64310cd13764268a6b10a1118e0c981a88767085c0d94035806a0e8e5c8885e84e702c413941279766049a16ac5c90c2a063a0bcc8cb02f109ce05586c884e3) (ReplayFast.packedGroup 6 0x1e6c26680350f8600dc3c0815d11e21f3453984d38f9207a60bd81e282bb1f0c1be8a2d0f8a2e243b2815d0f9205ec0f4415d8f8604b43e581d705721f3455b815d117e097c37a8b3c83d30a940f187cd0f421f2c21a82b908ea111454f8ab683c712fc10688ff037d00de26680350f86078c47887cd14e61f2401b81f50ec900de01a84cd03c629cc3e488f10f9a1f0c38681e909a6079435d8161044e028401b856d0f7e1eec385855d08de123418f87cb09fa26ec21a83050de6292c25884bd120217bc37789f083cb0984539804f0162017c09880f30066055403a821503ca0ac2269c18703061aea0f4c03511e21f3411480ab014200dc2b680c30f8a268c1f688c10df202ec34580ed027e2ae2061c0c31429078e3e187bf0f761c2c1be8a2d0f8a0fb419886450eca098426981e90f92078c050856d14321bcc54288970bde0eac1cf8969014e027c21b41e3945a0df43e2826103d2089c11486bb009e02c402f81e30066252c15884dd89d21632269c37d0f8a0cc41f687bf0f761c2c0b98189030e060c3e486bb011e08a4050856d14321bec3798a850c5a17bc1d5839f045a029c21b44d1848a1e6a0e0c2150381133601a84a58f3610e612287ce87e30fb421c43b388fe0a9445e82ca87472684558859486bb027c3f8431984c21dfa189c5b709be162c2c483c909a2186a16bc561167e15844ad42c387da2332140c0b10b7909c60a084d2842700ac15a41e9825a1f2c0eb87cd02bb13642db8588825b1e8406b4127820a273a054c6690a960b5a051c05f12bd0246152878e806f09bc13687b8806b028c01b8035015a02d40934035806a00dc0488a7316da028c4318035006e024455f887514ce215c45288d9092a16fc49a8a7310da0ae443d80ef01e604c4060815d0102022405480e585f600c41aa40a9835206340c884a70c6e1a94019864f0c2900de05187b7014600d44248091157e21d4539886d10261ce41178037008e0afc072896f10ad00de0518849006a024455f8a3910ae0cc4431887514e621b421a883710261ce411780e508ea0ae449582a502e605ec3cc80f70aba21ec2a8831f0c8e192456d8ab51142225c25884ff065e0cfc4088619006d0246051812d0f6d0076198847b0572155436786d10cde225c1b0835d06820cfc0948091003a2a9405485f90bf504b605182c881cb0ae423a80d106620a9449582cf02ee05f432386490cde225c4e4835d068604a40488940814700d40728abf014628e442587ab10b604b446c849510ba0b0c35086f51466067e11087e0825b20f455f8a39109629cc42c885b12561574115828081ef125436940a381ca00d4051812d062603da096c8d914ce12541f440f781460394144803514721e9c3d48a730f5a1ebc1f48335125612541388173018a0eca051c0e5006a028c02782bf12de03dc46c84950446089410940f7806a028c15f896f03d2013c1118225033d028e0f480e5051200d4539812d11b2299c2378495063202ec06080c50746028c1af81d701ed028e53988d908de12542b48319018203141d183ed0176154c05a80f3027e05741f880a315721a0c4658a1916a50fc607b8a9114d6063422c40f78eee1cb4403882b01ed0e8e2b4876f10361c743fb884f09ba21441d186a3032206721d1c31f09fa10d40a480b5030e03cc0ae807701021164019818d053e2c4c34f86a51142240434586b308822ae44458af90a5e12c41f882090bd90c660778223015a02d4109c6a3099a1a32096c0e5006a29cc0f48a39094a0a2409680c1018a084c2ae83190ede20ec42881f5829207d2109ca7311e2125415e8217171a06440d9819f07460fb446982128747213c2e6883a825b039401a81e9147203bc096809d031a26b453984a50aba0e8c18cc3ed063221045bf877487471dbc427883b10a2259c27e8b150cc507a60f48313809e00d453380e5044608942ae868d0d46125426641e9806a03940f488a511b2125449a85be83d300d4072828914ce09c406280bb0c8629cc189807502aa07a4079435f84461a32189c1930442028413682bd06260fb450c88c10df20d7c4204313909e13740ce821513ee1a8a15ec4950d7909c632180ef03d3088c0588b8503d21a32072c0e5074504b629c80f081cb039401a812d0e6621f42b08271032e1cec42985930de6229c0af8a51057a0c4c234427190fa21c4533885307da09c42cd877884e321f413880bb07da08843f48a190df20d7e33b867a84e313d44228733083504b60728035025a0a2439d87db04e2106c05d8197172e0fb41af86cf0aaa091423787b50ac2164c37c867706c60adc23447db972e0fb412287630b361ed2096c12d1585106e05980ef009e29a41aa4271972e09145d687a684cb11ec15c8264825b00d453340f9883609c42aa40e5825a00d407c82890e761f6c429877907da0524072885307da065c58580bb06be1a0c20d839d0a9b0c4440c435f87da19bc465835f0a9a164a3f9c197090e260c48d47db806a0a2439d87db172e0fb412287630292089411182210d721e74188856d04da2caa3edc03505121cec33283ed048a1e9c3b18b930d062332096c03501f20a2439d81970fb62c2c42980bb025a24d442247db848a1ea45c986cf0aaa20d424087ac8e77065c064896f044a2d841118a8305391af610b81b0863b))) (q (ReplayFast.packedGroup 6 0x1fe2272c82f101608bc15086410bf602f4049c093049e1ef203fc2b9066215841b781e3081e01fa24cc1e305ea0dec33282b90ac220bc405840f10d210d421b8475054a12642b284b7098e190432e83db0c8e2de21edc3310be9053e17a81e3070a1bfc26e8a8114da053c3da886b10e621e41ed8854829f078c17a86ff070a053c3d7823f10de0fa625d898102bd053e2b081e305ea137437f838506de103c27287250ffe208c426886706620ae403fc4fd08f21d2419b83e905ae227c260860b0c721acc37083f5116a1b74148852f00fe053a272c561086e0a943d88851057724ac11586c0815702ac15d44dd870a29ca26ac3b9149e22d2105c2a5097629845184145828a082a252c59108b5082e1058290893315dc3738695118e25c42aa8868886f11c421b443986620b7a21bc4bb0e910bd617a875b048a1d0217ac36f03c61d0405b8759086e1d742dc8aa3132a239c2ac87570ea21d5423782b9086a0a9417a82d70456235a21bc4370eae0de60cb848d157e0de42344437816e1d6423c8749095e130c25d873f0eaa062446743e98ac211e440087490de6130425988a70c820e942bc436f83c609bc1b7829301be1e6c3e882450f9e1bfc1c288ef0b721f34249848d132a1f243e587c507b724ac11582f4878b11d449843b195de15521b7c28b04de078c14980df0f3609143e786ff070a1f34539855d0f92123459c87ca867b05cc0c3818b06de09144388795067a21a21b7c7af0efe1eb419ec91509921a5c31d4335835206bc10b846f0632091443887950baa21da18cc7af0efe17543d8429384da09de1108af30f3909d62aa88c3065d09c615c89c914fe11820f1c58f0676006c3d5858f0676006c01a815d8e8205741d841bb816e16fa0aec15d0e81058605b87b081430f6c050415d816e03343d8411f87920e6a050c4e50b1900de2f38660803700d419a80370036090c01a8055816e1d6200dc01b006e00d408f80a104da015208fc11f04de090c01a82210e85047e00d8037006a0156121805481eb26241a340558ea61d742b083ad13ce1b844658595100213dc3ab8b0d01bd006e01a8335006a0c641218037006a006c137826d16a61d0a00dc03700aa00d405b8759063e037c37e87470e960dbc3a2811f0df61bcc37c86f50c5a225c32780f50eaa0a9423f852105a612f40ae85390962006c1158177145622520aec2a5120208b4053809f088a057419e40f5831203d208fc56d023d03d627388ce80ab00dc01a873f078a1cf402a825f0e8a15b406f80b70eb2083418f80f502e605ec3aa88e70b02047c50486f70eae196423c893281eb08342b686fd0e8e1d2c08f86fb0c7e18b431a8291045a09340a0814d014e027c3894055806a00dc39f86fd0e8e1d2c1b787450ada037c05b875900aa03d4116817b0eaa0fa40a0814d023e1bec3798635112e09340dd81b7052609c4408411f900216543ab84f7161903d6106856d0c4618ac313862f119622a431e824d04ee165c13a82910376104c0a6829280ab00d43a28037078a02dc3ac873d013a08ac0f187550926239c0b0820d0ada0fa409f858d023e048c25780f500aa093c0ea861d0c6505861ed83c90afe2d040b0868887d308342b6855105220e7431c858d144a18bc46584e51682093c5148596878b05241d789770aa21d621b7c0350442037a1b5c3db09b90cd65a7874e8633090c3a94037806a0914121875a806b00dc3db8035006e26ba0f2c00903c90b5e27e88a11196126201bc0370f5600d401b82c384761f1a0f2c49311c9058626a89c2806f00dc0b088a5006e05840f285bf092a23620f2c03703ca0b0c1c187c111e20b041f442c3806a0794442879a83cb00dc01a81e507061f0447882c104761f2c3e681d70f890b065038a7506de29cc09d840b05b60f1453741e5847600d421c4037806e1e9c01b8035122d00de0b0803703ca0b0416187b485830df42ad855d092a16fa0f2c03702c200d4160823b006a07943e883ad06320f9416b4319940e0daa160c37d03ca0b0411d82c389ea1ea2160c23b0f6907963e884f50f89058601a80c7910a129201bc037018e04b611d87a68203012416940c7806e15a40638101157e23c4137814904760ebc161410184760792063c161006e15a40968abf018e0b0408040c78ad200dc0b0812d157e08ec3b180c70f5d04b61be8a2d020308ec3b187a90632097c08086f90dee19dc32c8ab705721ebc09687a10f5a0c4e3d8830588fe12fc18f870282c300dc137856902c205241d7823b03ca23c455f82c38f6229cc3d68973054a1a0c34288cb112e272c51d41e5875e04241be8a2d066a1ea43d78331058604b43428acf0f59058601b8569062623c455f84370f5e1d8c1f480c791e21ec427e87a30f3e1c1c38480c30aba29cc23787ad063e0c141528435097e12c425e877f018e079405086b90ada28cc0b086f30df2240452585ef0c9e111419982d30cb6006c2e94519809e03ba063c55d13ae0dbc06380410186089c0f282e3142107960c381e4862709bc1be8a2d04761d8c3d4833107da0c4c3d883e9063e123409687ad054a11fc513839d0b1a12bc5108518850304141e482808147013c0c380a28ad3221401b4551841a25ec4b94539813e2932266c30d0616166221bc23b006d05761cf8436824f097c0934037806a) (q (ReplayFast.packedGroup 6 0x2d145a34167886a1b84373862f1142232c2fa8695049a0cbc5a283390dde059c16a437584da08843f3434b816a0052080c561137a165427d83f507e6140429182110696174415185e5146205f4080404b816a012a115c58f0f5a00d4115871b0f6908ae37f822b086e1ec2160c055003a163c01a82c109ba20fa160c58f006a17f400e858f006a2b1c42388410dfe10dc42141d7870a00d202ac01d0e9e01541ba875d0b1e157455f8a81092a1d5c3a982c103ae1d621bac055076e01542ae8abf092a1d5c21b875880ab00743a780550eba037c1ba8a5106fe1d4c4bb875907462c143ab40558ae600743a7837f0b1e01543ab81bb1545015600e874f06fe1d4c1d18054876f29cc3aa43a386ea075e0eb8750807b00f401d845e87430ebc4c4438988821a54373898686df2c0c55f436b88ea2a220f2c18b03c90bfe25a82fe869713341d1433d87422b6219bc4711405028e00680a285830dd41604329800a2a0a193c00511a10c66243883082db11d40b642ff8ade0d2a140c25b050105d60028174833b003c0ce42f5809a2b42175c26106d5030e1be80c2859f121c4f2421385fe084a15dc487089908ae3a085fd0f5d063e30b818e84172004464897c83c71584126849d02bd007600c8249003a035612187b2803b006406881e3016e2c7c1058b6b0b72265455188e7163a2d345a482b911f225f406a801d0d49082e00c82cd03c60de400c824301a202dc58f82cd169a11e4111822516321d2418c84af0976061c46787ac81db11fc10540bf89760a942bb86e70cce1a5457f408f832e1ccc0478b0b019203040628a510455023e1bd8a510a49006600c808f018d028e1ea80f301da014405f8074811f078c00c808f0bfa037a047c019018e023c00c81e30dfe0acc0518a5b0f5d0ace3d8826584761f32051c019011e078c1c28a7303c60e14545843701272a0452b87b4811f006406f401d8cee272200cc36f05ea006400e8197048a1c24049808f019208945b0822315061ae2047c197011d024e0cb81e306f6023e52885430a4a120c2aa86cf011e15b413b407f841a2a7200ec019048a1ebc2a982f506de11ec15f85550d9e1b44453801d00fe25bc332407f919619bc0f1833b06620ae416b832713921ec42ca80bb09ee088c01b87ad0922024c3b188b500fd024e0ab80ab01d9007600c847b0aaa1b3c46582450aa60bd41b781e306760dec332833105720b5c19387b10b2a13dc01b87ad0922007403fc7b50b7628f403f401d8032154c0f182f506f6199413283f308f6155436782b9064e1b4445382450f461e7c11788b50ec600740ab8ba3076e13d200cc2f506de00642c781e30bfa1ecc144819701462c2c06480c1018a1994528854310d2024c115c48b111e06640a7c04f1491028e0f185fd0f66065c1bd866514a2150c2928869012721dc1f4887d01260ca4047409394a2150c434833b0cc61a444b4809d014a08ac3bc81bf02ae1e5413080a31031023e46583d30b29006617a81e30b1e0cec15f814f10e2006443e82b305d625bc33283290f660bd41b782bb10d20ae419881e3011e191c3318093059e0d0c023809d014a2bb407942bb866e198c34882ba866f10d41ed42eb90fa0bac194c56d0f790c9e2a588a1094a01b2159c87108de11d423c886910ee16ec26c833d13860acc16e83290a350bae0f182f506f6199415c8331105e202c3d9836f081e023c32386630d220aec4348093059601f41678343067e291405382eb0092178c2f286410cbe0cdc1934093857220bc398829f054e0a8419e8877066e024a19ec49109b2112a049c4fd10021bec37c86f70c6a19dc32689c908b6024c49f42bb886a0a9446a8968811f0ae4198833b11960b5c2ca887709ee16ec01b88690922136403fc5411386112c19482b2806f10d42fa4019829e202c398882f10e21ecc0f182f5057e00644b7866500fe21dc2b082bb10d2124415c833106de023c01b86630dc222d40af85790ef212bc1db83a502ae0cf4229829f068614e404e80a7127e03b405d8388806f0cc42b08036811f053c43881e305ea0afc00c896f0cca0ae4198856108ae13543bc8157011e191c33182cf15920d0a047c3310ac20bd4337808f13920edc05d89df132d115e0a7880b0e6220bc43887b305ea0afc00c896f0cca01fc43b8561057621a424882b9053e0a8404786e102be12bc19e8452811f20bc405873305ea08bc1b781e30cde232c03689c90b2a0fcc1fa80bb0a062c2c1118641032617ec1ea80bd13f6023c52442bb854a0aea00cc14f10e212644058731105e1ecc0f182f506f6199403f887709220ae41988561045e0dbc00c84570cc61b840af8579095e0edc1d2833d08a60a7c1a18539014e291449f86410be60e242fd86f514022a9222bc1e305ea0dec33283310ac20dbc01bc8cb0b2a115c2fa4019829e21c424c880b0e6220bc0f182f506f6199403f887709220ae41988561081e139445a815f0af21de425783b7074a055c5d1833d08a60a7c27a86470cc60b2c03e82cf06860c9c00c8037009113d617a822f06de19bc465806d139216541fa80bb0a06088c0758641009e17ec524808f01790cf619e881889cb078c17a837b0cca0ae419885610e62202c1b786e10dce18bc33788cb00da192c33389c9168a16541f983f50a06139403e833f076e) (ReplayFast.packedGroup 6 0xfd653b857a804b00941d143f387762b1c01a40dd855a03740d943e9939a2d5a1edc563096e15d21eac897114e28121e9c3ed06c5058627c8160879f124c35743bd811e26ca1ddc38314f50ede245874c866f241c4b4419d897e0cda0c8c19103390ea61c182fa874722bc077438b832a2c1a1bfc5790afa159c57243798a52159c2aa87830fc61b442648a3686eb16a429a85a48673056401a4065861a0194283433584c20bac3658588838b096c02f803309d607140ee4333876a25ca192c4bb107d0c560b285c48603065c23542e993de207216bc30109e10ad63d885b115890a4e264827b82f618ea026c04d030e00ca0a5c8a1112e052c22f40bf897611fc4d2854b017d09de03a827f1121021e3038087036109be03a842b0a2a168a136c3c91049092e0bd896c83f3122456e41ab83f219fc1fb414f8356053c4cd421382f6239c42c41ab848609240d5420b864a1082101c5ab113907ee25581fb0a2d07b635b852a83770ccc1a0411f8806047a087c3af021d06ae0ae87b282cf25a4546843882bb0344057414f8492023a00cc019175e023a085c00d000a1b12080c2210f85023e047810a81472b3415f408f8202023c068824302ba1eac2dc898501450406080810b81aa023a080c10b011e04040a741618876116a080c10106fe29cc085414f81a2163c0dd88e6828b00743e1410b811e090c3da810b0f59043620f8a7905a1042e08582cd011d042e04780d1021604343d781610b1e147452a410d86f21eba085c08f01a210dc085815d0f55042e4ce87b08203023c051c243012700743d3408f8b1e01543ad80350126040443b808f02160f340a2408f80aa040443b808f02e61d6c2c7803501260e0439980a309222744101810d089a053c0d5853b0a7a085c0a98432829f01543d981911231028e02a82c1029e1fa4136805510d221f408088770eb61ecc2c7803501260e044178731101608bc0b380a303da214c3bc84750629080e1e08ae683c7084c15a82fd03c106d60568620820301543ad858f006a024c1c08101036a0f340f141b58126040402a887d029e1fa4101839d13ce1b844658a330369080e02a809302021d6c2c780350702078e0868223058106d643888b30581053e02a824b0581043608688b70d850406047817300aa1d6c3d9858f006a024c1c0886902f61e5408083cd09c62ab43f4826d05821fa42b6873302ce214c1058871032e2c2c0628819009e11640d4807503ee142a080c0550f6621a423f851d0eb6163c01a8093070220bc398880b10fa28fc0af86e10dce232c3258695110a1f3c0b3822110a61fa41368100811f015404782c082170e04085408f811e01543ad80930b1e00d41c083cd0a9905162dd8a40821b0abc149410b879a16ec174408f80aa024c2c7875b011e1de4051c3cf0069023e02a82c100aa023c3ad80930f66163c01a838102ce29442a1887110a610fc137887d0ac220bc398880b028a028c2bc839d116e042c08687e8821701543ad887d0b1e00d404983810e6609ec13c83d500ea014407880f3046e02d449b86c3030a0cd2051c0550eb615843d9858f006a024c1c087330dc21bb431788cb0c7e18b440088770922053c3f4824f045a02740858291040a028c01188188147064c0c8823707aa028c4fd8a48829f09ec13c821707aa01d402889c101e1051602a808f0eb6024c3d9858f006a0e040b38a510a8621c4429843f04de21f441787311016092c3f4814f12220e74086c10d0c4608b404e8352821b24441dd83a90ac218bc465824f049a26f42ca8801168a043425181e30ff208b44798144829f01543d9875b0ac2163c01a809307021ccc37086ed0c5e232c31f862d0b2a200427b88770922093c126822d021606d404e8291040a080c0c9819107aa028c0a780f2840708e410181b1018a2c9a125c24b04ed023e02a808f058322143e7416795a6032415f81971615023e117805510d209bc43e87b30eb6163c01a8093070220bc398880b02ce057c51f81ed011e11d415f8ad310a60c5413b4293816a0d620b3c0550eb608bc434826f10fa15843d9858f006a024c1c0873110161b8446589bd0b2a0f9427b829306b608843f4816710e2065c285416788ea059a149c9e30cc909be02a826f05261f3a115c031053507b604788708127015400c884480ab163c02a81d714e60b042c78055006a07b4049871b10d5024e0f680550582163c01a81d70126163c01a86ff0f8229b4563885510e621e44be86a10dea28cc3de41ed80aa0b042c781d704562a2c3e088650b1e00d437f886709fa208c3ff8561045e29b42ae884d08de0ae41ba880105ae1f5437d86f70dc218d4326815f13ce2b0422d84c1087a08843f4824f049a0e4c0f6818f0ca908ae02a82c104561f0419c8a5b058201543e0858f006a1bfc43784bb02be1b9c34a864b0dc2232c40188270e52075c536855d109e11bc080837584da1ef219cc58f006a1bfc0eb84370566163c01a86ff086e1cb4403882b0ac2103c19d822f14da1574144885108de0dd411087e902ce057c4f38b01098e0e7418a8777077a055c059841b07160d644b0821302390c562b0816713ce0e740af84c71602245421a83a90caa185c19c86910dde0c540bb860f131a03ec37885f6862b1a44311822d088a027418a43398c5e2284465824d065e))))) (q (q (q (ReplayFast.packedGroup 6 0x9b43b880a511ce2ca44b1823f10b211bc4258435057225a40b387dd0cc509b63c6826105d6175c1368588877f126441e814f0ea6007443188610ff6207c473885902f62b5c5948963047e2174237884b086a0ae425f820d05f206fc152833115b61a44052803706d6284c18d839109420efa24cc499094b154c047449990c61e94266449795d6275c1598ad3015e154c246c08f10f5122e15c89c9153e25c2242c66f1142173a236c1cd09d911ae1138229002900160028b24845700141154087800a021a13bc00504ed09be002826e857b001415e434f800a0d3a18cc005063111a60028a68842f001410b4467800a1b5214dc00505350b8e00282e285cb001417242d9800a0b62232c0050c0d10ae002842a84ff001413f4455800a1942221c005129d01d60028074864b0c94421403f875a11fc15284bb131600fa202c14f0d8907ee22a81fa80371dac00d438b8716006a15dc2bb00350ede1db801a87ef115450b426f84de006a1f8c94900350f7e582801a86030c0400d41f983f2006a1b7c36f00350e962a1801a83cb11540f243678fe6006a06bc0d700350d7e462801a869f223c00d434996c2006a19bc97500350cce55e801a859f0b3c00d41998332006a193c32700350c6618c801a8643142c00d42e18f82006a15fcabf00350a3e586801a85131b9400d427d86ce006a123c91b003508fe551801a8407282400d4195832a006a0f3c50f0035076e288801a832f065c00d41cb890a006a0ddc48b0035066e246801a8227115428b410b88aa066a054c46d003501c6233801a80df11a400d406788ca006a022c455110d010e22a84968083115415f403f854a0eb417080a9067d00161fb8004801f0e940dd400d82260962002c70d000a163c1444005801e003400289eb001e00140068637007e1ccc2d5804300821c8a021c03f0e662ca42378005001e003438685ab008a010c3978aa311ce006c3938435063e02bc4528aaf0d521c7c1528331057226d454c8ab4808700fc10187328083003c32b8040807f003c01f804196d2042a01fc7370396159c386807100ce010c01f800f000a0034416808f0e6618dc56a86c900821ba432c836f15ae006c397806f0e4e124c0d881af0312087a037c043007e11c45aa84bb02e606a410283e2808301c40378067007e003c0028041001a26a41698681124e23b20e5c70d00e201bc03389c482d305843fc41438026072a05fc17b037d029e04e80be80372e9c00d885b094a21c41c280a70ab503362b384f2814f154c00d885b0b66126200dc7af00361d5c066824680371ebc52d87af0886006c1ce84c710de103c11f838306fa2104427831f014e21cc24e855908de050c33486670cb21a1c1f8887512e6105c14783e5152a14ba0a1c33100360e7419f82a50955029e11f83831082006c1ce84c710de029c34288a7139a15f414f82a50665029e2b987af081e00d400d823f07060f7c08484c710de21041be884f06620c7c1ce88030e52237c20b828d02820f9c0a1827d0fca24442b386e109aa22ec31780a7013e093412781690b95050e11f837d109e006c1ce84c710de0c7c20b83e707ca0e0c42088df028204fc190840f006a076c41388030e561ca411185a50aae136c11280eb0d1a02ec06281430982130c25985ed0f22079c5ac8074847f131c437840f066e21cc11f84bb13da131c437831f10e6006c1ce8b72866f12742ad42c586920d3c079401b974e21c40668ba710e20b14420801b07060d4a199c865095e130c1e7879085a70eb448842c58f5e08ec3e582c503b708940ed42c5866621cc1d684c710de2e9c43882d3063e0df442787af04761f2c00d82c5044203ac3f2813f11fa2442199c4c710de2e9c438831f0f5e103c01a849d1652161c473846f095e219429086870ae10b163d7823b0f9602ec5d38871098e21bc0a184bb098621943c88493031208d40d74143875a0cc40a1857d0dc21b9c337866705890b4e3d78ba7098e21bc207803510e229ec11f887309760eb44c0857c850f0524199425d83122b820edc04f06bd006e3eb80cd09ba0cdc26e846b1082027425b887309ba11ac42084e309262194152846f098e21bc18f809d12d219a430682d3008e196444d840f0f5e1cac00d887514f6161c2eb80e7095e14c44b6895d0a4e08140b9825d03b6135c27484f70352208419685a30b4207f420289d308560a1a00dc40f0f5e163c00d44e389ba156225bc4c710de02fc25b44dd88d6210406684db8f5e103c24e8873013a13542b387e5047608843e544d5875a131c437831f07aa1a1420b83e5057e19ac38a884e893b16ac01a446b974e21c4263886f063e11ac432849d10e612ec06680b3069a1dd224ecba7093911ae5d3887108d603363ab84c7019a21ba235cba708d5033606680af10e9097612e84830b15091e12388708903120435844cf809e2d0a263cba7098d12760478875093a21c2266c8a5015d131e438808f15ae21d225bc8e710c912ae2498864866f258c42741bf866e06fa252c14f0ead12761dd80ae8933023c43a4489849e22e42bb4487848a023a241c5b90bae00d2235cadf10e1115e26784db0015111e25d847f0881034e1da80d2804b0bec1aa8007004910de19788a30c75106e10682910bb218f21fbc23b0e110bce26581d505e6111a1e9c66f07a5) (q (ReplayFast.packedGroup 6 0x1dba271cadf02f1121e24387a889bb12442674487890e215a26dc6a308d2146206dc04f01b5118e10a846283f707ec2d444c7843a056418684c689b3013c2a244d5951a1772266c30d0085131e01486cc893b121424e85ea884f109c10744b78cc61772241c2b913922a7c3124469815a02d435144458f6212443d644278aaa27f450543d9857211ec2428b988797210c41f876d108e12ec40a439987320f2a1eac1b510890f4e1dc83d4879b211c05a86c6877b00bc23441bf8f6621a442988450f2a1de405281be86e3083c422434b90d61f8c3c789c71125069e0ac815300e90696056834a82e30f4c367416389b21632061c8810f4a10fc2db887b0f6e030c0b881a50f320f643be81a713561f4c0b18857094222aa0b1c149063e11fc15c81630c56193c345837082c70c7c21a82b90f6e052423f8813077a19bc45089bf065e0f341658adb0c9212f4480803702c611121e6c29f05460d5401b809d02c608b21dec6470d060dc6165871108410b3621385e083bf082455d41a785c209f4166875e834b1edc18284bf0d6a240413d82be82e3155c01a40c38f6e16dc43d831f0aa621241de81e903ae1e6415f81f50efa0984241839d018604ec42b40c38aa60ef40eb8a070f6e00d42db887b109207a43cc85830afe030a09dc33105720eca061c0c313b204ec0d381a5009e077c0b8863682770dc41e6813b026a03c21b8c7b706e226ba259c2b9086a0a9436786d10db219bc45089010c9e10e44e4832f08b625c403e82cb025207bc24f851f00c912760f78064893300fc25d819f098d10be15c86e10dce19bc325866713922a5c4f080bb16c50d9e0cf8a7285ef0c64060836681f311ec1f282f7029203e207ec0fb01fa10ba247c50d00e91226244808e886310c40ae874e8913092400c44338aa6067c2af808f11d110c6047884511d203b60cf855a806f03b401b442f81da225202bc0ed00ad10b6076898c885303b42f6442781da171a212c0ed0c81103e076865a881b03b42f8440b81da1742204c0ed127d10062998400840f13fc103852e88030c1c2d343ff8b5608fa076c0ed0f450b562b38488807700ec16a424b897e092a1e3c3c707350ff620785be870f103c1c343e1881e0f821eec40f07b90fee20785c087a3103c2e143cd881e102a1e5c40f08110f0e207840c801f10c400743c1885e003a1c2c42d001d0e06219800e82b30564007415382a6003a1bdc3c3001d0d1e213800e865b0f04007432b8852003a191c37b001d0c36195800e86171094007430987fe003a183c401001d0c061fd800e85ef0ff400742c38796003a139c3d1001d084e2da800e82af055c007420f8702003a0d5c3cd001d067e1c2800e831f16bc00741678b72003a0afc5b3001d03b60768245105d03b6076819b02be20cc01acb290ab216e401a415f82be053c3a5415f81da066c0cf40ed861a0c241838245105e06ac4118435041e023c41b80ed1066059c0af85b1031d057e0af855e81db0914417808f106e083c0d58823077603b20d5c1ab041f090c3a541ab848a20bc047883715aa239c539849d02ce20ca0cfc1670ab9063e41584bb08e2298a076c0ed102d059e1858309060e0e0c1be8385102e206c00783ad066219ca0afc30d06120c1c2378495092620ac41184bb086a298a076c30d06120c1c21a8475054a2ad2036cb31108500d6122808f006a22aa007cb9110be12cc3d582c302be01b43b8800f0f5603b41128035048a217c11186c904e6061c027805f00662b5c0d48193000a01d436682f7065903b6036877100e603b20afc06d0ee2003c3d5821501ae08ec3e380ed818a088c0ba832280db03b40c7806d04461b22036c00f1722217c584803501da057c56b885d02ce042413e804f00da02ec06480c51096035c0d481b3031a124c15c89b110b1035e10c821500e901b658480ed1722217c3d5803502ce003c11087e10ace035c10c842b047206842ae88d906fa01b206bcb9110be2c2401a804f02be2b5c42e81b30926216406b883d07062aa20c7c22501d9057e076800f0306061c19140ed8f8e08ec3d540d78f5602940b383b909760a9423f834711c219a42a5889b088d01b641e884b014a266201bc43508f20584253845b0caa07bc0c7400f801e1eaa00dca510601003e24c8b0904761f1c0b3878d001e217425b848f114a258c1098859107a212c2648331003618ec348815f006d003e584823b0f8e059c3c687fb0e4214740768859001e163c5398a2d06fa0e0c06b806d1095003e11d87c7161203b442c80a3001e2b7c41e40a386fa028c557400f81da21640b3878d09862c2411d87c701a2207c3fd872110962944198819f0aee1b84373866f1142199c1d28479057210e40b08361025217d421e8a43001e0bc40d5419f82be059a0b4c47905722d92076c1670f1a2c2411d87c702f605a441e815f01d905a60b382e116aa057e2b3819e80db0ae423c84c30ac2057c27e88390dc22974103820f114201b418d8168898f0afc529897081bb24e40f28493009e263c52882bb01ba019a260c0f301d604ec067c37d019d12de2a98b23011e218a259c553011e02bc431416782ce1eaa255c22b0dc512860208ad282cf059c24cc24510bd0efe0ba826d818a01d20b3c499107a059c00e87a482cf126441e8861003a053c4318753077e) (ReplayFast.packedGroup 6 0xcbc3d688e705ea16c414f87fd0f61021e04382230472064c0698763000a02ac08840d380f6021c1a4835b0446039c3d38331075e04cc0288137022203e4077808104421e7411286b9070e154c56b80d30f6200cc18f818b01b504de07387a7021201ec04383490472063404e8137044a0ef41e289db131e1eb209bc09d01ce1e9c1d7807b010e0d243d989e1112e1b444ff4133826e04cc04e80e7021201ec0438349047206341118225077a1ae44ed89fb0f4e0d6c1c3898f078a1eb209bc133013a021c20a80e70f4e042403d83490472064c0c6813501f608941de85a913b60f143d6844f08a212441fb4133810e105407387a7075e01ec19883490472064c111835b022204d407d8221111a1e7411285a90d72013c07780fb0f4e0e1c2a985ab0aae16c406987b50f620fdc24c844b0f59044611180eb009e2d6a073c22301ce2d6a07cc051067203aa073c14900f6021c1a48239031a013c05a80eb01de0e0c3d9847b0bb21a1c07380f9082a020408782750f59043e157818b006503e623d807b057204d42d484f70761039e03d888906921c1c3cf87b706720fb4549841502b6051c2828503024a10a206dc13b0f59034e3d987a7053e034c3da85ab123a239c15840d3949e0b4a043c231010e03261118b5a810f0ca4027800904d201ec064822108560a1422c80db0efe021c3d982bd07061ec408887a6810f0ca41ad8553070e002406d814908b21dfc027800704d20d6c05a80eb08ca021c0d4846f031608ac3d68357083615541ce83990f621b3c1bc83b711421ed415c843508b616b454a40c98652013c134807b03ae03ec3db87b3016a03ac2328133067206c403a846f04f2109c3ce407b81a2034c064822301ce03d403d837d06ee03e402081970632089400c829d064e06ec08782450f6e034c064807b01f201040cb8223044a0a7419381bb01ce09a407a837706320df40688019021e09143d887a708560a0c22c81750ec61dfc088c149075e1542087c84510fe1ecc4348877085607a422c879481f3089407c40fb8f4e00743db40f981a601ec1be82231492034c06480fb02ea03e207dc0d301920dcc07d807b06ee039c0688283003225fa07cc0d301920dcc07d807b06ee2ebc06980c906e603ec49780f5075e0914069801d01920dcc07387b70b3e03e40cb80a881f7013c00b80e707ca034c03d837706fa03d413480c90446023c422887f044210ac3f48b170ef205244668685112e1a3c42283af0e62202c3d980a512d6267c05283af0c5a18d42ef822d0222043c07d824d03a20c5203dc0e701a60324118832900f503d6069832301ea01ea07bc05102b203c207ac0d30646039c06482310651039e06980c901ce0c8c03d836d13f60c240ac841481cf034c07b80c9069208e40c9818d044a088c073843501ea11cc2aa86cf0db22284345845f056e04dc1f2816f119a068435c81750ec5068606980f7048a03d20b7c0d301920d2407b80f509422eba07bc37d01ed03d606982210fd203241a484a101ce08e40c9822504461ecc361880b0e62211400b81750ef205241d780a5086a063402082a508ea25ac09b890b0cc619b4334866707ca05dc45085df11361a1c22e810f0222106424f82ef01f9039e06980c90692128411c8193044a088c0b7808f01ee0df43d986c310d2211443f8041009e05d40c581370ef2101c20180a502920ebc20a80e701d60ef4228897908ae0fdc1e885a281cf062c02780e7088602040d9803309220a7c07a887682df034c0648349094208e40c982250446010423d8555026e1b641f2868b175e154c0b78175149105be466892e81ef03241a4804112dd036e3b180ab1765034e11180d302de089406d822b035e03dc0cd866481ef121c0b7822501b6034c115817910a206bc07b844d109a010c3d4846909d105e60d781a9043a14dc29f842b0b4505be07b80d3089a21340c98197044a036c14d802f046a1ea40ba80ef02f61dbc226884d086a034c14f824508ea2e7c052890a81ef08943c580d3090e036c115829b01ee06a422c80d708562bea07bc78b01b603dc4288221032e034c015829f089a213424387df042a21540bc87a905ba0bf40b781e1048a06842728852842b11c421a84bb0ace0e220bcc44d01a6121c3d4817907760ac207bc0f70cc9034e5cb8215089a213424388530336125442880d3044a088c27487a901b61a8c234878b030e118c03a83bf018a1dbc0fa883b173e136a234c30512060be2069c21510a61254428819b089a2134243805108d21e2c25f80d30ede0554271869b0d2a18b435b8305033e03cc3d4809d1105138e13d87a881a72144426878b097e2cd423784e9060a283c35a883b114e0eec069885488d301440348853092a214442684870322138c0c3805b006611a45c287a910761dbc0fa84e9833e057c2ad44e59652236442a883b007e067c0af855e842b294411282230d4608545ac878b09ca0fc210ac22504461a8c3d48a51089a21341f884e50f16136410a821b077e21443b7824510a615740cf81f5173d13963d4848709ca214456b817889cb1ea4226884d05f21a5412286b710a60c140cf855c889b088c22684e3844a1a8a226c7a9089a138c41d444d8f5205e40c5804f14a20e94243895309260d9c56b8193046a133c226885102ea08142578479141e))) (q (ReplayFast.packedGroup 6 0xf140cb407f808a006c010815900a201bc043807b0f4e0cc43d6819f0f6601fc075809d052a2bd203fc05100d2064406b81590182034c35c8197004f2d6402d84cd0119006e010804502b2014403480f900de034404380190f6e01ec3d383310f5a0d6c03f87b10036085c1868435011a11d415c802701d602ec1b0848b0cea12bc326890c804f009c064407f8efe01ec010806f0f5a021c3d38045054a056402880d100321edc05387b308fa01fa053c19f14f603cc05387b480ff12fc1ad89b90da21b5c4808659088201fc21a84f7032e0c82022c0f900de034404380190f6e1eb4010842b044a088c2d185a509d21ae427b83070f66013c03a826f032614340fb804503521ec40b9818701961dfa07cc06f01a2021c00c87b70f5a00840af8213031e1ecc3d887b508fa12ec2aa86d1114e0884449879c81b7057c45240cb897e2c84481807e810f021c05a80ad16b9021e043804f0191021e010820f01de03045ae8021041e04c4079815900ea064c07780c100de1eb403d835b0012021c0b9822b030e0d643bf8221073a06ac161832d068e1e743da800b114a159c26487b30af61b9c34a894303b60c82043c021041e04c4079815900ea064c03787ad08c606a43bf8455062206ac18583470f6a039c45287b709021eca037c021019201bc3d3820f128d01be037802106ce04443d9406f80de01ec064804f05ee00843cf808708de124c3d982b901c61e9c06d8331003a155409281530d9e1b44075866f1142225c04e843902c2032a071c20f016a03ba06dc06f010e124c3d9807b0192013c17b82b908de00843cf87a70662007406d85550f6e1b3c368866f1142225c21c81610252032c04e80eb02b210ac20a40cb85e20e342128ae2810f01bc03d80c9009e0bdc0c58021035e06340c9808700ea056407b80eb033e083c04e87b30f4e11e415c84770d9e052c36840878192013c0c581af032601bc28e82f7004201a40a980eb016a00bc3d38453003a0fdc3db830701cd01be064818b009e001c21f80210f62111407180f9018a054c4fd80eb041e00bc07d845304260a14200402180f60d6c04380bb0182031401080cb0f6601bc52883a507b20634099849103d61edc5ae813780f60d6c02780b5055e062c08781a9010601d40fb81368267088c35c804f12a103e610b80e38446133c35c406f80f6032c3d98087018a02ec3d680e30f6e04cc03a8051028e03e40cb834f0f6201bc4dc82b702e1051e03d80e30f6e032c0a387b2826701ec07187b70f5a032c3d98087018a0304099814788de2e52099c07b06b604cc0278a510d720c740cc4133832601ec1ad893b035e06c40b98205042e035c3d8877f033a0c82071c021010e0314060807b06b6038c09980750326088c35c804f016a2a6c49d813786ae0e64073413381c61eb406587b300f6021c1ad80f9032e006c06987b10efe26e423e86d70cb201fc27b807081f301443d680cb0f6601ec04384730aaa1b3c36b88a10cb20cbc0c680d303621dfc10e831281c701ec06587b308de155436889010d9e2284337858f0f5a021c06280bb0e0e0d6c07187b10036085c19782b9031a17ac1b184f707ca0fbc073807700a212740d4849b02e6250a073c42b0b51038e03d80cb0f6611bc2aa86d70cb21eb404380c506b6147418280430efe065c069838b00e9034e06280c100a211640c886b88197008403d855305c20e0c56f88d9011e26b43d6846f0f6e1ec421a82b9063e0eec3da84bb01572b6c1a6829f0ec602cc1aa4021810e031405d87070f3e1e9c065801d0f6e039c02780e30f5a008411b842b057a01dc07c87b08043038c073804f0f4e032c00e87b7010e031405d80d3032e09f40cd80210155034e3d6807b0f4e0ae44e480d30cea1ec432688f50579034e152843508e200fc18f80d281c7039c02787a7019600743db807b010e02ec4a988e714e60bdc0c682370b5616c407180e10f6a1ec4055831f075a05a43b1842f1169039e04380c116b9032e3d38087018203443d9801901ce032c11b813304461b6a065c0e701a2021c3d3807b0f66044400c87b70f5a02ec06082230d72032c3d889b908fa1b3c36b866f1142196449e83e50b5213dc03f877f08b2063458981968197034404387a700f61ecc08880190f6e1eb4383835b019504ce3bf87b7010e01ec08887ad01761c1c1ad826902661ec4065c01b08ea12cc0654133937211f425f820d0d9e1b5c20d866f0cb21fd449e40e781a2021c3d387b3022200643db80c5018201d421581930446039c35c4111817601ec06dc35b14a2036c1d240f9863e01ec19882a506de122c21a89b7096212f40ef89908157021c3d380c50182088c35c804f0156038c002819301f200744a982bd0ab61edc3d687b10b5600fc3da40f98326021c060807b0176088c35c804f0f4e1ecc07382f701b711ec4ea40ab8f4e021c062807b06b6013c07980ab01b60e1a073c07b009e1e9c198808701760d6c06880190f5a1edc110879d071611cc21a85550d9e1b5c33785f50cb224f42b383e50f6a16942d485ad09ee07dc3d8807f0352061c3bf40db809e01ec4a982bd145a075c3d687b107be0a9423a803f063e10d415c80d38f6a2ad427b8a7c8157013c079807b0f4e021c06280bb06b606340c9819700ea0e1c03d81d70572272433a860d0c9a) (q (ReplayFast.packedGroup 6 0x7a4422835706aa29441ce804308fe0c7c19b87eb061e21f2025c22516a221a425f8819005a00a4027801b041a01ec1ad815901d603cc52880bb046a083c23f804307e2211419081a3049613dc3668695062e07b2024c4bf041a11fc18286bf0d6a18fc30f890105220bcc0e981d5029205040db8056808b11a40ac4043897e122c2348370804f206428e8001011e21fc004804f004e10ac0108045108a0f540248193046a087c03a80e301d606cc097888d07a204d402189a712f20d12024c04f035e08e402180c5128e04dc1074045811e21fc010847900f60ae4215804f0a3a1e5419d8331008a012c024829f055a01340d781a90892087c0fb81f10b5212b41f28717136a0c7c180404d80f60d6c0c9823500ea03bc075888d070e0caa025c51d10d2010c25f8ae902d9012602780450066023c43f807b04421fa40108479057210ac3ca820d08a20c0c2578063077e01cc0c98415035202ec0fb89c90b4619c433a88a70cb203341f1818f10f90116047887f00f60cc4110801b004211e415c80090f2a083404e8b0f005e176c3bc826310d211442578a0f00920d04547866907ca196440680e6804f01ec1ad800114a2013c3ca8027032e0e9412381a910d211bc0448083008a0b6c025833b056200cc00d809d017d012e25f804f001221141ea804b0066006c107829f02f624141824045809e009c0cb81a90106023c43f807b06b6294419b80090016011442283d516e101160038069011e21fc01381970442041c03d835b0002294419b800b0f2a0e94434804f0352022419d8045003605ec0df827316210116000879503d21eca013c07b06b600043ca82b9004e011419d8387009a04fc0aa8779075e25cc00d80598d0a225c2ee404d809e002403d80f301e22c3c05d801b0ef213544e44045863e11e403d82b900d201dc0278009041a023c43f8731101621141ea801b08d221a409b810f031a020402c80eb0ef202ec0a484850c721a0c3598291083e222c44483e3040e04ac25a8428804f05640138845041e012a013c01b02b201ac000804f00121e54047887f00f6013401380f3013a2c3c0228778809b01ec198822100360ae4027851d0f2a023c43f817501d61de4131809d077a01242ed8341151e21a433383e508a21b9c25783f70b42063c2f4402782b211e415c804f01a202ec07089c90ce219d433b8897120218343268161066211e415c80170e62202c17c8869004e1de417a829f067e14e416589550636178c21285c9072210f43044027866202944f0834307720a7c43e8033031e244c042805d004e1c5a024c39d077221f40c7858a808b0cc40ac82b901ee02ec4e48671112e2bd44f08869073a0ee443e818f070a161c18089788003088c11286c3008a013c0c38463000a1de409f807b009221a4492801b000221dc026884507421772026c04f000224940c38463008a088c047887f036a0abc087805b00ea223412e83d08093061c027804d04420122026c04508c600143bc807b108a01340d4818d032e0f1405287b2809b011410d80d710ee054c0fa801a809310fc027818708c60114111808f10fe01ec0da80010092081410d8443043221dc073802108e20c7c27b82b9086a2a82024c04f030e118c00281a909b2065c0218049085601d409a888d0a6a16a2024c08b00b600cc57882ab04ce16b4270850903c227a40a1404584460894361804f009224dc0c6819700f60ae41ad804916b211bc027801b00020114422838701e203cc05d8b0f090a12dc3bc404580f60ae45ac846f009e012c0da80eb0176011424286468093013c0c3846300f60d6c03a80c515ee000407580b5070d009e180837b0781000600d800102b2054c122807508c6061c0c8808f0092105421581ce800301ec0008027011e012407880eb033e083c04e884510fe10ac0108819077a08e420a802d031a064c18383c501ce1694434821307ee1142024c0c1018a01d40c88463030e1b0c2748636804f091400d4021832e01ec1ad842b04720e2c136400180360084122819f0002065c11289368003067c03481910002009c2a34001833e01ec15c820f108a1cc40348191043201dc0e680d1045e10fc492818910ee06a423c818d009202ec0758b17013a1de40268a8f13c204a4331866d114218b422f8461045a10f427f840d081617fc30880bd00020602026c08f10fe0e741dc887d09ce063c2c34049843206240d4818d124a21dc23c807b05720cc4398880b00d206444e48271090a19e433a84f90c8e198c326845f087a01140758221162e02743f487790686278417882a7074e102407e8096808b01a40c8821901820384361805b009a023414f8b74804301a40c8821900ee01ec06880f701e602ec060809d004224940c482f7035206cc0c6846f0926011440581b5108a1b0c5878877066209c400b805b0ef20ae427c808d090a0c5c323866305a227841788049074e0b32022c3d900f5008607b80c100d2064410c801b0042065c22c81b105ca0b64171819b048a1c5a010c0f7018201a40c880211492009e10c80268043154c04780210fde156a010c07b01ee03cc2a9808f013a030403481910432008450f8045016a23a42ad40458172036c31b402192560f140b988b0803701ec010806f0f5a021c3d3804500a2056400d807f01ee03cc069809d031a) (ReplayFast.packedGroup 6 0xac0988399004e035c0f08009046e07ea01ec7b1007a154c246815d0eb20dbc132403d8aa612340ae8759008200f455782b2807b1ec42a9848d00b6057c4288807010a00f403e8331075a0cfc14f88670926113c0c2818b0476005411287cc80fb201c042805b0aa612340af8851007a219c1d6815d0eb2199c37385790ace1fa411081e508d500f615c8331075a0a9423a833f0cc619a4333866f1142183444d86e7087201f4165897107b60bb401e405b810a154c246815d0eb208fc4b188e70ab2156c428886708de067c19882a5086a0eb419f805b0cc502162a9848d02ba1d640478879167615641dd823f12c6239c237884310a2219c1988085054a10d4257805b0b0e198c4a2408d813e180a001c17702fa000a045c1dd004d022615c8a7d0b4a13dc1f28aa10a9e0b7a043c74100de09143ad4085886a25c402d86908107162c0b183fa81030c7c25d834c803701343d982490e8201343d9824100361e6a03fc189004d01be2a9808f015e1d7a035c2d905c60f82032c43b05fd018e026888480bb09fc2d4404d8aa6018c011c15d0e8201343d3838314e6008a026cad70f6205743a0804d02be0c7c2d587b5007e0eb43d6806500ba009c10684c30fd615f423c86e90cb224e42968a5100cf13dc02b4065809a16ac3da8ad70f62057c0ae8741007e1eb4198806480bb01342d587b515ae1ec40af815d0e8200fc3d6805d00cb24e43d4405d80ba0a8414f804d0b561ed456b87b102be00fc3d683ad063e1e7c383806508f20ae433983ef07ce01141e74065809a16ac3da8ad70f62057c01f82cf0f59017602685ab0f6a2b5c3d8815f02ba1d0401f87ad075a0cec18f833f0cd2183432c8939092606243d48a5113ba015c101828909ee12bc26782050a59013611f815d0e8201344738022809b2b5c3d8815d0e8201341c1819f0f520c7c02e88e70f4e00bc3d6405d82ba1d0402e88a50f4d017656b87b10f6a00fc47387ac80b70ae433788a1058e10e202bc1cb00cd01361be814f0e81008e00d85530ab6008c0af806280471eb42ad805d00ca1ec425d847f0f361e7c18f804d07ca0afc21a80570f3a159c10a826b14ba1f642bb8b5505520a8c01184f9041a1b84207862f0c2609340b2817e80af1eb415f84350f6200fc3d3831f097611fc2b980570d0a1ad41f18305040a009c02d876301660ea45b680e50389016e1da841c80af00fc3d384bb1202229c223829f0afa0e741da805b06b101362ad80570f5a017403287b1007e1e9c18f84bb08fe01342ae82bf13ae10d453a87a90572298c27b85a880af1eb42ad805d00ae01962a985b100c7023c3db404d809a1ed42528a7b0f6d01763da85530b56023c06140578f6e1ec42b084bb00ae0afa02dc0b30ec5015e3d88a8703d627e4359404d8f5a154c04787b7056a154c04787b708fe12ec2ad855d02be167401f831f0f4e0afc4eb843514ea1ea415c80aa8097026408d402f857211c421a82a5005e04ea01ec435007a129c22d81ef0ad6141c03286ad07d61092004c009095501260cd8034808700043e7403b829a082a018c1270162119a016c1e70b51009e01382450efd009e016873f0f2a010c013846f092a124c3c9878f011e1e64018815f1666155c18f84bb007e1e2401d803f0d3a1e2201dc0b3069a1d82013c79500761e5c0248795004e023c3cc80310b6223643c9803f0f110126024878e808b12bc02240498f2e010c3ca89390f16009c3c2870511b215743c483ad06620ae40eb8add067a1e4c18f84790ce60fbc1f4829f05420114257844a808b15f43f586e10422228410481610851010e3ca836f0f0208ec3bf40278f2a067c2af815f004d00ee59480268063229447387890f1e00c40cd81f91652157c3c98797007e067a018c8e70f1e11d421a88a50f12024456b89630ab61e4c3c5819f007e0ae4198831f0f2e0ecc017c91f15b500b63ca808f02ba1e62013c08f0f31008e011824f07260e5c1fa40238c6218bc2f986e1071e15ea00bc0310dc5000600080d50eb5000600b88770002065c0dd80228003000400b802f10ee088403d802710d21e543f4873110160ae4016818d065e1a9433b89bf0f660cbc35286770d3e2404353862d08ea0ae421a817b04f61bbc11684cb09720a5c20785d3037205aa016c001002e00bc43b822100f60d6c01388690f2a023c43f82250046088c40c801b009e05ec0bc822b005a010c11c8b0b01d610ac1c3815506ae098c1ce803b10fa0a4c34b837e80870d6c05d80c50466120c422835707320dd201dc5ad05d100be43b8027011e2834017808f10fe20640278179098e10ac11c85a3018a123a011c08f10fe22b421588190472008c0628216805f21a43ca818d00f60cbc34f8901103208d400d804f01c605ec3128844804f12440178193004e069c1128819046a2d4402780d901d500be111808f10fe08945a886c3009e05e2013c49100f60d6c1128819046a25345a8804f070e113c01780ee802f0884013817300021e54106808f10fe01ec117880b0fd2089440c801b16a2005c43484bf0086008417c85db0d221a6c337861f03a606dc0dc843705720a5c01d4043844a2d444348819005a005c111822b02e61cc403b804b008609a402440439032013c00d8043069201140754043803612fc106808f10fe01ec1ad80bb046a)))) (q (q (ReplayFast.packedGroup 6 0x12240228b4f0e9e20fc38c802d084608fc03d87e9042a159c154806b16a900b64228917009900ae42280b709122d3c41f8787064a1d3c4228489008a02dc421878702be0c7c01587c300f6088c1ad8a5101020f7c01184350572287c56d8225053e1aa4027805f00b600ca015c84504760132014c83f108a02dc421847f108e0c9418f852714ba1ad42a585671202229c3f4895908820f2c114822702e60a7c3548a1f009e027200fc5670531007653b8576801f003c1c083e5073a2a3a00dc3c900450066122801a801b2ebc422400b809a1eca004c227001208a4006800b0d850036006801589d202ea006c229044e002400686c3016e02ec00a8019063e0074363825f0bae16ac1ce88e712c608fc329813b0d45007605b8015063e0a6c14e83ad007e194c4c7805700fd006614d86a9143e0e0c1aa400d8452089c004800b8d72088411e86ba8013003400480b104520884005804f0981002e00482290442002c03480b11766033c553400b8012002c0588b66801700a411380190162002405d801d0b5202bc029803d02be00c405b82210aae0df4005801f005603640918253023900ae22582ad0d55007e02680b7000e08ec01587c280170024058822100c2007c00580eb0736046404c40298162002405d801d0062014c00c803d02be02dc113822105ba0b9c061802d07ba01d4048810b0206047400f80290262155c0d64053816200241c18353128e0d545af82c4807b02c400480bb003a08a411085a5009e03ac4b18aca803b09fc128801c806302ec00480b104be00c44b285ab001616244fa827f003b09542c24019807a017c05880090236095c07480d700b6022a004c0050126002400380b7001b0884063400984420064006800902ae0074015c23b09a50076058824504761f3c3e1838300a50036110800d0032013c0048155000a055c058818b0056017405582bb08a2079415783d1003a2424422401d803a011413f85a303fa07dc0d4405d82a2085c26e402b80c22dea006c00916ee097c2c68063044200ac05084df00e20032015c25f00122ddc0278157016208a4110800b020a0484014802b12ae01744c78083023e0e1c1d1405d84be00245bb858d00c605540a8805c80e3027c51180c680bb003402e809e80c70304062800a80bb16b413b401980c61e6a006c00902ae054405880d1008a0064029837707860f1c00582ab07ae0d5a004c0050012003402e8195037601c202ec05d001a00140e38009095a06541af80c880bb0014004800d02aa02c4068804f032a0c840548b4b00ba0064022405d80ba0d941b480ee801b00140aa8221001a011413f8a65019a16ac06340cd800a071c00484ad0442031c05b81e5019311b4049c03d00be016c066400d8b1e02ec110808f110a1342004c005038e07fc10081f70a2600340228009011e08840a2823d0125003608a800c801302c4114800906ad030e289805c814b055c011409b814a225c1e985dd10a9026604c82590272026a05dc4a5008902d605b8006816702cc01140459356011204ec05f006501163db82c9016a21240a7875f013a220402280b703ae001c539803f10d902d604e80450fa625fc00080b707fa22944d9409d8ae61f4c04e886d12fe0004061855b029e075c3af409d8fa61edc4bf800100f3124c01a4045808a1edc4d982c902ce03b2022c07911021f4c05b8007029e1d7c07a836710da011411087ed0ace2d5405b80070f6e1ce40be806b82ee0ae421a84710976224c2b382150dc20a8c45085f502c210b2022c19f057d010605d85ea8047008c5d5402f863e015a011c0450ee602dc3bb8553011e1df40ae873d01c6008c0cd82e116521db401f877a8047154c047877d0046038c05b87770aa6023c01780450ee61df40ae873d07761dec25d838308e210d4234804100d6085422087670d2a1b9c35b857d07c60e7410288b70e1e027405a8352813b032404e86808083154c047877d02ba1cf4022804100b61a0405683a880d70a7c3bd84bb08e210d41a88b6f015a02d4035822301c100be022877301c6154c047877d02ba1cf43b680b70eee0c7c01f877b0b56258c017876e81c7154c047877d02ba13a439e4045892602dc3bb85530ed21c04047877d02ba1cf449c836711b21dbc5948a510eda1dec18f83ad0662015c07182b908f20fa419e8673053e0a841f7804501a9038e2a9808f0efa057439e804d06de038202bc20d098615f43f586e908f21964596805681c308ec3b240b7816e2b5c24a81d70ab9004e31286990c9e1a4433782a5057224ac1988439033e0b2c208836a8023004c00840dd8926037436f40118022002c202402788c6009a06dc1cd069501b60e6806c81af035c01340d9839a0b5a06ac3cf004d034e0c88026819b070401340cb866a009a064c1e3004d0316175802681830a0401340bf88b2009a05ecb59004d02e60e68b2e815f07340e440ab839a13c2053c4d7004d027e0e684ee80bf017c013409d8386009a04bc261004d02460e6821e80fb0764013405b830e009a020c183004d00f612d8026804b08040894007800e21dc12287b0800f154c246815d0eb200f442187b1000e06941118264800f02142a9848d02ba1d6401e8843092e236424982e110ce10d423788a502be0e0c5b782fb004a0d545b6835301ca12bc4e380071552) (q (ReplayFast.packedGroup 5 0x16242c58a1b014e006c58d404f8032023a012c03d004a00e2011c0970045012e0a88022808f045c011404582aa008a01ec5a1008900e62d280448067168c022403182be0112017c285008900b62d58044802711d4009400382f6000a010c0391485002605b8084800b01e4018802d016a00240118149092624e446c8005075e026c3428972801300c400480b5005a00c4010803d006600141d68a73145a00ba01ec0b5004208342a987e900f200b4018824300aa011421f8735101e29c449c88d910aa001418f8a5706de11e415c803d0c8e192c33786b700ca10e44df82070a5e14c41f283ef09ee13140738077085100f61b7831f1272215405b8a9713ba011c14f8923170e089436384cf05ea254c0f98090804300c403c823b007a1f441b7822300420894363403d8aa61fa411d8109016a00b4018824300aa00cc00282d30dc219bc01e801f85a61bac34586e70cce1b8400f862f075a159c18f8973082e00ec1ae8141051a093c126839501fe1814300840d0cfa06f41fc808d0cd500f638580a316f900ce56f8030805b00c4121855300aa00b2018c24300dd00a618f82430aa6015402285ab073a161c25783e30d661afc337863f08720224209892c804f0ebc02c8898801b0034002c553091200cc01880b710861224022802902ba01fc249874f11ce24e43c3883b007a008c00286df0043124c03f81e5009e02f401383be800b239c2d5893900fe0ccc0108289032a0374058805f02ea0014025403d863e01fc1a68287095e1a1c15d80d50c9627ca018c489005200c43c388e6806302dc42184c300da1224022802902ba1d3c5398a2d063e00c435a85310a5a11e403340318aa602dc42184c3114e224c3f4812d020100a63d3883f175e211405b8843006200a42348baf09122114019c431008900c65d78845091201141ff8029107e2ebc42280b71086122402288470f4e05ec0ae819b0e9e10cc015c4bf060a11fc34986b480532ebc0144021832e0084112806900a202fc06986a8805320fc42280b7108611fc4228b4f0e9e20fc2448045005613dc01488470f0e032c0118031095e161c1ce84e90912011442280b710860c7c0a4823f14f6258c21a8b9f08420ae42a486828063122402284f7108a02dc421883f00620c7c11f8a7b12c610d453182b9173d00c6244802d89d20112014c02b09ee21142448045169e1d3c2b9802909d100ae4228b4f0e9e00ac076802b108a02dc4218489008a2d3c3a7883f063e00b44238a7d0196168401183e5027a052411f80d714f6258c5cf839915720ae42eb85870d06043403e88a1008e22c4197402d908a02dc421802b009a) (ReplayFast.packedGroup 4 0xa010c0810476010c1708435070612ec0598b6e803f00fc006400180020b0200bc23b001500560a78087002e006400a8000802f006400580151231003e31487ad016a003c02b8149004e21ac1da823b0f9225cc34288a7044224443f1400f802e006443480b50172009c43580b7138e2a2c5a4875500f60d6c0078a51063e0f7c23c89930ace08843f1400f809e2a2c11787ad004e21ac00b87ff169200643aa886900f602940cf801f016e02d4018883f138e02e42af8331047e11bc15c82210fc6036c2b386e1132600743378317087a0d8416f800f0252008200fc0311149005e3d682430eaa006411d88690f92007c059838300520114025807501ae064c1d4801706a900a65af80f2803f006443487ad016a023c02b802710d61c940068029003e1f8a014c7ad047608843e440278032015c029804f0f5a090c3aa8869016e00b4433820d047600d44b183f303361f24237884d001a0cc4013831f057200a433983e5007200f40128269005e080427b84a90aa201d429785870b1204fc02886b3008e010407540578032015a029c01900a6013c3d682430eaa21a40168057004e229441f4027816e219c027802d0f5a090c3aa8963004e213202bc8690f5a090c02b40538032008c0278869005a014a02bc0150ea90156016858880a7))) (q (q (ReplayFast.packedGroup 3 0x162c053801b0021000e0a7801900061d744078735002a003c43e80b5009a08ec3e8807b00260b841c1801f067602b411183cc803f0084343864b003d008618f843503be009c25884bd00420e741a94027863e10d40ef82b908e22b6c531829f054613e41ac839d0043105c01d899080270034001875d10fa013411d87d100f602d44078015001e0dbc152831f0572004c09d89dd02ee0e7c1d58647114200da00fc8dd13b9000e0018019003b02d400040038032003c23f800b001e005400f823b0086008406f87bd063e1bf43a384bb0ace224c52e87d90dc213dc104828b0c5e0b5412684a3051e10d45aa801d012a) (ReplayFast.packedGroup 2 0x26005800d03d2003a001c003002200642b98009000100460018015001e004c0088019008601341218087008601341f981f50019004600980150a3a000c008801900850046011804d00aa004402480a7002d00460118010802f00b4012858b12c60e64039813d022600ca009c241002d00460168a1b0b12)) (q (ReplayFast.packedGroup 1 0x3400183f3000f08ec02140038006001c0048014801b006400e8003002a003c005824302f608ec021800d002200ac3ae401188d20b82006c0150006) (ReplayFast.packedGroup 0 0xc8001009a001402780190016090c043800b000602dc00340038016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486094 : (runProg 6 (evenMask 217) (s2486094,get4 s2486094 0) p2486094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h36 h44 h58 h59 h64 h84 h89 h90 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4092,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1175 71),Z2418,Z3443⟩,⟨⟨(R u71 Z362 71),Z4167,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1595,(R u36 Z2661 36),Z3756⟩,⟨(R Z625 u5 5),(R u101 Z1939 101),Z2815,Z3897⟩,⟨(R Z887 u20 20),Z2262,Z3199,Z4000⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4119,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 (R u89 Z1274 89) 121),(R (R Z2461 u44 44) u64 64),Z3550⟩,⟨Z453,(R u36 Z1723 36),(R u37 Z2714 37),Z3787⟩,⟨Z703,(R u36 Z2029 36),Z2863,Z3925⟩,⟨(R u84 Z1003 84),Z2332,(R (R Z3258 u123 123) u125 125),(R Z4021 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4135,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 (R u28 Z1401 28) 32),(R Z2562 u58 58),Z3620⟩,⟨Z522,Z1817,Z2767,Z3833⟩,⟨(R u32 Z768 32),(R (R Z2140 u44 44) u58 58),Z2906,(R Z3942 u90 90)⟩,⟨Z1051,Z2356,(R Z3315 u96 96),Z4040⟩⟩,⟨⟨⟨Z291,Z4151,Z291,Z291⟩,Z1546,(R Z2619 u59 59),Z3696⟩,⟨Z576,(R u101 Z1896 101),Z2794,Z3873⟩,⟨Z811,(R (R Z2194 u44 44) u59 59),(R u57 Z3106 57),Z3961⟩,⟨Z1125,Z2379,Z3351,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4096,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1191 32),Z2430,Z3467⟩,⟨(R u71 Z368 71),(R Z1603 u96 96),Z2678,Z3761⟩,⟨Z652,(R u37 (R u7 Z1971 7) 37),Z2834,(R Z3904 u90 90)⟩,⟨(R u84 Z903 84),(R Z2271 u100 100),(R (R Z3206 u122 122) u125 125),Z4008⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4123,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 (R u89 Z1280 89) 121),Z2480,Z3568⟩,⟨Z461,(R u36 Z1728 36),(R u101 Z2729 101),Z3805⟩,⟨(R u7 Z723 7),Z2051,(R Z2881 u64 64),Z3929⟩,⟨(R (R u84 Z1017 84) u92 92),Z2339,(R (R Z3263 u123 123) u125 125),(R Z4026 u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4139,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u32 (R u28 Z1413 28) 32),Z2579,Z3653⟩,⟨Z529,(R u36 Z1830 36),Z2771,Z3840⟩,⟨(R u32 Z774 32),Z2154,Z2911,Z3947⟩,⟨(R Z1072 u69 69),Z2365,Z3319,Z4044⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4155,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1553,(R (R Z2644 u113 113) u123 123),Z3712⟩,⟨Z587,(R u101 (R Z1904 u69 69) 101),Z2799,Z3877⟩,⟨(R u1 Z830 1),Z2214,(R u57 Z3116 57),Z3966⟩,⟨(R u7 Z1132 7),Z2385,Z3372,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1202 32),Z2437,Z3491⟩,⟨(R u1 Z389 1),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u84 Z2686 84),Z3775⟩,⟨(R Z678 u30 30),(R u101 (R u71 Z1997 71) 101),Z2845,Z3908⟩,⟨(R u84 Z945 84),(R u37 Z2284 37),Z3225,Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4127,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u89 Z1378 89),Z2486,Z3593⟩,⟨Z477,(R Z1759 u100 100),Z2754,Z3824⟩,⟨(R u71 Z736 71),(R u57 Z2067 57),(R Z2885 u64 64),Z3933⟩,⟨(R (R u84 Z1021 84) u92 92),Z2343,Z3295,(R Z4030 u90 90)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4143,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u89 Z1474 89),(R (R Z2592 u113 113) u122 122),Z3661⟩,⟨Z546,(R (R u36 Z1843 36) u44 44),Z2781,Z3859⟩,⟨Z785,(R (R Z2164 u105 105) u122 122),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z3952⟩,⟨Z1082,Z2370,Z3325,Z4048⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4159,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u32 Z1562 32),Z2648,Z3718⟩,⟨(R Z597 u92 92),(R u37 Z1910 37),Z2803,Z3881⟩,⟨(R u89 (R u65 Z854 65) 89),(R Z2221 u123 123),(R u57 Z3124 57),Z3973⟩,⟨(R u71 Z1158 71),Z2392,Z3386,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1220 84),(R Z2457 u44 44),Z3506⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1678 1) 37),Z2700,Z3782⟩,⟨Z698,(R u36 Z2022 36),Z2856,Z3921⟩,⟨Z958,(R u101 Z2304 101),(R (R Z3236 u59 59) u64 64),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4131,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1392 u92 92) u123 123),(R u57 Z2497 57),Z3614⟩,⟨(R Z491 u90 90),(R u36 Z1773 36),Z2760,Z3829⟩,⟨(R u71 Z748 71),(R u57 Z2080 57),Z2894,Z3937⟩,⟨Z1028,Z2348,Z3302,Z4034⟩⟩,⟨⟨⟨Z284,Z4147,Z284,Z284⟩,(R Z1497 u125 125),Z2600,Z3668⟩,⟨(R u28 Z554 28),(R u101 Z1890 101),Z2790,Z3863⟩,⟨Z802,(R Z2169 u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3956⟩,⟨Z1120,Z2374,Z3333,Z4054⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4163,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1590,(R u36 Z2653 36),Z3724⟩,⟨Z602,(R u101 Z1934 101),Z2807,Z3885⟩,⟨Z881,Z2255,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3977⟩,⟨(R u71 Z1167 71),Z2408,Z3413,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4093,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1177,Z2420,Z3445⟩,⟨(R u71 Z363 71),Z1597,(R u36 Z2664 36),Z3758⟩,⟨Z628,(R u101 Z1941 101),Z2817,Z3898⟩,⟨(R u84 Z891 84),Z2265,Z3200,Z4001⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u89 Z1276 89) 121),Z2462,Z3563⟩,⟨Z456,(R u36 Z1724 36),(R u37 Z2716 37),Z3789⟩,⟨Z704,(R u36 Z2030 36),Z2869,Z3926⟩,⟨(R u84 Z1009 84),Z2333,(R (R Z3259 u123 123) u125 125),(R Z4023 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4136,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u32 (R u28 Z1406 28) 32),(R Z2563 u58 58),Z3645⟩,⟨Z523,(R u36 Z1819 36),Z2768,Z3835⟩,⟨Z771,(R (R Z2141 u44 44) u58 58),Z2907,Z3943⟩,⟨Z1054,Z2358,(R Z3316 u96 96),Z4041⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4152,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1547 u90 90) u96 96),(R Z2620 u59 59),Z3707⟩,⟨Z579,(R u101 Z1898 101),Z2795,Z3874⟩,⟨(R u1 Z814 1),(R (R Z2195 u44 44) u59 59),(R u57 Z3110 57),(R Z3962 u90 90)⟩,⟨Z1127,Z2381,Z3352,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4097,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1196 32),Z2432,Z3470⟩,⟨(R u71 Z369 71),(R u32 (R u28 Z1611 28) 32),(R u84 Z2680 84),Z3762⟩,⟨Z653,(R u37 (R u7 Z1973 7) 37),Z2837,Z3905⟩,⟨(R u84 Z906 84),Z2276,(R (R Z3207 u122 122) u125 125),Z4009⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 Z1302 28),Z2482,Z3569⟩,⟨Z467,Z1756,(R u101 Z2742 101),Z3816⟩,⟨(R u7 Z725 7),Z2057,Z2882,Z3930⟩,⟨(R (R u84 Z1018 84) u92 92),Z2340,Z3291,(R Z4027 u90 90)⟩⟩,⟨⟨⟨Z178,Z4140,Z178,Z178⟩,Z1447,(R (R Z2588 u113 113) u122 122),Z3654⟩,⟨Z535,(R (R u36 Z1839 36) u44 44),Z2772,Z3841⟩,⟨(R u32 Z777 32),Z2156,(R u57 Z2923 57),Z3949⟩,⟨(R Z1075 u69 69),Z2366,Z3321,Z4045⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4156,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 Z1554 32),(R Z2645 u123 123),Z3713⟩,⟨(R Z593 u92 92),(R u37 Z1907 37),Z2800,Z3878⟩,⟨(R Z833 u25 25),(R (R Z2217 u105 105) u123 123),(R u57 Z3117 57),Z3967⟩,⟨(R u7 Z1135 7),Z2386,Z3382,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4101,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1205 u20 20),Z2439,Z3496⟩,⟨(R u1 Z398 1),(R u37 (R u1 Z1666 1) 37),(R u84 Z2688 84),Z3776⟩,⟨Z682,(R u101 (R u71 Z1999 71) 101),Z2847,Z3912⟩,⟨(R u84 Z948 84),(R u37 Z2285 37),(R (R Z3232 u59 59) u64 64),Z4013⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,(R u89 Z1379 89),Z2487,Z3594⟩,⟨Z479,(R Z1760 u100 100),Z2755,Z3826⟩,⟨(R u71 Z739 71),(R u57 Z2070 57),Z2889,Z3934⟩,⟨(R (R u84 Z1022 84) u92 92),Z2344,Z3296,(R Z4031 u90 90)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4144,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u89 Z1479 89),(R Z2593 u122 122),Z3663⟩,⟨Z548,(R (R u36 Z1844 36) u44 44),Z2783,Z3860⟩,⟨Z791,(R (R Z2166 u105 105) u122 122),Z3052,Z3953⟩,⟨(R Z1098 u30 30),Z2371,Z3327,Z4049⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4160,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u32 Z1563 32),Z2649,Z3719⟩,⟨(R Z598 u92 92),(R u37 Z1912 37),Z2804,Z3882⟩,⟨Z864,(R (R Z2222 u105 105) u123 123),Z3158,Z3974⟩,⟨(R u71 Z1161 71),Z2394,Z3388,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1221 84),(R (R Z2458 u44 44) u64 64),Z3524⟩,⟨(R u89 (R u65 Z427 65) 89),(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3783⟩,⟨Z699,(R u36 Z2023 36),Z2858,Z3922⟩,⟨Z969,(R (R Z2325 u105 105) u125 125),Z3246,(R Z4017 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4132,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 (R u28 Z1395 28) 32),(R u57 Z2499 57),Z3615⟩,⟨Z493,Z1791,Z2764,Z3830⟩,⟨(R u71 Z749 71),Z2117,Z2900,Z3938⟩,⟨Z1032,Z2349,Z3304,Z4036⟩⟩,⟨⟨⟨Z285,Z4148,Z285,Z285⟩,Z1534,(R Z2615 u59 59),Z3670⟩,⟨(R u28 Z558 28),(R u101 Z1891 101),Z2791,Z3864⟩,⟨(R Z807 u96 96),Z2170,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3957⟩,⟨Z1122,Z2375,Z3335,Z4055⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4164,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1591,(R u36 Z2655 36),Z3746⟩,⟨Z605,(R u101 Z1936 101),Z2808,Z3886⟩,⟨Z882,Z2256,(R (R Z3183 u30 30) u58 58),Z3978⟩,⟨(R u71 Z1171 71),Z2411,Z3424,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,Z2424,Z3446⟩,⟨(R u71 Z364 71),Z1598,Z2675,Z3759⟩,⟨Z635,Z1958,Z2824,Z3901⟩,⟨(R u84 Z894 84),Z2268,Z3204,Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 (R u89 Z1277 89) 121),Z2465,Z3564⟩,⟨Z459,(R u36 Z1726 36),(R u37 Z2719 37),Z3791⟩,⟨Z705,Z2031,Z2875,Z3927⟩,⟨(R u84 Z1012 84),Z2335,(R (R Z3260 u123 123) u125 125),(R Z4024 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4137,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 (R u28 Z1407 28) 32),(R Z2565 u58 58),Z3651⟩,⟨Z525,(R u36 Z1821 36),Z2769,Z3837⟩,⟨(R u32 Z772 32),(R Z2142 u58 58),Z2909,Z3944⟩,⟨Z1058,Z2361,Z3317,Z4042⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4153,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1548 u90 90) u96 96),(R (R Z2641 u113 113) u123 123),Z3708⟩,⟨Z581,(R u101 Z1899 101),Z2796,Z3875⟩,⟨(R u1 Z817 1),Z2201,(R u57 Z3111 57),Z3963⟩,⟨Z1128,Z2382,Z3353,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1197 32),Z2433,Z3486⟩,⟨Z386,(R u32 (R u28 Z1612 28) 32),(R u84 Z2682 84),Z3763⟩,⟨Z659,(R u37 (R u7 Z1974 7) 37),Z2841,Z3906⟩,⟨Z917,(R u37 Z2278 37),(R (R Z3209 u122 122) u125 125),Z4010⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4125,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2484,Z3570⟩,⟨Z470,Z1757,(R (R Z2748 u113 113) u125 125),Z3820⟩,⟨Z728,(R Z2058 u100 100),(R Z2883 u64 64),Z3931⟩,⟨(R u84 Z1019 84),Z2341,Z3292,(R Z4028 u90 90)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4141,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1469 u25 25) u30 30),(R (R Z2589 u113 113) u122 122),Z3656⟩,⟨Z538,(R (R u36 Z1840 36) u44 44),Z2776,Z3854⟩,⟨(R u32 Z778 32),Z2158,(R u57 Z2924 57),Z3950⟩,⟨Z1076,Z2367,Z3322,Z4046⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4157,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 Z1557 32),(R (R Z2646 u113 113) u123 123),Z3715⟩,⟨(R Z595 u92 92),(R u37 Z1908 37),Z2801,Z3879⟩,⟨(R u65 Z840 65),(R (R Z2219 u105 105) u123 123),(R u57 Z3118 57),Z3971⟩,⟨(R u7 Z1141 7),Z2388,Z3384,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4102,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1209 84),Z2444,Z3500⟩,⟨(R u1 Z405 1),(R u37 (R u1 Z1672 1) 37),(R u84 Z2691 84),Z3778⟩,⟨Z694,(R u101 (R u71 Z2000 71) 101),Z2850,Z3918⟩,⟨(R u84 Z950 84),(R u37 Z2291 37),(R (R Z3233 u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,(R u89 Z1381 89),(R u57 Z2490 57),Z3596⟩,⟨Z481,(R Z1761 u100 100),Z2757,Z3827⟩,⟨(R u71 Z740 71),(R u57 Z2074 57),Z2890,Z3935⟩,⟨Z1023,Z2345,Z3298,(R Z4032 u90 90)⟩⟩,⟨⟨⟨Z247,Z4145,Z247,Z247⟩,(R u89 Z1485 89),Z2594,Z3665⟩,⟨(R u28 Z549 28),(R u37 (R Z1888 u5 5) 37),Z2784,Z3861⟩,⟨Z795,(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3954⟩,⟨(R Z1102 u30 30),Z2372,Z3328,Z4051⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4161,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1568,(R u36 Z2650 36),Z3721⟩,⟨Z599,(R u37 Z1915 37),Z2805,Z3883⟩,⟨Z869,Z2252,(R (R Z3179 u58 58) u64 64),Z3975⟩,⟨(R u71 Z1163 71),Z2401,Z3390,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1227 84),(R Z2459 u64 64),Z3531⟩,⟨Z440,(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),Z3784⟩,⟨Z700,Z2025,Z2859,Z3923⟩,⟨(R u84 Z997 84),Z2329,Z3247,(R Z4018 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4133,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 Z1398 28),(R u57 Z2503 57),Z3616⟩,⟨Z514,(R Z1813 u100 100),Z2765,Z3831⟩,⟨(R u71 Z751 71),Z2126,Z2901,Z3939⟩,⟨Z1034,Z2351,Z3307,Z4037⟩⟩,⟨⟨⟨Z286,Z4149,Z286,Z286⟩,Z1535,(R Z2616 u59 59),Z3690⟩,⟨(R u28 Z560 28),(R u101 Z1892 101),Z2792,Z3866⟩,⟨(R Z808 u96 96),(R (R Z2191 u44 44) u59 59),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3958⟩,⟨Z1123,Z2376,Z3337,Z4056⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4165,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1592,Z2658,Z3752⟩,⟨Z609,(R u101 Z1937 101),Z2811,Z3895⟩,⟨Z884,Z2259,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3979⟩,⟨(R u71 Z1172 71),Z2414,Z3425,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4095,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1186,Z2427,Z3458⟩,⟨(R u71 Z365 71),(R Z1600 u96 96),(R u84 Z2677 84),Z3760⟩,⟨(R Z651 u69 69),(R u37 (R u7 Z1962 7) 37),Z2830,(R Z3903 u90 90)⟩,⟨(R u84 Z902 84),(R Z2270 u100 100),(R (R Z3205 u122 122) u125 125),Z4007⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4122,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 (R u89 Z1279 89) 121),Z2477,Z3566⟩,⟨Z460,(R u36 Z1727 36),Z2722,Z3792⟩,⟨(R u7 Z716 7),Z2035,(R Z2880 u64 64),Z3928⟩,⟨(R u84 Z1015 84),Z2336,(R Z3262 u123 123),(R Z4025 u90 90)⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,(R u28 Z1410 28),(R Z2567 u58 58),Z3652⟩,⟨Z526,(R u36 Z1822 36),Z2770,Z3839⟩,⟨Z773,(R (R Z2143 u44 44) u58 58),Z2910,Z3946⟩,⟨Z1064,Z2362,Z3318,Z4043⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4154,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1549 u90 90) u96 96),(R (R Z2642 u113 113) u123 123),Z3710⟩,⟨Z585,(R u101 Z1901 101),Z2797,Z3876⟩,⟨(R u1 Z823 1),Z2205,(R u57 Z3112 57),Z3964⟩,⟨Z1129,Z2383,Z3359,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1198,Z2435,Z3488⟩,⟨Z387,(R u32 (R u28 Z1623 28) 32),Z2684,Z3764⟩,⟨(R Z675 u30 30),(R u101 (R u71 Z1988 71) 101),Z2843,Z3907⟩,⟨(R Z938 u20 20),(R u37 Z2281 37),Z3211,Z4011⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1341,Z2485,Z3589⟩,⟨Z473,Z1758,Z2753,Z3823⟩,⟨(R u71 Z733 71),(R Z2059 u100 100),(R Z2884 u64 64),Z3932⟩,⟨(R (R u84 Z1020 84) u92 92),Z2342,Z3293,(R Z4029 u90 90)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4142,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z1470 u25 25) u30 30),(R (R Z2591 u113 113) u122 122),Z3658⟩,⟨Z545,(R (R u36 Z1842 36) u44 44),Z2780,Z3858⟩,⟨Z780,Z2161,(R u57 Z2926 57),Z3951⟩,⟨Z1080,Z2368,Z3324,Z4047⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4158,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u32 Z1560 32),Z2647,Z3716⟩,⟨(R Z596 u92 92),(R u37 Z1909 37),Z2802,Z3880⟩,⟨(R u65 Z849 65),(R (R Z2220 u105 105) u123 123),(R u57 Z3123 57),Z3972⟩,⟨(R u7 Z1148 7),Z2389,Z3385,Z4082⟩⟩⟩,⟨⟨⟨⟨Z35,Z4114,Z35,Z35⟩,(R u84 Z1215 84),(R (R Z2456 u44 44) u64 64),Z3501⟩,⟨(R Z410 u25 25),(R u37 (R u1 Z1677 1) 37),(R Z2694 u100 100),Z3780⟩,⟨Z697,Z2011,Z2855,Z3920⟩,⟨(R u84 Z952 84),(R u37 Z2294 37),(R (R Z3234 u59 59) u64 64),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4130,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1384,(R u57 Z2493 57),Z3613⟩,⟨Z484,Z1765,Z2758,Z3828⟩,⟨(R u71 Z742 71),(R u57 Z2076 57),Z2892,Z3936⟩,⟨Z1025,Z2346,Z3301,(R Z4033 u90 90)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4146,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u89 Z1490 89),Z2595,Z3666⟩,⟨(R u28 Z552 28),(R u101 Z1889 101),Z2788,Z3862⟩,⟨Z797,(R (R Z2168 u105 105) u122 122),Z3095,Z3955⟩,⟨Z1117,Z2373,Z3331,Z4052⟩⟩,⟨⟨⟨Z334,Z4162,Z334,Z334⟩,Z1569,Z2652,Z3722⟩,⟨Z600,(R u101 Z1932 101),Z2806,Z3884⟩,⟨Z873,Z2253,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3976⟩,⟨(R u71 Z1165 71),Z2406,Z3410,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4118,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1232 u96 96),(R (R Z2460 u44 44) u64 64),Z3534⟩,⟨Z450,Z1712,(R u37 Z2712 37),Z3786⟩,⟨Z701,(R u36 Z2028 36),Z2862,Z3924⟩,⟨(R u84 Z1000 84),Z2330,Z3257,(R Z4020 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4134,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 (R u28 Z1400 28) 32),Z2541,Z3619⟩,⟨Z520,(R Z1814 u100 100),Z2766,Z3832⟩,⟨Z758,(R (R Z2138 u44 44) u58 58),Z2903,Z3941⟩,⟨(R Z1046 u5 5),Z2353,(R Z3314 u96 96),Z4039⟩⟩,⟨⟨⟨Z290,Z4150,Z290,Z290⟩,Z1536,(R Z2618 u59 59),Z3691⟩,⟨(R u28 Z563 28),(R u101 Z1895 101),Z2793,Z3868⟩,⟨(R Z810 u96 96),(R (R Z2193 u44 44) u59 59),(R (R Z3104 u92 92) u122 122),Z3959⟩,⟨Z1124,Z2378,Z3339,Z4057⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4166,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1594,(R u36 Z2659 36),Z3754⟩,⟨(R Z621 u5 5),(R u101 Z1938 101),Z2813,Z3896⟩,⟨(R Z885 u20 20),Z2261,Z3198,(R Z3999 u90 90)⟩,⟨(R u71 Z1174 71),Z2415,Z3427,Z4091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486094 ok2486094)
