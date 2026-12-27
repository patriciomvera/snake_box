import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2479415 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131956831289446) (lf 155653) (lf 155653)) (lf 1324114368627269666) (lf 53331750363153) (lf 139104127393965)) (node (lf 1433759) (lf 1450033) (lf 123709622509769) (lf 1859795)) (node (lf 118207768879251) (lf 139101174472891) (lf 1144037465621446814) (lf 3326211)) (node (lf 3468267126628559306774) (lf 125908377215173) (lf 62129454243913) (lf 3162463))) (node (node (lf 2508919334607006007301) (lf 102816082665643) (lf 1728595) (lf 13503584176538450182190)) (node (lf 14026940553) (lf 132504104607919) (lf 6376087635) (lf 2072701)) (node (lf 1269787) (lf 8523358271) (lf 1153045214564843680) (lf 3277077)) (node (lf 53328528777241) (lf 15436677319) (lf 1080992019110461640) (lf 1245208))) (node (node (lf 84122371432581) (lf 59926672416781) (lf 51132995625029) (lf 62129856946225)) (node (lf 10403111059) (lf 3959840787) (lf 68725987057741) (lf 69826371108926)) (node (lf 837756402579759250) (lf 140200551866543) (lf 55531981545509) (lf 3309863)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 68727060930667) (lf 1753174))) (node (node (lf 86321394720901) (lf 3288719403) (lf 51682885648406) (lf 9445818464107210014928)) (node (lf 117108525703317) (lf 549473243359494170) (lf 69825364451415) (lf 141304358772929)) (node (lf 6936696433977169445004) (lf 17248559265) (lf 495453140528414790) (lf 3342663)) (node (lf 11476983971) (lf 7315497029) (lf 110016824868412175078228012) (lf 116561118134336)))) (node (node (node (lf 1204357) (lf 126455515504802) (lf 12396716465226405969936) (lf 1957999)) (node (lf 5435957261) (lf 35737416605713) (lf 123709622493337) (lf 17114783975)) (node (lf 1253401) (lf 106115557073053) (lf 53332689952801) (lf 3227913)) (node (lf 10671579287) (lf 117111747289221) (lf 7047258185) (lf 3318163))) (node (node (lf 11074117765) (lf 129205167038635) (lf 6107619411) (lf 140203907735783)) (node (lf 7674638256168252833928) (lf 106114751766673) (lf 14967070875) (lf 68727664902236)) (node (lf 10404224882845128286226) (lf 4228341791) (lf 6913040483) (lf 3326231)) (node (lf 35736342700049) (lf 40136939708425) (lf 7315742763) (lf 102265050841116))) (node (node (lf 13490004101) (lf 486413501586505740) (lf 46734747664404) (lf 508967238281003088)) (node (lf 15944596496403) (lf 4228276247) (lf 51132995575837) (lf 140204310388927)) (node (lf 18143888236565) (lf 1581121) (lf 468429893160960036) (lf 3178801)) (node (lf 123708011454621) (lf 745549) (lf 68726792478765) (lf 1966192))) (node (node (lf 112711552868493) (lf 4228243495) (lf 122609976631495) (lf 9445818464106941382832)) (node (lf 954846693886673028) (lf 105016045559987) (lf 12913288357382577635358) (lf 141303419248833)) (node (lf 846763051944411276) (lf 55530505183301) (lf 135805726941383) (lf 3260747)) (node (lf 55528357404677) (lf 15906513101) (lf 139104127639781) (lf 138551351017536)))) (node (node (node (lf 1089541) (lf 1044931881714614408) (lf 132506252353741) (lf 62129856897071)) (node (lf 3288604689) (lf 11215908654132681342992) (lf 1008925627905638552) (lf 8389615723)) (node (lf 17593863946260) (lf 864795044787617948) (lf 53332622835744) (lf 3162383)) (node (lf 1318945) (lf 1026937276964839556) (lf 15638257893) (lf 3211631))) (node (node (lf 13221798021) (lf 129205167022243) (lf 14430150867) (lf 140203773485231)) (node (lf 1812127763) (lf 16174817457) (lf 68725987057755) (lf 17181941948)) (node (lf 120407194837147) (lf 8523341871) (lf 15504023779) (lf 3326235)) (node (lf 87046200935750735069642768) (lf 468414498119122952) (lf 4501501009324950700074) (lf 109962706092076))) (node (node (lf 13490135177) (lf 130304812884109) (lf 118761551708308) (lf 508966138500743216)) (node (lf 46731190542357) (lf 4161159190) (lf 105181121531399715726917660) (lf 1153061708849987774)) (node (lf 414348759850500116) (lf 35738289045536) (lf 1062977070778040516) (lf 3277119)) (node (lf 7084274890716363292816) (lf 1794253) (lf 68727060930637) (lf 109963645616186))) (node (node (lf 112711552966797) (lf 16040468655) (lf 8191327264458147414166) (lf 1007667)) (node (lf 47830433718291) (lf 105015911211163) (lf 140202833862871) (lf 3162371)) (node (lf 2214846487) (lf 55531042086981) (lf 9076843046387410583718) (lf 3211601)) (node (lf 125905692565667) (lf 15906480269) (lf 132507057823949) (lf 117661971955796)))) (node (node (node (lf 2483134469) (lf 32438613270563) (lf 132506252353681) (lf 69826438324271)) (node (lf 9731940489) (lf 106114751783085) (lf 6376104027) (lf 8523833435)) (node (lf 88520954929301) (lf 35738356244511) (lf 123710025113761) (lf 3293455)) (node (lf 53328528793625) (lf 179227241021511) (lf 132506789388489) (lf 3342703))) (node (node (lf 40133852209157) (lf 26941055131685) (lf 14430134419) (lf 1144046262788341934)) (node (lf 10134659219) (lf 483379) (lf 68725718605853) (lf 69826438225983)) (node (lf 102815008776339) (lf 106115691405471) (lf 15504007331) (lf 3309861)) (node (lf 123705863954589) (lf 119310502125765) (lf 16040943787) (lf 1523770))) (node (node (lf 24740957888517) (lf 8707709976289488486540) (lf 1761367) (lf 132507057856721)) (node (lf 86321931657363) (lf 1573016) (lf 69825498701915) (lf 141304359002337)) (node (lf 88521223397517) (lf 12953575601) (lf 1062975421309026468) (lf 3227973)) (node (lf 2886000675) (lf 5436448837) (lf 68726792429613) (lf 126456320278586))) (node (node (lf 385055) (lf 12819226791) (lf 9076798001593970114710) (lf 67076786634802)) (node (lf 2080563219) (lf 855787295844155546) (lf 122610245099679) (lf 3252619)) (node (lf 6375596059) (lf 11953940565911115702276) (lf 62129454243941) (lf 3342675)) (node (lf 1368103) (lf 62127843418185) (lf 132507057627309) (lf 125358687682646))))) (node (node (node (node (node (lf 286725) (lf 138554572243056) (lf 286725) (lf 286725)) (lf 11745419427) (lf 62127843385361) (lf 9298240007368016167084)) (node (lf 11678236816) (lf 35737416622125) (lf 123709622509721) (lf 1859763)) (node (lf 118208171548823) (lf 103916399599773) (lf 1843297) (lf 3350935)) (node (lf 10805829783) (lf 117111478853765) (lf 7047274569) (lf 3211615))) (node (node (lf 9463472261) (lf 129204361732267) (lf 5839167571) (lf 132507192090855)) (node (lf 11879587985) (lf 12953460909) (lf 8255168603) (lf 68727664902236)) (node (lf 32437673631771) (lf 69823350956079) (lf 9445746397715736690848) (lf 3211543)) (node (lf 35736342732817) (lf 15436792007) (lf 1925227) (lf 117657945423896))) (node (node (lf 9731907717) (lf 216197523944275980) (lf 46734814781461) (lf 62129856913457)) (node (lf 12013756563) (lf 12550824099) (lf 53332555702301) (lf 141304358953151)) (node (lf 981871590655615122) (lf 140200551866527) (lf 59930162274341) (lf 3326247)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 62129722712109) (lf 1835104))) (node (node (lf 95117487743109) (lf 3288719399) (lf 47834259308566) (lf 9445818464107210014896)) (node (lf 117108257235077) (lf 549473243359428634) (lf 69825364418591) (lf 141304224686305)) (node (lf 720662262378037388) (lf 9445602264933595480224) (lf 495453140528414758) (lf 3162443)) (node (lf 8338730055520019054755) (lf 7315628109) (lf 132507057873125) (lf 117660629778496)))) (node (node (node (lf 1335429) (lf 15637815463) (lf 12396716473473078755344) (lf 62129856929895)) (node (lf 2214731785) (lf 62126769446957) (lf 119311307448473) (lf 17114783959)) (node (lf 18143619768341) (lf 139101174472877) (lf 53332555735073) (lf 3326217)) (node (lf 12819095707) (lf 125908377182341) (lf 7584161865) (lf 3342687))) (node (node (lf 13221601413) (lf 102816082649251) (lf 5839151123) (lf 132507192058031)) (node (lf 1543675923) (lf 132504104607917) (lf 14698569883) (lf 8389492828)) (node (lf 10404368998033204142098) (lf 8523341883) (lf 7181475939) (lf 3195163)) (node (lf 53328528744465) (lf 44535120437257) (lf 7449960547) (lf 138548935098396))) (node (node (lf 10268844169) (lf 486415151055273996) (lf 50583239688212) (lf 508967238281003056)) (node (lf 46730922074131) (lf 3422871575) (lf 68725718556701) (lf 140203773386943)) (node (lf 51129505521691) (lf 35738356162593) (lf 486445941139210276) (lf 3260721)) (node (lf 123705863905425) (lf 876621) (lf 68727060930661) (lf 2064508))) (node (node (lf 95118293049477) (lf 7449468967) (lf 118211661586583) (lf 9445818463007429755056)) (node (lf 954848892909928580) (lf 105016045559963) (lf 123710025195735) (lf 1157564759124213952)) (node (lf 846764701413179532) (lf 55531042054213) (lf 9076870068535266394310) (lf 3293515)) (node (lf 1315075282931302404) (lf 14027432077) (lf 130307900350637) (lf 117661166649416)))) (node (node (node (lf 2483101701) (lf 1400875) (lf 132506252353737) (lf 69826572574767)) (node (lf 5436088337) (lf 11216124835161333678124) (lf 977398781112287384) (lf 8389615707)) (node (lf 13745371906056) (lf 1135011022429847708) (lf 53332488618016) (lf 3211535)) (node (lf 18144022470681) (lf 1630279) (lf 132506789404873) (lf 3244399))) (node (node (lf 7231862348606289805445) (lf 1053937981860438178) (lf 14698586323) (lf 140203773452463)) (node (lf 5570224147) (lf 16174686353) (lf 53332555816989) (lf 16980476092)) (node (lf 102814874558611) (lf 8523341855) (lf 15772459235) (lf 3178785)) (node (lf 87046201075363972919820304) (lf 468418346611163144) (lf 16040960235) (lf 125355869110316))) (node (node (lf 900803498022609028) (lf 6936768500368374268044) (lf 972894631594852500) (lf 132507192107217)) (node (lf 46730922074117) (lf 3355754518) (lf 105181121517887267174711324) (lf 1153061708313116862)) (node (lf 414348759850500108) (lf 35738289045536) (lf 1062977070778040484) (lf 3350935)) (node (lf 1335331) (lf 1925325) (lf 68727060930605) (lf 117660227125306))) (node (node (lf 918820095555379332) (lf 11745452199) (lf 9076798002144061571222) (lf 811091)) (node (lf 2080579607) (lf 102816351084699) (lf 123710025162911) (lf 3187075)) (node (lf 4228128799) (lf 55531042021381) (lf 9076870068535266164902) (lf 3342673)) (node (lf 11611185285) (lf 1062963875027648652) (lf 132507057823917) (lf 125358553464916)))) (node (node (node (lf 2483200005) (lf 58827831877675) (lf 1008921229187940496) (lf 69826438291503)) (node (lf 10805715085) (lf 132503030849709) (lf 6241869907) (lf 8523833403)) (node (lf 10268876937) (lf 69823350956091) (lf 1153045214564909264) (lf 3326223)) (node (lf 53330676293663) (lf 179227241136199) (lf 16175145189) (lf 3252619))) (node (node (lf 40133852274697) (lf 59926672416811) (lf 14698569875) (lf 1144045712696983726)) (node (lf 10403094675) (lf 417827) (lf 53332555767885) (lf 69827176546398)) (node (lf 120407194820755) (lf 140200686117051) (lf 15772442787) (lf 3326245)) (node (lf 123705863954585) (lf 119311039013061) (lf 1071986469458690218) (lf 1572928))) (node (node (lf 42334217805837) (lf 8707709974640019669132) (lf 52232641470535) (lf 141303419347153)) (node (lf 117108257235091) (lf 1531963) (lf 69825498701911) (lf 141304359002305)) (node (lf 103914654638235) (lf 17248559295) (lf 1062977070777794724) (lf 3211591)) (node (lf 6644097059) (lf 6241787981) (lf 59930162339885) (lf 131953878499386))) (node (node (lf 148437157003280) (lf 16040452263) (lf 123709622509781) (lf 2023651)) (node (lf 5838659603) (lf 846779546229620890) (lf 140202699579551) (lf 3260675)) (node (lf 4228112407) (lf 117111747322053) (lf 7047274597) (lf 3178845)) (node (lf 3154436131) (lf 62128917192781) (lf 139104127590605) (lf 138552827412566))))) (node (node (node (node (lf 286739) (lf 15503515811) (lf 62128917192721) (lf 8855504637150434525356)) (node (lf 1187857) (lf 62125695688749) (lf 119311441666201) (lf 1728691)) (node (lf 86871620378770) (lf 139100906021037) (lf 53332690051153) (lf 3178761)) (node (lf 12819112095) (lf 125907571875973) (lf 7584161893) (lf 3244383))) (node (node (lf 13221568645) (lf 102815948431523) (lf 6107603027) (lf 140203907735787)) (node (lf 14027071633) (lf 11879686289) (lf 6376087579) (lf 8389607532)) (node (lf 32437539397651) (lf 69823350956063) (lf 1153045214162190496) (lf 3227927)) (node (lf 53328528777233) (lf 1646665) (lf 7449976939) (lf 94568469331996))) (node (node (lf 10268778629) (lf 486415151055323172) (lf 50583239802948) (lf 62129856716849)) (node (lf 7748434236364146507923) (lf 12550824083) (lf 68725987057693) (lf 141304358887647)) (node (lf 981886983952621714) (lf 864796144299262110) (lf 486445941139456068) (lf 3260715)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 68726792478821) (lf 1867876))) (node (node (lf 95118293082253) (lf 4228259887) (lf 51682885550102) (lf 8892402629997261095088)) (node (lf 117108525670533) (lf 549471593488007194) (lf 12913153249393756520478) (lf 141304224686273)) (node (lf 846764701413228692) (lf 1613893) (lf 468430992672604198) (lf 3195211)) (node (lf 1351717) (lf 6241755149) (lf 139104396091627) (lf 125357211287616)))) (node (node (node (lf 1335443) (lf 1908913) (lf 132505178579145) (lf 69826572574827)) (node (lf 3288473609) (lf 62125695672337) (lf 123709622395033) (lf 16577781975)) (node (lf 18143619768329) (lf 139101174472861) (lf 53332622934096) (lf 3178765)) (node (lf 14966579355) (lf 954875284611965060) (lf 132506789404901) (lf 3178861))) (node (node (lf 11074183301) (lf 129204361715875) (lf 6107586579) (lf 140203907735727)) (node (lf 1812111379) (lf 132503030833297) (lf 122060489244826) (lf 17181941996)) (node (lf 10404369013426501148690) (lf 69823216705583) (lf 6778806307) (lf 3244315)) (node (lf 53330676293657) (lf 57729796874249) (lf 8255299691) (lf 1409068))) (node (node (lf 110511187435657) (lf 130303739125901) (lf 119311307530437) (lf 508967238280806448)) (node (lf 46731190509587) (lf 4228177943) (lf 68725718491165) (lf 1153061708850118878)) (node (lf 51129505521685) (lf 4362584112) (lf 130307497681093) (lf 3309873)) (node (lf 123708011454617) (lf 876635) (lf 62129722662989) (lf 2080894))) (node (node (lf 112710479093893) (lf 7449600047) (lf 122609976533143) (lf 1007715)) (node (lf 1237015) (lf 103916399648923) (lf 140202833862875) (lf 1157564758318907584)) (node (lf 1302559) (lf 46734143692805) (lf 9076870068535266394278) (lf 3342667)) (node (lf 11611185315) (lf 15906480325) (lf 139104127639725) (lf 125357748158536)))) (node (node (node (lf 4630585349) (lf 32438747504683) (lf 123709085524113) (lf 69826438324327)) (node (lf 5436219409) (lf 11216124826914795126800) (lf 1008925627905540248) (lf 8389615675)) (node (lf 17593863946248) (lf 1564735) (lf 141302345490649) (lf 3244303)) (node (lf 35736342749213) (lf 56630687899719) (lf 16175145191) (lf 3285391))) (node (node (lf 1122313) (lf 1053944579064422562) (lf 14295916691) (lf 1080995317913796782)) (node (lf 5570256915) (lf 132504104607889) (lf 68725718605909) (lf 140754468831420)) (node (lf 120407060603027) (lf 96114251527134608856825886) (lf 15369789603) (lf 3277089)) (node (lf 88521357631641) (lf 468418346611146760) (lf 15906726115) (lf 126455380754476))) (node (node (lf 1155085) (lf 8707709976289488486564) (lf 117112082825364) (lf 132507192074449)) (node (lf 46731190509573) (lf 4161060886) (lf 1826911) (lf 1148553160883421374)) (node (lf 414348759850450956) (lf 4362469408) (lf 8707908163813707907236) (lf 3178821)) (node (lf 2617548835) (lf 1925339) (lf 62129722466349) (lf 123157785346106))) (node (node (lf 918828891648401540) (lf 12819226795) (lf 9076770979996205891734) (lf 811059)) (node (lf 47830836387863) (lf 855787295844221098) (lf 140202833862815) (lf 3195139)) (node (lf 6375612447) (lf 11953868503918762827780) (lf 9076870067985174806694) (lf 3227987)) (node (lf 15369347237) (lf 1712209) (lf 139104396091597) (lf 131955623329876)))) (node (node (node (lf 4630683653) (lf 10994520702001000833058) (lf 1080978823225868432) (lf 13503521126143666995246)) (node (lf 11879456909) (lf 12953460911) (lf 8255152219) (lf 8255266875)) (node (lf 14563942553) (lf 4362592303) (lf 1013431976446263456) (lf 3195157)) (node (lf 18143888220177) (lf 127008023060679) (lf 15638241481) (lf 3187075))) (node (node (lf 1188963496839159812) (lf 26941055082509) (lf 981902380739747986) (lf 1974385)) (node (lf 12013707411) (lf 417811) (lf 68725987057749) (lf 69827176546366)) (node (lf 120409073901723) (lf 140200686117039) (lf 1876069) (lf 3211559)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 1941613) (lf 1638472))) (node (node (lf 9887797112474236461060) (lf 8707709976289488437388) (lf 52232641372183) (lf 141303419314385)) (node (lf 117108525670547) (lf 279255615845777434) (lf 53332690001951) (lf 141304358904033)) (node (lf 86322065875085) (lf 141300197744801) (lf 1892455) (lf 3227975)) (node (lf 11476967587) (lf 7315529805) (lf 68726792233005) (lf 138550948364346))) (node (node (lf 1302673) (lf 16040583343) (lf 119311441764553) (lf 2023635)) (node (lf 5838725143) (lf 106115557187757) (lf 1008928926708973726) (lf 3285391)) (node (lf 6375596055) (lf 125907840344261) (lf 57731273498697) (lf 3195229)) (node (lf 6912532515) (lf 53331750395921) (lf 139104127590573) (lf 126459138850916))))) (node (node (node (node (lf 141839281831940) (lf 15503581351) (lf 12396644407632368042000) (lf 9298240007367613317292)) (node (lf 2214731789) (lf 62126769446959) (lf 123709622493385) (lf 135255098540210)) (node (lf 117658348617879) (lf 139100906021021) (lf 53332690051105) (lf 3211529)) (node (lf 14966595743) (lf 125908377247941) (lf 62129454227529) (lf 3277151))) (node (node (lf 10000375941) (lf 129204227498147) (lf 5704933395) (lf 132507192090799)) (node (lf 14027202705) (lf 16174686381) (lf 4501428942933745877018) (lf 8389607516)) (node (lf 50031738724379) (lf 4228341807) (lf 1859683) (lf 3277079)) (node (lf 53330676293661) (lf 44535120453701) (lf 8255283307) (lf 1277980))) (node (node (lf 110511187370117) (lf 486415151055323148) (lf 50583239802900) (lf 62129722499121)) (node (lf 1220629) (lf 102266595197074) (lf 68725718556749) (lf 141304358887615)) (node (lf 1286173) (lf 1144019871287591070) (lf 486445941139456036) (lf 3309867)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 59930565189677) (lf 1884262))) (node (node (lf 112710479126669) (lf 7449485359) (lf 122610110881991) (lf 9445818464107209818288)) (node (lf 702645114753925252) (lf 4501284809600976371738) (lf 12913288357932669026334) (lf 141304224555201)) (node (lf 846764701413228684) (lf 46734412161093) (lf 131407143526599) (lf 3244363)) (node (lf 55528357404707) (lf 3984911095072614285324) (lf 132507057873069) (lf 131954281152576)))) (node (node (node (lf 10872832132) (lf 1908873) (lf 114912724066449) (lf 69826572574823)) (node (lf 5435957257) (lf 62126769446929) (lf 1008925627905638600) (lf 8523849851)) (node (lf 18143619751945) (lf 139100905906333) (lf 53332622934048) (lf 3195149)) (node (lf 14966579351) (lf 1026932878649892996) (lf 128108608659657) (lf 3309933))) (node (node (lf 13221666949) (lf 129205167055019) (lf 12470404365078758055954) (lf 140203773485287)) (node (lf 5570207763) (lf 12953460881) (lf 53332555817045) (lf 140754468831420)) (node (lf 102815008792731) (lf 69823216705567) (lf 7181492323) (lf 3277083)) (node (lf 53330676293649) (lf 468418346611163204) (lf 7449960491) (lf 102266124582956))) (node (node (lf 13490069641) (lf 130303739076749) (lf 118761551708356) (lf 508967238012370992)) (node (lf 15944596496389) (lf 4161159206) (lf 105180088500219139439820828) (lf 1153061708850118846)) (node (lf 144131132739452940) (lf 4362584096) (lf 130307766132933) (lf 3326257)) (node (lf 123708011454609) (lf 181426532859980) (lf 62129722662957) (lf 105565599039546))) (node (node (lf 112711552835717) (lf 12819243183) (lf 9076798002144061571270) (lf 1007699)) (node (lf 1677910035) (lf 105015911276699) (lf 123710025195679) (lf 1157563658807279808)) (node (lf 2214846491) (lf 55530236715013) (lf 8781695141208057757862) (lf 3178833)) (node (lf 15369281699) (lf 13758931085) (lf 139104396091621) (lf 131954818023496)))) (node (node (node (lf 1409392645) (lf 58827026571307) (lf 132505178546321) (lf 61030076833839)) (node (lf 2951695242168969035784) (lf 11879702701) (lf 1794139) (lf 8523833451)) (node (lf 17593863929864) (lf 4362592315) (lf 141302345490641) (lf 3260687)) (node (lf 35736342749209) (lf 179226167279687) (lf 15638257865) (lf 3309935))) (node (node (lf 13745036271621) (lf 1417261) (lf 14698602707) (lf 1144046262788374702)) (node (lf 3025491222364862709779) (lf 1466419) (lf 51133398294557) (lf 2089087)) (node (lf 120409073885339) (lf 106115691405487) (lf 15772475619) (lf 3178789)) (node (lf 106113677910173) (lf 114912455614661) (lf 15906726059) (lf 138550008840236))) (node (node (lf 24740957921293) (lf 8707655931444491223180) (lf 118761551593620) (lf 132507191877809)) (node (lf 10182728842672787832836) (lf 1581209) (lf 53332690034775) (lf 141304359002353)) (node (lf 88521223397525) (lf 12953575613) (lf 1044961022799544484) (lf 3195205)) (node (lf 3422855203) (lf 15705260236) (lf 68726792429645) (lf 125356808634426))) (node (node (lf 253969) (lf 16040452267) (lf 9076798002144061472918) (lf 679987)) (node (lf 5838675991) (lf 855787295844221082) (lf 140202699612375) (lf 3227907)) (node (lf 2080595991) (lf 11953940561512800755716) (lf 1908841) (lf 3277139)) (node (lf 15369281669) (lf 53331750395977) (lf 139104396091565) (lf 138552693194836)))) (node (node (node (lf 4630814725) (lf 10994736874783114616866) (lf 1080987069898653840) (lf 13503584177088541573166)) (node (lf 14026940557) (lf 16174686383) (lf 6241869851) (lf 8255135803)) (node (lf 7969714099905612644488) (lf 4362592287) (lf 1153045214564909216) (lf 3227925)) (node (lf 35736342732825) (lf 14362935495) (lf 16175145161) (lf 3219847))) (node (node (lf 1188989885118226436) (lf 59926672416805) (lf 1744981) (lf 62129856946257)) (node (lf 14161191059) (lf 3959840803) (lf 53332555767837) (lf 69827176415294)) (node (lf 120409073868947) (lf 140200686117023) (lf 59930162520133) (lf 3227943)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 62129722712165) (lf 1736788))) (node (node (lf 9887797121270329483268) (lf 1433647) (lf 51682885648454) (lf 141303419314353)) (node (lf 86321931657349) (lf 549473243359494186) (lf 69825498701855) (lf 141304358904001)) (node (lf 103914386137229) (lf 12953559201) (lf 61029808136231) (lf 3293511)) (node (lf 12013838499) (lf 6241755205) (lf 110016382146554406048989228) (lf 109964048269376))) (node (node (lf 1433745) (lf 8781505959783715651750) (lf 119311441764505) (lf 2023603)) (node (lf 10256777031044749778962) (lf 106115557187741) (lf 1144037465621479582) (lf 3293443)) (node (lf 6375858207) (lf 112713432342661) (lf 7584161895) (lf 3277149)) (node (lf 6912598055) (lf 62128917192777) (lf 130307497500845) (lf 131956697071716))))))
set_option maxRecDepth 524288 in
private def p2479415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a3a9c2c3001d008e24280228e9f1d4c3a747438ea61d0a39dc7530e751cc63a987308e531d4c394470b8ea61c2a1e7c789079d01ee3c4807a800f1e24003475f8f121d7a37dc7950df510be3cd842e8e7f1e6c39f47258f361c9238fc79b0e3d1d763cd875c8eef1e7c45546f58f3e1bd23bac79f0ef91d5e3cf87568e3b1e7c38e470f8f3e1c3a388c79d0e211dae3ce8780885f1dd421747198ef210ba38ac777085d0f3e3b583ce80f71c6403d47118e2201ea37fc71500f5001e37f80068df71bec0034023804623322aac5910aa9269621984ac91a3122c468425b8bda096a46dc6d711b5268e2bd8824916b0ae445a483184e620c24a6c2771299268649086a6933f1a341ce856a933b108c4cdc0f708c1248e1ce892293331c9c38bc71700f5265e07b82d29117164444549958a62154a13fc20704fd1bd637a800693271a3c4c7499189aa1b524c7c4bd0d4521be1b583ae8147028c43742ad8cea151a14dc2ad0536020a4c6c22505e9262e25e887a8ecb0a94041474b879e18743b2879f0f211cd63a587950e69262611482f4930f1a3c35449858be6156a4c1c5b30b6e1b3c33f82f49303166c335497f89c61384428497d88861112399c07b0e221e7439944778be607d42ad447188e219f423b47518d1a0e7423b4335866a1d4403d47178f2a1c5a166c2cd08c525ee1c983c092f301940b04977862a0d8a4bac5930c5219a24b9c04f015125c607682d292df108c222496d8cde1a8a221c673088615224b5c10108e525a60fa888a8aab07d4298855492cf182433449658c12211a14ec2af0539258e02580a892c3166c4afc5e312bb14cc2a9495b8ba61aaa4acc6a712af19bc22249558846118a4a9c3ff0ca1254634786a6929f03b4239493d8a6224f24a6c5b90465252e0fb8552929307b41128252928f08940f149458852135c22f49438d1e1afa378c79d0de2001a3acc79b0eb1250613182ce927f03dc08947098f361c2249ec6890c5215aa49dc6890a721a1a49cc5f50d5924de34a8935898a1a9a3b6c76d079d24ce2d98668926316f4355492f8b7a1aca496c317123524ae33e844e925310c423e8450924f10041d949258b961aaa491c051078524863378446923f03cc07786f8920f0dac483491d87fe0ed248dc0f705a10aa61ca856485330aa414c80828e930a443a4807a9233068428947138e2601ea48bc28b122124561ca89138a521582062c101018924460d38354921f108c223490d8b1a154a485c3ff0a251d9e3b383ce9213067c1a749078a521512482c36b0b0e152a481c1ad0221219e433854892030c5c1a748ff86d621a247ec4bf11f70dac22548f985160d5247bc1f50aa523d618b834c91e70ac433547698efe1bf61e786fd0ed123c61c2855691df1aa4476c66d0a8d096e182822904b52356298859111a923ae298868d073a163c2b848e98ba62072473c5470cda1a923a8c7170f2a1d42472c5cb0d49238e1c3844e91c310cc22a48df8a620e042c7855691bb07dc1c5855691b718942f2866091b30c841a648d78866113a46ac1ef0aa50a7e14f808291a7038c22948d1808e0e0c1e148cf8b3e19aa466c0270056047c23683be8ec70ad415080828de71bcc3b183ce91970a3c464c4050ca1231e1d18597073d231634786a4918702340458352918316942d58544917f108c23048bd8762023c1d748bb8d360b7a45cc6710d7d22de316829f0cd122d619582d091671b8c43648b187021542457c60f0c9122b61ce847891571d941e748a985720c5c17048a786820d0c04148a58db2228e278868b0da1228611282fa913f038444ec43108a121c619b88709137136c35f489185ee0bec0c2889091330c343584897882612342924895867a0cfc04148938dae1aba448c2750105223e2988550911b17f42a9488b8a62155a444c5ef0aa5221e2de86ac910b0fb435648838c521b3a440c39d0d1a11d243fc68f0bb21a9243ec4cb10f71a5435348798cf6154a43bc3810aad21d6101821090e714a42bd854890e30ce4041486f84de0614041429d853a020a436c5f70d5d21ae219845090c31a0429a886108a521a621184488e571e7c39548678ce61122432c4bf0895218e1c085510d02113a430c0db001d1d1639787950e89217e158866290bb1f142cc87c8909f213c3f6485b8f42216616b87ba90af0ac4334485586561afa429c6110c16214603d83cf0e261e7c3b2444d8d0211342ab484f8b361fba426c4bf034e143a425c5310b2215b2060c18901820412424c19f06a9211e26a86ba908b10c42394843831612b2420c43108dd20fe06d843508a120f626586a69077108c41cc4cb088d20de01a8114906b01ec01f87110f3a1c1238dc7610e0701ec381871a90671314287483183c20822417c1f9042120b60d6834e90570c5c413482988761a1a413c1a7069d1be6003807b0dea1e7c38946f7800e1be437b48258a52151a411c5ef0d59208603e807f0689207e00383cf0dee1e6c3b34701800e1c0c38040a18142084240ec6950d49206e15386629033024440bc07b052a1d26388879d0e9120560e381b90105204e33a82ce902307fc3088562901f03f426e831f101b118433b82d090170fec2618512901312cc26b850e90030e0422747fd90021ff42bf87fe900316142bd8800900f0c5c402c28b0699) (ReplayFast.packedGroup 6 0x114401780b9001d2cde18587ac966b1a1423749c18afa27024e9c57d0a52274a599c401035e144a598c4010a210aa62be852905512b0e5808ac2965f0da41b7881e965b136c44d866f08bd2cae34786ba9653182c593c21b0b612c960308160964713143554b218ba6231258fc39d133e25942374b1d8646186c35e4b1b8b7a231241cc0d110712c661f6839093ab0cac4ea4b1784ea08ca58ac62d0d9d2c4e50c871309be1afa588c5290af2151a587c5290af2158a586c9b50c8a16c2585c7170e5e2144095869d05c10096012839096131a3c49a4b0786421afa2b9c68d0b2e0e742b9427984ea09e40f14b05887602ec2564b0392421a8a580c6910b8a1a9257fc4490ce6151257ec4b309b2143a57dc3ff0a1929362958a4c959312e4564486786d6219a378c6f10eaa0dd257cc32112852bde39f86fe95eb099c131856291071a244414af380a20f12578c58d111d2bbe2fa86b295db0e4c55148f78a6217cc47b4aeb811a023c3284ae98296044249ec58d12792afe55f86a495cf13c436e86cc95cb023c045851095c7013c1e0496d92da1112570c6910b921a9256fc5cb11892b763c184e695b70d942274ad981ee0e54231867705a52b5e33b846295ab03dc1ca895495a7044c568c0cb01a61bd2567c3d910a12b36298853504112b2e2588ac98d261a9a563c4c1158b17443554ac38d4e1a941f184b10ecd2b061a6835515020c740d7885089af137426b8850957f19b42a24ab19562151255ec323064a214255dc5c1157526b614389ad10a22aee34886a49573184c3068850956f0ffc2c088ae906706844194ab58b020e541d94ab38af2183c48949158c1e2452558c66d0d51041623a846f031e02e40824aaf8a12193a556c9c50cda1582555c645136a1a5c35e4aa98e221c3402e4aa787fe1442552c28f06a92a6634b8a989547108c22f4aa191720b3a54fc323050e0d4a4f9c5bf13e52a76218844e9537183c4e286c10d2e26ea54cc69910a12a5e3398560952b1a6435d4a938706234a4dac40513692a4607b891b0cee1182547c5cf0c952a36408891e951717bc3574a898a6215c2543c0ed09aa2332542c68508a122262cd8888950712940a98151002e017a540c31f0567066c1a7427384e60aca4c6c2c3131929fe162813305ed0ace0f08232853f0acc14f4a7d872e29ee3ae876694f3060c0824a7781c2114253ac44f14e71144538c02f071d29be33886bc94db10a4215881e94d70aec15e86f494d30dd43ab870694cf0e042ab8a658d02114a531c6310d9d298626d86ba8e631514339844481630b8405882df05c216a409587310ed9297e3d383090f5916ae2d5867894bb19443258853880a0fec4294a5b86520c9c37f4a59899625421dbc3b70cc1295e25e86a694ab05c40be850e82df0c640b7834e8f2b0afc3ca4a538582109c33c416f82de0b82528c2670e95293e295854494530ae40798a28949b1d9c525c52d0ded29263bb8a1913f62142523c0f302211e3e15c82e68bbf0cac35e42e786560b9a1e7c5df079e1e3a522c4250889186630c86bc948706a41aa4a41833203cc08a4a3f8c1a1af251ec769099d28ee0bb82e09473131c51bc5d10d4528d60cf88f8946700ec08b48ad8d1a22b2518c60b0ac128be337869d0d3e282c3b64a2d832e0d3a515c1a1022128a619482d093f327ac4fc85cd0eed289e3c88620944b18242dd4a2387ae17d43f34a218822148250fc7c90bde1f1250ec1ad06a9286e3d686010bda0f5a50cc33306621c4a50bc1a50a25272e32889cb080a1c4a50aca01088e284e50584d0942312bc2874a0f87b60f642254a0d87f612ec2864a0b888e0f7c22444d18dfa1dfc268477b94021c4438b877b0f0e13942118869088e0f7c268473d8dea1cf2253c425024e12dc50084a6941328042724a07832e0c641a74a058f9a1b6c3dd4a038bfa1aca500c4250932111a4ffc425095e1364253432f8d3605f4197417382e605d435f41b38e6606ca4fec69b09be0cba4e5c6510c960fec4e5432d8d360cb44fdc6130d7927e64f5854b06e21dda4fbc365006527d6304856c93e717343b349f186361afa4f7c31b13a927b630786ba81d302ec07449eb8b7e14ac2a349e9884a12bc22349e78c1a16fc325432f865e1afa4f2c36507e5278e1be858f0aa1278609084d50959277e2f486b28427084c123490986362422172c12505c9277621189d693b717ec2f483d693b31a6c18d889a93af034425f844693ab1a6c4e249d386d615224e8c4af09761db24e7c31b0699273620083f71375272e3068776939314c4328864f0b7a18242a8856b06ca271e1c983ae938b183c35e49c38dfe1d741cc49c18a5215924dfc3f50ca126f6185886c9377136426f8850937306ac08b4745884e111a10fc12b0e8a087a482c5cf120926de03d87970c3926d61fd885093671a04237472d8e5a04aa38dc71b073526c61458650935f0c0c03282528237046c10849ad850e170442849ab8d1e250c1a7834d0d4e05d424c84e5012226a6381878a934f18bc29b85ba93130b144c483d6919b11c4239868d07411d4e1628752818b036c06248ab8ef20bda3cfc52b0cf11e7633f82f68f37136426d876d0dfa1c5438087958a5a19e23c4c6ab0d4a12e426686910ecd1e0616182fa8efb1a1422a456f8ade19ec2b94779827e)) (q (ReplayFast.packedGroup 6 0x1c7438b80d704d600746094c03916a300c3dc46fb8e021bec37a872701fe01e403b8a5516261a5c4e84c05823a301261bc1f30421302e1838c0a92fb16244be487983ea21e25a6c297169930d626d8afa950f2a1c35f4c1f85ea307c17d4c3387ae277c3d94c318a7230be1618686985b136c1908b070ce219bc34b8699059e203c22f86c10a2209ac2af83fd936a18743a5879907fa1c0a5f5c68f064225445f58b06870b0e142ad4c2b8b0e21ba614cab915321af2613c6c10d7e1a6455c4c258d821afc3098a0d1531308e211842701fd3086187886c983f062c0a14c1d858a20a260dc30f0f5930662f283d6868f0c1c06c82c5026629fc17d8221068e059260bc30714051d3626f874d1557098c1338a6f059d1d3604a807b15561d3414a4bd7835e0a241a9494f8cfe253a4d9c6710cea0aec15e82ad0d7a15242d28b2e929f0adc342894f05a11d461ce875101da26ca000cb3300021c4c1688a6b0cee2f5a60ac26b059d26ce34682d505a207e433888b90d7a135430489b29717037c5c54b358cfe2cd25bdc19b16f5304e4ab86bc982300ac1c7497d90e625f2601c30717c92e4e5c98398868f06141a347218df61c8406b40019666295438986ff18061c9400080fe981f0dc44b78c0d87c6152a605c13702c93026049873297ef02445fb497d86d6152c4be854907c612bc336852b0a5a204c3b386bd04d61cfc1004c078c1207e42b74b2d9546226c1cc86970d322cb43ad84bb0eed26de58386c10d2e26da602c06b02d5300e37a8a6b084e0b440558446980301441c0859d07852ffe4a5838d0aa12ff618287ac97f71ee44ec87c097cf04bc5f34bf993b21ee25fbc0950a212fd630387ca942313645084bf38f22187a5f8c34f069a024414187328cc306d43304bef8d7a2c7430a89ba93e31a6c4f84bed83f215925f5c507069d2fa654c867897cf06d40b04be58d661ac42f786ec97c713742324979826625e40414b31834a2cc25f0c19503461bfa5efc30514051d7e3af874097bb0c941594aa389b62a8a596c4db11362cb44b7850d0d2e1a641cc83d914f52f6e35886b30bee1bb25ecc06d02d525f61b5897d11f52f5e1b6844497ab066c2874bd395e217bc1c6803112192f465aa874b0d7528ee06c80df001d1ede2198b16816328ec05847ab876222f401e43098f6e0c243d54bcf80ce05aa5e6c3650cca0fd41d748d38716234a4bac41712e9206e2ca881a97970c541a7488d83ea22325e4c47f113d2ebe18e8bae8cc306fc04140a78cc2029c3314bc7862a182426a86d2809b01340414a518b4a29425e2c10905b1231e2ba88c70ad91d962c587648ab317a42ac43b988a20ee422a4bc38dae1ac23f7cbc30ffe16243f74bc38b1616143f64bc19776155a5dfc30705ed2ef621b84ac97770e1c1eb4bb9870e17fc2ad48038db21b744014a238706115a3f3c7e70bca288a5dbc6d7104510362fa840d0cc12ed6314856c97671e2c2744bb18a2612642744bab88622eaa5d7c287069924ee161893a975b113c017845094e3113c228888514e12c7e29b8b1e975711f44004ba9886e2c5a5d3c38108ad2e9628783db0a212e8e18d834e97430c844164b9f872a2e7607b8a9697370c143594b9986ca0f025cbc28f14852e561478352954b06bc5524a17880a285a5c9c7010ec12e4634a88e48e73172c4c74007800e1ce40f54b8f85c20d340b786a7093e26b25c6c39508bd2e2e035816897130dc42a24b878ba22e1626686aa83bb077417b4b8380d6037c0b54b8195a21c4a5bfc3070d692df61908826936726cc2ba4b7b835e1c0a5bcc36b12b12d5e0f98b5696d30ae45b44b7788fe21025bac35b05ed2dce144885096e31ddc1418b6f85121c4a4d7c2bd01de0b4a4a3c3070d61228614588d88ecb0ffc3244279897a1aaa137c205128d093e181898d049e26bc051826f04f2062c3b247818d1e226a13cc30302cd093e112800b11420c0c161807100ca0f5c43888a70a761e040c5834704f209f412785ba935f089400588a106060b0c0f68949135e01c41eb853b0f0209e40c5808296db1f244e287c696d705940b4809b00e92da619582ce96cf0c3c50148a1860604dc3a988a08e8b032c3a24b658d32136435d863f0a190cde19b82f896c718943334b618b122d7e1b58afe96bb04dc0b34b5b85620d8a5acc5e50d692d5e035825c96ab1afc13686ba96a701ec3cb4b51866e2d3e11782f4969b08841294b4b826e0bda4b5c43912d52d262eb84c10d552d1e3478b01118a1a9c2eb84b110a12d1638587608e671ccc0d84947858614e40f68946967310c4082845093eb07e44fa4b1f8452179c31185ba962f04dc2564a6594ca1542493c03b124d181e25e89508c07180c1e98606935b0a3c4d649158d1a2c7a253c69f094d241e3408b3891ef163447b45798af224522bec57d120d2b9e3458ae6921b14c448649ff8d3227fa4f1c53113c5031621c80c495e317bc57849bd8dca26f2518c425084e1c043b0876d072e28c2586c1a7121528ae07b8a2a8c8f191c58641dd866e0bec0ee8232915704fc162800d00120f544558b1705f516062c08395152d193604980910c992a5e54b846294fb136c26c8a7c9687173c142864a9683039406ec0dd001d2cfe2e585cf166e1f2a544c59115112cf62f486ae96770c1c3594b39889e) (q (ReplayFast.packedGroup 6 0xc3e31e8321068e206400085030c8a1ea4402830f0f5a1ee415c869b16d222d41968b6d065e22343e2845d051e0d4c4978c28861f0c3c1a6828718ad1ea63d4869b18b10d1e3d086b700022064190834917d2070c1838b2d0aee15fc2c2858b100a0d1c18387b50f661ec46198be500a2302c5ae88ab01be003c0f7820500ea02741084b2d90322fa418380010f421adc19086450a060d2460781c31659303e1458353125e30a4309864a97d319143d3445d8b0a01ec38187170e821e2c393845d1846080400281d503b603fc6078be898531cfc5c1cc090ca10d1e1a3824f1706003a596c7a70f5a2cb406f8c408e7f05c40b9867105a105e6190834f175e1ee41908be10e7e27bc15c869b188a2da20bbc17902ee22e41684b898f8e15cc3de464586420d341a781950c8a1e823a8cc530f59191640c828b050e0a3c00087ad18a6140c381878b08ba1f1c44687c50c8a1afc3608c270cda19045c446458a0630a43a886990c8a1af23a8c4d50a061c0c3c5845d0f8e30a427087c10e36120c3a88c2b0f7930a6381878b18521394264837112dd1176307845d138922362c8888c8fb315dc2bf85850fb222343eb4c5798ae1eba629c5770afe16146294c578d36315a182c307060a1e9262cc32d18af1afc624c34f069a02446244a31884628c2010c0cf00412ca62e18b289247165c4914a138d1e284a010c36f004131061818c4092f30c0c4bc4b298d3a2ca238ec3030e39248e242892298ab0c3c5564b5d860e2d725eac30517a92a4e2458a9292d316444b44c1187de3042629c7c50f8e2236298888c986730cc5f287b2989f276c3594c47851e2dce0d18354948f29ac16849cd972a0004281819f01a226ac54f80f701e61c5c3c38a090d7e309c264892081f303e40cb8a4681f303e462749ab833e0344088481990321f2a22ec6c1139a19c434c82d108ba139240ccc4706421a3c35e80010a0620641a68267135520664a884b5098e1a3c4a186bd069a0d3c271826716e62062623c321188d26562c8899498a314b40034b9583522e52321c6bd0c860d32623c68f0d7a311c3524a138d2e1a645094c4f8d7a1afc309877a942719bc5094829801e1d4c4144c4d8bfe17ac1eb4c4b8b7a15f2606c1971819010602080a8989305d43994c478c820d32622c2df188707641004c41849e05ac0b2806b0266003a61fc78b09c9008602c81e900720082547c28b151d30f63718822987716f44d14c3989920dc42224c2d88462e32612c4b50d4d304e1418b72800300043e14c0d83521c4a4facb6913ea1af2000c6b706920002602c02b071928562f9866a8e9b067c3a640f98ce219bc50a82cf141603e2509ca1312412e864328117002a1c2a000cba10001300e41687c297f717d435a4bf98bde1aca000c0010f412fbe55c864884d309a42b14beb8c1219925f2c5fb0d651c2e2258513022e023c50783ab081200fc385877296e72b845b94bdb95ca04525ebc425084e04aa5eac5ed045209525c5c37108952dc625d83fb0a252ab630086b2942b19bc34b8a1495471a6426c86be95430f7c6064a7795022dc4560400180021f32539ca8115c22dcc5604a1181c621824e7c9550eb60e62000c0010f8527363078aac936f07b4102821093670a2c4e745598a661562000c0010f75227e2c488c0913b11fc44e47198e021c62000c00117d61f2a000c321180600044d9889f136e29dc35884330dda1acc5778c189367000423f87c11366069c61649b38f4e0004070847f0f8226cc37686b1060e2fe24d9c9b3136f0c1c5fd49b3985a27640c887b90d662bbc2f2897d98160f5a489ca731539000600089130fc22fac3fb491380022fd23a6c321069d1c862c385cf07fe26c238ec137171500063df800110b11bee2bd891280030c840848001069e1bec0cd81af034e1e9c18387b90d360ae458385070e3903e6360826b1531000600086fb0f822f6c07c46fb8642136c3a68aa081f30c843d68bd702121bec39084bb17ca1f144d982cf05a225f4055842701f211241b289b70f8e165c49149b78a5207fc5f4497d88b21eb4190897c93670c8433888b917de13543a887c68e43116419087ad17ae209c08489990e3a0af43908be50f891c76167871d05a11c8633b82bb088e11141b987209333137c5ea497d869a2a04461c2890506266407f474d8642136c61689b3101e2a8c36081af072a09ac61289b68e4706bc1a9848f812a144a000c7bf10b2123c1908723046e00043d381a7097e21341a98a110e9a144a000c4850f7a1164190872302120c3c5b387c506d625f400087b9165a037c60240018b120dac190869b16d227f458386bd03aa09ac4608001139a27441da88c30e052cb61278347001d1c8e391848f891e0e943e089b38642136c5968aa30d8222e42af82ce8e47121437dc72308b20c8408489b30f5a1ef43e2836b12fa079c0f486fb084e02ac22449b382120c8416a82d10ce21af413588b909be136415d86750f5a1ef43e289b30b1200041b58545118212ec11f8ac093671ef43e2858913651c8e19087231807209c3d3472388b20c84084814718061c8c5f28307069e1ee428389f08e470c8452a87230e3a0b3c33b82bb057a1114223801d0df51c8e0d78b3306a60a243d8471d8e3a111c3378c230d7a1c9c13587168e3b02ac07f87230e4e) (ReplayFast.packedGroup 6 0x3ec5c94a2188c2117c07e89c2942b1aec36082651531283e2cd8a149357176440e49a98bb2239a3d9cb0115c21eca130c695171d08ee34a86a505be05bc1a682610476205a4b9c3950b0615924aec3df0a89119e345846712e60e82496cb530c3d240e47c87c891b70c7c51648a586922f12451c2b91259221618e8283069921b62f8866a90770c5440248398bd62572107c20f015120562cf81f5070226123eccbbb0fb1200e0fe86f68ff30f6c51e47958f2a0dda04dc169013605923eec6d710d9042e02181f300650006000810b0f991f6e04188a716291f5651587c08317034441d410b8316042a2d4c417119d08762cf88da8317067c2d4410b8316087408586d91805042e0c587a7128e042c3dc47d3830a0d120d4c589110e2d7a0c5c7cb0fa6062c10e834f032e06a23e9c8390f8506a610e834d10061f220c5c503043a00040c581a90f81062e3d386dd08b213c42d481911442062c2788ba9102a2b9a2d4c21d069d087e62587f883530d3c1a6873f032e06a42d4418b843e062a2d4c0f7133a0b5427382631351087e34a821d0572087a085c2b9043a0b441678a29069e0d34077810b04c606a460687030e5628bc170812b17ae127c223421f94520b4416782e105be0d3439f86a501de098c0ec85a90476087a0c5c21d06921f743e988390faa0d3c1a68191032e200c3ed86dd15ce2214451827d0316208404148858d1613c4366862514422ef41eb4839843a20b240ac62507ad200e3a6873f13591dee01a8b98843b087400087cc8ecb22142fd888e8c8f1b5c61045a7880a144a10ec21d0c8e0c5c18e831f01ee1ee42d386890f8e1d943e181ad06aa2b54481811501a6023441a47658db2251c4d587a68b4f087432380f7062a22fc26a86d113561b5c3e48b971072108c40a8001063a03dc4ce87130e061e2c3bd81ad16e2240c08a84d701a6283c41a85a70b5a1d923bdc0f708461dec27380d30946283a2dcc5b904ee18d23a3c4d51339191e40a87ca843b0c5c10e43ad884a111a10ec315102a1f2c3e088a50f8606b41d687b900020c7418f835505020a2c1478bfd0f5a263410e80d10f4e29fc007806b03e62d5c12d860107ae112627b8ba8843b01ec3a387170f0e1bfc384811713d21124274821d154e000c01f44498e2e1e1c4f4811709d214445538835002a112433786730c8d0eb63e487b9062a20543e0868b075a03443e587a70dae0c1c36886cf09ee18945fd83d6875b0c5440a88030759284e49c83d6875b0c7c18e88150f961f0c36b83ad10461f121d6c3ad12fb12ec5c543ad835a00041aa811713d2023438b871110a2205c3c3876f0b8e13a42888409075a2d7a401c80311461f0240ac001102a1f324b9c6290da920e60bd817f117d205640a831d063e25f43e14815862a0c5c18e831f0f7225cc3e486dd11461f0407b88bf107213543d386d10da6205433e8625162e0f5a507cad103b729ac0ed8678902b104436985210c5a2052503c5d304f125f60d684bd0a26287439f86a712b202543488ace92e71d3439f8abb135a290c4284245853e25ca02ec4c71079006612382450032017241ec5dd0d55076e0ed82d2907320f433788389177175c35547a5898e0dc44ac474d898e2b1239fc6931849000600087cb06420d3c0cb834d01221a3c4a888c50d7a12d426382670b4a2142182cc410f590afe52685488003000428180f90d420c1415f87b906361a6c503834d069e1af439f809104ce283c10c8b80857f0c1448487b884330afc10c88ba860b00043a68321069a0d3c0488191032e2f8418282830dc61a8428187a7141e0c1c5bf80c716b217d44be4305860a1e92507ca130ef61afa459c20303c51e9637188b3128e1e9239fc73f0f9125061f78c048297052c0a48446852b03e43e48295036230f4000489786fa29420d8c7bf03621f1239fc6e30f4e30843d641b1912e0c840008503141e03e41a6834f012206c439f867112821cca507c89706420004281834f0e7e2fc244bc32101f22aac5f0829506421e840008503141e225c3de4c338f8e0e743e04a0f81f2283c1a64be181f21f22507c34f029a283a14ac32100022f843e58503052906c604886bd02e6099c0d842958d1e250c35e829506992aae1a6834f03460654555881697c329643e54a45896a2912507c19503460dac2c4873505062f8438d8709075e1eac20580d5141d05361b588ff029a25ba44bc6e3069e064444b47358afa08fc4e9429584ce31220d8c2950e6a06c2615c2cf05a207fc0fe891e9853023414188349523136c5484c0f8f4e301e18187ac97d316dc17d4b2d8572246a56bc97f184d2a1e162800e94df11e406084ac94a317c42ad4a23918a25441f1849914a1284625889cc93f723144a88ae107c628f24e6c5dd0b921db2205c7110ede102a3ecc5f10aa11ed62d287b18a5e15823d4c0f70f51037606e84508f5f1a6c54388b48f532b5c48d40dd975a0372322c4990852117a1a3c0f7068e301c16a46438702167443b8a1114cd11760718a2282a70e2c0718456825b04b40a943bf8062003a187c5830af61fb207cc3bf064203e418780d3069e042c1688a6b0ce227ec60640f9861e2e54000850310321a8407c43bf861e0c844e6434794de246a197c04d077d0c3e1a3832110322014187832f0fb21eba197c69b0c85)))) (q (q (ReplayFast.packedGroup 6 0x134a63fc6d90d6131f62ec89a28477104c1e2409185720c5c47a834f012208ea62dc59f18b531ee34584f10da131e6027821098ef1a3c4e2409b826e026a63ac6e3104531ce25484fe8fb31ba40e781bd0fb131c64af8bc098df10cc4004c3d8d1230f2636c4d515c71a342188ae298d70dd455ac7590ecd29a6534803e8df303d40c044dd872a0ffc55a846308ca00e421584dd0df106ce304856a8117022c0d94c6988221492633c6e70d69039e0a380e698cb16f455b4c638cea0b2c2b244ab89561a1a308c611050a193a630c415039e148a62fc48108dd244e209851a916310c44894895883222522c7c58f0a6222c2571c39d15c5029628f80a50a35317628d84130bde194c538867d0d99316e209866a98af14e41028c5698b313c43664c458a3614940c381cf0fb3020c3b1862b0cd1023e0d0808e8f870f443ec424580fa0912375c485188916e636f85b888ef166c23b445d89161172281c5030dd512462818490892b140c24a46ed8a061bb2377c5030ddd106e281841a883f140c20f44ff8a0613fa27ec50309f9140628185008a47148c3e1451d8a3a1f0a290c5210f85147e28f87c28a37146c3e145258a4a1f0a0e5c1cb0f85073e0e787c2837306e43e141bb83761f0a0dec1bd0f8513ae27587c2839b07343e1447b88f61f0a241c4830f85120624087c2891b12343e1441988321f0a28cc5190f85105620a87c28827104c3e144f389e61f0a28bc5170f8513d627a87c289df13bc3e144ed89da1f0a278c4f10f85104620887c28dbb1b743e141c383861f0a0e3c1c70f85145628a87c28dd31ba43e1448989121f0a371c6e30f851b6636c87c28dc31b843e141c983921f0a373c6e70f85121e24387c293c717ec4f14c578d1a0e742b84c3b83ea1f1a4fac0f708c9190e245864292eb0cac4fa42a592a212c42608bdd18250a5e1528297010516a62d48c3b12e92246346839d0209026e04d889102c9314e304857491e316744784b1585722c5248ac5971229312e34782b90656296445a88c50e7e01740584b9384da187a533c22f0105190e1c08643172607bc0fb83a3001e10c406d8452889b0e04533844d08a931262988686988b0e740804c418bde243261ec6290d9930de143831d06a5220623e8880986307bc2ac4c258dca24e239ecb69116a0804077873c98430c640ca834e983f21c417b4c0581ee22d2459c2c3045622ca006c00d044a093c60f4603846e180a601c4310d1a1a1a498c4c512613006102856e97f7137c0b9850e95c711f423749958b3e105c57145b98c5a0cf4369455d8aba16e23e3c9950f8d28be51787c68ecb1d943e349f593ea1f1a1a3c3470f8d223644687c69117222c3e349b7936e1f1a5f0cc310f8d2f4e5e987c69097212c3e3497592ea1f1a40dc81b0f8d25a64b487c69247248c3e348c7918e1f1a49dc93b0f8d2c7e58f87c6915b22b43e34b6d8aba2db2137c26f0f8d245648a87c68ae715cc3e34a8995121f1a47bc8f70f8d267e4cf87c69107220c3e3488f911e1f1a486c90d0f8d2bc657887c6927b24f43e349e393c61f1a4d3c9a70f8d27264e487c684ff09fc3e345558aaa1f1a46ac8d50f8d237e46f87c691d723ac3e3488191021f1a103c2070f8d081610287c6873b0e743e3462b8c561f1a319c6330f8d18be31787c68c47188c3e345678ace1f1a29cc5390f8d1a2634487c68d1b1a343e345958b2a1f1a2c8c5910f8d165e2cb87c68b1f163c3e345938b261f1a418c55d106118d62ae86348413157410445758aea1f1a2b7c56f0f8d15b62b687c68ae315c43e3456b8ad61f1a3fec55d0ff918a631487c68ad315a43e346398aba18e229bc5370f8d14c629887c6874715741d1463b8aba18ea2d0c55d0b410e862ae83a08b1b16343e349818562260225ac2a306c50eb625a83ac97b7100c32743eb87d610723afc3990ebe08025ebc1ab17b52f1e4d1801f0a892ef64da81ab0a252ed607981990221010e0218c368cb7197432d855286170c2c3584ba981160eca5ccc4bd12492e5e2e58b22944f215455d88c50d5613043bb8a269727122c6004b8f8616280a5c5cab9142a192a5c3c3010d612d0e0978bbe90cb1b5c35648558d2612c4351476b8d36215233dc61d0f32136426f83fd0e96130428981ab0e05064e07981930221186633d86d087572ae45a1408f897e034408b811110ca27a4490850f16fe0eac04780f3002a0f641bb87550ed61c4437984e9066218625c0c68b0d9d2dfe25f8918852b000414a416f8d2a0c5c15c88f5069e0b3c16f816f04c6024457b8c4296e717943564b71864219023fcc5d315761a9435586510d26142c3fc4b598bc617c41eb4a118d4e28443524ad58b060e5456a447595c2017439f8766870b16741c243ef80560fbc1c841018872040423a417b898a256a00bc01701561bda07fc2d3059e05ec07f4a51975e2e1c5ab831f14a12d5e55d8ac9170e21444d68b7294f3046405c8a7896a70dec1eb47af86561eba58bc6090bbf1a6c2ef427584ea16ea58ac6950cf12b9e01d81ab02292b5607b87a9152e2f1c2324acf81760bda562c6910b8a1a8a511c4170cd1190634789430d7a0d34462864114451ed635286a707c61ed41e74aab86021aba3d8c60b0f612946564834d069e06544d64a4384620bd2517c689176928b621188bf08be) (ReplayFast.packedGroup 6 0x134c4cc8850848f08dc29e85d910fe21543d98bf2848710b41b485290b120e541548561128a09ac5398589055214a41ca856104d62514216836f06d20dac1238289155207544d185c70dfa1db426b877f16f6090a554c3950ac209ac4a2880f14ee1c4c37a8a6b085616aa231c46302fa2e32123c589055214a41ca856104d62514216836f06d20dac39083510b8e16bc123880f06aa06bc55443518eee1bf43b687910efe2dec30f84d306a22ccc55e442d8a5216242a4854503d2079c11f85c70bb633540d381ad19ae1ddc37a842d19b6336466ec3951289336e257844499b31e843d387bf17921f0266bc1af03361c4c134c269069909b62228427084a207a134c26d04d1335629485890a8a1524669c23f06a903562ed85c70b120dac06a4b8197021b4a668c29d0cc5333e23d87ae994b1a6c17082190249325621284b7088906e60dc8c949537104c65248c980ee1f8a457c28d119121de0f78876812b183c1cb87610eba333c457864b012a0fec38183331535333e2e185d514fa2a543b34ccd80ee1f02661c4551986115a665c7c919931b943584cc7818211e24bac69b12e933162018650998710c424a4cc180761d22521c2c3148503ce0cc833301e502c605888b493c30ae4195869b05c227843b54cbf8342242a48cc4c5123132f6254818d09f932ee3728822985b1b746164abf8b96161455f4cb98dba13c428d4cb7890e113a65ac43108f61142637c48718dd16b62bf8a5c8b5716b42d54a55863a3052516c19b063e0d4a409c4230b0a232c1b88373102630dc18e82870c9619441358509059e0aec516481389ae28822d3c81103fe0c7440944df94aa060618f82d082ef06bc2d340f381e605dc26f81808e470dd400e8015022d1c7e5fe86b084c31a5418b82b901221a942e88260828b00240a240d780021c8c52a86ff0e3e1c946118445088e007405580d6996700040d84c73869e064433b4c0b9816037c3a94c2f831a31ca5f1c64904ce1d221d8c58900ee26ec19884d90d7a1d9c135861b0eba26bc167839b05761bdc59780390761289e56286a30bae1db2382c535185d153e219847b09d6269406088cc8a9b0ffc324895304ce289a01ec3ff0c92099c1d98aeb007a1c1438880fd17c506ce2de854f0a9a06cc3244cb18a8a293c2948620995f18a436a4cad8dba220a655c6910d261d9a62bc64b18ae1922654c76312ed31ee3748c5a98af02543a44c438dce1ac22dcc6df0b72320c2904c3588f62a723a5c74b08ad30062cb8c5690ef14d443b4add8dba31ea538c43314e110be05980f7085d0f1e1e3847d0745091620b82448313062425645378a6e16ea255c4ab095908ee2cf823a950712cc541850e94170fb43594a01941628043bb8adc84770144246823a96b719d433682e085bb0b7433882e2959f1efc14a87cc952310640544a618f92166c3e249c389962682237c47b08621a2c237444d8b3a11324bcc3e107ba0eba478c1cb0376020a45cc435001d1e4e345848318f61b3405287930a3d0c4611b83108fff1b343688793914e09f43e9478d85120a0c37f43038606036453f88a706820d0c0df89788e9710d41c1800e8e83148428f841309251b06244851e8cef121c20985248c3b1ba45ad45e1891220fa2afc13d05f10ff621580fb08c10b26298859111ba3004007402782ca009c0b34249817a2b3a0d2c1f711e1021e3c9850e80ef01dc0d280868487134c28741a589b603dc232839300ee090c16981f9034a11843378a610c1215bc2bb833106662f5c03d87970e82270c21486730642080462181d5059230d455c83e307ca272c1248748859315dc30e85a50a8e16442ca87fe834b01dc26d81a501ee090c230846505a619bc2af8a60848719dc1648460834b01dc043c32110b501de54884db101a226c36088b901fa19bc34c86970c120b3c22f81f904d60e4c2af856f07fa15dc28680770e2201ec5108a990e0a1d041ef83b5007a000c100407789b6226c34c86c10d2e203407e88b9059e09ac337845f0abe0ff4286851103f218241c9856f0aee03ec3c0807719522b940d28087076a0f7c3a586fd0de61d9c328877f0f1a134c1b5836d0bc21bdc0ea81d90485022604380890a211e4e049850c80ef01dc26d889b0d8232a433786990d2e117c1fe83990a1a1d6c3ae87770f260f8c328861c9953136c5fb408b8222022c08947878dfa1e1a653c6e910bd3296208838c994717cc40d4ca1858a307c09c8082993f0dc440f4ad3923e2b4c3894c2d8826070c2468524918318ac13f48778b3a21da31fc3950a520dac6168955055215842be88bd075e05f413588c10c7e24b264ec59f08260f1a64dc5db0b8e326a380c58906d615145af854b149e19cc296801b019a111438084b709921db2221c4cb08950356222844b084a109c06a84431937079c40f4bf38eee2fca64cc29f0ccd325e2c183950ac132560e380828ff329443fc8354992713042588a72992321c417a4c8f89da30f21dbc629127a16341db888e991b1ab432986d2916f167c45b47198e3219e2645c085185532260f4836f0a91321e1ca857b0a5217642a286a5160219bc3498b2f01f6118a5c0cb8109f904960928127103d0ace18c82b2919f0a9c467446f89e211ba642c4810a350a6e14d8666990706f40e78082990317d460c47698ed2)) (q (ReplayFast.packedGroup 6 0x3dc1a5851301661e143c184c1097a10bc0d747a38fd21f9c3564729884a308c394876c8ee723c4634476189da119a1a5cbb10a210a4620387030ee50256294860f156620441a58397012a1d843ae874f13e61924325840505211e4e5b486bd03f2314a3c5cb8f0f5916a62cf85a903ca31e23bfc4eb0a3d19361468cc48c8b104c2c987d88c831b8c3564617882232622f9c593133d172606b82d0854b172434782a514222dec1aa45c98d1e2c7419186408b63121c400455f94061eb2291c6b117f21bb2273c5f30f59099e32882670c9113760668c9a842f185c10b85b0823322c465a841102321472267c59b10f10ce619c855e816302c4260895081630cac15c8695103a2b2c05842fd81ee2b444e742ab85560bf41b1449d817a0b1a237c2b50cc9117e5b387ac83e307c43d643e58a72003a1edc7a300021fc20fac1f50f590ede1ca87e28497174c32541758a5e2ca20b9c58b12a505c63dd81730f662214125834f02e2229416a417182ea05c440642d5869a0a245708bf10e062b244e68b850ed9092e3dd81730f66092c3de82d50f922b84442831506420c7c3e686dd1106160c1ca82cd0d4e1a9432285dd10a211bc049c09317510b361ca866d0cde0b344b942d5910a174c145858b14a223e41a687f90ca20c7c0008c0884971eec57081730f661164350888504962544355878b0f9a16f42ec85d30bba1a4c3e287c90eee11bc36e8c0d076e1e841d1823a84971eec3d982d5093a117c1ed84c7099a17741ef83e50f7e1e9c4fd84cf0516194455f824b0afe1f140f288de899f1f343dd87b305aa1f2420986dd0a4a22dc0dc449d8e7e12743df86a50b7a17642e987c510ba218a22fc7bb110a2b841d281730f661ddc37e87830efe11bc60687a1099e214460981a311b21e9c3e684e708be30b43e444cf82ea05c40ca88bf099d11be1a78355063e304a22fcae10eee1d6c44287b30ba60a2c52886a5069a0d54337831f181a117c60483990afe26c216ac48d090e12820b9c7bb0f8222140b982d51926120423788c50f9a1a2c27884670f920a2c32687f90f7e16145d587c488cf104c233446f890217642e987c50f922eac2098cb9159d119e36e851a85ab221435089510d561e2c3e685bd0bb2174c2ee86930d1621743e48a730dba104c24084f10da2148c051866a82e71eec442817315961ec20b9c7bb05aa05cc3e687c10d160e84278846f0f7e000432687a10f921b743c9417386421a3c462894311b225441a781730bba126460942d58f7a119c3e287bb05aa11a645287a088cf1eec57087c10bb21624352866d0d2615141b2836906d629dc61a87be85ab04243dd816f0f722dc43e687c10f7a0b5418a831f08d2119c3e44469910a174c145858b14a20d544a98b8288cf14c434687bb127a32bc656846708d217243df88d309b90b56298853d069a0d3c1458a610f9228bc0fc82d5059e05c415e88c28c9b0a2c2e98885069a0d54570874d0e7e0c5418f86d510a21824326483d8f8a16243de45c984f217742e48acb14ed1ece56588850f6329cc260883c8f171a9c3e5478789622d9442a4775898228da1d6c3ad0f0e282239ac92908620412387c301188518fe5aa80870e2515864c287ac89bb10c449d8a871805135e1fa852089a70e544938ad901ee07f40ff84dc81eb0e543d88af509ae03d2251c5cb12a512863df846380021e82216c2ab0f5910a617e87ac881728ec0b044019962192a1bccb410f4d0d461a082f4855314a41b58371146109a62188cce848f2ad41bc423d8a5202d429485890a920e542c488bd05520e542c485290ac209ac0f38019047a173c2a2423d872a14a42c485610a8a0ebc44f85db14da118c20540f5872a2e34232842901ea214211cc019069e23e411c87c90dba08f42c482470f7e0e5429485610c12006413487cb0d5a16f42a2836515aa0d3c3d08315091224ac36742698b12176447381e7190d091e21f82950c7d08f611e873506a908f61aa834f0f820c541458019074a0e8411c868b09e208f4121c47b108108f656e87f484730c843e6414f8b8e176c3bb40b58b12322200cc019104e090c1418019034e10b4390814f150202d20d7c5ab0eed053e2c48529016606bc11c40b58a521624216836f04860a0c14486ff0e2600640d3824714d61c0c3c5836910a2171c4d181e7047a1bdc554832109d214441d385610b5602bc05a814e848f14a42c4824305120a0c381878b0032069c21689c10552158c1d382470a221ae427442439222006211cc3a70ac100662c48019050614a41344019803202241aa8a8116dd02ce059851280331624294842d06d60da412180190ac20e9c1a8836f14d619e41e687770b8e16c44d18239143a33621a8c77506a21ddc348869709a6144c286819b16f62eca1e6c4a1093614321a8c4a3093a14321a5c4d915290066216824306d6006412381ad19b1091e390834f035f06bc1e6831f064224b20d7cb33080202ce24c85108113066c0d7871280331c842168369048e0dac1a885c70e4210b41b58369048e0d442d7861504860dbc4d181e701121c3c3ba84d316660064059819b0f66143a059cb330dea1854381878b09d2143c1a58a6b148e02cc2d540898f062a04274871301120a240d7840115ca025a3d9c17f069d0d463bb86fd06a21e443bf82890c3e) (q (ReplayFast.packedGroup 6 0x104c10e84130dc60f2401385b908ce1f8c24683da804f13b401383d681bb13b427a86e301ba0f5c2fa861681bb179443240558dc60f2461e8823043e2192013c6e31271008e16282c3001e21641a481c102e21a14161802301ba015406f8109060e302c5ec8c7f07ae277c0d887cc8047015406f80230efa00ac106402380aa009c60580df060e2f641eb834900461a1433f82b70212070c3e681b1167a1bb403b83210f82253c168848501da2f4c1d08478838701540138c0b01be0c1c5ec83d7004619fc0e186d50b661aca013c34902e20702011c859069207040b8805501be0c1c6058bd907ae008c2f28b3a8047216406f805518160c1c5ec83d70d0a042401187cd02ca251c4ef8c2f0a2a11440d8402381be0154183802302d60c1c02a8061010604bc0134023860e037c02a81c318162f641eb82130d8a31fc42c81c10f920a2c341807f010208bc20f84fd0b7616f42f4816b00461fbc4a987bc81bb122406e421393061aba106c16b05da058a0e1c8a705d20bbc59241c1980e01ac06f805502c20bcc5f381b5852e07cc09440558cc219140e0817103821eec10683070712064402a8aef12050156183820d0d6616f41c481bf0386070406f868307ae04dc0b48055005206d444487c90a460a2c453821305f106d6183820d0d660e240df81b504fe0b9c30243898e3a20041eb42e78cfe1b5c3ed427f841a070c0da80df0d0a04243e681b108a211fc28087b707ae0e243be420d8cc20b9c26e820d0cfe1a0c10385950ad9083610684dd0cc208bc34182e70b7619fc103884b0c050836330822f0d060b9c2dd85e909ba06fc0e0867f0212081c463856d1792083427287cc841b229c106827e89bb1984117868305ce16ec0df81c1032219fc26e87cd114e298c31886d70bda1f2447c87ba8c63198411781bf09ba1f3445381c30cfe0b9c53186830b76070431846038c061916603806b03e62172318c6ef0bce05c60b887ca89bb1984117868305ce16ec2de83d50386070408484dd0c621cac5ac81b10c891cae31885bd0c8a20640d887f70fea1fe42f546458fd2264c3f046318bd213960d887ba89bb0f540da81c30d6e13fc330822f0d060b9c2dd81c10d0a19fc54983a116ee13744a385e50dd913762de8077118a1fea173c6610382189c31887cd05ce0fa63e487bf01f21eea173c6850586047406e412b857213943c1872b0eee04ac2d782e685bf0fa430242158bb21aa426686770322191407885290de106a60f386f6824f0dac38081a9016a13742a441238d2a0b7c17086a9042a049c09188ce81ab035438049fb991e1f324e7c1c30f4d27360428870938f115c070c0e10f4d26f63d388b901b926de5758834822720d4089499f83562bac08b487583de21d24ccc9470f4d263622f87a69313067c3d341c983921e9a4c2c7cd0ed61ee24b4c6e919060aaa0d9c365138e06ca4b3c6e70d591bc62a3854503d2079c378494d8d161a1a375caa510a101a616282f505ee088409f813901061bac14b806904b91fe62bf828b0ff1252636c86ac921b139c4864881886222024a2c6910b82263a021c13d0ef20a5c02180828f3f1a743cf493d8cda1a7c64f8548925b0c7c428492b854e316a220c57b0a5217642a2867908821aa213ec27d11e123de292852109d6124a078c0f101920442436c41110d9239e180892e91a311ec45848cf8e062732430cac3169232aa0c0c4e70ac21544532802d10c103f607e81808447088c0414715882e259a057c0af0e29089e29d82270b75109e1c18cb6819b109c06684468f5b142c32842a986e60aa23a5c74b08a10fb61f6844e86170c2c3d644cf899e1eb2155c2ab0f59230e62687ac916f328c3d6429b85361eb2181c3030f5922ae55687ac913f233c3d6400d801a1eb214bc2970f59223661d87ac910b25a43d645558aaa1eb2021c0430f59220e4db87ac84df09bc3d64879963e1eb240dc81b0f5912d625a87ac846f08dc5b54863941e1eb2085c10b0f5921765a687ac8fbb1f743d6483990721eb223bc4770f59191e32387ac902b20543d6484197be1eb241fcb9b0f59203644687ac900331543d647f197aa1eb238ec71d0f591f9e60b87ac8f632ee43d6479591ee1eb2127c24f0f591e164c687ac83bb08dc0ee4757846e22aa139c23704e51bae4c487ac85330a643d64699937a1eb231fc9490f5918d611b894c84b7096c3d6406580ca1eb2031c0630f59088e11187ac849b09343d6422984521eb2113c2270f59094612887ac8bdb17b43d645eb8bd61eb2302c2370c0901ae03587ac844b08943d642a385461eb203ac23700e908ce11b823284af095c3d6425984b21eb2038c0710f5901be03787ac80d301a43d645ff8bfe1eb2300c6010f59095612a87ac84bb09743d64313846e0c4a2f3c5e70f5917e62fc87ac8bef17dc3d645fd8bfa1eb20f9c1f30f5907b60f687ac854f0a9c3d643c98d163162129c7a907260d1a116c27d0c69080e29d8203045a078a0a4c47f0291088611087ac829310c441f8bad001d04a612987ac815b1a34375839d0b2e3004468800e810f109426c869907921aec30989ff17f618fc4f48cdb15f6021c28786ff0eae1cac00e8149015a1bdc3ca81288d2f1a5c51f44e98dd213542798ca90d7d06be48789e9088e308c39387250e2e1e1427480868167) (ReplayFast.packedGroup 6 0x16f42fa87c90b0a2a3c3288a2d10a624ea023c083114e2d0a020c0290f7e00043d0802307121f2c033804100fa04bc0238bbf0362229c3e640678f7e00043d08023060e01fc02381b10f9a229c030c2f514fe08ac0074047860e2f9403a845e80831efc00087a100460e243e58307010601940338041008e0bec09b8c4e808f0e243e587bf00021e840118307008e28ec04d8c4e808f0e243e587bf00021e840118307069214d411883d703c2148c5db86b10d66125c2248b4b01361f2436386c30b7a1f0418a80c70516203c48783530b5a141c57685748083020c04e806700ca1efc00087a100460e243e5830703621f143e6804107ae11245a5809b026e1f0418a80c714760bec48788ff03c21ef402387c90516173c2c287ad06a5011e36b85a880831efc00081b10f9a00a4041806707221f1404f8099013a01943d0866100460e243e5830700c21f2414585cf0b0a192c304804105ea0bec0368315026605742da800f03a6011a020c7bf00021e841188a3b008101b617d85bb026614ec007406187aa1b5c6408b62808f168c1ea87bf07121f2c00087a1051624bc390858506a619443de850b0a12011c4a687c112de0ff41b988130dea169c0444047887a121408f846b065d010601483890f960c1c118800f026608da014c7bf00021e8401183890f960c1c06f809b008201b4014806100560f5c2ac81b10f9a229c5df82f5025e299a020c3890f960c1c3df80010f42008c06f809b17ce011c3e680f919661f244ed8be50d5e0f5c2998041024e2d3a020c533001600243308083060a0efc2a8865f0cba0102182c53312be196c32f8040808f1efc00087a101be0e243e5830717ce0c14011809b001605ac62781bf0cc21f1445382f50c6a08bc5c083d70dae1f2439085850f7a011c1bf803303ca27ac1e043c792de11143e0842112990f0614585cf120a161432888250a961ef41fa88130b2e30cc1e04305860e1efc00087a10046037c3f381b10f9a0d44330830487131efc25e86a70d222b2c13c895907c21db41c48a81063a2b045bd848f0e050e2625e86a7159609e44ac86710d220f841a7834d0eee0b3c131808886db2b1c55d8acb15021baa1b3c83104ad0d6657b820080f706b44d883ff080a0fec5168c370e2201ec3aa87970e4610021a8c22106a10c3e01388050f910bbe2fb86b285db17b435942eb845214da174c6dd0f990b9627887cc810f12bc04342c18d1e1ba420c81cf09d2148210dc6ff10a21bdc10d82c105c90b8e219848908a10b862c380070a9627ac59742dd82d61e9a165c31510e20d6438a86bc84ff171c593427588520bd211cc3c70781087e03b8c32843b105c237420d8a72241a0e8c9db0d59061633e86810d361e4a06ec221190612d2013c0270dc603743584027804e08740e8820d092606143718419039e149206ec0dd0c8103ee315866281bb06141af85bd043a08341cf802703a2124c06e86e3104614943a086590ca613bc04180fb040e15ba106c21d03a203743718027104613ac21b84ad041a0fd432085bd018203ec34684790726087a07dc0fb0f89087e41e87bf0f8a21bc3de420d8dc6221c11c86e3043a009c0e8820d0f4e1e844118213043e1efa11cc6e3043a037401381d111ee06144118577061e1f6210fc7c516be1ef210ec0dd0dc6104c10e84eb1909087601387bf08261b8c01381d10f4208343d382130f8203dc08881910e8e1482109c0d10f7d08363718899030907f6277884283a30b5c0c2402781ba061401387cd188606a6180843313c21ee2010c6790a8e008421581a883971a6c24b82190d7e13544d2812105c22d6c17182c10a8a086c59741858dc6037401387cd039610cc3dd832103a21e844f0834f030a1ee20e8c7bb004e1f3419086e301ba208c0e5848918e629c20e5c6e31046009c3e681c38f76070665987be830b251c4c441838f7a08e43e24107830629e465a810682b712243b940dd8dc6037450941278c4e09d2052c52b0b8e151a051c0d1094d015606888fa804f219401384ed1901009e01386e30b722254646402790ca028c02a85f50bde16f401380dd014a0f5c3718a7101f71efc2be87bc814b03743b083d680ab17d42f7802701ba1b8c1eb84ed18ba119c28d851f014a32343f987ed07ea229c02a87fe814717d406e86e3187a13b41eb402781ba009c37180a307ea104420c841305b212243de8c8d114e1efc02a86cd0ca6219202ac3150dc6208c61e80dd0cfa1b2435680550b7a17dc2be87d70572160c1ca83d7092e12b409082d1059e0b741d780fb03fa086c1b68367103d047632986ac81471b8c29080a30dc61b4c31688f105b1028e37186a10c7a028c03f81270a4206440e581b902b61f843d1811d1041056e3d387a10dc630f463a87e50af614a4042831501a2044408b80f700aa1f8c30484810ac61f7c16580391855049e05186e3024e00043d081cb0a41049e43280a30dc603742fa83d710421efc08ec6b105d62692051c0dd0dc6028c3df86b11292122429085f5030a07440ad89a507ad028e37180a300021e8408e85208147229c18a86e3187a03743e782b918ea1f94294857b0a421ffc051867d0d161b2449c866717861f8c1eb85f71236125c25687a102b612343d381270fbd03763718b7280ab1b8c1e481c10fd6037402a41c1887e))))) (q (q (q (ReplayFast.packedGroup 6 0x51c0394143828e050a0a0c147028105860b087a682cf059c3d3416382c61e9a0b4c1690f4d05960b287a68633306c3d341c7838e1e9a0dbc1b70f4d019603287a680d701ac3d340df81be1e9a072c0e50f4d055e0ab87a682bf057c3d341c5838a1e9a0dfc1bf0f4d0c1e18387a685ff0bfc3d3430d861a1e9a06cc0d90f4d01c603887a6826f04dc3d3413182621e9a097c12f0f4d05660ac87a6826b04d43d3413382661e9a184c6b70dd90c1635b850286071adc27f42e78d6e18e216dc6b70c750ace35b8636852b1b543e6428f8d9a1f32143c6d10f9909fe36787cc84db1b4c3e6426389ea1f32127c6e10f9908de31787cc845f0d043e6422986861f3210bc33f0f99082e19e87cc83f713dc3e641e189f61f320eac6330f99074e19d87cc837318b43e641b18c4a1f320d7c6290f99065636587cc82fb1b7c3e641778dae1f320b5c6db0f99057634487cc82a31a2c3e6413d88fa211208cc489023104e62948bc6825b121c39a4029897e00a2093c69d04fd04962c5891c821714bc10b40ff8b0e128a06bc42519b5005600a8a6881ab1a3c35e400d85860032066c2b118f502ae153886280c7018c085409d8b32225a04dc4e7099d02660fb838480fb2cdc184406f813e0faa036c2950f7d019e01387c880c314a42e7828b11f215f42a28651032a0dc4148405f83721e9a02cc60913221f32026c4ed0f99011e36c87cc808305440aa8059024900a606881a102a9008e1e987c2800f0e243df87cb000e1ee4011882b0f4e306c01480410f921f743e6845f1965010618b82b9059e0b4441587510082098c61b8a55155d01060be87a71836000406b84af0976141c2af83530f8a0a3c38b88510e4e308c3cf402980460e243e580070f721efc41587a718360c5c15c82d1130a01043e48a0d00520a1c5fb80d7095e157c3e289010336011c2958850808f066c58588510d3a294a020c82b0c8e1e9a014c31706a60ae4168882b141a1d440208b7b0052035a020c75100020c5c1a9804710561e9c15c82cf05a229542d381fb0c9e192c406850b00821f143948447088a0074055853f0a8624f433c404783360c641a940418b7e117c3e240298a16274432785a50ca1008e00387b9100e1efc00387b905662b3c1c487cb00021f2401184af09762edc3e288f505720c5c53b878d05a21e7c3928c2280471ee448081a711ea0ae418b82830b91001e3df83890f96000401187a7097e069c426851309aa00a40d887c50f9a001c488882701aa0a241458283062a05fc3e487110dae1dbc3688619081219fc1b883c6800f0e243e580470bda18041eb84970b7a1efc000804100461e9c25f884d09aa00a40d887cd17fa1f743e481a710161f142c280cd186e017c003804d001d001e2c281d304de14a45888bc7000d017e000801100c629342a38545000e0d9415d81d50216137c16980c7035d01362f6860107ae10ec09f84ac808f0e2441f87ca80830e243e58bfd0f7e000401481b10f9a1f741c487cb17fa1efc000802903621f3445387850082020c01187a7097e069c28983f50f922c343de804705ea0bdc1148139027a003c1eb806f0c020dfc1f940478f7e008c3d381a70f92202c25f817700521f141c487cb17fa00040d887cd114e1e14020808302da033416d82b7058a003c0088c370e2e1c4437f87130e4e1cbc38686f700be011c07f88090259011e3d384bf034e202c0bb858503aa2a0c4fc404187121f2c5fe87bf000200a40d887cd0f8a008c3d3884d09aa12fc066825f00fe02041a083510f0a0adc33f82c505ce137c36a800f0f921824319801102ee2c3c40186fe80531efc01187a7097e069c28983f507121f2c29e802917fa2b3c1aa828105161f2450f8a610dae19aa014c3890f96008c2af83890f9614f43d3891105162b3c3e48a1f1125008e3df83890f9600043d080410052008c183866116ba313a011c30717ca00043d08023069201fc02388a70a45011e18382f5169608bc1eb402980521efc00087a100460e243e5830703621f34026804706820182026c24f0606003a023c7bf000206c43e68067062a0e243e587a10046011c03e80410cc22d743e28029060e02641c883d7013a01b42f2804d013501b63df800103621f3403689a70c1218943fe8a8f0f91027617882310815026e2d1804100521efc00087a100460e243e583070b7a17945f485b70b6a1f24099828b0e4216141a9800f0f7a194428581d307ea0fec05483c103ca07a40f1826d03f20814105854112f6159204cc7bf00021e8433081b10f9a1f141c487cb179e031c51d80d913d202642de85f516c21f243de828b0b0a0d4c5168a8f0ca2142c52e8609121e1a2461983e5040a15d2033c3890f961efc00087a1004606c43e6804700fa01043308b5d0f8a00a418382f514fe003c127823107ae05ac06380990bea019c026c7c9009a1c843de40998f7e00040d887cd0f8a0e243e586b50dae1f242e787210b0a1ef457f840f13c9019e03387bf07121f2c18380010f421984020802305ea00a453f800f046205ac06389e916ba0f5c12787c50b7a17d458c87c905161c843de8923145a16b2033c7bf07121f2c18380010f421984020802305ea00a40d887cd14fe003c118816b018e27a45ae83d7049e011c3e287c1087a23fc43487bd06ca103c05483f30502) (ReplayFast.packedGroup 6 0x9b417287c109aa09fc0ae839505ae0f464fa87a085ab0c540c481d308321ee4290852505720b9424487c112361e82049c3e5138a1f243e583d10f7a160c1ca878101aa1afc30486150c36135427182d50f8a14a41ed88bd01260dac3df8489069e1eec0e683eb8dd2147a16ac1090b360f9c3dd82d508ee0a9c2738bcc87cf2c6c65343e59136009c5b643db89c613844bf87030bae257451343d188b20e8c4e287c900ee08ea1e3c7130baa170c3bb43c582ba06240e543bd80020a243c687590772079c0f4891f1852045202dc3f700b50dfe131829c86830b94143431b903a172c04841e383c60d3a179c06b01ca07cc153812905e605a2187c75304c21ee2106c1af04fd078e18b87b8839706bc0be827e832f01ac06f82dc827f088417a41218872069400740f193ba023a03ec07d00ca01ac4388785001e0b140998c1e80631f2c0e081e3107a1f143de80f1024216f42fb8c8100621ee418d81ca8243009c3de81210f82136c4ec87b9041a009c0d38b310a222e940cb83f5003224445ee8281142a16545f54121804e04fc0904197804e0d241e2413f96fa009a090c3510f4220b418d820d0f7103c63e480f102421ee44d983190d6604843dc80f106921f244d98319038217b430083d70d6210cc184837f032e1e8445187c08243070407883490f9220f43de87c5060e266435983090b7a04840cb87c1027e122407089cf05c30ef44e3413f8f4226c42018321027d065e23d83408243070418386b3133222ac0908433026e29d428a89a4827f1a5c14583c713620d4c30983f9032e2b5a090c8ab061d03c61a487c9107a1ef43e281c111420f44184817917fa20fc17688ab0b7a0f5c24b843314ea122423d85150f421f04256819f01e215e4090813f153e0c8434b8b9504de003c00882e10a5a15141b4885112fe1be20bcc1790f910f4638f87b9063627c4484834f104e13543d081910d81078e1e883db004e1f240e084870f8a16144508bfd107e0bb445585bd07ae10cc46b842706ca1d4c2a2854b0a4e19d429481e518061f0419082cf123607e43d085e1001e08940f143db804e1f241ed89b30f710f6e0e080270f920f6c3dc87c1063627bc1f288a30f410f962f0845d001e0d3414080510b2e220a1edc0270f921ee44f889ef18d90f460e083d10f4206b43e283db17461ee21edc349199a0f6c1e243e187b231aa1edc1ad08fa24a454e80c706ca044407688810af614a44398cd30a890f165fe883f078a1ac21e8c1c100ee2df407089290f810c3e2f683d68607209c18740ad88fa02b418143c58bee0c221decc1105b90ee643989a30bb61c8a150c2e502a20a3a119c2e502a2090a105c151050d063e0ae827e8313085c1058082823b167c20986e910ad00960128cc8820b036c4704025804a057437281af06ae09fa012c6e5020a164c012840d023a306442f411d804a0414372811d0ec606a40418027040e15cc666411d8312063c08e41898312063e21b82328313041411984f9115904760c78188804b1b9408e802519920a842fa830d060204142c983b9077a122c57943bd820a009c119847d06050ee631183d70ad2159c21982d707721a1c05e80e7043f002c1634025820a009c10f8105054233242fa862b0c4632ec2c98027004a091416b83bd07ad09164ca835f07de09121dec08309221a3421b84f914dd0a8637283d081f70a8407d433985ae1e82119cccd004d02061ea808104660ce2012c3bd004a0f12082c6e50d620f6c37283010f72041464083e080b7176c261805b06d20f9a1f0c59505622c5c33143db87b6009c3de86e50f7e208c3e288fd070a16f45b043db8f7e1b941ed83dd861a1ac21edc34901a2216a1e8c59511e50f2625f8385861a1ad20d4c5931445041637281a90d6100c63de80310209083618386b2820b1f142198321061e01dc3e081050f7a0064346882717c20c1c09b87570722003c07288e0820b1f14190830f00ee1f0423e88d706ca0414294857b104e0f242a2410588fa04141068880820b10cc190830f043e01dc3e0868d1252300c23e810501c61d4a018c3850a620f441d288a10f92009c6208af117a600c43a98c0319990e1624b83850f7a160c1ed860f0516193c325840307ba170c55e834c87b71f240138bf916fa0c1a1c2c3850f92009c0038bab19990e161a4863d01f21efc6378309122e2662191c84103ea1ec441c83d708661f2c191826f0a62243446f88dd0f9220a4190868d0f820e7c5288077068e0dfc3d043238f9607d43d8883907ae10cc1a483230f9211dc273809b054e0e2c3828779070a18243328663060a145c25643858f960c9619080d486471a3c219860f138a0c9419186bb16ae13541c243c9860e24ba1e3c585151d04f6218847b02a20b9409e88cc878301940b34391982205a40178a0b071d0e2626a80ed11590e1609b84ac86ff1224070845086a3038444e43438b7a174c0fa8552801b303c112800d026e0bea123c24710a200e400e89b8868310c41f688b0860710c44408ae31122063c4358302867f182426a828e867b182413640a983f608b2027c04f082a0194054433b80e20972116c28f045a0a1a0e3c1c70a410cbe0dc827e862318240d78529192d0a7e20986770b3e146c0c3804d053e24cc5a94147828e0c42189c147062503ae0a380ea80e7)) (q (ReplayFast.packedGroup 6 0x49c3e541438546058a093c7c5009606f43e482b1031e105c0ca824f05ae067c09381c9190606e40e741278bb2050c20b85290562063c127861d06261ee42a2869505722c54354844107be126c51e83db0c12049a0cfc04b0562093c0cf8c8306be06e41368409009a179c2fc83d6833f012c127819f041f05441a0419f8096093c0cf826d0536104c290419f8096105c16b824f096a1354107819f0f7a0f943e0420f84c6012c20b83a30562093c0418419042a083c14d848704890a6e3e287bd04a30c443e0420f853619a4128820e842b10641278524839f073c1364143849e0ac411e82d70286105c0c787a1039e09b4143860902a21bec3e0839503161ef43df84871225073e3d0824f09aa0b943e080f7117e0f4423087bf072a19bc10a87bc837b065402587c507ee073c2e5858505ae050c3d0895b11ca2afc4d487890ce219bc00f81e70dee03240778ae9016d050e127842901ba12d417a81bd0cfe111c0a141cf849e073c151829d04c609f41a941cf847a0d4c0b14195832a012c0c481cf049e0b5402581d30f8a1f241fbcb910f710b5620c8520832b012c17281950312073c0e987c5049e0b5c3dc869511ca1f2420c811d0a4a0b5424943538bb20c5e40e87b8853f10cc4358b05028212b213ec24f05fe0fdc143867f080908f60e482ff06c5067e0dc811c8287093c21480dd05ea0be41628142831f15dc2bd815682c7072452f836282b7057411b827e820f11ec172813d020e147a0a5ca011339051612781d30969012e3e287bb0096051402380270d5a1f242de814b02b6058c51a87a082c7009c3e484890516161447c8191137e14920adc0470e3e01843d0819f03c5018602386ad0c0217b438f80608297009c3e480470d620c644cc828b11ea1ee20a2c7bb114a1e840b887cb0f7605140a582e9029b29443e4414b8f7605143e2804b14a21f24048814b0f721ef40ad843d0a520e8411987c112e62c045648c9703fe2fca0a5c489053d05160a2804a80c30f5c026840f1349012e3dd804b008e009c3e4814b00c20544172883b050d018602587c502961eec3df80270f92161414585cf00021e84023865107ea05342468061139e1492030c585151e1824145834d175e311c18a8061031d053601387c9008e1f043de8585151e182414585cf0ca200041b5823d029a100c2a2815d0cea09fc07e8a55062a1ccc1a9414b80961eec3df80010f42052c0a8848304f9052e02581630f761efc02587c5004e1f243e0842318722ebc623840d17fa1ee415c831718421e7c1a7885102961a7c454404b82e21f143dd87bf00960ba43e484630f9610542658924809712843df804b0f9505365d78c47084630e41b58701029a32542df892d069d012e02584cb124a1f241538b790d561ef42de8c5a809710543e4804b139e09843dc8c0f027e19fc3a9822f01be01ac041812f02c104fe6078229027e020a025c2a7139e01940258a90882b172c40e87b908561ef402883a70ea6037c03581f313ee2afa1d3cc0f139e08a409f82970106019420a896280430ae407b846108ca19bc33980210a8a296c1d483a700ae0a340ce809688bb1e942ec87450e6223bc56286a306e6079c349881e889316143e4440f891217842074447809a0a1a0a2c7c5091205144e387c906ca2afa150c0d1054111160d7881a88570dac522842b098e25b221ec4cd1175056e0ae89fb10f208bc0ad83d68543172c581427d808e0b94150851f04fa0a1a094c12901050b8606382dc82c7011c18c86b0828b12244e380e1139e0ba433b8c690a3e0b84608838f04c60134607814502c510ae1b5858916c2152c2a28a4f003614b4379873703d50cbe0068133001d082e114813f04160b72117c22f065d109e0be81a9078910962de80cc853f24ac028829f1939107e07b891b072a2e4c54b4417856216540ab43f78392074c17f861c82af093c1fb41298f0a088409f82f9058a05640ab877d077e04a2170c48901c20b82207c51f03760502206c0470d610036161800c8677180419d424d826e0f040b38871049a0be211ac39d0d1a165c2b8856b040e16cc15941b5801608d40da440b83a60a1a204c3630a32199a202c26d05ea0a1c2ae815c880309b413f815119790ff603882dc849715fc307824a87f3307c097808287ef06bc334841907890fce26a833c87d70714041422984520faa09fc22f027d0fae607812f05ed082e0328082839b009c3e584d509e613ac0e68609086211ec34788e30b1a0f5c2f1820b160e1eea105c6e919a1073626a802716561f2a09dc609004e1f2c34788470f821824374813b04160fac0e687a112260fb2105c6e90c56320c28f413b8f821824374848709121e841f6862b0c46320c1eb85210866106432b86550ca6082c04187c7111e23541df813b09590fb63de8583173d082e01384130f7a1f2c20c86e90f8a082c34783f306c623142ec82ab14be1ee41f6887d0f7d0fce30483150d79082e30486e903120f140dc85290106325c131820b0f810fb620987bd07da20f42c1879487db009c20987bd0f96182420c83ed062a03540c443ed8c121ba41f682ab07df177c3dc43ed874a18240dc81af0362320c1d083d7046601343e0851f072a12245ce87a087b709b4131876307da19a420983db0f790fb61ed859f0f790f961ca83d087b7) (q (ReplayFast.packedGroup 6 0x5cc1ff82670c9202cc573874881af16142e58a290d2a1a8c09a87390f7e1dd415c88550f7a035c0a7807b05a2044408a8327003626da0a7c5850a52204409c854518ae182c63541358356142c16f40d78b96161442a819501ae27ac0d5826710a1033e3e4842d02fa033c3dc8695057228a452b8acb0d4a21845808b490b7a1d743bb84450f2214a433c842f05a60b440ff8b930e261bec5eb8ae708b60e5a094c42905ed042e0ac82f8820b036c10f40f583a6297c0db81c50251033e0e98a5f02fa053c25a867f038a04fa064c3390031018e3e58015003205ac185405b862a322c0c4403d835e10b4213403b807607e45c4401580b600843e28015007a1f2a00ac05b002a057400c80210f8a05ac01287c902c6173c16b87a10342202c45780ff0f7a165c03187bf00f6044408a80cf019200fc37887070a5a1bd203dc0ed01ee22043e04063834212fc0688b7f13ba1cc408b83f518661dea02dc02100b61f2c3e28015003201ec3e481630bb20b5c3d0854d00c6176442a80f503d22afc5808ac718d503d603185d9115e215447680a5032a035c3ba87770332099c38940d791de142c0ca40a3836e0faa03dc02100b61f2c3e285d90032015c18b405b82aa0062014c1af0562109a00ac135003200843e2857b00521e843e585d918fa00f44d581e503ce07a43dc80570f9222bc3e487c50af614a42a2802100320d244088a8d1732016c0b6819914820a7400a8035074a0ea42d0882f1381016e19a8a470e2500560de81150982005202bc2b102fa074c17f814f06c619fc3ce81c505ea10041fc822b0c6900a600c816b0f8a15ec09a8529004205543d081a100521f242e7807b07fe016c07f88af0ca2054407a87c08053006401485bd02d61ab2014c01902d600a4020cb870f7100a600c87c5004204d40aa87a10af614a42a289a303ce07a451480290f7e30941b2816b00821ab4640843301ad010635685e51902041446b80c708fa1f52014c1a1097e00a406883710146010449080570216086a0aac16b07b9053e0be81d305fe08bc1b18287030e0faa09ac2d7003101ee29485850b9e06844d181e70a8a202c457807b0de20054064811680f70aa44eb401980321eea01ec5d91645006603d803d0042245c0b880210f8a01ec01e81a70f9205dc09a87a110920c0c18a820d00320a0c46d83bc826b1f240bb802100f6069c09a8bcb041904d63e48021000e10fc3e2807b007a069c00c85290af6060c1a7835500a2167c18e831f05020a243c687130e061d643cc813503ca07a411f82110a8a07e41ba85630796187a09ac019034e268c43985db0482053c1ba84b3003a055203dc07b0f75044e48f8112824f20d4569411382262b443838713007e2902089cbb5022501ee01081270f8a04d401e8007087e06b43e481630b9e0a2c03d87a0835b05dc4cc87a1035a078a093c7bb004204d401e87c5000e038409387c90516201c39087b90f7a0c1c24584570e96082c1a683151485049e09a8021000e03840bb89990d5a16f42fa85e5020a0d94105838f0012002c1eb84330f8a0b1c093883d0a89082e070848b10d62d4a09ac1710079018e25e845c807b018c01e87c90bee05dc356410591c20f5a01ec7bb0042018c09a81a7007a2ff40f1403d8f76008409a80630f8a11a42c28109000e22ac082852905da0f5c35984330b7a04e42a28365089e11fc24587c10f7a254c1ca803c820b22ac415820b125e161446581a7105630dc3dc83d704de125c0a487c1101e202c4288a4f06ca0414470821f81c6003a105c20b0f71035e01083a101ae05440fd8cc7134904d63dd88a5026905a603581f304b504d603187c504f216143d083190d6617b42de88ab0f8a03840b483d7086621ac47083650a8a049c2458391071e04d410f416981c205a41eb42798f76001c010426582ba10dc0fd839d08f105a609b804b02d201ac3a940d7892a29d201dc58506d60ffc06b8125075e00ec1cd871b0eba27cc133424586e21cc2105c5ed0415018e5e2806281ff0ffc553833f0c91018e3e587bb0042018c00387a10f9203fc0cdc1a706aa209c13284c51502123c40b40ff84c203843dc8c0f04f9018e3dd80210f8a1e8431e86ef0b9609e407f8b970f7a098403187b881ff16142e58b9701c20c6c42a80ff0f7209140cd82ea84f309e43df40898eee02241a742eb958e26b200fc5cb10aa161455888ef158a007c63581bd07f606ac0cc82df97c6194216ac9250f890a6e3e48c0f01c209f602582f30ea5018e00680e10916114434288b9027e0e0c0314245981e0ffc553864909aa1824025867f051d08360ae820c842b06bc2f9420b846e0baa025c04b0415073e09b8168837f039400741bd90aa144c56283e11561065642a88ef0a96151c260852b156a1c8a0c7c13707ad049e293852902ba1a1a025c1bf027d008609380270096093c3e287c905ae1e840c781bd061a0c041ab835f0f72083c0ca896702c61f04596802109aa09b429085b305bd008607b85cf08c2008421086730f7a15142438ada832b012c1278127037a0d5c10783010f8a0c343dc82d70f42084c0ca87c10f7e0ae419480f7084622fc3cf8a00837b012c12786b1024d067e127827d06fe08f20cac7b9165a1f020c7c127031e012a074c3c101d20b720c7c24f0615058e22487c4824f) (ReplayFast.packedGroup 6 0x2e41248c1f115a0c5404284d5184d03763e2801500aa161401e80b7018e25f41518113166e021c19d87f101ba0f5c2de8137086e12b44cf84d5171502de1518b37016e01ac0f981690676073c1eb40b7801a003c3a980b68233024c3e540b78266307c03280b68227005421f81c110b5037618c86b2816f07140b04093802a1a3c21f80550f8a1ce405b4055812601543df40cb858221c202ac015012607043dd801501961a3c02a81c9007a297c3e281190f9210b4374836305ae0c543d087a501aa250c30484d5023a14843de841906d6037452281130f71046602180cb821e0b5c3d080cb007a01540e48a5f0f96319c1268a1a819700543e2858500aa00f43dc869b065a1f2c3738385028616f418a89c50d2e1afc065873106e20dcc34d8b690e7a076408c40cb80aa1f1401e849909a20dc45508aff0a8a034c0658c5082331dac08984a50f1d044e6028a29116a1dac2ef80ef0255015602a80930f7d015608c8127022604b43e484cb002a0154212898680ab132c3e287a100aa1ef2096c4cb05a9044e08787c50226049c3d080d108960dcc2c28119025e1f2c48783a503261f0424086e7007a2cdc3e28c67025a286c09c877e8227043c09781270f42046401e87cb166e1f142c280d1002a046463385bd15fe0dcc37383a50126070401e8193022604e425a8315026a165c12941398322320c08b825f136d04d60688015099212dc08c83150d2e1ddc3c18a090ed6309c4e687b8825f043c09387a101a204643e287bd16c204b62de87cb167e319a093c2d70233005404981c2822700f400a87c50a52183c4088c5681bb21c41554093812600543e280dd15be00c206ec0dd0f7600f43e5810d966e310a06ec0930087010c3e24093821a024c3e4848900a232741c1803d054e167c3e2810f01ba08ec1c983650f76044c441800f01b60dec04887b910f221ac1eb41138a5215ec43981e517da0842049c10d0f92043c0898119024e005434787c10642024a093cb710029046600a811909aa2be208cc43109120464466411381ba1eea086c2d901bb0b5c3e486e9002a043c34780dd090e04744b2891281bb043c3e487a1002a1ef408683a101ba1f0407b839507da119435c87a881bb0054374803d08f609a43dc8429058221c406e8b390cfe09d2086c6e9007a0a9c00a8595021a1f041cf8c05068e1ee418a842912d20374460410f8f92009c3e5410d8b2a11ec46886e90822311205bc0b30c0e0052059c01503821f243dd87cb00f300f434c406f8106088417c406384ee0b6a01fc4b1098222bc1ff80f317dd00f601e803e80872b7c00a404196d20cb41ac403f807e1f2c00a80310f76010437380430f7e2e1c3dc83a505ae1e841348c050f81010e37383a50086005431e81630f8a173c1b58aff0e021514063830d039219b416e816500de148426a818d0d7e0a744bb40418086005431e816307fe1f142e786490c1a099c4578ab700ee0b5c3d080f30e361c4c37f83af07660da41b789bb1532214453585110a1a0f3424f810f021a19e405b8a4a807f005401887bd00f2010c01f87bf0f761f2c38787b90d360ae419582d70f42246c4e287c118661a34096403f802a00c43dd87bd0f9601e4021863d02c61f142e788590f4202cc08981e703d201043e080f705fa255449f839915d62d1401f40418dce00541ce80630081044e0598043002a1f143de863d02c6173c47682ad0a96151c1b285270a5a044c3e0891b132e03dc198875f12a9044e2cb8481073a300448a83c30872012400740b3808600543e2863d02c6173c3078529134604e4408864b0c9215140f3828d07b2101c54681270ee20ccc52340798f7a005403b8031008618f40b187c500f21efc3e08095015901e600a80430c7a058c3e285cf016622bc043807903ce07a442c87a101e60eac08940798f8a010c2e7863d02c6005404388af016623b44f589f9149201e458940f59432250a05ac0d1034212fc5d040a5873a018e195876b116a06141c44043802a1f1402187c9004e21fc3e54043802a1f1443f87c5002a00c43dd87c90f9600942bd806301ea1e840d08afd0a521b9409789a3014a010c2de85db016a2aac3dc832b05723292097c01500ee1f1401887bb0f921f2c012806301ea1e840d08afd0a521b940f381e9025e1ac418087b90d3622d415c80ef0e3104be0d084bf01a21c2a021c7c5002a00c43dd87cb004a15ec4d180a500860ee42ed8ab481eb0054084803110b5033e584801480c71f1403185d90193231400a40b38976176c12240638f9200543e580310f760c346644043856200543e280250af6009c37289a313a602942de85db0f7a0f242cf866b0cc60fd4304850d14fa1bea01ec01510fe1f12010c3511191007e1b182f7025e1d8a00cc4a902c9005603180210166032400a801906921f1401e87c90342131448582a1003d00f600c817d00c6008405984c501921f1401e87bd10f620cc3dc84d503a60a1c136815104a100f600c817d002a0a8c01080c90166068403184c50b3e00f449b85130f720fd40e984290f0a227c33488330bf2179c0dc84d507ae0a1c10480430f3902ce3e280210032005403180c9019e0a8c1a480b30f72249400681d314be12f43df80f501ae09240df40d785ba0594035832e816716142e58695057228a4351813501ae)))) (q (q (ReplayFast.packedGroup 6 0x78e461800283b31c1400141d790ee000a0e7cc49000507362c78002838722dc00141c198de000a0dfc2c9000506f66388002835b113400141a9800a29820d2c1a50005067e6188002832b190c001418f93c6000a0c6cc410005061e2c88002830b212c00141838f8e000a0bdc531000505ce46a800282db1d9400141699512000a047c005011d058e46f800282c32e9c001415991d6000a0abc88b0005026604c800282a700143da40ab8156000a0a7c8390005051623b800282772054001413997fe000a09ac153000504be6278002825b234c001412b9776000a093ca8b000504764118002823300141e7411793b6000a08ac005143d044e4e4800282231584001410b9296000a082c8dd000503ee002884e81eb178c00140f38bd6000a077c5e9000503762ab8002819f07bc00140c983ee000a05fc599000502ee0028376816f17c400140af8bfe000a056c5fb0005029e1c38002812f0e2c00140958aa2000a049c553000502262ad8002810f14d400140858a66000a03dc4e7000501e61be800280770e0400140378b3a000a00dc7cb00361e8416b817100f200dc001815d0f7614c42c888dd111a230c1878038806f05c401d815d00061e5401b87c880f3000c58d888c8077000c46f848b03e204145d3401b80361f2a01cc04d086612aa00dc01b0f7609840b887b9000614c42c888dd06462234137800f02ba3074461401b803600e401d80790006093c0ae85310b2223741a1881d0f72074c3a9820f050e1a1c3e084d50842266a03cc003098a32fc3de838102f6221201dc0030a6216441a188c48073006c01c803b007a015647480438f7200fe0e9819e807b093c08481070392297c1278145096a1f043dc8315165900ee001815d0a6200ec474859111ba1ee40e982ff0ea60bdc34382f5026e22e411881ef178100ee00180370702221201cc0391642072401d800314be1f044468c05118609343dc403b807632d4134837904de1ee201dc00318de230c2c7403980ee00e42e989870f8200543de858b007d00e601887c10d1a00de00187bd111a22142c583ff036500c600a87c08037000c3e48591003600c40d7817d078a0ad4053893102ad00c600187c9002e14c42c880230d1e2c2437486a7099a12e44628ae10b7a2f4407d84d51906147c23d813b194d006e00187c90a621644011801b02ba06bc0be83c50ad60ad405381a9051e0e7c2f181fb07ad006e00187c90a621644011801b0dd20724018813b07cd00c6001847b039a147a00dc0030a62164403b80b10f821ee4218868d000623743a98686802f1e5400140159756000a002c53d0007001400a803100062c2402a4005800a1eea009c22503da0952002c2d700761efc3dd87a100aa005401e8013166e03cc002801719921f2430785df0f72319441f40178f8a15ec00a805500ee01e404a87c8800b005402a80770f82000c0d08afd007a2cdc01280ad02c61f243de83ff101624bc3248ab90c1a0012009c7cb0006033c02a40038006015401e801500260c6435882ef0611004e00d80150006004c3e285d70b8a005c3478055006e0c845518b1d011100de00187ba802f005c00dc0030192004a00bc00300261f142de85cb0f92000c009801500aa0c1401e881b0c120c943dd4013802a00c43f4400595d6021a001c03b0f7e005c00a87c5067201540018013007a006c002832d13fa17342df8b65177a214200bc017000b000c19c8013007a0d2400d80150f8a161402a803d13fa0cb462b860d0c1e01dc3b584d509b200144e58cc1010d006e3dc800d06f202da00bc003002a1f1402a80130d4200f401d85bd07c616fc41f87691546005419587b8802700f434c87c8800b1f0457187bc800702ec3e583390006004c002808480272c043e2400580aa130425887c50a52005403b868f00761bf43b387770eb21d74002801b0cf20aec15e86f700260dbc01c801710e5004e3e2857b002a015403b803b072e1c8c631887300260452001c3490672010c00a80550f8a1a3c01e80850962130405f80030b1203242de85c517a2141c01b80c7022201ec3de40378f721f2452f887901260ff40c78164803710bc0578110800b015400a81ab0a0e03d2001c04300aa021425884c1002a1f1403b868f007603242e28bd10ece141428387590eba0e6c0018723124e0ec2001c76d0e9e1d0c39d8767002a1a3c3e28bd1000a000c33a85490026005e00d8116800700540018331182a0352001c003002a01543e280f3007a2d1c1008293006e0b4c04b8017022d001600a80550f8a1a3c01d803d01ba07ac00281d70f35037600a87c50a920afc33a852d01de26bc100833105a102fe00a805501e61a3c01d82b90bbe22d405f85af0b5603bc3c7842f0e5902fe00a80550bbe2da43b5826b0cf502ee01d87be816716f412e409394be06dc0e2829910e2020c110810b04b1021e02a83ff0f8a0ecc092839b06d229ea042c951002900ee21f80930166005421f81c10f76044c00a8055007612fc0d080d1142e24844058bfb00aa00543e28585010e2ae435e843f038200f452483310e92279a01dc085002a1f1402a89fd022601dc2ef8b690f821824307803a810b00f408c8b37022600543e280550b0a10fc0e087b900ee03cc3e0800d016e031c4be80dd03ca07cc433800f0ea602543de80bf0176) (ReplayFast.packedGroup 6 0x31e40248ca1001d010602c82a303ea012c000803705fe00943418041026e015202cc0330f7d015617d8c1f106231e2025c1f5006e02bc02c4041810a0f5a00ec1d70076007201cc015199900ce0eb803b06f200760d68455019222e200dcc0f0095000600e80010066017c023806f02ba009c0bd805d003601041a288210fa6098c147823707ae07f4290851f087610740d283bb001e033c0ab401b808e01740c381f70036009c3e487bf00de05ec01c81390b7a011c3dd80550f7a045c478858b009a135c4d8403980720e940238999004e1f240fb801b0f7e05743dd87c10516108c1a68355062a0c740d1828709aa288202fc01d000200cc02f406f815a1ab202fc047030e05b402083570d610106023815d050e056c02683d680733004045403380360074000802707d20b5c00e800103ee1e84019801b005a084c01387c9030e1b9c0b6817b027216f40c9870f0f7a1ee42c5864d0656086402040338f421c3c3dc8c05012900b637383dc805301ec01c400180521f2c000801d005a1eec0b88033029900b600d87bf05ae1e8410989c2805300043e5801b14b21efa006c00d181e035c0cb80d9001d005e3748413085a01ec3354001803a0004014802d002e017a019c1af05d2070a00bc01b0f7e1eec0b887cb0f7a005c3e4858b04c21ee4137874d0e7e2ebc55d87670eee1e44310806f00661f0407e89ad17b62142019c7090eba07d4084815d08b2120c172839b12d6003c008806b01be011401983650f5501be60781f5056e19c4114813f0d4a0a5c03280b280bf006c01687bf00ab118c3dd402d85ae007401484170f92000401680550f9500b600e803f049e017402f801b14be12d40168217031203cc03281b501d100a6014801b00da1eea014c2d70052061c0bd87a10f720cac12989750d1a1f02014c2d7003a000401482ff03921f2c3d0822b030e187418a887104a60b043e0402985fe01bc0164001803a020c0148000811705740bd82e5073a048462f400180361efc0bd87bb02e21f2c00087a102de1ee41d381a50ea500a600e808300ba017c01487cb007e1f2402785d3062d013e12782a30286013c0c440838106006c3df88190f75020e00e80830f721f2c1a4818705ae1a3c00d87bf074a1e840458095814a1f02041c0bd003a0bfc04180bb0392061c3e580dd012a1f040c3868f06920e9419c808b884603dc4ce825312aa138c198839901161d6c06981db05f90376347861d0dd20b2a05ec01d010603343e48b210f9502ee00d87f716360334115408383e201be0f182ff00dd007600d801d0209009606e809306ca16f425e8957131d0076012801d00361efc0b583dd01e20ce202cc0790111007601281070106007402c405d82ba07540b140598f961f0425e896f06ca079200ec7cb00b212f423a805d12b226841d28759003a02ea041c083017a01660ae87cb0f7a12f44c587b903a6072c3e485d30b160ffc32480590a1902f60bd82150f92281c3e5408383ea05743e580830f7a005c05e408382b207e40f885bd03c6263c132867112e1009600d8025020901d603a80830262059a012cccd0206009408580950d1a05ec0c387c912ea1a34081817b022e09143dc843702ae30740ec81118192003a085c18702e605ec085800f199a05ec346843912ea073c16287b8820f006c3df4105800e1eea081c7cb0036181c3df402d803607d4151802d03e501be09b824d038a06dc438806e812b05ec11a40778f7e1f2c62587b880730444016c94104b9006e00d803902f601dc0ae802d0912011c0e88107009a044c0dd829f139d00b603b802d003501de082801b00ee063c081839f0072122409a80270bc205ec0c38141022e060c0b983bf012905060c3803909120f54435800f037e08140678176820700e400d85e1091205a40bd868d0862300c1a881490586051c359811709d612b42398103028106363d787b8830b041c0e84177856609c408d416983ee006a0b1c2070309044e2198c1d03b204b40074107809a147a082c2d70071039618686b2817b02f43e440c3812e03946614039831a006c0168047031e041c1cf80470d5a05740bd8187020a05a408b8205009a00e400780c3134902f61ff858b047d00b60ae802d02ee07dc3de83ff0b1605740bd8187020a08fc06781131172003c14581cf140a02f435681b311c2045a016c163039a00ec08b843311c2073c01681df0ea612720bbc7c9023b05dc08e423f830e05ec11f418d803601dc0c782470f42063c0c3818c831f07340e0818f01df03bc1eb42478f4230d42a788a5025603bc4b387ba831b0e7c3e08347180a0c843dc870f0f7501de0c68077019e05ec0c38105001e1f043468c03058a25d43dc418d8036055c0c3817b012606343e48163048b1ef403b858b07fe1f0434681b284832ebc1b6423f830606cc06e401988660bfc09b8019095908c617f813702cd08be17f875684572c843e44003959a000a090c121000500160028246844b32ec0014221931a000a078c00501e1027604e80028047008c00141d183a2000a10fc981000506ce0d980028437258400141818302000a106c86d0005082e43a800283eb07d400142018bfa000a0fbc80d000507ce2aa80028137026c00141f1911a000a0f7c7b1000507ae420800283d316c400141e78f16000a0f2c8850005)) (q (ReplayFast.packedGroup 6 0x1f041ca80f70f520f4454b8019862a0fca00ac00100261ef412783a104660b940a8820f0f7e084c2058315099600543dc82b90245005e00080130f7a160c1278043002e1f041ca80f7165a2a5c18a860907b5005e12782e5041e062420c81c68017000c0058018800b0b5c002800100261ef43d083950f520f4435c83ec802b0674519400b800210b403d86e90352051405581f50cc608341b283f508320ed401a8211106209ec1048257001601ca002c0030f82001400a803900461f2a00ac003002e1f0400282d70002000c08687cb0d1e004c1d087a1138a27b400a831509aa1efc23d843108e22cd406081290319005e3e08005005a1f2c00b80238002174c347824b138a27b44c38285051a05fc24c8703187d005e01687cb0d1e000430780130f7a160c1a489c513da0c540bf832b06621ee462b85bd00490016000801307421f240d480270f961a3c002801705ae1a9c26587bf08f610c465a88c5175a039c2de80b9194e259423840178dd2072400b87bf0562009c3e586e918961ee417f80cb0479005e23d8431175a147c4de84eb010e033c0de400580021f2401381a900260e8403d81450136329c1b28609000a0b5c3e5868f0f421aec26a82430f7e084c221400583520b5c52f801680070014011816b0006004c3de83dd05ae00042bf87a10342134c35687c10b7a054407f402594be1e1415181f504ba01a4035800e80471f2c16b80010006004c3de83ff0afe00143d0891909a61f040a88025000200140a880030c7a07d415180230052078c07980a88053000452f825d04aa01942ae818904fd009600087a100261ef41ff857f0ba6184418b8649115e21540e986090c160a5426a8aa70a1a066426088508047000400281510006004c3de83ff0afe18f41d08a5f004616f40f18649086e07ec304829508f20d740c480c10781008e00082a303ea297c0a8825d04aa0d6c03280710aba0a540fd81e104460f5a001c7c9044a0b5c00280030002004c3e587bd0f4200940a889350f8219c4166891a8007000c00287cb00021f240be80130f7a160c3d080570f720c5c15c8a2915962b842de85dd0eee087c3c1879107ea107c1a581ab10a20c9c0ff82ce8007000c21f8033004500963e587c90f4205f449b88330f7213542054003802600143df87c902fa10b403d81a903ea02ac0f786630126106c0dc80030141008e3e4801994be06a400bc017003100160028023004a000400987bd156e0ce42de80130f7a0ffc5bf80e4804b001401187c919960454372830d06722dfc1fa821e8033004c3e482b10031008e5fa8004803f021c0f68092800b001400080130f7a007c0128ab711ce1ee200fc2250f91001600287be803307d43e481a900510016000801306921f2c3de868f0b06006430783ff138a1e1c3ba8ab70c9e0ccc19885c10ba61d2404682d7024a00143d0401985ae1a3c49a80010f920ac40d48013002e02c43dc82ff0062030c00c8379010e033c4598023043606f405182db00ea08c404f866880330bfc0098cc301861d4c0538019038a028c20d8c9104ee19a200cc2ff003e00640b2831507ae0bc406a808501ea2892018c7c9035202c43dc82ff00620de404380cf058606f409b8b74806302c43dc835b06c20bfc0098cc3018600640b280a707ae04cc521800e802f0004158801314be01ec0a281f504ba025c12a80651062014c108401385ae004c00b87a1005a00c41098027007e1f243df8049000200b408681930e1e1ee43e081750075012600986e709020b941078c61031100fe03380398e1e000430783ee8063004c373806f038203bc4b340178f42004c01c8155002e03c43df40178f4200c4009803902aa005c5154039999a116401c803f0002183c00987a10f7e023c2ef830d0f72012c024812e8097079c009403f8f9200e400986e5024e0c343d080b50f7d00ee211814a80271f2c16b8012802b0004265868f138a27b44c3817f0b821744068818b0759004e00a803f0076004c3df80418996093c43d87a10f72062c0e9820f0f8100fe4a8803b0026132c3df403b802a004c24381e902c21a0421a81a501cd00de245803b017e060200ac2d70f96004c00a80338f7e03c43d04015806e004c00a87a1000200ec0d089190f820fd407b8837047100560098459002a1e8404787be804b2754000401380261f2a00bc0c70039004e000802500661efc00983a5002e1f242bf85d3062e00fc3478c770c1e092c51c864906620ccc1468290802f00cc0e480cd08261ba407a80b70a420f5c026804900ed004e000803703920d2400b8a5f009e0a8c0fa87c918ee183c2bf831506620cac19987b918ae16f404c801300d2003a012c2d7004a01643e58a570d2a1ee2012c04100b200943e580c9019e00dc17f800f0ea604cc0ee800105fe2d445f483f905f60bdc31a831503a608743478b6c804b1f2c00084bd009200dc17f87a1004a01e404e804b01121f240c880a30b7a15fc45789450a26143c12f898f10aa2c0c4da867101a605fc6154025806e0f5c0428024809701e404485bd07e20b845814049845e012406781108093000409b822f07aa00dc17f804b0102003c14e8049042208241398336809704dc1ea803705fe021c45982c307f20abc63c827305f5010617f804100fa000401b82a303ea18fc42e82090422) (q (ReplayFast.packedGroup 5 0x140088007001e00243e4801705d200140a28a9b0155005e002806c801f001400187c9002a000c0b8800f0f9206a40058001000a01ec0fa82a7028a046c017883101d609540af8256801f001400187c9002a000c0b8800e802b0414013400f8002002c00287c900f606a40fa82a7028a005400b800f153602ac33282e900360144246823b04160e8c478811f08da147200dc005000225041c6825707a6018a00bc00b000207d4022802b06ce084200ac003000a0412009c7bf000b005c0058013004e1f2400a80e10022006c145800b002600441aa88d90322011c002401b8016004c01381eb02f2018200bc00b002a03840088017003329443e540178016005406d80e30f92006c0d4800f00f6007a00ac0150002002c00982e30912115c09580270f9207440238a85022e178409a800f0022033c10182e71142089a00ac011002a002c00987cb0036098452887b9139e303c06b40158016004c3e482e30352006c0058013091206040fa821b0255004e00980150022069c47c8017002600440f5882b0f7100563e480170026004441383210239004e00580e1002200640098351003a00045d787bd0f82337400a4013802608843e540198f92005c0058351199a047200bc7cb0027004c12080108027002c00c80e10d42004c00d87c90336005a00dc00302e1006600887b30022066c00880130f9200643e0801b00020e542c1807b03520a9c0a281f506ca024c1d7852707ea2fac64b401b80161f2403d803701f607d404980910d06006c3e840198002002c01b83a100f60544218847f025a04044358453001e04ac0d88226802f002c0018001032a1f7c2c181a900f605140fa81ef029e007c04b809307ae003c3418497002e131449b89350d561f3c3488779023203141db8978802f002c001800103ea06a40a781ef07ae125c0ca87df05361f3c1a88695076e054a009c0030d420c1400b82a500261f2200bc00300161a3c49a8020802b0004145857f15022a941e38a5c8027000431e81a900f602ac0a281f5054e04ec053821b0cc6106c03f82da8023000c3dd400b80060b62002c4890309000e16b80150006002c3d080050f96000438787b90572093c03780130f7a18f41d08017062a016c168891b002203b43e0813d05ca05441c68479045a10e40cf800e802f000410787c1072a03dc1e883f30b010056001810f0017000400580130006001412783a10f7a1e8400a80410f7e08cc3e0839501ee1ea41e880190b01005600087a10016000c002824f0392010c47482b90286297c01e818900b6019400880e8801700043e48003000a093c00987bd0f42160c0058017002a) (ReplayFast.packedGroup 2 0x18011000a00240058047000e0a2c000834d062a1ab402385bd022e192c026833c800f000c00880050012002c02382010d5900160028006801703e400940018afe0002001c0050006002c3e580110012001c0b8801904c2273c00687b8801300140018009002a1f22004c00302e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479415 : (runProg 6 (evenMask 217) (s2479415,get4 s2479415 0) p2479415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h3 h26 h27 h30 h33 h44 h58 h59 h60 h64 h84 h90 h92 h110 h122 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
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
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have good : Claims4 f s2479415 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4158,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z940 u3 3) u20 20),Z2029,Z2799⟩,⟨(R u71 Z330 71),Z1182,Z2254,(R u121 Z2942 121)⟩,⟨Z523,Z1530,(R Z2433 u103 103),Z3327⟩,⟨(R Z728 u143 143),Z1752,Z2653,Z3750⟩⟩,⟨⟨(R Z61 u130 130),Z1051,Z2064,(R Z2832 u39 39)⟩,⟨(R u71 Z367 71),Z1217,(R u37 Z2287 37),Z3158⟩,⟨Z599,(R u27 Z1560 27),(R Z2485 u110 110),Z3417⟩,⟨Z771,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2694 u124 124),(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨Z178,Z1092,Z2122,Z2863⟩,⟨(R u65 Z424 65),(R u57 Z1254 57),Z2343,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z646 u69 69),Z1594,Z2551,Z3505⟩,⟨Z796,Z1867,Z2755,(R (R Z4026 u26 26) u90 90)⟩⟩,⟨⟨Z284,(R u7 Z1132 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2906⟩,⟨Z479,(R (R Z1470 u30 30) u157 157),Z2394,Z3300⟩,⟨Z699,(R u92 Z1651 92),(R (R Z2615 u59 59) u179 179),Z3651⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),Z2778,Z4070⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z969 u67 67) u91 91),(R Z2034 u39 39),Z2806⟩,⟨(R u7 Z338 7),Z1196,Z2262,(R u121 Z3036 121)⟩,⟨Z546,Z1540,Z2444,Z3353⟩,⟨(R u71 Z742 71),Z1756,(R u60 Z2661 60),Z3756⟩⟩,⟨⟨(R u65 Z67 65),Z1058,(R u57 Z2076 57),Z2837⟩,⟨Z386,Z1222,(R u101 Z2317 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z620 u5 5),(R u27 Z1565 27),(R u57 Z2490 57),Z3430⟩,⟨Z775,Z1822,(R u37 Z2710 37),Z3964⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1101 u30 30) u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨Z441,(R u27 Z1353 27),Z2347,Z3255⟩,⟨Z653,Z1606,(R (R Z2565 u58 58) u178 178),Z3545⟩,⟨Z800,(R u37 Z1875 37),Z2762,(R (R Z4030 u26 26) u90 90)⟩⟩,⟨⟨Z289,(R u7 Z1146 7),Z2207,Z2910⟩,⟨(R Z490 u90 90),Z1474,(R Z2408 u39 39),Z3310⟩,⟨(R Z703 u110 110),Z1724,Z2637,Z3666⟩,⟨Z883,(R u101 Z1934 101),Z2784,Z4077⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1019 84),Z2051,Z2813⟩,⟨(R u7 Z342 7),(R Z1203 u20 20),(R Z2272 u124 124),(R u57 Z3110 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1547 u90 90),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3382⟩,⟨Z758,(R Z1763 u97 97),(R u84 Z2677 84),Z3820⟩⟩,⟨⟨(R u65 Z71 65),Z1067,(R u121 Z2093 121),Z2847⟩,⟨(R u1 Z398 1),(R u84 Z1226 84),Z2332,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z629,(R u27 Z1571 27),(R u121 Z2516 121),Z3449⟩,⟨Z780,(R (R Z1842 u44 44) u164 164),(R Z2722 u181 181),Z4005⟩⟩,⟨⟨(R u84 Z187 84),Z1122,(R (R Z2166 u110 110) u122 122),(R (R Z2885 u64 64) u184 184)⟩,⟨Z453,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2353,(R Z3260 u125 125)⟩,⟨(R (R Z675 u30 30) u142 142),(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2588 u122 122),Z3610⟩,⟨Z805,(R u101 Z1891 101),Z2767,Z4053⟩⟩,⟨⟨Z293,(R u71 Z1165 71),Z2218,(R u57 Z2925 57)⟩,⟨Z497,Z1487,Z2414,Z3317⟩,⟨(R u7 Z710 7),Z1729,Z2644,Z3690⟩,⟨Z897,(R u101 Z1941 101),Z2791,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1028,Z2057,Z2821⟩,⟨(R u71 Z361 71),Z1210,(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨Z573,Z1556,Z2470,Z3388⟩,⟨Z765,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2685,Z3825⟩⟩,⟨⟨Z156,Z1077,(R u121 Z2106 121),(R Z2857 u103 103)⟩,⟨(R u65 Z415 65),(R u57 (R u27 Z1248 27) 57),Z2339,Z3231⟩,⟨Z637,Z1582,(R u121 Z2529 121),Z3495⟩,⟨Z788,Z1846,(R u101 Z2742 101),(R (R Z4018 u26 26) u90 90)⟩⟩,⟨⟨Z264,Z1126,Z2170,Z2897⟩,⟨Z467,(R (R u92 (R (R Z1443 u90 90) u91 91) 92) u124 124),Z2385,Z3293⟩,⟨Z680,(R u92 Z1637 92),(R Z2592 u122 122),Z3635⟩,⟨(R u1 Z823 1),(R u37 Z1906 37),Z2771,Z4060⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1172 71),Z2222,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u27 Z505 27),(R Z1497 u125 125),Z2421,Z3322⟩,⟨(R u7 Z720 7),(R Z1737 u33 33),Z2648,Z3706⟩,⟨Z917,Z2023,Z2795,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4163,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z944 84),Z2030,Z2801⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1184,Z2256,(R u121 Z2943 121)⟩,⟨Z526,Z1534,Z2435,Z3328⟩,⟨(R u71 Z736 71),Z1753,(R u60 Z2655 60),Z3752⟩⟩,⟨⟨(R u65 Z62 65),Z1053,(R u57 Z2067 57),Z2833⟩,⟨(R u71 Z368 71),(R u84 Z1219 84),(R u37 Z2290 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z602,Z1562,Z2486,Z3424⟩,⟨Z772,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2700,Z3952⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1097 u30 30) u150 150),Z2126,Z2866⟩,⟨(R u65 Z430 65),(R u121 Z1279 121),Z2344,Z3244⟩,⟨(R Z647 u69 69),Z1595,Z2560,Z3506⟩,⟨Z797,Z1868,Z2757,(R (R Z4027 u26 26) u90 90)⟩⟩,⟨⟨Z285,(R u7 Z1135 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2907⟩,⟨Z481,(R (R Z1471 u30 30) u157 157),Z2401,Z3304⟩,⟨(R Z700 u110 110),Z1656,(R (R Z2616 u59 59) u179 179),Z3661⟩,⟨Z859,(R u37 Z1913 37),Z2780,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u84 Z1003 84),(R Z2035 u39 39),Z2807⟩,⟨(R u7 Z339 7),Z1197,Z2264,(R u121 Z3037 121)⟩,⟨Z547,Z1541,Z2450,Z3359⟩,⟨(R u71 Z745 71),Z1758,(R u60 Z2664 60),Z3757⟩⟩,⟨⟨(R u65 Z68 65),Z1060,(R u57 Z2080 57),Z2839⟩,⟨(R u1 Z389 1),Z1223,(R u101 Z2320 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z621 u5 5),(R u27 Z1566 27),(R u57 Z2493 57),Z3443⟩,⟨Z776,Z1831,(R u37 Z2712 37),Z3978⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1102 u30 30) u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨Z444,(R u27 Z1355 27),Z2348,Z3257⟩,⟨Z656,Z1614,(R (R Z2567 u58 58) u178 178),Z3548⟩,⟨Z802,(R u37 Z1876 37),Z2764,(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨Z290,(R u7 Z1148 7),Z2211,Z2911⟩,⟨(R Z491 u90 90),Z1476,Z2409,(R Z3313 u124 124)⟩,⟨(R Z704 u110 110),Z1726,Z2641,Z3668⟩,⟨(R (R Z885 u20 20) u26 26),(R u101 Z1935 101),Z2786,Z4106⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1023,Z2054,Z2815⟩,⟨(R u7 Z343 7),(R Z1204 u20 20),(R Z2273 u124 124),(R u57 Z3111 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1551 u90 90),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3384⟩,⟨Z759,Z1765,Z2679,Z3821⟩⟩,⟨⟨Z87,(R Z1072 u69 69),(R u121 Z2096 121),Z2850⟩,⟨(R u1 Z402 1),(R u84 Z1227 84),Z2333,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z631,(R u27 Z1572 27),(R u121 Z2519 121),Z3469⟩,⟨Z782,(R (R Z1843 u44 44) u164 164),(R u101 Z2729 101),Z4011⟩⟩,⟨⟨(R Z189 u67 67),Z1123,(R Z2167 u122 122),Z2888⟩,⟨Z455,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2354,(R Z3261 u125 125)⟩,⟨(R (R Z676 u30 30) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3613⟩,⟨Z811,(R u101 Z1892 101),Z2768,Z4057⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1167 71),Z2219,(R u57 Z2926 57)⟩,⟨(R u27 Z499 27),Z1490,Z2415,Z3318⟩,⟨(R u7 Z713 7),Z1732,Z2645,Z3696⟩,⟨(R u84 Z902 84),(R Z1957 u110 110),Z2792,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1032,(R Z2059 u103 103),Z2824⟩,⟨(R u71 Z362 71),Z1212,(R u37 Z2281 37),(R u57 Z3118 57)⟩,⟨(R u92 Z586 92),Z1557,(R Z2482 u110 110),Z3390⟩,⟨Z768,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u84 Z2686 84),Z3854⟩⟩,⟨⟨Z159,Z1080,(R u121 Z2109 121),(R Z2858 u103 103)⟩,⟨(R u65 Z418 65),(R u57 (R u27 Z1250 27) 57),Z2340,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z638,Z1583,(R u121 Z2532 121),Z3496⟩,⟨Z791,Z1855,(R Z2748 u125 125),(R (R Z4019 u26 26) u90 90)⟩⟩,⟨⟨Z267,Z1127,Z2181,Z2899⟩,⟨Z470,Z1447,Z2388,Z3294⟩,⟨Z681,(R u92 Z1639 92),(R Z2593 u122 122),Z3644⟩,⟨(R u1 Z827 1),(R u37 Z1907 37),Z2772,Z4061⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1174 71),Z2250,(R u121 Z2936 121)⟩,⟨(R u27 Z509 27),(R Z1498 u125 125),Z2427,Z3323⟩,⟨(R u7 Z722 7),Z1749,(R u60 Z2649 60),Z3742⟩,⟨(R u27 Z928 27),Z2025,Z2796,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z947 84),Z2031,Z2802⟩,⟨Z334,Z1186,Z2258,(R u121 Z2944 121)⟩,⟨(R (R Z540 u67 67) u91 91),Z1535,Z2437,Z3351⟩,⟨(R u71 Z739 71),Z1754,(R u60 Z2658 60),Z3753⟩⟩,⟨⟨(R u65 Z65 65),Z1054,(R u57 Z2070 57),Z2834⟩,⟨(R u71 Z369 71),(R u84 Z1220 84),(R u37 Z2291 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z605,Z1563,(R Z2487 u110 110),Z3425⟩,⟨Z773,Z1818,(R u37 Z2703 37),Z3961⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1098 u30 30) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2869⟩,⟨Z436,(R u121 Z1280 121),Z2345,Z3245⟩,⟨(R Z651 u69 69),(R Z1600 u91 91),(R (R Z2562 u58 58) u178 178),Z3522⟩,⟨Z798,Z1869,Z2758,(R (R Z4028 u26 26) u90 90)⟩⟩,⟨⟨Z287,(R u7 Z1137 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2908⟩,⟨Z484,(R (R Z1472 u30 30) u157 157),(R Z2404 u39 39),Z3305⟩,⟨(R Z701 u110 110),Z1712,(R (R Z2618 u59 59) u179 179),Z3663⟩,⟨Z864,(R u37 Z1914 37),Z2781,Z4073⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 (R u84 Z1014 84) 92),Z2049,Z2808⟩,⟨(R u7 Z340 7),Z1198,Z2267,(R u121 Z3039 121)⟩,⟨Z551,Z1542,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3372⟩,⟨(R u71 Z746 71),(R Z1760 u97 97),Z2674,Z3810⟩⟩,⟨⟨(R u65 Z69 65),Z1062,(R u57 Z2083 57),Z2841⟩,⟨(R u1 Z392 1),Z1224,(R (R Z2325 u110 110) u125 125),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R Z625 u5 5),Z1568,(R u57 Z2497 57),Z3445⟩,⟨Z777,Z1837,(R u37 Z2714 37),(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨Z185,Z1112,Z2145,(R (R Z2883 u64 64) u184 184)⟩,⟨Z447,(R u27 Z1358 27),Z2349,(R Z3258 u125 125)⟩,⟨Z665,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2573,Z3550⟩,⟨Z803,(R u37 Z1885 37),Z2765,(R (R Z4033 u26 26) u90 90)⟩⟩,⟨⟨Z291,(R u7 Z1149 7),Z2214,(R u57 Z2923 57)⟩,⟨Z493,Z1479,Z2411,(R Z3315 u124 124)⟩,⟨Z705,Z1727,Z2642,Z3670⟩,⟨(R u84 Z891 84),(R u101 Z1937 101),Z2788,Z4108⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1025,Z2055,Z2817⟩,⟨(R u7 Z344 7),(R Z1205 u20 20),(R Z2274 u124 124),(R u57 Z3112 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1553,Z2467,Z3385⟩,⟨Z761,Z1773,(R u84 Z2680 84),Z3823⟩⟩,⟨⟨Z141,(R Z1075 u69 69),(R u121 Z2100 121),(R Z2855 u103 103)⟩,⟨(R u1 Z405 1),Z1228,Z2335,(R (R Z3210 u110 110) u122 122)⟩,⟨Z632,Z1577,(R u121 Z2523 121),Z3472⟩,⟨Z785,(R (R Z1844 u44 44) u164 164),(R u101 Z2732 101),Z4012⟩⟩,⟨⟨Z247,Z1124,(R (R Z2168 u110 110) u122 122),Z2891⟩,⟨Z458,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2382,(R Z3263 u125 125)⟩,⟨(R (R Z678 u30 30) u142 142),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2590,Z3632⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),Z2769,Z4058⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1169 71),Z2220,(R u57 Z2927 57)⟩,⟨Z500,(R Z1495 u125 125),Z2418,Z3319⟩,⟨(R u7 Z714 7),(R Z1734 u33 33),Z2646,Z3701⟩,⟨(R u84 Z903 84),Z2011,Z2793,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1044 u5 5),(R Z2060 u103 103),(R Z2829 u39 39)⟩,⟨(R u71 Z363 71),(R u84 Z1213 84),(R u37 Z2284 37),(R u57 Z3123 57)⟩,⟨(R u92 Z591 92),(R u27 Z1558 27),(R Z2483 u110 110),Z3413⟩,⟨Z769,Z1799,(R u84 Z2689 84),Z3866⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1088,(R Z2112 u97 97),Z2859⟩,⟨(R u65 Z421 65),(R u57 (R u27 Z1251 27) 57),Z2341,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z641,Z1588,Z2541,Z3500⟩,⟨Z794,Z1865,Z2753,(R (R Z4022 u26 26) u90 90)⟩⟩,⟨⟨(R Z269 u5 5),Z1128,Z2188,Z2902⟩,⟨Z473,(R (R Z1468 u30 30) u157 157),Z2389,Z3298⟩,⟨Z683,Z1642,Z2594,Z3645⟩,⟨(R u65 Z843 65),(R u37 Z1908 37),Z2773,Z4063⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1175 71),Z2251,(R u121 Z2937 121)⟩,⟨(R u27 Z512 27),Z1528,(R Z2430 u103 103),Z3324⟩,⟨(R u7 Z723 7),Z1750,Z2650,Z3743⟩,⟨(R u27 Z932 27),Z2026,Z2797,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u84 Z950 84),(R Z2033 u39 39),Z2805⟩,⟨(R u7 Z336 7),Z1191,Z2260,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R (R Z544 u67 67) u91 91),Z1536,Z2439,Z3352⟩,⟨(R u71 Z740 71),Z1755,Z2659,Z3754⟩⟩,⟨⟨(R u65 Z66 65),Z1056,(R u57 Z2074 57),Z2836⟩,⟨(R u71 Z370 71),(R u84 Z1221 84),(R Z2299 u173 173),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z609,(R u27 Z1564 27),Z2488,Z3427⟩,⟨Z774,Z1819,(R u37 Z2708 37),(R (R Z3962 u26 26) u90 90)⟩⟩,⟨⟨Z182,(R (R Z1100 u30 30) u150 150),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2875⟩,⟨Z440,(R (R Z1282 u90 90) u91 91),Z2346,Z3246⟩,⟨Z652,(R Z1604 u91 91),(R (R Z2563 u58 58) u178 178),Z3524⟩,⟨Z799,Z1870,Z2760,(R (R Z4029 u26 26) u90 90)⟩⟩,⟨⟨Z288,(R u7 Z1139 7),Z2201,Z2909⟩,⟨(R Z487 u90 90),(R Z1473 u157 157),(R Z2406 u39 39),Z3306⟩,⟨(R Z702 u110 110),Z1723,Z2632,Z3665⟩,⟨Z871,(R Z1931 u166 166),Z2783,Z4075⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u92 (R u84 Z1016 84) 92),Z2050,Z2811⟩,⟨(R u7 Z341 7),Z1202,(R Z2270 u124 124),(R u57 Z3106 57)⟩,⟨Z557,Z1546,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3373⟩,⟨(R u71 Z749 71),(R Z1761 u97 97),Z2676,Z3816⟩⟩,⟨⟨(R u65 Z70 65),Z1064,(R Z2086 u33 33),Z2843⟩,⟨(R u1 Z396 1),(R u84 Z1225 84),Z2330,(R (R Z3206 u122 122) u125 125)⟩,⟨Z628,Z1569,(R u57 Z2499 57),Z3446⟩,⟨Z778,(R (R Z1839 u44 44) u164 164),(R u37 Z2716 37),Z4001⟩⟩,⟨⟨(R u84 Z186 84),Z1121,(R (R Z2164 u110 110) u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨Z451,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2351,(R Z3259 u125 125)⟩,⟨(R (R Z673 u30 30) u142 142),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2579,Z3551⟩,⟨Z804,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2766,Z4050⟩⟩,⟨⟨Z292,(R u71 Z1163 71),Z2217,(R u57 Z2924 57)⟩,⟨(R u27 Z496 27),Z1485,Z2412,(R Z3316 u124 124)⟩,⟨(R u7 Z707 7),Z1728,Z2643,Z3689⟩,⟨(R u84 Z894 84),(R u101 Z1938 101),Z2790,Z4110⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1027,Z2056,Z2819⟩,⟨(R Z360 u136 136),(R u84 Z1209 84),Z2276,(R u57 Z3116 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u27 Z1554 27),Z2469,Z3386⟩,⟨Z764,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u84 Z2683 84),Z3824⟩⟩,⟨⟨Z152,Z1076,(R u121 Z2102 121),(R Z2856 u103 103)⟩,⟨(R Z410 u137 137),Z1235,Z2336,Z3211⟩,⟨Z635,Z1581,(R u121 Z2525 121),Z3488⟩,⟨Z787,Z1845,(R u101 Z2736 101),Z4015⟩⟩,⟨⟨Z261,Z1125,(R (R Z2169 u110 110) u122 122),Z2895⟩,⟨(R Z461 u26 26),(R u92 (R u84 Z1437 84) 92),Z2383,Z3292⟩,⟨Z679,(R u92 Z1633 92),(R Z2591 u122 122),Z3633⟩,⟨(R u1 Z819 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2770,Z4059⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1171 71),Z2221,(R u57 Z2928 57)⟩,⟨(R u27 Z503 27),(R Z1496 u125 125),Z2420,Z3321⟩,⟨(R u7 Z716 7),(R Z1735 u33 33),Z2647,Z3703⟩,⟨(R u84 Z906 84),Z2022,Z2794,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1046 u5 5),(R Z2061 u103 103),(R Z2830 u39 39)⟩,⟨(R u71 Z364 71),(R u84 Z1215 84),(R u37 Z2285 37),(R u57 Z3124 57)⟩,⟨Z594,(R u27 Z1559 27),(R Z2484 u110 110),Z3415⟩,⟨Z770,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u84 Z2692 84),Z3868⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1089,Z2117,Z2862⟩,⟨(R u65 Z422 65),(R u57 Z1253 57),Z2342,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z644,Z1589,Z2547,Z3501⟩,⟨Z795,Z1866,Z2754,(R (R Z4025 u26 26) u90 90)⟩⟩,⟨⟨(R Z270 u5 5),Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2903⟩,⟨Z477,(R (R Z1469 u30 30) u157 157),Z2392,Z3299⟩,⟨Z695,(R u92 Z1644 92),Z2613,Z3649⟩,⟨(R u65 Z845 65),(R u37 Z1910 37),Z2776,Z4067⟩⟩,⟨⟨(R u71 Z321 71),Z1177,Z2253,(R u121 Z2938 121)⟩,⟨(R Z515 u3 3),Z1529,(R Z2432 u103 103),Z3325⟩,⟨(R u7 Z725 7),Z1751,(R u60 Z2652 60),Z3746⟩,⟨(R u27 Z935 27),Z2028,Z2798,Z4154⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479415 ok2479415)
