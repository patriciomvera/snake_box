import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2290328 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123155503644696) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 101553901283135817486237712) (lf 140203773485287)) (node (node (lf 927837191354318982) (lf 1597504) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 119311441764505) (lf 16577781943)) (node (node (lf 84022336846697872777953286) (lf 126458870415456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12752142506) (lf 53332622934048) (lf 3162383)) (node (lf 87971467526284) (lf 40136939708425) (lf 925801) (lf 3211615))) (node (node (node (lf 188423) (lf 123155772080156) (lf 188423) (lf 188423)) (lf 1384489) (lf 5704933395) (lf 141303419347177)) (node (node (lf 14027071633) (lf 14227767363) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 4501428942933745877018) (lf 140754468897004)) (node (lf 18143619751945) (lf 69823216672799) (lf 843875) (lf 3326241)) (node (lf 12819095707) (lf 647245) (lf 128108541313192) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 126455112319016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118005452542083208) (lf 50583239802948) (lf 1007667)) (node (node (lf 15944596496403) (lf 116561655005256) (lf 15944596496403) (lf 15944596496403)) (lf 417829) (lf 51132995575837) (lf 141304358887647)) (node (lf 6789122479188201341064) (lf 1597507) (lf 59380205125668) (lf 3326269)) (node (lf 35736342700049) (lf 1053962173398220994) (lf 8389501035) (lf 1597447))) (node (node (node (lf 385041) (lf 16912842876) (lf 385041) (lf 385041)) (lf 1062946280693907596) (lf 52232641372183) (lf 16980549845)) (node (node (lf 117108525670547) (lf 16107823216) (lf 117108525670547) (lf 117108525670547)) (lf 135802505339063) (lf 123710025195679) (lf 141304157569248)) (node (lf 14698143899) (lf 5704818693) (lf 9076870068535266394278) (lf 3260747)) (node (lf 6644097059) (lf 647239) (lf 69826572574827) (lf 16912449543)))) (node (node (node (node (lf 9518817198302440767492) (lf 139648178307096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 123709085556881) (lf 1974385)) (node (node (lf 3288473609) (lf 14227767360) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 123709622493385) (lf 8389615707)) (node (node (lf 100615582834835) (lf 131956831289446) (lf 100615582834835) (lf 100615582834835)) (lf 532509) (lf 141302345490649) (lf 3293455)) (node (lf 4228128799) (lf 3837283095438648967176) (lf 860201) (lf 3342687))) (node (node (node (lf 1237127) (lf 139648446742556) (lf 1237127) (lf 1237127)) (lf 468400752277372964) (lf 102157552558725185994768402) (lf 9445818464107210014928)) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 53332555817045) (lf 2089087)) (node (lf 17593863929864) (lf 12819292335) (lf 6913024035) (lf 3326247)) (node (lf 14966841503) (lf 876623) (lf 7449960547) (lf 10200743943))) (node (node (node (lf 110511187435657) (lf 12215222326) (lf 110511187435657) (lf 110511187435657)) (lf 163834346455083) (lf 50583239688212) (lf 549504032302579762)) (node (node (lf 46731190509587) (lf 131954818023496) (lf 46731190509587) (lf 46731190509587)) (lf 1499191) (lf 1826911) (lf 1153061708850118878)) (node (lf 7969822190145161576584) (lf 811075) (lf 61029942616103) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 7315529805) (lf 8389501005) (lf 1695751))) (node (node (node (lf 647199) (lf 13087719478) (lf 647199) (lf 647199)) (lf 3288719403) (lf 531476438915268630) (lf 974935)) (node (node (lf 116558702747794) (lf 17047347326) (lf 116558702747794) (lf 116558702747794)) (lf 135801968320663) (lf 140202699612375) (lf 3219847)) (node (lf 18143888236565) (lf 116561924366530) (lf 9076870067985174806694) (lf 3211601)) (node (lf 2751766563) (lf 1695943) (lf 69826572574767) (lf 85772107743256)))) (node (node (node (node (lf 1409359877) (lf 10469507100) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 132505178546321) (lf 62129722499121)) (node (node (lf 5436219409) (lf 16107044928) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 1008925627905638600) (lf 2072701)) (node (node (lf 100615985488019) (lf 139654083887216) (lf 100615985488019) (lf 100615985488019)) (lf 173731159212060) (lf 141302345441441) (lf 3277079)) (node (lf 4228112407) (lf 119310502125765) (lf 62129453998121) (lf 3211631))) (node (node (node (lf 13745036271621) (lf 11274838056) (lf 13745036271621) (lf 13745036271621)) (lf 101716168335525) (lf 14698602707) (lf 9445818464106941382832)) (node (node (lf 3025491222364862709779) (lf 16107044931) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 450611) (lf 51133398294557) (lf 69826438225983)) (node (lf 119307817394327) (lf 17114325151) (lf 7315677253) (lf 3178801)) (node (lf 35736342749209) (lf 1679555) (lf 15906726115) (lf 11274616839))) (node (node (node (lf 900812294115631238) (lf 13423181896) (lf 900812294115631238) (lf 900812294115631238)) (lf 128654538801323) (lf 1098997070630109332) (lf 2007219)) (node (node (lf 1677893637) (lf 14228774996) (lf 1677893637) (lf 1677893637)) (lf 34638307581975) (lf 53332690001951) (lf 1148553160883421374)) (node (lf 1270064574955225115) (lf 1859779) (lf 61029808136231) (lf 3260741)) (node (lf 123705863954589) (lf 14027432133) (lf 139104127639725) (lf 14228185172))) (node (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 9076798002144061571270) (lf 8523800631)) (node (node (lf 47830433718291) (lf 131955623329876) (lf 47830433718291) (lf 47830433718291)) (lf 9076626847213796245654) (lf 9371954918371161129118) (lf 3285391)) (node (lf 6241361941) (lf 98531217785703672605851654) (lf 7047274569) (lf 3277139)) (node (lf 2751766533) (lf 53331750395977) (lf 110620845065368920025317422) (lf 10201071640)))) (node (node (node (node (lf 4630683653) (lf 10469629980) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 8855446076609906966672) (lf 508966138500743216)) (node (node (lf 10805715081) (lf 13423370312) (lf 10805715081) (lf 10805715081)) (lf 11215908654132681310224) (lf 1794139) (lf 8389501021)) (node (lf 7895918115861830975622) (lf 69823350956087) (lf 1153045214564843680) (lf 3178785)) (node (lf 10805829783) (lf 8560226109437932765320) (lf 128108608430249) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 13892911144) (lf 22541666230281) (lf 22541666230281)) (lf 128105521225897) (lf 1744981) (lf 974931)) (node (node (lf 14161191059) (lf 17046683715) (lf 14161191059) (lf 14161191059)) (lf 3691405331) (lf 68725987057741) (lf 572024230268092478)) (node (lf 101715094446217) (lf 4362592305) (lf 7315431461) (lf 3326257)) (node (lf 35736342732825) (lf 1925327) (lf 1071986469458690218) (lf 12214255623))) (node (node (node (lf 112711552966797) (lf 14362706006) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125925) (lf 1761367) (lf 1859795)) (node (node (lf 5704491029) (lf 15034081376) (lf 5704491029) (lf 5704491029)) (lf 531454995955236886) (lf 105784551419033653416149022) (lf 141304224686305)) (node (lf 10537361555) (lf 5704851525) (lf 4353927054535982366758) (lf 3342663)) (node (lf 123705863938193) (lf 15906480269) (lf 139104127393965) (lf 15033491552))) (node (node (node (lf 1433735) (lf 131953610063926) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 9076798002144061472918) (lf 17114783975)) (node (node (lf 30238650327059) (lf 126458199326806) (lf 30238650327059) (lf 30238650327059)) (lf 12416630952) (lf 53332690051105) (lf 3178761)) (node (lf 720662262378037388) (lf 8486430125394151096454) (lf 62129454243881) (lf 3244381)) (node (lf 1368103) (lf 53331750363153) (lf 140203907735787) (lf 10201194520))))) (node (node (node (node (node (lf 286727) (lf 126454038577176) (lf 286727) (lf 286727)) (lf 56628003282983) (lf 132505178579145) (lf 140203773452463)) (node (node (lf 1187857) (lf 13422362688) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 123709622509769) (lf 16577650871)) (node (node (lf 84023517438318590189256710) (lf 131956428636256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12752142490) (lf 53332622835744) (lf 3211535)) (node (lf 1302559) (lf 57729796874311) (lf 7584161865) (lf 3244383))) (node (node (node (lf 319495) (lf 126454307012636) (lf 319495) (lf 319495)) (lf 22542605918217) (lf 6107619411) (lf 141303419347121)) (node (node (lf 14027202705) (lf 14228676692) (lf 14027202705) (lf 14027202705)) (lf 132503030849705) (lf 14967070931) (lf 17181942004)) (node (lf 17593863946260) (lf 11732417495893667069982) (lf 876643) (lf 3211559)) (node (lf 14966579355) (lf 745549) (lf 131957033337000) (lf 3244411))) (node (node (node (lf 79791760533807327459983364) (lf 131952670539816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123400) (lf 50583239802900) (lf 811091)) (node (node (lf 1677893651) (lf 117661166649416) (lf 1677893651) (lf 1677893651)) (lf 417813) (lf 105180088500219139439820828) (lf 141304358887615)) (node (lf 7969714099905612644488) (lf 565315) (lf 59380607778852) (lf 3211583)) (node (lf 53328528744465) (lf 1679437) (lf 8389533805) (lf 1105987))) (node (node (node (lf 647185) (lf 17047060606) (lf 647185) (lf 647185)) (lf 1062944631225090188) (lf 531476438915366982) (lf 2023543)) (node (node (lf 117108525703317) (lf 16912449615) (lf 117108525703317) (lf 117108525703317)) (lf 135802102669463) (lf 140202833862871) (lf 3162371)) (node (lf 14698111123) (lf 97926090784102505085681668) (lf 8781695141208057757862) (lf 3293515)) (node (lf 3615787041520735256611) (lf 778319) (lf 62129856929839) (lf 16912539772)))) (node (node (node (node (lf 1204359) (lf 92369446043676) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 132505178579089) (lf 62129856946257)) (node (node (lf 5435957257) (lf 14362001472) (lf 5435957257) (lf 5435957257)) (lf 35737416622121) (lf 123709622493337) (lf 8523833451)) (node (node (lf 118207768879251) (lf 138553901154406) (lf 118207768879251) (lf 118207768879251)) (lf 1024065) (lf 141302345490641) (lf 3326223)) (node (lf 6375612447) (lf 468414498119122952) (lf 7047028777) (lf 3178861))) (node (node (node (lf 1368199) (lf 11544100904) (lf 1368199) (lf 1368199)) (lf 468396903785332744) (lf 14430150867) (lf 9445818464107210014896)) (node (node (lf 1812111379) (lf 15033983072) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 68725987057755) (lf 69827243663455)) (node (lf 101715094462613) (lf 12819292319) (lf 15772475619) (lf 3195179)) (node (lf 1318945) (lf 876635) (lf 8255299691) (lf 10201653272))) (node (node (node (lf 110512261177481) (lf 1409088) (lf 110512261177481) (lf 110512261177481)) (lf 11745468587) (lf 134704738771141) (lf 2023669)) (node (node (lf 5704425491) (lf 138551887888456) (lf 5704425491) (lf 5704425491)) (lf 34638307680295) (lf 53332690034775) (lf 1153061708850118846)) (node (lf 7969822190145161560200) (lf 1614019) (lf 57731273252903) (lf 3178821)) (node (lf 87046200935750735069642768) (lf 6241755205) (lf 13429788193594314408012) (lf 1105999))) (node (node (node (lf 647215) (lf 109963377180726) (lf 647215) (lf 647215)) (lf 3288719399) (lf 122610110881943) (lf 974903)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 7010591510958326464662) (lf 140202699612319) (lf 3227907)) (node (lf 6241361947) (lf 1630279) (lf 1908841) (lf 3244369)) (node (lf 303139) (lf 1827023) (lf 69826438324327) (lf 92369177608216)))) (node (node (node (node (lf 2483101701) (lf 10469531676) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 132506252353681) (lf 508967238281003088)) (node (node (lf 9731940489) (lf 16912449600) (lf 9731940489) (lf 9731940489)) (lf 62126769446953) (lf 1008925627905638552) (lf 68727732019293)) (node (node (lf 118209782145171) (lf 139654889193596) (lf 118209782145171) (lf 118209782145171)) (lf 1564735) (lf 1153045214564909264) (lf 3326231)) (node (lf 6375596055) (lf 128107668906183) (lf 7047028777) (lf 3244399))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222823) (lf 14430134419) (lf 9445818463007429755056)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 417827) (lf 53332555767885) (lf 572024230805094494)) (node (lf 119307280507017) (lf 140200551833775) (lf 6644342821) (lf 3211569)) (node (lf 53328528793625) (lf 1794253) (lf 15906726059) (lf 11275395112))) (node (node (node (lf 95118293082253) (lf 1409103) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292621) (lf 9002984002601856041108) (lf 2023651)) (node (node (lf 46730922074117) (lf 14362001487) (lf 46730922074117) (lf 46730922074117)) (lf 279253416822489110) (lf 69825498701855) (lf 141304359002353)) (node (lf 1270064574955216914) (lf 1613893) (lf 4353927054535982596166) (lf 3211591)) (node (lf 123705863954585) (lf 15906513101) (lf 139104396091597) (lf 14362001415))) (node (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 8191327264458147414166) (lf 7986798679)) (node (node (lf 30238650343447) (lf 138552693194836) (lf 30238650343447) (lf 30238650343447)) (lf 9076653869361651826838) (lf 9371954918370892693662) (lf 3293443)) (node (lf 3394345040695296950284) (lf 98531217821735768159698950) (lf 7047274537) (lf 3342675)) (node (lf 303109) (lf 62128917192781) (lf 110621361578709332567638062) (lf 10201096216)))) (node (node (node (node (lf 4630814725) (lf 13892812828) (lf 4630814725) (lf 4630814725)) (lf 819750800968704134) (lf 1728595) (lf 132507192107217)) (node (node (lf 11879456905) (lf 1695811) (lf 11879456905) (lf 11879456905)) (lf 11216124826914795094032) (lf 6376104027) (lf 68727664902236)) (node (lf 1253401) (lf 69823350956079) (lf 9445746397715736690848) (lf 3211553)) (node (lf 12819112095) (lf 8560262138234951729288) (lf 132506789159081) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 116559507521576) (lf 40133852274697) (lf 40133852274697)) (lf 6789194545579406164104) (lf 51132995625029) (lf 974899)) (node (node (lf 10403111059) (lf 17047249022) (lf 10403111059) (lf 10403111059)) (lf 1499315) (lf 53332555702301) (lf 572022031244836926)) (node (lf 119307280490633) (lf 4362592289) (lf 59380608024644) (lf 3244349)) (node (lf 53328528777241) (lf 1794243) (lf 1941613) (lf 12214919222))) (node (node (node (lf 112160656195725) (lf 15033794656) (lf 112160656195725) (lf 112160656195725)) (lf 130303739125901) (lf 52232641470535) (lf 1859763)) (node (node (lf 5704425477) (lf 15435874383) (lf 5704425477) (lf 5704425477)) (lf 531458844581478422) (lf 105785658223678075989245982) (lf 141304291885296)) (node (lf 14698127515) (lf 46734143692805) (lf 131407277777095) (lf 3162443)) (node (lf 123705863905425) (lf 1062963875027648652) (lf 1080994218401956012) (lf 15435874311))) (node (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 9076798001593970114710) (lf 17114783959)) (node (node (lf 47830836371475) (lf 131955757547606) (lf 47830836371475) (lf 47830836371475)) (lf 12416630936) (lf 53332689952801) (lf 3211529)) (node (lf 87971467575444) (lf 8486466157489704943750) (lf 7047274569) (lf 3277149)) (node (lf 25841275035683) (lf 62127843385361) (lf 140203907735783) (lf 13892780056))))) (node (node (node (node (node (lf 286739) (lf 131951596797976) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 114912724066449) (lf 8855513644349823500462)) (node (node (lf 5435957261) (lf 647232) (lf 5435957261) (lf 5435957261)) (lf 16040583343) (lf 123709622509721) (lf 8523849851)) (node (node (lf 84023517546408279781031942) (lf 138553498501216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12752076954) (lf 53332488618016) (lf 3244303)) (node (lf 2214846491) (lf 44535120437257) (lf 7584161833) (lf 3277151))) (node (node (node (lf 581639) (lf 131951865233436) (lf 581639) (lf 581639)) (lf 26940786663433) (lf 5839151123) (lf 141303419314385)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 14967070875) (lf 17181941996)) (node (lf 13745371906056) (lf 11732696719620923834398) (lf 811043) (lf 3227943)) (node (lf 12819095703) (lf 876621) (lf 1925227) (lf 3277179))) (node (node (node (lf 79791760605864921497911300) (lf 138549740404776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034107016) (lf 46734747664404) (lf 811059)) (node (node (lf 46730922074131) (lf 123158724870216) (lf 46730922074131) (lf 46730922074131)) (lf 303125) (lf 105181121531399715726917660) (lf 141304358756543)) (node (lf 7969822190145161576596) (lf 581699) (lf 1892455) (lf 3277119)) (node (lf 53330676293657) (lf 5436448837) (lf 7584194637) (lf 1597575))) (node (node (node (lf 253959) (lf 12214337590) (lf 253959) (lf 253959)) (lf 1062946280693858444) (lf 531476438915366934) (lf 1040503)) (node (node (lf 85772108734610) (lf 16913129596) (lf 85772108734610) (lf 85772108734610)) (lf 135802505322663) (lf 123710025162911) (lf 3187075)) (node (lf 981871590655615122) (lf 117111747322053) (lf 9076843046387410583718) (lf 3342667)) (node (lf 1351717) (lf 909391) (lf 69826572574823) (lf 17046683655)))) (node (node (node (node (lf 1597587) (lf 11544002588) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 3288604689) (lf 15033172032) (lf 3288604689) (lf 3288604689)) (lf 62125695688745) (lf 119311307448473) (lf 8523833435)) (node (node (lf 100615985504407) (lf 139653412798566) (lf 100615985504407) (lf 100615985504407)) (lf 8389140509) (lf 123710025113761) (lf 3211543)) (node (lf 2080595991) (lf 468418346611163144) (lf 7584161865) (lf 3244397))) (node (node (node (lf 1630343) (lf 100066832859176) (lf 1630343) (lf 1630343)) (lf 468400752277372936) (lf 14698586323) (lf 8892402629997261095088)) (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 1080961229026295952) (lf 53332555816989) (lf 69827243663423)) (node (lf 119307280507029) (lf 17114325175) (lf 128658297348290) (lf 3244331)) (node (lf 18144022470681) (lf 12175328519692063703106) (lf 4501501009324950700074) (lf 10469212167))) (node (node (node (lf 110512261243017) (lf 1409091) (lf 110512261243017) (lf 110512261243017)) (lf 129204361732267) (lf 1098997070630109380) (lf 2007267)) (node (node (lf 1946361877) (lf 139651399532616) (lf 1946361877) (lf 1946361877)) (lf 34638307680279) (lf 69825498701915) (lf 1153061708849987774)) (node (lf 1269787) (lf 1630403) (lf 61029808365639) (lf 3195205)) (node (lf 87046201075363972919820304) (lf 7315497029) (lf 139104396091627) (lf 1695879))) (node (node (node (lf 9961593105864873607174) (lf 12214460470) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 119311441649815) (lf 8523800679)) (node (node (lf 17044108140563) (lf 123159530176596) (lf 17044108140563) (lf 17044108140563)) (lf 9076653869361651925158) (lf 140202699579551) (lf 3252619)) (node (lf 2214830101) (lf 56630687899719) (lf 7584161895) (lf 3342673)) (node (lf 2751766533) (lf 1958095) (lf 69826438324271) (lf 11543969816)))) (node (node (node (node (lf 4630585349) (lf 13087506460) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 8265082710607389065360) (lf 508967238281003056)) (node (node (lf 10805715085) (lf 17046683712) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 1008925627905540248) (lf 8389615725)) (node (lf 118209782210711) (lf 35738356211759) (lf 1013431976446263456) (lf 3195163)) (node (lf 6375858207) (lf 128107668906181) (lf 132506789404873) (lf 3260783))) (node (node (node (lf 40133852209157) (lf 109962437656616) (lf 40133852209157) (lf 40133852209157)) (lf 128105521160359) (lf 14698569875) (lf 1007735)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 417811) (lf 68725987057749) (lf 572024230805094462)) (node (lf 119309428007063) (lf 140200551833759) (lf 7315726373) (lf 3244337)) (node (lf 53330676293663) (lf 1925325) (lf 16040943787) (lf 1409031))) (node (node (node (lf 112710479126669) (lf 1695916) (lf 112710479126669) (lf 112710479126669)) (lf 130304007577771) (lf 1098995421161226388) (lf 2023635)) (node (node (lf 5704458261) (lf 14362992726) (lf 5704458261) (lf 5704458261)) (lf 531458844581576742) (lf 69825364451415) (lf 141304359002337)) (node (lf 87421711769747) (lf 46734412161093) (lf 4353927054535982596134) (lf 3227975)) (node (lf 88521223381137) (lf 15906480325) (lf 139104396091565) (lf 14362402902))) (node (node (node (lf 1695889) (lf 123157516910646) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 9076798002144061571222) (lf 7986798647)) (node (node (lf 47830836387863) (lf 139652204838996) (lf 47830836387863) (lf 47830836387863)) (lf 9076653868811560468630) (lf 1843297) (lf 3326211)) (node (lf 88521223397525) (lf 127008023060679) (lf 7584161895) (lf 3178845)) (node (lf 1376421) (lf 53331750395921) (lf 110621361574202983892762670) (lf 13087473688)))) (node (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 1035923583082487942) (lf 5839167571) (lf 141303419363537)) (node (node (lf 14026940553) (lf 1597519) (lf 14026940553) (lf 14026940553)) (lf 11216124835161333678096) (lf 8255152219) (lf 141304224719085)) (node (lf 18143619768341) (lf 69823350956063) (lf 1153045214162190496) (lf 3244321)) (node (lf 14966595743) (lf 8560262142083443769480) (lf 131957033582792) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 117659019165736) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123428) (lf 46734814781461) (lf 1007715)) (node (node (lf 7748434236364146507923) (lf 13422420040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 68725987057693) (lf 141304358953183)) (node (lf 119309428007061) (lf 4362477601) (lf 59380608024612) (lf 3277117)) (node (lf 53328528777233) (lf 1925315) (lf 7584194667) (lf 524295))) (node (node (node (lf 112161729937549) (lf 15436447846) (lf 112161729937549) (lf 112161729937549)) (lf 792728653582860428) (lf 52232641470487) (lf 1728691)) (node (node (lf 86321931657363) (lf 15436734566) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957927) (lf 123710025195735) (lf 141304291885280)) (node (lf 10671579283) (lf 4899512325) (lf 131407143297191) (lf 3195211)) (node (lf 1008894837821472912) (lf 1695823) (lf 1957999) (lf 15436144742))) (node (node (node (lf 1695903) (lf 139650191573046) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 123709622509781) (lf 17114783927)) (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 12416516248) (lf 53332555735073) (lf 3227913)) (node (lf 87971467575436) (lf 1646665) (lf 7047274537) (lf 3342685)) (node (lf 30239321546787) (lf 62128917192721) (lf 132507192058031) (lf 116558433779736))))) (node (node (node (node (node (lf 548899) (lf 138548666662936) (lf 548899) (lf 548899)) (lf 30239724199971) (lf 132506252353741) (lf 9372026984762365821102)) (node (node (lf 2214731785) (lf 1695808) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 119311441666201) (lf 8389615723)) (node (node (lf 87421443301523) (lf 139653010145376) (lf 87421443301523) (lf 87421443301523)) (lf 11946770586) (lf 123710025179345) (lf 3260687)) (node (lf 2214846487) (lf 468418346611163204) (lf 860233) (lf 3318163))) (node (node (node (lf 1122439) (lf 138548935098396) (lf 1122439) (lf 1122439)) (lf 26940786647049) (lf 6107586579) (lf 141303419314353)) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 122060489244826) (lf 16980541676)) (node (lf 17593863946248) (lf 11732696719070564040734) (lf 7181492323) (lf 3309863)) (node (lf 14966579351) (lf 745551) (lf 7449976939) (lf 3309947))) (node (node (node (lf 92919001391241) (lf 139649252048936) (lf 92919001391241) (lf 92919001391241)) (lf 163830319898658) (lf 414377900465750036) (lf 679987)) (node (node (lf 1946329107) (lf 126457259802696) (lf 1946329107) (lf 1946329107)) (lf 3355738132) (lf 105181121517887267174711324) (lf 140203773386943)) (node (lf 7969822186296669536392) (lf 680003) (lf 61029942616135) (lf 3326271)) (node (lf 53330676293649) (lf 6241787981) (lf 68727060930637) (lf 13422878792))) (node (node (node (lf 385055) (lf 12214362166) (lf 385055) (lf 385055)) (lf 1433647) (lf 531472590289027094) (lf 974951)) (node (node (lf 116558434312338) (lf 17046683727) (lf 116558434312338) (lf 116558434312338)) (lf 135802505322647) (lf 140202833862815) (lf 3195139)) (node (lf 1286173) (lf 112163609419970) (lf 9076870068535266164902) (lf 3178833)) (node (lf 2751766563) (lf 1712335) (lf 62129856897071) (lf 17046757502)))) (node (node (node (node (lf 13020315782) (lf 100066027552796) (lf 13020315782) (lf 13020315782)) (lf 88859811084653856798556166) (lf 123709085524113) (lf 62129856716849)) (node (node (lf 5436088337) (lf 15435874368) (lf 5436088337) (lf 5436088337)) (lf 62126769446959) (lf 123709622395033) (lf 13946306041455445885018)) (node (node (lf 118209782161559) (lf 138554572243056) (lf 118209782161559) (lf 118209782161559)) (lf 1024029) (lf 141302345490593) (lf 3227927)) (node (lf 6375596059) (lf 468418346611146760) (lf 7584161833) (lf 3309933))) (node (node (node (lf 1122313) (lf 11274813480) (lf 1122313) (lf 1122313)) (lf 468400752277356552) (lf 14295916691) (lf 9445818464107209818288)) (node (node (lf 5570224147) (lf 15436636262) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 68725718605909) (lf 69827243532351)) (node (lf 101715631349911) (lf 17114325167) (lf 7047241765) (lf 3309867)) (node (lf 53328528793629) (lf 1695949) (lf 16040960235) (lf 10470088732))) (node (node (node (lf 900803498022609030) (lf 1597612) (lf 900803498022609030) (lf 900803498022609030)) (lf 15772000427) (lf 972894631594852500) (lf 2007251)) (node (node (lf 46731190542357) (lf 14227767375) (lf 46731190542357) (lf 46731190542357)) (lf 30239992635415) (lf 69825498701911) (lf 1153061708313116862)) (node (lf 1270031589472165906) (lf 1728707) (lf 61029808365607) (lf 3227973)) (node (lf 88521357631641) (lf 7315628109) (lf 132507057873069) (lf 14227767303))) (node (node (node (lf 1187975) (lf 13893025846) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 122609976533143) (lf 8523800663)) (node (node (lf 30238247673875) (lf 126458065109076) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651925142) (lf 8265145767599913156766) (lf 3260675)) (node (lf 6241394717) (lf 98530627489893313900199942) (lf 860263) (lf 3227987)) (node (lf 335909) (lf 1712209) (lf 69826438291503) (lf 100065759117336)))) (node (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 8855378520966094717072) (lf 508967238012370992)) (node (node (lf 11879456909) (lf 13422362691) (lf 11879456909) (lf 11879456909)) (lf 62126769446929) (lf 1008925627771322520) (lf 8389615709)) (node (lf 6715326495144419672198) (lf 35738356211743) (lf 1153045214564909216) (lf 3244315)) (node (lf 3468267126628559306774) (lf 7969930299079227113608) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 11274936360) (lf 40134925950981) (lf 40134925950981)) (lf 128105521160357) (lf 8043744303020015894674) (lf 974947)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 3691405347) (lf 53332555767837) (lf 572024230804963390)) (node (lf 101715631349909) (lf 1144019320927797406) (lf 7046996005) (lf 3309873)) (node (lf 18143888220177) (lf 1794255) (lf 15772442795) (lf 1409159))) (node (node (node (lf 112711552868493) (lf 14228488276) (lf 112711552868493) (lf 112711552868493)) (lf 95119232770189) (lf 1098997070629994644) (lf 2023603)) (node (node (lf 1946329093) (lf 15033172047) (lf 1946329093) (lf 1946329093)) (lf 531458844581576726) (lf 69825364418591) (lf 141304358904033)) (node (lf 10671595675) (lf 5167980613) (lf 4353900032388126785574) (lf 3260743)) (node (lf 123705863938201) (lf 13758931085) (lf 132507057627309) (lf 15033171975))) (node (node (node (lf 1302663) (lf 126456051843126) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 9076770979996205891734) (lf 7986667575)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 53332690051153) (lf 3350935)) (node (lf 88521223397517) (lf 7896134315035445444742) (lf 62129454243913) (lf 3195229)) (node (lf 1409189) (lf 62128917192777) (lf 132507192090855) (lf 109961363914776)))) (node (node (node (node (lf 73735) (lf 117658213859356) (lf 73735) (lf 73735)) (lf 1035927981531652230) (lf 6107603027) (lf 141303419363505)) (node (node (lf 11879587985) (lf 1695939) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 8255168603) (lf 140754468897004)) (node (lf 13745439023113) (lf 69823216672815) (lf 1859683) (lf 3277089)) (node (lf 10671579287) (lf 8560262142083443753096) (lf 131957033582760) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 51132995510293) (lf 1007699)) (node (node (lf 1220629) (lf 13893173320) (lf 1220629) (lf 1220629)) (lf 1466515) (lf 68725718556749) (lf 141304358953151)) (node (lf 119309428072601) (lf 35738289045536) (lf 57181181870116) (lf 3309885)) (node (lf 53330676293661) (lf 1925339) (lf 68727060930667) (lf 1105984))) (node (node (node (lf 253969) (lf 16107536496) (lf 253969) (lf 253969)) (lf 1062946280693907620) (lf 47834326425623) (lf 1108019663920054450)) (node (node (lf 117108257235091) (lf 16107044943) (lf 117108257235091) (lf 117108257235091)) (lf 105015777091735) (lf 140202833862875) (lf 141304291786976)) (node (lf 120407194820755) (lf 5704884293) (lf 9076870068535266394310) (lf 3244363)) (node (lf 2617548835) (lf 663631) (lf 62129856929895) (lf 16107233392))) (node (node (node (lf 1695919) (lf 548928) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 119311441764553) (lf 16577781975)) (node (node (lf 47832447049751) (lf 139652339056726) (lf 47832447049751) (lf 47832447049751)) (lf 12819194011) (lf 53332622934096) (lf 3326217)) (node (lf 86321998758028) (lf 44535120453701) (lf 57731273269289) (lf 3162463)) (node (lf 56627600613411) (lf 101553310987325458780586000) (lf 140203907735727) (lf 117657945423896))))))
set_option maxRecDepth 524288 in
private def p2290328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b8606a844295bf00bc0a14325864a285650a806c8e0f1e5c3834add88c2155a56dc69b03ca16ec1324ad983ca299a56bc1e5126129363328a4c95ab0ac449d4ad393920982568c6690cd621ca49ec41112792b3e0298178959b175c317436986960da2565c029004e1ebc4ee87aa959316542fd8630958f07bc4fd4ac5805e0e72561c41d08812b064d18300957f0c3c4084a9593460c1a34ac313060114c633582b10a6224c422484430a7218fc34d4531858a10f454a84410d2a14c4324443d8c8610f429f4a358cca28d255ec0eb08c92aee1f683eb10de20e446e86cf062624ea55cc66b10ed25164a285930af621024a2c94510692ade3d985930f8d2ad606c8a52866b0ccc19a80809567103c28d4ab1821e0522557c2bb06052ab620e846695570fdc30c4aa9842a180c2b04aa781d6132423a4aa583ca24c400780bf154705640bd4aa18c96193410a85fd0ac11d6e325864d0eb52a7e325864d0bf616542b04a9d8846132c2314a9b8d0a1ada54bc053152d2a6632889db13c22a5e0ea81808dc71e7c37180088e9f1e743a746fd8f3a1bf254ac4b514e61a6c1628a20952719e42fd855e9523193c3514a8f88ee11e421884f0951b198422a844f08561252545c30b11291d963b283ac951307bc2c2822e950f16ec3534a8585620b62541c65508992a06330842b08fe114253fc3f90719261617882ef0506261222bc0d50251113e227864f08ad29f609482c7005e29ee0f2823a94f303ac0914a7786b2111253ac04d073529ce25a844294e318fc2214a6f81e603bc4994a6d83de24c2535c359149529a61fb838e94cf0b1c323844294cb03dc33b82d694c70db42ab4a6188c20e32398c2990e6201b2381c70300d9297e1b68a5d8a42154a52dc05904c5296603687670f3e1c0252bc5d9144d295610b82ec94a710742214a5187ee1412527c11305e12936335887c8ebf1d7c1d64a4b8a4214ea524c10f08ed291e27c8122948b0d642c18542948707140914a4181b212dc51d4a3f8a7e190c2224a3d86b2259a51dc359089128e618982ec946f00fc0944a358cce2432519c10f05ee0bba518c059030128be06a8444945b03541634a2b87b206023b0c77b0de30eb43788760945307e42ab4a2780b20992512c2050aad288e01f8124944318f429e4a1f849e098a4a3c1d3128d287608782f0927719d449d4a1b8042008c16c4a198ae608141144a1780da0c9c50ac7070f2e1d120cec19d013e0202509c42d08a9284626e8a0f886211c2506c2b105ad07de0fb823e941710b42264a0986321ada151c2a30101281e4138a0586162042501c6850d351d6e10b85648dcb1b943ad83ac9403192421d853a93ff043c1ba847693fb1794267863493f7148429e49f985ae0b5407e820b041224ca4fbc7a10dcd27d614b83fd0c3127ce1bd859906ed27c618184a50da127be2d78607050a0a0418049ed86ea264c32c856493d70224043833e93d3169c2d4853a93cf068c25284f093cb107423246bb8716022c1c346b984ae092c0c081d5039e020231ac6bb0c6a1ae24f1c63b0c821ada4f0c65100a6276a4efc1d71119277624789c293b7274c4df808093a7092c4e949c9849627224ecc5e50c25275e1ba847a92cb05644b249d58eba0eb24e9c329060127462cc888e9397268c4e589a092570cbc49549cf8daa2736271867b0d99272e0ac800e9393055c04049c781c62716330842b08a1270e0eb814293830aec4dfc15706560c0a37bc6f70ec926f633084509377133c35b49a186060c1c0cd89a09373192c35149b7865a0bba4dac21306520baa4d9c0e3028526c632c8450935f075c206848f0a3926b64108827105226ae36a897893530c2c40349a7861621824d2c3130605268e15f800e934309fc040499f8cce19a442083751079267615385d50c65266e1ea869e9333129c1e049978bf61b2a4cac3030ca21a8a3abc7970ead264e1ba867f08ed26462ae86d0931f003c4c6c34b069a0e6a4c5c66b13130ac416a42f38cae0bca4c3c279130b066c040498387ce0fa41ce498183ee09124bfc5d50d4125f6216845092f70e741cd83d106d125e633086a292ef19ec23a47158f421c524bac5810a7d25ce42582a7112125c624680df028d25be25b84488e571e8439548a39146003a4b6c5210ade14fa4b5c7d111a202024b4c40d0a39259e20e844492cb10bc05e49638daa22324b0c1a302c9179e2f385df12bf01b41d6870312bb1e843ae495b885611da4acc4b7037e14024abc19f0176045a4aac4cf0a01254e215847492a30684253494f8b761a824a6c42b08e1252e06f842f08a1252618588ca928f076c04049458afa231a4a1c06d008a1c043cf86f89283055c181493f80a60992385c06d0dee1c2a49ec053014924ee10282d492730d4c22249218cea248249bc32d10d524d62dd86a49267002403686e70f421c0a376c0090dda1baa498c2b1058d24be00483ad0dd61e743af492d88260aac31846f580121bdc37a492b86620202494c06d05361cc6380879f0e61249e17f8260924b07640e880809247165c10b8242877b0ef400746e98e061c1437486ed0dce1c3c00481fd0201248610285550c8a0b5248fc67701ee119a48ec20b0bce155248dc0ff09a20c5c48cc4650c8e0b5a48bc3f309761412484c5810ade242248ac58110f1) (ReplayFast.packedGroup 6 0x1c44383c70700d927de00489f70e19277e33e86d093b7108432449c9942a0c8a4d1c0f705b126661cc88be93230854143495d89b20eb44ae87808dcf1b9c00449878bca1ad23aec3490c9114c626486d084f312d434d426386b20e1a129c589044b0d642a14139896a299a04bc097157d027e04f8986812f089404b809f02721efc4438b02812f2afc44080970f7e0894129817d02b2060421c80e70f7e0894440809704a6272204bcabf044a09e418981390f7e221c348832d0656225449e80810cca1b6c04b80a3030202fc54d84c90a32223425a8ad904c512fe322853c844b0c3c40886b9097e066c11287f1061e204409c87bf110e0cb41948895010224943428095111a12d456d8afa897f1efc440830f102214c411281390f7e221c21c83290656020402984be84af264417a4225844a04e455f82bb0f7e221c0ea89da844b2afc3df88871102095c09c87bf110e220411246eb8a7a16fe32282c684af095c53089c8844b0ca41958b1882732afc432813905f6089435c4263910e1efc49e8891110a21fc3de84b514e618fc34d85bb0b7e171c1318af7049620bc15280808d731efc4408531801e268c257c159060508963df8887110210e42578279044a0204029809f097f06040be815901cd12be18987f1095e06ac06a82b10cd60b5422b893103f2088c53e882e895f1fc418980d5056219ac3df8887110a21fc44087bd14ca0b5416b893101e603bc0f28b1300b2014c49588950d0a1ad454d84c9097e12d425744bf8d36110c2dd841b04be0bfc1278998895f09d40ef84af097e13643c187810f3a1e8437587250eba00241d681ed0bd6083a09cc8650272220444387bf0d72094c50089df013e073c25a8081127a0a7c448882f0b1e14c2129c253158128063df8881139328040c0493d85520a8404046b98f7e221c35c89df03aa073c25a808104960c140bb82610b761a6c3428531060222542b585890ade196c32b882f1552223a12bc93d162e272412b8ac093932b4c0be46b985621efc4438881152a27240f286b9058d2a563df8881162d272649e89c914c3096c56049c982fa272412e4a0181ba003a49ec26500a624f235cc0bf0d722b0249ec25f144e092c12789a30102003c1e0815701ba1e56083843501791ba6024893c827304e443282790f7e221c440822501020a9454b882f082b02fc5364225833606840be8253152904e643281390f7e221c348822503ae075449586dc844b1ba443281390f7e221c500841506260894432454f89921ada112c6910db6182444a868509ea046c158866b110a21fc3de82d505ae2a6c35a869b01d613240c982750b4e153c112882f127607f42f887930f2a1e743cb86eb0e1e1e1453084d902060e8c0658af694c3294c07e80db001128063df88870d221b7420ac41512551ba637488649397103c28a46e9896a277c44684bf095e04e418982b10cd61efc443888510fe1a4416a82d7082a03ac49588950db61a1454d86b50c12132413a854f11060894417893b0b2618942d385a9140118961d685f10eba1e843c8454f891e103428a42258bba07e43df88871102089424284730a2a0de4312867f08ea19642b042258bba07e43df88871102222c1bb841d0c92147c2a7888f0b2e158a09cc9cb062619ac3df8887027206ac4ef81d703aa24ac44a86850d361ad4282860b154a224209cc9cb027220bc189811b056219ac3df8887110a21fc56b82d505ae105449588951536132428b848f090a220c445859314c208943744ad793960c4c3df8887082a24ac44a86850d362a942e18890954b223444a86850d3616ec335869115ca2b9a4e5c4b513be223409c882f06260ac433587bf110e0b5416b84151256225454d84c90a2e1464247848507de220c445859308c229841c38223087e24c220ac053152e2c4c05f8ad68273272c09c84f5162904e658d83130cd61efc443888d027206ac0ea819b0a0a24ac04083ef112a0a1434286b50d3616ec305862f112104e658d89cb0f7e221c4408aa5162601640298139112224ac44a8685160104e6189866b0562223416a81f90f7e221c572823f027201340bd841502ae18c41428080962705f417f825c93972c6c1898b13056219ac3df888711020b5458e8aa503aa272a58ec1f915ca08f258dc4b516262c564ef888d062619ac3df888711022a9458a84c903522a6c44a832f1633020458bc00f01ba2a5a58ac5170a32123c09e8a9702f606040ad82ff00b2097c1e085cf082d2c4e4ef888d06260ac433587bf110e220416a82d7154a07e411d823d005e011c026856b1106298454d892b1129298626485170a3212141f78a6111152c46341811505dd2c3e014802b0fce19f417a4b0d81022c2e15d802900560baa584c10f02852c1e15d8b05849e0c02581c2bb13b52c062e1869a95ff07bc3f54afd81aa048a57dc0d514cd2be62d785b30d96195c1804adf95be08ba57bca67088607b40f38421083e24ba57ac4d709aa257a374c66b0562286c20e8ac314a60d6c06582c5045e08a401e83810402119c07f86e900d92bce21e84408def0eb437b872095d32ba40364af189fe0dfc2314aef8cf61b42576c5dd0ad12bae03681c915d31c043cf871895cf225436e86b50bba18aa572c56b0a6111e61f583e70a3511ce239865508f12b8e33f837508f1)) (q (ReplayFast.packedGroup 6 0xcc0f8822e979708bc0ef822c979306ec0914b7996e22de45e3c5c50eed2f1606280ed02452f0e2e285bd0a721d9437a8421018a111252cc6150c3209d452c83fe978323940068814914f23444534bbf90d2174c4484bbd8baa1764470800d001d2eee33489e49773168c2af4bb783de0b1a5dac29310952ece190831f0e052ec60f786ea83d307a429e4baf8322048a5d6c039038204a25d5c1bd0a092d1e30c8b4707fa1c0a5d4cb8308862e4e5ca8b92974f08a4009822c974b00fc1154ba3895214025d0c021003e049a4b1c96311292e7e1ef83e50c2d2e761e383c508912e6e149833e8e7f0d3c1a8865e851b0a341398277045214e430a400980121cfa5ccc3df07c6140a5cbc3f3096613fa5cac443079611125c9c6f10ef613125c8cb830e021c1c3ba878509b210744b38443079613125c7c16f08852e361a3834308892e2e44a86d311212e2637387818f0213625c3c29103820cfa5c2c1b10326048a5c1c41f0936110a5c0c4cf0209128620f84a9099a12825bfc41d084227de4fb810496fb06240c586b6839b2ba40e64b7b87ca0f8c359475d868e1d725a3c6190c2a0fcc5a34b7996e2150c1af877696eb20e45ba4aed83f22bb25bbc5c50ebd2dd6006879e96d32da42004b738bca19b43594b718b7a148c29e4b6f883e12a42214b6d8c2e13ec31a4b6b8bc216f430a4b698e261db25b3c1b3024521a6443886896cb008400f812496c700fc5444b6186a60fbc1cc4b5f86360c743794b5d8a4215cc29e4b5b88021b943b34b598b5e18125abc1c5037220825aac86f001a1f425a9c0cf096e110a5a8c28304392d3e06580db125d2d361ac853e96971bd45a4c4a909661d925a3c5e10eed26ee33789ba930f19b44c34b458de61d541b84b438b162d061ac8a3e967f17543524b3d899a134c4af4b3b8072070c0944591807e16441174b3990aa217c2e98b2e966f10842214b3580da1e642f84b3387e6257a598c36b08e52cbe006879c965b19642384b2b801a1e8a593c201164d2ca626486cc964f07f44f74b258b7614f2591c6790c02157a590c589107d2c7e029825c963b1c2c3c44b1b8c0214ac2dc4b1986821dfc49949b18c9a26c258bc51d0d8a1452586c2a5053e2c3258ac0df0212041c0a089b5008e0202589c2bb05d60bbc580c68104392bde15f8b05001912be15f84ae95cf11cc23a867f06f12b9615f83ba95b70acc15a86ec95b30f5422a4a6f85760cb41804a618a4619224f9c6570605275626684cf0eca1bc438286f5117714943244107857e10bc083815d017922de328865d08a922ce0f7880a915f0afc18345638ac6194c2b3416382c60eea455c8d1049e229e00687ae9147194432e889f8696115244ec24b0f0e020244cc6ed0b921d7a440c887049e21a600687c0909f19dc530400f8fbe003a419c7d9109d20563f188328feb1eac3fa47d18f7620523e0c7bf0f811ebe3e888a28f4f1f543d347a58fba1e923d1c7af0f451e863f387a08f3f1ecc3cf479d8f6e1e723cbc7c70f2d1f161f489f287831f341e0477f8f961dfa3a4c01d0e910d36016834c86831f0c1a0421f8056087a1bdc3e906f50dde1f4837686f30fa41bc47878f9a1e1a1b9c3e106e50dc61f0837086df0f841b74373868a0dca1b8c34506e10dbe1a2836e87831f141e0400d801a0f02007c8b3001d213e455800e906722dc00747f58fea003a40ac869001d1f06440800e8f4f229c00747a5915e003a3d1c815001d1e8645d800e8f3f20cc007479d909e003a3cbc899001d1e1e44f800e8eff227400747498f82003a1ddc3bb001d0d361a6800e86830d04007434f869e003a1d8c3b1001d0d2e1a5800e86a30d4400747478e921d1a3a0c7490e811ce63a487388e531d2439447218e921c82389c7490e251bfe3a486fe875b1e1c1d6406d8f0e01b2004c78700111bbe3cb86ee8ea31e5c3a844298f3a10a2392c79d0e491c3e3ce870e8eab1e743aa47778f422752373c7a10dcd1dce3d087768e9b1e843a647018f3e1c023b8c79f0efd1a3e3d3868e8edf1e9434747638f461a3a214c76f08511c263b984288e0b1dc421443ad8ec60eb2036c70900d91c06380806c8de71c1403640098de60022377c6ef001127e633989f893df0084537491b8cee246a312c3e50c4926361f689ee92f726344bd4943803e250a4f6c67f13d9247633a891c95af10b42534a1f8ba2287a4fdc56f13f527ce1a689f293a70aec4e949b5857626d2108c02304210836011820c82030084080420f8046083a214c347085117ce1f285f288030f7c20045f187ca17c22fac3e50be9136e1f184da89b30f8c26c436386860d8a022c01f0089010e00f80428083007c0204373804a0dca1b8c02506e10dbe012836e87ff0f7c1ff410580420412081c02102052a862cb8aa095a70cb44ef419d87d60672509c661142501460138050809f009c027441787ce105a20cc3e7083104660148118822f00a408b421f84fa087a10ec02b043918161f68604843700ac10d4ac18056087a278c3eb09e110de1a7843686cf0d2c1b3460787da181a296c3510a5913be1f584ee89e70fac279437b869a0dea1bbc34d06ed0de61a6837893cf0fac4f349578052255a55fc3ef0c2d2aa62078080954b179454ac5210aa929d633f83750abd298620e80f708c928561ba8a749403) (ReplayFast.packedGroup 6 0x31ee1f18c7a923319dc48c4c3d8046322a607c67718792bd60108c0e95530f8c57a447988f22aa258ac2f716292c663a48b18967b0f8c59e4c438ce6310a60ac3e31a292b1e32c8d0e8af315e4563474b86861d2a5f6c34718292dfe0108b7e94d720645f6498599e626124ffc48713fd297e2b68a5e944f175c51348a3857e228a2b8c57114d5332e3308cca993319ec64c4a498d062922250c68d09412ce65de8b389a3f122c68f4a4f8d06293a686c6831a192ef62e88bbc964714ac5914b2f90aa2cba083c0df020d1f1601687c486f700b41bd4379805a0de2699c17b1a6305643d04bd3883e108437a87590eca0dbc5e94d2f852608a2644c03900663222696c27f066d2d362908571169934ae12783069a5303dc5e44d2787ee15dc1c34d2587ee0e1a691c35d03e614fa690c8e9001a1e8268fc6550c96306a668c61119a134762b585609a37174435244a38352128c2784c439886119a68cc47b162210ac24b4d178d06067a68ac4cf099a308a689c5990ac12f0e0f58bc286ef00b41bb4d118576084c19482ec9a1f114405983508c3f085c2b1861f04793436219811308f5342e1fc81c70a0934261fc85029a0f05640bf4a638ae214845314d0586ae0d744974d03899e26ec31f8462834b0bc40d282ec9a0306a423d4cff900e33f618587f099f71a143594cf981d62ab267bc32d0d9533d6363847a99e700a401582f099e310441cc419f8176067a677c66d063617bc35a4ced8d0a261a675c5dd0ac533a639c876499cf009c015824299cb17fc3654ce38ce22ecc3818ce189a61ada66fc5210ada14f2552c66d154933762e1827899b70fb41f586c899b3148466bc56d0aa93356026824499a70d1c1a1844699a32ccc30785ac999f071451b419f833e04621c9c561072615a2666c0e3091a113a665c47d08a1332626f86cc98eb162c63a409b847a026c1204b2b861e0c244494a4f857a293a179c81b16550bae17982ea998f0db433784cf0aa618f43594a098cca2822580cb010435159e33f859906ea159a662c41b0c7e153c2534cc3886a02d42534969891225a2660ca710d3532fe0f782b501860b1a65ec4451977190c29d4bc38a722f0c20f8444997312b426685008e0b1d7c3828cb78d16192265ac3f709fd2fbe2918bee996704244b84cb1821e1a0c240895a995f12b426684fe995b2a1c29e45bf889a11441a980bf0b7e14fa3a5c6e30e960d8a655ca7905e9302e1ba8c0a99530bdc0868148994f1c943794ca58cc21a7a651c26f04d61552650c6d3132f19e44cb499d8db2267264fc1eb0dd932762fb852b0ac1289e1538a2699370224045861898270dd46094c9989c61b5c3644c978bf619e436481a90d95325604580870a052fce5f9846299270a9c3154c9185622992647c36d08d132360e18126991708040fe8932822f138c23884730866045c0d286cc991330343814c878c8e119a642c0c501a61b9a641cc0d05b132061e2895e98ff0c64338898898fb038c2274c7b89a2132c4af4ac78b862b1a63ccc5d0a7531de56d864898eb0d6460f4c7383de150a638c29318df16140f7822898db091c2d64c6b86a61152634c5e90bc2257a4ecc3f70aee2762633c3f112bd3196054810098c715dc1b6838c98c315b433685e514b92a962b68aa494bf19bc2f28a5e98bf0dc454e4c5d8c7a1a6a329c6590ca6292262dc3f70a05069e23b8471034e02cc08b4c5989f6185a62bc9870c7a154a62ac60f16661a2c35a4c53867e18d44dd81b5038e17a42f0868d12be2d1c59983cf09fd2c462398477151e19740d48b10988f1a2c6234c51883a118a627c9e305a9313618d828f067d2dde2de8b76989702b40804c4988561132623c68d12bd311601782890475310e3218552988314ac32f4c3f8d1a1aca599c3fd166530f607b8a650c8e11925aec1ef16b92d3e25484b3169d30ee1b685529873071419f4c378c7e3022004c0090621307e06a8c1e986b24744f74a2586da28922c8c2930b2130ce32e8450986312342294c2f8eba286c16c82d50dde06443888102985b05240a381d501d1100e20183da985709f41284c2983e60b1a613c4af102930963388c2485470aac1514c2585620c6416b4c1f83de16fc60f4a3983f228e2611c36f18431d543af4c1f83de14fa60ec5c50b7a24ba60dc0e308a130661b3844c9553145c28e84e71551305e32086b4982b108c212892e98271a0c087895a98230af41a54c0f81ea03c44994c0d856e0ae43734a258afe2894322893a944b19d45124acd8552102c5664c0b89c62532604c66f099e1aca603c44916de0d544af4c05822610cc4c945e78c3218541fe83f30bcd300633286691801300e05f89669803241c46688ff081a120c28e4bff884211125fec187032614025fdc27504de08a25fcc26f0c492fde291853a97eb17ac2a94bf38c86155a5f8c22903f20bb25f7c75f0a4a1bb25f6c7ad1026257a5f5c75f0eaa257c26b836e97d30d840f88a3e8f1f0eb43c74be7883e11025f2c76908012f8e14486148ec3178435a44c38ec2130a5f0c03f0719171e2e3869a97bf0f7c1f184fe823f047c1154bdd868e0d0c2204bdb94361ee25ecc76707fd2f5e1ef83e50c2507a629281e8927302fc49c4bd5838600ec09449d78cfe275a5e9c5df0aa52f4616a8b2705ad2f3e0e086f2979b))) (q (q (ReplayFast.packedGroup 6 0x5c40b68500876f036422143af85da345c175407f80fe221a108c4cf13c901fe4cc886f00fe0c4c15d8301076e0ee41d788551b721f3403e80751b6d0536326856880ff23944cc886f00fe13d431382930b1e226c1ee83e707d60fb456988e90cca05343fd8b9b035606c40e08515171e23445a388d5090622fc01f822d1796084435a86150c2e18d4345868d07922572108c6270f920f741084b8f8c4e163c3e483dd0cc2122435388bf0b7600fc30a822d179608462f285e9194e08425a3c41d087223944cc886f029a1fec3138b9b0372163c0e081b107da0fac56988e90cca0a4c44d87c907ba2d1c2e281ef01aa2b845e18bd90c8236125a3c99910de189c2c78d5f0cca239403f84f50526226c3e483dd0c2a07a42f48af50e0627946428b90829b0fb41f58ad311d201fc313858f044218241f48b9b029a122c242848f11a2235445f85a314be0d6446e86810abe147c3268dbf0a752aee0b68b8e829b06ac1f383eb0a2901fe31382930b1e053403f88d90442182444d87c907d20f741f583ed15a623a45b68c530bca235446e810f0d0611cc23d84870cb22ee20a6c31313be23a415d8303029a0c7418d86270c121b7c2c788d90526226c3e483dd12f223442508935168d277e1f583ed13bd01fe31388d905260fac1f687fb18720c4c4ef8627052623643fd81c518720c4c110860900fe1b7c17e8b1312f203ac57e88d093330b2447282210562266446c8dc311d21b5455d4dc385920edc03f807d07720ebc354833706121e1c17949998c4e19ac149889b07ba07bc5368c6f1512286400888dd1b8a23a433c89991736370c5064dc58c4e29b41498a89002231bc44d83dd0632309419f8dc393d602a40da8c3c9b8318fc5b94dbf8c4e16ec2e186a711c936f60f482109b77133c4ac4dad8a4a078a6d0c0eb08d136560f7822e8c4f189c6c488e493330fac1f68d9491c3042417846278c4e368447083e707da18b414483e910aa0a9c41c86a70c9a192c330855f11a223742c481ef12da08bc1a98359005e2662313cd8911ca189c6d088e10db21a9266dc6610d4d189e6c488e51b421a941d783b70772221c4708d8911ca0c2417988550c4e01fc03e86d3066e1e1e25787868c4f23946d086270d4e23646d6866101d6043c46887fb16d3035452146278c4e238446c8cdb11d20b2446a84cf1b7614040e28b689b77238466d88e903ca0aec2b58da10f9a0edc03e807507720ebc353866111a20c241798da306260c046dbc4af1139368e26789bb13c618f4163843f0a7d2da646c88d5099e23846d18501038e06d45b4863f06761ada5b4c4ff11c2368c6d084650d4e079433088d114ce2da4561462791c2368c46c8cdb11d20aec3138db711a92da61ac835f16d231926dbc3b707720ebc6db8db986120bca6dbcda1099e1e1c0ac84af062626ec31a863f0d161a3423280eb1b6e1fec06e80bd0c9e1a9a6dbc89b0f920f740e280f5067e1404281826f078e02444af46279b421f341f4807d00ea0fac6868627113a097a313cda111c2189c3524db583de2bea66dc67d19b536ce02186fd0de5362e1f483eb08fa366a55dcd8b15752cb6596856885bf056425782df017936c60e3870a9b5f08141694dad87d20fac325864f08f5117e22f85569b5712044a64da98bd61dda6d3c12301d62c4a6d2c26b0455368642a888711c20edc6d04da38cc6199466d88e88703133c4dd846508c60b441c0822a822f19ec08b4da1977a0c2c69c4d9f83de08aa6cec0e10f0d366e341894c9b3302a416c4983809a260a6cbc3131ad5365618986d099b71b4c66d4d938d520cda6c8cad310dd363e15c80ef05b1363607583e907ce0fac28a847303ae235407b87fa9b1719e466d4d898616221a6c3c31919210b6e0d28d1101010b4e16d863b05a5361635b8b7d093631a45c688a08273035409c4d8381aa29b26c0c6450c6e0b52553caa70d6d09ee13d86069aff2f7406586e69afb1b8c37c4b6d96da0cfa5eccb9f16e2199430a8d350d6a2db42e2863d0d1a14fc1a183590dca2f626bdc30b10c935e6681874a84bb098412e85bb03ca14f26bbc1ef108535d64228d73861620ba6b8c30b111d35be54589129adb20fc14989029ad71a144dd4d69867e07144d44d678b86150a6b2c3650899358e01e8a7e9ac305ec0bf809500b92f0e06a8c2917860b1a6afc0d317d135760628b369ab71a3426686b30c1613fa6accc150aa5355e1898a9a9aab161c6a9c359197935460ad817c9a9f055c0bd4d4d8b9a1a926a5c6b704ee1aca6a4c06d0f31351e0ad83029a8b16cc1804d4383da079c3764d41899e118c64a837100861bfc3ac4d3f830e0804574cae903952c5e2448b169a7b1ad42f08ba89a77278c49d4d2d860e06a46964d398bae173c5e045f7849e173c2fb85b89a6f056c2534d358b02185a68ac5d510c527563ae89d498ab0f7c62a4a5980462962687c03919192ea65c68ba897d70d145f54b1580162c5260ac34518292b1e3268ac696ff0d1c5bf49ff8d0627fa665c42b19953416015802d0ac5334e1f483ed0ac527561f189d498a7133c6294cd187be3342603ccd3180d29665cf8a5897230f8c5c845e7973e179a5d4c3e317512fae1f18bea851b16141464c89803e3222681c3431a09331631c8cc4991719bc6814c6987ca31a2599c3df1665) (ReplayFast.packedGroup 6 0x7bc2c48cac820b046c17e8665108e2ca433281051ade199433488ff199602fc3e641058cca19a447f866b0cce2254526811b0cc6241c0e28afd1772233424b8593007e333c09380bf019a030c6b780eb08721a445468353071e0e2c1f8836b06e6281c3a9875909921dcc3898501098e041424c818309e12ee6332866911fe11fc594c62711e92bf63328895120e071433488ff15fa233401f8ccf08ae02fc47a89c51add2bf63328895120e071433488ff146a2934331837513c203ac5948afd11e92ca6332866911fe10ac0f7881b0cc20c2c4894b15805200b423b4335866a1b3436584ed0bfe020223cc8e508f12c460c88126961b02fc44d4b0383f20c4c1754af7885a2dd254cc1ef10552a3e5948c5a94971e2426d4a338a0a0b6e24d84da80eb01d416d4a0780ea34624f0c07516210a8e03a82a2801b01d400649df80ea2bda4eec0751629268603a8b0c813f01d404f433580ea0cd2495c075125524f603a893c930b01d44c2499b80ea2a3a4c1c0751531257603a89e0928f01d44a3492580ea2682474c0751605020603a808091cb01d449248dd9ae2242a46ccd7b10f523562e88d209187279c23a48bf934e212a44ecb2b140d226e1a9844e8eb716641ba875a910f0d4c546486f889a266c1b34855813a028c1214839816e1f4240dc63b08a202fc16347cd8c762eda3e4c4dd0f0f10c469b462783de18ec51645f7918631d447545858b0a14f21f6c6df0d490fae29585f687d314041e3850287cf10cc16f43dd81d601fe15d82f080fb0d64517407592ba01d403f8d8911ca198403e86a680ff1604313407d8b7601fc46c807d06fa0fa46c488e500ea198421c88870c4e27d41f386150c3209dc1f985bb110e0c4c3138d8911ca18243e483dd07d60fb435186df13be1b444378679062e237438189fb0a421d340f983630a750f9e19c888680ff01f41f48075110e189c6c488e500fe1f241ee83e707d6122428986d50b0223a418c831b10de1e1c46e89fb0bca07ac66c8615041a0a5c3928b5e80fb362447280750cc22a1c3e6807d10351f36184888680fb189c45f858d07d20c4c03a88871b1223941f583ed0f9a20e403e88e90daa1b3a41cc0751b12239445f83e906261984313860907d60fb446c86a30dbe277436888d5092a195433c80e308aa23741a987fb86da349a3e6c627117e16341f48075110e1f3446c83f7067218623e6cd8911ca0f9c1f585130daa23a403ec31900fa21ba1f4cd8911ca01d43308439110e189c184881b12f21a9c2dd85810f9a21bc15882d701d60fa446a80f701fe1fec41c88bf10aa23642458d8c907320e42468ccd13060d4c2cc8a4a90ab189c2c089f51b121f241ee83f70c320cf41478a5118b61c0c26584610ee60e1c1ab84c687d3189c30483e907d611cc215847d08f619ec36f47cd8c4e3624472888700ea0c2440d85810cc21a9c2dd89790c121f241f383eb07da2b4c47486df00fa0df4244851503560cfc62682970f0e23744c385e518c21484345868d0c6a184c29d83c517d51e1e41c8599177101f66c588d507da0fac56988e91b12239433086a70b7620e431383e9117e297c46e82170d0215a428f86590a760d4c6ce845480eb221c3e683e900fa01d41f5878711aa226c18989dd11d20c644378d0d05760c0444e885493bb0fac1f68aee91a31a0c15d8a3291371e1c468862711361f241ee858113ba308c22286470c86107c21082c7185214ec0f58c1c984723443c389dd0c4e160446a888711360f741f583ed06b20d7c1b088bf185e0b0429981eb0a7234f43248d9111ba30d44378ad311d21a2c3468c2318c130d6313889b07d20f741f582d701d611cc24384830ff623644fa8c349b2320e41f6856703f2085c4c4886e9a7b22fc46a88390c4e226c3e483dd07d60fb420d8bd311ba159c4eb81f9042e03ac169886e985f23441b0835f0c4e160444d87c907ba0fac1f68931058e2dc4437864115b62b4c3af88e917061ada4eec8d510720fa41f380d501b6032c16282c30ff627741a98359117e121c026839693bb189c2c088d510720fa41f6896d0a7e237428f863d0a4a19fc2b481f9042e30bc43747879b12234431388e511361f241ee841d0f0e34f406d80cb13ba11042c082c516e214fc2a1863d0a4a16ec1e786f50dda1a943af8b490936236435b86d511d1292e52588dc93bb34f41a980d9103603543fd80db017e20e431383e907ce0fac1f682c313ba21bc56988e906b222fc0268399072e166424788dd13fa23624eec88705ae03fc07583531072189c44d87c907d20f741f38359117e01341cc89dd0b32236446e89f9038e361614b833e9a7b10746c488871072189c44d87c907d20f741f383eb07da110c5ca844506a60c242c0835906c222fc69e88e915a621bc158893105ae299429981eb0a7203fc07e87fb0c921bbc026849d0ef60e64262859913ea27e446e4d3d883a2e5422186271b12361435b89bb1a7936166c4862711360f74345868d0eee1bc43a9877b098a27f41b88c8a8f0f221c18983090f0e206a5d5c3fd1755345e3a0831099a707e407582ea994f004c4a14c858dea1d625ecc0c301a21bd25e5c31313e520e603f8838977301fc41c821719a52e3e027823a968f0db4231407f9b1201fa4ccc3530a8525761f583ed0cca19ac6c888e88773)) (q (ReplayFast.packedGroup 6 0x34dc5aa433381660414332811b0cc60ccc6b789ad065a22fc19a8cab162a0c2c04b4b15984e227219ac47d08562c54271847d129a10ac19a8ae702260d32199c0b3020a199408d8cf70daa0ccc4d64cf78fce2254184882910c623a40ec8053158f34c40be463b80161e92059c66b0c7602cc43a888d06122084539c32d095e20ca128c5d904a102ce33586670c7602cc44788770612208c19681f7895e1e92059c66b020a02cc46c821703ee32ac06a866b11b218ec31c866314e603545634cab9112221e18588f2816719ac0fb863b020a046c31c89ad110e32ac17d886510e20c244078849016601f443540b38f7624ac02982a50b32012c12280b30fa132ae443832d0c75221e335888710ca0c24547c80f095e1f42443c63b023604144d681f70cca198c10b8887195616641ba85650cb62c3c5474cab8c7232ac03e88829957035408282170c76198c563c1c519552a3e08282170cc616641ba85650cb60bd40898350910f2224184881d08db12bc3d740b388660afc6838159060e02cc12c89d70d8a1a9212ac3050ca2095435343918cce19a447c41f78c76041433186670cd219ac0fb8391111e222c4328217066a220c44385970bf634142b185611b1211b45634887911a161c33588650d22198c44886e10b860fdc30985dd19ed0e4618581f6866b085c215847f0eb630141ba8599162a159432d873e855711441c8845483ef19ac33486670c76041433182ab111e222c4328893042e0cd444885970bf634140fb43358556041431d8893111a198c333888f0cd62194334888b0cc2085c19a888307ee163435385bb0c26177442585d90ba221a42748ad288d706ec40843358cc210ac23f83750ace11c436086a2855718ec082811b110e11aa0fbc6d3066a0aac318862b013a17540fb48878cd6199c3318309135a10ac6678887042e165c2fd85631b1211bc56949ad8cd2199c693446b9a7a10ac33586670c7619943318309199e221c2358905135a216c330832d05761a9c1818b070bb2056c4e648879aea242a235c63b1a7a35940e2866b0612333c21581050236198c10b8d8d017e0b14443890f104a217c33089c51b121a9c2358d371779221e33188870dc2232c1968a8e910f160431b8886999f10ac43d880f1092198435385d90ba2333c5aa4d8d838a085c6554d8b87960e1a6c4c32d1af70aec17a4cab865a0aec6554d65838a10ac082866308fe35ec1ba85991aca11c459180bf09d2113c22883650cc22f026bdc42b0cd6199c331890b10ee35d642e8661065a2c1c2968a069acb10ac23f8a79132534f633486670c76041408d8d278cc62b4447c8217065a0aec652cca5060534661098080999f13a469b419982f605fc0cc809503b932960cf82f49847181c2b4463b8cca225448381c5184618ec47a4c9981d62da231dc0d5020a199451a8a4d042e1f9c31c863b10c60c2441482c708ae01f447481e5005e23341528599047d308e6118665151530d6215847f1ac9308e33289130cc21a8c33286610dbe34543534c0b857a0d325b1c5d90d49015602a8180964b1984215847d10352c5e00687a6939b003441949b7880213fa4b4c00d0695125e3268454822f00343d24105822e20bc1858117092e0414334883d0cd620b442284798daa0cca08bc497020a045c23c4627857626da23cc4790c4e222244dc32d0d9911e6334888b09c6199c4478663085611f44a6897706d60dd40758883007e164c51180bf11360e2a199c32d139906761848822822f189c18581170cd2199c24b810508f20674199890b11fa243c2fbc5fb19310cce3338663066619a42fb88fb194a175442c419d88f219a43338663033a23cc48588fd0912302a0cec6670cc60674199c4e30d9225e458b419d8cd2199c4758ad111f223ec2448595194210342fd896906662b242898d0503392c5e47785fb11e111e636a86d7121d045e185858f052619ac3348497020a045c23c86d5164a27345b1893688f32d8c46541178b1e0c2414986690cce125c082811b0cc6308c36a8b2509c6273436483130bba2e6c08b8617035623bc1f78b16822f1b544e6848309c60dd4571894d022e00a4199847910392c9636a863711d632940f78b24892f125c61a88ed01aa1f3441f4c35892e30d44448627105d29ce5398892986b19ac24b810502360bf433181c5186a20ec41680d5057629e44db4c35986a07143358497020a046c17e830b134e236447980d5199d30d624b8c350cce189c4774c35820a19ac24b811b05fa198c3138c34999f0cb44e98da6986b21c415d832d19420bb447881f918e1125e24b8c351ae9332e1858844986b125c082811b05fa18dc33186670cd219ac61a8893111e222c43281ef0b121f3405f853f0a7a0d4c2e1889105760cb42fd82ef0da211ac2274c35892e30d2626c30b120930d66118104985f16545494c238cd6307644e830b17732364546c32d184d125e0828661092e2a34417883f106a199c334866b108220f4416842b1772210c5dfc32d19412ee60e28c5b09920c2440586a7105617642e88d3716e92a3624b8a8c965322442e68bbe95fb1b4c3514887910e14fa546c11b0b1218dc0f787cd0a7e02fc4434a078576197a4cfc879057a003a24bc663092e20bc41f8669133e071441e842b08fe11dc0758123017e271224bc6610c6e) (ReplayFast.packedGroup 6 0x2dd26e5c6611b8f25e4539c6a70baa1b7a09ac2bb0d0204d45df8a73021e04b46e3849094e729cc6e4c0e315bd29ce15d8937137e29cc3308dc2826b0aec4df813d027e04d449b8dc31b8f19844bc817b0d4e1b7c0ad85cd0c122ce26e1c96b152e215a55bcab70d0210e4248810f0ca2230c32789bf1b8604f406e8cf3069a0eec278847a9b87193c328810f0d0236ec6798141146a024c0bc89e702b20d3423d4dbb8c9e194416f87970f3e0d043a4877f1b2316245a14ab7956e04f406e8d909b6f0c2c5924d918d0230be15d8b4f99e61cfa55bcc2f087212441f382bb0d021cfc3cb879f06821d243bf8ab7168707bc1ac853f15e62d0c2918525169d2bce1ac8af314750f9e15d83e69a6306d42804d2f86162052617c4390922043c15d8a738d0233cc5df82f105de050410c832b0102024c539873e84f715942b1852b04f5307641e883b1b76202a600c681057633cc4744bbf8262198a5dcc2bb0d0223a454b80dd0e7d2c9606e8814964703743d34adf81ba1eba568c2bb02120564461817a957310b469b4a7382b205e24b2c2bb02122592526c2ff02f528d649b89bf010124de340821906520bd2461c13f0cc707544c243918866044c05e89e71a19095e15e84330226230c05e40b384ae0e44333866b10ee02cc401810f146a198c49b82f70c4d24de12b8667111e095c33383910cd621dc0598803021e28d433286630612208c19682bb1b122c3c42e88e900e6087240dc1590179095e335881b04ae2362329c38b0d76010212bc66b1036219440d866b0cc629345688257105a02cc3f7893710d6161c059866b0fde2b44539865310e129ce24089c7141f0c244074937890e0dd40268599142a2c8c1ce83d116aa13a4507481b949a0cb440d8937021e095c6e1882f061225de40584af0f3d24de40d8a4d065a19a412b883d1b86232608487a6903702cc3f88a4d065a02cc3e6c3090c6f1fa42c5c4af0fe911e62ec826484af162c23c825701661fc42438883090236dc444458b949a19ac185858b177222722c5c47904ae2ae424384810cd6162c4388db710d5162e0f7847904ae2ae42438481149a162c5df8d308b172ae423c810f0b1229343318293180111e652680b30cd21ffc4458ad10cca0c2440f8859065a0aec3e68b0f1b95095e526866b0cd2198c55c858b08f2222c43284e3021e25dc239865d065a095a23cca4d0cd6307455c858b149a1b5433586630c6e138c364860308f21eec4a385168c6f1b54334866315a2216468d832d0d4a33242ec8b168b172934335858b0c6e219444e832d0d7118de2c581ef0b12206c44486371106194e1ac8d908c6f162c44681ef0b122ae4334888b0cd621940878a4d0c6e0dd45718653099230bc44887cd017e364429e843f0a0213fc0d5861115bd206e334888b0856198440d458b8cd6162c46c858b149a0c2c6e3458b964a372455c8221149a19ac31b88c90f760be42c481ef0f9a02fc06c880f0a7a162c2dd886b109233dc49586a70ca20c04181824b02ae0202464c10f149a198c49b88c914e524de184822111660cb46c48589194207e469788249193043c526866b0cc6374c2c481ef0b1624dc6c48ca103f234bc4644dd3821e2b8c2c484c903de1f346c880bf087e14040d5833d15bd374620283da964b2ae43358b25061632ac46c889d117e333e3f180e30f892c963488dc9149a19ac1848b25199e21c2592cab9061229345928dd1177e20926e8c10f0cc637440158d88964b198c5268ab9021e0a4c5928c6e9ba3271c42b87cd1b9702fc3e24dc995722934334866515a2372c47587cd017e036440f8dc910b1373e18588fc9b972b4452686690cca0c2440f885901c6372619682bb161e1f126e3ca8d113936fe0ea8142980308a4592c1f91b112ae611082fd016619ac3f786690ffe2934331862702261fd2526c665112a2c943f380b3101229341848ab910512c96332866911fe02cc4048a4d1b92211c5928481090e23d46db88cc964b19946b7866503de36fc4888dc70cd223fc59288f50b161b6427a8c009b8f199405988090cd223fc526810f0cc6372c42382f7042e371a6e5c665112a35bc33281ef0fce02cc4048a4d1b9623d43e680d91052162c46688631b9b34f44744dcb8cca19a447f80b31012271c6e2c309105136fe332866911fe02cc40486370c1236fc2408487090a23d446686df0b1a37141ac89350a7536fe33288950166202433488ff149a36fc4238dc985ee085c52787a09b7f0a4c6df4dc793c2302c1784dc58cca35ba6e1c2f7042e0baa6dfc6650166202433488ff149a043c3e680bf028600bc5444ac988222b226dcc4e90da136de0f7858a9927165c6494da7801a1fd26cec1d50101364631c8637088a3636162853e9637093c58d4d7596f21c0a491c2a31245359630183329a7b0aa4374c1d50dd118a631480a30c551bde37b81ca9a6323c42c588c899ef012467b4d278092020267bc1d50295162e31b858a99d707e41b58cea962b03743e0458b86b2162c29f4ab990c626b60ea88e88f8b2a5c47443358bb20fb2199c5690f8a1582082c6010a5615a2059c1050166199c55c40b3820a28d41c880b30cce11e446e41058666041433588d8820b0ccc52680b3020a046c33186d50cd626b443284e306121b2440788490c021a8c352864f0bb2)))) (q (q (q (ReplayFast.packedGroup 6 0x23ee415813d027e2b3c3cf42df937e37e4248837d015a0b7c5ad821d086e0bac1898ddd14b623ec26789bb1916382c31a863f0d161a3401283e11c1a29340d581b5038e050405f80dd172a1e942f7895e94b7216452d84cf1376322c0a0868b0d1a00941f081ab1c1a29325adc32905d609f41804a5b81ba1e72526c33f07d2140c1488b5a886f009c69342df815a37e4248813d027e0b7c21b864b1bee0c4c6ee88fb1916133c01283e10c6a17747068a4d060e056c52d4e0d8526163c6294a5b8c9a2ef42dc8983078207d452d4437937e274c56784370606056c35385bb177a162414986150bca1e9221bc9bf13a62b3c1708a4d086d2b3e0058159159e0202705c8ef12d627f469e88f091f723e42be88fa886f0c1c0ad84370cbe1a9c2e8852c91f723e447d82930bca2db216fcdf9027a02b416f8e09895e1e72703cbdf063a133c5298bbb0a0231940e3870f16bd0b7e1898e0705be1e72703c41b10a62164426885710ba1ed4267857d17761adc31a84630c7a17bc2a881ef1b4614fc1af822b04522ff40448c469bf30aec6fc80ad0d062d461788b5105dd3816184880a8127024c0c04df9857637e4243813d015a0de41c8879e9c070c243d14e018bb21a9a6ffc8130f5a206440e8b43102d37f6184880c9bf304f40568487090237e26fdc9e702f537e61bc8391128a0d043bf87490f5e2d0c3cb4df785ea0c0413e821c9beb133c5dd421191fa08444794df38d6a18d434284cf11f937c625b8ab487bb222c26782170d0209ee684863f07ba1192056c27b111a22540568df31116133c17b82170d020aec03f8cf305da069407581330626248c36f8df1091a2eec4444df385ee085c52787c09be3222c446849112f235ac449427b84f602b46f7c2f7042e1a0403f8ded821220ca13dc0ad04f637ae17b82170d020c2403f8de982121e8a684c4cf042e1a044dd86b306261774176865b066509ee05682f7042e1a0413d807f0ba704243d0427b815a342413d8de905ee085c34082bb00fe174c4bc8cf3034a04cc49186de9bd30bdc10b868100fe04243d7427b85ee085c34085450592046c21c849106fa01342cc8dd704860a9c14f82a504f600b460581a50101342617b82170d02043c03f4135837a3422056c135111a20bc056889d1022212c6e588891bcf12dc06c8de583de299a056c135015a3794444477d8efa1e6c26383ab0be1379624086810576379409888c29bcb223444a80e30d022ca46f1cccf117d2ca6330897902f61b7c353815b030b182459440ad826a223444a882f10fe22142a282c9015a06141be84871116133c6ec8bbb06e21d4c3ac8ad10e8e1a2c4dd8d4b03220c8a0c2c135030a20ba493cd9111051dc636f86a2815b223444a85450592046c0c2837d090e222c2678dd917760dc40c387590e26319408080ad176d061644688830b2621fc3de8885168504d609a818511da0c2c482871f9b96216a0c2c907107e1a04184830b1042241442d89d31bc606144748d3d00a62ee44818d6d0c9a31bc0fc83930c0e07d450f41858612208442d8de305760c2c4828439107e1a0446284910b26116408788c3146a014c0c2871f06260cfc1448d6d0baa249c0be471f85760bbc38cc13d152d061618488210576216c6f18a3501061f5c45488d702360cec38c818b030a061c5be89e30c7e1a2c346871f058a07b40f38b95016224ba38fc2bb1bc628d416380bf152d1c663b881cb0c6a1adc38f87190c7e1a2c34687070dca2fec1628b949bc7002c419477183961c7c38c87070ee213643468b830d6a0b145fd4ad18a020fa42548776826b04d4246848706fa1514164811b15a22ade184881d1052202c4098819103e133c6ec8bbb06e21d4c3ac87550e262adc28083e909521ddc34588b3181216242918b178b4e14f2568cb170d020c2c5928ad1102937662678c50968b0f845a24b17826a1a0458b87e7108e218c5dc88e913a6193469e85890dbe24440f78293045207e41c98d1b0c0d2c5e246848706fa1514164811b1bb220dc418883b107a20ac267841d1776118c1b887530eb21d543898ab7162e14041f4831309521ddc34589ba9bb312346ec8857057626fc4e98adf1bc32a5c4b54dd982360b242a2837d090e375c6ec8b17062637746f04b178576121c3408335099e2eec07582f505de00ac09e898317710cd615d830302b62c1c47d8b170c120cd26f0cb9b067e23ec26789bb0c6a0fa4345868d17f123ee47d8d3d1bbf23a400587a69bb3376c19d8ddd1bb20f8464588d29bbb0d1464588a49bb700840128aad0fa5376619d81c7036a376425984f90d6e18d4623858903de2fea6ecc1c7036a0cf42c481ef06fa299c6ec822901b6010c37d86f91afe07ec3804dd98b1208ba610c4cf1376322c56184ff0d161a341b883c51841375e42c884d10a6133c20e8bbb08c60dc43a987590eaa1c4c55b8c4b8a020fa425487770d1630244dd85a9063a312c3244ab7883a06d419d8c6513762dbc5ca868b0ebd04d609a889d026a2ada6eac6f316be0a2c19f4ab7956e374e184881d1b2f372c4064a7394e61a8a55bc309102e202c40987ad1032364209ac135156e174a667c0e312ca0aec54b88e9005200ac3f187a71b2e0bd22e9ccab134e0c2c6674135956e04d2279c83b090219844bc84f30d4e1b7c2e685d31572) (ReplayFast.packedGroup 6 0xe4617b80e318ce26d4311832b01010a0e2f58c0882670a0c056813319720e44075810f1c5b38b4717c8dd1b9e11a41b6894899731234655439182660a0c09680ad06f20e442488cb91c5b133c6e74cb9913a0bdc0718c67136a188c189832b01022a6c3f1462385ee319c4e08bbe87230e447164133850604b417b8cb9021e04240998623091a1eba311c623092138ae708846919cf0c2470f46238cc21a8c35386df0baa188c310898099730a0c0968cb9091a385c17b89b5138225ac56f8c6699730a0c65c8e2b099e38b47084cb9850604b40568cb911de067417b8ce699730a0c0968e2b1c5a124433082f7136a040465c831305d61e5c3d381f906da15ec5f94cb98c6a179418489dd8d4e20942ea880c8203331c11082c90236002c05389dd020e06ac0408b990106140c1f48ce9063a0c6c65c8e1b188e1c2c5af8b730eda1c3c2008101191d32e61f48b990fa6207c623870b19721acc2f5876499d30c24674881e9c5b120470b4e2b815a0de4141812d05ee0e442488ce781c6319c6734e2986da0e2a44fc34f113d339e33089b50d46270435386df0102188c3108ce698cf011c0ea81408723120456f82bb1a010a0e1418391090e34f46e784cf18ce03ac5dd4d3d86120c2c4134c67825a230c02682f7136a36dc0a08b4f839e3672461c30b0fc50e4621c812d05ee02b41bc84910d06043c1c884c908f6343432e864f169d0e46096843909220a0c0878683057623441c883130356230c54d8c670a010e46087868305ee0aec4da88d1065633cc0408313008e2a6c0a08b2511390a0e1c882830212121c0758d3c9c4b37d447c4d3d9a7a0b926fccd1101010b965dd87a685070a0c1728d199a4e37f23b8c091067d0b96141812d0ee20c4c17b82eb095e0b923b8c12d05ee0e440268d190282037405f8283090e0b943b88d3d899e1e9a172c65700560b941de83011a4e30aa3b8c64b13c60b1c0f282410b361dc268cc283025a0bdc678c1d5039e26d4040800b1a4e1e72141c391025a02b415d8282977f2c2c68c82ea8507121c1bd804d05ee088467982ef05e20c4c1418bbf1c2206742678d3d028202fc4ac832b010227f44b3882506a6166c6784d3d85de0c4c26781ab130a140404184b719d3133c409881913fa1adc31a833f07d21a2c34685ef19d20a6a5dfc2ef05e20a0c1898cf3090e2efc0a080dd0f4e1e94195808113fa003c69e879c87230aec21c80ad025a37e417b8391017e1244087868305de0c4c1bc8e2514ee389e20d863f0a9e11ea1c8c2bb025a10e424880ad06f20e446fc8e029c4b0c2440b4df988721244087837905ee37e4278c0dd05761a0c67982ef069e0eec23d832b09e137e621c8df909213406087868305ee33cc17782f1177e0e441418141008e0d3c68080809bf30aec087868305ee33cc17782f1177e0a0c0a08047138202026fbc36d1bb1319e25b882696a312d46fc474385762d4238cc2bb1bed04b6056812d18ce22544468893061e224c342888f0f7a21fc44282c90236389444584cf1ad630246a58e230bd612e425a84ab0eee22243a1848d06461c644414e258d0a1ef4442811b0902121c4448379096a388c2648d0d0f81388e6a5850109fe2df470cc08f15d5319e0968c67113937e654d8d6d86761402633c12d18cd331e1a28347114a133c2314c6786161f8c4308b250f8904c66238648825b02b4164811b025a22143de8895105e2234447857d02622044633888b099e37c4444848d11060db4663813508d2118c2f7863f084a26ec0c887070e220402633c811111a120424388891482220a098c12d111a225441780ad111e15f43de887f110a046c098888b099e080c444848d01c61984441836d198e11a454e84631ac617ac2f7841b0c7e11544dd83530322319c1c34203911a2254267816705922eec07581c91096349c10142df981215343244203905e223c15d8df7062607bc4b689e3087e0b1a0e4ca530a0213fc5fe8c65011e1c3c38e81c88263223441787bd10fe2214240848711122d0c441412d840600a4096813116c21f1442d413182623714101810f026203ac6e98e11099e2eec70b4131840604c40968d33040604b4087802901d61f1470788571bea2162101c0ad04060b7c5b0c30910410b7e483883f120215f43ec82bb137e0b7c1bd885b13a623a46e58491086e34f44818d6d0bca167c30b81ef16c225b21f3c08715d10b7e15d885b0d06274c10e82f1027a0f9c419420385be080c6e247198322323a101c2df1bf2211c056890d10c6372c248820306261f9c4e988e90e322c4a101c8630fce23a41be88e70fca046c0418d3d12220a4c5cd81b503de2a24637896d002a080c6d942df85760b7c70282df1bf202b408d8e191ba710e46e94e21899e37744dd8c8b0c6a1a2c34683e11c1a382c0df8e1f904638761b688169c37008401284689c3312441be8e151c2f0c2440e4e15859237f47088ddb1bb22adc709c4cf17760b2447d83131a4e37da47dc3e1068a107426789fd137618d4345868d0bde23ec7054e118612207a16fc2df1c1f198407189650d4e1a8c36f85d50f39382e1f0833f07d22934145836d0c49349e3258a7291f706d40e38843988e1c1c5ca871118c90b7e4df8df9092202b416f8841107a20ac4e988fb16260c4c4fe88431a7a23a452dc00b0f3d)) (q (ReplayFast.packedGroup 6 0x18ec47481d5159e1e9205cc051015a02e4411881f113a2714464c7431087043c15d89ff15c6279c251c4a306051d0e40b85931bfd02e602880ad01710aae15d82ab0f4d02e609688f910b223244e982bb137e1e9c0058acf03aa28d2028c05100f722344c083091042216c3ec87c480a302e4028807b11161d0c3b388888e872c546f8881080f701ec08786830a8a1d0a278c683021e278460582aa80a302e402880b9105e02b403d82bb0556222c2678b5105760aac44587bf177603ac0a281ab0a0212dc40889c10e8902e627880b90a9f10e42a744f180f602e4278889d015a0aec1558dcf099e10e42a2884301d600a47178cf711d2269a278c0ad017213c43b8c99b1c0913c603d80ad0172383c21c82bb055638442678e1b198e37f44e9877105760aac4ac8b12817302e427883091b922072278c54500f613c405c82c917ca080c60e4be582360a0c5918e1089e31a0c087874281730c2415d84f1103a215c4df80b889e302b403d84f08e8b0aec0a3814516b6026404044f185760aac278880b107a26fc2678dd917760db40758835028e2d6c21b44f185760aac164811b0506384427888c902890aae341810f028e051404c898480f701ec15588890e8a1d9e06f87c08e8b0aac5f280519656224c34287bd10fe22142a280ad0592046c40880511116133c6b58c091a962dcc71185eb097212ac37286f10ece1d14191805f16fa0644281846906da1002028c10f00a12f96155882f00f62d4644486610d4e16ec5ae4abd977a1a9a1e6c3cd0e950aae03d82ab10762af40718e0495ef198432f4abd8556381403d82ab107602b44cd8cca94930244281499b8cc231f44bc86a708a21b7c2e683d515ed0aae03d82ab0a9f3724184881d05c7037c3d142ab80f602b41558029021e0b8c2a7889d0ee303ac70884cf08ca106c18489bd1039153e2a78771134d153e70787c510ad0aae2a7889d0a9e02b403d82ab1bfa274c2a280ad1c22331c2678e1b12b2349c38c4959899e1514189832b1c4226ec4fe8c8b0c6a10dc345868d1c1606ac0a142ab8a8a1a0c38c832b13360de4184881d0cc210ac155454f80f6153c421c545015a269c0288cab0ee2192c32a84508ee3333c6554051857626fc341805113361c6401683908a9f0aec4df8e0f10ae02e64e98de080f701ec05c882f017e2c5440884b71bc902e603d80b905c30c24405820381ba1e7a05cc07b0256151405682c902360c241418203103e1a0c38c83090d0602fc21c831301d202e423a84c913c622cc163420382360b24141807b025602b406e8b230d06151438c832b00e107263208a99058d01ee03d81c901d6043c6fa888a839301ec2a2811b05c207244088df10a9e222a0e4c2c902ce153c44584cf1776080c0e484b51125153e341871885c302b418982e10ee2204406c84b71be2110c445841b0c7e153c23a47718f7e1514056839100a2220c6fb888a87230cac1948081086e36fa03dc07b099e107455e807b02360e4426784590872151469e8dd912b20db415d8e1510150e4603d839116a20b2408d82831056349c42242839bb20f842678bbb1c361164663841d11f60c7418d8e07067212cc2548771192a210c141895e8ee315f46ca439180f637641b683e1099e2eec70d8459198e10742a280ad0592046c1c8883510560aec38c89bf13a60c4c21b89bb13fa18d40a185ef03562f942e9c7710a050e4608d82c91bb2133c5dd8e1b16a21164663854506f602b447d857d06260c741c883390ba6050c0d5850307de0e5c1a9896701b6032c1628c6504521c340ff86e68ba700bc11681f91af50e461b685451196214415d8e1280f701ec70882bb137e0e44278c1d51bbe21621c8ce1110b2274c56787a685d71d641b7421d899a2e8a03dc21d0a8a1a0c087807a826714842b7855680f701ec15d832b02650876056868304ae0872096c68304ae04b4013834d069e292210ec10f0d0602b40384133843a0bd2096c68304ae043c0a181cf00e30d344cd4051821e1a0c1bc899b00e2073c0288142815b04cc44a812d015a174c6e288f50fce0e42056c133112a02b409682eb08720c24248882909e2343606e87a089e301342e987e705ee05044da8cb885d7121c1bc810f05ee0c2441484f10d06043c1754d0181ba1e925a8c4cf16a1188e109823a85d70bdc63382bb136a188c1958cf3010104ce099888d015a04b46f682eb13021f6417b8d01009a05044da8b611973319c65c4d01892234045b0420d8dce1c8c1064d018fb20e42175c48706f20bac4c0cb61076f037441942eb857634045b04133815a04cc3df82eb0992133c4458683021e121c1bc847b1a1a0d3a175c133015a223c17580eb021e222c1db8889091a323c44143b79776222a175c133015a223c09682f705d620441db888b1302222424688830af60db4581c4630c7e190c35b8b030aad26066f8888a876f12041db888885d704cc3df812d05d60e4444442eb826602b4447812d05ee10e41db888b09220134374831305d6084c3df87c101ba38c2374c04d0f7e0bdc4fe8891136a166c4e082a301021ba44c04be58d16210c5fe818709662b445f28502876f04b41db831311a138c663381411973073c04043b7815a121c1bc8683025a389c65c8811096e0eda65cc2f70d060aec67989b511a20cac0408b1518cd) (ReplayFast.packedGroup 6 0x406184882900e31e8406e825680a301440388def00e2223462680710202051e4108309111904ce6e08464820301c438f80ad00a20aac03888f712020bdc08087d910b623a41db8cf6820302b4028807111da1074462857b06da119c0758101005e0d641c5410185ee0edc0a3407180a20bdc0568071042204cc449889d111e1a143df805105ee02b4155888b099e0a1409681091106040417442ab8d060aaa108c07100a202b4108809305ee373c19a80eb05cd0cd610b868105ee0bc415e8d2e842301c444e80ad0422192c32a8c1b00e20cd402882f7015a0f740138047009a38b407589b50102073c6db814487bb01c419a8dcf07ba03ac2678bbb19550f76038805105ee02b41ee421180e20cd402882f7015a16fc1088411021a114c0238df888a7104408680e305ee052c0ea8df88823038c17b814518ce2614328865d1822114a108cdcf099e0bdc46e812d1292013420880eb06160842208c2f707bb36dc0a3433580a202b434182ab113901ee4b8834c80e3014417b80ad00f601c4099c09307b901c63df805105ee02b444780711116133c0968883026620446f88889066a013417b89710f810cd6075810908ca040431f82e996e62242099c2f7099e04b40998882850b0bdc267812d110601340a481d5039e2efc18986e882670134099427b8cc2306a099c2f70a9e1f02038c88f05ee1a0c08780ad00fe07e4038836b026501ee13d828500f50b9e26784650c7e3422142cdeb00a109ee056805100f60bdc34085bf012609ec0d2c2f70d0216fc04982170c9a194419981a505da0a140408047124626341f6427b842e1a0417b82e7099e09ea173cbb910b1024e10b868105ee01c4527834c80f7024c330864b0ca2014417b8221015a01ec1738411009a2592173c10f00e20bc41b581f9119101ee049864b0ca2014405682ab05ce133c1bd86610c960bdc174804d066a03ac0868bbb08ca18fc688896b11de2dcc03d88f0866b192c328866302910ba626786610ca20bdc17488ef118e38941ac80eb137e300c3a242e98c960bdc3288cf30cc2210407582ef06560ca40408745008e037461642e785ee33cc68889bf0102011c0ea8b2302950aae17b84f101ba1882080c04d1335024e0808d19012504060498655015a306c34180510556013417b80ad05ce23bc71280eb0fba0402173c2ab05ce133c028804d0cae0bdc42189bf01d600a41748bbb08ca18fc5b988f10b360a8c12142e78d060144155804d10860b9c19a885885571a0c02882f7015a0aac47788f9118e0d64712896701d6270405f87458e8a256601381468557014415584cf108203ac4ac884285571a0c02882f7015a25642a78b230555256602380270d06195c17b89bf010226d407581090f4e133c420484380a20bdc0568cf1029121065dd846906da2302080c657137e05245ad8d9c812702b4028822105ee2104026884312b225942df809280f7166c03d4093833a013417b8e11099e0c2415d8d1101260404412899b8b36263a4b2ce11099e0674184881d17760aec0758149130a0bbc0d58083062633a24acc05105ee210c08780ad00fe07e4038836b119304cc0ce484380a2210405682f7009a153c617484180a20bdc056837900e2210402882f7015a16fc17b82bb1a2226fc04080470a9e1cfa420ce1105ee0aec2678e2b01d60bbc1898ce71915104670883090821188617b834d00e116fe014802b00fd153e08480dd028d04b62bd836d0259104640e8e1f1bb104b66d08b028173106c23140938bca336451c89fc80f710441ce4071821e2782028c07b00e201444178093111e02e4408812d05c30c3c449412d815a04b444584cf03de16241dc8661150e1baa10cc19108c904b6330842b1826220c2c981ef0b7d02e64478681015a02e46f180e312ca1a04087812c8173038c15d86810f7e198463e8b290d4e26fc351845103aa0f5404086df085a21a410c86211939024e038888900e220bc0498de71021024e15d80710f7e014444780ad0172222c2678bbb01d628d458a81d5177603ac0498142817320bc3de887f110a210c493407180e20b8405c40718172153c038477181be038c3d1407180e202e405f80510236210470b8e11099e386c663877090832b7c5918cc71bb602fc08d87719bb20f8420e844303de16245a18be91b46350419c822e80e302e40568683021e01c406f812d869a256a038c05100e206740568309119101c615d810f0d0602e405680dd137e01c205cc0b9199602e40568771017204b441e82bb099e20c441b8051108202b4164811b107630746ec841d13ca03ac4df893712b220d41b884370ea61d640a187130356312a4acc4cf0f6220c441b863b096612a41ac858712ce032c06d8bef1b1918ee20e8af1158504b605c80ad025a381205cc30900a202b408d80b90c76227422c82c912b226f421787a292b31d0c1be8ab68c7702e431d8959134d260604188e892b30c2c69787e302b226b40bd463b80a2256402884590576383c31d89bf198e133c05689d3130203ac5dd8dc29303274c34082bb137e370c4c08cf30e89260634084cf05762604013802b02860bd40d5831307d2087419f8b9b137618d43458bf893032ee447481d5028601246dd49599c1e0b2408d88571bb20f8422c8cc7099e386c6c88dd68c770aec4df885d13a6))) (q (q (ReplayFast.packedGroup 6 0x12bc4de410182360144438882d0fb62324080438180a20e0440749bd80a21f421c0c051070221ca3c7c9fb12da0d7c278c78f0b950e0602887d1028f03742784101820220b2056c0ad028e0e0405689bd10220c3c4a28892937b01441c08481091a02b4184880f10161eb440c8813103e205c18c84cf144a383448d8c8b137626b64f186350d161a344a482d487030e0444680ad16c10e060568381105e01444448811096e21943de887f110a26b4190831f137a220c243888b099e10745618dd90a0213fc22183c5037a05a46238bb3168a12846d486b2937b014443289ad063e0c8444488110f7a21fc44289fd037a26f24fec889102212dc3de887f110a14141fc89e18de626d606c8a67136a110a4dec6f3096e036455d8a67136b10846a149ad80a2222440884b710ca21fc442899b090e222c267841d158614044f18443003206f40d784529337220c4448a4110210e0605683811c0925c60da8db0870302b41c049658042008c169474397ba22821c0c3810632014408d874308b212441be88431c2d1d0e708848709e70c243a1438180a2283a056c381111a31341c0871f01590e06056848d090201442798865105e222c4b288830b26224c08d8885099e059c3de86851c4607bc34c85430a7a190c1c04965815a13cc4a2c66114e6212a279c0ad0902014427989450b3f20b441e8845099e167a4a2c8d9128a120418c82b11436133c504863f0d0a1a2c3468ddd0cc6238c63f891b08c618d4706894984020f740e38e0a928b12046e744f3815a038c21c894509e6073c6a7494580a202b424089270cc225142678a730d4e2a642dd8a090b1228824a2ca7310b1249e3308a73109102b6056888d00a221d441f88ed063222a446b82b1141a249c24388f701fe2c840f78a6d01b6114c14889eb045d249e2488923876e13c441949218a4a148c5a548fb92da153a056c051015a20bc47d882d063220ec1be8487107a0a1420848fb89220a0e10184f10f3d02b614180ad00a2219418f832111121ef44428167023622b41be84871116133c5dd82d111ba10742c481ef14da367c06d843f12da350246ec5011c3213fa278c2bf11b90a0e0568051063221c443688670f720c6c18e811b11f60df42438873099e10741418dd909e22eea47dc3190203040443848dd821601c22cfc685141102b602880ad110a21fc432888915aa22b41be8487111637641b887530eaa1e4c2cf48ad90fe22143de8927111102b602880ad0a8a22b41be848711ba21c43e788a1119e23ac2678a091c1a1a2c34689891236293410081c707b9237624388c891b732141b848c986fa1514028811b082221cc46987d3114a0e2e4c4820103fa0e2a456c051092223244388a0d15be03ac45687ae91931624028810102360ac44c48bdb040207f44628897117a0e2e0f78a6d0716032c06d829105260cf43738c3d043a338c26988c78d162932462c1ef06b229b4579853f0196036c25984a90c7a0d245bd8bee915b0afc038487783360cda080c7b910ce21b46c8886a815b014408d80ad06fa121c0808843042223ba421c2110821040608088f88fb721cc1418876815b014408d849108b2210c4a287db015a23ba3edc94500a2210c2488459023602b43ed88ad11b62d0c46348438f72219c436887110d625145a1484186be2b0c40dc3cf0a851d160ad817a8dd3023c5744663840a15f469d8daf1b022b72310c5d1001a1e5a30fc08d1491167e26789bb13c618d4345868d05aa1ddc1008b970be1153e1ac854315e614fc1e784a90c7a148c2928d810ebe1ad413a8725041d13c61b88b450ea61d640e387131895114e16a82d701fa30f2208c4591bba37644dd83e106e21a2c3468c210ea612cc3bb43dd9412278c31a868b17b60f9459a439186c214fa1c5c589067e08a411781b5038e080437986fd066b010c0088be885d314fc31e8a0885cf0d6442842ab8c921ab42aa4285899e20b441d83191412190416a8dd904af154431a4211899e386c4dd8c8b13c618fc49d846511f621c2080c11b0202121c439883d034b15f418c80ac820321ac41a8319128a02b6102893b1b5e24846c085570572278c01083e50bde0d1426981030e1a1c44606870705222e9a038c43310350146028886300e2372c6b7407180a201c447a40938df6010a038c07105ee014448388e711721f940568211012623fc080802f009a23341bb858706b228f4561838f0196036c25984b509520fdc5f789131222345429f81a50b2e1a7c0f2861e8423014444a8907061220a403882f70fce239c3f280ad0592046c48682ab11fe1074080802f009a23342bd836d08c62ab41c684d101d613dc1fc8443017e31940a287111972099c383410180a202b40388895061220a417b854f0f4101c60288895120e211c05683091052040403888ff04220c2441487e710c616240f782bb04ae1e8406e815907220c0a12bc37d083a15143f388e7117203ac5dd846709960dc43a98b791b9a2442108c8e711721f946c888cc80e31a04038410180a2225448383091052211c3f380ad121a218c080868304ae0844466804911d104060288895108e241c4868309105202b40808211119a095c02488630fce23a212bc847121a0844466837b112a218c18488290fce07bc4b68353073637342cf42118fca239c2be88b91685) (ReplayFast.packedGroup 6 0x283407589890f7a21fc44280850236222c2e98741096e0364142893112de006c491474185621ef443f88850d22105449180cb08420a144b889310a66192434583110e822d222e9c1f90562077c1048921111e174c44149ad867e1aac282438b8632133c1c58c4e91f3134c69848c9867e141413782108d5709ac10845d38b3227b2251c9230206081c500428387020c640288c7f050637741c588f910b10e2e18c88fb12ca133c27888c91236376431a81c706da09d435583dc85070e0461280eb04ae014414186510c96193c23a89e71a5a0c0a141ca7305050a6e0e3833f01221412141c45907023094075831911f631fc4b282b104ae0214110811b05360df442684a310ba15bc2908209082a248c065842101f22e541418649038e0e2c2e9441581b630a214dc31911f631fc61282e7109a21442c38971082a07cc14d48c98632133c2088dd90c6a278c2a882d484af014412b88c911120c2440e899b82a61eba464c25700a223244d6888b1be2266a4d6c051090e220c520899b9022054c3e0497181962ffa491c6f50dde1b9c388810300ce017c5fe8ce30d162d22490c7bd10fe221416380db0196161c1ac8af3124214fa464c8c909220df41c083190562286c12b80511bba23ec4b8893103e6248a4b8c31911f637741be82b11436036c491c8f909e2104448d81c713f123e670881530f4d232624384590702095c0428051061223240f988f918fe3094110811b1292248c065842114ed25261628b8c92470c6447d85870535232618c88fb18fe3094184848708b20ac416380db0196232447c48fb87ca0f8c31a48f9902e054c3cb48c98442046c2c3829b0eaf0d0c1a4853e85370c644b2875700ce017c26981b517fa282462d833f0d160a6c39c8b488eaf040c38687110e1e1b9c3ab820704120dcc37989eb14fd095e12b88568e3f133c4c4863502e615444e84173899e262431a81730aa2223a12bc38110960c6463f871f092221641be84cf1bb2095c208471f9096051e184880d028e1e7220ac58711f50e0602888650612203c056c84902a61f42042c085111a313405680850e3d02b6042883f00a221d420a808500a221d441f888d11da0be445488d7015a07bc498830901b620841c0892311ed15fe2bf836d17e523162678cb4834b2a9c5064185857e1f02042c1a5030a02143aec2e11021021604281a5128906160d2882f010a02b407181850e6e222c2278353023622144498685099e059c3de8e230b1207bc34c85428e6f051c3e041858cc2306c21686610d461a9c0c286de885f10bc1a74663916a1a143ae46258cba10b421781a1049e1a9c2ec82f283430c040d083068b3f17441e044f1899e0c6450486410c7e1a2c34682d51236118c31a850304ea15441facb330be218943cd83f50e150ba61e484f0834b014439b82e90b3e046c46c8319034a0c2c45a87e111c623f42678a09141a18fc345868d01fe383463f8463129237ca174c08505d2372c41542e9810a374c05680850e6e198c63e8dcb06a6216454c8589099e0ba2331c051124d069618c866303491cde39b88ad86160c2441381471029210e071889c8e6f02b404289c71ba51c5e6348c470d691aae31a86b70bd22e5c62344f3883a1084081428581962cda141c2b10c9231fc1058c46834306840b2417393123764675863482a7037415f8159095e0c1c125887702f5040615f81591a560032042c0ad00a20404442887f0f7a2194417888909e60a0c190831f050a133425b80d9136a110c38b86f3084206f40a98505010a05ca142c05110ca0a0c18f8321111212dc3de887f110a14040de89e0850722240b3805110ca1ef443f88850d561324267888b050a223c141899a8d5712dc35b89e30a0213fc31f868b0d1a0b540de81af0882080464044f382022224028882f10ca1ef443f8885015a046c2798321063e162435588dd099a1abc39b478f840a2a5239bc2b103de29b406580db087a1104324835f17dd1aae2c487bd10fe221425984a90c7707bc53680cb01b610fc5f7853e89e7222402888650f7a046c2c484f30992133c4458285111e0a0c462888289e7162444487bd10fe221435b89e30c7a1a2c16a82d703e208040fe84f301fa03fc37a8b4911b913ce4f182d701d634ec447888b094622b2108c09100da315439b829a82030c24108880b020202b440e831900a2046c56a8c25104603ac279837d0946210c40f43918a4215bc266896d06b20d7c1c586b5130e17ac3c7438b8d161aac6ac42858a4215cc1028daf01d611cc1b5855683e307c41c8428386ea2b8c07589bc8423040418c80510506084441b88310f6220ec41e84cf050a1044504868b0d1a262431d863504ea12cc5a4862512e2316a1c0c2b10632309407580ff028a114c0d58291067d0846141810100a2046c1c0831912ca377446788eb099e246c64589bb042238344d6438182020a0c08d83810715225e13a82d487030c64028811b06fa232442181a511f10a0e141810108b20c64056811b034a225c1c0867f06ea26f40758ae31326132432c89e30c6a2bb416a49bd8cfe0b4c16b81f90c82278c35a84c90bba2cb2251cae31326279c32e84a2912f04043ed811b071716241c5831912ca23123edc1470f5d0e2e18c8965112e22f41c54381828e1e92080c051101e0e0422c81010626)) (q (ReplayFast.packedGroup 6 0x24c419f89eb082a09a60ef826b13dd084640e8b6901d603540e28457103223e457d8ae10a0a140452984490026106c31f808b070a132470888171286275c677819c80e307241848051068e1e2c10882690ffa20ec42b81c514e6194417482fb10e20c641588c7f184a03dc19f81f901d623ac1448071017e29f2038c0710f5d0ba63278651119e1a444e989bf12d6020c029846d06260ba41e183e9094613240f28d37143e229a174c74305d1128e1e583e90f9e25b4267858711de23ac3ad88c085d3131c3bd86f10d161adc35a84d30bda1c1a134c269063231fc61288fb05d2071422b80d5067e27ac498826b00260e2e0ef89ee85d33094075831911f60144164838b05621fb43ff8a73082a194425181eb05d2248a251c931017e01c43fa4269895212cc1348411838a2e6406a8b6908ae0a4420a82c703d6104418e8b7f145e0e442998c950d5e1922208c0d5058e07ac20a81c517322da422b89eb072218fc6708b7e872301f451780450a661bec324868b0eed0a4632382b3056a01f451783610dce1bec386804500be2e0464a4269895212cc34880510fde1fb43f58d2714e619342c5831304d20b0416281f303d60a44174c0a70fe90a463fc8bef0dda1d7c34586b50c9217742f585a70876200c65e82171a3909a63fc84a909660a441348645082a25c45f742918ff210fc1ac82c70fee0e444f142698a7e25b42c3841110061fdc3ad87fe8423072402883470f1623e43ae821105920c6463f8c2505360a440e287fd050a0e2c134429191f22f7c4d6426985622f7c20a84a28423014447c82110fde0a44438421180a21d7447c8bdf03920d1c3c58691057626fc29b87fd1076215c0e289d30a0a14044b584c9054a29cc3278d3708da0c4c19f8269042207941478bbd127d09a60e2850511f22f7c464833f0d6a1aac10886410c7a1a2c1478269058e0ba40f180d1018615041e28d788a6f23e4028863b0522274c0288285057626fc3ae8bdf0d221fac539854f058a07cc0f58a3b0886112437a86ed0fee190c20e853706be1d643ff875f06de1d6c5fa88028a9f0a145ef8a670a9e02fc06d87f70fb606ac0ee85010106133c1c887ff16be1ac43ad87550dda200c1b785250ade154a3edcacf0fe90e4626783910ffe1d6c401463b8fda0a460e2845716d22bec5708013051707ac5bf41c9861201441a3878b04420bf40e487e9103a206440681c508ae035410e803900660a442598d2714e622cc328858914da1bac163828b0c822b6c39b83818d6a169c3af4291838a23e46ae87da839301441a381c907020a2c18c8c7f184a23ec1a3863b0ffa30e4536829101a22c9a31dc3470f1612cc25485890c750a2e3c587ef10e221b40e2845701aa00e401981ef05160b1a3edcafb1a8637521c0c8f917be0d1c1c0831918fe309414d8a6d015230f406880db0ff90e063f78db510e1072616481c907010a2e56d8dd516be134c4f141c980a20d1c11082fd0576072469381ef0b121cdc47d828b0e871a3426686b68393214c0e44347868e0d0c4508a2f0fe50a2e02886910e8607bc2c487cf0612131c145877b063a134c378868b0d6d1f3e1e5881a851716240f7878b05161c223a1c58903de01443c58691096612a45a187090b760a2c1f6831d09a606d430488c70d6d0726028878b04421fb442b884d1532035425984a903920b1c2c48cbf16761c241598d5f0dea2b6c3b28b5f0b4e1ad21c0c0510eba1e2c5ef874307011e2e01087cf16d21ea23aec68d099a35b435b438180a20e040f785890eba1f6c29f85430c860f24220878a8fb70d7c1e2878b8ffa0714282475d8b1207bc47c805104420bf434887091a4e0a2e15d85bf11d2020c145868b0b4e1ad439bc31306722fc2145c6e512be1e2c145831b17f62db42e547098b1207bc37585430a7a00645f78cbf01961ff21c0c7ed10ae2bec0f681e716d22b8447c8b7e807b00f461e40859b96218a028c08500a22254184882910c6054c3d041738bca315a042c051010a2234184882110b6054c419408582e602141c088930f7e210c3848737061e20446b58313089e12bc1a5473791161cdc3ae470991261204187888b102235ac18986b889e319844be43dd8b0e27a21c0c173128a0212141c4811389095e37a870880b717441278a1f04be0a9402d417382e6014412b81731159095e46c830b04ae23f20dfc367189105ce1418173010a01441848d97138e06fa141c173010a014424081bf837e095e26783190562286c6ee8c7f11f613c448d8c8b0c6a071c19e855104ea0f745a2858d18a506fe3308dc710b105ce0288927010b0214655808500a206fc449830f02e506fe46c88ad063237741c58dce82e7224c25a868510221ef4442811b1c46133c39b888a810b0e04042888902e6233c45087cf00a213c40df881d1336215a0b9c8eb06121f6c40e408585060e0412b8173062602146f8871e810b0a0c1c0825702e60c7c18982b10f7a21fc44280850442046c38f84b701b20a14498896f16de110c00d863f0c8607ac1af853912461bd437686e705b21d943968723048e083c2d6c5eb0b591c7e35c88108ba715bc52e454f8b0e2bca0b9c7bd10fe221404282210236262450685d3099e37c46ec89bb01fe18d438f81730aa21a2c13a88830ad623745a487290a9e1d060ef820e8ba7) (q (ReplayFast.packedGroup 6 0xce45cf82bb063a0c6c18c83130e3e13d40f78c6f03f2059412983a30b761a9c325873705ea00a4095898287472d746de425383f22e7c4268b790746094c2dd86a70c960bd4075810f10b213545dd425384a629620b2c2bb0606204c4068b79160e126417985d90d4e192c17a810d0212059243dc2fd075e07e4637422d803e008c3d882930b1e08b23f0c6150c2e0f241ff476d80520454040422f809a0bdc15d89d30606251c3b68ca9016a059404084a51395055638f84f5045e0c2c3f088b511c6243c35780d502aa248c184840992421adc5c288c882ab1f8c38f8313063221ec15d8309104e269c19d8b0708ae0554017805913a623a447282a5081202924d6c0d50676048a4cdcc0d05ad1abe185871f100e22740eb8b251546205226cc63502e6190434682d708c21362099c5e5062618f4357855519a604ca4c4c29f0101249e3f688d110b1248e0e08d848fb7353c3ed422f8e3e13d418588450fc222d4471890f05260c2447c833f045e03540d881c111922486345868d0521232635a86b70bd22e42117c8450fc2238c45a858f0612209c38f88f9100e2c94149833f035613d4490868b0d1a0a4406d80cb058a08a4117802f13d6232443d871d0316061c4f288fd090a2c2238ec3e7039607ec376871c852318fc14849218e3e23e4149833f11c60c2427a86b516fa17a41f38a8891f31f8447188b5061223e406a846b975a0cec5af846b15b62eda47cc31910f60aec1898827100e075c4308b07164a23e2463c8c701ba003a47cca3102a90f9e00f83e68b071a0c50e40c586b2160c65e853b018a034c5f7473d83621cf2310c62110a123ae21a8d3682f30bfc0bc48dd83622f3a223c533088d23264c48d3f1419231e0bd88c182b2003a457c343069214ea456c8e502f905566a38bc0822304440aa80bc908732ec223481b952e30023c5c48f15651db62478947028a052c0868436868b0d141a485528ebb10745a3475b8d02295239ec1c10e0506660ac81991a0e02f402c843502011c7e354843900e117b612d83048947006c224446b81a6128a200c03f0b2608ba148cb9314e109e613589288273056c572830280e301c402887f1111a222414881391126035425a868504f214e4224413980a222343f8813911250fb63858b3d0eda26da148c071111a222402883ed0bda0a4418987f10eb6100425b871e8803223406a84491aba006c200873d08d51d6e0f785ec8e1309cc2aa43ed80e217b4148888903de182436f8313111a1c2425b88110d460fb432883031a8a212c0ad873b8bb221a2384c0510fe2223406a8885088611246ae8a530836006c445873d102206ec09181290a0a294428080eb03220ff444184c90d62275c4a1888f04e633622f6c0711112014444687f101aa2bec25b82c70c8e1c245174311896e299a148c071111217b4148875b1122223425b881103ca1a443df87bd10fe01443f881eb03e6212c18885d50a6e1cec43286ed01de28323adc0510fe2223406a84491aba006c0f7840103761d6c408440188921414094808b173a0e1420080450dfe1db23adc01b0e7b1a443de887f02ce07ac004429180e2223444480510fe217b414886090dbe1a4435285bb0582223425b84b300a21fc406a8b6f10fe22142c08311197a1cf4299843b196e1bc2148c0d516de1ef443f88850886294c20d863f11161adc35a89870992134c2f485e1111e0fd428281c3180e0a44441812501d6275a2f6c071111201443f885ed11191c2634887bd10fe1aae188873b0c770d8456d45ed81aa1ef443f8afb058e24c4320864705660ad44f189bb145e134c27c8457024600544fb458b992a049a2a7cadb0852192229bc8e9055224fa251c033025111b63768779098910463ec89cd02020ef21c0c5d1049e097a148c01301aa110c224863f083e1ad42f48c6903de0d544a1426986be1122113c4b307e614120e4c6a70bb217446d3815b02fa096c45787f480e301c4655807100a233fc18580d5120a22d43f088e3038a290c09482910582004c0e4831905aa35a44f582688393071406a8129061622d43f088e305222dbc52181c9063a0c6c11384b303de1042113c01301aa2b84224850516fe0e1404581e71285072618580d516de071409488e30fc222d46b48227039212cc20841c981aa2dbc0e28ae111f218fc0e4429181aa2dbc0e28129148624c457d82c7096619041488709007200cc56d8b5f07010e4602280ed1af9087632382b3056a01f4108c6e70df601120e4c8c90d6901c603888ed00a2200406a88a911ae1a44184882110b60724539821103ca0b040f981eb03de20fc10e82fb10ea0c6463f8c2503f20ba40e089ef04ea1ad431a863f0d162ea2174c129188a0cfa10ec1ef107e07cc0f280d50fb222a446b88e912ba020c1528a1f127e16ec2ec85d5139a240c24c815b0b0205f465e81ab08760f2c1c881288423208406a87d90fae22a446b8931058e21d4320864711d22e54517808306c22b6c3bc8b5f098a126c35b41c980a2200406a87d71152357457d8ae114a6112431f841f0036072443a8c7f184a03cc50481df1711072642d830910421f643eb88a911ae014440088e9010607ac376878316be1adc5c284d880e301441a3878b0612072403887e9103a20640e2845716d2035410e82110966104418c82b118fe) (ReplayFast.packedGroup 6 0x182415d822f12122e7c490820303ee208a117c681042e0bd2101c5e516e6185c0458b90839301d406a8b65023610e41a3831905fa0724436846b1059072608d831305760c0418183af04fa2c0417780eb1359063e1a1834912e9059603a8b65171a01d4332892311f61c7c27a80ad0d2210220a9c5b70a5904ce3388c1714c904c62418378815b1824332815480eb199403a4093886e0e5a03ac5810c12072438f8165015a1aa40998075012613d44b288fb031e0a5c14782b10eae31fc0fc8203045e054c1a08131032603fc35b86350f4e18f42ee85e50c1a14ec3d283590ace1e5a117c1f90eae08bc0c980ff0d6e18d442c863d0bba1794306885d0ace0b9c29d422f909a1d5c15888fb12ca04c20e5c1df1261063e304815502661c7c27a8309015a072447d8691067e061c0c780610bd2072c35a86150c2e1c6c390868b0d1a0f243b98765098a2f720c7c60902661c7c27a83090d52055403a8093052202b40c388fb12ca05940c786e907ce16ec30b86a70bba19343258c7f03f2080c1178153069a15a43d2422f90ba0ccc2b4856706d621441738388840720ac0a9879e83931604056871f0c1204cc184809318fe1d5c15884f503920a5c14781f91016204c3d688190262064c07f86b70c6a207c31e85dd0bca1834411853b0ace0d6440b41c9815a1c7c304815502660c24049880b18fe07e4409881909ea0cfc0c38b6b045e13d41488823030e1eb440c818f0dd20f9c2dd86170bba1a9c326864b0ad20ccc1b58375102e0d641c4416581261fac056871f0c1204cc27a858105621d5c63f81f903920a5c1478165032603fc35b86350ffe18f42ee85e50c1a200c29d856706b21fda0b2c5810fe61fe43d4813180da1c2c38387270f121c440b284f3041e00140ef81e10206210409841c9815a1c7c304815502660c2404987e90fda1fac63f81f90b021fcc3fc84f5067e2dac0d5818705220724401864d0c96080c117c0610bd2072c35a86150e361a345e342038ff21ea437483e70c2e17742b085690b320dac1c687f6831f061c3748618815b1aa403a8309101e02b43f7409386121824099818f0b1e25940494187830e2df432082d6831f1824184807502661ee42c78092831b063c0c689e305ad05ce1af85c5108505962f284d9130d01d638f860902aa04cc0b2830904060bdc354858111f608bc14b828f02e601d44e982f113821f6c3408217103616fc06e8351069a0ef461142f19bd6208a03ac28905760bdc42e87b5109a1a0410b82f100ea03ac087804710b208ec5dd84d703ca13546ba417391f61a4427a85e5068a05ca117c71f0c1205540b28309040604cc2c0833f05760bdc34884f50c121aa447d8291045e270437b89d30fb61a0410b881b0b7e0bc406e810f06a20ef430383328fb71f740408d01152d1bde15d82f710ba2134340821705e201d4075810f0106216420e8bbb09ae2dac26a8ba903960b145bc871a852323ec2f289870c2e18541a286350d161a341e4808f03161bda117c2bb05ee208c34082171bd20bc2101c6090b02080a0b2c5810c12055418487e90e3e1fcc3fc869109ea04cc0b2822f052e0a3c3f689d302e6200c10b89770c7a1a2c3468291017e0b143ed853f11ca0d6456587c685231fcc3fc8691052125de3f484f50d6a1adc2ee860d12ee02fc16287db148a239456587f692ef1ea46a987f70ace1ffc26b8b9082e71794290898702e618d4345868d05220b1429e8b4d0b8a25da31cc41d0c7126d606d8d7e844b161c1124075857601d22b9c6750ae524de2cc893687a70f4c35243ed97be0fb231cc63917a51c5e47d8716843b007c10e41a581660692229c67708a526864b289f892431a1449043f587ca0fd24c1cb9915a115fe339857e930318e4713486f8cc221ba4bbc02517d51ba61ef86e880b70ed402d41738cda05ca3c7c34917dd01d667980748ae715cc3c7466f8cde37624a3c2bb16b524de2438a14924f02cc5424111857a04423c5c1db0f151d76339875c919300945a2487b8ce6298a41cc67d140d1d5e0598a0c8e6f0aec49b471d8cf636e231bc67d1b11189e33e8626820b19e408243a3857620e2172c5d51a71094e1eb8366843709f410d422f8fd21a443f6863706521c7c3fc87f30f5213d419f81ab03921f6c326864b017e08bc401821712421ad45be85dd0bd215a4574802d130108be27a8921130d080e184813302ca08b411780931016296c4748203152d024e0f78757012508be0998309045a20ac426809385260cfc47d871f09ea07bc6378a8913d608bc163841501961c745be863d0d1a14fc5bc8359012508be3208645056a2df40f8871c82cb1c7c27a87a90ff21fa43f58293067e06ac3f689d30fb62bfc05f8a89058e27ac32086b516fa17a4574413386260c641848a8f02ca0c240aa858106260aec38f84f5067218dc17b88d116161d6c11784af137e04cc4d0825282670aec189863705ee1d6c348892710ba2dac20e852102662dcc32482c3175108be15d82f70eb62c2c468880d1046207c6308e1f091e08ba129c1d711d2011c54b8053014a2c8c20787a514be1e5a0b2c309062605544bb8313057616041168303067221ec0b2833905760c4c5448c6f011607e430b86190d6216ec353864b05ea03ac087810905c9059619c8b9f063a0c6c5af87030e4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317429e431d82b212bc080832f07910bd6040892b19c904c6327864b08f604c423a42ed8906272a03ec6770639018619682ec8063055408d8313061600c448987e700c2116420e85cb0ca2192c193887d061220a443182f51a8e257458388e9145e01f469083531ba223322e5c30900620554030833b0616244c189882901aa1a9c09188630ba2176407b8d210b9621f217acd4706060c046a2819f1a420bd42ec8c2a864f018407b89ac80c3055401887e7062601843288301061220a44318d47095e093c1d88d2080c300c40aa830b1226018447f83091052218c53985d10bb21f2469040618062055418586a7122500c619d80d5006202cc0aa89c706260c2422b812312ce00bc07580f706a6018433e84590872046c15d88c70c6e08d41bd81f9064e1c744128823147a336440b85dd07320e6c36886cb0a16124a193c609051b1b4c306406181aa02cc4b38015023610e41a383090672107445688eb02aa271c189886d101e21241778879122a1ba436a8875064e018413b828d043a2f0c30a46e98d4a1a8c68d85d90dd10bbe3698b3e846b0bbc17a823505f91c76537862705fa18dc10982bb0cfa27046a3869d0ef21b44119c6cb0daa13ba018c33b062600c470884af0f4d00c60aa89c701aa10e408d87d906720c245d089b708ae0d1c5b7831313ae048c07588a50cf6046c018880f104a203446386270c6e1c6415d8b0f160e274c3028823046208cc368871d0aea179c27682f30b76020402b826480630c4c4eb867b095e00c415d87d08063046c189812301d612bc01882670f3a1f4434ec301049e0c0c0ab84af118e189c31b8719161e1814118823301021b2c49f869d0e7d00c618983031732229450b8b3b00622792460c8790576230418149b78fb22e841848339062605544e389cf0cf6035418a8317121224c422b8b6f03de004c4eb89e112c227e432889fd136e250c2c089bc93fb2af442f49f9862e0c5418989e5134927864f0882493cb23044f0c9b712860ff42c0853093af19ec30486d30d9a1b2c27485f916721a923ecc313138e273c184882110b61f643288e0112c210423ecc7d906020c0c127815b02b20ec44e649b798b600ec4db49d185fa0bba4e3c89d06160c4c61349c587fa1412298c6170a06177429843278676285c19383fd13ea1d1c28285bd169126fe51586a6937b2a1c4fa49b7963a136a4d7ce0112e9267e2da82810c0925d61e08974933b1b543514977883e110a4bac00d0e7d258627487868e5f01b439787070f0a1bcc37e812916de258426d824718b6000402249618e0e1e145b78129171a136c2818c5b12860054222863f0c863342484c8d7069307145cc4269896609a2154c40b05520d2247cc3e3108523ae22c8dda918f0aec11782fd0c4d22b60ca8218914b06245d7478d91a61e32421c3e118a2234a40dc66918a11f6e25289608fa7177456947a98cfa2b4c4f889608f1b22943e9895e8ef316d46154249849236b239ec8291042209441185f7103d1c865bd868511c516ce3c7853e898b1b64351446d84ea1cf21f3c69908910b960bf817b00a624920aac3090cca1c7c27a80ad0872046c0aa869101aa0d1c5b282e511be209442f892107ce2ef40ad846d06260c644cf830287cf209427a811b08720d1c06a88df12421a44353865111820c0c183824b001e002c472817d06260164236810085cb046c21c834701aa1a4427a86650db216dc40688530d4a1a8c4908d4d0ca22ce46a3815b062611b20aac5b30cca1c7c27a8439023605544d38ccb01aa0c2c44e834716ca238c49083e705ca056c23683130632351c15d88d888db126408d8439068e035435b8cc5145e2b845ca8ba906c213142918c770ef10f9e27a811b08720d1c06a88e312421f8c40a82bf02b211b435b83131a8e0c141f389de88db0a9c40a80a701aa13245c1846d03ca097c513824f11d62f02236c11b08720d1c06a8a67058e191c1598a2f172a0d8423645cb8576351a2d9c2210cca1c7c27a80ad0872046c2d9869101aa0d1c5b286af0d4a1b642c48d771abe307c53382c70dd60d7c56d87790f1a13141d585ca8d5f16ec2c48bb08b67199438f84f50616238c45a858901aa07bc47c8c1f1242299c37586b50d6e10ec2d38ba884fb16cc13e87fd061220740eb8dc915461eba2dbc6d9167d09f638d85b70b661c843d4830910361f6c20686af101609f4406481b8db224d43ffc3590b0e08943f5c2c519791ea636c83090f521f6c3578b3f10191f6e36c8b3f10a11ea60f78789926a0892390c5b3015a1c6c184882503ae231a38dc5b7015a16cc40286d9167e1fb237bc00b0fe91ba63288d4716a91abe36c89ae8c1b353435285d51672351c40645bf86121fa22dbc6650d5d16ce33286a900a21c7c3fe457785aa0b5c105820913dd13662678c0e88d7217408087a4881316cc18343e784960f2602c88ac82f3014c0bc8b1e875f149c2a9431d81ee0c721c4c0b300e10d262eb8632868b0384419431d990e299218dc451089a03841a542f188461192148c49b0846118a13ec59b1339080e2f285770aa507de02081eb1af900f601b803c839303843fa4165804a008c2ab40ad80ea0c2405680d502c902b633280750e3e0c24056811b08720c4c18c831d063603541a38b6503920ce419d812308ae03ac54784f50d22) (ReplayFast.packedGroup 6 0x198443186a70bb217443a0473b8e76212a3ecc48909ea10b44bc89630daa1f9c3308309063620a23a0c3c1001a0d2c1a7844c8447088c3a047d78992323a3e4c03b19191ea60668d288e77174439d446783ca25cc12243cd81ee19ac2c481ef14da030c06882d903fa0814373875306e2119c321853d079a14fa17ac92b05ea1b343c3c1a306051dae1028daf0ae60b6413b8c888ed30e2444a473d8d0e170434d472f8e9e1daa38ec301133e1b2a38dc4cf08d11a7635786a90d391abe38d87fc8d3b1fb46e58cfe80c319f403045f3957e0e621d7c5df075d14de33c8d1288f316046b343bf818a1f0212cc2590cc21f04070889c84b3212c3e080b5016e038444e830704b21a9a1d9c3b3077e176a236c2730649104623e8c48872310745dd846301fa236a1c5c46508c603fc464431d8d6618d41368c4685db03843e040c581c2031216dcc5b05b62942174c85702ce071433086910cca214c42686a70b961264216815b1a6e132428083e9098e1dec378868b14121adc4248313155d0aa61ac8587147e032c06d86e915e50a362cb8a92846b19e411a42798052256211ac5650ad217ec2d14231842a359210ec56f0f4906e619d8aea8363064c3ab419983b601420bcc66906da15ec2ab415583122c42098c3cb0a7504761f28d490be503b63068924818b0afc0cc409b8136262411e40bb8caa1152018c155017622e43f388e700620354184882910c60314110831d10fa03b40e28b9b12221abc0fa853681db00c40aa80bb1ade218c0628b8701aa22e447387e5120e16dc48881ef18ea16046af8b9b05260b1c56d876b11ba2fec3f040c582aa02ec431830910521f9c42380ed11d204740e28155017635bc1848863108e20a43f380ed11d204745b482a50106035445c88e70fca00c419f8457026224fc2dd85d51222160465e8d55051e1bac3978361018904c606a88b903ca0b1c323821d002a28ba08ec82900a6241c0ec8ac681db02ec0aa88631ade035445c88e70fca00c443e82b1023a06c40e081c5067a241c2db80ed1221047608d82fb02aa02ec43e80d500620ba2069c1f3193d03160f58390817705e4062867d05760cb418180bb01a62d5c11a8dfc81a702ec0e280c502aa0cb40bc811b095e034c30481b9139e20ca05dc15502f2031415d832d06062c3c33e8031023604746fe89d3160e02ec0988b9b046a0c24410880b067e2da414480eb0c4e18dc11782310c0a2b4c3d481a3010227c44ef805708f108d636a8b6319921b344ef87da8177274c15d832d060619f436986cd094a068c3ed808113be02ec11a82a8823b031419682bb0cfa05540bc811b01a6182413c89d3023a1a7213cc0c5065a38220dcc2bb065a0c0c0cf871c81a7031415d832d02f20b2406982ef1181047606a8a7881a7059c146885e818b055401880c501a606e40d881c1038a0cf440987ad1032203c08e80d51922262c158820b01da1cf2069c0c501a609e41848031067e0a3c49187c9101d09e60628dfd02f20bbc098c3091049034e062803101a60cfc491828f061204764098819101e1d5c15880d5131624c420a838a81a705e436a80c500621a8c184880f104a04c43ab40c5806203140d881c1038a0cf406988751152235c3eb80d519220ac418e893110b623dc41f81e512c21044513890301db2f0c13c40d3818a00c40bc81b10382071419e86d5133a1a9432785bb0e7e03b406987ff01aa25945c6827881a70cf40e281c1036200c4424866b12ca16045cf88af0c2a0bb4069811d05a6266c23640ed977a03b213cc58105d903b642f8afd0c9e1da442d40c582360bec0bc803102aa0cfc5d082790c122e6c491828f0f0e1f64433886d122a035422b8123018a193c3ff88750e5e03b40c98c5b0a06184465e86eb002a07ac108472f96de2e8438087030e5e1be45bc8a3d002601123ffc6d50e7e2d8c68d8b54818b048c4ce8e0110ea031407a887312c21a9c2e88b54818b2dbc113886d10ce2e84380872f0df21a9c4b385bb002a031402247d980622e6c0bc87c90daa26743528b630c9e346c2dd873f001a1dfc06a875708ae24c43ff80f3194d1f265d080310872046c48480d50eae115c4c58931068e03cc07781df002624ca3c3c031109220ac06a82e884f32e84018833f0f0e21e445888df04f11e1e0bc82ef0f0d09e63ab845713160c7407989eb04f11e1e0bc885f15fa193c3b488490f0e360c4154787921203541108ba100620cfc091812901e627ac494826b13151da636986a50e7e172a0bcc179113904c607580f7103e17dc09846e9896612a421f85b285db18643358d55197a2e74374417982360c2c47188b502f2332c17e82ed120a0c7446c8c990c4d0bb608d817905fa332c18587e3117e03543b482bb065a274c474862706062394075819f09c60bb451188ca8ed305e4665830b116a238c46c831d85620354059831d03da24c218ec031170e2f420bcc30b02f224140e28a8d01aa00c408d88d905f60ba64c5893103f20794174417986162a3418588bf01aa00c421c88d90ed21f8c198832f0236324449888fd03ca138c3c38179063a039a3b4c30b184d1cfe26f8d368263138c09841798102239415281788dd329641b083ff05aa30343b4460d82fe02540bd4281865e0c0414086d08b972ef459c85cd10bd0f26369897e864f)) (q (ReplayFast.packedGroup 6 0x17743ee88c91a0a343c2cc87b280bb077405f805d098a19ac07486f7001620cc3e5801d01ce0ac413c86a904f61f5407b818b19220b64092812304e6021c1eec1c5064909ee33d83dc84f30174262866b01d21bdc00588330fce09e43ea83dd0c9609ea0eec05d01d21bdc0058833005a00a40ee87d508e6132428081ab03761e8c1ee867b1bf50f7601680290016256c23b87af08362b820eec05d098a03a437b800b106601e403b806f01ee07744b587bf038a255409385050116131407b81c50246049c008800b0f42246c33587c30f960ac464880c305b20c5461e830b12861f8c528866115fa1f7a1b4c0d1185109e6262866b192203dc15882d904e61f0c00e84cf0e360c844aa84ff08ca070c31f8423181215441fa88c906fe0f720eec0e90dee017406a8a5280bb131433580e90dee002c41983690faa09e405f85490b66017432a845103b916ce3ea83d79922131202ec00b106603a437b84c50cd60da43ea854904f202fc02e897d03bb03543d7405d801620cc07486f7098a19ac1b487d50a9209e405f806f03ba0f5c2d981810d4e0f641e085d100b916ce00580cd0f450f5e0058833098a03a437b866b06d21f5413c80bf00ee13bc0ee831300f201bc3f184bd096a1e8c4b587c1089e0c643d086cd0da21b842fc818107ae0f020eec0e900ee01bc0ee4549898a19ac13c80bf01ee01e403b806f0f861f2c00e800b0ca203544b58661089e1f8c1a982b11922033406880c3097212ac3c782d906261e8c3ce8d470602093c1e083650f8e161c2d9853b03be170444c4369805a00a41b4864b0c9e11da1b4c00b033a09ee016802908e61324262895b189219fc33d835300e21f9c4f38bcb1536278c35b86350fc60b5431e86a70a9216ec29d4279898a19ac00580f703160494091808709f2119448c8647084a0b6413989310026077c58c42558c9611420a1c0f316cd03a60058833098a19ac013802904f61ebc12a8143029202fc0748b6f04f212d43f1859f06d201422cfc8a9098909e613d800b004e00a412a8143017e052426287af0cd600b452984430faa106c457867b0e3e1f9a12ac00b04f61ebc419802d004e00a40d582550a02141426483ef08e61f545618353072e0d643e3425584aa09e4262800b04f61ebc419866b059212dc25984b509521e8c3f1805105f20da421f800b0f5e036c065802d004e1f2c00e82c50b660aa42b5897b0f8d0da6262800b04f61ebc037802d004e24c40f2879d05de1f7c2bf87c712f608e452b836908320e5a2bfc7c30f9600741ac8d5512e2034c5bb425583561314005827b0056009c05f80e9026e24c40ba87ff03ca1f043ce88a904760a2419f831304aa269213dc00b0afe002c07187ff04f613c43ce865d0caa1e922bfc8ef0f4513163dd84c500161f04701859f0fc601bc03c8077001600a401587c10f561bdc018896b0cc218dc2bf859f0fc601bc03c807700160aec3e087ab0dee00c44b586610d4e25e43ce87a5085a056c69b83070a1e096c6a847ab805200ac31b87e700161f04332802700a2223c24583090f46075c4d9459f8d221ffa262c7bb005200ac31b800b0d021eac18987c111861f9c00587c100e2195432588ef0f4615fc44784c519b61f7c2f2863509921e7469b8e010b3d23be00588eb86121f02447c00b10bb1ebc401c03104f91eae3dd88030f560aec00587c11c06002c3e0806f00f201dc018896b0ffe094603c8cdb0602351c6a2825107811eae014802b0c6e1f9c00587ab0f820c243d18d1f04f9200e3dd8029005618dc32587ff0aff29cc3db419d8f5e00c43df407180e2223a08bc301060a0afc3ed4071833a217408b80711202075c680818102f601642bf41179006045c47743e781aa0d641f38d54918b162449a86ea822f35c408b48238a6610ec32440719ae201c4477811791ee208c47587dd1216198442e887519b6380408b47a58cc226bc18ec5d119b504e62dd8cda80e310e4038890d11ee208c47581391a0e1e920d7c6f3127e257a09ac3f7195e231426784bb0a0604d40d78c69063a185a475c8fd11d623bc6808803900600c44474071816613d43548070927f034c5b8493389fa185a484c0d30ebd241e634831d0c29240e2438ab091fb208c47bc309111d23ae447819d01c21e9217ac6510c960bd22a7c42b09021142235c0b30a9d04e642e87dd00a60164235892b0271239637f879a8d3f1b4c34f48db8d1212ac34d418b81e6048c452818b1231231e1b888c90ea6080464141ad81e606b409141178ba2045a35cc5bb133112461bd8399092115fe0ad846a8ab31984262452788ca118c07888da806f164c334820506da15fc0bc8a9d0ab2134432285290a4e360416c827701fa00da176c097112503b60f7858911261ae43f888d711120bb4463858903de235c44482ed0b1207bc46b88890f7e228c3e0815901d9235e06a8afb0d321baa35cc0b30f7e232c0eb8b4f00a20cbc35c48cb962a231e0bd81590f8123060268599048101ee02682f7021e01ec65848b58d2222fa04bc691012e22fa458c0b3086211c450884e900a122be09e812b08ed22b61eb83689153037405f8a6d0f3d042e219810b08ed00de6b1895f0e060fc43738037071921d60ad8ae505c9219e3258a82907f0d944b447ff91861efa3f0c1f913151f6624487d91356) (ReplayFast.packedGroup 6 0x11ee58d807088e72b24038446d992601c2082c10500e1116e2fb8070889724dc0384333866601c21f5cae300e10f761f5807087af159c03843c994ea01c21e0c99700e10e6664e8070872b32840384393992e01c21bdcc0500e10de6550807086eb26440384337952601c218eca9f00e10be64f680708597264c0384215842a01c2156c55d00e10a6e1ba807084a317f403842398c0601c211bc60100e1085e10b8070846b156c038421f8cf201c210ec67f00e108462cb807083eb166403841dd8a8a16820cec68100e1062e2ca8070829b151410f413f8a8a1812074c5451581039e2b480708117158c03840798ac201c203bc56500e101be2af807080bb17ec03840378a8a14b2016c52b00e100ae2a2837a804f15142ce401d8a8a0de2005c4c50cd600743df803700ba002c3ff879d0b6e009c36a899d16c6193c39f83c0804f1f7c26282b1059201e403b802d00561f0c3e587e7066e181c18c888f004e094437b865b0cae0da449185690aee01c202ec7bf001601743f387ff111e0c743ce405d803a002c3ff86d51a361e7201bc7bf0016380a013c48b01c6009a014c6511865009e01380291385007600588eb003a1ffa019c30b0f81007600587a30066017403780bf027a00742cf800b0f8220cc26280330cd6014449881e50f3a022c0da81c7056200dc3d78b6f00ba00ac3e187cb05de1f7c20a857f0f8e121c46087d5134201c2045c02b004e0cfc073828904761eca00ec00b0f8200cc262866b106602fc3ce893103ca00dc3d78b6f00ba04f4028802b0f86007418b833905de1f7c2cf85810afe1f1c24388c10faa01c44b385390bcd01be00587a30f6e0174019808b027e06ac262800b10661f0401b87af0056009c3e5801d00de08840a6875713160cfc13582890476090c0f2856b1262036c06586e901d20a6c5fe8928829b00cc037805d011604fc0d584c50cd6002c41987c100a200dc3d7802b004e0c4c18a82ef0fbe0534328864b06060c046a38177049e16041e085d901d207941628a5704822dbc144857f0a621f1c1f7839507b503a62c084c50562002c01b87af10661054113803300ba1f0c3e5801d12622dc415480cb0dd21f1c2828501090e0ff463d87d480df00cc04581ab098a19ac00587c100a201e403787b301ce0c4c17782ad01d20536700814d0782056c35385ed02fd05362e886a681d319441808d4703ea093c52b83c081cf1314016802b15aa2e6c3ee87df0cf217ec0a683c8811713141648033004e00a40a082f90f6e00cc01380290282022c262866b00a200dc02e806f005a00ac1778181115a016420c8745078217440828381049e1a9c11c864d0ca2192c32784910b7233d4180408b8066009c0148141098a19ac005883300a200dc3d787cb003a079404582371262036c065879d05521f1c177803300ba121c3ea800b106600dc3d7806f005a009c3e5801d0fbe16043748ac306a60e6451884188117131416482f8806f00cc262866b00a2002c02e84810faa12343e38833005a00ac3e187cb003a022c3d980370fba1e743ff86610792336c11a87df0b7607bc28f858481171ffc01984c50cd60144005805d091a1f1c419802b004e19843538afd0b761f7c1fb858d0c320a243ce85d10bb20f041b38a13017e04f453d893080671bdc005819d00661f5402e847f0f8e10ac045800b10661ffc66d85bb01ce1f7c2ea87b681cf00b40148c5b099211ec33f867b00e227643f3408b801620cc37b81c50f7d00ce262866b0dee017400588330f96007422c80f7092a039c01980bf0316048c0e181c50562324423682d88067002c262866b10661bdc02e8459092a039c24980f701d2119401981270386134426280f70cd60f5c045821105b1022e15884c48067131437b8c91001620cc262866b0dee03dc02e8459092a124c074846509961344264891f01ce1e8421c837d0f860074189808b0fba0dc433c87530eaa1b443a685dd0bf61f7c0ee87b31a1e00cc46341dd86fa00b401587c30f9616642b2851f0b022ddc1c9853b0c260f141b1408b801620cc262866b0dee03dc02e8459092a124c074846509a2132448f80e70f421f0c3e581dd0ed60e4c54287b30a420c4c1be84c50f9609cc1658551128619240e180890116141430b87df0b3608741a9844b0a7616ec349869f0fc5087601680270732087405dc64b01750876366861d0da10776262866b0a962a12074c4c50cd6002c41980e70f420df407b841b0c8e109453282d90626077426484d108b60f740e18123024e0044044808b0a0a03a40388209043a190c20d87cb003a310c2ee86d10c9611541a989e90a760f3c5f640e980ba03a42ee85fb1a6a1f7a1eec273098a1f0c3e5801d0e021be41088123024e004461e804484231f2c139801d07b90776262866b0c8e299407b82d904e6108c21286430836002c41980e70f420df423481dd040a082413d821116320e4c0688124872713140088013126108463e1801d114a0554008821084f7070c2c5427993f6006c29d41dd84e60df402e800b10661f0c3e587dd06e21d643aa872901d217ec3ef81dd041e077c2c08b770a7907763aa875904e613143e187cb003a343c0fe86f30dea00cc0aa40e98cf200ac6828393072a125a073c37d098a03dc26784d90e36119418f83210c8e18fc16c8c090aa2))) (q (q (ReplayFast.packedGroup 6 0x18a034c40d0c65018e03180b91179018e442837b087200c413e888504c620dc1bd80310ff20ea4031806b00d20e841d383e10f1a239c243821d053622c41f283df10a60a8c5de88df00a217ea1f0c3e307c2206a2bbcbd7120d0e4633b8390871719d42bb412d8cda04b20dcc677071506260c481b8855302e415441878312061a2acc0b91b210836011820c831b19c40c6451d8ce62d1a101c66d0405042e243810a89eb13d436e449589ea125228dc4f50dbd146627a86e0883313d420c44ef89ea13ba1a2c51b0689145628a83448a2f14641a245138a2e0d12288c5130689143e28e834483b7076c1a241d183a20d120e9c1d30689137626e834488fb11f41a2450d8a220d12242c4850689120e2418344891f123c1a245078a0e0d12209c4130689142e2868344881f103c1a2440d881a0d12272c4e506891426287834489cf142c1a244e389ce0d12270c4e10689137e26f83448917138c1a24407880e0d12244c6d70689075e0eb834483b307641a2447b8a120d12239c48b0689116e36c834488231b541a2439389120d121bdc8cf110a1984131883707ca0f7c15188df06931a8c028c6d30db20142151c2931a69098e1318345016602e445e82a30d3a12342438718854702e445e80b304c60d1444283490ff20134217805107ca0f7c151837b11be160430985bb03ea0f8c66d88cf12f60a6c421437b872a1b4c239856485470f941ef82891a6a237c1ca83310545098e21780b9117a0f8c1f080b304c6221423d8b7b10da18fc23188d309060dec3bf4337843a0a6c03b4263817222f43ec88cf07c60f84131881b11a5098e05c88bd0fb2233c44280310ff2239c36a84e3139e1e2c2b240b9817216345eb85bb04c61044467426387c20f7c13140b9866e0d1405c883706fa10bc46f82110ab2239c02e86d7125a116c1bb808b042a0e4c0404559817220dc46f8337068a0f8c1f080b30e42221423d886d16f623ec31f831308c6234c46887f900621564467433789ea0cdc3548050866f161c19b835307c20f7c1c343378dee233c1f283df0b0e0cdc46f86130b7610462e18cdb11c50cde1f1842f017220dc10888e70dee233c1be83e1016622141a487f90822234c1bb8463066e106c326871c8def0f841ef858704c502e61f083df0b261c6c3fc838701720d6446740b981660d4c38f834501721bda38fc0b307c60f8420888d308c6106c38f88e30cc21c761f183df09fe2e640b7871d08a91c7e1f083e30166104446984630c860f7c27f81ef0d3214f2208c3e307be120420888e309fe12f4227871d81c62062208c4810cc2312205cc66107c60f84245841111a602e4226471b8b262f8238cc8f9119d10be290842e8def238c1858884885f02cc2b7842e8d3b1fe41a4888488f70c6447d442f87c20f942a943bf8ba211ea1c4ccdb1c022352174c42f063503164648a9c80a301441df8893128a1da2042c8a519c101460288dc500a20e246e9889c80a30efc04280b300a21a7401888f310c203141a840858d3a00c4174808511e90ba61c4866114e60d1434e838900620ba430486df12f11a7605980510d3a20221dfc30b077d117622e8648877f02cc02886f70ed20efc42546f78d22227214ec08d0e6a237414e4345868a223234fc2a5053e02020d3c21d0536069a349c1590c1b18342b0817a8a6f0aec196867d0a6d1a0617b81090c4d19fe2cd8cd48cf30af4470434586160d121ffc3c506c61cbc1ff462983f201da085c29b0215187602e86c88c2f0a3c18a833e8c0b0844045460388fe0b2a1a2c345111906de0948125036e27ba300c0bf14250ede3228cac80f701ec00e8cb0868b0edc482885b0612336c41085d10bb20d122fec35318e50d161a285fc82a729bc0a988388bef017410885f68bfb167c4e645fb831601742fbc6cb0c5215922f6c1f901cd0ede1db888c8b6f0c4c3f044c585ee13121dbc8ed076e216a086c10d01010ede0188801061220841db883302b20afc1724497865a125a2d9c97101b61e3a2d0c205056202cc16c8ad5032228646cf826d011236ca17ac42b043a197a005c00b05e9167e00588748b3b002c41f459980162d3a04dc00b01350b9600582e48637002c18d442f801610ba2cbc00b113d165600587c48547002c15141638016058a2c5c00b15c915fe00588a28697002c1a543bb80160eea2b4c00b131d0ef600583bc8763002c1d8456780162b9a04fc00b013d1596005892a8ac7002c49e4561801624922afc00b11d10206005808088231984208455d804227da2adc4d316fa14022a5c47f08e115260668bc88747002c21c87a31b92227a1a7c00b06a21fd41d883bb077a1aa4332805110ba19841a7435180621ebc697866105b50d3e245874085b71f04184800b0f8200c43d7834f06961e8c18d8979113e1a9c16d88330db210444ce84890f4e1e843cb8d870fa20e8c005800f07620eec1de85db14be06744d742db80161f0401887af0f461a9c1a7831b0a920d443a48341077613d40e281230f3a172c53986a910721f4407b893101e603bc3d380d308fe1e0c16d87968a93002c05f889e8a8b08440ce821700ed054e2a28152851b15144cf4071851a01c2118c23100e114de2a2871c8a5b14dc038452b8a8a2d62117c22f00e113163ad8070892f151438c44938e6e01c2248cc4100e1) (ReplayFast.packedGroup 6 0xf405f8931039203dc01a81df124d07260e487e8806b133c232842504f60aac09286dd006a1b9a111c2c9056219ac5ed8135007a0c7c19084cf08b2201c07b884f04f6249c232846911e601b40fc841b0c7e0dac3938c090bba0aac2a8837d092a0fc405f8931044604921f8c4511362192c07342cd81da2042155c4cf01ee09ec23484cf059a0c7c19088c908be151c2a882aa8797206c561837f09fd0ee642784b5100d0b6633584cf007a0b3470d8459198e04d419088f310761ff41788593007e03dc092812704f6119416c84fd084a0e3c00c86f085e300f418f83210632133c3358a030a0216a427f85a70e0e0fc407b82f10db10e0e33584cf007a0b3422f856f05560b442a8846885bf1a1401e831f0642133c335841d096a0b3433782df103616a44644135807a0c6409a86a90326224459f884a837b16a420e844115e206e209ac66b037a1ddc26c803d063e0c8418c86a90c1204d430f83fd0c3216ec28d86a4837b00f418c81bd0cd6133c22c8cc709b21aa43358e1b0b0e07cc0f5839111120d6e330835a837b1ddc26c803d063e0c8418c84cf08b219ac6638e1b037a302431e863f0d1a1a2c23183830b52161c1b88753079619da1c1c8c90e3a0e0c25d41bd89b219ac01e8321063e0ee42c081bc879f146c35141bd899e386c22c8cc70d2217c43c987910f361d543b9866d07ea161c2d4837118a2118c54e81bd0c860f2e1e783cb0a810fd63cd866d0f261d541fa83f918bd16a63c38500877300f433584cf1c361ddc18f8321063216a428084ff011e0ee438345a9807a0c6418f866b099e178435682cd0b52192420e84d9074a1dec1dcc3b912611dee3488d170ef904d62678e1b08b2331c09a88c903722a7461b84c78bc231a459984bb87d213fc25d8706826b133c70d8459198e04d43838c5a837b13fc28181bd098d1dde01e8321099e116433580f7198e0b34232827b05b210943bb81ed0de11dde26780f70cd611a41b5803d059a0b640fc84d908ca18fc60485dd011615ac18f83211c3609ec03687990e4e2324211864308b2331c10781df0a9a316c3bb8121126115362b58b170be10b3632382cd08c90aae15582d888bf133c321854d08c50aae22f82aa89b3136420e803d099e19ac5dd866f059a0b442a6856f0555153631e854d1811136601e831909b2198444444d98d520d6e0c986a283970134246814a807b136426784590cd625946638919137618d44f180ff01fa18fc346868b0bba0b5423181f904ea0dac2a8808b07ea15ac27f81cb085e01b40dc871d0df21c9c1e5838f007a0104000820e8397133c33589bb0d1a259422c8cc70c6a1a2c48c80ff13c60b5413a863f08c615441fa84ff0a0607e42ee836b011615ac07e8d6b0efe32540de838f07961a74203877b098e10fc1ad81cb0dd91e1e04784fe8eff017c2678459198e26ec31a861f0c7e1a34345846307ea0dc427f87530eaa19dc3c983cf0c3217c23bbc3f7196a31a41e5838e8c3f133c30f40878246021c09241ed83da0344498475d86be1c82305c1d7091e143a1c3c051167e218a0c9c0510a3504761b6852106b21d74556887b0aa615c435d8387032609d44f4860b02390e7e2cd840d073d1dd6481810f033226121cec58706b214ec6a9854317ee190c29280170192110437a84b1098219d2088c211042e0e62084c10901ba319c088808087370e741e8839a8ed7150c1ff86188af715ec61d476989920fbc288476583b202023afc31301060e2a3adc4cf02591b561bb806e8ac7158c31742e58b861a6c31e85848353215c36a8cab0ebe1d6c18382e504961d940be805300b21ebc04088ab0352330a3b2c0bf10e21ff43ad830704960ac418988a10356158443b808305de1d5c478833f12620a3c61481eb07c51d7e6e482e50eb70afc3d746d586260cac15d832d065234ac040805311ea0c2c655875b0c9e1b5445385d90d4a05f4028851b03b11b563328167114212646a88d370356076426486b70c6a14041f485ab098e1b543ba475b80a623d43518e0100a20e9c28d81d91aa11d3e20886a28e9b10341ce40698b3601a23a2c67b09161b323a0c04b047d1cfe3c386d08e6f056c306473580a225e230ec21f0c39028610e842b01411cc61b186018e9e101a0e6c3530c01021e04381cc8e5f014428d81d680c7018c484429d80c60a720dbc063036d16ce03185b28b43018c2d0413580c604d20d7c063035d1ca60318b768313018c0c446e980c61ba2390c063125d0e2e031838a807b018c01e471f80c6248238ec063188d1c66031878e88a7018c229470b80c62722383c06315d518e603186388e0b018c5e1470380c61cc2380c0630e091bde0318d028de7018c5a446f180c630f2372c06317d90c9603183248dc3018c57a41cd80c6073236fc06317a11b760318bb28db3018c4af44c380c6130a36bc06316f10eb603183ac8dab018c372469d80c61bc233bc0630eed19d603187648cdb018c38545fb80c61c1a2a5c0630e0501b6031806c885f018c380440780c61d7a1f2c0630de50f8e03189ee87c3018c4d043df80c6250a1d4c4070a1d0e9e434800d069d03960b380e4859f191416785568743123c1bdc40f072d0a8e3f680311095098e1b783ae80c72214031830b11c502e6203851081430a6c2a5406b8a2602842884063885e)) (q (ReplayFast.packedGroup 6 0xe44248931017e0ac442687b5023628b442b83cd10b211fc215844f06a60d944b68d6112ae0b2a20dc1e900110f3e309826f0e050e1639e869b0b9219d20b7c7190e0104ce39283e4821305c40b78122806b042433086a30d4e014442f85db07aa00d420883ff10c604cc42c403587aa04243f6803910920ac41b485bb0b0e0df442687b507ee184c30c85dd04de00d42158ad9017e29b4498814303d60b4c5ea870285a707144fa83e3024500d63f680391092216424a80351922219c22688630626196432e873f097504ce01c88490fda03dc335884d0f6a00d422d884b10be176c18c89230786246409982d309aa135c13a8716826b03dc6474109917e04d44318661070a217c2c6810910b2046c01c88490cd621343da86a30d4e10442dd83f71096246c4fa8aab0c262ed414783e50a9601b437e8799084a0f3c1a9835d08aa3034020841b18c617d4214c5ab14c10f3e29d8bf70a4217d209ac38510be16341be810906ee216401c8849026a11cc52f884b06320f3c212c0e31bf90f3e3308039109226c422784f108a21a9c1a983d50caa16ec29d8b2f1b0216bc2f64385821221641be80391092182445f86610a8e218c09a847308b610a422f410986fa22fc2408661189204240df437f8d2e1922008c011002e08aa15cc2b91b31018630a80610c250a064118cbc83970ae44ed41498a7224c2097c6dd0dbd04ae2c98ba48093107424780730092052449c814a80f30e4c23e85a30da901860488702807301e4425858903962ed463781f9134e365401c87ed057637f44e082fd10ae09f4431867d00c218dc537842501d6043c095812f10b22eec2648ad3050216d40408055165d0bf62c48cdb0b7631cc30c8353070a333442841cb90be072c01c884b08720c2413e880d10c6217c15d88bf084a014422f41cb8396215a01cc84b0062215c01c885f03971cd445f4039909600c442b80790442046c17e8589057607bc5da8591134e36546378bcd0cc200e40fc806119b60f3c2dd876a80f301e445f411983f22a5410b407983961fb4425807910a2161c1518857057620ac3308dfd19b625e42dd805110be0464431851b131a10dc29085e518c214ec1bf8612886f067410b84b50bb60f541ff83330cb22b64070879c87ff11f462441198e9e071462d83f709921f4c309407983960a8c42b82bb109622d443086611bfa336c4e0807910c60cb4257842514de35145978c2b186a046431b4079916a21840e582a310ae212c3f68dfd12f2014442f882b0cc2336c2c0837d0b76118c49182bb0d52146c4c6839300f214842f2853b04f20ffc30940798cc2067410b81f500f210da231c5bb13820aec18983391a8e351425783010c2a2cbc6158c35023208bc31b85e510c508ce42b86610466336c4bc85bb00a2217c2c086150bd209dc431833f038a1d3a119c8570cc20a3c1a4885e84070a3418041cb84062144415807b08b20bdc15d884b117e37f44e081cb0cfa29bc1968061084a1de41198ad28397212c6fe88bf0236218c13e80e312f21cbc0e54203905601ec17b811b0576212c45f8dfd08c6148443d836d03f20184431827d040625e42a6c05110bd118e17b811b0576067410b8d1100c21664431827d0706038c66d84b50e6e118a1e7c609079d151e57e885e84f70d7c13d443786362034184884a885310b4437437b815e03dc214402d805a16e203fc59b00fd0d3e153867e83b7137c28b4149810210dc0ed837b02920dac67c40fb89a203ec5dd419983ca2662084c3d50d4d01fe026848f0e9901ee2a381090d06043c17b80b3057623443138d1100fe0cac1898895042e020403d8047033222243ba8141003a220c05f898114ed0426184830b0d060bdc087807f042e01ec468832b1a2202040238627016606640a08109103a103c414410982122c941a78d0c8a8f222c42c8e111646165215ec32b0101042615e82f70b0610cc109810889b30a7c31144c785ee1d6a25dc65f0da210b427744b5805a16bc17a833280f3196403c41d383b6074c0404463937e25d222fc5cb0d4910961968d46881f00c421c827c87eb12143a2806b0ac90fc60ed8345881e0d1216dc2db0616243a16dc85f0612209416d88f10062201413e89110772003a16dc66119b6172c2cf80e301c20b6c0e443b981ba12bc2b2832f06620754567419b833602021c1c66104f90bc61c9840d0a1d0aae03a87e901ee3094408427b9a2e19d2076c473129501d644e811b00ea2044412805112f209f203ac03d00ea2074239866112960e8a03ac11b00ea204201ec03d06320c8418f866b056204d433182c917b600d408d827b099e0c3c11184b909560bc40d58503055633ec2ee83131022224407688bf0b3220bc153824b07060dd2178c03504f60c3c01e831905bf232c40842d9884a03f423242ab899e0ff4263871d181109ee09a803d0632224a111c5a90e0e140201ac2c9056219ac5ed81350cc600f418f8321099e088c67d830f0bba00d416f87fd01ee09ec155892708ca11a403682d905e207e4321842306d615443938799044212e4045820f18d2077c2a642df844604d426783b907960b7a01ac03d06321fc401a866b099e088c67d85dd007a116407b82ab124e1194234837d06da07e420d836b092a0fc201ac223061e19ac2678cfb05920ac45ed81350cc6) (ReplayFast.packedGroup 6 0x342c1fc83d98936140a1e9c1b5038e152a1e4c66d14950ece2548440866f1104210841f0e410c7613b870885fb087c2fb42eb83a21d92173cc9b0081002e005884a85731c140b7c0d51aa904be3c181bb056219ac48b812f18b612b40b784da856f0b1406183270a7a12e438c42a389960e4214acc6f0572004414a8190806b06cc1908034825f06ec5284105894a03ce0d184ee80e318244b9859b0c550156373812e807310ac10e81a48017002c4d3401987e2159200bc5750bcd002e00c807100aa16ec00580ad006216044fa8039044a35542b88aab06b20fdc00b8293051e2fdc1c786130bea2394020403981e60f0c03880550b76002c2c089f50072212400c866b109a1ed408283ab0a460a8c30a81210b56178c0e581ae85470064005858100aa16ec0828bf706c22dc4428807113ea00e442482a30cd621343da8293051e20ac15881eb056e1b9c19c82d701fa03e417e866d05d60eba15bc00b052620ac147810510a2015407983d500e216ec2c089f500320a8c01c88490cd61ed43a9854b123621641b783af08950416428805501e60f541e180710b76002c2c089f5003200e442482a30cd621343da810505260a3c41582b1082a0cf415b854b12360c5c0de885905aa0b5c379844b01f2082437a42b7856219dc4c1841f16de12a424f80cb136a19240f08190820b03cc1e1807100aa16ec005858113ea00640568039109219ac42687b50c2a0ac420a8121028e152c33681050eb21e6c18e85f4828f0c5444b4121836a0c5c19f410584ea0ac433b8b6f095206f44da866d024103ce005860900aa0ecc00c8071007221242dd80ad10c621343da8b2f0b4a16bc2d8814701e6216408281f9056e21441e481f518e220aa15bc58113ea19ac1128d551556005c15c828f032103ce2c089f5123603cc5558359051e2b0c33686f281e716040dc8ac30a7603cc65e41b9883a16044fa866b06be0d840dc8617062a0a3c30a861904ea13ec16a82b7072106e663d81b8828f169403880550b76002c2c089f5003200e4424866b109a1ed411989fb0a4214ec1af814710b2246c63d83e505b2034a0a3c019028e0a8a082c581020a0dac14d885105ce3492038c0391092006402a800b015a218c304866b109a10441d98071165e16bc2d88af906261594158841513161d5c04181f90e9e192c36484c90916216462880ff06d60f84073407180aa006400580ad10c610442dd82a307a60f64184880d03ae182c0c08851017e355202ac019001602b4431805508221a9202ac03910920ac4038800b00320a8c335884d0f6a1a9c325864f0b02105402a891b036a0c5c0de8859044e262c3ab84a9090e03ac07c82cb08ee08241b583af0e4101560058019015a218c01c88490cd60c24353864b0b020a5c158841500e20df442687b500aa08cc2a5866d0e2a1d6418e82090dce0924065842109521bcc0a883af016203f41b7431d8a42249c2ab8cd906de177c07e819080ab002c00c80ad10c600e442486a70c96160414b82b1082a01c41be82a3006221343da8055124e262c18a842f07ca1be40218d9f10560bf449f819085fb00e4424897101fa0d4c225885880ab002c00c80ad10c600e442486a70c96160414b864d00e20a8c0fc8055019625c453689311056079429c804d0a5a07d411f85dd17c50a5e0418297038e0ff42b2853080ab006402a84a9096600e442482b10d4e105400585810c9a01c40568863109a1ed417e81af0bba185c147893280ab07e401c88490562006418486a7082a193c328864d0d4a2034038800b015a218c151884d050a063437882fd105608dc11c86c10d8607d42cc8d3706060cdc597815710b2020452980bf00a90bf601c8849109a07e4378852d1055092614286e7136a128c4984233923a082c18a8d80837b2ff40cbc31705ad06461588927131606442a583e50e561b9c0698248831b071c4e2407180e22142090c79b041217d2038c0190016163405688630f6a0d640388d550a76190c22086a5082203ce25984a90b6501c600585c50b7a00641ac8039109202b4431884d0f6a0ac420a89710d4a104415481eb0dea1c843798be6801700641518031087200e4424884d0f6a217c13e88630da60ac4005885105ce161c184841512e220340de8559055220ac0f586e70df6194c1b589350a7615c428f80708017217c00c8439006209f443186d30546002c0de8dfc8017217c00c8439006209f443186d30d4a00e442482b100321054184880d10be10e4018827d10c61b4c42685cd0b9625840ad86a310b21944005891b134a0c1c04183e118560c7200cc85712f200642a6403581e6063426981968033182442b89790cc200e4424858119b616ec09085db006a0f5442882b10612203461a8ccd10b21fb453280f7084a08cc1b48319062e218c19d8411024e27d41ef401586c6006400a8128824337f421b882b052600e44248e0906260cfc5368a8905fa04843f64437886e0afc3ce4437909a00e44248cdb0612203415885b10b7616043308d4506261d5c4c581f9086e2bdc25a842b0a4209e442c853b14ca03fc1a987ed07c231f44fa8472886f0c4c4bc86610caa1afc0c9831b00722124239847d0fda324442c41bd8e9e075c352864b0b96137c0ed861b0d9102a627984fd09f606f422180a90205109642882211532)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c179411786a6112a039c811140a209c1678349104a02b44148117010601cc196880f0d4e16ec2b881a280e7281441382cf0d4e20445028827059e0d2441280ad1052045c03983e106aa117c33e880f02c2207c04185750cce1eb42dd811d03450f86350852b082d0d56502882710220b3c1a48825015a20a408b8161103e1074264851d0106104435e85cd0d4e0aec2dd81a3101d0586039867b08be13a43d182bf0c5610cc1da80370cbd045e1f081171022281441382cf0692209405688290aca020422f865713e60c040b0835488bf1b4429586a687c320445028827059e0d2441280ad10521594125830104c70afc3d141a384c627ea08bc811140a209c1678349104a02b44148565034602041258116834720445028827059e0d2441280ad105213ac0d1830506ab093c1a2c65305e50b3e4088031140a209c328864b070620a426582cf0aca0c04181824b051a02040d184ba859f0b3c40880310fd2281441382a5008e01cc0418355101e14842b784cb104a24741588415070620a433388130f5a14dc40b826312622dc44b6843f0196064410489b50a96065c0de881f0822074c242848b0689098e290856f1022247415884150cce204c3d682c503d615cc1af853908be1924221849d0aaa005c3ab83e101fe03e437387210ea6098a1f0c66710261eb41f28a6b07c21d54131401786720c5c00b8a588aab24742aa898b0bbe0c5c36c457d83f2053434a898a8ae714842b78cbd088a171431c45378a4215bc48e837d169a15c41ac802703ca16f44b8823f03f20642265ca05096b0c644134355940a209c4088031070620a43f482cf0d021e8a167ca05104e0b3c18cc0510cc50b3e167880f102200c43f48a05104e0aec41280ad105219f429b832d092e104408785cc859f202c56a85730bba20442be8a05104e204c3d6831306320ce418a8317067620a41aa8825082e104416785e70996192c29842cf940a209c4088319105215cc2ee8313082e10441aa8825067600c43f484a9096a1404528881f0992205c24382ce89972a1c00b44b589962e8a20bc9b90d950d5636986cb0c9619fa034c2a700d10126654804901010b3e2b985dd0afa199c167831306322bbc41441db8dc61be424c81db0e420fbc20b8355071e020c020408d811a18621fcc2c7161a31ca031c0b30ab6018c3a184cd07f209dc25a85a900da1b9c3858799032208242f84063880e2b6c059855b0cee12d40318afb13a91b7e328830288cb31ec628846517fa232236ac0e10f41030607880c102451b0654583871225065e07f81968d7f201c01888f28193108406484428d5f219443880310fdd1ab61b0845e8d3f070c36e469796e2150c51f853f0b8a1ba4292833686a300341a887f489b31cec35243d587aa1132005c4d900150d3e1a7800a8ac7158c00543b98772002a33fc97f00150efe1df800a87130e2400546718d3e002a337cb0500150f761ee800a88db11b4005459f8b3e002a04dc09b00150bbe177800a8cc72cfc00546539c02002a1c0c38100151896312800a8203040400545958b2a002a31fcd1b0015097612e800a8c7b2204005462b93be002a311cb070015187e54b800a8c37274c005455f8abe002a029c05300150936126800a84b7096c00542a18542002a14fc29f0015093e127800a8ba31744005426184c2002a02cc0590015015e02b800a8bb31764005425f84be002a132c2650015173e2e7800a8baf175c00542a5854a002a153c2a700150b3e49d8daf01d62cc4167460b86c21c822fbc02f08ad17b60fc88548943120425045698bba0a1e143824b8496002a250cc4912960d2a102c27504ee262a0d8c1950361004615880b3143608140088a6c80b7016c0054169843a042c02681f50ad1053e432807b105d02ae266868d0cca12842ad84b516de140438a81690156053a2f4c68b0ec1179e2ef8b328bc71fa407b881e8b43107c27987130ce900460f780110b41176e51985028bab224c18782cc8ba7387440f45cd86060c0414680f393e203cc36845cb8a4217943388c61123a0fe41b787590eaa1ce439486130c2a0ff414c45838b061fc22d5c5ab0fe1171e5b1800a8b7f036c5f445b38df6010c2a58da5151116ae2c18809065a1f320e4c5ab082220240e487f08b6303f405845af89ba144a2d5c7f10d46193c2c1880906121fa40058d1b0d4a17646d384df1a6d169e3308a0a88b7156422d86a48b330db42a64593959a002a2c8c489091618722c1ccfd100e072435783678d520d6a0e4c9a90d5e002c1c186a70ba238041d3897906ce1fdc1c984f1061207221b3c6af07060df42c183671415160e23d86af157216fa2acc5d50015154600586a71c0216ec2e883a70a760d4c505426f8c3209bc309454d8cce174a1fac48b07e9151e16d8890886b10d4296c0bf017913f6006834c8433134410c43238cea1d1c19144ef8956356c46d44a38972171a1b9c3f70cee1b643a98373071a022425144d38856180c0d3895700520c0a25dc5650da112d66a585a90a9512b604681268947170c55544958d0a184c3b486b288c70cbc180401980321b321f6c5a91a960fb222fc52106b20d7c31c445183ea1d02047c03b071a023c09344418846192424f851c886f0db428e8469084603d436c442588fa25321ecc3d90a090fe62668c3e87e3) (ReplayFast.packedGroup 6 0x34c37386fb0082071c1f8872913e90416545835b122503fe29c805a81e7202444a803106b623d2024c48f009a0122023c1d302960514023810c818b21f4062889501e6202401888f5001235bc33086d505761cdc1c440f390fa0314004855f1a1a187a062c309112902f606c8b6e814b075c69940758bc20dca02dc2050c2a09ac136898a80230414181400990220c2c41384b50022002440e86610d461d3c05240118022203c004881d104e198403a86250d46054c0c9401180122074413866113ba002440e88270cc202f430486250d4602943a780110fd2209c062837d00ea15bc408823310261eb407985e301fe0704493812307fa27d41ec820917b217142de8674802302f4004881d0cc201d42b786250c121a8c052874f018a0df408d8c31091a00441a9836509e2202c4b682f303ca016a07fc81100ea199c158881f032e002440987ad0fd2178c1e681c506d20f7c09340f3904e03140048a811039031635487ad00ea15bc408881304660ac4004881d0cc2148440b8d23018a207c33d829701e6153c3f440f387ee07141c58c5b07b20c5c1e440c5902e01d4004881d0cc231ac3fd40bd902201d4290856f0012207440980bf140a209c33083490c4a1a8c41280a50e9e054c407893103ca22cc0f581f300b61a9c32985bb05e614ec1a9844d018a1fa409d848d027a162c013857d048102964128009103a198403a85210ade20a428d855118c211f41c985d281130a4426183c71b1501d6004881d011201d4004881d140a209c39a8625104a16041db82c7017e1a9c35c845480eb01d44088009103a0c2c41387350b02209203ac009103a01d4044c661113901d613180751022002440e88130112203c44e82c5014a1894412849115ee07ac0f9851f0d4e1a8c32985bb05e614ec1a98a13089a02f420880c505c61fa2062c1c50c2e0b4a05ec811001220744148193184a11cc1ff85e2814b0d2444e408980ea002440e889d0c4a124457b851f0d4e1a8c32985bb05e614ec1a9844d0112064c23d816315ad022619681f680eb067403a880e80e710ac30140098012227200cc0d517621a6453340099022002440782bb00e600c43f4840f10520cb41ca8825098a202c1498c6f03f237a431b4009887200644148803017a02942c4869110261eb41588a6d082a035406580c5063e0c840448009124d02260f782d10206367c1148711011217ea062c98b001307f40044019817a207c039807500322094052858910261eb436983c10b220c4c2b28083056229b420a81ef13161d5c06586e917fa1bc205ec07300ea006441280a510260aac41486d30782187418985650992020c5dd80ff056210542294075843e087441482ab103d00660528a6d01aa1fa42c481ef16e2032c15884150cd601cc40987ad018a207c03a8829017a042c4208789102e0e44079848f09920062085c1ef056214940fe898b03c609c414a40f385461c8205ec0a514da032c0f782b1082a162433588130f5a02f43748811052606340de86f118dd031605281ef04420b2403987ad01e602f415480c5102e196432e864f086210cc14d81a10436039c2da834481e7029453680d50fd207bc0398a91018a03cc3c4881681e7121454882b10cd60a6c08582cb08e203ac3ed82d706262652062ca6d01aa1fa406581ef056210542c4866b00e61eb415486e9102e0a6c24382cb08e203ac264892705ae14042d48201031102f62088811015a20a2052c811101601cc21c880310520294028855905f9029640880730872200c41483bf043e0ac420a866b10261eb44128581023a207c0cb816103b6104414b80a503f2262c118831501890296405881100621fa4158841500e610e44018829077e209408e8161102e0ab417982cf0bb2076c02681f5043e03cc18985650d861d5c1528057080a0ccc075824304c21e8c052865905fe04dc05e40f390220ac420a80730872200c41483bf104a047415682f3059e076c208821f060603cc408803110161fa40398439100620a41df82ad05e60f0c4128581043e076c20882970cd60ac420a8161102e01340fa811d103e107440987ad04721e8c053815d0ce2020411f8057080a079405282c716e206ac374861708c90b3e3288652855b204441285810872200c4148073043e076c208829700621fa4405866b056210540b08817009a07d41df811d103e065c40987ad093208c40fc82ad06d6206c55684c901d60b3c0b183030cba129a167c073043e159436182a5066608fc32c865b03ca1e8c0b1852d058d0ab610f807701161b0c0fb42319316249c18a80fd035e0e940c841f78cb6058c18141db902200c43f4880b0cd60ac420a8161102e013403981f50872200c41483bf104a047440f8581043e171c17981db03ee1b34252899483ef087c189856513160a940fc823f00ee079428f864d129e14f20edc073043e0dac40d8aad099203ac36486cd055a1594152823f03ca1e8c2c58163086a0b1a0d1c28f18b2185a0b0c0730872200c41483bf104a047440f8581043e00c440587e910261eb41be8a3d06b2032c0b084110d461a943c4864d0b7617640f5823117ee0bcc0e981da823b01cc21c88031052087c018880b0fd2204c3d6811d102e0d644b8816108220fd20b0c3590b0200c414b83f7055207dc1c7411d83ea0134243829b1162)) (q (ReplayFast.packedGroup 6 0x1fcc021c00f02a100960d480cb01b60ac40598031004a14042d484ff037a0cec4c587570086092438683d30206082c1e583908087081c10483e50e1e02a2012c1a9000610fc177810b0a8d001e0a4800100ce06a418480090166000c01885ab000e017c17785470b020094154804300ca061a07dcb6f058e28fc31d840680872dc401882930452365464a85bf008616cc37c86ff0dae10bc3798b6f03f626d2033c1a9061200240008031000616ac0c681a90062000c2d5806585ee01ec5dd80eb0c4d017e0d48031000616ac16480b3061200240328067036a14041f4850309520bbc2a38c5b00be001c0c681eb03de07cc03d841d18a203ec10c86e7041a1c6419f87530c1e335c1b8418d83de061a02fc1b5035202cc001830900121404177854718b612a402f80310b56063c2c086d70ea61bec0c6807b030e0a4c19a8d94831b06d462d8503083a314410c8371067e184466f418787721e7a0a4c30b029100061858001029306a4018880706120024401804507722052000c4c90352000c000867d0292151c028889a829306a401880010b5602cc0a48025804200940cc822c829300040d181a90292191c1618442829306a40018001006216ac1848009034606dc1f984fb0b0202cc142818d000e10540c381b1051e0cfc189827704e6336463781a90062000c2d582bb077205220c3c609035200c400180010cfa16ac26484d1032a01ec5cd8187107a043c243849707d506c605981af075606c20dbc4c90a0a0cf43e98d348363152c36c86e7083e127c45d41a383520c240048003006216ac26484f909ee1604304867d14de0aec1968ad3077214c41468293029313143cf4007971a02fc2ca40018352000c18580b3061200240188001000e151c0c882b117b605243f98b8d001e02fc0a8c1ad0c3e06da0a4c1a900061aa415881b1061216040858415034605440c689f5087e05220a8c2b107ca152c2fd86ed0e2a09243c28421019612a426d81510b61068e10281a2832306e4004400783520bbc001c40f008900061598007035202cc35482ef0a8e06440ef81e1058e06ec0d882070b020acc0028001000e000c059810b16e21ba421e835f031a192424f86d88377245429f8b71087a0d7c324849f0d3a1dba0c8c30900120bbc2a3819103731abc1dc87d083231aa41598005000e06a426480b3006206c44c5892706760ce418a82270322087c2ba85290372155c2ef84610b42040c324870f093e1d8a0c8c98b06261b442ee80050002001c001858103d634d45b883fd032106e62948cd683332ab403d405780ae0f6c0cc8264836f02042b28940835b092c23141a9861200243d784af02b206a20d0c3190a8d00b6127802c832f10c45034193891201120c5c47f0856062c050829b059613240758503024e0fbc562401f803e008c1154189891601120b4c48d02d102ae25480aa8303351c0044167830200220aec6851811051e12685b8824312fc516410d89c22542019c19d045e274200bc80302de220a007c2bf001e011401983b1077a0eec1d38814801f0afc00786510f820c2c3a78814801f0afc1d883bd077619440b387c1028e003c00b8045074e0e8c0ae4017857e005c3cf82af0f820aec3e88147001e163c14983410cae1944086829703de0b1c11480db019604843784147857e1f04328830b06922052086c7af1b92165a00bc2bf0ca2059c00b83a30f5d005e15f83b1077a0eec00b80450f820e9c6974017857e0aec3e8865d0cae1944157865b002e00cc40a401781661d241a0834b069a2bf400787c10b02042c1af835906c21e5c14b804d021a051c06586a7058e2dbc2dd85330312155400b82d701d603f43d3848708ed06262c080b30e920d041a5834d089607d43d38077032e07e4118414786821d2408583590f2e0d842c0822101660d3407f82c716e210fc0de8b19032208240fc81f500ed04360a38233051e07d42f940ff86c20d6407f810c830f20c43d88547106a010441d4161859a20ba056c86510e202b443c415d815a221a0a9c44b10e5052e28f85210a89051605981b1030e316a0a1c1d7001104f618e819500c104ee174889c826f0d4c25e812f8ee2113a052c5d106a101160528809008a00c444a40f3835a016c0db8c9b07bd01166b780f311ea19843518963061200241c4842d1a6e11ec18d401385620b1c0dd81290026152407787a9028607ac08f80d30dce1bbc3c1812f0df6176c1fe804481e7029454580f31225047e0a182b1058e0da415c870503d6016c08283e307be0492082c1c31936115a062c1e703fa24c408f8926814b02945458913032604da052ca8b122618fc5458913070e244435285bb0bb2348424c8105108e07bc09d80a511ea031445c87e51262036c0658b7103d21d74639413b820a162442340a5820a211c0f78a8b1226031449880bf112a0c241ad80a5001104160828137912a0c2400481d71a1a34ca08ec48702d104165458913032624d406282210d82151c2c0810511ea0ac420a88950fca22e408d8041119a042c08e8b7106a627ec0dc844b11fd047606288b90fca14e44fa805b021a029c3d0410d83d60ac405980d30dea1b9c1f287590e460c5c0de891b13161bcc1b783af041d042e15884150b0225c434b81eb0dea1fac2de85c50de60cda020c58106b20aa4534897103d6) (ReplayFast.packedGroup 6 0x10c0fb80210fe2035446b8cc1197a14cc21d81c981660b041bf4021828603740bd40198042006441740218042006618480188043008400c41c78bae0f6a0ddc19b0b26057a0d4c5d702bd00861878893004206a44bc80428353008406c81ef1189006600c8175800220ba00cc001003101060e488068033162411287f10032008435289790b76010c0f781208033224c00c82250fe216240f788d70086078c44181bb0b761004144804103a207640d481748083064c020847d03ba08e428b83ef0e360db40c681c68083064c02041e383260bc4206839303a207642888081004a068c0cd85630bae21a20ddc1930fe227ec0c6805d0382080410d831310ca324411c4019844a1fc43de88910b8616240f782e513f6063465f801908f207a429e87cf0086147c322811506d211f41c9874b06ee168c314812a8083143c28983a9082606ec02081e3010108961248225108a008435286a30ba217643278b75004a056c2534225849200040a1889300421a944bc85bb0e76010c01281ef0a26089424788828493000412d416782ae08dc124816684b7050c34880ec83c706dc0f142538322188a0bac081049608dc18282bf02ea0d2c45b422788e61dc4113424f8d0a12ac266824080b301640b34087810e2df409140b988fa062405c81be849b19ac4d14157836a055a11bc1b7046d055e0ab83028493014c04040c181821c82098c4d709aa2aa433685c902620e12120c55b07d9071e02e81c684730004445423784960c02119c001112508c60ac8302845b19146914227844e04ba114c007045108ae1e280a8845317441d3422784a6059a10fc15902f5086e0c48187038d08660c48187084908060a8820082bf0d44434400d801a057c3ca40778c9a192c03b42079122116c44941a988b6224c0da81b701020c3c0ec4149885611f40c381890292159a0bfc02109b20094351864f02c7058c25340998626262c0fc82c9036a02040858b2b00a600240ea817f013e026417d816104b208ea085c6610d461a9c0d48ad70e750026029800880a302dc1a984090b3a02dc1be810b00a21fc4246876709e22caa028c05105c102de2bf80b70f81042e183825b0f8203840bf4051816621fc33086a70d4616ec02888910b02150c29d873b03e607ac28f86430a42162c56b82f50992042c44542058bba0182101c0e10f8108060c881c083f7064410181fa83fb170c25188db0ada184c1fe856d0c2a1484059805b19b20a6410487330e5631b433b41fb832201120bec3e30eae2294043410d8c9e19440fb86df060e09fc086863d00b205f4004410d894e04346c9802483ef05643e040dd81ba1f02035c51300d6079e0e8808083c3076428b419b8b9e158a0ccc19b0c96071c2ee819900ba21a429080b9072611f40f088828337192c012819b038e0e4c23e85dd00ba220c2cc888a83c7068c0e041dd8726141c31781dd0c6507162ee859900b9066e32581c700d6071428981a3033507760ee805c83c303fc445417d83b21582079c0cd01e500260be800882ff05fc004417b82f600220e8c1d1001107660ec8008839f073c004405380a600220bac175001107560ea800881bb037400440e181c2002202cc0590011056e0ad800882af055c004417782ee00220acc1590011077e35484f483b71aa436d41d78d52181a022c6d10089071e3648044838b1b3402241c18d9601120dec6cf008906ee2718044837308dc02241b7865e01120dac331008906c62748044835b13b402241a98d8a01120d1c5ff008906662fc804480bb017402241958d8e01120c8c32d0089063610f8044830f19ec02241518cfa01120a4c47f12a504560f783f88223386c21b410b9c36149a043cb65010d041e29082788207199435941018ce6110207fc6730af503b6465889c81c71634534404785ee011a054c3430e61029620f83b280db1a1435a40678cc203b2032c19d0221017e40181a8808706a444440418caa192c2838c1880630bac004402589be0112007c683022a139423a40078cc2194a000c3090012001c00780010cc2336c0128653014900962cf80e1077500060d4803100020722007c3090012003c02981d51aa200941da8101077900961848009001e075402980071aa2046c0128309001201040718042808306a41848009000e003c1dc81d500a6354402182ef017e000416d83b106960d3420883f50b021a9459185bb083a11141ac8bb10c421e7c02683a080431044022400f8236001c1848009001e008433785d10aca336c13e804480430c24004800f000e046c010815b02ae02040d68025808a0e0c32983a680430c24004800f000e046c18183070aca092c0228081070609f408383a2800f0c24004830b000e2c94007860d02b22052003c30900120c2c35f8007102a0afc349400781c22052001c0210046249c3dc4001804a001c0d4800300020c2402f8041032202cc28081b505622f6c01882c50676110c4c5875709e6077c124870c808300040a48007004a017c0d48309000602cc01884a909660bbc2a38191056207ac0f781f30b022f6c020810b0a7214cc21d89f500b603fc16c806513161d5c07c866d00da1b643ac872708520dbc2a9820e80cb0ce418b861508521b6202fc9490351009600381a90292000c00080b3061200240188191056224c45ed80bf004a))) (q (q (ReplayFast.packedGroup 6 0xc04c40078002006c0b3801b0032182401680430cc2009408d8027002621940a882530022001c0af8037032d004e04d8019004a21fc3de8013018d009e00c80250236031c04d802710ca00ac2a4409b803600b402186610d4e1cec0ad810b016e0c0a015c0eb05760644019402790fe1ef4009c2210b0203340094025805a182400d80c700321fc404d8459004e0094432801182a20aec0c8801103f50096021858108b200ac11080250c1221fc3de8691000e0274441848d009a04e429089fb0a7607941a983970b4e1064051838110d1027615885210b0204043fd80ff02f2348c1ab85df04120eb4372868f0c91009e3f880430cc216041108027000e1d9c43486a7142613c42dd8353091a2fdc44183f701c609bc30c8613193617d414c87390f35026e3f8888b005a010c00d8767050500b600c80c7005a21fc3de822101aa026404d84b71be215244b78afb1aba2ff41b081eb0ab9026e11087bd10fe0264432811b0576064406b8253060604fc0af409981aa160408f402d8032031c11087f1005a21940a78df1033102361b081f312d9015e0ea81cf0101014e17b82170cf21f02025ca3d01b60112016c58110fe1ef4025802d096e0364221844902fe24c2025c2210f7a21fc3f882b1082a0114441802d096e37c406c8449022e222a016c02d0fe101162c08359055225c405280e303d6034c37187290df20b9a016c0dd030a055a013c5d10059006e00080c70032224c0b6802712e6151c0aa811b11260c3c00d856b0b0e220c025805310ca0bec12282430b6e074200dc30f023625cc2a380451106166c025801b0956014c34c805680a7094c15d80d7011a21a42ce80530bae100a02bc11b0f7a219417d82b108ce0da402e401b9106012c2a3859b12e610e400d85bb00ae094c15d80d7011a21a42ce80530805015e059886505f60ac4121809901d21f0415f823680371cf4441804b0a8e166c4b988db18f20c9c00d81e508ce02a411f82fb07860b7412980d702bd012e02581850119011618780a10d32011412982bb01ae023443485d70816015a022c11b01421a6425584b905f6046c059886505620da41be830f0f7a01740f280450136175c2e7815f085a056c25384c9036204d4445404587ba011202ec2b70dd5011602e8211031a0ac405987bd048a08f40fc8215131609346c7831311161c64022853b035a06c41a9808110d2014c04e81c681430c3c05385bb03ba028209fc1590761028608d80b310fe219417d82b106d202643e082bf02b202343af83028137099412f8053029a2e3a04cc18d0422017431683ef09fe13240228313036a06dc16a85ed0101009e00c86090a32160444980c702aa05b4059830f004e220c04c819104a6080415d861b03a21774046813f02320a94228409984421ef421c80990972220c2e188db061e046c2c0887f10ca0bec158805b06d2026c290853b01521a1c2ef81fc8137219408d818d03ea026c445842b08fe028414d84d3032a01bc0d389b081371ef41108a65049a0c4c0fc81d10382026c2ee818300c102662e188db0b0231e4193873d003602a40c983f3038606cc1e78618804f0064187811b0b8616040b680c707ee09bc30985dd0402219417d82b1004e222c0c381c1036e07dc04c416d812e010a0aac893061e1fc417680430ee202dc0ab40c782ea0554063800102cf22445c58662818f00040aa80c701f7198435385bb0e76162463981cd1761031e00c80c70f7a21fc021858903de2bec06a8b71096603ea063c001018d035e0c88180818f059c0aa801903de06f402180c710ca04e433081ef0b12001c12982bb10d210b40c4853c818f07bc0de80430272031a016c1b90059031e0f781bd008625e42c481ef037a1ef45c5893102da031c06b817114a207a463989170e9506f606c831082cf05542c487f102ce010c33087710d4e16ec39d85fd1425059e3f8816703330aec06e815682cf1fc434881990b76059c32886a682cf219453680bf02af055c0b341998b1216fc3de886514da032c43f841a8327236c282873d045631e200ac8db064e150c29e84b90a46180400a4155800205520c4c51f0a42063432f417f83d61ab20abc1d5011905562ea882e829316042a340b987aa306200cc001003101260e9807b05ee0122046c157046e0202010c143044d006600c817f1125006618780210032096c3f8808d1122064c0f188830172222c1bb81c502920774432414981660ac4532824d01ee0c4c0fc81bd0fae181205cc1930312066405c408d8fe21a442e1858103ba0bec04688830726049e086813a811b0774432805b05621ef40a4888b14ca093407b831303f20744046802f007608ec19281830ce102360938155064a0fec046414986fa077443287bd030e062410c814906d60074075808f0eae249c189832503f207440228183046a026a0eec1910576068a013c37d0b021ef4532824d062607e40e88027051219c430c818307f60c920e8c2590afe068e11887c0804f0c4c3048221047a08ec013802f031a055410281c0814f21fc3de832718f21a6c39e81eb03e60d5c344872100d3029c3e040258cd219ac0a74021861e00940c980210a8d009600c802112e62244021825b0fe20f9c441859b081a01a431885cf0bae068c434802503c2079c28b40ed828603b2010c5810b86) (ReplayFast.packedGroup 6 0xd7c07988650c3600b410b8047096210ec01f82c11576120c324888b0d160302023c7bd10fe0a1452989770e42222c2d281d707ad00fe003800d00be010c43f87bd0b060c3c1038021105e160401c816f019e1bac0f981eb01e621940168217002e07d465e835f0a661994258843b0582042432480eb0d161c8417c80f1111500b60068043000e017c43f87bd0b060c3c10380210b0200e40b780cf0dd607cc0f580f3197a005c2f28aa5005a1ab4309861509062b84048826b11161b8408440398b8a16f4382864705660ad45708a2f0962182a016c0070042160406785e5154a3184046836b004628b438281eb197a184c356835307de2aec2fb83968047190415982b5130e09cc10640218b02033c6af8bb103de32fc2e285bd0e0a2bec15984b10e41006e4528bc50bd21c82006c001007200b434880ed0f7a21fc003800d0b12160c0f78cbf00a211f41c9888b110600fc200802110ca03dc256801a804300340f78007005a160c0288393110604ac0fc84010512008c01080bf0f7a11f44458cbf008e00e44488095009d014601c802d001a008c44886910b1204ec3288203089e013c1a9803103b231cc150824b0ac216ec0bb8260808f00fc2c480070a4203fc43d8e290bd607fc1ae86f706ae1b9426a851c80730c3c0164023804600b6006800101f6224a011c00d0b12001c34281ef0cca088421c860905ca170c1878d670af2063c5b887cf0b0a0d4c261851f0c8a126c16381150d6602fc2ee80bb00f100860f7812b00460b1c2c481ef0c8a14fc1a18401025628dc691826b15b60a72006c17500420034016830b009a00e417b8cb30f8100e6016830b0d2200e2016c0011126019c3e0400d801a011c348802107260c2c3de830f001e04ec016810c808f008400088930cc20e4c353873b09e2169c02881f7016a0392014c44f02f605641a540218052008423980011126336c330873b085a02e2014c0010052224c330800712f21a9c114842d017211ec0b14029801a160400385c3061e160c3de800f0406013c01881d904ce0a7c125804710ca00a423e888b19220c4c190820506e900a6014844f069605642b04047805a11f4023404f83ee05ea023c24b09260ca40cf8304805b085c34882bb033a001c30481db061e160433285c30276125432685dd0c360ccc073806b08de13246ab8032801f001c33285810b861a1429085e519da04f45b9400d8a8e116c007800d1995003e417800d8a8e001c1538665001e11cc0168047081a166c026807f073e0dac1a98365009e0d2c06f83dd09fa25f40148379001a074c6c98515094a0c0a027c5210ade25b40f28a29047d011e007809b00430c3c010402d801e11cc2a382f7005a0134659834b073d00b600785470136000403d845906ee052c17b847311061d9c0238267042600b41088251011500b600385870f7a21fc23986650d0a0db409685530bd604c435d8353061e04ba007c09b0a8e116c007802d000200e61c9830f024d00b600085470136003c1c9840d054e0aec187802d0626068a016c0070cca1a1403686b70bba132428a8031042600b2007c09b0a8e003c01c804f000e160c290800100b100e6000845b00ee001c23e868510ca0c3c01c8065062604ec36f8159069901de00e800100cb10ac23e80070d0a219409d86510c96256c0d289571349013e1bb82fb04720004003858304221994153868510ca3244158830f01ee0c7c126808703f202fc302824300ee165c128804f02b200c400440598cca220c445886506da03fc07b807c801f026c2a382a7001e016410b82a70002025418787c101c2087a02cc2c9000e160c3328685087214842b7816500b208e4000887f11060c3c07f8d2306da17bc2f580891406172403284d50262101c0478adb08b901961b6866515361474234842301ea0c8a02cc065000e19942c1801d0d0a11f4341895b1b3603ac26484dd1536352c1898001061e021c31180bf00b2057a032c56f000e19942908165003a1a1428685091b360284189832b065208e403686b7010200c42f785eb01060c3443f8130801f001c04d86650a8e003c032819d042e027405183770a8a181432d85dd00da0c4c65240a388fa0ea42d7815e813b151c04d800f042e0a9c04ac30f00620944016c329050d003e00385830cca0a9c34284390a4215bc00e8165012a003c11c800110fe220c187836d10f603fc13a85dd0bd6022450185bb0b9218bc1f7838d007604c4088400f800e11f421586830752003c23b847109921374081815f0bba173c0cd8413005a1db43268146812b001c332856f003a14841538685013a0284189832b065201b435b80810bba13242098095037610b425382ff04b9028629082390002220c187887b01fe00c40fc8568813b001c23e842b0d06003c23884c90a16137408185dd0c5e066c0d4407d88d21ac403e409b8002081a04cc00705620da433285210ade026425584b90d3227ec15b853b03d602a43a585eb01de291c67d40998562001c34286650a421924501873d0b92093c1208407182a0dec2a686b105ad00de01b8007012f017c04b40558c9e1a8201bc547000e017c18c8892805b31241e881be8057054c4164027815e048a012cd8f01de083c3e481328037199415880c503da015200cc31f07bd004e2e188db0b021bac068805c8023)) (q (ReplayFast.packedGroup 6 0x12e425587bd0016010c00a888303d607cc1628011024603ac07880731115001600480070b060aec0b08217033a08cc342800b008615ac2c381490732220c002818b0bae222c0af89bb02b62692006c001000616ec11985c30a8e00142b785210012058416685c90b82001c34281df0592006c34c8d23001a160c263814e801b1ef4004800700d2018a002c00902c2001c0ef846d0bba00240b08233000e19940ae888b057601b4189822f02261f02001c00b0086002400383670466000c18582cc8007000c006856f0a4208cc00480070016010c002830b1406160c432803d111614ec24081368007006411985c3001a15bc29080070d0a00240ef86650016010c2a380170b061dc40018699000223640b0803d0562222c324842b0902006c1be8d23003a156c00f831d0446132412a8daa803f001c004803d0cca002c4c587570e8608240578256803717242e085bb000e1994004888300e217742a68c1519f50036006801980020b32006c2330012001c332800b0086005c2c18d73061600643de88651122052401e888b02d200344414019800e005c2c1800b00861dc411980090616219401e888b09021284014837900ad005e11980058002000c0028864801f001c00485210cca15bc0b28685095612e434c89fb020e0adc0f581c9010a003c0818a9b1a9617ac1914013845a0da2007c009000e002c26784f9004e095a002c00700121a14332800b007a00d41588369000a14842b7800f0132192400984ab09721a644fd82b703d6095c0778d8f02461f2410584f90db217ac08140138562001c342866500121484324800b01320da401a8a030e7a007c2e480ef1b1e109c3e4820b0db100160048013000a006425584b90d32161c003800905620da401a803d0d0a1994005801b03d60b142978649002e095a00dc00700120ac41b4803d0cca002c49880c30e3211ac2a087010ea20d8a00cc00705620da4501801f0a6a030c49840058026001c00482b106d200d401e866500160064002801f095612e434c805d0e3207ac069801a803f001c004868514061cf42e48062800b0024003800501de009418f875680330ac4003800906d200d400f84ab09721a6415b801900b9007e003800905620da4342866514061cf42e48063049e030c077867702461a7c3ab4013800e00241588369006a00f434286650b02170c27784a3001a004c162801983d6006200dc6ef0e01006600480070022005e07781230eae04940e180188023002c38c874b0a75003600386850012170c1fb84ef00b6128c0a280750c25002e00580070872017c44981a10012007c00882c901aa003425b8b5312de152457d836117fa0a2a006c0070cca00242c0801f0872002c08d800d00220d1c02f882f01aa09a43de80ab0c1200b40828121002e32f40f581f30a66006c30d8c690aee184c03081190c2a13dc65180468037001c332800904d202ac00f81b300350046006801f000e0024304843900be21fc00880ac801b0084006401f800e002400f843900be37c401080230592053c2c140238b02007c0108009000e199425b80d914e2156c22483530886190c1348df1148202f45d58bdd0192000c63481af0d6a0c7418f87ef005621aa010cde70011007e01182c9000e002421c805f001a1ef443f882f0b06053c0258df5110603ac02682f7128e037402b8140801b16040f785bf0042007c0064023800e00242c086090872017c011800310fe20bc2c180ad007a0ac420a888b008a220c2e5811c804716040f785bf00060034010c2b501960b1a006c009000e16040c780ab16e2002c21c805f04f61a5a005c0070d0a10e40048cdd006d00260068043000e002400680968013001c006805f0042219400580230576186c0fb8009057a0c0a016c7050c8e1aac5174023800e003402f802110ca002c30d80308043001c006805f040e002c016802105be0102010c0070b02003402f82b1082a1ef443f80d50e0a32f4011835f12ee0082016c0070b02003402f82b1082a1ef443f800b0356050c018858304ce0354516870508ae07ac64d817c8047002c003866501aa0484158871f050100860038d5d0b02199401c8afa80170084003800d00be1ef443f80430cca00b406c830f040e160400582b1126230a40118173007e0a1401c403f800e1994346841f088e1922011c007001a017c0218021005a0c3c103858101b2002c1588c29126220bc3de887f0cca12c4260816b004600e421080b101d603e407e888b090a087401f839d00b6220c03081f505960a6c2ee865900dd00fe29c8970807307ac00380d30dce1c8439485e10bd22dac30980910db9008e1588581000e003402f87bd10fe010c33285210bca2a9448e80230842072c058868b01f20b4407e86770f0218d2011c52103d6001c06987210e5a1ca434582470b59002e003800d00be20bc43f80430cca21940a782f7147a259c4418361009a012414f82130016090c0f281f5058e008c552402d8042001c006805f0f7a21fc021858901b20c3c0f78b41040e224c441848f1262219430d82c70c8a0acc15a81f10a7a14fc37686f50b760d4c394875909622ad4445836f021e318416583eb0536015427384e501250086003800d00be1ef443f80430cca160c067830f040e18242c08021105e00e40b780170dd632f40f981eb0a66) (q (ReplayFast.packedGroup 2 0x794007814f05ee133c3ad8b7311060d3c448400f800e160c0078a02800b0584001819d00a6000c0048161042e1ef4006800704661a14332800b0086160c50184ab09720aec101804f03560014008801300ba0adc0f28085024604a4075802f007600cc189809f00da08fc63482111121004600380091406) (ReplayFast.packedGroup 1 0xb00860004004800706ce2caa000c003000221fa001c00b00860024003836704660c2c006800704661a1400182c900120b340b0800513f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2290328 : (runProg 6 (evenMask 217) (s2290328,get4 s2290328 0) p2290328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h26 h28 h30 h44 h50 h58 h60 h64 h66 h81 h90 h93 h96 h110 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2290328 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3953,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,Z2034,Z2843⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4066 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),Z2253,(R u121 Z3040 121)⟩,⟨⟨Z514,Z4148,Z514,Z514⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3382⟩,⟨(R (R Z704 u94 94) u110 110),Z1822,(R u60 (R u50 Z2658 50) 60),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3973,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,(R u57 Z2074 57),Z2896⟩,⟨⟨(R u71 Z369 71),Z4085,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,(R Z2299 u173 173),(R (R Z3206 u94 94) u125 125)⟩,⟨Z557,Z1572,(R u57 (R u50 Z2490 50) 57),Z3475⟩,⟨(R u71 Z745 71),(R u37 Z1873 37),(R (R Z2697 u114 114) u124 124),Z3868⟩⟩,⟨⟨⟨Z162,Z3994,Z162,Z162⟩,Z1020,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨Z441,Z4105,Z441,Z441⟩,(R u30 (R u26 Z1293 26) 30),Z2347,Z3245⟩,⟨Z593,Z1659,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3604⟩,⟨Z775,(R u101 (R Z1904 u69 69) 101),(R u50 Z2758 50),Z3912⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4015 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1126 u94 94),Z2188,(R u121 Z2978 121)⟩,⟨⟨Z473,Z4125,Z473,Z473⟩,Z1374,Z2412,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u93 Z641 93),(R u50 Z1732 50),Z2642,Z3666⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1971 7) 37),Z2808,Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,Z2052,Z2859⟩,⟨⟨(R u7 Z340 7),(R Z4070 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,Z2260,(R u57 Z3111 57)⟩,⟨⟨Z522,Z4158,Z522,Z522⟩,(R u30 (R u26 Z1512 26) 30),Z2467,Z3388⟩,⟨(R u7 Z713 7),(R Z1841 u164 164),(R u60 (R u50 Z2662 50) 60),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3979,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z992 u28 28) u148 148),Z2086,Z2906⟩,⟨⟨(R u1 Z389 1),Z4089,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1224,Z2330,Z3211⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1590 93),(R u57 Z2503 57),Z3506⟩,⟨(R u71 Z751 71),(R u37 Z1880 37),(R u37 Z2712 37),Z3895⟩⟩,⟨⟨⟨Z185,(R Z4000 u22 22),Z185,Z185⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z447,Z4110,Z447,Z447⟩,Z1341,Z2382,(R Z3258 u125 125)⟩,⟨Z597,(R u37 (R u1 Z1678 1) 37),Z2601,Z3613⟩,⟨Z779,(R u37 Z1908 37),(R u50 Z2770 50),Z3918⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4037,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1132 7),(R (R Z2195 u44 44) u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4131,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,Z1387,Z2420,Z3320⟩,⟨Z653,(R (R Z1763 u66 66) u114 114),Z2646,Z3690⟩,⟨(R u50 Z868 50),(R u101 (R u71 Z1997 71) 101),Z2815,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3965 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,Z943,Z2056,Z2875⟩,⟨⟨(R u7 Z344 7),(R Z4075 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,(R Z2270 u124 124),Z3158⟩,⟨⟨Z531,Z4164,Z531,Z531⟩,(R u30 (R (R Z1524 u22 22) u29 29) 30),Z2480,Z3427⟩,⟨(R u7 Z722 7),Z1846,Z2666,Z3820⟩⟩,⟨⟨⟨Z152,Z3985,Z152,Z152⟩,Z998,(R u121 Z2102 121),Z2910⟩,⟨⟨(R Z410 u137 137),Z4095,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 (R u26 Z1239 26) 57),Z2336,Z3231⟩,⟨Z579,(R u93 Z1595 93),(R u50 Z2547 50),Z3545⟩,⟨Z764,(R u101 Z1890 101),(R u101 Z2732 101),Z3899⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4005 u22 22),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1072 u69 69) u81 81),(R Z2166 u110 110),(R u121 Z2934 121)⟩,⟨⟨(R u26 Z454 26),Z4115,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1358,Z2389,(R Z3263 u125 125)⟩,⟨(R (R Z623 u5 5) u29 29),(R u101 (R u65 Z1704 65) 101),Z2613,Z3637⟩,⟨Z788,(R u101 Z1932 101),Z2788,Z3922⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4041,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),Z2217,(R u57 Z3012 57)⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,Z1391,Z2432,Z3324⟩,⟨(R u30 Z671 30),Z1788,(R u50 Z2650 50),Z3703⟩,⟨(R u50 Z880 50),Z2022,Z2829,(R Z3945 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3969,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,Z2061,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z365 71),Z4080,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1203 u22 22),Z2276,(R u30 Z3178 30)⟩,⟨Z541,Z1560,(R Z2485 u110 110),Z3469⟩,⟨(R u71 Z736 71),Z1867,Z2683,Z3824⟩⟩,⟨⟨⟨Z158,Z3989,Z158,Z158⟩,Z1014,Z2117,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z422 65),Z4101,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1251 57),Z2343,(R (R Z3235 u64 64) u191 191)⟩,⟨Z586,(R u30 Z1608 30),(R u50 Z2560 50),Z3551⟩,⟨Z770,(R u101 Z1896 101),(R Z2748 u125 125),Z3905⟩⟩,⟨⟨⟨Z293,(R Z4009 u22 22),Z293,Z293⟩,Z1109,Z2170,(R u121 Z2942 121)⟩,⟨⟨(R u26 Z459 26),Z4119,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1365 u28 28) u155 155),Z2404,Z3304⟩,⟨(R u93 Z631 93),(R u50 Z1726 50),(R Z2619 u179 179),Z3651⟩,⟨Z799,(R u101 Z1941 101),Z2799,Z3926⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4046,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),Z2221,(R u121 Z3036 121)⟩,⟨⟨Z505,Z4142,Z505,Z505⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),Z2439,Z3351⟩,⟨(R Z699 u94 94),Z1814,Z2654,Z3745⟩,⟨Z917,Z2029,Z2834,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3955,(R u1 Z10 1),(R u1 Z10 1)⟩,Z924,Z2049,Z2850⟩,⟨⟨Z334,(R Z4067 u96 96),Z334,Z334⟩,(R u71 Z1172 71),Z2254,(R u121 Z3041 121)⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3384⟩,⟨Z705,Z1824,(R u50 Z2659 50),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z973,(R u57 Z2076 57),Z2900⟩,⟨⟨(R u71 Z370 71),Z4086,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1215,(R u101 Z2313 101),(R (R (R Z3207 u94 94) u110 110) u125 125)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1574 u29 29),(R u57 (R u50 Z2493 50) 57),Z3500⟩,⟨(R u71 Z746 71),(R u37 Z1875 37),(R (R Z2699 u114 114) u124 124),Z3869⟩⟩,⟨⟨⟨Z163,Z3995,Z163,Z163⟩,Z1021,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨(R u26 Z443 26),Z4106,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u30 (R u26 Z1294 26) 30),Z2351,Z3246⟩,⟨Z594,(R u37 (R u1 Z1666 1) 37),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3608⟩,⟨Z776,Z1905,(R u50 Z2764 50),Z3913⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4016 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1127 u94 94),(R (R Z2191 u44 44) u171 171),Z2999⟩,⟨⟨Z479,Z4128,Z479,Z479⟩,Z1377,Z2414,Z3317⟩,⟨(R u93 Z644 93),Z1734,Z2643,Z3668⟩,⟨(R Z833 u145 145),(R u37 (R u7 Z1973 7) 37),Z2810,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z2053,Z2862⟩,⟨⟨(R u7 Z341 7),(R Z4071 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1187,Z2262,(R u57 Z3116 57)⟩,⟨⟨Z523,Z4160,Z523,Z523⟩,(R u30 (R u26 Z1513 26) 30),Z2469,Z3390⟩,⟨(R u7 Z714 7),(R (R Z1842 u44 44) u164 164),(R u50 Z2663 50),Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3980 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z994 u28 28) u148 148),(R u121 Z2093 121),Z2907⟩,⟨⟨(R u1 Z392 1),Z4090,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1227,Z2332,Z3225⟩,⟨Z575,(R u93 Z1591 93),(R u121 Z2525 121),Z3519⟩,⟨Z758,(R u37 Z1885 37),(R u37 Z2714 37),Z3896⟩⟩,⟨⟨⟨Z186,(R (R Z4002 u22 22) u96 96),Z186,Z186⟩,(R u93 Z1051 93),Z2157,(R u121 Z2930 121)⟩,⟨⟨(R u26 Z450 26),Z4112,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1352,Z2383,(R Z3259 u125 125)⟩,⟨Z598,(R u101 (R u65 Z1692 65) 101),Z2604,Z3632⟩,⟨Z780,(R u37 Z1910 37),(R Z2777 u22 22),Z3919⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4038,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1135 7),Z2203,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z493,Z4132,Z493,Z493⟩,Z1388,Z2424,Z3321⟩,⟨(R u30 Z662 30),Z1765,Z2647,Z3691⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 (R u71 Z1999 71) 101),Z2817,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3966,(R u1 Z38 1),(R u1 Z38 1)⟩,Z948,Z2057,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z361 71),(R Z4077 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1200,(R Z2272 u124 124),Z3166⟩,⟨⟨Z535,Z4167,Z535,Z535⟩,Z1553,(R Z2482 u110 110),Z3430⟩,⟨(R u7 Z723 7),Z1852,(R u60 Z2667 60),Z3821⟩⟩,⟨⟨⟨Z155,Z3986,Z155,Z155⟩,Z1001,(R u121 Z2106 121),Z2911⟩,⟨⟨(R u65 Z415 65),Z4096,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 (R u26 Z1244 26) 57),Z2340,(R (R Z3232 u64 64) u191 191)⟩,⟨Z581,Z1597,(R u50 Z2551 50),Z3546⟩,⟨Z765,(R u101 Z1891 101),(R u101 Z2736 101),Z3900⟩⟩,⟨⟨⟨Z287,(R Z4006 u22 22),Z287,Z287⟩,Z1105,Z2167,(R u121 Z2936 121)⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,(R (R Z1362 u28 28) u155 155),Z2392,Z3292⟩,⟨(R (R Z625 u5 5) u29 29),Z1712,(R Z2615 u179 179),Z3644⟩,⟨Z791,(R u101 Z1934 101),Z2793,Z3923⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4042,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1146 7),Z2218,(R u57 Z3013 57)⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,Z1392,Z2433,Z3325⟩,⟨(R Z674 u142 142),Z1791,(R u50 Z2651 50),Z3706⟩,⟨(R u50 (R u26 Z884 26) 50),Z2025,Z2830,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3970,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z964 u81 81),Z2064,Z2888⟩,⟨⟨(R u71 Z366 71),Z4082,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1205 u22 22),(R u37 Z2278 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z546,Z1562,Z2486,Z3470⟩,⟨(R u71 Z739 71),Z1868,Z2692,Z3825⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,Z1017,Z2122,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z424 65),Z4102,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 (R u93 Z1274 93) 121),Z2344,(R (R Z3236 u64 64) u191 191)⟩,⟨Z587,(R u30 Z1609 30),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3601⟩,⟨Z771,(R u101 Z1898 101),Z2753,Z3906⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4010 u22 22),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1112,Z2181,(R u121 Z2943 121)⟩,⟨⟨(R u26 Z460 26),Z4122,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1366 u28 28) u155 155),Z2408,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u93 Z635 93),Z1727,Z2626,Z3661⟩,⟨Z802,(R Z1957 u110 110),(R Z2802 u114 114),Z3929⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4048,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),Z2222,(R u121 Z3037 121)⟩,⟨⟨Z506,Z4143,Z506,Z506⟩,(R (R (R Z1443 u90 90) u96 96) u124 124),Z2444,Z3352⟩,⟨(R (R Z701 u94 94) u110 110),Z1817,(R u60 Z2655 60),Z3746⟩,⟨Z918,Z2030,Z2837,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3956,(R u1 Z15 1),(R u1 Z15 1)⟩,Z926,Z2050,Z2855⟩,⟨⟨(R u7 Z338 7),(R Z4068 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1175 71),Z2256,(R u57 Z3106 57)⟩,⟨⟨Z519,Z4151,Z519,Z519⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3385⟩,⟨(R u7 Z707 7),Z1831,(R u50 Z2660 50),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z976,(R u57 Z2080 57),Z2902⟩,⟨⟨Z386,Z4087,Z386,Z386⟩,Z1220,(R u101 Z2317 101),(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1577 u29 29),(R u57 (R u50 Z2497 50) 57),Z3501⟩,⟨(R u71 Z748 71),(R u37 Z1876 37),Z2700,Z3870⟩⟩,⟨⟨⟨Z164,Z3997,Z164,Z164⟩,Z1022,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z444,Z4107,Z444,Z444⟩,(R u30 (R u26 Z1305 26) 30),Z2353,Z3247⟩,⟨Z595,(R u37 (R u1 Z1672 1) 37),Z2594,Z3610⟩,⟨Z777,(R u37 Z1906 37),(R u50 Z2765 50),Z3914⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z4035 u96 96),(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1128 u94 94),(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z4129,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,Z1385,Z2415,Z3318⟩,⟨(R Z647 u69 69),Z1749,Z2644,Z3670⟩,⟨Z864,(R u37 (R u7 Z1974 7) 37),Z2811,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3961 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z938,Z2054,Z2863⟩,⟨⟨(R u7 Z342 7),(R Z4072 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1189,Z2264,(R u57 Z3117 57)⟩,⟨⟨Z525,Z4161,Z525,Z525⟩,(R u30 Z1516 30),Z2470,Z3424⟩,⟨(R u7 Z716 7),(R (R Z1843 u44 44) u164 164),(R u60 Z2664 60),Z3813⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3982,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z995 u28 28) u148 148),(R u121 Z2096 121),Z2908⟩,⟨⟨(R u1 Z401 1),Z4093,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1233 u96 96),Z2333,Z3226⟩,⟨Z576,(R u93 Z1592 93),(R (R Z2537 u81 81) u114 114),Z3521⟩,⟨Z759,(R u37 (R Z1888 u5 5) 37),(R Z2722 u181 181),Z3897⟩⟩,⟨⟨⟨Z187,(R Z4003 u22 22),Z187,Z187⟩,Z1053,(R Z2164 u110 110),(R u121 Z2932 121)⟩,⟨⟨(R u26 Z452 26),Z4113,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1353,Z2385,(R Z3260 u125 125)⟩,⟨Z599,(R u101 (R u65 Z1698 65) 101),Z2606,Z3633⟩,⟨Z782,(R u37 Z1911 37),Z2781,Z3920⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4039,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),Z2205,(R u57 Z3010 57)⟩,⟨⟨Z494,Z4133,Z494,Z494⟩,Z1389,Z2427,Z3322⟩,⟨(R u30 Z664 30),Z1773,(R u50 Z2648 50),Z3696⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z2000 71) 101),Z2821,(R Z3941 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3967,(R u1 Z39 1),(R u1 Z39 1)⟩,Z950,Z2059,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z362 71),(R Z4078 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,(R Z2274 u124 124),(R u30 Z3167 30)⟩,⟨Z538,Z1558,(R Z2483 u110 110),Z3443⟩,⟨(R u7 Z725 7),Z1858,Z2679,Z3822⟩⟩,⟨⟨⟨Z156,Z3987,Z156,Z156⟩,Z1005,(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z418 65),Z4099,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 (R u26 Z1245 26) 57),Z2341,(R (R Z3233 u64 64) u191 191)⟩,⟨Z582,Z1598,(R u50 Z2554 50),Z3547⟩,⟨Z768,(R u101 Z1892 101),(R u101 Z2742 101),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z288,(R Z4007 u22 22),Z288,Z288⟩,Z1106,(R Z2168 u110 110),(R u121 Z2937 121)⟩,⟨⟨(R u26 Z456 26),Z4117,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R Z1363 u28 28) u155 155),Z2394,Z3293⟩,⟨Z626,Z1723,(R Z2616 u179 179),Z3645⟩,⟨Z795,(R u101 Z1937 101),Z2794,Z3924⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4043,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1148 7),Z2219,(R u57 Z3014 57)⟩,⟨⟨Z500,Z4139,Z500,Z500⟩,Z1393,Z2435,Z3327⟩,⟨Z679,Z1799,(R u60 Z2652 60),Z3742⟩,⟨(R (R (R (R Z914 u66 66) u81 81) u90 90) u114 114),Z2026,Z2832,Z3947⟩⟩⟩,⟨⟨⟨⟨Z88,Z3971,Z88,Z88⟩,(R Z966 u81 81),(R u57 Z2067 57),Z2893⟩,⟨⟨(R u71 Z367 71),Z4083,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1206 u22 22),(R u37 Z2284 37),Z3195⟩,⟨Z547,Z1563,(R Z2487 u110 110),Z3471⟩,⟨(R u71 Z740 71),Z1869,(R (R Z2694 u114 114) u124 124),Z3854⟩⟩,⟨⟨⟨Z160,Z3991,Z160,Z160⟩,Z1018,Z2126,(R u57 Z2923 57)⟩,⟨⟨Z436,Z4103,Z436,Z436⟩,(R u121 Z1277 121),Z2345,Z3243⟩,⟨Z588,(R u30 Z1620 30),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3602⟩,⟨Z773,(R u101 Z1899 101),(R u50 Z2754 50),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4012 u22 22),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1123 u94 94),Z2183,(R u121 Z2944 121)⟩,⟨⟨Z467,Z4123,Z467,Z467⟩,Z1369,Z2409,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u93 Z637 93),(R u50 Z1728 50),Z2639,Z3663⟩,⟨(R Z809 u96 96),Z1958,Z2806,Z3930⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4049,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),Z2250,(R u121 Z3038 121)⟩,⟨⟨Z509,Z4145,Z509,Z509⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2450,Z3353⟩,⟨(R (R Z702 u94 94) u110 110),Z1818,(R u60 Z2656 60),Z3749⟩,⟨Z919,Z2031,Z2839,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3958,(R u1 Z17 1),(R u1 Z17 1)⟩,Z928,Z2051,Z2856⟩,⟨⟨(R u7 Z339 7),(R Z4069 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,Z2258,(R u57 Z3110 57)⟩,⟨⟨Z520,Z4152,Z520,Z520⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2466,Z3386⟩,⟨(R u7 Z710 7),(R (R Z1839 u44 44) u164 164),(R u60 (R u50 Z2661 50) 60),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3978,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z982,(R u57 Z2083 57),Z2903⟩,⟨⟨Z387,Z4088,Z387,Z387⟩,Z1221,(R (R Z2325 u110 110) u125 125),(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1579 u29 29),(R u57 Z2499 57),Z3505⟩,⟨(R u71 Z749 71),(R u37 Z1879 37),(R u37 Z2703 37),Z3871⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R (R Z2142 u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R u26 Z446 26),Z4109,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2354,Z3257⟩,⟨Z596,(R u37 (R u1 Z1677 1) 37),Z2600,Z3612⟩,⟨Z778,(R u37 Z1907 37),Z2767,Z3916⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4036,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1129,(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4130,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,Z1386,Z2418,Z3319⟩,⟨Z652,(R (R Z1761 u66 66) u114 114),Z2645,Z3689⟩,⟨(R u26 Z866 26),(R u101 (R u71 Z1988 71) 101),Z2813,Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3963,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,Z940,Z2055,Z2869⟩,⟨⟨(R u7 Z343 7),(R Z4074 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1191,Z2267,(R Z3129 u29 29)⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,(R u30 (R u26 Z1519 26) 30),Z2471,Z3425⟩,⟨(R u7 Z720 7),(R (R Z1844 u44 44) u164 164),(R u60 Z2665 60),Z3816⟩⟩,⟨⟨⟨Z141,(R Z3984 u96 96),Z141,Z141⟩,(R (R Z996 u28 28) u148 148),(R u121 Z2100 121),Z2909⟩,⟨⟨(R u1 Z402 1),Z4094,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1235,Z2335,Z3227⟩,⟨Z578,(R u93 Z1594 93),(R u50 Z2545 50),Z3524⟩,⟨Z762,(R u101 Z1889 101),(R u101 Z2729 101),Z3898⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4004 u22 22),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u93 Z1058 93),(R Z2165 u110 110),(R u121 Z2933 121)⟩,⟨⟨Z453,Z4114,Z453,Z453⟩,Z1355,Z2388,(R Z3261 u125 125)⟩,⟨(R (R Z620 u5 5) u29 29),(R u101 (R u65 Z1703 65) 101),Z2607,Z3635⟩,⟨Z785,(R u37 Z1913 37),Z2783,Z3921⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4040,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),Z2214,(R u57 Z3011 57)⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,Z1390,Z2430,Z3323⟩,⟨(R u30 Z668 30),Z1787,(R u60 (R u50 Z2649 50) 60),Z3701⟩,⟨(R u50 (R u26 Z879 26) 50),Z2011,Z2824,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3968,(R u1 Z43 1),(R u1 Z43 1)⟩,Z952,Z2060,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z363 71),Z4079,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1202,(R Z2275 u124 124),(R u30 Z3168 30)⟩,⟨Z540,Z1559,(R Z2484 u110 110),Z3445⟩,⟨(R Z728 u143 143),Z1866,Z2680,Z3823⟩⟩,⟨⟨⟨Z157,Z3988,Z157,Z157⟩,Z1011,Z2112,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z421 65),Z4100,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1250 57),Z2342,(R (R Z3234 u64 64) u191 191)⟩,⟨Z584,(R Z1604 u96 96),(R u50 Z2557 50),Z3550⟩,⟨Z769,(R u101 Z1895 101),(R u101 Z2745 101),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z289,(R Z4008 u22 22),Z289,Z289⟩,Z1108,(R Z2169 u110 110),(R u121 Z2938 121)⟩,⟨⟨(R u26 Z457 26),Z4118,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1364 u28 28) u155 155),Z2401,Z3298⟩,⟨(R u93 Z628 93),(R u50 Z1724 50),(R Z2618 u179 179),Z3647⟩,⟨Z797,(R u101 Z1938 101),Z2795,Z3925⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4045,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1149 7),Z2220,(R u57 Z3015 57)⟩,⟨⟨Z503,Z4140,Z503,Z503⟩,Z1428,Z2437,Z3328⟩,⟨Z680,Z1813,Z2653,Z3743⟩,⟨(R (R (R (R Z915 u66 66) u81 81) u90 90) u114 114),Z2028,Z2833,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3972,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z969 u81 81),(R u57 Z2070 57),Z2894⟩,⟨⟨(R u71 Z368 71),Z4084,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,(R u37 Z2290 37),(R (R Z3205 u110 110) u125 125)⟩,⟨Z548,Z1571,Z2488,Z3472⟩,⟨(R u71 Z742 71),Z1870,(R (R Z2695 u114 114) u124 124),Z3866⟩⟩,⟨⟨⟨Z161,Z3992,Z161,Z161⟩,Z1019,Z2135,(R u57 Z2924 57)⟩,⟨⟨Z440,Z4104,Z440,Z440⟩,(R u121 (R u93 Z1280 93) 121),Z2346,Z3244⟩,⟨Z591,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3603⟩,⟨Z774,(R u101 Z1901 101),Z2755,(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4013 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1124 u94 94),Z2185,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨Z470,Z4124,Z470,Z470⟩,Z1373,Z2411,(R (R Z3315 u96 96) u124 124)⟩,⟨Z638,(R u50 Z1729 50),Z2641,Z3665⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1962 7) 37),Z2807,Z3932⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4065 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1169 71),Z2251,(R u121 Z3039 121)⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,(R u93 Z1487 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3359⟩,⟨(R (R Z703 u94 94) u110 110),Z1819,Z2657,Z3750⟩,⟨Z921,Z2033,Z2841,Z3952⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2290328 ok2290328)
