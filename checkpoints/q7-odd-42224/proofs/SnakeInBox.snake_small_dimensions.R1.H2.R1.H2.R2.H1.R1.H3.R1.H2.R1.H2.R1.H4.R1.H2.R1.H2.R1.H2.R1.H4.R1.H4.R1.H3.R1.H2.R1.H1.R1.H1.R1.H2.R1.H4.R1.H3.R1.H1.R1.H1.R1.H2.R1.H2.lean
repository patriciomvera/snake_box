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
private def s2290328 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449468967) (lf 105180088500219139439820828) (lf 3162383)) (node (lf 3422740499) (lf 173731159212060) (lf 9076870068535266394278) (lf 3309935)) (node (lf 1269787) (lf 647245) (lf 69826572574767) (lf 1409088)) (node (lf 1400999) (lf 51132995510293) (lf 8523800631) (lf 17046683727))) (node (node (lf 40134925950981) (lf 11215908654132681310224) (lf 123710025162911) (lf 3326241)) (node (lf 5704425477) (lf 140200551833775) (lf 925801) (lf 15435874311)) (node (lf 87971467575444) (lf 6241755205) (lf 62129856946257) (lf 13893025846)) (node (lf 10846928735012546469894) (lf 52232641372183) (lf 8389501021) (lf 131956831289446))) (node (node (lf 112160656195725) (lf 3355738132) (lf 141302345490641) (lf 3178821)) (node (lf 84022336846697872777953286) (lf 5704884293) (lf 131957033337000) (lf 138548666662936)) (node (lf 12819095707) (lf 1958095) (lf 9445818464107210014896) (lf 16107044928)) (node (lf 468400752277372964) (lf 119311441764505) (lf 141304358953151) (lf 468400752277372964))) (node (node (lf 2214731785) (lf 1107986675685179542) (lf 7315431461) (lf 3277139)) (node (lf 119307280507029) (lf 44535120453701) (lf 68727060930637) (lf 139648446742556)) (node (lf 53328528744465) (lf 8855378520966094717072) (lf 2023669) (lf 126457259802696)) (node (lf 97318390292621) (lf 14967070931) (lf 141304157569248) (lf 97318390292621)))) (node (node (node (lf 4630585349) (lf 11745452199) (lf 53332690034775) (lf 3293455)) (node (lf 1677893651) (lf 69823350956087) (lf 9076870067985174806694) (lf 3219847)) (node (lf 10671595675) (lf 876623) (lf 110621361574202983892762670) (lf 1695916)) (node (lf 1351717) (lf 414377900465750036) (lf 17114783975) (lf 126458065109076))) (node (node (lf 40134926082057) (lf 132503030849705) (lf 9371954918371161129118) (lf 3326247)) (node (lf 14228324501) (lf 4362477601) (lf 860201) (lf 85772107743256)) (node (lf 1302559) (lf 15906513101) (lf 508967238281003088) (lf 126456051843126)) (node (lf 12282306727) (lf 531476438915268630) (lf 17181942004) (lf 139654083887216))) (node (node (lf 647185) (lf 34638307581975) (lf 1153045214564843680) (lf 3227975)) (node (lf 118209782161559) (lf 13691846853) (lf 8255299691) (lf 100066027552796)) (node (lf 1318945) (lf 53331750395921) (lf 9445818463007429755056) (lf 1695811)) (node (lf 6789194545579406164104) (lf 123709622493385) (lf 1153061708850118878) (lf 6789194545579406164104))) (node (node (lf 5436088337) (lf 12416630936) (lf 59380205125668) (lf 3277149)) (node (lf 119309428007063) (lf 468418346611163204) (lf 139104127639725) (lf 11274838056)) (node (lf 87046200935750735069642768) (lf 6107603027) (lf 2023635) (lf 14227767375)) (node (lf 130304007577765) (lf 68725987057755) (lf 3219847) (lf 130304007577765)))) (node (node (node (lf 73735) (lf 16040583343) (lf 69825498701855) (lf 3227927)) (node (lf 5704425491) (lf 69823216672799) (lf 7047274569) (lf 11274616839)) (node (lf 18143888236565) (lf 1925325) (lf 132507192058031) (lf 15436447846)) (node (lf 303109) (lf 1098997070630109380) (lf 16577781943) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 132503030800529) (lf 53332690051105) (lf 3326257)) (node (lf 30238247673875) (lf 680003) (lf 62129453998121) (lf 10201071640)) (node (lf 4228112407) (lf 1695823) (lf 141303419363565) (lf 548928)) (node (lf 127005875314855) (lf 9076798002144061571270) (lf 69827243663455) (lf 127005875314855))) (node (node (lf 9961593105864873607174) (lf 531454995955236886) (lf 843875) (lf 3244363)) (node (lf 1253401) (lf 98530627489893313900199942) (lf 15906726059) (lf 10469629980)) (node (lf 53328528793625) (lf 101553310987325458780586000) (lf 974899) (lf 15435874371)) (node (lf 8560118009301034123400) (lf 1008925627905638600) (lf 1148553160883421374) (lf 8560118009301034123400))) (node (node (lf 11879456909) (lf 1556650) (lf 61029808365639) (lf 3277151)) (node (lf 119309428072601) (lf 468418346611146760) (lf 139104127393965) (lf 116559507521576)) (node (lf 88521223381137) (lf 102157552558725185994768402) (lf 16913440980) (lf 15033172047)) (node (lf 1062946280693907596) (lf 53332555767885) (lf 3285391) (lf 1062946280693907596)))) (node (node (node (lf 1122313) (lf 62126769446959) (lf 105785658223678075989245982) (lf 3244315)) (node (lf 46730922074117) (lf 12819292319) (lf 62129454243881) (lf 1695751)) (node (lf 6241361941) (lf 1679437) (lf 8855513644349823500462) (lf 12214337590)) (node (lf 30239724216359) (lf 1098995421161226388) (lf 8523833435) (lf 126458870415456))) (node (node (lf 109962438246537) (lf 3691405331) (lf 53332622934048) (lf 3326269)) (node (lf 47832447000599) (lf 5167980613) (lf 128108608430249) (lf 116558433779736)) (node (lf 10805829783) (lf 909391) (lf 141303419347121) (lf 14227767360)) (node (lf 1384489) (lf 9076798002144061472918) (lf 572024230805094462) (lf 1384489))) (node (node (lf 1695919) (lf 135801968320663) (lf 1892579) (lf 3178833)) (node (lf 13745371906056) (lf 117661570236615) (lf 7584194667) (lf 123155772080156)) (node (lf 53328528777241) (lf 123709085524113) (lf 811091) (lf 13422420040)) (node (lf 1417387) (lf 6376104027) (lf 141304224686305) (lf 1417387))) (node (node (lf 14027202705) (lf 12752076954) (lf 4353927054535982596134) (lf 3211631)) (node (lf 7969822190145161576596) (lf 8560226109437932765320) (lf 69826572574827) (lf 131952670539816)) (node (lf 1008894837821505680) (lf 119861130461395) (lf 974935) (lf 16107044943)) (node (lf 3288719399) (lf 53332555702301) (lf 3178761) (lf 3288719399))))) (node (node (node (node (lf 1161964988953313284) (lf 7449600047) (lf 105181121531399715726917660) (lf 3211535)) (node (lf 3025491222364862709779) (lf 1564735) (lf 8781695141208057757862) (lf 3342703)) (node (lf 1270031589472165906) (lf 745549) (lf 69826438324327) (lf 1409091)) (node (lf 1859751) (lf 50583239802948) (lf 7986798679) (lf 17047347326))) (node (node (lf 22541666230281) (lf 11216124826914795094032) (lf 140202833862815) (lf 3211559)) (node (lf 83418980732527781374738436) (lf 1144019320927797406) (lf 7584161865) (lf 16107044871)) (node (lf 87971467575436) (lf 7315497029) (lf 62129856946225) (lf 116560447045686)) (node (lf 10847144907794660253702) (lf 531476438915366982) (lf 68727664902236) (lf 138553901154406))) (node (node (lf 112161729937549) (lf 1499191) (lf 1153045214564909264) (lf 3195205)) (node (lf 84023517438318590189256710) (lf 5704818693) (lf 1925227) (lf 139648178307096)) (node (lf 14966579355) (lf 1712209) (lf 8892402629997261095088) (lf 16912449600)) (node (lf 468396903785332744) (lf 123709622509769) (lf 141304358887647) (lf 468396903785332744))) (node (node (lf 3288473609) (lf 1107989974220062870) (lf 59380608024644) (lf 3178845)) (node (lf 101715631349911) (lf 40136939708425) (lf 13429788193594314408012) (lf 11544100904)) (node (lf 53330676293657) (lf 8855446076609906966672) (lf 2007267) (lf 131954818023496)) (node (lf 130304007577771) (lf 14967070875) (lf 3162371) (lf 130304007577771)))) (node (node (node (lf 2483200005) (lf 12819226795) (lf 69825498701915) (lf 3326223)) (node (lf 46730922074131) (lf 69823350956079) (lf 1908841) (lf 3309947)) (node (lf 14698127515) (lf 876635) (lf 132507192090855) (lf 14228488276)) (node (lf 2751766533) (lf 50583239688212) (lf 17114783959) (lf 131955623329876))) (node (node (lf 79790579942186610048679940) (lf 97318390276241) (lf 9371954918370892693662) (lf 3244331)) (node (lf 14228357269) (lf 35738289045536) (lf 7047028777) (lf 92369177608216)) (node (lf 2214846487) (lf 15906480325) (lf 508967238281003056) (lf 131953610063926)) (node (lf 15503532199) (lf 122610110881991) (lf 17181941996) (lf 139654889193596))) (node (node (lf 385055) (lf 279253416822489110) (lf 9445746397715736690848) (lf 3342663)) (node (lf 118209782210711) (lf 14228750533) (lf 4501501009324950700074) (lf 10469507100)) (node (lf 18144022470681) (lf 62128917192777) (lf 1007735) (lf 14227767363)) (node (lf 8560118009301034123428) (lf 123709622493337) (lf 1153061708850118846) (lf 8560118009301034123428))) (node (node (lf 5436219409) (lf 12416516248) (lf 59380607778852) (lf 3342685)) (node (lf 101715094446217) (lf 3837283095438648967176) (lf 139104396091597) (lf 109962437656616)) (node (lf 88521357631641) (lf 5704933395) (lf 1859795) (lf 14228774996)) (node (lf 130303739076749) (lf 53332555816989) (lf 3227907) (lf 130303739076749)))) (node (node (node (lf 188423) (lf 1450033) (lf 69825364451415) (lf 3277079)) (node (lf 1946361877) (lf 11732417495893667069982) (lf 7047274537) (lf 1409031)) (node (lf 6241361947) (lf 1794255) (lf 140203907735727) (lf 16107536496)) (node (lf 11611218085) (lf 972894631594852500) (lf 16577650871) (lf 131955757547606))) (node (node (lf 110511187435657) (lf 1080961229026295952) (lf 53332689952801) (lf 3244349)) (node (lf 47830433718291) (lf 811075) (lf 7047028777) (lf 10201096216)) (node (lf 6375596055) (lf 663631) (lf 132507192107217) (lf 13422362688)) (node (lf 12282355879) (lf 8191327264458147414166) (lf 69827243663423) (lf 12282355879))) (node (node (lf 1302673) (lf 531458844581478422) (lf 876643) (lf 3260747)) (node (lf 18143619768341) (lf 98531217785703672605851654) (lf 16040943787) (lf 13892812828)) (node (lf 53330676293663) (lf 101553901283135817486237712) (lf 1007715) (lf 16107044931)) (node (lf 8560118009301034107016) (lf 1008925627905540248) (lf 141304359002353) (lf 8560118009301034107016))) (node (node (lf 10805715081) (lf 1556634) (lf 61029808365607) (lf 3318163)) (node (lf 119309428007049) (lf 119310502125765) (lf 1080994218401956012) (lf 117659019165736)) (node (lf 123705863938201) (lf 14430150867) (lf 2023543) (lf 15034081376)) (node (lf 1062944631225090188) (lf 68725987057749) (lf 3293443) (lf 1062944631225090188)))) (node (node (node (lf 13745036271621) (lf 35737416572945) (lf 123710025195735) (lf 3178785)) (node (lf 5704458261) (lf 17114325175) (lf 7047274569) (lf 14227767303)) (node (lf 3394345040695296950284) (lf 5436448837) (lf 9372026984762365821102) (lf 12214362166)) (node (lf 56628003282983) (lf 1098997070629994644) (lf 13946306041455445885018) (lf 131956428636256))) (node (node (lf 95118293082253) (lf 417829) (lf 53332622835744) (lf 3277119)) (node (lf 30238650327059) (lf 5704851525) (lf 132506789159081) (lf 117657945423896)) (node (lf 12819112095) (lf 1712335) (lf 141303419314385) (lf 14362001472)) (node (lf 22542605918217) (lf 9076798001593970114710) (lf 572024230804963390) (lf 22542605918217))) (node (node (lf 113261375897744) (lf 855785096552431766) (lf 1925347) (lf 3211601)) (node (lf 17593863946248) (lf 126457663258823) (lf 68727060930667) (lf 126454307012636)) (node (lf 53328528777233) (lf 132505178546321) (lf 811059) (lf 13893173320)) (node (lf 15772000427) (lf 8255152219) (lf 141304291885296) (lf 15772000427))) (node (node (lf 7674638256168252833928) (lf 532509) (lf 4353900032388126785574) (lf 3244399)) (node (lf 7969822186296669536392) (lf 8560262138234951729288) (lf 62129856929839) (lf 138549740404776)) (node (lf 1368229) (lf 1744981) (lf 974903) (lf 16107823216)) (node (lf 4228259887) (lf 68725987057693) (lf 3211529) (lf 4228259887))))) (node (node (node (node (lf 1409359877) (lf 12819243183) (lf 105181121517887267174711324) (lf 3244303)) (node (lf 1220629) (lf 35738356211759) (lf 9076843046387410583718) (lf 3252619)) (node (lf 1270064574955225115) (lf 876621) (lf 69826438291503) (lf 13423181896)) (node (lf 1859755) (lf 50583239802900) (lf 7986798647) (lf 117661971955796))) (node (node (lf 40133852274697) (lf 97318524526761) (lf 140202699612375) (lf 3227943)) (node (lf 117108525703317) (lf 4362592305) (lf 7584161833) (lf 16912449543)) (node (lf 86321998758028) (lf 7315628109) (lf 62129856716849) (lf 117659958689846)) (node (lf 10847144912193109417990) (lf 531476438915366934) (lf 140754468897004) (lf 139653412798566))) (node (node (lf 253969) (lf 34638307680279) (lf 1013431976446263456) (lf 3227973)) (node (lf 84023517546408279781031942) (lf 97926090784102505085681668) (lf 7449976939) (lf 92369446043676)) (node (lf 12819095703) (lf 53331750395977) (lf 9445818464107209818288) (lf 17046683712)) (node (lf 468400752277372936) (lf 123709622509721) (lf 141304358887615) (lf 468400752277372936))) (node (node (lf 5435957257) (lf 101717107875993) (lf 59380608024612) (lf 3195229)) (node (lf 119307817394327) (lf 57729796874311) (lf 139104396091627) (lf 100066832859176)) (node (lf 53330676293649) (lf 1728595) (lf 2007251) (lf 138551887888456)) (node (lf 95119232770189) (lf 122060489244826) (lf 3187075) (lf 95119232770189)))) (node (node (node (lf 4630683653) (lf 16040452267) (lf 69825498701911) (lf 3178773)) (node (lf 1946329107) (lf 69823350956063) (lf 7584161895) (lf 10200743943)) (node (lf 119857371906203) (lf 12175328519692063703106) (lf 140203907735787) (lf 14362706006)) (node (lf 335909) (lf 119311307530389) (lf 17114783927) (lf 138552693194836))) (node (node (lf 79791760533807327459983364) (lf 132503030833321) (lf 1843297) (lf 3178801)) (node (lf 1237015) (lf 565315) (lf 7584161865) (lf 11543969816)) (node (lf 4228128799) (lf 15906480269) (lf 508967238012370992) (lf 138550679928886)) (node (lf 100617059377319) (lf 122610110881943) (lf 16980541676) (lf 100617059377319))) (node (node (lf 647199) (lf 531458844581576742) (lf 1153045214162190496) (lf 3162443)) (node (lf 100066162573463) (lf 1630279) (lf 16040960235) (lf 10469531676)) (node (lf 53328528793629) (lf 53331750363153) (lf 974947) (lf 14362001475)) (node (lf 8560081976655523119240) (lf 119311307448473) (lf 1153061708849987774) (lf 8560081976655523119240))) (node (node (lf 9731940489) (lf 12819194011) (lf 1892455) (lf 3211615)) (node (lf 119307280490633) (lf 468414498119122952) (lf 139104396091565) (lf 11274936360)) (node (lf 123705863954589) (lf 6107619411) (lf 135256306630866) (lf 14362001487)) (node (lf 792728653582860428) (lf 68725718605909) (lf 3252619) (lf 792728653582860428)))) (node (node (node (lf 319495) (lf 35737416622121) (lf 69825364418591) (lf 3326231)) (node (lf 46731190542357) (lf 11732696719070564040734) (lf 7584161895) (lf 12214255623)) (node (lf 2214830101) (lf 1925339) (lf 140203773485287) (lf 16912842876)) (node (lf 11544101029) (lf 1098997070630109332) (lf 8523849851) (lf 138552827412566))) (node (node (lf 110512261177481) (lf 450611) (lf 53332555735073) (lf 3277117)) (node (lf 30238650343447) (lf 1613893) (lf 132506789404873) (lf 10201194520)) (node (lf 6375858207) (lf 647239) (lf 141303419347177) (lf 647232)) (node (lf 15503646887) (lf 9076798002144061571222) (lf 69827243532351) (lf 15503646887))) (node (node (lf 1433745) (lf 105015777091751) (lf 7181492323) (lf 3293515)) (node (lf 18143619751945) (lf 98531217821735768159698950) (lf 1071986469458690218) (lf 116558702215196)) (node (lf 18143888220177) (lf 132506252353741) (lf 1007699) (lf 16912449603)) (node (lf 19998818347) (lf 1008925627771322520) (lf 141304359002337) (lf 19998818347))) (node (node (lf 11879456905) (lf 12752076954) (lf 61029808136231) (lf 3342687)) (node (lf 6789122479188201341064) (lf 128106595147913) (lf 1957999) (lf 123156577386536)) (node (lf 123705863938193) (lf 14698586323) (lf 1040503) (lf 15435874383)) (node (lf 1062946280693858444) (lf 53332555767837) (lf 3326211) (lf 1062946280693858444)))) (node (node (node (lf 22541666164741) (lf 62126769446953) (lf 140202833862875) (lf 3211553)) (node (lf 1946329093) (lf 17114325167) (lf 7047274537) (lf 14362001415)) (node (lf 86322065875085) (lf 6241787981) (lf 9372026984762097385646) (lf 109963377180726)) (node (lf 56628540153895) (lf 1761367) (lf 2072701) (lf 138553498501216))) (node (node (lf 112710479126669) (lf 417813) (lf 53332488618016) (lf 3326271)) (node (lf 47832446984211) (lf 46734143692805) (lf 131957033582792) (lf 123155503644696)) (node (lf 14966595743) (lf 1695943) (lf 141303419314353) (lf 15033172032)) (node (lf 26940786663433) (lf 123709622509781) (lf 572024230268092478) (lf 26940786663433))) (node (node (lf 1187857) (lf 1107989974287311014) (lf 7315677253) (lf 3244369)) (node (lf 17593863929864) (lf 126458200178887) (lf 8389533805) (lf 131951865233436)) (node (lf 53330676293661) (lf 132506252353681) (lf 679987) (lf 116561655005256)) (node (lf 1433771) (lf 8255168603) (lf 141304291885280) (lf 1433771))) (node (node (lf 1543675923) (lf 1024065) (lf 4353927054535982366758) (lf 3260783)) (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 69826572574823) (lf 139649252048936)) (node (lf 1400997) (lf 51132995625029) (lf 8523800679) (lf 16912449615)) (node (lf 7449485359) (lf 68725718556749) (lf 3227913) (lf 7449485359))))) (node (node (node (node (lf 2483101701) (lf 16040468655) (lf 1826911) (lf 3260687)) (node (lf 15944596496403) (lf 35738356211743) (lf 9076870068535266164902) (lf 3187075)) (node (lf 1270064574955216914) (lf 745551) (lf 110620845065368920025317422) (lf 1409103)) (node (lf 124256223805604) (lf 46734747664404) (lf 7986667575) (lf 123159530176596))) (node (node (lf 40134926016521) (lf 132503030849709) (lf 8265145767599913156766) (lf 3309863)) (node (lf 10470228117) (lf 4362592289) (lf 860233) (lf 17046683655)) (node (lf 87971467526284) (lf 14027432133) (lf 62129722499121) (lf 123157516910646)) (node (lf 11745435815) (lf 531472590289027094) (lf 140754468897004) (lf 138554572243056))) (node (node (lf 385041) (lf 30239992635415) (lf 1153045214564909216) (lf 3211591)) (node (lf 100615985504407) (lf 117111747322053) (lf 7449960547) (lf 11544002588)) (node (lf 14966841503) (lf 62128917192781) (lf 9445818464106941382832) (lf 13422362691)) (node (lf 468400752277356552) (lf 119311441666201) (lf 141304358756543) (lf 468400752277356552))) (node (node (lf 3288604689) (lf 12416630952) (lf 57181181870116) (lf 3244381)) (node (lf 119307280507017) (lf 44535120437257) (lf 132507057873069) (lf 11274813480)) (node (lf 87045020344130017658339344) (lf 5839167571) (lf 2023651) (lf 139651399532616)) (node (lf 130303739125901) (lf 53332555817045) (lf 3195139) (lf 130303739125901)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 53332690001951) (lf 3211543)) (node (lf 46731190509587) (lf 69823216672815) (lf 860263) (lf 10469212167)) (node (lf 1286173) (lf 1794253) (lf 140203907735783) (lf 15033794656)) (node (lf 2751766533) (lf 134704738771093) (lf 16577781975) (lf 139652204838996))) (node (node (lf 79791760605864921497911300) (lf 132503030833297) (lf 53332690051153) (lf 3309873)) (node (lf 17044108140563) (lf 581699) (lf 7584161833) (lf 100065759117336)) (node (lf 6375612447) (lf 1062963875027648652) (lf 508966138500743216) (lf 139650191573046)) (node (lf 127005338443943) (lf 122609976533143) (lf 2089087) (lf 127005338443943))) (node (node (lf 647215) (lf 531458844581576726) (lf 1859683) (lf 3195211)) (node (lf 117658348617879) (lf 56630687899719) (lf 15906726115) (lf 109961632350236)) (node (lf 35736342749209) (lf 62128917192721) (lf 974931) (lf 15033172035)) (node (lf 8560118005452542083208) (lf 123709622395033) (lf 1153061708313116862) (lf 8560118005452542083208))) (node (node (lf 10805715085) (lf 12752076954) (lf 61029942616135) (lf 3244383)) (node (lf 119309428007061) (lf 468418346611163144) (lf 132507057627309) (lf 13892911144)) (node (lf 123705863954585) (lf 5839151123) (lf 16980549845) (lf 14362992726)) (node (lf 1062946280693907620) (lf 51133398294557) (lf 3260675) (lf 1062946280693907620)))) (node (node (node (lf 581639) (lf 62125695688745) (lf 105784551419033653416149022) (lf 3195163)) (node (lf 1677893637) (lf 12819292335) (lf 62129454243913) (lf 524295)) (node (lf 6241394717) (lf 128657491869900) (lf 140203773452463) (lf 17047060606)) (node (lf 1368103) (lf 9002984002601856041108) (lf 8523833451) (lf 139652339056726))) (node (node (lf 110512261243017) (lf 417811) (lf 53332622934096) (lf 3309885)) (node (lf 47830836387863) (lf 46734412161093) (lf 132506789404841) (lf 13892780056)) (node (lf 10805829787) (lf 778319) (lf 141303419347153) (lf 1695808)) (node (lf 127005875364007) (lf 9076770979996205891734) (lf 572024230805094494) (lf 127005875364007))) (node (node (lf 1695903) (lf 135802505339063) (lf 15772475619) (lf 3342667)) (node (lf 17593863946260) (lf 127008023060679) (lf 1941613) (lf 117658213859356)) (node (lf 35736342732825) (lf 132506252353737) (lf 1007667) (lf 17046683715)) (node (lf 11745468587) (lf 1794139) (lf 141304358904033) (lf 11745468587))) (node (node (lf 11879587985) (lf 1392794) (lf 4353927054535982596166) (lf 3178861)) (node (lf 7969714099905612644488) (lf 7969930299079227113608) (lf 62129856929895) (lf 126455112319016)) (node (lf 123705863905425) (lf 14698602707) (lf 974951) (lf 15436734566)) (node (lf 1433647) (lf 68725987057741) (lf 3350935) (lf 1433647)))) (node (node (node (lf 40133852209157) (lf 62126769446929) (lf 140202833862871) (lf 3244321)) (node (lf 5704491029) (lf 17114325151) (lf 57731273269289) (lf 15033171975)) (node (lf 720662262378037388) (lf 7315529805) (lf 1974385) (lf 12214460470)) (node (lf 56628540203047) (lf 47834326425623) (lf 8389615725) (lf 139653010145376))) (node (node (lf 112711552966797) (lf 303125) (lf 123710025179345) (lf 3350935)) (node (lf 47832447049751) (lf 4899512325) (lf 128108541313192) (lf 131951596797976)) (node (lf 10671579287) (lf 1827023) (lf 9445818464107210014928) (lf 15435874368)) (node (lf 26940786647049) (lf 119311441764553) (lf 572022031244836926) (lf 26940786647049))) (node (node (lf 5435957261) (lf 1107989974287310998) (lf 6644342821) (lf 3342673)) (node (lf 101715094462613) (lf 1646665) (lf 7584194637) (lf 138548935098396)) (node (lf 35736342700049) (lf 8265082710607389065360) (lf 549504032302579762) (lf 117661166649416)) (node (lf 1925291) (lf 4501428942933745877018) (lf 141304291786976) (lf 1925291))) (node (node (lf 1812111379) (lf 1024029) (lf 9076870068535266394310) (lf 3285391)) (node (lf 7969822190145161560200) (lf 8560262142083443753096) (lf 62129856897071) (lf 12215222326)) (node (lf 1859749) (lf 46734814781461) (lf 8523800663) (lf 16913129596)) (node (lf 4228243495) (lf 51132995575837) (lf 3326217) (lf 4228243495))))))
set_option maxRecDepth 524288 in
private def p2290328 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc0f7831709ce0d824a4c85f0e7a0a0c11a857b0e6e09341278193032e07240e58019006200dc2458733118e23f43df8744918f101c2238449078a0d0c463873a8197164c065825e928f076c138494589ba168a4a1c09b01ad250604d88cc927f1344138492b9256071a49ec8cd070a062c1b583690f8924ee2bd8235111a0d9c48c88bd057a024411f81c70382009c1718199074e02fc3e6493986fe0e0a2fbc30d0bee188230dc61b00a117d6466838503160dac1b48003083217d431f8674926f10dc17083a2926b162c2e8493389ea12220b3c05102ce186e30086870c3524c63a285dd0b7213d42a0445d891611721dcc33f0676112a1d9c3b30ad20ee2497c58f05ae0ee2496c09b070924ae00c80f68c0f19fc3034929874211ea493c5a30312135c0fa492583122332491c1890f8d1cbe2ba872e924308d43eb484f909e07c248fc5790af61c923ecc35b0fb1247625a850f0a8d246e0c6887492330d9c1c1491784fe1b2a47bc28304e111762bd823508ba1f1c1c5838508c2167e2aa85a288bb08fc1bf88f70706167c22e855e86ff15641bf8466914f15d44534915815a0e92489c341067e1c8437787770b9e0a0c3eb47298af61ca23efc7df0966126c37b47df8fbe1baa488c09f1179243e1ac844a921b0d9c1d3490b869614ba484c03b120f064c482c1d903d9240e0ec81868a2315842b181af0a22120201ac231006a0742480c5610ac6143c25a848091ff0db420483a291fb16542dd48f9807623e247dc85d10c223e60b881268bc71a1c2f180028c8b1a1432245fd8d0a17f247bc3f311b2168c11f889291eb1624287847e91e715942d448f1876e0ee41bb842891df15bc1cc839306e60f4a476c27d0e89195e32b830c91d7063425281c691d3135c2d648e7846a0942472c5690721238e2b78373077e0e52470c34d05dd203e130825f041e203a1cdc09b01b90e4e1c985650735237e06e8241003206240e448dd815a035a46dc2bb070d0bee01b82fa91b30fcc1c248d78aaa0e1246ac0b501621f32469c18d0f8d234615d88b8919f0d2c17848cd848215741c248cb8172161c12748c9859e11ea463c3a105dd18b6110862d00a1180e3018050918b0b3c461c45108ed230602886590d0e180245fc1b104b922f61b3838491770d2c21e472f8af61cba328c651061922e62288462916f03241db44a38576128c23548b582c6035a459c09f07ea22b2458c4670ab20e1a457c2bb0fed22b615d838a91570a0c12e48a980520372453c5770f492296064826504bd228e04281269143026c1c3489f8136090244ec32d024d226e0d4825c8ca719a42f8c30d0be2194a44cc03f03e9225e0ce847a912b00a406c48938aa61192448c52d05d213d41668488911f076c0f947e182de1f823ebc5850fad2236009801504a1222e249819d0381183602882950c0e19fc31d413d827a01dc02d40a38006028c2f186870c1922261ba83988837106c443c3770761221611a824e91070dd41c84881851216ea114c22900b521fe36f887d84fa1b2a326c5950b4517962f2864d061921ee2af837d08c521e606482d7076d21de27e840d0a9521d6228846490e7093c12680bd033e1f322f3c6890bcd21c610f834f0a5d21be16e84b905b121b613983e30ba121ae266851b04220834138486985ae206c2b5848490cf018c03082aa90cb050c1f184288b7f0d9c1d245bd85da0194174454b8b7e152c2de48638aa2155c2dd48618076217242fc1730e79211e1e7884690bb215c421805a90af075c42b484f83ae213a42dc2d707752166327830c90af0a5c138485583ce048a3dfc29d0f7d214e2ea8851883e162c2e6484f8212016a426c1d904ed212e05288498ade0dcc1ca484782e603da422c10b062d210e084829904e517de2fb8656908315bc1ca483f881a16ea413c27304ee04ec413483d844a016a41dc5610b5120e614d825e906f06b414b825a906b15ac1ca483382e60d5c1e7844c90631b6436f86e1105f1754402482d84fa1b02415c27d0e2920a61418272904f082c02d48258aee15e437b82d70de5208e11684ed0a91208619585a4903f0f9418b481d8a1e172a40dc2d70b1e0eda40cc1a904c1205e2bd8815846a0932409c1a904b52046102880f8276016a406c33b067a0bf20e9c1d302f60742405c4ed0b4d20261ba8394900f0bf417d8327059520162b785a89007162c1da46178d12185a400c4a108cd1ffe1fa838a8ffb114424784668ff71dac02d47f986ae11323fbc367070d1fd62ea873c8fe7050c08644ff89fe13dc3f8c051061a180c3f7c6890c9d1fb612e8261028a033a3f5c373076d1fa61fa815d08711f9e09f80cc8fcb0dcc1d847e384fa1d923f0c17700b51f7e24e87608fbb014401786010d0e17e23edc03b03e9182e02885f70c151f6601d807a8faf067412647d5856a0e1a3dbc5850f6d1f4e00c807a8fa30a6c38e47cf89ae16aa3e6c00300a2179c34486028bdb000c2f685ea8f970ddc1dd47c9815a093a3e3c23504811f16001830d0bd61a1432847c386ba08c42a347c1800617dc2fa47bf853e016a3dec051044618b630086870c591eee0ba816d00b51ee625b81b103a117a62f485e700051ede0ce84790ab609323dac19f09fe11e23d9c0bf081e0a1c3d8c3a50aba093a3d7c34707f210f23d6c4a10e55) (ReplayFast.packedGroup 6 0x17fe31f85fe861b19cc18640518ce60142001c673000517be33f85ee8c4b1a1431246118d0a1842324c6850c91190e34488588c131a2433246058d12190a300c6870c01166e345859a86e319841b8430d8caa0c32028c60900a1180630080508be7181402840038be6000a2f7c5ef000521ce2c1887290d7004c46a47b38b0e1eca1b0c33906c121a61a0886a8fbb00443ee48658b1e21a23dac5850f6900d625d803490bf0dd41f2485589d2223a427c48f10e9069600a81a4834300540d040c1802603020d1c01503450dc6158837086a70ccc1a945078672141a284c3390a11106619b8418882f0cdc20b42c5855a0b12017c011005d00b6008802c8057004401542d5802e0b52169c01705a50b4600b82d086a30ccc1a840c580260312061c0130185144625b8510908b0a6c2f5413d867e04f240fc56f11110d8e19d83628a330d0428c4429867e10a228dc3410a3514761a0851c884f0cfc213442b867e10aa408c33f10c91fbe1ac805a8fb313f433ec45108f1193e2c782d708fd181e1b380b907490bee16b82fa8beb181c02845e78006179c30745eb8b1a174229dc36b0abd148617c875a89c3105c18687ef0cd9136e27e85b887fb0acc2af43ed880e1742137c3f30b45089e15d82e883cf12a40f1c2bb08d504de1f988cc80e301c448b40eb80ee2042038c13700e201dc075873710b901c62ee8917026e081414180eb0e6e167414d82990e8a151c02d85750bb601c403c8127010a23f420384490e7a0fcc49284da826f09fc36581e301d61cdc09b83f30e7a05d442e41e58ab6119209bc1370d6207944a0818908ba079c48241e583c604ec09b86b104fe1b2c075873705360a5c3a2805b0f761654037873d07e6249c4a041e3826e1cdc1bd827f0d96078c4a3822707fa00fc0f28317021609ba113c45d03ce0ff20f1c13701d61cdc1bd82970532016c01d83fc826f04dc07589170e6e05c442e4137922e177409b874101d61cdc14b829900b600ec29d88f91292135c04281890942078623281bd8ab6090209bc0eb0e6e245c29082970532016c01d853b024613bc273884481d7245c38c80eb04d21ac41bd81bd07da07841fe81490e6e078404d857b0736035c3e38189044e1d0409b81f303ae1eec39e83f311b215544a2413780ee1cdc0f18275026e016c112818d0dcd089e05a80b9000e052404d82350e6e1cd43988697045a089c37387bb004606ec39e88d5049a0fcc21c828f0be9136e39b85470e821cd4398869707e623642aa85a309ae136c27081f3127a075c373859f8456016a1f6c6b101361cdc1bd87c70312117426b81e703da0ff40eb87bb0e7a0fcc2cf88d8837b1cdc1bd83ed040a06f402d803b00ee0ff6054812687db0a0c35883ed0292026c11a857b049a0e6c3e381970376237c37343ed8d620a0c04d82350af61cdc39a87310d2e232c126824f0f8e02d40588189129200fc01d87bf0e8a16542dc88fd080e0ff41f983ec87fb168c1c284d706ca07bc13681db103d0fb610083ed07fa105c337866d0d0a1a242f586250c9e000c186818b0a06068a075c0eb0bb907860f082708a8f08bc113805a8a4314842a345dd83b209c22a3c45d0a76151c0f282708a8f213c091453b807607640f841e783ce09c2290c4ef09ce0c5c085885504e911760ec81ee839700cc3ec40eb81d61c641028737037a016c11588f90dce021446941bd8276050409181e104ed03ae38c80eb0e6e16740de817302e21efc2ee41bd88ba1c6407587370a42072c14181bd0e310d7e20385ba837b16742ed851f0e8a165421680d1046a15ec39a87310d2e093412788fd0b72168c056840702660804262835f037a1b9c3eb85070cf619f4342867f0bd61844338853b082e030c1818091127914ee45e80bd0142000a290c7370b3a17740e5c1cb0f7d117622e871888e70d64222445d87e6217c39e83fd07da03ac14182350af61cdc39a87310b3a093412781cb015a1efc3a285db0b2a23f42dc851f080e08041af8733037a1b9c3eb84b306c21314263887a86c30c34283864f0d1219e21afc3cf06ae11120dec4f5032e1cdc0de83c50766111416d853b0b1e0ed42b58480837b13d40cb87370e760b641b3855f089e11cc39f84b7090503ae1af82830af61cdc075814910be05cc0b887bf0e8a16542d185b9087a14841b0874081d70d7c07586e7050608d42bd87370e6a1cc422e824d049e072c3df874511fa101c22383cf078a1ccc39d84b3118e06f449d445d86be0a0c39b81cb0f7e1d142ca85a306c213743a043618e7a1d142ca85a309ae15ec2ce845d12610d7e1f9885f0e7a03ac3738283046a15ec39b824d049e072c3df874511fa101c2238449079e0f141a187330e7612cc1d088c705d206ec1c087c6839700ec47c8949010a248a075c1cb01d610b41b040eb92120a0c2bd87370e7a03ac0a48171027610f43df805b06861d1410885950b72168c26b85210a8a1d02075c90903961cdc0c98949007e00ec07587410f7e1d142ca894481d70a0c2bd82350e7a09340cb873708ba0734075803702420d7c08485470422016a4a4c12304da07b20e5c9090506252411a857b049a064c0cb845d039524261f9894906c3217c39e82830af61cdc0c98361080e051c47e8745053a242402d4361888e11241e780ef11f20484093810b04da)) (q (ReplayFast.packedGroup 6 0x2a263698316950f0b3c2bf840d08ee154c2db48818aea2202243c58f09720b5c2434a8586ca15541af83e49507082c10781868ff30f243fc4a81831a08dc044824094ff0e1c53ec55908c5270e23089c306d20e1a1b8c65106e229ee2cb855e94f30d2c21b4a7788a61f1253ac3eb081610da539c8e908c929c61c88395037b0ad404281bd08cd19062f18641058929be46e826293f30b5c4fc4a6d84ca031c07e413981fe04e407d4a6b8c4a17ca2d2c56f0b4929a60fe81f908f1299e2e9881d8b122072411c5d91045299627585ac8a17142c22b848094c7018c032852e8fd70b5c3f54a61883e175c2e44a5f8a1e16242e481470b95297603280610875296e11a88ca94b30b3c1d44a5783321f32066c41f076603340a285cc94ab022c04c85e894a70c6c3f84a518512160440a4a4f814a0e4a207c40f08121fc248dc4dd12352936342855e940f0aec5034a4b831a11aa524c21d148f1294522c18d0381290e145828d0fe1290615a8398947f140427c87f0947b01f406042ef892e0b3c17748c3891a15f427e88c28fb312343ec48c58afe13f44624a3b85a623fa2b3c56b0ace22da51cc591036a098a51bc34b087528d626d855308ed149629288d90b2e16e2519c2ab0a9620fc0a981650a0213e42cc87f1127a2364192843681970ecc47881470195289e2cb8a2694630d9c1d14a2f90c60932516c28b04320aaa4bac4d912e928ae04080c094530dcc1c84a278b321fc2512c01904260722511c5990b6d23661a788d892b306344ac4a21874a155441f4a1f87ce0fc44a74a1d859e11da50dc163055528662aa89f68007000c1404a078136281a50bc7b510d5127e167849e896308742584397879a0e5a50ac3fd111a094412685ef0262184c0614a1381fa03ec0b880aa942306441204a0f8b02283a114c2310451283e11a8289049d281e0c681bd140d28360cb88aa94170b44504c6490ca1281e0c68466940b137c26c87c4940702941ca4a0185920e423f7c447089a108c3f749ff8aae16e24fec36d06de1f123f5c59301921faa4fdc1df030d02de05b80b30f99225e11c85e8893f127c44b855b0fad225e2c2889693f3107c3f249f78afe10342db49f5871625ac15b87f089ff14bc295834f068e13fa4f9c36b070d27c60958133087127be10081fd038127b6229846293d707040cb825c93d31a3c36687f093cf194432487f1082a0b424f2c59108b206d424049e38586063c45849e186d20e0a4efc65b06a52776109852a8ca713e42dc44018ca610024edc02905dd27661998337086d275e15882ad07052756446869493a719641a849d186660ce429447d5810a1f524e7c161004a037242dc58f10b5273627b847693970934444824e939300740c781c6938f056406b497992da25e44e2c4df0c8502be04580af01ad270e26f84d908c2195c3e0836b01160e1a460c52b0a5e08044608350938313d426a49bf8efe0c5a4dec96109d61d024ddc4ed09e21dec18b49b98af216fa4dbc4c108fd26d60c682409367087438049b185220a3c30149af831a07824d6c13101ad26ae011815f01b926a60ad843c927b14bc49e834f0c05269e4c283850ce3264c33849a58382001c0e249a38052070a4d0c3e70871267e009801101b51fd63fa8744933b26743d485d90f3d26762ea85d30f35266e19983390a59266618e831b071518de10e82aa842f085c0ff8203038211842954003800618da4cbc333066e10ea4cac34707e210da4c9c38506420e1a338c5f10cd2100a331c9850c0217d43318671082e0d9c3fb83850642100a4c8c1170709263e15882ad070d26363a285d30e81262e2f4866d8cda105a4c4c21b02be0aaa4c3c14f0266035a4c2c36907b20e124c1c40d01890f7e1b483e708160f7a4c0c36706d625fe2f380c492fb04b409785ba92f70ce419b85b687fb0ac41fe493d8a5e14ac1a3893c92f325b423582c10c8525de37783169267065c499497589be19424b9c625034925964b2835292e313f42be85b692df0d0c21d496d89b2114c232496b86d20f9c1c249698a5a10cc2a5496789f2136429549658c2a197a4b1c15101ad258639b831692bf004c00880d892bb00a4475495b85160a342f9495988a2124c232495786a6179432c495582c6055c36c49538e420c5a4a8c09507ea0e124a7c09101421f124a6c2bb08cd252e3e0894987ce0fc432b494589ea14aa49ec4f90c8520fe2bf883e89b715f426d493b8be6192416949318956249e15d88b0924b13b42d54923881610443f849178046058406e44b1805212c40e349098e121c4c2758316920b0dac1c248df80a21a0428348d9868e1fc246ac3b506ee0c5a463c2cd0765223e2b583b091130664435487b880e173243ac4d708c921be2c4851508fd216601d81ec907b182c33a48358ac620d2345c44d0b8e1112344c22b10791a1e0ec81930352061c2b3826104ba031c14b805b006208ac0e44685846e17b233fc32b073109d6084829904e919ce14d82708ccb114c2af4661831a1b12241c4830ace121a32ac1f109ce0c5a303c5870c0d18fe19e886e85bb0cf416e42d9867a0b6216dc33d05b50b5619a82d485a70cd416942d1866a0b4216ac2af05a90b4e15782d285a30abc168463d8c7e18f231cc63f0c7118c631f86308c5318fc31446218c7e188230ac63f0c29) (q (ReplayFast.packedGroup 6 0xfc0ec8aeb04e20814119807909aa06f418b45db933625b42ba852b156216e44b484df0aa6166423382ad057617944e9449981462bac0ec803f042610040f4819302fe062428f86ed0dd21a4437886fd094215d4138828301d60814119896d00f206f418b84d509ea14ac2dc84df0aae16644a7824088030e3457581d9007e07cc26b8af10f56100437d848d021209da200c57509421d543be86a50a5e14ac28084fd0f4611640c38197036a07144d2872d00ca0a2412682530556225c0958602871b147c57581d9007e1d0c3a2827104ee0a0c0a0848d0dce2bc40f8821301d608141198079094215d43988735021e06344b681bd062e0e3422d89c0871b14ac2dc84df0b3217c431a8280837b0cbc0de812681472bac0ec803f021e0dec3d0838d08b2147424c85dd05061a2c0c381890bb607c432a84d701461e9c25484010f5615d41c78a4b0aa61d0c3f6c5bb043a0aac52381c70a5e01a44be82e7063610cc460440189521d5435286730e861cb410e857b0f8e0aac44281c700fa034c56540a395d6076401f85db0caa2bf40ec803f071a147424c85db0bba11643458187031207c426b84a9050611b41bd810f014616542ba827d0c9a23f44bd85b90a0213e41ec81f109ae1a5c398838f1496156c19082410c861944200800d0c8e19144168923058a0b5447040a3871a147401f849903b2177422c868b030e06242ed81f109ae12a4141837b021e23b433987bf00ba09f434b87350e621c642bd82350f8e2214525807d001a272c05145db83b20e3434585dd0a3a00fc24c80eb109a05042a385db0952049c22c8187031202140f084dd15f9176e2ee8205007e03ac426814100b601e42a381d9071a1a2c10982830a3a1e843a18a450b2219cc2ed8127014a09ac0f587ed0f3a0ef42264a458f4207642ee803f01d60e3422c868b030e062439688a30f8d1a2e1c6851d007e12640ec819702f607b410984a91489167e13e8718807f00fc2ee451d8356082a24cc7a1160912363448906871b0e342ee438f83e207b426b818908c90e363d0848d071a170457b85da871b00fc3d0859f15d607641c681f103da195426b818909310e362cf848d03b200fc3d080eb040a21340a08af700b601e42f085db0d16049c1c6838f0ada05fc0f984d70a3a12623d0c56f15e5167e01f89070456081457a884c891b00fc4268141091a167c483448d900a123428ec18d160912364028af70f42123457e87a6891b2bac0ec803f109a2bdc26b81f10282081402d807903e605fc246828309ba1bec3d184511242119c39682b50ce6147426a832f062d1e86402849985061e8414d84990df22a6c37b449995f22bec24c874095f32be437d47a1960e2c2442787a096132c0455288ec960f1e9c54d87a2960b1bec581c27d0dcd2c0613e873e95ff23b43d54afd84fa1d0224cc4990e7d2be63a187a7043a2be257dcafb04fa1bec10e87a695f709f457cc6fb0e5a222c3d14af783b209c413b8141007e2bac2a38654905b165441f41eb8556058c416403f83b22bac01f803b062e1efc22d8277028221741518a83042207ac26a4af58282016a579caeb0b5a2bc627884e9062d19560f884ef0ca912362468493094a1e82246c6f9091a1bda577c4dd08d52bb6163839091c3009c470404382420494037804295d7042c42649c3813628444e1824095d302644f1408b8116241248dc91b08ed2b9e2538ae5857629fa571c10902412b8627285aa95bf16ec10185b695bb042c1394adb831617b256cc40d07462974169802d15af17fc325461b8c3605a256ac3c90d152b4e2dc84f9134d240e43187d6841711640c98902828f09dc0a3820a95a313bc27389be9577042c1f24ab1894214b254ac4ed0e2d149619985249183005446049a7931e269a4f3c2af13cd246e157891a93030ac44c048798b2621e2548c373152127ee22d89fa950b0cf41a084829467103451949f5952a27d2460c99b1181198e19b866289ff266c27f49a7866e269a4f3c33713cd085e252821694af153c5424a3f8afe2ac24fec339147d236619988d8881f0cdc20747b18b0e1ec23f7c01514ad02de00980b687730ee43f74923866e248a48dc3371575126624c891a8c830ab432049e9856227f24c0c0131301234636889e88d0f09943434879878e21e2462c48d1189124624888d0952315bc5484a618b16298245bc593116d0f7e2cc83de921324244ddc4e9137521be22b886e959f1c2418b49cd86d20dac3e0864b0cae0b444e64acd843a0702105c20b05452536228849112992b2e00280a2959302e44e34ac78696125c1744ac586960ba2561c2bf0322119a560c4e90b550f860a383e108512afe1dd80cb06e60f5255ec593027d2aee206840b14152ae625c8480956f06b414b825c956b0d340b2843c95670d3421d48c9892211444644ab1881a20fc2aa83a2828b09840a2825c955f1b0413e86b0955b16542db4aab815a2432554c29b0b950de61bc856c954f15f414585050b712a962ca84da954718c432b4aa18a26172a54fc5811362180c54ec4110b752a6e228848d08c91f662be87d895330d0419f85c8952f11442468478952b0ac415683889153058c454413f827e033a549c0a5079a0e4a548c3bd07292a3e20e85cc951b06d41304a078956281a2cfc2050b3d2a2e13f827b0e85) (ReplayFast.packedGroup 6 0x223e31c8280909b065c056825a8ef71f0432546ef8112025c3e045db80ae1bba2a1c0570dde06c454244e1859e0e8a02bc25300ad0de619f83410aea15ec1bc878284eb046408a843883d3097455e825a80af015c39b4101881a16fa02bc0590efe015c3908101085a08b410e84af0e920cc419d833f068221143c1857504ea1adc31b8149029e057c22285db0ed607a43b783c30eb600a40e285430b7214ac296854b0b2e166418f84e08a8708b434c83310a85176e11684af0d320cc42b783c90b5a1d6c26b80290a5607142a1c4fd0a0229ac0d241e986ce0dec3bf80570e4209d435b822d0c6e055c257815f029e0d0419f88450f0615d410e87490d320cc42a184df031a026c49689c30bb6155c0f4454380ae1c8411684af15d215d43bf8101085a08743a48699066214ac28080b70c0616fc52a866284eb0d0419f88450f06040411684af0372147c19e863704ea0f2c1e283cf0ed61dbc3ad84c1118a0aec3bb859108fe113c2b1854308c517ae08a899084eb052419d833f08890406116821d095e040413a87730372147c3a48699067a0cc419f8341108a1e0c0758a3309fa1dbc3bb80c90b260ecc1dd83c70ad626da080c28306261e0c1398101051a0a2c116851f0bbe12bc3b9821d0e921a6419888050ed60f7c3e7893c86270cfc1a085ea84eb08b410e87730d6e286c02cc2830ef5015e121877f037208d4189877300ae1e0c2ea827480af090c02c80570b5e0a8c3bdc5dd0e110c4e116857b043a1d24198818d11a6291c475888b000a1ddc42687830b120c4c31b877b1109213611688d3043a23ac0028a470e920cc41448a0f05561dee433807d02a61fba345c55512e1150e11684d709ba16b43bf4521881a1fa2200c0ad07510e3e0c681c6845b08b4129877e86270cfc1a08400845b0e3c189877b06760d042a18213067a1c2411686ef0b5a158c2b0856f08fe1dac3bb84a9031a1ff40e382b505760064290438f84a61dfc1c783130ef617642d5453d8ade16b21c7c2530efe0c4c2d587370ef6094c3bf8709071e016402b85d3054617721c7c77f06260e3c2d687730d1615bc05680c90ed61adc22ec09b11690e3e22e877b0ee60e3c3c182430ede1034426843902c614f2426c77b071e1e0c0c4848b062616b42b7876b11c21956206883f10c6154c120838108cd14f63b9876f081a1dec32a843902ca054c29e8555054e16ea29ec4370ef6195418983a50b5a06242b7876b119a246415d82c112ca28f222ec31308ba0c4c3bd853d0b5520360c68940871f16341c747ed805a17f42f944a3867a0cfc1de84a284eb09d448947d3911e12223abc1650c151a8e0ce81f28d170cf419f85610aca0eea1cfc39f08f515c6281864286271c2439b877b062615c232ac5730aea0e3c3c142e3881a20fc1d283a304920b8c0e140cd8b1603322b8c9bb04fa2b4226ac18d0385128e2c987e4893301f4128448d806e2032200c2830ba10e3e2e98a98871b16bc1514379908a1c82197c0ad067a0cec19f8445076605cc3b780b90d6d09d62c48a9884a709f439b424b828a2adc02d423395c6016a0f9c2530aa2092a0f4c5bb12fa0f644fe898f0e9506f603a827d014601d40388738807f147403a8b0303b209d401f854700ea2bf403a859d01462bac0ec8459036a061c2c8803f03d215c411982750a8e084c33981f3037a122416b83788467076413a803f0a8e11640da818703d2084c05181890ce6147403a84c113ca06f457e84dd03e60cba01fc1d90ce61474575803f03e2195411984c110d22792197c6f10df2128c375423395d6076422c81b5007e19540f885910ce601d42ce80a30ae208cc16b8869091108ce22c859101462bac1bc42078b2206d451c80df04b904de04d8136840b026c46941f3894a13744a284d483db156c2a6824c837b081c28d417f93ae02442f440eb92d20aaa03acaeb03da01d45788ad10f4d01d60f681d9007e07c40f9819302fe06240518aeb04e22bdc14180eb040a1be43bc86a30ea61e2c11984a900ea01e419786730f5215d40de83170986135427a85b90aae154c2cc824108ca119c050809106461f12197c72b04ce15ec3e3808501360e3c35f41ed865e076413887bf007e0a7c24682830ce6028c57581ed15e207cc0f8818902fe03ac03c838c871f03d40568884871b12840de831709aa17142d541ed894201740ec878d0efa1d543a186fb0e5a08742bd82ab029207b41c681f3031221340e0438d83b2135c0f4818d038211940cb844f030d07b60f881ed09ae062429781c706861f4a197caeb03b200fc1c6832f120e07c40f684d715e20624352877d0f561bec2508575043a071c0e0838f1536292c297852b0aa61fb40328501051225cc4ad432f893212bc0518aeb03b200fc109840103d2064c0bf81890a3e0cbc3c7857504e20a0c0758205046601e40de831709aa13d42dc855711460902197c499095e2bac0ec803f042610040f4819302fe062428f868b0f5609c407582050466017403c832f062e135427a86a70eae12bc28f852b0a5a137c56081270bbe021421682410ab608dc23382c3057617a432d8350865f049c1978085056a22c2345c68b11c30a0c2ee468b893212bc109840103120e340e381e9032605fc28f82ab10ce05242ed84f50d1521363e388850142024409587ee8d17)))) (q (q (ReplayFast.packedGroup 6 0x4a406280d104d615342b985770af215ec41387430e7e1cec38c818d09520cfc042846708ca0ad426e87410536143c12f85d1075a0e4a413c12907a9209613e879c901f09f43d146f9896a23d21eac4a5014620aa094c0c50ade04a41ea86e70dea1bac2bb85790af61bdc37986e506e6203c37c88218536299a407c163146e101c13d86c50b5a1b8c27884e9157625da1eac12907a91f863a084e513791dce2e985a8891b123423343d581a212a42a6818d067e119c042848c825315cc09486e70dea15e441281630de60dcc1df83b7015a035c0428848825315bc2a6818d095229ca062c0d104d615d437e880f0aea031457f85750af21e5c5488085067d03162ba85790f2e15ec2bb87450e5e03442b9879f02c61f84410876707aa12cc01488a901b60214049808915fe02b41bd859d11de0ad417882ed068a0b3416a87730c8e192c20386090c2a10e420280c507ae04a421448218aea15e43cb83bf101f0cec3c747e18aea1d143cf81630af21e5c3f08767005222a41cd80850f1e212457f47e18aea1d143cf81630af21e5c453872f0ae60b5c06580ad0fc2250c3c747e18aea15e43cb8373031a0d042b7827d0f550ee62ed83b88f7f021425147bb832e0a0c12d47a186ea25da3c1c18d0dc51dfe43d8a368eef19d420c424b887a0f6420c405780ae092a119c057046506f602b81bc807f015c01f477380ae2afa3b7c0570f411dae02b8af080eb015c03a40a380ae028a065c057019508a602b82288d13015c344468780ae1a1a3afc05711a90c5e02b83168eb7015c3df454780ae151a39bc057101d1c8602b88f08e13015c47d46d380ae218235bc0570fc11a6602b88268c0b015c42e405b80ae016a2edc0570f75173e58087a28b3f167c396454390561c02252ca8b10fd128e15a8392891b0ad447743798722208416443418aa20e540428240867f15444da433d86ee2aea19dc18d0aa2227a198c75f140e1e12197c4a508c90c7616682ec8627177c2d542f988720c7421d4253815a0982116c2bb1141016625b85de80af0de402c822d04a61dfc2b780570b5908b6250822c80af135c02b877305f20b7c19782530efe01642b7837b0e6e08b4438833b0a5614bc101834709ae1cdc141822d04a61dfc28f869906620cfc1a085a90bbe0c4c2e887210b120a1c3bb8603109e11443028191058a118a19dc2a50e6d015e17c832f00b21cdc11682530efe015c34c833106760cfc1e484430baa12843c1828905161c84251877709fa2a5c29581a1043e18944ad42f984a61dfc02c856f11d20cf436982f90e110cf613d873685f30cbc14180590e6e094c3bf833f06820cf424682f90f0617542e7448d80b2094c3bf875b065e0a0c2b7822d0a3e0cfc1a087730b52177c3b585d10ede0f4c2b48589014a0e643bb82b5088b0b3c563433d845a1d6c256832f00b21cdc19e877306960a94297433d84a61dfc19d833f088617543c182f985120be4390432f84a61dfc02c856f06f61cdc116827b0da620142d684d7094211143908235049e02b419e876f017202fc35b848d0eb6150c3b983cb065d12362ed83cd1526123415a84b9108d150e11684a110e2094c34c8331069614bc1548219117628dc30184090742182417482b908090cf6116851f067a0cfc1d98373077a0eec2c585de888b08b4129877f0e6e1c2402c84a10ade16b426b88050a3e1a6419d833f068221143c185df05f20b7c1e4844502920aac516821f09461ddc26d84fd118611442cb85990a9614a4231831b13cd128e2ed84b90a850be6251876f06820cfc42287830bb608b43ad88c50a3a1dda02cc05905f11dae19f834112691d262c988a485f30be43b5822d0e921a6419884a1122625141c3855d0ab20da41b58a11140a118a4a2c76b05f2244c11684a10ede1cdc3a48331067e0d0415d82c105861d6c4a2823b08be11844a7855f12ca1ddc4b48721108a1e0c2cb85991416230a4b4c22d0e920cf4198833f049e02b41d983c707861adc3b98871142d25962ed8341090e065c0d888150e41253e3ad876f0bb608b43a4869906620cfc1a08365139a1ddc243885b032e06c405681f30e4125163b582c3058208b425087490d320cc419f83410f8e09044b687210aae1a1442286510f0626142dd49138ede176c19e833b01360284048823f047a1adc48982b505761d6c1e3803705ed244e11684a10ede176c19e83410ffa119c3bb844f0aa6163c24481970362285439042f984a61dac116877f0e921a64198836700b2244c050809105f20e0c250823f12da119c235855309ae0c943e085ed0b5619444a483d90ee616ec2ea8782908f22e43bb42f992260ad404f86d301361adc05080850bb608b419e833b067e0d0411e88470e4221143c182bb0eb600dc17c82f709720f3c3bb88770ee5211e39b824f017e02b415a85db045a1d2434c833d06620cec15d875b006e0be442384b90ee61ddc4398165127b087c155491386ce094c39b85db045a1d2434c833d06620cec19f8341070a264c1c382b504f6128415d82c30eb6244c3c188450e4208d43e3824f1196117c23080bf017a1adc2af85ef006e0f6c33482f9080612e443888730eed244e1b38993070a08b412989130b7620fc569491384a608b43a483310b2e166432185f10c8e19a4201887705a628fa451c34f1351) (q (ReplayFast.packedGroup 6 0x99c0c6833f010a027c36484ab0e3a1bfc2a8875b04e209cc0eb810900b51d8e06483ad0b3a15cc3b3876300ea1c3a3b3c27b0372198414d88030952299c0cb8acd0db91d8e06483ad0af615cc3b384a9031a12ac3e8880314ce065c56687628ecf032449784a9080e063419f87b9010a0e0421c8149055224aa396c72f0af61cb41d7859f094a21842a1472d8b3a21fc1d6857b04f61d9c39687228ecf1cbc13d83ad0ece229441086dc8ecf15cc1d6872f019208743b38a46914b212c385833f010a1c2243fc72f0af221d648f88750f0a0cfc042809f0dae1c24386487b84fa1e5243ac91f0af209ec36b870d10c30294384483182e203da3cbc1c10ecf065c401472f837209ac062857b0d5e0eb42b9829b036a09721d6c5750e8a1d9c06286c30e5e09ec1d686e08ecf15d42bc8797018a1b0c397857310c21bf441883c1078e1e3c3fc876690c3032443048318aea20c43d48575018a1b0c2bc87970e5e03242b988750aea1d1457f8575031a0314361872f10f61e3c19f809f0dc212ac3b387170396181243dc5750af21e5c06286c31096214613d86e0906315d42bc8797018a1b0c2a6851f10620f041e383c50f1e1d9c2ef84ad10a20aec3e78462906315d43a280c50d8615e43cb872f019215cc41888758dfa218613281b104c120c610e883090a315d457f48318aea031436185790f2e1cbc064833f010a03dc00c88ea904f0d6c48e47f9831a12aa3f2c17100b51ee62a7854d070e1e8e11f84668f3f25e4301454184521ee20e5c22f02e2072a29fc53f00f215022fbc5f702d11ca60da84848c7f1e2c25587628aa300cc2a845e18066016a2a8c17101fd12ae2a682bb0956119a1d6c71702e2181219dc4890c7e1202150c51508ae1222062c0c5054215dc39442a1818a229c2f083ad0aee0cec2e740c5854203142bd859e818b0a8439783ad018a03442b985d50af6154438c841f04f6172436486ff0a2a16a42d5856509e22aec4a942a18aea0a8457f879985361dfe2ee854285430eb4062857501a21dfc2ea82a10aa11dfe28e8716875b15dc06283ad0f32147438743ad8aee0eb43b7c73f077309f413d86db00ea1c421d7c73904fa1e321d6c57b018a0eb428e86fe875b0ee406880c50aa20eb43b783af0a9e1dfc11687328eff026c06281b1077215cc0b187f8875f03140d88573075d1dbe28e870a8bc315dc2bc8790875b0ee406285730aee15e42bd83ad0f3e1cfc39d87190efe1ccc3b7873d094e15ec38c859d0ae61d042f084dd069614a427a8aa88f3f09f41d6477f83620ebe16b84b908b21212179c39505e60e621d6c57b0aee0ee406283ad0e7e1c641d787410edf12dc28789e4875f0eb406283b90e861cf42b985770e7e15ec38c85790e7615bc0d883af0e660d2c25685ad09ae14a427a870109e213a44b0842510890ebe2b78373077e0b5c24383b10b8616a21d6c3b9018a03441d6857b0aee15cc13d85510e5a1dbc0d884b70a1e120c40183af108915462bc85770aa10eb63f2857b0aee0ee42ba827b0e5a1dbc1d6879d10621c3c2b7829b0b5a09cc4a384f1091b042c18b43ad87721f943d181630af609ec3968373018a03442b981b1104e021411f848d0f4e1b74389856f1092200c2d683ad157626ea246c573091a17843b2829b0efd1236250854d09191cb61b9872d0d921bfc2b785ad09e213a43cf8952904f058c0d887f890070a6c13147f9853629ba3d1c16306e603142b983bf0f460b5c25c87f9076221bc042842507260e54163856f137d1e8e13d85770edf1e8c36d876f0e211fe61b983bf11ba206a3f2c5790aee0ee406280d10aa315cc48f879103620a6c2a882728f5706b402d479f884a2aea2a8c13f04c50ee62ba87450f3e058c1dc85510f1d1696056845c8aa3026c0628575114e1cbc0d8854f0aa21c5c13d86e104820e6c1168605031200643b3822b097207321dcc3b90aea23b2251c373077e2bb21dcc5750f5615bc2d485750ade177c54a85ac825313c42d540cd807a049a062c0cd0dce09f40668129018a15e4379857b0dca1bec19dc5d50541033609480c5019a0ee419d8738877315e439d841f0aee1cfc2b98373077a1f9440182cd05ae02b439980290966225404284a305d90a8614d8850827b09ec36d40cd867609f406685790aee04a406283b9027a0a843d187950f4e0cc62878a60854315dc2b982a10af20cc43c985a509da1c3209ec3b90af215dc2b9813d0f1a1e8c3ca83c913f104f62bb8573027a0a8620f85c9100a209a09ec5790aee1e1448f87910f260f2453383570ff20a8448e813d0885209e3c4850f0f150ee62ea85d70f4d033613e84af043a15ec2bc8129018a03341dc85d510c221444ae87d0877325743b240cd895e09ec10e85790aee04a406280d10ae6209c2ea8861083e21442e4828309ea18dc066852d02921e241a18ad4819b175442883c3083e0b5c3f280cd05420ee436a48618baa15343c285a5031a21d2413c3d50f1904a609488270f0e026c19f86f4904f04a4413873906761b9a413c57b02520314068826b0ae6058c41386f10dca026c46e8838904f209c2bd80c5105621742cf48278252209c2bb833b0f11209e062857b0252034413585730676209a42ec29b0bb9209e391829b14ce09743c58197149104a609488271609211e13e86fa904f) (ReplayFast.packedGroup 6 0x1f2c3b186e3091b15bc05285ad0b52177c28f84ed14ca1394246828304e6042c567448d90421c34206883f147e152c2cb859912760524246812092770cd415582f90a6e08541678360927315842b9493182a605942de47cb80f60f4416f824301a206f40ef82830dc61f2c38541df84e60654138810b0ac2077c18b85a914ca177a3e5c7f910421c3441f8a3f081a0d9c2cb8599066a152c4dc82550a6e054c0b285bd0a0a1ee22deca270bea264c3098a3c84130a5c12d820904e114de15582f90876086c4ab4255843a12bc519420f93b20a3420688bd137210e451e81650c22256a03dc081078e0b6c03d87ca823b09ec362407b8b26095413080810302164c2de826104be083c1e382db108609dc02d88110776159449880ed023a16a42d685df0a7214dc03d493181ea01b6036812684ab02041e382db04aa1f2e2c98195053224740ec87cb04ed095607880ef0b2606f401e819584c60604138403d9086095414b805b032a27ec090810b024e00f418b47cb90221f2c086492b89e216b248fc6cd0d1e1b4436a87290d9d247613d86c692270eec40881208a8310344dc41018f2a04043c644eb8b72152c2ca840d0f29094e1fa891084171cec20681b10b220516455855504a60e92040c20b0e7a1d1404088fb0e76103413281b10b22098412e8145015a039c14185410bbe13ac1e689b90e7113ae39d873d07a220144168742841713ac04081b104161c3a275c08109d624360d8827b04161b1a455c1b10b2222ac41f44eb810206c4275820b0e2d13ae04088fb121a244c13281b10b2209842758805028a039c2a085de922706c4105870a921b09940d8859108da090c068837b07a20b7c01b84b90f720744112822b028a016a47dc26503621644064826081d3056c559408181d21cf43738081094a1b2c38087630e7219ae1fa809f01cb0634466408181d202040728738875b19ac34184050616141a072c59111f603941d648fb814a23b447cc0a30a8523b62b788050242177c2d6810b0fc3147c3f0408181d21cf43a286e70e621cd42368243010223b416f83c70e76103445289b905a6191c32588610c7a165c41f8adf02620a4a476c0e911da1b9a478c6b70e6523be2ef85a881031cf43a2846d0486034447682df078e1cec20688a513720b4c095864b0c2a28f40608081136923b639e873309661cc434b87350e5103a607488ac91ab1d8c38748ad84f61b64454c1bd0e1d218621c82f907ce190a074c0e9079a0f1c16f846d0486034443081b584f61b5437086c50d9a1b4436b840d114a26e416986470c96192430a81b508720be41f386430b2e19844fb84a908a6131423248a7837a20aa452c40d1461221e19a893a90c303a4430887f837a1c5a43ac1bd0dc521861e6886110df06f4385486181a2090c23682df078e06f43dc4821855e28fc3a647f98026005c486869c8fa3103441f8a3f123210dc2cb859905a60c6c50447b98e1a1c0c383840d06ce26e41d182d30c8e192c3248615036a1e6621c82f907ce190c2cb89f7107e131c1468a2b0abd06d61b38153054e28f441f896b1326165c32840e981d2129407481b48f2f17cc4ad8215055506d60da876784f61b54396c7630d8d15ce39685a8836b09ec36786c50d9a1a3c36886b681d303a40da84eb875e218441540e9836a03a2215c6f1078215bc402842b0b5a177c27284eb0ae625da3b1c56f0e5f2014396c5ad09da177a074c59101d216f435580c901c21cbc1e840e9908603bc07880e909561cb4397c56f100a04842d685df0216139428f89088e5b1fec47c870a8d6f12a439441b586f60f4406481b501de1aaa0dac1b506f60f44064854311f2159a0f8c4ed03e106d62ce86b701e20dec1e880c908b201d40ca81b48e53063415d84670df224c42298a1e8df30aec49c88ac8d77054c21c46b786f60f4406486ab8b222a3231fc2831441148637986f10a421b122dec0e5068115ce1ba8aba836b06d40c38a3904da04822b3c4ab0a9b210c02d44ab8b2206dc1dcc29704c50eb6078834182e21cda193c4590e51031606285770e7e03142bb83b885db06f438840c58af60d04062859e84cf0bb42de802a818b15ec1a08719068215ec2b983ad123e099c37280c50d5e0c9c38e84a7018a15ec357891f0a9a12ac391454d8782212c293c27b0d910c9e1e382d7006e12e417d886f05fa0c9c4a98425110d0d061d6829b0682149c0648a388a4f0d041d6829b0af2099c37982650ae6226a1a0c0c504ce0d0435542d585d20bc416a8ad700550d0628e86ac84cf0d042938267018a1ac41e3873307821fe439c4341875a15ec1a0852704ce1cbc1e383c10af6153439187f90e3915360c6852704ce1cbc1e383c1075a1534410863e8a9b1cbc29380c909520eb42b9821d0f2d149e06285790d7621d439d4267875a15ec13383418f32167a133c72f04ce0eb42ea85730682107c2e485170d6e111a1a0c5d50af215cc48f870d15820a6c2d58a8f09e20c5a133c267067f12940de854284cf099c0c684a906821ce419f873309570aec3dc433f84ce1cf40c684a90e5e15e439d857b0e3203241d6854d05ae24bc2b384070df21d0419f80850f7211941c08439086e0524293892a868315e439d83730ade0d02133c57b04ce167c13387990759099e396887f0e5e06e41d6857b0ec6))) (q (ReplayFast.packedGroup 6 0x94c39d8593032907d601a828304ae07d4365809f07ea094c1c2873b06ca15541af83b483eb11b401a817d00721ccc43f873a82fb0a6414b805b0bc220c2029c053081a0d9c48a805301a205f4206839d06f622943f482cf129e1b120bec05302fa153412180d101ce1b8c49c86fa81cf229419a840d137225941ce86a706ce24c4146828b041e0a941f883e703ea29742de80e70fe107d624e838e82fb014c45282cf066a153420689b912ca0e743538367006a090c068817d0dd61b8c37d81df1086215c14185e1107e21dc2a580f70a0a05243d581f1940a10ea0bec0d10486229420689b912ca0e74353846d05ba00d4498849d05060a340be82a503e203dc0a4843b06860bdc15a87f7014202442f38a3c83e300640e2819704c505f616789450e09014e029817b928605e60de870c80f7192c168407788162682029c0c90b2605ec02982990329014e0be80c90b2600d439082cd04fa09ec0f886df00a61b7403d80f702f201dc03781f50d8d01ee23680c90b2600d4390807b05b505f623680c90b2600d439082db00f603dc0bc807700de05f40f8c27b093a1b120bec2cd02fa09f413d86df00a61b1c0f886dc82f709e40bd80c904fa0b2a17ac451091e11ea165c29900ea077c38a417b806a11b401c807b02f600d423680390b2603241bd80f7029205ac0b8805b0366098c541856b076a101c214830f059625bc17f41f589da07d20bdc03508da00e42c980c9077201ec0bd829904c501ee064859300f6178213cc03508da00e42c980c908fa0bd445b83b310220f84131818104f111f601a83b98b26032407b816b02e2016c03dc1b30771014e27e859308ee11f42a9819709b60a0c13140398192164c16d872100a605ac01c80f6806b00d403d86870e2d153620687a8834306b40e44035806a01ec343870e810317a431181a0806b01ec1328035010210344c8873a810300d4040873f0a9a02b4064873b0f4e1ce41e68a590e651e9e4dc873a8a9b00d4040873f00f609942a686cb0f4e1cec4078739079a1ccc24d82cf0f770e8c2aa85590b761eec23d480f84a61cea2a6c03500f6203c2a68738901f00d4040873f00f609941bd87a70e760f4452a87e3806e099443b87410976210c4fc47ab8b2e16f44f8812b07e221844ef843a8f4f26a403d40e78a0627da01ac7a7010200d43d580e7015a03240d4c1a90b9e21ec1d482cf0fc51eae1e683ae81cf00d403d89a901ce0f420d4c40d10f5039e2a684a4806b1e9c03d8265010200d405680c9018e039c0d483cd0f0a1e2420683a50aaa25c450a878a835306a41e8453992860ea40e9c27b12e506a62b785a90b5a177c29c853503a500d63d3807b01021eac1e383cd0f0a1e244ab8265106e210c3fd81a9102600d414188770f151eae3d38a610f561034407894294c31e9c03d808114c21e2409e854d84ca1532530c7a700f61eac40783d10ade09945228a558506204a522c54b09fa09ec4e0c5ad0dba13b436349bd84f6270436b480f8782255a3d5c07b04ca26a41e8854d814a03d441b854c81eb00c40b880f48f4f1eac040880f0f5626f41e3887b081a1e9c05689b8948709f436f47a780f60f1c13287a691fb05ac3f247a7906e06a440982830532016c01a84eb11fa13f43d34819819220623d5c07b137a1eac0638081078e02b450487930ac2099450b88ee945b016c515c1dd04e128262a087908f2728241328793143f2adc02d479380ba1a9c3fc89b90eda285c3c984fd12e226542a585970b32290a50bc037142b12ec4fcc22903a51eae3d589f9141724e448e4a0580d60aaa4fcc07b13f20a0c132881293f301ec13289bd006e27e407a80850f560f1c0d48a0514131034503c6870e1928162b08863048206240e784bb11dd27e603d826513cb05c40b5883700b51eae4e9807a84b71eac12d49d384ca20624e0c40d0d9a1b4443b85bb0a960aac17c85970b3214145518222937f0d942aa835f0775248e2dc8aa70a06248a4dec9bd00f526460648990937b0dec1e889b7819226a613289918b26206243fc2cf11491ea61f9887e80f701ec3d4874304fe26162a181bd0d95257656f8439086e25f4470c06902cd1ea603d87a9094921fe47e87cb854e10e23d4c07b114d1a9e15782b10e9a10341d140c1837a1c5203dc0810486034403d87350d2e1d14373873d0e7e127435386cb0f521cec20682530e720f3439982cf150e03a41d483a30a0a15541b7883f026217d430980c08f531b2c39e83c1078e1ce445987328d4f01ec0e5c1bd0e0103864fb84710abd01ee03d80e10396066c384870e8397072c428807b0192072c0568767128610344dc8956839721fc03d80c7019202b40e586f3081a26e421541cb80f6038406480ad0e12123438585410e1901ee03d88ac833709ec36c406180c2186a03dc7cb10a21f2c03d86fd01021e9438b876307a2238438b860505be1e0435380d100ba072c3d4821d0c6e054c0c688eb148e1ff4004819b0fd91f2e3e5811d0f9601ec068895d0ecf0dec3b3415d881a208441f8a3f0a96165c2cc833504aa24ec0ae89738db625a616786ce92cb004c00b83a892bb0f4416f894f12af09ec36a494f848624744a187f9114a06d44a2c40d1372090c4708931866a0abc1b3840d10ee20fc2a585970b321414498893a928709ec36b47cb80f6) (q (ReplayFast.packedGroup 6 0x83c36e80c71429095e4a1840d027a09ec36a89b9015a083e07e873704be052402e82831379081e01c82650272032401a81df84c2065c01e82cd05ea04f209cc03903a600dc1328035036e077c05285510272287a0efc1df081a099401b8ab71086016c0b880fd037a02b44dc870a83bf099401b87910f0a2adc421805b02e2077c07e41d38072099401a82db007a074c01c8265006a0b6c01e8265156e210c02d803102e203f405681bd11360a0c386840d1441074e4a18265081a14e4056825f0506074c51f41b5928609ec0da41df815a1e4a0dbc265103103de24d82cf01ed06d636a8973114903de20087ba81970d941d1406d89fa2a5c5068876807f0d6c17e403d8192032a01cc053007a00e4373803f0e7e01b436580f7036709fc3a140f7806a03dc39d840d031a12a413a856f11d207820bec131074903de2b783730fd61ccc259818d14e101b639f803511f202942c8856f149e23b42d688430b520e540b8832b00b6177c1ba8961036e14d4285403f807a1ce401e86e7007e19ac365403f807a00e439f803502fa1cec20689b9015a159c0368085040e00fc14181f5107d01b60b889b9015a01b407b417d8dce1a5c3988735036623c201ec257007a02ae13d88a7148500f6055803d007205f4052813d128610344b286a704f6164405286d1040e116414c835f123a0dd4086820e82fb02ac01e8085007203440da8957128610344b286a702f906d617681b5007e1c2a0dac59d05261a9c3fc808501a205f6452833506ce0e140c684a90e52278c32a8ad9054a071a055c03d0072164c05580a506e60d7c22c813c8157167405580fb84f611f2055c039015604f401a827b03bd02ae2ce803d010a00e401a80750e2206cc4c781f512f61c1434986b6807b02ac42380ab006a05f4055803d0de6103437486ed00721bdc01a824301a21bc429088a506ce16fc0568843095603ec37582d30bc2191c32580f70c2a05243cc40fb881a1a4437486ed01ca0fc41f382bb094e1fdc04880a114ee1e8a072c367126e246201ec0ab108e00d401e811c815709ec055403d807a0392055c039006a034405580fb094a0e74353840d12ca090c0da86c70da221041ba820f021a0a642ee420f8ade09cc1418255064506d60ae82df036903ee055803901f600e41078039007e0bb2107c39d091a090c068870b114a0cd41ce86a7081a259435b87b8815700e401a80ab0db61b5c252884903bf05740d9c0c910f224bc0c1c81107c209ca0aec6cf0966247a055c039006a03ec2ce80ab01ca0a4a07dc5cf007e20aa055c03d0f2200fc386403d9086167406481df0956016c0b88a3900ea00f201cc03900a722b439e403981f600e4029873b081a00d40558739014a12941f48701015a18fc2ee40ab8396094c36540538072014c23680350b26032406582db0192164c130825f03660a6402d85e101fa05c40558183094900e607d803901f61b9c01a805301ca1cec20683b901ca1cec4dc80ad01f2052421c83f50d96210c03940fb81f6057405284a502ba03ec029818306f60b2a0c1c59301920dcc130818306bd057607d83d5006a03ec0ae817d84f204720aec053006a039407d848d06f603944a1840d12ca1a9c48e885702fa03940ae85dc81f703ec2a0827b041e1b522a0c03508da014c2a082430a9a21d4290454d81a2039c0bd45418b260324065826104be0b6c0d9829900b6178450940fb806a014c07d824301a203941d7827d10f6039c37d40fb84f6167407d847d8daa10a603a870a81f700d4029842880e703ec07c820900e6016a214c0e508521b143798843081a22944dc82cf015a1bac07d82090bc110a6072859d0486034407383f792860a4e03a870c81cb164c06480fb01f201cc39b4053806a014c07287390526037c05284a507d315bc1f4873b0e02177414188770b5a13b43a043e98b260dcc1da835f1022061413b429381ca10a401cca8b0e86165434b87310e6a11b401a824301a21b2c01c873b081a20b44fb8adf12e2257428183f707d217942f886590c760a4c022897d026210ec1d482cf06a500e6064803888530394373805307731ce42b785ad09ae2562191c9bb0b590bfe191864081cb014c07286f105fe029408e435f8ade15b217fc0e5023a014c07286f1006a09e442342f380d610ea13cc56f149e20142d683950bbe139419587a081cb014c01a80e501be083c252820f04f20b2e107894304f6103448e86d50ade17741418a4484f3164c13d86c70daa0dcc1da81d9102209da107c0a510dd03960298035041e032407284a502fb02b44a1840d074a0d9413d88410da903960be803501ca1c24385420f841e1294107803500a609e448e8857006a250c353840d12ca057449c819482bb103423682830532057441f8877147e152c2f085970b3224ec0a480f684f311b42c9819505321c8416d827b0daa15bc1b982f2841f014c107817d9056028c1d740398b2600e40be819483bf00e40be81de841f00d443780e590961232029c053041e1b9c04281cb0d960fd4072420f841e095e13d88750d89083e029820f06f602aa107c0d10486039c02980df010a00d445381790b26263c0ef828305320a5c02d81bd00ba1a4c0fa85bb080e248c1da8365132507d62ab87830481014e02981f5015a03242a0873a83eb014c0fa81cb0d96) (ReplayFast.packedGroup 6 0x24644528439086e0e1418d815b0222289c4d8888707be15c42db43b9806a1c641a0828f05221ce436586970e621cd41f4815b07710fa639c86cb07ea1a5c3988735087a0d341f0c5f306b7027c466835b07090ee62f983f5013e17ac466835b86d62b6a1a0c0350e721b2c1fa87190e621cd40b583c70e7610341b389190872218c1c2800d02b605340ef416b8e661ce445986ca823b039c0b5811c8647054c3ab416b81ce05aa17ec013002a07ca171c9d70e9505ae0b58289006a0344171839d07a20b7c0d4895685c7250c1e3815d84f605720b5c0350a4d039e0b5873d104a05ac46a80e682d7039c1e683c1006a05ac38c86e70e760bf439984b30e86034439a840d021e1a5c2ca895d031a168423584650ab20b8a17ec0e702d6082e2b785730e0105ae07383c1006a05ac105820f8dca1bcc37d840d041d082e2cf820b07820a2411a888d081a22042aa85950b2e166441082570efa29443d983a30a96095417ac1990382059449d420b878221ea0b5c0e7014a0dec105842b02d62b8a105c03501ce0f04103856f041610342b985ad0f06135c44084a91125082e2b9870c840f15bc2b986fe81cf039c45440f58ffa082a073c87501ce03d401a8719051e0a4439c86970e6a043c068829905be0f1c39d840d1372092407b83670952063446984d501420e043fe8ad881ef10e4470843681cf03d401a82890e461c7c38d869505160a3406880f705be0f1c392840d06ce039c4528207137103de14480f70e45083e2ca888081eb00d407a87350e621c6439c892105320b7c1e3873b114a0b4c32386490cf6083a14cc7310e6a1a5c478873881eb00d407a846d05320b7c1e382f50e461a6c3a587690f0a103444082550b2e166440a87b30a6e06640b281c085eb0f1c16542f38ef60b4a165c2df08da00d406881d30e4a1db434e874d036b20540cc81b4853321bc254803501ee034411a881513aa066414987470eb206d60c688d3036a0244050821b043a0aa42f487ef00ee2a7c20882978b2e14da149c18d0576234c37c8467012202841f883e70aa60acc4bd8a7681ef1a5438d871f0d6e1c7207ac03501a203d416f83c701ee06a40808788835304040e940f781ee1e4207ac03501a20f441ce82930fbe06a407a878883531f7c01a829307a20e7406880f50d421d443ba87290ec1000655a89f10c0617cc0d486110002030a149c6950e361c7c391871d0fbe1ca213cc2c11232097e192846a84b7042c090425980d2186a12bc19d093a240c35181ed1251019e03382f2841f103441f88630a96165c2cc824d0c8606644ca850684170aec23586f908ce0c941f3855308a607b432885b9040218940d1420785a6221c323864b02ca18543cc41df849a093c05e87ee83a70e7441088a5107e0cd416985970b321f4432383f10c85070644088630a96165c4ea833911bd06de1618466836b12a415581c1038e054c0b281990be617f4016800513c506a64eb85e9112e0dac127807d070905e62338553110105c615d8704828b157c2d984788277103437286f1051222042ab824d114a04e623a854a820310344b2883f147e218c2aa87d7074a24c439140f781a203dc1e387250de603e624e828901e903de38e86eb05121f7c07ac19d0fae1a8c3db81ed08f608e443180130672141415784110186183c30988970bea086c4d240738bf600b201ac03500db1d1401cc71704f606f43704035806a00e401fc6d904f61cf201ec68b074900e645480358072099401e803f02761d0c252873f0b2a00e41328035136e1cec206806d01ee031c3998a1700e500fe01e8039007e23ec132887b01ea02b409c40f584ca1aaa01fc03d094a00d407a85610ad2280c01e803f0072099407c8031006e06a4056883700b60a6440940f9807a00fc43d8207015a10344dc83ae81eb00f401f803904ca00d408080f5018e03e40188a1e81f303d406380a504ca03fc0b88a1e81eb029413280f901ea1cda080c9d3015a09f4080403f936e00e201ec03904ca00fc01e813b91f6082a01ec03904ca00d439f803d0e76103407b8733028a00dc13280fd10260a0c09d8877142e1d020a2c0ad018e0e9450b855500e725c43a0406d84ca103407b8733006e03f40b8816b04b60a0c3f1403d8e7e09942c980c9006a09840cb803d059a0bd201fc06d00e600fa09cc40d074a15544554073921a00e2036c039007e23ec0d8859104ca05e42068144807f01b42b78561007209940dc8035007e01cc0da803704ad01ce06481de807f01b42b08039006a06dc0bc840d05ba15bc2b0826500e600dc09c80ad018e26e41d28555156e1fec3c48971007e1e2a09cc561068203f2039c40d0ade099409c80730f1104e62b082650ade074c056825f05320a5c02d8031142501b609c8a0b00d904e60368569006a280c2c98039041e00dc132803504b21e2450480ad027109661078279081a00e401b8265040e210c056825913720e942aa89710f1612ec11481d0841f164c01c8265006a083c3c4879100e71d8415d8a090fee02b4421808500e5083e01c8279081a074c056820f040d09e62c98178841f00c4421805b04130a5c51542078072099401a89e501f9074e4dc83a9059e1d7209cc84301fa08243f2406d806a00e40e98139040e01b201fc4bb007d01b609e803704ca06e44a1827b00da))))) (q (q (q (ReplayFast.packedGroup 6 0x80407b89490c52068a09cc8850d2e1cc439a80d102720fd404f81070f8e1ffc007804a827308d434b87310e6a167407a804b01220dac08380c30f8e117c2af8597050218e44a440f3855603cc21e40598512103402c8a2e823b104435d411b855610f40fe811c81e707e408e4001841e0a242ce803514a2000441083f700b30a2411182fd081a05e407987b3114a152c0b282cf0402046c0e04001841e283c0568001006a01642b08565076a20440a3827280b315cc02c410182ca0aac035843c80b30e741078a0f015a0a2411182fd046a000401f81b901a2016416f870303061c44247845101ea012c048836b0176264c080855f02ca066c0f840f58142284202cc2890446283c0b887030e0a030c07a819100b103ce144840d03a622942a5886308ea0932000c59d000203cc39c827b00ea1b52079c0010b3a03cc118873b04a604e2118c59d078e1ccc459813980ea1b2a061c09113e5012e3e085ef0bd2184c061804b008a27c454f8597129103ce07983d105be083c1448235111a0004410822304621f1c0c8813884630a24111882105be08d444680a1027304e40bc81d30f66059443941398b3a01d44a140f3878e0e741078001007e09ec07981910272283c0dc80d1046608c4048836b11b508ce11f898e84630a24111805881e70a241118a0f04f60f1c1ce82350482028404880f30271088e19c83370a9504e62ce80750d9d03ce0dc80d1094e0164078c2ad0566119a02cc28905fa016402580450822054c4f88881146e0aac2cb82230c62252202cc5e701850006385820f007e06e406887010e061a4c383828914a2065c079839d078e03c438280590ac615840b884a701ea06240c880010e2204e425b87130696224410f82d48273073c2428019063900061ce8a0f015a2944144823508da11440cf82db000226fc1c3855f0122165c4a540598e0a1c041448a5101e6065c13d86c704aa095c388830f062a0ddc55d85ad0b520eac27980590a62120a079c3d10e1a0b7c20688a50272074a078c70104f61b1c10787070e0603bc078825b01e629440cb8a0f051200fc0dc80d1073a0f1c3828171094e03d40c4819104ae15842b282990e2208c4389834b05aa219c17842318a2212dc0e6823104650a66056846d05b6244a12bc19704aa1c442c788ef14ca12dc2858ace84ab23a424840f5894e03d2107c0350e32167413d86c900ea1bfa01fc03f00a503e62068a7880bf116c1af403f81f200fc02f81b383661b2a02fc05f01f2082a01fc0f900be00fc47c856f14060dd42b785a90b5a1f842ef41b78eaa16541fe41b586ea03940ed85ad09e22a22072c27101ca09da0c7c45906bd05e620682891102155c2aa85970b3209343d983a30a9610ec100847502d7236428383610d060d2430540f9806a05ac0bc820f01a2167c14480f904fa1d54352877d0f2a103444088850aaa165c2cc80bf04aa29441d182f509d505e602f81790ec61b8a0bcc05f0ece00fc02f816b031e293c3b182b50e1a1e0c254840d02f1063e01a820681f30a2412b80f882d7017c1ea803f00be212c3b3415d93fa289c2dc411b8a9616ec2808995144d041e0488904820308d42af8a51033e289a072c1410219017e01f803501ca1cd439886970e321b9c39c815d02020a44147816b08160fd404f835b070a18642f9836b02b6041c21e805f023505ae01a871902020a3c148873907ea1a5c39887350872056c1f041018e72043c01a87190d2e1cc439a81b5080e103439d818f0e7e04040b541b587ea16ec4318439086e15542cb8599049a056c0a683830332294a0aec0e50e7200d437387190d2e1cc439a803f01a20574148828f095206d407b840b0b6a06da149c19d0cf906de11a818d11a60244050837f0706157c1608a76836b12a434b87310e6a0fc41f381a9831a234c04880a1070229dc233415d8e7200d438c869701a212a40ae8407081a1cec0c7873f02020a4c399415d89521ce434b87310e6a16ec43185530b2e0934127813b0332057405e80bf0f82252407b415d90c6093c05689030e7e1cec0c18298823b01ac02885250c5e088a072c27b01ca1b1408e803f0daa0a2401a80d11242283c36d80ad02ba0b7c0c181a90dad066e2cb85b11235063e2288493033a1a8c05683b3059a11ea09dc18f036d040616b892f015a0fa2072c11d051200d417681010dda1ba434886f10de6103409d81d31102165c2cc881501ca152c10083f112920d841918a3682030bb408e803501a206d414482fd10421da43c2840d0f6628fc41f810104aa066a0dac11d05da034416581b48773080412642cb851200d406882df059606a407c879085db21d408e839d051200fc06880f907720bb42c782d707d202b4497881b080e15ac431854b126609321f4c58f03e6093c0cb855710c616e420384f50fa5060e497818310350ee608e886f01a206d625481b505120bf414941b585120bf43a387590369047601a811d0d910d062ee86fe823b00d4073c1bd0dfd00fe073803f023a039c1a086cb04fe082c3a14341806a04741e083cd01ce09ec36486c50d1e1b4436686d70d9e0a24206849f04aa1ecc51f883f0337218c2a585970b320bd4126411d823a1cf4073819a823b039c08e86e7006a1ce436583f50e321a5c398873506820a4414783b90e660f1c39d840d06ce) (ReplayFast.packedGroup 6 0x11841c5413780021cf435881370e8503ae025813901d5051e0ff8478823b13c44b0410187ea2332075c04b0e72047407581470e821cf41fa86cb0312167434b873100021ac40c88701050213b408086330e3217b40588884828f0004358873d01360e2c045800f031a05240ac81470d9505261c5843d01ba01944cc82e706a600bc2ff865e828f003c2ce86970e62043c00140eb80961cf439c80010d620474075851f0bbe16742d584d704761cf41fa83f100021ac404d896b0e621cd4250828114fe18d422f837d14f617c2075c09b12d61a5c3988735070a22f41b285550e7616ec2dc84db080e104428084f90e7e05ac21e816113ea03ac39980d9015a216a08ec04b0e720004358811d0e7904f6140863305861a1208ec09b0d2e1cc44a082410f8e155c2ae823710c620fc450841108620e6c06b800912fd046e52e80da8203181411787da803b007406e40f389d2076c0f740eb800e026c1c2838b0aaa0da42dc850113fa063415b87dc81470b041c5407787e20d1c21e404b80960ebc0258001155e09f404d879d0eaa1a943be8163116a0374051823b000e01dc144824d03d6219c09e407782c6026c06e827d0eaa1a943be80a312d622d403b828d01d60fc40c681a880ef09f404d896b02c603743be86a50eaa07ac0df807707e206a203bc09b12d6058c496811d0aaa01da051c09b12d6058c06e88b50f8e250412083f10aae03cc0d98023003a1a144ad810080fb157411b822d0bd217ec0174077823616e2025c04b0f0e000435e809b0e9e1dc42ce827b0db21c3c03b807d031208ec0c8818d0dea028c13487270512294450781970246057c43582010b72152c2aa8597134d048e06e8a250555028e0c686f50322062404d874f0ee21814369805d045621543ed84d709e213b418b879b07ae042c250812314fe05241be8321028e037203ec6d901361a7c3a787710f8e090439385570aba18144c988a100ba0b0c342866712b6100c1ec85ba80ef000435e809b0d3e1d3c0458941125a22f41c5855506d2003c03b8727141e02d44c5888080ef1c3c13d86d90d3e1d3c3b880010d7a181402e85ed0cde256c2dd8987082d012e000820703e209ec03e804b0d521b5436881630736117403b80a307e206a4144823514a20aac43380f5027b07e443540a38daa1174056809b02c60e6c368811d128224b421e8439117a0e2c00383650aaa0194173840712861b3c3ee885b154e04f2025c07d0002081c0f8859d009610a40e9828914a2283c11180a302c60e6c04d82ab10ce1f1c0fc800710d5074e1f383f1014606a60b18997013611741cd80f301ea09040d4828d130222840a3845f14ba16d42af41a98136090407a8163132e11741cd8867028e155454e8980828f08b4450802f08be17ec2af85970c8503ce2ae8237045a228416185e90bf6183c017804513062972051c59d0002016603a86ac809701f4000820703e2074c05182430512294450780f302c61ae40838059009503ce08e89d901e5012e11a89d901ea012a051c14701461c2a0a3c11d0002028c3568163073611744a080eb925a001c4c0407d84f6000410381f1037209ac03e86a90daa1b4436381630736026c03b8023003a03ac1f889390cc212a446981e10482051c2ab8685038204062dc84c50ca103ae0b1811d0116040203ec001040e03ac03e8147051229445078223040e06a435c8a1b11a6086c04b88888353081c0f883f107ce12a40d4414783e21abc391871f02c60e6c04d8023003a06340fa82408203250456d879680fb04744ec8207028e0a245288a0f0202234c03e87ef012e028435c41478d5e203439140eb848603ac0a341f58d0a1e5c4ad841110c503ae0008207037209ac0fa8939031a12a40e0822301d6166420585ba83eb1c1c0fa420785620ab43a588a10d6503ae000859d040e0634254820f04f610140758669051a10442f885970b75083e190825e81d712a40c681f101d606ca103c4a9031a00040f8859d07e20f9c39481b309ae03ac189828d0822054c28f82970b7507d600081f103721ab438587030f06026c1f883e703ea09042548a81122e06cc57487c10d0a195c4ad84c50b71051e00081d303e22764171814683e3004c34d845d0d19074e2cc840b0f9616ea0a3c001028e063425481d3040e119c2358559063e0e0c0f8420785820c6c0f8c6b902c610f20e9c4a9031a047400081b904d616740d9893901d7181402e80eb0b2e13142dc81c185060a944f540eb8bca1fc433b8215051627bc07584e2836712a40c681e108d611940068a771502024435c41478d5a1c2c4a0818b08ba24b408e8980800300040a38afe804f009c3f7419b8ec61c5a0a3c0010e8a09ec37087170147167403a403589fa28d2000c053006a00040a380a283070a0c3bf40a38a86028c0d941798ade20220a3c0350416000207dc4e903b621540f7822b008100d6000803507a900fe1648a28806b051c01f8001006a09ec396884b01f5051e01f8001006a0f0407dc0fb081a0a2411a888d1042294411181790f6628fc2a58165055211d410081c1110e12b451940fb8ade1cbc386403f806a081c000c33f00021ce42ce80fa80030004107803f02730a0c2ee870081ef140c265403f8d2e1cc439a803f0372034440a88850272103412988a5107e02fc2a584750b2e)) (q (ReplayFast.packedGroup 6 0x8563a6869d0fe1071e37086d90dba1b6c19886d6836725ec2ca877c8353096c23341a78bb216a20c3c1a7030d05a610081b2815709ec2ba81a9003a02ac04d895f042a03441bd82070136167421685750bb205a436387070b56086c57089090216071c1418adc838f0f5c068837b040e026c2dd8a57114224b44c989a70586100c2298a4d0ccd01ce039827b10de1b520b4c5d9124901ce0f480ab02d20964131827b051a0a2c1ab81c70d8a01cc363428d8bb21f3c15d84a703c608fc53f42638bb209ec131828b038e2494363428b8bb224943824263831a09863e781e284b30074118c27b042b1b740f5c1bd0e2507a6055801d02d21afc2ec89250d59072656e8952838f176441941698aea16bc00081a90d7104de126824f033e21aa08fc4d104ed00ee01d811f10b104ce22a847680970314025412f86da0e92039c4bb1045009e27e849708ed0086010802680cb1dac2d6401d802e09ec00e809b00e500762ba8017035209ec05580d106f60a0c144828d0516026c103895f003a0a9415380d7073602b41a0842d0b3a04ac2ee87070e22086c24a8064825716440d8826280cb13f44b8852d00ca198a00ec0170136257c068837b040e0a24135812b0e3e0074372412b81a20a0c1388273030207a2073c2ad05662002039c01712be263c00b8575045a088c0d4842d0156167410a40618b0227fc465405787860b6a00bc575002d00f62f082f6802f128409b81a9002e00f4039842d00c2087c10c8a5110ea06f40cb81c100ae04cc05f85bb0a961c342a984f509fa148c388848702e2118a02bc22305fa015a030c0ab007a06a4216827b002e04dc111859d055604ac03080470a0205a42dc852b0a5a187431085970b320c7c30486570806275a030c03d035210b413d80ab00e604bc00b812b04460bf4073825900c2135c29685ad09ea158c2b08a51032e21d40de87110676122424382cd0e0a05c417541378942005c0d4803d04f601cc52881c1085a04dc10f8219032e1b1434786d100ae04cc05f85bb0a961b5c2a984f509fa148c36d8463090e0aec3674137802e06a4055803d04f601cc3628a51032e1b34368842d055604ac4b38137085a04bc36d812b0d1e1b44073825900c2135c29684f50b5a158c2b0848906760b3416b86cf05760baa02bc0510c16189c33a8057034504de023850102d216e4295861d0b322712073c12b04b214ba00bc01704f6039c364407384f600f409b84af05fa01ca095c12b12fa155c127413784f6005c01e8695095e01ca03ac2c109be07aa02bc4fd0462136a00bc1a9015600f402c827b00ea12841118137043e086400b86870426099438886930e0616440d8826100ae02b406480310e1a07244dc84150312104c3cf40178446167421684fd038e005a09bc1a90156016413d8075007a1284155859d085a088c0978137037a099438887030b2206c41308057015a032402e870d06ce26e420a89670826269c0b4823f12f21872097c22309fa136c296852b038e152c2cb8599063e01a409785f6826f1b1c28e86da80eb128403a4059815609ec02c40358d5a06f4354401789fa114426d80350a96165c2cc8137047e11944a684df002d09be1b3826e82ff02840bf41e3894e078a12bc58504ad08f625c823c85030ca42d5426f8a9e27320aec22302b901f6008807c83bf161c0ef426d85fa21ca10dc595043505ae19c816a84bf15bc1bc4017802e279a12cc33304b103ee18880fa806b15f401a425b856629da12bc493052509562bf88a4847b0f1c17d422f818a239a0e9c17703a507d600b888683cf160c46441c58b1a15b20e0c0c5110906fe2c68802834b163441c40f18b120a82063c591064d01d613d80ab007a16740e280c700e601d43624073831a03c403940c7807a09ec0e286e30e0601ce10e82ab044606a4216818d11d6219c063824101ea02440fa897d0aa616642338979057601ca063c5570ab608dc4be813b03e901662ce80590d5100f614182890682031c13d80ab09420a0c0d4842d054a06943438283034a09940df859d045e1c444b3836708a200f44b8855f047a269a0d2c5dd0d5904361158898818f09ec14180ab018e177437140c7850612840e28273054a0954086805d054a0a0c4758a4700ca065c29784d70b5a158413180c714590436152899b051a0a2c4ad86030c4a0a944cd828d05160a2414181a9085a06345238197021a079c0d284d70b5a15840e0826301be1c220d2c9590349079e0cb899b0e0625e418181e709ae16b42b08263015a032438684131371079e0f388c0821b09cc36686c712f2251c1eb8a8909e216b42b08263018e043212ac26b03d2065c52341c580220054348821d095e071210ac21b0b76261c10a4233912e093a118c54b006a155c2cc824f0742105a01ec4fd0506154c2da8479109a00f2117c6ad0e921c32116c15f1279086e2cb8599026d08562dc85bb0a02198a0fac1690bda187a09bc555026d00764d582a712b6007434289b480c3004403041b3829e06ca08fc26d023d07c622f838883df0ab4159846283d729f41c441d3879e243a0e3c2af056611da0dfc591117d06ce0af8602835316bc1bd804a8293003c1c5401d8132007209cc0290966071a09bc67111ad03ae0fc87bc8097012c00086b10e7a1ce407581370e86026c1f9859504de) (q (ReplayFast.packedGroup 6 0xd1e413876e81e303c43b7433186621dba063c0c70edd08f611e876e86770cec3b74341925e1dba19ec51d0edd0ca6243876e864f193c3b74323903a1dba18fca670edd0c7652f876e862723d43b7431192021dba187c8650edd0c0e40d876e835f06bc3b741ab83561dba16bc2d70edd0bfe28b876e85f714543b742f588b21dba0d8c1b10edd0bce2c4876e85db163c3b742eb896e1dba171c4b90edd0b7623684be85b716443b742b7896a1dba158c46d0a310aa6244876e8543120c3b7429589021dba149c4850edd09a623f876e84bb143c3b7423388ae1dba10bc46d05b9083623684bc8237058408d400f909e003c2314205812e284205ac0b512c507de0048072829b12a43e781e081f3135c29e40e98be607dc3f84099869629d407c840d07f210ec074814d13fa026429641f7804a25b20f7c4350a5907ae4fe80990a5501f62b0807c83d30dcc1e0839483b717fc341414b816a052c06b41a78ade069a0e4c09b128216840f041c78b3a150a038c59d00e2150a0ddc0c506ee0ec420d8425000106a62b088e4834b0694417856f00ca1c5a08ec11d0e0106961e4842d06ea20144ce85d5094215bc1c882b514e2063437e87170b5a135c23184510a3a1e920c9c1bb0345060e0498ac8823b13a408e4089817215ec254818d11a6022404b8251033a17a432382d3074e156423282ff08cd01f63ad807d0b9a05a60a1827282af012c3a2414f8c8a197209fc2710566172a099c13f0b5e04ca09fc1e90d7104ce3568763155d006e2c6801a825313dc09941238b122ae2086c4a115dd03ae187831509e5034e1de8a2881570d9c4dc83a3017a0bca054c3a5074602fc0fa40998b6e152c0fd8a2680af1c2c08781630ade16742ba87070e0616b40bd83d706ea042c55d840708720be420286690be2165c41485ba808f0aec25388b10122028409286f8807712dc47a4039854e059a004c0ab001200e2012c1910bd9002601d80090b1a0a6c1398047004a015c4aa4025808e058c004829b0076034401288531151015e2ea82590b99011e004829b0b1a011c0ca4025853609cc09f8024808f026c46e400981560024023805702ae053c0af816305521b3434786d10d9202a404d8a5b102e08d40cf8099038d015e023805701a609ec00482ab043208b409186c881a7011c48e803b021a09ec36e4057808e002402b82ab045a086413d80a98d9a1b4436481c1046a03d443540578076175402380090b5209ec36486dd00ae0702023c0a902c6011c45440999386064a023c0a9001200ec0a7815f02c60aa42ea82b10b56159426b818301d6011c094809b05fa263c0c940478552058c0af814f00121bfc2bd82fd0942266c0f7852b008e026406981f3046605a2075c9bb01d5064e250804681d71c4c3b9856503261c3a054c0d104d200240758637037a02a2094c5d5030604a456089528247267c004837b01a20a8404d81c107361f1c10380b50162001c3e640a980121bfc371809b015103ae4cf80090556048c39587530ef203aa091c03b021a0692075c1c10736205c09180b510ce03aa0d2c03b0e261dcc2b281930dfe069410286e2834b0a8404d81b9133e002415580d701ba02d443387bd03f2205a0c9c5d30b56060c0bd403b8076129202bc0ad01721b5c1988056824b0fc41f383810351011e297857b15ce29fc4cc81248077034413e877d0eaa00ec423826b008e1e74091859f0b4a0692023c0d1007609ac423827d0a86026c0c9829b10ae18140d282730bb602b409f841f008e22543b241938076211c13e87550efa167c091c23501360314091818b0f8d048e0048989139500ee13e854300761e740b1885d01360024068859f04d202a640b87c7032e0624091403b8a8621742a1809b06f6167c3bf829f053a03443e38189015200ea0c1c41d1575015e20f80568077016c2ed822b0075049646082c306a2093444b865a80df0494037812082fb0a74138820d0ba105ee4dd890909ca1c4a03ec05b0eb62a8202bc5650ac20eec02b83b4808f0f0c239401b85360972004c0ab00120a0c2ee871680130a9c04d801b0736035c05680b9004a026c06287f7001203441bd820704f60a941b3817d052602ac0c182830e3e1b2437f810d0e561eb40bd85d50e4e0a540238203042e01f44e1852a82f716ac56084f1039104362e98924804b19cc0c081be80370a9c0bd80ab0306026c15b82a504f6267c012839b12d60a0c06b80ad0b16006c0ca86c880370a0c16d858b055a0a0c06b80ad03d609c41398109003607dc0ff82e303b6065452389530dca13c402d819302190b8e0ca86fe80370a0c4cb828d0c1a245c00d82e2804b0adc4cf827b054a0a0c055818310a6162c04d8285050e0a843e3839b12d6063400382db004a0a1c142828305c5009601286dc85c707ac012c0250fba0d3c25082ca85b7162c28f85d30b9a172c212850d121216aa15bc2830306214c2ee870e804b28dc01282b685ab0d3c21e42cb8a5a10ec27a83ec852b0a9c3068295069e21c431e843d09b22522164c89d0b590ade41e84188567134c1068518856317542d442af86d20e12156c42506790a863b8829982c6265a051c3f101450a5e19b828a85270e743fc417d826a05f2146c12d135908563b6821485170cd4518876c84c715e4518425987c61fca10dc4f51089) (ReplayFast.packedGroup 6 0xbf404b833685fb103405c857b0042091412882a1051e0a444b2811b00a2189c0d142458aba09141d24145828a094215ec40d0ab20af41d14145873e0512150c2a106ce0084206857b137209541228249057a123c0a242bd8aa611c44fb42a180420a24150856f0e710a862d781eb87a216a2022c037079a03fa010c40d073a15ec17e86a70f6220fc2a58863017e02f42aa85990b2e13d412683a3032e08041668475054205ac2458437008a014405483b30c4e0c84178802103450116206857b107e166417e839d0d4e152c2cb87b1017e218c12682010aaa0e8c23a816b086e10ec0cb84f5059a0a8424580bd105a011452e815b05e20c8418381eb0cd2101415e85ec87ab01a421b4045808a10341ce86a7107e152c03385550b32165c1d1816b05a610dc3238649060219ec192852f0a0d019e2068066831706bc1ca40978316025c3e343d382e60b1418d43d180020d521e7c4a70576118c572846b13da1564005808f07061f041f783ff056d0f2e235814f0a5d0f2624d8a1c878b151c2a2432f89ba168c2a9832e878706942d4416982d21742037c10b00dd0ef60008804874f0bcc1d341c5856a07120aac00106aa05ca024c04902a9077602481dc80c70124031409980920262074c04901d10eee02489748073012401c4125809204921dac0490f8904b6024812c8043012401043b38092289a12dc04904b5077e02481de82cf01240b3426f809209ba1d7c04913850dc6024862c86c701241b843398092252219bc0490fdd0cd602489e8816f012405b4333809226c2186c0490fe10c26024830c860f01242f843018092190a15bc0490cad09b6024860a848f012430140518092014210ac0490c0107ae0248650839701242f941bb809221aa069c04904d9032e02487dc8183072c18d40a7821e029a02bc55b048e11ea027c29305ed013635680090e01012e168812880931cd4024827d0ef90126025804901961d62024c73501a60dec00480730e6a015c37680d300121ad41848049009e0134180830703d608543c083c705da0b5c0dd833906661c1c06089bb0ef2000415b41eb866e0cd4131413793a207aa055c587015504b62c281368153161c0544039825a00e2023c0cb008d0d7606586b68103005404043598b061382013c57d004d0d5e21683d286ab10b42ef4351885a0d8a1a3c42d084d014e225805286631124029431f888e014a18ec44300a50c6e226805282ef05dc029416d82da014a0b7c16f00a50c4e1de805285d70f1402942e98786014a162c3cf00a50a6621f8052852f0d74029429386b2014a145c35700a508a62108052844f110402942238846014a105c41d00a5074e20f805283970d5402941b38bae014a0b9c17300a505d60ba8052835f0f2c02941a78bb2014a0d2c5d500a5055e1e4805281a71da439a856f00ae1bb419c833301821de4063c5a90003174c2ec800081830874558405780ae014c06280cb0eb2031c06083cd078e055a063c0cb0eb2031402b80530e6a0a6435a80370096000419c8333018e034c3bc84a10a52135c17183370a7a1da440382d70515034e18f85d3068e1d6a063c3390666084c5588779063e0a7c11440578096032c3ac82e3066e0cd406280d30e6a015c4bd871f0aaa0e8c3b682d7018d04ce17682d70525034e0658759034a1da419b833501a6098c3b640d381961d640d287690e6a002435a87810baa107c42981d30eb5032e06584ad13a2135c06981cb0ed1034e19a8333044d032e069805301961bb416f804b0ef20bac099878104ba175c3e1833105b20a840d7831d00b504ce06586ed0ef2034c0298337066a03140d9873500ae1c7c4bd82230aaa0a0c1d1876d0e921ad400481a70ed1034e21680d30b5e0002069c4a701a60ad419a833305d1034e099876906720ccc25380d30ef214a426b81cb89ba14f43be40d3866e012c06586ed05d61e04099876905be0cd4062873505321ad4069876d05b20e8c18983650ac6072a099c3350666129c11340cb866a0ccc259819b0d6a0ba406582bb0ed1032e06282b50416014c06581328417031419b833501a61db41d1836504161df42b781cb866e0ccc21b8997022e072c1cc420b866a0cdc06280d30eda0e8c2ac8333086e06342d0846481a70cdc19983c101a61df421b83fb0726072e05286d081a70f042b78a28819715bc19b83350796034c3b680cb0721066e25989da82af0a5c3b4404b88a2012a099c77d04fa1cd2025c0c5091e012a060c6b505321cd202bc2890445012e19a833908ed000600081210e86082c0ab400180022144000804b0ece1292000c12101820004004805703361e3a02bc04b0ade15cc02980010096002402b851f0bbe2012000c0c5000204cc361412184fa072c2ce84a480df01bc34c8120827f0a6c2c6813e829f0c6c162814f06a10eae0cb8292874f09742e443a184320a14155415581ba03640aa886a87130bd416d856c838b021440f41858ce606140e242b7856e09742e5853f0eb50dfe0cb82a8832b0a6c0ca41dd8186028412d4063833a08d40628251124204c444584d503f6018c3f6418783ba061a1bcc1d9037a03921b0c37305da15b2069c56f01a50d6e009897e86a710444be84388693024c4e342b388da0aca01dc03b0edd04fe236813e8247048c3b7412b82561dba0c7c18f0edd)))) (q (q (ReplayFast.packedGroup 6 0x69c380871309e60a2411683190f6201840f98413082a08040ae40518a86019c38b856f01fe1c4c25680e30e1a034400d86ff0af61c0c34985a90b5a069426b834b0e021ecc438890b0a5226cc10c81cb048e01442fe8681025e04ac15a82bf0732225c015836505de142426486648257118c4f684510a11019e07f8713095a0b7c07182d90e1a006c37f8067035e23143808289025604be052891c825715bc00d86ff106a0e4c0bc83950b5a0ad4195856909ae118c56781ed099a0dfa07fc0e30e1a0b7c00d86ff0a3e150c2b781eb0e2e019c0d781a702ee0512071c2df0a860f042b78a29036e00fa002c0050016070a06fc2390931008e29580230a51013e11c853a806712cc4d1402786ce0b1402a8033009e1f5407f402380d60dc200dc0270e0212a409589b3148e065c415838f00461ab448e884302aa1c2c03987170b1a006c0df8673025e02b406480df01c61c344dc8407108a05f4269805b019a2b3a0aac4a90a7a135c525852f056a0b9c549870482571c4c09580230e020dec13d80730d8e1c5c3898543025e00040a2412b82561c2a011c70100121c2c011871302570ef42a140238e02002438580270372034413584a9031a26cc258882b071e291c4e4856f0046065c00d853d02d6135c1e54027804e150a067c1970cfa06c2013c0270d5a1c040678705094e013438586e30ade14f440284d700021c4c095871706aa21a40aa845109fa230c23182e10a51055616d81b1032613cc195814f05ea0cea0a7c313145104ae1e18163146e0d2c203821b0a51033e013804d0e161c040e387150ade247429e884302561c5c14d812f0ce624fc56781810946033c0df412b838e1c54013804d0e161c04356891d100a000438986e30ade14f425082df09ae04ac11685af06aa21a40aa845109fa118c007814f0a5105562b782db03620b8c0c583888257135c4218283054a2b7449f82710a562b3c0c084a3019e04ac0df84fd0e2d01be385856f00de14f440284d700021c4c250852b0a02080c38b82ab02c60f0a037c70b0ade08640638712808b0acc1384027804e1c143718265008a19cc0c0801a808b1c0448e854301a21c5c03980a5100a055402240278dc606ac13280d10e02150c48e806f08a2079c167819700361c5c0398027100a059e000871280df099406882db03622adc00d88fd0e2e01cc04b80a50a7a064c037816682d7147c0b541eb8ee61c4a04cc2e301310086160802082ef0dd412f40fd84160cc2027c05b0bc205dc02780fd059a2aaa0dbc32b0b5906ae4db8a06834308940d041a38ada17441ba8346832708cc26683610675062e2b5829482df05dc0b7805a82cf0b2418b414582f616aa097c29b15b9046e004837b00e503860bb80538526014a04cc2f5035604ca04bc56f00e501a60ab828b063500d600b86a90172283c3654021911e0ada00bc4a501a2005c36586dd00022014039401780421b1400f80170daa06bc2b786c70a7a06d426b839109420ad445c833c802f034400b4021803e234c04280d10d96129448e80730ade06d40c54017802e1b2a00fc067003e09fc0108289130900a61b780bd0749007e033802105121d0a006c243046a15ec4ea8021051e0a44206812f155a09fc00f80290d7202e408d8099045e0ea4028800d08ea189c0dc81a2805304bc033840d0052025c034401f80420a24358801f0af610340978aad09ea00841ce80b9013208bc1d283a905be0b3c0cb8365059a0d5c070401f825e09fc2bd840d155a090c11a89d500ce06dc0108085006a02e420683a506de046c04c80d90666007c2f4412f848608d42bd89d500ce00841478291081a0e7436080b90c0e046c11783a507521e34028819706ca1554166862713ee13d404c847505be0d5c07080850f8e064c06c40e1872a20d42b082a88133103405c811b07521034122828f052207d415e846f08ea051204bc26312320b8421b40298c0e0fcc360400d8af61034010824512ca0e74353806705221e3437886b9012e12cc01480b901b2036c08d83a504a210d41b782f1001a0cda04bc021051e0a44144840d0af6193421c8275086e13140b38345017204bc18640698b2a00841478291081a15ec1b383f3048a0954070826304ea07d2033c0210512019c2d783d10e82249438040678af601a404b82a100420a3c14882890b5e147c04c8067069e14bc26b83550b5501a6010828900d215ec206839d0d4e0a842d7857b12ca129c0c880ab0e72056e2b781ea80d3025c1508021051e0a44144840d073a15ec353896500d227dc2a985550b32165c1d1815b04ea129c169864705fa0c020adc1f507660b9417c4069854215ec0108291051e01a4250815a82d70d542d4415b881a25941ce86a70b3a141c33d86790d061924304826d02d6129c13a82d314620e8c47f815b0ab20bf6192832108d105ae341826d0cf619240b5834d147509d61ea843880d300842bd840d12ca025c147829105120bf421c843700d209d40b342fd80420a24147857b081a13e42d98245098e157c1b382a1060a0bf413ac2750f8d0bf62ce888f075902662068965073a1a9c04c81f5015223fc50c84f913fa236417cc2f9086e0fe40b34099881a25941ce86a70132059c51b415b886e10ec0ad8404812f0084148840d073a15ec05c86a7048a0e9408d825106de) (q (ReplayFast.packedGroup 6 0xdb42af83dd06b102a6054843c819b102c51140a987b210ea03dc26d0eed01de1f3838280df0e0c1b583690769018610181468057298c015400b80161c02026c3af0087026c573402d8cde056411a857b0f5e00b451b83eb00c2106201dc409015500b60ac88ba80530f8c00dc143068d002e005882a801f03843ad400d892a13fa005c00d008600b426b803b003a00242508871001e078c573849112160aec1a5800b043a08644f682f10a5214240ed802a801f003c18c8043005a135c01d84a110e2006c37f800d0af61c0c34980290616114c026852b00de132427d804f01d10136006803b094200b426b802913da0b0c382804310e2006c37f804d0af61c0c349821d04321b8c11a80770bd20a9412780bd0176045c136807b025101de01d821d0dc608640148705005a003c195804309ae1284438800d009a006c37f857b0d26191c12387b30e1a0b44094823c805300b400783190086135c01d84a110e2003400d86ff0af61c0c3498077043208d407a8029048e0a1c071824f067202ec3e04077801e0c64021802d09ae00ec2508871001a006c37f857b0e061a4c295823500de01dc014824680ef0a141dc406f82a60a1c1554029860225ac1f3817e801f00ec28f802d01d60034021801b0dfe135c00e87170e061a4c56784c3099a133c00780290e1a01dc0cb806f0e0a0c9c1718a490dc501be25088710af6078c573890b0016037c10c807c8053128443887b30052242c15d8219123209b419c4029894200a448c846300de29fa014c367094221c416082c300520e8410c852f086602aa014c40f0151003e2618043005a135c01d84a110e2003400d86ff0af61c0c349849101fa213c2288189001e118c16080cd0e1a1ecc20781cb00520092066c01b0dfe00ec07e8043005a135c438857b0e061a4c1ce80cd08f60b44323864b112e09b4143824c819b065c4fd4077894203c416682d70e0a05c4562404380361bfc006802d0076007438b851f0af61c0c0d280eb00862b3c26684cf127e0a0c3ad823501ea205c0e0805d032e0f0c2b085c9080e074c3868a31017e0b3406982a8808700b4006803b003a1c5c0d284d7009a0a04196827b0d8e05cc1e981270e0a0214573402d801a00ec00e8717005a06942d5402d80361bfc11a804300760034026857b0e061a4c2d685610aca128407a802d0f66054c14380e30e1a01dc0e083e7078e02b405d8303076e0b3409483b4805b00ec006801d0e2e006c37f857b04f616b42b084a1021208d407a804305be1c0c349802d01fa091c13686170c9617a407f809106d60f9c19c81050252020c05e82d0805b00ec006801d0e2e006c37f85ad0ac21284084823501ea010c16f804d00121c0c34980cd045e205c14282150bf200b426a86e300fa045e00d86ff018602f415a823d0e19033601d800d003a1c5c00d86ff0b5a158425081090ac6010c0268197019a024406188d30f8e1b8c0c48461006e048c17181cd09ea2772084c05d043e05941a7875b0595033600680cd07ce0fc400d86ff046a16b407a803b0942158c021801d0e2e1c0c349811701d213d41d0821903dd03360cb801b0dfe08d4006827b0b5a03d42b285630b561b1c021803b003a1c5c0268703020e01cc19b81170dc60bec17f85c30b8a0b8c47e8abb04e604cc56781090e1a016c45e80850199045e00d86ff0e06065c19b81230dc503fe08385e902fe05243e340fd8f6a067c14281ec81c727c406ac287049d01f61178817026217a4123407382ca0b52021c705001a00ec256801d0e2e1a4c15d804315ce118c2ac83830b560694037c3f107ce0772021c03b09be136400682bb00361bfc00e87170e061a4c11a80f5018616ac0d287c1076a0ce44f0403b801a0134004837b00361bfc38186930e2601cc38b85d3046a010c3828171094e09ec07a80c30d8e038c1ae86e30bd217ec13382cd0f9e118c248844f0075010e389800d06f6002403987170ba6013402180e31239010e389800d06f6002403987170ba616ac00d86ff046a003407a827b0d8e1c4c1bd800900e61c5c2e9870302f60ab408585a90e1a01f43d9882904ee0174069818106210036385880502ce147c38588050ade006c37f84a10a7a135c06a84f3001a0cac382823504f61b1c2518a930e1a1ab446580b9008601bc1028289050e1c5c15381a501b621c406540d5923a03f4371821d0a7a134400d86ff04e20a0c15588d311d6055406a86ac81fb1c0c00d86ff0a7a09ec3638235099e135c250856f127e047c14181410382205c0cb80fd06be064c1b98451001e1c3423188cb017e0ad435680d3149e21c40d740fd850620142b7801b0ad2170415183d101fa29c40c4818681fb006c37f81af06261ab452d870c81c70f0c0b985ab0ac205ec10580fd0a661722021c70503721e0c00d86ff0f8e021411a87030d26034444f870b01121c341df837307260ad416387fd00861f9c181406184b60d8a028c119022e035a006c0510ade16a42d680010e2613cc195800d034a053c38b80610e19003619580510d5a006c37f8235040a135c25382df0e061a4c1a585290a5e13d40fe800d06e619fc04288d3016a019c4e7837080cf058c43881bb01ad0036356801b0dfe1c341ab800d14b606a41c88717050615ac0b481a280c3006c37f86ad017215ec3818693001a) (ReplayFast.packedGroup 6 0x8d4120815901ba001c1a480b1030602d401a80250bd217bc337802d0bf604ac1a7802e806b02d411a8205009a0ebc00780310376032c06c403182c2298c1cd402984f6006a013c2c5006e009a00dc12f0005005e04f896a801f031429581f903f6205a002c02904e5000e365827d0dbe02e400280030daa15bc2d483c30035001600286c900061b5436f856f02d616a40c283d0800b000c36a86df0ade270400186d50dbe15bc00b851f02d616a400d83c3000a1aa436f803105be003c24786cb01fa1b34347803500c600e40af80d7069e21c405486ef09be136415b4005802e000c36a856f001e123c0b5851f0b52006c1e1803105be03441cb83cd000a0ad416381790d8a1ff4544818901f500e6365800f0aee08d436b80d500061b3434786a900c602240b182050196036a01ac6df0062000c47186d4806316bc347800f091e1b2c36680fd046a000c36a856f08a21b3c56180310dae162c084803503d21aa201ac34b02c604b451b80a9050e01ea018c6cf001e000c36a856f1482111200bc6cb001e114424780030daa1b34042887d0dbe15bc063816b0b521b7400d83c3030a1b243e381890cc206442d684d708c60ad41c880170d5203b41e680ef041a06540e7401b8dba000c36a856f001e114424786e106aa0414461831302ae04a200bc1630742019a007c0030daa12942b7816b002e0e24007401780061b542b7816b031d003e00b86c88007000c2524009813626bc2d088cc80071b2c00186c902361b8414d816880070dec00486e103ee00c42ce86cd0d1e08d446980f50122000a004c01b0dae002400b800f0dba00c425486cd0d1e174c191812305061d6c02e823511a603d40c688170382024409289f1066d006e0048017001e1b7401886cd006a1b842e98323074e0a0c3ad840700ba26e405f823501ea077a00bc2f305da1b8401a86d6801f00c4469809b0d5212a40c6896d012208d407a80090d9a1a3c00d86d7002e1b8401c827904c21b3c055803b058a101c007403b80760ed201cc03111a602440c6823501ea12a42bd86cd0d1e012c09286cb043a01cc0718337148d006e018818d00121a3c029804b008e00e4367856b0aca0ddc16b80e503020aa4269801a80a700c4469809b0d52063400488f30072014c13086ce80a70bac47982350af60b5c18183b1015a0964414824e8073234c04d86a90122063411a80f5095215ec004868f008e049436782d7078e0c0c1d880ad080e08bc127843904ea066401c404b834a1b2c00e86e080631b14004817a801b0ad411e40098d9621f436f8009018e1b7400e86e1006201740b4829b0d9216b426b8491001900c6365887d0dbe002406386dd003a1b843ad8168801b0034427401b82e22a22004c6cb001221f436f8561012e1b8409f801b0eb609c413981030566016c0a180f08037006c36580090d5221f436f81450062015402e80570d921144247813f0dba1ed411a80f5012e1b842bb86cd0d1e01f4367800d0f8e1ff41c0817f048e035407186d7034a05bc17581d300a50036228848f0d961ed411a80f50aee1b34347823f03160b0423080e10abe0e141ed8197001a070406980bf017617a41da86470095034e2bb86cd0d1e072c46880d30c92012a006c2a5050e003446041978f6a11e440b84f7050e0c320cac197030223dc40b418b88a2123c53f838709be09ba03ec451091e1ed416f894d057608340c480c3039a065c03e413f90fa02e600086de80af1b2c00486a902ce006e43e86df0036000600081768037015c36486cb00121aa443e86df0dba0074370858d027e0a6c0ca81a50192006a02bc6c51242095c27a86cb093a21f436f86cd0d1e0a0c14482a5050a0a1c15386e103161b740d481a500ae02e40db85610595015e43e86df0d960a24370825709ea0a0c0d481a503161b7415380090d520f9c0da843911761b5c20386cf078e015a0dbc8e9001906d620489a0835320ec2e5418b8ba6172c2b0818a804f29b4013805a80af095c27a849d0aee015c1418289126a1b820d3c2410f7e292a043c0b3010e035a06ac0bf01a9023e1b5808f0709068e16180e080df25b423588b109be049403741a1823a16aa0cfc7c90ebd06761958390801706840054193878a002a0c5c80b0015061e1bc800a82fb1a24005417b867a002a032c065001505de492800a82e324ac00540f381e6002a0b5c1b5001505a62ee800a82cf1a1c0054165920e002a0aec9470015056e112800a82ab13a4005415383b2002a0a7c4f100150526273800a828f13bc00541458456002a02bc7d70d4602b4463805682670b0c1da411184220ac200cc0190735040e0eb800a818b08041018816800b08d4062888d033a001446940fb81f6002a075c71903561b9a03fc40b0b3215d41ef835301d625ac21c8617022201fc08141318b2e194a097c1bd001502e627b88d880c71aa405c86d6800b063400280628257092c21d412992d21b5a00dc27304e20acc436801b0ba1033622884fd0b02230c3da80cd05a2192c3248631077614a4295834f0441028605089e280b3016435841278ade220a08bc117034e16aa091c1b303a60e9a08fc5af02b5045e276800a820b002c2d6892b09ae13a418b8463056a220a07fc2310e8103c63ad85d081d72b7c13a8246801f003c2e640e188a20aec160826e81bf))) (q (ReplayFast.packedGroup 6 0xc01283b50c560eec2cb81d501ed002e001800900521b9c398807b0aea1c640758265115e1fdc39982c3006e009c0ad81ad001607440c482e3048200d43ec400d8032000c00480290d2e1cc403d84a9013e09fc0c6892701de1d0c39982c50f8e1c6410482410ab608dc09d846508ce17b43e084d7056a0eec32583ef12221cec16880c911860c0c1a082d7001a089c114803c8033000c00480290d2e1cc403d857500b2025413f80ef0a3e128401986e70072010c02681e114fe064422f82c1005e1c641048019036200fc1f7837d007608ec2f582e90abe1cec2cb8086807f1a5c3988107117a0abc1da873b09860364194403b80060024014807b0e621a5c02c827f01de00cc37384a10072010c04a81e1032200bc38c8019036201341718a7f0582117c2ba83ef06fa08ec028855f015a165c1da830f01661cea00cc00900f6000c01487310d2e016413f80ef0066128401c8043012a07840c8802f14fe013427e87d90032068c294852b05d224b403581f90e7602dc028403989be13641d7855d046e24b445083ef0265006600180330942025427e87d91186011c1668035075e29fc29481a3056a0d0c2f5801905ed00d62ab823709b607fc04040338942025457489af031a2a0426f84d912820fbc1da402d851a02bc09883b480130484004802900b61d0a004c009005a04840148743007215bc00185ad02a605a40b3814f04ee05040be838d02ca0154020402d824200b401487430ade055c2d6811d02f203b405380e4805b00a401987430ade1ccc001802d0b5a00fc39d88c502f500ce016869702f6000c2ba84a109ba165422884fd154a00ec4b8402d81fe045c19f4015805201c2006c5650b4d001e02586e4800b004c01a400380520cfc02e800300661c62001c00d000600143988697000e0122006c33f001a01ec2b785ad023a036c05c8272800f06e42508093000d0016006851f067e012400186b100be0e740bd80150e32025c05580050089005603d84a1073a085c0dc802d0a3e1cc434b859d002a018c39983cd006e03e4228884f08c6062415a82f7024e0d4403c80f312c1018e11a845109420214222807f15860ae427b8309066a166c2af405f8d6201240dc873b01d60124006807b067e005411a83c106e602940dc802d030e05a402f80bf0506067a006c0030092003439886970372026c01a801b07ea094c1a487ff011627c4161835a806b026c2508034801b000c02481b90d62003407582530035011e16181910ff9003625087310d2e003400d83f5013e0e140d1838a801b06e434b87310d6208d407a802b0e66006c1fa8253013e0e2c006873a8057128415d8047018601dc03e80250bc60eec2fc802a80930124004405d8e8226340bb405b8ade16b426b811d0952292c0e289ae809300a400d833f0006063402d807b00ba1c6407c856f031a12a400a80f112c20dd4024846480bb063402d807b01f2063402d807b100a12a40c6805b0d2e26343e38115011a027408c88bb14961ebc320405b813e0402024c44f08a202a42b640038052000a013c16f03560994013400382421d0c06a8002805b15e42bd80ea800700b400186e6805b00b4001c27b000500b60168002806702ac0b4402d84fe1d0c0168033100a01ea019c02d013e06340a640038006002601486e6800700a425480490d62000c01685ab100a135c03d818d00a5000e3a1800900921ac4254818d039201ec00187330066135c09c821300b603140b4405b80c6016c18980df00ca0cc41a1819b059e02a406b405b80c601ca001c06300d20a2c0ab800301ba0c7402d8067016a038c0c9814712c100ce03186b1109e02a405880d300da0174141871914b60192004c0490d621a5c3a084dd09520634197884f01522a04004810d08ca083c03d844f0ab60224102831302ae190416c84c1075600ca039c31b063e030414b80cb00e6031c02d40498242012437d802d0b5616a40aa814f0aca25dc03380db07c90126090802900921d0c01685ab100a135c08e807b00ce063418f81e3058a1cca063c0c701c103c6055815c810f021c1da40d78162035a032c0290e7500fe189803e807306bc2b7803902f2019202ec05d014a035a036c09700d903be3a081170e85031608b8743018a031c02d827f01b9035601681a100ce045c18a85a90ac203540bd40b98ade16a42d680b910be0472036c0ab01a501160558045015601b201fc373033a00fa076c15304ed039606d818681ab035c08880d481c705240c940e1816a034a06fc157053215142a482dd016100be049802e8083043c020400382da000a06ec1750005036e085800281b316bc28d406d8ba201b206bc5c900d903562e6806c81a7172c03640cb844601b2063c29d00d9031614f806c817f109403640b98b8e01b205ac51300d902c612e806c81570a6c03640a985e601b2052c58b00d9025e2c6806c811306340d340858b06037a03fc583079101f625688ce80ef0da403b407b80521ce2039c5690ac20a645004067841601b200ac56f02e1004e0098015045e1a52000c00101fd018e0d9806c8023004400a81c280bb074c036405787ce01fa029c1e5113d01360fb80430e65007638c8723003a1caa025c23d0e4901260b980028077018409a802280730294001402f8296003c0248a63019500b601487f4800f) (q (ReplayFast.packedGroup 4 0x64422f800f041227f409b85290046033c295842f14d200fa007c0030aea00240518057000e05440164005801a001c00180090a3e0dec0148731000a0072006c0110019001e004800f0052094c0088007048603ac02c40078942003c0088009000615d41fa809f11ae0d4c1c582b5070a156405182531166005c45189d7011e004c4fe80e90b72018414786af000e1c72008c66b0011003e00c8029001a1b9c0b38058801b12840c680a1001e0044006401980060024250851f06f600a400c80130e621b9c00e801f046a03d439d802b0e66033404c4019894206340508013001a003e11b80910481003600480030942039c02b896d002a00a4010806e80170ebc2ae813d1141002600d80190006002401486970e6201ec2ba800d013e09fc07784a1001608d43e38a11001e01d401381070049009e00185750b320da40f8855e801f000c004802900f60064006827f01de128404f800b046a28443e386e70d2e1cc42ba83ef07fe044c013802506d6020c05680bb017a1cec17582ed005e0f3c007873300460b8c18182d709ea15ac134402f88c2030a012c003004a17a41da83bb09f204c44b3852900d60cca013c2350942000c00480290d2e1cc403d857508a213f43ec87b5004e0dac02780830b2e02ec12480bd060219b42a5402788a2) (ReplayFast.packedGroup 2 0x201ec00d80090006047c5454001802a00a43a180010012001c00282430136002c1fa89510ffe0d2416189f11301002e001857500121284003837b002a03440068005040e00a4373809b01461a5c02b851f001600c4029804d14fe))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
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
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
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
  have u89 := (R u121 (R u93 (R u81 Z1279 81) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2290328 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1148 7),Z2351,Z3382⟩,⟨(R u1 Z401 1),(R u30 (R (R Z1524 u22 22) u29 29) 30),Z2642,Z3824⟩,⟨Z599,(R u37 Z1873 37),Z2815,(R (R Z4002 u22 22) u96 96)⟩,⟨(R u81 (R u65 Z849 65) 81),Z2135,(R u57 Z3012 57),Z4130⟩⟩,⟨⟨Z157,(R Z1203 u22 22),Z2415,Z3475⟩,⟨(R u26 Z460 26),Z1597,(R u60 (R u50 Z2658 50) 60),Z3929⟩,⟨(R (R Z701 u94 94) u110 110),(R u37 Z1910 37),Z2862,Z4040⟩,⟨(R Z938 u17 17),Z2188,(R u30 Z3178 30),Z4158⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2469,Z3632⟩,⟨Z514,(R u50 Z1729 50),(R (R Z2699 u114 114) u124 124),Z3958⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z2000 71) 101),Z2907,(R Z4075 u96 96)⟩,⟨(R (R Z992 u28 28) u148 148),Z2253,Z3244,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1391 u89 89),(R u50 Z2560 50),Z3703⟩,⟨Z576,Z1819,Z2767,Z3979⟩,⟨Z776,Z2060,(R u121 Z2930 121),Z4109⟩,⟨Z1105,(R u101 Z2313 101),(R (R Z3316 u96 96) u124 124),Z1105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1167 71),Z2383,Z3388⟩,⟨(R u26 Z443 26),Z1560,Z2646,Z3868⟩,⟨(R u93 Z628 93),(R u37 Z1880 37),Z2832,(R Z4007 u22 22)⟩,⟨Z864,(R (R Z2142 u58 58) u170 170),(R u121 Z3036 121),Z4135⟩⟩,⟨⟨Z161,Z1215,Z2432,Z3506⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R u30 Z1620 30),(R u60 (R u50 Z2662 50) 60),Z3939⟩,⟨Z705,(R u101 Z1934 101),(R (R Z2880 u64 64) u184 184),Z4045⟩,⟨(R u81 Z945 81),(R (R Z2195 u44 44) u171 171),(R (R (R Z3207 u94 94) u110 110) u125 125),Z4164⟩⟩,⟨⟨(R u7 Z306 7),Z1358,(R Z2485 u110 110),Z3645⟩,⟨Z529,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u37 Z2714 37),Z3963⟩,⟨Z758,Z2026,Z2911,Z4082⟩,⟨Z1017,Z2260,(R Z3258 u125 125),Z1017⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3746⟩,⟨Z582,(R (R Z1839 u44 44) u164 164),Z2788,Z3985⟩,⟨Z780,(R u57 Z2070 57),(R u121 Z2937 121),Z4114⟩,⟨Z1115,Z2332,Z3320,Z1115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1175 71),Z2392,Z3425⟩,⟨(R u26 Z450 26),Z1572,(R u50 Z2650 50),Z3899⟩,⟨Z653,(R u101 Z1892 101),Z2839,(R Z4012 u22 22)⟩,⟨(R u50 (R u26 Z884 26) 50),(R Z2164 u110 110),(R u121 Z3040 121),Z4142⟩⟩,⟨⟨Z184,Z1227,Z2439,Z3551⟩,⟨Z496,(R u37 (R u1 Z1677 1) 37),Z2666,(R Z3945 u96 96)⟩,⟨(R u7 Z722 7),Z1958,Z2887,(R Z4065 u96 96)⟩,⟨Z952,Z2217,Z3225,Z952⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1365 u28 28) u155 155),(R u57 (R u50 Z2490 50) 57),Z3665⟩,⟨Z546,Z1787,(R u101 Z2736 101),Z3969⟩,⟨Z765,Z2033,(R u57 Z2922 57),Z4093⟩,⟨Z1021,(R Z2270 u124 124),(R Z3263 u125 125),Z1021⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2606,Z3754⟩,⟨Z591,(R (R Z1844 u44 44) u164 164),Z2799,Z3990⟩,⟨Z795,Z2086,(R (R (R Z2998 u90 90) u114 114) u124 124),Z4118⟩,⟨(R Z1126 u94 94),Z2340,Z3324,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨Z141,Z1191,Z2408,Z3445⟩,⟨Z455,(R u93 Z1591 93),Z2654,Z3918⟩,⟨(R u30 Z671 30),Z1905,Z2855,(R Z4035 u96 96)⟩,⟨Z922,(R Z2168 u110 110),(R u57 Z3117 57),Z4148⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u57 Z1251 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3604⟩,⟨Z503,(R u50 Z1724 50),Z2683,Z3951⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1974 7) 37),Z2900,(R Z4070 u96 96)⟩,⟨Z970,Z2221,(R (R Z3233 u64 64) u191 191),Z970⟩⟩,⟨⟨(R u71 Z332 71),Z1387,(R u121 (R u81 Z2529 81) 121),Z3689⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1813 u67 67) u97 97),(R u50 Z2754 50),Z3973⟩,⟨Z771,Z2055,(R u57 Z2926 57),Z4103⟩,⟨(R u93 (R u81 Z1054 81) 93),(R u37 Z2278 37),Z3304,(R u93 (R u81 Z1054 81) 93)⟩⟩,⟨⟨(R u71 Z370 71),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z2616 u179 179),Z3820⟩,⟨Z595,Z1867,Z2808,Z3995⟩,⟨(R Z808 u96 96),(R (R Z2112 u73 73) u97 97),(R u60 (R u57 Z3002 57) 60),Z4124⟩,⟨(R u7 Z1135 7),Z2344,Z3351,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u7 Z1149 7),Z2353,Z3384⟩,⟨(R Z410 u137 137),Z1553,Z2643,Z3825⟩,⟨(R (R Z620 u5 5) u29 29),(R u37 Z1875 37),Z2817,(R Z4003 u22 22)⟩,⟨(R u81 (R u65 Z853 65) 81),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3013 57),Z4131⟩⟩,⟨⟨Z158,(R Z1205 u22 22),Z2418,Z3500⟩,⟨Z462,(R Z1604 u96 96),(R u50 Z2659 50),Z3931⟩,⟨(R (R Z702 u94 94) u110 110),(R u37 Z1911 37),Z2863,Z4041⟩,⟨(R Z940 u17 17),(R (R Z2191 u44 44) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4160⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1341,(R Z2482 u110 110),Z3633⟩,⟨Z515,(R u50 Z1732 50),Z2700,Z3959⟩,⟨(R u71 Z746 71),Z2011,Z2908,(R Z4077 u96 96)⟩,⟨(R (R Z994 u28 28) u148 148),Z2254,Z3245,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1393 u89 89),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3742⟩,⟨Z578,Z1822,(R Z2777 u22 22),(R Z3980 u22 22)⟩,⟨Z777,Z2061,(R u121 Z2932 121),Z4110⟩,⟨Z1106,(R u101 Z2317 101),Z3317,Z1106⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1169 71),Z2385,Z3390⟩,⟨Z444,Z1562,Z2647,Z3871⟩,⟨(R u93 Z635 93),(R u37 Z1885 37),Z2833,(R Z4008 u22 22)⟩,⟨(R u26 Z878 26),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3037 121),Z4136⟩⟩,⟨⟨Z162,Z1220,Z2433,Z3521⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u50 Z2663 50),Z3940⟩,⟨(R u7 Z710 7),(R u101 Z1937 101),(R (R Z2881 u64 64) u184 184),Z4046⟩,⟨(R u81 Z947 81),Z2201,(R (R (R Z3208 u94 94) u110 110) u125 125),Z4167⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1362 u28 28) u155 155),Z2486,Z3651⟩,⟨Z538,(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2722 u181 181),(R Z3965 u96 96)⟩,⟨Z759,Z2028,(R u57 Z2919 57),Z4085⟩,⟨Z1018,Z2262,(R Z3259 u125 125),Z1018⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3749⟩,⟨Z586,(R Z1841 u164 164),Z2793,Z3987⟩,⟨Z785,(R u57 Z2074 57),(R u121 Z2942 121),Z4115⟩,⟨Z1121,Z2333,Z3321,Z1121⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1182,Z2394,Z3427⟩,⟨(R u26 Z452 26),(R Z1574 u29 29),(R u50 Z2651 50),(R Z3901 u22 22)⟩,⟨(R u30 Z662 30),(R u101 Z1895 101),Z2841,(R Z4013 u22 22)⟩,⟨(R u81 Z891 81),(R Z2165 u110 110),(R u121 Z3041 121),Z4143⟩⟩,⟨⟨Z185,(R Z1233 u96 96),Z2444,Z3601⟩,⟨Z497,(R u37 (R u1 Z1678 1) 37),(R u60 Z2667 60),Z3946⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1962 7) 37),Z2888,(R Z4067 u96 96)⟩,⟨(R u81 Z954 81),Z2218,Z3226,(R u81 Z954 81)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1366 u28 28) u155 155),(R u57 (R u50 Z2493 50) 57),Z3666⟩,⟨Z547,Z1788,(R u101 Z2742 101),Z3970⟩,⟨Z768,Z2034,(R u57 Z2923 57),Z4095⟩,⟨Z1022,(R Z2274 u124 124),Z3292,Z1022⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2607,Z3756⟩,⟨Z592,Z1846,(R Z2802 u114 114),Z3991⟩,⟨Z797,(R u121 Z2093 121),Z2999,Z4119⟩,⟨(R Z1127 u94 94),Z2341,Z3325,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨Z152,Z1199,Z2409,Z3469⟩,⟨(R u26 Z456 26),(R u93 Z1592 93),(R u60 Z2655 60),Z3921⟩,⟨(R Z674 u142 142),(R u37 Z1906 37),Z2856,Z4036⟩,⟨Z924,(R Z2169 u110 110),(R Z3129 u29 29),Z4149⟩⟩,⟨⟨Z287,(R u30 (R u26 Z1293 26) 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3610⟩,⟨Z505,(R u50 Z1726 50),Z2692,Z3952⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1988 71) 101),Z2902,(R Z4071 u96 96)⟩,⟨Z973,Z2222,(R (R Z3234 u64 64) u191 191),Z973⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1388 u89 89),(R u121 (R u81 Z2532 81) 121),Z3690⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1814 u67 67) u97 97),Z2755,Z3975⟩,⟨Z773,Z2056,(R u57 Z2927 57),Z4104⟩,⟨(R u93 Z1058 93),(R u37 Z2284 37),(R (R Z3312 u96 96) u124 124),(R u93 Z1058 93)⟩⟩,⟨⟨Z386,(R u30 (R u26 Z1512 26) 30),(R Z2618 u179 179),Z3821⟩,⟨Z596,Z1868,Z2810,Z3997⟩,⟨(R u81 (R u65 Z840 65) 81),Z2117,(R u60 (R u57 Z3003 57) 60),Z4125⟩,⟨(R u7 Z1137 7),Z2345,Z3352,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u71 Z1163 71),Z2354,Z3385⟩,⟨Z440,Z1558,Z2644,Z3854⟩,⟨(R (R Z623 u5 5) u29 29),(R u37 Z1876 37),Z2824,(R Z4005 u22 22)⟩,⟨(R u81 (R u65 Z856 65) 81),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3014 57),Z4132⟩⟩,⟨⟨Z159,Z1209,Z2420,Z3501⟩,⟨Z479,(R u30 Z1608 30),(R u50 Z2660 50),Z3935⟩,⟨(R (R Z703 u94 94) u110 110),(R u37 Z1913 37),Z2869,Z4042⟩,⟨(R Z943 u17 17),(R (R Z2193 u44 44) u171 171),(R (R Z3205 u110 110) u125 125),Z4161⟩⟩,⟨⟨(R u7 Z304 7),Z1353,(R Z2483 u110 110),Z3635⟩,⟨Z519,Z1734,(R u37 Z2703 37),Z3960⟩,⟨(R u71 Z748 71),Z2022,Z2909,(R Z4078 u96 96)⟩,⟨(R (R Z995 u28 28) u148 148),Z2256,Z3246,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z341 7),Z1428,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3743⟩,⟨Z579,Z1824,Z2781,Z3982⟩,⟨Z778,Z2064,(R u121 Z2933 121),Z4112⟩,⟨Z1108,(R (R Z2325 u110 110) u125 125),Z3318,Z1108⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1171 71),Z2388,Z3412⟩,⟨(R u26 Z446 26),Z1563,(R u50 Z2648 50),Z3895⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 (R Z1888 u5 5) 37),Z2834,(R Z4009 u22 22)⟩,⟨(R u50 (R u26 Z879 26) 50),Z2147,(R u121 Z3038 121),Z4138⟩⟩,⟨⟨Z163,Z1221,Z2435,Z3545⟩,⟨Z493,(R u37 (R u1 Z1666 1) 37),(R u60 Z2664 60),(R Z3941 u22 22)⟩,⟨(R u7 Z713 7),(R u101 Z1941 101),(R (R Z2884 u64 64) u184 184),Z4048⟩,⟨Z948,Z2203,(R (R (R Z3209 u94 94) u110 110) u125 125),Z948⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1363 u28 28) u155 155),(R Z2487 u110 110),Z3661⟩,⟨(R (R Z540 u67 67) u73 73),Z1765,(R u101 Z2729 101),Z3966⟩,⟨Z762,Z2029,(R u57 Z2920 57),Z4087⟩,⟨Z1019,Z2264,(R Z3260 u125 125),Z1019⟩⟩,⟨⟨(R u71 Z361 71),(R u93 Z1487 93),Z2594,Z3752⟩,⟨Z587,(R (R Z1842 u44 44) u164 164),Z2794,Z3988⟩,⟨Z788,(R u57 Z2076 57),(R (R u121 (R Z2945 u89 89) 121) u125 125),Z4116⟩,⟨(R Z1123 u94 94),Z2335,Z3322,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1187,Z2401,Z3430⟩,⟨Z453,(R Z1579 u29 29),(R u60 Z2652 60),Z3905⟩,⟨(R u30 Z664 30),(R u101 Z1901 101),Z2843,(R Z4015 u22 22)⟩,⟨(R (R (R Z916 u66 66) u90 90) u114 114),(R Z2166 u110 110),(R u57 Z3106 57),Z4145⟩⟩,⟨⟨Z186,(R u57 (R u26 Z1239 26) 57),Z2450,Z3602⟩,⟨Z499,Z1712,Z2679,Z3949⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1971 7) 37),Z2896,(R Z4068 u96 96)⟩,⟨(R u81 Z958 81),Z2219,Z3227,(R u81 Z958 81)⟩⟩,⟨⟨(R u71 Z321 71),Z1372,(R u57 Z2499 57),Z3668⟩,⟨Z557,Z1791,(R Z2748 u125 125),Z3971⟩,⟨Z769,Z2051,(R u57 Z2924 57),Z4099⟩,⟨(R (R (R (R Z1044 u5 5) u17 17) u22 22) u29 29),(R Z2275 u124 124),Z3293,(R (R (R (R Z1044 u5 5) u17 17) u22 22) u29 29)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2613,Z3757⟩,⟨Z593,Z1854,Z2806,Z3992⟩,⟨Z799,(R u121 Z2096 121),(R u60 (R u57 Z3000 57) 60),Z4122⟩,⟨(R Z1128 u94 94),Z2342,Z3327,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨Z155,Z1200,Z2411,Z3470⟩,⟨(R u26 Z457 26),(R u93 Z1594 93),(R u60 Z2656 60),Z3923⟩,⟨Z683,(R u37 Z1907 37),Z2857,Z4038⟩,⟨Z926,Z2170,Z3158,Z4151⟩⟩,⟨⟨Z288,(R u30 (R u26 Z1294 26) 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3612⟩,⟨Z509,Z1727,(R (R Z2694 u114 114) u124 124),Z3953⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1997 71) 101),Z2903,(R Z4072 u96 96)⟩,⟨Z976,Z2250,(R (R Z3235 u64 64) u191 191),Z976⟩⟩,⟨⟨Z334,(R Z1389 u89 89),(R u50 Z2547 50),Z3691⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1817 u67 67) u97 97),(R u50 Z2764 50),Z3976⟩,⟨Z774,Z2057,(R u57 Z2928 57),Z4105⟩,⟨(R u93 (R u81 Z1060 81) 93),(R u37 Z2290 37),(R (R Z3313 u96 96) u124 124),(R u93 (R u81 Z1060 81) 93)⟩⟩,⟨⟨(R u1 Z389 1),(R u30 (R u26 Z1513 26) 30),(R Z2619 u179 179),Z3822⟩,⟨Z597,Z1869,Z2811,Z3998⟩,⟨(R u81 (R u65 Z843 65) 81),Z2122,(R u57 Z3010 57),Z4128⟩,⟨(R u7 Z1139 7),Z2346,Z3353,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u71 Z1165 71),Z2382,Z3386⟩,⟨Z441,Z1559,Z2645,Z3866⟩,⟨(R (R Z625 u5 5) u29 29),(R u37 Z1879 37),Z2829,(R Z4006 u22 22)⟩,⟨(R (R u81 Z859 81) u89 89),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3015 57),Z4133⟩⟩,⟨⟨Z160,Z1212,Z2430,Z3505⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R u30 Z1609 30),(R u60 (R u50 Z2661 50) 60),Z3937⟩,⟨(R (R Z704 u94 94) u110 110),(R u101 Z1932 101),Z2875,Z4043⟩,⟨(R u81 Z944 81),(R (R Z2194 u44 44) u171 171),(R (R Z3206 u94 94) u125 125),Z4163⟩⟩,⟨⟨(R u7 Z305 7),Z1355,(R Z2484 u110 110),Z3644⟩,⟨Z525,Z1749,(R u37 Z2712 37),(R Z3961 u22 22)⟩,⟨(R u71 Z751 71),Z2025,Z2910,Z4079⟩,⟨(R (R Z996 u28 28) u148 148),Z2258,Z3247,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3745⟩,⟨Z581,Z1831,Z2783,(R Z3984 u96 96)⟩,⟨Z779,(R u57 Z2067 57),(R u121 Z2936 121),Z4113⟩,⟨Z1112,Z2330,Z3319,Z1112⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1172 71),Z2389,Z3424⟩,⟨Z447,Z1571,(R u60 (R u50 Z2649 50) 60),Z3897⟩,⟨Z652,(R u101 Z1891 101),Z2837,(R Z4010 u22 22)⟩,⟨(R u50 Z880 50),Z2159,(R u121 Z3039 121),Z4139⟩⟩,⟨⟨Z164,Z1224,Z2437,Z3550⟩,⟨Z494,(R u37 (R u1 Z1672 1) 37),(R u60 Z2665 60),Z3943⟩,⟨(R u7 Z714 7),(R Z1957 u110 110),(R (R Z2885 u64 64) u184 184),Z4049⟩,⟨Z950,Z2214,Z3211,Z950⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1364 u28 28) u155 155),Z2488,Z3663⟩,⟨(R (R Z541 u67 67) u73 73),Z1773,(R u101 Z2732 101),Z3968⟩,⟨Z764,Z2031,(R u57 Z2921 57),Z4089⟩,⟨Z1020,Z2267,(R Z3261 u125 125),Z1020⟩⟩,⟨⟨(R u71 Z362 71),(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2600,Z3753⟩,⟨Z588,(R (R Z1843 u44 44) u164 164),Z2795,Z3989⟩,⟨Z791,(R u57 Z2080 57),(R u121 Z2978 121),Z4117⟩,⟨(R Z1124 u94 94),Z2336,Z3323,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1189,Z2404,Z3443⟩,⟨(R u26 Z454 26),(R u93 Z1590 93),Z2653,(R Z3909 u96 96)⟩,⟨(R u30 Z668 30),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2850,(R Z4016 u22 22)⟩,⟨Z917,Z2167,(R u57 Z3116 57),Z4146⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1245 26) 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3603⟩,⟨Z500,Z1723,Z2680,Z3950⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1973 7) 37),Z2899,(R Z4069 u96 96)⟩,⟨Z961,Z2220,(R (R Z3232 u64 64) u191 191),Z961⟩⟩,⟨⟨(R u71 Z331 71),Z1374,(R u121 Z2525 121),Z3670⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1799,Z2753,Z3972⟩,⟨Z770,Z2054,(R u57 Z2925 57),Z4101⟩,⟨(R u93 Z1051 93),Z2276,Z3298,(R u93 Z1051 93)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z2615 u179 179),Z3810⟩,⟨Z594,Z1866,Z2807,Z3994⟩,⟨Z802,(R u121 Z2102 121),(R u60 (R u57 Z3001 57) 60),Z4123⟩,⟨Z1129,Z2343,Z3328,Z1129⟩⟩⟩,⟨⟨⟨Z156,Z1202,Z2414,Z3471⟩,⟨(R u26 Z459 26),(R u93 Z1595 93),Z2657,Z3925⟩,⟨(R Z699 u94 94),(R u37 Z1908 37),Z2859,Z4039⟩,⟨Z935,Z2185,(R u30 Z3167 30),Z4152⟩⟩,⟨⟨Z293,(R u30 (R u26 Z1305 26) 30),Z2466,Z3613⟩,⟨Z512,(R u50 Z1728 50),(R (R Z2697 u114 114) u124 124),Z3956⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1999 71) 101),Z2906,(R Z4074 u96 96)⟩,⟨Z982,Z2251,(R (R Z3236 u64 64) u191 191),Z982⟩⟩,⟨⟨(R u7 Z338 7),(R Z1390 u89 89),(R u50 Z2551 50),Z3696⟩,⟨Z575,Z1818,(R u50 Z2765 50),Z3978⟩,⟨Z775,Z2059,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4106⟩,⟨(R u93 (R u81 Z1067 81) 93),(R Z2299 u173 173),(R (R Z3315 u96 96) u124 124),(R u93 (R u81 Z1067 81) 93)⟩⟩,⟨⟨(R u1 Z392 1),(R u30 (R u26 Z1519 26) 30),Z2641,Z3823⟩,⟨Z598,Z1870,Z2813,(R Z4000 u22 22)⟩,⟨(R u81 (R u65 Z847 65) 81),Z2126,(R u57 Z3011 57),Z4129⟩,⟨(R u7 Z1146 7),Z2347,Z3359,(R u7 Z1146 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2290328 ok2290328)
