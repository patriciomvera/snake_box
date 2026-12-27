import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2440743 : Store4 := (node (node (node (node (node (lf 155653) (lf 26940786647049) (lf 1744981) (lf 9445881521099733975230)) (node (lf 1187975) (lf 1466419) (lf 68725718605853) (lf 3227975)) (node (lf 119309428007063) (lf 140200551866527) (lf 6913024035) (lf 12080873500)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 1957999) (lf 1695939))) (node (node (lf 2483101701) (lf 129204361732267) (lf 52232641470535) (lf 3293443)) (node (lf 14026940557) (lf 12349513892) (lf 139103053766813) (lf 3318163)) (node (lf 120407194837147) (lf 1859779) (lf 127558718603428) (lf 13087604776)) (node (lf 6644097059) (lf 1679437) (lf 1007699) (lf 14228774996))) (node (node (lf 22541129293829) (lf 96768634470540) (lf 119311441764553) (lf 3277079)) (node (lf 14161240211) (lf 34638710399019) (lf 12913153249393756454942) (lf 11543830572)) (node (lf 121506840682651) (lf 125908377247941) (lf 9076843046387410583718) (lf 13892943916)) (node (lf 10773348923200854310916) (lf 778319) (lf 1126035161941164210) (lf 17047388244))) (node (node (lf 7379382255801213173892) (lf 16040452267) (lf 6376087635) (lf 3326251)) (node (lf 2080579607) (lf 33539064438813) (lf 53332622934048) (lf 94568200896536)) (node (lf 12819112095) (lf 44535120453701) (lf 15772442795) (lf 15302295652)) (node (lf 1368103) (lf 123709085524113) (lf 17114816699) (lf 1368103)))) (node (node (node (lf 1106053) (lf 26391030824968) (lf 50583239802948) (lf 17249067261)) (node (lf 1433759) (lf 3959840803) (lf 68725987057741) (lf 3195211)) (node (lf 972878684850667656) (lf 12416589985) (lf 15369789603) (lf 10469629980)) (node (lf 88521223381137) (lf 876623) (lf 13503516619794991923246) (lf 15302418532))) (node (node (lf 4630814725) (lf 102816082649251) (lf 51682885648406) (lf 3211529)) (node (lf 7674638256168252833928) (lf 4228177943) (lf 139103322218701) (lf 3342691)) (node (lf 102815008776339) (lf 46734143692805) (lf 127558718357668) (lf 116559507521576)) (node (lf 11476967587) (lf 630853) (lf 679987) (lf 15302516836))) (node (node (lf 22541666230281) (lf 3288719399) (lf 123709622493385) (lf 3326235)) (node (lf 46731190509587) (lf 4501284810151336230954) (lf 140202833862875) (lf 13422878792)) (node (lf 120956816408716) (lf 8412634141899923931268) (lf 128108608659625) (lf 125355869110316)) (node (lf 125905692565667) (lf 1827023) (lf 2056315) (lf 17047404630))) (node (node (lf 95117487743109) (lf 1450033) (lf 16846135515) (lf 3309885)) (node (lf 711652314142883974) (lf 1423171021246398492) (lf 141302345490593) (lf 109961363914776)) (node (lf 12819095703) (lf 43985364631620) (lf 876589) (lf 13087752250)) (node (lf 3154452519) (lf 6107603027) (lf 8389615709) (lf 3154452519)))) (node (node (node (lf 1204359) (lf 8560118005452542083208) (lf 119311307530437) (lf 3162371)) (node (lf 2214731785) (lf 12148170899) (lf 68725718556701) (lf 3342667)) (node (lf 32437673631771) (lf 140750240546992) (lf 8634112179769926238370) (lf 123155772080156)) (node (lf 10805780625) (lf 1794253) (lf 1076488969238724782) (lf 13422420040))) (node (node (lf 13221601413) (lf 1417261) (lf 135804250415255) (lf 3211535)) (node (lf 5570207763) (lf 4161060886) (lf 121510330736797) (lf 3309935)) (node (lf 981886983952621714) (lf 11953868503918762827780) (lf 60480052543558) (lf 126455112319016)) (node (lf 15235113123) (lf 14027432077) (lf 2023635) (lf 16913129596))) (node (node (lf 9740205143287027277828) (lf 4228243495) (lf 1008925627905638552) (lf 3326241)) (node (lf 46731190509573) (lf 105015911211163) (lf 140202699612319) (lf 14362402902)) (node (lf 2214846487) (lf 1468220762757857351) (lf 1925227) (lf 12483723322)) (node (lf 99517145063557) (lf 44535388905489) (lf 8255266875) (lf 17047486560))) (node (node (lf 918828891648401540) (lf 3288703017) (lf 16846119067) (lf 3277119)) (node (lf 18143619768341) (lf 4228341791) (lf 9445746397716005126304) (lf 117657945423896)) (node (lf 53328528793629) (lf 110514274869385) (lf 827469) (lf 116560715481146)) (node (lf 6912532515) (lf 6107586579) (lf 140754468946140) (lf 6912532515)))) (node (node (node (lf 1597603) (lf 32438747488291) (lf 118761551708356) (lf 3227907)) (node (lf 5436088337) (lf 101167217918116) (lf 139103322218715) (lf 3162463)) (node (lf 50031738707987) (lf 140749837828256) (lf 6778560549) (lf 17046929436)) (node (lf 2617548835) (lf 1794243) (lf 7449747505) (lf 126457259802696))) (node (node (lf 1237127) (lf 97318390292621) (lf 9076770979996205891734) (lf 3178773)) (node (lf 3025491222364862709779) (lf 101716973658265) (lf 1826911) (lf 3219847)) (node (lf 51131384569877) (lf 125907840344261) (lf 128108608413863) (lf 102266124582956)) (node (lf 55528088969251) (lf 990906280989720716) (lf 2056371) (lf 123159530176596))) (node (node (lf 92919001391241) (lf 12819243183) (lf 1794139) (lf 3326245)) (node (lf 1237015) (lf 1126004372998078634) (lf 1843297) (lf 16912539772)) (node (lf 4228112407) (lf 7896134315035445444742) (lf 7449960547) (lf 1695924)) (node (lf 125906229502117) (lf 5436416017) (lf 16980599003) (lf 138553901154406))) (node (node (lf 385055) (lf 11879686313) (lf 68725987057755) (lf 3227973)) (node (lf 17593863946260) (lf 17114325179) (lf 6913040483) (lf 138548666662936)) (node (lf 53328528777233) (lf 114912455598217) (lf 630829) (lf 126456320278586)) (node (lf 783718705347707014) (lf 14295916691) (lf 17181941980) (lf 783718705347707014))))) (node (node (node (node (lf 286725) (lf 26391030841380) (lf 51132995624981) (lf 9445881521099197104318)) (node (lf 1302673) (lf 483379) (lf 53332555767885) (lf 3260743)) (node (lf 828750302635278472) (lf 12819308721) (lf 13060772241828668530722) (lf 102265050841116)) (node (lf 10805829789) (lf 8560262142083443753096) (lf 7449960551) (lf 14228676692))) (node (node (lf 4630585349) (lf 102815948431523) (lf 47834326425623) (lf 3326211)) (node (lf 14026940553) (lf 4228276263) (lf 123709890928845) (lf 3342687)) (node (lf 102814874558611) (lf 1613893) (lf 1044961022799544484) (lf 109962437656616)) (node (lf 6644129827) (lf 5436448837) (lf 1007667) (lf 14362001487))) (node (node (lf 22541666164741) (lf 95119165653132) (lf 119311441764505) (lf 3326231)) (node (lf 945853788618670227) (lf 34638710399003) (lf 12913153249393488019486) (lf 1474695)) (node (lf 87971467575436) (lf 125907840311429) (lf 9076870068535266164902) (lf 116559775957036)) (node (lf 99517145063587) (lf 909391) (lf 17114783975) (lf 125358687682646))) (node (node (lf 7379454313395251101828) (lf 12819226791) (lf 8255168603) (lf 3178813)) (node (lf 5838675991) (lf 68723570860077) (lf 53332622835744) (lf 12080840728)) (node (lf 10671579287) (lf 40136939708425) (lf 1126030764498763946) (lf 15436513382)) (node (lf 25841275035683) (lf 941365585509941392) (lf 16846250171) (lf 25841275035683)))) (node (node (node (lf 1204357) (lf 128105521160357) (lf 50583239802900) (lf 17249067233)) (node (lf 1695919) (lf 3959840787) (lf 53332555702301) (lf 3244363)) (node (lf 7969822190145161576584) (lf 17248493745) (lf 15772475619) (lf 13892812828)) (node (lf 10805813401) (lf 1486246157188972620) (lf 140203773485287) (lf 15436636262))) (node (node (lf 11074084997) (lf 129205167055019) (lf 47834259308566) (lf 3293449)) (node (lf 1204243) (lf 4161159206) (lf 123709890863261) (lf 3211631)) (node (lf 120409073901723) (lf 55530236715013) (lf 1892455) (lf 117659019165736)) (node (lf 12013838499) (lf 761933) (lf 67076786634802) (lf 15435874383))) (node (node (lf 40133852274697) (lf 4228259887) (lf 123709622493337) (lf 3178785)) (node (lf 15944596496389) (lf 4501284810151336230938) (lf 140202833862871) (lf 1105999)) (node (lf 120957017759884) (lf 8412670170696942895236) (lf 128108474212521) (lf 126455380754476)) (node (lf 125906229436579) (lf 1958095) (lf 8389615723) (lf 125359358771296))) (node (node (lf 95118293082253) (lf 26941189365801) (lf 14832853147) (lf 3326269)) (node (lf 963857191877664902) (lf 1423205656064000028) (lf 9445746397716005191888) (lf 10201194520)) (node (lf 14966579351) (lf 40136872591368) (lf 8389484645) (lf 109963645616186)) (node (lf 56628003282983) (lf 5704933395) (lf 8389369917) (lf 56628003282983)))) (node (node (node (lf 1335431) (lf 8560118009301034107016) (lf 121510599237829) (lf 3187075)) (node (lf 3288473609) (lf 12550824099) (lf 68725718491165) (lf 3342673)) (node (lf 32437539397651) (lf 140750240546976) (lf 1876069) (lf 125354795368476)) (node (lf 15100813465) (lf 1925325) (lf 1144045712696787118) (lf 116561655005256))) (node (node (lf 13221798021) (lf 4094042157) (lf 9076798002144061571270) (lf 3244303)) (node (lf 1812127763) (lf 34088216215574) (lf 139103053717661) (lf 3342703)) (node (lf 1286173) (lf 11953940561512800755716) (lf 60480052543526) (lf 138549740404776)) (node (lf 8338730055520019054755) (lf 14832738501) (lf 2023603) (lf 2080847))) (node (node (lf 9740205152083120300036) (lf 7449468967) (lf 977398781112287384) (lf 3178789)) (node (lf 10182728842672787832836) (lf 102816351084699) (lf 140202699579551) (lf 15033491552)) (node (lf 4228128799) (lf 1468229558850879559) (lf 909419) (lf 1597620)) (node (lf 125906229469349) (lf 6510223437) (lf 8255135803) (lf 126459138850916))) (node (node (lf 253969) (lf 3288670225) (lf 9224371956933029675162) (lf 3326271)) (node (lf 13745439023113) (lf 1432179320012783646) (lf 9445746397715736690848) (lf 123155503644696)) (node (lf 53328528793625) (lf 128107668906183) (lf 827437) (lf 117660227125306)) (node (lf 6912598055) (lf 12470404365078758055954) (lf 17181942010) (lf 6912598055)))) (node (node (node (lf 873787397950718084) (lf 58827831861283) (lf 120960574963908) (lf 3252619)) (node (lf 5436219409) (lf 12349513906) (lf 123709890977949) (lf 3211615)) (node (lf 10404368998033204142098) (lf 1614019) (lf 55531914428452) (lf 94569274638376)) (node (lf 2885984291) (lf 1925315) (lf 663601) (lf 138551887888456))) (node (node (lf 1368199) (lf 95119232770189) (lf 9076798002144061472918) (lf 3277077)) (node (lf 10403111059) (lf 12416524441) (lf 53332690034775) (lf 10201653272)) (node (lf 3394471143134332141588) (lf 125908377215173) (lf 9076870068535266394310) (lf 13087637548)) (node (lf 24741763391493) (lf 1695823) (lf 1859795) (lf 125358553464916))) (node (node (lf 110511187435657) (lf 16040468655) (lf 6376104027) (lf 3309863)) (node (lf 17044108140563) (lf 1126004372998078618) (lf 53332690051105) (lf 2080903)) (node (lf 6375596055) (lf 8486430125394151096454) (lf 8255299691) (lf 14228553812)) (node (lf 125905692565637) (lf 6510223377) (lf 16980598971) (lf 17047535718))) (node (node (lf 647199) (lf 11879686289) (lf 53332555816989) (lf 3260741)) (node (lf 13745371906056) (lf 17114325167) (lf 7181475939) (lf 17046896664)) (node (lf 53328528744465) (lf 128107668906181) (lf 8389435469) (lf 138550948364346)) (node (lf 1035923583015338118) (lf 14698602707) (lf 141304358887647) (lf 1035923583015338118))))) (node (node (node (node (lf 286739) (lf 22542538801160) (lf 46734814781461) (lf 9445881518900173848766)) (node (lf 1302663) (lf 417827) (lf 68725987057749) (lf 3342663)) (node (lf 972865490711134344) (lf 17248542905) (lf 15504023779) (lf 13087506460)) (node (lf 10805829785) (lf 647245) (lf 7449960495) (lf 14362894422))) (node (node (lf 2483200005) (lf 129204227498147) (lf 52232641372183) (lf 3350935)) (node (lf 11879587985) (lf 4228276247) (lf 139103322218709) (lf 3228003)) (node (lf 120407060603027) (lf 46734412161093) (lf 1044961022799544484) (lf 11274936360)) (node (lf 3615787041520735256611) (lf 663629) (lf 811091) (lf 15033172047))) (node (node (lf 40133852209157) (lf 96768634421388) (lf 123709622509769) (lf 3195163)) (node (lf 15944596496403) (lf 34638576050203) (lf 12913148743045081579550) (lf 12483354682)) (node (lf 120957017759898) (lf 125908377182341) (lf 9076870067985174806694) (lf 117659287601196)) (node (lf 125905424130211) (lf 1712335) (lf 17114783959) (lf 126458199326806))) (node (node (lf 1155085) (lf 16040452263) (lf 4501428942933745877018) (lf 3244349)) (node (lf 5838659603) (lf 68723570860061) (lf 53332488618016) (lf 102264782405656)) (node (lf 12819095707) (lf 44535120453641) (lf 876645) (lf 16912908412)) (node (lf 2751782947) (lf 1728595) (lf 16846119099) (lf 2751782947)))) (node (node (node (lf 1335429) (lf 6789194545579406164104) (lf 46734747664404) (lf 17249050849)) (node (lf 927837191354318982) (lf 12550840499) (lf 68725987057693) (lf 3260747)) (node (lf 972878685320454280) (lf 17248493729) (lf 15504007331) (lf 116558702215196)) (node (lf 10805813393) (lf 1695949) (lf 140203773485231) (lf 16913031292))) (node (node (lf 13221568645) (lf 1053937981860438178) (lf 51682885550102) (lf 3326217)) (node (lf 1543675923) (lf 4161159190) (lf 139103322218653) (lf 3244399)) (node (lf 120409073868947) (lf 55531042086981) (lf 56631493189671) (lf 123156577386536)) (node (lf 11476983971) (lf 14027432133) (lf 2056439) (lf 15436734566))) (node (node (lf 40134926016521) (lf 7449485359) (lf 119311307448473) (lf 3211553)) (node (lf 46731190542357) (lf 4501275802401721630746) (lf 140202833862815) (lf 1695879)) (node (lf 1302559) (lf 1630279) (lf 128108541313192) (lf 138550008840236)) (node (lf 99517413531813) (lf 1712209) (lf 8389615707) (lf 126458870415456))) (node (node (lf 95118293049477) (lf 3288719401) (lf 14967070875) (lf 3211583)) (node (lf 963857191810515078) (lf 1564735) (lf 8302034753247350751392) (lf 13892780056)) (node (lf 1318945) (lf 43985364631560) (lf 8389484589) (lf 12482895930)) (node (lf 6912548903) (lf 6107619411) (lf 68727664771132) (lf 6912548903)))) (node (node (node (lf 1335443) (lf 1400875) (lf 990910679573217476) (lf 3195139)) (node (lf 5435957257) (lf 12550824083) (lf 105180088500219139439820828) (lf 3227987)) (node (lf 50031738724379) (lf 140750240481440) (lf 6778806341) (lf 126454307012636)) (node (lf 15100813457) (lf 1794255) (lf 909393) (lf 117661166649416))) (node (node (lf 882795696314450053) (lf 4094009381) (lf 8191327264458147414166) (lf 3260687)) (node (lf 5570224147) (lf 12416622761) (lf 139103053652125) (lf 3252619)) (node (lf 33537319477269) (lf 11953940565911115702276) (lf 56631426072614) (lf 17047027752)) (node (lf 1351717) (lf 13758931085) (lf 2056419) (lf 2080975))) (node (node (lf 110511187370117) (lf 7449600047) (lf 1008925627905540248) (lf 3227941)) (node (lf 10182981044251920580612) (lf 138001260044443) (lf 8265145767599913156766) (lf 15301927012)) (node (lf 6375612447) (lf 1468229559387799623) (lf 876643) (lf 13423247432)) (node (lf 125905424130181) (lf 6510223433) (lf 17114833147) (lf 138553766936676))) (node (node (lf 385041) (lf 11879702701) (lf 1810525) (lf 3350935)) (node (lf 18143619768329) (lf 12819325103) (lf 9445746396616225063072) (lf 125354526933016)) (node (lf 18143888220177) (lf 119311039013061) (lf 1024077) (lf 123157785346106)) (node (lf 10847144907794660253730) (lf 14430150867) (lf 140754468946140) (lf 10847144907794660253730)))) (node (node (node (lf 1089541) (lf 10994736874783114616866) (lf 120960776315076) (lf 3260675)) (node (lf 2951695242168969035784) (lf 101167217918116) (lf 139103053766869) (lf 3244383)) (node (lf 87421711769747) (lf 1630403) (lf 128108474179749) (lf 12080971816)) (node (lf 3422855203) (lf 1925339) (lf 7382630448) (lf 17047289928))) (node (node (lf 1630343) (lf 792728653582860428) (lf 9076798001593970114710) (lf 3211543)) (node (lf 12013723795) (lf 101716906541208) (lf 53332690034719) (lf 10470088732)) (node (lf 3394471143134332092428) (lf 117111478853765) (lf 9076870068535266394278) (lf 109962706092076)) (node (lf 55528357437477) (lf 663631) (lf 1859763) (lf 126458065109076))) (node (node (lf 110512261177481) (lf 11745452199) (lf 6241869907) (lf 3244331)) (node (lf 1677910035) (lf 1126004372998013082) (lf 53332555735073) (lf 85772107743256)) (node (lf 6375858207) (lf 8486466157489704943750) (lf 16040943843) (lf 14362771542)) (node (lf 125906229436549) (lf 101553310987325458780586000) (lf 17114816747) (lf 17047715964))) (node (node (lf 647215) (lf 11879653521) (lf 68725718605909) (lf 3342661)) (node (lf 17593863946248) (lf 17114325151) (lf 6778806307) (lf 92369446043676)) (node (lf 10625473221738958618640) (lf 119310502109321) (lf 8389435437) (lf 17047175226)) (node (lf 1384489) (lf 14430134419) (lf 9445881521099734106334) (lf 1384489))))) (node (node (node (node (lf 141839281831940) (lf 26391030841352) (lf 51132995510293) (lf 9408965512754617893054)) (node (lf 1433735) (lf 417811) (lf 53332555767837) (lf 3162443)) (node (lf 972878685320454294) (lf 17248542897) (lf 15772459235) (lf 109961632350236)) (node (lf 15100813471) (lf 745551) (lf 7449927727) (lf 15033983072))) (node (node (lf 4630683653) (lf 129205167038635) (lf 51682885648454) (lf 3178761)) (node (lf 14027071633) (lf 3422871575) (lf 123709890928797) (lf 3309923)) (node (lf 120409073885339) (lf 55531042054213) (lf 125909249589412) (lf 13892911144)) (node (lf 11208532131) (lf 6241755205) (lf 811059) (lf 15301640271))) (node (node (lf 40134925950981) (lf 1433647) (lf 123709622509721) (lf 3277083)) (node (lf 46730922074131) (lf 2287666513556575436826) (lf 123710025195735) (lf 1597575)) (node (lf 990879889489084556) (lf 7822338331541218279556) (lf 128108608659657) (lf 123156845821996)) (node (lf 99517413499043) (lf 1695943) (lf 16577781975) (lf 138552827412566))) (node (node (lf 24740957888517) (lf 16040583343) (lf 14967087323) (lf 3277117)) (node (lf 10256777031044749778962) (lf 68723570745373) (lf 123710025212065) (lf 13087473688)) (node (lf 14966579355) (lf 44535120437257) (lf 1024107) (lf 2080948)) (node (lf 56627600613411) (lf 5839167571) (lf 2072701) (lf 56627600613411)))) (node (node (node (lf 1597573) (lf 8560081976655523119240) (lf 50583239688212) (lf 141304291885280)) (node (lf 1187857) (lf 12148170915) (lf 68725718556749) (lf 3293515)) (node (lf 1269787) (lf 104465954111648) (lf 15772442787) (lf 117658213859356)) (node (lf 15100813469) (lf 1679555) (lf 140203773452463) (lf 2080963))) (node (node (lf 11074117765) (lf 1053944579064422562) (lf 122610110882003) (lf 3162383)) (node (lf 3422724115) (lf 3355754518) (lf 139103053717709) (lf 3285391)) (node (lf 981871590655615122) (lf 55531042021381) (lf 61029808136231) (lf 125355600674856)) (node (lf 12013887651) (lf 14832771277) (lf 2023651) (lf 16912449615))) (node (node (lf 40134926082057) (lf 3154468903) (lf 123709622395033) (lf 3244321)) (node (lf 46730922074117) (lf 4501284809600976371738) (lf 140202699612375) (lf 14228185172)) (node (lf 2214846491) (lf 56630687899719) (lf 128108407095464) (lf 17047060524)) (node (lf 125905692598437) (lf 53331750395977) (lf 8389615675) (lf 138553498501216))) (node (node (lf 112711552966797) (lf 26941055115281) (lf 14698569883) (lf 3244351)) (node (lf 1253401) (lf 4228341807) (lf 9445746397716005191840) (lf 116558433779736)) (node (lf 18144022470681) (lf 43985364615176) (lf 1024101) (lf 13893058618)) (node (lf 56628003266595) (lf 5839151123) (lf 141304224768221) (lf 56628003266595)))) (node (node (node (lf 1597587) (lf 32438613270563) (lf 120960776315090) (lf 3219847)) (node (lf 3288604689) (lf 101716973740197) (lf 123709890978005) (lf 3277149)) (node (lf 50031738740763) (lf 1153025970560958624) (lf 55531981545509) (lf 138548935098396)) (node (lf 1335331) (lf 1925327) (lf 909361) (lf 125357748158536))) (node (node (lf 1122439) (lf 97318390292645) (lf 9076798002144061571222) (lf 3326223)) (node (lf 5570256915) (lf 12416622745) (lf 9298167940976811344076) (lf 3187075)) (node (lf 51131384602653) (lf 117111747322053) (lf 60480052314150) (lf 12081004588)) (node (lf 24741763391523) (lf 14832738445) (lf 2056403) (lf 117661971955796))) (node (node (lf 110512261111941) (lf 4058562945784431853606) (lf 1008925627771322520) (lf 3309861)) (node (lf 10182981046450943836164) (lf 855786745484361882) (lf 9371954918371161129118) (lf 15436144742)) (node (lf 2080595991) (lf 127008023060679) (lf 876587) (lf 1474639)) (node (lf 99517413499013) (lf 53331750363153) (lf 16980599019) (lf 17047519332))) (node (node (lf 647185) (lf 11879702697) (lf 53332555817045) (lf 3178821)) (node (lf 18143619751945) (lf 12819325087) (lf 1859683) (lf 126454038577176)) (node (lf 53328528777241) (lf 128107132035269) (lf 1024045) (lf 125356808634426)) (node (lf 96218610196643) (lf 14698586323) (lf 16980590812) (lf 96218610196643)))) (node (node (node (lf 1409359877) (lf 102816082665643) (lf 1761367) (lf 3285391)) (node (lf 10805715085) (lf 12148162724) (lf 121510733455517) (lf 3277151)) (node (lf 102815008792731) (lf 1728707) (lf 127558718603460) (lf 102265856147496)) (node (lf 6644080675) (lf 1053962173398220994) (lf 1007715) (lf 14227767375))) (node (node (lf 1122313) (lf 96768634470564) (lf 123709622509781) (lf 3227927)) (node (lf 12013756563) (lf 1531963) (lf 53332690001951) (lf 11275395112)) (node (lf 88521223397517) (lf 125907571875973) (lf 8781695141208057757862) (lf 11543371820)) (node (lf 55528088969221) (lf 647239) (lf 1728691) (lf 138552693194836))) (node (node (lf 110512261243017) (lf 12819226795) (lf 6241869851) (lf 3309867)) (node (lf 47830433718291) (lf 1126002723126591642) (lf 53332622934096) (lf 92369177608216)) (node (lf 10805829783) (lf 1646665) (lf 16040943787) (lf 15033860192)) (node (lf 8412490009117514285188) (lf 123709085556937) (lf 17114816731) (lf 8412490009117514285188))) (node (node (lf 1216014783430770704) (lf 797232803100295312) (lf 51133398294557) (lf 3211591)) (node (lf 17593863929864) (lf 140200551866543) (lf 7181492323) (lf 94568469331996)) (node (lf 10625756950164884652048) (lf 128107668971721) (lf 8389238829) (lf 1597519)) (node (lf 26940786663433) (lf 8043744303020015894674) (lf 9445881521099734106302) (lf 26940786663433))))))
set_option maxRecDepth 524288 in
private def p2440743 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19da11cc2d70472050a482c26d04e619c6179867100fd18d6357863485bb0f6c139859c85af0b742dc82d688d311a423582da92070be418a490182da0c5247fc865011a09d418a48758b8a132c22288750c0123f628a85aa91f71694202851a8a47073c282852284ef09f413b4605869e23da301c6050b5a180a47cc5ed0b42102247bc3e7085523d6362808c91e7157c11648f182460512477c3ed0976109a308c6b70c22001a33cc6b50cf123b607180fa91d70f542ce48e981ba03ea286c5c30a1a1702473c43908760fec26b4825904a01fa472c41b083a0fd422a48e38b9e238624685ec91bf0ad415046918d220e2a46ec28d053d236e1eb836c91b310642df829e91af0a742df841891ab13fc28087f291a7121420548d18b42102a467c0e101ba1ff2466c04f11970f541b748bd8646149a455c4b90879219e0f38534907b038c15647f7869e14d23fac27b04ea0232344c17709c918662ea87b50bae1e3c06887c10fee219c2db86188c6318c403f46198682106a30bc5d50f6a1e3c068883d0f810b160b3813081a3175445580d10e6a16e4160c2b50535082e243840a81a322ac2dc80d1053d04ee07f80f90092229a068c8ab0baa082c3eb878f0f6a219c1d085db0efa1ecc2eb81b50c2e186415b86fb117a1a2438c80d1065e04ec3fa87d0827703341418177090e03fc07c840b03fe024c45385a50556069416082c5027522f62ea88ab056e1bec3c787b510ce17bc306830d0fa209c43a788bd11661c6245ec1771179186630c88aa917b121c2cd84e48d131ed43c788bc8c2f06d42ea820b0fae22ac3c787b510ce0e842ed877d0b9216e4104820305361ecc15b86fb050607a40f280490086229c15682f100fe18c430b86150d12001c06383eb017204642d584fb071523261f3840a841722ac2ea820b0f3a1e3c3da88670b6a0ce428f85270a8e06d40ec87db0e9e1f9e138889484171f9c2ea820b0fae22ac30687d107aa232439a88cb036a07643a782710412013c37d82b70c31232e46487350b7216d4293829906460adc1b7804f0df523262dc885183a62142463c1d9053d23161da85268fcf17543c787b510ce082c3eb88ab0bae16d42fc87f50fce0ecc3e887190a4e074c39a86190c360adc37d461b819a22ea30cc5b90535164e1ea84e48417082c455834b8b720a7a105c3270a260d7c45584010baa1e3c3da886707421ecc2eb81b501a2210c38c87db0fce082c2b9874f03ae01bc1a583b88417082c1e6859284170d7c10540d1917e146c06880c90b4a13ec27e80070812186423f861b0d171a2c1c5420b8a2622ac2dc829b053e082c2a748c387ce1022460c4db01f122fe28d85a5081922f63f385f8917705dc45b48b98646103a45bc04f01fd22ae2ea87668b2717543da85d70b6a16b44558369069a164a455c5b506460c9c45548b58a921482459c06f0295164e2a0853b04ca164a458c243021e22be10a82cc915b09a418748ab8a3e1f5a34bc1bb04111a3634b861f8716187c34648a980de0912453c28301ba038400386150c2e18c403f88a583d20bbc15548a3809e03ea450c33f0a49227e2ce83690b020d342a2489d844e090a44dc3d506d91fd62fc85f30bae1fd244cc5050b8e0d5c2a38540912f07b4155489583da080a449c1ed04092246235812e911f0a3414c419d833a0702338c6350d5e19c2446c3410829222e282833b0a8e1492444c1d5068a1492343c0a504b60232309c6130d0e0e2a443c16708da135a442c3e70851220e1b5809506d122062d185ec90ff0cec28f487d8b6a17da43dc609103521e6344838a90ef132c2e2860090eb16dc21b4873890a103a438c22305bd21be1fa841690db176c2f087dc909b0bd4426486185b60b7c0b0886090d7113408248698b76105a433c5d70bb20e7a432c2fb05fa0232431c48509c9218612f808c90bf141428f485d838e0a7a42dc1d90a4121660e382988be311d42f846838d5e1a0a42bc3570b8e10e242ac5cf0bd9214e2d682da90a30ad414c484f86761492426c2f70119212e12c81610119212619d883b0a4909de13b808c908f070c14c484585f20b6a421c4f90a3521061478298907f0fdc20b483d8be617e42eb87f6907716ec20c46458d72191241cc279039a0ad41064837839e152c1074835890e103a419c1cd0e911e0e3c1801a90631b3c3d0808c905f0f9c20640c387f2030a3b4c7690d8a006a416c44d021120ae0b3812e905316cc14d482780fe0e2c412c6310d721a22411c323083120862dd84110a49207e2538416903b12cc2fa481b8baa17ca40cc3f50871058e148829a8177058c05d80e8902f0fd421b4815896617da409c1ed0a6520461fa8432901f0fe420b480d892217b2405c03f01f9202603f80530c5e1adc31348078a66169c157480580d6091231bc6850c4b01fc3128636900712342704801835a07ea3ffc245048206a4117413d856a0c42088c00b002a077a033c13d0276019c08981110ffb001c03f86150d7218c23fdc0070c3618623fcc3fb08791fde24e84af073d1fd624c84a9073d1fce003838b0c321ad434547f185a209023f7c32708110e6e1cd801a8fdb18c43f5c6170c2a079400347e981c610aa3f3c4a1096a0e7a3f2c1f30b0e14ca3f1c4290b520ab2245c3d3091613923f0c47b097613823efc33b0829) (ReplayFast.packedGroup 6 0x3e410182eb0166093c12882c68aab095412982aa83371a6c136897d05160f9c1f584c50a2a2644021897d0d22184c33b819a8a2b07a4103419b8cd619244be82e103c6081c101804f03720ccc41a811b03350a2e136897d081a0e9c14586230a2a16ac14487fb0c221a2c33b85850b3a0f542b283328a2b09b42aa85148c47010c01482088aab078c28bc19f04050a2e0028001051616ac28ac55504da184c34586770a2e16741ea85150665145e136858704a6188c28b8202843725f4318821b0b4217442abc3a70c65086e31a869f0c6201fc33b8663130a262414189850c8a25f44c685a507ce13144c886330436010c07d80ff02ee046c2ab82cd059e0bac1548271040d086e322897d0c2a086c487861b066620d2487c11b0336243a4c8c3d30906137a4c6c97d0b560e9c2aa863293130014000828b13110e9e20583a7081911fe09b840a822b0fa408a847f131a11924b9c5c70a8e25ca4c7c2690405262e3048766931325f4318862113161854340804f11460f541b7836d07d6037c1928355131216aa4c6c3e908b6102a4c3c985018e033c4c38614930b25f44c2409d82f602720cdc289036e066c17582cc931701fc31886770c2a0fac205840d074e0cca325c64b02fd262627f8632813b012413983db0139261e14481b909fa23ec2d54985930a16a4144828b081a0cbc30a4985930e15944c288be930f06e40df861507d616ac28b840c930b0cb4319487d90fa149a4c1c1d7054126060ec852892ff15c4345497d87d211dc2054721801e1c824bdc17301f125e62a287ac92ef0f9c1054945801e25124acc75912b1082e066820a92eb0774450429983b20a624b9c3570a0a226429d826503f2069c290497184b616424b7c2e112db11dc241869092d70c8c1a6836892d31884340835292cf07b427c8534928f003c4a34965843a046c1674963809205ec07f4961809e082210bc2170a0206924afc043040925761f580dd0171253e007894e92b70fac20549598032005c00786b692af0a3c373495586520dba4a9c04901fd25461e98826929f005c00c8694929b013c1ea88b706de101c272494b836a0a7a4a4c019002e1ae24a3c019002e1da24a2c019002e1a9a4a1c04f11351c8600c8720928307a40f288ce927f0ca4207493d919e07a41358206927707940db82048c6f0efc31b83549273020c13f49378b86162c29d49358b6e105a48cc58b0a16158a3fec6750ff921e613c82bb061d21761118919003111a614a84690962048c00b85e305b50c1e16883070481214e21a84370b8e0d6a400c5070b811e3e14a829307311e361da841a8f17179439d82da8f13178416c47878bc221123c0c27504f61e023c2c5b310a5030e14a80c28f0715bc3974781909a023408f82d68eff16dc20c4753821a040c22180ec8a8716fc20d453f8a7e16bc2a1473b825a0e62390c0170d791c162df82930da70c6c20d401b8da6006a373c6d90dcd1ae635d86b88d6f1b0c35b46bd8d9e1e0a35ac6d10d691abe36b86ae8d4f1af435346a58daa1a92350c6db0d411a6635f86988d2b1b0434a439f8d9a0e7a33ac6cb0ce90c7601e831c8d8f00ec400435d878e0d721acc3c706b10d6e1e3835a8d1f1b343474355877e0d521a9c3bf06a50d461df8350873f1b1c1cf401980320e7a007c00f073d005e00b839e80371e1c00d46e78f1a006a35cc6e700351ade3a9801a8d6b1e1400d46af8f16006a353c70500351a963c4801a8d431e3c00d46998e42006a34ac73b00351a3e3c0801a8ceb1dfc00d43998732006a18ec31d00350c7e18f801a871f0e3c00d431b8636006a190c32100350b8633a82e08ce719d4339466b8cea19aa330c6750cc1196633a86588ca319d432846498cea1922321c6750c8518b633a862c87171a841c540078d42001a315c6a10c551876357861c8cf71abc33d46238d6a188a1f9c6b507e5195635a86548c7f1ad431f46818d6a1a02319c6b910f1185635c861480ff1adc03f462f8d6e1a62281c6a70a05188e352850287e71a541f9438b8d1e0e2a03fc62f00fd1886319807e800f1884003461d8c3a001a170c623000d019e17080668a4715242914859851e21722c4c3c30b1113161e084c489830f0426043dd877a0f72261c3c109851a1e1e5868687c70a3c42c434786360d1a031c03700c5018601b8060878b0f141f140ed807203b2074c03901d103ae01c80ea900309744004591879616420fcc03b03f107ee01d81fa89af0f2426b43ff863e0ffa1a4c31b06911446190851089ab0f2426a435d863a0d721acc31d06b10d6e18e835a91e7098447948878792221a05dc03901752426432860b099a180c48484f092670f342ce493189f214ca468c8d10bd924be30584cb09dd24b62e383570a7524ae1f380e3085118d631a807e9253038c15746158c2a001a493c32706d52496112823e924712e4303492189b2183a425c5cf123d0296052884a916322c40a3491f890a17b248ec11b05991aa600385030c4619d4354491b84460b6248cc5e305b1245e1c9822c922b0edc12048f58ede23d2489c22705b11fb63f6807e92231424293464b8c9601fa1b0c4df06c2109a487c1e5034920962d9843c8fcb0e2c3f28824921b01fc0be864b8c5e1adc325490b8b1617fa484c3cd087716042ce4435886a16c421d49078c26)) (q (ReplayFast.packedGroup 6 0x16ac19184f70a4e07644cb860b0e9d26e62e7894d05ca0b8c2b385eb081e102c2d483e907d61a4430986510cee26cc0abc04904e603ec0cc89a90c46055a4d9c9ad02fe26a40a888a29363054c0a782ce935b09b4325815302a203ec0ff82b09323144c242817302f615d42b3865d01ee03c414185130cba033c063895513560fa420489910cee0ccc16383d5113618c426f86150976066431b859703ce201a4c8c61100fe09b40cc465d92aa103c4be865c92ab0ef41e084de8cbb209c309826d058e19dc4d441e38a260b8c2e785750ace17ac0f18955129a0a0c06780c70a2626ac1f484091322013c07e8157033209b4139859b01c603841b685ab0a0218da0abc7fb0c22185432e86530382258413682730c6208740ab49918a260ccc2d58677132218424d5c69105c226860f289a105560abc136827302b2209a4aac40b12120fa433b8613129b1e9430587b283c717ac2b385750a26218c27084dd129a0f6c2ca859b120e033c063851312aa0fa425e8409135219dc308807f03c60864177825692ab033c06389550d21241e4be8907121126460d0819f130f081407982ae82af05640ab82ce8d53173c4c3856f0aea159c2f5899107d2102c06380cf01e20a0c15781e503da1aa42d5499193221e9c30986770d2205cc0bd82eb04da0b1c4d4840f018e033c07b819905c126a63118332930f15bc2f5898713231f2c30587d6921322dc48449878ace15d4431894d0b36261c1f4897d0812031c06783330cee268430849878f4e1a4430986771212031c067895593420b82484c0ff081e010c19948b98bd622e429348a78a0a151c29042eb8f4e209a06dc0db05d617e439942eb8e66182439a419b8b0614c206dc0db05d6066c3bd46978af21fec2c2c0430d2d15e60db81e50405093e15589410559086e32981c083371be43df87dd0336033438b814b0506093c10d80e11369093e36c87b104d209c418a89a90e99086e3b280cd0e2e052c03280cf018e1b643d887af13421fec145808f009202744328209040e1f3c18a81b503da07ac13f87d904b6170c1a585fe83371be40cd80e101f2054c14182ac83371be43df819b04e609b413487dd0f5e086c18a87cf05da0a0c155883d055a07fc3e38941125e132c22284f10f360f344aa419b8f7e1be43ee819b0f9e1be412787d50f9e1be43d787bf114e1d341418585114a15e22c2c6d90f62023c024890910ca03ec046831501c6096c3e384cb0c0515e62bc86210c62189433c8585130e192c08a85690c65261e2bc88b701fe010c1998569081a0fa431948a78db21ec43d781eb011e09ec18a82ed050620f444b82ad05561f1c3ec81e103d2250444c86370086188c1b5879a849f1b643d887af0ae61d340f5808f04f60c541768283055a0aac2e8894083d7242447f419b8eca25f412787dd0f5e26ac4c387d5033615442b4874d03b207aa2e8c043037e08222c2c5a10ba2174c1d38690833308240cc8206848f05dc07c40db85d61d9417586f90f7e1dec06d874d136e09c43d78247019a031c06787170296268403287fb051602744d6428b8506188445381e9055d091e3ee85790f5e182c3e7898712fa15a40cd40db85d61be43df877b136e036c3ea81d9048e1f743d7860b0f9e25f44c3826d049e07ac2a8819a848f033414f871705220a3c0a5806d0dcd07ae3ea87af130e0b1c3cd824f033617442c28247051625242d283390a4e14143ec81eb0a65066e319819a848f093c16387af0ba2091c145871707ce20d424381770c460ccc270862f8cee18bc26242478bbe091c36c87b10f5e174414583e507ce1f1c267847302421fd4402808c930f258c10d40db8ef626dc3d780db0aa226c413682730c6a18c434f87dd136e1ebc30587cf1322174c4c349918c6626441968483118613124d8c7dd0f5e182c3e789ab0ba60fa44be820b019e1c5c0a580650506268404e8987114e18c41568251055d036e3bd80db135a09cc13687af136e189431889b1074226cc34885d1130d26c63d7894908b226c24dbc0e1050626d617882ac936309cc13686310ae315942b8863281b71dec4d889ad0ef6036c4d9c3e9041622cc38b49b19292116406d89ad8f9e182c3ee40db935605cc06d89ad0f5e15941018209008615c434881e505c1036e06380db01f126be3558588935b01cc03c87af037e06e414182f1119e0ab24d5c7af135615941018209009215c431981e90c6126ae3d781bf037214662b885650a321a4417083eb018e10324a4c7b10032003c00b86e685d70bac4a485f8935301ac43249498c121f02390c7a10e411bb62ec85d70dda003c4a449a7809205d407f49a584d20c524d1c0d10be926860f28285055e03cc103499f82b203e24a4c6ed0bae17644a4417982f213924cec1c7115200624cdc6090df526661018021040d265e3a381d90f9526560278204932711dc270498d8a0214d24c4c291053d261625e84e0921f182430687d08cd70ef41e1859c8cc719e41994645863e0c842e0455584da094428c820289bb0ef41e084e285d703442fb424f89060ea4207419b858e09b44be819b0b46167c2d0840d074e188c34886130cee0ccc12782e10a3208640f181a4858f09b402783d5040e094c2ce424f92fa0e9c30986770d2219ac136840d0c46082c20583330aaa167426e85190ae6) (q (ReplayFast.packedGroup 6 0x17ae149891a8b970a5409182da8ab306b411640bd817a03b228bc77f076624d228ac043019603fa22ec3ed07de1fca167c285050e1852165c0e305610a2e2c685fe84cb103c4be8325104d094e13281f8834707640ee81cb034507fe14d82a105220a3c0ec81eb83ba1a520d1c1630d29053e1ed817b10c504762ac85aa82370bc4177862081b701c40a540658f4a209a001c0030ea2000c372806501b6046c08e413b8922234208ec14f0ee21db43b786c5034616842e585cd0bd21df447c840b0276009c06680c70d221c0c170814b028a065c03589b3023a23fa0d1c7710bda12143ba84910e061dbc362856f0eee07640a8877d10ca26940f5415184f6201208dc00301b6046c0a7c5770e71046e372811b0ee104ee2bd83a90eee2704207411b8eda15d408d8703019a12444d3840b0b4a0fa42b785670d161ddc33c81d911722424282816f0fca1de208dc57504621db409982e90cce17ac2b785670eee187c0ec83e91376102a001c0db00ca000c3ac86c30aee1cdc3b382bd02330c4c18c827b10c9000e06d800302361bba05cc15102b61382001c06501b6000c2b785770f761d0c0ec80b9053e16f4148828f0a4e1af4018801d067e052c12287930e1a09a402780c5139102e62bb87430ade1eec0ec85750ace173c0d185ed05ca02e408c804904e603ec07f820701ba038c04c81e103da272c3db87bd0c46141445385c7113e1e4a08cc7b9136e0a0c3cf814f0232192c4e881e913310466141879f01fe03e4021804f01b2038c12787930f6e1f041768874817326dc141879f12c6145409d80b904d207fc18a80e301ea0bb408c82aa8173258c4db82830f3e094c05c80fb040e038c08c42538332079407a82ae834715dc3a185750ace1e7c36787a10bd6094c3dc81a3011e09cc0f587c08347094c4db82830b9e1454240845d08be053c2d582cb03460bbc3254253936e11e44b18514834703fc07c804301ba0a2c4a08516829f09a40a7831501fe0bb4021824e82af010c07d414f84da07fc070864a8007036c0328002822f094c126820280e7173c172880c8007173c2b3856f0aee15d400180cd018e033c03989cb022e0eec36587090cd61cfc0a5826900d60c544328906822f033c063814f07d2102414582890b5606840d1819f040a080c027826904da0ccc18a867705da01fc08b82ce829f033c4e240738b9e000c2bb80cd019e031c2ba856f0ace17ac242847d11622682001c5750aee15bc2b385cf00e617b432e840b081e0b942d483e907d60c8c0a78613000619dc0ab414f8e7e1e9c4df807983b2149a001c40f0c660e2c309864d0cbe19dc484817f00f2273c4d8833300060872039c5750aee15bc2b385cf0bd61244242847d11620e2c30f814f0cbe195c323807500e601241398199041208740e0891d0c461032458c3c10f4a1c24335873f0f4e26fc3d9892b04d20764293852105061e8c45888a900620d1c1bd892e829f18cc4c889d30c9a10340bf85a902a6053c16549d58b1216724e9c6330c9a26444e9804302fe054407d49d38c66184c4c8864d0cee05fc4e78332938b274414189c5104d2746141807d13a1229614188a493a30bbc12749cf9146054445b49cd8b4a14d24e5c04904e627260cc89c78412086e308821a938b0bc4127499181fe22dc4c849bf87860efc27b85050a621eaa4dec68b09fa1fea48ec5a907d62472032c0650ea20194372877101b626fc2b785770eee1ce40ec89bb11a212144de49c38552081a4e0c1d9137526fe2f585670ade15dc2ba87770e7207644dd865d137b1dd4305877c9377033414f870305220a3c4d949b987d60a1c2d549b38ed226b6036814a80cb036c03286ef02361b8a163c32f037e22fa08dc5cf058e17b42bb856f09221b8437a811b0db90b1e17182e50dc21b742b786f5023707640a5829f00da0a4414786b880cb036c08d875b0b9e01942f68485013901962e785750bce0b8c17287370e02159c2b785eb00ca02763af860b0ecd01963ac86c30eae136432e860f018e033c0a5814500ca01ac036806f021e027443289ad08b20fa42328959081212e425e84bb0bba1d742e286070b1a023408e86b7032e185430886310cee0b1c19949ad8cba033c063875713431a441708289134126ae1418896920f1c643eb874f02960764036829f05220a3c350468d87d2102208dc0db023615dc2b787430f760764150829f061616f4148828f048a149c01886bc8c9305cc07080fc87e3149c3c98323009e0daa08cc1ed03d21ef431b88a711361e4a05cc283008603d414583f1023202e228ac283120e209c24ac26d0a2904ee141879f09c2139407f813b0b36241c0f284610406067c2d541ff81f607fc15741e38d1a125209dc0ff00861e7c09d411b8b9e15d40f1856f0bda15dc2b38491090a11f408d80c7019e0a0c4a689aa823726e44a686130cee1a4432489ad137626cc00080430c46266407d840d02a216a408d82a9059526ce32c865113660b824ddc289120e06624d6c273135926ce00283eb038210344d9833304e625824dcc8b701fe25344c8c0430c2619dc199840d0b52241e0248043049e0bc417788268d53013c1b6428b8506093c17887fb051519764aa8963120e05cc32e41e385c6173c2ba86a90a26078c4c8894d1372031c06782830ace17ac4d583e90812) (ReplayFast.packedGroup 6 0x62052c08b01491d0604588fe8e4f022c43246cf8116239a366c08b10c11a3e045884c811b022c04642cd859a0d52330c143029611ac09843cb80de24540a543c988821f7a1e3c031118a0d1a1ddc33b08390e5e3df87170962127c4a4439589661274257870a871b02542ce417987b605e2166c2e10d0908761468298816f1654431408b8116211c3ac408b81161c9a030c061041902ce1a7842681172a6c3ac8a87011623743ac408b878e1ec454d8759078e1dbc05982e30e822a3c1c68395072e0b94385808b016e0034036822f048502de3ac8a9b0d1e0a3c46340b38ede0f1c3ac8a9b0ade15dc3d48741152a02dc059801d0d1e0a3c14f40b7878e15dc3a08a9b0ade1ea454a876f05061d64045839707920f2c0cb81e5045e0aac11f87b505da180c18581fe81670f1c2e785770e822a6c2b787a9152a15d42f685670eb21b341dd86cf0f4211f434587fb078e173c2bb856f0aea159c452828307761a441c58661043a0b3405b80b30b560abc0f6850295371d641e3856f0aee1ea43a081d913112a263f682ae950f0f1c54785770e811ec62b787a8878f0e541cb83c9071a0f2c3d883c7128e2a243da4a33860a223a3c5c78b05b51eb614686b4878f1ec41418a87112e0aac3d687b50c120f1c5194a8787920f2c1768a870f6904e609c813509c12a660c5830e88ff04d423f4a97839607741fc831e834b13f40d241ad835a07e254ac1db03921a3a549c1d911b92a460f682b0908f0ad40b188df108e07443474979839a237a1e3c5ad0b6a0f1c1e581e103da25e2547c1c703ae1a3a546c0ad055d2a2e14380dd055d28ce2e18a3295130be4543c6090c052a162b787d2950703d41034a818a9e150253fc3e70fd129f62d382aa90bb004c111885d0f020902438c4b102952176009800d10e201bc42e801300d6213253dc3370962105246dc04d11b529e60a28149013e01c253bc28d053529d62ec85f690e3049c2f2878f10e1244e1468912858f033c163495b818e256a539c59509bd29c60da82a08f130be43c44a6f85ea0b5a4d1c4ad134529b61a2854294d70d6c21e4a6983960a7a533c543053d299602480fc94c7087c11e4a618bca049c16d4a5f8c06171426a439b806e0a840b1802b07362976147829a94b7071c0eb86e694b3049c0a4451f8b76147a502c0491409289602588da92bb031c4ae412d802204b24efc03b007a14fa1b0c3ed06c1137626e8a2492a30ef44a845d38782277a08ac5d3022928763d9882690bb0a4c42e48e385ca238a4ecc26d13b124b61718a1c8513151c49642178512085a4aec28712b91c1614a8704825b179409649198bba246249bc50b126d253e3a0894e928f1dbc4a34539807614e24ffc28d13fd0d7601e835c86b700f41ad49258392249252bc5ad0b5e097c133856294ab052c0a2806d02461a821dcc7b5001e0ee20cdc3e907d60b84342869106a2066a4fcc049008627e2529c4750811294611382de949f0cec20c424781c6091a526c3d506d128de0f689f687731ed400c80170d410eb61d683c4801701a40058033005608dc16d80a907720504097478b85ea0b7c0d4822c825b04b414a801500160e743c58a3705bd292e1a789bb937610aa21bc5af0a410dce21e8373086d29262a5851e90fb0d14293887d0a0e1274257800e901b15244064359807a0d62523c1230291291627c87f69487070c0e8831e9483106420b83b3069128fe148829c947b05dc24684e4939b27342154a3b838607443504847851e211a51cc8f30c0d25162ed8944946f097c1164a3585221a82519c3cb079217f2518c44d083928be26485df0c0114e629c835a945b12444644945851a0b6a385c70b128928ae46985a11172247a420c1cb10811fe614886b5856e0a6a18ec3990d6a0c7401c85c50ff126f627d89bc944f170c51349e38902278a514c135027213921b0c4bb06c10cc630886770661289e2c782fb0bfd289612584e509c2026c0ae8620849b09341248532944306345104a238b4210a2510c1830119287e0a28143076e01c2496c5051132094c4964a1d8fca1d4250dc0950122138a50cc9cd084d285e0908472942b225c509c1ed0b4e14ca508c0cd1191283e39c8a0d8afa1dda505c34f0859282634d84c0940f038c07e8153107928160bd80fc8fdb07a43f64a0382d603a2500c2af0a6a03641a6843893ef038c1a789f693ff0a3c148876893fb079415749fb890a13824fcc2cf0c6127de15789f58b5210aa4f9c56b03721fca4f8c5b70c011816071860493df03ec4f6c0c7019e18524f5c0c701f5270e4e180fc93d30b3c15749e78b6210624f2c47913c717342f649e18bda0eac23c868a93bf12fc25d882693bb11d420549db8646106a401c177100527662c3859c93af0d3c1b649d383b21b124e8c4750bd9273e1ea84e293970d3c29b49c987ce109a4bfc56512fd2716103803f0215270606c84349377169429849b38a1617024d8c49d082d268619e841892a30f6c4a8499181c620f42d48428925f16a4127491d831a246e13e8318920f07b449448b184e2258244fc3b30a511b1614e88d705220a3c362480d8a0a1502402c5bf082d1f960e988de8eff110420c4709889a1062367c29f0b7a0a4414785270d8b0d1418d465d855e0aac30e81590c82039a32bc6150cfe0d422acc25d0ab1)))) (q (q (ReplayFast.packedGroup 6 0x1774430493d927624f2586cb0d0bd92a3e1a78a8e9433009c199409b82f60124272809b04110f3e0f6834f14321fdc4778537097e169c28084ff14fa0abc12a80e5079d22d628288b4858b11b41624b4b84da09cc31a43cf91b6209c31883cf0c2a011c1b64b49868a077456b852695db18245764b47855e0aac0ac80e690cb0cf419b8864851717741454b458eca0b943804b438e92210c3a5404d809a2d061398206967f173c2d54b3d81c60f9c215892b055e20f40f281ed03d205744b48353009227bc33f4b3b850626dc544493f819e24fa59cc1ed152224c4157825513f12a3e07189f513762a3c2164b0b8bc62c2a59bc27304da209a59ac5e105b22c842ff4ac78bc61702164c28305560b240f08ac6926724cc1c04b338f42087c53740b18b2e2252057c0f901fa007c06b80b1015e16aa592c5e10b96048c5924a818b862a02564c03915912cbe0ee8b329537112420b48e7828a052c597802f11cd288620d8a2115361702599c1cb063d15b62b5856d0e91283e2f685cf141d2cc6233841a936717744d94b2f87f20fdc0984b2d889604323fac1530fe92cae1fa843f103d2ca607187c694b3127c52c4a9d88322a7420b4b278ade1eea4f0c87d0a4d22ae45589ce8b9b1a2c2e689e0964b0bfc11682de913b022c53a889d13821a82591c7ff00d6023250bc4d1142d2b8e255849b073d28b657184c0890703345164373887a0dcc1ad432d89060cb2588c3fb099e2c42590c55f04c21642322c39f0c892c7e1f4840a8c8b005c3224b1d8e2e12ac3e74b1b836a25824cfc153133d06864f682cf034216aa535c7a3104d21d626585ad0b6e21d45354b1993921e8a415c46d10552c1e0d488f293e7077414f43ff8bc229842e585ff05b20ffc47981b10b8106860d082ae83ef173423e8b06836707dc0d949bd8d1a26f44f9851a95f30ed457c468d88fa1a3258bc01100121ae258ac2ab055a07cc0f888ce96270a0c41e4a378e1e28dc38a4b11887a02ec2394b0f8962106a586c4790aff15fc2b686909003178c4004b0b8bca21f24fac0e313e9296e52d874c93eb27d441e432b86560daa019c033063514462b081b10a212b060608ac08c8b003c00c86449613070c1504b0787d21192581c5491605066e1f3819a80170e440054b058392244240ec5d5103917be2ea85ee8017020c0054a5581162952001c1fd000529d62508a74893b129424e4aab8b8a2aaa2f7c5ef0c2d242e2e1890a950f170c5434349856e0a8212ec3b5069106b612e81ac9607141455043a58b3a0e941ee4b01859e0ab2366c6cd0ef12bfe25485f895fb075c46e46cd851a1c54366874a94f717942e54a47809e081a366c08b14f623740eb86af02462bf4523814500de01ac36685e513812bf624d84ab138327042f1801695f7058c0e14acb87ce02ca0e8c1d31595070e57d81cd0386074434a4afb8e36075c0e3869895f300c41a34ae9819e2ba257bc1e913f12bd6148869495e70b3c1274af1851a0b62577c2510a651a4e316869295db176c2fa4aeb943603f2574c04301fd0cb6196840e95cf120c1e984e495cb141c29044b5896a17da314c6150c52014a571c2e10d452b864208adf8d422a5e0ee82a09477058c51d82a091170cec54b888a95bb0cec46c8a97952e106256dc1b511b92b6656c88f693ab1aac4ea4ad98cfe0d4a56bc5bd05392b56283852693630fdc4d8426384c60b62129c40704a52aee0b18abb0541094e129851a95a729041504a19869e28620b2c2d902ca0b7a553c32706d129461f383eb01cd05960b2812e93830a540918a51002d22762ed85f7094212d403681db113a003a4b7c1ed0a6e201c1a689c0926307b449848e7810601c242dc1bf154d01464cc805089fb072c0ee86ae893b127447344fb8a8e141442d434980620d22129c4fd09f625ba069c61d0c76034a0d3c5410a76069c1294ad183ae0a7a567c2ab055a03943f64aa7865e146a235c06d0296050c01a846b154d2b363a483270e792b2e0ee81cb0d3129065208033083113763fd84dc959300dc0844ac7842a06ca562c04d06dd2b0e0ac8428958311bc1ff487f8a8e21fa55fc3ef015a10aa55ec1c303a2006a55dc1c303a21af255cc4430eb91b4e18f86d28c9f193c0be4ab7896a0ee255ac66102ca050a4b4c3bf12d12ace03686bc8c73184431c4a5394a617da456c103007e22b41034ab188ea1382557c34508312ab62698600921717744854aab8bbe133c3034aa98bc2172a553c3b3096d2a961a28aa383b6149a0c8c191030a023202dc05b02192a860e78520953f003c00b80190d492a7624f887c8d63001c3584a9b8bbe21f254ac80110f92a3e17685810972180a0c4c05b03120432543c58b0a16151253dc01100121aba510c5dd1001239e25788e6872b10041ca839690ff141443f4a0387ea110453d499d895e12741dc48ff87fa1702473c017001e006400d487d868a0d041cf8865802e006418d4861802e006400786ae903b182440e485d868214a2426c4a50be9211e01c803d08711fd60ac80fc83f3069c0fc47b5940610ca3d8c4e508b613122f7c0d10bde24d43e043c987ea0f22045c08b10b909de04582768f53022c43e47a18116288208cc08b02311e06045899c801f022c00740178116005a234c08b08d11dbe04587f48eb3022c3c040198116) (q (ReplayFast.packedGroup 6 0x24008801b08ea021c04086a10c02182436c8485106215dc20b86950b7e1eac36146cf88ea004c004801100361f4c35e84850db21b3c3e6c7cd108d1f4e01e803910321f362e286da8f8b11d404380850102038c3e280f91062136c21483e5082d1b3e042803d007216c42db86f70d9d1f1649580e311811ef6070897a8f131e2436147ab918e1e662b786d48f130adc56447638bc217fc300876311e60b6416b829510551d8e00a829310560b6a0fac2ef03e905fe0bf87628ef318dc4a147318baa1bda38ac05f0576084a37bc6090be9183e18c831304f61a3a2a8c7a11666087c09f824089fb0fd4221841689a30e4452c8127005e29e20bfc4d102fe1f6430487da82ff2114268817f09fa179c30782b70dee1f342a8830b060a1cc422c88610ade1f4c0ec823f115209145908715118a200c2d785b512451cc63c484fd056a1cc445287788f13159c0bf84fd056e1bdc3e682b50e621eac3a589b70ef31de45498a848e9725442ba8633166e27522a8c4fd09a20c1415b86f702fe1f341c985510fb618245a687d90f121f142bb874b0f3225444db87fe8f3305fc3e684d10fb618243ec87890aee1d2c1ea87990ade1f4c0ec85070a4e0c8c19d868d0f791f1627e82b50e6222940f4826d0ef22b6c101478989fa13443ed86090fb20ad43988393169a0c142bb874b0f8a1e2445287ff92261de23e2c4fd09a21f6c30487d902fe1f342bb874b07262d34185830508f2137c25c84bb0ade1f143e985c503b2181c2af823e8f1313f415a873109a21f6c30487d9056e1bdc2bb874b0aa20c2c3d585750ade18cc3e986ab03b2162411f859d044e2cdc4db87788d9b09c42c246af805602a2268c4fd056e05fc3e683a30fb2134438a88e30ef20a3435746b38f120be42af86028d5f1f3437b871511c61de4366880289a30e8c3ec8b530ffe13f415b86f702fe1f341d187d9056a1cc43d586d70ef226dc45285770e961f6c5a688770d5e0c54134876f09a2154435987c50b8a2ab2359c0e3140a1894359858911d616744b488ef12a11346430897109a2180a357c87709fa0adc37b87790fb626dc3ff86d702da1e8445987c501c61aba459cb4d0b8a0a2c30084cf10c121de3ff84fd056e1bdc15a873102fe1f341d187d90ef21f6c5a685770e9622944db82830dae0bb4181883d0f8a1c9c43b85c500d605441208297169e158447f48778ef2173c3d586d706061c9c17e82fb011e2c8c312874b05c62c323ffc3a30fb21ffc422c5770e951ffe0bf8391108a1f6c43b839309fa01bc459830305f61ffa459c393108a01bc4a587db1166180a4a5cb2112e20902459c8b309fa0ad439882b70dee05fc3e683a30fb20e4442287db10ee1de445289b70dae12e4269876f062a22a40b681d909c2138c3e984790aca2542459c4fd056e1bdc0bf8391108a1f6c43b8779136e0e4c15a87c501c61abc0b6831512e2180c25c84d51256022404187bd04fe12c44594877851a1e2417c8787166a2c8408f8a5e90eb0c8c466484589fa0adc37b817f0f9a0e8c3ec871511c6200c3bc828d0d9b1f6c25c878905f22c84301462f851a1e22311c28d024e21121d1c6170be505fe0bf862f0fb1044e089895c82ff13f415b86f702fe036407187c507460bb43ed85c50c16132c43a8600874721dc38a84fd056e1bdc0bf80e30f8a2cac3de82b50e6213640c78b55074615d43118ae901ba1b3413980490332082430881b50ca6237400184750bda08d42b781c08d9b1eac5ac824e8c4713f415b86f701ba0ad439887ab01e203d431184950c95188e3de84fd056a1cc415b86f70f5609cc0cc85770ade159c3a587d31526000c23a840f163e188c3f9417f96aa21dc27e82b50e62136415b86f70f562d6c357817f107a0ac414081e913f2192c139894b04111abe27e82b50e620adc37b80f901fa013c024801f13d22afc544417f96aa21dc38a818f09fa0ad439884d9056e1bdc3d5817f0f7a129c36682510c9609cc0248209036a15dc14f874b05220a3c4d686ae8d9b13f415a8731055e0a04141829f0d9a06d44d7c271040505fe5ae82af050a26bc03a826d02fe2664167864c96bb09440f289ae96b72d5443b871509fa0ad439884d9056e1bdc3d587c516561ef45ad8b59055e09440f28b5d0c9609cc024820901f6033c06385770ade086a5aec0f901fa2ba402480c70fd926be32582730092026407d859d13da159c4d74b5b8f8a0ab45acc2830ef220d43ed4b5781c203e44cf81550fc52d5627e82b70dee26dc43b85770d9921de27e82b50e620adc37b87ab0dae21dc3e280e309061ef445180c501962994544816f01fa013c3cc844915ba2a12532c17514c92a2627e82b70dee038c15a87310f561fb415782810b520b3c2158631053e27a41368b1a9147038c4d38aff114603ec02189e9085616a41f78a8893d30d4c4b4867f03d227a243bc8770ef22d4e2bb856f0e962a4c3e94aff81c205bc07c487787460b9403985ed0f7a11d41fa843f082d20d617c85e110690e8e2e483a30fb620d630588768d13092431b462f8c1a2bfc2f985d90bae21821d1c5cf0ef20be43ed4367890e033407f80f9106a25f4270868906ce038401183a30c5e0cca5a8c5c50bfd13f6150816309fa2d3c3e985730e951a262438688909b18344264b4f83ae071c3574b4d8bbe) (ReplayFast.packedGroup 6 0xf401c847509c212e421e85b30b8e0a7c14d817f036a0ad435f8249809e224a108c1d10da9077e027896111261a24102405380421b440098b17025e0024008801b010200f401c816d02ee1a9c02980f50d86084422b83f5076a077c24f814b11ca0514038825d08da209446341df82da004c58b80090022006c0bb86a7025e115c1da80210da2077c35f86c9010a0e7c21084130876198446e81b512c2081412483ec887712cc36c8009010201c43cc81d915a910861da808501020024008814b11ca0514038825d152604c21dac4b102960ed447242118d86004c58b805301ea03c406e80090022006c0b9817b00421b44097803b0d960d7c22086bd12fa084435f842108761b5c44c86d5058e06e43f6824f119e092c103443b8d96225c0f6820704961894318868506a214d42d284ff0aad108601d86cb040a07b44a086d7058e226436a4211806e00ec41c86c1056a10ec10881d3084110ee2a584218ae61b52029c013162e008409782ad055e094402984570d860fb636886c900120044009801b02ee1a9c0b9817b02da077c35f81ed0ef1077e1fa8081007a00ec01b80090072004441c82b5143e29dc14d82c51049014e00980090022006c58b80210da204bc22086bd00a61b64009801100121af4057c6a101a218242f9405382f61b2c0b982510c6200ec01b801300120044242895b00a6212c17186c30d2a20e435f81e50fda27b40ab405382e61b2c0bd82510ce1008600980090022006c58b812f083e1154350835f08a2038c04380850102077c02987e9085212fc01080fd02da05ec0bb86a7015e1afc36181a105020a0c14f87ab11ea188c317839f045a08ec43841a181c620f4157825103da25a2057c17b097612fc07181a1015e15fc15740af810e021404080ae8343021c0428081107a02be14186c311ea025615a8a768043004c004801100362c5c071812f083e11542288053085212ec25f87e903be1a8420081a1107a0ac42d185a7050a0a1c21086bf07da00843fe861d02f6025431d84e5015e11d424686f70db10fb61af81f30dae0d4c2e1868107d910863658af68343004c004801100362c5c071812f083e11542288053085212ec25f87e90d420d7c0d086d706a6170c34083ed0d7e281402189e887db00f401d86cb0cdd068600980090022006c58b80e3025e107c22a845100a610a425f87e90d960fb436a8b3909f21afc01081a106be1b2c128852f1012024c1c643ed80262c5c071812f083e115422880090022006c02987e9085212fc1af803d006e1b2c19d83ed04a214bc29681ed0d7e00842a58809012624ca1f6c0130012004400d81a1855e201c1428287050609540d0405380260024008801b03be1a841af80e3083e0f942d483ef07da20f415782ed0bde12fc210805302f603e407e801f01260254272843b02fe07c436589bb0aa60eac22e443b825e10ec26d405384a21b2c03f86270afe03e407e801f0fda014a2bfc6cb04a21894009800900221a8401d803702ee1a9c40e86d90afe1b0c34a88390d7e07b42b3874a8bdf16a441e80e3055e09441f683ef0b4a004c004801100361a841af842d0bde07b40f886bf0ed218a43fe802101f6009401387888043008401187898a361b0c3f286d48c53267c3fa801f0c511da60bd8aea8bdf0d7c00980090022006c01e803b0d961b5c1a985c30d0217bc35f866f901a25fc36a45ef8d021a1412886cb140a079431082e100861fd226dc5c3010a181c4ef84d506f62cc20efc1df0db616dc0098009002217542f085df0db21da41cf88e3066e2c3c353412f80260024008803d0072136c09785b90b6e16b42e484390da2077c35085ef0bc2177c36c8769073e17b414182e30a2e1b0c34a86bd118e0f9c46188fd0da9077e2ee86da825f04bc36886c300120044009801b0f122c5c26d803d007210d425c84e102ee1a9c0b9817b02da021436581df0b8a206421c86bd0b7e0f944ad829b053e102420582b5036a009c07b86bf0fda08120efc88709ae119c0a2412f825e1b0a0d0c6cb0ce20bcc0bd866f01f203f400f87fa825f1b6c0408087010a068441880130f122c5c07184db0012004400d803d007621ec36c812f0d4e077c258849f073e2a1c0bf87ab050227fc15785cf03da17b435f82e312f21a523d5c03d00762a1c0bf829b053e0ad40da86bf03da080c2cb880683bf00f401d8013001221a420e84170b7e0f942d8829b053e1fa43d582b503be0eec28e86c90a820d3c0bf412f810e02140408009002204cc47188f513fe0be416d812f112220fa0d0c0130f122c5c07184db0012004400d8977119224ac1f384bf09761a840d0887b0db1068606380cf0d961f1415682af04a2053c0d086708fa716cc2e1829b02fe0ad40f686be8f8b1b2c142828311021fec170857f0d9f199417441a1819e1b2c17785cf034218c226dc0130f122c5c0048011003611d436786d10f8a1f6c26d87d30b62105c3ec44db80260024008801b0da2038c23a8087010a020441e8991050a0a1c14184db0d421b0c47a80fd003e187431d87ff1062035c41f8133091a04bc36c82f912891ffe23a80130012004400d848515da1b623edc4750026002400889350d7a121406886d88fa7004c0048011003611d43e9883f0fb31af424286d90bea182435047d380261b3c04284d505da))) (q (ReplayFast.packedGroup 6 0x2c0c0bf450d911605fa0d3c1a702fd13ee27d817e8a17242c0bf4505950e05fa26dc87f02fd1306513817e88c7217c0bf4289851205fa22ec8a702fd114648c817e887724dc0bf443592e605fa217c52302fd1086286817e882722640bf43ed90ae05fa1abc35702fd0f162c7817e876b162c0bf43b18b8605fa1cfc5c702fd0d762a4817e86b7151c0bf431d8a561b1a108c52b0b2107ee29581fa841715140bf41318a7e05fa043c53d02fd02162a0817e810314ec0bf40718a1605fa029c50502fd00f6295835c807714ac1ad40398a56153201bc2f90bc22d42010c28d0f0d004e18a831304f20af2008c47d163d00263618081010e021401c88310042002436c860d0c2e2132004c0530da2004c01b80210102021c042803910620e7c58b80e30012004401e84b90076129c0c7814500e20afc1418131107a0abc35085df05da1f4c305860080e300840408087010a00e4418803b11ea01c431786da807700f402986d1002600dc0108081010e021401c8831073e2c5c07184d900120044353820b0076168c231883d055e057412884c105e619cc351403b8012004400986a704160214040808711ea00ec173869515261e6201dc0850102021c10588f500a61b440098037004200e4418839f162e038c01d86cb001200444f185ed092615dc34a88390d7e2a4c36a856b0422031406587f3050a27f2108c0e30d96228c07d8b571671082e01084d9002600dc0408087010a00e4418839f162e014c36880e3007a00ec365800900220a0c17285cf136e0abc35089e30bda0c742608475092607b434d82110d7e18cc2df883910a215b201ec0530da2004c01b80210102021c042803910620e7c58b80e3085216a415787e305da0f9436d860b007a00ec105881f094e063c0a584490422106c3e986d704ba28bc543887c8417014c3688013006e00840408087010a00e4418839f162e038c21483e50db6002400886a704160a0c17285cf0bda0c7423a8210863b014c3688283002600dc0108081010e021401c8831073e2c5c41e82ed0c1600f401d800900221b5c54385c3145e15dc2b7831d0d2a1b542de81d913c10e7e0c982b716590c760098009002215dc2b78695118e1b52108c0210c16014c3688081010e021401c8831006e004c108831d165a0c4c58b82ed10790c7600982b7056a2c5c48386be8423008430580530da202040438085007220c40098193162e2a3c54d86c88417002400880210c16021c042808111ea27fc2f082f90c5e1e1c4158601015f180c2e18b2080e3021c04080130012129c0c788dd029608ec48b807080a702040438085007220c401083f5087e1f3201cc02100a6004c0048011015e1a9c0c786d1010a020401e8013001200e400886a10996171441a8435073e0c7421e8445026216fc3648145143e11d446387ef0da902be01080530da202140408087015e23d441a86da815f01cc05786d8825f0ec41e24053883e100401080130012004402986a7031e082c58b892b097204bc1da86d90d42182c27784f108a60dfc1af8210876b18344d14211925612e4364801300120044350860b09de13c41ba8013001200442bb856f0d2a260436a412f8042014c009800900221a9c1058b1715c600f401d812f0c0a1b5c54386da825f0084029801300120044353820b162e2b8c071812f0daa1f9435f8b3d05021eac350412f8042014c009800900221a9c256856f0db1035e3fd86ce80a7014c35d8021032600dc01c812e80a70f9c066848301ae102a010c6c300260044004801b042200844ff88e300a61b62010c6b500410e7e01e803907ca0f9c21086d08423002400880130d4e0084105c18b006e00e4361812f856e040a04dc20301260812029c87b0d41008609780130012004400d8087010a020401e8039162e00843688053050216a414186c311ea1a842e285e10136082c41883f5088210f42e084b9099e084436c88030d4e237431783ed0ac205b41da839e842300443c3881d1055082e20588d301af11d422886d881370214040808700a60a0c47a80130012004435085e100421b442e286c3050e0a142d485a305022c5c097801b0136110435e820b019e1a9c3fd862f05f2298433280d7085e02bc30386d911e6247c11882e881af0a1c14280cf0ff619942d4820b0506168c14080090022004c35380870b8215841cf822d046212d4174891f0db1026e0428081010e014c14188f50026002400886a10bc2008436885c50d860a1c14285a705022c5c097801b007a00e4364845708020fd421e85c10972026c30e863b01ae05dc4e7409b804a009c04d86d70a0a146c36a409b804e084446e40538d86004c004801100362c5c20986bd00a60084368803d0d9600e422e86d9090a27ec4ad84b90d42171421e85bf07ca102c067829f053606d415a86bf0136093c0ae843a88bb004c004801108261af4057c0130012004405744518026002400886a101a21bda21dc7ed130d10862e2843c88271b0c01086d1025e1104364805307da104c2d9829e88270fd400980090022006c01e803911550fb61f680130012004400d8b1700421b4409784410d920fd401e8039082622aa108c1b5002209244218210882706d400885ad0b8e05fc12481d103861b542be85f70db10fb600980090022006c58b80210da204bc22086c907ea) (q (ReplayFast.packedGroup 6 0x1dc58a467580ee2bca338c077159d199603b890c833701dc0cd464b80ee27e231dc07712d918d603b87ec8c6701dc497463180ee19c2132c07704c9146603b8518823701dc08d462980ee192a127c077049d078e03b81e28ae301dc2b8462580ee209a1c5c0770715184e03b86128c3f01dc30f462180ee18ca298c0770d21147e03b862489e701dc31a44eb80ee18c203fc07700fd12be03b894088e301dc345446f80ee1882213c07712090fee03b88d4878701dc467406780ee019a1e0c33914910efe48786c08713022449c4387895e106a153c5a7054e14d21c2c5a7054e1fda175c46f08e2170203ec9250f0101ee0e9883280f312144684077884e1e7c31d83bf0782109c3cf8b190d960f0c3c8807700f21c9203bc38900ee01f41c2838700f6109c3cf86650a3e0baa1e1c4450a620ef403c872507f615343d9407980f20f0c1df862887f714c4222875709e61ebc09e873f0f66171430085c90bba177c2f086750eda0f7c17189d109d50ef61f08195003501e6362805307f61e443ab84f30f5e0efc1de83690aee0c8c03c873e8a3f1b243ab43fb8f660e2403b807d00f60e141c386bf14d60d5c1cf84270f3e0d6c27987af08761a8c22284cb0866147c1fd83390ce91afe21386bf0f3d19ae0e98a3e8c7713cc35187ae8a63253427987af084e1a8c3cf44278d8a18ec29883c1077e0ef426f847508360f941fa84270f4518ee1df83bd06460cec31d4531929a13cc3d785310ade1e9a298c66b0eae1b1c3c8850d0d9614c43d146c78eae13cc3d786c703b215dc39f46cb89961eca364c1d30d8f0efc1de89bf117a0da2361c3f7092e105a335c3c1077e1b0c3d1866b08961a3c375466b8f661b0c36287a30eae0f041df83bd0cd614343c8842706d20f94411466b8d8a1d5c27987af0cd615dc134873f03b208fc122853f0c0615340ca80a100351b1636287a68a1b112428646c38d8617143d946c3887e0fd41c48387070a01f403d807710221b0c01d86c5149e0baa362c4f30ade1eba361c43f07ea0d5c3c8841906461b0a2a2c3570a89029e27780a709d51b0e1df83bd06d11b0625485f88a630f041df85308d7f0f041df89c88d77185c20c44f389e61aec2f9416982d21a5e25285f489e7243c34b86bb0bed1366227819309e90d9e0bb836687ff0ffc3b144d1893e13420b4c44902d1115e26c8456896f136425b445589b2115226bc4d909ad135626c84d4803713cc00d44ed89da006a278c4f1003513be277801a89d713ac00d44f589ea006a0cac1950035061e0c3801a898f131c00d449b8936006a24cc4990035125e24b801a8327064c00d443f887e006a223c44700351116222801a889f113c00d43e187c2006a273c4e7003513a6274801a899b133400d44c98992006a265c4cb0035128e251801a895712ac00d44a98952006a1efc3df0035129e253801a895b12b400d444b8896006a252c4a50035182e305801a831f063c00d44498892006a35dc5d50f6519d600c8017001e19d20b4c5b70bae05a2351c48512a91a5e23a89548d1f038c2164665877e0ef45534531884e1694298463b86d21e42314c1ed0a6d14c61df83c30a610196032884282eb0cec226883a80cb224c1b189668037199411886290ebe18ec314875f00ca0a7c00d81750afb16f4261c3450a4d11ae15b898288cb15f411e42c38306170c2c58a62846f08dc2be40658c5201943ba86650ade1d7c54987ca82eb15bc3e540658fa21d7c31485cf0f7205d4396866504621e9423585750d1e265c1a486970de617b40f68283114a26dc2b382ab055e0b0c0718065040e2d2c59b869f07d2130c23240658c5205d4396804901e6004403246978c521ee423e84750cca08c4347899702ea1cb42e78575057e1e941a486f3000607b414188a5136e05b41578ae901ba235429985ab0b06100c4a980648d1f15bc314463b8ade265a235c6290f7201cc3888665046215bc3e5899700a618ec46385b9003611ac2e1830d098111ae33286290bce11ac0168526827b09e409e46898d2e081c02486208d0f0a0c59f466f889a1432332c6290aee1d1a330c33b1092208420d452b8c061774295437393e20dca00dc28f0522006a31dc84102c62a5c00d46298f9e18a42ea87d08c531f3c48785f30f9d189e2a781a6893b11041f641758ebe0ad40b18abd054105a624e841681ff03fc07d8175119d03a6074816902be0c52114c54705b506ce1ec863682cb0a4c11481b2802b0054111808b02c9183e1fa839f0b810026004860e8aa300242a8462380122cba30ec0091665185e004886480670024019450d80121432306c00915b9181600486d2832300240c84277801209da2f7c0091485171e00489d28b8700243d04119801204622d6c0090d891646004873a8b1f00243c7458b80121dba2bfc0090e090c6e004831a86430024190439980120e6218fc009063d15f60048758871f00241c7456d8012214a052c0090149155e00487408a9b0024393454980121a1a2a3c0090d1d0236004808c85ab0d444c642d3934e013c49e80fa801700241d7806d023e05043b783cb048a1fc410f82d505a6002c0464545888210ca2a0c7b5087114ae29589708a2314ac288453f8a562c820bfc8b502fd14f6540817e8a7726cc0bf452f8a562d0a1b9c52b06e514b62958a368a47) (ReplayFast.packedGroup 6 0x1d3a234c071158d10861fa828d0bc2171421085c10a2218ba0fcc1a90e7a1d2453b828d0e8a07e43a784210e4e0d3c38d89f505721b82210c5e109a20ec429d8421164a253c0198b0e84c720f437041f983521d3c1fc81c30bde16dc2dd83590e8a1d2439e828d0e4e07e2040c2630352134414681d30396077438d869507f2048c20b8419153a030c234851d16162a5406c8a5705be157c548839f06b20202131c1a90e7a0a340da8749148216ec2db83f907ea17bc0e183590e9e01940fcc53d035a098c0fc43f3831e052a0d4c1b503520fcc30689e70e920c8c364874e87e711043a2844d0dc206a43a780e307622a4417c8aa9038506a60d4844109ae1d3a0d4c3f309a20a340da860d0e9e1d7c253852f064610641fa81a88ebf0a3417c86d687e70fcc3a746d7882e24d420e83f90dae0b621f9c28d0bc20fcc17c85ff160e0b6226bc4d1051a11240d4c2f903510fce14684d10ebe29dc1f98449060a06a62f082db05b2047c0d484d514710fce14684d10ebe0fcc55484d68ebf0fd4501853b129d135e2f0828d07e60b6c16c811f035200cc479841d0c0e03b425343f3860a29da0b5c16b09ad0e0e1418738816b02d407183f2807b0e0c220803c8def10fc437446780e2158a175c2eb08e50eb63108a0881db119c26a4083883a0eb404180a3020a203c27e80ec8cc310fc1fa85c50ded16362a58660863f0fe418f416187c20232053c5c5099613bc05385fd02c216340464759805e00c453341318ade15dc3898a930dfd04ae09582d68103014c098808103f210da214c3ef01ca10a23abc4650cca1382363ca770e3d187615b8a988b9b15dc39b45658c3217da2aac2b7056a1b7a232c46509c115460298520854b16a4152842888cb026426f42c387c60b0a1d3c0f90b9a03ea161c16313061a9a0a9c0e301c2054c3ce804f04da09cc31b859b06d9054e3ce804f03fa07b401c8249148e15040da826d02a60e9c0df80290fae0dbc2cc853309ee14820a9c0fb01fa00940f68a8b0d7e2a440a982c2874f1e740fe803903da1d9c13683c3049209c43a78501009e06d40dc87d70a6616641b783230a4a16f446342d581c6038423783c30d020b521c9c84102c62b7a07fc1e501fe12bc06280fd02de18d2168c2cf16020aac06e87ea858713ac318867482530a541148129011908e610286490c6908de20783230117014c293400b8116002c1c9839d13821a84113806d046e1192005c00b0116295430e813f02460b0c350823783ae1d9a005c00b0c3a08dc0a8854704720e9a11bc2d100160b5c11d82368017049c00583b8846f08dc2a881428017022c091800b0d410e9e04588a9048a08fc03682270d4229ec1dc432d837e257a129c16313060f8c350420183b21ea44638859146903de16380f7040606e454587fb0d8e1504237851907d225f423b80f30812155415840f78d8e1504163826d040215941d380f712fa0cb43de86c081ef03cc07b8253055e0ac4270815d0c951b1e2a082c70c92128410381b904da0f0c4f784ea8a8301245a044bd858e15940f481e5074e18d417081730c76138457384bd0d210e9e1f580c7074e25f43de862489431924104820504da09cc0f283c313d618d21e5c5bf0522150217ac4a1156d0b462a3806b05ea170c17b858b02860b4409383cb077119ae2a5884e86f70ad451d4377857219aa020c273008208221b9c5270a4200e41bd837709e90c2618487430d8e1d041b9474b856e1d1e4208163152e1af23a0c6190be51a2e047868a8e7f13bc1d7801a8e4f07b4522472183c20d34105455785f2061a295c2fd0a9a09dc0ca831887e31ca415a8aba830f0ad41888313030e09da1b9c7bb061215cc3a1430986120e8c3df43098e7e0fc439087710506179c593856f0ace15d446f872903da1f0444b88a5055e0bb417880d90e4e116439d870d054205441a489890dde038c3db852b06e60c24122807d15650dce2e280030aae12dc2698373113d14ae0c786f3099614ac18a473b85ca278a393c2310d8214c43128203040e266432c804903821bbc0cb872687e30fc417687c10e761cfe0ec8b268e77142c390873b04ea2c9c1e3824310b208ba39dc245164e0f1e029845d078e149a1f8c7210ee20a0c59381d902fe014c22e83490e52149c3c986ef114a0c8c41e89b7009e0dbc1ec83f08e5b061c0ca858b0a9a0c4237bc4cb0865027e122823f013e058437b472788d61fe435e472195261c821f8c05308ba18dc1f84721964e1c82057c5e10c0202bc16c4725830e065404647218f7e176c2f987be8e2307b40278249148e24ec0dd826b04de0f0a382c18f06291bde12f808c8de7171426586008dd7017410746db80120c440ca85468db3178c2f287208daf06a40194107856e041a36ac3f7092e1f7a369ca790f1a052214bc3d503a607740e58297118e06d436986950e3602ac027896112861924102836f04e6077c31a80e3004e03ea369c1b51162074c2bb873310f61cd2368c5770e651b3e51982da8a8b0e7c1fa85448d9719e423846c990860ec2363c5770f7d01161a783d513ae10ac216804507de12fc3fd846e8b9b0244314407780ee1732344c0770d1103fe03b80fe85a701dc16943cf80ee0f3a362c07716951b0603b8b368d7f01dc59d425380ee094a351c07713791a4603b87f28d17))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc02d85c507ea11045a881890c02157426786ba80b71cdc43d874d015e070c1458475094e016c2d883f90c0220ac010843c80b702bc39b81c300b61574224887b0e9a26841ff85c113ce0cec210405b8e6e02bc0e1828b08ea11243a2887b0e9a180c25c84cd09ce08ac046805b0dc2038c51185ec80b70adc02d422b8bfe16bc2b1822b08790a2e2248161051607ae2d88416838711243618449129e185c251841c815f1cdc43d874d0ade1d240d488e30e720a3401080af035711b40b384d483531cdc20086ff017a18320d0c33b089210720c4c5c507ea17041ff833d0efd03b604482fb16a203b430141618e4a13bc27a84cd02c1030e1cf80c282d3243c0b4411d88921b52088c55b023901460288206820712b42fa41018e8621a439b84170b620fe41fa86230bde070c3a2874901d21cf41ac87270c4d03a63a180e90e9a12cc0d485f681d31d0c06dc7370c1a108205ec74302661d3c40e874d017a1ce42f081eb084102f63a1844900561b84220874501c61cdc1af8283136e0abc05e829f11be0a3c148871b0d2a281400e81a10c6a0fbc3f440bd8e86112401586e108821d143a7881d0e9a038c14182af0e6e0d7c05e829105821c6c08881ed09b502f60718283055a0bbc4db8737038605ac50287490342147c47784048103020414f88d9051e0a4419e869481031834176802b0dc2040c04082b506060c1439c871b02220a0c0748897107a1d141fa83ec805f1cdc0c780070e861124253841d100a105c19b829f11ce020417681008057118c017818b00560da420e873d067a0cdc0c480da805f062c015810d093e12c44a7839b0e6d00ae22184630e6e00bc1a48163053600ac30e81c3017a07f41c4402f83161cdc1a482b714ee058c017829a82070bb40b1829b010200be55a81ab005e1a52015c18b056e1fe41a48103053600ac0d5869485471bfc14082830e6e1ce4160829f0e3606d4040804f05460812203c173130910162b5857b0a61022e1e8874d0116108207fc0fd01f60a0c4db88a5055e18a406580fe8117101443e808b0e9d0ffe1478af4874f038c505408b868a20fc1d383ff0762182c04543ff86d21b8441f843f0e8a177c1fb84c908e6101c2c8873905060ffa203c3690dc21424510828107ff20f4176860b0c010e9e2ef832306d20d7c22a85c5074e2c421b4c4fd0e8a0f443a683ff080e112c1ea874f087611441918345082221f41b4836f0bbe0d3c01f8053076228842bf873911c61bfc369818b142e02fc3a98463856e1cda228c40507fd10ee27e8745080e112c3a783d507fe0d7c1ac843b080b150c20d83f9080910ee1918369069e141421d835d035a1142203c3ff100a203c20b84058e6e100e311829e87ff0f44210874c87a31cc43a740b3897202ca1d3c34d14990dce2518497129d0b3628b894e81af2a3c3a2408b887e112c3a28a8f0dc1001e003873680f318fc5a340078ade1d241d3871b00f207fc15b86e1019a0dcc166856f0e920a7c14782910d2a0a3439c81ff056e1b841e880d7000e0e9c38d808b067e1cf402788a5136e10241b5836f07ce06ca166c07907a215bc3a480d7000e0e9c38d81b5039605ac05587f90dc2033c066837311861d14144873d132a013c0f282cd06d50dce37f840108ea12140c783730005035e02985c90b9e1d3c39c83b1051a00842e0829f0182188a003c3230ade1d241e8808b02d602ac1e8856f0e920c8c0458007074e1c6c0f283230ade0f443a4816b036a118c1ad873d132a1fe4370400780f210140138407064615bc3a483d1000e022c0b585670bda140c2d587f901ae033437043d1874e1c6c03c81ed07f600942b783d0804b007c012820487f70a1c54643d18e920ffc1d3871b03da01e41fd84d7112e0abc0ac84d108120f942d283e7102614d43a28255069a100c5a386410d0613cc1a883d11589134619181ff09a20adc37044d787f60ffc2d483a908110fee3a483ff074e1c6c0f6807907f60c8c0ff82b70dc2033426882af0b46035c2f644d183da03cc10281b5053e16f4293443d90aa1ce21fdc3ff074e1c6c0f680790d1a10241fd83e50b520f9c29a82af0e8a0d3420186e1056e07fa201c0d903da03c40798205036a0a7c2d9843d09721d3c4fd84ca87ff0e9c38d807908ea101c201848f090a124423e86ff031e0ffc3a481ff06e60adc39c86e10506173c06780c707f616aa1ffc48f09f2216c2f489b90d450e9e3f2842081af0a0c14280d6870f0ad43058557030e1ce42a682e5123a1bfa1b9c7370dfe0a34478816b053d01ee0da899480f301e4370856f0e921cdc3fc816b069101e62b3801100f607f43a78575071619a42b78749074e1ce417c85e100f2120c1b3838680f31ce42f082f90e6e008414684010dfe0ba44f9812300f2234434a816b0c16063c23a85090de60dcc1d883fe874f187c323838b0cbe0a0c2e789b700e622943608625029e01242a083a703320374154896480f71c6c2b78737056a01ec150443180f605fa210c56f0e91030e1fa844101850e1e3a2860b0de507e62ea869683d71cdc37f88dd0b9605aa0d4c5b70bae176430b8387129d05ae0e581ea8203129c22486d681870d5c1f6816b1021020653b828d09a206a404081f90396077434a83f90246030c3698101094e12c422a894f086220020fcc1f90842) (q (ReplayFast.packedGroup 6 0x18f43298b47000202b420683631126081c0e0824b04de1892119c5a7055e0d7c119847d091e188433f835101ca1a44360899884670d7c2d2840b081200941fd82e10cfa0ea4199413987121be440985a7112e07b415781590a6e14042d2859f12621bd41c786f1079e039421286e904661bbc242840b123e1384232802502721fec32742338676167c1cd829107f2231c14f841b000e06d423a8203046617b21cdc4f7077e04021c7c3890df2204c2d3889703da0abc0ac853709fe14042d289310dea107c1c7839b07ea0ef423a84790912188431e841b168e0d1405586b907970a3c53443bd8b3e169c27b86f50bda0ef405583bf000e08d611a823304050efe55288590d710ef65a3863d0c821854362899881ab00941fd863901a90e6e3778457090a102c1af802507f6195a1c7c1ed0a6e0d3440985a7055e036449886f50df617141e5843907fa100a1c4c99b071217ca1c3c60b070d0e262ea86fa870f14ac0c34383921e17e448784a90dda17ca1b9c5770a4e0db60ec800686d307741ad88a08183030420d42f7892e25620e7c54b039e1c52095c2f7025500c60ed8527006209120d4c449153e185c0d4433781c627b456c42a389360a8a061c44101850cd627d800685df072400342cd839e001a165c38f073212da151c2a309522c72151c949095a1c2a145c5770ec9098e0c9860b062d07ce25f8ac280470f5431086250cfe0d54441836d004602442b78863013107ae55180068387178417c85fe808b0d3c51289f701c607c40f98044836715d431241b18cea13aa0c4c04f124e06cc1b7416b88ea28c20b0c2b70326243c18941018aee001a04cc6cb0669012e025836d013203f206dc43f1021035e0888620817b139422d84e2815f11dc20440a788120fac1f486908117095457740818b6e175c2ec8617083501ee184875a80b7186440a402f8ae61f5a015c1bd1161001e165874d00b600bc39e80070e8600ac37081330e6e03a438d804f054601ec040818f094e052c3ac83ff053e06d40808961087e1d140718a0701fa025c31440818e6e1084017873d000e1d0c02d802b01ae1b8203dc05b01d21c6c01586e1005e1cf445281e90e72019656d899480b71bfc017873d00b61d0c003874d0e6e05ac3708337090e08aa02dc6ff00b61d3403d80650dc20f44017873d08ea08ac2524065805e1cf438d87370d6a0adc1a48829011616f40ff81b506b21d242a78065034d01ee074873680b71cdc02d80e90e35016e02d873705ca1ce414686b50dc200bc39e807b0102299406c80e3053e1d140da83f5087e15b412484191482131c1cf8b0b1529020602d802f0e7a1cdc1728739051a1ad4370807b009e020407d80d901c61d141fa843f0ada132c3a74081809e032c09a829f01fa06d4257899480f7013c45d8649147a031406583d7053e18d403d402f80b60d7c057874505961d341c18743005e1cdc06d80a70dc2038c074871b140a020437f82e51006031406584bf0c6a0ac415786310b4e16a41678255085619fc4098352810302bc3a2802f0e9e1cdc1c1874305961d3405386e1010202f206dc737015e1d14017874f07061d0c165874d014e1b8404082470dfe02f605e81c2805f05843a783830e86112430582cb0e9a036c39c82f9005e07ac3b1416185961d3406d873907061d0c057874500b60dcc39b828d0d6a1b84071874f0c160be41c386b30a160a2c38d40e983fa0ad457d88de817718d415740af8e9e02bc2208743000e21ec3a640af815e1d0c05d836881b7016c172802f0dfd02ee07483a2815f070c05d80af0e6d02ee37f805b01761ce417282ee817702ec2f285e3059902ee39b80bb00421d3a05dc0bb01d20e243a740bb87ea1ad405d83ed0dc21bfc20f835f01b60ad438d826302c103a602d874f0c121d34003874307ea03a437f82e50e721cdc31780210bc226840c485610362164435d40e98e9e18243a6800701d10e2622284cb0de60ef42a6405b80b61d0c1c1c2cb06d3001c3a64337921e0efc2fc85f30932175c4a7410d889e064c086416b8ff20d240b58749036a0adc56688bf053623ec2dc8a5280b7016c177c74d059721ec3a7422b82ee164a045c3f5056e110c0ff8ad280b71cdc02d873d0116029c370856f0e92035e0ff8297053e15f41ff40a780561bfc47187ad0e71022e02d873d0e6e022c165874d014e11d42f685c90b9e1d3c39c82f9051a035c11540a780b61cf404583690dc20bbc3a7860b01ae02043a2843f014d035e305850b0de6035a177c5dd0e9d0b2e48784a50bae17d2045c37301150a2e0f68a9109720a2a152c2cb05170a94157426382ee1454128c1ed1262259c54583510cfe0b4430a82cf04aa06e4157809b05a908ae35a86e083871004074405b80b61d3a061c9b10185016e39b805b0dc20adc22680db853602be2df89a107fd016e057805b0c12036c3a641618c1a1d22057c05b0c121d34305856713ca1004220874501c6020405e86ff091a05dc401888109ca12fc41e82af04a22542040c2ed05f20e0c41e405b90f61d3402d82ed05f2153439c82830b9e02bc0408441089a098c3a240818e6e238437f818d010102be43d874d00b60be439c85cf05f611244e8816080b721ec3a6805b0b6e177c2ee894f0c2e02bc22481a989461052057c5c90ade1d2447081a880b7) (ReplayFast.packedGroup 6 0x1c03e8093919225f42058a510c8218fc279869d098a119203ec063056e07b40168283055e036444b82ed004a0fec45682a102da06d4101821709b9006e0f68283112e018c176801a80c707b40168283112e0bc417682af114a000404986fb00c61f7403e8097016b038c09b84e5017a1a7434d8489090a02d406b407d83da05b407a820704d2248418a4063805a07b404986fb05060abc07180630e32225c17888a500021504279869f012e04dc07a8207040a09a40a98271036a0d7c003876705aa007419689890fae1a8453a807c812f07b42a0859907aa03c2049c06303da00b4141889705e20bb44528001020a02440498203036a160436e82bf0dc60a7c15085b30b720a442ff8607058a0c3425c8ab10289024e04b81ed114a0a0c44b82f100c6041404886dd005a0abc0008093023618fc08886ef103a1be40b0c4f30d3e160c2cc8575026e174c27141118a3e2944088863b020f1664272409783da081c2cb8000812319940488097040d041601681ed05060abc071889705e22294000854109e61a7c2ca8597150604da078c99905a9018e01688e30506225c17881ed055e229400080f100c61be2078c0f1005a0a0c44b82ed00021604304860309720e240bb84e108ea1cc2078c02d0506225c17881ed055e229400086fb00c705dc28a817703da160c2a0848b05aa18941ea80bc805b0a0c44b82ed03da00042c08005005a018c3ee80a3921e0e8a031c283055e182c30184cb10f62ca437c40318496001a016c0050506225c176802d0fba05843b3402d8506225c17680010b0207b4002860b0c06132c15780d9005a12e40c980310f8e1d9456582b70f36098c2278269138900c6305881a805b064c305807b0896041c0fc8764800b0a0c0f682af0002173c01880f101de06cc016873b0ade159c2bb85750b2e18842988203133218f432c81c1000a067c5a38535084616aa016c283055e03640fe860b00f6064c225802d020e1c02016c44b094e13d420e810506f2028c016806283671f04225856f0aee1f5c00381d90ecd03c60188283112e0bc40f682af114a000407886fb0f8206cc38c873b0ace15042ba8a1c8367038c3e481ed094e15bc3eb83c902a6291c3ce40f183da0a0c157889705e20bb445285cf0b0207b42c18577000e03c4377821b05ca1cec2ba856f0bda189437a8475009a068437440f18aee001c2a0821b0e7606ca018c5cf0506225c17882ed03da0abc45280010b0201cc01885750aee001c10d80010b0607b437d8541143a0fa400885ab0a0203c210dc60b0c06132c266858b0e0a040636e80e30e1d00c6141889705da00042c0803106ca064c305821b02010d960c9860b0c0613342e6824b8b160c52018c0730506225c17681ed0e32006e1c787668003284c125803106ca13a400d81390002111c0f682af01b2041a1b2c13900620004223896e849704e400d82b70062064c000844703da2854176831704d2081c01f810b01b2201a04ec2ed13561dea00dc09d027200c40c98001088e2854176876709961bcc277801b0bba177c1d78958813b00c404e42358b4e140432e421b856e0462000c1ed04360004103421b806204e407781ed000214dc10d859d06ca014434983a4800304e40188193000209a450a82ed062a0c3c48782b70ec900060008a1503da14dc09c80ef006208d4134819305da0c54187860b056e1d9a11ac21b0b3a15d41b283dd0d26014210dc2730719076615b85c6800304e40f680ef142a201c0ac88130a02169c4988205040e09c413986c504da11bc320865503b22d1c00081c083b307b4103826d142a201c0ac827308de09a410281b51026140427b82ed126200c409c89cb01ca1fec0128029105e092c10d81d9046a1e72125c7610fae08d615b82628437086c3a5875a84370cec29341d98eba272c3aa41c9856e235c3118418830b266410387fb143611ba09bc7b109c500c60f68031046a00c40c288130b4e28540f6880702b214dc09c80ef000e086c0da81d90392076c10186c50c8204dc5a380ab0d6d04de0ac8425026d086e01881851026140427b8a1503da201c0ac8537126204e407783bd01ca109409b82031332086a09bc24b04e6166c26f84e3026e19921dec1fd077a092c139851f0d0a0d441af83bf807214821dec8eb0b3a0d441ed86850c5a01420b5c2b70ff211ac1f183bc80630614409859f027205ac0c2881309ee07b409c839b056e21043fc803114e2080a018c26904e2001c0ec8031077b0c6c293439b8eca21ec3b3416b923e17b423a81910eb613f43ae83cf0eaa0cec0b54191856e1d2c3fc8841169218120c2c931030a1f5450a813905da07b43b0838f0e26238c0c8438f869218740da898e830b24c43b08931030a1f5a0c8c7ad0eed061650a82ed027203b62ea86090e620adc1898311032206142a480ec8467110c1fa85c51032293c01d4139827207b45458813100e14dc2a0850101c60384119826d08de0f0c340804306a20814014859b06dd08ce52389990cad03c607980f1004a270c12583c282731b8c0f683890df224c437a88130a6e0d3409c82330dde0e3c374834f0de2198437d438f89ee0cec1b942338b4e225c0f682af02b213fc28085a5071e08cc374438f83da0d3c1c7840b004a0fec32e438f869e225c0f682af02b211f424786210c26))) (q (ReplayFast.packedGroup 6 0x1c64381860b020104662bb80f50bce04643818b4504f60ad400d86fc823315dc07a80370232040416681c102c202dc39289030e31040637e81ed000216042cb87190386080c2d781b502020efa08cc0370c161c62080c0210e1a0cec224821d083103d638c803701ea0464380870302020b8c010870d060e0cbc10886a6820300dc010870d01ea0464380850d0e06173c02985ed08ea0eac37b819106b20404141856706e60abc0f1834103c21164282870a8233182c0fb85e10982046201bc1cf03461c1c2bb80210e1a00dc380827b060e0cbc15b86a70dba21d448842258646232a01bc577006d073e2bb81ce843b008438685bb07f2090413c86a6834715dc0d181cf86da1c020d1c0210e1a0cec29385bd04761c020b5c3f5093904c60e081ce804304c438183530e2e15d40d18701004215bc2b3871300a60db4218845d0a4e05ac37e870706461b744db88a5009e1a34312821b87b20dba098c70106a604c438b411985f2178430587250c02046448141f785f2182c11841a386a615dc38b4119899a088207ac3b10e31018e31b89430cc900b625d899280430d4c38b8577005a1b7401083530e2e1c042b78713044a068c2de816a805b0d4c38b8577005a00de37e80e90e0100b61a9871700421c0400d80f10e0608742b7871280431c6401683530e2e121438082b5056e1bf436e8063000203c438185810bc20be4010862f021e07340a785830b0e00dc2e28aab0c0e1c2c25c83a109c207dc0b98624806f000436e852d020203d2016c70106a61c5c305802d056a0adc37e86dd000a000407887030b020be401b821b0a5a03d607a8a90805b1c0401683870df900b608c86dd0c1600b407887030532002208cc60b06a61c5c0c9857702310d961b2874086a70d4c1b2c6090e310d4e40d8718816302c4000432f84f216f411d4307852208ea0adc15b0989094612881ed0659037e06f80c501f1076e0ed808c82371fec08d41c98a1e07242b142f1850602e44da40c987d6032420542d5856e09ac4ff829a85630d241b686a505620b0e2b786e685630adc43d825284df08440b1826f0d4909861b681090e5d097e19780cf117d096e2a1841b04b3084414f8153063d06260c485ff04b6098404b418984be096404b4033864e0622003c033000d086e10d800682d705ac00341cf839e001a14cc72d000d002e005800684ff1b6c003427b8586001a129c253000d09e6552800684030804003409f813e001a13acad1000d09be4c1800684d711ac003426795fa001a00ac015000d04f609e800684c710bc00340138026001a004c009000d08c61188762849708c45074245913a001a121c523000d087610e800684832c14003423f9542001a11eca93000d08ee4638006846717ac003422d84621e2a096c2310259089e11885588233046400342258532001a0a8c151000d088e43c80068443162c003421f860e001a10bc915000d084642c800683f320dc003406b80d6001a034c069000d076e110800683b308ec00341d784ea001a0e6c227000d0726112800680db01b400341c78446001a0e0c279000d06ee118827e836f08c411641b38486001a0c2c241000d01be037800682c308fc003415d848a001a0abc1c7000d054e0eb80068223076c0034109839a001a083c27b000d040e4878102820b176c16c40f583da2a2c157828501ea27b40ab861481e307b4545800101e20414102809b022e010c16a8a91055e0b3c07a410583da2a2c0dd81b70c2a19fc0828a7d056214d40718350820b06dc0f68a8b0376185412a80f5055e03841e1826f0d1103d612a866d0cfe169c141853506a224ac0ae82f281e307b402782490e22291c49d81bb152209bc13587fb0fea11ba063c0c711d103b60718b3d11ee0a141438353066e19fc47680430c290396133821081af19ec34f40d583a6223a05bc21f000d025e11e800680fb0adc3a387f9108207241a2831a80370a0c00081ed114a225c17682f1005a018c077801b00ce024404b807d01aa0e3c05b876481ab02dc38b409781de00042c085d50c12180c25c85f10ead01f601680630036019c0f68283112e0bb40008097071e1d6c06a8755079e2ae403e40d583da0a0c157889705da0e3c0c588a505e203bc04880d910d600fc103876504e6058204bc1ed05060abc06c870d0e020adc04b870f079e1c1c416803f00aa08140da8a3f053a0a3c35340978b8a110c1fa8819021210641b8803a80fb07b4141889705da0e3c3ae875b0b8a07b414182af01b20fd41198a0109f21d82033c283112e00b403188e300360bb40338765012e01f4003406780c60adc0f68283055e225c0168067090e03641768001054222b40da816d020e080a04bc09701da00ca04bc7651316206a033c01b00c600b443d806680fb006c2ea806303da00b4141889705da0abc45280010b0203b4304860316a212e43ae80e5135e0bc40dd81b70ff60614137811a80cf238c0f68283055e03643b287bf056e00cc00387e7036a06f43ea82330b5a1f1c22683cf0f3500ce15b898310b21fe4373401b80c6006c38c807d03da1f04141889701de0abc06c82ed114a1d9c15b86b504a61fe42df828f000e22b4150803302da06d420d8203042e11d413780d500cd01f60f6801b0e320a0c44b806301de00b417882af114a121c3b382b704a6) (q (ReplayFast.packedGroup 6 0xfd406c879b04a2127200ec01d037a06e43b28267078622943bd424b8e66281402480d901c6037412582c30409092e07180d9055207b4168867f04950b0e39981b503722374170877b0d0a006c125c7c702d60d5446d879a82a7092c161815305420a342dc85b30ade1ddc172806d01d60984007815d03660c0c185855f04890b0e147829105861a92125c24b051a0de41718a0c84970de4146847504950de62b987d486d308c413b4365822a094a14ac29505261ada1a9c199043a063c076820a8683063c43e406980d20ebc357815c864f296c1504301816e0b62086c73306021f5202fc05f05760432180c7e50ec90bfe4bb836685fb048c37341058016041212ec25d02050bee091810085ef0bdc03d4259822a062c12c40db822a062c06d42f98316094a17ac19904890b76000873283d701640dbc1f703d60232095c191031e2a7a044c39d011206dc095416987ea10fc0c5811502d215b20a3c06b028d0b1e0358102803f009c00f88ca847f15dc11f42a581d620fa00ac1c7002a049c16f403580da00d2048c15501210a8e2c082368533170456082da828701c410e8259041604541ac405d80ba0f8403580a881cb09640728252814302840814021828600820a3c147004105260a48020852f12ac010427b893600820c0c1810041060e0c1802080d701ac010406d80da00820c6c18d004101be037802084c312c40104127824e00820a0c141004104860908020823f047c010413f827e0082092c1250041048e0918020800b181c00242598bfa0012129c601000909162ff8004846f180c0024231899a0012112c60b000908761da800484370bfc0024201860200120fbc2fd000907ae17d800483c7133c00241cf89a600120e1c3c5000906b617c8004834717ec002419b8c1200120ccc3b1000906462ef8004831f1774002418b8b8a00120c4c5e1000905a6220881680c7018c314415f8b4a066a057c3e9015d056e2df84028267178c099401585260052052c05306d1027e052809e825f141c13c40a1814204ba0a8c0e30549052e2648004828b140429941398b06161c4a84133839a119a08ac4cb000901de24288f90ace15d403b80270cc5043e2df8258820b105c40282588207052c0104101828a008201ec03d070103d628481cb109d03b60d685628133026401040eb893e008206bc4a31119034619f81ea818715bc3b240c1819a1d6a053c15f0dee03aa040c59d0aee020204cc133054502061ea879a80cf001439980670b661e0c2bb823a80cf1ccc36880670e3e238c010809901021cbc130898904760f2c2dc869900da050c18681890b850266033871f11c60084040872f04c2262416281510a9a2624108823b0d3216e4036860106160572040c5130f05019e11e878280b70fd42208a4e805f062c0104005800a1d9a015c6ad08de162416e400b894e0082002c00506f61cd401787dd0056019c37d800b00b61f0424880cd15fe269c11b80110aea159c09c85870c49016e1bd873500ce1bec01787dd000a0204015805b0efa26dc452801b0e7615d42b38a1d00a614341b980490f3a0c8c10d405b91ba002e01787dd005615dc1b640058056016c01787dd004215dc01583cb06f61cd437d802f0fba02041b6800b131208ec3be86a10b7a001400e806d0afa0da41f987c10f3a11d42ba804f0ace0dcc0ae832304d206640534081810200bc2bb87dc81030dec39a802b06da063c11e821104761bec3be85bd0522006c35083690f3a013c1128526805f00bc033c02b00b70adc3fc8ae0805f00ac289837b0e6a1bec017890f00b6019c010848702ee0334270848b12fa03e4464890901ae056a033c05b0df600ac30c837b0e6a12d403380f1003609143be406780ce1e7402d837b0e6a1bec015843501da1f22033c05b005e0dec39a86fb121e00ac30c804f0c36232c010832307260a5c56a82f50bed016e017837b0e6a1bec487802b0a261f04100805b04e200842c281770916019c3ce804f0b2623ac465847b0aa60262033c37b0e6a00ac10082710676019c4ce84db15aa06d444a40678aca00aa017c74100570dec39a87d700ce1e74040802b064e0344017818f0df6013c2f988cb121d00ae3eb87c100561bec2b9818e8057019c3ce87d706f61cd4015837b0e6a019c3ce804f01020e8c48788cb0646030401084b304b503060bb859308ea096a040c7dd0ade1f5a033c7d70ae604040c786fb00ce0084005877d01821f042598081102903061bd873501a2040c05ec2c7136e03dc0f284bd02f601241ed84a1017a1462033c0c10efa063c37d837b0e6a019c3e080cd114a26dc4d381150ae213aa033c0c10efa04040c786fb06f61cd40b4817700ce030c3e4851501c6037c53286be818304042f3828d10da29dc07a87c10746099c1828105128a08cc0e685910d42267430b80c081eb29dc2f3886d051a063c37d837b0e6a03341638aff134e06440828945039a043c4ae863501ee03d448783b9093217e20c8c2ed060a18cc4ee85f8831f0adc1294119831e0082080c56f0fb903d625485f6806f0b9442a402180421c4c1a9856f0e2d008601083650e2d008608c85670aee00dc01080f5059a070408087030b9e0a0c2f683ab03c6117c4578160820315dc0e082cd006e058405b87250e32182c48140f58aee03d401b86fd000a) (ReplayFast.packedGroup 6 0x6b41114003800615bc042803300060e6c07980e9027a00740b18326803b07f400f81770a2a01043df8043018a043c1258145003a1dec07e8189035a09bc14688dd009e061c10a81b50a360ea419881e5050a0692021c1fd12c6007407c404182ee145424380cd12b603da00fc0bb06160c3403487bf03be043c10880bd01560a4414f81b5003e02c40d4877a803f07f445289b7003605140218041065a00740f080fb004e007c28d879b12d216940d187e90f8d05160fe824b003a1afa05eca5b0dce01b40ae4069880202f43bd806903ed02ee0fe80bb0ef60a0c05e8309028a06fc02185d1008209a400e82ad05a203f20a2c0bd0612084400d828303fa092c127801d05da1afc16580ab072e1b9c12d8323067a23343cd413d810a0e6c07980070df104260db831281d302141cd80f301d21cca04fc10903820ad409e809f0631021e0f381450b2e080a038c19900e2087404341a3833215141ab81a303c6082c038894881ef269c57f863501ed0bd6176868b036d0b46176890082d70364071816b0f8d047e0c4811e856706dc0c1831284ff0c4418c818d036d095e3188b0109d509360d6830e830303640c04219851e0c6a0c0c1e1056504860c08121020107be045858703de08641268256817302e425f888480c305740b0806b00da0c7403042018b7a0802099c21d026506a60c48199080211a40c3839713b6146a0c3c4f709f206642e0414d83860bd2061c225029a0da417c4031844a08c427380308067028c01981a9044a030c0c3876484bf062c1b2425383820be210dc1c104fd030e0db8033044a000c0ca82b50185029e21f84a3014d0536112818904a616cc0824033806602162b9800280670b440d487330006089405a825f046e160416e81990596070c12987250b6a06240c883150ef6252413482210506053445285d10e7e000c0d4873305a2066401980e3125207840f2821b069a02142a7835f08922cf43df40338f8e111421f879b00661efa12fc2ed035a06dc3bd808f050620f43e3824f055a06fc12f80d902d21efa05ac73301de089425c8231022a08843e380e30fc610a417682f9062a02d4532816d0ef6145435f40b5844a0c5439280b5057a09fa17cc11906290b460018573035209740a08764859706640c7821d048905061128193056e0502154c3e109b109be0c48af084cf10fc053c11502d2029c2774129844a06b414680b50e4a0c540948104817706b405d4261844a06b4009421b885610b423083ef14590806100821b011907de14681f684bb0e0c37c4239843a158a0a1c199031e050a11ac1890029085e0c4801502461ada0fbc0b5040202320d4c56f0005054e08c8225035a0c4a0a4c02105b60edc036858f096d01a603581030042049c09184b7042e01a40e382ca82830c6418981f7044104ae1298315025308c4110400380061d8200ac2930029047e0d682448007000c3ea80f383360e8a054c8cd07aa164c19284df02f6174c031404981e60122001c0030dea15dc15b826e80070aa400182ed035a1ddc141883d0f8606dc04780a9056a1cbc4db88a5055a093c06c81690f7601cc3148ae88153000c17682a9056a1cbc0d681b70eee023c141801b136e229441e82ad0c6e15d400887c301b2250c3dd816b0f2d00fe08f8100800715dc001803f0152238c401877709720a34082c189046e0b64129853f033102a6001803f01521c9408287bb00e602d43bb410585520ad439780b50eee006c0cc81c3048a08dc2db8191031e04540d482d0816b0a3410d40a9800600fc15482b50e5e0c54134822101521eec11882370b0200042ce8199079a094c27884a3025502a60398491142208c43bb87c303120be2001c03f05520ad439780ef0aee02a408c8315044202d405d82310eee000c11b801b04f60a5c10e8a9e816b0414005825b08920972054c0a90aee00fc15482b50e5e02ec3bb801b136e229405a8575033206340c18141002202343dd81c304b609141918191031e233430b879681770a3410d8201044202340c68314815308d42bb803f05520ad4397801b136e229405a8575033206340c18011011a1eec0e18245025601bc1308148807f0aa4185830d044a15dc15482b50e5e02d43bb828d0312086c16d82d90466073405d848d02ee28f40bc8515079a099c35280ab11ba04a40da81d9015200fc11c40bb851a0b84091812700d61a9454f8069020502d615482b50e5e0afc141801b11c626dc452857500221eec087856703be02ec360862512a205ec50280b50b3902ee09581990bce11644f28a9f017608741488153000a0b1408041df84c201bc08140bb833204ac54f80710b81004600d84850ace053c312802b09d602bc4be83e90cf227b43438011033e250c1b081de8093012432580ba84e7150413981e5138d0c06091802085c308a408f808c8023053c31280af14320042168c7c301c61e5c0278a6501fd0b0e176842d13760a8e25c82a2855315dc13742358eee0a340c482da832b065448d42018312080411a421b8312086c180425188ea040a11ac11f05b5081634786e2837b07b41fd8025037a0d4411a8534837b19fc34282cf0c862d1a0dcc5bd12ea03761488956803b1ccc0de80dd036a06fc0dc801d0eca0f0c45289ff053d037602780dd01c2038c10281df065618d20dec0e30f8e)))) (q (q (ReplayFast.packedGroup 6 0x230c464802707ce159c1af8077004628a423f83d3005a11c433c80f88047002c3ad871d090a23241af8023004e02e42b38025005619e42ba80f8804b01d40f488a504da0ba4028862b0cd1008e19b828516790046005875b0e3a12140cc841f00221d542c983d50ace137c25c8155004a03bc02388e302f21d440c481ad000a1604475826d0aea008c132813513c9011e02383550d0a1a04328802b00ea05f2023c89b11b6011c031817d03d209b432688eb059e095415540258eaa1c74005875b0372066c0d286e306c612540544011883e002c3ad84850e3a06740c681e1002200944718751031201a2012c197046a1d4414188a505e20abc04980ad004a034a008c1a3046a1d4445289b70aea00420fcc28b0161075e0fe8577021906ce3fc8185830a0a820d2c6e30eaa250c38e400d8016014c05f839d07222be41a3815d036600340eb822e83371d6c37187550c361c720cac39f00a606841ab81a70349002e005819b0746002a0a1c2cb12b101c60a181a100e104260c982250576065408441f7832604ae1128189035a04aa0bfc07d02fd06e638e86e3119a1d52074c0e904e5000e0dc8002821b03a4086401181d200420fac0e905fd04be097800281a30344001407781d201da0f5c3cb0005079e183800280b7016c00141118222000a0f2c2cd000504c6098800282eb05d400141df8476000a0eec36d0005076613c800283ab217400140d581aa000a0e9c37300050296052800282b7056c00141d18c32000a0e5c74b0005047608e8002838f19ac00141c5878e000a0dfc58d000506be19a800283530f04001417f82fe000a029c0530005069622e8002834703a41b341a186b6000a0cec289000506461dd8002831b104c001418795ca000a0c2c1d10005060e3068002830310dc001417b909e000a0b7ca2b000505ae496800282d322e4001415781d226a20a2c0e9033904fe0fc8002826714940014125838a000a090c1d50005043e0ee80028203072c00140fb867e000a07cc0e9066503761a1800281af148400140bf8a4e000a05ec529000502ae28480028107141c001407d83a6000a036c3390005012e19d80028033152c001400b8096002c37c80030eca01f43cd806d0e66100405e82b70032000c138857911d615a45a480dd053a06d40e58209022e1b9c023858901561ac203ec66f000501b6001805306ba222415c81d306ee149410c829c8033112c03e400b8266002a00bc23d0005002e02586e30aee000c07c80190896064c112806d0016005c2df8aaf052a1d4401b84751009005e001819900a604fc13c808305de0c7c35b85c101ae063c00b40838006014c293855110fa0d4c29c814280db000c1ae82cd03820aec10981eb062d006600180f90eaa014c03683d5003216e407d802f0106077c17781110d6e02fc080802101d6076411c895881f7000c471875104f20a52041c00301f21d54029802f03be020c4ac852712d60d4a041c003005e03ac0908a6d020208840928161035e1ada00cc0030332014c00c88e30ea206240d685c10466043a00cc00301f20664029802f03be020c1ac80f50b820fdc00c812f001d03d60c8818f12b10066001805307ee0c7c1a980188107000c02983f50886183c20c82a5068101b60fe80fa8017064c225800b0202203c03682c5010613b2058c2430005012e02580030eca02c40a2873304e203d4286879b1636000c029829f0986037209fc1910296125c1fb82ea81eb000c0cc805301020d6c07a80a503720c7c09f85c103121dea0a2c00300a60d7444481d3056a037414e413f80061b3404080a502d61b9c50280ab0d7d0206001827100a61e6c040804f12861604390820681631d94001830704220cbc373404b816204cc025413789720542099c00300a615dc07fc00307960db4183823b0afa0c6c1b9404b826e04fc11280f90eaa013c24a80a70eba15dc02540a7809e038c4768a6501fe03f4065816f04ad012e02780ef0802036c0b48267014e0d3406c82f7009603fc0998750827f123411580f90ea904de07781fd057a04dc1128577006504f6001800b034104de00180ef00a603e43aa8577009e23344a183d50c920c8c24a8103083e115420c8241021f0fe413c86b682070d5431b868102f61a7409b40b18162043c081857700060894077805306da027c09483070e3e173c17285ed08ea124c240856706e626dc133832f07160c6c1d6872b0cb6065c14782c903ea0542087c10f010a15dc085410f8006123438e822b0eaa0cec2bb8262821707fc00141038006014c38e835d047d030e38e8751035a030a009c003044a03bc00582670232040c11280ef04c2004c3ae875105da2c4a058c0b10aee000c00580fb02070c1c07b83cb04b60d1434c40b18aee03ec04280b081f7000c121871c81f3136c00140f78fca000a05dc0bb0e3903a62898002816f011c1b5408d84ea1af2020c183031a08842a3808d016e01040c240c580d6151a00ac0150d6e0a54091822900d60634010407b80f61d6c0ab81c7002a1b64447806f0616025a05ec0070ec901b649a801500d900fe01f822080db040c20e810100da048c18d40bb810a1b1a058c1631611021615a806680d306b41194043820604040368216808304fc16b403384fe041c1598220803f0c5c17681b700b208340c0810a803b) (q (ReplayFast.packedGroup 6 0x7d4004400b801600241af805b0062001c246841f002a1bbc36f8001037a07b4064840f11a6154c4be83a90b5201e42384015800e005440184b9031606b40c4826f0a7e0012018c05b001600ae04a8009091a005401b86e4802b238c0fa8770802301f40e3400b8012107c02d86e303461d6a004c00b001201a42bb802280131d942bb80070012002c00881fd000216041128119007e010c0d68031046d00462bb81310e39002e004800b027a005400886f90f7e009600381fd05ba03c42c08225016a04a404e8236802315dc00a802103ce07740948011052e09ec0038001003616044a3818f017e03440e4831a802b03dc399857703ce00840e980d103d60c6a008c225023201b402e84f106fe0dd4099400b8eca0024005800f83fa0af40a9803e801700242bb871d023200aa004c0070012002c15b82a1053606cc087801b13fd002e1458009026200fc0c4801501f601540054009801e002400380110df200d401280418032000c1604035800e03dc399801b002e1dea008c57706be03dc003802103ba005c028816f053e0a04008801b0dc900460038077029e004406782e9049e07b4000866704aa0abc07084f28043079c2de80ab04ea0c82008c007090a256c0a78575002202bc4be8407019e03e433b807f0c22021c0cf81ee8023159c30986210cee19fc00880f902ae2ba40b986c08023001c24288731186102406783510b4a219c0af40098012003c00880210eca05ac48f85cf0ea10046004800f007e1d940e08007090a079400c86e30ea20a0c4ad8161017a060418e8323027e230c439840906fa0dc43ae80cf07ca10e421980d909720abc156846503e2046a004c009001e0044010402581e21cca010c0070dc603c438e40118042048409280110d6e0a54091802512b208b42da81a8804b178c0d682da8043004400c80250032061c4ac4011825a00440928121073100460038127025a0e7400c801101120e6413b8057041e07ec1138a6e8023049c2f2839d003202ac0b2829305c209f4375822705bd0026003800f00420af438e81ed008200240da820304d20932004c4010022002425b83b70766057405f810704010046200801100820022010c1c103ca00d4003801901ae16bc2da85bd0042049c023400f801e014c00380630ee2006c1f8406383d60c240318067051a01d414f8a77096e0edc087830d06021af203ac28d06120a7c53b810f061a0bec35e4067851a0e742f28127045a1b3a031c28d03ce01ec0464053801e1d6a023c2df04520c74375403583ca0064012400f801e001c0258053083603dc01a8733072a063c023801b0ef5011e0f5828d035a0a7c16d810f05f900d607b80278096014c20d847500b600d4023802705c62152013c00701761b94013877280a70fe40ad4047806a03dc15f828d01760a7c0da87e7000d00d60ef85bd01fd003e0078034807f001c38e801b0ea100d602d8033800e1b8c38e875d0036009e0f6800101c605445028a91097e095431840218b6a16f40418644801f1d942bb801903ca05ec0ea81870b5e16d42de864501d606fa006c1690275002e08880348013002401f830f0a8e01ac10f8146800f003c051800f00420034003802702fe1ccc00587bf0d9a011c06682d300661e6a023c00b02fe1ccc3df86cd044a09c40cc8053023200cc3cd804f018e081c0f080470ef626dc31a808f07b206dc3548315069a06ec0e1820a808f08940cc800b00a6062414681ad04be0a62019c00b0f7e066402981a100c606540d387c7069a29fa003c00d001e00840bf873300161efc1128007025209743bd8283136e229401981af019a044c4d3879b116e013c053816d0c6e011c127863505da26941034033801a003c010817f0e6604a43bd800b0f7e001c12e88a5136e02d41128067023202640d784f100ba1e6c1e68453009e1aa420f80c706de18dc19480e8801b003c010800d005b15dc0a0400d801e0084006857700160894184849100a6077409480730dca03340b488d0801b00b42bb821103ce08940198129001901c600b86e480d307741a440218042003c3b282250332002c3ad80730ea206240d68577029a1c94095406780a608740c7806680bb0464112806d09dd008601087650aee003c08c822500660af4034805d00da0284278406d8232089411882c7044206dc17c406980a609ec14b80f512b20874033c0ed00e101762278225055213bc26c81b702960f7c0a14047865202da015c2250382094c02e81b68043075c05840118bca049c0a480c50041003e079802b00220664023800f0aee1ccc04080278df2008e15b87f914ba0a8408786e6801f019c00780070e661e6c37c8023009e233447680e3018e192424a8027140a1afc12b400f802e042c0ef81eb052200360ee800b00a6074c0e2815d001a0c6c185830301ba0b2c00740678016014c3df87290f26072c37788cd0646074a023c19900a606840528047035e15dc0318101034e0674373834d0f8e23dc3fc80e30df1018e0d08003053d014603382a0808f002c3df802d8aee06ba015c0f7002303cc0fc8010804b01b405e402387aa013c4a18649092a040a008c7650aee1d94005875b0e3a121400885670eba232446180b9004e008c3aa8361064a188423886c10d561954475858900ea045c12a81450ce1008e005875b090a) (ReplayFast.packedGroup 5 0xc3b2875507aa0014077800b007e1c7415f857713b207b4026800d091a13940b884f30c62190444b8a91050e0e14073400d81de00bc021847509ca024426f400b80061d541ea85770012123401b84e50ea205b400e4009800e07040f282bb005e088c0db805900d6083418e8096800b001c001875507aa1b8c51e80450eba15dc002803f0e3a06e415f89d9009e07b402682490c92081c0148427036100160c581e503820014003815d02c201ac037853f036e03d41224005800e07040f2818b000601840ae8161060a01ac037853f01ea00140f181cf03b62562001c0f30012000c011800c8007002400586f9001a00943df80110032003415a807d0012000a012c00b001a11240c14011804a1cca006c76500130024006800b005900360048007001608940c9800d0aee1c7401f800103ee06b42c08785062a08dc0b38220801b002c02f4009802200c400582250612001c0048491001608942bb803703ba04a407b86e50e3e03342418001001a1dcc2c085b504b100c6005801100121d6c013c491044a00dc3718751090606b40c4825f0eb9004600584490306002c08e8009002211d4251895901ea00dc2bb8751025e06b414a81cd05b1004600584490321002e005801100461d94008c0090016004401888e10b9e00562bb82d48023002400a800b06be00440198007091a0004013875d0eb60f9c46980b908fe28a43f08138804f001c0f6800111c6123444085ed004e225c157859f0b4209540f985350c621094232403383fa238c246804b02ea00cc0ba804b05ce00fc0c481ad04661c240ec831e8067001c0f680011102225c15780bf04aa05640da809b0c61004638e80110015005600580150057008c3b2401580160024246802b056e06cc1af8031083e238c00a4031856e0b9c3fc8a5d04d60ac2015c0090022001c246871d031600fc0008189035a160400284b914e5009e471848d002b17b4440859f000e07b444b82af0a6a022c0ac835105e619cc34240118aee04c2005c00b00221be400a80070e661f1c16e800701c607b4004817702a20abc25f80fd0b0e192a00ac01100820052001c0030539004600a800b0022009c004848d00561bbc37888c300e60c8c018402b8012001c0bb848d09ca200c015897701be038c12384bf0e5203f406580490002095454840278022009c00a4031800e1b9414686df000206240d6858105b606ac00285af03a500ae003872b0b2a0002008c015056a00ac03e8ad7002100563b2800b0066002400580150eb61b8c24680c111921d7200ac0190012002c3718007009605dc51e875d079a038c405803c8017002c37c805b0f7e))) (q (ReplayFast.packedGroup 4 0x5c00382250b0207b40278249148e06d42cc801d06de1dcc19182590b6a04ca009c225000a000c374876b051a06b40c4810504b20062004c0070016000c0fe803900360014004857700e207744668323004204ca004c0070016006c2bb80088017001c002800300160894011801f0aee077404f86df0072004c0c3872b022a062c1a580e4803f002c002801f0aaa1b7c06a86e4803f08940118005004a007c38f4025800e0894002828d012a06b40c4810504be12e41d3872a804700140018723003f15dc04f401d95b6001200cc1370f29005e37286f10316047a009c007069e2c4c07182c280231be4032877a801f001415b81b2801700142f38085000a058c0c2400980061dac00b8005800a089400180090016001c3aa87650e3a07440f680010b020964007400b800a04240054009800a002c003822500061d54004871d007e07b400081ad0312160412f800f801a1d72004c5770576089400481c103ca086c3a882830576064c112801f00e6112c3ad400d800e0d3c4e682a705561fdc17685a5016608da005c39b000e000c002822500761d54371800d004e1d6c06d875d069e038c4fa82050016292a006c0070dc6000c3aa8005044a0464007871d018615dc1418253002606dc17a875b00d6094449f400b85da0a8a002c0f3000e) (q (ReplayFast.packedGroup 1 0x6c00a4003801e00060038001001207b400d80f300060014008879a801303cc0868001800e000c00581fd000207b400d80390b0200241128013001a) (ReplayFast.packedGroup 0 0x1e6000c01580008007001c0018001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440743 : (runProg 6 (evenMask 217) (s2440743,get4 s2440743 0) p2440743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h3 h26 h27 h28 h32 h33 h44 h52 h54 h56 h58 h60 h63 h64 h74 h94 h96 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440743 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z982,Z2117,Z3260⟩,⟨(R u71 Z319 71),Z1235,Z2339,Z3645⟩,⟨Z582,Z1595,(R u57 Z2503 57),(R Z3962 u26 26)⟩,⟨Z785,Z1867,Z2806,Z4084⟩⟩,⟨⟨(R u1 Z38 1),Z1053,Z2181,Z3325⟩,⟨(R u71 Z364 71),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2365,Z3756⟩,⟨Z629,(R u101 (R u65 Z1704 65) 101),(R (R Z2589 u118 118) u122 122),Z3986⟩,⟨(R u1 Z827 1),Z1905,(R u57 Z2924 57),Z4115⟩⟩,⟨⟨Z153,(R (R Z1126 u94 94) u118 118),Z2251,Z3427⟩,⟨(R u65 Z431 65),Z1449,(R Z2406 u63 63),Z3902⟩,⟨Z682,Z1755,Z2644,Z4007⟩,⟨(R Z889 u26 26),(R u37 (R u7 Z1973 7) 37),(R (R u121 Z2945 121) u122 122),(R Z4139 u63 63)⟩⟩,⟨⟨Z189,(R u71 Z1171 71),(R u37 Z2287 37),Z3525⟩,⟨(R u27 Z499 27),Z1508,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3941⟩,⟨(R u71 Z739 71),Z1819,(R u101 Z2745 101),(R Z4028 u26 26)⟩,⟨Z917,Z2055,(R u121 Z3144 121),Z917⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u96 Z3294 96)⟩,⟨(R u71 Z330 71),(R u57 Z1253 57),Z2343,Z3663⟩,⟨(R Z596 u74 74),(R u96 Z1649 96),(R u121 Z2523 121),Z3969⟩,⟨Z795,(R u37 Z1880 37),(R Z2832 u63 63),Z4092⟩⟩,⟨⟨(R u1 Z45 1),Z1060,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3352⟩,⟨Z386,(R u27 Z1358 27),Z2369,Z3774⟩,⟨Z637,Z1727,(R (R Z2593 u118 118) u122 122),Z3990⟩,⟨(R u65 Z843 65),(R u54 (R u37 Z1911 37) 54),(R u57 Z2928 57),Z4121⟩⟩,⟨⟨Z158,(R u7 Z1135 7),Z2260,Z3449⟩,⟨Z447,(R Z1469 u157 157),Z2411,Z3916⟩,⟨(R (R Z703 u74 74) u94 94),Z1761,Z2677,Z4011⟩,⟨Z897,(R u101 (R u71 Z1999 71) 101),Z3105,(R Z4146 u63 63)⟩⟩,⟨⟨Z285,Z1182,(R u101 Z2310 101),Z3603⟩,⟨(R Z540 u91 91),(R (R Z1521 u26 26) u32 32),Z2471,Z3948⟩,⟨(R u71 Z748 71),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 (R u54 Z2757 54) 56),Z4052⟩,⟨(R u27 Z922 27),(R u57 Z2070 57),(R u54 Z3166 54),(R u27 Z922 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1020,Z2145,Z3317⟩,⟨(R u7 Z339 7),(R u121 Z1271 121),Z2348,Z3670⟩,⟨Z602,(R u96 (R Z1654 u94 94) 96),Z2537,Z3973⟩,⟨(R u96 Z801 96),(R u101 Z1891 101),(R Z2855 u120 120),Z4103⟩⟩,⟨⟨(R u65 Z68 65),Z1076,Z2206,Z3384⟩,⟨(R u1 Z396 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2373,Z3824⟩,⟨(R Z651 u69 69),(R Z1734 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3994⟩,⟨(R u65 Z856 65),(R u101 Z1935 101),(R u121 Z2937 121),Z4129⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1146 7),(R Z2272 u124 124),Z3475⟩,⟨Z458,Z1487,Z2424,Z3924⟩,⟨(R u7 Z710 7),(R (R Z1787 u3 3) u33 33),Z2700,(R Z4018 u26 26)⟩,⟨Z904,Z2024,(R u57 Z3123 57),(R Z4152 u63 63)⟩⟩,⟨⟨(R Z296 u69 69),(R u56 Z1195 56),(R u101 Z2322 101),Z3610⟩,⟨Z547,(R u27 Z1565 27),Z2485,Z3952⟩,⟨Z762,Z1848,(R u56 (R u54 Z2765 54) 56),Z4056⟩,⟨(R u27 Z932 27),(R u57 Z2083 57),(R (R Z3205 u118 118) u122 122),(R u27 Z932 27)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1034,(R (R Z2167 u74 74) u122 122),Z3321⟩,⟨(R u7 Z343 7),(R (R Z1336 u94 94) u122 122),Z2358,Z3750⟩,⟨Z618,(R u96 (R Z1658 u94 94) 96),(R u54 Z2560 54),(R Z3979 u63 63)⟩,⟨(R u1 Z814 1),(R u101 Z1898 101),(R u56 Z2869 56),Z4109⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1105,Z2220,Z3412⟩,⟨(R Z410 u137 137),Z1434,Z2382,Z3868⟩,⟨Z671,Z1750,Z2630,Z4001⟩,⟨Z868,(R Z1957 u118 118),(R u121 Z2941 121),Z4133⟩⟩,⟨⟨Z184,(R u71 Z1163 71),Z2276,Z3496⟩,⟨Z493,(R Z1495 u94 94),Z2435,Z3936⟩,⟨(R u7 Z722 7),Z1813,(R u37 Z2712 37),(R Z4024 u26 26)⟩,⟨Z908,(R u56 Z2030 56),(R u121 Z3137 121),Z4160⟩⟩,⟨⟨(R u7 Z314 7),(R u96 Z1219 96),Z2332,Z3635⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u96 Z1583 96),(R u57 Z2490 57),Z3958⟩,⟨Z773,Z1857,(R u56 (R u54 Z2769 54) 56),Z4060⟩,⟨(R Z964 u91 91),(R u121 Z2100 121),(R (R (R Z3210 u94 94) u118 118) u122 122),(R Z964 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z992 u28 28) u52 52) u148 148),Z2124,Z3261⟩,⟨(R u71 Z320 71),(R u57 (R u27 Z1248 27) 57),Z2340,Z3647⟩,⟨(R Z593 u74 74),(R u96 Z1637 96),(R Z2511 u33 33),Z3964⟩,⟨(R u96 Z787 96),Z1870,(R u56 Z2807 56),Z4086⟩⟩,⟨⟨(R u1 Z39 1),Z1054,Z2185,Z3327⟩,⟨(R u71 Z367 71),(R u27 Z1352 27),Z2366,Z3757⟩,⟨Z631,Z1712,(R Z2590 u118 118),Z3987⟩,⟨(R u1 Z830 1),(R u37 Z1906 37),(R u57 Z2925 57),Z4116⟩⟩,⟨⟨Z155,(R (R Z1127 u94 94) u118 118),Z2253,Z3430⟩,⟨(R Z436 u74 74),Z1450,(R Z2407 u63 63),(R Z3904 u26 26)⟩,⟨(R (R Z699 u74 74) u94 94),Z1757,Z2645,Z4008⟩,⟨Z892,(R u37 (R u7 Z1974 7) 37),(R u121 Z3036 121),Z4141⟩⟩,⟨⟨Z190,(R u71 Z1172 71),(R u37 Z2290 37),Z3598⟩,⟨(R u27 Z503 27),Z1509,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3942 u26 26)⟩,⟨(R u71 Z742 71),Z1822,(R Z2748 u118 118),(R Z4029 u26 26)⟩,⟨Z918,(R Z2060 u120 120),(R u121 Z3149 121),Z918⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1011,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u96 Z3300 96)⟩,⟨(R u71 Z332 71),(R u57 Z1254 57),Z2344,Z3665⟩,⟨Z597,(R u96 Z1650 96),(R u121 Z2525 121),Z3970⟩,⟨(R u96 Z796 96),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2843,Z4094⟩⟩,⟨⟨(R u65 Z64 65),Z1064,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3357⟩,⟨Z387,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2370,Z3820⟩,⟨Z641,Z1728,Z2594,Z3991⟩,⟨(R u65 Z845 65),(R u54 (R u37 Z1913 37) 54),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4122⟩⟩,⟨⟨Z159,(R u7 Z1137 7),Z2262,Z3469⟩,⟨Z451,(R Z1470 u157 157),Z2414,Z3919⟩,⟨(R (R Z704 u74 74) u94 94),Z1762,Z2689,Z4012⟩,⟨Z899,(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57),Z4147⟩⟩,⟨⟨Z287,Z1183,(R u101 Z2311 101),Z3604⟩,⟨(R Z544 u91 91),(R (R Z1526 u26 26) u32 32),Z2482,Z3949⟩,⟨(R u71 Z749 71),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u54 Z2758 54),Z4053⟩,⟨Z924,(R u57 Z2074 57),(R u54 Z3178 54),Z924⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1022,Z2154,Z3318⟩,⟨(R u7 Z340 7),(R u121 Z1279 121),Z2349,Z3696⟩,⟨Z605,(R u96 (R Z1655 u94 94) 96),Z2541,Z3974⟩,⟨(R u96 Z803 96),(R u101 Z1892 101),(R Z2856 u120 120),Z4105⟩⟩,⟨⟨(R u65 Z71 65),(R u54 Z1091 54),Z2217,Z3385⟩,⟨(R u1 Z398 1),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2374,Z3825⟩,⟨Z652,(R Z1735 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3997⟩,⟨Z859,(R u101 Z1936 101),(R u121 Z2938 121),(R Z4130 u63 63)⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1148 7),(R Z2273 u124 124),Z3488⟩,⟨(R Z461 u26 26),Z1490,Z2427,Z3926⟩,⟨(R u7 Z713 7),(R (R Z1788 u3 3) u33 33),(R u54 (R u37 Z2703 37) 54),(R Z4021 u26 26)⟩,⟨Z905,(R u56 Z2025 56),(R u57 Z3124 57),Z4153⟩⟩,⟨⟨(R u7 Z304 7),(R u56 Z1201 56),Z2325,Z3612⟩,⟨Z548,(R (R Z1577 u32 32) u63 63),Z2486,Z3953⟩,⟨Z765,Z1852,(R u56 (R u54 Z2766 54) 56),Z4057⟩,⟨(R u27 Z935 27),(R Z2086 u33 33),(R (R (R Z3206 u94 94) u118 118) u122 122),(R u27 Z935 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1041,(R (R Z2168 u74 74) u122 122),Z3322⟩,⟨(R u7 Z344 7),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2359,Z3752⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3980⟩,⟨(R u1 Z817 1),(R u101 Z1899 101),(R u56 (R u54 Z2875 54) 56),Z4112⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1108,Z2221,Z3417⟩,⟨(R u65 Z424 65),(R u96 Z1437 96),Z2383,Z3896⟩,⟨(R Z675 u142 142),Z1752,Z2641,Z4004⟩,⟨Z876,Z1958,(R u121 Z2942 121),Z4134⟩⟩,⟨⟨Z185,(R u71 Z1165 71),(R u37 Z2278 37),Z3505⟩,⟨Z494,(R Z1496 u94 94),Z2439,(R Z3938 u63 63)⟩,⟨(R u7 Z723 7),Z1814,(R u37 Z2714 37),(R Z4025 u26 26)⟩,⟨Z909,(R u56 Z2031 56),(R u121 Z3138 121),(R Z4161 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R u96 Z1222 96),Z2333,Z3637⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u96 Z1588 96),(R u57 Z2493 57),(R Z3959 u63 63)⟩,⟨Z776,Z1858,(R u54 Z2770 54),Z4063⟩,⟨(R Z969 u91 91),(R u121 Z2102 121),Z3245,(R Z969 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z994 u28 28) u52 52) u148 148),Z2126,Z3262⟩,⟨(R u71 Z327 71),(R u57 (R u27 Z1250 27) 57),Z2341,Z3651⟩,⟨(R Z594 u74 74),(R u96 Z1639 96),(R u121 Z2516 121),Z3967⟩,⟨(R u96 Z790 96),(R u37 Z1873 37),(R u56 Z2810 56),Z4088⟩⟩,⟨⟨(R u1 Z43 1),Z1056,Z2188,Z3328⟩,⟨(R u71 Z368 71),(R u27 Z1353 27),Z2367,Z3769⟩,⟨Z632,Z1723,(R Z2591 u122 122),Z3988⟩,⟨(R Z833 u145 145),(R u54 (R u37 Z1908 37) 54),(R u57 Z2926 57),Z4118⟩⟩,⟨⟨Z156,(R (R Z1128 u94 94) u118 118),Z2254,Z3443⟩,⟨Z441,Z1461,(R Z2408 u63 63),Z3908⟩,⟨(R (R Z701 u74 74) u94 94),Z1758,Z2646,Z4009⟩,⟨Z894,(R u101 (R u71 Z1988 71) 101),(R u121 Z3037 121),Z4142⟩⟩,⟨⟨Z247,(R u71 Z1174 71),(R Z2299 u173 173),Z3601⟩,⟨(R u27 Z509 27),Z1510,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3944⟩,⟨(R u71 Z745 71),Z1825,(R u56 (R u54 Z2754 54) 56),(R Z4032 u26 26)⟩,⟨(R u27 Z919 27),Z2064,(R u121 Z3150 121),(R u27 Z919 27)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1017,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u96 Z3306 96)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1268 121),Z2345,Z3666⟩,⟨(R Z598 u74 74),(R u96 Z1651 96),(R u121 Z2529 121),Z3971⟩,⟨(R u96 Z798 96),(R u101 Z1889 101),Z2847,Z4100⟩⟩,⟨⟨(R u65 Z65 65),(R Z1072 u69 69),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3359⟩,⟨(R u1 Z389 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2371,Z3821⟩,⟨Z644,Z1729,Z2610,Z3992⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),(R u121 Z2935 121),Z4123⟩⟩,⟨⟨Z160,(R u7 Z1139 7),Z2264,Z3470⟩,⟨Z453,(R Z1472 u157 157),Z2418,Z3920⟩,⟨Z705,Z1765,(R (R Z2698 u120 120) u124 124),Z4015⟩,⟨Z901,Z2011,(R u57 Z3111 57),Z4148⟩⟩,⟨⟨Z290,(R u56 Z1189 56),(R u101 Z2317 101),Z3608⟩,⟨(R Z545 u91 91),Z1553,Z2483,Z3950⟩,⟨Z758,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u54 Z2762 54),Z4054⟩,⟨(R u27 Z926 27),(R u57 Z2076 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u27 Z926 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1023,(R Z2164 u122 122),Z3319⟩,⟨(R u7 Z341 7),(R u121 Z1280 121),Z2351,Z3701⟩,⟨Z609,(R u96 (R Z1656 u94 94) 96),(R u54 Z2547 54),Z3975⟩,⟨(R u96 Z804 96),(R u101 Z1895 101),(R u56 (R u54 Z2862 54) 56),Z4106⟩⟩,⟨⟨(R Z87 u74 74),(R u54 Z1094 54),Z2218,Z3386⟩,⟨(R u1 Z402 1),(R u96 Z1431 96),Z2375,Z3854⟩,⟨Z664,(R Z1737 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3998 u63 63)⟩,⟨Z864,(R u101 Z1938 101),(R u121 Z2939 121),(R Z4131 u63 63)⟩⟩,⟨⟨Z182,(R u7 Z1149 7),(R Z2274 u124 124),Z3491⟩,⟨(R Z464 u26 26),Z1493,Z2430,Z3928⟩,⟨(R u7 Z714 7),(R (R Z1791 u3 3) u33 33),(R u54 (R u37 Z2706 37) 54),(R Z4022 u26 26)⟩,⟨Z906,(R u56 Z2028 56),(R u121 Z3132 121),Z4156⟩⟩,⟨⟨(R u7 Z305 7),(R u96 Z1210 96),Z2329,Z3613⟩,⟨Z551,(R u96 Z1581 96),Z2487,Z3954⟩,⟨Z769,Z1855,(R u56 (R u54 Z2767 54) 56),Z4058⟩,⟨(R Z940 u3 3),(R u121 Z2093 121),(R (R Z3207 u94 94) u122 122),(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨Z35,(R Z1046 u5 5),(R (R Z2169 u74 74) u122 122),Z3323⟩,⟨(R Z360 u136 136),(R (R Z1338 u74 74) u122 122),Z2361,Z3753⟩,⟨Z626,(R u101 (R u65 Z1698 65) 101),Z2583,(R Z3981 u26 26)⟩,⟨(R u1 Z819 1),(R u101 Z1901 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z4113 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1123 u94 94),Z2222,Z3424⟩,⟨(R u65 Z427 65),(R (R Z1444 u91 91) u124 124),Z2386,Z3898⟩,⟨(R Z678 u142 142),Z1753,Z2642,Z4005⟩,⟨Z877,(R u37 (R u7 Z1962 7) 37),(R u121 Z2943 121),Z4135⟩⟩,⟨⟨Z186,(R u71 Z1167 71),(R u37 Z2281 37),Z3521⟩,⟨(R u27 Z496 27),(R Z1497 u94 94),Z2450,Z3939⟩,⟨(R u7 Z725 7),Z1817,(R u101 Z2738 101),(R Z4026 u26 26)⟩,⟨Z910,Z2033,(R u121 Z3142 121),(R Z4167 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R u96 Z1225 96),Z2335,Z3641⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u96 Z1589 96),(R u57 Z2497 57),Z3960⟩,⟨(R Z779 u32 32),Z1859,(R u54 Z2771 54),(R Z4064 u63 63)⟩,⟨Z970,(R u121 Z2106 121),Z3258,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R Z995 u28 28) u52 52) u148 148),Z2135,Z3263⟩,⟨(R u71 Z328 71),(R u57 (R u27 Z1251 27) 57),Z2342,Z3661⟩,⟨(R Z595 u74 74),(R u96 Z1641 96),(R u121 Z2519 121),Z3968⟩,⟨(R u96 Z794 96),(R u37 Z1879 37),(R u56 Z2813 56),Z4090⟩⟩,⟨⟨(R u1 Z44 1),Z1058,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u71 Z369 71),(R u27 Z1355 27),Z2368,Z3773⟩,⟨Z635,Z1726,(R (R Z2592 u118 118) u122 122),Z3989⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),(R u57 Z2927 57),Z4120⟩⟩,⟨⟨Z157,Z1129,Z2256,Z3446⟩,⟨Z444,(R Z1468 u157 157),Z2409,Z3914⟩,⟨(R Z702 u94 94),Z1760,Z2676,Z4010⟩,⟨Z895,(R u101 (R u71 Z1997 71) 101),(R u121 Z3039 121),Z4145⟩⟩,⟨⟨Z264,(R u71 Z1175 71),(R u101 Z2304 101),Z3602⟩,⟨(R Z515 u3 3),Z1520,Z2465,Z3947⟩,⟨(R u71 Z746 71),Z1831,(R u56 (R u54 Z2755 54) 56),(R (R Z4033 u26 26) u63 63)⟩,⟨Z921,(R u57 Z2067 57),Z3158,Z921⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1019,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3311 u120 120) u124 124)⟩,⟨Z334,(R u121 Z1270 121),Z2346,Z3668⟩,⟨Z599,(R u96 (R Z1653 u94 94) 96),(R u121 Z2532 121),Z3972⟩,⟨(R u96 Z800 96),(R u101 Z1890 101),Z2850,(R Z4102 u63 63)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1075 u69 69),Z2197,Z3382⟩,⟨(R u1 Z395 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2372,Z3823⟩,⟨(R Z647 u69 69),Z1732,Z2613,Z3993⟩,⟨(R u65 Z854 65),(R u101 Z1933 101),(R u121 Z2936 121),Z4128⟩⟩,⟨⟨Z161,(R u7 Z1141 7),Z2267,Z3471⟩,⟨Z455,(R Z1473 u157 157),Z2420,Z3922⟩,⟨(R u7 Z707 7),Z1773,(R (R Z2699 u120 120) u124 124),(R Z4016 u63 63)⟩,⟨Z903,Z2022,(R u57 Z3112 57),Z4151⟩⟩,⟨⟨Z293,Z1194,(R u101 Z2320 101),Z3609⟩,⟨Z546,(R u27 Z1564 27),Z2484,Z3951⟩,⟨Z759,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 (R u54 Z2764 54) 56),Z4055⟩,⟨Z930,(R u57 Z2080 57),Z3187,Z930⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1028,(R (R Z2166 u74 74) u122 122),Z3320⟩,⟨(R u7 Z342 7),Z1316,Z2356,Z3746⟩,⟨Z615,(R u96 Z1657 96),Z2551,Z3978⟩,⟨Z811,(R u101 Z1896 101),(R u56 (R u54 Z2863 54) 56),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1103,Z2219,Z3390⟩,⟨(R u1 Z405 1),(R u96 Z1432 96),Z2376,Z3866⟩,⟨Z668,Z1749,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3999 u26 26)⟩,⟨Z865,(R u101 Z1940 101),(R u121 Z2940 121),Z4132⟩⟩,⟨⟨Z183,(R Z1151 u151 151),(R Z2275 u124 124),Z3495⟩,⟨(R Z465 u26 26),(R Z1494 u94 94),Z2432,Z3930⟩,⟨(R u7 Z716 7),Z1799,(R u54 (R u37 Z2710 37) 54),(R Z4023 u26 26)⟩,⟨Z907,Z2029,(R u121 Z3136 121),(R Z4157 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R u96 Z1213 96),Z2330,Z3632⟩,⟨Z557,(R u96 Z1582 96),Z2488,Z3955⟩,⟨Z771,Z1856,(R u56 (R u54 Z2768 54) 56),Z4059⟩,⟨Z944,(R u121 Z2096 121),(R (R (R Z3209 u94 94) u118 118) u122 122),Z944⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1051,Z2170,Z3324⟩,⟨(R u71 Z362 71),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2362,Z3754⟩,⟨Z628,(R u101 (R u65 Z1703 65) 101),(R (R Z2588 u118 118) u122 122),Z3983⟩,⟨(R u1 Z821 1),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4114⟩⟩,⟨⟨Z141,(R (R Z1124 u94 94) u118 118),Z2250,Z3425⟩,⟨(R u65 Z430 65),Z1447,Z2389,Z3900⟩,⟨Z680,Z1754,Z2643,Z4006⟩,⟨Z880,(R u37 (R u7 Z1971 7) 37),(R u121 Z2944 121),Z4138⟩⟩,⟨⟨Z187,(R u71 Z1169 71),(R u37 Z2285 37),Z3524⟩,⟨Z497,(R Z1498 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3940⟩,⟨(R u71 Z736 71),Z1818,(R u101 Z2742 101),(R Z4027 u26 26)⟩,⟨Z913,Z2048,(R u121 Z3143 121),Z913⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1231 u120 120),Z2336,Z3644⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1594,(R u57 Z2499 57),Z3961⟩,⟨(R Z782 u32 32),Z1861,(R u54 Z2773 54),Z4083⟩,⟨Z976,Z2112,Z3259,Z976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440743 ok2440743)
