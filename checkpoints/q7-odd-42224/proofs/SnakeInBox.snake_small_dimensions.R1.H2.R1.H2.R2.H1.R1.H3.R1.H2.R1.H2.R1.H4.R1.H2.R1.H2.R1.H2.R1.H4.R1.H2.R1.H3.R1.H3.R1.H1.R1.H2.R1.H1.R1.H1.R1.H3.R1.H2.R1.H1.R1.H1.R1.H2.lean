import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2482209 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597620) (lf 155653) (lf 155653)) (lf 125905692565667) (lf 1053962173398220994) (lf 1135037413930598604)) (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 33538393350181) (lf 47834326425623) (lf 141304224768237)) (node (lf 954848893111255172) (lf 12148170899) (lf 105181121517887267174711324) (lf 3309863)) (node (lf 4228112407) (lf 1630403) (lf 13060772241828668530722) (lf 14228185172))) (node (node (node (lf 2483101701) (lf 117660227125306) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 8707854109071898083468) (lf 131407344877774)) (node (lf 1695919) (lf 1062944631225090188) (lf 119311441764505) (lf 7382745150)) (node (lf 963857191810515078) (lf 101716973658265) (lf 139103053652125) (lf 3178821)) (node (lf 18144022470681) (lf 125908377215173) (lf 130307497435301) (lf 116558433779736))) (node (node (node (lf 22541129293829) (lf 1597519) (lf 22541129293829) (lf 22541129293829)) (lf 26940786647049) (lf 5436416017) (lf 2023635)) (node (lf 14026940553) (lf 12819226795) (lf 6241869851) (lf 3350935)) (node (lf 32437673631771) (lf 68723570860061) (lf 123710025162911) (lf 3260753)) (node (lf 106113677861009) (lf 1646665) (lf 135805726957799) (lf 123155772080156))) (node (node (node (lf 92919001391241) (lf 14228774996) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 14430134419) (lf 1007723)) (node (lf 12147957907) (lf 106114751783085) (lf 53332555816989) (lf 3277079)) (node (lf 51131384602653) (lf 106115691405471) (lf 141302345474265) (lf 3342691)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 7449960547) (lf 126455112319016)))) (node (node (node (node (lf 1106053) (lf 14228553812) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 253969) (lf 138553498501216) (lf 253969) (lf 253969)) (lf 270240719472721932) (lf 47834259308566) (lf 1153060609606910172)) (node (lf 1677910035) (lf 12416622757) (lf 139103053766869) (lf 3244331)) (node (lf 10805829787) (lf 46734412161093) (lf 15772475619) (lf 15436144742))) (node (node (node (lf 1122437) (lf 138550948364346) (lf 1122437) (lf 1122437)) (lf 6912532515) (lf 778319) (lf 901168)) (node (lf 2214731789) (lf 4228259887) (lf 123709622493385) (lf 17249042624)) (node (lf 2147688470) (lf 1531963) (lf 53332690034775) (lf 3227975)) (node (lf 53328528777241) (lf 125908377182341) (lf 1044961022799544484) (lf 126454038577176))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 26391030824968) (lf 1008921229322190992) (lf 2056371)) (node (lf 1204243) (lf 16040583343) (lf 14967087323) (lf 3326217)) (node (lf 10404368998033204142098) (lf 1423205656064114716) (lf 53332690051153) (lf 3277139)) (node (lf 1335331) (lf 43985364631620) (lf 9076843046387410583718) (lf 94569274638376))) (node (node (node (lf 6198790635083801870468) (lf 15302516836) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994736881380318601250) (lf 50583239802948) (lf 8255135803)) (node (lf 14295670931) (lf 106114751766673) (lf 53332555767885) (lf 3277083)) (node (lf 10537361549) (lf 106115691389089) (lf 9445746397716005191888) (lf 3219847)) (node (lf 55528088969251) (lf 876621) (lf 15906726115) (lf 12886310956)))) (node (node (node (node (lf 1204359) (lf 15436513382) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 14832771277) (lf 909419)) (node (lf 1187975) (lf 130303739125925) (lf 9076798002144061571270) (lf 140754468831452)) (node (lf 2080563219) (lf 3422871575) (lf 139103322218709) (lf 3178801)) (node (lf 10671579287) (lf 55530236715013) (lf 55531981545509) (lf 94568200896536))) (node (node (node (lf 1351813) (lf 1695936) (lf 1351813) (lf 1351813)) (lf 127004935774371) (lf 1827023) (lf 1007699)) (node (lf 5435957257) (lf 4228243495) (lf 1008925627905638600) (lf 3195139)) (node (lf 10805780631) (lf 138001260044443) (lf 53332690001951) (lf 3195211)) (node (lf 87046200935750735069642768) (lf 1630279) (lf 61029808365639) (lf 12080873500))) (node (node (node (lf 9740061028098951421956) (lf 13893173320) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8560118009301034123428) (lf 5704933395) (lf 1126035161941164210)) (node (lf 1269907) (lf 3288719405) (lf 14967070931) (lf 3162383)) (node (lf 102814874558611) (lf 4228341807) (lf 53332622934048) (lf 3244383)) (node (lf 6644097059) (lf 119310502125765) (lf 128108608659625) (lf 13087604776))) (node (node (node (lf 42334217707533) (lf 16913129596) (lf 42334217707533) (lf 42334217707533)) (lf 129204227498147) (lf 6174711876) (lf 16846250171)) (node (lf 12147957893) (lf 1466419) (lf 53332555702301) (lf 3293473)) (node (lf 990879889489084556) (lf 141300197695649) (lf 9445746397715736690848) (lf 11543830572)) (node (lf 55528088969221) (lf 1679555) (lf 9224444023324234498218) (lf 116559775957036)))) (node (node (node (node (lf 1597603) (lf 109963645616186) (lf 1597603) (lf 1597603)) (lf 6641602578041397330052) (lf 13758931085) (lf 909359)) (node (lf 1302663) (lf 792728653582860428) (lf 9076798002144061472918) (lf 7449862207)) (node (lf 118207768879251) (lf 3355754518) (lf 139103322218653) (lf 3277117)) (node (lf 14966579351) (lf 11953940561512800755716) (lf 6778552356) (lf 13087473688))) (node (node (node (lf 1237127) (lf 15302393956) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 5436448841) (lf 679987)) (node (lf 2951695242168969035784) (lf 11879702695) (lf 1008925627771322520) (lf 3260675)) (node (lf 14563942553) (lf 1126004372998013082) (lf 6376054815) (lf 3342667)) (node (lf 123708011454623) (lf 1468229559387799623) (lf 60480052543558) (lf 109961632350236))) (node (node (node (lf 110510650499205) (lf 125357748158536) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034107016) (lf 14430150867) (lf 1024123)) (node (lf 12013723795) (lf 3288702993) (lf 9224371956933029675162) (lf 3293455)) (node (lf 981871590655615122) (lf 4228341791) (lf 123710025212065) (lf 3342687)) (node (lf 12013838499) (lf 128107668971721) (lf 128108541542568) (lf 116559507521576))) (node (node (node (lf 9887797121270329483268) (lf 126458065109076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167022243) (lf 14564368581) (lf 8389607516)) (node (lf 14295474309) (lf 3959840803) (lf 68725718556701) (lf 3309861)) (node (lf 4228128799) (lf 1153027620231119008) (lf 7181475939) (lf 1597575)) (node (lf 95119098552483) (lf 1925327) (lf 139104127590605) (lf 126455380754476))))) (node (node (node (node (node (lf 286725) (lf 13423247432) (lf 286725) (lf 286725)) (lf 125906229436579) (lf 1679437) (lf 1135037413930598572)) (node (node (lf 112711552966797) (lf 138552827412566) (lf 112711552966797) (lf 112711552966797)) (lf 270242368941539364) (lf 52232641372183) (lf 141304224768221)) (node (lf 954862087519223940) (lf 12550824099) (lf 123709890978005) (lf 3326247)) (node (lf 6375596055) (lf 1728707) (lf 15504023779) (lf 14362402902))) (node (node (node (lf 4630585349) (lf 123157785346106) (lf 4630585349) (lf 4630585349)) (lf 3154452519) (lf 1695823) (lf 131407344681134)) (node (lf 927837191354318982) (lf 1062946280693858444) (lf 123709622509769) (lf 67077592039486)) (node (lf 1253401) (lf 106115288604825) (lf 8265136760400524181660) (lf 3195205)) (node (lf 53328528793629) (lf 117111478853765) (lf 1062977070778040516) (lf 117657945423896))) (node (node (node (lf 22541666164741) (lf 1695939) (lf 22541666164741) (lf 22541666164741)) (lf 26391030841380) (lf 6510223377) (lf 2023603)) (node (lf 11879587985) (lf 16040452267) (lf 6376087635) (lf 3178761)) (node (lf 32437539397651) (lf 68723570745373) (lf 1008928926708908190) (lf 3342673)) (node (lf 123708011454617) (lf 44535120453701) (lf 9076870068535266394310) (lf 125354795368476))) (node (node (node (lf 110511187435657) (lf 14362992726) (lf 110511187435657) (lf 110511187435657)) (lf 10994520702001000833058) (lf 14698569875) (lf 1007707)) (node (lf 14295441555) (lf 106114751783081) (lf 68725718605909) (lf 3326231)) (node (lf 414364153214640154) (lf 105565935485086) (lf 141302345441489) (lf 3285391)) (node (lf 8338730055520019054755) (lf 8560262142083443769480) (lf 7449960491) (lf 138549740404776)))) (node (node (node (node (lf 1204357) (lf 14362771542) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 6241755149) (lf 1135037413527748780)) (node (node (lf 385041) (lf 126459138850916) (lf 385041) (lf 385041)) (lf 270242368941490188) (lf 51682885550102) (lf 140754468946156)) (node (lf 47830433718291) (lf 101167217918116) (lf 121510733455517) (lf 3260715)) (node (lf 10805829783) (lf 55530505183301) (lf 15504007331) (lf 16912539772))) (node (node (node (lf 13221568645) (lf 1597632) (lf 13221568645) (lf 13221568645)) (lf 6912598055) (lf 909391) (lf 7382630448)) (node (lf 5435957261) (lf 7449485359) (lf 123709622493337) (lf 17248813248)) (node (lf 1677901832) (lf 4501284810151336230954) (lf 6510338139) (lf 3293511)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 1062975421309026468) (lf 138548666662936))) (node (node (node (lf 40133852274697) (lf 15302418532) (lf 40133852274697) (lf 40133852274697)) (lf 128105521160357) (lf 1728595) (lf 1859795)) (node (lf 1812127763) (lf 8781505959783715651750) (lf 14832853203) (lf 3178765)) (node (lf 10404369013426501156891) (lf 11658900734477227884572) (lf 53332690051105) (lf 3277149)) (node (lf 2617548835) (lf 40136872591368) (lf 9076870068535266164902) (lf 12080971816))) (node (node (node (lf 7379382255801213173892) (lf 15435874383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 96218878664867) (lf 6174711890) (lf 16980599019)) (node (lf 10537345157) (lf 106114751733905) (lf 68725987057749) (lf 3178785)) (node (lf 14832345243) (lf 141300197744825) (lf 8302034753247350751392) (lf 10201653272)) (node (lf 55528357404707) (lf 876635) (lf 15906726059) (lf 13087637548)))) (node (node (node (node (lf 1335431) (lf 16912908412) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 15906513101) (lf 7449960495)) (node (lf 1302673) (lf 130303739125901) (lf 8191327264458147414166) (lf 8255299679)) (node (lf 5838659603) (lf 4228177943) (lf 123709890928797) (lf 3178813)) (node (lf 12819095707) (lf 55531042086981) (lf 6778798148) (lf 12080840728))) (node (node (node (lf 1613957) (lf 14228652116) (lf 1613957) (lf 1613957)) (lf 127005338427555) (lf 1958095) (lf 1007667)) (node (lf 3288604689) (lf 7449468967) (lf 1008925627905638552) (lf 3219847)) (node (lf 10268893321) (lf 855786745484361882) (lf 6510338079) (lf 3244363)) (node (lf 10625756950164884652048) (lf 56630687899719) (lf 61029808365607) (lf 102265050841116))) (node (node (node (lf 9740205143287027277828) (lf 116561655005256) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8560081976655523119240) (lf 6107619411) (lf 16577781975)) (node (lf 1466515) (lf 3288719401) (lf 16846151899) (lf 3211535)) (node (lf 120409073885339) (lf 4228341791) (lf 53332622835744) (lf 3277151)) (node (lf 3615787041520735256611) (lf 110514274869385) (lf 128108608430249) (lf 109962437656616))) (node (node (node (lf 24740957888517) (lf 117661971955796) (lf 24740957888517) (lf 24740957888517)) (lf 129205167038635) (lf 121510330785989) (lf 16846119099)) (node (lf 14295441541) (lf 483379) (lf 68725987057693) (lf 3326241)) (node (lf 1302559) (lf 141300197630113) (lf 9445746396616225063072) (lf 1474695)) (node (lf 55528357404677) (lf 1794253) (lf 139104127639781) (lf 117659287601196)))) (node (node (node (node (lf 873787397950718084) (lf 12482895930) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 15906611405) (lf 7449960551)) (node (lf 1433735) (lf 1062946280693907620) (lf 9076798001593970114710) (lf 8188182622)) (node (lf 118208171548823) (lf 4161060886) (lf 139103053717709) (lf 3309885)) (node (lf 14966841503) (lf 117111747322053) (lf 130307497681093) (lf 109961363914776))) (node (node (node (lf 1368199) (lf 15436611686) (lf 1368199) (lf 1368199)) (lf 26940786663461) (lf 6510223437) (lf 67076786634802)) (node (lf 10805715085) (lf 12819243183) (lf 1794139) (lf 3285391)) (node (lf 14564139161) (lf 1126002723126591642) (lf 105784551419033653416149022) (lf 3178833)) (node (lf 106113677893785) (lf 127008023060679) (lf 60480052543526) (lf 13892812828))) (node (node (node (lf 92919001325701) (lf 126457259802696) (lf 92919001325701) (lf 92919001325701)) (lf 1400875) (lf 14698586323) (lf 8389615723)) (node (lf 12013756563) (lf 3288670225) (lf 1810525) (lf 3326223)) (node (lf 981886983952621714) (lf 516143) (lf 141302345490649) (lf 3195235)) (node (lf 15235063971) (lf 8560262142083443769540) (lf 128108541313192) (lf 117659019165736))) (node (node (node (lf 86321394720901) (lf 138552693194836) (lf 86321394720901) (lf 86321394720901)) (lf 1053937981860438178) (lf 14832804037) (lf 8389607484)) (node (lf 14295670941) (lf 3959840787) (lf 68725718491165) (lf 3326245)) (node (lf 6375612447) (lf 1153027620231053472) (lf 6778806307) (lf 13422878792)) (node (lf 99517145063587) (lf 1794243) (lf 139104127590573) (lf 138550008840236))))) (node (node (node (node (node (lf 286739) (lf 1474639) (lf 286739) (lf 286739)) (lf 99517413531813) (lf 5436448837) (lf 1067481769849749676)) (node (node (lf 918820095555379332) (lf 125359358771296) (lf 918820095555379332) (lf 918820095555379332)) (lf 216197523944275980) (lf 51682885648454) (lf 139105067180253)) (node (lf 1237015) (lf 12550824083) (lf 139103322218715) (lf 3162411)) (node (lf 6375858207) (lf 1859779) (lf 15772459235) (lf 15033491552))) (node (node (node (lf 4630814725) (lf 125356808634426) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 663631) (lf 7449747505)) (node (lf 1187857) (lf 1433647) (lf 123709622509721) (lf 141304224555201)) (node (lf 18143619768329) (lf 101716906541208) (lf 9298154428528259072156) (lf 3227973)) (node (lf 53328528793625) (lf 125907571875973) (lf 1062977070778040484) (lf 123155503644696))) (node (node (node (lf 40133852209157) (lf 14228676692) (lf 40133852209157) (lf 40133852209157)) (lf 22542538801160) (lf 101553310987325458780586000) (lf 2056419)) (node (lf 14027202705) (lf 12819226791) (lf 6376087579) (lf 3211529)) (node (lf 50031738724379) (lf 1423171021246398492) (lf 1004422578034032798) (lf 3195219)) (node (lf 123708011454609) (lf 40136939708425) (lf 9076870068535266394278) (lf 126454307012636))) (node (node (node (lf 110512261177481) (lf 15033172047) (lf 110512261177481) (lf 110512261177481)) (lf 10994736874783114616866) (lf 1744981) (lf 1007675)) (node (lf 12147990675) (lf 106114751766697) (lf 51133398294557) (lf 3195163)) (node (lf 414364153214640140) (lf 105015844126878) (lf 141302345441441) (lf 3252619)) (node (lf 1351717) (lf 8560262142083443753096) (lf 549499634860179498) (lf 12081004588)))) (node (node (node (node (lf 1335429) (lf 15033860192) (lf 1335429) (lf 1335429)) (lf 125906229469349) (lf 414375151351136268) (lf 1957999)) (node (node (lf 385055) (lf 138553766936676) (lf 385055) (lf 385055)) (lf 97318390292645) (lf 122610110881943) (lf 140754468946140)) (node (lf 2080579607) (lf 4228276263) (lf 139103053766813) (lf 3309867)) (node (lf 12819112095) (lf 55531042054213) (lf 15772442787) (lf 85772107743256))) (node (node (node (lf 1155205) (lf 13423345736) (lf 1155205) (lf 1155205)) (lf 10847144907794660253730) (lf 1712335) (lf 655408)) (node (lf 2214731785) (lf 4228243499) (lf 119311307448473) (lf 3162371)) (node (lf 17593863946248) (lf 4501284810151336230938) (lf 53332690034719) (lf 3342663)) (node (lf 53328528744465) (lf 8412634141899923931268) (lf 1062977070777794724) (lf 92369446043676))) (node (node (node (lf 40134926016521) (lf 15436636262) (lf 40134926016521) (lf 40134926016521)) (lf 128105521160329) (lf 5839167571) (lf 1859763)) (node (lf 369322658980085779) (lf 1450033) (lf 16846135515) (lf 3195149)) (node (lf 10404369013426501148690) (lf 1423205656064000028) (lf 53332555735073) (lf 3162463)) (node (lf 2885984291) (lf 43985364631560) (lf 9076870067985174806694) (lf 102265856147496))) (node (node (node (lf 1155085) (lf 15436734566) (lf 1155085) (lf 1155085)) (lf 102816082665643) (lf 5704925252) (lf 16980599003)) (node (lf 12147990681) (lf 797232803100295312) (lf 53332555767837) (lf 3211553)) (node (lf 10805813389) (lf 106115288670369) (lf 9445746397716005191840) (lf 10470088732)) (node (lf 24741763391493) (lf 1486246157188972620) (lf 16846282987) (lf 109962706092076)))) (node (node (node (node (lf 1335443) (lf 12886425658) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 14832738501) (lf 909415)) (node (lf 1433745) (lf 130304007577765) (lf 9076798002144061571222) (lf 8255299647)) (node (lf 5838725143) (lf 4161159206) (lf 139103322218701) (lf 3195197)) (node (lf 14966579355) (lf 55531042021381) (lf 6778798116) (lf 102264782405656))) (node (node (node (lf 13221798021) (lf 14362869846) (lf 13221798021) (lf 13221798021)) (lf 783718705347707014) (lf 1712209) (lf 811091)) (node (lf 5436088337) (lf 7449600047) (lf 977398781112287384) (lf 3227907)) (node (lf 119307817394327) (lf 1126004372998078634) (lf 6376087639) (lf 3260747)) (node (lf 106113677910173) (lf 1468220762757857351) (lf 56631493189671) (lf 12886179868))) (node (node (node (lf 9740205152083120300036) (lf 117661166649416) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8560118005452542083208) (lf 5839151123) (lf 16577773782)) (node (lf 1728659) (lf 26941055115281) (lf 14967070875) (lf 3244303)) (node (lf 120409073901723) (lf 516155) (lf 53332488618016) (lf 3293535)) (node (lf 11208532131) (lf 128107668906183) (lf 128108474212521) (lf 11274936360))) (node (node (node (lf 42334217805837) (lf 123159530176596) (lf 42334217805837) (lf 42334217805837)) (lf 102816082649251) (lf 14295916741) (lf 2072701)) (node (lf 14295670937) (lf 417827) (lf 68725718556749) (lf 3178789)) (node (lf 2214846491) (lf 869299194036617376) (lf 1859683) (lf 12483354682)) (node (lf 10773096719422698307588) (lf 1925325) (lf 130307900350637) (lf 123156845821996)))) (node (node (node (node (lf 1089541) (lf 13893058618) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 14832738445) (lf 7449960495)) (node (lf 1433759) (lf 8707655931444491223180) (lf 123709622509781) (lf 8188182590)) (node (lf 711652314142883974) (lf 106115288703145) (lf 121510330736797) (lf 3326269)) (node (lf 8191210140627843104918) (lf 125907840344261) (lf 130307766132933) (lf 10201194520))) (node (node (node (lf 1630343) (lf 16913006716) (lf 1630343) (lf 1630343)) (lf 22542605918217) (lf 6510223433) (lf 2056439)) (node (lf 14026940557) (lf 16040468655) (lf 6376104027) (lf 3293443)) (node (lf 7969822190145161576584) (lf 33539064438813) (lf 123710025195735) (lf 3211601)) (node (lf 106113677893777) (lf 7896134315035445444742) (lf 56631426072614) (lf 116558702215196))) (node (node (node (lf 110511187370117) (lf 138551887888456) (lf 110511187370117) (lf 110511187370117)) (lf 32438747504683) (lf 14295916691) (lf 8389615707)) (node (lf 14161240211) (lf 11215841098488869093392) (lf 53332555817045) (lf 3211543)) (node (lf 1286173) (lf 516127) (lf 141302345490641) (lf 3228003)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 128108407095464) (lf 123156577386536))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064422562) (lf 990910679573217476) (lf 68727664771132)) (node (lf 14295670917) (lf 12550840499) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 2080595991) (lf 1153027619828400288) (lf 7181492323) (lf 1105999)) (node (lf 125905424130211) (lf 1925315) (lf 130307497500845) (lf 12483723322))))) (node (node (node (node (node (lf 141839281831940) (lf 1695924) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552453) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (lf 270242368941539340) (lf 51682885648406) (lf 141304224653533)) (node (lf 17044108140563) (lf 12148170917) (lf 123709890977949) (lf 3195179)) (node (lf 3468267126628559306774) (lf 1613893) (lf 15369789603) (lf 15301927012))) (node (node (node (lf 306264566675865605) (lf 126456320278586) (lf 306264566675865605) (lf 306264566675865605)) (lf 6912548903) (lf 647239) (lf 901200)) (node (lf 1140957193) (lf 3288719399) (lf 119311441666201) (lf 17249042656)) (node (lf 17593863946248) (lf 105565532782744) (lf 1826911) (lf 3211591)) (node (lf 18143888220177) (lf 125908377247941) (lf 8707908163813707907236) (lf 125354526933016))) (node (node (node (lf 40134925950981) (lf 14362894422) (lf 40134925950981) (lf 40134925950981)) (lf 26391030841352) (lf 123709085524113) (lf 2056403)) (node (lf 7674638256168252833928) (lf 16040452263) (lf 4501428942933745877018) (lf 3227913)) (node (lf 32437673615379) (lf 1423205656064114732) (lf 1843297) (lf 3227987)) (node (lf 8264866511433774596240) (lf 44535120437257) (lf 8781695141208057757862) (lf 138548935098396))) (node (node (node (lf 110512261243017) (lf 15034081376) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609451) (lf 51132995625029) (lf 8255266875)) (node (lf 14295474323) (lf 97318390276241) (lf 68725718605853) (lf 3244315)) (node (lf 10805813403) (lf 106115691389105) (lf 141302345375905) (lf 3187075)) (node (lf 24741763391523) (lf 745549) (lf 16040960235) (lf 102266124582956)))) (node (node (node (node (lf 1597573) (lf 15302295652) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 14027432133) (lf 7449960551)) (node (node (lf 1216014783430770704) (lf 138553901154406) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 97318390292621) (lf 122609976533143) (lf 139105000063196)) (node (lf 5838675991) (lf 4228276247) (lf 123709890928845) (lf 3326251)) (node (lf 14966595743) (lf 46734143692805) (lf 1876069) (lf 92369177608216))) (node (node (node (lf 13221601413) (lf 1572943) (lf 13221601413) (lf 13221601413)) (lf 96218610196643) (lf 1695943) (lf 1007715)) (node (lf 3288473609) (lf 7449468971) (lf 123709622395033) (lf 3187075)) (node (lf 2147688456) (lf 4501284809600976371738) (lf 6510338135) (lf 3162443)) (node (lf 10625473221738958618640) (lf 8412670172895966150788) (lf 1892455) (lf 94568469331996))) (node (node (node (lf 40134926082057) (lf 16913031292) (lf 40134926082057) (lf 40134926082057)) (lf 6789194545579406164104) (lf 6107603027) (lf 1728691)) (node (lf 1237139) (lf 26941189365801) (lf 14832853147) (lf 3244301)) (node (lf 102815008792731) (lf 1564735) (lf 53332622934096) (lf 3211615)) (node (lf 2886000675) (lf 43985364615176) (lf 128108608659657) (lf 12886278184))) (node (node (node (lf 24740957921293) (lf 16912449615) (lf 24740957921293) (lf 24740957921293)) (lf 102815948431523) (lf 50583239802948) (lf 16980598971)) (node (lf 14295474329) (lf 864788446912512144) (lf 68725987057741) (lf 3277089)) (node (lf 14832345229) (lf 141300197695665) (lf 9445746397716005126304) (lf 11275395112)) (node (lf 55528357437477) (lf 1695949) (lf 16040943787) (lf 13892943916)))) (node (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 15906480325) (lf 7449927727)) (node (lf 1695889) (lf 130303739076749) (lf 9076770979996205891734) (lf 8255168575)) (node (lf 10256777031044749778962) (lf 4161159190) (lf 123709890863261) (lf 3244349)) (node (lf 12819095703) (lf 11953868503918762827780) (lf 55531914428452) (lf 12886147096))) (node (node (node (lf 1122439) (lf 15033958496) (lf 1122439) (lf 1122439)) (lf 1035923583015338118) (lf 53331750395977) (lf 811059)) (node (lf 5436219409) (lf 11879702699) (lf 1008925627905540248) (lf 3252619)) (node (lf 10805780617) (lf 1126004372998078618) (lf 6376087583) (lf 3293515)) (node (lf 106113677910169) (lf 1468229558850879559) (lf 61029808136231) (lf 13087506460))) (node (node (node (lf 92918464454789) (lf 123158724870216) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 12470404365078758055954) (lf 2056315)) (node (lf 10403111059) (lf 3288703017) (lf 14698569883) (lf 3260687)) (node (lf 120409073868947) (lf 4228341807) (lf 141302345490653) (lf 3318163)) (node (lf 11476967587) (lf 119310502109321) (lf 128108541542600) (lf 13892911144))) (node (node (node (lf 9887797112474236461060) (lf 125358553464916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167055019) (lf 121510599237829) (lf 68727731888189)) (node (lf 12147990661) (lf 417811) (lf 51132995575837) (lf 3227941)) (node (lf 2214846487) (lf 1153027620231119024) (lf 6913040483) (lf 1572999)) (node (lf 10773348923200854310916) (lf 1794255) (lf 139104127639725) (lf 125355869110316)))) (node (node (node (node (lf 872488965) (lf 116560715481146) (lf 872488965) (lf 872488965)) (lf 2751782947) (lf 15906480269) (lf 7449927727)) (node (lf 1695903) (lf 1062946280693907596) (lf 119311441764553) (lf 8188051518)) (node (lf 963853893275631750) (lf 106115288703129) (lf 139103053717661) (lf 3350935)) (node (lf 1318945) (lf 112713432342661) (lf 130307766132901) (lf 13892780056))) (node (node (node (lf 1122313) (lf 13423370312) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 53331750363153) (lf 2023651)) (node (lf 11879456905) (lf 11745452199) (lf 6241869907) (lf 3326211)) (node (lf 1269787) (lf 68723570860077) (lf 123710025195679) (lf 3244369)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 60480052314150) (lf 117658213859356))) (node (node (node (lf 110512261111941) (lf 14227767375) (lf 110512261111941) (lf 110512261111941)) (lf 32438613270563) (lf 14698602707) (lf 8389615675)) (node (lf 10537345171) (lf 97318524526761) (lf 68725987057755) (lf 3227927)) (node (lf 51131384569883) (lf 106115691405487) (lf 141302345490593) (lf 3309923)) (node (lf 12013854883) (lf 8560226109437932765320) (lf 1925227) (lf 125355600674856))) (node (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 1761367) (lf 8389361724)) (node (lf 810733705035399300) (lf 12148170915) (lf 105181121531399715726917660) (lf 3227943)) (node (lf 6375596059) (lf 1614019) (lf 6913024035) (lf 1695879)) (node (lf 99517413499043) (lf 1925339) (lf 139104127393965) (lf 1573044))))))
set_option maxRecDepth 524288 in
private def p2482209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c00389550db929ae0878318945317445144a698b2211b2533c0b3025d235629d83ed11aa1d3a358c6b1000d29961c683ca94c7185434e4a618c2a23122ecc5d907c9297e313862d0c220b6c46b4a5d84e20a6a52dc4eb0cf129662a386a69207030c4814a578c6e16523b0c0070b021afc38f876094ab09bc19a46e78ce20cd235ac149000e1ad43734a538a4e1242528c65b0cf11dd640e8774949f19c41398334949b196433c4a4b8a7214d446b4a49889e11aa44fc89f011d291e2c385aa947f28fc0474a458f06149c2494a438b06194c2e64a41811e06bc51fc6d10ece1baa51ec431085a15c224cc2270c2a16fa249c4930c82126251dc6530776126251cc21d044e260c3fc4a378b9e168a36bc7630dad0ce6192837486670ce43248332946b079415144cd899a133c19b4a33904614bc4104a31869e280a1d7c37f075d28be08c8494940308745004a2d89b62572515c2091453160c2d445a78412160c2d34a27843a0942512c4cb09921242511c60d119123f61bc837d032e23f2510c38707b5287e17588fc943b0ecc50a4a1b80c2031a50cc63108d1285e1d88a15889a1222509c43d0c59284632c867c941f041424a47758eea028a506c1050a4e1252505c20f0b4928260fc826f0531281e13781e2940b114c29484849407196434f46ad8ece1ab400347258eca1c92500c34f062927fe087812a93fb019c12b49fb887a18aa4fcc4eb12b927de084812a8d8f1d9436349f5892e126422f854293e7197c4f8c4f30cf91ce639c83ec93df190423e49ed8a1213624f5c43f079927a632585cc93cf190c18549e580ce0f824f1c57d0afe22924f0c4eb08d5275601f89d493bf043408488a8935f0e344d749dd809e276e21e83ce93b304144ebc5270935275610e824693a7043c18b471185d20b8405142dd85ba1c4404749d1835215524e7c1a9021e04a2369c6d3011d27361d989cb8aee16e20adc0d102b52726176837a938f06540ad49c5811e1cec3b386d0938713b423549c1825e04a4359c0490d6526fe27689bd88d618d42ca44118826104434849bb889a11aa4dcc649136f083448749b5883216aa4d9c43d0aa926c6324830a8e671ccc1f649af8aee164a4d6c54b025126ae1c68598935313b44d249a78b2e18d423649a5871a11c24d1c1a9133d26861c38470933f013c097499d8c8a17542d2499b8ba216924ccc34f059a0dd24cbc5ff0d2126561d385aa932707b412447358e961aee1f686bb0e69264604182a28d670bcc084810d000e1ac435986d3011e263e111835106292636323839b093e11f213ec2bf03ba09f24c5c04f025526261d285a8930f18bc2ca49618b0617444b04985887a0f324c1c5830ca60eec2e785c89303089c18a497f8ba209424bec475075525ee32c892a92f316544bbc62f0cf525d6113824292e70cd41998673032205624b8c227048925be068896d899e05624b5c31f0d5f0bf418541b1816a090c12482b1011e1b4435786eb0e7606c4027844492d30e9c23e49678b060e842e785a892cb083c1d485a892c7116c23e496183fa16921d1c5850b45017602e83a307c1257e1cd847c92bb19e44adc63108d51cbe357872f07d9256630a852f0d41255e2bb859492ab1da43584953888618b24a8c5e70c460b241618334929f0eec48c864b0b9125362f085929297065426a8542929311342434947879602c41e449458cca0caa4a1c6330d3d24c6172893092830d5418b49118386244249fc44b092924f61718375058a095a49dc3a10b4524e630a8626926f191434749358776126a398c73107d924ce33786a6926307e4127492f84de0cea496c8e5101524161af8904925714bc34f492583120cdc19d818d12490b7e16f80a29253095c0ea8258924f09bc14d49258582028a491c5830b452486109891f8bf6169248ec1ff0615246e20b84150d1124661dd8653092d245e32c867a922b197c33e49138c7a0cda488c6a506f9243e18e830a921b0e842d4490b845e093a484c01b120f0dfc1c083e0920b0d84051490385760634051490189e623fe1a1867e91fb0b8c05148fb816202bc31648f983f60c2a47bc2ff061523d61f183e1081e0eba473c58711cd23ce36e86e58ed21b92478c2e5040a0c7412748ef8bf61a2a476c4ed08e11c1e3b4870691d70c8419187fe908b211400d48e98f02218405148e781c6006a472c44d08d9205e40b877500351c2e3b1870a91c70c7c19087ce91c31754190820d04a9237e32685a891bb06540ac48db86aa1a7a46cc6170c1e235e04783ed0da623563b4873091a7147c34648d188b2125a467c66f0ca123360c880d70239232e30a86289193149c34d48c783261362462c2270b75230e22c8490918313e433e48bf811e015436887670d8522f60a78336917716ec31b83188db71cb4360c08f0d821b6a45cc4f30aa122de0ee8236916b06e40e280a291670e1c23648b1889a18ea457c31d06ed22b623186508437002c00a821a915705940b1807302860504454c007011e1ac43b486d28d6f001c35ac6b70d69229e24d8105062d229600383ed0d6a1d9439948a38cbe19ea388c6d10ece1c42450c1d704f60ff61fe801a913f1b4c44ec6b30d62087c003489b821e122244cc22b0c2e16ea44bc4870c720c5a44ac43b09e21552449c4e10a521542448c3a108f9) (ReplayFast.packedGroup 6 0x2cce5828b2308d613a42a68a5e966317ec3474b2f8cca2c9c5808128965b113c25e846a94d32c1453440b9835a02e2595c44f09ba14ac2634b25898a2c92580c66503062c02594c6d10da61c84358845108d611b42048398964f05e40bd869e947f28fc0d94b2581961ad2591c42b08521a6a05cc04905b6110c05c4b218cca14cc5804b1f85ae2b5e316862908762b5a58ec66506ae2c6e30c869c94d329a431c82f905f62c6623683950d6129a658b81e903e21ac42288a690c752c5e583859907261cc249bc9370b552c463eb8b10962b19ac3474b138c1a1712588c00f0032005c3ad4b0f869e0dd2586c5271617185434d4b098aa618943504b078af21652582c44f09ba11aa581c6110c512c061ac869e946f0e7451b406d80da0e1c21a842095ff04fc29384d895fb16541218575043a171257dc66b0be61a3a420c00f10812be6272846a956b20c455a4af78b9a21b257ac44d13852a4e0078a9295e71cbc39d4af18bf217cc55bc807156d2bbe0f7859495db19944954aeb842e2622574c66514c52b9e109830a95cb170c2e48ae3858e188a570c3bb0b06260c2e182c70c4608d42f381d50b492b7e16b8a1295bb1374274873895b718343144ad9887e10dc5654ad78c221cc256ac3b107912b4e35e8ad18e520eda567c2270aee16f254ac00f1529058e21a862c829b2b240d484ed0dae04a42a881630dd20424295814c959b023c36b870d0dd209940a4832e959714ac29988d6959301240d6812e958f013c1244ac593d2126a561c12f025201244ef4ac18086091255fc4510212033255ec2d500de0a2a551c861151f2a8c5474aa1801e2a8255dca9100920b6c1244ab988a211aa55bc019002e003c3b34ab58032005c00787688f6f1a3433686910bfe17dc4188aa300321eda559c1a9034a06b41a687150da52ac61118314952f207454b4aaf85fe1e6254bcaa3152d2a6e5518a9a955b01240974aab820a2502554c43b11ad2a9e29383b109252a962f180070e1a0992551c68d0d2219ac33685ff001d2a8600b80190ead2a7e0f2830a91e7032c0a488f3022d2a761dd85c30c961242548c35505e62a444a04a9b8d1a1a44335866d0bfe2a6600c80170f012a5e34686910cd619b42ff8a958032005c40b4a938032005c3af4a9195160c524c2c04f13092a3e34686910cd619b42ff884180322102013c073071e011c0f680269517088c5454a8d8ea614ea454c25d11512a2e10f89de95130e3c2384a8785ae18b2542c9df04460b3c1234a83843e079c1224a81884e1b6c1dc4a7f8b52169420b83aa94fb024c1764a7b8322035c0904a7990ca22a238fc71f115129de172832306e927b613786e7003125f633984d892a3124c24a8653077d244e2c28650920f0c1418183fa916f19cc421833690930b841748848909f190c489484d8a5614bc39c86bb0db21afc425c57b0c75212648280a3029e0cca422c4cf0ce62114423c3030675211633983fb10860c1419d45c78b8e18fc2e5484382ae0fea420c0170ed920fe136826f0e9a028a415c02f01091ede00b8768836305e40d847858132241a00dc78500351e663c587b68f031dac3cc47698eee1da23b3c7730ecd1db63c088448ecb1e0c3b247638f121d8a3afc76d0ebd1d763c3875c8eb71dbc3ad47578ee21d5a3aac77b0ea9200633689ec8fd700cc4be44018efe100238fc77d0e3d0e0601e83808fa30b244a84779807622da1dec42f07790efe21783be8e9b1dfc3a643b9884e0ee21dbc427076d0ed621383b488031de4200401980321002007c00f0801005e00b84008037212400d47b7909e006a3ccc79900351da6415801a8ecf200400d4765908e006a3b1c84d00351d7e3db801a8ebb212c00d475b8fa2006a3abc7eb00351d5641f801a8e9b210c00d471f9082006a1fdc3fb00350e061c0801a87070e0c00d43f187e2006a1bfc37f00350e161c2801a8d7f1c7c35f471d8e3e1c72387c71f0e1d1c0e38f87028df71c7c37d46f38e3e1bca371c71f0dc51b2638f86c887db1d5c1f6408f8eae023a003c757000d1bc63ab86f08e931d5c3aa472b8eae1caa35cc7630d711d063b187408e8b1d943a244578eca115a37fc7650dfd1bde3b286f68dbf1d9436f47298eca1ca239bc7690e6d1b563b486d48e631da439846b18ed21ac2391c7690e451c563b487148d9b1da436646d18ece1b42382c7670e091d1e3b3874c8b031d7c2c047458eba160239bc75b0b01115e3a384568db31d2422b46d58e8a115a1f6c73707d9023e36c808e8da31b4404746bd8daa023a003c6bd000d1ae635c80068d7f1afc00349518bce188a0d8c425036122ae19e88aa91fb00e447e492588662542483c09f1249239e1c288e691eb241c47a494f8ca6253a2d3c5d10b4d27b622d89ec92fb0dfc4be405d895a01724a0c2f31281238603388e08a7710a429d4445884a111248ec2ff12390eae1bf83aa80d300dc034406b806e01aa224c42d0891048601c8120823b00e408e48b7857e22da11ac03b046908de01d82368a8710c42a143ad86fe0eb2310c4330c41188e21986228a8b10c42a243bd87020ef21dfc381077d047e01c811e92df05ac4b7494b8862252a466c039119929d630a8a738aee16ea508c4f9142129c632983bb0b8529be2268a6d821e121a4f2c3bb13c91b5e36b808e92ab)) (q (ReplayFast.packedGroup 6 0x5e40ba832e847f0b4c51f817902ee04ac11f831a9723197c52d4b898cbe19e427584e309ea2e145c44b8f8c5a2b1c2224b8d86aa0c525c5c99f025e11c4021839897132c744cf812f165e01244e28a5e970f1cec2224b85884a10ac3134b4b8af62d2a5c1c0e501ee1da417f8b82970318b431480b50c2605dc0ba898b025611140218b8097070c9c1854b818e7e1adc17d84510199184e0d98a3f0dda184c398486f8b06173c2d247d5829a1f3443787e3163a19943ea868d0d2219ac3368b11080610442ff87c906aa1a7c34e85270c2215bc3ee852b15962c8416c8ad690df1f643c787e30f9e1a943ee886f170206b4025812e970310f45908b1d17020d544a0810f15d2049454083cc97032c743ea843d0cca26cc2a984e915962dfe3088b3786aa1a72437cb0516422c743ea886f035a04bc0578ad690df1f4c5908b1d0cca1f54369886f05e60d544a0810f166e2ba434f81050fb6112c3f08527126b194c49a486f963a1af437f812f117e000c1798355062a2ba411646a78c1e16e20a6c6a7029a21bc4144b7d96de1adc4c9c04313252dbe0f3821f04852cf618a8a8b062d21be3d5887b0cca21bc1ac8b0116422c9c34f8889025a149c29c804f0ada220c251885c963f1bd40fb486f90de2c7459e86d70ea61b4c3328b6f10de2c7a5bdc2490396091a5b8c283050e07b403b46a7829a1eac43d882910de2cbc3538665163a2cf42a386d70da61d4c5b7c35516dd2bf658089409567041c0944a9b8c5218b415989c5938a1112519c60d0be121064388019001e005c3cc414d829a207c3d08a3310812a3e293869e90831e84332869110be21843468a8f0cd619b43f887b705ae100c20885f910ee07bc42088750ade149c58e8249158e166434f804300920e5c1ac8a9a9467202440f8a330d1e19ac33687b70806191442f881f15661fc416b88330d4a21d44208877163a2c8457e89370b46079410b820304860924563876d0086012442980c90d7a173c35b822110f12bf61c3839d13ba214a559c68f0cd619b43db84030c92191440f88330d4a21d44208877042616ac185841906de0a8a420cb1d0cca217c4208ab3160e0b6c56588da9567217c124804300922a42420cac9108128ce42f8a3310ee2bec2fd85f90fe21edc16b84bb10661a9443a8b1d16422b5a519c85f14661fc40f7883316e21664352887516420b5c3168ac7168a10ec221839715371c9435e4a3390be09fc2ff85f7163a20cc352887516421edc25d8ad705b61b4c360870710822c1c2ca85990e7218dc2bd8409087609942a786270aaa1a6455989449083217c0f88a908f6f2184420414d829a1edc3ca86910f3e1a3454d879114d2100c2fc87a705ae07bc5818a3294d319b4335879f001e29a2519c79f15361e445b8868d0cd61a44332879d05ae1814316824906aa1044058869f0a4e2b2c2b787a48f6f05343db881d0d1a191431e866b0cda2a543488a97082217e43f3882505ae07bc4658629158e090c2ca88270c1a206410e863515fa17341d883bb07aa20842b98a3309092de6335866d15692dde16a824896eb01245b9c1a7025d2dc63328357059e1a74159824296db1a345b5c66b0cda2ada3dbc66516462cbc58e8b3d0d821d643698b6b16de0d3c5b682cd06f61eda5b7cb230d3e1a74596853b0c2211345a147b78f6e1baa5b6c6c10e861b4c332862d0c522d442228611133e1cc42638a3e96d719945918b1f967a2c7a5a6c7b70fd12cce3f285ff0bee2ada375c2d70fd10536375814c961326444ef86d30a6606940c3499186ba0d6c369414d8f2a1ff440a86a510462c14564881b029a2ccc16989910d1e2dbc3698533034a2c224c8c81b103a2642599cb05103618a4308861916d614cc0d2869f1682267c094812f0c5e18c439c8733020e010c23686bf0e4a2d324c8c6570cd619b434e869f152a18442018aca829b20543528823160a2b2440d881d069e2ccc5b682cd05ae0b4c1ba87e70da61c541a3814d0f662dbc347866b0cda2a54184899096df0b5c3f382d3103617ec4128b1703d207c412089df02552db61ad88150d4a208c5b5c81b15ad2da607280f7102d2cce0d28a99830204a2375cb330dd529a63cf866b0cda2a62375c7930f2e1a943d28b0516422c74332879d0dd623b41c38b6905ae0b6c3c886d314d21e9c10985fb126d2da65908b1d0f3a2b5a5b3c1ab0aa91bae3cb86a50f4a2c8458e86650f3a0d5434f869d0c222b5c16d86250da22b2c37584e9035e155256bc62d15ae110c3694b65967e13fa5b1c2430042091a5b0c0e501ee1e025afc6b10d6e1b4c309873296bb1fd4109888496b7013c1224b598cca2c8c5484b578afe16f25aac52d0aa12d4e212842b0c552d46203840508e12d3e1c183850ca12d361cc8b4b83d216525a4c223048d2d1e3098628968b010c012824896872cfc3984b41887613a42a74b3f88d6102423644ff8d761d2c27f4b3396662cf6024812f167702d4059862c96731ac437e4b37960a2c8c235863b09d2152c39885e10d352cce5998b2f0cca2c8c58e86d70ea60bcc5978b36898f113c0a284e5165a131a59bc66506aa274c34f8b35965a14ea599c66516462c7e58f812f00862a4258fcb05165e19945918b1d0da61b94368871303522ccc31c8451163e05241a6835506592b8632985cf15c1) (ReplayFast.packedGroup 6 0x22cc2d443bd807a0ef205fc0bf00d60952661c52f185533062908690997f193c248405785d6015c12c4cbd86ee0de41718c5c997700340148c35006609642d482b90b0608da65cc58b0462171265bc43f0aa532d61c58391114932ce01983aa9963196434d4caf8f8603dc64c4cad8c1e09842f24c9b87ea326a655c1fb04160e0a654c1a909e61552653c20704b1329602f83a507bd288e1dd8a7114461242651c6151791328610782588827104c2244c9f8cb2298a64ec76511f30bfc47c4c9b87fe148a64cc75d01ca1f0a64bc66f18f932561dd83e099270d545744c9188fa03a41bf4c8f858209ea646c9910da6322e299869e9913300c2434c8780ca0962642caa90c4a17921eac5c507aa1732641c02b075d320627c89ba817f094405f825493e319644f84c7f8b06083c0fe83810b9131f617e833695271eec54945cb8ca6174c1dd85ca951f112c3188a8f09b131ee3378673108131e616082c503c531de04f80a106c926d620f89b498eb080c47b4c73867a0cb2231c46301a21362638cc51063131be23686350b2531b6270852b0aa131ae21e854e971f15e45c74c698c2a16ea621c4e71885244619182e51221319e270852b0a9d2fb65f687e698cb1ab4390839698c71bfc35e4c61871a239262ec1bd18b9317e1c388e498bb06d40514c5b8b06260c1638a7098b302c4056855298af260411386370b75315629c8a0298a706b4096489f8446227a628c23d0255313e0cc811c989b07942d44c4b85fe0c0440b4c49979e1b4a623c639091128760878a1c96ff2dfc0964c45979e0c62621c65d0cf931061a7819f06e914a6298852911ad30fe3178592987b03e41d64c3b89b611aa61cc65b0cf530de30c861111ad30d6014803104a930ce21e8938917306a445c49cb8c2a272a4e6c615139930c63178678985f0f74616c3870b2530ae21e85529853125c2488199184f033c08e4c2594c618bc2dc4c2381e2205a604c20506151b2e60485a280ef1b4436580769843033c0904c198cc2306260fc44d0909307622c847c9837185453186a10cc22b2a60cc66311ad305e1c583c897c3165c01f8be0982b04142494c138c6a16e2608c5890ca1303e331869a9553110c5544c0d821e274c31c8486981718e459e4c09806a0eaa603c3b30b71301633685090d192a5e54b87e6980718c45e44c018c8e1a2a5ffc1bd17fb0bac1be4bfb844e29aa5fcc2d7158d2fde07480fd102d2fb65fb8a970bee2fb25fbc68b0d2219ac5f64bf59132277a5f6c81d0a122fb25f9c81d0be617e454a4bf18b0617225f7c1050a4e25425f6c51b15292fae3588be98e4e0ed25f2c2bf17c929561818a5497cf0c140a8833697cb077413d4be3840a1aba5f0c38707b92f7e1da87290e651b6e2dd85b9044a1b6a506c129141a154236dc6db0769062e0c5811c97bb11f45edc03307592f6606c812097af010c0974bd58c661a725e9c45308aa22925e8c27903c52f3e17a82f70d612f361cb87230d892f2e3238490979314bc34d4bc788e22c141c488d6858f0b1c11a4bc58b262f0e31a846891bf084c46f8ae69783085c3ab4bbf8f5e03943ab4baf8f8a03dc5d74bbd8f7203dc3aa48d98c5a18a4221843b11b12eee1aa8aec97731854314823b0b752ede179835513012ed62b783d90ad92ece23183010ca12ec62718738975f1f140728762975b15e45774bab82ee060c2a84ba981ee03943b6484b85f2212a5d3c2b30556090a5d2c65f068223025d1c5790b25263e179898e9743262c0bb899e973f092458fc6ad163d2d1e1698b46971f1ccc5c1c57b0d6d098e5c187b4828f051c3ca881f04c61f525bfc313048d2c6e39889911636235a40dcb270cef04340944263922e2574131881b09f213ac33b84e309ea2e3c16b86290c22185439987310e7a2e7c0f38b7f16f52e7e3a28b7d173b114417b863a971f206c1a287190e2a1aec30886290d3a0b6c4c8426392ba2d2c40d84f909d619dc27184f504c60b5c0f78b1704921cf45bfc049171d098e1a287190e161aec0bac5791606184416982630bc9051e3ea81750f42051c3c94afd872a07c44d341478cbe051c33d42fb86aa298a0a3cb7f06821e3419f82fb028d1e761798b98828f1e7432f823f0cf2138c39c8b1d0e62051c35f8afd0f3a297c36980b7016211043148b6304921e6c30a821d03e200943d487a711ca260c3d141478cbe08fc33c84e30002051a17dc1c916c1051e58e872f0e421ce43878731000a0bec228826508da18ec0a38a5f0da602dc0588441049216441cc414785f60d640a3832e9737012416d8b7a96ff197c5bf4b9986aa0cba30ec44f08d10d4630e869c82eb1f540ba835111452e5e18082ff0ed92e56166862896930694086812c90bf013c1e5435385a62d221a8c34105e6217c32f8b7f06a20d5418a821f06a50d4632f867905e62b2427784df06a22e5409747358c221a7227ec73509f90d4e58e885f165e0d4c3098a3e972b06942a688d705a618b21a9c12f00860d4a5c9c24113ed0d4e42f89c082eb197c0ba867a86a301240218b3d06a60d4446b4b898f82039407b801a9703013c1e641758cbe08fc5c48b9102e908fe27a867882eb0d0432f8679170a138c309823f02ea18b45c0873116f61cf402784448c270b6c05a862c82eb2e1411f8b850c522e0430985e305f2))) (q (q (ReplayFast.packedGroup 6 0x2a54337868d18ee1e7c43384231a4218cc4a1869d0a6614ac30c8ad705ae0b6c3f78c8d11de2f3c43481f114ad31de1fb83ef1a3d2bb65d8886705e60d546818aed10c52ec64188bb1103a0bcc63b8355038634843cf4bb190e2201c41886a51762218469b868d09b626ec23588631a3a18e41a78d0298ef21c441888070d4a0ca4179835518ee34841bc831f0f3d34de438866f15ee34425d8c87110621a9421684310a2215a42548bb110a134d607188609a67136c4dd4d3189b626ec430851110ce14bc0f0c1a90aa10776217843303c207742e64d2f8cde34743464d2d81d61d32695c631161534a6337868e9a4f11741c14d2585ae1fba691c1dd0469348668189d310c5347e07680f50a45347617e809f12de0cda68dc04704913466113831a9a2f081c68ac02d0545282618e80e911f2282257bc63d0c8a10bc219821d044e2bda689c42f0866191431e85cc9a23212440e4d0f88460c6418d835b06ba3426624812a9a0f12042de4d03885e10c42198981062a0c5c436821d020a24ba680c1ff04221d325d8c511085a10c42b4856f093a12ac0cf88631a021e7a5c6c4db07ee0fe4216843107de296c27c8b8d10cd28f60e18a3c971b2a4c0df856e958b03a4504c0fd0e9927b617b8109063124be3298ac490930bcc5c648478a42143400c48058d4a06fc28c856e8b1b20c440382ef863a23e216fcbff120a32f214fc43d0c4d0a5e0fc8805140e0c0c2c68d0e83f3004c006892f04de0a5c68181f910920a640f281ff1a1107e614f801304de0a5c4f682ef1412240c42381f905be0a840a78d06941328243e742ef93da09bc14b8333029e0bba4f6c239108f0c0c3ff858d83fe344418542ef85be1f3a14fc29704de004c006892f0032211c0a782df053e20143e742e783ca255a14fc29704de004c68781ff05322124181826f0026003449780190b1a343c0ff81e3043a27b414b8299059a211c0a782df027e0d3c2ef8d0305ce0a7c0e4883910660bbc052824303e22ec2688c0ed064d2ec641780ed0f2e2afc4ae8c0b0d7e2cfc5d84d0f900a1ffa686c3950b310bbe14c81e305720bba685c69f164e12f4554480584de0a5c009800d125e340c173829f10920a640ff81e504fe0ca40ae8805101e2024526891709c613d41a28719160e1aea683c41b02e13416226889a99ff18dc18a4a5393962c2c1d88a52970f19c431142bd857a188a19cc72f170d0a7e14f8013001a24bc1378297107a33f415081ff0ffd0a7e009800d125e09bc14b8849053e0a640ff8cfd10250b9e07d8cff1026004c006892f04de0a5c68182e7060603ec19c858b1a0a078c0f2827f02ba203c32c8805069e0ca45268917068a280c34e8719097a18442cc84090d75341614b80fb002609bc0ea8d0505310ce613782e70666281c07d80ef02ce0ce43ff4297802600344978083052e27b2503c231140d0b9e009800d125e341c4f6808304de0ccc0a782df1a1603bc0b383390f9d0b7e0098a0905ce0b7a685c26f1a0e0ccc11c80ef02ce0ce441d8d0714aa1914009800d125e27b44ca826f066603bc11c8167067220e45dcc5771772255a19cc26f0666053c07d80130e220ce2683c29700260034497826f1a0603ec683829903ca34264088957101d341e009826f01f6341642487fe9a07080467d82a0932b08042fe899499f717d467d4d01821e336a14bc26f002600344978303010601f400c89050b1a211c338819306c631e416482970be133fe009800d125e19bc28f868f19fb17fc2fb801899f717f400c4cf994c6204267bc68b08361a324f5c04d13d524be0a98673120e24ba67ac2db05a62b2a679c371028d33c630a8a631333266431444218bde188a0b1c38702c61082677c35f066533b6225846a99d70cfc33d4ce985da0dd2673c26b0531339613c884699c70e346374ce18d3e0ad434d427786be09dc19a48478ce2211a66fc67302a60cda373c5eb0dcd337626d8a4c945f11845174cdb809e04b266cc6c90e59335e0ff82110f31281e181858b03f2281a642c45918512c4e10e8b1298a7054c4be4c378092314a005c01100152f462c68bd0964700ec01e85c68c1710bc21985c68c07180c1fa860a909b10a44264b1b96462c6a52fcb8514bd2d4e2128c8495372d4c54d4a238ca6288a46ccb5311b12d7e2158b5e95b310a456c4aa9885630da525c425155114a621485288cd310a452544c78cd2131a565c4291595104e107841297bf10a45ef49ed860627b263fc5d118fd27ce1a089f298b7173c62d4abf85ee2afa52ec5f514b9002e339800a97a30c0c5e84b2b8cc62caa51bc583146d1e160498784975303ec5d44b6181da2d82550c7ef15412a5640e8a9498f719c463d4c4b85fa312a415c41910550efe01e83be94bb080452e46a7889e114435f872d0e720ed43534c498092010c6244cd58c7e29fa060c273067501a60608068991f17dc34548b7887a0f22247c19312dd1236247848d07b9055e1af833b03ae09ea005c157060a005400583ff116e323c19d4c138766304c2444ca58c7e1692209c5d5074a329420985ac990f0bac6434cd3871a11b2668c2cd0c592f7e297852b17bd333e2ea85a2999b0b443144ccb87420e8e2ea83a2999303e40738766926f0ea42d589370b0a142428d800e97e317445f84cc78be61a2a662c5750c6a) (ReplayFast.packedGroup 6 0x24bc30585d310c61744428852f10d2219c3528a3d0956318443040d982b618f432180a107f20cd419b841302b620fc43883f7013e29dc488819f0376219c3dd815901ae0364431852f0aa213b469a40d9885e10c424984a1094e218442884ed1365025e41f842f01420fe421883ef0866077c504881d18f6025c06c8135066e0ccc326864f0606173424d827b10da10b44314135907e0fbc63d83f7013e04d419a8303060a34b40ac4135907e21c40ad80a107f204d4431858d0c16174c0ee885104f629dc488819f1986219a2c6c15b01420fe44368413085b185441f887102b629dc488819f0376219c3dd89590a5e2f24636835d06b6154c3308a4a826b056c21783f70142027c1fc8431093611840ac858d037629dc13d40d982b60c8c41f887107de31ec1fb80a1013e0fe4216843101b229ec06b8159100a06ec4338a7706ea0b3409a83350827163413d4135885e10c4219864d0c9e1734248886d094e18544fd885081b320fc1f78c7b02b610bc050809f07f210c419b83330c9e0c0c5ec849104f604d453b4097907e282440e83ef18f6027c04b88cd023a036419b4097941220fc438881d07de31ec0ef815b085e10cc04b886d121e24bc30585cd0ba6218c32587790d4a104a3bcc85110c61e7c1f78867096e10f4297854f0aa629bc26d81a910c211f461e87ba812f077c504881d15ee185445d8229012e218c3bc88670a5e32223bcca09107e21c440e86a51a5e201a209c68d09b614444dd8860812f1e7c0ad842f012e10c423f89e70926126c09f877908c211641e084a310c2163455f874d003a104c35f88690e5a0ed44e54af78f3e056c21780970862043c084886313ce124c24d892f0ef2118443683c1094618542c6874d003a104c43489cb14e60ed41148aed8d7e1cb2504c1df05e60d54504879f13a60c5c4318105125e2ba44364a099412201a562c1bb14ed2826504815a83bf08740ef8d1094130bbc07080f10e99077e0ef8807107e0fbc63d8d1c83bf087441f815b07f20fbc3cf8849103a31ec0ef8863021e0c641788335100e2f9418e8c0883bf056c21784310866077c4f388cd0ef2126c2e9864b14e1279e41f842f013e10c41f78c7b066e193c182811d09351de641f8871085e0fdc04f842d08622334249849b08c211640ac88050971077e10e842f0142027c21882370ef200540ef811d0936191c19a8d10921f056c21784330b0617442e1483f900e20c40ad831d0cb2282433c886109f21eec07280f711f21d323f7c2fd15cd1f5e1a7884e8df30bf44874007800e1be40fa415b82b61f5a3bfc0ad079d056e4188d0302b60fe44038d0b05fa1dfc3f78bb11a42055c19947ef87de0fdc1fc877f0fde2bb4685815b100e0bf432c867b06862a4c16b86290c2a21b433c823901422bdc07d8d2304f6218468981dd171a0cdc1b589e68eff342c68188071a022bdc1378ac510c21dfc04b809f107e0fdc1fc83ef01ee309a57bc8071a160bf40ad842f08620ccc19d834f0c8e18f457b830b06360c7c082879f0936043c4314d0b900e2bb411c83f707f20fbc40e865f1a4a0d04549867909b603ec4308a5b1a16219a692c81d11462bb2685c1bf01da051a681c80707ee0fe41f780e901ca2184613cd0315250cc627d867e82b70cc4403809f07ee0564070815a8663201c076815b87ee027c0ad8331100d2bce44f831892f7112c328442393be0c62198c79f05fa25ec61386450cae0cc468581511a4203ec43080f702d21d340f1821d1a4a091c027804915da08fc2118a4d14b618a431684e3088a18445794d25859a0b5c14c87ee9a43079468087ef05ae090c314821d0c2a344c4364d0b87ee027c6854c2787ee027c6138d0b81a20562681caed18ef13e44ae4c2785fa0cd409f8aed0efe108c04f809717ce03ec43080f70e9a20fc0e487ef05ae18a4316895d09c62afc308899316a222925d8c0a107f2075c680827a92f720c43cf88cd069e348431b897b0d5e03440188d010e9a1fbc1018aef10d125ee1a78aed013e10b4218836b06d22ec4431897b10ce25bc2b74bb195da196434e861914c621b46908639085e108c2188653125e126c10e845906362184086823f1892091c235812f05b6342a576c23907ee02841fc83ef10e220c44038bb110ce2bb454a866f05fa31dc6818d1d0f3e34843198a63125621b44318c27119a24bc11a8d2303aa0cd468fc36b0d5d309e68e82fd0142027c19d8d23184e24ba68ec2fd07ee027c1fc831f01c203b435781591a02343e0ab83369a07201c1fc83f707de2bb454a82fd10e219bc04f834f066e340c3cf80e101da0562681c0a10472201c1fc83f707de2bb454a82fd10e219bc1a783351a460cdc09188cd1a06347418c8d0f021e18bc34a88630b7624bc4364d1d87f20fdc1f78aed152a201c17e88710cde0d3c19b8123119a028411c83351a460d6c1ae8bb110ce108c113831310da30dc49786bd10c61ca4297848b13160eda687c3f907ee0fbc5768a95100e0bf4438866f069e0cdc09188cd014208e419a8d2306b60d745d88867013e343c0878863125e21b430a8bb9161616ec434852b0afa292c68e8d250c553476337896f166124be2178431086624ba681c30d061e343a63bc80707f20fdc1f78aed152a21c463b834f1a5d31de403887117620fe41fb83ef15da)) (q (ReplayFast.packedGroup 6 0x33ce2e88ddc938b36dc18546a7889a1a9a212c425138927962e989e49913080464444298852355a5b2c65916c9135e17e84d6869719641a54cad847233ca558c35b1561199e3338cac9977083c65d41478472051a428c41b10a1279625389e4873f174c1cf4d238cde0cda515c5d1145526562c38994987b03b461e49598a2225621d6c41907590afe15f8d229bbb160c48f4ddb95e21a3a6eccbcf062d34fe1c38d3e9baf03c46eac0e10f312d9633086630c622d920fcc1f9104d374e2fe85f5156d374613f8dce9b23014c6c884449b9f18142f582fd067603446a74dcd8bf22a82434c017001e21a269bc7ed103a34da6e5c66b0cda2a4a4cbc515132d372628c8d8e9b8f07c435b41f98f8a07e43fc4da98f8e03946d44dc58c6e2cf26e1c32b1b83073c1164dbf821e1fca6decb51138936ee02782469b731d6429d49c58092013c4e24d4d9a9a19c400b41f983f22eba54ec653153936de0708b12987b037c61e44d78cde34e46a784d7067536d60fd87989b6713dc1c984689b63138c33e4daf9a721abc06a8031070536b63d6820b0ebd34961068d2496272c4c10281fb04161d5a589c7c9042207fc3ad427182d633920b7c84916261a7204bc16f0a1a025c40e8271054136a66d487c69b5700bc1d54c998f861fdc14b8c989b5303dc3cc4d938a42364a5b2cb6512b5369e48e8b88915722ac03781649b4b10a459e8d9f0c6632326d1c7ad0f920a5c07280f70eb5368618087569b3f2f3c59e4a978d1a19bc54b434b8cca1984331834b1b3b1c7439c4d9b8d0605325b0c8f916c1366655486269b2f0ac42dd4d958bfe2ad26c9c5f90d1d364636487429b1f19bc3464d8d88762d7a62ccc59025936263468cf71b11362e2fb82730535362626685229b0f0e4c2384d8589d210ec2aa4d838b0a16926c0cc1911ae2aa42bc85e49aff14846bec5ff0d1d35ee331852b0d3d35e6204859891cf03cc4734d77809a227a612c615184935d6070801a936b16144da442b864210aa3bfc77f0aa535ce0c7854297b72f6c60e4d71868219ea6b7c44b092135b60e5822c9ad70c8447c8d6981c203c43b64d6791d61ffc215c8f918fd10a621584290d4135962978c6a9ac703d43ff4bef97de1a7a6a7c3351a9e0cea6b0caa115f61fda6afc4170c0935762c58303119d356e1d889ea9ab30e942d64d218c2a34826a8cd51002a313a6abcaa918321a726aac6a10d3e198c5544d53889a114408b4d43923a350c1854d518cde0bf4627830b03b6075c32883350676117c6a7c19302b122b618288ac9a9b0c140a880c1002d352e6768d38982b089c2df88bb07623052539c22714e535265ea8314924f07fc4934d4791ea00d41f0459783e2165a6a2cb6300a5350e10887629a83080c10b8762997f190c65f49598a122562627c2fd0cde313a490c5cf0b06248269fc4db08e10eb601783ac95db2bb41db4d3d8cb208fc5544d3b87261662163c5c90b8607541634d3985fa233a69bc5f7002e003c3aa4cfd816633f269ac60d043a171a698cbcf0629165e1ca85969a5f2a0460b4d2d8fee0e343f64d2b8c761a542dd4d25842e080c3ad4d218b7618bc5854d1d9a56121a689c00f075534462c285f09a17096c0f14d038302121a680cc59048d33f605b855299f707ec105801a998707ec1058768997b07ec105876c996f18543504c95842e080c00d4a09806e2822644c5fb148d31fe07080f10ed131760ff82110035313e07080f1169d30f6075876695a706ac65b472b8e561c02213c42715a530ee0f486b6984f19bc3454c118cd630425ecc0e901fa2d3a5d8c0330b512a9e0078019154d2e3654083c896cf0ea410a85aa95ef07040db80a2923f082448f4aa7802e1e0251ec00f002e00643ae48518f5a21443e44a1f8fea17dc4884a0980c6028a4fac0110012004c3b449e7820a2a9a4dac5f30b55256628d891082b711940ab815a926f1184328492f801e005c00c87649223005c00780190035243e0078218920b0ea41d389038802005c00c837e91fb005c00c800f0ec522d62c3865090e30e9c2fe85ac90db1444346486980321d52433c039007a125a431c8750a321ef2430c68d0bee14343db48518a1a17dc5884847830204b211ac1d5046920fe627849087ef11641fb4097812e211a16fc09705bd0a5e04b829683f3025c0fc4831812e287a40ec09719f9201e04b8cfa900b025c49b47bb812e32f23cfc09718b9003e04b800e802f025c00b4711812e1c4200cc09700311de604b89028e9b025c47e460b812e27d22c6c097116910ce04b89048147025c051439f80be0e7c64a443198fe25fa217c03308f910b616682588827160c57d8ae485870b0c31143f989a619421fbc49f11210fbe01789b50755077e43f85fb0fe507762a884070aa5056e43d87c70a3a142c42041578a3e142428d8a92812f025c41841358c22179206cc0b10c55028661d868c813f110c5b34097812e201c41f815b0142027c1fc83ef063a0bbc1b28c7b05fa1abc5f1820b02ae03443a64097812e190c31e80d90f3e07744318807107e21c40ad831d05de0c2c09a820b0d1e1d3469880e50f75077604b864302b6194c4368807063a26dc18582e710d104d60ad83f907de0c744db8c090c09036604b883f10e2056c06c881d06aa2124332894115d2087434f810510da) (ReplayFast.packedGroup 6 0x2e9443c42cb8c92058c413830b0062195c1bb867d1d3e1d8c3fc81fb03ae07541658ceb111d24ce435862197ae2b0a165c7e105e6195c3c4866d0cd61a941aa88fd110e18842018ab105961a7457b879f0c221ea43e2869f16ea2b2a33ec64905e60c2c0f28657002a03840748baf0f5221e433e8341067a223c3fc866d0cd61a946048ae706aa23f444387e11116100c5ba8ab10d3e2c1c565467d833e0bcc32b867d110e13b41aa869f0a5614cc1ab832b0d3a15542f18a4a8cfb1a94508888e82c71924185867102c6005407480d1175e0ccc301837506ee19bc44788790cae1e2433e826d0b1a24ca33ec4f90cfa1fe2301c28d056e09ea0b1c66f0ce63a64324830b006207946a08e9f0ec6222c0fd81d7066633a40b3816902d60dd4166860302c61662674c159013a024c0c48ce890db1a944364ea58cbe07fc67587f89ae3197c6b84e4181fa1d8a707c45b08ea39021acc3591c1d3a8e07887629d430c2c17f8bae9d3f08440ff87629d3b24745d74e9b83060c5a74cc6730ce223f20bbc12f025618a431680b502ee186421c8aa9147e113c57c4a8595062a1274bc43f0a9d201e4038a469c83192c22e8e41070525e60f789789b3b30c4318865b0cba11a4577867f072636741a24e9593f220ca749c1ad0092155405b82489d23089c5404e8f80ce174c12a499b8b06266a6acc5d51ab13a360f381ed114904d633282610269271e072891d01ee0fea1d7c4d5138d00be0178419075d22a616982db0dad04662308119092d062e1be8377038210ca0a0c665065a25140a081431151045e18c83150302045a08fc0cf023d04c609880cf03153a2e40983410f6136566ca87e88803100400c800f002e0dfc1c1847c9d1308f46b646178c2e08942df4e87809a3a1616d82469d070d545f74b378cca2cda740c38d105936562fb8d949cff043c226848914de0c644e98227044606142138e7d809204aa73dc2f3165e2bca73ccb790a421ed273bc6950c7539d61138d1914e60c6415a8c489ce7034419b4e038ce2380a738c2db05a6235a737c7250e7d39b65d487bc9cd719c43284e69852e1e42733c65308b2194417f8df89a4f160c4b3889112ca07f46934e658a5e122a685c2f3062a0cac10e8d0a82ff0d64196817f0d3d398e07d878c9c03183c7004e6188661b9a661c5f9154d319613c8334903b07fc40e82a298c7318c116435786ae0cac157869c908b17f42fa8016905f1a44346866d10390c1e3ff825d80620794232882f01ea0c1c07480fb19861e5c3b487b50f9e072410181ff03ae20e43f486eb04ba21140838814908b136c3da8777108a353c32b866f107a19f61a1867c84bb00c4074876903fe0794183820303ae1fa441c80fb04ba2054632883d1a5219bc6a78e5f87e60ffc3024c658f6a0d0c4bc425d83ca03d466180fb0f6a00c407487690392080c0ff87e90f9e1bac41c846504b9041e19e810684bb0cf43e78797105e041e563862d157a0a0c145825d00e618a42f18599080a31941cb81430e421cbc368853706b2068408381869cbb13cc72dc33d1229330e0748cc29cb3113457685350e6622943948113076e1222576c44d129212140898aec9caf121c2428115084d38ae16b8e2a9cab1854729c2271ca234844f385be9ca3185411388ba9c9f1a6c35082a91831393617e86531aba2f62725c21704060e0a724c9670406085c1c048a3867e228a423c179108d391e21c8441085135fe25e848690c335fc430868a9b0717d46c14e45841226d2721c9d718552efe07b8bbe9c7f18b46718c6f16a238fa720c8070b5538fe54d8395088a0c545e7873c9c7b08a40034e3b9862165271cc3c51429134e269854495a32b443994d378fda17fc69b4e3789d2361a6e2cdc515dd38d663a8c5a9c670bd44524e3196260c2a48dc91b0bf2248a717c4430aa938b622589c29bc3100400b8de09c5707bc1214e298f8e145c4444a9982f22a620e8c1d10c75237626a88dc9c4f03dc4dd87649c4b17bc5f241d183a20c626d8c4f50cfd0be632e8db084bf0be412f89449c4708bc0f14e0d8ce23832060c67101812da65b487b29c430e3c1e54e1f833e267a6d5c4191b551b2e36585a49c3b19ac51e4e1b8642038447c80ed1c331ecc6d686ae9c2f20441dd880a8c3b138c30e4e15802200243c0422b862a0c5c115822913bd384e1d085d5041a16a431f86450b0e2f62606c52f1819240e217847d0736240a708c64b0b1637e2707c665028214cc4a18c72919f35744674e0d8bd60cea705c5f71b9d37b6323866b0cda37b2704c2f313a5233e46783050701381e25d8904922719c44894c2d8aee30b2702c0fd01d2006a701c673120938062be85b88dab14ec36a874e988f043c6234dff852e2ea26fec21d14e92fbe3328bef1281335e66b87fa9bf703a407e8798988f311c4e94df9885e32426fbc0fd0ebd37d61c883ca9be70c2c17f8ba89a6b043c5ea8d350635239e2ea88e7121937c63378b30806b00d41bf4def8c8e19c43398ded920a11f26f5c673003135de0238d769bd3039c07c87809bcf03f407487809bcb03843af4db5841636d25eacbd513a5378e50a812d009e01242134de1801e00645a74bb1976229fa6efc177164e18cc18b4dc385e619946e188489bbb18641118d489b6f05fc0be8943062d355e40885cb1005)))) (q (q (q (ReplayFast.packedGroup 6 0x223c3528139012a0d3c4358789104e0bcc19e8721033e1634152866510b61a34324866d0cd60c2c47e81e508062cbc4e9832d0d3e2c1c0a288d490b70cf443584db04be22aa390c28d110e159c3e2888f0d4a04e404a837d059a0aec413833d110e0d3c1b281730336176426d851110f238fc037867d834e05922ecc6a50d1a15bc336866b082223f22b3c88f0d4a02540df8dc90a320df43468691057619b4335836511fa064c20f8170851b0a3443c83110ff2245c1a1839981f61f12188c0e9123a3902146c139012a2934146846718dd0a3627184f50cb20d3c435828d0c760c5c2bd8579021222941ca846c851b13ac271828d0cb20d3c435878905ea0bdc18882f31632209c21980a50d3a250c15986d302f604a2146c34f06360c540868109021e0bd458c874f0a76250a0e3c3430cf504e63d481390bb21fe4070828d0fc207bc04a834f038e221c0e180f510f203b43e289a7071a216c6cd84af06fa0b34124803f027a041452b8316838f038414687e10bb21fe409c80f5038e21e2146c8f91d45071e43581ef175a03c43b181c901da2c144d38afd0f8a0e4c2768ab9114904e60e3888a812b025444581390f52071e07088c08273025439d813910f20a340cf886b038e221c1a8c4ed025e04a44768b0512b6058c1e380b1021a008c20283990e421b44397835b06a1071e0cf87890b1a366c152886b06ee0b3417182e10fc21fe45eb8b6f1585067617e89b6812b159c3c4828d012a04e443c88310372221c33e87a9059a067204ac67d0f52159c11c813910f20a340cf886b0f120ddc04a879f0b1a1f1444384ed038e1fe40978129135211c42aa80b1021a0e5445f82d111fe274444741c7851a159c04a867d0f52067c097803f11e223e411b409586ee19f409c8879051a025404e8d4312661fe46b987c5038e366e3528c77111d35ce0ae816d19ce2eba499cd430cfa0a34499815d1d41350e33e8567051a081410581fb0ff21d8c0728933813a02543e281c70d4a223c485c343122d19f62b3828d0f122bdc171867d041607ec07087628cfb03c4070813712161d8a2b3c67d0ff2159c3d485d981c2247475145678cfa1fe474e813910f21f8457e858f051a067c435812f16ea04a44cf803f021e2a2c42d88811266269c1218387059a0ddc4df88870946159c2ec493395fa067c43581e503d2270435788268cfb1f8409c8879051a067c43587890cfa1ea449988870b1a0a94674c1ef134e0e545c5cb4b158524ce3f0867d0f5204e443c82d7033919f6146813910f21f843c48af703761f140e18887054a0b5c33e4139856e1f840748465027203f407d80f50ec61f143d482ff18ea2474185888b0ff2075c19a882703ca072416b8932851b04e41ba82cd051a119415b87e1117a072417f8c75123a0c2c07d888b0ff203d40f281d70f8a1ea419a8933104d22f60748e40856f03a447c8e40851b0dd41bc8879051a222c15b873b91161f1475080e51a810ade16689d1111e13e45d288ff104e1fbc3fc428d90f20de41ba82cd13a2223c09c82b709f22e9441382fd066a23fc3fc828d0d5d0ade43c837906ea0b344e8888f02721f143c48659056e1f8417288310ff219ec19f882705fa22f215bc87917161f14166886b122e293426d84f509c62c0c31683ed0e5e1c6c39d82b705db03b40a342b784720ca417e8335068a0adc13f81ef13560bb4052844497171f14435878909d6296c32f882705fa0cdc0a788311b3a1f824e8c6a5110e06743d480e1137a19f407687c48cfb13b4582867c937b186458e8ccd104e1fe417e8d428cfb19f431648c198ea3a8a33ec43b088621ac58188d71596068c2a8419d90d618b421e84430876067427681a911da2ae44ad8b05025e04a4011810d15521a744c8835b06261c8c35888bf171607a4121419d90d61f1475080e503ca350444585950c5218bc31a857b0c32323458c8b1709ba2ae20b1c4ed13a104e63c486490cae0c2c0188163104e04e41bc8375059a19f43f088f910621d8c06880cf033a149c46d467d9182209c324830b0062079433e846501d203d46a08e9f0ec61ea444587f9039224ce43581068cfb230441386490616079443c867d111e1a94165888701c213b46a089bd11152306413864906161f145d780fb01da07ec3f082cb1d4a223a1b9c3950d6d0b2e33a8d9a8273058c4138649061607944358789033e0b2c1b988c1111e04e43d489330f8a2ebc07d87bb0f3e072410188790fc20a9444589a7072a2b0a499c2cb02c6209c1aa82cd0cae21ac3c48933106205cc0dc88870d3e1a74295861915ad24ce0ae82cb02c6209c460888f02721ea4335866d11fa0dcc324830b059a00c40f286470fc224cc28a89970d2217e420b821b158e040442d84a908f924ce3f087a90186067c4358887038e02740b98933019221245eb8ac9113d24ce74f82ec827319b431e81310c8e03d407681c3027221e43e288871ae613b424a89bb11012306324830b11821ea407080ed03863a7c3e288871cba1fe2460c6490616030c166803103ca195c435878919d21f8472d87110ff224cc0df87c5118221e40748d410ec6222c0e4810691830cfc46049338f12028c1528123033e071c0ae8baf039224ca72dc1b503721f1444384f3174a21e40748e9f1cb61fe2674c03111f22ebc3b180e90cfb) (ReplayFast.packedGroup 6 0xc7c3d480b3110e230443586cd00ee209c597866506aa176434e852b0c22236c525855480ef01dc3fc86cd012a0c743f082b7063e1ea405988870732223c460836b10d60bf433783350e0e096c3e281a9112a31b42aa8551088614cc56b8d811832222c1a88b531be2084c2fd88790aea11ec2d540778d9a025418e87e1056e0c7c3d480b3110e0e6444788c106d621ac16b89930c5a18a4221843b0c222a445658da5104e15441ae899105fa19bc19a81a900ee1c5412d8349050d1b3615b8399111e025418e87e111560dac26d86cd0cae18bc332868f104e0bf43b187c50e0e337c3fc88fd15de17e44454763812a0adc1b58399111e1b343328827192e04fc32b86630cc20c743f0831f0f5202cc44388c110d606a444a8bd709da1cc443c87630ff20b5c5b7862d08862c223b1c095056e0dac45e46cd89b6025418e87e1056e0c7c3d480b3110e0e6444788c106d621ac36687f90ec606a444a84ed09c221e44e888270cde22f652a88bc93a32cbc2ec854914bd1d8e3fc8095063a1f8415b831f07321f1438380fb19591c1e4478095056e0dac3378a5517ce03dc3b146cd85ae2dbc4c9862d0c52110c21d854d0c222a4464686cd0e0e1c54398826918da0d245b84677834a19da469c65d09be19e2455c5df012a0c7c3d480b3110e0c743f0886b0732223c33588ab0a5614cc4608a4b11a6209c46d855509b61a3c57d85f71116297c3fc81ef1af1236e424821f128204241aa866505e606a40d68a91159a235616b899291a702cc44388ab0a660adc1cc888f0a56025418e87e1118219ac1b5886b05fa0cd413987f905ae2b5a460c35b1bb922ae15b8095063e1ea405988870732223c335836b0bb2209c17e83350dce09e434784db0aa206a45d745d98cca236a2b3c8ab09de293215bc2b7111e19642b385d910f1159e07d856691571964597835514061a74295888195922aa22ecc0b314b6221a2b3c0b3110e0adc44787c50a6f13cc52643998166221c32c8a4d14b613cc1cc435385fa337a15bc095063e1ea40598887063a1f8443582b70d1a1a2c67b84db06a6234c286887911fa2ae42f985f711161fe40f78aef1c562d2c317863504463a4c58c8c8c86a7025418f87a90166221c15b868d0d1633dc18e87e10f8a14dc2c78353104e159c2848e0b11f9159e0598887012a0c7c3d482b70d1a1a2c67b831d0fc21f1429b858f06a6209c17e81a909b621e46c48c9b069e159c3024537835221ac44585f311fa14241a8887886a706a4435898f17ae0d4c3fc88ef1716222a1a9c1a910d60d4c29b888a86a706a45eb8b2f09b621ac2f988fd05ae14245b7855510f2110c1a9453797ae263c5c542b78166221c04a831d0fc20c7c3d4886b0cde23044138355056e1a44660851b0f8a21e40d4835111561fe44c78ce8856f21ac2fc85ff11161fe416b862d08860ada059c0b3111e1a9429b87c5037e372428c85d90d1a1a44460841f02e203941d74537812a0c743f080b3111e1a9446a87f91102222c18f87a910d614dc41389bd867a07bc1aa8abd056d2206059888f0d4a220434686910bf22302440c5150a0a230466388fc8a6f0574059888f0d4a23543378d8f184e33dc2828dcf0be623f21a9c98f0d7a1adc0fcc143157d02ce4408095063a1f842a3831f0f5221ac29b80b306a62f5c4de835506b607e416b8b6f0c5a2dfc05889de937b220404a831f0f5202cc18e87e10a8e14dc1a98bd7155a21ac6cf8ddd0da50d4e04a831f0f520c743f0886b024a2cec1a98a3e87330e6443c46ed937a0c644e8808b05a606cc5b18bcf0dd926f615889d0816714dc4408095063a1f842a3831f0f5221ac4de80b306320ac409489d19cfa28fa059c54710d60c341ad8c49048e04b40598a3e937b21ac18b831b0446342229bc8810f8a025418e87e1063e1ea4435810d01f6196443c823f06ba2c9c501869d062e2acc5eb85370c2238ca4cbc10d02522a640bd88969267043c5ba828d131604ac0218933091218e422a8af292670edc213872704463112440c6590cf2196404a831d0fc2151c18f87a909f6139c5ba828d16362aa461c862702c22d1c39dc425025d0a3608681a1025104e626d88fe812b0a34445873b027202541a788810c8626dc4994881851a1cec4458139012a0d3c44089338fc231d44358b7512660c2c1788301167a00743b1493396ea21ac0f28d41042603243fc82d716de264c1218223113e06845614881851a222c63a8139012a0d3c3c489b7041a0bc432783010ec632ec01485d5077e274c18b83151102041410e849b049e066c4184311854e2a0215bc2d713263712146c139012a0d3c146888f056e1fe474e831110f222ae45588870d4a23564cb88c10d1a1a2c28285f711f92306336866b11f922ae0d484ed0acf21ac097847108d6155401f80230c7202c418a8b3d043a23c43f042b7827202541a7886b0ace23040d4889518da22ac2768879056e1f840f78bd715de295c5c78109062d230675081e50f8a039409c8567012a0d3c4358a570b2a0c5c18a89bd0c5e15ec086869f0a562b5c16b82d918c522ae0d48551112a15546368533088610a442dcaa919991c8631a846a8b1b0bf4357836112de38346874567851a223c04a88870d4a159c17e866f06c2363c6138cf712de141470688fc8acf0a3444385670f8a)) (q (ReplayFast.packedGroup 6 0x152e01b8039094a070c18f813c85cf004c00480110ed2002400880130c161d7c2a58e15021e250462582e719c61e1c4db898b0edd0b9e00f80090022004c305875f0a9638540878d3305ce1e2c32c823f14de14d422684890ec61bb43b542e78026002400882e68ed7043c04d803d00761df432c876b17aa1dc43c483b70b8e1c9c31185df0e611bb653784bd0a4e002400880130ebe06fc3bd844d021e12242a3877d176a1a943c584f50cb214e43b58bd506b61dc43c485d30ede1bb46f1477191760c342da863a8ed71df4308861515a11d8e00980090022182c3af847f1c4d1c7e38c83448c3f1adc408460b8c161dac00f81c3063e113404d809908d6320426d878b0d4a363c1b283788c17113400f8013001200440878c8108d61e2c26d82e78d4a09866c78941102d007e3b98009003e190c3278c4b05ce09843c142e7807a00e415b849a84c3187c00980090022006c1738af50ed9007e00980090022006c4fa801f063e1c7c173876d0c3e13b4091860b117a205c179830b160a26ec235895b0f061144253877b13520e241c787871a4a084c3b1877104c20cf41aa832a917b004c0048011003627d438f82e70eda187c276801f0246182c04d8b05137611ac4ad87830c721144253877b13520e241c7878712d6349410987710ec6177c13d89010f1619bc19a834f0e691d8e3be86bb114a1b8410f81168e3f004c008800905ce1db400d88ed0c3f002400880130ebe152c00f45b386d60cd22a5c013187902be12180af04890b9e3b980f5003f007c17b82f50c7218cc45e87830026385430580090022006c1738ce10d3e0d7418788ab0e3e026c04c809102560114011877b08da127c47442e78132024404d801f0ee622f43c180131c2a182c0048011003600f401c85270a660b9c4748459093e126c3bd865300ee152c0d480fb0ebd152e17b82f50c66004c0048011025204bc187804500961a7430f871e85cf004c00480110036007c3b982f705ea18e470a860b08ca12e43bb85330efa0b9c235876f0a962f5c4608ac2803f1dcc00980090022006c522876d003e27e43c5401f802600240088a450c1612e445e87830076007c40b88490cca2cdc2ec860d0a4e1d8c325844b0c820f5431d85b300ed1d8e01c89350c2a01da00fc0130012004400d8e15148a1db430584b9003e22f43c1877d05fa19bc54784db09d213746948925155a154c2218763021a0d7418b4aad80761524313862d1272184467a87890b961dba547c0130012004400d8a450eda182c25c801f117a15442aa84431b0a149c55c87770a5614cc55483c10f061df401c82e708d61dbc2258635126a1b6c03b4a458ee6004c00480110ed222f43c1860b093e1dec00f80131c2a2914547864306160c744cf876e951f116400980090022006c01e80391c85291600980090022006c70a88bd0f06182c24f877b08b200f401c8e4303ca0044329807713a234944ab878693a3013c4b84311809e2b1c4b883110489007e0098e150c160024008801b03521d7c3b9801f01f612e24d6c65f0cf1007e3b980131c2a007c09281090012004400d8777034a06b445e87830c1600ec3be83c1093e1db458282e70ede26b44e8878913061e1c57e81e9113e2cf44ef82a9048d27463be8981044e091c15486c10da61cb41da85bd0c6a15f45a149ad80761df4122822715161e2457e89830f0d0b9e01d8037063a26b41278257041a174c3c382e700ed26b601b803b063a2c143be82cd135a09540f2820d0f0e269c2ca862d080a0e545c749ad8ba6236403b494b804a276a47ec8d311b1007e0098e150c160c5c18c801f09721dcc00480110026006c0d4875f002611945d4401f8efa004c0048011003638540d681a505621b5c38c834f03521ddc0cf88bd0f06182c04d809901220f0424f876d13f21e2c4a087750ee60d2464b813f157e04ac3be86d10d86007c021889e803f00ec01b876f00aa23c418e8021003e1dc41ba82cd051522f60098e150c160024008801b08fe12cc23289cf1179236e08789d306320ac411384268e570edc395822c915706b462c488f92ae00942c9460b8c16004c4478e150012004400d8099007a00e43b988fd0f06124c2938551035222ac3af8ba91296150c23584c911b522ae01e8013001200e400888d1115630a247ec013001200444e789bb17521d7a455cced0ed9204638b83448c17004c4478e150012004400d860b11561e0a305c03d0072124c293809b013202443058867129617643ba87d71021236e04c8091013617643ba863d0fae2a3a455c013001200444e788ab117b1d7c5d487728c17026401e80390c82182a455ca6f021e26b2447c77300260044004888f0eda006c01b803913ea0c7c09e819f03761d7c276803d007226ec5228550911f03d43b9488b830600f401d877d14862c8c2e885cf0f061dbc3bd85350226120c6bb8e470799221e3528dc89023194c65b807780ee204243cc32303160de4175843290d7119c31d483b815a0f32413c4430ff30b6c31647e1950226120d1c43d18ce359429784f10aa62b4c0d18aa91c9e18aa3e2cdb7030d1ea6033832304b11d8e5a087079552393c314417982f2377a366c4eb0cfd0e661be837905d210ca15bc5270bb10a1e21980a3029e348a059c3230315025602d8ca080ef20ec04a831d0fc2) (ReplayFast.packedGroup 6 0x2212083c88910fa079409a87dd101a03d43d2866f1046119443280fb1c0a0c243e081c9123a31d43fa888505ae041a43ecb3b0fea04d43ee82d7101a03d43d28e0505fe03ec3e0899316ea072443288c113be39442c58a9d126621f259dc1350fba203407a87a51c0a0bfc4448837123a2cec1b58a5510460bcc5db83550b162a744e9887c9677323c4ac882e82330eec08c4135826a20da57cc49f0b8d04d640682ef026a07e640680f11ae904d6406831d05de381443a8b8902ba1e9409a8885136e190c3278301020232ec2e185d510ae12e401d883f143a21f209ac80d11120c7417787a51c0a21d45c4815d047221946378393072a2be4357830b10460c042638101005200b40fc8b8f0b2a04d40f587f511e20b9415185f704fa0a6209ac8750f4a07e443288a5026a001a57ccc6f072a0e4c43281e519f62c1c2ca80c90c6a15ec57c88a4967325644814b238be6332a58cc25f02812c26097812b034e277a57bc849128208b40848b3895e717141dd8c2895cb10cc19b4ae1843a160a3e2c1150f892b4e329868708252b461408628957b110454041b78732062c0db871084eb0c0c13a8e2294370bac50d4aad802a09bc14b8d4e953b116443cc5c50ca100260048878873300241cc428780120a1a059c00901652a3e0048e0e938f00244e34077801201da542c0091c9529c60048e609237002448d4a4580123a0a01ac0090069233e00488ce831700240c54a438012384a51dc00917dd21be004886e91cf00244734a37801237e2518c0091b5d28ae0048d50945300246274a2380122bda503c00917b10b7e00482de9063002441847bb80121eea4fac009195527a60048c908f3f00243cf49e580122d3a421c0091085241e00489068e230024388437f80120dfa1c2c00907090fee00483fa9213002448443fd80120ff21c1c00907050fc600483f092a300244a8477980121de2219c0090865028e00480a2914300244504141867a05024cdc1ef1355260e1da8b5692ff2dd40278a850255259e118854a92c314cc5938550929f127c24849358c7a19243b4830b063a0c7c3ad86a30f01248e16b8628907f20fc24b46a3801219941aa82f307060e141c08849128226044e9821d020a160c3b2849b0c1a149c35140779a4e01da490c99b00ed246e733807692333a3c03b48e99c9201da467ce4d00ed22f671a80769117246c03b4887919e01da0b7c16f00ed21be708807690db34d403b4867953a01da40dccb900ed204667980768f1728a403b47899aba01da163c2c700ed1e1e49080768f07304403b477d945601da3bdc9e500ed0e7e1cf80768eef28ec03b4431886201da209c41300ed1dd649a80768b5f16bc67c4773940e01da3b8ca2300ed172e2e5807687ab0f5403b476f97e201da3b5ca7100ed1d8e57280768de7248c03b46ed98b601da32aca3700ed194e43780768bb72b8403b45d7948601da2d3c5a700ed174e4b080768ba3259c03b45cf92fe01da2e6c94f00ed17264c180768b8f246403b4233846601da118c23100ed0eee1dd80768b17162c03b45c58ca601da2e1c5d100ed17062e980768b13173c03b42378b5e08da2c1c5cd00ed152e2e38076877f171403b42e78b9201da130c5c300ed026e2e080768133162403b40918b0601da01ec5af0bad00ee2d783be807316bc2ed40378b5e195200fc37b06f20b94192401389c62922004c0090ee50046336868c801300e43c180910136026417388e9003e004c00480110eee03d470a810f006e1e2c352851104c100de00982e717521ddc32c80090022004c3af854b0132024404d8775006e0b9c47480f51c2a00e43c1803b0cf60d0c3ab88f10ede00f43c3810f0efa24cc30dc12b132e39d201ec037007623c43b780390f06004c048809b01320b9c47480f51c2a043c3be87ef126604ac4cb803d044e346431b8c49056a16ea2a5c0130122026c04c82e711d203d470a80390f0610860878940807b004c18f831d1c2a2fec3b740398122026c04c82e711d2007c01e8039002203ec22c849d10ce124c31e852711ba1ddc436878b0bb21dd4518884e85cf1ddc004801100261bb43af801f05ce1e0c2a58e150a8e026c04c80910efa2d943b187750842221c1a7878b1406206c00f8783007a00e4293849309461dec2a3877d16ca1a7459a874f0ea61d64379861b03661b5c09782b3008a34c230dc74f003e1e0c01e80390a4e124c251877b0c1a2cb43be808b009604ac09780b5079e0e241c7838d0e622f3c3c3861b062a222c3c44763803e151c3be8b650f0600f401c82f3165e250442485d906aa2cdc59a81090a4e2cb4159874f0ea6124c37286d7094605243bd832f0096178c0978731016a0e241e744218dda007c2a3877d16ca0024173878301360264048803d007600e43ba8c4b0ed6124c251877b0ec61dc43c486530936192c32385cd08420cd23b8c01f0a8e1df45318615030a0d6c59a87530dae1104313476b8dda007c2a3877d16ca002400880130ebe06fc17387830a4e1a6c30687630ef6128c3b58379063a1dbc3b88e5500ed1dc601e803b0072246432989e88ed7128c01e8037007215741ee8615070e1e24236844b12311d8e376801f0a8e1df45b2869b0c1a0b9c3c1803d007618543c48a4319c61e1a376c01f05ce1e0c2a5800908ca0044305c15d0201))) (q (q (ReplayFast.packedGroup 6 0x140e281800c8387070c006449d893a00322b2c56500191296252800c8947128c00644af895e00322b1c5630019111e223800c8ab3156400645418a8200322afc55f001915762ae800c8a7f14fc00645578aae0032287c50f0019145e28b800c8a2b145400645138a26003228cc5190019156e2ad800c8ac3158400644ab89560032288c511001906fe0df800c8d4b1a9400644a98952003233fc5f90ca9196e22c8af28c43191c335866d16710f562e283bb05cd0ce6104892082df0d540b7406d9532322a00dc3551a150036406800d01fa196c40683390f820f543ee806d001a219400d81c901ea1e9432c88c10cf629340b086208cb72034074800c867303ec006c80d001a0ce4411865b0f820a5c5c4465b80da31dc43a4423873206d43cf871106be0dda19cc80d00da21d45d287c101da01b443a83d50fba003441b827f10ca1e94211888516ba00340368875174a0ce43e0865f06520f543ee8b890cb6051c26d86788cb70db40b644238cbe0ca457e8b4b0cf2136c0a3819f13810f5603683d50f82108c6b8882288df0b944574423906e00344068419863a2f8a1eac00d106e0574406831d1b4d05b63cf816d19cd09a613985f5054106c65be824700921af2045c405072e39bc222400d8fea01b4045800d101a23fc27c8e0510e9022e0068b891019014e3068582801b003442b8015101a014c3ee8cfb07aa20da029c1c90fea09a43d28a8708820b5c314804f048e0acc56381ed10ca277c4c5400d901a005403687f5001a325467d88850fba25e41a187c100a603ec43a400d8782003420c87dd04d21e9440687c110ca01b43fa80fb10ea0b5c3148a87132607245a8801303622b0c094808b011a04245af41b1932602d4222873f0e7a2df46cf8bcf021231c40d84419883220343fa806d067e208c37c88368833245c036400d801a22143fa806d0686203403687f5106e25e43ee83d5863a23da006c7f500da0d0c1e082690f4a219400685d50fba19ec32d865d06622a1c398873d16ea1112006c58702ba003400a8269121a0402134c80d00da03d443a80ed0f8213e4134867e86a717544c442ad857208d2134c80d0fea09a403642838b821dc2134c34301da1f020fcc06711ce07f410780e31211066e2c3838482ef0c8c4fe413581221942083c0e911d1025e0cd837880db041c43a81350fba219403684db02ee1e9404b82d703f21f045ba8b6f13262ae42358c0b0d6226420fcc06d1112148428689110bbe057409a87dd012e0b5c0bb87a5020e21d426d886516de264c55c86b70e121c5c0fc81e503de22144d089b483f3264c5b782430492088c0248a8b1cf60d241348282812f04d43ee81770f4a041c43a806d09b6222440687f5012e03240fc80e50f8211c423583870c6a0ab444285fb0b56298404842ad88d618d431c895b14920a345ba886506a62bf46c381e9167a29e45af88a5055a17920fcc097019204d43ee81770f4a041c43a806d09b6203443281e516ba07e43e08353934e0e4c1ca8b75051a2924583889f1ce2090a0fcc80d16ba079404b87f5026a1f740bb87a5020e21d4036888910ca14842868d4d10462bf455d40978fea203462e87f503f205dc036810711120d4c00d809702010d4e3fa880d01ee007409a87dd02ee1e940838875106e203403684db111221943e08b7508d6302c1a78a9110460bf43378d890d0e0dbc68a41f9826a1f740bb87a5101a219448e8da70036007410886af0832208a0bbc80d106e0c7c0bb87f5123a07e20bbc837084622140838875026a014c3ee406d80da041c43a8889101a20dc09a87dd07aa221457d8911097619b459887f505ae108c3d281770f820d4c19ccc75171105de31486110c5a21945ba817716a20ce20bbc865009e05da211c80d063e31d40fc43d59112203409a87dd106e041c43a80530fea01b4211846f0f8219b434684bb07aa207448e81f907aa04d43ee810710ea2d2c3e087a515fa21944608b09051a36f452f481d90ca0c7c1b5826b0f4a0bf419a88c104b62dd41468d8088df0d4c4e344239112244450f8b1487ab04d43ee810710ea2d2c40688650726164c2cc86370c6a07c4558846f09ee101c3e0862d01da0b6c11d84230f490d4e336868d06d60d4c135405383de16641c9805280db041c43a81350fba2224201806d0bf217fc44287f500a70b5c31681ef1356090c1248aef0b322d2c47d862f072a2a6c2228b270e7e1b1c35b8ab300a501b609a87dd020e222440688370d1e34a43488649104609ac18581e507aa221440e81c9123a1fd441780ed0f820cf416b862d051601b42cc482f904621d443287a5028e067c4d38395138120764068837026a1f74083826b06160794411887510ca2e240fc87a5134e0e5420ccb7515210f56444880d106e1a3c32481350fba041c694869104d60c2c0f2858f18ea2d740fc82d70f4a2b1c42b8243044e1952135c31f1959041e444880d10fa19b433581071c0a20bc340826b120a291a135c87d0c92222440688370cd619b44888959026a1f74083830b105e0dbc34080f50f4a19bc4118bb706aa03ec3e08e050cae18f4323864510ca22144de87f5103a0a6c0b7841904fa09ac2ee847d0c460f52417c87d101a2224335866d1222256409a87dd01f61f0470280f50f4a19bc41188650d2220bc2fc87f5137a) (ReplayFast.packedGroup 6 0x24465c28c4885bb2e1416e490f970a32d247bcb8515b923a65c28c8c91cf2e1460d489f970a227a46bcb8517a522fe5c28bc6915f2e145fa46db970a1b6a444cb8515ad22165c28a3e90fb2e1459e4875970a2ca2432cb85132113f65c284fc90c72e1458b4857970a235a1f6cb8507d91cbe5c2872e8d772e1435d4731970a1cc239ccb850e711b065c286c08daf2e1436b46d3970a1b4a047cb85011d1b465c286d0906f2e145454733970a1cca35ecb850d7920be5c28ac290472e1456647d5970a278a351cb8513bd186e5c289c085f72e1445f41d58c360bec0ea866f0d0b2edc3fe461b83aa19b43358ab705f607542cf866f0c7a191c201818f0caa1ff44018355131e25045908bbb0bb2041440585270a56126c6ad842886e321244a08bbb043e255217dc2fb06e1168e0e1856c8827170c0b743718b3e04ec336866b0cde191400b8019152a2c4401a85a31926170a17dc1d505f619bc32b87fd08260dc42e144138cde1ff42cf818f0cae18f432285a3070e10541ce8803087a0f241d8837108250bee3e581d58b3e04ec336866b041a075417d861b16223494070878f031e10f40b180e50f59063e352818e8c370bec09d82130406085c0f2866f0c361f9c40b80e117f21e5230dcb8503aa0bec09d82130406085c0f286850eae03240708791009e2b1c12282f306aa2cbc4e982db0c36227a342c2fb0276079432b863d0c8a0b5c34280c9170a0bcc1aa82430d3e0c5c12481831aed1a16101821703ca0e045db8243043a160c3068b368cd3113459f866885f71a1409d820d0cde195c35187cd0fa60bec2c446a3827619bc10182170d46038440b87d50ea91a8e10981e50d461e543ea879a8d471a8c2c486b3176e1f9a359c61512451a8e5c288190fda0b5c4c982f306aa0c5c424821f0d6609220eac685027608340ea866f103e1f6435188530fab2edc2c446a3827608340ea87d9042e080c3b680e10f42084c3f881e517f11a1609d8213040608342cf81e503aa19b4335866f0c8a19d42d18387006a005c0708415073a1a4435287d5033e039434287d90fe21e845fc88528d0b1a1447687ad133e1e32342c8ed0f71167e09d859f0d0a18f4336866b0bf2005c00780190702104c3378c9317e504ee09d866d0cd62adc3228af10b560e7440185a5070e19bc3fe863d0c8e1a8c2e187cb10922cdc10e860d0b060ec41de83c90796291421e804f094a1e4a40ecb1d1642013621e83c9079e0134540480d8d4a1a42351c13b10450dc61aa85ae8597027453e413b8d4619142fc85ab082a0754337867513621a4409d89b9063e0dc43ea413b8d4617e409d866f0cae1f3c40a82fb124104ee0ea86a30bf219142d5839d082a0e1c337864713621a44135880d11ca20b440a883502761e5c70f82ca827704ec522480d8d4619142fc85ab082a07544d8866f0d2209ac41946a38cda19ac33780170032003c49a8a9483ab19b4335866f0c7a1914482882f03aa16ac2fc8bf3002e00640078b1115e203d43518de683ab20bc018885710c61f2c40e859f10ae146c348803110c620dc18386a503aa0fc466480e30f62268c3c941d58cd619b4482803110ae146c431882f060e20742cf869108ca203433787fd0d4a37b40f28837078218f43228c8903aa1f9416b8ac70f2612841de880b0b0614bc30683550d41218e10180e907e1215e335866d03ca20dc4178b11156e084c07a8aa117f229a240ec837105e19ac33689050c8a163c2d185a9103a17e42fd868503ca2c446b082d701ea2b1c5344837905e19ac33689050c7a191441b85a30b5220742fc86850062080c00b838110ae104a41bc66b0cda241432288370b5600c443188650eaa03a44014865906e218c322866b0cda24142d582031005218e335866d120a19142d58031105e119432385890ee2219410180190a36218a432c66d0c8e19ac3b885890c8a24142d5882f08ca215c28d83f101d2218e348880d0ae1215e417866d0cd62c4430a8ab70426248c5504837905e19b433585f90bf6005c00c800f16222a843aa82d711961622417c66b0cda2414322882f0b4616a41068af081ff057407f482f8cd619b44828645105e16ac2fc80170032003c3b489b915e120be2e1820d104719bc64987fc903b19b433586450b4616a42fc85fb0032243a406c66d0cd6195c55b88090a361a4435280390c2a0fdc5e4880a87bb111c1ee416d8f3e0b840b6461b8fe6088c7488a391c421fb22dacb85021e186a268c465145a051a1fcc4d107f11566226810f0c7612242da8318820f2e143a8874f0e521cc41da8e00801b111c0e2800c80d316242548107074217441f083db041a085c07a80688a8b1624048893a89a70eec4a7418f8a2a1a4204bc5450d1a134c0c780968a8b14142ac80970a891fd631087dd8a221a32383cb850e0d1f0619e8b1886a306a41a847a586aa370a1abc66506ad05fe332817e83f312b40fc477189522ce203bc5c300ed1aae11c8e1a8233129c08c41c18382286a310c4a90c41151e28888628963151c25844b98a8e12e2259c5470965148e2a38522896f151c25b45718a8e1aaa224c5470891150e2a38542801b15c4006456b8ad600322b7c56f001915b62b6800c8ad315a400645738ae600320e2c1c5001906e60dc800c8a7b14f400645078a0e0032282c5050019)) (q (ReplayFast.packedGroup 6 0x1f6408087f105be12c421644b39146207a216c2d701221e844c988d30c5a18a421e843b0c1a214c39885890e4e1dac1db887316de235c44d402b84c200ac16f43d195162b7418542bd8f42132c1e842558a1a1a32015c02b10a62b74106809106a624642e185a9124210b412a83d30a96179c15e85ce885b1e84118876d175203543de83d195e606a456b402b841a02442e185a9078210f453f802b10660c74216862c84c30b7c13083d1077612e4258cabb10650f4604883bd096616241e885a90406085c53c426185be2b9c3ec826109662464258426185be2b9c3ec820d124202442e185c504c2179c3b14ae785be04043f882d7162a2b9c2538b179426214a58ac2df10662aec2594ae7812212e42c48adb0ed528d6219833493bf04ec345491981220834190835312320384118876c90c308742ba85828f4b141428a87b68e932f8412446d98a2a1a22292c21d0762160a16fc8770a4a207c36c87d9106604043f8831d05be1ef40c4890b0e47040443d866f184e16343464189863a0bf41bb837910621e140c4867106661abc47c86028db304043f8861b85ae07bc1e388c10c5a09245778599087a10ec22180230c5e0e5c39188e88a4b21dc29288330c361b643ec82f3063a0d3c08087f10cca35ac3d087a50f7a0cf44e98b2f06ae2ba43a4869e8f4b37cc0728cbc8e930bcc33287a5065a1c0426287490a75186e43b85250c351cee0a1814511491b660dc87d90c3704041e387f083730c741bb8379037220c21e3c1ef05ae09242cc862d11f6008c1e3808a8a4b149430d80ed0f79186e08087f11ad61f6416b833d0cca0bcc1aa8ab102fe0cb40a288888a4b21dc3d081010fe22c74590866505e60d542ec8bbb1282298c18a852b0212222416b82d90dae023c36c8701109608b21f7c3bd04c10bb6109865285831054292418d8682310a0b6c0910ca60fbc2d54101820220ca05dc2a3053602ec0c641018c3621ec080881f0cbe05b433d83410f7a0b043ec8205063a11bc1728bff053606341be42c18202207c30d887b0cbe19ec1a087bd0cf2136c16082ed037e06ec2b387a085db0df418f814685830b843cf82ec831b0634160461b82da1a2c348866b0cda1edc28a85210f7a107409d887709b6040440f873b0f4206a45908b1d0aaa31b45258889160e0b3451a416d8202207c0b6887b0bf617fc2fb88770f6e12ec336868d10c2136c28287bd0e761e840d489b3112a15542218ae7160e2e8c30d802513be04ba573cb2f163a292a39dc833063e24746b4461b969607c430d416d8e76084c080881f0cbe2b9c3ec867b068220cc3de867901da136c0b6814695cf197c33d834110661ef418e8df295bb0c744194a8b8c9a0c0417f83530ed905b60b68ba894f303843b648458776177239dc8771066040440f891706821ef407687a1149a136c39d8df3063a1f640a38567037d1cee59b86110bb212f40f282051af21f642b384fc88470fcc1ff8600852317141dd8a24820304046ff87bc82030a444198a790f42108c18e87d91182040442246fb8c2a3052080c917149a13ec27984e702c204041ae873a8203293448b8659193e1a74306861102021bea422c83314f221143d04423906629e43d082fd15ce108c42287bc94f30c7c0db4845852220cc526891709f613cc2738161108a0d3c23787d906ba230439dc73b14bd211643b8291149a139c27984fb0cb220cc501869d0c321844422846f0fb22dd453c4845852220cc1b08711108a2a2c18e87d8852320cc17e887b15ba19b46138aa310c2133426785050f7a0d3c219833b014a0a44357831f063a1e843ec81a911822f5c6d24b09837207140514add90f619bc43d868b19ee17dc3db4ad782522b3608788729587089c02789d11b762a0c0f682cf05aa1a8a55dc31f01c203c463a876c85830b040514a9180ca094a422c39906ee071421946fb940612f432c87331596215c27e8b2703060d0c1a08317106620243f8881f05ea0bdc109896b0d6e2f5c3d041018122163c04480a511f60b6c4448249048e2dec31681e5043a110420388530e7213f42c486fb02ba0d0c1a08833077e20240fb87f1103e10cc31e884f194a25ac00e8a55108621140804a8b8cb21a743088a03118221dc52684bd14fa29e40528433106529f620484071af2164c316823b19fd29e65a588570e66060c18b863705ee371c2ca4a418a8e1a3251fc5050a2a2ad251cc6710ce61eda516c4d50a85287e22d85031121286e17e866f1c1a343c4fecd1f066d134e2e2845909a5278e1cb87258e4a1cca4efcbcd00a925ee1c3897b08d1246e437891a93831c8c1cb427190121edc1388ba88cab1adc35e459f8c1a09820eac0ad110904ee09d81d50caa167c10187fe8cab075409d82170ffd167e0ea859f0cd619b455a89c10caa20b41f889df0f9e19bc40a80c9027607943ff82130dd6090c1248941160225524efc1d513be04ea4e0c1d5027627043e789df841a1ffa4e0c1d50cde2edc40a41b1970a06c23e0cb850f8126f65c28b0883472e140d1497f970a25fa1a8cb8506a126c65c28e5891532e144544991970a39c24c7cb851c9d05065c2814092b32e1474644ff970a13fa452cb85114908ae5c2822a92ab2e146bb494f970a2d921a5cb85069524ee5c28c18926b2e145c74933970a2902353cb850d4d) (ReplayFast.packedGroup 6 0x23c280830f0156043c0548e64861f0c3c07a87bc861f03ec44b428581ee080c3c040ab9cc61e82054c52f1962000c1878659090a24ac055835b06aa10fc20580a9130613bc26f8285090218ec2d885e1076e25563948732850b121c18c84550b6e0edc393872d0e2a1cc438185e30cf60d1414281cb045a07b435845018f8e03ec43d44859256023c57a848509e621ec07a89cf0f5512164958af5011e14bc2a881a9090a32c43d580f510f51216001835d0a5e24ac1ad840b0aa206a40558501087f14bc187835b06ba109c24285b712a902ae545843f015613b46b24a8b887e023c29b883d063e0c743d587e3021e06a466d40ab811e225c21f808f00060d540558a8b0fc603d44d187aa951714dc21f40ab81d208e447c80ab15160bf45fb4a8b81d20c2c4808b1294db1eb407d87d8887f0a7c0478a5900061a546b286110a5e30ac0cf808f00060d741aa834f087e20544148379063e137c2778795035a2c6a21fc003069e29b43da843f03121eb2536c52f1856067c21e808f00060d3c536883d19a20dea536c4eb01f600aa520c2e3144524ae04788130cb2000c1ad835d1792293426f84ef1552260c44442898122170c4b2896707f5023e047892b00060d6c1ae82891306254a502c23107f5034e0698e728e031c0435788ab91c61e5c18e878e8e031f343ca881505de03846114501940a07721a9c20f06a5102e5208550869302442d242898a5e0a242138e57140a300c0eec6111552292c0ee854f09e224ca144c52f034629b20d5c54f0aa606ac280408f9256000c1ad835d0a5e043c243848b115618c422984271792023c0278a8a811f14bc087848b00060c3c18c892b090e18c45e4835b06ba22ac047870110ca1c5421384530cea0d541168dc1039635940d18aa9081622241a4828905b92a3607a8aba861f18e4187848692ab255418c44858a5e18d42d8848492ab341c69545b18c5e16c45e4492b800614bc68e83131a411aae3558b610f19225e52c802a8da335ac3d046c381ea03f43c0879705de1e3a055c7e31b6a0226357882880073034297889712561a844a18115022618c43318661062a121415985b71496153c04486d1011e395c49d86c30e0210241e7895500a2000c11640898a5e1a844a1831505660222054c0a90156154a520c0b50a9d0226044892b1306198c3308a4b0c5910fe297843f1256225c35089430cc6198408a8113062a0acc10f89551496153c1e78409127622940128040887f14bc1ae8a41090e18e4318845508a60c645e4821f12aa2a3421f89831d2e0f3c1248409004a18444524a8d92aa2a2e21e8c6b155210241e74a4186b60d74297810f06262904536c933185529062978d01130714bc67e489d81d203f41f847d7923a1e922b2c329028d157e2af80130f6a196411f889d0aca1ecc3df87d7069e24dc31c82f5130611b23ebc33706ee0ccc33886028abf004c3da8659047e22743d98565148224dc3eb855e9483004c32c823f0aca1efc31c82f508da260c1ae835b061e075609481d50255260e32c823f193e280c34e85270c221dd4452838f0f7115960878997025204ac056888515520d6c34e455f8f7e24dc1a78337066619c430183750abe159424a49378cb2280c34e83170c22060c35d8a8c913b0bcc59783550bb22cdc4e9889d0a75236627a84e306aa274c5978a03166e2cd444ec61110571aec3a947a581d237da391c301126d1a26087810d0d7a1a8c39489828ad32f3c6ec831502122272296c3951786165a28bc2730bea1614134829b0b560ba4415442d83e22b021f2cafd07ca090c0f489ed099e2c143168d8d0c510f961f28241160e2c1471b867713210f962678afd07ca091c0f482d30859133e0248e8489672bf441b84b318a22c1a259c223043e12cc44f86bf034a23dc2a88d850a5a2292259c451167e2c1433b885687cb092412282d305b6087c21643d38c9e0c0441f43d18baa243216fc435185d09c6288868882030f8c20783e080830b6c0208248805720cc01582df02021fc4138887b02761a3467b868b09b617cc3d287b7097609543de8abb0f4206a41e8831d0fb20b5c113855111b22eac0c2831a87a30b7c138887b02761a3467b868b0be61edc267802b07a2325c649881e87a309c4391881f069e2ba4015427185be04043f882710fb2083418e86af09650af629384350ad109c608087f105ae232c015c2df020200ac15e83d307a221ec3f885170a0e09c425943d185be02441e8885307ca1f6410685c317610f9608082df0fe20f9430c883305ae2aec5b7862d0f4211044c988d7809e10b6351812a87cb040449187f087a3040416f87f107a21f6416b8adb02021fc416f802b057a0f4c43d865907a21f6416b858902ba02443b588730cf218a431688330c2210d42038abb037e15bc27e87a10a4e114c53643d1841a0f421e9c15d0276290215ec7bd02021fc415e890b10f50af601582bd0a2a0b7c09d82bd0a0a331c3db42bd85be098609d868c805720cc16f81010fe200ac3ec826110f60b5c55d8b030859098646b802b0fb204043f882d704c20b7c09d868d19ee1a2c3db82550f7a20cc58b80910b1218b431484350c1a27541e983e50b420e945cb82bd063e0c2a1e9c03f07a6313412449d58a9627541f148d785be235c43d89198276331a46bc5df0056))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b04369839107161ce43588b93160d0ac624d87fb03960c7411c80fb01d21ebc58989f30d5e1f9a0e5c7e509361fec356879105121fdc2328947039618dc31a85770af230c415887f3093a2ce448d85c5070e19246428599076207941e5830b009e1fa418e87c88563043c4e984530632121c0c2894d0562101c6bc8409079e012c744895d8dfe1af20e5c6ad0f220a243fb85950b260e1c1c88b390fe6043c4ae863908aa0c640e5898b000d257624483c50255114e32e84531afe19e24a6c10f0cb219e42db84fc928f126c467c9170ff521ae48785928b6f0584094449b8fca16dc54b849b0fe602a4435449b8b6e1f9c35682890fee19bc34783c1119e126c59c84171541233e22c86ad0f2219bc07d80fd01d21ebc3ab88cf0352268c0e4857712ae04a44478109000d16de356879105121fdc23283c105e62cbc21087f308b219944248941166e17645228109093a166c1c8838b0c2221322cdc2b3129a2b641e783c9009616dc54042898d5a1e44144859b0fce0bcc1aa89d30fe62ce43f280fb01fa03a43d7875713460bfc3f489b70f9124962c383030ca1166e144859b1651200607d87e48b371fa435687910fca0bf44db87c91346262c59c8dbe8937116c24e853d12a223344be42898d5a1e4448282890ff6196424d845b07520e9c1e086070b3600dc30a8b0b166e149c3f3897d18a623343d78951093a06a427989b28b3717142cd87f28b43002c3ab459b821e25043f3800b0eae174c4c587c88513126c31e86430d5a0f042cd87e70d1e098400585a1124a20042e287f3077a02a414487e50d4a0c9c357480188b60f0401b8c33093a14f44008843919a25422cdc6ad0f220bcc1aa866513a61fcc53185c48937116c1d483870d5a1e444a3849b0ff604ec328859b0d1d126e3568791070e0ea422d89470cb2126c3f38e030ca202442c38843161a25f224dc6ad0f220bcc1aa89410bb2274c08285270fe6125424d895d0939251e1788649120e251c3f34b3d85fe36824a3c35513a61fcc332831710921a7434f81050566149c26c849b027e0ec45cc89470796073c02286a28b3f16742cd859f0c4d28463ee86910c8e19ac6af847c92bb0ec445b486b8d4a1fa2356c0f50fc9187e28785031541134617982f50c3d0dce4fc8c7709a21fa435687e50cb21ebc5ab879111b229343f3834509ea138c17e87170e3226dc35d87f70af231bc1b9886a91b30bcc46c8a4c8e3718a459e86268d5b1f9450884d10fd20c7417c82390f5e039407b8757039231d43fb8c391b6219ec6378733130e0e5437b81f489a31f244ae84eb09f21ebc5ae87910fd206fc26883290e3630e45a383450e321c4c5b0810d153204ac18b804305ea0bdc3564b6191521b5c31688fb016a04ba38dc95d09f213d400983ed0e360ca41a2891696bb257427c87af16af03b43f24b538a4e15aa11dc6dd05b608ec3698117022a0c621b9c63905ea0bdc1b9846c90fb0bd4432887c969f03dc3ab4b438d361a741ae853a968300c40678756967f04ec09a406b812601aa573c459093e2b9a1f7c4a9093a17741f74b3d816e0b7259dc6a50fb90f0e2bb86151396164c1e186269673127460e4b298fca2c6607d87ae962f080c5e04b158b821062577c58707a12b9e1dd85c715b6230a56ec0991cd52b6e0cc854295af19646514ac181d203f43ab496382761a2c346850d028317cc6e640738a12258a037c07300de0bcc0a042598baa096255dc49d1235266e04c85f0930717e42f9801692571c0c39c405b80b6329a0a0c25f02811bc603384af0279157e4c3869c8ab311741c144198b1608c41ea411f823e1ec2096c35b03a9047e495878d021e25043d982fd01521ed420c87af023e1f0c4db87ad0ab21ef44c187b9009e04b40bc855f0de1260e3d68e5100d115663da892b0f1a043c4a087b305fa047c3e189b70f5a10643d789830f8e29bc29c85590abf04ac6388911047a0d6c18d455992561e3453785390cb2043c054855913362444096855f0491266e1ad8ba717a91bc6563804f059e0b54442812c8ab324ac3c68a6f0a72043c05489d30ab239fc1ad8ac71bc6157e16a8884823f10643d7892b0f1a043c4a087b513061f1c3d980a908fe293408f81ef15de2eb452b8d790c6a121c29a84fd133639fa08fc2fd0f1a1eb418e88f90d5e36b408f80c901d2034406a855f0f791066495878d021e25043da89830f8e19643d980a904fe19ec52683450e2e1c6438d86f115821f0c55d84190f592b063da82fd021e26dc3d6812b0252265c02481b29577043c5a58abb03e21adc17b8c70957716546bc86350af21aec29a8486930724ac3c6810f12821ecc054866f0f6a1a9434684db1376151a495c7b50f62260c054831f03861a94070837d059a2a2c07880f50ebe1ef417f891d18ea113418587af0f862cfc0f28975175a24aa545c0e10f5a0bbc078875e93071f1c3da80a90f620c7c0e1865901ea1ef411f8983069e0dd41668b030c52185449549838f620c7c32c80f50f7a08fc34e8a630c2224ae3d880f101c223943af81c918ea1f0c63085e1872a26c22d8cc7501e23792242c21f0af639dc18a415582aa0cca240c5150a0a331c549443f8d4a1ed2205c7950f1a39a46f4430f9d1204aa054c52f061e29bc4958485011e307c05487c701da1eaa187c4851256) (ReplayFast.packedGroup 6 0x10cc1af80a50fce19d402c87e5068e1abc38c821b00621b5c3ab88a102f228b40ed894709ad05de5db83470e2e1ca41da849882c71f2406b8a59069e0d543f3866f027e058c19b84870df504fe06b8a590cde0eec09f816385fa1f9209fc335066e121c0c880dd8bde0b0a06bc47f0fd21a943fd865901ba04fc2e283bb0b8216243e487f7149a058c30681770bb2280c3f3834f03220a1c2c186450c96193419b85c701ae0ac446e4287843a0afc14382f10c9e0c641ecc1050b8d0a1e19983350c8e171c06b82b112e506462e28491197e192c3238583057e0cd20bbc47f0cb229340b183bb0b8a016429384bd0d32230c53e87f1126e13e457e82f709a1058e34d869d0c52061425e88a90ea62d0a09fc6151ca609e206ec13f01ba1fa435287fb050e058c24981051ca2041431e86430c2a1fa43e48c9f069e0d543f388bb066e08740c888cd106205da09fc0dd0fd21a943fd813f050f0ec424c82798c2a327c13bc35d04530d6c38d41cb89321f2209fc0dd0fd21a943fd8163118604fa0b1c7e90d4a1fec32c8b0c81bb1fa435287fb00b217141dd87e505621ebc1a087e705fa058c1ea876b0ec638942f683ff0676353c06e80d70b8d058e3f283bb0b8a1fa435287fb0c8a192c2488557123604fe1b987f080b31f940e587f100b204761b987fa80b3072c3f889bf13ea016427484dd00f619dc053caa90e0e1524313407b835a01e647d812e80b3016422981cb0fe226fc4fa80a70fd2048c55c81630fce34a450d813f119a121c5958079035a38ba03cc0a90fe6338c71b847108d619dc3f68395089618d455487750b7608a4353405988a6072c3f889bf13ea029c26d8ab902c61f9c03c87af0a1a016203ccb9700f1016617e86830d0e136c2c787e901521fcc0918521154209dc14380930a86016403d8a730f920c740728e3080f7171404c8d4a80b31fa417e8277050e024c3cf860d0c2a171404c8d390be21c8c2258279023a11a451887571a5a0dbc02c807b0ed61ddc1ec80c682c70bcc1aa8665163a2cbc424832d06562cdc2ec84c50bc6073c52581630aaa06b4411445383961fc44df89f50fee0d4409d87af1b26114c34784db0a1a2a842c285690fce0bcc1aa866506562cdc12d8a328ad3161409d87e913ea02a43f987f105fa26dc3e485690b8a1c8c4bd8b17136915a630a87211189114e0e589bf13ea1fa405380a90fe20d443d787f702761fcc343814108be05943f381531435059617983550cca0cb457f85d8814f072c4df89f50fe20c3c3d7835103961fc44df89f5061e1ebc22983c100f313b40d488ed07260e5409781651572270c05380790c6a1b3c2ca86c70d6e07a402a44538b1e34b4476430f93ea1fc44b187f708a6136c286852115422ae418789a50fd90c3e3f489630fee19ac34585e90bce0f044ec85690f761f2457e8b4b186e0c3c35888648f770c743dd834f153d27663f489630fee05745b287c905de2efa2b4c10f0fe604342e283bb0ed6160c2e0821d07ca1f22229c9630fee27d43468a970c8e18f432b835508a602a453187ed0fe615a42ec83bb13b127d63f889df0fee27d45b8cce30fd92ca6324868c93eb1fa459489df0fee1a943f883c116e227d4082810f0fe6128c1dd84930b8e397c29386470d1a33dc28c85d91b9e1f9a4fac7e913be1fdc4fa87c916962bf435283c116e20c3c2b484db0a322ae43d786b116ea21922b4c941152d0c3e2b4831706361bf452b8223061d27d63f486a513be1fdc1e08b71063a06e41a789f5153f0c5c1788a9f14ad27d63f4831d0246041408787f3094617141dd85c707a611844fa830a96e31fa42bb8b650f920c740dc834f12ae164c0f2802506160bc418b8315021238f2594c7e90d4a063c348868b0a0a19ac55049df8fd21a9459489de96cb2bf45398acf021e29bc34c8d18937f072c3f8879101c2233c0f28b170fee03b43d78975937e1fc43f480e1119e2c4c58b87f7063e079458c81c30d4a0de41be82cd05760d3c257824912ea00fc09e8105032e0c5c05181210c6e111c1dd8748963303844678b170fee079469689a6919f1fa418f830b01e22cf20e5c7e516e21fb44678b190ff6072c26d851f0f5e2d945cbc1a91365072e46787e516e21fb458c87fb0fd2072c335868f015217a43f98c3316c22a7258ccb710fda233c21e87e501ea1e446548b18919f2dc43f687e5172e1fa44678ba58d4a1444335868c972f1fa430f81ca972719ac24d4b8f83522f5c567c22714e62b3c4f683b50e4e15a43588bcf056a07a418c80af0d112e2e5b080f50f2206a422c80fd01d20c2c3ab8b1716262bcc0f281c90fee089c2bb8243118a0aac5c4cbd7105d2dc65b884a9093e02a43f94b718d5a1f945b887d581521fcc07e879101f61ebc0d48c6d112a196c30a8b890f9239444628bd702121f525c4c7e905de2e16074875696e31fa448b8b5d0ff52d9607a879096c303f459e4ae78b8a2b9a5aec6a50fe92d5661f867a943f12a450f4b29828214141304ad99a8a091a516c10d1b6e14cc0c34397872e008c097494d8a321a3212cc32100ce09624a3c0ed0f21121e0ca8a2c88a71fc41c68b2f1282043c2ec88490b362cda158c37310021fc2144c1a516a9072e0e5849b0ff61ab43c882890fee10f44698a130c4e0aac15887c9009e2d2c16d8b49079e)) (q (ReplayFast.packedGroup 6 0x103e1798355128904c62c7849d08b2294c58589ef0a4e2f6c4a8840f026215aa261c5390d3d08862bf822118d112fe1ae8865113e311224dc1ef0029126611388c5117615fc3514469809e299455e83ce88a70c4c267842d0d450af632c86790c4e1a6c26d82bc83eb07340fa441999921ec21ecc7290d790e7e4d9885486e70c7c0e186a506f10d2e47c87a4868f1f0c1a3811f0f7e0d541798ae9166e183418a821d0b961ee41158ce30f7908ae22c822a868f08e41a3878d15161ec21a3c11f0f7e0d5433282f314c619dc4a083150bb22cdc084821d0c1a18442e587b90b360e341c8838b10990c3e35b81150d790b1624e88c285871e8424e87a28563130c25f854e855b14ac60742878f1e1eb407787d884ef0ad46cb422b893a29120e5c33d0cca31cc12f873a82ef04ec28c8b308037199400d414185b2254a09fc1fd15dd047605487a281b718541da872d127218a405b843b0d820d7447340d7815221ca050c5270add025e054880a80b319bc09d882480af19940b74035888218b200ac7e9002a1fb401a805700b2146404b87f117262cea04bc05700b2277c3fb801516e1016600a87ed023a048c02b8675006a057402c87e90fca0d3438b872901ae12e404b87f3087a02843fb80db063a1f245c08e5507710286050811d806a2d5c3c840db806a31d40728b4e8143035c3f880a10069035e400803480af015c3fd40b180960b72056c6710606319202bc2b1006b1ebc00a87ed006a1fc41b987fb0fca2c643c889f509da2e5a01ac7af006a1fec02b87c90d5a1e4400a87ed0fd202b424d89a3174902b600a87ed09b62e5c28840578fca015c3f440358fd21f9401a87c900af0c7447c8ac0806b016400a87ed0fca03d43c8899f02c2293200ac0350ff6015c3f880150fe601643f282b10f5e03d43c8810f0b6e293202bc11d006b1f9400a87f30fd200d411c82ef00ae2b043c88097815227d201ac097002a1fcc1e087c901621e4405680350fed02b608785b5132e0edc094812b0e4e02b40218bcf11b502c607a88cf01c203b43f881e5162e1ebc4ba87f6812f00543f987e901621f2406b879101ea0c7c07687f10f5e26ec26d84ed0d4a025c25785a281af043c4cb8489025204ac31c8455015a010c059c89f063102c600a87f30fd208e41778ac10fe2113402b889b0f2100d605489de802b1fa400a84a3093e129c3f887910fca00d405087f7016226dc07b8b3c81630054251849f0fe2129c3c8803506e60f0423f805902ba0d3438b8729076a02843fb87c90932176a050c3730cee01640ae834d0e322c1471b86bb06962c0c30888a904521a7201ac015094e1e4424f87f1094611fc1e087af09da06a41a88677025204bc4e188ed0aa215540828023089618e429380b10eea2b3c17d835b0455005600a87f1023a00543f880350166112c32380a08167050405986570396298a059c0150fe200d406b87af01661e4406d81410aee16540f2813f0f921f943d787e9063a27d43468cf7061606a42918643025213245074141827e1f2405987e90fca0eec2e2831d07a60c2c589846115e504fe00a87f101ae1ebc059879101b60f045b287e513ea06a44e1812908960f6206dc7f706a2277a059c0db0fce1f943f480e1119e2c4c58b831f006a02cc1be837714460b141648bb70b8a0eec08085828167036c3f387e501c2233c5898b170fee08e40f282f3016600d44c085c50776040415685830c1a157a080c64501321a2c67b860481b700d43f480090cde035c33a803508fe0f0402c87c901b60984345814102ee0a4206dc66f0fca1a2c67b8e5f1b9d02ce08080d7002a00d406d813e801302cc520800881b7072c1a787e90d1633dc55085230bd6070c1aa837906f61f9c19186e706660b2c06d896c839719bc1aa87e6827f00d41aa8a96820300d409f8261020104fe148835d06b6185472a871a8203397c34840d7806a00543f280ed061e1e4200ac801002a2d843f240158f5e00d402c80150fce0d043fd87e501ea1f543fa40158f5e005422c863d0cde19cc33887fb154226343f2861f01ea2bcc61480d70762072a00ac0350fd21f9407e80f5002a2b943ea81c5088e15cc30f8ce51709005607e8101170a1fa401a845901ea23342e3801511ba00342498433076206e40e5410188b21fa407a88cd0b8e1e443d7803508fe0f045c5831d0f922e3c3fb889112de0274049878506c2272206bc3730fe21fa43f2831d171500d606b813f006a1f243f281010f221f543f88e550cee176c3fb83e5043a12cc2e68105186d040646780e10f922c5c3fb8bb90b8a0eec163864b0b162d042e3405781c22c4c4674035806a1f9c64980350fce199409f85c502de250432583d8806b04fc06b8a590cde09dc2e283bb08320a1c02b8757006a083c569405787761714230800b0b8e2b6c248403581ae00d420c83bb0b8a1fa43ab883f073e017c325864f07c6351c1ea876b089238942d98c86806b10641dd85c50fd21dec08c806706461d5c01a810107c6015c224428787762b9c32d805d0b4109de0b18615047209da09fc13f047217542e087f70c2a15dc44c816306ba1c6a0b1c61514c618cc612831713ce1a8209fc0d714b219d423f83c100b21f240b18177118204fc2ec89410437149c0828776827f16242e280d714b21fa43f3813f06d6) (ReplayFast.packedGroup 6 0x20e446282270b7e15fc31b822713da0c64087816f044e18dc18c8cff069e15fc35282cd05a60b6c351837b033e2f5a0c3c0dd044e061c4f688c5117616fc267857f021e04340b782d311521af435186ef0e52010c1da8245133e00944ed81b302c230c20c3c977118905be6dd8b6317d503763c9822701ba1eac53988c50c6e18bc4c083190b7e06040b7818703ba1e6c1d987a30586232460a41dd878230c43138629080e02dc15481af888a06ae3608742830f18dc4c08227063206042be857f0c6a06ac0c3879a835711ac1d98981044e0c640c084e309ea1cc439786dd0dea045c000846d078a25c412381f705520b5442b41878c6e0c641e0872109c613d43988727076a044c452899116c505be06e87ab118a18d40b78c3109e6398a0b7c9e10f41037630a80dc8223248c00a40dd844e315c462857d1176060424d82ad06b615ca047c0dd0936023c088816f0bf2105408e81ab0aea193404889b7030d06ae2d587230406085c3c0416f82de044406e849b154e17cc2c2811d0e4606ac22c865105fe1e0410b8804835705bc0888aa703561e541aa866501ba161424d811d0e46298c0d7864f05fe1e0437d84b9147506be0b7808f02222a9c0d587950cca0d5424d8a630a4603742c2811d0e4619444db82850bb61fac4da41ab81ba04442c2849b023a1c8c69c844b150a11644da88b30f41023e0b780dd0d1e023c3d385f3198505be06e849b011e1e9c08e845f02de1e5417e8d39136e04d42ba818794c21e3a0b7c49b023a0ffc332835502de298c048858907761d8a0b7c45f09361e6c21e8939012204d45d982ff0f0203f43d084b9107e0ec459b8b1d16420f241e68611071223ec0d741118f4e023e04781aa81bb18f40b7408f8782023c3cb849b01ba04743c785c50b8205bc36187950f2e07740c3811083bb0eec2e2834f06be077432580990c46152c10e831b062a04144eb894283bb0eec2e282e70ed608743068d4882230eec2e28337066a233424387750c961dac2f7876281bb08e43cb849b023a17141dd816f0d861e542f587a10222061c19b8335119a121c15f87750c9603742c1418785fa1e4a088c34f0866029471b8d7b118210a42998db702f21a7c3508943030e18bc3188661090a04442cb88a4811f126c04780db8aee272c44c80da8357126c3cd8c3309361e6c21e808f0b1e06ac11c88c10bba077429981790aa5077621e81dd0b220fa452f4591887a16441f3c43d0ff107761f383eb055a06bc30689eb1d0e0ec410e854a8357126c21e808f0cea19241ae835b03560f9c1f5852b035e33f431641ab887a189c308869903561dfc0ee4649893610f404786751af6192431786610c4e1a4c2c981ab87160e341c887310d761c9c362874b077206ac02883cc8c93126c21e808f0d3e1a7429986190c920f241e788fb150119263c7838d0c921e82361c49b011e19941aa86c30dae1e6c5318d7b0ea61d5e3c786498c921e4a3a9cb21163a10f440e838b14bd1b5e24d811d093e196c3c98bb70c921e3a361c3550cca126c08e87a114c6176458e8b210d3a35ec293861114961b0c36b8aab0ee91b5e3d0879b09720e3456a84908d870d54332869d0c1a298c08e864b08961b0c33285e10ed617043c746c399a61e6a324c2ef1bcd05be0b780150cde1e541aa8a690806126c58e8b211af610a416c888882df05bc3c786490d8630243c946c391561e4a0b7c6c302de1e6a361c49b023a19bc3ca86570c8a17861aa8bb70776014e424869d043a014a0b7c13b0cde1e5432b86450bc22edc0b745e1878208e42ee41af887a1b5c56588570dde30ac63381ae8b232a043608c170e71126e3d487930eae1e9c24d87a10fba144453486910bfe03a400a83c70d85126e3d487570f4e16443d1849b0bc21a346c786450c7a1e544248b371356255c10e860d0f360eec2c145e18f521d5c3d385150ea629a4647868b19c600542f385e912ae1e6c2e283bb0ed6160c2e0821d1c561e3a24dc7a90f261d5c3d381e50936136c28a85190ea6361c534878d0bbe323c00a81ef03e607ac380873b0cca0d541798c72893707943d487930eae1e9c34686910c9229a418585ff093622aa2c8c7a90eae1e9c22685e111ca26ec2c884db0d1a363c32b87950f3f0bcc31d45e1889a1ea43ab87a7160e34ec4d5879f0d1a363c32b87951096255c2f085988f3f1ea43ab87a7135634ec58384db08e20e543cf47a98d4a1e5a3cfc9570b2a15ec4d847918a7a15b23c2c2d900691d5e13089190ea7141428a8aa68427084c00a46fb842e16244c446db8726286411f46cf89522242363c91d002916e659880148abf241c328452f8a221a3a155c62d0556189a104c5d504121ea2112c615087a110c21d82ad0a5e3484350869b044a18bc3188661127616e4398855f17d114be30a843d088610ec29785330db615f45658bdf0c2d05561b081548d5b14cc1ae8bab1b6e05e40c34687813217142f386838b0621141df46678a6627ac360461f8a0a28f22f6c5070b3517ae24f865a85db0bb400a4201840200522e6c019001e005c1c045b58b160e122d9c13b11dd168e10480148b4324a411b459b8b361454714459b9082146454945739496189a2b4c57d0ccd157e2988d0289d302d441d407780ee1f2a26ec4f91532075226bc4ef0cf11346009882b1669))) (q (q (ReplayFast.packedGroup 6 0x132c26484cd0f720d3c4dd846b0f7e18e42e283bb114d10fe3da843f0b36120404c87d5023e1efc2e286670f1a19dc1f28ac90965199e18f8a2a89031f0c2cd82390faa047c3df85db0f72026433787b50cce1a942404667887a199c26d8a870b71199e46086ad13660f9e1f385e195022614499459b81321f543da859b0f61175e2e2866f0bae083c0fe875f060a118409a45d78b8602442e2878b12420e1c2f9876307620eec45b87b88b371eb4337832905fa1be418e82ef0bfe386406a80d10c562b741a3c11f0b8a1efa04cc7b30f6a175c3528481068e1eb43e186650132191431e8dcb031e0d840f789ab0f72047c2f087be8133175c3528481068e1eb43e186650cea1f54346868b0a0a166c2be809903de26ac3dc811f0f7e17142f044818276120413045d78cca1f541aa82f3023e1efc2e2841315620c5418b85d9160235ec59b83c5043a0414293860d0bae1f0c2c887b90eea192c2f045d784721efc3ea85db0bae1ee41d88667103a0e2439c4413823e1efc2e286650f5a0d1c04884128fab1f543da47e78f8e363c3458cf70a0a166c48c8e0a8fcb185456889568faf27e43e347d58faa324c3d947d58faa0f643d647d58faa06743d847d58f860f643d6834712ae1eb43d981e50df21ec2112c2251271168618e8606850b0804142442d959e089c216410b821604a223cc1490dca1b4a228c4790b510b7e2d082568477084c17485aa82670fc41fe837f07f60e041c183c101ea03b43b6875f0faa1d943eb875d02662c4406d877a8267129c27683c1024623b41ca8393160a11ac31c863508a22d2c2ca86a7114a1ac42e38b47047604cc16f862c8faf0dfc1c282130b560ba44fc87988fab03d43b680ed15ea1d7a3e4c213040a1f7a3ddc64701fa1dcc2ac473581ea379a234c66b0e69106e1c684688413105c20d847c802b082400a405b80b6005213fc27f14211ebe6e980148f5309fc72f410184fe04020bbc17700291e1e6be80148eff1f5c00a45178a2e00523becb67002902ee05d8014859709fc165426984d200520dbc1b700291dce556801488df11bc00a4339867200523a9c77d0029169e2d380148e97293c00a4749951e00523a1c7730029163613f858c8e6b323c00a472f8f0e005200fc01f00290e661cc80148e43271c00a4711958a005237ace4500291bbe6c180148183030400a46eb9be20052371c81100291b863f780148daf362c00a46c999120052350c87100291a4e48f8014852f0a5c00a46899a2e0052324ca5d002918c652a80148c5709fc6874609932a0052005c27f0015181e60480148c0b09fc5f245ff97c600522fec8df002917ee13f86ea8bef29dc00a45f58e2200522decaa3002916ce49880148b2f23c400a407d80fa0052149c29300290a3e147801485c30b8400a408784fe021a139c273002915fe13f8606852b0a5400a457d8bee0052299c5f50029126613f8608890f09fc302408181020052137c26f00290b961728014843309fc10c427b84fe09ea150c2a100290a7614e80148107020c00a43dd8bfa00521b0c5ff00290a6e14d801485470a8c00a42e98bf60052103c207002907fe0ff80148423084400a4215842a0052102c20500290b06174801483230eec2e281c3063e0b041ba819106f20b342ae874910c2090a160c1c3069e0d7c21983610d3e2824223852701da15ac1dd829105820f7216ac6a512990b3e1dc84e883cf01245bb40af844e27b400082cf03ce09140578ba700861a2468c8319179e121a0f3c22713da07b40f386b10e4e0b5467f831b0b7a043c1da42d583ce089c4f681ed0d620ad42438319021a1a8c16a81b0890f1c9c31b85bd076a1a6453742cf844e013c4e88ac31b762a0c0f68d1905aa0b3c35b88470d79062e190818b03120bac2194485924e0052241c52712a111b6252856c889f20c458743e98b660052136c26d0029093e127825100ce00f20fcc5d503f10a6614c801480bb171408c83bb00ce170458a805d12110f6630a8000878b198439a41f794f604840498ae483bf2e443e341dd83ba1ffa077c0ef01ea1ec20eec0ed0f6903762278d530dc61ce2000c0dd03ba00042528e548303033c09e40d9910621fc41a81df02761a94345400181ba089c46285bf0c6a000406c83b303ed036662b82271176060406c85bf0c520b4c360872d076a120c69040d985b603620fbc3c508da21cc07a880a80030374113812318ae22ec0c088c50afe18dc5398245048e0b5c16d88a905a61af437086f707b2045c00081f687b3089c2df88bb118a18bc241869a866b00ac4044285900e00520eecc57044e22ec0c085bf01ba048c05481dd05520b6c360872d053e0ed20eec9fb0c560ed4221872d0d922b620d9c2250c5504462fd8110830f202407787b082df29cc0b7888d118a18d406e880f01ea278443b416f94e6203c62b834f14e603745db8839104a016418f82fd01c21abc19a81d700621d7206ec0dd02de089c08788ba82df037411384cf030e08e40b788c511760f040278dbb13a215d42be810d158600e416981e5002a126400e8025079e10e453f85a91b06381c42b416f844e133c4f688c50b7e22ec2bf816f076a043416983d8830f03740c38227036627b445d88c50b7e133c087810d0afe05bc16986bd09321ca402183b5129609120d9ca73111a) (ReplayFast.packedGroup 6 0x17b6412842110fd176e40d89670b8a0ef22ebc9bb0b73141428a892e88af2304444410b82ba17b203cc67909b619ec23284f30686058427d84e70f9603f407a878f01d21d6c22b81c90b72042c5d1807882170e1c0128b39000e042c3ed45b9960e01e603c8b1a89870e1c0f2859888af1f6432c878f06ba130c3ed85b908ae19e427d83468b73294426d8b39070e2e8a22bc35d011a043432c87d909861f6c24e845908ae327c39886fd045a0c6a22bc1c9000a0bd42bd8a370c76136c22b8a510e650526179853b0e9e1b9439881490bc62e622d8c7e30a6e026407d89f90fb1167e1d08a1f0509166e27c88fe8ad303b44dd84ed0131157e05487da8a930e4c49a454787da1c32291cb4d0a2a14145bc8d950d15145e306881a8a2711a40bd861f0d190b9e11982e689d3029421944dd85ca0df213bc277030a1c6a17dc8fb05f5132635184b785f604aa240c13b0b7110fe1b0818e882714143c843a5874a1dea1f3c4a70b8a12021a5c513013105de0bb8098868f03ec04c429f837e02620bdc5150f0d056e3d588831c1220a20abc32311c61f2a08fc3411229032e6388b06813302643de87b101961f0c3da817b0efe055c18f87ad0f1a2ee408f88c10f7e0a7c3e3815b0cee17ac3dc82a9930a10f43fc8a80853f02643de87b10f6a05ec3bf811f0f7e116406587c302ae1eb45dc8347063e1e3452684db053e2ce424e838718522bcc1d8885f0f710a7e46088d30cee13bc4448a5f05b61524383417b81961f0c04c87b102ae186c3d6415b8f6a02643de8b3b0d4a151c6e583610d21055e3da80990f7a0c741a54135870e2b542cf40cb826a1ecc15487c701321ef4065815702b604ec3da8b3b0d1e17e45498b21163a12ec14f817b07530b5c444429f8c2a15a42b9417b8f6a04d420987b2826b0aa43e380990f7a032c0ab813b0f6a2cec09a87ad023e1efc1fb87b91866175a09ac0990f7a032c15487c70276055c3da868f0bf22a4c22d815b16760b5c491862d0c2a10f41a381350f72241c01885d08197056c15487c701321ef41d485ef01961ee41d08b23136a1eb40f282d709ba090a065c3a904b602643de87b505521f1c09d85f304e2056c14f817b0f662bec26d8d651642199430a84130bb20bcc4a088491732087c16b881d0a56032c35a8b4511e505ee04c87bd05521f1c09d85f3053e1ed41388afb09b6359430c8615136631ac3df817b0bae0f9c3d643a985521f1c09d85f30b0a17c430683a9053e1ee21d4c58505521f1c09d85f30be2183404c87bd1646151400087ac853f02643de87b5053e09c6352827082b70aa43e387b501321ef41f4815b06de1dfc3d8415b85521f1c17480990f7a04ec2dc815b0b0a1df4324875f01d21ec2154c3a9087e196464f8615161618a40c282a907b21c6a21fc3a90f6a228c3d987b1033a1acc3d643a9812202643de83a90f6212dc54e843e896f0bfc26443a98f621ed44dc87ad075202643de80690f7203d43c6804f068e047c460812f13161efc0bc8105093a221446883b109d10ea604c87bd0f6a148c2d887b90bb612dc28b859b0f5a1be41ee8a9308b619cc61983470ea602441d4855e8b3712dc2ed852301321ef43da86670c72166a333c5b10f7230cc29185b10f72284c16d843d055612dc2ed80990f7a1ed428b83dd152619cc22d83470122194448386670f1a013c4c28b4901522a0225bc5b10f72148c33a80990f7a1ed43d9865f0df20f7429986790cf62a4c26d8e8b087a284c22d877f05560c7c18e878d0f5a013c597898505b62edc4ed8a81070e11fc25b847c8df3176c2d887b90a4602643de87b50df21ec43bf80e901fa0c7c3af878d148e1d06027838713b51be629187b501321ef43d687b1063a1dfa333c09901e61ef231cca4704de0c0c7018a3505820a6a2edc5230bb516c629185b08bb7084c3d845b199ba02643de83f70f7e166c1008ad70ba1166e26487b08a4702643de87b5122e0cfc3d987b1033a03d43d6878d05ae2a1c4698629142610ec3dc860d05ae02643de84dd048627b40f289590c1e174226ec21d044e0d1c0488589077d133617f88b4899302643d287bc83bf116c3dd41918d821d6205bc45915f1005617280148133026405b87b303be1f1c32c823f023e0bcc1aa8013126d02de0c880990f6a1ec43e387d5065202dc3e18213033a25ac26487ad023e1e3446087bf0bb61ee4027899f13ee05e444282db016a2b1c5bd83cf004a2c7a05bc659047e245c52d8679068a138c38c87410d762e8c3088b03071a189c05b844483bf02640ef4191823e02643e38a4d09c6196411f89170992228c3d887b50f660bf40c8828105ae0b643d689b70f86218c52b8865126d064608f87bf01321f1c0c88a4d0992228c3d887b50f660bf43ea86290c5a184430c843509961eb44db87c319c61ee463784a30776170451044cb89c6196411f873316fa0bdc08484dd126d132604c87d683231e3404c87c711461ecc3d886590f6a08fc52d8679063e16c427187c319c61ee426485990b2a0e5449a80c910c61d3c25780990f6a1f1c32c87b10faa1194078875f023e2d0c3df860d162a06443d644c98f620c7c259c1e50d5d12062e08067162a046448440a18142280a21fc11f0f7d02663d88481013219bc33a87d508ca0bf421f8d8f19ee1f9c26d8523134a)) (q (ReplayFast.packedGroup 6 0x30c32f835514c602841948123053e33ac41c87df0f920b9465780f706ea0bfc118858b18f2165c035c25106ca170403540c393e6197c1a38a5b10ed028619485ed0142030c33a8a58818702845db85c508fe197c194812311460d540e28b2f128217641e281050a4e093c10881ff0eba03a423081470ac21252050c83901421964061834f018a209421980a50cee35ec31984d71551031645180c4818720e41bb837901860b3406280a1120206d433b80a3054a234c44440c58142031441286af042207fc3ae80e910ee0d4464c40c5815221fc09189410bb2041429380c5041608be4fc8876818b1f2410881ff176e1d742e280e908c21dd425c8494814320e405080c5069e08bc1be83990bea20940b9865f05e6274c6b885d9078a093c0ff8cae849f082c43b823f09a108be41c8b0906be20940e2c8391ae20a7a062c37706f20b8458440a1907202841bc890b053d02861a78839045e10cc0e28a4d06fa136c06280a0845f19646758824841703a418580fd05fe1d720fdc1c517f9070614f80e50ade0ebc04c4199841607ec3ae412186b22c74444411b8c9a2bac18840879106070c25780670de204140908a1503320ec42b583e1086a24e42e0402f894a070c19080670de22c5408d82591062093c11780a3088e0704043802f083a12342b5431186022aba120c7e3085a013c12281f1102620dc123824103520d1a122c04f021204340878245062237d444f442d821e220c22c810510ba10b457c43a581fa0bfc18084db189626b43cc4075886e01d215cc30506061d9a12cc32304b2238415c8c75046d07463f1885d111a0e940e888e11025074604887e310ba17541ea88830f561de443d844d021e1dfc5378a1507620edc396870310da0d6c34b822d061a07421d2c88d0fc6217410e83a511061e3411887868f1b1eac087877f8f2220f21d2c231111a0e943d5878d093e128c43d83510efd1e3604882310f1a08742e3883d020a1e4618c82f310260674414478d88c20d4c1c143a5874a0f9a3c3c81301c212b43cc477f9b52204a3bcc5d1041a204a0a8c8f91bf5020603e8081086618c43cc830502a22b9231ac0a901b50fe624e8634823303cc57384d30232171448385b507f1196e24f805d0cb50a461488ae68eef12a43238c7b0a1e257a3b9c64d0c86015a3b1c47b1965005e00785cd0032005c1c28582893312742e2883e87af0004588427b8b520f5c53f4155841a1264102409d87fe027413d815487c70f6c64183e280eb13c403a838b08191d7e19181bb06f91cfe29086908e4319941978b250d3d1ace13786b30db51c4621587ce8e1b338c41c46fd86860d1a37dc07d01311be60f781e715fa26ac16b8e2b150e261c5a5826b088a2a6c39f8b2715661ada372cb051111112629381050ee90a3e26d85610aae34cc41a846b0b8a0eec6b7419381320a3c199415983260562032c3e107b6019422446db84de14340a9833a8c6b11641048bda892f2b6c24b41718a4205c2110c2210c6914fe26d8b4c86c7141c29f83628d6719140f146a781060a8a34ac8c117111a1e07b80e50ed105c62858ab482bb0ec41dd8d051069040e0ae8102810f0574043408582ba02120acc15d02b102660b880988a33146404c45078a0e02620dac1b5013101f603e80988103020404c416b82d60262075c0eb013103e607c809881ef03dc04c416782ce02620dec1bd013106ee0dd80988a3f147c04c40df81be0262073c0e701310396072809880ff01fc04c40838106026228ec51d01311486290809882a7054c04c416982d202620a7c14f013105460a880988bc3178444246358c6a1a9a037c33d00dd09fe2bb888e84c3098413f466389ea1b6a31cc2010c710f4e32183d28c67196434e460386ba36da2a1c13b1bb5144e33988ac84e719c4139450d86061dca256c0910df50966106825881771de405d44798ab227a2157c66b055d110e2c286b28023141400841df85fa077a08cc5c502310b561078d5883af075c30142af8be6344214bc2af15490046352801085172574116417d82fa23ca139c27313350906120812e84d710142cc405d895a017212ac34301db03b404c41bf864603c407088f90eb903ee05284330e220264276809e800720e4352868d0d22195c145809900060d842be8a3d0cda1434407872104aa03ec14b8cae81f720940b2845b04d620e2001c8c107b2026416b87a90c5a18a441c80fb037e18cc32b86630d2a0b544448003062e10f40b9810d10fe041442c85430f4e129c3bb428b888619ac3368059147a0d54201818f06c20b5c34e861106aa0bcc03781cb03da0a2a221c6a50a261a2c67b84870d1a141426d8b3b10ee057411c83d9101e37444128849043a1a1c4dd887e837f20e443b862d0c5210d430881bf088610ec4748b050e6106fe28c81bf0d4a15bc29385d900b21a3207dc0fb101d0d5e1ab8479065919f6179806f0cfa1f02003c0070b322c1c48740938b0e080c48640638126111c03183e3027a06041dd81208d6b0c7c36346b38a661df2333c0a91105142e28680988217042c04c402d8a160262014c211005200b42cb82e504fa0a62029c6410c96199402944d98a7a210c26c46498a1e25a230fc0e901fa1d922f8c2e506e9151e195832d04ca05142a3446d8a7a11b22f7c80f19c6200a29fc53f118d) (ReplayFast.packedGroup 6 0x1d6a216c30b0c86023a20fc9350b29107620e81ad06f11076094807b0d45106e172875e88230db410e8d56861303d43ec40b7820a043c05b888285671eac28082b319c62172159c5c107820acc0a081eb03e60de46d4851719990ad6082810f016e202a113c2270282234c4c38b0706120ad426b8731034a0aac36943af91a6189c21d82b503e62b445aa8c3913c50ad671d854d06110ace0a089ab0b2a34342bd8379199a0acc15a8cfe874b039407b83fc872f255c00141e189da06a457a81e1025220d429381051c5a1dd21bdc141047220b40ae837b06f31a8c1bc437b8b82333430689670d0d0de633b84b6844f13ac113437781c21d521b6c38d087a276c1e4804b05562a021b4cd670f2d076e1b081da86cb1a2c428868c86bf1a34345850b1b290c8609183270ffe1b1c343430991a638ec2cc859509de15e4392839685c31a2c67b85e7090d0b2e6138cf7090d0afe172829c841308245ee42bb9106128c24e885d083621ea03cc079068d0a7614f837a852f03d4409429391461ff2144c80b064203c40708c9c84fb30843784235868e1ffa113c66315722f1471d8a510cf20e540f5865d1149088e0748768841709f414e41db8afa2c420e0c12908d6041449f41bf868220520ccc49b0f55065605e86868007000c4074193829e064a062c5e90bce1daa05ec3030db502ce1b086a68143054c37d809908660a4c19940598a32363a014c505038611b2001c8390142223401480110d4a000c345818f1c39000e02c80030fbe02f441c80a1111a00a4352831d03720314412833d0cca06fc3d3834f05de00440598a3d0cd617a43468a6309b617b433e85c50e4600743ae40b380b2000c3ef80bd1072028444680290d4a0c740dc80c5104a0cf4332834f05de100c44e887714c6212412f8b1d078a131c495822c80b30284446883900521a940088469087e28f2001c0a1111a20e401486a50166000c3468d8f0d2219ac02c8487067a104420f81c081670284446802905ae02cc3d385110a3221dc460828d16ea23545b7811e816708e4050888d107200a4352831f016605be0e1837306fa0b2c15d80c506c9048628c868c818b19bc6c7858d184d00a601480bd0fbe0284076834701ca03dc65787a710ee072417f86771592031409086d3023e1c5446a8c99069a0f6441285b50035048601480bd11821f7a08fc8d710e903160e481e503fe0b5c1218993158e088c43a40c393ba10f44d983890a9e06b429485e0817b20e41778cae805302f401487df01661e9c0d4835110ee0de45eb81c9171204a4169822302122c7c12140b3816620e2014c8390142223418e81bf040a17fc172860704160c0430586890afa00a205ec0bd10ee030c1a887a68187030c05e887710720284446831f01c206fc3ef82d701e215a4582846b0eba21fc22582ff0616079412180c503b6089c43c40c58242016205ec0bd018620e418f831d0f4e1f7c0d48b9705ae2f5c5b780c5021204a2062c1a90aa2149c42c8895013e1adc3588727018a0a2444986bd10fe0ed430b84d2818b149c452892316be183c298811e818720e427684f109c221dc061831f063a1e9c3ef82d716de06a45eb899f159204a44e7867710b20414084887f16be05bc05b40c389da21dc05ec0e9041607940cc87df05ae03d43d381a917ae090c0f38837025102ce078831f01c2030a050c0b301421e9c07a887709f203c4070875d10720c7c47f86c68167028407687a6814320e4050831d01660d3c1b5836706d2065432c86330d3e18342938297018a298c43b83471ae22094219835f017a33742b740bd8fbe10d422380bd10b2177402783cd0762152c15f82350531065641c80a101660d3c18e87df0cb219dc3198d7b09ae22020b3c857114a042461b40c1821e0752059c3a5016620e4050831d0fbe03042798351172e22e443b88590a4e02a41ec811f89a621fa060c83901660284060836d023e31dc43b411f814219d418440c1907202cc1bb80a1063a1f7c1bd82e10bea31dc43b83d91ae2047c41280fd01d216d43ae863104de18f45c3833307de06542b640b39072028418e87df01820d1c0598876818320e41d2837701420c743ef80c10ace20940a785f502ce0dea060c3a51072028418e87df0cb202a433b83d91182234c26b887f018220941aa8ac9085103062e282fd066631f4060826d057e19143118682874b20e4050831d0fbe0b5c14b88d30cee115a1bbc67514b20dda1bcc0fd01d21d721bbc0a110720dbc33a80c510ee0a5c1a38309861203f4074875d06ee35c44124377890a09bc0568299083e180208fc67509b6140c287811f147a0e943a58824852f031443b82598cb2093e37e867a818b20e4050831d0fbe02ce63b86590166043c06240b391820752024c049122202ca0eac1d5164e04a2062c659047e23040868013045e133c18980c5140508be32c86c11a7a1d645a14211899e0b6c10f8b9e818b0f1426840b5852e1c82050c0b5018a02840ff8901068e08ba050c0a10d5e2092062c0b5018a082c657835110ed031605a8caf00621d741a880e910ed02d60508825018a0d1c43b8caf01ee072464c80b511f21f7a0e2cae5029e028a05ac6590cf2230416b8b03150e264c265882f021e252405a8668818b196463b8877038e03a407e80c38d8e1d72050cd711072)))) (q (q (q (ReplayFast.packedGroup 6 0x189c30883590282056405486771a5e033209ec003005e022402a8ce30612048c2078d6a8113000c01787cf0112015441e842b03320d640ac813d106614441e08189102a19bc07e80e9068e0ac41468769106a07244ff804b008a06e636986bd0d621bfc11689ec83131084115883482b30f0c001413d8006338c017408980aa10ac3cb883d0ae2000c0178c33020210f43138611055605040c7883300aa02a433b8835150211642e283c91a720e2c40a8acb0bb101d637c83c6805f00bc03a8022805f062402a81590fc600bc043c15110f500be0ac885d0fc6062403a8055000600bc0cc813d0b82021c441810f14de09ac183408780aa0c741dd818b08920794044402f88ca0c740e180ed095e019c07881811bae36d4017888318de26ec1c384db010d05660c4807500aa1a940ac802b16ba13ac3e94159831201d4352805503721f4c0b78199027a05643ed84210f9a34cc6c741598d4a04040b78011094617141dd83d308921f3433782cb1b1e309c3918e0d0dce056428c41b9831201d435280550022000c177831d03f606e4219834f059207cc0cc813d02020acc40c8e091092250458e8855043a04242e2858306f20e0400e8af701ee0cf412f43798b8a0c04230830b0f0603940f285cd098e1654686840312690ace352810103720d3c001831d03f610cc17785c107aa0c1c41082b31092087461a4307988e0ec443642b38eca20840648301061603940f28c6f098e1654686854883e70c7435281fb05de070c07080f10e9a1bc43aa418980aa20f43e7882d00ea000c0c4819903e620cc25485110c420ac441a8421011620542e0886f1a521ea418380fd08f208c413a8bd10ee2188c32083be85632ce46168aba83e7062403a81990f9e20b409e85c102ba07cc41a8a6f021e21b4135c5390d3228541ad862905b2109a0f9c5c10006128c58a85c5185231bc2308383070e017c1f0418b800616642ca8987070e15d413f41898e22015203ac52900aa000c054807503e61f8c42e8a591106062c3d580db0cee17141dd8141056611240d4882918da22540c48aa90e0e0d3c66683c51595062e02a80a911062964280818b0493324c41441f38152000c124826b0fa61f6c3c780db0cee0eec0a084490f9a12543ec84f1160a38dc0f581f315523334264426b849201d402a80a905de09ac158861f10e50ac618e8003056207940f581f30616190c047841d06b3186466642b1872e0c7417780030b8a023c33b8595028215d42bd8a310516206432d881e8517212458e828a84d7015403a831d0152000c27880db04d6079442a86af061617043b9882084d7000c0a08e37049201d4054805509e2036c58281eb03e617141bc808e849301540018123049203b418484f103ca07cc3808e370395092602a807501c2048c05482ef01e21d543b283e7072e0794092cc930e0101d60548055000620b43e7883508561e5c06d865b106613c40f081eb03e60dea02ac00300aa204c03a81250f9607bc4d583c6824b015440987ff00ea1a940c788090a22363c3fe83c1024a066411584211015049603a818f1012144435281c3095600242b682b70ff903365658d551882154a03ac43d0006189c30882ab028230cc054880b00ea1e4c33b8a810da61af41e483cd07160e44565893b10ae2f3c2a9854f05621304092863b019a2e0a03ac18f101211640018c330b8a10f4313814101de038c63380750f122aa41ac87fc831f338c001406395be0f1a02ac51700aa008e16b800303de186c37c8a8704921664135802280ab200c28b805500c62022045c0030c2a15dc4ab86290116189a031c7ff16ba204a02ac4650f961ffc40188130a2e000c0318199027a170414181f3031e202c0878a1513fe0edc47d8cd900a9063e35284a3077604043b581a50c1a063c313843507c50a0e09e80030f96200c4c38a570b3216541c385750af609fc40589d314d6043c1ad872b142909fe2e084a307762c5414183e108c2017c1c1413d800618542bb895704fe226431486270b2607ac16c8405088a22bc264873d06ba3762031c7cb0ffe1a94401815700ce12bc0e18009027a1ff464985c100c61d32011c8fb0046364228bc5170a53000c0f784f10c35145e40180a90006145c40487cb1016036c32d448f99ca123c05645178152000c71b81410f96202c06d8b0509e207ac0f985010f260de633b885b06f114063bd803307cd13c60018b05028238dc4c38b0710c62c6c04688e889d70bbc07480fd0ea913864328a0282df1a9418f816e881b13dc21c840c8117164c0f982d901150b8632c8a030d3a149c306886685930b84164866b0c450f562e086a5034a30042518af2834b1dac0628ae307a9032e06581a5105d054618e815089a318ec34b831483970cf40e544cb8cca1e7a207c2ef0e69072e1798355081e072c59b44b7877611261aa85d91282014c224414b8d762294374814b157d072e2f181ca892b11642e283bb093e2b9c005883e891b039407b86c70ed911b618e85b0815703b4055445790ae1b4c4e08ba281c7038c0798766848308e456482410251032e5648e37160a215c35180ca889703c418f86c71ba910fe18e86c71b5100fe3f1831d02a221ec0e4820505ca19dc21f82310b2e094401f85c113fe0db442e443f8aee22644d7827f083910ee078843781c2) (ReplayFast.packedGroup 6 0xf6446080e90e6a16d40ff826f03c6087474380b7058601e40f883910b3101e603c807e816f008c23e8209075a0a8203fc31906360bdc25f407982260c3a039c023028a0d1c0cc8073000e008c25480fd16ba0f6405b894110521ddc074800d8622335c3cc830b04de18c42868a3506760dac26a800c80e7001c11c85dd0332008c03981010d4a2cec5f686450c7a2edc02b40738006001c03f885d11822dd44c5828d048a042435e81f11875001e00387cf000e008c03987e30cb2000c03c87ca8263191c339890280e71a942888c0503b61a42003c00700e6358c191806701ea008c00180e3005e37f42d940738262001c039818b122e06fc11a418b8cea1aa42548023149a136c15e86150e861ffc0bfc0fd08f101ce00181310f2e001c2548023107a144431087ff01fa1a3c23c8d9500e60e1c2c982b10aee20d43a18421102904c60bf8131000e008c48b81430f261ff44a0813d056905fe0118131000e245c52681430f2604f415a87430b6e1062098c023000e05145ae8150800f001c6b1800701de03d40bf8023122e0d0409881898ffa1d0c071417f8046051207cc6a509b901fe35285111b1d001e0038199000605fc41e85110ffe028c07c8d290aee0fe403f417f804605140a8831d0d4a14440adcb290c0d020663d808082b30a344de804b0371051640986a50a2230145998690800f001c32c80230cf6050c3cb813d01f1050e102831d068e1abc47c834117ed04f60018659004615dc30a8c9f04ee2c2a003c0230f26200c098813d093a001c40584210f2504f60988803004604f4003c7fd0e8610640018a4d0cb219ec011816109f6139c094812f051a04240258045000e107c5548b1b126a07342f2413d90061ffc52684db0cb219ec1a0829f027a0adc2b5413d963a008c21a862d165e0b740258a668263200c0018a4d09b619644e681311015021e32c834106aa0bcc04340f98046028c3a180c181fa088a03fc82d106a0ecc603810f00fd028e0c48814810f18ec0bf832d0d3e050c0a286d480ff122c34c8c4680eb125c248406388d20d9433681db0e7e2c4202ac0a304da0cca017c2310b65008e001805500c6000c02a81ef005e01fc09e808700ea1e844d5802280eb000c03a8054804700bc03f813d00460152043c003005e01fc02a825512f101fe02a802f000607bc32c880914b626ac011406388ca0f1c2948055805e1964001806300fe015433d834319c629b202ac07f005e1964127807f00aa0c74031802f0cb2000c451867b0686338c40f80e5197a1aba03fc7cb00c60f0402a802f0cb2021c526867b06860d64077879301160a7c060880b093a116403f81d5020a25442938541089e280a060c02f00c6293404583590cb219ec1a180c081cf0bdc435407f805e196433d834300c6293404380ef0f26022c1ac807f0182202a03fc02f0cb219ec1a1805500c629340ac88a30ffa021c077879301160a7c1ac83c108b217140738c2901f207541c085b5020a08c44a885270a7a150434d8a03106218341a783bf053a02b4126824b0aba2adc13a80a300fe031a045c4df09de050421e86771b31021e031800319c62022031c063010e0964017408780aa021c031808b005e04f43ec878f000600bc52684f509c631bc1ca83590cb219ec19f859b03ad022e017813d0cb20c740ad88530f42022c33d8343067e207c17e835903162b340ea418b853e170425185c507760b841358b0e8117056c017813d0115056e001802f027a19640ad879b0b36293433d84e309ea0cfc6378359072a075a0adc02f0cb2000c0ad8343067e293427184f506b231bc1ca818b03af0754087810d021208bc20f82d903d607ea0c5c02f02b60d0c19f831d053e09841ac86590f2a0bf40c587a305020dd4175883105c6053c0e283330ce2075c1854281869e10cc1e2869f014a19a20c5c31d0966062a135c2eb10620b8c2a08bcb03890986017822d8cb233c2113c2cd1195018e043806308ca200c113808b005e19640ad83430f260ad41ac81d4844f00bc001815b0f26293411383af09be0a0430c86771111018e01786590cf6000c0178659010e018c1a1833f0f26202452684e309ea31bc1ca8359050607540f58281021a07ee581814a810f00bc043825502b7245c017413d8cb219d452d8896810f04f404387ca827b00bc066c659038e03ba043c80900aa00bc32c806303860c8c52684f91006021c25780670de203ac2e08501020a23d450b880a80c7296c4044055805e196402a80630cf60d0c11a40638e1a20ca02ac7cf005e19643ff8063049e01540178659000620cc2cd882d06b231bc1c3808701131e5c0ea8105021e20d4251827f0c96171a043c02f0cb2000c3f2867a80c71ffc0178659038e03b202ac02f0ffe196452d883312020d1a017c003005e01540f789ab00c5015601780550006022406687e319c6021a080c82906aa08ac0ad40cd811200bc1e080550006033400886a502b2040409e85dd19c61f645d285110fba2c4434882610c7a0fe444e83ef077a0b9c311413d8d4a0154017800305de338c0158ba50a221a4444e8486819b04f4044802f000610f40ac814106b203340fd878f015219dc54081b9008a0f320fdc57b03d61652066c02f00aa0c740fd80cd081d07ee001802f00aa0c7467186d1019b000c21e862d059a)) (q (ReplayFast.packedGroup 6 0x196400180850cf629341a084fb09ce207c5a580f903860c7c46080e7096604c2073c03501ce0d3c1ae837515522e52073c00314060f142148183062e18dc07340f9803e001c03c802b0d4a21ec32c80030cf602145a58a4d02c2139c27d87a10006267c09881f102be04244f6823d024d021600f80071012007c003808510f6196403c80230fb20c7433d83410bfe207a042c079000e007c3528334803f31dc001801f15fa021455c8a491b0e065a042c4f709ca04bc1e080f90332000c042801e828b2dd4460828d10ad04be0018079004602ec09789a48177217405d86a5002214542348868825f000c03c802309b6338c05dc85d002234dc406401f98ee03e403c8023003e000c0a289a5017604bc352801102b611a428a89bb0b722c442e684a3063a0f4c303412f803e008c3f1820500f20c7400180f9033205144d280bb025e11c205dc85d0fa61a940088d370175051603c8023003e136c0a2815b8d4a00444068b290b42076a0a2c0f90332000c0a280790046007c3f1831d040a31bc097c39500461f8c17283c1051a04bc0bf83750b82321c1288433043a212441440bb840a0b9418e846f01760df20a2c4db00f2008c00f818f10ba1f4c352831d02b5007e63b8003003e0514238839314922ae457e819780062d2c0af41458bde0f0427b84e501f20664001801f010b2dd457e8b4b010a2aa43138629088a0b4c0d5401f8006007c07c819908e20e5401180790bde204c35289bb07820a3440584a3028a141428a8b3316d61a2a0a2c6a500462034599812f0825007e2f780f90332204c001807918de0e5435283c101f2008c146817f025e007c1a78145060e17043e5412f833e2c2409782a505f5051627b84e500f20d3c1e287310e9e2cd42ec8d5509d21ff207ccc7700f2008c0a280f901e20c7c0018ce3034206e422584af063e03c40e186a506e61b1c00881a7036e0df4070846907e20e0c54a85f5176e065c2e385d68373008c0a28079063e070c26d844b034f1a944068b2906fa0a5418541a18d8e0dda07cc14500f231dc011844b063e03c40e186c701f210da0a2cc770006068403c8023034e14b440983d91182063c40181b9089a36cc55c81c10e1205142bd81e905ea087c58381d30996099a0a2c3d9028a057a0e0c44d00061ca435b83b70af60bd410f84d1183d06e635280231016385c01484491666309c3fe41a78006068403c81c30046136c40986a50d222ccc1ec8ce3169600a4401880b095e15b457e852715d9068663b8079004601fe0e187cb102623ac07c407980f201fc0aec7110ffd01fe3ff8079000e20cc0118c77107a148c001815d15fa01fc5e28ab9072629240af407f89ee13940018c77107a057446083d902be0bdc03f85790cc22e7203fc4f709ca008c03f87390d021c3c13281a1102a0bf463f81ff04de18c42c58a0103c50686332873b0f39057e45286b1078a2c0c16d886482bb072463f41458a6a2bb203fc02309b61394694868f0e72205432b870f06aa0bcc424821f0a8e09940af832e80f3001c41987970046000c03c883d0a4601fc3e7828d028a15842b1855b034220543378d291b2a118c6718c6f02fe182c41683870b82057402f83de8343001c4198003051a199458e84c708420d5442485d914c614ec3a8874f0dfe35b44314145800e20cc0018023051a148c0a284db147e155c4dd8a4912b611c46c385df106a2c6c1c68731034e1c9c0e083b5139617120a2c0071066000c146814519c620b20a2c00700461f3c41980030a46051440a866f1a523654637838702fe17043a1815d07c20f6c02f855d08c61da20bfc023000615dc30a88990e350516332842106aa25042ec883514c6086a03fc0071066000c03c8023107a148c57e807f09b611ac2388d871d020f04110828e80ff1e5c0038833000601e45ba8afd107a008c03f8d291b2a2d2c63784bb072602145548627118210944de408583422a6455983c5114901fe3cb883300062dd457e8b59102901e6003807398ee20ca003c0730ffe01cc0118007047203f407a80e90ed20c9c363407380f203bc039407980e603d40a280b700f22d740a280730956001c66e83c108ca03cc0bf8a4d09f6139c09881e501c6008c042807e8263000c4608599160e165439889e30c6e010436988651d361382042c3f307ea04c4286407f804609bc03f82a1010a0a6a0a2c023028a01ca03cc0730046051466e8079004601cc0a284ab016e03c435a8478816f35c43fe4079804601cc0a28cdd004601cc255807901c609bc05b864708b6143205bc00308fa130c05b414581ea05120bfc02303be03f40bf847d03fe09bc1cd807f090a0a84042c2c1010901fe011842300fe180200dc341003501fe338850c80f3008c07e847903fe077c13780b680e701cc32c800700f212a403f834703721e4a0e6cbb9000506e600383d91182062e15a81d480ff000c0118917149a0d0426d84fb09ce2d2c03f87930f2a03f423c83d903be0bf413781ff10de11f457981e3070e1e8c10e85991746164c0f88637114a044c18c407f80062d2c48b8a4d02c21a5201ac2db006901e60398079068e1e4c003800311822d2c401804f0cb207544ff810508a6202c501849d08b2120a03cc0730006001c2328023122e29341a084db02c22d2c34a87950f361e4c0ef82fd01fa) (ReplayFast.packedGroup 6 0x102a031c02101de018a030c023000e000c030807901de02a43d185c50d86102a03cc02100c7018c404406b800e10f400183cd13b60ee41c5895480c700840554061804202ac3c9806100460084003828714b2106a030c06300c21eaa031c02100c203bc43d40618006001c32c867b1182135c5a588d3104e01e459083550851014652c8334807f1b7c08b86b680430084001800700d6008c01f883d0ae202a402889a9105a036c0f04051969a39e41af403f8042001c01f84ed0352027c4ad889512c2001c5828aa90d3a01440118b1b06b60b74581403f804600fc0308063063a0bbc30380f701ca2cdc424864d0c860e04306861515c1018e00180071642014401080a919261f6c1b684b70fa5018600180071642014401087cb01522cdc424880b0c1a1854208403f80a2008c01f80590f9a0bbc5b4405980c6368a01fc023007e01440108003000e1f2c3fe80a90cee19bc40580bd1c6e01640f2820713561d9c15c80db1006035406880cf01a62b943ba834f014a149c6aa40598006001c01180510f9638dc1728021160a02cc36b8ab70a16054c22f897d00f6149c383403f800e000c5828051004201ac0118a590fc619dc409846f007e0d3c6d4807b078a38dc276895b16350146001800700422bf433b88c107ca087c02882f7019501460038827113d0086035802300a200843d587970f1e1e4c10288ab08590086028815d00a2001c01084ed013e008c5828059163a2c8416e888880b3008c028815700b204f40788c4b13890166003800313520082028c007000600842768b0515fa027c55c80a902621ab44608654804304bc01083690f9d008609780070152016400180210cca0d54531805101ce1b0a028c0ed031e04f2010c12f00421e3c3c9831d0d550086011812f01da1f2c17281bb0ffa17dc219806100fa031c21a8003000e0d3c1e280fb1c6e2c1439886c5027a0e341e789a70042014209ec0070152000c06d87cb10161404401412f825e001c58e866500d6008c05482f310922cdc2ec83551282087c308852b02fa1e741968265069a1c14389412f80b2001c011812f0ae22054337835e825f016400180070046041457e8e37160a04bc054815f0263045c0f488630db9045e10f82f5022d04be06480eb025e205c35a87fc825f19bc05e80ed0ecd041600380030f2602a45dc808f01cf17143d1405980d620f402c87aa80d727e40034033832617d2017c4a307761714614864b0c9e191c230827f0066279200fc8a50296180c55f400d869e10cc501844716a5001e017801f000e0034035402f803e001c0068023011200ba05dc03510c9022640480839cda0cd4404883303fe09bc05e8a390d5e020c1b78298805f00bc00f8007001a20cc14f808910f602d666e8146811320cc14f8519028d00be003800d003e00bc035c0ed101100be00680070fb200bc4048023000e00344198063863a17fa017c007001a2024003800d0fb2018c43d883300460b9400f829f063a081407280f706ea04f42da876d04620bfc0178c7900d5018e00f8007001a20cc01186a50a3216f2006c01f00c600340ee4063801a018c3cb8239003e008c190400d801a19640018063047e007c14f80070cf629345a584db09c601e42b2801f00c6000c0068659047e19ec5a58a4d09c601e40e68afd0112057c4a08113101612dc2f74089803e03b203cc0230e3e008c001870b02ea1aea006c00d003e0a7c01180590d4a1464406836116da0c7c0d340598046112c409400d803e0a7c031823900460034409832500f21a941cc400d8332007c14f8079001a1a9402c400d8046000c0068ce30175003600f806311820f64006807e8103020c040407f929e0752006c02300060414086810f0576220c2e3864708c203dc00640798006018c0cc8afd003e001c011814d09b6146455c8829128221241aa82f3165e2cdc10f80b480c701e43ff80790f9601fc0018063149a13d427186590cf6007c14f807900461e4c0738ce306460d144018aab0de101fe0318a4d09ea138c32c867b003e008c07380f90689018e00f802300fe1f8c352806280ff008c03c807f00f206640448023003e204c28c829f102620340508b328113000c03c801f00461ff43328b1d10261a9415f834f14c60f1434f8089178a0e4c1ca81278cca212457b81cf0109022600f8003097a13fc1c98c6e810b176407c84c50f3901e603c801f00461f3c0768003010a1964386867b0cc620b452684e318de039c1c38345163a04f40444085803e008c0768797000620f4093881506aa212459b8e0915d2021410e860d106a172c4d2882c824f19bc0ca40858006007c1aa88490bb22cdc7048b2f15d22c741e2821d097a183441a853b09fe172c3a883931af2101c41686ff1d120f3a03cc01f01da01e432c867b0046007c52684e309ea039c1a28085115603e62108b2f1282176459b81090291021632c867b0046138c27a80e7068a0ca404240e78006008c38b87190dee1aec2bc8b07174618442f2802503e90216001802319c602143c787950f360b94102813d1092170451340858006008c6718c6f027a0e5423380850f9a206417282050b82039407b82510462205a042c0030cb22c744258af680f3008c00f80790a32056a03cc01f004610fc3f1401f803e001c404801f000e01e401586a510f6))) (q (q (ReplayFast.packedGroup 6 0xa05fc99d000502de2998002816717cc00140b18b52000a055c59d0005029e0fe8002814b083c001409b842e000a049c2030005022e1ee800280f717e400140798b4a000a03bc5ab000501b62d6800280d3161c00140618b0a000a01ec20d000500961ce800280430e84001401d8baa000a00dc01d00360a5c3d5401b8042006c00e80f50f2d008600d801d04b203d400182130ba202443cd80210f1e23041a38d710f2a009439a863d0b8a143431887a3097601a2012c00305fa077c32887351c0619cc1424021800603a404885c312ca0c7463a8780803700743c987ff019a00940778021003603cc15c80b68043000c10080e28037000c01e802101de200c3e5806d10162304255809100c212ec22d850301c611f400d87fd1c0618c4034ca4d006a0d3c27d8c550851018600180910f5e16ac1a48905016e000c048877d0c7209cc701855901361942012c003012202a44058459094203cc0128a450ffa0ae454e86731c060a140714025800602442a285890349008600185a305ca0c8c2e7823101c5007600e883d10260094001812300c20084034885d0fc60d1c035cbf903da25fa010c7e30152220c2e280490042000a030c0030122170c4b2820d063a16a42e880bf074e114411884750ec628da024c00305ae024442e8629009e26143068525048d009640981510fc6000c40982130ba2217402780e90246230403c89a302020ca44ff8024803b00743ff82590006048c10985d1009208e419386e1068e028c0df89f08093000c10985d1068e012405180fd01d21f3c3a18768809306a427989b3105900862c480930dd90076010801d068e01ac48580e911822dd414686bd0e52010c012834106aa06341988428804b000c034828d16ea084c07e8749189601840124043821e262c09583b70086012422a8488804b000c1468b750122208442a8765150209bc02781c903c626f41e5821d004a2d6a030c003024611fc24e8499150219241c080610a061d8c1424061967201841c3885f103101ae00181a909e626cc480821301d2174407e875503921a52031c40709fa12f434f805d86ba10945bf86131109007600e806300d6200c02789ff1016017409c806d8006127422c822b0b8a017432487fd0a062adc56e8443057101ae485803c80c713cc45c8b970a4e02a4036401d803a0d2c32c88c10316200c027805d13fe202a02ec49d08b208ac21787fd0572018200ec8c1015219dc405801d0552200a010c0210a6e0174485806301d201ac3ed810f149a16dc48b406b800601a4048849d08b208ac2e286490f9a03f417e875b153a244c6f540638286245a02ec00301221f2c52685c312ca136c48b8d710ffa16dc15c810f00c2202a028c0030dc231d44f98bf680431964010805111460d1c001834b00ba02443e587fd0b86259415c8061077a202c087886d06b60752030c003012212746f78a9c80bb000c03484a900ed014614f834b00a20d1c00187cb10160ce421087af01421ff2028c03d04560d1c20c87cb0e861ff201ec003143e151403487ae804302a40108a4d068e202c00e808b1005008601083471016171400187cb10060ce43a9843d0269008600185450ba200741ee85330041008e53687ca80431f6c0aa880a803b000c573802d07ed001e2c780038006007401088330046202418f80f10d8e29e2001c01d1ac600740288003039a03d400380a91016116425085c5007a29143fe878901c500f60038119096e1ff2001c023003a001c001815701ea1f2c05482e50512128402e80db14ea058c1e0821d069e00f412b81370bed0176250845900460174522818880a3007400380510a6e0a5a00ec0070006014401080610f4220240d48677112a31b400e87d917ae230403e86110c4e209c21e8456803b001c02880210f4206a40018833112a008c18e86070bfe0bc4180881f0252182c33283550bb2042400e83c51099018601180610ffe018c11c83270d8e0302031c00700c21e5c33b806302fe001c05488350f2e014401185eb105a2e5c2b8853e80c3018c0308105000e0184112800700a206a463680a5009e068c21e807b00d50296003800300a206a46368bd7004219dc4608895104e115a03ec8571736059a03dc6110c4d01863ab800700f619dc0bf8007015201440d48c6d112a01f421e806080fb01f43e985eb0fb501f618e88f909d6196c30f407b800e19dc03d8c33000618d4003407b800e02a440587cb00a206a4636865b100610f444a80618c4e2aa4308806080c7001c00180510042018c43d87ab107a204c0d4815104821f8a023c0470795018e003853700a3014401082351065018647d806a80a301ec0288021000e02a44398061000619dc11288c100c6207c2ec8355096e14ac1e2859110a50146030807b000e01f459080510cea008c58e88270da61c541a68007164219942ec835505e62504295810906ad01f603e802300a219bc05e8089868e106203dc02100f61f64404802100460c74246407b80a20184011807b068e001c0118b21163a1c6c308861501521764293852b00da2224058806a80f701ec03ec3470ff901ee3378059017a1062036c80b09a6200a028c05100da01e61a3881280db19640308007149a234c26b806d00f6029a028c02100a2001a031c02100460222030c0610046008403187a11926) (ReplayFast.packedGroup 6 0xb5c37240c982761a3c04880c9042d02ce054801b01ae1e843ec88c10cee033c03d80b3040e1edc16b84bb1111033e00d87d902761a3c01884db035101f60d5831d019a0bbc01e830102020dfc0be404d812e011402681a500fa0934103407d809a06942e280910356015c2e280450122038c09a87fd08be05f4289819b014a1d9a026c04500fa025c09180cf0392076402640c9882a1d8a026c8030f9610f454388c10b8a02a404881f109b61ab40268387071e01dc0a582150ece0324230837103b501f604b80450036033c0e485c5006212e409d8793100603cc0a187cb04822c1433b83b111820e3c1c4868f144a01f429085df156d033e0d581a103460244067837f012e02442e2846100ae076e0f083050ff9072600d88088353214c4d189b3035a1782022c045107a006c74a4049820a10ea022c0450036035c4fc8666808b06a42e280490392076c3d5844b034a217421e862d05ae01120edc01b10f617140c98677034a2c1442e843d0556189c316861103b601163f1803d0089076e4ee89910812030a024c1a9039201243d5844b03b221740d38adf0fc5069e01e81a683b3140401840498b8a07640ed8211009200f43f141db831e046c066803083b302440e6820503fa217403b87410fc5072632c8a5b0036225c0d441bd8996035439941b5803606ac10782e5064607fc0da82511b560fd410540f58036083c17280f503fd04e60d58095140a04e20dac015003606ac172832303fe02541d541a980362024050c9f9102501560a980a1037a06d42198054834b02440c781a482b30a4c40941438f26200c4c287ca81eb36ac15140f38f26200c4d187ca80631714048818f07760b1c0cb401b806203d400d87fe80eb01ec0598ab48037006c09d8b3b006201d407a809680eb00c4250823b00ea00c4250845901ea032e52287fc80eb006c09d8b3b00ea00c423281db012d01d601880910b8a116406580f300e904ae2b8820080eb00c404884a10b8a221c03a4109811602dc42040cb88b6144c0cd80f307f502e61228216808b06ac04881e28063006c01880b90196097400d80310172032c0a181090936011419386af0145032e09d8b3a808b050c1de8091047206ac0be80cb048e20b441a810f10da0d1c111835b025607240228158828714440ef81d3095206dc05984008213144409d8b3900e2039c0a140b982762cec3ff407188b6127426c40318036092c038803101721e5c08e85c5011d02e605c81a90136024c0f2813b015204240ec8bf90fb507660f2813b01221714391818b97f20552084c0910eaa21541808a9c8063006c1258071035202a409d809100622a74405403183b200c410c40b98bd602e404980a90c3d02e62f5809680e3092c00d81a9031601c43cb80a90f461714047824c80e3092c00d81a9049e062c09d8091015201c456f87db0b8a1164391821b01fa1d6a038c0910fa6215446a85c508b234e440c835512822d646bd83c50212079c05c807112b1093e125818b003606a4126c80315be1f2a125c01b049602a4053803d012206ac065813b0ece202c2e28a9d060a015c3fe424b803605f40d5809100f2062c09a817d0356024403c80b302861424065813b048e15c4346424785de03a41bf4135900602a421e880b0b8a04d20d4c20703be04ec12381a9040a07943c9820703be080c3e58803015219dc5ad8ac7054e0b6c3f041a9840e077c09d81a9048f144424d82711a52028a0d4c091040e01dc101820703be0e1c05481f109b6147c0d486ad0f1e1e6c21e88c1013e2e320d4c4db08ee11cc28f81a9073e17145064245840e04ec23d868e84831f2c3c989dd100508f6416843d026908ee148813c8423217404880a9087a220c2e280490fc606ac0f1c1a7026a02c204cc1530131066e33981e2800f001c10840038336000a11ac27b0005046e08d800283a3001c0e8417782ee000a08fc007023d08ae1578002826b04d4001419d833a000a112c0070ec108862cf80028437133400142178476000a10ac2150005084e37a8002841f168c001420d9646000a00ac0150005036600380d88223044400142098e5e000a103c2e900050816109800284071b8c001420187d2000a0ffc5a7000507f619c800283f71a8400141f98dd6000a0fac6cf000507c6240800283df12b400141eb8f5e000a0f4c9830005078e4928002827f04fc00141e1967e000a0efc5450005077648c800283b72a34001413b8276000a0ebc4b10005074e50f8002839f0f44001416d82da000a0e6c2ed000507061348002837f0d4c0014095812a000a0dcc1f9000506de33f80028357170c00141a79242000a048c0910005068e37980028343174c001419f9116000a0cbc653000506563b780028327001c1a8418f8b12000a0c5c5d1000506263768002830722f4001417f8b92000a0bec78b000505d616a800282cf1bbc00141619486000a0afc6cb000505762a1800282b72ec400141559a4a000a0a8c9b50005052e364800282931a4c0014143920a000a09ec3f7000504e62188002826f332c001413199aa000a097c609000504a61d180028233333c0014117998a000a082cc750005040665d800281f717f400140ef97e6000a073cafb0005038e578800281b7001c39b40d5800e1d12068c0070b01033e5058002819b26dc00140cb92ca)) (q (ReplayFast.packedGroup 6 0x27fc540803f17020f2c202814509ce2932006c2050036075c0f781970c16022c51c80d2800b02ec0178017000a00340498686801b005c01780bb000a03b41314005853e0174006818f00aa001400981e50126026c07280ed0eaa2fe43c04013949a136c00d808505ae2c0c5b78a4d09c6228c32c823f12d60fb40688b9d00261e6c06a89591a35004e16b8b6f11aa007a002c29f003603b405a80ed040a0ca417e80f701ca004c002879a8027004c460807f021a043c04a822f0eaa133c10e86b280ab196411f87d300aa03b43c7808d11ca043c71c89fe80ab19640768da30f1e1f3407c8b1d0c3a0e3c093400d80ba015403182d7149a136c5438629086a183400681e50126026c121821d0a9603941c0400d853e006c04880790162105c2bf800d010b03b40a3400d812201e414f801b05fa1abc53886e71c1a00340ad406380c603940aa406380aa006c14f809100f202c420b857f114629343e684db05fa1abc53886e71c1a056c223800d801a0d9c0b481ef046a031a02ac29f00360244102816700f202c420b838701da018c52684db028e0154064815a80c719646d18b110f1e1f3425d8a4d09ea03e202ac05511ca24ba02ec65900361f640eb87a11182017416b8a4d150e2c0c031405d803620cc0eb87a100ba063c429804f066a196410280bd070e02ac6d583cf05460a8421c836f04b60c2c04280bf81ee312a05ec205003620cc0eb829f012202f403b405d803623040eb87a1017e0b5c5268a871606101c27e84bd00ba280a05fc01b1066075c14f8091040a01e405ec0bd016902ee01780bb007a02440d580b1008a20f205dc02f0176006c01e8091035602c463b8045106502ee017803d012206ac0588017008a00f40d5801b0122056c00d8833035610ac3cb8687017e2c5441a405b98be0362025c04b16e500be0178813003631dc404403f8cb20fac30883c5006a2d0c1ae8190805f016c017801b002e202440988030f96196406b8123017608fc16b8a4d006a2c0c5b784e316360fb4399873101a21ca42708b9d0a7200fc1dc804681ab004c45240bb8036202432c823f000a0d544a08849078a2c0406e821f0996034400983ec800b001407a83450e321c5407580d501be1ae408980bb062d03d632c823f18720be439883ed0e72035407586bf01a22e72075c2f5043e3a1c432831481ab0e3c47240058cb2245c1a287170e261ca43a383b9008e00fc0028b9d01aa0fac07a40df85ea0bdc35c4047871e011a06bc02f10261f2c02d88030036202432c80170f26013c06b88a3047e2a0c16b8a4d11aa2c0c271801e81af1f2c3c9801b1012013c4ff809591b2013c4fb8917068a1c5c38a87290772217c5c0838f088221f435b405b8ffe016c00b829f031e00bc00d80911012204c3e58095095e0b5c52684db0c5218b430684350ed627542b5880b0762149c60f4095803620240c7802f002e1e4c05f80311015016e017809500b500ce1608433006502f604580b700aa1eda04ac1230036202440987cb0cb202543fe8355109212dc10f89410bb20f14405823f022a037429a81bc812b19643e5801b10120f0419480bd101608fc48b83450e2e1c6438e8729076e307c29a85390e7222a4581405b802e00bc0c7801b10121e4c06b80bf017a202a017c7ff005e025407588130ffa228c19181ab003606d4172820f03d6016c09880df027103ae04a81ab01af02443c987fd06aa0c1c02b85c51015025600b802f0232035c0d5801b1012204c4018a4d09c613d43c28095077a037c0758767014e08c40988194812b006c4048659064606ac23f84a50b8a04040b9835d10621a7c31980950a4e183451785db0ecd046600b802f01ae0a7c0d5801b1012204c4018793149a136c046847f14de0c1c25a85270d3215ac21a8626811b1e1452684e30cb208fc080808d021a0752080caa9045e0d6c31940f58c222d0a06bc0d701e900be3ff8017005e1ff40d5810102b20052080c01b10121e4c05f80f3896e202a017c02f002e072440981a5101606ac14f8a4d09b602fc3c98323095e019c13e86f101d60604006893d029e0ae40fb8767109e2e1c40d40bf821e29bc1838539025900be1e081c90472074400b829f005e05d415c8323095e019c28086f1030207dc3b380a7017d00be32c8091034204641c3802f1259035e0f580558a0e0152067c5c508be0782064c1a5039902f6048818f03121dac0bf80bd04662e1a062cd3f034501b60c7809100f202c41c384170afe23940628882809b228c366881e808b0c740668105060204041bf4025804a01b200bc017008a0134064813b0ae20804345868d0f9e01d426d85fb118212ec3568888819302440d5803d034e02c405488350b8a069411e40b38d1a07740b84017808a013403e80c301660c7c070804905ae03c408280a90eca04141fe83f107f617140c18a290eaa205c4fd88490c1a087400b40b3808a02cc0264031834a00c2061c20704120322059c07d015202cc067811d0abe19dc4608b0501860ea40f840c38326136c2858521157224bc2ef80c3149621542aa8209035a0b5c46a889f0361033e03e80b30b8a023c33b80d7040e06940a080cf087a189c15586110d8223dc45f40d7827602442e2872300fa00c406480d702761a3c26d8471070e01dc0f2818a81af19dc067c7d31182) (q (ReplayFast.packedGroup 6 0x2c0078017000a185415683c1012e202423f84a709da058c04f86ad06b61af439483b51c0215ca00bc045000a0c8c033801d037624f411382de801f002c0dc80448017004c09d800b00661a9401f801700221a2c0ee81e9001e182a00dcb510c4d005e5ae80128017002c00d80050026005c047864307b203343c74017802e064c026401b8016004c0238003000a185400d855f00430b5c00286150365006e010813d01fa00b4074815101260ff2001c0b901d203f40014017800a004c1a380310036005c012850b0a420f640208b110f9a123c1d24025800a185409d868d0d1e039c03d81111622010401487cc802f004c0f8802f09b6268410b400b802e002a00dc00507b21f62005c0050c2a004c3c98809008a064c59b87fd0036002c0ae80e309b6148455b89a10251006e00e8013029207c4012863f0a16006a00bc017008900b6002851b0a120f5a00bc013012e083400e8021027a127c284851b0b9a0192009c013009e00140098017033a092200bc013102500560028a6316162a6459681071669004e009802d000a196418f801507b2012200ac017038e0052016c013002e242c00a8044802700b4009801700a731dc026c0050c2a000402087d9033a207a016ca4d0026005c27c8808802700141ec8013005a011c00b80fd01d21d6c4858220805b00d400981d3002e013426d850f005901360fa864b08ba03fc0df87ca805b2adc3e5813711fe02da009c04d005a004c4094047827e011c31f86450c9a281a026c02d0f56204c026804f806a1f8a026c017003a046c0b0819310f5011e01e81ce808b00141ec87ca805b196400b84f30cf100660028615193e055c4cc40178032005c01a80310fc600b41a383c100621f64013c027000900b60168da30f9a01066498004802f204c00b803587b2001200bc00500321f2c00b880900460f04013c659193e1854465823f0c4e0d6c1ae82d9035d008e13c80048033006407680190142061a00cc019004600144fc87ab006a009c00e811b019900d6002802d07b21f8a018c01d007a0114066864d016100be072806901ee0e12016c01d008a0c7407d4027815e1f8a005c00b004e029c05283fa804f00140a9800b07fe0074013809d07f620c402f8253046e1814677402782a619cc1ff801d00d209d418181c505d62a44302833a8047204c4fc8019803221ec0138023005a207c19f804c805b0014011881f176e1f64236801d008a03ea011c7a110f6067401180830cee0b5c47e800480530bf41ff867302a618ac4fe402780322022012c20f003a022c0124019868e005c0448097027a1474016816b0032339400286850f95006e322864d00c2378200bc13f0111003609d80b2800b005c0028029008e00bc00d883302761f3c4608031105a009c40a8941160200d40208075001a1464347404185ae0d5425d8e470c5900d609d8091042e05ec3b181f0804f006c0238833006220b43e786750122010401a80751a52145428c802712fe066407883ab00ee024c63f403585ae0bf4460801b106612ec28280cf1a5220d4088862d006a184421c8aa90cd20d740bc87c4808304ec00d8091040e081410b81f902f605b40e085051a2500c600d88330f9e23040c78209036e07bc01882d716de20d4226804f102a0d544a084cb078a044c580822501b61b4c0f68040809f006c419844d0122013c55a8075018a039a027c00b07f6024c45980b0805f005c0028029008e06ac048842b093600bc40a80570842171441a402f834e01d401e81ab0406006c048800b02b607bc305802e808f006c352807d018600ac00886a5007e077458882d7006605bc24d88c1051a2dd45b788d5023d00fe09d807b0db100a601487fe805f02440df81b7035604ec28c80e70d1e2ad40058153120e0fec19b80a704ea1f441b18641103500a600b8005005e006c014803f0066202402187fd0f96200c006c027001900fe33a803f0332070c017818f036e12bc01986a500861ff417983550cca0cf44248b370bb20cac10e860d0a4e096c2a5856d045614142e6403f806600bc02387cb00d6200a014c017000a00cc352802f003604ec04881ab033e013c0e18009064601540af80330ffa0cf401f83550d4a04ec0718029077a014c0b24055803602440df84af00ce0604081404f802e0014017849b009e00cc11c828d0086200c3fe878506aa0cf412f828a809f126c023c0430ffa108407940438d4a309c6c7803f8a0a038a019c6a502760482017c7ff003f1a941004007840a098a002c02f002e02ec002883d000e004e18f81051bad00361aa81cb00de0e2420640078fc6006c43d8199000e23045ba828d0d821cb43ac804311060ee459a803110ba013c4c58b81008e1a8c21c8b7b0c4a263a003c01b10f606643f1800705ae230446a8b6f001a07940f386a300fd003600d82d710f62dbc46a88c100da217402789f70d7e1cb44cf8ba113fe0b3c08f4007853e006c43d8199040a003442e804f13ee004c26d850702162a24084800702da2d640e0882880270534040803301320424151400d840a02440c780c900b602c2002c005001a006c039400d802e00bc05d8005121631dc00d87d903ae1e84006881f06aa0d04210818d1092021c1e2833107da087c068400d803623040eb87a1066a0814357836b001a214c0278b75051a) (ReplayFast.packedGroup 5 0x3500120014000842b0005001600087ce80070004002800f0002001400686150006002c4198797000e006c004803d051a00444168a1d0096007c317889912750046002861500360f0400e81171132004449d82d90c51004600286150b76298c00a830d116100360008797001620cc0c980068017000400280070006242c41e87970012011c41680130a2204ec051852f00ea030422d819b00e200da001c001000600d43e740038002001c0048003106631dc41e813b040e1a3c0058200800700140008003107a327c1a78041102a03040978631015a37aa005c57109b628fc23883870425001e00080050012001c3cb83471066002c41e813b001a15c428c868f008201d440a8153192e0d3c4a78a62801700144fc8023143a009a003c0010ffe001c00280010c2a002c41e86330cb21a6c0c282390451003e1ec87ce80170004095817680131ffc000c0050c2a0004005800500120c7c024803d02460492005c005001e00241ec800b0082005c09d86a5007e004434581dd16220674077400b800a0f6405480130015005e00283d900121f8c0ce80411051002e0028009001600ec3e98855019a13ac25c83d2801f00141ec800f002e070c00c400f801e005c00286590012002c01287d318ee00e401087d914c60814074834f06aa059c0fd87cd162203f433986310eb5009632c81c7000a002418e819d0d8e00941aa8c9e804b00245fb8052801f00240768017001e0a7c00480251146008405f80cc8043001430a878f0042008a012c005004a327c004834f06aa1f3418e85f0804b0164004400f8016003c3e94017806a196433a800908da005c27988ff0cb2002433a846d002e29640128a5b005500960288008802f0024082834714b639b2007c00900160c7447c80e51779002600283d9000a003c0058017004a1854016800900521f4a004c0050c2a002c01786a5001200a40028c93103100be002861510ba00a61d98c1300523092016c00f004a1f2c0e18323045a0012014c3130b7d009600b80050c2a002c40187930043043c609401f800a185434d8a63166a0d6c0c84017801e007c00b80231025007e002800f0042202c3e5801f1026196401281c30b5e0d3c2fb4025800a003c00f88130cb2002c01d8a63161631dc1a785271012127422c82c5092632fc31e88cd066e032a010c03310260084011c0050cb2232c5318b0b149a0b4416c8185097a1b046dc40218066008c409401398660012007c005001630cc401400b80260f04005800f003e00840f9816e8043004c0078017808601043fe400f8016003c07080f1063e04140998123004201040aa8700801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482209 : (runProg 6 (evenMask 217) (s2482209,get4 s2482209 0) p2482209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h3 h26 h27 h28 h32 h33 h44 h52 h54 h56 h58 h60 h63 h64 h74 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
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
  have good : Claims4 f s2482209 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4021 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,(R u101 (R Z1904 u69 69) 101),(R Z2800 u120 120)⟩,⟨⟨Z290,Z4142,Z290,Z290⟩,Z1087,Z2185,Z3186⟩,⟨(R u74 Z488 74),(R u121 Z1271 121),Z2354,Z3505⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R Z2511 u33 33),Z3922⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4057,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,Z1957,(R (R Z2853 u120 120) u127 127)⟩,⟨(R u71 Z332 71),(R Z1127 u94 94),Z2253,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z545 u91 91),Z1434,Z2375,Z3632⟩,⟨Z759,Z1752,Z2586,Z3951⟩⟩,⟨⟨⟨Z153,Z4083,Z153,Z153⟩,Z982,(R u56 Z2030 56),(R u121 Z2937 121)⟩,⟨(R u71 Z367 71),(R u71 Z1169 71),(R u37 Z2285 37),Z3328⟩,⟨Z602,Z1510,Z2415,Z3692⟩,⟨Z801,Z1818,Z2625,Z3973⟩⟩,⟨⟨⟨Z184,Z4115,Z184,Z184⟩,Z1032,(R u121 Z2106 121),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u74 Z469 74),Z1210,Z2333,Z3427⟩,⟨Z668,Z1582,Z2473,Z3774⟩,⟨(R u65 Z856 65),Z1868,(R u37 Z2712 37),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4025 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,Z903,(R u37 Z1910 37),Z2804⟩,⟨⟨(R u7 Z304 7),Z4151,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1101 u54 54) u150 150),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨(R u27 Z496 27),(R u74 Z1328 74),Z2361,Z3521⟩,⟨(R u71 Z733 71),Z1723,(R u121 Z2525 121),Z3930⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4063,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u27 Z932 27),(R u37 (R u7 Z1973 7) 37),(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R u7 Z336 7),(R u7 Z1137 7),Z2260,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1447,Z2383,Z3645⟩,⟨Z771,Z1758,(R Z2591 u122 122),Z3955⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R Z2061 u120 120),(R u121 Z2941 121)⟩,⟨Z387,(R u71 Z1175 71),(R u101 Z2304 101),Z3359⟩,⟨(R Z621 u5 5),(R (R Z1523 u26 26) u32 32),Z2437,Z3703⟩,⟨Z811,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2644,Z3980⟩⟩,⟨⟨⟨Z188,Z4121,Z188,Z188⟩,(R Z1049 u5 5),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨(R u74 Z476 74),Z1222,Z2340,Z3446⟩,⟨(R u74 Z683 74),Z1638,Z2482,Z3868⟩,⟨Z868,(R u37 Z1876 37),(R u101 Z2732 101),(R Z4002 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4029 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,Z907,(R u101 Z1933 101),(R u63 (R u56 Z2808 56) 63)⟩,⟨(R u71 Z319 71),Z1109,Z2217,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u27 Z505 27),(R u27 Z1355 27),Z2367,Z3545⟩,⟨(R u71 Z742 71),Z1728,Z2551,Z3941⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4069 u32 32),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z947,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57)⟩,⟨(R u7 Z341 7),(R u7 Z1146 7),(R Z2270 u124 124),Z3319⟩,⟨(R u74 Z573 74),Z1493,Z2389,Z3663⟩,⟨Z780,Z1765,Z2606,(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4104,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1018,(R u57 Z2074 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u56 Z1186 56),(R u101 Z2313 101),Z3382⟩,⟨Z631,(R u27 Z1564 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u1 Z827 1),Z1846,Z2677,Z3986⟩⟩,⟨⟨⟨Z263,Z4129,Z263,Z263⟩,Z1056,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3149 121)⟩,⟨(R u74 Z480 74),Z1235,Z2344,Z3473⟩,⟨(R Z702 u94 94),Z1651,Z2486,Z3902⟩,⟨Z880,(R u101 Z1890 101),Z2748,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4053,(R u65 Z33 65),(R u65 Z33 65)⟩,Z911,(R u101 Z1938 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨(R u71 Z327 71),(R Z1123 u94 94),Z2221,(R u63 Z3231 63)⟩,⟨Z523,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2371,Z3602⟩,⟨(R u71 Z749 71),(R Z1735 u33 33),(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4073 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,(R u56 Z2023 56),(R u57 Z2928 57)⟩,⟨(R Z360 u136 136),(R u71 Z1161 71),(R Z2275 u124 124),Z3323⟩,⟨(R u74 Z585 74),(R Z1497 u94 94),(R u63 Z2401 63),Z3670⟩,⟨Z794,(R (R Z1791 u3 3) u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3968⟩⟩,⟨⟨⟨Z180,Z4108,Z180,Z180⟩,Z1022,(R u121 Z2093 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z427 65),(R u56 Z1198 56),Z2325,Z3388⟩,⟨(R Z647 u69 69),(R u63 Z1569 63),Z2465,Z3757⟩,⟨(R u65 Z845 65),Z1861,(R (R Z2695 u120 120) u124 124),Z3990⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4135,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1067,(R u74 Z2158 74),(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z484 74),(R u57 Z1253 57),Z2348,Z3495⟩,⟨(R u7 Z713 7),(R Z1655 u94 94),(R u57 Z2493 57),Z3914⟩,⟨Z891,(R u101 Z1896 101),Z2796,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4022 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,Z899,Z1905,(R Z2801 u120 120)⟩,⟨⟨Z293,Z4145,Z293,Z293⟩,(R (R Z1098 u54 54) u150 150),Z2188,Z3187⟩,⟨(R u74 Z491 74),(R u121 Z1279 121),Z2356,Z3506⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3924⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z922 27),Z1958,(R (R Z2856 u120 120) u127 127)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1128 u94 94),Z2254,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z546,Z1437,Z2377,Z3633⟩,⟨Z762,Z1753,(R Z2588 u122 122),Z3952⟩⟩,⟨⟨⟨Z155,Z4084,Z155,Z155⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u56 Z2031 56),(R u121 Z2938 121)⟩,⟨(R u71 Z368 71),(R u71 Z1171 71),(R u37 Z2287 37),Z3351⟩,⟨Z605,Z1520,(R Z2432 u127 127),Z3696⟩,⟨Z803,Z1819,Z2641,Z3974⟩⟩,⟨⟨⟨Z185,Z4117,Z185,Z185⟩,(R Z1044 u5 5),(R u121 Z2109 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u74 Z470 74),Z1213,Z2335,Z3430⟩,⟨(R (R Z675 u10 10) u142 142),(R (R Z1604 u91 91) u127 127),Z2478,Z3823⟩,⟨Z859,Z1869,(R u37 Z2716 37),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4026 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,(R u37 Z1914 37),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z305 7),Z4153,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1102 u54 54) u150 150),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3206 u94 94) u122 122)⟩,⟨Z497,(R (R Z1336 u94 94) u122 122),Z2362,Z3522⟩,⟨(R u71 Z736 71),Z1724,(R u121 Z2529 121),Z3936⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4066 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z935 27),(R u37 (R u7 Z1974 7) 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u7 Z338 7),(R u7 Z1139 7),Z2262,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R Z1469 u157 157),(R u63 Z2385 63),Z3649⟩,⟨Z773,Z1760,(R Z2592 u122 122),Z3958⟩⟩,⟨⟨⟨Z159,Z4092,Z159,Z159⟩,Z1011,Z2064,(R u121 Z2942 121)⟩,⟨(R u1 Z398 1),Z1177,(R u101 Z2307 101),Z3372⟩,⟨(R Z623 u5 5),(R Z1525 u26 26),Z2439,Z3746⟩,⟨(R u1 Z814 1),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2645,(R Z3981 u26 26)⟩⟩,⟨⟨⟨Z189,Z4122,Z189,Z189⟩,Z1050,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3136 121)⟩,⟨(R u74 Z477 74),Z1225,Z2341,Z3469⟩,⟨(R u74 Z685 74),Z1639,Z2483,Z3896⟩,⟨Z871,(R u37 Z1885 37),(R u101 Z2736 101),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R u101 Z1934 101),(R u56 Z2810 56)⟩,⟨(R u71 Z320 71),Z1112,Z2218,(R u63 Z3225 63)⟩,⟨(R u27 Z509 27),(R u27 Z1358 27),Z2368,Z3598⟩,⟨(R u71 Z745 71),Z1729,(R (R (R (R Z2562 u52 52) u54 54) u58 58) u178 178),(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4070 u32 32),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z956,(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57)⟩,⟨(R u7 Z342 7),(R u7 Z1148 7),(R Z2272 u124 124),Z3320⟩,⟨(R u74 Z574 74),(R Z1494 u94 94),(R u63 Z2392 63),Z3665⟩,⟨(R Z782 u32 32),Z1773,Z2607,Z3964⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4105,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1019,(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨(R u74 (R u65 Z421 65) 74),(R u56 Z1189 56),(R u101 Z2316 101),Z3384⟩,⟨Z635,(R u27 Z1565 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754⟩,⟨(R Z833 u145 145),Z1848,Z2683,Z3987⟩⟩,⟨⟨⟨Z264,Z4132,Z264,Z264⟩,Z1058,Z2148,(R u121 Z3150 121)⟩,⟨(R u74 Z481 74),(R u57 (R u27 Z1248 27) 57),Z2345,Z3475⟩,⟨Z705,Z1652,Z2487,(R Z3904 u26 26)⟩,⟨Z883,(R u101 Z1891 101),Z2784,Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4054,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z913,(R u101 Z1939 101),(R u63 Z2817 63)⟩,⟨(R u71 Z328 71),(R Z1124 u94 94),Z2222,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z526,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2372,Z3603⟩,⟨(R u71 Z751 71),Z1749,Z2573,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4074 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z971,(R u56 Z2025 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z362 71),(R u71 Z1163 71),Z2276,Z3324⟩,⟨(R u74 Z588 74),(R Z1498 u94 94),Z2404,Z3689⟩,⟨Z796,Z1799,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3970⟩⟩,⟨⟨⟨Z181,Z4109,Z181,Z181⟩,Z1023,(R u121 Z2096 121),(R u57 Z3110 57)⟩,⟨(R u65 Z430 65),(R u56 Z1201 56),Z2329,Z3390⟩,⟨(R Z651 u69 69),(R u63 (R u27 Z1571 27) 63),Z2467,Z3767⟩,⟨(R u65 Z847 65),Z1865,(R (R Z2698 u120 120) u124 124),Z3991⟩⟩,⟨⟨⟨Z284,Z4138,Z284,Z284⟩,(R Z1072 u69 69),(R u74 Z2161 74),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z485 74),(R u57 Z1254 57),Z2349,Z3496⟩,⟨(R u7 Z714 7),(R Z1656 u94 94),(R u57 Z2497 57),Z3916⟩,⟨Z892,(R u101 Z1898 101),Z2797,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4023 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,Z901,(R u37 Z1906 37),(R Z2802 u120 120)⟩,⟨⟨(R Z295 u69 69),Z4147,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1099 u54 54) u150 150),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3192⟩,⟨Z493,(R u121 Z1280 121),Z2358,Z3517⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121),Z3926⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4059,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,(R u37 (R u7 Z1962 7) 37),(R u56 Z2869 56)⟩,⟨Z334,Z1129,Z2256,Z3306⟩,⟨Z551,(R (R Z1444 u91 91) u124 124),Z2380,Z3635⟩,⟨Z765,Z1754,(R Z2589 u122 122),Z3953⟩⟩,⟨⟨⟨Z156,Z4086,Z156,Z156⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2033,(R u121 Z2939 121)⟩,⟨(R u71 Z370 71),(R u71 Z1172 71),(R u37 Z2291 37),Z3352⟩,⟨Z609,(R (R Z1521 u26 26) u32 32),(R Z2434 u127 127),Z3699⟩,⟨Z804,Z1822,Z2642,Z3975⟩⟩,⟨⟨⟨Z186,Z4118,Z186,Z186⟩,(R Z1046 u5 5),Z2117,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u74 Z472 74),Z1219,Z2336,Z3443⟩,⟨(R (R Z678 u10 10) u142 142),(R (R Z1605 u91 91) u127 127),Z2480,Z3854⟩,⟨Z864,Z1870,(R (R Z2722 u54 54) u181 181),(R Z3999 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4027 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,Z905,(R (R Z1931 u54 54) u166 166),Z2806⟩,⟨⟨(R u7 Z314 7),Z4156,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1103,Z2203,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u27 Z499 27),(R u27 Z1352 27),Z2365,Z3524⟩,⟨(R u71 Z739 71),Z1726,(R u121 Z2532 121),Z3939⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4067 u32 32),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z940 u3 3),(R u101 (R u71 Z1988 71) 101),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R u7 Z339 7),(R u7 Z1143 7),Z2264,Z3317⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1470 u157 157),Z2386,Z3651⟩,⟨Z776,Z1761,(R Z2593 u122 122),Z3960⟩⟩,⟨⟨⟨Z160,Z4094,Z160,Z160⟩,Z1016,(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨(R (R Z410 u10 10) u137 137),Z1182,(R u101 Z2310 101),Z3373⟩,⟨(R Z625 u5 5),(R (R Z1526 u26 26) u32 32),Z2450,Z3750⟩,⟨(R u1 Z817 1),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2646,Z3983⟩⟩,⟨⟨⟨Z247,Z4123,Z247,Z247⟩,Z1051,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u74 Z478 74),(R Z1231 u120 120),Z2342,Z3470⟩,⟨(R u74 Z689 74),Z1649,Z2484,Z3898⟩,⟨Z876,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 Z2740 101),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4050 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R u101 Z1936 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨(R u71 Z321 71),Z1115,Z2219,(R u63 Z3226 63)⟩,⟨(R u27 Z512 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2369,Z3599⟩,⟨(R u71 Z746 71),Z1732,(R (R (R (R Z2563 u52 52) u54 54) u58 58) u178 178),Z3944⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4071 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z964 u91 91),Z2011,(R u57 Z2926 57)⟩,⟨(R u7 Z343 7),(R u7 Z1149 7),(R Z2273 u124 124),Z3321⟩,⟨Z579,(R Z1495 u94 94),(R u63 Z2394 63),Z3666⟩,⟨Z787,(R (R Z1787 u3 3) u33 33),Z2610,(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4106,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1020,(R u57 Z2080 57),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1194,(R u101 Z2317 101),Z3385⟩,⟨Z641,(R u63 (R u27 Z1566 27) 63),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3755⟩,⟨(R u65 Z840 65),Z1852,Z2689,Z3988⟩⟩,⟨⟨⟨Z267,Z4133,Z267,Z267⟩,Z1060,(R u74 Z2152 74),Z3158⟩,⟨(R u74 Z482 74),(R u57 (R u27 Z1250 27) 57),Z2346,Z3488⟩,⟨(R u7 Z707 7),(R Z1653 u94 94),Z2488,Z3908⟩,⟨(R Z885 u26 26),(R u101 Z1892 101),Z2786,Z4010⟩⟩⟩,⟨⟨⟨⟨Z35,Z4055,Z35,Z35⟩,Z917,(R u101 Z1940 101),(R u63 Z2821 63)⟩,⟨(R u71 Z330 71),Z1125,Z2250,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z540 u91 91),Z1431,Z2373,Z3604⟩,⟨Z754,Z1750,Z2579,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4077 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z973,(R u56 Z2028 56),(R u121 Z2935 121)⟩,⟨(R u71 Z364 71),(R u71 Z1165 71),(R u37 Z2278 37),Z3325⟩,⟨Z597,Z1508,Z2409,Z3690⟩,⟨Z798,Z1813,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3971⟩⟩,⟨⟨⟨Z182,Z4112,Z182,Z182⟩,Z1025,(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨(R u65 Z431 65),(R Z1203 u32 32),Z2330,Z3424⟩,⟨Z652,(R u63 (R u27 Z1572 27) 63),Z2469,Z3769⟩,⟨(R u65 Z849 65),Z1866,(R (R Z2699 u120 120) u124 124),Z3992⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,(R Z1075 u69 69),(R Z2164 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u74 Z486 74),(R u121 Z1268 121),Z2351,Z3500⟩,⟨(R u7 Z716 7),(R Z1658 u94 94),(R u57 Z2499 57),Z3919⟩,⟨Z894,(R u101 Z1899 101),Z2798,(R Z4018 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4024 u26 26),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z902,(R u37 Z1907 37),(R Z2803 u120 120)⟩,⟨⟨(R Z298 u69 69),Z4148,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1100 u54 54) u150 150),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3198⟩,⟨Z494,(R u74 Z1322 74),Z2359,Z3519⟩,⟨(R Z728 u143 143),Z1712,(R u121 Z2523 121),Z3928⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4060,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u27 Z926 27),(R u37 (R u7 Z1971 7) 37),(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R u7 Z335 7),(R u7 Z1135 7),Z2258,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R (R Z1445 u91 91) u124 124),Z2382,Z3644⟩,⟨Z769,Z1755,Z2590,Z3954⟩⟩,⟨⟨⟨Z157,Z4088,Z157,Z157⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2055,(R u121 Z2940 121)⟩,⟨Z386,(R u71 Z1174 71),(R Z2299 u173 173),Z3353⟩,⟨Z611,(R (R Z1522 u26 26) u32 32),Z2435,Z3701⟩,⟨Z806,Z1831,Z2643,Z3978⟩⟩,⟨⟨⟨Z187,Z4119,Z187,Z187⟩,(R Z1047 u5 5),Z2122,(R u57 Z3123 57)⟩,⟨(R u74 Z473 74),Z1220,Z2339,Z3445⟩,⟨(R u74 Z679 74),Z1637,Z2481,Z3866⟩,⟨Z865,(R u37 Z1875 37),(R u101 Z2729 101),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4028 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,(R u101 Z1932 101),(R u56 Z2807 56)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4160,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1105,Z2214,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u27 Z503 27),(R u27 Z1353 27),Z2366,Z3525⟩,⟨(R u71 Z740 71),Z1727,Z2541,Z3940⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4068 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57)⟩,⟨(R u7 Z340 7),(R u7 Z1145 7),Z2267,Z3318⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R Z1473 u157 157),(R u63 Z2388 63),Z3661⟩,⟨(R Z779 u32 32),Z1763,Z2594,Z3961⟩⟩,⟨⟨⟨Z161,Z4100,Z161,Z161⟩,Z1017,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1183,(R u101 Z2311 101),Z3375⟩,⟨Z628,Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u1 Z823 1),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2676,(R Z3984 u32 32)⟩⟩,⟨⟨⟨Z261,Z4128,Z261,Z261⟩,Z1054,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R u74 Z479 74),(R Z1233 u120 120),Z2343,Z3472⟩,⟨(R u74 Z696 74),Z1650,Z2485,Z3900⟩,⟨Z877,(R u101 Z1889 101),(R u101 Z2742 101),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,Z910,(R u101 Z1937 101),(R u56 Z2813 56)⟩,⟨(R u71 Z322 71),Z1121,Z2220,(R u63 Z3227 63)⟩,⟨(R Z515 u3 3),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2370,Z3601⟩,⟨(R u71 Z748 71),(R Z1734 u33 33),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4072 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z969 u91 91),Z2022,(R u57 Z2927 57)⟩,⟨(R u7 Z344 7),(R u71 Z1158 71),(R Z2274 u124 124),Z3322⟩,⟨(R u74 Z583 74),(R Z1496 u94 94),(R u63 Z2398 63),Z3668⟩,⟨Z790,(R (R Z1788 u3 3) u33 33),Z2613,Z3967⟩⟩,⟨⟨⟨Z179,Z4107,Z179,Z179⟩,Z1021,(R Z2086 u33 33),Z3105⟩,⟨(R u65 Z424 65),(R u56 Z1195 56),(R u101 Z2320 101),Z3386⟩,⟨Z644,(R u63 Z1568 63),Z2464,Z3756⟩,⟨(R u65 Z843 65),Z1859,(R (R Z2694 u120 120) u124 124),Z3989⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4134,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1064,Z2154,Z3168⟩,⟨(R u74 Z483 74),(R u57 (R u27 Z1251 27) 57),Z2347,Z3491⟩,⟨(R u7 Z710 7),(R Z1654 u94 94),(R u57 Z2490 57),(R Z3910 u32 32)⟩,⟨(R Z889 u26 26),(R u101 Z1895 101),Z2788,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4056,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z919 27),(R u101 Z1941 101),(R u63 Z2824 63)⟩,⟨(R u71 Z331 71),(R Z1126 u94 94),Z2251,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z543 u91 91),Z1432,Z2374,Z3613⟩,⟨Z758,Z1751,Z2580,Z3950⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,Z976,Z2029,(R u121 Z2936 121)⟩,⟨(R u71 Z366 71),(R u71 Z1167 71),(R u37 Z2281 37),Z3327⟩,⟨Z599,Z1509,Z2412,Z3691⟩,⟨Z800,Z1814,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3972⟩⟩,⟨⟨⟨Z183,Z4114,Z183,Z183⟩,Z1028,(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨(R u74 Z467 74),Z1209,Z2332,Z3425⟩,⟨Z662,Z1581,Z2471,Z3773⟩,⟨(R u65 Z851 65),Z1867,Z2700,Z3993⟩⟩,⟨⟨⟨Z288,Z4141,Z288,Z288⟩,Z1076,Z2170,(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z487 74),(R u121 Z1270 121),Z2353,Z3501⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),(R u57 Z2503 57),Z3920⟩,⟨Z895,(R u101 Z1901 101),Z2799,(R (R Z4019 u26 26) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482209 ok2482209)
