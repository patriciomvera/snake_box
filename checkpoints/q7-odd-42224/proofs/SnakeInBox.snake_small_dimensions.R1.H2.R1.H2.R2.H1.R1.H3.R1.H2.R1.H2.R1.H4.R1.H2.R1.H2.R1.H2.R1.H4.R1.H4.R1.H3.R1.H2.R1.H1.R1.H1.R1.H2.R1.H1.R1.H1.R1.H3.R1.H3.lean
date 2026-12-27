import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2475756 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (lf 123705863905425) (lf 1613893) (lf 131407143297191)) (node (node (lf 918820095555379332) (lf 138550948364346) (lf 918820095555379332) (lf 918820095555379332)) (lf 1035927981531652258) (lf 5167947789) (lf 139104127590605)) (node (lf 954848892909928580) (lf 7449468967) (lf 119311441649815) (lf 7986798647)) (node (lf 1286173) (lf 135801968320663) (lf 12913153249393756520478) (lf 3277077))) (node (node (node (lf 2508919334607006007301) (lf 92369446043676) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15235080355) (lf 117111747289221) (lf 7047258153)) (node (node (lf 5436088337) (lf 138552693194836) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034107016) (lf 14027432137) (lf 140203773485287)) (node (lf 100615985504407) (lf 35737416605713) (lf 123709622395033) (lf 8255135803)) (node (lf 2214846491) (lf 549471593488007194) (lf 53332690051105) (lf 3227941))) (node (node (node (lf 40134925950981) (lf 126455112319016) (lf 40134925950981) (lf 40134925950981)) (lf 95119098552453) (lf 1646665) (lf 7315742819)) (node (lf 3422724115) (lf 1053937981860438178) (lf 14430150867) (lf 974899)) (node (lf 88520954929301) (lf 11879686289) (lf 14967070875) (lf 572024230805094494)) (node (lf 1826975) (lf 11658900734477227884572) (lf 7181492323) (lf 3195197))) (node (node (node (lf 110512261243017) (lf 2064508) (lf 110512261243017) (lf 110512261243017)) (lf 56628540137507) (lf 7969930299079227113608) (lf 59930162339885)) (node (lf 46731190509587) (lf 3984712917445207425036) (lf 117112149942421) (lf 1859763)) (node (lf 32437539397651) (lf 12550824083) (lf 51132995575837) (lf 3326211)) (node (lf 87045020344130017658339344) (lf 17114259615) (lf 125909316706469) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 46734143692805) (lf 8781695141208057757862)) (node (node (lf 385041) (lf 125357211287616) (lf 385041) (lf 385041)) (lf 26940786647049) (lf 14027432133) (lf 1957999)) (node (lf 30238650343447) (lf 11745452199) (lf 9076770979996205891734) (lf 17114783927)) (node (lf 51129505521685) (lf 101717107875993) (lf 140202833862875) (lf 3277079))) (node (node (node (lf 13221568645) (lf 102265050841116) (lf 13221568645) (lf 13221568645)) (lf 55528088969251) (lf 1026932878649892996) (lf 128108608659657)) (node (node (lf 10805715085) (lf 138552827412566) (lf 10805715085) (lf 10805715085)) (lf 58827831877675) (lf 15101206729) (lf 16040960177)) (node (lf 118209782145171) (lf 11215908654132681342992) (lf 1008925627905540248) (lf 68727664902236)) (node (lf 6375596059) (lf 102816283967642) (lf 53332622835744) (lf 3211559))) (node (node (node (lf 40134926082057) (lf 105564659515436) (lf 40134926082057) (lf 40134926082057)) (lf 774711505958748292) (lf 468418346611163204) (lf 7449960491)) (node (lf 5570224147) (lf 26941055131685) (lf 14430134419) (lf 811091)) (node (lf 119307817394327) (lf 12953460881) (lf 68725987057755) (lf 69826908110942)) (node (lf 53328528793625) (lf 17114341563) (lf 15369789603) (lf 3326269))) (node (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (lf 96218610196643) (lf 8560262142083443753096) (lf 15906726117)) (node (lf 46731190509573) (lf 130303739076749) (lf 972894631594852500) (lf 16980549845)) (node (lf 10404369013426501148690) (lf 64874877435942) (lf 105181121531399715726917660) (lf 3326217)) (node (lf 106113677910173) (lf 1144016572148727966) (lf 8707908163813707907236) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 6644080675) (lf 11953868503918762827780) (lf 1908841)) (node (node (lf 1433745) (lf 117661166649416) (lf 1433745) (lf 1433745)) (lf 468400752277356552) (lf 15906480269) (lf 1648378493627318318)) (node (lf 47832446984211) (lf 16040452263) (lf 119311441764553) (lf 8523849851)) (node (lf 86322065875085) (lf 101717040758936) (lf 140202833862815) (lf 3277083))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 55528088969221) (lf 56630687899719) (lf 128108608430249)) (node (node (lf 11879456905) (lf 126459138850916) (lf 11879456905) (lf 11879456905)) (lf 129204361732267) (lf 1008921229187940496) (lf 130857723297968)) (node (lf 963870386419859607) (lf 106114751783081) (lf 6241869907) (lf 68726725247036)) (node (lf 10805829783) (lf 33539064438813) (lf 1013431976446263456) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 1523770) (lf 84122371432581) (lf 84122371432581)) (lf 1026915284316102788) (lf 114912455614661) (lf 16040943787)) (node (lf 12013707411) (lf 33538393350181) (lf 51132995624981) (lf 2023669)) (node (lf 6789122479188201341064) (lf 3691405347) (lf 68725718605853) (lf 3162371)) (node (lf 53328528777241) (lf 17114341551) (lf 1876069) (lf 3260741))) (node (node (node (lf 9887797121270329483268) (lf 126456051843126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005338443943) (lf 1925339) (lf 130307900350637)) (node (lf 117108257235091) (lf 1062946280693907596) (lf 1098997070629994644) (lf 1040503)) (node (lf 102814874558611) (lf 531454995955236886) (lf 69825498701915) (lf 3162383)) (node (lf 123708011454623) (lf 4362567728) (lf 1892455) (lf 3277139)))) (node (node (node (node (lf 1409392645) (lf 92369177608216) (lf 1409392645) (lf 1409392645)) (lf 11208532131) (lf 125908377215173) (lf 7047274569)) (node (node (lf 2214731785) (lf 138551887888456) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034123428) (lf 53331750395921) (lf 16040943791)) (node (lf 10256777044239291965458) (lf 35737416622125) (lf 119311441666201) (lf 8523833451)) (node (lf 87971467575436) (lf 549472143847866410) (lf 1144037465621479582) (lf 3277089))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (lf 10773348923200854310916) (lf 127008023060679) (lf 15638012073)) (node (lf 14027202705) (lf 102816082649251) (lf 5704933395) (lf 129757943038128)) (node (lf 17593863946260) (lf 97318390276241) (lf 8255168603) (lf 2072812)) (node (lf 1302683) (lf 68723839311917) (lf 1859683) (lf 3260721))) (node (node (node (lf 110512261111941) (lf 1753174) (lf 110512261111941) (lf 110512261111941)) (lf 30239724216359) (lf 119310502125705) (lf 59930565189677)) (node (lf 7748434236364146507923) (lf 59927477723173) (lf 46734747664404) (lf 2023651)) (node (lf 7969822190145161576584) (lf 12550856883) (lf 68725987057741) (lf 3252619)) (node (lf 35736342700049) (lf 17114292407) (lf 486445941139456036) (lf 3227975))) (node (node (node (lf 112710479126669) (lf 116560715481146) (lf 112710479126669) (lf 112710479126669)) (lf 127005875364007) (lf 6241787981) (lf 15906676909)) (node (lf 117108257235077) (lf 3288719403) (lf 531476438915366934) (lf 8523800679)) (node (lf 120409073868947) (lf 12282388647) (lf 69825364451415) (lf 3293455)) (node (lf 106113677893777) (lf 35738154827808) (lf 4353927054535982596134) (lf 3195229))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 123708011454617) (lf 46734412161093) (lf 135805189808295)) (node (node (lf 918828891648401540) (lf 139650460008506) (lf 918828891648401540) (lf 918828891648401540)) (lf 1384489) (lf 7315628109) (lf 139104127590573)) (node (lf 1237015) (lf 11879702699) (lf 9076798002144061571270) (lf 7986667575)) (node (lf 51129505521691) (lf 9076626847213796245654) (lf 12913288357932669026334) (lf 3326229))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (lf 8338730055520019054755) (lf 125908377182341) (lf 57731139051561)) (node (node (lf 5436219409) (lf 123159664394326) (lf 5436219409) (lf 5436219409)) (lf 1400875) (lf 15101206733) (lf 1144045712696983726)) (node (lf 118208171548823) (lf 35737416572945) (lf 1008925627905638600) (lf 2072701)) (node (lf 2214846487) (lf 12550824091) (lf 53332689952801) (lf 3260709))) (node (node (node (lf 22541666230281) (lf 138549740404776) (lf 22541666230281) (lf 22541666230281)) (lf 125905692598437) (lf 44535120453701) (lf 7315742763)) (node (lf 5570207763) (lf 1053944579064430763) (lf 14698586323) (lf 1007715)) (node (lf 84122774184073) (lf 106114751733905) (lf 14698569883) (lf 69827176611950)) (node (lf 1318945) (lf 12953542839) (lf 6913024035) (lf 3244349))) (node (node (node (lf 756688309946753156) (lf 2080894) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628540203047) (lf 8560226109437932765320) (lf 68726792233005)) (node (lf 15944596496389) (lf 3984766962290204688396) (lf 119311307415701) (lf 1728691)) (node (lf 50031738724379) (lf 1499191) (lf 68725718556701) (lf 3350935)) (node (lf 87046200935750735069642768) (lf 864793395251757214) (lf 134706081079493) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 55530236715013) (lf 9076843046387410583718)) (node (node (lf 385055) (lf 138551351017536) (lf 385055) (lf 385055)) (lf 468400752277372964) (lf 15906513101) (lf 69826438324327)) (node (lf 47830836387863) (lf 1433771) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 51131384602653) (lf 106115288604825) (lf 123710025195679) (lf 3326231))) (node (node (node (lf 10000375941) (lf 109961632350236) (lf 10000375941) (lf 10000375941)) (lf 55528357404707) (lf 1026937276696404100) (lf 128108608659625)) (node (node (lf 11879456909) (lf 139652339056726) (lf 11879456909) (lf 11879456909)) (lf 10994736874783114616866) (lf 123709085524113) (lf 15906709713)) (node (lf 118209782210711) (lf 97318524526761) (lf 1008925627771322520) (lf 68727664902204)) (node (lf 6375596055) (lf 35738222026797) (lf 53332488618016) (lf 3227943))) (node (node (node (lf 9740061028098951421956) (lf 117659287601196) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1026915284316102818) (lf 468414498119122952) (lf 4501501009324950700074)) (node (lf 3025491222364862709779) (lf 59926672416811) (lf 14698569875) (lf 811059)) (node (lf 119309428007061) (lf 7084346957107568115856) (lf 53332555816989) (lf 17114783967)) (node (lf 53330676293663) (lf 12953510063) (lf 15772475619) (lf 3350935))) (node (node (node (lf 24740957888517) (lf 117659958689846) (lf 24740957888517) (lf 24740957888517)) (lf 100616656707747) (lf 181426532859980) (lf 16980484331)) (node (lf 10182728842672787832836) (lf 792728653582860428) (lf 1098997070630109332) (lf 16443547861)) (node (lf 87421711769747) (lf 64874877435926) (lf 105181121517887267174711324) (lf 3178765)) (node (lf 123705863954589) (lf 1581121) (lf 9003056068993060733092) (lf 3211601)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 2886000675) (lf 11953940561512800755716) (lf 7047274597)) (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 92919941079177) (lf 1062963875027648652) (lf 1648386740300103726)) (node (lf 47832447049751) (lf 1958063) (lf 119311441764505) (lf 8389615723)) (node (lf 720662262378037388) (lf 105565532782744) (lf 140202699612375) (lf 3326235))) (node (node (node (lf 13221666949) (lf 1376296) (lf 13221666949) (lf 13221666949)) (lf 55528357404677) (lf 179226167279687) (lf 15638241481)) (node (node (lf 14026940553) (lf 138553901154406) (lf 14026940553) (lf 14026940553)) (lf 102815948431523) (lf 1728595) (lf 1071986469257216176)) (node (lf 963870386419851410) (lf 11879702697) (lf 8255152219) (lf 16980541676)) (node (lf 1319071) (lf 68723570860077) (lf 123709958062240) (lf 3326251))) (node (node (node (lf 92918464454789) (lf 1572928) (lf 92918464454789) (lf 92918464454789)) (lf 1368103) (lf 110514274869385) (lf 1071986469458690218)) (node (lf 14161191059) (lf 59926672416805) (lf 46734814781461) (lf 2007267)) (node (lf 7969714099905612644488) (lf 3691405331) (lf 53332555767885) (lf 3187075)) (node (lf 35736342732817) (lf 17114341535) (lf 59930162520101) (lf 3342661))) (node (node (node (lf 86321394720901) (lf 138550679928886) (lf 86321394720901) (lf 86321394720901)) (lf 127005875314855) (lf 15705260236) (lf 139104127639725)) (node (lf 117108525670547) (lf 1062944631225090188) (lf 1761367) (lf 974951)) (node (lf 120407060603027) (lf 101717107957927) (lf 69825498701911) (lf 3211535)) (node (lf 88521223381137) (lf 4362567712) (lf 61029808365639) (lf 3293523)))) (node (node (node (node (lf 2483200005) (lf 1245208) (lf 2483200005) (lf 2483200005)) (lf 11476967587) (lf 117111478853765) (lf 7047274537)) (node (node (lf 3288473609) (lf 139651399532616) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 53331750363153) (lf 17114718439)) (node (lf 87421443301523) (lf 35737416622121) (lf 123709622493385) (lf 8523833435)) (node (lf 86321998758028) (lf 549472143847866394) (lf 1144037465621446814) (lf 3293473))) (node (node (node (lf 13745036271621) (lf 109962437656616) (lf 13745036271621) (lf 13745036271621)) (lf 95119098552483) (lf 14362935495) (lf 1049465172316979368)) (node (lf 7674638256168252833928) (lf 129205167055019) (lf 6107619411) (lf 1007735)) (node (lf 13745371906056) (lf 11879686313) (lf 6376087579) (lf 16980541676)) (node (lf 14966579355) (lf 68723839311901) (lf 6913040483) (lf 3309873))) (node (node (node (lf 92919001391241) (lf 1835104) (lf 92919001391241) (lf 92919001391241)) (lf 56628003282983) (lf 128106595147913) (lf 68726792478765)) (node (lf 1220629) (lf 59927477723149) (lf 414377900465750036) (lf 2023635)) (node (lf 7969822190145161560200) (lf 12282388643) (lf 53332555702301) (lf 3260675)) (node (lf 53328528744465) (lf 17114292399) (lf 468429893160960036) (lf 3342663))) (node (node (node (lf 95118293049477) (lf 117660227125306) (lf 95118293049477) (lf 95118293049477)) (lf 819750800968704162) (lf 7315529805) (lf 16980484301)) (node (lf 117108525670533) (lf 3288719399) (lf 531472590289027094) (lf 8523800663)) (node (lf 981871590655615122) (lf 12282290327) (lf 52232909938719) (lf 3326223)) (node (lf 123705863938193) (lf 12953526449) (lf 4353900032388126785574) (lf 3277149))))) (node (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (lf 123708011454609) (lf 55530505183301) (lf 9076870068535266394310)) (node (node (lf 918828892453707908) (lf 116561118134336) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786663461) (lf 7315496973) (lf 130307497500845)) (node (lf 30238247673875) (lf 11879702695) (lf 8191327264458147414166) (lf 17114783975)) (node (lf 51129237069845) (lf 106115288719529) (lf 12913288357382577635358) (lf 3211543))) (node (node (node (lf 10000343173) (lf 1277980) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 1026937276964864197) (lf 7047028777)) (node (node (lf 2951695242168969035784) (lf 125358687682646) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 32438747504683) (lf 123709085556881) (lf 16040960233)) (node (lf 118209782161559) (lf 11215908654132681343016) (lf 1008925627905638552) (lf 68727732019293)) (node (lf 6375612447) (lf 12550758555) (lf 53332622934096) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 1409068) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130181) (lf 40136939708425) (lf 7449960547)) (node (lf 1812127763) (lf 1053944579064422562) (lf 14295916691) (lf 1007699)) (node (lf 101715094462613) (lf 12953460905) (lf 122060489244826) (lf 69827176611934)) (node (lf 35736342749213) (lf 12953542831) (lf 15504023779) (lf 3277117))) (node (node (node (lf 900803498022609028) (lf 105565330604086) (lf 900803498022609028) (lf 900803498022609028)) (lf 10846928735012546469922) (lf 8560262138234951729288) (lf 13429720636300764741676)) (node (lf 46731190542357) (lf 3984766962290204639244) (lf 134704738771093) (lf 1108019663920054450)) (node (lf 10404368998033204142098) (lf 30239992635415) (lf 68725718491165) (lf 3178761)) (node (lf 87046201075363972919820304) (lf 1144019870952046750) (lf 9003074085041039229124) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 2885984291) (lf 55531042086981) (lf 9076870068535266164902)) (node (node (lf 148437157003280) (lf 139650862661696) (lf 148437157003280) (lf 148437157003280)) (lf 468396903785332744) (lf 15906480325) (lf 69826438324271)) (node (lf 47832447000599) (lf 16040452267) (lf 9076798001593970114710) (lf 16577781943)) (node (lf 51131384569877) (lf 105565532897448) (lf 140202833862871) (lf 3195163))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (lf 24741763391493) (lf 1026937276964839556) (lf 15638257865)) (node (node (lf 14026940557) (lf 126458870415456) (lf 14026940557) (lf 14026940557)) (lf 96218878664867) (lf 14027399313) (lf 15906513073)) (node (lf 819742003801809042) (lf 106114751783085) (lf 1794139) (lf 68727664771132)) (node (lf 423355959239458838) (lf 35738222026781) (lf 123710025179345) (lf 3309863))) (node (node (node (lf 9740205143287027277828) (lf 125355869110316) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1026913085091496068) (lf 468418346611163144) (lf 16040960235)) (node (lf 10134659219) (lf 33538124898341) (lf 981902380739747986) (lf 679987)) (node (lf 119309428072601) (lf 1466419) (lf 68725718605909) (lf 17114718431)) (node (lf 18143888220177) (lf 12953510047) (lf 15504007331) (lf 3178821))) (node (node (node (lf 42334217805837) (lf 123157516910646) (lf 42334217805837) (lf 42334217805837)) (lf 127004935774371) (lf 1794253) (lf 15906726061)) (node (lf 10182981046450943836164) (lf 1062946280693907620) (lf 9002984002601856041108) (lf 138554908639444)) (node (lf 102815008792731) (lf 531454995955236886) (lf 1826911) (lf 3195149)) (node (lf 106113677910169) (lf 35738221944865) (lf 9003074083391570215076) (lf 3342673)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 3422871587) (lf 117111747322053) (lf 57731273498697)) (node (node (lf 11678236816) (lf 125357748158536) (lf 11678236816) (lf 11678236816)) (lf 101716168335497) (lf 1712209) (lf 16040943847)) (node (lf 10256632915856673923090) (lf 1450033) (lf 123709622509769) (lf 8389615707)) (node (lf 720662262378037388) (lf 1531963) (lf 122610245099679) (lf 3178785))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (lf 10773096719422698307588) (lf 179227241021511) (lf 15638241449)) (node (node (lf 11879587985) (lf 139653412798566) (lf 11879587985) (lf 11879587985)) (lf 129204227498147) (lf 5839167571) (lf 130857723101360)) (node (lf 1253401) (lf 12953460911) (lf 6241869851) (lf 16980541676)) (node (lf 14966595743) (lf 68723570860061) (lf 123709957996704) (lf 3178801))) (node (node (node (lf 92919001325701) (lf 1638472) (lf 92919001325701) (lf 92919001325701)) (lf 30239321546787) (lf 128107132035271) (lf 1941613)) (node (lf 10403111059) (lf 59927477755949) (lf 50583239802948) (lf 2007251)) (node (lf 7969822190145161576596) (lf 3959840803) (lf 68725987057749) (lf 3195139)) (node (lf 53328528777233) (lf 12550856879) (lf 59930162274341) (lf 3162439))) (node (node (node (lf 95117487743109) (lf 139650191573046) (lf 95117487743109) (lf 95117487743109)) (lf 100617059360931) (lf 1679437) (lf 16980484325)) (node (lf 86321931657349) (lf 1062946280693858444) (lf 52232641372183) (lf 974935)) (node (lf 120409073885339) (lf 12416639143) (lf 53332690001951) (lf 3244303)) (node (lf 106113677893785) (lf 35738154827808) (lf 61029808136231) (lf 3342675)))) (node (node (node (node (lf 4630683653) (lf 102264782405656) (lf 4630683653) (lf 4630683653)) (lf 15235063971) (lf 125907571875973) (lf 57731273269289)) (node (node (lf 5435957257) (lf 117661971955796) (lf 5435957257) (lf 5435957257)) (lf 8560118005452542083208) (lf 1513254010118275088) (lf 16040911023)) (node (lf 100615582834835) (lf 35737416605737) (lf 123709622493337) (lf 8523833403)) (node (lf 87971467526284) (lf 549472143847800858) (lf 1843297) (lf 3326241))) (node (node (node (lf 22541666164741) (lf 116559507521576) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130211) (lf 15436677319) (lf 1925227)) (node (lf 1204243) (lf 129205167022243) (lf 5839151123) (lf 974947)) (node (lf 17593863946248) (lf 106114751766673) (lf 4501428942933745877018) (lf 2089087)) (node (lf 1302679) (lf 68723570745373) (lf 7181475939) (lf 3326257))) (node (node (node (lf 110511187435657) (lf 1867876) (lf 110511187435657) (lf 110511187435657)) (lf 56628540153895) (lf 119310502109321) (lf 68726792429645)) (node (lf 15944596496403) (lf 2213825486369090469900) (lf 50583239688212) (lf 2023603)) (node (lf 1269787) (lf 12282388627) (lf 68725987057693) (lf 3285391)) (node (lf 53330676293657) (lf 17114292383) (lf 486444291670442020) (lf 3162443))) (node (node (node (lf 112710479093893) (lf 123157785346106) (lf 112710479093893) (lf 112710479093893)) (lf 1035923583082487970) (lf 6241755205) (lf 16980484269)) (node (lf 702645114753925252) (lf 7449485359) (lf 531476438915268630) (lf 8523800631)) (node (lf 981886983952629915) (lf 16577388711) (lf 69825364451359) (lf 3195157)) (node (lf 123708011454621) (lf 12953526433) (lf 4353927054535982366758) (lf 3162463))))) (node (node (node (node (node (lf 141839281831940) (lf 3309933) (lf 141839281831940) (lf 141839281831940)) (lf 8265006124671624773776) (lf 55531042054213) (lf 9076870068535266394278)) (node (node (lf 253969) (lf 117660629778496) (lf 253969) (lf 253969)) (lf 22542605918217) (lf 3984911095072614285324) (lf 139104127393965)) (node (lf 47830433718291) (lf 1450159) (lf 9076798002144061571222) (lf 17114783959)) (node (lf 33537319477269) (lf 106115288719513) (lf 123710025195735) (lf 3227927))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 24741763391523) (lf 954875284611965060) (lf 15638257893)) (node (node (lf 9731940489) (lf 126458199326806) (lf 9731940489) (lf 9731940489)) (lf 32438613270563) (lf 14027432081) (lf 16040960209)) (node (lf 100615985488019) (lf 11215841098488869093392) (lf 977398781112287384) (lf 68726792364093)) (node (lf 2080595991) (lf 102816351084699) (lf 53332622934048) (lf 3326245))) (node (node (node (lf 40134926016521) (lf 102266124582956) (lf 40134926016521) (lf 40134926016521)) (lf 125905692565637) (lf 44535120437257) (lf 8255299691)) (node (lf 3422740499) (lf 1417261) (lf 14698602707) (lf 1007667)) (node (lf 119307280507029) (lf 11879653521) (lf 53332555817045) (lf 69827176546398)) (node (lf 35736342749209) (lf 12953542815) (lf 15772459235) (lf 3309885))) (node (node (node (lf 900812294115631236) (lf 109963377180726) (lf 900812294115631236) (lf 900812294115631236)) (lf 10847144907794660253730) (lf 8560262142083443769480) (lf 13429788191944845393964)) (node (lf 46730922074117) (lf 97318390243469) (lf 1098997070630109380) (lf 16980549861)) (node (lf 10404369013426501156891) (lf 30239925518358) (lf 105180088500219139439820828) (lf 3227913)) (node (lf 88521357631641) (lf 1144019870683611294) (lf 9003074085041039229092) (lf 3342667)))) (node (node (node (node (lf 10872832132) (lf 3309935) (lf 10872832132) (lf 10872832132)) (lf 3422855203) (lf 55531042021381) (lf 9076870067985174806694)) (node (node (lf 1302673) (lf 116561655005256) (lf 1302673) (lf 1302673)) (lf 468400752277372936) (lf 13758931085) (lf 69826438291503)) (node (lf 30238650327059) (lf 1433767) (lf 123709622509781) (lf 16577650871)) (node (lf 3394345040695296950284) (lf 105565532897432) (lf 123710025162911) (lf 3244315))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (lf 55528357437477) (lf 1630279) (lf 15638257833)) (node (node (lf 10805715081) (lf 139653010145376) (lf 10805715081) (lf 10805715081)) (lf 102816082665643) (lf 15101206673) (lf 130857723298000)) (node (lf 963857191877664914) (lf 11879702701) (lf 6376104027) (lf 563017030879117372)) (node (lf 10805829787) (lf 68723839311931) (lf 123709958062288) (lf 3326247))) (node (node (node (lf 9740205152083120300036) (lf 1490998) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1026915284114751620) (lf 468418346611146760) (lf 15906726059)) (node (lf 10403094675) (lf 59926403964965) (lf 1744981) (lf 549504032302579762)) (node (lf 119309428007049) (lf 3959873587) (lf 51133398294557) (lf 140204243271902)) (node (lf 35736342732825) (lf 17114341559) (lf 15772442787) (lf 3227973))) (node (node (node (lf 9887797112474236461060) (lf 125356540198966) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100617059377319) (lf 1925325) (lf 139104127639781)) (node (lf 86321931657363) (lf 8707655931444491223180) (lf 1098995421161226388) (lf 2023543)) (node (lf 120407194837147) (lf 64874877337622) (lf 53332690034775) (lf 3326221)) (node (lf 123705863954585) (lf 35738154827808) (lf 9003074085041038983332) (lf 3227987)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 3615787041520735256611) (lf 125907840344261) (lf 57731273498665)) (node (node (lf 1187857) (lf 126457259802696) (lf 1187857) (lf 1187857)) (lf 6789194545579406164104) (lf 53331750395977) (lf 17114718443)) (node (lf 10256777031044749778962) (lf 26941189365801) (lf 123709622509721) (lf 8389615675)) (node (lf 87971467575444) (lf 270248416591036442) (lf 140202699612319) (lf 3211553))) (node (node (node (lf 7231862348606289805445) (lf 102265856147496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 179227241136199) (lf 128108474212521)) (node (lf 14027071633) (lf 129205167038635) (lf 6107603027) (lf 130857454665904)) (node (lf 18143619768341) (lf 106114751766697) (lf 6376087635) (lf 2072820)) (node (lf 10671579287) (lf 35738221912093) (lf 123709555343520) (lf 3211569))) (node (node (node (lf 110511187370117) (lf 1736788) (lf 110511187370117) (lf 110511187370117)) (lf 56627600613411) (lf 114912455614601) (lf 68726792478821)) (node (lf 12013756563) (lf 33538124849165) (lf 50583239802900) (lf 2007219)) (node (lf 7969822186296669536392) (lf 3959840787) (lf 53332555767837) (lf 3227907)) (node (lf 53330676293661) (lf 12550856863) (lf 486445941139456068) (lf 3211591))) (node (node (node (lf 95118293082253) (lf 109963645616186) (lf 95118293082253) (lf 95118293082253)) (lf 127005875298467) (lf 5436448837) (lf 15906676941)) (node (lf 117108525703317) (lf 1433647) (lf 531476438915366982) (lf 974903)) (node (lf 102815008776339) (lf 12416639127) (lf 69825498701855) (lf 3260687)) (node (lf 123705863938201) (lf 4362469408) (lf 4353927054535982596166) (lf 3178845)))) (node (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (lf 11476983971) (lf 125908377247941) (lf 7047258185)) (node (node (lf 3288604689) (lf 126458065109076) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034123400) (lf 1513262256791060496) (lf 17114718383)) (node (lf 118207768879251) (lf 26941055115281) (lf 119311307448473) (lf 8255266875)) (node (lf 1302559) (lf 4501275802401721630746) (lf 53332690051153) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 117659019165736) (lf 40133852209157) (lf 40133852209157)) (lf 125905692565667) (lf 15436792007) (lf 7449976939)) (node (lf 1543675923) (lf 837765199746654370) (lf 12470404365078758055954) (lf 974931)) (node (lf 17593863929864) (lf 12953460909) (lf 14967070931) (lf 69827243663455)) (node (lf 14966579351) (lf 11658630518499585654812) (lf 6778806307) (lf 3178813))) (node (node (node (lf 110512261177481) (lf 1884262) (lf 110512261177481) (lf 110512261177481)) (lf 30239724199971) (lf 8560262142083443769540) (lf 68726792429613)) (node (lf 46730922074131) (lf 3984766962290204688420) (lf 119311307530437) (lf 1859795)) (node (lf 32437673631771) (lf 12550824099) (lf 68725718556749) (lf 3293443)) (node (lf 53330676293649) (lf 17114259631) (lf 486445941139210276) (lf 3195211))) (node (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (lf 1035927981531660455) (lf 7315497029) (lf 15906480301)) (node (lf 954846693886673028) (lf 7449468971) (lf 119311441748167) (lf 7986798679)) (node (lf 981886983952621714) (lf 16577388695) (lf 69825364418591) (lf 3227925)) (node (lf 106113677861009) (lf 106115221553312) (lf 127008828350631) (lf 3211615))))))
set_option maxRecDepth 524288 in
private def p2475756 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20343bb44f589ea17ea43ac6f110e9220e37a86f710d521f643e88830ae621ea477c4ad11dd2a3603b8192951719fc35a4a898c5a1a6c35b4a8787160ffa542c03908cd2a0e25a84d489a71b2426985da8bd3090c2e285e8950304942834a7f8d121ada53ec6890e8527ee37889fa94f7040c27c4a798d1224224e4c3cd0796025247bc6270b8a2722420c8f70c4a186442048f791ee20ea198c343066129de1ef83e1012929d6092815894e712d421884fa94e3016c05d4a6f8e5a29b636284d48bdf17bc36985e894d712d427d4a698c6617924e9c05913a5299e388872c94cb17145244a63820615b428346518ca20b02530c2b30445297e36886d304e21a743034a5d868e017c14f49b58da21b4c4da4a5b897615bc27b4a598e221d1252bc07703e606723a8c8150ea2001a3e7c8130f9d295617d836894a7043409d4a5180c20a7a527c10309f52936082813a8ecf204c3b34a4b885e13da524c7050d361812523c67b0e652916284850b098e1662521c7171483157439647e78fce11aa326c64d0d6d28fe32a873a947b1b6c2734a3b89821444275494789361132278c383061e251a22cc6d10daa141c22c850c89d313a436a84f0947312d451bc40709b128d60308464946717042e188d09463155426b4a2f8d8a135a516c109020a235a506c407141928ae086870306d528a621885fa865b0cf41968094944f07442d547738ee60232512c5bb0bed288e18e83f89443127404687e9102a1dc24f7c68713dd287e0eb83f8943b12d426b4a1b8c4e179a50cc0e51401285e129842f0c1528562178604942704a41c14a11875a283a43ac6f710e91f863f0846a941f073c1f94a0d8b76175a505c1250a1128260ee813893cf03544f34a078aae280a502c5db0d921362501c40709b928060e889fc93ff100426e49fd809204fa4fdc6f3116927e631585e693ef18e435c49f5883e17b24f9c3ab07e11f8e3fd875d88d61d743f149f184a617ea4f7c07f05e927b612c836893d709742fd49e98612087c16249e7836e05fa4f2c0490275278e39786c30bb126ee2e2862b137527864e58245053a179c2f5848d0052109a47cc1ef11f1277e092838293bb171438584390c52182a474c70111d123ae1ff83d311d5276e315829893b3138421349d78bb21b0c39549d58c2e0974145425184ba1874146424b8496002c12849d3848a0a724e8c41f09cd273e26184ee939b171420c86290bd5272e3758245084617aa4e4c69b0e0a18143a7858d0875271e34d86b7138b0f4c19a49c38d2a172c30249c18b0e131c28149bf83860fca4dec4c309cd26ee11e85e686670ccc04a49b98e221ca24dbc6690b8e17924dac2730c1526ce07c84ec9363015c20d8464866b0d2419a80948fbb12b404a47538ea61f7423549af824a10e428449ad8b7617624d5c43f0c6210ea4d4c7110e55269e21c89570dbe182a4d2c09b01320fda4d1c287041609924d0c63f0c8a175a4cfc1bb0a8216624cec4b509f11d26225809d08911d1e3a486bb0e8d266e38e839893331b043638744932f1bf41b549958966141a4c9c6c70e5926461ea83d70129263e187829e931b10642f2498b887214324c4c67d05d9261e3ef846a930b0f6c1ee80949307155426e498185660ea24bfc0f712fb1ba44bdc4c109d5252e1e2894a92f315cc3a24963875206cc4b14977865602524bac70f10b125ce368873692e31b7c275496f83ee25b625485210b6d25ae1e883d3012925a614f82190541259e137809492cb0cec12182a092c70c2c04a4961847a0a724afc5c50bc9257619d867d0d71256e246873292b309cc14e495788721c2c28449558e22197c39549538e2e1cb24a8c1b307fd253e37584190bd52536135835b0705252e1e3809492930c1c4a3c1b301290cc61988094928b24c442b494385420a7c10c824e928319f439a493f898613aa49ec46708ca122421649298dd61b7c2e4892909d924ee33c833f09521ae249cc7070a0d24de3c2878d902e1e3249ac2430c6e0a6a499c51f01e2055a498c55709b91ec640b87b0925f0e2c429492d8952119a495c5bb0c26176a494c0f1001d249e25a84d8924b131406c4923868a1ac2490c63310b9247e1a286b6923b023423587731237205c3ef4919870606f409744df8dbe137c2f549178982142248ac5571227075c2d349118b8a18ac303490f836e0354096490d8ae6169a485c1cf07f124262b68740920f1304283490583721512481c25d0bf1240633c834105ea02b435c48ff8982140a47ec0f1098a13aa47dc5630e5923e6100809491ef186c44b48cf879e233a47ac039027923ce03b82f48ef71f6c3b1c08d0ec61dea478c55d0b4d23be03b80ba91db087c14048eb83f20252474c25d06d1233e1c583d3068a025402d88ce91831c0446048e78cf2179a472c2f505e2086c16248e383ba0fca470c4af0b69237e0eb83f291bb132c37248db8b76236611785d891af001c0468755102e1dca3acc0070eaf1d643ab48d5898e1432469c40d11a3001c235875710261f82467c29f0542086414048cd862a0fc2465c7170e551d8600387630ec1232638b83af0e55231e04f87b5811a0c9c3b888150f6923160fd81eb0129230e3178273053d230612e85f9117f1b2c1b448bd822615d445dc4f90d9a0daa45cc54b0ade169a45bc41909cd) (q (ReplayFast.packedGroup 6 0x1a229ec4a30b6901a63788b810e3a14f45ab822f161a281457e840d081e1dcc5b380689703010c0e6813e95fb1c7418b874306020a2a034c22f0de21c744d685d900d21b2c36485bd16e2058457e42e18de22d5c38e822f140a1764206840f0d9216f426b82e117021d12170c547160e1fcc3f387730ede0c5c152806f05c10b9617280e501b6218c41287390e6e065c32a8b930cd619ec33e86d108e621142a0822f0e9e26b45ccc69b10bd2e563108b95172f1b9c42e4b958c422e4c3994ac98a2a2b225c9c67510b92cc637a899c938b12a42da42e58e6e1b9c172862110b90b9639b86e70e72218c1728853079e0e44240c9c507fd0b9632a8b8710ba19ac33d867d08e6211429683ab063a08bc1fc829105ca28140e7803d09022cc25c8c9f310892e3e0ee83f8971b1bdc4274b8b945a1dcc2bb81c903592e2611485d8970f010c0ec813e970b07542d54b83875a237a5c0cb5109ae15a65b5856896ff0a2c00a828e96fb0bf43a14b7b80920a325bcc5470b4d2dde2e185fa96eb11e423b84dc96e7001c3e34b718fce1d4c3b087cd06aa205c2094b6f88fe13725b6c03d003e0a425b5c4d708fa13622b4c75d0ff615a23fbcb510ee21ddc3fb88010b0212d449384d708fa15a25b4c4770b552d9e32c87f296cb23a457e4b638316135a29ec4b702c6153c5a8853c96c32d442c04b5f838e0fca5aec31b07e12d6e34186e70e752d663ff858096af1c745a48b4b02712d5619181d907ed2d4e0e381ab02712d4625b852f09ad2d3e2b98118969b15cc42c4b4b8e3a06ac3a24b49834a1d125a3c9dd10bd2d061aa8b40968b1c745a1c5770e892d0611485bf09a61b3a59fc4d9081e1d5259ec6890c0d2a5e1298a9696770a142ed4b39801603fa59bc4b70a8e135a534c41714d12cd620b86290bc92cce337873a96630b9416f806f05521d4c3b54b2f87fe0f341964b2d885e1a243024b2b893a1d4c3f446818d0219bc2394b29908a195446c4b27870606f4066812e964b03942ab84d696470c3c13e4b218e3a25e258fc4070bb52c763b08b1b8a8e154c3f34b198936125c58449798df625e258bc75f162b1f6421a4b138e022c4612e8617161f16ec2fd4b0d8c46101c5024b0b8cfa1ce2584c5710aee2472583c04303b604fa582c03d0519032e25c8105019501a618f806905c92c0e33d8472960312e426b4aff8d0e19cc2394afd8e3a1d0c1d082ff0c922bee046880f0d212be628384c708e52bde217850495eb10e43028af38dbe140a4f9c31d13e52bc637e834f132e2bbc1b449958ada2652577c25915dd1e3e3c7816495df09545164aed845e2752575c40909b92ba612a822705191dee3bd843695cf08bc1484ae58dfa0da2571c07705d52b8625785b695bf1c4452c83f307e21cb40d2852f0b02027c56ec763100925c6369897092ef0ce44bb4adb86b20acc11d826b04461b641c1812107aa025402d8339052d2b66078811d023605441ea8ad780b6025256ac5050a0e1c2c21e4ad38dd6171c372480386c2200a568c05d095a02ea45bc6eb116d2b1613b800e93b3014c05d49878b7a1b3a467c5710ae61f9c3ae87750ec2205e2df86ce82ef1bac2f6411b86c2131408d817701b120561af83a88267056c0a885130265183636b86e309dd182630486d90c19204e0bc800e901b0adc239480386be003a11bc7510eb21e7c3f0865d046d1ff633684728ff30f4446747f58e062b123e5c03313b11f263e587c88f7b1f2c3de47b38f961eca3d7c7cb0f5d1e9e3e587a68f3b1f2c3ce47938f961e4a3c5c7cb0f151e0e3e587828edf1f2c3b747698f961da225fc803097d11ae401846a811b200c04640079006001a3cdc8030f351d6e406875a8fa320343e847a3901a1e8a3f2c8130fc91eae40987aa8f43204c3d0478790261e1a3bfc8130efd1f6640987d88fe7205c4c34755902e1d523f8c8170ff11f0640b87c08efb205c3be476d902e1db23b8c8150ee11fbe40a87fc8fab20543ea44bf8fe612fa3f2c7ef097d1de63fa84be8eeb1fc425f446b8fca11aa046c77901191dc63b8808c8ebf1dd404640078ebe001a3adc75b000d22f638188bc91b7185c46d49a78e16269a52ec63914b917a631585e8959f130c2a249b18a3e26c24d6c6131359265e1a7899692cb18d44b2493b8c6624ea52fc62f14bd273637589cc939f1ba44e748ed861223b2328c30d0ca12b362dd85f8959728bc3964ac98b1a16ca563c70b08721812562c4b5021a13e251ac43914692b0e3c487778eee0232162c4b90d9d033e1e583cd139201dc0cc819d019e03fc0bf800b006211c41624ac1821a0db248dc46b12361ffa3aac755000d0b1616282ea957f014c14b4abd8e222ada55dc25d05192ae604e8290956f15543944ab5880e11224a4c4070bbd02d605a8948956717241114ab18d961762557c58d095214542d74aad86820cbc04a4aab82ca0e7a477c05d11dd2aa615a82228eaf059400387570f1d2a9e2b687448fbf11ac34887df102e2022552c521095216c23dcc7b9101a1e62551c1250a092a8633c85ee953f15fc2bc891c953b134c26a4a9b8d361ac23cac79501192a6608189e4842f095410b4a978d12183a54ac08d03c21e563b888150f292a4e33c82430bdd142e048808f07d1141628286db0a152a4638584390a152a3e3a987cc8eef) (ReplayFast.packedGroup 6 0x195c11488d09877037c0738754987303dc2744c378a9230d638a872c9867077c48e4c318646077c1fc4c2f8aea15bc48e493b8ada24ea616c6c30bad30ae60e85d6985313140074c27804a00c414e4c2581e603ec0074c2383a223c2610c0bf0229307e2838383061e07041f24c1d8d861ca260dc4010bad30661dc83f0982f142428181bf019a04b25ffc505038229123b5cbff0bc901be3b8876b00dd303638c8c0c982b12d427b4c1393320da2608c4c109cd303e3a387191611303638d891c98171f041e04c098d9217da603c5cb0dc9301607c84ed0052055a601c41b136530060868a2b0d9a13e235fc6cd0d7e12125ffc035084d2ff621885f697f707741fb4bf986860ffa576c31d15d927ae21889ea927724ec3a74bf78b8a182a5fac1030ada2b525f9c6e309d52fc60e583f297df0ebc4284bed82b2055c0f98100892712842494beb8612087c1604333868e0cca5f4c71d11012f9e2198be58fb21f82531c13914c6169a5f1c25b12392f860d8812c97bf12a42344bdd89ce2f6e2758bd9806610a25ebc03d01c604fa5eac6c70e85079632c81e4978b12ec25e88d097671c3c092891697430af41114b2d86b60d74007457b8fc215ec3af4af18216041c46b4ac986a20d4c3aa4ac5821a0dba4f5c61d13d61b2c47449eb8e0227aa545c341094e2a2a555c6eb0832271c2f549fb8b1a23fa4e3c6d30dbe13b24e0c25d051d24ee34485f6915f1bec2b9874091371bec27b8b2d0e81224618f8a2c90e3197c46c486d862209ea40bc5d70d9213523cfc39b018a190e1cc839b0c8605943c987e68c8b03940e789fc8697153439642cf8c8a1b3a034c06910a1033e33b866908e501a6067806910ae206c38b861b0c4a188430882cf0f3e217440b834b0e56215442f885b0caa12a435785b5138e1a242b6874110c50d2e30886f110da0f3c1a548178766211442a893b10b51e7e38b885510be224c42e85c50f3e1c5c55b8797104a15541d98845067e19e454d8863178a2eec332847f08f6135426e8a830b56169425980db01ce21640ed856d033a065c578870b13ba10e4286807b01aa2b14427479f8de21bd4431881710b10b3e3cb87170c3618943108bc113822174167872b0e5a2154429885b090615345da8b5d16be24743b187730c7e190c3ed88050f1a2ec455584350b06218c27b8ac910b10b3e30886f1059e0d2e44d88ae859f1bd4308879f059e0d2c33c88710d361abc2548ba1112127065e088a291371bbc37886f513f6226c45585c50952145421c86051382117c34a841708e52eb62b18a668697184437a82cf0f3e0d2c438c8411592229a1a5c34b0cee19a45d08891138a162423942cf8dee220c43882cf10cd2e6e1d98a66961b036c49348ad8d121d021a5c7050b8a1a6c30386af0d6212bc182834a91471c5c449c5550e59205e21c8a488f3f228c44988ad059f10e453240cf819e21420f2c5bd11b1033e40d885700d2205c1f58717019e1cb42aa885b03ca1e7c42241e58e2e1cb42af854d0aaa1cac3cb865f0cb6079406f80e7059d1e7e19f83ff07220f3c43186f10f3d033e0348797102e0ecc4228825067e0ffc0678390902f215c5e087170f2e1cb439588530a9a157c5da8b5d16be2474320864317651dbe0d181ab0b4d06860d083f285bb0d5440b42cf8fc20b3c021831f17350b3e3b782dc83cb1f845d681e5013e010c5ca829102760b3c1168b0d0eb123ee1ab82c490df0c0417e828a8f2f1c5c1da88fa83cb1fcc5d6886f0f2e13640f286cd034306841cd486f8fe61e5c5d6886f007a07940d1813a90df1fcc3a98bad0f2e1f340f2886f08252f4e17e87de975316f42eb49ed8b821b3a47bc34f13d921d61a7810906d521be4f281a313f921b637b86f3175221d4437886d10e2110447b47518d9217ea11cc75104712f4634b874e8edf1f843b780df01ce1d641aa82a707311dbe3f38bad0346068409d839d073600f415383570ec10b763f3879d0ede1f843b181e5062e2eb406f80e705ba1d625d6c13f027227f45d64bcf8fc216fc3ac4bb397661ddc3c88aab0d9e0d5c0b2839c95571b3425c8aaa979b15545334bcb8c5a2f2638685cd04ee181a5e3c34f07411eee31f891c86531dcc04687550f760ca45ca4bc58de21c5c31f87429787046409e4bc1875e214a5dfc34f11d12ef63dd83288ccb1994403c46b100d2eee2b88a58961b0d5c5864bb9896e13525dbc68d0e852ed619181d907f12ece360839897631bc43a147e38392042409e45678fc6159a5d6c03d0fce1d4c3c587cd0826136449386cd0d7e12e45d68119175f069c1cd4bad808600f42424bab809211325d4c6f7110621d44368ac910cd2e9e4fe813f09ba00f42094b898b7e2e224ffc6550e4e27fc2f64ba58b8a18a42f3406980d220ca5d1c045027d262e385898a8f3f27243a2856d11c112161b48aef06d508e63cf823885bf17242f642dd844e0a9c16f82dd090a01ba5d0c58d11c229da5cfc03d04620a425cec07b006d2e6e3ac8b958522082c1474b7183a204e2034c06910c12d9e03f8492961b03141cf4afd8d12194a034c857103601a442842e58dce0b8633a873280d30b945ca86f100d2039c06f871d0e7219545c9866b0cf619f423988450a5a08bc2ef84d30bb2103420385bd16e101a639c86550cfa2e4c42282e10762))) (q (q (ReplayFast.packedGroup 6 0x1aba6c5c103027929263168a489b130d6437248b58cf6128435748ab916a1bfc4554d87843209ea6c2c69b0c0d360e0ee813c900b20142c24c439886140a6c0c5ab0a5e1612473c2430b8a239a6bbc4c11aed35fe2e28679131935f64cf85069af731fc4ed40298ada1d1a012c241053600a401284e8936b18c421c89b493a718ac4e94cbf89ce00cc2754bd989ce13ac4ad8bd893a7171463f89d3197d35e605980b9053d35de28888b69aeb131c6724937818a059449b811880c702bc0314ce78b96339a6b9c41909d135c62d384790b5135be26483769adb0d641c14d6b8ec21f6a3d2c0070f4a08d26b4c43109ed359e20085de9acb1594398418d8eb61e040764067831a061c2d340238326008c0334d6398761fda5b1c18716c535861a783689abf15cc48a4d5d843e09ea6adc55d1ab30ef45334d5798761dca6aac6d10705354e08e83829aa3096c1474d4f8db2088a579caf30c1d0dde0b8837701b135360ef87629a97101c5374d4984ba0d9a680c2411a01351e32f89ac9a8b144c47f4d438da21cd26a0c1030a1934fe08183669a7b1c5c1d9872a9a770c8448e4d398fe60c6469bc3210ee534d639e83e69a670d4c082836c95cb0d3c5724d31996234be1ea80949a5b1554398498190ba1884419436f860a09fa1b3c36f0d820d9a40ac00b13020acc40a8d2110b934ae1eb8aad0566002c4c088151a2134a637d88588d7b1b2c35e83689a4f16d442d4d2584da2982691c2f105d6195411285d89a4308fc68b82f29a3f0d7c15983a90372205400589811a3b2ab468849f5847e1a144fa4d1b8e2225e268ccd1907ed345e3388d169a33077440d48158566002c4c0835f00fe01dc239894b130a173c40a81b913220f9c63d831305d2194a57fcaff0e75345e3428472928f011c4a3498182ea200c4c04b0181be2c0268acbe70bed344e211860c9573028c55c448b8d6e122c3584d118ffa0bc2687c56d14b1343634b86b49a17187c684c40718e9341e0ba81989a0b19ac39c4d0382da064a680c07b05e933fe046880e99fb19a42f34cfb855e0baa67cc0bf027933de335847299eb04f409f8cf3817e0462678c7770f120462677c61710e133b632e85590e6133ae3888c7713521cb432e8549123933a6658822306160f92026c04d0ed21f6a3cac79503c52b9e4cc88e894c30d7c2e6823b14c1188e3118ae699a30ea40e08cd0967b094c59e47fd8cfe1ff2673c2b70cda1a543294ce582ea1512671c6eb138e1792670c6e90e65337e1c5805b02a133760218c46997b01144a34c558da6315256dc33b15b526be38789ae8197037c0654ba18b9e2e82659c6fb196522ee38188ba98031c0c6004ac58e062b1256cc38915b1302637f8c0898ab1b7c65e4adb8c4e31524f0c38915b5274e4e989e0935f14644d74a43876a290a66dc3b310a1277631489dc99b31c541a540cb86a6032a55fc339157d283630a8a0c994318dc6504c9d8c6e3272629c70718a5282e3878a0a9437171450d4ba186be2e8259ac5c5166929a633b8a6894271c3c5094cb98e1e32e262fc62d18bd318633a8c6096671b9c599411b81e2046a66bc6d906160c4c3294cd583be1d7a5efc52117bd334e10f827c99a30c2c1f34ccf8206070c0aa4b1f8b76185458f4ccd815e019a665c2b70751332620c84ec96e304345b84c4184ba3102663c1c10a7e166229dc3c50752086c160417982f20d8400684710a760ea2604cc0909f5331636c86d10bcd2fde139870d17ed330e1a18c92957f090455f4be78ae615c45f349d38c6e274a660c0f3001d2fde3158bf6997f320c032829c997b139c2758033019a003a029c34300a60a8265dc0e5140d2c3e30a8b0e99731324094850c996f126c0ef85aa945318542dd8a28996b101420588d0996715cc4bc86c509ed32c60de8382995f1c443a04cad8552192a62bc3ff07a2315a266c4cd0dc932ae0398192995307442ae85aa804f0a64013829e994f0ce40298ca584820a823a8c75109f5328e25684629943016420e8462825f21841d9884481ab03540974c9f8df21a3c3a14c9d80b2326e12282a099330ee44aa4c97891a10b229dc30b058105a629d816896871bf45a18772992b01841504c9380be0a820dbc1dd13f904be0db812e992303dc28f84e8991f0d6c13b8382991b05540128158991700a42164c898ac62872643c35b001d3216004800d0499320e14c80b1053932063888a4094270d745094c7f848a08f40074c7d8de21d1263dc30b061e088a63cca2f0e5131de38986570e5531d626c86c90bad152e2a585710b4d2f3e2de8bce98e70d0c4e44c71823a24ca61ac1250e1e144c48b45518aa230d2637c187031a16aa636c54b0ae216924acc38912b131ae07c800e98d30e24090815898cf056c0d8815698cb1eac3af4c6385fa0bec2fc4c618c4e171437385e498af07e462b4c5f8d2a172c5634c5d8d2a172c3034c5b885e305262cc6e90e6d315e0f4809493bb17144ee886d158d31562e28679048617a42f382f5005e1bac24784268fbb2a2462887dc94cb189c5324c2d985a1caa5d9c4391765314e2c6874e931b1bac4c64c518d361c140e0874e989f027404c85a8989b05bc2a24c4b86761ac2624c7130cb61caa623c1db0279311612c825511ad310e0df812c98831c04086843106da30fe36684fa987b) (ReplayFast.packedGroup 6 0xd6428682e98ada09f61a6874480eb1c3c03a838300460c3c13e822119a6146421e82e906ee0f940e0850d0daa29ea174c70f0a3210f41d4899f0a1a1b5439b40758046146421e870f0296053403a86e306ba0d6c1ac850d06ee37744cf8e03032501d6419814b0046146421e8baf00ea0ba46ee870f07ae2274159868307510ba603a814d0296008c28c843d0e1e23541bb8e0905d12cce344874694f71b942638afe85d31c3c0ce82e914f60f940dc819694f731ec36f8e0685d30ba439d48d5887a1c3c68f8e09043b0f5c387837507aa025410e8ba1032e05d446a819c843b092c10e86e5098e067459988d580f211ca03ac14b0046146421e8baf029e2104289870f1b9a003c6ee80750daa1434412856d03ae169c2ab88568d07267c46a817a80eb0f5c1ea889d012a01d453d80370d061094343c6870e651a0e3418e0d955a0bd253dc89d044a091c412885710aa29ec42e489d913a382e4228e05876e20926e6c14b0046146421e8baf1b9a3812704c6d51c0f14344cf81969c0b05340a5819d06ee380e03d800e9b9b10f45d78dcc9c030c4c4d54dff8ae62cc253dc5571be522761f883f3063a075c411487d8e22296468d887d113a0ebc44940238046216a530c38904e61c341db83ad108a214453083591ada34c408e8abf001d008e011838904e61c344318a7b071209cc38681251426323c007862f004d29ee42c8573164225e442886c514f635b26fec57316622c840818d6d10a1008e429802310b5287e1f987db838a074c3af40238be20d8c09a80230882146428f886310b2215c2b98dfb166210d43eb87db0fb21e2c6fe8a1f0b4e35c42a387f29bfb1c644bc4a2183ae0fe46b885a9064628826fdc573182937e62b9897919662a0c2d287190e3610d423b8be4943f12d40e58c2112f22cdc5b587190fc1008e0118a1f1bef218c6fac861104a37be2ae83bb14cd37764288b831049376e4168b211051287e0118833104a376c42283b7063a287a6edca0710ae37563748940940f215431281d710c6155c65b85a70aee295c5038b5b10b9281e2ab8a071be6038407482290eb1295e3af831b07ed22064548b211101008e52b802310c6218442b85131097346c42c484790962c844234a5790c6008c52b885110ae144c59088589adf2c8441f4a5780460f5c52b8856972320f452bc5130dd2166c39d866b0cf6377c239437790662e44428402390c6133c2918125004635bc6f78a570047008c1bb86e70e1a133c29181250daa17c442a88511302217438e84070e8a1d0c2b68571134214342178449092e168c5e983f686ef1c342678523024a1b5c6ea8d6f0dce1b5c36983771a3e092c6ed4377824a0ddc0a88ddd132137660b8800e86ef1b5436b83771b9b003c6ec89908047133c2918125004635be0a580ef01ea003c647c70d191d008e0118a571bdd301e43083b91089295e6f58861077213fe4c88a571089008e26785230e1a35bc01185cd06b609dc37284ff0c1e1a243a1834d8e3a2142011c023029a133c29181250e1a0d341ae84c9180e03640b98473033a124439d43ab90a20eac422434d9ade133c291870d1bce20cc6e6834d001e21444f9899b07e22114151831500f619f41784dcd89e617c45ae8df51b36217442a8851080e1c745a2874507e20fcc04f85a31b9937d62e286e5098e1a06340873a9baf01f40ce4d6f8046053426785230e1a0d646b78dd70b9a347c6ed86e5049613fc3138dae9baf375c0074df3880e2a745014dd79bae26426b7c3591add37c620484d48a03072c2d340238a02008c1ac8def9bd637b65f788609bd72f344304023899e148c09280229bd301440074501899e148c092870d00461b8c1ac85011bcf21441d58de592822112280c83310aa133c291862510a21c743a283f30ada168c0e185010a1909e66308675084e00d450d40238e1a378c1c1815104f209dc6f283e5011e06e40114de587ae02546eec051014e37740074de38292374a6f0c0ef1b61377e2618ce49bbb05c40c94ddb84ee088c1d281969bb307cc6ebc073033937560a68dd383e613c25d7c4c9025203644cf8cb88f3f2ebc3cf4d7d86ba13240948d7d01b136be2e68dae9233003448c4d299a52218a280c42f0a02113401c81509ba305c406c4dcf88961d240254c05824a144c602800e9b9b1dec2244dcb81ea01440f981529b9310043598495089126ce37589b29b8f002c2134dc5871209cc0138b2d070526ce21189b29b8712b45444dc186921ae26dfc423048e05da6dec1ff03da0252625c62f18952e7607a8b9c9b77144c4bf4ad782aa056c0918ad69b7307cc04a4db782460f8a6dac6bb1125230e19988c291df0d040f988ee9b671abc6c7c0b90d611146532867518c210ec2288d8e9b6303d40074daf84ee182a4b0c26b12c1081e04882069b5b01440ad4c2780ba309a6d5c05d0129309e0f9815a804f01541c482730706009c61380b502a136a602a8c8d02ae02d401882969b4f18fc5e948ab91561be437d88a69357183c4d586069b4b18bc34d8608926f069c49b45ed8cde17b2013c273004e2cb26d1c17508e5368623e84489b3f19542eb4d9d9b2a17aa6cdc6250c4222526ccc47f0ab21ca26cbc49d0b49365620f84729b2717243724685883e1a142f74d918d36314a48cc2771231363e34d8d8d8c5a)) (q (ReplayFast.packedGroup 6 0x13e436289788497051442b80230496218457c8e2f10b12be638784c11a1e141a125c833028a215c011897d1c0e092a518c6e90dc92626388857314ce15642a48c9f195e2fc4345891d03be0fe4418c0a30b510ba63758cc884970f5401188590ae617c41eb883112f232cc3a38dab0e321c6c6b781c302a50516429824b028a036c01182e91066214438e89f316421d1442288590ada1c3c28386d5096628c44a0886085d320cc125814501b6008c09a898905d2209442c8557122a1c3c4ca84d69313051406d85f100460d8c09a80f501de003c68f8845063a262442c8e0d174129164308c0717992626387861b166e0f5c52283f7085e072c0ef89890d861b1438c85fb16d62f8a4c4c7450ada387428384b316d5092e125885288b712cc3628457954e141a174c57309e617c448a8c7b1041092e1258573166237ec1b18135151a20ca125c85900461c3c09288330c36092c41281d70aae24542a585ab0ada141c28284b3085e135c26a80e101d211dc51985fb0bee095c34588d08497008c09288330e1e35f42f88a0b0496079c0a9803900ae003c22b800f05d21c3c1ba83d70382214428389f30dbe211411182b515f201fc0ce44578c360894146829104b60c8c18e83d7108a214411f871d10ba1d0c3a2892b0d161034584424b804617c450581250e1e2914125845703e6262404a445782a6116c6d58457060e38e2125c023024a20cc30d870f148a17c450582251c76054c0e181f3012a0bdc1258d2f10a21c744f987430e8a0fdc1f988450d121a2c18a83231bda2c2433e855308ab1acc24a85aa849710bc419861b08aa248431985bb0bee1a241254e3b8072116c6d5845705220c5471cc3130d6d0ba638786e306b20ba42834989838602d418583d507e60eac4c48dec8497089412589ad155a195435a4b798ae22de22f5c5bb0c2617ea22cc5ef0bd6345c2ca84589417049421e8a0b198e1412011c02310c538de40486929c6b12f405f84fa9c67082c2fd4e31847625dc14b4e2f8ae62962103c1b3040e0f92716c3ad104938ae02a8dff06560904714c26f052d008e011885a9c4f0fcc1f8809f06321e52712c333193901d66f180749c471d543d482648047008c4294e2189ee387e36287449bff015407a8de302a201d60f38094804701d470f8075004637fc5a6ce1710bd21ee5a687450d8a1c7427c887a9c3f147c42b4e198a26216270bc85510b238562188cb29bff144c42b4de380b607cc0a84ddb83ce36e24dfca5910c101d603a8103137e14646ff8858994737fc4534075937e146403a8a7b94f62ebe0eb882494f721642b98bae86fb028c1fb407580ea26fc030838906fa054407780f514f618e4007896904d60c5414e823b07560fc253dc075071226fc030837d02a203d407783d507ae385c52e809486fb29ec03a89bf00c20e240f981e706fa34bc31c8ca294f726fc28c8075004629ec1ac8de310b215cc48a8dda9bc70d6c1ae807500c20e246f18db102a1378e03a80610712079c31c835906f2328e1f28307053d29ee28c843f00c20e241c1826b061e29ec42c85731bc6054406d89151bb60f5c04a8927080218e46514de38ae6070c5d7ce190b4d29ee6f18a7a937f133c0118075137e2ebc06d8523024a1c3c21e8e151c32135a70ac4b30d8a2a9c2864baf804601d44df84cf0a460494387843d07122ebc371835d06b614342b68e191c2938763a18c9f0d162c22643c6c30e7e17e25d7c0750712133c29181250e1e0e0c1358253004610f45d789bf001e01540a881c309e2025c42f88550c32321c70cc5571049321e2d385ab0ada15c42bb84970a1a12cc26a84430bf617f42e088d4937f133c2918125071226fc07780f5190e1c3c1c18e1784d6003a4dfc4cf0a46049421e8e191c2e0d741ad800f071201544df815090ff21fc70dc71d0e8938562d381c31c293866092870f1c2e1b8c1ae835b06b2143400783ab133e01ec0cd4e17824a1c3c1c483831bc62ebc1358e1582a201540074e0d886237ea6fbc5a107e52c8e33c8e0c93db2c8c6b6407590a601d442d484b87e20fcc191879480eb01d46fb80750046218c430884b10be21843888c9f030204d438781250a26146442b843d10aa2f342aa8bef180e32dc68f8a590ada15c42bb850d19721dcc259800f0efa28c426a801101d6100c06089ed123930ce6248c331445384e60686ce80eb01d44294e118f120452707c1e7032501d642d886300ea0494081802310be21642b984fd166210c442b851f10a901d603a885a943f2d7450f4e0981321e5203ac07510c5373642c88479642214203ac833108e01d401181351b9a147c42c88318ae625e465987470e321c6c6b781d7106210c44154dcd90ae31ee42c8dfb10be15cc5988363151b12d42b989790e8e1c6438d868f151a35ba423c07518f637544198e071b9a211a703c6e901ee1cec523866b10b215cc4bc8cb30e8e1c6438d8d6f0386368e6d181969adf0fdc6b88683063610c43ef48379ade20da701c6d112812a360e581df151937364f9885098f701d4291844100460d8c09a883310ae2e8642c89790ae612d438c871b0e8e2cc434181cb03be2a34347885e951b30343bb8b6b0f12308253dcde102a12356347891c8d070fdc6b885a906462caa1bbc171151a025203ac0230e1e146421e80750dc6) (ReplayFast.packedGroup 6 0x178402d89911b991786080822110b215cc2f081031662215a2f0c101044205141c480230bc2373243bc10104420514011887710fe040c090889700b621ea44bc87f0242040c07b838902b607cc43dc09507aa21ea43fc0f70712055c0aa8de300aa2cb42784877871221642b9885f10ae218453d8bcd10aa2fbc603806107aa347c43b8de10242309c04a4877871225346f0815684430514011870f044237d213ec93318d50406429827d020117ae3158c7f12b109f60118145040f081c42c85730bd60d6413e45eb84e61c341c48383196204742f5805500b6003c04a85cd1c0117ae1c4870d04e632c4461420784e61c341c48125142625346d4800e8203040437386e90da21b5c0a283890046081c42e897d024a26241c1842f04a617aa103c1010da20514011822110b215cc21f86e907122c8443b806110fe040c0908b3110f20f54103809490ff1b4436b8dd302b121de5908b970ae61ba41c48877113e21fc44b8ca3080e040c1eb8b0d1a5d21de1c486e911623884081843110ee0f5c1ea80951bfe34bc02d80ef17d908861c48a0b01de2bfa080c22102021c3c21f81450046250c2b98825169a075c03088a4928725d4080438180c2106431b846484430404110870f1b9a0514030838912860f5c1c0863906660a7a110c70f044127b607b84ea928705141c480230bc122c659884fd0862223a2f0c3d702b20f546dc4101828a008c4f680610bc2040421f8859104a15cc0eb88a58b52125431c8466840f18e44d74101828a0e242f08125004627b40308159040e094c0808989085e17ae2f5885e840f35b410345e1828a27b403081010ba20e2401188b115fe178407b8c391baa309c633815b09d625c420d8415012a1b8c261800f04de0f542398ce9016a0c2c18982251286194c30886551ace30e22f0c38900c222c442c88570ae637f4598826b04de040c6ff800e8443217c42a8af910b104060a28023114a27b4080843f10ba01841c4863712c2119c232841d001e2cb408e8159016e13c2080c3890046282c42e838900c204940ac8207016a040464e89330441040631b838900c204940ac835909e202d405b8c9d054211a408085e101a61b924f6c023087a26245a648a5828a008c45289ed10b92bfe1c48125141625346d849ed87120184458863712c2003c07a8c671c4922c608e80ef02ad2296011843d131227b445288b1112a2be62b98a7b886238824f6c023028a10f44c48dcd0c6a0e241ea83d7012a0ccc02d81f312d20a840ac8245023a003a4d7c4ad08cd26260928bfe82a70eec5d6414590b6214c0a98145131237b46648deb133f209407b885693133324125897b81ee2092125ccc9104a03d40778857001e347c522414582a638f41258153028a25ec4beca7b10ad25ee42b80f501de217c42c85730e1a37ec217800f0b9a09dc599860e8497054c0a2870f049603e407884c1165a003c518845b8b9a217a125c857024a1c3c0a980db028a008c42f824b10aa116c26c8407043b0b9442e41539066054c6e6815300461c3c092821d1bda37ac42b84c1137e141a10ec153024a1c3c01188510e3a27cc3a288450ada141c36a894082a705140a981d70046332410e8573122a215c3748be309d6288c26184ff95fe211210ec85f10b21c34092821d12fa215a10ec9150aae15b42838a910966215426a8401080e318442e4153904a087471c84f30ae6008c7038857133a040c4c881f302a6029c0ce421d843a2092125c125135e331c548421d86b20514011885f10b21c340928d7d04960874430897b17e22d744d48a670a92120c61984fe92f70f546038d2b001e01ec6e5809508b305b4707421d86b20f5c38781251afa0f5404a81f302a6029c0288193001e267c68f85070daa08720a2c85b10a627b422c8145004625ec07c89891b9928861d6885093131c3c09284c1165a307a4bdc9ed08b205140118a2112f637b442c898910c125ee4bd86d7049528864f6845900461ba44bd8dcc93db116451080f7028a17c40118e3f1c1a0d643878125098235b44f6850704ea334c57c4e3f9442116471ec0f70dd2220446fc8df104908861ac870f024a13046b6800f044228c2677c5bb19dd377620c863308bd28860a28a211bb9383642c8861104a0eec4c44ddd80460d641258e3a944320cc0a283590046092c22c8e0710b215cc6ee8b5d17e2209470a8a209bbb05141ac80230496116470386e911032f8c4124459910238340a28dcd004604943878bff0be210f421781250e1e377407a80ef001e2cb41c1885110660c3c1298221043227cc30d83e5108a17ec0f385bb02b2248442e845308b1220642b80230be205144408363026a21644198573133a2a346fd48818e1e04945ff89ed1ada10f4006800b04ea0f5c04a8dab17d921f643e88809c77216471ccd1b10c138360a280231c1a17c401188511642282c42c4e0d90ae0d6412588590ae6267448a8103104a05540f38d2e94170494505824b02ae015c5964d2f82ae05541ea80af0129092e387812502ae055405784f0828b214c0a2824b1a5e215c07b8ddc9a5f092c0a2802310ae214459088590e1e0494260897b0a0e1ba44dfc56d137d092e0a28857049603dc4128c7b199337bc4304c7b8dd2237c5f1c3b71bc92e8633e884495f3267c1d4424b8496040c09288590ae6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e143c4877d0eee03ac180801d186501d6120805500f600dc03a8942829b1d843ad87550f12045c04580870ede2d0c38c8b1a80eb053403a8425065627ba505c61f14152cce1218cc496530cac67d4afb83ae0edc1f9424b8496216a1bfc61b09ea0dfa579c0f118d52b365fa87448497092c429417b82f60ea22e6c5cd06be28c250ac1d712ff0eec1f9424b849620ca43dc57318fa1b1c36287190e360da445e84f70e8e16a418085f509331a443ef881109321d8a13cc36b06d2328c089825915f5092e41b824b026a21ec42c85731651092e419897f049609e40118a1495630dac5fa8a58942b213c6648a1495230a144164a15826a21ec260882510c2217c3858a151302281c6038bef14b2209c68f856d0aee003c2f085030a0e004442a842f0206251c1b3836b06a6311250ac0f709821bac275497f849609e463d897f1049199e23d866690f713d443d4a078e22299c6fb8c7c937f30343a1493d896a12e408b417b837205ea458c0ef06c205c41d482af17c6065a453c66b160520d61b08171199611ca403c25d1599092e42980230496075c4038835107a155c1fb83f3122a16ac1db88a58aee21f444ec2fb05fa21fe5ea836890fb028c3da48078496332413c824b106e04d442b8181113a24542b6857310b221ec42f85e1140d092e12588248e7f16ec30985711256101c206873f0e863874345880710ef077c19083f68e7f1c6439f8d1490d710bc2fd4465927a00d42324869846222c2416c6c70d960d441a98ab10e86176c31f8cb48bc310e4548810315e5100e65b88a50ee60dac56486cd1be1092e419840300460e3413c88570bc221f442c824b0ae62cc4667882c8bc320dc2018023026a17841728d9b10aa216442e8b330ae625e4434887e902b0c041b445e1804604d42208a15169a21ec4534403906621dc41b80230806215c09a84f310f609e42f0885f08722bcc08189bf152117866cd885510c221ac42e4403826a13cc43d885708061744522886110be2f344ee88151bd9100e27981350bc21c2c2e288550c4a100a2f0c8410bc121de43b8832952f1e1408b4877906e13cc13c813510f621dc42f870b08722bcc0818a9112ae15b436f89990e8e2a5c1b44af38e160d9c1b582530d8e26643a1856d0d122bca5d6ca91198e255a43bc83705ca215c09a88551b3613cc43d8876828b015c0a24807935a24ac2068667900e199a413c0ef04411a0e3a287470d8a1c6438d868f0d06072c5d6427990b6214c4198023184e144c28f827919a6209a416c5731059334e42c857303ae20b663e86c50e321c6c27b8d6f0e8d209e4138821105a20ac2b989eb165322f4659897913321d1c38c871b16520da2613cc2710b5328e19181d307ed318618e83b707e1309e4298c27106530e60e58d4c984f09e46fa8279184d30ce5368742984f008c09a8c2709e6148c2208b4d10ad309e44e88590a32215c5038824906f008c427427990b609e441b8b919c723862594c2591266077c6b7483784f203dc28984cf165220dc5c881e702da065a594c2790a261ba442c857305ca260442e8c7d0d862504594873a983f00bc214427984f2216a505c92b141509e613c883284430d8408f822097ff1c4463e486b8aaa2cca13cc85310d609e442b851914292c366b58434942b11042f8897510b109e613c885680531a24014427984f2189442a4279804621ac42785230e1609e43698b0d0dda100e2e88a4510aa21841638711156e29643a185710d1218fc33284970806189c50a8448961b17c4373885510ef217443b84759616211213cc86b04f2060409a8a4510aa218416387110aaa2adc52c8743166619542b8863f10ba19943138a1b08ea2c344af4bed86c208825f1c1b307cd09e642a802310d6213c2f8827910ba21dc6f24b33880e37cc50184d5045208c425c889f8eb61e04075427990d6291c13c486b804604d459984410a3221ac5a68869113d2eb60ef8763181a2c6c2d28b9d88ee13525a6c86912e921ae43588a696672104011884f0a4613cc09a85e0961b091c21345e18bc2217a452ccb70ede1dcc3af88a50f0e000408b4aff863a306257cc40d1506120c2ef48d38e8e1d0c2bc86c70d861c641b585db0222103c469486d82ea065a10cc60b0c0a08644364ae781421e5227ac25d0c362b9c6a486bd09e90dfe12e88e915ce3524460835106a606ac34781170f0a1e241bf87549063027c4184877880e08bc0f28df30bb6154c2a386c30d7a21dc3a14a8d96321122505c4070bbe37cc2ed84830a8e1b0c2de85bf0d7a1f843a183010f56099a4c4c36906d60444622497d8d12094c30449759bf625e421a87190e3637e43eb85530fe5250e03d819c926731f43a3871915f522c620785da914b1d5456484b906d602fc26b48978aee15c420385db1be61b0c2de85530b421d0c3f983f710de0c8c3b9487f8d8e1c6438d85530e8e0da443bc2590fbd21a62b989791966266436288e909f22a34434486b826a21dc28c886b107e21ee30d85e090ef219c41d88410bc309744748d4911820d4c4cc868f0aee045c3c2878915920dfe3bb832316fd08862648dd08047008c4314207811e0f920a2c41d0203091c5ce402390b6214c0a28023040e04046fa81010442051401188770bc20dfc0308b4c86ff03dc1c4837f02ad17860808221028a) (ReplayFast.packedGroup 6 0x2240f1492d8caa26b244bc561081a1352440c639125921f625a8d688c8b074c54f40298052216a268c1d90ee508465728b3d0e8500a639e83eb004600a45a0881b0c8a07741f989bf136a039406f80e710fa1e942a984d1041e084444b86ce8c8b0fac39e8023103607745a0886100520894322889f104a0fdc4df8a0b062a0a241918845109e19f409f813d05ea037c03b8a07132222045a28850936b07741f989b5137f077447182d107ed21f643e89bf0b5526d60ee83f7027e26945a785570aa6225c3a2857713692d3e517887c96831cf41f580230e22155440d81dd15622d0443e4b4d805e109a5a0c5550e2207743a289b90e862fec0a485ab0c7e0c6c23d8b0880531cf41f5802894170c8c18d8a0a913f039c44f4b25855e344258ec24716452c4633c86b8948b13240948506805300a40118a4495870124312829095630ee44714a4590c21c442aa8a45156d21f6280887c948b206c0ee886110f6296438885ab08f605243a18d191c3a369a512c6c509b115a62b48a2e8ccf04fc33384dc941712144f686c71685282615183a093db2b2424249bf8d8a2e7444b49b5912e2df43da49758c661aca44bc71d0e321c6c1e087c90fcd1cfe12b8c3a8d07155c498813f0ccf005c027402990b627b4341883303ba225c41988550c72216c39183f705ca2174333885f12ea216439b86d3136a00a4563466787e62de44d6873f05aa16a43a3863f0ccd26d621c870b0da61b544da860b1316213c1298d3e912f216c0ee83f7112e0b9442e84070c3e176c50285bf0b7a039c06f8b1c912f0c5442d85010b56053465b8495092e21745c9863516b61acc4228689063226fa341c9ed10b61a0c322c1dd01ca155c59286451702357c48a813909ba2c0428085ab0966215452b88590ada040c23b87cf0fb21e1c4c58ba708660464588885e8d070a0c4f6885b0e46282c36986e710ba2604504855317f6225c341831b064621544ba885f10b218b45638689181e1d0a505c85b13da07741fb831d1bc928265808a0783ba169c2b985ab092a14045bc872307e62fec0a48315063a0c6c52b88450eee1dcc3c3867d0f221f140b283c10e3a1d0c34486b3140e04641a78b64940f18440ee8a09027a30ec0248b41124221524f6c0231035265633d8738912f101c44b85db0d861d12341c73f0d051fb63b18b090fda365a4a1c6890d65013e26e85ab027e02745ba8447093a013c3b487ec9163312469d434193220d0447948a584a600e414d489f807a04fa43ec87d0e85220644089790e86046417e8ac29103154c38c8c0d16360bf43c58b4f0e8d21ee38d88378ae21d12416cbf11a720fc2011c02310c517b65f88c491a760fc2125c0f9125108de0238c448047008c42d4221847609b414d421d8b8e17b2011c02310a501d6374893e8047087471d802300ea08745c8824b10c2213c50388611bde209407b871109820a0c1dc8bef180e088468f800f00220154120807b136600dc42e84010836215430f8c7d0ae22ac43a186cb06a20d4c41689a1046e175a10ec075043a21ec46f8075043a20da43dc6e9110220de37489ed0986178639d8a4719ed087610e80750a26008c427885903ae21ea10ec82500ea03dc2898023109e2164374887b1642070c428873b148e19ac6d1410197b6304203ac85700ea092c0118853022e213c080821d10b10406080884e822f054c4304101948a0a0c09a8861104a15545e6811717de1b341a988271a3e1354007889f08020154080885c80eb215c03a8852884b1a2c32544038c2628920a6c61f1be5045e10e85010292109457d88a480eb20dc03a872304960a0c0118135043a21640a682c71286155c701882516b6217408b835106a60d3c4cc88510b4222c41f9801116e60f0208bc85906d20dac081899516361e2c3d38a0b022e24f40028001017e08d426c840710aa100c2b6873f0bc1100e3a383010805282e04585770805265638c85bd18fa26543674943858e0a0c2808b5b10ba229436383530e86227c0eb887c914b05242808369084a075c1fb89430b5508762b988a5182505364228877049604d45a6821d0aa60b9442e8a0b06d20dac0a680bf0972043c26c8401175a217c3188a34975b16ec1318e12829b040c2798845175a217c130814d081e08cc4954a0b8d8e266470e856d0bc3178442f421d89e6211443b8afb026a14042128353113e0872212c369084a0daa44fc6cd06a2135c26a840f113d14062bb850090fb0fdc2d582fd10f9250e17d887c92670c8418c8ac3022d22962b9887b17ea22f46fd874703be10c4180893288072c6c3de8c3907ee20c4193414983be0fdc05185aa80eb215c4298837184e20dc5f182c704960a0c03a882503ae155c48a83f7114a16aa03ac51910aa13cc41b8be304960a0c011813516b621742038a0b0806214445880f51286052403a44038c3e101c38e8ae5168a31f43a1820b060226842018b191636113c4d287629163347c458800e97c720dc5f18c278a46110442c8bf58ae625d46fd8747133217d41b44be3906e14645a6c24b05ca13cc1418135169a211442a885d080e282c1158233029a12e405f84d8969b0dac4cc85710d96211442a885d105a187c20389ef8bae0b6416983f0905b215442e861f1059109621284d70d8a24f43a1878906021dda212c0bf022e)) (q (ReplayFast.packedGroup 6 0xdac1b4886904aa0f040d587c30f7e1d643f781110b010226378881f103609e4003859d109e043c14482850e46022436387190e3a0da412c869118162022044c6f10e8a15b440f859d000e206c13c884f0e460a1c3788621050a043c3868289080e02244d0857c8e1b096447b831b10de0da45bf83c104520d4c5b9457d8d22202c40488110fb21f0421b83c10e92265c5a58762821f1884378822f063a0a2c1fb829104b230cc7044007903e206c37886210b3a328c4278289000e1d0c3a386c70d861c6c1b5836910d206ac12c8777100226242c040078afa1bc43108ca30d8e1b0c38c836b06d221a412c82550d2220444078763021e001a2bec6f10afa1d142b6828790aa148425485ae84f309e4427870d10c102263788621080e1d0c4d08745051202245418af9090611e42eb844f050e1af2386c59d0de21884142828915fe1c3442a8a59168215b441181f715491c3637887110e862d6c52c840713420dfc378874301121c321bfc54d177102262bc857f0eba2f4c3ef879901120fda144c6f106fd0a163788b5d07e630cc42542798de2054c439837f051215f444c852109521bc43108153116615f444c862d11021b1c362871906d60da45b1810304a609541fb89a7050a22a413c88d291031bc43108153116615f444c862d19461d0c3a286890ada26d445484b50afe2d8c52b83f70fb20c5418d84350d6602345358655101e04445c486910eb2103c4d0457d8de218846518407030e0c6c2be86c70d862cec1b4457d8de218843a1874513421a444088763035615f41b58a9106cd0a26378815310e60dfc651859d16ba0fcc14481c3038a226404685210952203c2d8856d0e8a1d1c38c869085131bc41f8815310e60dfc144470d96b2022c3ef424f90ba206c08b881f0b3a287c1278833104a07dc4b78b0b10aa211430f84070e1a0eac39c8d050caa19ec2398c2718e91c361c486f107e20fcc71388c7033e2d2442f871d0e1a09cc4618b6510a1093e50f88330712289442a8521095218e4030888112ba31a45ef8cc7006a093a512c407030e28941f98b75876e11d2512c40710660e24378859d0386074c0e2818b10b21f6c28b81250f6a055417e80db144a1d0a3edc1c503a6101c30f88c706321f6c3bd87670892373c3f480e916e9287e3108a1f104a25bc5858855108a101c11785df1b63195439c4a1f98c211d2144c31b080e328c31083f3143e07143ec818b086e112422587e9051211ec60f418b880e28e40c48a82830f0fc41fb8187031613724b6c3f3038625b26d7c8a70d6936b631c86b6918f28341698b1e8f731d0c1f883f305fa027c5a481e3864e1ee40f14117822e206c40f859d10c236b438886f100d6231a6d6cb41180d207e378873d07d6008c014881e9b4f25544304b598fe62d643a24d979a3e2cf26bfcc9910c135f61b4836b04c609845164d6f8abe19926b5c3d5118930062b98c009abf10542394d5d8c9e0ea26a6c34f145534fe286890f0a8934ee4d48a67090614bc6d34d398a9234c6331865b0fcd34be03f8af49a5704f41fb810b06360c8c3f4c7710fd2127a68ac25306cd33f633b85e499f718fc2e085f6987f043461f42118dfa0842660ccc109d52b3638e8acd132d33a65ed84e8987f30fc5154cc1997e330266fc52f097613da669c5d508952d9e251867f16cd333e205844a92fb04345ea897d06cd332e2e38cfc891b2f6c214848d05dd092e20c8637129e092c5554cc98c6e2582663c639066625a2634c1ef18d125662118958973b0c8c5ce495981f213a247cc035001d2206290806111020e244ac88f9087d1d6e3ad8e10846f010411b4c9381f236b2321c4830c852d9602d8b64912b18643098894990f19742eb4a0982ba28225eac6fd17aa28aa635c515087911866d584609867068c5a486c706d506a60d481a713320daa613c0db10d922c618c88b08043038c0104c1f8c3e2522013c70d004d18ae386862a96cb0d6469846178e02185a48cc70d123128d63188a3493eb1bac4fa48b1877222c22f6c3b90bd9262638189888df71c445b240218816008227ac6fb09e930161ad8ce897b31ba45ec480789823012315c62b1b8901a614180688d771aec64346178c2e201a609c6fb1bf524661ad8918946b146451a412786ba049a43ec6ff10f9300e28f8c0294531bfc5144bb38a222eca26fc6eb09bd239e31388e6981f189c6bf4bf583fe337a4fac5c913e929163878a44843b1b9c10e4be38e1a36ba5edc48f183d2eb61848d5c94c3298442f44db8d92136a5d3c12b01292e760e983f895bf2b241b541cf839e039409c48c78e221d0c014859d118e0fc417e8ade918f299c2a6855f0e2229643a183f107e615fc17e88b1118d2e465a98b5112392df6386885e96cb1c6438d85698d8a15a2035c06b0e891ea63f987a896b7157c32e872893bf1c3c4ef48dd801e200c46e4a178da21b4c25a810d06ce285c27d4b4f8bae2ea42df86bd0fe61ea413344d1838e1342028c05101752d061dd8bef104a347c0fb8b3d9bc2282a57ac8c50331282e68f819d032e01ec6ec4a0780920a3a035cb5d07e60694425402180d608cc01f802082d718e419989bf04de0a62093c12702d603624dfc6390666324c04a49b58e162bd247cc63900c2148414e82a1060a0ccc47c812302b1264602d815a8113) (ReplayFast.packedGroup 6 0x12d409a83f30386336463b887316621bec09b8b6b1472231c58a87e08fb71ee40e7881f041a0fcc0e1853d0da6133c09a88730df610bc3ed885f1492149c5708a768fb7207c10687db110121ce267856d101d1f6e29e83d90dea0fc418a81cf07e6071c0e184cf026a1f6c1a5880f00d21d344398c630c221adc2578a76903f073c42c453d839e14f442c884f141e207a440cb9710c114f6507853c839f1ee4106858d1b22314c440869f037a040c04a81cf104a231447048818daa1b4444048c78de616ec30983f3038e07641f88c63078122ce0728c88913312b44fb488191021432106ca0f0419220663585068ad31c7c39085688fef131c2c98d3e841b1cdc10647f58e0630fa386c1b307c5083610688608b6b017c231420d8f7214f410685b50952233454445b587e62154267813503863644293843b10b2299442e8407124e16cc09b856d1661083610684a910be1bcc1f983f1038e076418a87db069616d439586550d7218443198c630e1916d638b83d910a1083642a885f0de618641f983f1038e1f6c1a58c6310e601242da820c8697336436185bb0b821cb46b7872a841b0fcc0ec81c719b2186443987730ebe01243c687870696279406f8c3b02ca095c146820d041e0f641cb885086970d8c08c83d9018e0d2c428453d8a7a1ee6471885a8a7b1674014853d10b20fcc1f88cd9038e07643fa884e8a7b20942c683f3038614f43fb858d1aea1ee462945b5838610c443e844d0ada12542da487387e60fc40e381d90fb61ed2425cc3b167d208e33b86330d5d1fde2c683eb18a61a5c34f83e3118a06e429e87f708e50d2e38b839b069624da40fc10d166228ac1b383f307e20d4417d81c703b207746b184d0901f271429385b28feb04343fa83670b060bec56e47f7898e15123edc60919b222c2305c60b10bd1efe43e88548f7712dc26b47b98d2e11ca3ccc22f05151e562c98d748ed72654239470d87822172126c33304991bee37a8c148c13157c265457d9236160a265c6630e610f0666c8c77123a157c1dbc65d0e61021e2b687f480531bc404383f107e6027c0e380290e22299c4d487430a9a157c17e87ba86831d8c698402980522182173c825050f282c4224269979e176a014c0870de200a42ce872304d20a1c428871d16be0fc41f9874308ea027c17e82e7054e355a143c269050d0a9e1aa82a7133509a604386f100522c2c13483f107e6027c0e181c7108a0c64391859d104a0b9c39c80db1a0a19ec6d142e78de21bec3fb8744850f28444284269810e283a126c05f0175034e134822281130dfc5e785db187a175a043c087076e11d40e94087849a021c37880290b3a209439b87391a0a1b5c36a867b08e605d467283a90ada0c2c3a288c50df6036c0cb4087810e02243788029099e20cc60386ed0de2218441280d30cda19fc239810f1a1e3392087c1751a3e0a1a069c71106761bc45d886891a02343c68f833b001e0f040698ce5106a2d9c251810f0855021e043824d9bda05b658583aa810f022404382830de22174412898108ea1ce439b8d05045e195433d86d508e6176467286c3154d021e4308c070112133c37686f1050600a44128d1f010e21540b6824d006201ec505819b03d623140ba8aad164905b668f86f1005229642b6816d0cda19fc239817519ca0a1e36f86e30db623741d4807b06162bd20b6c6f10e221d0c3448d1f00520a1c42f816d01b60f04007807b05ea0cbc55688c51a050a1e2548d8c82db1bc4388874314b2327c3458340810f1bc4388808910ba2d6c141898100521674203804906fe113c378871114b21d0c4d087f30fd61ffc24f808703b234ac2c040898e7a133c1f582e51bda301c0e9816d03c620cc1218089104905b637882e5180e37b4014873d07d6093c38888251a3e0a1c044885505ce189c42f8c9f14b21d0c345834101b60f04007807b163a05b40f5819287830d840b88a0b03f6258a1a0c6f1005216745c38b530eee2e44400855f143a2d82173c0490c4a19e43788aa10802113c2258495085e1d0c34486b3062a0a3c12985f50513182442f40899a3e19e43198aa1083a105c007883506c205c4265834101110a1e1728c071bda093c4128d1f0de21c4433c8029044a091c0078171050e1d0c344828910aa18940248ac3051a0c8c1f6889f027e04f406d8aef141635ac4274289895225d2143c2e7065e2bd2127c2e510c1078e4198c070c6a19e4121833b05ea2a840a9c48f1699045e3b585e680d7001c172886102a601ac0f1811680d71c44378881f0b3a01aa08bc81f0b3a1c440a9811683c7207c2ce87110de2054c1f883f306420c645a48794830f250c3a041178de21ee2087c6390d65001e42b885d049e1cf408b810f000e11d41f582c7104a0eac39b87390dae1b54682867b08e605d4044ccd119c9001e0878089049e001c40f859d030e1bc41f883f3013e078c61986c714aa1e520c3c10f0112207c2ce86f107e630cc713410f822e2dd4044824f000e043c12780071036207c2ce818712da21520c5c85f087221620c3c407030e0fcc0c587da850b0b1c6034279867621120f1c09f0e862d2417e81e283a70eec430410f8de20fc41f981d3038a22743da4089849e213a003c81b0de2207c2ce862104f21c8c003884f050a043c04487430e8e1b1c361871b0e3a))) (q (q (ReplayFast.packedGroup 6 0x217a48cc91910bd2446488885e95df370c42f48e79896217a461c8e710bd22ae461885e8be317c4455495f92be217a228c45110bd2bae5f1885e946b28d442f4027804e217a315c62b10bd26ae4d5885e86df17c41b74ae39af6217a570cc0f10bd274e4e9885e95bb339c42f498b9316217a56dcd2510bd2b1e56d885e8fbb1f7442f4abb958e217a4eec9dd10bd2abe62f885e954b317442f4a1b9436217a54dcc5110bd226e44d885e95232cd442f4a89974a217a53aca9b10bd29965e5885e94bf2f2442f4a5794be217a420c5f1108117a62f4885e94ab2a2442f49bb9376217a4e6c9cd10bd276e4ed885e92af255c42f427184e2217a300c60110bd09b6136885e84ef09dc42f44398872217a34ec69d10bd1a86350885e8d2b1a5442f427384e6217a301c60310bd1c16382885e8e171c2c42f47f98be21fe2317c62f10bd18c6318885e8c7717c431d46298c52217a316c62d10bd23b62f888ec84ff17c413f42818be20a02307c60f10bd181e303885e8c0b181442f45ff8bfe217a2e5c5cb10bd17162e2885e887f17c421f46a38be21a8a21ec5f10879189e313885e949319a435747bb868a18d435c454d8a9a1eea0c4c189027928f6145809b051928be0248aba8b0b012456182510b0a0a32513c9ad003e175a512c1db0b5501ae014806a91970ed44654a1f813211321c0c51f07010a86030838b0541285e28c8a7494230ffc19e894a940f0ffc4fdc349129527e61c5891a93db015464d416d84d605b24ecc4c113af144c275414f88c6053c22f49c58c6626324dac7150a921ca2408c691102215c42bb84990fbe15642d581db0ec524c632a89b88fdf158c1da8a668b0b0bec3bd44478aae1bdc072813f027224c459b8a2f0b4e26d4223809d0212005c23b84130f9a1fbc3b88753176e16124dac557144d26be63983fe8c870ee432f8c2c8a6b18844ca41838e2e0ebc1a786f706d60e6c0d083f30e561cb406285350306190a3d8c6fd069e1c44572825507421d0c32482ab0f62202434849a79a2e0b7a4cec72d1a721caa4cac65f045e275a4c4c4f909ee041c586497588621fd24b7c2d505b22b0a021c1db008616ac051829092db18b434a86b092bb105464849378b8a27e213ec0610a260e243878125129a09f40ab448f805e123c2164053848a014a493c4c9023e142248dc3ff03fe252a47dc1ff07fd23ce25e84bb178a32d46434019803202fc3ac48e18da228f2469c141019a2f82466c6f510b1231e38e8742918b1c5c367489f808a311a073c0e715d5222630e8a0691071c4c32b872890e712b435b484d875e212e38886f114b21d0c69d83f090931cac396848319f6199241aca5d14ed207e0728b70901f0e6417f874290031c146c247f789f213dc0898b168fc709ac71847db8c6a2c423dcc0c10d9d1ede4448849045e20e235fcc771892213234dc4c5098605fa165c7170e560e640d083f105f20b2c3da46678c6626ba011c2011b7a008a31ec6f5086218642fd458388fa175a0e3ccff0d2502c60588c070f7102c643085690162301c422884f1106167439e83f3038e076442c810d0bc61ddc3b188010b061cb43958d31097614bc27c45838d8a1c542c184f88bc70c6460c40b18e0e02c45578d910879165e33b86b88ad300a442b453d808a0292252c42f0fed0ce631c824308322a82193cd9519f90bce1398da482db08f414c40b18a1e27ea014c0290162218a09bc597189902c609b80b102da0f6409b80b105e6381423a42f3864e02c40ee87370daa0bcc42d432781622c2c1fb80b10e6e213c1938845063a20ca193c6d3026e0fdc05887230dee211444082d105aa26b460f885f10aa18bc50b818b14910bce39c863d114d073e67b8734816302c4430813707762092058c137016237b2087c43719a502c6058885b0ad20c9c058c861026e301c68f810f099e1bb436a83d90c7a073c19c800f106601ec25282470a7a0bac17989850162178c01b463d8b123392268c2d105aa1762087c10f10b613442b4c83307b207744308555026a213c37b8d1916aa227c2d5831b0d7e27b426a87eb0ee611dc24e80490fc51346087832790b60a0c43081dd026e301c68f82c707d604d41ed83d9130a0e3c42780971a32134406d80e7064e040c086885917da003c6538abf0c5e0a02193c6f706ce2b7c17d87b7064d13462aa8666821f218409b8c07021e0ce4419810f1a3e073c00783d9094a0f6c268453d855e13464628a0a894b004406d8033109e1bdc5c384850d7e0d4c1a884d716d61d842a687e70c7a2d9c23943399a3e073c007807b04822ca44628985048201ec19c88f313b22b8c32784a508e50fbe0cd80a9032d083660e85d8839f05c441a83db1a5d043e2c4810f19c904de014886311c6216c3ed881f0dea14f40e7820d0da21b4c2678135026e217c34d874f0ada0f7c1f780e5104a29dc4628ae10a4e316c52443ef8da21a6c3a7856d0dea1b4c60a8a39085e292442a41378fb6207c37a853d039e00a426781350c2616ec1ef83d909a203940738851104a29dc4628097101e15b44ce81370ad2318c1f745698b76184c37a84b502162bc43b1877305ba204438f87210fe61a4c20685f9041624aa268c53d103e1f6c1ec81cf10e6214437a86130b76238c25a8a1107e60fc42b48c6305ba23ec42584d090e7) (ReplayFast.packedGroup 6 0x316a26fc63709bd11ee23f847b0891340610081ef01291c3638385170e9e02dc38685b299ff1d3c386ca77130a0c4c3864bf786420c643af437781de26141ed83dd03e60dda136c45b04da2fda627c6e90dce001a606cd270b6612a42934c018ada16ca4fcc51b133312a42db49919322252a405c5c5051218146c38cc48ee312a43574765832e00ac0cc471b84da003a348c6910b4d1c0e2b585a689ef214424cc81b106627e4429443580c2147c0ad4111980215cc37b88bb12f21d1c4cc811302221b1438d87190d120da427b8253060210bc2fa8289093218442d284350ee202343818c0d0eca1eb423e844f046e012c0018266886b15cc37b89790e361d1c38c88bb022626641b483010d8a13dc2fa84990b4a094c344842f0512184421a8c4f089e11f43ef46918142169221ac57312f21d1c362871909ee10d43ec880b0d2120c62b9883093830c8c4e04b258946109a516c10d02121d7c51687d91649029e05680a708c51df605f81190f0a1df40764adf95922b7c1b4810504aa1d5226dc0e9081e136c43442178eb22f3c1148351042d2c161188b0499fb18043594cfb8c6e253a320c7130e56190431f8bfc99ef197c3984ce7886216ec203887d14d628a42fb874903560c044d081c699a718e4254846899a3285c092802309e1158601180948a9f187c20385d71a12177c5d486c90b7e006c07084d50ec2153c2b087e689bb158c26e4cc78c5e09cc5524c9b8602071a269c4d509ba12dc25c80e909a608ac4684c958fe638da648c11d01de378c09380948bd718ac08e85ea97fb18645fe4c8f83f60252644c5590a9217b261fc515187d31ce25786b698d716245cb4c69965616aa61fc4a90b1a30f41e88c3f0b61318e04b8a7a922715b4489858c98bf2724102882293ef0cec4fb4c5d876a154262dc58d0a05314e28a85ae941f0eec5074c51955a1ad20f8c1f1040a0252574c4a908cd224625785b0862f0974024861d11122ba411683171121313604884b0989712bc4e44bcb83fa349a165cbcb07e6027c1654c0f8c72303a623c05f05352f2650882051295069e5be81a6849305d45e4421b8b8a1a5466589b70cd2194c56e8249043623e25f6c20503e22fb261dc6eb1996367245bc4c3116d2c56260870b08722c543168c3a94931a545244b978e0a2e5a5ecc70b09822f62621ca8f0821244603588568eb7128c2db4249801200341244365961a09cc509843a834f09cc4884191834e1d6a07ec18101f903fe36583650bf503460c8802b092203fc06881791aba11ca29fc53f0dc9150e2a186e4987f07c404a4c3d895608142d84c3b8952146c2c38439155e357c22f4c2d84060552080c4c10201309e257896a983b18a42e2898c97b310e458a40b78b6602dc2d746758b5e12a433a86a717b21b6c3a74c0f89521ae2605c5af0b6e06d41028bed812a0cd434e86b696cf148410185b685970ebc165444783a2111a53dc7011af928be37e8acc8fef1be453d47038e061fda407c71d101d187630e8a2e864f11b419341a98dfa06a2125c51f04950eb61d68b66974b1bfc6b4424d811e0932549c63917d926461c58990935f14645d248c78dfa231a42dc6fd1c35208e1c289ae8943128441140238122008a2cec6351525148e2ce85228a57167429545258b3a1492294c59d0a5112c62ce84b08b3316742cc459b8b3a166a2d8c5b110b516ce2d9885a8b5f16bc42d45b78b6e216a100c20110b50816102885a83d707ac42d41ef83de216a0f8c1f110b5161e2c3885a8407080c42d450f8a1e216a28bc51710b5145628a885a8a43148442d45ad8b5a216a257c4af10b512ae255885a895312a442d458f8b1e216a2c8c59110b5162e2c5885a8b13162442d458d8b1a216a251c4a310b507de0fb885a83f707ec42d451d8a3a216a0fec1fd10b5146e28d885a93f30d144fc4bf78e1610e43054bab8c4a2eaa5f6c34514a12f8e24b85590b5514f624d853c97c3299c2a4855917e222c25efc92b04a309442228b1297ab10bc3054bcb875e0fc2577c899125a2bba5e4c3ef12c6065a5e2c63919292ee61ae8d52976f18cc26f4bb38d12183a462c34f118926460ff89908fbb0f4454d83350fb90c161828d8691571c441a783b30fde265c4d48cd90c121e7a179c38905e622ac030843a870309cc1c28a5d1391092e20c86eb04960e0411e8245087e003c26080f109d92ec62e4800e94a30e2c5284aab8c4e171440044df8dd6106455584df09dd2e9621c8926972f2e643a74b91821a1bdc61f8bd506ce10bc34482530bea2dde317828896eb14444ab4b738b961a54329427d84fa10f461a4b718e0a2d925b3c1c507e52d965cc862f16c12d8e30886130e0a2d863a786b11b6607044c2830714ee0f8a5a9c1bd02592d2e5a58b4d879636f25a5c38716830ffc1a489c8857304344cb413b820e04ea0f6ca11123607b419640d386be0ae40694b3f851a0b44147417b801a0acc68f817a9677130438586e4966b15743984b29845e307a592c43316ed2c5e2bb8b490b4d2c5628885028b6b18e425685b4962318bc5be82730c1525b6621850890bf25b442f4937926e217a400c80110bd0bce179885e8423084442f49c39386217a4bec97d10bd2c365fb885e8443088442f45cd8b9a217a2f5c5eb10bd086610c885e95f32ecc42f4af5991e)) (q (ReplayFast.packedGroup 6 0x13a44ad84288173004428e802310ba009c2798b4d0712055c633815b023a07dc100809504de02e400787e314ee2114705886312aa218437484e909d625c420086db07aa30141898225125626aa05cc389002214740ab811d001602e447c84e881730e24008851d18ce056c100809504de0ccc14b406b96d62d442be40238046015400485d100220e2469d8965024e04840f78c8d070614741f084c880471744011811d024234ec09340238046009c279862b087e174400882831a760c0c007808500d6147437588fc80d7215c03582e503c50216030852115d1008e008838910c6008c135800f023a0f8453b805b0402358c0c084af0666259405c8085017502e62e88d3b0666165a011c0110712218c3848bb9001e0d6c4a6823d0b9206441ef8a7707b22acc31b805b04020454161864f08de008c42b851d15a606cc0bb40118022047409080b90c6a049a0d9c7cb02b506461c4823d190629da093c38906660c0c4f6800e8173009c05c88630ae61bd400881031c3e13e205cca77024e009c008812109e60bcc02d885d004e02e4008811d09e60e2421f819110aa28a41298347053d064602d83890a3e26c4233800f04d635e2093c639004e1bd4308873d10ba0044090810309e60e2442a82f3066628a42188253181213f42ba8a77012e016c3a882970c7e08944d64115824204741c4805b193902e642b8011026a008c003837b10c60044013802310ba1bd409084f3071220d417988550c2a339a011c121023a040c01384f30712008c03086370bd6258421f800f048a02e44b3829c80471bd4279843b10aa29cc5864011836609bc1358011004604540c08a211c160f641208009038104561c488251ac637fc6128095001e13140934023802206cc135826f004e13cc1c48023104a376c6f0815502a201842914023871204d40c08a211c160f6412080551ad500460d9827304d6009c1c4802314ee358c0088857096a155c08a84d50aae075c5b481d70aae12d426b88b901d203845194115871206cc135802314ee358c00888570aae09cc129802710ae12d453b84f3087e18f442a84d5080216d2008c389036609ac0118a771ac6016c1ec885104e6094c013813506c60454007801101f2055c28f88551a5e081c0b081910b8618f2103c63d02fb1b2c361839a822b0e240d9826b004629dc6b181d70302016c04b83d910a20f84013827306f2094c09a8363017a03c44928c7102ba05f442a8d2f040e15d408a87890eee0fd417c83970d8e0e72103c46d01e223c443089cf05ca3282011c027036609cc37f837904de2d3426480230383009c0d982730dfe09ac1378389001e09f402a80f907ae15840a841b3804e06cc1ea83df040d06ce0e081b3169a0e24185800f06ba2ee437787090992008e0788925037202541f2802315b10c2e0138389129a2bd437787090992218c13e83d7012a016c01181590a3e385442a427d804e081e4238862838306cc01384f3071204d40e083ab1c160f641ea83d71bb60cac4318095001e016c6f1815901ee148c664800683830e2409a81c107aa0f7c1858a211bda218c4128c4f040e003c6f0835d17721b6c06c868702e611cc3398cd6840f0d6c4a6823b1a9d07065a68389026a090413e8ded0656003c1ad894d04761b6436d8aa903821c2410341c194ee025443181b90382313c34385f18a8a11ca195c38917721b6c648427d83020e2468f83d71ac60252120c02709e60e2409a8e2d104a214453083d913c20f5c2f8800f012a016c0118ad91ad506ce1c48055036609f41c18241065637fc04a8e2d07ae21421c1c3890756382c1ea8dfe84fb024455f8dff1c1506ce1c4802703661c2453b83830dae1b8c6d484f304fa2974291427d8016015400480f902a202d414b88f909dd06ce1c48da900aa009c2798d290992218c07c81510366008c04a83d516422142013c859024a1c3c6b7851904fa10f41398389129a284c007862f004d132642b806b10c509f626488591aa635bc289885704fa2092264c859024a1c3c1c4894d001e21640928d391ada0e2446f8dff175e132246fc85900aa35bc2898d6d071204d413783df060e0a5c122800710c513266b68d7b10b109f669c85571ada216413e8d6f0a2601ac092870f0992143448988628993216437184c90e1e0e24092894d001e277c1378dff1a7235b413e88de9adf21646b781c31ada35ee13e83f29adf2164092838902b23234030805b165a277c13782731af6025269cc8590e1e04941c485171ade2cb44ef826f04e635d427880951a7235ee0e0843d154535d602d820102b135be42c85170e1e04941c48c8d1b5208041bc84f084fb09f46b6cb4d10a509f61c4870f024a253413e83951c5a0eac6a98e2b001d09f642883890e1e04944a6813507b20f546b683d7012a09cc02d827d1ac635ae0c08e0b10c625940034d63904a37846f14d57895e02ea650c009085231c42164c9d957e1f8c00740b9993a02e46504d5386ba0e244ef84c904de3242195c32b1c51329602a8ca49963186442a430387120d6c135823d156605b41818333067632c436883d719960b0a69fc43110a9326e1e788628ea31d4464d8c0896432c8428e4d3b8c6a217269cc0610a4205625a6cb4d104534be21886191a571bcc3a84d258ada32e2681c5631595316e28784c10e0e) (ReplayFast.packedGroup 6 0xee469686630cb630dc41646f5877230dc2f184cb8bda156426546938da21b5c1c383cf19a2017602e89c88c4721844228c071932197c2f1873110c61cac2c687150bef15642f6456b8e5a2182075ca1d150600740754539869e266a29bc6f10afe1d12299caa1108914c6597884486cb0d9413989d289fb1bfc218893b10f912fe1e4836b069e214225ecd6110a112ee42b84458052206a19fc33f1089110e1ed89851a0222421fccde1032505160a28bee863b309441241458e460eec6038825028a347c1bb800e8613378441242e38dea219215fc651057e0c2430342c989821e7a132c045089a028409e423b88621bcc6b484fd097a1d64089875e80971d9c3ac804b020e13ea085c431174a13f425d810b12390856427823b012e29da0e5c65f1a79031e28788fe80df2bec037408b8022206a037c61f03960c64037822f04b60a2a037c6f3107a101c03781cb06320fdc0ee808b0816085440c881b004e213c131836706d2031c5648a96842b178c0e5c1cb0d7e085417183f6842b1afc1fc8bf11a6d072e379861f107a16ec34985f7088a110c2fc806f08161014203853304ca1eb43d587af063a1b3c10a8755018e0b243f384bf0396335225fc7030b550b262dd82c8863b16ec29884bf0fe60324164c6590c9626b41668c491b062082132c6f30c3e16ec41e8407080a01bc34985f7088614cc222831d0bf2102c13286cf0a621fcc32c864b135a0b341648c49171e2082299c7f10a661fcc38987190ad616ac2d281cb1872201218ec31d0c4514c629b85310b49099610a8ac904c914ce29c85330b491a4e41e84050d2601bc20387fb03ba20823fdc3f705c60fca381c52f0b511afe0e581df0ee51a4e16385d10cbe32641dc89b50d7e3252037c83d080a16ec30f86f3086228a42fb8a5b060217b4379861f145216ec21885f70602296c41e84050d260794379861f0b7620f42038405086217dc52d8a2906021a4c32c89ad0456102c03782e30e0615d43fd87f10eaa15ac25e8cb7059e0d4c11d47fb86021dcc0ef83f68e072e9425e87551c4622f443b87728d271fcc4048cb30d250b8e16a82d1135901be379861f145216ec21885f70602296c41e840b080a101c037832105c6082c4d686590eba1f9c61787fb18721c0a171c6f3086217dc1808a5b047622f441687730eaa2b2425e82ce84771bcc21885f7060208ec71187ad097a023427d81ab1ad101be379861f145216ec21885f70602296c41e840b080a20fc32c8649135a0b8c115806f1c4612f41678843818e13ea037c8bd07f2077c037483f8fce0fd661c83f4907b16ec30f89ef0bb520d62a384d49043206c412885710c236ec42c4819908620fc40c88211b7620f23f2c4d5097212dc46847e38b76176c2eb82d905a60fe2269c6610cb2187c20384d28f972a6c3828b990d620cd45b047a995361c145cc862f16ca0cc4358479f8a1e2b323bfc1eb191d1d1e2548b248deb223408888868ddf363c258415582aa33340ab427788b609dc5be8a65004506ce11e81b28d77217446d88328d0f0444427424d849a123c2da467398b2215a327c84f0222216231fc4ef0c7e13a2323c70f04d9084638e82108c7f13042944483973e3112138c27114a107260e484828c571e7c4cb462983a22f5c30ac6f7162610cc56f87d68bd71064314895e8b971b2447945618982143c275448d8a3622da167c647059d120e08481a90aee06b2234c411003a005c09f43e5805205243b7875f0efe1e1c49e84d509ae007405f80ea87bf00a4003439790da03d440143838c3e1bdc0888b090ae21d0c3f083010d1e1f646998369086e0d443ac8cb5007e112a1bcc8830e5219743f3432b8b920d7c372430b8dae2fca17cca8f08250bce36484b9058b321c04440138026006c14642c38ada16c214ec6f70c36240a14bc353058909f62af8b6e84df18945bd426d86b6364a135c3d103e2349a120c50f182108ee2fb85fb06020992111c4830bad081e25485ae83df1a3c12d8c9f0d761d1a0e0c63104d906ce2e48cfa832b12d42b9889a832314746164159819204343f2415188d2144421f41478252050e28789168243162c69340f78b96194a042c639010902e619d8bc4805720045cc862d004710ec3074011802203dc100805b011e008c09a80b9000e218c384802710ae12d442e84f307120bcc19984af087e1bfc05d848f0b6a215421881210056293c0a8402b804e0e240a3802b1452253400782531771048610085b681ef008c09a80b9000e29dc43140b9802202e40ac814101ee12bc08ac51d0b6d03de011885d022a0e2405c80f901e2003c0ac81210fc6211407b8e0b14ee050c4314159822a02e407c80f1001e03dc008851d004621741c48d7502b229dc0f788630fc62114705814392aa049e62c8860822b02e407c80f1001e0824011885d004e13cc1c48363050600e4030805b0286215453b8af51a52218c2dd861508621fdc2bc8b0f0bee112c347868b080a1ea413240b9802214741c480b900b6045404a812103de055208ac0b900aa0184008851d00460e241378127022a064400784c517721b442754191812625dc137835b04760ab4111848d138d049e02a80610a3a0e240fb815509d22f6c214819507aa11b44f34115908a02e41ef8863004621740088e0b1b4e0154030851d0dd2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4942aa884f049a0dac460885303c6264a09bc6f30daa1b4442e86ed0b762ff442c85130a0502d65cb86d10e9e1a2405a8853026e215c375885d0c2616ec1e48851079e213c1a7896b012e0d2414e88330c7222643fc8655103626b42eb801f14f504de02f8861016a214c1e488510e2e0f3c427896b095a0d2426786ed0c661ae432a8ab7187e30f442c85211a9a206a05ac44100be218405a88570dda00a42e8881b028a067c2aa8136833f3364396873114de2b2c389847f003a0be205ac6d10e9e1a7c02f8bd10daa02d409bc4cb040d02d64308a15104a02d440d88e3180e37b46ef898508e6357c03b867f092502d64ae847319ca04dc1f1405f8da21d3c3448b970dd2215c02f819f10a6085442a80b50aae09020cfcb970e46220437488570da21b541e7819f10aa213c30986f30e7a339c1268858833f1b441e48851079e213c1a7896b06922e5c39188810b761bcc3a78689053a20cc31c8aef06d208941298c4680bf2e5c39188810b761ba437386d10e9e1a7c34486d5104a017c0cf885312d607e41a483cf0902213c126829d106624bc44c8403094a229a126c6f3087a143408184be833f110c10a885480bf209430985bb10ae216421f805f10a600a410a819f103621541ec89851bb612b44278617049a20ca02fc859087e1bcc4b581f906920f3c427829d17fa20cc42a85b500be12b424780ba833f214442b84b5104a1bcc01480b5042a206c42a85f907c6067c1f0884f069e098c367836b07ca1c7c39085531616247443b884487c70fac428809507c623bc0088845099327cc419444387d61c1c5e8874f0d3e110c39b86d50dd2215c014881b0a3224e40928db688071bcc20144438f2a1daa1f3c4a90885090639181d715f62e0c2d5884510a2125433e83d9128227dc42788810c2e20ca10ac0b505ca21740378474816b1144172885d0c2616ec05a88570dd2338432a867d114e26b42eb88450b12007c200822f045619d412084cb0a3a216442a881b0c7a25d410a40b588a20b9442e86130de61cf41f58029103602d4254885519ce21642c6870c816b00a440d82e510ba1144379873d07ce340434f89730e9e162405a8dae88a30fac3828b9715362e642c6858908a2229c42e87a916c620cc39986d30056094c1878095095e1ad462883150f3221121f3c61310c6349c2db858d09962164673885486fb0044427433b934a17b41be844c828304042b084a3028216c211dc6351665012e1418861009621445f7834f0595012e42c886107d602c4422804b0776209468f857b1a3e00a45c8885710c6309450581fb1309012e42c886107d602c4422833b047610fc02588550c72132c25483e708be206c200802910ae0ce442e8c0f0c2616ec6cf404b90c20fac05888450dee012c4128d1f0c8213242bdc81b03ee2cf2264c4310c321bdc5c8810d16be09943a8423b90c20fac058884506761322025c8610dee074c2a886190862190402588630e2226a463e83f3193e11ec322404b8862186443086f706760a0c39e87f108961d2422484950fb62174514892b0b76098413180150bae23cc11d847b009615ea3f8c6f70802167442e8a290b7610141318c9517f91326430862f1096218c5cc8c7313090f9e43080b1108a0cec42983630c7212a4042843f0fe218ac0e986b7067618e403082210a42334c04288530d3a2e6430084c9053623e408d83e68fe321843d5c18310a118ae422882503ee365a121c63704860a820d6c1ad0ab22e6a0d6c3b3069e1c5c69e8c370c5506a62bb876f035230cc0d6479f8aee251c3b147678e16216239ac3490d651c0e2548b668deb1cd43688aa48c472fb435c8d270b160cd211fc23f1089178e22d800e834f090c42241a58d6e122c059c4b11af2024405981a392d20a02089ca7d034d02c61b182c70e46214c1dc81130dea178c57f83f31066068c2fb80b11722218a0d1c1a5034622ea2fbcc1906420ee46248e270ec615446988d650fcd17b60508a1e8ad7070c16144cb8a42146c25d411390a621642f18113099632241dc85150ad626a4431858d040d15ae28a83b90cbe21746bb84a9099216342d744cb8bc60ee43918a670e6215ac43186550cbe198c38a89210bda12a428a858d0b6202d435c411390a6178c1dc8113186e132a089c853022617dc4318859087a163462d885700521c3440d45f787721bdc38889a917fe0fc453383f31692198c29788b082272154089885d10a60ee41b182c70e46212c43185f70162206a304caff1065044e42983b918922164089865f0c3e1cac36187150bae10042028407105a090442b45f7826a214c1dc884b10c617142e883b90dee2bfc60c83f3106634ec400825306ce0da40d183531265110e68085b0822b217430f88548227214c2fb83b90886216408986eb10ba197c4aa8d3d0e56218c42886c7130a0fcc51584af0386045440d411390b20ee442b8cd90c12188c2b68b31022622c41f8462390ae00a440d85f7077213243048cd910b212d45cb843f15fe20cc1f883f3010a22c442a81a51749110e42985f70daa1b441dc83630c4621743758857099200a42c6881b0e9e145c34f8507088636da311c5f707720b1c39185d10cbe188c4aa86ed1a7a218c2878851016e26122fbc3b90e06215c375885d0cbe178c4da85f70e61188e39186228e07) (ReplayFast.packedGroup 6 0x213c058886085c7376c15d86e107c6194c32a847103ee07d409a82e30b02033c003888b157a22122c0c66f000e214a171c47103ce07dc39e85991bb60aec37083e30ca607d41ac86e30dba1b5c601843d1a8a19ac39e86550b820b8c142884f022226a445443e38d32376a1d0c34f0b021ffc3c687f302ca19241d0439989360e0a0a2c3b902890d061d988a285d304740aa42a5898214441744163883212341f1415f8e2e0e641cd872f054a058c0af834089a7134c2a7492598d6218a48dc1f71049245e04b894a9227157418bc97b09d10ab64128c291981070638581c084eb09d41568ab285e7155418b84d504620bca484c1fd1049240e1c5883292030ed44a9467f8c7221ca15ac2b50cfd0cf6159894b067a0bb247cc3b919ed23ce0f78b0891df11f42b3457d8afa13ea475ccdf0ace11e46d048e580d6286a417c4c116e9090e19b8242838307044d7800e90571c7c4c3482984f2303a3eec31b1aa115f60d5857c8bd70ee44ca4485893609bc56182fb011908b63888908813f08b41b1828310c604d419f85eb090a027c3ee83c907d625ac37b809711d620ac4148ac310ea23dc046448587921bdc1b1813512d60f4404b88e511d620bc118848491d7308c2b68b96890b20a41a7848491cb0cfc141839111d5122e35b848b012e12c22f5cbbf0ad317ac431422d90c601ac116833f0ad22efc2f5c3c910a115a63138a74845b218c03583630506214c2b486eb11ca08941168b991556189c4af85eb060a361c20f88e7989a1aca116c6f7079e186c12e861d0459239642985690dd601ac50d86f704ba34cc30d85d10052077450a88df10ae20943d48c25176e2154024826f13fa270400d823906a229ea46fcbbf10a1230e117865f077a278a09dc0dd02750f8e11f83e2893f16dc69385870a4d0286050849e8c2b188430a825d1609230608380dd027122f61dc8a228b2f128c2cb48bb8a1e161c08085b30da207c447f88b9887a295a45bc51b09521bac31984191bba12346bb89b708e610fc33b8a909163252c1028a068bcb01ac29985e519c600c4494489b93f6246a448c57b08e50a7e33885c1056e0bba0d1c1a3053d22362568a7e910f089417a488181861dd243fc5cf056a194a43ec635199521de31084070111211625c80e109ad08ee11d88448487090c422486d9a3a2112163cca510890afe16382be817302e4422412f858e04ba423cc5110890dde1bb8844907f2f24422483d93ee2112410cdbf108907b60f6884482f705ec422481992ee2112068c2c701a117a62f4884484430884422480d95b62112404cadd1089201657088449003239c42247fd942221123fdcac710891f6e3ed88448f6f0b1c3db459d8b3a211219cc33910891fe658e884487570b1c1d547f596462112342c68510891fc646188448f53347c4224025804a21123ccc7fd10891d4668b88448e433444422470d9a462112383cabf108914ee163853a8dcf27d4422467f9a4221120bcc2c702f119f665388448cf30b1c5f54675901a2112196c32d1089194616386508ce32ab4422466d92ca2112322c935108901de03b884485630ac442242ad855a2112197c32f10890ade15b8844856b0ad442246418ce2211203dc07b10890ace1598844866f0cdc4224083858e020a160c2c7058117f6472884485df0bbc42242f185e2211203fc07f10890bb6176884485eb0bd442245c18cda21122bdc67f1089091e1238844867b0cf4422453591d235240818af701fd0c5e2aa8a9d13050b4e1dc8534844f1bdc12e861b079e0b4c113822d851a28f4437803d145a3522113c25d1a6608b411387550fae1af41b385fb021a10ca169c3171a910a3e024826f051e2cfc169872a8a47037c52644fd8fea10bc4be44e598c6252a25fc5170b65129628984a4855f0abc42244a5898223f465f800e85d70bac42244938e1626bc21c8631038226c4007409f8722315a04cca950132027c1474481896e24f43c587e6888712a431986b887eb34043ad43ef8cd619ec2c4847287cb1c1c43143e3934e21121f0cd810b510f3e30d88c0811b02345de434b85b20b54145433b88721c2c3058abb04a61a2443f42f995ca1d0c1298bb2859718e45778225188d0a762c385b2849b1ba44de4241895218b45f64215869e0ebc16541e3951621120dec40d14da2d6a0cfc3e506d505160a2871117c20fd44ce41458e22327c42540b58e1e031a035c6791089017e480884480971b4436a874f172e1a2434f805f016a215421e804b103601ac37588570052214c1e7884f049a04de4ba885880d7206c37988610daa1b4442e86ed0b762ff442c85030a1a031c2728103037a02540358853141e238c4128ded07de0f64487406b879e12fc427404b972e02d442a8619087a017c43086d10e9e1a2436a81370ba21bac42b804b0a06216427e806b10a60514427801107b220cc6f68aff06950516430885310aa215c30c80b11182078c1a5406b879e213c46088331a761fe2025cb97016a2154368874f0d12017c21e81370dd6215c30c86f30daa1cf40a288590a4612d427e887d086217045358103035601ac06d804b10a625ac1e78bf5109e2304419404b8de6186442c84310bfa04d419d804b109e308400887891066096c3bb404b9182012c419414590aa215c30c843d10c21bcc28685170206)) (q (ReplayFast.packedGroup 6 0x25405680ab00f201dc42b80291036073c003885d10c601f42398795049205d41ec885901b637841d4884f1472087c42a8a5505962bb4419407d90ae00a40038863012a02b4055805100fa2182045c3a90ca605c42e7800e80fb11c44538d0c80e7215c014881b039e014443080f50492022c03e802d00e600bc239821d01d7001c337408b80a2218442b80291036073c07a82490116218c1ef8c4f0d01022e42b8029103603d4171819c80a3215c02886f1171a218c6da83d917dd014642b802901162fbc1dd83b9104a206c3d48de105f6003c03d80eb08b20ddc028852d0f52378403d84590576376c14343778aaa220c3fc885c85f7206c412882706ee2164717886281d7022c42b8555037a21741dd88250052206c5f783b90f52378403d84590ff1014604583bb104a215c014881b17de0ee43d48de10aaa1f9c3c180eb001e01ec22c805105ee376c0ce405180f6052461c87630b560fdc2808495062a218c1ed8ddb00a20252075c81b104a02f441380eb10b1022e42b85550e5a30dc6968a6f0d8e1c4c23f83f307e21fcc17d80290d7e0c6c419808b109d0bee1b482fb0d7d17c647682ee856f09e431782c681ef0adc07b45c3809227f409e80bf19e116b628884c10c5a2f6421c89570ada040c2d4813d092a2a122c6c58d10c50c1e1a283068b17157c33187288a9f1c4437884af040a2a9c69345438dde1aba28ac4c30a3a13aa0a7c6a70d4a053a285c19d1049138e1f8831b12390a2634e830f051112d64a583fb111a1d0a24fc659195912662568dc082a3054423144518c822082207c1290982150c29f80d909c629121abc6eb12be1a7434a8d950986188c257835701290c1618288e71b0d0e7608f815486b33624428433b9a1e349a17cc3c310a10b76427811103150b26256873485631b4c19d42a988b63152120c711115d07f6015886082971b6c36f871d05f104b61c38c93139103a637b82c881c31bac4e840a78b8638ca043c2b10ca500ae2288087129600aa043cc59010e03a4096852708a212bc10285b6805704b462c802b10c6021c05b80a7104a1bc423a82e50a5a0382096c08701d202dc62c82e50b0e131c2a2812d092a1ce432a81fd121e0904385850d085e052a120c35910b907f60968c4b08a1052e08a885710ba2ad442a412d9b62052c0438c5901d2029c412881b05ca04b20a5c087016e3164074849f08a20b94308889517d904b6090885701a321746848854810f02dc25480870b0e314a043c73901a2021c62f8450810f316442b84a918b203a440d80a7104a048442c884f021a04e40e180871a4d0486072885681a319540748c5908a211d4172812101a23032090c02b10c603a440d82e508ea316432a88570882029c41286f10ada2e4c4c080e518ea216441986bb081e12d45c4898881a31aec12040a78056218c37880e9016e114462c847505ca11b40fe86730e72195409084a90b6e349c28a856d0a820aa40cb8199091e03442858c5f025a10bc05386bb0c5904b660a8858824302dc22887370daa1b440fe812101d2316423a846d0056127c25782a90a8205d40b78173139230341f4812d072222e428640e9816e114423a82030e0603a428b843b05ba19cc39c87370242195436986d10716052c0cb854117961aac35386051726236c506883a85bb0b7441243578b162412090c451016e1ce41ff83350d5a048216ec0b708a200ac07485171a521c0c09a8c5908ea0fac172852d10c6217442b885501c2126439c822f0caa307a074c0b708a21c0c1018c5908ea0b94296846d0056218c14e85b70b6634a42578541055220944a580e190ba215c428885910aa1c7425a840709b203a407082dd0ec2225c2a786590fcd0aa60cc8765010500861ab835500421d620bec71d0a5a0a9c3a2856d159e05741cd817d073a0d5c2eb82a91969114662c802b10c60b941d1442187be215a0d8c6f1115904c60d888d30ac204c21fac51d07e90e8e1d1885687df338442b43a387be214a1cbc22f163d0c1e1018a8684d70d1460742018b7a19642ec40b7914e1ce2015c0b707de00ac613826a816f02dc015826b0b220cd43a686b4816f309c015c02b0402338405b84a30eb60c1c68083619036215c0148852860f1a7c18386b486b3215c5068854840319ec05bc02b1a0a11cc2c485b3016e0d62015cd050402162458182010b1a338401585270996214a015c2010e661b4436982e50b5a16442c6836116e21f2c0158b990c22094c35a8847062a0e5c41c87b705150e5e22883618402163442c8ce110ae0804290856d0f7d08066828201094612bc4b9874f0d4e1a7c39980950daa06e42f8420190a60d8433980291036080469343619a4e0d664b98cfe839f0d7c1b081cf001d0b8632a81f790c21c4455b8856839f0b841ac83a307d616040fb80f50dae0e5c6eb81ce874707dc07a88530746252a1e4c3c910c50e8e1d18caa874f0e9c43643e38dfa213a170c07b01ea06740fbc42103e60b844c281f685c30f8c36b82e0884307d442943e383ea214c0f381f506b20f8c2c0807b0ff10f8e0fb82e383e6261215dc2af10d907de15d81f703ce03d437186d7026a218c00384eb0a26166c6ef84730842183215dc1f503860b8c15d880910a60a141f942bb9bb60aec37083e30cd6194a171c1f305c619be4c288628b03) (ReplayFast.packedGroup 6 0x247a05bc92508e5018e0318459081e0f4c19a83d1012a093464d83c90a6a02dc264873708761b4c3078253171a12f442740b780c611641e9833507a2025405b8d0508e502de33d84a70d6902be50e885880c702dc0318439085e3164015885718262162031c06316fa1c2c327802a80c7073c2368c59016e0b9431687370da60afc30286890d3a02bc03180bb071609ec005842d029e156a05dc0b70c5a1cdc369860500c602bc344889b0699018e05780b70c5a1cdc36986050d3a0afc0e78c5900c60d1405d8295052625444df40bb98b200ac05b862d05ca073c23687370da6181439c86a7043e149415f86d5015e018c1a283e30d3a1a24296844108c6325c247800916a614342b68595012a025c05d81c30e8216a46b887191655018e34e846d05ca18b413d8391001610b439c86a90d4e0ffc0318462815f02dc31687370da6181434e82bf0daa073c23682e518b200ac5a5881b0e721a9c10f852506f60dd428681b5012a02bc0fc8463024210044a2437586ea2d0210fc45f1916119a0e7c0b70c5a073c10f876a857f1b4c368860a843f19ac6a189c2839f087c05b862d080a180430185ff116a11cc33581cf0932217c4a582bf067d101605b862d080a11cc05b862d0cf61264243802a843f02dc316802b08b6087c20284730cf61264243421f8c5a087c30081cf116a11ca22dc45b016e18b42e689730c09173605b862d15d61a2434a84730cf6156e24c894b069b0d341f18742890f272416e44058cd61bd20dfc82f037e2f6205bcc59016d01b6330855b00da101424344d1868a10a206fc47102ea05e44a583a903f20b0459c8196816f02dc42a885705ca217439c86551a1502de42b84d110aa02dc1728115005614b439c87370caa2e4c41986d30da2101c31785df1752175c00d86c30d92065426a855316362f3c3f0876901be1f6421b8dce89a321541728d9b10ae1ce423a8655172608bc4a44429871607d41ff417f83260bd4642817e85530c044d087de849b18b4439406f89861ba4236885505ca2174126811517ba213c015806f0d2e16e41548529002220cc51f88d88553143c289881b03ba238c26883f6849b2174261802b02222164126885500de1c2c57d85cd02ea05e4214800f01f6273a126c85d0056044442c86e90a22093420082a90b76184c51f85d68553144434c82a9105d1a6626186e90d2e213c01582dd022221643858a3b1676144460b80f910051a5e5be8d888d031bc4171886086b72034005800d0bc62df41ad802910ae1bc43408c9909661304430885900562c442b98a4a8d03002c00685e30052215c4068a311afd19fe260850f07ca16341d98ad4885701dc0cc442997b6066c019842b08521ba44ad46598ada040c4c5465380ee142a326c6b91a4e07ac33846418c5a1dc2311c97b13b1184607d8c288bcb10c422545cf856605ec0ba83a88abf0f5c2af459b8ada14d20dfc1bf0b0916660b8800e806f01ec01b459384a634ca2c8c0ef001d163e0fd8d2686670ccc6d645898b82211a0c0c4a913f218e42d781b501d60ccc3268d5e810306040404193832620920ccc1991049066e0cd8824832f065c41241eb83d620920fdc1fb1049079e0f3882483d307a4412407780ee209203dc07b104903d607a882481f703ec41241f983f220920f9c1f3104907d60fa882481df03bc41240f381e6209203fc07f104905d60ba882482df05bc412417382e620920b8c17110490fa639e83e88b0b1cf42cc455f8e7a166a2a3c73d0d4514d63a788628a0f164443144e18d42218a1edc3db10c50f761ee886287a70f4c43143d187a2218a264c59310c512de3a58862893f1a7c431447f8d2e218a22ccb9910c511463a6886287b30f64431440f8e0a218a1fcc70910c50ece288890682bf0ecc0af43e78e0214d20a0c51d028106a637e81a887bf18942c243778b76289a1b2c35d081d0d1e3788740833f00240cf433d8dd617920dec55f0379009e0138364864f1bfc5fe421b8c4e086a18cc71f093d0c0e11f833c85f714841f342e9896e20d2171c7110e8503fe36080fe82c71bac0b142cb8dd2291a15ac47105690af61a3867e84eb08fc13a417b86be05ea15dc63506050a1e3138a48849f09e43ed4249868e226211dc5c708a10876035823a83bf2df466341d78e1626ba0e7c66b16e5009e0138b0d09e610ea0cfc0f105d1067602389c082ef1dfc412412b8052215c3a88820811731dc5f8808a81d7162443140ab8dbe13840bb408f8e1e04ac2c78506811733b461b84e280fb1c74378886f0e8501e6375846f064d01ce3788e1a800f001c028847510c1001e42b800710a20eac5f8805110c200a440d80730a8e154c172885d07e6077c03c8011171a213c1f8834f105a2fdc1b5882b0f0e24f203cc85d106626045ae81e5123901ce1d588510052206c1f981d700e600442644073971a213c1f8834f0632067a025c84f002220ca003c073104a2bec42b802900fa001c4318073104a24542b6805110c2012c6f2407380a2218417288570052001c43183db10ae00a402888611036073c03c8ddb1a0e01cc0478473015619ac42b8029000e218c34b808a81570e9415e83f8811f0144430867b00a21ce4430407990ae00a4028886101d601e404780aa81d7215c014809101570b94075407980f201f6028824e80f3))) (q (q (ReplayFast.packedGroup 6 0x49c507881a85f70bec0938092875b15941db42fb90a6024c011885d075a0bec1ec884e875b21441d683bb18ee15445ce885116ba24042b2891c85f70eec3108c77173a17ac0c1885107e20c6c0f583cf038e07160e2897e83d7249440483db07ea11ca049c85310ae00a440d88530046024c0fe858d10ba215c1dd85631a96215439886550cbe07aa049c85310ba008c0fe88570ac60bec47c809285f7158c1dd85211a962152049c8570ac60eec6a5885915061cc442a84010caa07ac25480930ada211c37d849f085e11820f5c4a901260bec24f884681ab16240f184728127024c2f6402390662174011885305a607f2011c02310a6111442b8c5907262184222885718b203540e181eb03f602541ed81b99bda0fca06ac85d0c42111440d885718b227e442a804901aa06e40cb850b00f612e46f68851176a23245ae8b5f0cba17543f4844e83732174114823118b2036c07980fb170e279400781030b5219fc6f6885916ba2bc206ac9f910aa217440d81af158609bc19182530782065c0dc80d48783206c13782530c42036c4f28103021219fc42783f9164d035640d81af032e142c03d8bdb097213a4428869b0a1e060c27780d51aaa213a13dc85107b60f7404a807703f610ac28580fb0971008e01181fc8343036c285402390a6182401188570183246c4fc83e2804720cc429891b004602f6290899880472174310891b017a195c32e8023034217542e982310452215416280890fca28dc06087250d9e23342c684be834318843918855109e101c1ec8ded10a2176c1f8871716ba1b2c19181a10781008e32e86570dee008c2ea85d3046208a442a8877052e1c943f240238c42157c1b188550306101c5ef88510bb6103c2d483db0b720a4c13d8022817b02f4068c84f11920f6442840bd8e46133c376885d0c421bdc2af8b890bfe08c442a80d1080e28341498ba90bae06f4044840f124a21642dc80bd017e116c26645ff983e215225cc5a90b31129e1ee83db094e142a18bc51d1ace0c5a162c6c9097221a416245f7849a053a0c0c82900c2060466945f3865e19c42f6c50705f5178e2c68aa28bc30d1431785308b9b0f4c19643e38a3a25ec1f145cb8982144c51745a986be173a2cdc59b0b4707e44a54237846e0a422cdc1750856252a2cac33511f5160e2288d268afb2274046455f8d120f3c22c407f80fe142a076c003000a03b22adc25511a10ac631682b08a7f1bdc560453188b21adc257814e8a4b14c40fc89c889f307e404a44f5840a2fe225ec343029d129e03b809489331a24015868085e31bac3f88832805b0bc4176802d0101123e0a783c9193612bc428884f1a4e16dc1a7858d0a3a2164515881a88f32424233c6f114b215b42d98d270a1e14742578859103627244a5884f05722142053c5631211028e28788e1018d011e023883309322184379846710aa18642188d1b05c61d14344868b0d1e15fc051885d0b76121c3a485ed0802101c42b851d062e25fc1838852814704d431a830710a617dc2ce827900d63722023c04709322182023c0471036123c30d86f30a6e13d468d82e30e8a1a2c347856d0af211e442a8431175601242f28477153e1fcc3f080a304ca1e145b68107014d11e640d84a9116e215c25d88b310a624246934047891e174437981350932218427a8d1b05c6213c3448b4b10a62bfc035804710aa248425488b70d66244433883d717dd011e379861b15fe1d142bf857905c61a3c3458d1b086221241dd804715ce0fdc1918a9f08f611e44dc4047889a11240238a9f08f611f44dc449992f200aa247c85d0b7625e430d86f30056218417187450d161a3c2b68579090e123c42a843114521d2412b840b196a172c42186ce891f1bcc015886105c61a2c344885d19de16ec30d84a9091e214c19f86b50caa2e244d685d713721c0c693823108fa206c0e1890911822342247c4cb19462d542d8891b1035121e2bf8579153e1d8c32e858306f1119e279843f106625e404240138c3609740098467086622fc2fd44678fae2b241b444579756169421b857117c9061e24a85a3030d0f7e2608456823312b435a40a782321d642188257014e0a32084c049020a0424086828d07be333c622406d892e01b222dc6dd0bae172c2dd84f908b2166a0d7c1af005219ca1d3c43308050c4e0ba8472835f21842028313050a074c03d802910ae03ec6f6850b033606bc0ba83a6880b200c4288183165a213a189c8610052215c37186d7141e0fcc47180fb0386344c65f860d09960c4a1d5c605052610ea07ac07b01ea142a1a6c81f088d09c61388dbc82fb33a4285406f90c21bc4210834d022a217442a8ce10caa2e84453806f10a20eac0be43e386260c5a1a6c34d005501d6374897b00ea13fa1a6c4210dd20d3440d81dd10ba0f8c6f383f287c70f8c2028374885b11dc621440583ba1ba42888a3b1822036c2008139020620bc30987e287c71ba442c8111109e0dd457d873b114e05d42af8ace86f7130460181bf17b2075c38588030bc614fa1a6c4210a3e31ec1a64375974233821a6c6e912f624fc2f0422393421d8c3f38b19151a16ac3bd85f304450c4e5ed850a857f0eec48842958692053a149c58d07ca14d210fc57d1749073e2c683e5018d06d618985470346016c0a7c3d307a2025205dc6390952) (ReplayFast.packedGroup 6 0x24c10682bc8127008c15e817f10ba04640458093013e09ea049c1cb067e20cc1c2884f079221441a781ed0caa024c124885505d624ac112825105e90bae2058334849309240a741ed839620cc1c283c910a22e34427834f0e2e2adc4da87290ab207b4196822507fa0cfc0a7807708562824175432d8c3e26b42ec85df081e18bc22c85b90b7a16fc65a85930c0d07b642a832d0b76184c4d683770bae1b3c20887d30fa21e9c11a800504c214fc3ba417f857a0464045802302fe206c0f681ca82ff206c01182bd011605fc106ca430ad105fe04581f502320af4011833f0792053c42880770e2e0834394817f0caa221a106c555133e142a0bfc08b03ea046419f814f00ee2b4442a885d057a0e5c3108283041a053432a885712f6046404583c9029e0f441fd817f00ee11c42fe4397872e0f0440d82bd0232022c01181ed83da290c42843c19036240c04543978232022c0e589031035072e2e681ca854318c415042bd857a218219acc63029d0cb622c833f0bed0b2e19b842882ff046404583c907a6053c196807702fd0af608c847484a301dc0a7415b80c218c4128815a8347040c086882f10b10466045885d0232068a138c1e909f1046608c806301150946633833104e1072e1ff81f9029d0466045885d0232068e43081cb0ad1046642e808b034608bc495827b045e094408c88548347217404581a3103620cc6d883c910a2316442b86131936213c2dd89ad0bae283411582330802103442a86390e72229c29682cb057a053a165c5bb0d121a9c2018319085e234423180390a4500360068b388347022c011885d0346127c4198861078213420d1c08b0346008c42e8335050618ec42a8c9b109e0e5c46d855f10ae19541658542866b022c42e81a300460cd442a83db0ce50cd62478832862b0f4c2ca814e8233157c11789ad0caa0f4c0a783350231068e04581a319360c5224fccef10c10c56045885d0c26213c419822f0abe09744d6828b0caa0c5435a84ad029d068e42e808b00c20e2c5a683450c722f140d18225093e24b4358443592f610d2247c4bd08510f6e2ab84d28783197c1de8b348117022c429429f931e068a045c29f0116008c1ed83f107810f6e1ed80228783206c1e0858088a30fc4429429f80460a7c42983db98b2001a0f3c1e702de065a0f9c1f303ce025218bc40d102d0a7e4308853053e008c0458a15062e213c1e0c1dd07b206e218bc02910ae04d41418363042a0e3c42885a90cde0c741ed807707820a043838316878301dc317867d062f12e40cd429f90c2214c045829f00450b4e4048472853f001c40d8a1506fa060c4bd810910a104ce310822f01ca28142068557143207445c08b37040231a2045c08b0ce6133c18b40f789c203da084c3c1094d022e419886110a6022c50a8022811704cc429802310ba022c1ec8ded176a30dc63b8ced16be138a045c1dd05a600a442b884f08a216a41ee866f012e01dc045831d053e195432b865d0e4e16ac2d3855f0ce2125417a86b3044a042442a8b2b0c5a15bc30a41098c420124084813c853f0b4c31081dd00522e2422d84610ce2089417a829f0af611cc0ba819a885b26d42d58883085a30aa230c9b5041a177c2ec85590b7a2a3c234445b83ba1884014804913fa04f40828109046206321fac55d03a216ac44180e5143206f42a68b81165504ce419886110a60c5c011885d0266008c42e83d91bda0fd2099c38d08a204cc40d44518f56213a099ca15078204ca1facc31011504ce4bd86210bd616a41ee866f00ee064c0b88de902650f060f9866e862f214c0038022831301dc56840bd800e214a011c02b017a008c0a78205078102f6011814f017a13d4011858d08a2053c10280bd071612bc05d85b7091e149a05ec861106602f40c4885d0046053c1028317078312bc693431787a60cd464d858d08a212dc11786210cbe236c43885b90bee10ec307825304de1af443341899066008c64d802307a6053c01182050312213a05ec0bd004609ee64d884e817b218441980bd10ba09ec32f802307920f0442e8023062e14740f143178c42215c2b188c2817b09ec40d80231212217411786210cbe0c5c42e865f10ae2ca405e8854878334f440e43339a7a214213dc27b1065078e10181e3029d09ee01183d3029e08140c44181879206020f1c4af0b6d06262af84af03c6162469380eb08e5060642b879710a10346086818914a503061c3852480470f0462c886110a6030450780d110a621741e084cf004609ec30981150a360cca068c853030221741e084cf0046213c06886550cae20a40498855022a1bcc21e81cf10b210c447583d91bda254c428418190c2214c06083c101620602199c4a908b20ccc28385ae84f70ee432f872b0e2a23e462488ef0c850606507818304f5030640d885300460df41b1858110c2214c06083bb10ba0f040118283042a0604428885503d60eb42dd843d039e216431e8c770aa20c9c1318c94830314740c040c181820f06015885310ae00a440d83c110a6008c1f8c0110b010f0642e802310a6215c014881b10ae004443083c10776158c13c8d4b0e62215432a8c0e87830f0442781830cde21421e0c279123601dc02d8d56876f246c1ee83db1032025403b84ab14e10bee4f482ee8127116440040239066008c429809305f6)) (q (ReplayFast.packedGroup 6 0x345430340a38046206c21e84c10a1e1c444298c7d0ada283c47f80a315aa1b445ed890f02620662054c62f0876008c40d885912fa213a047c851109e060c429404590b2217430980230de216ec388885310aa327c21883270d16283c47589b90cba01142bc84870eba07644d282650e921e0409f810701da32d2022cbff0045009601180c303fa1bc402281df04e60094047850f0eb60a74239402583fa030c011804504e61bc4012808f88762ddc043c68905c5009628781c3008a09cc00b862f0046206c37882790e222174015885302ca0d6c012800f154e2912022c0231036005c13c8711099e10f4054808710ba184c01186f10b761c4442c885310aa327c21883270d121a2c50788eb1372195432e86b5092a113402284870215021e01180170a1e1304387875b011e1424281856d0b0e0d1c23986890b8216242578101174e1b4c04340a980461bc442e86130b76005c13c8711005605ac1eb83d505c61d1404a86890ada12bc05480d5098615141d2870c82d7070c0b2c1b910a5030e183802303fa1c4437880c30a3602ec53c8206818707f440d8c5f109e21540618137004603a40a6c17f10a1030e011862f0186216421d897c818718bc00b80230a1e03a4061885111760b4a064c6531295030e2518c0a817300d442b404f9a1e32e201ac833002e063c19f81670aaa008c38886f110ba108401a804f0882101c0a68d4b0a562adc112865505ea0bb458b8a0309aa0ba454182a30186006c25983790f261e9c3e4881b10b208d43a28cbb041215b40b283bf00f62b545e3800f0252213a027c0230842059c0c78035009e215400b833f0c72206c05c8381109d02e62aa80230e221bc442e8ab70caa195c32e874517ce100c344868f0d662c2424a8a24809f21542aa802310ba206c5e689b90192072432b8b01017221742aa8023179a04441b187110de2005c42c82dd1776013c0b58378817321742aa8023037a1c4437880170b76184c5dd874506f22f9c3c987b30f92100c2fd8165077e1a3c13082ab178d00d60c781670aaa008c38886f110ba005c09a8b4d006a2154203814d156e174c32b865d109e2c5c50184d5052e006c36684810f4a082c1b84035969a0e2c00b833f00461bc442e863900c22a4c05c884f058e25a41298111001e21640eb8519006a16ec4358464831f0e8c011416b8f920efa0b3c86102c3005c23a415b861a151a065c38b0195052e07482b910b104066088489020104ce636891c806724bc51a8519038200cc0ad411980de214a072c6fd14b1032e0fa8434819303940e8868280db10e4027c85b132e052c32c404d8eba23443c881670195008647b88c710f61f7a00bc02310ba046400b802b0042218200bc1190046217400b8021877a255200bc85d004601bc429886100c6046400b881b009e213c01088330d7604cc0b0402190ba008c037885310c2018c37881d10a9616ec1e188510e3a01341ed806d1c2a00843458318804316ec3f0875d00421b3c3ba8881019204e2026c02300de214c1c28855009a18e4112816999862722027c01710362174011806f10a6218403181190222013c419822f0c3a18a2027c02300de214c4308283009e05a20b0c65507dd013e42e88610232005c40d82330ce607442ab80e5009d0136011806f10a605a44304017804601bc42980171696213a00bc13510ba008c037885310c2018c309811102c220cc117825d162627544958bdf051a10cc18f801700990586011813510ba01bc429886100c6184c3788119050613dc38e83b1069e14e44078ae510b6231c43d839b054e192412985f502c22a4c42a8cb51519046608c802302d6217432f8d3d10a23264429817f8a9e252a08cc18f1036008c0b5871110ba197c3788ab7137215242ac8119045e188446d81e50e8a1f842b985a10b3e1f642308437175504660b5817f10ba197c69e8851078621740b5865f0046063c40d89a90de234f442889b90ab215243888ab710ae213c08881c910b206fc0f4811910aa0804115823305a20b5c16681ed049216f4325868d041a235a124c1db0a790836699810504ce227c63241ed80461bc442e874503da2342100c0230de221742ec82010bbe16fc3a28cb503db0e0c082889e83d3217432f8023135226e42ac85490de234f43888ab70b76351c1bb85d704560b34212875d0fe6310c46887911a6604140b38263113e2e2a0dfc023109e044442c885d0c26046408a403590ba184c08a81c1054200d451a418f82d605fc011871110ba197c3788ab710ae25ec0c7822f0c42177c3a284010ae63864274418f8e222adc42b897b10662d344278d3d0222214442c8513132105fe011814510a505ae011885d00de218442980630b76184c0b588331b6223620b5c02300de214c43084d11036217401580630c26316442b818f02d208941158233037e21540bf884f10460e140f4816a837f36c4506418f8aa6198418b417f80461bc4430802b10f6008c430802b02221bc442e806f10a6018c62c88570b7605fc14b875511a21f5c34583a682ff018c363871d09ca21420b4c85d00c636c44d6411989821c2c21c8511037e05e44b640c582b21f82038c62119520744478855d12022f5c5008b0702721dbc216865d093a1fac3b6878d00e2063c0628168812715040cb408b880e0bca011c08b0046) (ReplayFast.packedGroup 6 0x1e3a00fc02d10ba1f0c3e287cf0eba16f45d485d9003e104205cc85d1106023c054c023004a231c572885b0602204203ac84f00461bc4010885d004a18841f5811100ea2efc12e86170c2a2c14699826f0d16023c11485490ab2234203ac021002e02a403a831d0b522142054c0230de2217401281c90c42005c4638ae5132e216c47b887b04aa041440887b10cae16f43ab82310bb101d642880170b460322010c075103602a400b81f50172005c05481f50786008c01086f907d600b401288a110f20cfc4e4809700ee2b44447816b168a0b8c52c8a950d162f8c58440a99036022c01180250152213c088897b03ea20cc42c80cb0a2605f2054c08b0042213c5df80a910a10086010808b1036005c0fa80b992f6194c4e44021804201d6045881b0dd2005c0fa897b0a1601d45ed89cf09fd01d628f80748043206c010884f004a008c08880b912f607d4419890310b2144c2608ad714ae275a05cc0b90049008640d8861109e022c1f5897b004a008c38881f50de202a405d8559032e05744288bc7118e192401040bb90ba009401186f11372220c047865d004102a64bd81f5002e0b9a047c0230e220094378801710ba1cb44dc8883077e19743e288370eb9022e42b802d805a059a039c0730eb101ee2d4800f02e2252c03b807a811307fc278403390662164019885480e709541a88368806b16a4007402d805a00d4012885d00e60fd440d4073903600d4012855510ba008c37886211372197432b87110e5a133c210801700e62eec3a2804306f22c243e4807d077d01ee0fc8192805b00d401184cf084200b44294035899e00d4012402d826a00b45a580250aaa008c378885d108a188426d8711162e26e432e86570e5a213c045807300ce01ea016c135002e0304016407b966e135c36684810ab60db2033c0250046019c637857115722caa016c02500461bc442e87110aaa2c5c39689b90cba195c2678421002e213c01683bf177e0082016c0250aaa008c26784210f8a1f1c3ae879b0ae22de434881e0804b0094016885680e7188411885d30baa0b1404487b909b100b6016807b03fa008c03989090de2252c257833a80f7005c0398909011e07f4011871110ba01ec3108b5b10a203044278ae5177e231c42d856d1a4e12a442a840706fe0aa2047c07b00e62424012806880f700b403d8c5f106501ee01181fd0e2201cc48480170de22174427833f07fe20cc481881b037a0b8c52c86890ada02ec6938855095e101c4a5837f10a21bc415c8875132e216c4638105074101ce012885703fa158c011802d0de2005c4dc86550f2e21444a583c7095e0b8c022c689108d00b601183a3004b00b400b8131004a25ec48d851d01aa008c39180a905ce12a40394025804a0354011885d0c42061414181310e2200b42678017103601ec287851b0726216402288550092063c047884f021a28ac5aa853706ce04f41a983ed0905023e48c808e80f700b4098801701aa061440d818f01da01ec08e84e902fa2f6c0bb819b065e0abc0ba8720823b005c08e407b835e16a418e807b09d207ec20d859912c5063e42e813101aa133c01189a914ce31dc32e85670a5e2ffa0c2c02d10a504c606a8025005a008c42e813110a626a41d6865716ba2e742a881c5123905ae378814b8d1e0b8a047cbc1063a2144047807a82630eec429402d81aa00b41018467004500b601280d5029604c428d801710360cfc254816b030a0f0c42888cb0caa13a44fc86b5082a07c4102830d00590616012885d00461bc406d8b81078621441da8c5d16ae0eb463b891d13f20bdc0f8416b90ba008c40d8283002e1c443788391109e20fc42883b518ba0ae443a83ad18ee2d620a5c479004504c606a81311036009442e80230e2221540a580dd01c60f0c42883b518ba24041d68c7711a206141148355073e084c137414b804a008c4fe81c308cd04c640d802500460a0c00b8391109e20fc0a58850823b16a418e411b81e204740c8410781220202076cbc110a1035600b80c386ea218203dc50b032e01ec2cc4025804a20ca051c6f114ce242c4754025804a035428e806119a6106c00b82790c7221740fe802301861bc4042842f0802028c42980ed0442003c078841506fa08544288809023611cc49f8a571a6903b62dd8613125608944f8829a81ab00940fe80ed020e035409880230e220506023885881ab041c06a81319096008a083c3bb0151035601186f1087a343c260851d1a8a2b5436881408153246c1f140a3804a0d8c061837d10a500960fe8023002e09e40128441095218e405180d50152040640d885909fa213a054c4cf0151035631c84a90882005c13c84cf162a02a6011885d0c2616ec378871118fa0b8c344868b0d66195439485d706ee14bc23e8c428147009431c851b0952008c061881b002e09e40fe80a901da03544268851141e028a076c0c310a5035601186f110ba16ec309843f08be10042eb8655010e1aca054cb1509e618e428d84a90882008c00b82790056214c03980a3004621740e989a90aa231dc1d686550fc21acc3ec8689074d01ce42881650ad601ca051c0230de21c443a2856d0b62023e1ea8176804b030c0fe8025011e02a440d84cf0089023e00b80a30e1618bc260850f00461bc4388808f101a213c63e856d05c62b54344810318aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4442e881b03a2000c2d589b9092e195c6118399109d000e00080250aba008c0e88c23121a0062000c001004600540018001003e0014011802d10ae005c01d801b13520ebc01e401b90ba008430985bb0076000c000801f004a008c016881b03ba26b44dc85490ab20ddc2eb803f003601240db8229027a02fc0c6401b8042000400f8023000a00ec40d802503ba000c4dc85490ab2217430983770b76175c01f8441087a1c4464f80231036007c388802d10ae009400b89791a322ffc42c856d0aee1304387850d00361ed201fc85d004600940168c4308d21a2c3e6840304821f5421940218046000400f8021002e00b442b80050076213401ec85112f60b9c1ea81f28043001401d8001003e0d8c01688570042008c40d802503ba1c4401e89791a322d545ff831b0aee170a010c001003e001401d802d10ae20cc1398021007a0094011881b003e1bc468c8bff05c60bf42bb8689004a005c5bb87b5085e32f201ec0230e2200944bc801917fd0086011803b103600940ee8001003e1c440168857022a16b44bc88588007000400f803b00060084012802310ba184c01e872703de197432b803f196e23cc5ff403f804a008c28081490fd9008601d800506c6012c000801f10ba000c01d86570caa008c3888025000a0d8c00b881b03ba327c01085a70b56125458c8833107a2152010c85d004a008c0ee865d0cae152439387e1171e2fc46758787013620c467a40038076000400f800506c600b442b8b7d0042000c40d80230e2200944bc8bff10b215b426085131501000e011802503ba00f4393890d0b4e15c4001831b17f500f6011885d004a2d746188bf119d5006e081889e800b00040118005002b1c8c08c4005807a217400286130b76008c000801f0e2200940168857002a206c0a085131372306c4894015800a00f4000801f00461bc44dc884f0036005201ec0230002007c42e865d0cae001438880250de200ec5ff887b193e2c243f986bf07e61c9c0a4403b8002214a002c0230002007c38880250de221740168857000a1884429803d13722e244da803f1036213c08882e317fe21642b685770b42144c01d83f712260c6c1918401044500fe42e8023004a00b442b884f022231f45aa856d08b600ea01ec001000a007c427885d0cba195c01186f1004a1884171887b17a61f7c3f0881504b20bfc1a98b7f042d001601080051036008c000801f0e220094378885d005a215c4198853109e044442c8513092604544dc85490ab2244c63e84010b420b8c5a782fd07ed00160108001003e008c01286f1026a00140ee8833109e072468c82e3113a1a2409a802d10ae009400b802304f218bc08085ad09161ed2002c001000a2192010c6550002007c01186f1002e20cc0438800803f008c037888a803315b401d400182c20004430400390ba008c37880250e221ca432e8b1711060de448e878b19ba33cc5834001805a215c001801900461bc4010885d0e220fac01e801f0e52220c32e816b0e8a0d8c01280230ae615c4584885903b6000200fc021004a008c37883eb007a15242ac801f14b20d8c01280230ae6168442c80018e1e008c01285770ae600b43ae875308d61e243e687ad000200fc02489fd0efa04f201fc023004a15cc42c856d10ba16ec3788621005a2f9c42a84110bf60ecc495825b1346362a01ec0230de221740128711007a1ca44418b170cba1d14011885d004a188400b856d0ae615c401d87e10092115c3ec810f090900f601186f110ba188401f86570b7a2e242ec823114b2008c012856d0ae6168401e803b0fae01244fe8cf90ea900fe01285590a92008c37887110fc21f643a2803d804600942b685730b3e10dc5d5803b90b22f6442a4001800200f45e1401980060064419401f80461bc400dc68b05c5006600b83850a49000e0458861109e008c012885d004201d437883eb005a000c2dd8019002a26e4047865d132e231443d80c48033217430985bb00461c4437880170cae31dc3458425135a0ddc2fc88c7042608d41df87a30f89005601285590a9221742dd802302221c44378802d0eba1f843e787d9003e006c367835106a61d6400a840b007e0064495401590ba184c0118025022200b4219846901fe24ac00a813c80070fac01080750046009442e87110de2005c05c85490152000c30f87450b4200ec06d81390346215201dc8511012168c03f8313032d006e0ac88810271001642e80030c3e009405c85490152156401181110e2200b400b89a9077e1f0c3e287c90f9e1e843ae85bd000a007c234801b0bb9007e01280230b420392002c0230de2217401680170822177411a8005041e1de43674003804a02e42a480a90ab2008c42e81110e221bc4016801f0cae1c9c3a287e10b3e16843e787d9086e000c2348cbd0705000e3f387bd0f5e1e9c3f080230de21c4442e87450182000c36585db0037005400cc01b027d000e01186f10006205417140038006008c012885d03921bc400b8ceb04ce0c9401d836d014a006409f40c18046009442e87110de200b400b80c1046a001410788ce8183008c42e86f10bb609a4365810506d5007e011802503920444378801713520efc3e187c5003e1f643ae8437197a1ddc05dc68d05c502a6011802503921c44378802d069e231c4cb80a90c920b3c0828bc702b2) (ReplayFast.packedGroup 6 0x7061218000837f17a400041bd843a00020ddc443000106e64108000836f1a1400041b3847e00020d7c0030471044e0898000835309b400041a3865600020cfc2bb0001066e0d980008327202c0004191987600020c7c2870001063626f8000830b000c69d417d93da00020bbc24b000105b64e2800082cf24dc00041618b8a00020aec9bb0001056654480008297000c223414993ba00020a0cd73000104fe5a380008273276c000413382da0002098c627000104b6559800082571fec00040cf819e000208fc6670001047600188488237093c000405380a6000208cc4a10001045e16f8000822b1674000410f86720002082c11700010406665800081ef256400040ed8ff20002074c7f5000103964d9800081c7365400040dd9aee000206acae30001034637380008197331400040c9929e0002062cc7f000103064c68000817f0b9400040b993fe0002054ca69000102960018664813b14cc000409b8cda0002047c6450001022e3348000810f08f4000407f848a000203ac633000101c620e800080df000c209406b8cee0002033c41f0001017e21180008097179c000403f8bde0002019c5c9000100b62e38000804f01ac000402580be0002011c4170001006e20c8000803318dc00040178dd60002008c01b10c2005c42980190022008c0008b7d0b8a1bac313845914be18143038af3004a10ec26081250a2626cc0aa837316750096000851f1ae5008e000885300222df42e286eb0c4e01e442688510066086c23940218376161200cc853103606bc00c802100022df42e286eb0c4e11643028b3b004e10ea010c0010032214c40d81af0b8a0514010802d116e10ec588401996fa009400c401790c2006c0118c9b00021bac00b8387007e1474101811b025a003c24c8276807f0004375801716fa00fc20c8c1d0a3e244c498403f800221642b987110b8a10ec1a386890c4e181201ac0010dd618fa019c0010dd6130c6c4402380021bac0118c9b005b000431385c5103620cc5be87110de2009401388550c4a0a3c1298a7d0c0d009e00086270b8a01e45be86eb083230744db865508e634f42618358804b0004313881b0b8a1bac402806b11ca21544af822500921894200826f0896094c5ea402380020e041c280268037006c430401f8a260e7200dc01b1036213c01188530b02007c012818303d62142012c581006600b4000840f0b8a1bac313806b08b2239403c83050c0d007e00088530dd6007c28e8183109621444ac88fd077600d2011c023004a00ee1c583148047008c5c6884f0e2200ec28e8203007b30043a2403b9ab6000408888590dd6188a011c023005a0092019c001139a147c11f8af31ae500b600086eb0fe1008e427803d003f00042e286eb0222216426085131366007c517885110062cea00fc8050001006e430801b000217143758853109e16040d7818310a2007c20786e5098a130c0958751001e03dc3738472803f000409a8853109e160442583bb0046007c01986270201006e00d802d0002213c1418025007622dc42a8049007a0ef453380d10066216201ec0010c4e01ac19f83570d6100ee00085c50c4e01e43758a431ab60444428806b10122164410830308e61c2c46e402d850600b2019c0010dd6143c26080e9197e21444018020805b213c012802308f1009600085c50c4e103c22c814f0c0e181429a8091069209346c3843b099230ea011c0010b8a189c375811110b21304385821110a22cec1958803063a344a010c0010b8a1bac59d401f800212343a88c1c80370004313801b003e11640a783490a621adc24a8ca8803f000400c83bd0c4e356c4d4865510661264491401b800217143138079109e006c2078459029e18141a48db3049a14d421d8669099211ca00dc479000200642e28627022206b4419885910a2130438580010dd6272c40186e480330bc400040038ba200060018025004600046f7806e800700b442b88530006049c000802500461c441e18851076a290200bcb4d070e144c57c8125033e2bd4403400390a6316400b800310c20004012855d00461c44378885d00320a0c4dc8883162e195432e884f00360cfc58986170d1e007c22080210c7607540c38132803f009401186f117ce1d1200dc85d000200942ae80230e221bc45218621109e214408888590982144c38583df0206006c42a8c7d0ada15c42818379085e1e7c12c83668037009401186f105620dea00cc003109e218400c885d000200942ae80231372197438886f11206290c42881a91106044442c88330036007c01081d510f62354171402190ba0004012855d00461bc444188f10b56052c58c401f90ba16ec01280230de221543a28a9317ce27c200dc51300461bc400b82b7101a1c2c007811f07bd006642e861f0c26009401186870065000e016885710a63164001802500022184002ca4305f1000e016885718b221840168857000200942ae802310ba000c4dc86570cba0014427881b10ba184c01186f1004a00042ae871103a216ac478854b07320de43d387e10f9e009400081d110ba16ec016801700462f9c59584690bf602742ed820b027e038c11a4005800a206a00ac0410895001642e8025004600043788c810c421574388802d002e07440388bd70b56152c58b80dd11a208a4242806680070004012855d0046)) (q (ReplayFast.packedGroup 6 0x560cd831d0336006c00b818d09de01fc614401180a20054008806390a6001c015405180c60052012c56318f202e46814015804a0054008886110a6014404e4025802a0044012804190c20afc4294025804a0054008886110a602a406a80b70c5500560128b4b002900de0e28036804b00441b080151936004425d8853004a0054430801110ae1fbc17c4025802212ec4298025002a0f0c48486f100222184388811300d220ca012c0a901ae009405483c30029009605d886100221bc43888555162e009402084bb103620cc42888550c4a01b41128ac300fa010c04640d78de2004400a862d16fa058406b885710c21c4455b8025032a195406f862d02c221640c58abb15d61a240078d250e81037e03881c5007d035e1e180a8804b15545cd8850802b00940158014816f0ee4488409d88b204c409584a90232063c05b406d802204c419f8029804e027200ac025002a00a42c0813100da04aa00ac0150022215c4308563171a1c4415f885314ce0ef408240419372195408f4015802a00940088857109e218402088530b02048c48d818310a216a417380f50b2101b622c80270c81010601280298262037c095401580da035c09c801110ae2e344298581109e218442a883300521c443128131004e31f43a18689002a0104279843b0512064a020c16110b21c2c303825306d20d9c1a98ac903562a5a00ac027026210240208015089e10bc24a8193065e1aca09cc011171a0094430813902fe056209cc711020900562048014820b04c419f802714fa1ac206bc02501ae004442b885310c2132c0918711123612a41618c7c81af0094381862d00da00941c888b101ad0216254833f004e1ae2036c06d010a0412095c40f02c211641d54123888a214a042c0250bc201b404281058b0204aa06acded1221021603680850246004442b884f10c22144455838b020a0cdc0d3879902720c3c1f481e701de0352091c0850c5e035e0b0884f1036214427e876704210216012817f10c101b6012806d010a004442b88530b02213c43080291036060c1db8850810b037c036c02500da004442b862f10a61604014881b034e009c03084a9010a09e467e829a80db035c4278851002218bc5c6806d02b20702036c81b09fa01b442c40d7804a2e3431788610e2212d44584025802202f4031802501ad037e22c82950bed035e008885710c2035c22c8131004e0cfc35840d7868215a2012c011004a02f204ac083012a05bc0cc402580c6009205dc01110ad009601280a9802202f2012c64f01ae009204bc5550e221bc455b887b1a621e7404b402581be048c05d802510c21c4427986f10022215c4278555179a2adc6ad82d50cb6198c16c887b026202a469887450fc221543ce87d9086e025c4198625051609643cf40978de21c4458b813507d60d144a582e3012e1a240f084548247037c05d802510c20e5437880110e22356c42b85550b162f3455b8b1705aa196c16d881b109e04c4054885512de09240738833068a01360268571030e2de2026c91d009a0d4412f8368815305845578473056202a205dc0250f32193c05d80de820b004431781a7066e0e2c0df81230532054c23782fa81771c2c2798025020a21841ca8711023e0fac378801110ae213c42a88330aaa2c5c05d88450c4a047c1f586f100220584098833f013a089410c842f128e15f411b828a81771bc443d80ba823f00440d38337041206fa082c17b0292069c19b81bf05da008c33a4025804a035e00882e0804b035c012864f01be131c08f810481ab18bc0be871b01a90416238846d002205844308d5b02ea04c408286d70a760ea41e2803f1b8e0b02012c0250c9d048e0e08122804b009406f40bb8de2004442b8861109e21544198bcd0e2218940fb83bf0f861f043e487d9086e251c23d8b4301761f9a091c0110c5e0cdc1c5815c823f058428c862d157610e409f89570622048c6d5811f0129037e06f885082bb06fc0be842681bf213c385816102620842012c6f110c21c2c0128205098e00440b08131067e02741e281b3038a361c40986070a8a1a2411640d780220b8400881b90c9e035c36b8159002221846ad83c501bd056642b8861109e22ac42840d78de20044236816102b21c2c0b084c70dca11b4008862f02ce0574082807f001e2aec40180d70d1215142b68741195e2fa20dcc64f002207e436a86d1004a081c102852b0371027604e820982a60bd2103c0250da200442cd820510ae206c42a8a19106508160b0862d087204fc10c8bad067e0bb2012c471002218bc0d38337037e0bd41768153027e27a40d38025129507e632781f9002211b40b0815982b204c408241598e1605843168439043205620fcc1a702cd06e64278a2f10a1044642788510222172c42c40f383f222440dc402186ba130407981291972008406c40fb80be03ec01a40f3802e003c07983650069004662c801084031894024844a82e730a400b893f001e14a40b984c90a89061e0c385a48127130c0ba80930a8907ee0ba819880032ec4000400380060d3203cc07900010386070800083f308ec00041f3916e00020f8c647000102ae055800083df0c0c00041ed8f7600020f5c87d000107a619e800083cb165c00041df854a00020b1c1630001075e15a800083ab09d400041c5848e00020d3c1a70001) (ReplayFast.packedGroup 6 0x141c58185068a069c08a80270532054c2f84029802221842aa8a67137219540148341077a21441e1884f008620cc12e80608087061404b402980221be44308555000a21544dc8655099e04d421e83eb067e00940148031009e0f0c428879713920f2c1e6807701da003c0eb85fc8053004441986f90e22155430c8b171372213c1e7825d0d1e1a2c01488450086126c5c2404380220f3c347825d0df215f43af8b7f00e500a600886f90e22155458b887b01322f8c052401b80360064430802906820be2014c0110032001442a881b10c2155437c86190052039c5808711162e133c1f58025106601240b583288053126c5124025800a0d14012401b80221be400c84cf000a21844278855103607dc3888555179a000c0e480e70caa00a40c28345004a162c09782d50cb60b6c124804c803302fc42b801900360044002843d186a00c670b80108037006c0188018807f036c54c403b802e0ab2018c011000a215440d8833108201240184035937225bc533403190c2206c0188011000a10f461181d1008615b409e84c10e1e3502018c0110df2001442a88610e22206c0b5803110b210c42f282410ae632f46cc868b021500c600b8005098207c4010402d806606cc0254021863a004438784c1087a03ec01a800f00ce2cb40108129197201f42a080d8803700640088185070a0d1409986f9000a10f443088551c2a2164027800f00a6272200cc0bf003200b400d886110ae193c054855d1902005c4dc83bd0caa07bc252401b805a215c00d864e805b0064014c011000a21041f588611066213c42a881b01521c441e7825d03921a3c1478889122e023200cc01910ad00960d3818500510066430864f030a0d1400c838b02fa006c2ae8c8113720ef432a81a7036e0bd404d805b0101006e00b8622803300441a28185002e206c00c8ca91ab6125401381a70d660bb40f5815a803300441a28185000a213c00b800d035a214407d8019063a00cc04380d300f207ac0c882710a8e02540fd80ad0d6d0066002803500ce168c00886f90126065c23983a505c600b40458afc801b00441a28005004e04540d382f500be0bb403b88ed00ca0a6a002c0bf10c2001400c81810019001600d8005001a356401f401b803200342b18856803300140f940138a3e006c00c4005800a2d2c00980250506193c028402590660014009864f0075004e0098860803301d40f44013800a003400c80110de61464006805900260e1c02e870f024a1a4c0ff84f10dc22cb402b815701b600c40128856802713cc2208833002601461e480a880270044379855d0e22299c394884f10ae0ef41e7868b00262cdc0284059801a00ec6ad81c08033146426080e500320e1c02e870f024a2cb404440198022077c2608177003600641f2801715e6068c0544019802e15743888a670e522bcc1de86550366045a002c861000a003400c809d1036010e61188590ae6326a00cc00d000a006442b881b0aba0484057400390ae206c001884e8033004400d8019001a001421f80430b6a2722021c81b0022006c0e88ca910b2213c24a810d11ea0542002c861008600140064043801a13cc021881b10ae052c4274043801a00560ef80db0a2213042ae801503be036c28884c1103601d40e8802714c61b6406040158aba206c6ad81d107ca298a006c00d0e060052011c56d036100560068015007e0a0c48481f300460f0c034403f80ea021201bc0170036146c0b184e90c22139a00ac00d1066317c0068833006e0054484826b0952022c0358d2708e603ac02c8158806f20cc00c8084801b0034021803710c207d401f805d10b2346c64d405d870e017450b403f8022155401f8283109e02a412e83c900c3004430d8a67069626e201fc03f106500de0068037001a07d419f8189139100de0e080a90b520c2403d807100ae00da028c27d0149010e42b851f12f6050201fc01100ea0e2c0308345053d003643080b7007e0034428812f114500fe01f800d016e218400886f30aaa014422083eb103620cc428861b0e2e2adc32a807f044a010c64d816b168a020c0468763130609f45b687d300dd020e00885550c361bcc021816b168a02343b9873f051501fe19f82f500ee272201fc00d016e00fc4308cdb11261c5c428403f801a02dc0548861066e00442aa86f3034e00644278851069e1c5c55b865505da00fc06588ed0802023c54184d508ba114c42c84b30a12040c1b5400d8786032405b800d00470044427881b044e20ca006c00d00fe021c00c800f100605c429d8d5d12960ea432882c8801b218400880190de6133c2aa80b90066002c069800d04e2142c011808319860f2438884b4817302e41a1894a8047008c01f86550922068463c40b98172004202cc179018a00440bc8019019e0f1c007833100b20a6c1e28280819f05d4238801906be252c1a18c470cf20ea2064c3c301920e442d187fc819316a406440b7816e215a064c011034e0cdc05cc019078a252c1408c46816f02dc43080b90066032406783c30665033e32a816c819300cc0d98075019102ee1fc81a88173006c00b831d09de1b7c26180cf02d901b600d831d00d902de00a80dd013902a6008884f11be20ca04ec011109e206c419885904ba2b1203ec02d08e501b600b84ef0dbe130c0798c2880a30e1400c81a702d1))) (q (q (ReplayFast.packedGroup 6 0xe340e18d01117a075200ccc591066000400680170a2a061400a8001001a147400b81e9034e07ac071400d801a049a009c10705dd0036000800d002625ea00ac00300020074429401380062854429400d801a004c0018aff10a5004e0118a15001a004c00880010de6186c00d843114b6251c0118d1b002a04245f74015802210c430d86f3023a005436285751749004e00682830022000c0008013087a216461a84c10a260064088838d01ca16a400f800e8043000c000801d87e220ca006c00d1066000c000872308a100360068019002e216400d8833002210c430c8027030a09e408a81a70802012c22485b9092a250c193401b8002004c42a401980220004009843d004e005c1f284c10a260394493893f09da003c071847f10fd00360118145001a20ca00ac01108621864379811d0d861c4c193863d04b6071a000c00306c2206c00a8001141e008a00ac01903f900060088023002a0ee400c84cf0de600040f98c49087a21540e7861910b210c4475872d0e621b1438a8663043d0066093881b002a2ac401140158186206c0118a0f1036004423a8861003200dc42a8001087a073c42c84310c32008c00a8833003601245d5820107b21f7423b8bef176a2d7c3f440158022000c30c8021071e005200cc81b0046000400c802910aa006c1ec8bef11c5006e0088833109e02a430e866f07ba089403b80e88033009c00b8001030a069c08a810f020200b402f80e3063a05ca002c02700ea12a40dd864d0a0e19c2000c00306c2049c008800510361be4388801b03e610f442a86190002008c64f88330092006442c84310fee17945d5857f08ee1fa45c3832303b238d400e8291172a22f40d74019802e1c3c0a1803f0ac10006008881b003607cc37c88550c321c4439184cf000a00840118285193e312439586630002216421880a306422a7c0854001802206140f9843d002e1c3c26080b50a1e051c65f8587001e000400c4021802206140f988550c3210f400b8027022a06f40d38279005a100402f804b001e16e40a388590bca229431e401b80061c8c002881b0036008c0ee8a1502ca00a401880170e1e13040d180208053009c00b8075005a01b200dc145004500360088185002e009c08d8115034e09e4087806703d61ac425880910a8d00160018361024e004440d800503e6215430c800d003600a442c401b80221c44287884f18fa20cc2b683e6801b0044001800503e6215430c8723071e003442c8581002b004408a809b080200e42f2400d8006001439185810022130428780e1030a07cc21e8017004e06f40d3804b182e24fc03e400580060e3c00680050046006c00a864e8047000c429401b8022206c42a88410e2207744278c7d10662f8c1e7819d0d1623ca00ac00d004e005c00a807503be00b418e400d80061c8c2c0400580220614087811b022a09e424480b28007003464d800300360034008884f000a2154011883304ba00cc42c851703c500ce00886190de610c469580ff06d1008e10181850045006e00181fd001a326c0028003001a006c00888551036213c620855f004b0a4c42c4023868a053c25785830d6d006e0088003001a001442a88331036186464d884f0036009409b8011000a215421e81cf10ae04841e48563004621441a7815e804b326c4278569004a353442c40258b1a053c257858e8037000c00d8024801b000c0fe8033001a000c5a58011000a2154427825d006a216447486cb0c7900d6008871104061bcc28b803c806700cc00181fc80670044002803b001a186c38886f30006215440d8431009200cc5d5820108ee010c147803504ae337c02283bd0276312446887f317ae1fac05040458022001401d84f3001a2154218881b00062eac24a89090b6e11e429340438e22009c1e689c90e8612bc022403b8022003430d87110006001442a8859103600ec147803500220974427870f000a215438886f3087a1d0c3a285f50ada2eac063849510ae029c693403b80060034141803b00220cfc01387110de61d0c3448c4b0d6900ee0018391107e02a2006c003001a00ec008802b10c21c44023403b801a20cc0018c5f006700440028855103600a64ba884e804707345d1401b80220cfc0138185022a046c0d386b103ca100424a84af089e00e404d829b070a23b4188828105de002c040400d800621640088005106610f40c2802b10c21c44006801b060e0ef4396856310ae005c28784c10ac226a465f80fd0caa033449180230a09006e484801b10ae00a4411884e805300ac43088ab0299006e00b850f098232fc2d9803b0b0e00cc00cc087032100360088833068a00ac0c28005087a009c08a81bd034e248c2008689001a00644818b4d008606d400b81ea80332184388881b068e15b4063885702421372006c11b095e061416589c90019000e05f80191936000c00c8051002200141c58185068a069423f81b48007006464d800300322184427805100221bcc40d83c910a2336c199834f10ea30dc62486550cc61fcc0f687ff092a28ac1f081db123a098c1b440038032326c00d84cf00060064012401b8032326c00c802910c2206c4278ca9013e009c00d4029803200a2012c1cb07220614006c00d004900a6427886110ae206c04f8833030a003200dc49503da20ca00cc0bf003600a400c40438022) (ReplayFast.packedGroup 4 0x5c0088019003607f4419861b07b221440108797085e007c42c80051a7d006e001800d01aa01042d4400f8046002c00c800f0052006c015c011087a007c65881fd10aa216421883d90043005c00886f317de214466c87170239007e00085170bc5006e001800d0002010400f40138002061413c8389033e0b1c007400b801a000c031801b003200840058833109e009c2af8013095201d4357400b801a002c011886101aa0afc40185ce8043006c00c8021001e00a4012c833109e004e2af885500260092014c02700ea037a010c003001a000400c8041001e007e48d80f480370034013818504f2045400c801b003b1d1c08d401b800200440d38055005e17c414d40198006003405e4017801a215a009c9eb002100360008011003225ec011800d0056074c0f9843d0036186c07880f90de607f400788550026213c61a885908623184000801112f6154400b80270366047405587110175004e00080030022006407c802300361014078800f050625ec1b180b10152009c0d982b301a204b413f836f0025006e62c80010032008c07880f9002e20cc0108185001e009c01640198022000c0008017001a147427584b309d2100447e80f7001e0c2c2b081f30032186c14180230de607f442a8859174a10c42b684fb0892040c24a81550b62)) (q (ReplayFast.packedGroup 2 0x2c00680090046001c0028001002200aa004c0030b0200340028023000e00040088009001e00340038024801f003400e81148003000c006800101aa01040b8891b01de065a002c00d0006018c002802300170034003801515fe07f2002c00d0006018c00580130046001400740118002009c2f981ba800b) (ReplayFast.packedGroup 0 0x3400180630046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475756 : (runProg 6 (evenMask 217) (s2475756,get4 s2475756 0) p2475756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h44 h58 h60 h64 h90 h94 h95 h110 h120 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475756 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,Z802,Z1712,Z2639⟩,⟨⟨(R Z295 u69 69),Z4063,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z969 u67 67),(R u37 Z1912 37),Z2796⟩,⟨(R Z491 u90 90),(R u7 Z1148 7),Z2205,(R u57 Z3014 57)⟩,⟨Z652,Z1387,(R Z2404 u39 39),Z3417⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3960,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u65 Z853 65),Z1756,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z343 7),Z4138,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1022,(R u120 Z2049 120),Z2843⟩,⟨Z525,Z1196,Z2267,(R u57 Z3124 57)⟩,⟨(R u7 Z707 7),(R (R Z1473 u31 31) u157 157),Z2439,Z3491⟩⟩,⟨⟨⟨Z157,Z3994,Z157,Z157⟩,Z902,Z1818,(R u37 Z2706 37)⟩,⟨(R u1 Z395 1),(R Z1072 u69 69),(R u121 Z2093 121),(R u57 Z2922 57)⟩,⟨Z573,(R u120 Z1224 120),(R u101 Z2317 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u95 (R u71 Z751 71) 95),(R Z1525 u26 26),(R u57 Z2499 57),Z3599⟩⟩,⟨⟨⟨Z187,(R (R Z4032 u26 26) u90 90),Z187,Z187⟩,Z932,Z1866,Z2772⟩,⟨Z447,(R Z1099 u150 150),Z2152,(R u121 Z2943 121)⟩,⟨Z605,(R u121 Z1280 121),Z2347,Z3327⟩,⟨Z779,(R u95 Z1598 95),Z2577,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1727,Z2643⟩,⟨⟨(R u7 Z305 7),Z4073,(R u7 Z305 7),(R u7 Z305 7)⟩,Z982,(R u101 Z1932 101),Z2806⟩,⟨Z499,(R u71 Z1167 71),Z2220,(R u121 Z3038 121)⟩,⟨Z665,Z1428,Z2411,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3964,(R u65 Z65 65),(R u65 Z65 65)⟩,Z868,(R Z1761 u97 97),Z2676⟩,⟨⟨(R u71 Z362 71),Z4145,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1032,(R u120 Z2054 120),(R u120 Z2889 120)⟩,⟨Z535,(R Z1206 u56 56),(R Z2274 u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z720 7),(R (R Z1498 u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨Z161,Z4002,Z161,Z161⟩,(R Z911 u90 90),(R (R Z1839 u44 44) u164 164),(R u37 Z2716 37)⟩,⟨(R u1 Z402 1),Z1077,(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨Z579,(R u120 Z1228 120),Z2332,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z765,(R u95 Z1583 95),(R u121 Z2523 121),Z3604⟩⟩,⟨⟨⟨Z261,Z4041,Z261,Z261⟩,Z944,Z1870,(R u120 Z2780 120)⟩,⟨Z458,Z1121,(R Z2165 u110 110),(R u121 Z2978 121)⟩,⟨(R Z625 u5 5),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2353,Z3359⟩,⟨Z787,(R u95 Z1605 95),Z2590,Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,(R u1 Z821 1),(R Z1734 u33 33),Z2647⟩,⟨⟨(R u71 Z321 71),Z4106,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1941 101),(R (R Z2829 u39 39) u56 56)⟩,⟨Z509,(R u71 Z1174 71),Z2251,(R u57 Z3106 57)⟩,⟨Z683,(R (R Z1444 u90 90) u124 124),Z2418,Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,Z880,Z1773,Z2683⟩,⟨⟨(R u71 Z366 71),Z4153,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1053,(R Z2059 u103 103),(R (R u120 Z2907 120) u128 128)⟩,⟨(R Z544 u67 67),Z1213,(R u37 Z2281 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z736 71),Z1508,(R Z2483 u110 110),Z3519⟩⟩,⟨⟨⟨Z178,(R (R Z4018 u26 26) u90 90),Z178,Z178⟩,(R Z916 u90 90),Z1845,(R u101 Z2742 101)⟩,⟨(R u65 Z421 65),Z1087,Z2124,(R u121 Z2930 121)⟩,⟨Z593,(R u57 Z1250 57),Z2339,Z3317⟩,⟨Z771,(R u95 Z1588 95),Z2541,Z3637⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4045,(R Z270 u5 5),(R Z270 u5 5)⟩,Z950,(R u101 Z1901 101),Z2786⟩,⟨Z470,(R Z1126 u94 94),(R Z2169 u110 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z631,(R (R Z1367 u31 31) u155 155),Z2385,Z3382⟩,⟨Z794,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2594,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3940,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z840 65),Z1752,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z339 7),Z4112,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1018,Z2026,(R u120 Z2836 120)⟩,⟨(R Z519 u3 3),Z1184,Z2258,(R u57 Z3116 57)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z1469 u31 31) u157 157),(R Z2432 u103 103),Z3472⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,(R Z889 u26 26),Z1799,(R u120 Z2692 120)⟩,⟨(R u71 Z370 71),Z1060,(R u57 Z2074 57),(R (R u120 Z2911 120) u128 128)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1220,(R u37 Z2290 37),(R (R (R (R Z3208 u94 94) u110 110) u125 125) u128 128)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1515,Z2488,Z3548⟩⟩,⟨⟨⟨Z183,(R (R Z4026 u26 26) u90 90),Z183,Z183⟩,Z922,Z1853,Z2760⟩,⟨Z436,Z1094,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z597,(R u121 Z1274 121),Z2343,Z3322⟩,⟨Z775,(R u95 Z1592 95),(R (R Z2563 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨Z288,Z4056,Z288,Z288⟩,Z961,(R u37 Z1907 37),(R u120 Z2792 120)⟩,⟨Z481,(R u7 Z1132 7),(R (R Z2193 u44 44) u171 171),(R u57 Z3010 57)⟩,⟨Z644,(R u95 Z1378 95),Z2394,Z3388⟩,⟨Z798,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2616 u179 179),Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,Z803,Z1723,Z2640⟩,⟨⟨(R Z296 u69 69),Z4064,(R Z296 u69 69),(R Z296 u69 69)⟩,Z970,(R u37 Z1913 37),Z2797⟩,⟨Z493,(R u71 Z1158 71),Z2217,(R u57 Z3015 57)⟩,⟨Z656,Z1391,(R Z2406 u39 39),Z3420⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3961,(R u65 Z62 65),(R u65 Z62 65)⟩,Z859,Z1758,Z2663⟩,⟨⟨(R u7 Z344 7),Z4140,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1023,(R u120 Z2051 120),(R Z2858 u103 103)⟩,⟨Z526,Z1199,(R Z2270 u124 124),Z3158⟩,⟨(R u7 Z710 7),(R u95 Z1485 95),Z2444,Z3493⟩⟩,⟨⟨⟨Z158,Z3997,Z158,Z158⟩,Z903,Z1819,(R u37 Z2710 37)⟩,⟨(R u1 Z396 1),(R Z1073 u69 69),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨Z574,Z1225,(R u101 Z2320 101),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z758,(R u95 Z1580 95),(R u57 Z2503 57),Z3601⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z4033 u26 26) u90 90),(R Z188 u67 67),(R Z188 u67 67)⟩,Z935,Z1867,Z2773⟩,⟨Z451,(R Z1100 u150 150),Z2158,(R u121 Z2944 121)⟩,⟨Z609,Z1341,Z2348,Z3328⟩,⟨Z780,(R u95 Z1600 95),Z2584,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),Z1728,Z2644⟩,⟨⟨(R u7 Z314 7),Z4077,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1934 101),Z2817⟩,⟨Z500,(R u95 (R u71 Z1169 71) 95),Z2221,(R u121 Z3039 121)⟩,⟨Z668,Z1437,Z2412,Z3430⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3968,(R u65 Z66 65),(R u65 Z66 65)⟩,Z871,(R Z1762 u97 97),Z2677⟩,⟨⟨(R u71 Z363 71),Z4146,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1046 u5 5),Z2055,(R u120 Z2897 120)⟩,⟨Z538,Z1209,(R Z2275 u124 124),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z723 7),Z1502,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4009,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z912 u90 90),(R (R Z1842 u44 44) u164 164),(R Z2722 u181 181)⟩,⟨(R Z410 u137 137),Z1080,(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨Z588,Z1229,Z2333,(R u95 Z3256 95)⟩,⟨Z768,(R u95 Z1584 95),(R u121 Z2525 121),Z3613⟩⟩,⟨⟨⟨Z264,Z4042,Z264,Z264⟩,Z945,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2781 120)⟩,⟨(R Z461 u26 26),(R Z1123 u94 94),(R Z2166 u110 110),(R u121 Z2980 121)⟩,⟨Z626,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2354,Z3372⟩,⟨Z788,Z1606,Z2591,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z823 1),(R Z1735 u33 33),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,Z999,(R Z1957 u110 110),(R (R Z2830 u39 39) u56 56)⟩,⟨Z512,(R u95 (R u71 Z1175 71) 95),Z2253,(R u57 Z3110 57)⟩,⟨(R Z699 u94 94),(R (R Z1446 u90 90) u124 124),Z2420,Z3449⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3981 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z367 71),Z4160,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1054,Z2064,(R u120 Z2908 120)⟩,⟨(R Z545 u67 67),(R u120 Z1215 120),(R u37 Z2284 37),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1509,(R (R Z2484 u110 110) u128 128),Z3525⟩⟩,⟨⟨⟨Z179,(R (R Z4019 u26 26) u90 90),Z179,Z179⟩,Z917,Z1848,(R Z2748 u125 125)⟩,⟨(R u65 Z422 65),Z1089,Z2126,(R u121 Z2932 121)⟩,⟨Z594,(R u57 Z1251 57),Z2340,Z3318⟩,⟨Z772,(R u95 Z1589 95),Z2548,Z3641⟩⟩,⟨⟨⟨Z284,Z4048,Z284,Z284⟩,Z952,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2788⟩,⟨Z473,(R Z1127 u94 94),Z2170,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z632,Z1369,Z2388,Z3384⟩,⟨Z795,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2606,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3942 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z843 65),Z1753,(R u60 Z2656 60)⟩,⟨⟨(R u7 Z340 7),Z4113,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,Z2029,(R u120 Z2837 120)⟩,⟨Z520,Z1187,Z2260,(R u57 Z3117 57)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z1470 u31 31) u157 157),(R Z2433 u103 103),Z3473⟩⟩,⟨⟨⟨Z152,Z3987,Z152,Z152⟩,Z891,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2697 u124 124)⟩,⟨Z386,Z1064,(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u120 Z1221 120),(R u37 Z2291 37),(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,⟨(R u71 Z746 71),Z1516,(R u57 Z2490 57),Z3550⟩⟩,⟨⟨⟨Z184,(R (R Z4027 u26 26) u90 90),Z184,Z184⟩,Z924,Z1854,Z2762⟩,⟨Z440,Z1096,(R (R Z2142 u58 58) u170 170),(R u121 Z2937 121)⟩,⟨Z598,(R u121 Z1276 121),Z2344,Z3323⟩,⟨Z776,(R u95 Z1594 95),(R (R Z2565 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨Z290,Z4057,Z290,Z290⟩,(R Z964 u67 67),(R u37 Z1908 37),(R u120 Z2793 120)⟩,⟨Z484,(R u7 Z1135 7),(R (R Z2194 u44 44) u171 171),(R u57 Z3011 57)⟩,⟨(R Z647 u69 69),(R u95 Z1384 95),Z2395,Z3390⟩,⟨Z799,(R u95 Z1637 95),(R Z2618 u179 179),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,Z804,Z1724,Z2641⟩,⟨⟨(R Z298 u69 69),Z4070,(R Z298 u69 69),(R Z298 u69 69)⟩,Z971,(R u37 Z1915 37),Z2798⟩,⟨Z496,(R u71 Z1161 71),Z2218,(R u121 Z3036 121)⟩,⟨Z659,Z1425,(R Z2408 u39 39),Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3962 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z864,(R Z1759 u97 97),(R u60 Z2667 60)⟩,⟨⟨(R Z360 u136 136),Z4141,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1025,Z2052,(R u120 Z2886 120)⟩,⟨Z529,(R Z1204 u56 56),(R Z2272 u124 124),Z3166⟩,⟨(R u7 Z714 7),(R u95 Z1487 95),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨Z159,(R (R Z3999 u26 26) u90 90),Z159,Z159⟩,Z906,Z1822,(R u37 Z2712 37)⟩,⟨(R u1 Z398 1),(R Z1075 u69 69),(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨Z575,(R u120 Z1226 120),(R (R Z2325 u110 110) u125 125),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z761,(R u95 Z1581 95),(R u121 Z2516 121),Z3602⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4035,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z938 u3 3),Z1868,(R Z2776 u56 56)⟩,⟨Z453,(R Z1102 u150 150),Z2159,(R (R u121 Z2945 121) u125 125)⟩,⟨(R Z621 u5 5),Z1355,Z2349,Z3351⟩,⟨Z782,(R u95 Z1603 95),Z2588,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z817 1),Z1729,Z2645⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4078,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1937 101),Z2821⟩,⟨Z503,(R u71 Z1171 71),Z2222,(R u121 Z3040 121)⟩,⟨Z671,(R (R Z1442 u90 90) u124 124),Z2414,Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3972,(R u65 Z67 65),(R u65 Z67 65)⟩,Z876,(R Z1763 u97 97),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z364 71),Z4148,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1050,(R u120 Z2056 120),(R u120 Z2901 120)⟩,⟨(R Z540 u67 67),Z1210,Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z728 u31 31) u143 143),Z1503,Z2466,Z3505⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4011,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z914 u90 90),(R (R Z1843 u44 44) u164 164),(R u101 Z2729 101)⟩,⟨(R u65 Z415 65),Z1081,(R Z2112 u97 97),(R u57 Z2928 57)⟩,⟨Z591,Z1235,Z2335,(R u95 Z3257 95)⟩,⟨Z769,(R u95 Z1585 95),(R u121 Z2529 121),Z3632⟩⟩,⟨⟨⟨Z267,Z4043,Z267,Z267⟩,Z947,(R u101 Z1891 101),(R u120 Z2783 120)⟩,⟨(R Z465 u26 26),(R Z1124 u94 94),Z2167,(R (R Z2998 u90 90) u124 124)⟩,⟨Z628,(R (R Z1365 u28 28) u155 155),Z2382,Z3373⟩,⟨Z790,Z1620,Z2592,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z825 1),Z1749,Z2650⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4108,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1004,Z2011,(R u120 Z2833 120)⟩,⟨(R Z514 u3 3),Z1182,Z2254,(R u57 Z3111 57)⟩,⟨(R Z700 u110 110),Z1447,Z2421,Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z885 u26 26),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z368 71),Z4161,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1056,(R u57 Z2067 57),(R (R u120 Z2909 120) u128 128)⟩,⟨Z546,(R u120 Z1217 120),(R u37 Z2285 37),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨(R u71 Z740 71),Z1510,(R (R Z2485 u110 110) u128 128),Z3545⟩⟩,⟨⟨⟨Z181,(R (R Z4022 u26 26) u90 90),Z181,Z181⟩,Z919,Z1850,Z2753⟩,⟨(R u65 Z424 65),Z1091,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨Z595,(R u57 Z1253 57),Z2341,Z3319⟩,⟨Z773,(R u95 Z1590 95),Z2560,Z3642⟩⟩,⟨⟨⟨Z285,Z4049,Z285,Z285⟩,Z954,Z1905,(R u120 Z2790 120)⟩,⟨Z477,(R Z1128 u94 94),Z2188,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z635,(R u95 Z1372 95),Z2389,Z3385⟩,⟨Z796,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2613,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z847 65),Z1754,Z2657⟩,⟨⟨(R u7 Z341 7),Z4132,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1020,(R (R Z2034 u39 39) u56 56),(R u120 Z2839 120)⟩,⟨Z522,Z1193,Z2262,(R u57 Z3118 57)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z1471 u31 31) u157 157),Z2435,Z3475⟩⟩,⟨⟨⟨Z155,Z3990,Z155,Z155⟩,Z894,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2700⟩,⟨Z387,Z1067,(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1222,(R Z2299 u173 173),Z3211⟩,⟨(R u95 (R u71 Z748 71) 95),Z1520,(R u57 Z2493 57),Z3551⟩⟩,⟨⟨⟨Z185,(R (R Z4028 u26 26) u90 90),Z185,Z185⟩,Z926,Z1859,Z2770⟩,⟨Z441,(R Z1097 u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨Z599,(R u121 Z1277 121),Z2345,Z3324⟩,⟨Z777,(R u95 Z1595 95),(R (R Z2566 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨Z291,Z4058,Z291,Z291⟩,(R Z966 u67 67),(R u37 Z1910 37),(R u120 Z2794 120)⟩,⟨(R Z487 u90 90),(R u7 Z1139 7),(R (R Z2195 u44 44) u171 171),(R u57 Z3012 57)⟩,⟨(R Z649 u69 69),(R u95 Z1385 95),Z2398,Z3413⟩,⟨Z800,(R u95 Z1638 95),(R Z2619 u179 179),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3816,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z808,Z1726,Z2642⟩,⟨⟨(R u7 Z304 7),Z4071,(R u7 Z304 7),(R u7 Z304 7)⟩,Z973,(R Z1931 u166 166),Z2799⟩,⟨Z497,(R u95 (R u71 Z1163 71) 95),Z2219,(R u121 Z3037 121)⟩,⟨Z664,Z1426,Z2409,Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,Z865,(R Z1760 u97 97),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z361 71),Z4142,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1028,(R u120 Z2053 120),(R u120 Z2888 120)⟩,⟨Z531,(R Z1205 u56 56),(R Z2273 u124 124),Z3178⟩,⟨(R u7 Z716 7),Z1490,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3496⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,Z909,Z1831,(R u37 Z2714 37)⟩,⟨(R u1 Z401 1),Z1076,(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨Z576,(R u120 Z1227 120),Z2330,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z764,(R u95 Z1582 95),(R u121 Z2519 121),Z3603⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4038,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z940 u3 3),Z1869,(R Z2777 u56 56)⟩,⟨Z455,Z1114,(R Z2164 u110 110),(R u121 Z2977 121)⟩,⟨(R Z623 u5 5),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2351,Z3353⟩,⟨Z785,(R u95 Z1604 95),Z2589,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3824,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u1 Z819 1),Z1732,Z2646⟩,⟨⟨(R u71 Z320 71),Z4105,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1938 101),Z2824⟩,⟨Z505,(R u95 (R u71 Z1172 71) 95),Z2250,(R u121 Z3041 121)⟩,⟨(R Z674 u142 142),(R (R Z1443 u90 90) u124 124),Z2415,Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,Z877,Z1765,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z365 71),Z4152,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1051,(R u120 Z2057 120),(R (R u120 Z2906 120) u128 128)⟩,⟨(R Z541 u67 67),(R u120 Z1212 120),(R u37 Z2278 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u71 Z733 71),Z1504,(R (R Z2482 u110 110) u128 128),Z3506⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z4017 u26 26) u90 90),(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z915 u90 90),(R (R Z1844 u44 44) u164 164),(R u101 Z2736 101)⟩,⟨(R u65 Z418 65),Z1083,Z2117,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z592,(R u57 Z1248 57),Z2336,(R (R Z3258 u125 125) u128 128)⟩,⟨Z770,(R u95 Z1586 95),(R u121 Z2532 121),Z3635⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4044,(R Z269 u5 5),(R Z269 u5 5)⟩,Z948,(R u101 Z1892 101),Z2784⟩,⟨Z467,Z1125,(R Z2168 u110 110),Z2999⟩,⟨Z629,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2383,Z3380⟩,⟨Z791,(R (R (R Z1627 u28 28) u31 31) u160 160),Z2593,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z833 u145 145),Z1750,Z2651⟩,⟨⟨Z334,Z4109,Z334,Z334⟩,Z1017,Z2022,(R u120 Z2834 120)⟩,⟨(R Z515 u3 3),Z1183,Z2256,(R u57 Z3112 57)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z1468 u31 31) u157 157),Z2424,Z3470⟩⟩,⟨⟨⟨Z87,Z3983,Z87,Z87⟩,Z887,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2689⟩,⟨(R u71 Z369 71),Z1058,(R u57 Z2070 57),(R (R u120 Z2910 120) u128 128)⟩,⟨Z547,Z1219,(R u37 Z2287 37),(R (R (R (R Z3207 u94 94) u110 110) u125 125) u128 128)⟩,⟨(R u71 Z742 71),Z1514,(R (R Z2487 u110 110) u128 128),Z3546⟩⟩,⟨⟨⟨Z182,(R (R Z4025 u26 26) u90 90),Z182,Z182⟩,Z921,Z1851,Z2758⟩,⟨(R u65 Z430 65),Z1093,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨Z596,(R u57 Z1254 57),Z2342,Z3321⟩,⟨Z774,(R u95 Z1591 95),(R (R Z2562 u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨Z287,Z4053,Z287,Z287⟩,Z958,(R u37 Z1906 37),(R u120 Z2791 120)⟩,⟨Z479,Z1129,(R (R Z2191 u44 44) u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z637,(R u95 Z1373 95),Z2392,Z3386⟩,⟨Z797,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2615 u179 179),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z849 65),Z1755,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z342 7),Z4135,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1021,(R (R Z2035 u39 39) u56 56),(R u120 Z2841 120)⟩,⟨Z523,Z1194,Z2264,(R u57 Z3123 57)⟩,⟨Z705,(R Z1472 u157 157),Z2437,Z3488⟩⟩,⟨⟨⟨Z156,Z3991,Z156,Z156⟩,Z897,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u37 Z2703 37)⟩,⟨(R u1 Z389 1),(R Z1070 u69 69),(R Z2086 u33 33),(R u57 Z2921 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u120 Z1223 120),(R u101 Z2313 101),Z3225⟩,⟨(R u71 Z749 71),(R Z1521 u26 26),(R u57 Z2497 57),Z3598⟩⟩,⟨⟨⟨Z186,(R (R Z4029 u26 26) u90 90),Z186,Z186⟩,Z928,Z1865,Z2771⟩,⟨Z444,(R Z1098 u150 150),Z2145,(R u121 Z2942 121)⟩,⟨Z602,(R u121 Z1279 121),Z2346,Z3325⟩,⟨Z778,(R u95 Z1597 95),(R (R Z2567 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨Z293,Z4060,Z293,Z293⟩,(R Z968 u67 67),(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨(R Z490 u90 90),(R u7 Z1145 7),Z2198,(R u57 Z3013 57)⟩,⟨(R Z651 u69 69),(R u95 Z1386 95),Z2401,Z3415⟩,⟨Z801,(R (R Z1658 u94 94) u128 128),Z2636,Z3752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475756 ok2475756)
