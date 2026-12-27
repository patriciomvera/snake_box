import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 155653) (lf 155653)) (lf 10773096719422698307588) (lf 15906480325) (lf 679987)) (node (node (lf 253969) (lf 15302230060) (lf 253969) (lf 253969)) (lf 7315234859) (lf 999917878962077846) (lf 3211543)) (node (node (lf 99516339626117) (lf 16644595832) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 53332555735073) (lf 3195205)) (node (lf 6375596059) (lf 11953832472922519257092) (lf 132506789388457) (lf 3309933))) (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 53331750395977) (lf 17248919773)) (node (node (lf 2214731785) (lf 126455917625396) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 136903762026649) (lf 3178785)) (node (node (lf 84023517546408279781031942) (lf 15033172047) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711606425) (lf 13060772241828601151522) (lf 3260747)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 1941613) (lf 3473785))) (node (node (node (lf 73735) (lf 126454307012636) (lf 73735) (lf 73735)) (lf 6715398561535624495238) (lf 8855446076609906933904) (lf 1157561459784024256)) (node (node (lf 1812111379) (lf 136351656640566) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 53332555767885) (lf 3309867)) (node (node (lf 1261025489527668744) (lf 131955623329876) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 532533) (lf 13208364209916567142438) (lf 3539287)) (node (lf 123705863954589) (lf 128107668906183) (lf 69826572574827) (lf 11274616839))) (node (node (node (lf 40134926082057) (lf 15302197288) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331913224) (lf 120960776315076) (lf 3514795)) (node (node (lf 46730922074117) (lf 647235) (lf 46730922074117) (lf 46730922074117)) (lf 8855301943827497287824) (lf 1826911) (lf 3391803)) (node (node (lf 10470252690) (lf 16644866168) (lf 10470252690) (lf 10470252690)) (lf 17248559295) (lf 66528037642281) (lf 3473761)) (node (lf 6644080675) (lf 1695949) (lf 62129722499121) (lf 1695751)))) (node (node (node (node (lf 548899) (lf 100065759117336) (lf 548899) (lf 548899)) (lf 99517413499043) (lf 15906480269) (lf 25233924200)) (node (node (lf 9961593105864873607174) (lf 11543756844) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421184014633310388236) (lf 136903762043093) (lf 3375385)) (node (node (lf 6641530511650192507012) (lf 116561655005256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 170427993604118) (lf 1585320401323032608) (lf 3227975)) (node (lf 10805829783) (lf 112713432342661) (lf 136905372803273) (lf 3342703))) (node (node (node (lf 2483200005) (lf 94568469331996) (lf 2483200005) (lf 2483200005)) (lf 56627600613411) (lf 62128917192777) (lf 25636626526)) (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 136903761928345) (lf 3522851)) (node (node (lf 118209782145171) (lf 15435874383) (lf 118209782145171) (lf 118209782145171)) (lf 12148088985) (lf 129757943210180) (lf 3178833)) (node (lf 53328528777241) (lf 7896134315035445444742) (lf 16175177957) (lf 3219847))) (node (node (node (lf 1122439) (lf 94569274638376) (lf 1122439) (lf 1122439)) (lf 22542605918217) (lf 1744981) (lf 3219847)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 12839366271999406604316) (lf 3375413)) (node (node (lf 10805780629) (lf 15302574166) (lf 10805780629) (lf 10805780629)) (lf 434205) (lf 1071984270166769830) (lf 3244381)) (node (lf 106113677893777) (lf 7969930299079227113608) (lf 69826572574767) (lf 12080021511))) (node (node (node (lf 110512261243017) (lf 11275321384) (lf 110512261243017) (lf 110512261243017)) (lf 15637815465) (lf 990910679573102740) (lf 3227913)) (node (node (lf 46732801122309) (lf 14228676692) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 69825498701911) (lf 3195197)) (node (node (lf 51129237020685) (lf 15436071014) (lf 51129237020685) (lf 51129237020685)) (lf 1153027620231053472) (lf 132506789404901) (lf 3162467)) (node (lf 87650737709102135901454371) (lf 5436448837) (lf 13577312604388730732592) (lf 14362402902)))) (node (node (node (node (lf 1335429) (lf 109961363914776) (lf 1335429) (lf 1335429)) (lf 125905692598437) (lf 647239) (lf 141303956185305)) (node (node (lf 1695889) (lf 13087703092) (lf 1695889) (lf 1695889)) (lf 1062944631225090188) (lf 136903762043081) (lf 3490073)) (node (node (lf 30238247673875) (lf 126457259802696) (lf 30238247673875) (lf 30238247673875)) (lf 12282405033) (lf 8302034753247350751392) (lf 3408201)) (node (lf 14966579355) (lf 125907840311429) (lf 9150666052579047833768) (lf 3482023))) (node (node (node (lf 11074084997) (lf 10469531676) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 101553901283135817486237712) (lf 17249018081)) (node (node (lf 10805715081) (lf 12214460470) (lf 10805715081) (lf 10805715081)) (lf 26941189365801) (lf 9150593986187708924056) (lf 3227943)) (node (node (lf 18143619768341) (lf 16643981391) (lf 18143619768341) (lf 18143619768341)) (lf 16711688361) (lf 1062977070777794724) (lf 3391829)) (node (lf 35736342700049) (lf 44535120453701) (lf 16175177901) (lf 3408255))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (lf 57727112241161) (lf 1531274456545771588) (lf 3285391)) (node (node (lf 15944596496403) (lf 117660629778496) (lf 15944596496403) (lf 15944596496403)) (lf 91882494649641645491191824) (lf 123709890928797) (lf 3522869)) (node (node (lf 14563877001) (lf 14362329174) (lf 14563877001) (lf 14563877001)) (lf 4362444829) (lf 1908841) (lf 3244383)) (node (lf 7084274890716363292816) (lf 8560262142083443753096) (lf 110620845065368920025317422) (lf 12885426183))) (node (node (node (lf 42334217707533) (lf 11543273516) (lf 42334217707533) (lf 42334217707533)) (lf 7181017131) (lf 1540282755446358038) (lf 3244303)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 417827) (lf 69825364418591) (lf 3375425)) (node (lf 990879889489084564) (lf 680003) (lf 136905372803303) (lf 3359079)) (node (lf 93469629776035) (lf 5167947789) (lf 9445818464107210014928) (lf 1867911)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 1695943) (lf 140754200363224)) (node (node (lf 1695903) (lf 116560312827956) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 136904298930389) (lf 3244315)) (node (node (lf 47832447000599) (lf 14227767375) (lf 47832447000599) (lf 47832447000599)) (lf 12953510041) (lf 9445746396616225063072) (lf 3539273)) (node (lf 1318945) (lf 8412670170696942895236) (lf 7449960547) (lf 3375481))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (lf 127004935774371) (lf 132505178546321) (lf 17248821441)) (node (node (lf 14027071633) (lf 123157516910646) (lf 14027071633) (lf 14027071633)) (lf 35737416605737) (lf 1810525) (lf 3457321)) (node (node (lf 10330320810210796666888) (lf 117661971955796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1116998272919437480) (lf 56631493189671) (lf 3359063)) (node (lf 87045020344130017658339344) (lf 12101532526851584983048) (lf 15906480301) (lf 3539327))) (node (node (node (lf 40134925950981) (lf 13892911144) (lf 40134925950981) (lf 40134925950981)) (lf 10920688686960707141640) (lf 1531274456545656852) (lf 3416479)) (node (node (lf 15944596496389) (lf 131954281152576) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607917) (lf 121510330736797) (lf 3473719)) (node (node (lf 6107144219) (lf 136354475212896) (lf 6107144219) (lf 6107144219)) (lf 105565935550622) (lf 66527500755017) (lf 3342687)) (node (lf 1335331) (lf 876621) (lf 1974385) (lf 1597575))) (node (node (node (lf 112710479093893) (lf 13892943916) (lf 112710479093893) (lf 112710479093893)) (lf 11678351531) (lf 122060287959238) (lf 3375377)) (node (node (lf 99516339658901) (lf 15436636262) (lf 99516339658901) (lf 99516339658901)) (lf 3557072917) (lf 1843297) (lf 3506497)) (node (lf 1302559) (lf 1613893) (lf 136904835915945) (lf 3539303)) (node (lf 29140078370853) (lf 14027432133) (lf 9445818464106941382832) (lf 16107233392))))) (node (node (node (node (node (lf 286725) (lf 92369177608216) (lf 286725) (lf 286725)) (lf 10773132750418740527108) (lf 13758931085) (lf 203416228479026)) (node (node (lf 385041) (lf 126455380754476) (lf 385041) (lf 385041)) (lf 3288703013) (lf 122060220711062) (lf 3227927)) (node (node (lf 117108525670533) (lf 1597566) (lf 117108525670533) (lf 117108525670533)) (lf 170427993702438) (lf 1585320401457348688) (lf 3227973)) (node (lf 6375596055) (lf 11953868503918561476612) (lf 136904835899593) (lf 3211631))) (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (lf 8412526037914533249156) (lf 62127843418185) (lf 17181802716)) (node (node (lf 3288473609) (lf 131953475846196) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 136904298930377) (lf 3244321)) (node (node (lf 118207768879251) (lf 15034081376) (lf 118207768879251) (lf 118207768879251)) (lf 12953493673) (lf 130307766132901) (lf 3293515)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 62129722712109) (lf 3506553))) (node (node (node (lf 188423) (lf 131951865233436) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 5839167571) (lf 3162371)) (node (node (lf 1812127763) (lf 12214845494) (lf 1812127763) (lf 1812127763)) (lf 62125695672337) (lf 53332555767837) (lf 3522861)) (node (node (lf 119307280507029) (lf 136353669906516) (lf 119307280507029) (lf 119307280507029)) (lf 532525) (lf 131407143297191) (lf 3359067)) (node (lf 88521223381137) (lf 128107668906181) (lf 62129856929839) (lf 11275395112))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11342766245) (lf 120960776315028) (lf 3547567)) (node (node (lf 46732801155093) (lf 1695811) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 53332690034775) (lf 3473723)) (node (node (lf 10604470418) (lf 1867902) (lf 10604470418) (lf 10604470418)) (lf 17248559281) (lf 62129453998121) (lf 3490145)) (node (lf 2886000675) (lf 1679555) (lf 13577312605488510992464) (lf 1695879)))) (node (node (node (node (lf 9518817198302440767492) (lf 105563317338136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 8707854109071898083468) (lf 3080313)) (node (node (lf 1187975) (lf 100067638165556) (lf 1187975) (lf 1187975)) (lf 97318390243469) (lf 119311441764505) (lf 3408153)) (node (node (lf 7822122132367603810436) (lf 117661166649416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282290327) (lf 141302345490593) (lf 3293511)) (node (lf 14966595743) (lf 125908377215173) (lf 136905372803241) (lf 3375473))) (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 53331750363153) (lf 210015244632158)) (node (node (lf 5436219409) (lf 12214362166) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 9150593986187843240136) (lf 3178789)) (node (node (lf 118209782210711) (lf 15436734566) (lf 118209782210711) (lf 118209782210711)) (lf 16711590057) (lf 129757943210148) (lf 3211601)) (node (lf 35736342732817) (lf 8486430125394151096454) (lf 132507057823949) (lf 3416479))) (node (node (node (lf 1237127) (lf 98967321215016) (lf 1237127) (lf 1237127)) (lf 57727112241189) (lf 51132995624981) (lf 3227907)) (node (node (lf 10403111059) (lf 12885549120) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 12839352759550854397980) (lf 3391797)) (node (node (lf 14563877013) (lf 126458199326806) (lf 14563877013) (lf 14563877013)) (lf 368669) (lf 127558852591782) (lf 3277149)) (node (lf 123705863938193) (lf 8560226109437932765320) (lf 69826438324327) (lf 12080701492))) (node (node (node (lf 6198790635083801870468) (lf 98967589650476) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560081976655523119240) (lf 1761367) (lf 3326217)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 450611) (lf 53332690001951) (lf 3244349)) (node (node (lf 88521223348365) (lf 136355548954736) (lf 88521223348365) (lf 88521223348365)) (lf 1597507) (lf 136904835916005) (lf 3195235)) (node (lf 11208532131) (lf 6241787981) (lf 141303419314385) (lf 15033171975)))) (node (node (node (node (lf 1597573) (lf 10201194520) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 778319) (lf 17249018089)) (node (node (lf 1302663) (lf 109963242962996) (lf 1302663) (lf 1302663)) (lf 1062946280693858444) (lf 119311441666201) (lf 3522841)) (node (node (lf 47830433718291) (lf 131954818023496) (lf 47830433718291) (lf 47830433718291)) (lf 12282405017) (lf 9445746397716005191840) (lf 3424585)) (node (lf 12819095703) (lf 125908377182341) (lf 9150666052578913616040) (lf 3359091))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 123709085556937) (lf 17249018049)) (node (node (lf 11879456905) (lf 13893025846) (lf 11879456905) (lf 11879456905)) (lf 35737416622121) (lf 6376104027) (lf 3309863)) (node (node (lf 13745439023113) (lf 16644694136) (lf 13745439023113) (lf 13745439023113)) (lf 16711688345) (lf 1892455) (lf 3424597)) (node (lf 53328528744465) (lf 44535120437257) (lf 132507057627309) (lf 3441023))) (node (node (node (lf 22541129293829) (lf 13087604776) (lf 22541129293829) (lf 22541129293829)) (lf 26940786647049) (lf 1531274456545771540) (lf 3293443)) (node (node (lf 29138736029715) (lf 123158187999296) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783085) (lf 15101305037) (lf 3359031)) (node (node (lf 7969714099905612644488) (lf 15302656096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557138461) (lf 66528037642343) (lf 3277151)) (node (lf 8265006124671624773784) (lf 647245) (lf 132507192058031) (lf 12886007872))) (node (node (node (lf 42334217674757) (lf 13087637548) (lf 42334217674757) (lf 42334217674757)) (lf 7181000739) (lf 1540278906820018198) (lf 3260687)) (node (node (lf 117108525670547) (lf 1867843) (lf 117108525670547) (lf 117108525670547)) (lf 417811) (lf 105784551419033653416149022) (lf 3408193)) (node (lf 990879889489084556) (lf 811075) (lf 132506789404873) (lf 3424615)) (node (lf 1351717) (lf 7315628109) (lf 9445818464107210014896) (lf 15435874311)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 1827023) (lf 2105581)) (node (node (lf 1695919) (lf 117659824472116) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 123709622493337) (lf 3277083)) (node (node (lf 47832446984211) (lf 14228774996) (lf 47832446984211) (lf 47832446984211)) (lf 16711688375) (lf 7181492323) (lf 3162443)) (node (lf 18144022470681) (lf 8412670172895966150788) (lf 7449960491) (lf 3408249))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 8265082710607389065360) (lf 141303956250849)) (node (node (lf 14027202705) (lf 15302311990) (lf 14027202705) (lf 14027202705)) (lf 26941055115281) (lf 53332555817045) (lf 3522857)) (node (node (lf 1261025489527685140) (lf 123159530176596) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1116998272919339160) (lf 13208364209916567371846) (lf 3424599)) (node (lf 87046200935750735069642768) (lf 12101532530700077023240) (lf 1080994217999302828) (lf 10200743943))) (node (node (node (lf 22541666230281) (lf 116559507521576) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929636) (lf 121510599237829) (lf 3424517)) (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 14832803997) (lf 3506487)) (node (node (lf 10404368998033204142098) (lf 15033417824) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565935485086) (lf 66527500754985) (lf 3375457)) (node (lf 2617548835) (lf 876611) (lf 62129856946257) (lf 13422362631))) (node (node (node (lf 112711552966797) (lf 116559775957036) (lf 112711552966797) (lf 112711552966797)) (lf 11678343330) (lf 999917878962077846) (lf 3457297)) (node (node (lf 117108525703317) (lf 16107044931) (lf 117108525703317) (lf 117108525703317)) (lf 1387137825643986964) (lf 53332690051153) (lf 3522881)) (node (lf 2214846487) (lf 46734412161093) (lf 128108608430249) (lf 3211625)) (node (lf 24741763391493) (lf 14832771277) (lf 9445818463007429755056) (lf 16643981319))))) (node (node (node (node (node (lf 286739) (lf 94568200896536) (lf 286739) (lf 286739)) (lf 95119098552483) (lf 15906611405) (lf 2039929)) (node (node (lf 647185) (lf 131952938975276) (lf 647185) (lf 647185)) (lf 7315234853) (lf 123709622509781) (lf 3277079)) (node (node (lf 117110136348821) (lf 13422420040) (lf 117110136348821) (lf 117110136348821)) (lf 170427993702422) (lf 1585320401457348640) (lf 3342661)) (node (lf 10551960966121102983190) (lf 117111747322053) (lf 136904835899561) (lf 3285391))) (node (node (node (lf 4630585349) (lf 10201579544) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 62128917192781) (lf 210015244632158)) (node (node (lf 5435957257) (lf 136351522422836) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 123709622395033) (lf 3277089)) (node (node (lf 118208171548823) (lf 1867855) (lf 118208171548823) (lf 118208171548823)) (lf 12953493657) (lf 128108474179749) (lf 3342667)) (node (lf 18143888220177) (lf 98531217821735768159698950) (lf 62129722466349) (lf 3539321))) (node (node (node (lf 319495) (lf 136349911810076) (lf 319495) (lf 319495)) (lf 1384489) (lf 6107603027) (lf 3187075)) (node (node (lf 82814444134824463330082835) (lf 12885450816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416572945) (lf 53332555702301) (lf 3178801)) (node (node (lf 119307817394327) (lf 14228111444) (lf 119307817394327) (lf 119307817394327)) (lf 532509) (lf 130857454854342) (lf 3178845)) (node (lf 106113677893785) (lf 128107668971721) (lf 69826572574823) (lf 11543085063))) (node (node (node (lf 110511187370117) (lf 131952670539816) (lf 110511187370117) (lf 110511187370117)) (lf 11342749833) (lf 118761551593620) (lf 3383707)) (node (node (lf 46731190509573) (lf 1695939) (lf 46731190509573) (lf 46731190509573)) (lf 434227) (lf 69825498701915) (lf 3522875)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 17248559265) (lf 66527500509225) (lf 3514795)) (node (lf 6644097059) (lf 13826097346) (lf 13577312605488510992432) (lf 14227767303)))) (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 125906229436579) (lf 1695823) (lf 25233924200)) (node (node (lf 1302673) (lf 105565196386356) (lf 1302673) (lf 1302673)) (lf 792728653582860428) (lf 136904298930391) (lf 3424537)) (node (node (lf 7822230218758660702340) (lf 123158724870216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 104465886920854) (lf 141302345441441) (lf 3342663)) (node (lf 10671579287) (lf 117111478853765) (lf 132506789159081) (lf 3441009))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 62127843385361) (lf 210015244632158)) (node (node (lf 82209907429036952849055752) (lf 13087719478) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8781505959783715651750) (lf 9150593986187843240088) (lf 3309861)) (node (node (lf 6715326495144419672198) (lf 16107044943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711590041) (lf 127558718357668) (lf 3342673)) (node (lf 53328528777233) (lf 8486466157489704943750) (lf 132507057823917) (lf 3359103))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 26940786663433) (lf 46734814781461) (lf 3252619)) (node (node (lf 84672462880915) (lf 13893107776) (lf 84672462880915) (lf 84672462880915)) (lf 91880723694654925561987088) (lf 123709890928845) (lf 3473717)) (node (node (lf 10805780617) (lf 131955757547606) (lf 10805780617) (lf 10805780617)) (lf 4362510381) (lf 1071984270166769830) (lf 3162463)) (node (lf 123708011454621) (lf 8560262138234951729288) (lf 69826438324271) (lf 12214255623))) (node (node (node (lf 1155085) (lf 100067101294636) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 52232641372183) (lf 3162383)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 69825498701855) (lf 3277117)) (node (node (lf 121506572181645) (lf 16107159664) (lf 121506572181645) (lf 121506572181645)) (lf 565315) (lf 128108608659657) (lf 3228003)) (node (lf 11476967587) (lf 6241755205) (lf 141303419314353) (lf 15033491552)))) (node (node (node (node (lf 1204359) (lf 13892780056) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 909391) (lf 17249018073)) (node (node (lf 1433735) (lf 12080242740) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 136903762043033) (lf 3162395)) (node (node (lf 30238650343447) (lf 136352864600136) (lf 30238650343447) (lf 30238650343447)) (lf 16711606453) (lf 9445746397716005126304) (lf 3457353)) (node (lf 14966579351) (lf 7822338331541218279556) (lf 7449976939) (lf 3391859))) (node (node (node (lf 11074117765) (lf 109961632350236) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 132505178579145) (lf 17248952545)) (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (lf 62125695688745) (lf 6376087579) (lf 3375401)) (node (node (lf 18143619768329) (lf 1032271) (lf 18143619768329) (lf 18143619768329)) (lf 16711491737) (lf 61029808365639) (lf 3490133)) (node (lf 53330676293657) (lf 12101532530700077023300) (lf 15906676941) (lf 3473791))) (node (node (node (lf 22541666164741) (lf 109962437656616) (lf 22541666164741) (lf 22541666164741)) (lf 57727112224777) (lf 1531270608053633044) (lf 3326211)) (node (node (lf 46730922074131) (lf 15302393920) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 15101304989) (lf 3408183)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 1423172670111186972) (lf 62129454243913) (lf 3293535)) (node (lf 8265006124671624741008) (lf 630851) (lf 131957436039342) (lf 1597447))) (node (node (node (lf 95118293082253) (lf 109962706092076) (lf 95118293082253) (lf 95118293082253)) (lf 10994736874783114616866) (lf 1540282755446259734) (lf 3293455)) (node (node (lf 117110136283283) (lf 1867971) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 105785658223678075989245982) (lf 3440961)) (node (lf 990878240020267148) (lf 1614019) (lf 132506789404841) (lf 3457383)) (node (lf 24741763391523) (lf 7315496973) (lf 8892402629997261095088) (lf 15436144742)))) (node (node (node (node (lf 1597603) (lf 15302066200) (lf 1597603) (lf 1597603)) (lf 125906229436549) (lf 1958095) (lf 2105565)) (node (node (lf 927837191354318982) (lf 123157382692916) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 136903762026697) (lf 3326235)) (node (node (lf 84022336846697872777953286) (lf 14362001487) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282306713) (lf 6913024035) (lf 3195211)) (node (lf 53328528793629) (lf 1630279) (lf 7181459499) (lf 3424633))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 127005875298467) (lf 8855378520966094717072) (lf 141303956250817)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 53332555816989) (lf 3195179)) (node (node (lf 1261021641035644936) (lf 15302557780) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1116998272785121432) (lf 13208364209916567371814) (lf 3473751)) (node (lf 87046201075363972919820304) (lf 12101532530700077006856) (lf 1957999) (lf 10201653272))) (node (node (node (lf 40133852274697) (lf 117659019165736) (lf 40133852274697) (lf 40133852274697)) (lf 10920940888539839889416) (lf 119311307415701) (lf 3449251)) (node (node (lf 46731190542357) (lf 12885934144) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607889) (lf 14832738461) (lf 3522871)) (node (node (lf 87421711769747) (lf 15436906598) (lf 87421711769747) (lf 87421711769747)) (lf 1581121) (lf 57731273269289) (lf 3408225)) (node (lf 2885984291) (lf 876635) (lf 62129856913457) (lf 13422878792))) (node (node (node (lf 918828891648401540) (lf 117659287601196) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 122060287959190) (lf 3490065)) (node (node (lf 99516071190661) (lf 16107724912) (lf 99516071190661) (lf 99516071190661)) (lf 12148056213) (lf 53332690051105) (lf 3547567)) (node (lf 6375612447) (lf 46734143692805) (lf 136905372803301) (lf 3391851)) (node (lf 29139809902597) (lf 15906513101) (lf 811091) (lf 16644104312))))) (node (node (node (node (node (lf 548883) (lf 98966247473176) (lf 548883) (lf 548883)) (lf 125905424130211) (lf 14832738445) (lf 25233924200)) (node (node (lf 385055) (lf 136350985551916) (lf 385055) (lf 385055)) (lf 59926403915789) (lf 119311441764553) (lf 3326231)) (node (node (lf 117110136283269) (lf 13893173320) (lf 117110136283269) (lf 117110136283269)) (lf 1396146124410372118) (lf 1585320401457250336) (lf 3211591)) (node (lf 10805829787) (lf 125907840344261) (lf 128108474212521) (lf 3309935))) (node (node (node (lf 2483134469) (lf 92369446043676) (lf 2483134469) (lf 2483134469)) (lf 30239321546787) (lf 53331750395921) (lf 25636626542)) (node (node (lf 3288604689) (lf 12080627764) (lf 3288604689) (lf 3288604689)) (lf 12819226795) (lf 136904298930329) (lf 3391779)) (node (node (lf 118209782161559) (lf 1867983) (lf 118209782161559) (lf 118209782161559)) (lf 16711688373) (lf 130307497435301) (lf 3440973)) (node (lf 35736342732825) (lf 127008023060679) (lf 1639370194860736556) (lf 3187075))) (node (node (node (lf 581639) (lf 10470015004) (lf 581639) (lf 581639)) (lf 26940786663461) (lf 5704933395) (lf 3195139)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 51132995575837) (lf 3309873)) (node (node (lf 14563877015) (lf 123159664394326) (lf 14563877015) (lf 14563877015)) (lf 434221) (lf 130857454854310) (lf 3195229)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 62129856897071) (lf 11543830572))) (node (node (node (lf 110512261177481) (lf 136350717116456) (lf 110512261177481) (lf 110512261177481)) (lf 15637749925) (lf 120960574849172) (lf 3178761)) (node (node (lf 46732801187861) (lf 14227767363) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 53332690034719) (lf 3178813)) (node (node (lf 6241394717) (lf 136354877866086) (lf 6241394717) (lf 6241394717)) (lf 141300197630113) (lf 13282196226605860044872) (lf 3539297)) (node (lf 6644129827) (lf 1679437) (lf 13577312605488242360368) (lf 14228185172)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 663631) (lf 25233924200)) (node (node (lf 1433745) (lf 12080144436) (lf 1433745) (lf 1433745)) (lf 1062946280693907596) (lf 123709622509721) (lf 3473689)) (node (node (lf 1237015) (lf 15302459464) (lf 1237015) (lf 1237015)) (lf 12953510069) (lf 9445746397716005191888) (lf 3375433)) (node (lf 12819095707) (lf 125908377247941) (lf 136904835670185) (lf 3457393))) (node (node (node (lf 78582687194285503361908741) (lf 105563585773596) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540153895) (lf 62128917192721) (lf 17249018097)) (node (node (lf 10805715085) (lf 109963377180726) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 9150593986187843141784) (lf 3211559)) (node (node (lf 1253401) (lf 16107823216) (lf 1253401) (lf 1253401)) (lf 12953395353) (lf 129757741613220) (lf 3375445)) (node (lf 53330676293661) (lf 1646665) (lf 16175177933) (lf 3383707))) (node (node (node (lf 1630343) (lf 105564391079976) (lf 1630343) (lf 1630343)) (lf 57727649128487) (lf 51132995510293) (lf 3260675)) (node (node (lf 1220629) (lf 116561118134336) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 15101305045) (lf 3506485)) (node (node (lf 14563942553) (lf 136353804124246) (lf 14563942553) (lf 14563942553)) (lf 4362510365) (lf 130857387475110) (lf 3211615)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 69826438291503) (lf 12214919222))) (node (node (node (lf 24740152582149) (lf 105564659515436) (lf 24740152582149) (lf 24740152582149)) (lf 3020251171) (lf 1540282755446358086) (lf 3211535)) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 69825364451415) (lf 3350935)) (node (node (lf 720662262378037388) (lf 16644030584) (lf 720662262378037388) (lf 720662262378037388)) (lf 581699) (lf 128108608659625) (lf 3260771)) (node (lf 11476983971) (lf 7315497029) (lf 141303419117745) (lf 1867783)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 1712335) (lf 16712016089)) (node (node (lf 1433759) (lf 13893009460) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 123709622493385) (lf 3195163)) (node (node (lf 47830836387863) (lf 13422805064) (lf 47830836387863) (lf 47830836387863)) (lf 12953510057) (lf 9445746397715736690848) (lf 3490121)) (node (lf 8191210140627843104918) (lf 8412634141899923931268) (lf 7315742763) (lf 3252619))) (node (node (node (lf 13221601413) (lf 13892812828) (lf 13221601413) (lf 13221601413)) (lf 88859811120685952352403462) (lf 132506252353737) (lf 17248952513)) (node (node (lf 11879587985) (lf 117659958689846) (lf 11879587985) (lf 11879587985)) (lf 62126769446959) (lf 12765570287955625000986) (lf 3424553)) (node (node (lf 18143619751945) (lf 1695870) (lf 18143619751945) (lf 18143619751945)) (lf 864791196094234776) (lf 61029808365607) (lf 3539285)) (node (lf 53330676293649) (lf 12101424440460528091144) (lf 15906676909) (lf 3506559))) (node (node (node (lf 40133852209157) (lf 11274936360) (lf 40133852209157) (lf 40133852209157)) (lf 57727649128457) (lf 12544200348022960848916) (lf 3350935)) (node (node (lf 46732801122323) (lf 126456722931776) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 14832804045) (lf 3424567)) (node (node (lf 1946378259) (lf 131956428636256) (lf 1946378259) (lf 1946378259)) (lf 105565935550638) (lf 62129454243881) (lf 3318163)) (node (lf 8265006124671490523280) (lf 745549) (lf 131407076245678) (lf 1105987))) (node (node (node (lf 95118293049477) (lf 11543371820) (lf 95118293049477) (lf 95118293049477)) (lf 96218878664867) (lf 122610110881991) (lf 3326223)) (node (node (lf 86321931657349) (lf 15435874371) (lf 86321931657349) (lf 86321931657349)) (lf 3557187621) (lf 123160269275294) (lf 3473729)) (node (lf 990879889489035404) (lf 1630403) (lf 136904835915977) (lf 3506535)) (node (lf 29139809902627) (lf 100344827939109294114897932) (lf 9445818464107209818288) (lf 16107044871)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 1712209) (lf 1941725)) (node (node (lf 1187857) (lf 15302295604) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 119311307448473) (lf 3522847)) (node (node (lf 84023517438318590189256710) (lf 14362992726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16711606441) (lf 7181459491) (lf 3244363)) (node (lf 35736342749209) (lf 56630687899719) (lf 13355938164705535475754) (lf 3449251))) (node (node (node (lf 1105927) (lf 15302098972) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 8855446076609906966672) (lf 141303956119745)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 35737416605713) (lf 51133398294557) (lf 3244331)) (node (node (lf 1261025489527685128) (lf 126458065109076) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 172626681348122) (lf 13208337187768711561254) (lf 3490135)) (node (lf 106113677910173) (lf 128106595147973) (lf 62129856929895) (lf 10470088732))) (node (node (node (lf 40134926016521) (lf 123156577386536) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331929608) (lf 121510330671253) (lf 3482023)) (node (node (lf 29138736029701) (lf 13423370312) (lf 29138736029701) (lf 29138736029701)) (lf 7084346957107568115856) (lf 1008927826794610844) (lf 3359035)) (node (node (lf 10604478619) (lf 16107995248) (lf 10604478619) (lf 10604478619)) (lf 175926222913568) (lf 66528037642313) (lf 3440993)) (node (lf 3422855203) (lf 12175328519692063703106) (lf 62129856716849) (lf 647175))) (node (node (node (lf 139271) (lf 123156845821996) (lf 139271) (lf 139271)) (lf 3288703019) (lf 118761685827734) (lf 3358995)) (node (node (lf 117110136316053) (lf 16643981379) (lf 117110136316053) (lf 117110136316053)) (lf 12148048020) (lf 53332689952801) (lf 3178821)) (node (lf 2080595991) (lf 46734412128261) (lf 132506789388489) (lf 3195245)) (node (lf 88253503491431971867082756) (lf 14832738501) (lf 811059) (lf 1106046))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d409d418d8196063254bc341152e2ace31988dc955706d45454aa983522a2a553c37908b12a962518a998b061862545c061028129a631986228177229c481893707ca2a9c4bc80bb05a62374305879b0cb21b2c5548a6903e627e64fc896294d30b9417d8347019e038c444882512a301ec226c1c502ed0b4e1a088a6824b161c29540bb920624dc55388a71516254430284490ffe245c05d896907562a943cd879d0cb21974365875f155204940a1c34111b902ee481893707ca2a7448b88a7154e2a2c4a88903126e25e41a088dd155625b42af860d0f42197c38a879d0cba1d7c3cd86590e621b2c30282e508920f94311863912b610a45348125073a0ed41bc89630a5e02ec0f9844d05f5049648b8903126e25e4555896d0c4618e44ad8429114e0b940a181bf024a138452c850702e20b4c067814583e60bea092c47909060494258414389ee11e424184b102860514091816302e129a649b8a99076a0e745344ab18ade14aa557c07b02ed2ab60718454955718dc0eb4aa9920624dc54e83e4817724dc1a3888900f602ec20583790a4a115414980cf06ce05da05dc441011e02ec0f64aa79542229a552c5590c192a8e1c3852895172a2c550c349108d2a2e550861b05ca2a8c067860b0f361964365873105f6282c0f9837915152a8e550861d0c360b94481893707ca0d041a388dd111201ec0bb8367038a0a4c41281f31453038c5144aa1920624dc54b83e4953f10240bb4a9d8b6a258a54dc2db0bf52a661bc852912c52a5e49b890306920d1c423888912f22a262dc86228e37240c49b871b07c90b562da852a85a7240c4538199019e1ffc169882501f603dc0758945003e0b5453ec34711110b56481893712f2188c319896f0c6e25b4544863912b60f9403d8291052607bc15782d50c1e1e6c3ce87a112c6196432e865f0a5614bc398878d0e2a0de41c38459122e16442808a7c85a7240c49b8979114e0f940978347111201ec148817305260324169827b0022258c086838f0a5d1c860fd82608ca30f7c3288720952b0de4201845502e618040aa833f068609b414888889527043c5164a9180f60a4a324c2eb0222045400586470c9219bc0448a8f84560c0a546c2a503de09ea545c52f12c52a262a8852b12c506360c68162950f01843078a8302792a16307813b15071e8c540c7650d2129fe4c6868c94fb179c1da85bd073a153a53dc56308520eea53cc3a70ada152a53bc22f060529d60218045060d29ce117855d04b929c60eb83ff07c911a6267849908d11ce63d7873894df02dc04e4a6d8436082c00f4a6b842a0e4c2964a698a8a152c15585d48f5b1eb43d786c894cf20dc41983e494cb01941c683cc8e37261c1c284608c8b191438d83de94c71714530c4e90c55297e3d4864694bb0eb42bd83a883af188c2d783e483a7074c04681d694b7028c050835e94b3064427b4a57888611c252ac3b9014a0ed2529c5650c1d29464a0863512751cce3cf8732949f17142f14a2994520bea526c3a70905292e26a880094931c741ef4a47820a28e2522c34710d916762ce833e948723542d488d8948313a43144a3f8cca1eb43144a3d8b121862219c4330a3128ee07d8a3989b6118a51bc20905fd28d610c89fa946716c43114a318c1228be32f87a0945b0e9c23f4a2b8b5214aa514c6cb144f1964512c79b0c15288e50588d094430b8c50fc99905f5287617182fa9437007c1ba8377079928661718302942f18c44694a158cbe1b32509c41708320f3a501ca0313fd28462848a0f8cba1d7a506c9870c45282e2218454932f1bd432e879d0c151bee1af89970df5282610889fa940f1a0434bc7a90d2d281607a80cc940727dc3064a01871614b24ffc4c308b127f634086bd8f521af24fdc5b70a5527e61c3852e93ef26143cd49f586520cbc44649f38656201a474c8e9003d27c621b83ce93df0cd44f6c329114927ae4498213121d27a62a9860893cf0e2c29449e58fce246c04e49e381fe11a24f0c89f0afe228a4efc88d0c6622924eec4a90926253a4edc56b0c3127664da875a93af14bc4eac3ff0c45274e4c886b493a31b4c3d78688939f02241ef866f0f521c724e6c4d108c5272e2be86189393100431149c7899e118a4e2c6f90ec71d943b149c38bca18944e0c9b50f1526fe20283e4933f267c3d649a98df626a431447738f3e1dca4dec4cf0936118a36ec6630db926ee2db82111373161429549b7898606bc28249b58f5e1eb24d9c2c706bd26c63cf879c935f0634065812c935b083410e801e9357138431249a98cc61ee24d3c7b30daf1e7c36b49a58f66268e3cf873a934306d41af499f8f5e1bc2368c6630da11e4e3c98602933b0224031866d0f4e199a4cdc10505fd19de38686578112195c33b49998da2265e30686630f4926561bc84548b5b16b410c852a8e6b198439a41ed85260a3c0f6827a932726443cc47718f5e1dc24c8c7af0da5263e3ce898d8f3e1bd24c5c00b0112191c3d4866e8c9b002c325c64d0c95262633186fa930f135c1f249858f561cc24c1c0cf05fd260600583df0c961e5c38f497f8f561b2a0e5c66d0f4e1b120e0c1cb038202724bec22f0a7a25ee2ff830292f313741f2497788e2180418244c5884a131428444e3897a138c2824975871611824b9c95d0aa6257a4b8c343110d) (q (ReplayFast.packedGroup 6 0x1e443c7469f8f221dd233fc7910e2912de3d784b6818b1ebc06246038f2a180a2cfc77d0b3d14863b685208cfb1da4290467b8ede148233cc76b0a4112de3a184b687ef1c9c1fb43df8e460f7a0f4c6a903d119d635381e8830b1a7c0c240c58cfe0312056c67b015919c633e80ac8cdb19e405640898cea022232dc66d0111194e3388088805f196c017400b8ca6002a327c64f0015195632a800a937f2bc44df4ab98ac62ae2538c04315ad1c7620a871c8f3b157c3ce499d86ea29c2348c041133913362668690964f12445164a65893e299252ec37714b92c961758304846f011411b411d8086047211ac045046914861b985208863103c218438186da0e022e8c4150ba113d620984f489e7104c279438386da0e0a031c04100c50e9602383a48747011c1d143a1808e0e82090c0430241047e021811e960b105c582439586ea0e52035c04900d510f620b843c8883105c220443b882e10ea21fc417087d04b6025812c848701341214241809a090227bc41b09ed0e5e1ba839687330dd41cc45d5883a17521d6c37707590ea61bb83a88baf10742eb43ab86ee0eaa52cc41b14b126be02589ae9647120c48f4b21874e151258fc443023211c258ec5950c4919ce33980889637047c52fc00b14be1a02323c64700152c66117825c962f15844af47938bc617a42e082c9139d1b9637e86e48dbf1ebc36f464382e603240bb42018016080432187a70d551e0e2708a3e8c971ebc3c9435982b6002c325869886af0d6404b83568e3b0f7c2e8871d0f521e0a58ac9b50f312c4e2028407051d289e247847c87f70fec20285f68d97038c51386ca89df13c427789ce961b2c3404443b18a060ec42374b118b7a153a587c08903722c3633687a70d412c2e20d84170a2d12061d38480961308941178a79110519ce3c28672960f11b429f4b0587f610fa581c42f0592179a57ac2e314ed26fe57a89be87370dd41cd4b01874e11e235cc2fb0d72096a57fc12308f92bf6221845295f7107420c854c937f26fc2fd4af98b7a189a57bc3ff07f60f1a4d5c5bd13552bce57985650ab2218a57ac37506ee0f1a579c8550ab62442578c41d082e17e2577c5610c112bb62bf852895d7043c574c4e108f9085610a852a838701d40e1817695cf1e9c321800a8e071e5c3814ae5852e1792507c56d0a8919a63cb86688e7704640d484710a0a283c39d47258e4a0f7a570c0bb1289284621583ba8f3b10a43078a110f392b763af850895b7038c0a04ad7822a04444c54aa180c21cc621483bc8d971b2c3988a9d85f618042294a1589c2120a35cca150d7129f6114853e94db04641824a0d859a072e0e5808893f306a4284468d8f3e1a324d6c95b0c7223724b1c963130f25e430d8937120602ec4a2898707ca1ffc1c7852f08ce26b445389f914da29f24fcc0f3154126b607a89ac8d271e940a086638cc61a4a337c66f011125e64b18937120602ec4a283e50b6a283238dc0bb128a127c38d491786f20ee2444c4610296119a348c51907f211820c8c19102c519662bb861881772b7405d8903126e0f944238979153a188a05dc0bb0cb2245c481893707ca186c4fc465d80f60a420ebc7a50dba29da05dcad710d21a4446e8659122e02ec481893707ca2b6c4bc82fd0cba0abc16382b912da22242d7843503ae18bc03d896f02ea07b4147818d054a0aa415385f5061a15cc461896915bf08bc369465d81760bf456d8903126e25e434888dd07ca1ffc1a188890b72082410b807b0c46007c0ba817702ba06641af86f50cba1e745708adf12de18c40ea808f016e07b2517ca2f0d712b8e175830295c302ec196896f15bf2b7c307465f8cbe1ae256fc659122e240c49b83e50aa2258c2da8aa295bb1a441a288dc95b71a4446e8ad9868a211a56bc903126e0f9405d8659122e258c2da821302492b562dc8a908da70bac18186658da61994569c7990c15264e4c9860c95a31e64306469181761a4419188688d231a444b14649828204ec02d8648959f0ff41fd862293ef110c30689f708a51a4605d8659122e240c49b83e50b6a0e1c294852f0aa2160c2b6857f03e608644b7896912da222415e86911597096c518ca310d711a46117830f118519665658903126e0f944b185b5017619644b7863311ba1a4455dc6130a551a4610c86908d6f1e7c35b46599596240c49b83e512c616d405d865911ba18dc31c896d12b6157c214860f0f42197c35c8715064621a455d81f30432222415e826100c20c944124abb864621a42978379064a0ef403088248cb3240c49b83e512c616d405d865910d2084c295852f080609a414986918686222232cc903126e0f944b185b501761a4432c83450686211c44480f9152b086417f4691855e0ae4444821905261986201852e8cb3209403089631596159452987a10cbe1ae43d186610d221e6c32c87310f32199436f861d120624dc1f285b504c207cc2978abb028206640d38a95108d2b362b4852a9597240c49b83e512c616d405d862312f20ffc423852f04320d2c4444ac981ba2aa2563c9c50a112b164ea8528958718c44ad4ac184c226361af898d0d6d2afe4c68712957b10a42844abb930602ea38fc71f07bd2ae60da82c700c209840a086b90f221a3a55bc12708fd2a5e27e813a8177240c49b83e5114e02ec54b896e956b) (ReplayFast.packedGroup 6 0x384489814106fa1a3c33f83b88e230bac181822b164a04540878a7514ee29b44778921128e25544ab8b27058e24341af80610ac606c40988b290ce61f9c1be875307721c3c38889b5130a18a422c84b309e52d4e31786f10dea1be44da868d0e261d8c31386290b7a13845a981b508fa25344a58b410a8e15dc4854b55884a273a5a9c63108fa251a5a8c93b128224e449f81b5058e2c9c1af89090de21bd403089b50e2618a453d84e1169f0e7423d4b478c4616e42d885b7168e2cf64568b3c968f0bac20d8417083224bc28a82c7124606d41af86f113222c8e5928a6d021e2c8a59ec01b003a1d9241bcb31106e18bc31882eb150e0d1441e8843036a0b1c1af86f10dea1be44c8868d0e261d8c5368a77164a2d0441d8841021e2c9c41a4ab980161b0413a4a5d8922224a41bc279060220dc52e88ad8c4616e40094837868a20da13cc2790fc60d0c435810102ee00d417f4279915a09e41f080910132225c03e817702e603c40b14279940e09e45a386310c5e2ae437886f50df2264434687130ec62cf41a18875166e21fc4428b4d836a2d025a3c62312f22d1c4c886d70de21ecc1a1862909c22d2c2d783fd0a2a2ae25a5c01b003a1d325a3c2eb14da29dc1818225068621ec43e8883091a21fc0da8b4909222ae45a38874969315c42d7854b003600741bb4b478de21bd437c89b50d1a1c4c3b18627168216f444285710a8d09e6503827906861f1a503c34310090f26061815b140e047a13cc3c90c6218bc13c8b45868621aa5a1cb2711252d06030856308522a2c1de844f0a1109e655c86f1132209e459ec2eb14ee29b4592810f068621f4593888284f32ae4378899104f12cee2b185a10bd12ae61a1887f110a26ce0da89b284f30bac5928a6d0606043c1128b3908fa296427b817102e6025c04680cf01e209e403e83e303e207cc1a1887510fe2ae44424b37868621ea1e4c35d06020cdc31189790c320f2459b443383e6260a1e4ca990b1215dc2dd840107fa10cc204817702e603c40c6816314b211f404683ad00d60f2259bc301166e264436b86f10f6618a4270851316762cf42748b3f868621fa59ec87d128e0ae44d04b3b8c4611f423c89af075605cc3ea89db081216ea59bc2eb14da2c940878b3716730d0c43e4b378c4611fc23e83ab0faa276c2dd83fd0812146452c81728e7718cc46e88e5098621cc248873a90a706a4261885315912cd631185b911f12cce53b89d304b52ca61758add95ba2c9252ec35d14ba0cec30a8345165129761ae833b14ba2cc61a28800965f188c2dc8b2d803a2cae00d878494bb0bac1a28b290c6218bc41e8847108606d4163835f0de21bd44c889b50e2629b453b8b250c5220ec420810f09c22c9c23d8a5d10692ca631185b9003a006c3b44af181ba050409d805500b62bc4261850908b2103c1b68adc95e323bc4908add91da0c0a56bcaeb0a092a1e1a2883894bb0e74524c06114f51ea600e87a8942f0c9c42748ed845623b2481c5b512c11cee468844309d21cea480c8d1064e226a47ac4b506b122b63f188ad11e923f619388a891f3007400d877e91cb18cc50b47ed91ca1fb247ac88710d60c9c43748ad915a0d2c42248ad869622b2474c83311d2046446848f18e5e1d6c22c850906f2107c1e848ed844e29c2474c2eb106605040878689132229dc59388d691cb2a6446a8327113d237e2d08622918f0df422c48ad90560c9c41748918232203a439c0dd0c6618c431788c911a6236426181a91552214e214868d15b920ce09e8689101f264459247ed91920c9c44947e7882219dc1d247e3868a0d0c41447d98ad614b43ebc52b08020e523eac62f0ae218623dfc10f164d1ebe42b885113151016202840108cd1eae17183048f53006c3ca47a786ea119a3cfc01b0ee91e5e2b28a86803f1fe400f478f8fda1e3a3c2c7bd0f091dfe3fe877e8efb1f3c3be47758fa61dd23b7c7cb0edd1e563f388e88edb1fa43b6476b8fea1daa3b4c7bf0ed11d963f887648eaf1ffc3ab47558f861d523a6c7c70e991d1e3ee87468f23106452e43e58fc60f92377c03f0ddd0dde027837686d71f5c1b543ad88320eb21d4c41907510eae20c83aa8e871f8c3a143a588220e921d1c41107450e8620883a0874b0dbc1d243a386de0e8a1d0c36f07410f963ec83e4803b00741f2401380260f9200dc01b07c9007e47e801e8f1f23c400f4785901e007a3bfc901003d1df6456801e8eeb231c00f476f9122007a3b6c8ed003d1dae47c801e8ed320cc00f476591ea007a3abc903003d1d56429801e8e9b21cc00f474791be007a3a1c8e5003d1bbe3ea801e86ef0ddc00f436b86d6007a1f1c3e3003d0dd61ba801e8cab1bbc32a469d8dde1a72343c6ef0d0d19ae377866a87bf1d5c1ef40898eae0222005c75700151cfe3ab87548e171d5c385467b8f0a19ea327c7850c9d14863cb85208d631e5c35846838f2e1a0a384c7970e1119e63d486788e4f1ea452446478f52191a391c7a90efd1c5e3d487468e031ea438046e98f521ba233ec7a70cf9196e3d3865a8d2b1e9c34a46fd8f4e1d320f4c6fd03d1061637e81848d771bf435d46c38dfa1b0a017c79f005d1c4e3cf87128c071eac301459f8f56167a33ac7ab0ce91b863d586e08ce31d9433847158eca1cfa354c7650e2d02b63c880ac8d4f))) (q (q (ReplayFast.packedGroup 6 0x211442989150dd6130c0d487110d121cbc3ad8901098a141428486d709ca1ecc31385c109da10bc4e747ed92660d8c3f682fd042e05dc03d88f88fdb24cc17f8a91003a108a375c991136a29b453b8b250c52253c4b3810f050f138452641dd828204ec02d8a70818301d40ee828701810316223811101890a1e14387ed0dd529761a3887a91d321e444285af11bd1fb63f688e8920313e40d48af091d30d1c43c8623110216d446fc01316951fb653485b90b6e1fb241bc2c904c11fb64938b3c8f7f006c3b246eb85ea0c0419b428785d618cc472862f050e2acc46788d90e221bac46487ed14da29dc59288d10f7e235a3f6c0e3119623143e886d50dae23a44bf89850f6606840d982fb0c5219bc0fb81fd09fa191c3d6c44708a51bae175871101c60184419811502321bac53b8a1911ae089446a85b70ad614ac2a381f30b7a0bec3d686268dd701843e886d90dae23a433f87b3036629ec31385c50fcd030637580c1064e229c193828705d61fb444e8a5d064e21ac15e883714da240424685190a26186446f841f09c215445974837864e21ac15e86d90dae1a9c3d9862909c2144c28a84a3083e20dc44947ed864e0a1c3f68a5d914623c644b86230b5e26ba3f6c327113221ac44a888f0f920a1c17582bd0e221fb45368a77164a0c0c48088a1021e044408a8227164e224c03085630852188c2d085e90f1a1a9c38988f114f606cc3f347ed864e226436c86db0dae19fc54087630f6618a431384ed09ca13a42e0890116762d0452e87ec9677225c44a888f0f9206cc337872707ce26be00e801b00261dba060c6eb11ba0304469828705d626bc46c8623136716a446a49af90de0af44d98a6d11a226bc24685630a32144c46f841f09c22cbe2f489c10c5126ce43782bd0db21b5c35387b30c52138428985150946107c46488379676188a060c8dd050e21bc4678837119a0bac06088d9136629dc18188d7044a188c2d78013169126ce44688cd119e1b6c36b8a810f6618a427489af15922a2c41780cf02ee188c20485a905fe00740098220935f23443f684911191030646588c50fa20bac15e8711018120de466862312f220dc46c85af12db007400d80130ee90a1e175863311ca18bc46787d1118a232c43788d911ba0af43888837018323a45368a77164a0c0c46888d7021e04441138b27119201842b18429018223c432f86a7015a098414385e891e310a43b0868f0f6a142454586270976130407085c1130123a636c86db0dae19fc54087630f662d043148627119213a42de85c511a2235c1d385770a8920de1758711057a232c46287d1034206cc32b883714da29dc5928b2911a21f9c46b810f026a07ec59388c90ac629ec13086bb0e3120de15e88cb118a1b6436b86a70f6618a431384e509d213fc2de85c50b82234446b87250b4a17a42a8856316422322375c6eb111a277c44b8a690e7722b42dc801d00361dba375c27d0e7618cc37588ce8e770c9c376c6230b722334456801d0f3d03060308b25022a2ca43f380e101811bae175863311ba18bc46c871111ca232c46287d10fee1bac1aa887301ba1cec26188e900a2015402d8b2913221b5c47887b30aee189c2e288d68dd70bac38888cb118a1f4437586ed0e1220dc5368a77164a0c0c46883a511ae043c08882270c9a2c9c02a80e1119203060a080c114f520de36d86d70ec61ecc314862709da13942e086730ca210bc26085088fef06a40d081b306aa1ba4337471184561724181843f934e189a0eec80b064e201c31981dd068e20120eec81503b901d603a830106ba0cea211c10101e21dfa03ac07506020d741ebc2f5066d0f462bb827989221862127c627067e0a6c2cd80890f0e1742060c67f0d1d01d613c88370182201c40b807500ee04040bb4075902a077430a862f10420b1c41286311036204c3dd880d0602093c36a89910dae261437887b306be189c31481b7034617242e084e109d2139427e86570e4a20641eb861307ce05c40b980cf00ea1164035843f06f20dec1e88810849f18bc41082c7104a18c440d88130f762034175827d14ee2c94181881f021e08ac113824f0f721edc3da89890dca1aa438a86a706be06dc0d180890ce6195c32986c10d0a1c342118443023613a4326846f0746165e2b1842900b20df41de4423821e206408f8b270186204419f8563085209d42cb85e8849f2094318881b0c521384274847d103107764568b2e81832d1c318862f0182008403b8177019e04044478895113a228c0da82c706be1bc437a89910d1a2ca402d814081831854317863104fa093c36a86d90db6264436b86e1130a197c33f8a810e2a1bc43d987110182256c4d9896c81830bac0b283010c4e18a420a84e103ba06d427484ed09ca0d7c16282b3058e228c4a687f7011219cc360869b01820cfc2cd827503b2007c078817107af26bc23e40c182b60304088813a83bb10543f588ef12ae0b1c2e485c50b820d7c0cf81b10cb6022433986570dfe1b043a9870d03ba13cc3928443023211cc1d180610ac60dec21183bc83bb0bac1eb84b3096a0cfc13a8003044e077412c8061026e0e0422c4711927626cc4a0424f95c20bac53b8a6d0c5e18c4592830314ea043c08a822504562d445a98711036a0d7c16282c7049e09343f3892d11f625344b288ed164e) (ReplayFast.packedGroup 6 0xd0c4248abb10c102b642c8177146e01ec03b80ac96fb16f42a34abb843216dc55d4b67964a274455a4b118c4e0894588496f8b5214a23f6c01303df0074056c01b0ea9009e01387ed03de02b2064c5c50c4902b605688a5019225ac31b83918682236a064c8c1114a0d0446d863912b225bc17289330c3601cc4b08391055e0af444380c916b30d2442240c9952201ec10d820b02ee05cc064877e8723250c41188a516fa2d9c071839116b12df60f981f90a5e221c5bdc40316f30d8c1494b5985f61ae4367822515022de21c8c8231286229407181a9108a2d640f9852f08060e440bb8173019204325acc2fb0d9a2d6432f896715e22dc448a4b798276043c1b04b778a0e177c3154b75888a12ec229436186c20c325b9c9330b6a01ca576c38715d907be46081ef061e236a5b8c3870ada14a25b3c5510ac614a41c389149387155c2e289c283df23045b3896b12e216c40f78b6f868a21120f7c93300e601ec0bb817305fa108c078818d02c619740c781ef06192d9e5b3896096db08942a34b6b812e02341704b698b8a1b044e085e496cf17641ae8971126608642db82ff0a5e01cc01d840305220a4c14f827b05c20064046816302e6042a3f6c0270fda22d418a8b630636233a3d4c0130f512d8e1a0889891870d0446747ed804e1fb446148738afa23523f6c7ed068221cc5b188bb063623525b1c6230b6a2d8a5b2c31b115d2d8e59e831b12db23344b64b618086010409e4873868221ca095c12b08fd21ce309863310e623525afc625073a2d762de854490e718cc4398b5b868e21ba56bcad7027521ce2db8633119a190c41788730a5214ac01e838704161e7a5acc6cd0d4e1b244da85570b8a2d5e2f384ff0c49190e46685b70a5214ac01e820b0eea006c03d864296a71bc44da862a96a30e8c2374b49936a1b025a0c62311fb16bc59e48c39186009c5a088fd16920c6c4464b4996820c5447ec8fd11152d065a48b40969b16d44d7c897135d2d2e0da81a710792d2618a8b47968a1cee44b873b0c452d063118b3d0b6a22ea59ec8b3003a004c00d877c952f0b1c0da8b4106bd230e013862f118622fc18a88a29353261422c48c38c66009c46188a9062a277a095c12b09ee11e2461c7ed058e230c54b831513512cee2c1852a965f15ac29549a98c622274453889b09d226a459d4a97952e0c5416388a711421714313899f16752a5e1638631152e2cec5a08b2f0aee2cf25a0c6f90ec61bd4389868d16992cf6248830b874e152c185847e967718c41af81b5152d2cd62488a79061628b2597c31511252a5e18a889c91870b1c31888b9118606d41af86f10dea1be44da868d0e261d8c3608b41117a22bc54b8aa7948222da54bc5770c5e0e9c481c5451206152a53dc3a714f21514481c2ab0ba91fb640489030fd929ce31289a508dd240e1a0831b101523e625d883389821c923f6c809062a201a3c5c42b084201c23b0c5c10e4d1c3e30d85288dd719fc35385e90bce16842de85290a8a0de41ce83b48d831714313468f8ca61c241d143f78232110c36486cf0e722a0439a83f68cdb038c17d86cd0cbe018453980e305f61b3c3668a810d52197c03780610ac62a2c12e8a7b034208ac3f343f7963e2a5c22943f589222a62060c57d0be501d62bb8546804f01d40608027015909c649986230b5e01ca056c9330c46240c039c01311f100be49988ad1669009e411894311b618e431b896f12b225ac017834701c60bac38889310ff623fc443807313221b7c4da8b25143218a43138111044e13942e083f700b60b240d9842f00de09c4345868f12fe02b417d83f5004e26021fbc4e51432089c592811502220bac1a4825484e30b24217806f0d161a3c4bf86a705f6092c2f44255811219cc360869b04ea07760ad833e80e7038c49888ff05d61a24364872f00de0bec0f981f703fa258459481dd0b6e1b5c3d986290a5e13f4553402f9286208c46d863912b225bc31b896b05d61bac15e834b108a00bc2d185a512c201cc4c889b514da29dc59283030c52253c4b3810f044a138453c84b108f901ce344870f00e6016c0d9842f00de19b4067806d02ed01ce175871112621fec47f80710c521ee436e8a6d14ee2c941818b29129e259c08a822500aa1f9c53c8a7b122901c627284ed139d01be02d81b3028100be15e82eb0e2224c43fd88ff04aa26444da8b25060618a43138111044e13942e0802f019e0384098813302ee2ca432a806d085e1c9405684c10ec21422017cb25022201bc59481fb005d01be15e805b036610bc0a0868f015a01c40378980805f2c9408a8b290cae01543928425098201cc1bf802f07ed095615e82eb0e2224c43fd88ff04aa033c06a80e102ee05c403681550fda1b54370833f04de09c432a864d0f151fb65928b29026204cc217866c8f171b6436b87b30c52139427687250ca6109402d81b3015909563c58689057a0bac388893111fe1fb40fd81f503ba06cc5948a710dae20cc3d982550c5213fc2f447ed8d6a0bac38889610fda1ee436e8a6d14ee0c0c4a78967044a29e448a8af180c2158c13047ed8f161ad4344893111fe18a431384e90b7a17144a789670fda096c13085e9044e015427f81dc8fdb15442b18545074e2452375c8db114a25bc31b896b0c72256449887fb11fe0bac443861b0fda)) (q (ReplayFast.packedGroup 6 0x24045c78b930cde196c37385610f421a9c17a81a90a020dc45c4cb9506a92c762b68a7a8a032dd45c7845308aa130428084fd06da1e4c58e872683df07bc05d4b8796c2196c33986ff0d0a0e040008055024204f21acc5610c161e6c4c28b750f322e2c3d2866316c21e8c354866f0ca62e64323870900c21e5c21483bd0776111c089837b074a2e2432541ef804e182c3cc87a50f4626444da8989171e07bc1ac80cf01c60374070888b111e20ac5928b29156a04c444686390c6e2274451817700da2e321acc60b0f3626143d286d10cc61e644da8b6112020d6402d806f027a05040d88749022218a42598b87111a18e444e4b8793220b9417d8b8b03ee07f453686470e9e13ca3a4c8a90c7222e21acc60b0f3226d43d2866312022d845c7879b130a1b7c4c88359068a1d241a186290c4e0bac5928a77060612cc088822b044e095433785c10d2e2b260ad824e92032e145cd813a86b3182c3d2866316c21e644da8b8f0f421a9c3d187630f36261436886df13220d64445888f111a0bac5928b290c7218dc314862706060444001889d114612cc2e0822b1202158412a8b950cdd0d665b089b5171e264417282fb17160d240fb81fd16520d644548637117e2e4c5c38a8b173107be013830103de0d141a18341105621ac3a480cf02ee01ec4d747498c161e944c48ab50f3226d4314866314be1d2255ac2c503620d7a52fc19f030604ea3a4c60b0f3626143cc89b50c5212cc3d28341111e1f243138b8f0cc626241ee889d0c6a228c2b08b930b8219bc33984b58e4e1d4c27989f707da282a259c4450966114a1eec9b5171e06d45208ab5151605041af8055056619cc3428121067b00145cc41ef8602009c3058799136a2e3c3d086a70f460cf40f787c9111a18e431b889d11462e5c2b08b93096a033c06e882b02ee01b41ee866f0e2f06cc5c643dd913a033c0b881550cfa223c4da8b8f172a0f74435467d888a12ec27284b68a7307d41aa44b58c161e644da8b930ac222745cb888f0f922e3c3d086a70f3626143d2866316ea01bc3378b9510d60f744158ac90352130c4fb8b8287bb22744478b8f135e0f9c03d872702e6170452c818d0c4a11f4274889a83df0c0430587a30d521e6c4c287a50da2198c35d879901c60b9417d834903ee07f45c58b6103de0d64041808100b604f40a080a7015219ec325845308aa12d41f685650776097c29c82370d5e1c5c33c83dd099119ee22184470a6f297c09044b58c161e6c4c287a50d761e644da864b08a611541f683810dfe1c0c3a484c907ba12cc33e86250ab614dc12f435996c22e2c4da8b8f0dbe19ec545813b17362e645c986290c4e173c12784b506b12e6e0c186289733196c33786ff0c8e111c229845517230fb41c0467b971626d45c78b85037a0efc35186a50c9a189c22385cf0b9a19ec3254b8582fa18a21dfcb0d037907be30587a50cc6038c5b0879905ca2e2c36882fb03fa07dc1a489b5171e1e6c4c286df172e2dd403781ef151604ec5c28b930c4e173c127835981860d620f7c0e30c161e94331806f0f3226d45cb8b6105ca1b4417d81fd03ee07cc1a4834706022e3c3cd89850d760efc5c8862703de173c31b88d710de20bc46a85690c852e465ba8b8b0cb602243378b850d8a1acc323856500c20b44223825f0c96114c11b84c11713146c39343bf81c6182c3d2866300de1e644da8b9705ca2e2c36882fb03fa07dc0f98347171e1e6c4c28b93077e2e245c34b8f882a104c3124b8b86e20dcc3254b8980861e5c3ed4b8796ea19bc323844708a6130427e87270b8218921dfc3af170e2e2c27c852f06f214ac50584590ada0efc27e812b0c4a17144a5433d8602182c3cd89850f4a198c35d8799136a1e8c302833d17121f244478895111a18e431b889d096212b44518b97075e11ac2b08b931706033c06e80d501c220ac0bb806d171a19bc323889f171e21ac15e81f504b608941148a7911412e3602d82c9085e19c25c1c13b028201bc02a866f0ce61c043428b8302412e26305879b130a1e9436886630f3226d430280e305ca0d1c17d8adb15160d240f981f703fa016c5c68b910c7221bc46a8b8911912e3627c84b1172e2e345c98b990c6e21bc41788d50afe190a5ccc8851712257a5cbc4ed0c510cf630587a10d4e1e6c4c287a50d761e644da8605067a1f244478895111a18e431b889d0962228c0d481a1036615844158b930cde2e5c06a80e1026e191c44f8b8f10d60af40fa8260972f22544478b75113e2e3c4358b95857a1d842d185a50e4d1d862f485e5084a1d825c9c5c90c4d2e3e2db89af070e01ec29483c508150cf6305879b130a1e9436886630f3226d430280e305ca0d1c17d834903e607dc0fe8b8f172218e419e4b9190fe254c2588b898b6e2e225c7c4f9034201bc2588b8d0c4e07bc2e7863711ae21bc46a85730c8620ba5c6c3af170e2e245c5c5b710e221dc3e28b84971314bc1e1852a970f1fbc49288f3170b19bc38086471707111c2298455157713041c041ef8c52189c20984fd08b2114c1bc836d088e2aec29785b7110a1f140f74abb92be1fbc0f7c5c91315009e013886703de2aec31187ed0b722e061a188488fdb21643f641ef909e0c9c55d81ee96ff0d2441341ef909621643118347109222b42dc81ee957718cc42783411096) (ReplayFast.packedGroup 6 0x1b401a8af104b6232412886470d5e1b0411b425183e609f446681d904de08a43ba82210512235c2d08b71003504de2b080cf058e0bfc25f81f3026e098203ec0e101aa0374067860509f202ec30587990f4a1e8c4c889b50d76198c3b18b9704ae094429c809f00b606cc09f84b50c8615942ad807d0c6e0c3c489895f12ca22fc17583030232089453c894c80fb20bc32082ff119219d446a88d702ee00d413e85a916e201f225ac083136a264406782bb0156141c28484e50896130433a8637061e210c47d88bf02e20bac53b81550c4e12d438e4675905e233417f886f02ee00d451b807b0f3d190e130859d83e60bfa29cc0dd0c161e644da8b8f1322038406786050b3a20bc466864105fe05dc01a85390aca235446485a9041a1dd4576801a8a73033c070860b0f3226444da8b8f01ba1674417817102aa0bfc0f987a50d7614e432186518532189a321c8c50fa21b7c07080d50cde196c32386c505e22e3419f459d8c6e0c3c47d8b29117d14e606e860b0f3226d45c787a50d76264407080cf0c0a20bc46288cd0c820bfc0b88b2903e622a4130825b00c2089446489b3031a0c340c7816300362bb446a42518c161e644da8b8f0f421a9c3d187630f4a1aec27c86050bb21584320830f0a3a14e403f805b03660b24217826104be141c2f3850903b613942e082508a730c3c28e89b517262e3c5cb899105ea2ca43e6882d0cde05c437481550cfa2e2228ecb8b05d622aa1b9c4bb0a09095e3058799136a2e3c5cb87a50cc6262436f80d501ba18141ae81b5148218a455a84bf06be139415985350cde19cc34b868502b60dcc2ad8257049e04fc175812086e726d45c785350ca61c24339868501121e1c33786270ee21b7c07080d506760c04090813f00c209341d0851d0c8e0dcc1ed853f0ba114765c782f1049e147429f45358086010409f44e789ce1412061c1ef004e030c05d43eb87d60fa422c44c98b6e257a25fc561058e1bea25ac6df0b3a192a236c40f0826141a1acc425098217a41f7845885370fb439341fb884a13042814005800a000417983588187182c3cc87a50f361b7c4da89890cc626145c78b6112022e0c061835d0c52189c55a8345096607ec14d833d0b9e17341f884f30e9e1a5c39383ed0c02111c56443ed88a60fb422a43f19706110c505845307da0f76328874b09910cf6259865b0ce61d143a984f30886282c22983ed09910a6e55a8b83136a24045b08b8f132206d41ee814100aa2ca20fdcb8f0c0a17642b08b930b821904337867309f212d2061c60b0f4a198c061806f0536056630587a50cc6016c0a080a9014e04f403780830f3626145c18799136a24045b087a10d4e1aec2b085e904be179c13085950b8a076c0ac860105d60bcc22a8237005a191c357415983b62e0c4da899102b20cf43918647005a07ec22c83f30b4d0cf6357874f173e08da0acc1db088e044432582370cf21aba061c15901860a6e0de81e991a618d446c41bd8c7218dc4ab40c38c161e6c4c28b830f3226d43d2866312022d845c787a30ec61b7c4c88b7503d22a2c09d814100aa2ca40de862714820a6c2e680c3067e180417882f308a6094632a883281872dd45c180c302421a0434b872702b613044ff83e90a1106f65c189b5171e19bc23689b5171e194c38486730d0a1ce40de8121088613a4237864b0c4a14d41d141e98c161e6c4c28b7517061e644da87a50cc624045b08b8f0d861b7c17a81a903d218a431384fd0b9e0a6c2e6829908b2114c3008447049e056c34c869b0d2a1944373837f07e20fbc1aa864d03ea0a220f4c60b0f3626145ba8b830f3226d43d2866312022d845c787390cde194c38481e90c020bac17882f308a6115432384c109fa0df43938b870c4a172c5a841e98c161e644da87a50cc624045c78b610ce61a1433786970cb61b9c36281a90f3626145ba8b830dbe264417a833d0bfa110c223815b141e04843cb813d00aa191c29c84bf119220bc46881e90aa2094446a86750c8609bc43741e98a721aec5c681e9044a08a446b8a7911a92e3613781e305a2096a25fc637097d283e5c784c794ee093a25fcb29096f0c3c45f433d96ea2e0c4da8b8f08a6192c26084fd0e4e166431241598c161e6c4c28b830f3226d43d2866312022d845c789910ac22e4c5c68159150a2a2c0a0805516520cf2236c2f105e6191a19ec6730d0a196c37f8561037a04844fb8b91141506f65c1833c82b3182c3cc89b50f4a198c4808b8f16c22e4c33986850ea60224359865b0d4219bc2b0879b130a2e0c35d8771037a2e840ac84b70bfe180417582f105e6114c22a8647098e00b41be80550e4e2e1c12e813d0b8208dc312846d0a7512de30587990f3626143d2866316c22e0c4da856102b223544808991173e12dc507864700aa04f4090816713ed12de223816708a505662228159097e12cc25b4a0f8c161e644da8b8f0f3626145d1844311a2048427987970c4a23242de85c511ae0e9c5074ba39706114c32584c70a3e1c9a5d0cba305d62e825d1c9b513222e7c5d0c30f0e912e7e5368629173b12cc2794b8d8c161e644da8b930f3626145c187a50cc624045c78b8d15752e0e1b8836d08a92aee0a0805515162d8432d86ff0ac226445948b8313ee2aec5054b8d8c161e6c4c28b750f4a198c5b08799136a)))) (q (q (ReplayFast.packedGroup 6 0x33c07180dd1096209c0568171061e21240aa884d0cfa0bac19f828104fe0f72001c60f0f3226d45cb8b93109e1e8435387a30ec61e6c4c287a50cc621443e0885716ea0a1c4258347000610bc0d981410a12028c26083dd0bce1704166c3df0f02169a001c60f0f3626145ba8799136a2e5c5c987a10d4e1e9433189910cde196c36282cd06b21c9c2e085e70c4a10a427f8002850f183c3d28663050e1ac40d9805d02811ac6214860f0f3226d45cb8b930f461aa44c887c10d620c3c4268b2502321b0409a87e707751ac63078799136a2e4c3e0885708521e8c3b188510f3a141c26080710ceb1704313428790aa183c3cc89b513220c3c4268b2502321b04314810f10ba0a1c43140039726194c358814102761a4435e800305d60c0c360823484af200c1a0884b04ae033c06e8827015a2e0212bc35d10ca183c3cd89850f4a198c4c48799136a1f0442b860510d22e4c33a83450c8218a427c833d14b6095a35ec6530d221a0c000802514160482355c0550e4107d60fa822704b5080e35582028d4309840ed825e8ceb1e943318799136a240222ac19f06bd023611b825e800b009c0028817011a1a84311408d811a15942ad8561127a242449f89410b522dc403e408d811a226422a89410c6e230a22ac8990c121e94368834710f61e8c35482e508aa0d044678639127601f433a82fb03e624f435e852e8ceb033c06d8aaf107111561a3867510f50236350807d011a25045288637119e183c0da87a513120d0c1a2835f10f620e41578454811b01f44a2891911ce1f94046887b057a0d0c46786391276183c49e87990f4a1e8c4da86bb0d522e4c5cb86bd0a5e14a40f9821d041a096c1308af10f2a015402d8909017a194c2b6864d045224fa35ec379070e2a84484408d80fa0234467893d04322dec297408d8bb20d740468839034e12fa046c07d123601ec0bb817301e204040b18795012e023417083f08d4324f42da807c8d3326c430746758b7201f2280c30f116901f648d87a8800b01f4002862309e616d440e44f3902a004c33a400580fa001401344c986f214ba002c005096512d615d8260834b016c0d281408967188c128c2510b5216d414dc92f003a004c25a425192be249c2d7801d00261efa0acc8a30b52227a09bc5b10991001605d8005019e038c06e80d501c204dc415862302ee10244d74137819e15843078799136a2e3c5c987a50d761b0c4c88623026e0bfc0f98159061e14741288b25165204cc41b4251967a2a7c41641598d32094402d8260800b15843078799136a2e3c5c9879b130a1e94331815916c2240433786570eb20a6c2b0860f0f4a198c3cc89b512021e6c4c287a10d4e2d845c98b8f02b219bc5c18abb0a0218045ba81a90d2e00140ad81b5172a1af436f86290c4e0cfc27e85c10fee09d40fb86ca85372e0c5c786290c4e12cc27985c108860a6a34cc6ed0b870af4163886e88ab01ec54882fd02ed095e0d8814080fb009c03e8257104a115406785c3100e0d1c0738805100205dc03b807b0ceb205459645c3901618e440d8637104215843038799136a2e5c4c887bb101a0c3c40482eb164a0c0c1138629148202fc272811f0b861a04072864688ab20944058639103618dc41085610c0e1e644da8b9717261e84353879b130a1e9436888130f7620345ba8675100e0b941a382fb100a07cc40e81f703fa16dc297837908aa116422384c10c8e1954392866f0b822c0a33ac80b0c72206c31b88210ac2181c3cd898516ea1e644da87a10d4e1e8c3b185c313fe130c1bc8675057a201440e8695843219e62db852e8ceb2e5c5c988130f7620341ee83ef0c52189c2e085db00e217be0d685088b87202c31c881b0c6e20842b086070f3226d45cb8b930f421a9c3d187630d52204c3dd880d0c0a200431486270d8229042e085c307ba0b242ef865b00e21a8426081b90a11170e40c881f09c218e42e181e902e20634241847d074e12c22e1c5a1103e18e440d881510261eec406801d07ce1c7c0388709074a2074106852f16e20de452a881087bb17a43b0842f0cdd0a26187880884af209412b88210c161e643d2879b136a26244c28629068620141a288010512033c0bb807700f60f7429cc341100d0f7640a8a3716550a261a288010b620d0440383dd055e20541f881e9051205da1f8c209152200721eec5b10c6a206c40a835f035e13f4400845906f20f7440a81e905fa007403d8a910bde102a12bc82506ba205440987bb101a18142ec8561058e190430484f90f3226d4360862717260d0c2e0880506820d14403880104ae033c1eec177146e0a2617f803500f62caa12bc6090f4a26241a28799136a0d7c5c286290f36261435d899109660fc419e825709e6296c223875104c2097c34186b103b608dc08f8b2484af12cc22983ed07b907be12d802304bd07a607881010f09030e323864d0cde170c38f407d804e07bc06180cf01ba0354070807d0176182c3cc87a5132226d436186bb04ae06f417f8289068607a2144c2890c6a210c497888502ee28dc03d8217096b006c00f4289924620f443f8177146e01ec10b801b0f1d09be43f821912a5095e067856104ae016c164864284af2e4c2b08b8f019e04dc12b8675057a094212bc639061e23bc594874884a320bc462867505fe1f440bb8b2903e6) (q (ReplayFast.packedGroup 6 0x139431285db0a052fae3118be986ca000a517c5610c1e28bc5784bc7962a29025a0c63717562d02358c1f30d612a764c28a9c9757137459e4b9f8b620a4a5ccc18f02c52df6339868502412c364a08bc714792b9e0fe81f70c9906ee58681ba8faf01ec0b946e78ac60b1c030835f0fae1bd4117822b044e1a343898141027e03845d1811914e21c1c21686e693a31ecc314498d827e274418447d7931a097a3c9c47917160654595800f025919ee1128b7c8b5716ac573467786de19da1b8c3710cf5031606a80c48f032e0c5cc45dd971e177212bc2570f25115e22b8780867b104c19e40c3882a030a336c2e30cd902ce02080b28f17104c3c543998fae0e62581c415173d2bb62078b028d3f011434f41178086045a277c41309dd01c620980708cef104c33b467b808619ea002c24500091ebe3e087ae8b6716cc5d540b18b1202c2412c04f10490a0631b8280818b0bbc06247e78b562bb2023c0470fcd2ebe2d48bae8d7b041435e41e981f207a2474c13711d12f9e31b8a3291bf21e446f4073926601ca3c8c04f0f210eb602783ac8757013c1d540b380b601540594a2b823228aa53fca7f027511ce117855d08e52f96274883297c7040c3bf43c189060f0423e467789d2139433b4be189ae26ba5efc10301e61dba5eec07b03d92f6e2b7854a97b313743f64bd786f20ed25eac04b009e11fa5e9c9b50c4d0ea602783a897a313a45c6455589ba188a29dc5550b8a14ea5e7c2390a8d2f3609484828bf310ac0db85088be7296424143fd8be617e41fe80b908752f2641f810117912f2e2e7862697931d94078883e978f18bc4a04bc58c5e255a5e1c6330c5e23625e0c633119d2efe3ba863d003d2ef65cb866e977716dc298445786e20db422b4bb98b522674297439b890a271a019c0330735088e007801904452ede07380db102d2ed611d85790a8d14ee1cf84e90a7617f453946c58d8a182a3d4c485099e1ea2537c18714dd15362bd83a70a99198620486609767006c00981088bff17fc1834bb18852140a5d7c5690a512eb62b485ac97570b5c54849bf8426230a4c5c0cf08b11efe2ad8608894b129424b80028d3f08ac113898a8bff092409e447382320e7c2ff84730c0217f418387bf0a7d17fe3a0873d0dba1a7c18385ff0a7d02ce3bc866e8163128c31d8437078e0f3c019806b016202cc4df8518975306d4520813f0cc61ee25d3c62913b214123acc63b0eb12e96087847c974703540708646939b04144e6443f8a96151411285bd087e28625d0c49d14792e7e2e485c1139d293e2148555149d2e5605f811c87631d8c1d88450972308f41864b8d8852141a5c5c47f08f20654063812c95f326d457c49c18c56270455a48e788fe239c41b4b898bbe189a5c3c02302812dee36b8b558f66290255dcabb0a511d462e482b70ea218aa5a8c44308dd2cb615b835e9657119423184d7072d2c0e2178b5488e30464536860108e12b9e2be852907f22b5e2fd85f10546175a13cc58904f1267e4cf89a09593152c0f58760957700f41ca49c5938a0d7a32ac6550e092ad621485630bcd270e24e86588ee713a44e1453b8a761dcc3d98a60954315ac3ac4a9f89321862547c6bb15e129ee2c1852894f31e943318aa894eb06d416380610282295634686f506bd29463188758945706a409d4777873e1dda507c5a9133a14a24d9c2c715e12406244847908fe239e0ca84f69187160451546f78d4e1bda41bc48908f120ce5368753163d209631d86190ae216241d5467787421c2438f453d8a7a14ec11686768fef2a043b18ad68cef19dc1d047e5845e29dc2a087bf8d3e1b623d4c46108c600ec1cb40d980aa03640a04117822e044c4c5477985da0bbc32347778aba1ddc2ff85fd14ee1d4c2374777845e14fc3bc87770dba1c5453b860108dd1e7e346875e8f0f0de4294478188b22dd41bd89ce8ec3152c2a282ab04811d6624686188a3318ec21b84a30a311d4e38a86da8ea327042f3474f81e20bfa3a5c2eb14821d264d38a6c8e43224c2bb88a08df70bac53b89a70d811bb658a860a8dcf0e941dd46c5962a18a2361c17b0306141235ec10101e21e52179c2f3088e180a358c29d0532096a33ec2eb151d178e17581150609080e1308ae7040517765c989ce88ab173431343df907a03c4080878e83cf192c0f3833e86b30dc41b68450858729d43e642879516050422c80550701095e20784150bc502b62b6852a804f2d845c189ce80070014013880310b6000c05688610c4616d43f640ad8aa202b442786390c6e217c432855f0aa6182c42a886110c61e644da886914f6290442e40ad90b202b431a885f036a182c1a087a5109626241a28256815b02b413fc341109502b6432835d0f82215c30288690c1619043cc87a50f3613e44da8989130a2e4c3148627068a1774413835f08aa06c41a1833d1092033c0564003800609fc43282818c4616bc3f6427f8c1e000c4348799136a2e4c3d086a710a21f0442b86230b421fb41f38acf0b722124314862709c2170428a885f09ca01c45cb82c307b9000e42d880310b2183c3d28989000618dc31a884f10be0d040da83451096095e1af8827055e0d0c42480ad0b6203c408083f10ea9000e401860f0f421a9c3cc89b50dbe21443e0885710ca095c427863910d2217c5c98b970006) (ReplayFast.packedGroup 6 0x1e4e26b896c8eb31e4c23f4091812230323a1c09117f91bde0488a6e8dcf02445dc46ad81222eca34cc091141d0fc604883f080270244009401b8122006a309c09111590076048801c8bef02444ce409d812202720e0c091038117be0b1816e8a2f296423e44f18da20512268c4610076118a252c4d700e51076243897488370d94002441989a601ca20bc57d0eb110361d385770a950f861bc8aac83ff16dc46f41d79286136c422416d8922120204cc4db09ae299a048c091126605b404c85531256075c4934099812224cc04c860e839f1bdc1af4091839e2334048832b1831073e19880908133073c44b81ff11661e644c882eb060a043c0488099123e29b460e41ff862202420e7c1ff039d0f0e21785ee85af00f41cb423d80461a420ffc1ff11661e644c8841908360bac11e8b23102908f6197809083ff0c5c04841d78122106420e856f0a89002e00586ad03fd024604888588133106420d848281230244499816d0ac202640eb88b281330b5c46683190131026e34c87b281330244499893702da0b5c4668561048a176404c841708360f8440a860f0f321e943cd87a3136a1b444c28b93061e225c1a482e5068e299c43c8c0b12462e5c1e181630136076420682fb03e6249c2db852f0a560de42528beb0716164411e8c1e894b12e426d8459123510360b688e30fc2103406780e301be034c48d864d09b6194c0ba806d0e2d026e49b8091126605b42b0860f0f3226d43d2834710f20f841a48a670d76106420e809b044a153c360892a8787248c048893302da24dc40a85610c1e1e9433186d10f3226d420c841b083a02f45e6891f14c217144958545094a033c071891b09b6118c23383c3095d129647187e1081a129417d409b813609ec0b680911266158404c81630e8601dc26881f30072096c0ba82af0c3e07b2268c2910b6e249a252cae700de194a16bc2d711661344048893302da1584122841708360f8430784bf0f4a066435d8341068a225c53384d50a2212944838313102a00144d981f31335134626883410626225a268c091126605b41638561124620542fb860e85af0244499816d0ac2075e4c98c2115c507460cc8004827326d406440918272225c0488633039f0d044664139862a24dc0b688b302721bec49541398122184c6074091839e233426888b3126e05b41638139112e024449181d709e2247a048c1cf119a1344459816d07c20b5c5338139112e238c3f0840d01320244196881503a2069c58584a30932241c373891a85af04e444b831505ae248c0eb891f02da073c46682c70272225c459893709e313a4238832d102911c64d086f113221ce423844d182720c5444b41d782da073c4668419083620dc48d81d7092212544838a9710290b5e20c841b05ae247c246847885af04e444b832d102a073c18a89371166233416b84a30c2e241c607847312550b5e08c816d058e238c20684170836145c287819909a20d7c48d86f10dea264439c868d061229b458f813f045613c405941cf82720c9c44b41398832106c09c84790832106c09c883712360d044668333102a038c49b8491120e0184493892f1256073c608813c839f05b45a48688827304e440a83410666233209cc1391246247c49b816d039e241c29d82d6839f247c09c8923126e073c57d88b2839f13a40b682e314da20cc36b891b0f66270c531892a8273247c1a088cd082e106c1f081cf102a0b9457d88b314da046436d8a811826241c25185170332073453380db0272249c02885831425304e1a088cd039e2054030813f027a06640718b0b0932246a57dc341063623324c7c19900051bde37b85e6925f15ac60742d79256303c2b5892682db05b449341d78832106c23c41cf894e073a0b6c92f02da107420b82510afa18bc2f8416d926605b4128892f082e10742fa85f10c6e18d449188cd055e026c1f08343068a0d0443c8a67112e0b5c42c898f102a03e451b8313116609041758afb1256075c3df498f8c1617de4c789a082db24cc609816d082e094420e892f0c6a17dc15785510c121e944c4841708360f841af8199068a145426a8a6682db24cc60985510c0e1e644c889b5184605b445989230832106c49b8a41123e3044592416d8aa2181c3d289890f3226d40b68c198682225a0b6c93712460d74128841901360264048841b07c229041a2891f14ce2f3460c82ff13360c4c188881503aa268400182af02da07b2611cc13068621e260ec329102930561178308982709444978417083a2334609885905b63052609c933182622cc60e8c21844a08bc4958c1f883210742a74c1d8aa2306e304879913222b8a609cc131199306610482170e85305e25c8622982b18dc2fb4c13925e18dc497841704a210742fb82d910f20c3c1a388969823043c24141cf839e2c2a607c419083a1512606c4dd0039302e31c81cd09aa1452102c207040a16ea604c4a3091a0ea2603c19906bd30164c889b50f562d5e575862885470a8c2ea478d8dea1e345ab835e9807228c163884a9803217c163895697ff0b8c5364bfd8b720072434c85f10aa2174434886297f7228c36088a0954f2a9c45c4bf990c225742ab895e97ef257c2b1890e97eb125425483a897e7017c508486990ca14ec4344bf1893a25d25f7c0d50f59140e2ed85c90a12140c0d9807097db))) (q (q (ReplayFast.packedGroup 6 0x243a2f9c79b130a0d643cc89910c8e1de42238305017e114a01ac2ff006a05dc26e801288ef17cc23b8c2c9867052c54a82ff043a083459c8147029e052c36284e1185b120c1bb801b09ba16d40bb862308062ebc32049dd829622ec380ca95173112ae25584e90e021b144b34701810630b4255870118422582380c08309560ce40a58700908f1b144334701952a30844b844ab828e12ac4b3894b0c16124c3cc83ab0e0112ae04184ab108e232424988d0908f04bc423849313ba22dc42e8af38c1625162ad836e908f22bc42a89150c162bcc1b744ab8106051c0a583af09560eac6168083025e211c4a28860908f020c19c88470be60bfc618c21d041a1d52617c21d0ef9211e2ae8846985b22a44278adf11b50b4616882fe928b15744a2860f12c12e661a1886c928b157445d836f8f4a1aec3cc89b50ee226441178a77182a25f44bd853f05de18a402184150b9e0dbc276811f0d021a143bc81ef8ce60b140f74847952a0bfc0f9821d041a17cc3bf877d0e9a08bc5cc45f38be603321c8c2b9152a221a041c3130722229c1c888dd069e211c0418391128a0e4405d4c2b841619e2614cb490f31309e33f87a0984b27a4611cb150191304e1c585870799020e0418a3a97af14bc5e3c01307290e46190839097732104421853b10690e461898391113a2ece1a088d2932b03fc3c9846287230e4446d860b0f3226d408e808313290e4618983910fad26560938994972b13a44a54afb8b7a18aa491c34111411e0e2b689228723182c1898799136a1e0c1c84ae99482226a3c1c7990106049c3c14a59948218a4574894e8f071e0c23e4a578156141a50ac0991071265657486288faf0d04452437389ca0dca041c31d01051c6e29d801e8e0326d40b746978c4e2f2c2e5807081070c4c04143ed87da182a041c0830d2e0c8446d46b18c5e16c4352c6230d471374471469781060d0419088a488df13a4221839f08dd1a1e42284a1107105be50a8628810705bc446893302de234c46e860b0f3226d4041811d024e124c1d582d310de053c241896d14b213743eb42d3868e22320b7c70b05a605bc09383a482df05bc38540a1814206ea0b7c16f114e1a1c1a788468d0f05bc343860500f21c6c255468782de2bea2f7cbc70c1d0fb63cc89b5182501e624f807882df05bc1d2c60b0f3226d41c8ca4105f30d0444d42438b5215fc295416f983a05bc0a7814b0106124c1d5848314b22ee20b7cc1d0296020c24983ab1766053c0a5816f181e01dc605416f82de17bc1868097048505be2f7818f02dd020e189808285a3083410e8774846f085c3c74083863a020a07dc0f70edd020e07d888d12660e4407d88d311ba182c3cc89b50106233c245811c81070e4407d88d311ba182c3cc89b501060776249811d94822342041c0fb109e059404184490722234c30587a30ec61aa430284ab1192049c2b281dd023a10ac5f98507073a28520eec0fb11a60e4446e860b03731e644da8b96823b03ec4698391109e23242b2888d11ba182c3cd88c50fa2232c46a84490c0a12ac2358165010626143d286bb0f3226d4299834710de16dc08e86530cde022402386970d8e06e40f982f915ce14bc22389948373182c3d286d1068e0b942b287a30d520bec06b80e90c9a06e456582d108521e7422783b48373182c3cc86df03c60794325844503b904765c988d90c4e1ac456640838722234c46e860b0f3626143cc87390a660c040978083075e124c46884e90886307c52b83a302f61c1c38687010d0e2e5408e83ed141600041c040838892234c30587a30d521e9435d86050a660c0425588c908d615940dc8083014e017c5f986a1046e097a0dcc8d31192159446e860b0fa2232c46a84490c0a12ac23587a30d521e644da8533172e06e435186a50e1219cc1d28b930c52236427f8bd7175d03ee07d870b8682227211bc237074a1c2c35940fb872203ec2498341114e226c610cbc70c15307e2748b508d1f104434740fb81f630761a08c19868a20aa609ca41107530461a28098981b194c159835e97330ae45654b91948221f207dcb9101f601e44a240fb97220e441a0884b112622642b2848b0c1e2f1c44d4079829e136c07d817700f222241c78403072d2e460a58391029e181422484ab024e30345c8801917322ee2606c14f181a006c26e817700f6303e1a08b44981b053c03c8c0b86821dba03cc01309ba01e40bb4bfd86fa11425aac1a30a09268e5d785a9072a00f4566439186260e421d8c4c309d20ec4520446f88de268c5aa439186420e421d8c4430f621edc4c2871507612f8e2b58902977302440b84391872222925d9c129019a29645e64b2389ae13ca58fc5a10b6e170c2f44b0b8b6a007257dc48b15c129be02383ba85bb0b742fd4a1389ee120a507c48b1475279e009801b003a1d924d9c5790b1e0eaa4cec17700f601ca4c9c4cf12eb0e3c23047918a9e1e442a3493781e62f8a499c341069220ba497c4dd00e50a3619f826d051924ae26b88e2924f257c2af890e9247279c48fc5b5120d246e0b88175031202bc0ea49078026006c00e876c91c7006c009801d0f1d23362b2890e8727004c10f438f87260e3c459c3e5115b006c00e8374912f006c00e80130ed521e63f3807290b30e3c23348338b5e10d42f84815875611e23f0c3790779) (ReplayFast.packedGroup 6 0xd4041811b068210fc19688a3094318bc1b788f0887f13a421f832d113510fe21f832d113d10fe37d82c709c212844a286d913221bc41af84ff065a2284449856b087d128625084a9865a228221fc5630dd5046e0728147006a0bac31487b90dba29dc08d8341065a068e45087d51145046e31487b90dba2c9408782eb14ee19f43bb87b70e2a1aa44c482c706820d7c0d181b7065a223c44a843f1136307c08d85970d1d10fe163888f112a228421f8b4289030ea40f5443f8ac61a1c21489c1034606dc3a885c10cae23e45d88a3f0eb50b4657a85c50dae1ecc315414781ca020c1968146835b168c576419d8c5e06b2072c035033a213c168816511b6020c3058799136a1dc44c888a90c52138427488d1087e235c24080e4887f08bc2ad8c1512f6043c5a7853e85a30674427803511aa20bc46d860b0f3226d431480831152138427488d115fe10fc44680f905a10fb61178ae2867313b432881ef815602245c486c7059d06761a28339108a0fb419c883f067204bc0ce8827108a20e42358af31082182c3cc89910106128441a8565095213b40f78ae289531b14422433989520ce42cd89a30d8a13a44a449a38c161e644da80f90c5213a417f8219167125f60db82bf06bd12a625483390b37166c4b04945974a2c92466c6d713a1166e07c859a8ec32d5c5924481936a264424041ef8f461aa43cd89850f4a2624115876106b207ba254c19d006a2332240c3a70902043c25448cd8c161e644c886c50fcb2bac59241ef88261e8c35487a5131208ac11381ef0ec313f427d835f058a093453741ef8f3226443bb87a30ec61e6c4c285f903de19bc18287790c022ff21d2c20d043a1daa19cc7d706720e92380c799136a29044a54339867209fa2f7c3a7152612a658883088673067419c839f8682227a19cc7d7025e11ac305894501060ce42508922867311ac3058799136a264423b8565073e0ce426e85b50c46190431385690b7a2db4571439f8c1611ac2b2833913460d041cf419d81060674416445b814a14220cec45b033912861d3856d163a2b24121445b810622ec07c8700833b020c0a34035806a067425088d3107a0d3c44e80ff11a60d3c44e835110fe254c2f985b70432116c29744a1833a122c24f84a10952213c46d88d10bde2322254c19d0916127c01a8449068a12a2343c2c7138a2e32254c687104e20ec2f78834892b0cb444e442b92ae2f140d6c57d0d3106760ce8035035a20f21d8c1dd12a506ae16281ab06bd07762b68a34835b234c1a8887f069e22744a9814b1529067601a8761109e233c417819d092a12a446883b11191067646d860b0f3226d40ee80e591b6020c467860b0f3220bc26188a911921594499888d01ca10ac0d6819d147e13fc46a80831152236c305879913221dc44da88c90aca28fc27287a10d4e1e6c4c287e50c82236458f88cd04322a54311852f01fa0ffc1ca48cd8fa2231443785c3156a17a42d28b028857233c464856501ca182c3d187630f3626143cc89b50ee2264426185050a121e7421588d90fca2352072c0e506fa280a3f2c5a909da233c3e987d1118a232c3f288d7175e2b344d18379043a08341f18451017a180434f83028fcb29dc4be87790b9e2ef23ecc345104d1d8601a83450ec11dde021804506111d8660e83431052052c54a883e887714a41fc843a8ea70834617403580f200d22f9c38f08cd00de01b83968bdf15942f741eb8ad607aa21fc8db0c1623543cc899115ea235c50c8225136a0d1c43785b70c4e25b42de84dd0a8e188c2b4864083df1e8c3b181ee873f1e843538641114610a458f862306df13744d7433986de248a0f7c5f90d8619bc32985f30d06000408f4035810600d446981ef092a12a45fa832d0c2e251c44e890d1172217c19c843f12a90ce6171839f0aba1f942e28957069a1ac443f41ef829600d404181ef06711a0657184ab8cf6189a054c0a9037511be3b88991045e156c51f8c1512f62c1a0f7c8d312a62a5459f411d8ee226441178a77147e30544be82ed05de060c2e7811f0d021a140f78646806b020c01a849509522fd419686150c2e047444688d1119e232442788a908de235c0f588d488df0e7c57a8753183d047608e885b08de213421f884a88df215442e846f10c5047608e81470ec210fc481809111e107ae3b0854b002207ac3ec411d823a051c27489230eee11de1a08892828f0d04445411d9136252c45b82e314ee1b5c3d989490d321b044a6403581060ce4255803511b6182c3cc89b5028e0472053c0a714ad051e0a3814f02962354168800f003211da01ac03510ce308446649dd8f160ed2466c03510c200d442e8867010612ac19c8147029e052c36284e105fe08741068c2c806b00d4041833902963084466411b86060c1408d869e806b020c19c814b006a23364b0859b952a25c201ac4ab01060ce4619894913ba051c0a7814b025e124c49e82ff119a183c3d187630f3226d436f89910f3600d461a827d04121b142768c370e8e02f4066815505d62b8c592867d067e189c113811f0b3627f413a4c37986e12e40bb807b13cd30de4c283590bf21fbc3b280cd02aa279c175867d067e0f9c313859b00e130d60f988cd0c1e1e9435d89890442076444082b906be2b2c13081a3036e011411586c5082613f433785f300b2)) (q (ReplayFast.packedGroup 6 0x189c34886290b8222a42728aed164a0c0c088850903b606cc12a44c990de213c0f980e308b20de446a858517750b3e0f980e303f2235443785b7165e235c16784c908b10b3e5a4872e84770d0446988cf0056202c17388db0c160b3c26084b901c61e6c4c28b750f4a198c3cc89b513221764320862305d2213c52086c111a2235c2a682250476286445442e983f223542db886e859f038c3cd898516ea1e8c3b187a50cc61e644da87d1118a232c57e88d10c52189c36084e109da17242e088d7084e14240d98457059e232409e810f14990b9e1a0802b1016234c46782e705d20f5c427802b1016234c17386c50d921b3c4c889b515021cd43b186d911520b8c015880b11a6038c173853709822dd45f2830311a208942a6c7d1118a1b04314862708de235c27e85bd0a9a050402e88c88db326d4348453796ea1f4446288cb0c52189c27685c90b8214dc57688c90a1206cc22b46c58056202c07186c385ca0bea348c6270d8216f45da88d685d30d04015880b11a6233c17382e907af23640ce88d485d30d0446782e907ad11be313846f0c5114de57e88d10c521b0424884e11602235a1ebc24500560f5a174c02b1016234c17380e305ca0bec36486cf136a2a043548b9717261b04520806f008e235c4688a4911922cd446a42e781c61f4446288db0c161b2c3cc87a50f3626d43688663130a0bec50e860105ce0ba43148a41155a13b427e8adb0276009429b45978a7e155c2cb44458856254a167c02301c6114c22c84450c4e1724581833906f61a420e5c1cb059d19ee26084250a1112ae1af868f09da2dda237c4ed160511ae2db89b8881b1374279436f92fe2a7219cc02301c6016c03081f70f01050e4c889b50606189c2e58234810f08442db840c80f31394314402b8056050c453808711ba2b6407f84db00f2118a177c05f0d3d050e0158142810f2b84015c02b006a021c194889c810f2ecc015c0350652021c4468035066a021c01588d11842236a015c02b091612aa043c035066a021a15fcbb91075062e0c584f6810f00d40158341010e0ca451d8c18810f00d4194802b006a0d0424582bf18422292041c8bd117e22dc29d88ae805700ac19a8034805700d401588cf06522d8a015c035005627d4015808311b6182c3cc89b51482236c305879913221eac50c879b130a1e9436889b50fa223144658035025e0d1c43782ef0672130c07386c7143a27fc0168086867319ec43742ef85c6076c362402b80560ca401a40bf8c161e644da89910eee1e8c3b1879b130a1e944c48c21017d00ae041802b0682229461082eb1136182c3cc899108de0c1205fc0ab036e02fa0f7c11d0c4d02fe18180bf060906de2768b54823b0d7c284829903dd02ae0db835f01561422015c035023a00ac19488988057047401a89f5023a00d44f780350652020c3058799136a2e3c4c887770f461d8c3d28989005609f408e8035048a0bbc41581af098626dc1af83390a110bbe08e802b006a227c176c5b704220dbc206402b823a00d401589ef18420afe194889a8057020c08e8035092627bc01a802b0652227a015c46b006a04bc36c86db005612e42068329169900ae3058799136a2e3c4c887770f461d8c3cd898506b21b0c15f80bf0606180417682ef08a2114c0158086857f1e8c3b187a5131206dc2fc835f057e21d205fcb8f017e114c3758446817f2e3c05f811f0dd71a14339829d0c4d1b6e1098b448db3182c327c80f0f31047608e8341006a18ae31588d4810f193c3238685023e021c0408bbc8c5718ac49946c585f6039c33dc82f11aa18ae2db8211081a125626e896c881b14ac31185810c810d361a6887a823b0d1c1a0886e8107020c01a811d05a30ca4445411d868222a201ac11d006a2ecc24a411d806a04bc49088ef0fd6020c45c885f11a6256408e8955081a2274168895288df2bac36242d185a221fc1378bad0b6e14bc471864113a9103601a8bb2869f0d3c41e42d18686234a08ec55b0f7e1e643d2846f0d760472072c46507160eac473403581ca103401a82d1132a2232168c2d1126517464c889b50ec112ae51d8932884f2bb42e8871d0f12109c32b440d81ca00d451d8c1d01fe304423142d1806a28ec072411b873a2fca072c0e502360b44196888c85a3039408d884f010622a401a84ab081a234416888d90faa235c117843e85a322a4467884f05a2235c31588c90aee110c33d822514321b6c36b87150f662d7c60f467b8aee01d42a585bd073a29ca206c083006a039408d84ab0c5623243a8811b010600d407284ab0c562324427840d115118ae37583af109e22a4168842911ae23542b581eb073a1e1c36c87b5143219ec31544ab909e22a427084e911a21bac37d84ab11ae2c0446444ab875e213c45486fb0852235c46a856b03d60e743c386d90f6a12aa3c3c5630cfe1a9c1da8b1f0f0d12ae2b588a9095628623a8c8d9178628f2206c2d111ae103411288cd14311bae46c8bc310e61862347cb030c4d046e072811b0d1e0cb4425468f82361a3a223c443088e047a363c0d70f591a3e17a827e82370d1408d459b865a222a2cbc5c5058e0d7c0e786f1085e10944da86968a7f0b1c2e28b5306bd12a631789ca8237046c0728341065a20aa21fc8cd15c5051e4ed84a88237039408d8341065a226208dc0e5028e) (ReplayFast.packedGroup 6 0x12c409f810f14b102be12181b50a6e0594176802b06be0abc15c82b3058a0e4425c84c107aa02bc27084e902f2107c3d989b10c16221c2d883f100e6108c03d817503da0a3c0c6833b054a0a9c186441f89d206d429b85d90c4e16f4487841f11fe253c34b842192ce15cc590441f91e6182c3d286630f321b7c3cd8627036a11b427686730d36194c341866f09d20dcc03886970b320bcc0ad824f05d60bc40908ba3027505e60bc857f0fce16b446f4179896221d44858bad102902be23685d90a0e10c4394865b02f22e5c00287b303aa26c404780af0c16221c2d881ec87ab00ac12182ed0722130425c83d50c4a18a427d896100c2182c2b287a50f46198c3548aab089e0ef21eac02b075e12c403081b506be16a42d286230c52165c00285eb017210ea1c8c1b506be0b14159837308da14dc2ec81b70a0a1424329865b0cde13a420f87090e52108421883a107aa0f641f483910bfa109c31386258f6626c430589608bfb2584228c60b0ab61e643cd8771130a11642288ba30bfa29f21c8c2b9055e16a4312857f0bea16f431387b10f6626144d8839108b1189648a88750c1608643cd82ff130a262a210c1b50a6e0d7c16282b30ca61a0c20f84e9075e018421084b10b2e18943dc87b30cc61b744d88141027e182c07080d5024223fc594462591e6189c2de8061036a14dc16282b30ca61a0c20f84e905720abc3c58599110216c42fa855112c2173e30587a50f36198c35d82f3028204fc12e812101c223b22cbc4e9036a0d7c16282b9055e14dc2d485a50b2e253c475887d0c161a5c5d687008b4b06d43dc87b30cc626c40a083918c16033c1c8459789c206d429b86270b7a17d42b483ab08f6043c09f8a810f46182c47f869712cd14de3fd85351506182a176c10d0a6e0bb42a6c89f109626ec60742ed821a227412181b5114a182c3d1876306e61e944c48799136a223c3e482ed114619ec255c35f059612aa176c10d113a090c452860b0f461d8c3cd89850f4a198c29b81b50bb20bb441580dd098627fc0a0802505c10bb608685371096227c1768c0e8a6f14dc121810d113a165c41584c30b4a04342a6889c8b4b067444f45978a6e090c086889d094312844518245180606d444787c913422a5c37888930e72165c450872112060e741d38c1f113515364518245180606d444787c913421bc437c89b50ec60dcc2848425085e11ba29bc243021a22740da88a50c161e9433182870a6e033c5458893097e228c4d787e7113d0a1e30587a30ec61e6c4c287a50cc626240da88950f92037426181a508b206dc2848c0d07d21c0c1434537821a20ac44e8243036a229430587a5131200ac1228537097215341af8245055e0ae443585b1135e000c03d817503da061c04781d48a6f182c3cd89850f4a262412281b517de14dc2a6cc0306bd14de2ec87a30ec606d428284e90a12107c0db83730f4a26243cc89b50dbe264444a87c9134202ac15782b90566303443586730d0616c434d815b0c4e16f42fa853702420bac26345378f4a198c0da813f00c2278444942e78c3a0012121c02b05ce2084121819d1039132631784f309ba0bde2d78622848700ac1738821021a201c1218803137e2072121c2f7048a00ac40d88230c161e644da82e71042043440384c9098620040f4881d103616a4106833b159a090c52084b1075604ac40c44c98c161e6c4c287a30ec61e944c48799136a20840558399903a033c314845906f206dc3dd880d10262ebc40f869717960dec1f5837f0a121e040d781d903d22002173c02b021a201c173832b100600ac086880710360b9c1cc84c310020bdc0f4881d041a0c5440486fb103e2cbc2da84f288d71bec40f4399821a0b9c015880708d60bdc08682e700562074015881b021a201c17e80cf0bb20c5440486fb103e15ac5f1839d0a5a0de401d845907321cbc58e8739183e206217bc02b05ee2072235c32b10050bde086802b100e0bfc10c8a0685cf1764015881b0f76203432088230c161e643d289b513120b9c25c84c10976188c279846f0b7225f440242e79046182c3d086a70f461d8c3cd89850f4a1aec4c48799136a26c43dd880d01560bdc5ba845308b2110c31386c108de20642de881f07de0dec1738811100615ec59042f7819e2074411860b0f461d8c3d28989015606dc3d086a70d761e644da89b10f76203440382f70ac20b1c17382ff0f1a2fb410c8b030b4a201217bc8071006084c174c2ff100d0b9e0db8561058e096c3c685e9053a170403c8aec859f2c0c312423b8f4a1b44361410d86820b9c11d810d11b207cc46a8a430afa14aa086c341119e00ac173823b059e0bdc46988cf098620bc25c81f305ea07e4174810d10dd0b3e015880b11a6038c46d860b0f3626143d286630f3226d446c845917de0de4313862909da0b3c17bc84f068e18ac43742e188b214240a080a507d60ecc21880630cd61cb2167c7d1118a232c0378ae711aa194c5d785cf11ad08ee11d834111a6176401582e703e6233c16784b9098620bc170884f068e21bc23588d4821b1f4c4b6807b0cba2a4414f827b0032004408681770dee05d2170c1f3048a07e446a886f0b6e25b4002865d15220a7c05b82e0859f0bdc469802b10161f4446288cb059e213c1a3834909921cbc39989910dbe26d43af8b971726))))) (q (q (q (ReplayFast.packedGroup 6 0x75404b8b6b05be18bc51940cd8056074c12781b506be0abc18a82970722015c3dc86630dba05041268ae280af015c09b862307e218bc00f40578c4e16f43148871110a2e4434b862f110609e42b883fc804f00ac12182ed010e02ac25c84c3098212ec065800700130c54195829702f2000a003c00700121bc437986f5136a26143468b8f172e189c5c985c1004d00260da835f165a0abc16383150656000c3e0884d104e2124428885702d60bac5b38115022203c4080846f0ce61d543dc869b04121b940ad828c800f06d418a832b00ae1bc437a86df136a1a345c78b970c4e2e4c29a868f0b82001c00488ab05d6095202bc1b506be2cb416387c1109a212442888570e960bac5b38115022228dc237885d021e273c33986530f721a6c33186e502b6050419f82730c9a008402b875510aa033424885168243040400f40cb8056090c1768087015612ec26084b9036a033c18a832b02420d7c37886f5136a1a3429a8a410006147423780ca8243033c19583150896038425d84c1098612e4015800302420a5c0bcc74b0197074c17f818b11d2188c3178615110a253423c8a37042e11f41bb80cb1235048615b82c710ae1f04426885105d611bc3dc87b10dba180c592830303ca29c2055c1b5024205e414a8a5b07b202aa14ac6f50df21a343b1845b028105e60da81cb00fe181406e83150656093c02d82c506be1bcc37a86f9130a1adc3b185f9052e0d640bc424f904e2124432862f0b622f6431141cb859610bc563835e824306d40908391062a1f32090c1b508620d141af8ba709d213b42728413052a093c3ad87670eba26444da8663130a189c0a0813b08b20a64012836d0ca619a4341812100c6072c594829791d210ea031c36d004a0b1c581837b00c504861808bef0241093e19581b5052a10c41af8ba709da104c18a83db049e21340e58299052e189c4d38ae2849f06d4218834506be2e9c27484ed09ca104c27082b30ce61a6c474843b05d62d9c087811102b60f54227824e87ab06741ea852b129a185c23e424f836a2e9c479824e889f01540a0868913221b7c4da84c687b706d41af8ba708260b1c42682a516ce1ee43d881110cc626142288141004a116214ac1b508620d141af8ba709da139420980e101aa0c5419582950eb61d744c886df136a26143138299089e19cc163869b109a1ebc0ad82eb15c6078c19f4295836a033c18a80d501c210c41af82af068a2e9c276841308a20bfc47483d508760f6c0e5882710921fb414a8bdc87b70bac06a80e1036a2e9c27684e508260acc339869b02b6093c00483db06b209543728736849f0bac276841316521b5436b86e10f66093c34b83e713cd1146284835f174e13b42728413056e0b1c33d85df0bc2195c3d78851054a1c9428f87b104e6167a218cba709da104c37886f30dea1be44c889b5130a1a343b18535015e037407084310656113e18a835911d210ec594882710ca1fb43178554887720b445f8bab0c5e188a218cba709ca19ec1ac846e87b31e7c0a043d5833a086444240af8a120dcc37886f30dea26d44c2868d015d0e460218041008a26320dbc4ed174d05e61308259045e089c5d1877b0acd02be29a8b8f028211641f5836d015d04763bc8adc815f0ecc23783d4810f02bc0438b6e815f021c12181b50c1614dc3cc87a50f4626d44c4876306be02bc0bc811d06a20b04421417986e6130c26088310956210a057c243036a182c3d2898906be021c176817906a20ae4057882682f3090c0da85370056021c0e982ed023a12e42618003015f26fc41f4087848602bc320808712e200be497802e810f19040da860b0a6e1e643d287a3136a26243b1837302f212e42608623068623a425f84ab10e2214404388f282f30d0c08ec60b0f461d8c0da850509d214240db879b130a0d643d2898901560dcc1af8799136a2e3c31385df023a0a6460687090d0605e403085650f1616642e741798c161e644da8b8f0cde1e6c4c2835907aa0f641f4842707421142057c2ed015e05e44df896082f30bb405782430c161e643d289b51312198c0bc8343036a0d7c1578b8f0a6e09142ec86290c4e13b42de82990396296c0a080cf0bb20bfc474820f04ce21d446f84350be905e612182ed015e05e44df82450bb200ac1d784b1068606d430587a513120d7c3cc89b5171e1e8c35486630a6e18a4520862709c213b427d82990396296c0a0813f089e043c1db839d08f625220bcc0af05da05e41c887b282f3090c05782ed02f20e443af417982f21bd41c8c9b10c1625c40f7c20f0b6601ca0bcc1b50a6e0d0c0db8b8f048a07ba057c243036a0bb401580af10ce182c3cc87a5136a26241af8391108e138427684e9086225f40bc886088631f0442b85d90686107e32881ca8723090c0da80af10ce182c3d289890cc61e644da85d900560ebc258884709c213b4274885d06860d7c3e088570c4e0a6423e81cb021e296c09f42a5836e07ba057c243036a02bc3ad87670ebe26d44c489b106be182c15c82a505da00ac31484e109d2107a152c243036a02bc3b3875f1362182c3ad89b50cc60a92057c243015e1bc437a89b50d1a26c43058391122a21e44b04421922a18a4274894f11fe189c34b85bd0841107e0bc896087ab10c439587290e4e115432d4391836a0a9601583af00c2) (q (ReplayFast.packedGroup 6 0x87400f406389a613ca005c213186100261a180070012217c1ae8449021a2274015881b11de1fac43f820f00c6256430587990f4a1e6c4c889b51312198c4c2811d06220d1445c8b2515c6178c31386290222076c14e800b024200a40d8833c80c70d74224810d000e2274004832b10bd00261a1835d0056001c00489591036182c3d28989048a1124086889d023a0d140f9883d05fe0cec1ef80cb012200be4c7835e8013001c004895306ba1124086889d03e60c5445c842b0df6255459785b511c5008e4c889b50d01001e1ae8449021a00ac0048007100e1f244478023114a018c30587a513121e640da8085005e0354070816d0016112c0ef81e10c95018e1ae802b0892043400388070046229430587a5131206d400481f3048a0a1c415835f010a0abc601886b0b62009e54889ae80470d74224810d000e1534003835d08920434015880700461284415402382ca3062003c0070b3a0022003c009000e009c03181b50a6e033c011802f8c161e943cd8989130a02145c1807e80470d14067835d0012001c0138063036a14dc47f893110ce211421181d9062223040178887010a1bc437a8097136a1a3425d84c10276050408880230c8e1934357871f0c4e17341758142812f06d40554085836a0a0c1af402f805e07bc320407f836a1e8c3b183730f4a26241af86630f3226d40a08a5b02da1304255862909da025a031c35d089200240038027005606d429b81f305fe033c03f8063097212ec260800503a605ac04286f10dea26d434689b11516182c47f842108de25aa042c1b503e62684157828304a60b1c0a08a810f46182c4438b9f12d5018e03f81b50a6e079c042814113421a24345868d15020a0c16389b5130a1d7c3d184590a121414305836d07d6221c4b5869712ce2eb44b04027801207cc1ae8449021a00ac174835d0056001c41180270012200c03188010c161e8c3b1879b130a1e944c48799136a20343dd81f3019e2dd41888809015e130431484fd09560d0c41088050b6613ca057c60b0f3626142298601017d018e1ae802b0c161eec0d784c306a205b2013c35d005600240f9800710460bfc013880103d2182c3cd89850f4a26243cc89b5019e0d0c314880500c613f41af82af0e860fc2031c1f308b20de433c881c804f182c3d187630f3626143d289890f3226d40d784c3035612fc1cc8820800f00240f982ff004e0cac1258345104e0c5442681b710ae21443e0800906ba00ac22480cf01e204043aa80af00c60d0c00340af904e219431780ae80c706d40e58085165a196c333835f174e1394066875b0ece1d744da8663130a189c0a0806308b103360da81cb010a2cb455e867b09561ee4331823d0281009e00481f305fe092c1a281b5062a0cac004835d00561124067824f004e12e4260800503a603c408080cd0de21bd44c8868d15c609240a040cd80fe0d744d08343058e0332127c07f0f9a22ac04382c713421bc404289b5097613042374027836a0e440f3802702820db44d4868a804f01fc0da81e7010a05044d086890d1626444da8985004e00b422c424b86ba00ac18a88090656200c00481f3068a200417f84c910420b1c22481e904960d7c0cc80910009092e17587110df6207c409880d0f761bc437a8991136a1c4c5928ae314822e5c3138629021e08941258249103216f42e084e5164e153c213824390220e741dd405793b22e32003c4b900ae12ec260800683cf01fc1298085134100261ae84490011010e0218b7c836f178c4d38b96804f0b14159802682db2e9c20987990f4a1e8c4da89890ec60a920adc0610aca0982004c24305da002408e816d0656056a0c5c73f0d65056e18a88b902b60d4443f415b90be03740d3816502b60abc600862f0b62188c26f81799626101c1fd82a903d9056e1af86f50d1a2a2c486818b02b604644ab8bc504f2251a0b6c11d05da0cac00482ed023a090c0158179062a22e442f82b9107a06dc0cc816c836f0d7c37a868d0d6e079c02d8055036d079e09f8259021e0464117894712aa2c9c4868af1088906de378899111de2484594418b94fe0d7a0bcc85f107a21fc3588957062a22e4600815b033220f40b6c6a30005056e37d895506be1bd435b8af10762243209bc345107904761a2834300122564121802b0c161e6c4c287a50cc626243cc89b513221fac176887f023a22e42f18b2515c6189c314829d0676083c09081b102620cf2090c7eb05fe033c0a08a5b0679047600482ed0622217c41e8959048600ac30587a51312032c1af81990d460012065c9590c161e644da86290622217c3cd89850f4a198c3f582c50566032c0678a5f0679032e13782fe815f024417b801c80130d0c00440ab852a0212043c8bf11fa10ea042c6f90ec606d40db80ae804f2e3c08e8bbc8013021c12182ed005602ac25c84c3004e015c00480cf00fe0cac127408181e2048203fc1b500de0b1452a40578102021403f81b505960d7c37886f5136a1a3452086270d8218a42e084e100ae050409d806f00ba043c195885510c605b442e40578dbe12ec26084c301c2035422583150a3a23e438f864d0d3a0bc40ad81e6804f00ac12182ed010e02ac25d84c1098612e40658007004e0cac02b4097971e107a02bc1b50056000c0e980f10202033437886f5136a1a3429a8057016e) (ReplayFast.packedGroup 6 0x4bc00180450c161e944c48009068a20ac26a802f01222284607824b113d00be601802e808b000c01988a480070224042860b0f32000c1a2809f0f4a26244c88009008a0b0406782ff041e084c4404045819e0c441af819902620d0c592886d105a083c3a78a3709aa05dc03b877c80070d1404480850c161e944c48009008a04bc224882709aa000c04f8199019e0d7c17f82c110920864430409f810a182c3d2866316c2021430587a5131205343cc89b50f362614331800909f2062a044c5d9006601144338089068a21144b8809f0b7201ca04fc20f05fe027c21182a307e1027e10782ff0846027c5e74089808a02240198345108a23044b3808510ce24c447f86c10f72262436e814d12e22c94571820f0e9e08c41198a7100421dfc4b080a1841e16dc295809f84d20fc2046c033008a219c046897104962582046c08900662304042894f0232032c4b34089862a01141888866808b01140428245025e0d74019833a808b0214122812f0892002427c80890c1612fc3cc87a50f3606640d3819f036226d435d8985008a001426a87e3107e02ac0678a948113002418a8085058e04bc22487fd011202341a2884509aa00140cc81c106be08fc37886f5136a1a3435b86270b7a027c48a8a8b08662bc204fc3a70a9d02363fe8009010a0b1c0978449068a211426a8005033207041af823f0de226d431385bd12c2153c0e585468113002418a8085058e04bc22489670d821ee41a28989108a0d7c26a81d0810b027c04286f51362182c0198088810b0d0c04280a1065202341a080b0811b0d042ec809f00660024044808d010a028419486090f3226d44c88ae3164a18a43138bfb044a043c27085bd144e1e42046c0a1011a02141a082d0814300cc004808d068a027c04480a1010a071c26a835d06ae213456982eb068621243e189910dbe26d45718627044a16f413f80f902ee05c451b81c300ee05543aa833f0e9e0574136826281130d040d14085813e00cc1a18823100620140428553103e092c40e4085811a202417580331046027c00484f9068a200c30487990f361e8c3d08991136a1aa43538ae3164a2e4c36082251736207c04482cb010a0d7a050c35d1002209c1948160811326d440987bb011219cc35986850d82111c11a81e50c05021640987bb015202142f385bd0a8e153c2bd8242813f0d14046800909f211241ae82c706ae05f437d82590ac218243cc87a50f461e844c889b5049e262435d86a90d4e1ddc5c7835f03322e1405481bb010a02842f4809f04c2097c0f9822504ca03f41a081f30b42228444f80ad0a5e1f844494161926620aa07ec0fd01f20bfa07ec829164a18a408784e105fe03b407e876902c2005c0f8819704ee0272132ca4b000909661a280330012208c42281c709aa0962131c28b055a027212cc9710682229407c899c82fb0b1c1a2808d001213e4019882d118222c4404860b0ac21e643d289b513121aec3148b9306820d7c0be888b010a03e432140a18152021405085e884a70dfc22c424f936a2e4a0c0c9b5030218a2058c0b110d5068e43389ed104502c62a881a2811b023418e80b0811b093c4cb8341049e02c4129835f062609fc1a1856100120d140588253049e0c0427c86090f321e943d089b50d761a9c5c780450d822e4c3138b850b8202a404285e9011a1abc39185a707ce26ba129c5d90626300a127c0b100660c4c3eb424b8ade2822058c0090066112441183451002135430587a51312092c1a080b08497200c00182c7180d08f631b8698842b1704281404180820ce20f7c415084d079e243830a8153103c05440af8c6a02ba04bc0f9012d077e267892a806f100c01b41cb8ada0ea20d1ca09113d011602080450f820b1c2b0825e831718a452f80aa82b330a4304414d83620b2c1af40ab8c4e18a42e4833c81430a14130408580820282019c0090066053404280ab0bb20cac46183411142068c604826317b502ae0428033029a00241a0832b0c6202fc4504085868214cc019814d0b0a0024224818b0bb218ec20b83ad0656056446180ab042a16ac1ca84a304ca02120c5c033029a16140048a51063e077c0e5832b1146062c44540cb81961b020f0c32b073d077e195889a83970cd44f940b18622201a019c0b1033a02c40198009089209fc4328631065a200c0d584a30cb20fd418a886310ba21340c5c6c105d61d22066c18b046902c64308033801218c40668aa5001218c406684a30cb200cc09780b117f20d141a1814309aa188c2d088e9058e2da444181210c261d0c00d876a836f0c5445f4033801218c40668aa5001203342518449036e02c44128032836f002406683410c620d140a184d5168e128c318832d0c3215dc18a8100819b0d040048631029a03340d7c449035718c40d587e30686135431185b511bd06ae2db821902422f5a0b6c315115d05ae4748622829b002431883431102051e09089e682871f8c533812189a62a22031c0630c4502fe05f89da823b18c42cd84a7065a051c37d88a282032084235880881f72a8424040cd819a21ac60e84d50e75033613e8c0e806710dc2518589078e0f3c0a6803315ee1462058c4a3104a02c2065c9a716490236350808c817f30245f140af883209c2055c58112dd025e07580fa81231b0458a89e8810b16344f8407f841a))) (q (q (ReplayFast.packedGroup 6 0x2fc01a82c713421bc44da8a41129102fe058895280eb02c40148087020200d4022812f075a00c413f895312be00d416389a10de226d452086c1129501160148087093a02c401a8315029a02fc3ea807501fa01144a6878302d901162748119008905b6163894909d211c207ec035116e22fc16380fc80eb00d40148087093a0c54058814d017e1f544a38c01117201d41af8a47169501d608c86f113222f4c03a8308829b217c42e874b109902fe0438029020200a4043849d148e00d40978029010e0eb4018831501622d2c4a980bf029a25344b2811916f630520a6c6fb12b902fe45b88bf117a13a429f4031893a160c01840af92aa1bec45c408781620d740438315017d021e0588029011a04ac2488035010e00cc057893b116a2c3416389a10de226444da85ee825718bc13c408d806a02c40e0808d062a00cc49c874b116902c601480b1023b128c26780b589a211841c288b2816300a42518631153202c2018c38b079a0f1c05a806b00622802022cb7b061201141268470820318bc5d040af80660402046c35d017d015e2bb81e6805300a43eb8029011a015c1a2844902390236014808d0012250a046c08d005202bc4b5802f1286133c242897500ad023601487d700ae00a40468959000e0d144a1811d908a075c08285f2811b015c01480af12d602344a184cf0686221c2db821905fe14bc05cc45d12e9015e4b08029806a04bc01480b900ae047404f8901075604ac1258c0e8257015c1cf409f89120c7c04f411d80ae00d408e814d033a04aa0a6c029023a161405c8631153d047602b8029006a047418f8341113622743a5888a8257067c1a08893113a06d457489d9032d047602b80b9005200d43188499063e04ac08e858b0c3104ae2bc8618823b22ec08e82eb14da252208ec6d70f660d045fd40b980ae00a4019889901621614504834c80af0cac014c05704fe00a402b803310b61224041ca470fb1015e02b8029006a04bc1ae80830912053405c833702560e7423b84a9033e0474385414d8052015c0418489148e02e448083ab0ad628d43f140b98912264a041c083017102fe019816a8107015c0ce80350052015c05f80830066250449d82c70ac610a408e81b5039e0e742e28be3127d02fe3188417017e06bc18a8101927e250437d88b480af015c43040878066216a02bc08700ae00a405884890faa062a043c0570c5e00a4246808680af00d4014810100ae257c0b6890f0912053451c80cf14ea254a02bc1710912291c02b8489148e070c4a9811d073a24020a6cb4b058e0d7c37c8763034604745c6839d0299068e1a7889c82db05b44af4171836205b6017893c820300a42468631010f02c43d484cf13921182041c909005e244a014c03500520674041803310b6040442f81b502d9020e0418171033a067c0438476833f0d044514171810602e4080c499132502e60198b628107067405c819f02e2020c080890a82e325344ab874b036d020e05c83a9062a2f8c0b88082833f067c0dd40b9833a0ea40d5831503962f8c05c88af12221bec48940b980c2070c0f882c7034e02e20b6c85d10be13a442a83a910ca21a45c6856b0a8a1d6c4da8afa8107020c45c4029806a00a41cf416b821a22620b4c34302d5021e1a081a2805302c4014890b010e24343a5816c82030b1c043890d01fb267c52040878396015e1a28834805302c40f280290c5e015c42e885f036a13a45d384b914662e0202bc06100ae18bc2ec816509b6188c18a85af010e238c022890680af0c544a48345020100a60f2802910ba219442f84e9148206d402b402983ca02c40308bf70052059418a899b03e603f45608261036a1ad44a38891117104c61758a6c81fb0ae41638c01052e1d2c4a6402980c22d2c1078ac106be04c437886f50df226d434686b70ec62e3c0a0831504be00a407e81c3154e23b408c842d0ce2251c41d81690a11083e16381c283cb02c40e581e483e320ec41684731081079631881d1868a050a0e5c4991399070e1a288428173133c24c863106be1bc437a89b50d1a18a40a084e1019e144c287846907f202e421e41c1806624ea0cfc1b10066216c49c819f127506ee0198908836300cc4a041a3913622740cfc4e9036a1a1a0cbc89b17a222720b8c86902e21bec0da8b950d0d062e1d5890082fb00dc2334171921a251c45c847312a9053627088368263295409f411d858e292455f89a0820320b441a883d00c2011207ec8eb1156011447740a989121d62022c119175100f601e8374806b00d43eb80a9066a0112065c5b701570e3c2974045806a02a4065834106ba00ac42580ab0642011408e40cb8152032c1ae802b0c62133c055846313ce0524266405980b20bba065c35d015202ac0158033064222d4058863113b624fc19a885b033a1bec4a040b1806624f2055c4a7005502a601a8538813f0e6c52889b31715011631d89ca806b0d74022809f1286208c07f8329006a271c015409f865a205c04f882109922cc204fc32d0152027c40d80ab1646118a055c32d062a0cac40185d902020b1c30b8489093a206440883a909d22d744e040a9865a041459840758b7a089403a409f865a126431884cf0c4613cc2008460806b126c01a4089820e03d43c240778ab2243a022c033005e25ac0578008805f0d0422485d9010a) (ReplayFast.packedGroup 6 0x24fc0ab8967019e01b44b286070f3626145ba87a10d4e1e8c3b18799136a075c13e892911ee1fcc0fd82cf085e029c0a141b982ae259c0dc860683cb170422b84c11605075e00181e11141055e0e8893f03ae207c04088d702ae25720f0c3471105075e27c83330055055e319815683a3000c4508349068e2104441810301e61dac4ae838f1855065e26e889680db257403688d7000622840cb81cf869221020cbc5a90c6e155444b41418916118a052cbd30f3101b6491800380da235c00181ce80cf235c0048968800701b446b80a512aa065c49f80810006019c4b44003814a25540cb896900da235c49f800312ca18d40a0419783ae22f426782eb032e03fc40f860b0f322644536894b090a07420cbc1d7117a0bac1cd894b137a207c3328a6c814b0784036c1e500da18dc4b2406d83ca0c941938967014a25540eb88bd0646218c036881f0ac2183c3cc8969049e1e8c3b187a50d76198c4da86df132224a447b87f30bc62c9457186290c4e044411384e50b2a176c0f8850909720fcc20d89810c8a112406c8745099501b60eb88bd0646218c1938967064a207c05289550ac2183c3cc8969049e1e8c3b187a50d7626d436f8991125223dc3f9806d0bc618a431384e50b8207c40f7850880db12e40eb88bd0646218c1938967064a207c05289550ac2183c3cc8969049e1e8435387a30ec61e9435d89b5132224a447b87f3041201b40d484c5097a178c31484fb04ad01b60eb88bd0646218c193896703ca0c9440f80a512aa1584307879912d2093c4da86df13221e8c1b289290fe6210420d82eb0bc62c945718629032e189c088822709ca01b42e0871704a9082615e86ab0bd210bc59441f195c6089c592811105d606a40d98b2904aa079e15e86aa83cb02944aa81d7117a0c9c4b38325103e24a447b87f312f2225c3a581e50c46155426b8841127e00960d4802483cb16d44ae40a592ba18e405281578c4616d444b40c5932219f4329864d02ae03120cdc115033604ea0a0c5a9014a188a090c121112d02962698896804b130c06e860b0f321e943cd87a3136a198c4c28763028204ec4ff8b750a0a07741d980a5022a00941f483810dfe1bf432d864508aa13d20eec4c313f1075e18788d703e2020449f81d701ea257454a81e683af235c0eb81dd03c907c6189881e83af235c0eb81e78686220a0f0c8d703c207961a2884083c3235c27c8969001224fc0f080f509b617cc4ae41e191ae25a427c8009127e25741d282ff020e07743b5884106a2220c615845f0171075e0eb82fe83bb041407c893f0102207a0ebc21704121daa0e8c97512b9073e01489688087011c117804283971cbc4c88bfe8247048c23f41c3894a09c20e0c38d070a22b20ddc3e5003a004c00d837508c106de2e3822d0a8106c6164825e835f07e412d41ab8afe1a62070c0e1118d069e21a8ad6821b043446e41a389d211d2022c045102d03ee31f89db0636126407d4197820a05da0c5c6370dcd05c64b687930b6a119c0b4852e82db18c40868ab282d305a446a416b8e86188a0b4c2fd111a033c0f9838f12da0b9426b85b512ea14a431185510c22287c46d414d891211820a3c029110e18cc43741438bce17a42ca82cc8257060c3d5411d86862212040c0810175040606e84c313ed03f626e85b900f605dc1478175030e02dc0ea40e58aa615842af886310aa21840ee8848817f12e400240b1882610445a8891c815f038412940a1867a18a2040c345001200bc04088430c6a050a040c081001200bc4af809f89aa18d40b4408d8c4e18a414e833c810f0df41dc408383322a2a040c345005e002404183411146021c43288430686084c44282ff01420202043c3450052002430587a51312020c0178449025e210c26a800506860664474888506be086415782ff07e20202041c5a90c6a188c26a81d080c72aec2954045805e01d402288210b5218d40314075927a019e022802f12be019c41f863509aa28cc1a1888080cf00bc4af804506a2220431a814680af00540068784808b0d740158009102d00a601a804500ae00a41c58343110e1a543eb4057805200d44a1802f12d621e4022c961006b00a401a812f008a015c248832b00ce027c48083a700ea107407284d709b61ab203ac1e10089019e022805700520cac2c7835d006629440b54057805201142c78067011a270c02b838b0a5218845f840578052023408e8045065600d402b89530e960be2033c029008a163c1d6808d093a047403a838b033a304c1e38067160a2fc203ac029011a040402b808300ea00d41a0889b1142228c08c84e914c62dec4d2897680af015c45d408380ea00a4046811d00ae00d44a389551172227408c87ab0dae1ecc014811d093a01142c786190d822f1203ac32b0089015e18f8045805200d4097835d010e127402b804501060cda022c035025e015c1ae833700520114058808712020e9c24e807507ea107407282fd0c422cea03ac0350162021c014849d008a04ac02b8901074e01d44af82c713421bc44c889b5169218a43f288bc80eb02bc4ab4057810e0114014805700ea0c5413f4075810e0114014807507ea187420e4075806a02c401480450256254c4af82c713421bc44da86c112b90116022827f010e00a403a89c30aee02fc1c5870e817f00a4043810112be)) (q (ReplayFast.packedGroup 6 0x188c10c84d50fc500c6002835d01021e54018804918221e9a024c0810d7a04c201fc4f90936077c0dd403198161dd200bc2bd0bc9005655b8127091e284a006c2eb06ee26444da8ae3164a29dc5368225021e07843b689ab09050016054809f000a005c00a800d007e01243b680fb00621e3c02b877500da0ccc3a58784809303ec027804b091211fa01fc00d002e0054042803f01d618cc07d403f802a003400b803f02421e1201fc017002a00343b28015001a005c07d808b012a024c4f280810eea0c9c3b780490eda1d54027804b007e185c23f403f802e003400a876d01f60fd402683950116025404989e5002e003400a876d01f60fd43a380310f1e001401f8699003e19b40f981f901ee14c2024c017002a0034045809501262794040877500621e3c002875501f605143a383270ede0b8c071876507ee160c17d81f303f227ec3a6403181f6005c00680150062123424c84a3094e1db43a381530f0900c600b800d002a029c04f8017002a003407d80a906661e143aa80310e8e012406080028093005c00a800d0ec900c60068017002a1d94002800d002e005407d804901520ccc3c2863f012a024c045804f07ea00c42c1876d13ca0f34193844306f21dbc0e58aac81f702143fe400381f6000a139cab10005008e011800284e314cc15f42699592000a132c4810005098e5f1800284bf14cc5fd42599206000a12bc9c3000509565d7800284a72dc400140ad815a000a125cb2f0005090e1e88002847f28b4001423993b6000a11ac543000508ce11c800284630e9c001422d8ba6000a10ac56b0005083e2ba8002841315bc00141fb8af6000a0f8c56d000507ae2b9800283c3153c00141d78a8e000a0e8c54b0005073e2a28002834f14cc1d541978ad2000a0abc5330b21054e00b8015001a1e5404087d3010a1ff419881458f8605143f8404d8fe216d40264145875e02143fe80050602013c122847303d61fd2090c1530151013602681450f8501360428017001a005402680ea80af005c006801500ad02a600b8015001a029e3ba8057810a029a026c0a9012a013c02685d500ae04840ab81530f79055e04287fd000a024c027804b0fe2160c3ee84730fd2065c060c00508e6055a02bc0a9012a1754002804f009a005c0258549000603043ee815300ae11cc3f4847f010a1ff400284730fd2024c027804b032f12345094153810a0ccc3fe40c195461fc2054c04f009202a42a881450f8603043ee843507960e1c3f84145810a005c0068015013e1dd401487fe81831544027804d0aba152c3fa40a98bb202143fe80950126022c00b800d002a1ffc0148bbf018227940a281530fba02143ff80290fa61ff419980850ffe00a43e9809f0f86000c3fe80150bb2005c0068bbf0b5602a20a2c0850ffa013c0268144818302143fe804f009a03043fa81458ae2152a060c0150bb202143fe8017001a1ffc0148bbf0fa6025429985d7032e1f2c06080e306661ef2060c09f0f86001411780850ffa051406087f0832f02143fe87ff00520c9c3e941538b12069a0a2c00505c60abc16c87c703f21ae2054c3af010a1ff40028301009e005c02b80a908e61fa204fc08506621ff2042c0850f96005c0068015013e0d243b4409f802e003400a80850f96065c1a087d3068e1d3431c84d5028902160cb80950126022c0248017001a012c00a808513ca073c04f87bd093603fc0a981c702630d143b4409f800a182c3cc8991013e04c43f441cf813e1fa400280170fa6182c3cc8991064a04c402b409f81160254049808513ca065c2428bd4810b02143f4860b0f3226d40e7806c810b065c00b800d002a07443ba808100da02143fc8345013e1da20e8c1d1064a1ef20e8c0050c16046432741978126182c4d887b3032e005c00680150f1e005c006801514821d5a0e7c62909c2013c0258482832f065c3f441b980c22c620cbc04f0096284a0abcbd50fd1050e08a81a1150904862a787f4800b048400287cb0f9e005c0068015068e0d243a687690fe216dc0a1855507c9051631185b907c9050e026804b06c104863e7809501260134025835b061903de2db874c81d71dd4053c0290ead01b600b800d002a1d5a002c30f0f9d000e00188a1000a0d0446b4005800622840f0800512aa18e40904005800622840e78197000a2572033c2110cf100160028067127e216444b406789f2019c00188a103e221040028347110616dc3118897005b01ec003c36502ed00160ab896700da2594002856110c6075c4b982110aa227ea002c96903a224fc0ab8967019e01b44b286070f3626145ba87a10d4e1e8c3b187a50da2075c002867b000e14242618841005a2572051c0a3141900b613e8003114224a447b85b70286225c15782e5028a2a42003c1d1000622840ab896700da259449f8607037200143d187630cf6029c067879b130a1e943688799136a24a43f98429085e13ec22c84530c022e4c3298703070200b417d400581d606cc09781d1127e055c4b3806d12ca181c3cd8985019e029c27e845909fe06640dc84f9000e2dd43d086a70f461d8c3cc89b503ae09f449488f70fe600145c98a0d07ba179c1f7821481d7074449f815712ce181c3cd8985019e029c27e845906f2075c40f81f1108203dc075876b185625720f8c00306922282053c1b903a2) (ReplayFast.packedGroup 6 0x411580431612021c43a406d96d6058c00e86610cba05cc5b580b704ee01b2025c2310095000e00188cb015203f20dcc1310c45000e001889501520c9c49840438822010a0dbc55d037106be2ab81b68183124c060402b8c6e00aa0c9c4f90961063e27c84ac831313e40ea417189f219020b5c4f90881059e27c81d282bf13e427b40098a2200220a9c5150011051628680088283123c00441378a160022098c4d3001104b60e3800882531354004412389360022090c63500110436246800881bf126400440d3839a002205cc6390011027e0048497013d00ae31a802a816b135c00d40b184620742001c003015224c2001c605021a04a442b8121102602e418d88b105c602d448c80e3124a000c38c86d105f607cc0fc824b0b6e21da001c0b902520c6c05888570242204c4828925000600240308411081e29241db892d06f2095205ac31b016a02e4069891d091208e449240d38242204c09488570162241403088b105c623841e987df08261044207811908ea1d0439e86630dba19fc09e8307076e038c06980df044e19541c140b1916202d405c82571232090c0588009154a2492058c1211026038c171812910ae2474058811907ee1d0417d86630dba17fa05ac605024602d2090c605024104a630283310219048e498863f02190486199810d919603f60148934817302a449a8931082600a4465831b116210fc117833110ad02d6319802a815324d43768b8e8067058c03680b702e500ae1a0810d0f260d0408688d50be602e40b84009801200ac469802912b500ae004895900660c9c44e40098012234c019889d005602d442f8adf015103161178c1a815302a44ab800911a6254c0cb823c815303f43518033113a02d442f8123057a048440d80a91276158400488d3107a00ac06e87eb11de248430387990f4a198c35d81a5033607d435580c4824702d442f80a9127603f425c85610066227443f812305fe033c303879b130a11641bc867912a5048e019826f11390486019889d00120c9446940fd91c6048405a885f015200cc44e800911a6188c055c325083502a600488d3016a217c47181df01fa158405481230c3602aa091c8e303be188c090c5b512a503f64ab81bd05ed02a605a800911a600cc44e81df11c6256c30285d9015203f418785f308ce22e41c2860f0b26008c3cc40fd80660bf444e402b861e22e2004c02b1036020449d81230056206c040893b016a217c004890d00c21594019889d068621fc1ae860505fe048419d81f30432085c59584af0252281409687a50d760974112830d031e006c0af835b054e03f2096c009121a02d4529885e80570d7401540098012048c0ef812b800a119a091c033113a041409b4121806622741a1887f146e08dc17f40c18462048a05ac033113a0ca44a980c10bb202d4469881b010224ec3028033113a084c0ef812110fe266c1a8883c824316dc320862281f7121c11f40c1806622744ab89bf12a502d601983231139027e0ef80b48067030404f80330196254a056c5c915ca2862019c033013e0d0446980fb015a217c108895281f7077c5f340ad92b2255c0568aef0f4a1b4412282f503be188c17288e301f60bec1a480cf107a17cc03d817702ea0d9c0df8ad50446058a07dc1f3015702ac4a940f7819e0bea060c34710fd02b62dc88e2815327a43cc89b50d82256a052c79b182e0dba050c12d032606241b4409f815224ec01989590012234c4d681bd013e2bbc3d286d105ca028445c80a505f6038c05640a5814222e446980a5015b0c6440d40a5815a00cc4ac8aef068e21fc4a985b703fa07dc0f980a10f3626143cc89b5014a1714060852f17360dc41f040a5806625640528aee815b00cc4ac8aef068e21fc4a985b703e61e644da87a30d52158411282490d82189c05685bd03c214bc48680eb873a245a050c03312b22bbc3d286d1068e21fc3cc89b517261e8c354879b130a1b7c4c885610fd623bc37d8ae30c4e18a411385c10256033450e81f304920d244a985b70a5e02b41bc890d077a10b405040cd85ca03a407380d7157223d419f40c18ac22bbc3d286bb018221fc0718797121a03340f989530b6e02b2066c0e315de1e94331813d00b604ec35d8799136a15843f589210d96096c0b382b5170a0efa060c2bd035d027e004885f013e22e418b88d2813f00cc4ac885f013e206c49d860b0f4a198c36880e30012234c0de89ad05c628740608051027a045408c860b0f3626143cc89b5132202443138629060617245ce81db01990306019895910be027c305879913220024060822515c5030649d881b01c6256430587a50da228740f9885f11a606f44d6836304d603041048952818302444ac409f80120cbc4694009927600244ad4033813e24ec05488e500662b0a054c953068e0d2443f883d0b6e1a92053c38714f5027e302895b0052234c47281df013e21fc4a988e30b6a15541a9883c813f05ac3098a690f1e16e400d409d81fe050202ec05d1421025624f8156800b00140e0403d800a00f2049c00506e9022e0028a1a810b00141f1406d800a027202bc2a10481013e26d84b2809b22a44168b41117d012e24384788093007c3ba830f0efa0c8c19287550f0a00fe0068ad0803f302c002835d00621e1401583e306ea00fc3ca8075005e007c12886350a5e)))) (q (q (q (ReplayFast.packedGroup 6 0x20c003882a8107226406e806d8632201a033c009007e2d344c3852b0aa2181c3cc801903160122027c10f024e201c06e8796809326d412f403f800600641ae89870c0a062c01985b50cc214bc2958379070e0ffc2a8862301722de41a483470f8a221443a84290c0e1e643d187a1136a1aa43b186a7172e2e4c1da83bd007e055c2e282450146179a01fc0030f8a0824424806100be011c5878bd08067006c00e801301260d1c0ff852e800f001c2aa4027905a039c45a4019801200fc013896d111a16d4330852f07fe0d1c43789330c460a4c148802b16d60a7c13d80190065009e0068009130e00ec2d4852b068a303c3738161005617b4013403b80762d8a01fc8c3130e00fc4b685b5007209ca01fc8c3001a00244c3803b00fa25042da809104e500ee017819e8013002417f403981222362004c0390b6a14bc1ff800d0c460024191832517d100264c380390b6a14ac2a8852f07fe188c01f86090f3226d401d83f90cc20034004884f118609cc36088d8807f00e42da803b0a561544006898710b6230c1398159128100ee01c85b50a5614bc1ff838707f20de43308987001a00ec07880ed018e033c2a8862301560b9c0cc8167026e051423e860f0f321e943cd89b50cc6261401f89091516205a01fc0cf0012288a01dc987001a00e42da852f0a560fe41c383ff019e15441bc86610c4602ac01d86090f321e943cd89b50cc6261450580091192234401f880b01060b9a01fc3130296174445440098c0a0204022814b01f205243f18629052613842f68171001100ee01c85b50a5e0ffc006852b0076024c31180ab048a1984467834310f60a4c2f6806d150d00e64c3801b003a004c049852d0aa20122006c987071e013c04d8551001a14bc2da861f0036007400987ed08ce007c4b68095169a0c9c1928089061e2dcc01f877c801b013c1c78039001a135c23380cb01ea03f4033884b012a09fc42740678136148c00684d70c460e3c01c846701ea033c0338103012a02e4084808517be03bc415880714f2294a084c38f0072003426b846701ea040c04a809b0a46188c31b88a303e6019c615886b057a28bc444880681eb083407a80848207003426b838f08ce05a41a0800d09ae0e3c233834310d630ac5ef8c1881fb261c4528029012a236a065c00d09ae25d404d85230c22188a006c38f0072026c29181f300ce013c4c3801b003a1fb400f8775012a26bc10c832511be13cc0658623001a0c9c252400d94a61e6400680f3861e1d4a065c6330c6e01cc14d80c9857a28ba04dc04f071e14a429681bf0c3e0bf42334067809e0e3c03385290a5a06fc2da85a904a2187c01c820d00361fb44ba83770e8e096424e809f0aae0322033c38f00ce14bc01c809b01961d1c00d84d708ce03d40798893069220d2065c06701360e3c297820d185603f4449409b871e14bc01c804f089207c42bf8583013e032c106801d09ae026a01cc0390026135c23340cb813e160c2bf81f1071e14bc2a8804f0892032426b808508ce03d404dc62302e2025404d40c9930e013c00d87ed053601cc377836b003e17143ba8095135e086446f82bd0c161e643d089b50d4e03245c98b970bca179c27281ac80cf013c4c385a10b6a09442db861f0036007400987ed11be25d43a382bd03e2027c24387730ed9013e1c78987009e032c2c3806713d6224c29783230b6a037e4b6801b003a004c00f4067871e019c02780cb0b0e03f2065c38f0a5214b410981c11699013e1c7898701be14a42968a6b0b6a16a430f82050426006c2338377169a007c12c81690196013a06fc38f130e08242c082670a5e16d430f801b003a004c23380cb003e1dd41918b4d009f04240b2804e81970e3c4c3897508ce048c24580ef0e361db204ac349009f0e3c027852f0196037a027c103071e026423382f5012a06fc0278551019e261c2918623038e24dc6158146838f07cc0a6c23b0c0d040e1c782f5012a06fc02785510132119c0678a67108a16d417286070a5e13c43d24095871e019c04a8347105102561c7809908ce019c04a852f01bf16d40a6409581e6040c10383470e99013e04a83af0afa013c10a4095869207041c7809908ce037c2978039012a20d40798747185603f61a38874812b0e3c29781f3013225d422489870aa20bd40f88587078a025407e840b038e21142aa807b028f0d1c0a341c785ea112404a838f039503f607e8072838316d42db814d868e237a06fc38f0132119c3198583106a040c07987471616188a027c0df0c660e3c4c3834901320534138804f0a76247c31140df83be037c4ba416380fa16d40b186330381058e03e8163038e055c5f38a5c838f250c0e3807d0b6a15441c381cb8a5e07cc07e41c7930e0bd404a807d102e0ccc0e3857f0379071e2da8157005607062aa8349107102561c78095037f14a429685b50b6e06ee00e8392812b06ec0df85b50b5201f42798975066602520dfc9870aa2188c31980b90c6e055c0de8975083a127c40c8821104613a46118606837b205c42d89410df60c6445a40fd81fa058c03e81bb869202620b1c34909ba285207ec12f0c4618243d286d117d2119c06786c28137261c2a8835d135e226426b89750c46184405c863713be228c0ab85c5083a226c04d8a60816f037453c860681530c3c425400190fa) (ReplayFast.packedGroup 6 0x19c48482e50aca18241a383490f4a21ec41c86d101ee00b2033c60b0f4a1b441728349068e0bec06780e300ce0c644024067805a0c64400402d89ba00b42aa405f8086002c0068001000e07cc03e801b003a004c03989af007a0b9412a829b15de1e9436882fb01c60c643c240438016091400680010012001c0f98987008601f400d801d002601cc4d781bb167a00f4377836b05ca09f429482550aa20a6c577871114421e644c886df136a2b8c59286270c52089c5cd85c10199010e00580010012261c1f3804d04a6010c452888f0f92222c44985650c0e1e643d18991136a008c3548b25172e29043148197021e226c27084e51146120c08d868e80870024129804d0016003400381f3130e010c0248909116a15943068a21068e0d243cc80cf10f620e4011807b09ba14940cb8177081607240b54049809a0b940f9860b0f321e944c889b50a3a1b4416182fb019e038c06b80e701d22e5c1a38049105a21b440484dd12a101265718b251482089c58d404385ca01344a188ff0ff6230448a8349108a24bc2aa802b12d61c4402180e31046012403d805e8087000c2b182fb0d921b3c4c889b50d521cd45718627172e2dd411285bd03ca046c0f04015802a226a005c00b0085013e052860680870024003801b003a1fb401e82670a51002e000800b0086000445280070422017a024c0cf01ce019a021c9870086013c2a882090b02181c0248798809f002402689870a520de41ff83870c46224c31b88a30abe10a430387990f4626d435483b5073a097c12c40438c1600244c3800704221e64133852907fe188c0158043062e2912021c34700460244442400b801200044258867001600ce2aa8b7e8017001c0f98009001a216c172800b0c3a00ac43280430f4a1b44019404393d2181c129855f10a900ce17282fb0692033c4138347038a2abc424400b9452200a000c009000e0034109800b0aa200cc027809b00021fb419288030086219430387a30ec6013421481dd104e13745f48554809b02e40dc40438006001c1098325100621443e087ed0aa20bd400486370502155405484b90262209c42680dd13ee0092000c0030066013c04d800b0aa2001c10c820d043a07cc02188710e9a02f4192880500c2181c3cc87a50f46264435d86a902b60974187886d05d6031418285e314da065c44282c900021a7a021c033009e026c4c3800b0aa2001c0f98043061e013405e832500fe021c518815a810f15444048821018a065a03fc0030192181c404880d0f321e941758991136a1aec5658629060a09840c18058809b1544106821d03e60ddc3a980c515961834112879915f20782021c551009a28c4021404d8aa20184126860d0f322644571830f064a2022021c2bb05620af40038043064a15441448007001203cc1ae801b061e22fc0268637016e06e2021c0030aa207cc17580c50c1a09740cb87990f4601fc47d89910d5202f419283051042046408a88ed0086021a04dc0070432084c004800d10ce221c19280730696211401fc03f0aa9013e0058551000e086410981f3009e219c443891503e215fc4b582bd012a0c3c460409585d608bc599404f800e084c4c3804f10aa07c42bf809110c9013e2a88007130e013c0cb857f061e0314457404f864a154410c81f3009e244c0f880c5096d013e027881103e21bec144404f8aa2183c3cc830f0a3a013c04881f0809f000c30787a50d76198c3cc89910fb621d445782bd0d560bac1828ae3044e098409a81330c9100ce0058007042600344c3885b128600cc48481f10afe250437d85008067001c109800d10b60c9440b821910f607cc0648941032e0c3c45a83ed13a606da005c007041a084c004800d0a5200f400d832507fe2faa004c007130e16842da85a904a2148c2db801b003a004c46f837704b200245b9855303822d3400582bd16d100262da801b130e0944006807d005e004c00e8775000e149c2918331064e06fa003c009000e16d40194007801a261c00380290012013c044852f0a56188c2c183ff178d0226319816c81070c6401f404f800e01cc5b9852f070e2454295855107fe0de433089870052236c027800905ca0d241a3818b0c462114443896b02ae02e4149829108520d9c151826d151a05cc0f08155073a0cfc1da867f0dc5019e2268844809f002400389871186013c1988b7300e625ac297852b024a09cc33083ff0aa2188c48a80b90852171431387b50d4e179c157829300bf0d1c443404f930e001c014804e8013261c003802900120064191804f91b625b42c282d48033223419888a48013001c4c38029001200644ef8b4d13ae26ba00cc007001a0064193832516e601cc433852f07fe188c01fc36505cd006600389870052236c4b6884f11520f5c2da86fb049500264c3800700520024187831511b500264c380070052223418d88a4800f0034004803f135e2d342978387112614ac2a883790cc200644c386070f321e8c4c889b50d52019c0cb82091146212c003888b15c6189c11285bd03c20e741d483b50772174421480610105001e44988990aa2181c3cc89b510961e8c3548379135e001c44d805f01721554415804f01120ee4030806c81130e740b740838282201a02fcb93172e10a41da83bd00be011a003c8990aa2181c3cd8985135e0ffc1bc8a0b019e)) (q (ReplayFast.packedGroup 6 0x2524507883e815316e431b82d902f22f9a053ca33006501ce2d780de80e31dc409c85570b8a10a4217842509d213b4039851b00e219dc0d740a58262279a01fc03f1279027e003881c812f13a42218a72812b0074009801b06ed0206040881c811304c40948a66810b0b64019407d853a009a03ac30f1175018e610893880b3020c18340438342010a029c1a90f3901161c6810708c9010e08a818109da061201fc08100e900f604f800702f900ee0d084e68073119c20282d705fd00d62438034805f07ec0174035846208fc23c819502bd00ce0038880801302042248009017500be11980b0805713a46124025800e227a00cc007107d005602d81b0801b0b2402982608017001c49e400980ea001e4c380070002181401a80090422084c1988b5b003100260008605130e00d40068a17000e0034106800b043200043028987006a00240f9801507ae0cb446485d90b86158c4058061004a08541318529073a0de41dc8a8f0e3100960008605130e00d4003800d041a002c00a88c907ae158c10c85c303e6025418a88a8802b00341938000801b00043028987006a003400a8899119e00940b18214804b003400480010c0a261c01a8bc1158a01f200ac0010c0a261c01a8015111a00043028987006a003404480090c46181401a84951265005600380150416002c00080090c66009401580330fd9002e0008009000e160c0058529003600f2015c009000229a4006802b0a520ffc031402b804a00040048a69000e07cc2a88215005e0ccc206802a805f0b9425c80e305f61b2436786cd13222a0439a865f07da2d940308a8b027a097422980e102f608a41b84025800206740048a690c6626bc42588a300161554098889310560ccc4298806802b00043028987006a002400381f3037600544ef886b10962b142a8857d042a228c15e8605006a223404a831b1115005600381bb000218144c3803516b6002c000800d0c0a261c01a80890012001c0f98555004a0ccc00a802b8692200200ac0e305ca0bec3678a810d9226441a38014804b0d1c42440159052039c43a8605006a21bc199880515520c6c43683ed04720434132400b800200240534001800e0004012800b041a082c00a40258002001c10d821d002b303c015400b80160004004898701be005412988c911b60214017884f0aca003446788c5017a001c0f9860d0f321e944c889b50da21aec012821910de00e4405803b11b2170c5658261007e2c945cd80588077001c10c886f0072202c004898701be094c46485650c1a1e8c3548799136a26440cb825506f200ec1128ae3007f0c4c454403b9192231405e81d103ae0e742de83b9062622a45928ae300b2060c31640398012261c06f82531192159430687a30d521e9435d800703e60184064825d11b208940cb825501d60742012c8db03e6223410f82e5007e0094405402f800200bc00340158002002c0038015109e00be108821300570b4c43740158002002c46d800d119e261c06f80850012001c0f982450ab60054446821f05ca00fc4058999004b0b941a482fb105e033c26e807b0c4605dc01581710259005600088db130e037c00381f3043221bc1f387bf0f3226441f688a90626202c00a87e7007100563df879913220fb445487a50d7626d40d388c902b60ac415d88c50fa218a431384e10b962f3427788d08017261c00080df010a02f40048007001a0d040058025002a086459b802907ce020401787e3008a1efc26e83130f32188c28e8991136a04843148627148213b427285cb00861a0c08f8c15173100564c3800101be02141a0800d000e002c0128029048a226401d821f0f7e02043f38799183a01140d38991136a137403d809702ea05dc1f6862902ba04b444584e90029002e052800b109502961098219170100964c3800101be00940038219001a261c0548197014a1a62054cb37005f00bc08e40a58c3a001c10c8987048a0024129800d032e09540908403166e02043f1804503d20c4c0ba8177029e09a40c6815d0752057c23e4025930e00a400080df001a226401d808104aa0d140b080450c16100c1ff85f7012e1e64090817502ee26d4520815d1136057c0a78afe8007000c01240a38006260202cc00300b1010600180408137000c5874091800602ca043c0031419020e001869e80ff000c08b4073800614f2036c003077d019e001878080bf000c32b4049800619ba021c0030e3d00b60018652804f000c538400b8422303a000c00703e60034000800b005a009c03e8073135e0b942ad803f09e61efc3cc899107da0c6459e403f81c6287a013c02d00160034004800703e6010c013803f00922edc40080e3107101265ac855b0299009e0218009130e00b40058245001a001c0f9812f06320b9402f855b0c121e643d289910da20bec0138555005601240de402787da009a02fc8c107da1b544bf8a1d068e0d240678887108a01ec497844c808700b40058001114a156c062888b063200240268001114a003401688990016156c30387a30ec61e6c4c28807007e20ac26180b701ba06a45018afd0a0a224c54283791136138408783c10a5100b6005800d00020024021805f009a094c01688a5112601b4033882a80db003444c8565016e01b2016c00900be094c021800b001a001c0f9802d16b2019e0418554805b) (ReplayFast.packedGroup 6 0x257c00288d505ea23cc3f78325103a00743b280bd05fe07cc065867d0bc6003402486e906a9003602d800d0029007617f80210026258400288d5064a20740048003002e2184017879b130a1e9435d879913222c5c4af88f30fde07cc04582bd001624f400cc0990051002e15e825b03ea19f42f18069145e020c06a80668013001400588d48007001446a8003003218dc0044019800a235418788bb0fde23cc009896112be000c00b80e50046207400c893d10c200bc3d28663035203643d186a90d761e644c882f515be178c33e803101a2007409f8015021e046402389491492009200ec133003900c63f788f3003224f40d48a8b150a28ac487810f015d000e009896100062614512402f8026258458b860c8007001446a80030017002c0098961002e218400d8adf1175006e002830f11a9005e002832311a9000e001801312c2001446a83230036183a001c01312c2001446a88f30fde00bc00b893d0046207406e8afd000601d2011c005064a235200bc02f0f421a9c3d187630f4a1aec33187990ee2257c0098961000a2354192830f0646207445d88610352014c58b82bd01b207d400b811101d5005e0d4850509c2243c26283c311e61fbc32686470e0e005c01d84e3005a25241d081af0095005e27088f30fde028c2d18017018616fc2758022805f1e9435d866312be001446a801312c212e4261893d064a0c3c191881d1176218415e8029130606a4545813b1456243c087894915be03ea014c00511aa0c8c4308325103a004c4b081f305fa056c095890e804b03ec48740238096252200fc0f300f602b200ec05b0122016200ac0150592089c101401b962e218200cc1010005004e002832711a9004604680f102a6064400c4005800a258a007c06101de309c5294005873e00141a2803f013200a400980110c161e643d289b513122904007890b013a027a009c0a7013200e404c862308c600f40a280ac802300fc05380990026003c04f846308ce053c008401380521bc437a89b10c1e294c2a8807710c20c4401188ba801f06d4097803f014e0264014860506ba0d7c1a182af08ce00dc05680f7030e062404780c9080a03041cb817101d10016009803f06ba003c00284d708ce0d140534013807e004c0ef800501b5004e009803f00523084059809d06a20262009c03f093e03fc06b804508c602d400f4011806e02b2007c03112d9002e4b1800b03d618dc0088013001e007400d84350b5e20cc0398623010a08b41ff83cb00d60c6412081d0803b0044009800b03d618dc00d84350b5e00942f840118022002c31b81eb003a10d42d78073010202142f88025078e0f2c0a8806a804b16f4012800b0c6e06ac00080a9073a08c40284013804a002c31b81ab03d60004054802f0066013c00984350b5e17c42de81d1073a01460288063012e2522028c943012e253a027c04f086a004a027c1eb000218dc05480130b5e0e2404285fb0be2015c11a8319031e0f1a019c00b0c6e06ac054802503d600041188013086a16bc04983890be20f2c042822d00a201940588241061e258404f803303521a4c305402f801618dc0d58764804b18dc00580a50132135c06f81eb0002025400d8013003a07440e782ab004a090461082db0eda03ec01780a0804b18dc18783490049002e2ec82510c6e002c00380ed0c4500965f088f08017001c01289e70152001c027800b12c102161078a9a8017002c00086370b5e024c60b85d90c161e943cd87a30cc626143b18325013e02dc06e81a901c20b82027c6370b5e024c000800b182e02a42ec80d30c161e6c3d18985064a027c0c980dd03522bf43fb890a804b001c012893d0c6e001c2ec825113ce024c3118acf01ce101c1a980a912c218dc04280c50bf607cc2a8804e8127024c311401982e6006207bc175003103c6078801881eb03e400c407b80f60062079c4d90031024e26e80188103188c1ff801b00260074049406d810201b200bc561002d02de2b280b681df157c39840df8152070a06dc12313c5034e48a80a91225031e3608962817705fc1e4402f893e00ba057c0fb129102b60bb801880e710e416e403381ba036c44c400192c6048401980730002077c311400192c600cc000803f11a900060548000814b17642594033824202b40198245014a188c05780a9025204c40ef801d0026006c4d78001064a032c08582fe815f048406f8131001226ba052c0af01be001c05240af815a04841a980890c4500ce05d87ed0066279a056c5d904a1029e08280188137031c4f3404d818e0132046c0d30031021e05680870bd102060238a49013501f64c887ab022a28640ed89b50cea023403c85dd0c4e1304057807c8067160411e4009800e029c49e800911aa00cc192809e8067001c053893d010200cc4f34081825e0202053c007014e03b626b89e681d7034409d40a98c0a176405483d7005218bc4bc40a981d618f42ec819d015103ae075819d107d03ae1938349004902a6128855513cd00c600e801b002600c43c2408181022352019c0a9006503a6309803281bf2f9c01940d7946e00ca066c27d0b75032e13e8220819307b4019407b80f600ca063c5b9006503161498032818316c4019408b842e00ca034c05b096900be060823100d207ec0178a65011502ee2d7804c8167001c4a440ab927a))) (q (q (ReplayFast.packedGroup 4 0x301408781ef09c2121c241890f124e0e74524805d13ba1a3c1f780868023002431989610002227c05c8963001a182c3cd89850f4a198c3688799132218dc4af88f30fde038c50e86d3164a01f40ed811100de06cc5c38200801b00244b1863312c202e46108001113e0b8c31b895f103a02ac05c860b0f3226d436f89910f36258c61086d3018e2c945cb8b9300f219d405d833f03c609d435f86830a420bcc08f400b80020d1c44f40098002227c1a3809b13ce024c001c0010692227a000c0030002005c4304003800a2354001804d13cd000600288d5000602e400080090c4603341a58acf0812023400880ac8013004c4b080030002257c4b182bd0046207400d88bb162e23cc3f781df011224f406e860b0f321e943cd824f0cc61aec4c2819b034a079c0fa800c8007001446a8075002625840048003002e218458b895f000a0bd447987ef005e1e943cd86630d76261400580cf01ea029c5e4881d127a07640a1806f002a012400686e903ce0d5200ac009002e21840178799132219f2006c067004e1e5a005c009002e2184017879b130a1e9435d87991322004c4b08b1712be001446a88f30fde003406b82ff057a0c940f98261103a015400a800b127900560018018801b0024001801710c200bc3d286bb0f3226440098961162e) (ReplayFast.packedGroup 3 0x4400a82e50da20bec0fe81f7001e243c037802d0c9a017c386893d0e720e8c01a89490226068a007c06f00be1c143cb800f151601fc1c1806d07de293a00ac00906ca033c008893d003e279a008c0090c662584000889f0172258c006860b0f3226d431b895f17262e5c172879b130a1e9433186d1001622ec47987ef01c60bec0088013862e2182008c0e3089204bc03781fd03ee01040168adb0c9a066405f86c6801b002c45d83191039002e005800912c618cc4b080b918422524000889f0c6e257c1ae88f30fde003430587990f4a1e8c3d08991136a010c35486a7002224f40638b250c4e18a45c980790cea)) (q (ReplayFast.packedGroup 2 0x2e44b1800d0c161e644da863712be2e4c5cb82e50f421a9c3d186a90f4a198c368877106ba23cc3f78b17002a0bec03781fd03ee017c386800f002e00ac2e280710742179c1238540802f1fbc479835d0012258c05c863712be18cc4b0800d0002227c30587a50cc61e8c35487a10d4e1e644da8b971726) (ReplayFast.packedGroup 1 0x70002001446a40018006000444f8347001622ec0098011001218cc4b08001113e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h29 h30 h31 h44 h50 h58 h59 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3939,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z887 u50 50),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z304 7),(R Z4011 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u30 Z1085 30),(R Z2221 u123 123),Z3424⟩,⟨⟨Z483,Z4098,Z483,Z483⟩,Z1341,Z2450,Z3633⟩,⟨(R u7 Z720 7),(R Z1735 u50 50),Z2686,Z3816⟩⟩,⟨⟨⟨Z35,Z3956,Z35,Z35⟩,Z913,Z2022,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z339 7),Z4029,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),Z2265,Z3469⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,(R u92 Z1430 92),(R Z2511 u50 50),Z3666⟩,⟨Z765,Z1787,Z2753,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3975,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z964,Z2062,(R Z3315 u127 127)⟩,⟨⟨(R u1 Z392 1),Z4047,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1197,Z2340,Z3524⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4136,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u30 (R u29 Z1501 29) 30),(R Z2619 u59 59),Z3724⟩,⟨Z788,Z1852,Z2808,Z3899⟩⟩,⟨⟨⟨Z161,(R Z3993 u50 50),Z161,Z161⟩,(R Z996 u28 28),(R (R Z2164 u105 105) u122 122),Z3337⟩,⟨⟨Z455,Z4081,Z455,Z455⟩,Z1233,Z2382,Z3591⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z4155 u50 50),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,(R u92 Z1639 92),Z2665,Z3761⟩,⟨(R u1 Z821 1),(R u101 Z1889 101),Z2875,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3943,(R u1 Z17 1),(R u1 Z17 1)⟩,Z895,(R u101 Z1941 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4016 u127 127),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1099,Z2252,Z3432⟩,⟨⟨Z487,Z4105,Z487,Z487⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨(R u71 Z736 71),Z1751,Z2690,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3961,(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,Z2028,(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4035,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),Z2269,Z3486⟩,⟨⟨Z535,Z4122,Z535,Z535⟩,(R u92 Z1434 92),(R (R Z2588 u113 113) u122 122),Z3689⟩,⟨Z771,Z1813,(R u126 Z2790 126),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3980,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z973,Z2117,Z3320⟩,⟨⟨(R u65 Z418 65),Z4067,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1201,(R Z2353 u62 62),Z3563⟩,⟨⟨(R u92 Z584 92),(R Z4141 u50 50),(R u92 Z584 92),(R u92 Z584 92)⟩,(R u30 (R u29 Z1506 29) 30),(R Z2643 u113 113),Z3745⟩,⟨Z798,Z1866,Z2815,Z3903⟩⟩,⟨⟨⟨Z187,(R Z3998 u127 127),Z187,Z187⟩,(R u92 Z1014 92),(R Z2169 u122 122),Z3353⟩,⟨⟨Z460,Z4086,Z460,Z460⟩,(R u57 Z1245 57),Z2388,Z3599⟩,⟨⟨Z670,(R Z4161 u127 127),Z670,Z670⟩,(R Z1656 u94 94),Z2674,Z3765⟩,⟨Z833,(R u37 Z1906 37),(R Z2885 u64 64),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,(R u37 (R u7 Z1971 7) 37),Z3095⟩,⟨⟨(R u71 Z322 71),Z4021,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1127 u94 94),Z2257,Z3437⟩,⟨⟨Z496,Z4109,Z496,Z496⟩,(R u92 Z1422 92),Z2483,Z3653⟩,⟨(R u71 Z746 71),Z1757,Z2698,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3966,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,Z2034,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z365 71),Z4039,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1183,Z2275,Z3501⟩,⟨⟨Z547,Z4126,Z547,Z547⟩,(R u92 Z1438 92),(R Z2593 u122 122),Z3708⟩,⟨Z775,Z1819,(R u126 Z2794 126),Z3882⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,Z980,(R (R Z2138 u44 44) u58 58),Z3324⟩,⟨⟨Z441,Z4071,Z441,Z441⟩,Z1206,Z2368,Z3570⟩,⟨⟨(R u92 Z592 92),(R Z4146 u127 127),(R u92 Z592 92),(R u92 Z592 92)⟩,(R u30 Z1514 30),Z2647,Z3753⟩,⟨Z805,Z1870,Z2829,Z3909⟩⟩,⟨⟨⟨Z263,Z4003,Z263,Z263⟩,(R u29 Z1032 29),(R (R Z2193 u44 44) u59 59),Z3385⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,(R u57 (R u29 Z1253 29) 57),Z2401,Z3614⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1677 1) 37),Z2678,Z3784⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1912 37),Z2906,(R Z3928 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z908,(R u101 (R u71 Z1997 71) 101),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z331 71),Z4025,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1139 7),Z2261,Z3445⟩,⟨⟨Z503,Z4114,Z503,Z503⟩,(R u92 Z1426 92),Z2487,Z3660⟩,⟨Z758,Z1762,(R u37 Z2712 37),Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3971,(R u65 Z69 65),(R u65 Z69 65)⟩,Z947,Z2056,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z369 71),Z4043,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1193,Z2329,Z3512⟩,⟨⟨(R Z567 u28 28),Z4132,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1442 92),Z2610,Z3716⟩,⟨Z779,(R Z1842 u44 44),(R u126 Z2799 126),Z3886⟩⟩,⟨⟨⟨Z157,Z3989,Z157,Z157⟩,(R Z991 u28 28),(R (R Z2143 u44 44) u58 58),Z3331⟩,⟨⟨Z451,Z4075,Z451,Z451⟩,Z1223,Z2373,Z3577⟩,⟨⟨(R u29 Z609 29),Z4150,(R u29 Z609 29),(R u29 Z609 29)⟩,(R (R Z1602 u93 93) u127 127),Z2655,Z3757⟩,⟨Z811,(R u37 Z1876 37),Z2859,Z3914⟩⟩,⟨⟨⟨Z291,Z4007,Z291,Z291⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2217 u105 105) u123 123),Z3392⟩,⟨⟨Z478,Z4094,Z478,Z478⟩,(R u30 Z1305 30),Z2435,Z3618⟩,⟨Z705,Z1712,Z2682,Z3792⟩,⟨Z875,(R u101 Z1932 101),Z2910,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3940,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z889 u50 50),(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z305 7),Z4012,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u30 Z1087 30),(R (R Z2222 u105 105) u123 123),Z3425⟩,⟨⟨Z484,(R Z4102 u127 127),Z484,Z484⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2456 u44 44) u64 64),Z3635⟩,⟨(R u7 Z723 7),(R Z1737 u50 50),Z2687,Z3820⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3957,(R u1 Z38 1),(R u1 Z38 1)⟩,Z914,Z2023,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u7 Z340 7),Z4030,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),Z2266,Z3471⟩,⟨⟨Z523,Z4119,Z523,Z523⟩,(R u92 Z1431 92),Z2580,Z3668⟩,⟨Z768,Z1788,Z2757,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,(R u57 Z2067 57),Z3317⟩,⟨⟨(R u1 Z398 1),(R Z4049 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1198,Z2342,Z3534⟩,⟨⟨Z576,Z4137,Z576,Z576⟩,(R u30 (R u29 Z1502 29) 30),Z2639,Z3733⟩,⟨Z795,Z1858,Z2810,Z3900⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,(R u92 Z998 92),(R (R Z2166 u105 105) u122 122),Z3339⟩,⟨⟨Z456,Z4082,Z456,Z456⟩,(R u57 Z1239 57),Z2383,Z3594⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R Z4157 u50 50) u127 127),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R u92 Z1650 92),Z2666,Z3762⟩,⟨(R u1 Z823 1),(R u101 Z1890 101),(R Z2880 u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,Z1957,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4017,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1114,Z2253,Z3433⟩,⟨⟨Z488,Z4106,Z488,Z488⟩,(R u92 Z1375 92),Z2471,Z3649⟩,⟨(R u71 Z740 71),Z1752,Z2691,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3962,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,Z2029,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4036,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),Z2270,Z3488⟩,⟨⟨Z538,Z4123,Z538,Z538⟩,(R u92 Z1435 92),(R (R Z2589 u113 113) u122 122),Z3690⟩,⟨Z772,Z1814,Z2791,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3981,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z974,Z2124,Z3321⟩,⟨⟨(R u65 Z424 65),Z4068,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1202,(R Z2354 u62 62),Z3564⟩,⟨⟨(R u92 Z588 92),Z4142,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u30 (R u29 Z1508 29) 30),(R (R Z2644 u113 113) u123 123),Z3746⟩,⟨Z799,Z1867,Z2817,Z3904⟩⟩,⟨⟨⟨Z188,Z3999,Z188,Z188⟩,Z1019,Z2170,Z3359⟩,⟨⟨Z467,Z4087,Z467,Z467⟩,(R u57 (R u29 Z1248 29) 57),Z2389,Z3601⟩,⟨⟨Z689,Z4162,Z689,Z689⟩,Z1659,Z2675,Z3767⟩,⟨(R u65 Z840 65),(R u37 Z1907 37),Z2902,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,Z905,(R u37 (R u7 Z1973 7) 37),(R u92 Z3096 92)⟩,⟨⟨(R u71 Z327 71),Z4022,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1128 u94 94),Z2258,Z3439⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,(R u92 Z1423 92),Z2484,Z3654⟩,⟨(R u71 Z748 71),Z1758,Z2699,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,Z2048,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z366 71),Z4040,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1187,(R u37 Z2278 37),Z3505⟩,⟨⟨Z548,Z4127,Z548,Z548⟩,(R u92 Z1439 92),Z2594,Z3710⟩,⟨Z776,Z1831,Z2795,Z3883⟩⟩,⟨⟨⟨Z153,Z3986,Z153,Z153⟩,Z982,(R (R Z2140 u44 44) u58 58),Z3325⟩,⟨⟨Z443,Z4072,Z443,Z443⟩,Z1210,(R u126 Z2369 126),Z3572⟩,⟨⟨Z594,(R Z4147 u50 50),Z594,Z594⟩,(R u30 Z1517 30),Z2652,Z3754⟩,⟨Z807,(R u37 Z1873 37),Z2839,Z3910⟩⟩,⟨⟨⟨Z266,Z4004,Z266,Z266⟩,(R u29 Z1041 29),(R (R Z2194 u44 44) u59 59),Z3386⟩,⟨⟨Z473,(R Z4091 u50 50),Z473,Z473⟩,(R u57 (R u29 Z1254 29) 57),Z2404,Z3615⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1678 1) 37),Z2679,Z3787⟩,⟨Z864,(R u37 Z1913 37),Z2907,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z909,(R u101 (R u71 Z1999 71) 101),(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨(R u71 Z332 71),Z4026,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1145 7),Z2262,Z3446⟩,⟨⟨Z509,Z4115,Z509,Z509⟩,(R u92 Z1427 92),(R u57 Z2499 57),Z3661⟩,⟨Z759,Z1763,(R u37 Z2716 37),Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3972,(R u65 Z70 65),(R u65 Z70 65)⟩,Z952,Z2059,Z3307⟩,⟨⟨(R u71 Z370 71),(R Z4044 u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1194,Z2330,Z3515⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4133,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u92 Z1445 92),(R Z2615 u59 59),Z3719⟩,⟨Z780,(R Z1843 u44 44),(R Z2802 u117 117),Z3895⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,(R Z992 u28 28),Z2154,Z3332⟩,⟨⟨Z452,Z4076,Z452,Z452⟩,Z1226,(R u126 Z2374 126),Z3578⟩,⟨⟨(R Z621 u5 5),(R Z4152 u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1603 u93 93) u127 127),Z2656,Z3758⟩,⟨(R u1 Z814 1),(R u37 Z1883 37),Z2862,Z3915⟩⟩,⟨⟨⟨Z293,Z4008,Z293,Z293⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z2218 u105 105),Z3395⟩,⟨⟨Z479,Z4095,Z479,Z479⟩,(R (R Z1312 u28 28) u58 58),Z2437,Z3619⟩,⟨(R u7 Z710 7),Z1723,Z2683,Z3794⟩,⟨Z876,(R u101 Z1933 101),Z2911,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3941,(R u1 Z15 1),(R u1 Z15 1)⟩,Z891,(R u101 Z1939 101),Z3052⟩,⟨⟨(R u7 Z306 7),Z4013,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u30 Z1094 30),Z2250,Z3427⟩,⟨⟨Z485,Z4103,Z485,Z485⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2458 u44 44) u64 64),Z3641⟩,⟨(R Z728 u31 31),Z1749,Z2688,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3959 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,Z2025,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4031,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),Z2267,Z3472⟩,⟨⟨Z526,(R Z4120 u50 50),Z526,Z526⟩,(R u92 Z1432 92),Z2583,Z3670⟩,⟨Z769,Z1791,Z2769,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3977,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z970,(R u57 Z2070 57),Z3318⟩,⟨⟨Z410,Z4065,Z410,Z410⟩,Z1199,Z2344,Z3545⟩,⟨⟨Z579,(R Z4139 u127 127),Z579,Z579⟩,(R u30 (R u29 Z1503 29) 30),(R (R Z2641 u113 113) u123 123),Z3742⟩,⟨Z796,Z1861,Z2811,Z3901⟩⟩,⟨⟨⟨Z182,Z3995,Z182,Z182⟩,(R u92 Z1010 92),(R (R Z2167 u105 105) u122 122),Z3341⟩,⟨⟨Z458,Z4084,Z458,Z458⟩,(R u57 (R u29 Z1242 29) 57),Z2385,Z3596⟩,⟨⟨Z652,Z4158,Z652,Z652⟩,(R u92 Z1651 92),Z2667,Z3763⟩,⟨(R u1 Z827 1),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R Z2881 u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,Z1958,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z320 71),Z4019,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1123 u94 94),Z2255,Z3434⟩,⟨⟨Z490,Z4107,Z490,Z490⟩,(R (R Z1393 u89 89) u123 123),Z2480,Z3651⟩,⟨(R u71 Z742 71),Z1753,Z2692,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3963,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,Z2030,(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨⟨Z360,Z4037,Z360,Z360⟩,Z1177,Z2272,Z3495⟩,⟨⟨Z540,Z4124,Z540,Z540⟩,(R u92 Z1436 92),(R (R Z2591 u113 113) u122 122),Z3696⟩,⟨Z773,Z1817,Z2792,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z976,Z2126,Z3322⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4069,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1203,Z2366,Z3568⟩,⟨⟨(R u92 Z589 92),Z4143,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u30 Z1511 30),(R Z2645 u123 123),Z3750⟩,⟨Z800,Z1868,Z2821,Z3905⟩⟩,⟨⟨⟨Z247,Z4000,Z247,Z247⟩,Z1023,Z2188,Z3382⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,(R u57 Z1250 57),Z2392,Z3602⟩,⟨⟨Z696,(R Z4164 u127 127),Z696,Z696⟩,(R u37 (R u1 Z1666 1) 37),Z2676,Z3769⟩,⟨(R u65 Z843 65),(R u37 Z1910 37),Z2903,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R u37 (R u7 Z1974 7) 37),(R u92 Z3097 92)⟩,⟨⟨(R u71 Z328 71),Z4023,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1129,Z2259,Z3441⟩,⟨⟨Z499,Z4111,Z499,Z499⟩,(R u92 Z1424 92),Z2485,Z3656⟩,⟨(R u71 Z749 71),Z1760,(R u37 Z2703 37),Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3968,(R u65 Z67 65),(R u65 Z67 65)⟩,Z940,Z2049,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z367 71),Z4041,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1189,(R u37 Z2291 37),Z3508⟩,⟨⟨Z551,(R Z4130 u127 127),Z551,Z551⟩,(R u92 Z1440 92),Z2606,Z3713⟩,⟨Z777,(R Z1839 u44 44),(R u126 Z2796 126),Z3884⟩⟩,⟨⟨⟨Z155,Z3987,Z155,Z155⟩,Z986,(R (R Z2141 u44 44) u58 58),Z3327⟩,⟨⟨Z444,(R Z4073 u50 50),Z444,Z444⟩,Z1219,(R u126 Z2371 126),Z3574⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,(R (R u30 Z1526 30) u62 62),Z2653,Z3755⟩,⟨Z809,(R u37 Z1874 37),(R (R Z2856 u117 117) u127 127),Z3912⟩⟩,⟨⟨⟨Z287,Z4005,Z287,Z287⟩,(R Z1046 u5 5),(R (R Z2195 u44 44) u59 59),Z3388⟩,⟨⟨Z476,(R Z4092 u50 50),Z476,Z476⟩,Z1288,Z2408,Z3616⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1692 65) 101),Z2680,Z3789⟩,⟨Z865,(R u37 Z1915 37),Z2908,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3954 u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,Z910,(R u101 (R u71 Z2000 71) 101),(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4027,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),Z2263,Z3449⟩,⟨⟨Z514,Z4116,Z514,Z514⟩,(R u92 Z1428 92),(R u57 Z2503 57),Z3663⟩,⟨Z762,Z1765,(R u37 Z2719 37),Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3973,(R u65 Z71 65),(R u65 Z71 65)⟩,Z958,Z2060,Z3308⟩,⟨⟨Z387,Z4045,Z387,Z387⟩,Z1195,Z2333,Z3519⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4134 u50 50),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u92 Z1446 92),(R Z2616 u59 59),Z3721⟩,⟨Z782,(R Z1844 u44 44),Z2806,Z3896⟩⟩,⟨⟨⟨Z159,Z3991,Z159,Z159⟩,(R Z994 u28 28),Z2158,Z3333⟩,⟨⟨Z453,(R Z4078 u127 127),Z453,Z453⟩,Z1228,(R u126 Z2375 126),Z3579⟩,⟨⟨Z626,(R Z4153 u50 50),Z626,Z626⟩,Z1606,Z2657,Z3759⟩,⟨(R u1 Z817 1),(R u37 Z1885 37),Z2866,Z3916⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4009,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,(R (R Z2219 u105 105) u123 123),Z3397⟩,⟨⟨Z480,Z4096,Z480,Z480⟩,(R u92 Z1328 92),Z2439,Z3620⟩,⟨(R u7 Z714 7),Z1727,Z2684,Z3803⟩,⟨Z878,(R u101 Z1934 101),(R u57 Z2926 57),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3942,(R u1 Z16 1),(R u1 Z16 1)⟩,Z894,(R u101 Z1940 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4014,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1095,Z2251,Z3430⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3644⟩,⟨(R u71 Z733 71),Z1750,Z2689,Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3960,(R u1 Z41 1),(R u1 Z41 1)⟩,Z919,Z2026,(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4033 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1169 71),Z2268,Z3479⟩,⟨⟨Z529,(R Z4121 u50 50),Z529,Z529⟩,(R u92 Z1433 92),Z2586,Z3674⟩,⟨Z770,Z1799,(R (R Z2778 u50 50) u62 62),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3979 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z971,(R u57 Z2074 57),Z3319⟩,⟨⟨(R u65 Z415 65),Z4066,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1200,Z2347,Z3550⟩,⟨⟨(R u92 Z582 92),Z4140,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u30 (R u29 Z1505 29) 30),(R (R Z2642 u113 113) u123 123),Z3743⟩,⟨Z797,Z1865,Z2813,Z3902⟩⟩,⟨⟨⟨Z186,Z3996,Z186,Z186⟩,(R u92 Z1011 92),(R (R Z2168 u105 105) u122 122),Z3351⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,(R u57 Z1244 57),Z2386,Z3598⟩,⟨⟨(R u30 Z668 30),Z4159,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1652,(R Z2668 u50 50),Z3764⟩,⟨(R u1 Z830 1),Z1905,(R Z2884 u64 64),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4020,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1126 u94 94),Z2256,Z3436⟩,⟨⟨Z493,(R Z4108 u50 50),Z493,Z493⟩,(R u92 Z1421 92),Z2482,Z3652⟩,⟨(R u71 Z745 71),Z1755,Z2693,Z3829⟩⟩,⟨⟨⟨Z61,Z3965,Z61,Z61⟩,Z926,Z2031,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z362 71),Z4038,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,Z2274,Z3500⟩,⟨⟨Z546,Z4125,Z546,Z546⟩,(R u92 Z1437 92),(R (R Z2592 u113 113) u122 122),Z3707⟩,⟨Z774,Z1818,(R u126 Z2793 126),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3984,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z977,Z2135,Z3323⟩,⟨⟨Z440,Z4070,Z440,Z440⟩,Z1205,(R u126 Z2367 126),Z3569⟩,⟨⟨(R u92 Z591 92),Z4144,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u30 Z1512 30),(R (R Z2646 u113 113) u123 123),Z3752⟩,⟨Z803,Z1869,Z2824,Z3906⟩⟩,⟨⟨⟨Z259,Z4002,Z259,Z259⟩,(R u29 Z1028 29),(R (R Z2191 u44 44) u59 59),Z3384⟩,⟨⟨Z470,Z4089,Z470,Z470⟩,(R u57 Z1251 57),Z2394,Z3613⟩,⟨⟨(R Z699 u94 94),(R Z4166 u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u37 (R u1 Z1672 1) 37),Z2677,Z3771⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),Z2905,(R Z3927 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z907,(R u101 (R u71 Z1988 71) 101),(R u92 Z3098 92)⟩,⟨⟨(R u71 Z330 71),Z4024,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),Z2260,Z3443⟩,⟨⟨Z500,(R Z4113 u127 127),Z500,Z500⟩,(R u92 Z1425 92),Z2486,Z3658⟩,⟨Z754,Z1761,(R u37 Z2710 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3970,(R u65 Z68 65),(R u65 Z68 65)⟩,Z943,Z2054,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z368 71),Z4042,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1191,(R Z2299 u61 61),Z3510⟩,⟨⟨Z557,(R Z4131 u127 127),Z557,Z557⟩,(R u92 Z1441 92),Z2607,Z3715⟩,⟨Z778,(R Z1840 u44 44),(R u126 Z2797 126),Z3885⟩⟩,⟨⟨⟨Z156,Z3988,Z156,Z156⟩,Z989,(R Z2142 u58 58),Z3328⟩,⟨⟨Z450,Z4074,Z450,Z450⟩,Z1221,(R u126 Z2372 126),Z3575⟩,⟨⟨(R u29 Z605 29),Z4149,(R u29 Z605 29),(R u29 Z605 29)⟩,(R (R Z1601 u93 93) u127 127),Z2654,Z3756⟩,⟨Z810,(R u37 Z1875 37),(R (R Z2858 u117 117) u127 127),Z3913⟩⟩,⟨⟨⟨Z290,Z4006,Z290,Z290⟩,Z1050,Z2201,Z3390⟩,⟨⟨Z477,Z4093,Z477,Z477⟩,(R u30 Z1293 30),(R (R Z2432 u109 109) u127 127),Z3617⟩,⟨(R Z704 u94 94),(R u101 (R u65 Z1698 65) 101),Z2681,Z3791⟩,⟨Z866,Z1931,Z2909,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z911,Z2011,(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨Z334,(R Z4028 u50 50),Z334,Z334⟩,(R u71 Z1158 71),Z2264,Z3467⟩,⟨⟨Z515,Z4117,Z515,Z515⟩,(R u92 Z1429 92),(R u57 Z2506 57),Z3665⟩,⟨Z764,Z1773,(R Z2722 u61 61),Z3861⟩⟩,⟨⟨⟨Z88,(R Z3974 u50 50),Z88,Z88⟩,Z961,Z2061,Z3309⟩,⟨⟨(R u1 Z389 1),Z4046,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1196,Z2336,Z3521⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4135,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2618 u59 59),Z3722⟩,⟨Z787,Z1847,Z2807,Z3898⟩⟩,⟨⟨⟨Z160,Z3992,Z160,Z160⟩,(R Z995 u28 28),Z2161,Z3335⟩,⟨⟨Z454,Z4080,Z454,Z454⟩,Z1229,(R Z2377 u109 109),Z3589⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z4154 u50 50),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2664,Z3760⟩,⟨(R u1 Z819 1),(R u37 (R Z1888 u5 5) 37),Z2869,Z3917⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4010,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u30 Z1078 30),(R (R Z2220 u105 105) u123 123),Z3401⟩,⟨⟨Z482,Z4097,Z482,Z482⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2444,Z3632⟩,⟨(R u7 Z716 7),Z1730,Z2685,Z3811⟩,⟨Z885,(R u101 Z1936 101),(R u57 Z2927 57),(R Z3938 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
