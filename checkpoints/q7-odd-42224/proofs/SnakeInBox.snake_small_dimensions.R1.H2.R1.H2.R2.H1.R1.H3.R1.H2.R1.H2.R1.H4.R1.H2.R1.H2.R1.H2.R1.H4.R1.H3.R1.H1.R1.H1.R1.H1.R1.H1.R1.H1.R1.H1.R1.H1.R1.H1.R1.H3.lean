import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 131953878499386) (lf 141841429446662) (lf 141841429446662)) (lf 62126769446953) (lf 1135030266232520916) (lf 3211543)) (node (node (lf 10403111059) (lf 17046683727) (lf 10403111059) (lf 10403111059)) (lf 106115557187757) (lf 61029808365607) (lf 3424585)) (node (lf 123708011454617) (lf 125908377247941) (lf 132507057873069) (lf 3424627)) (node (lf 8560118009301034123428) (lf 1827023) (lf 2039991) (lf 15436284006))) (node (node (node (lf 73735) (lf 138551351017536) (lf 73735) (lf 73735)) (lf 106114751766673) (lf 123710025195679) (lf 3326247)) (node (node (lf 87971199107208) (lf 139652339056726) (lf 87971199107208) (lf 87971199107208)) (lf 69823216705591) (lf 136904835915977) (lf 3408215)) (node (lf 55528088969251) (lf 12101460473106039095364) (lf 9298226494919463764140) (lf 3473791)) (node (lf 129205167055019) (lf 8265082710607389065360) (lf 8255266875) (lf 123156577386536))) (node (node (node (lf 92919001391241) (lf 2031683) (lf 92919001391241) (lf 92919001391241)) (lf 1396149973036711974) (lf 12986944728738332016672) (lf 3375413)) (node (node (lf 1279072873855795212) (lf 16644964464) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 140200551866551) (lf 9150666052579047833768) (lf 3514795)) (node (lf 1026915284114751620) (lf 12175328519692063703106) (lf 140203907735727) (lf 1736711)) (node (lf 3288719399) (lf 52232641372183) (lf 1720444884832075838) (lf 125355869110316))) (node (node (node (lf 927837191354318982) (lf 1736783) (lf 927837191354318982) (lf 927837191354318982)) (lf 136902151184537) (lf 6913024035) (lf 3277119)) (node (lf 14966579355) (lf 869299194036617376) (lf 59930565189677) (lf 3178861)) (node (lf 8486285992611741450374) (lf 100344827939109294114897932) (lf 1085498367919587536) (lf 17046683655)) (node (lf 16040583343) (lf 14832853147) (lf 3350935) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (lf 91882494649641645491191848) (lf 53332690034775) (lf 3244315)) (node (node (lf 1252030385236402182) (lf 15302557796) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 105565801365676) (lf 1612345298024710182) (lf 3162443)) (node (lf 2617548835) (lf 8412670172895966150788) (lf 139104396091621) (lf 3219847)) (node (lf 8560118009301034107016) (lf 62127843418185) (lf 1892567) (lf 17046896766))) (node (node (node (lf 1122439) (lf 1736771) (lf 1122439) (lf 1122439)) (lf 132504104607913) (lf 8265145767599913156766) (lf 3457321)) (node (node (lf 101165808427144) (lf 16644833376) (lf 101165808427144) (lf 101165808427144)) (lf 69823216672799) (lf 132506789388489) (lf 3539287)) (node (lf 55528357437477) (lf 12101460473106039078920) (lf 69826572574823) (lf 1245319)) (node (lf 11068262641749675245580) (lf 1522266157846519874) (lf 208915598884956) (lf 16644374568))) (node (node (node (lf 6198790635083801870468) (lf 17046683715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11437260579116744491030) (lf 123710025113761) (lf 3506485)) (node (node (lf 6375612447) (lf 17047683198) (lf 6375612447) (lf 6375612447)) (lf 9371806279240076607646) (lf 7315742763) (lf 3424613)) (node (lf 30239724216359) (lf 1794255) (lf 9372022478413690945710) (lf 15033171975)) (node (lf 7449468971) (lf 12617996333166656798742) (lf 140203773386943) (lf 138550008840236))) (node (node (node (lf 5435957257) (lf 15033172047) (lf 5435957257) (lf 5435957257)) (lf 1116994424628641944) (lf 1603340847750594596) (lf 3440961)) (node (lf 4362346527) (lf 680003) (lf 62129722662957) (lf 3244399)) (node (lf 26940786663461) (lf 14832738501) (lf 1085498367650955440) (lf 12215058486)) (node (lf 35737416622125) (lf 8389369947) (lf 3547567) (lf 139650191573046)))) (node (node (node (node (lf 1597587) (lf 13893107776) (lf 1597587) (lf 1597587)) (lf 106114751783085) (lf 53332690001951) (lf 3490077)) (node (node (lf 118207768879251) (lf 16913170556) (lf 118207768879251) (lf 118207768879251)) (lf 69823350956091) (lf 1071984270166769830) (lf 3293515)) (node (lf 87650737709102135901454371) (lf 7896134315035445444742) (lf 139104396091565) (lf 3441021)) (node (lf 58827831877675) (lf 53331750363153) (lf 16712007864) (lf 105564391079976))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 450611) (lf 53332690051153) (lf 3391789)) (node (node (lf 1270064576834289691) (lf 131956697071716) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 106115691405471) (lf 128108474212521) (lf 3244383)) (node (lf 95119098552483) (lf 128107132035209) (lf 69826438291503) (lf 12214255623)) (node (lf 130304812884139) (lf 14765695172) (lf 16980476124) (lf 102266124582956))) (node (node (node (lf 5167751181) (lf 14228717640) (lf 5167751181) (lf 5167751181)) (lf 855785096552431766) (lf 123709958095008) (lf 3424567)) (node (lf 6375858207) (lf 1441187619047604256) (lf 15906726059) (lf 3359079)) (node (lf 56628540203047) (lf 1925339) (lf 62129856716849) (lf 15435874311)) (node (lf 91277957943850287122169894) (lf 189121973370952) (lf 3195139) (lf 12214362166))) (node (node (node (lf 9731940489) (lf 15435874383) (lf 9731940489) (lf 9731940489)) (lf 11585104751532957909018) (lf 130307766132933) (lf 3547567)) (node (lf 6509830161) (lf 1613893) (lf 68726792429645) (lf 3375473)) (node (lf 1333091880732491784) (lf 14832738445) (lf 1007667) (lf 1597592)) (node (lf 62126769446959) (lf 8389369933) (lf 3326221) (lf 109963645616186)))) (node (node (node (node (lf 13221568645) (lf 125357211287616) (lf 13221568645) (lf 13221568645)) (lf 132504104607919) (lf 69825364418591) (lf 3522851)) (node (node (lf 7896026205551422750854) (lf 126458199326806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823350956079) (lf 128108608659625) (lf 3342673)) (node (lf 93469629776035) (lf 40136939708425) (lf 130307497500845) (lf 3359103)) (node (lf 129204361732267) (lf 132506252353741) (lf 8389615675) (lf 11274936360))) (node (node (node (lf 1188989886728839174) (lf 15435874371) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 3691405347) (lf 12986944728738600517712) (lf 3522863)) (node (node (lf 270363) (lf 131956831289446) (lf 270363) (lf 270363)) (lf 140200686117047) (lf 136904835670185) (lf 3408225)) (node (lf 125905692598437) (lf 1044949476249747592) (lf 132507192090855) (lf 12886007872)) (node (lf 8707655931444491223180) (lf 48934106488855) (lf 139104060407996) (lf 13892943916))) (node (node (node (lf 9961593105864873607174) (lf 131954818023496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101717107875993) (lf 6913040483) (lf 3359035)) (node (lf 12819112095) (lf 7121298999747529801888) (lf 62129722712165) (lf 3506535)) (node (lf 127004935774371) (lf 7315529805) (lf 1657386792661942320) (lf 2031623)) (node (lf 11745452199) (lf 6376087635) (lf 3260675) (lf 14228570166))) (node (node (node (lf 11879587985) (lf 2031695) (lf 11879587985) (lf 11879587985)) (lf 104466222637226) (lf 127558718357668) (lf 3211591)) (node (lf 123705863954585) (lf 117111747322053) (lf 110016382146554406048989228) (lf 3482023)) (node (lf 101716705222821) (lf 778319) (lf 1666398938913718322) (lf 1736856)) (node (lf 35737416605713) (lf 123709890928845) (lf 3260687) (lf 117660227125306))))) (node (node (node (node (node (lf 1106053) (lf 16644522042) (lf 1106053) (lf 1106053)) (lf 62125695639569) (lf 1135030266232520908) (lf 3227927)) (node (node (lf 10335994003) (lf 17047347326) (lf 10335994003) (lf 10335994003)) (lf 139101174472891) (lf 61029808136231) (lf 3457353)) (node (lf 123708011454609) (lf 125908377182341) (lf 139104127639781) (lf 3252619)) (node (lf 8560081976655523119240) (lf 1958095) (lf 2089191) (lf 16107372656))) (node (node (node (lf 188423) (lf 139650862661696) (lf 188423) (lf 188423)) (lf 132504104607917) (lf 140202833862871) (lf 3375401)) (node (node (lf 101165808427158) (lf 125359358771296) (lf 101165808427158) (lf 101165808427158)) (lf 69823216705583) (lf 136904835915945) (lf 3424599)) (node (lf 3020202019) (lf 12101424440460528091144) (lf 1957999) (lf 3506559)) (node (lf 129205167022243) (lf 8855378520966094717072) (lf 2072701) (lf 125355600674856))) (node (node (node (lf 110511187435657) (lf 2031811) (lf 110511187435657) (lf 110511187435657)) (lf 1396149973036711958) (lf 12986944727638820388896) (lf 3391797)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 140200551866543) (lf 1925227) (lf 3539297)) (node (lf 1368103) (lf 1695949) (lf 140203773485231) (lf 1736839)) (node (lf 4228259887) (lf 12617996333166656897094) (lf 1720444884831944766) (lf 126455380754476))) (node (node (node (lf 1187857) (lf 1736911) (lf 1187857) (lf 1187857)) (lf 136901614182553) (lf 1876069) (lf 3350935)) (node (lf 14966579351) (lf 869298094524989600) (lf 68726792478765) (lf 3244397)) (node (lf 8486322021408760414342) (lf 14027432133) (lf 1085498367919587504) (lf 17046757502)) (node (lf 8781505959783715651750) (lf 1810525) (lf 3449251) (lf 131953610063926)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 91882494582086001678942224) (lf 69825498701915) (lf 3277083)) (node (node (lf 1252047977422446598) (lf 15436775526) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 138551150198956) (lf 1612349146650951718) (lf 3195211)) (node (lf 2885984291) (lf 1630279) (lf 132507057823949) (lf 3375485)) (node (lf 1400875) (lf 62128917192781) (lf 1892535) (lf 94569274638376))) (node (node (node (lf 1237127) (lf 1736899) (lf 1237127) (lf 1237127)) (lf 132503030800529) (lf 9371954918371161129118) (lf 3522857)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 96114251527134608856825886) (lf 132506789388457) (lf 3211609)) (node (lf 6778331173) (lf 114912455614661) (lf 62129856897071) (lf 11274616839)) (node (lf 11068532857727317475340) (lf 14765695172) (lf 1711436586065690716) (lf 138549740404776))) (node (node (node (lf 7379454313395251101828) (lf 17047249022) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 105015777091735) (lf 123709890896033) (lf 3522869)) (node (node (lf 4228112411) (lf 139654889193596) (lf 4228112411) (lf 4228112411)) (lf 1581121) (lf 7449960491) (lf 3457381)) (node (lf 56628003282983) (lf 1925327) (lf 1974385) (lf 15033491552)) (node (lf 4228243495) (lf 12617996332616565440534) (lf 140203706269886) (lf 139649520484396))) (node (node (node (lf 3288604689) (lf 15034081376) (lf 3288604689) (lf 3288604689)) (lf 1531963) (lf 1603336999258325028) (lf 3473729)) (node (lf 6509830175) (lf 811075) (lf 68727060930637) (lf 3285391)) (node (lf 1333091880732508196) (lf 15906480325) (lf 1085497268139327664) (lf 12483493946)) (node (lf 62125695688749) (lf 68725987057741) (lf 3178761) (lf 105565599039546)))) (node (node (node (node (lf 1597603) (lf 14228652096) (lf 1597603) (lf 1597603)) (lf 132503030849709) (lf 69825498701855) (lf 3522845)) (node (node (lf 100615985504407) (lf 17047388286) (lf 100615985504407) (lf 100615985504407)) (lf 35738356211759) (lf 132506789404901) (lf 3342667)) (node (lf 11208532131) (lf 8486430125394151096454) (lf 132507057627309) (lf 3473789)) (node (lf 10994736874783114616866) (lf 62127843385361) (lf 8523849851) (lf 11274838056))) (node (node (node (lf 40134926016521) (lf 15033983072) (lf 40134926016521) (lf 40134926016521)) (lf 483379) (lf 53332690051105) (lf 3440941)) (node (node (lf 102815008776339) (lf 16644866148) (lf 102815008776339) (lf 102815008776339)) (lf 140200686117051) (lf 136905372803273) (lf 3277151)) (node (lf 125905424130211) (lf 1044949476249747652) (lf 110620845065368920025317422) (lf 12482723847)) (node (lf 103915728511141) (lf 14765695172) (lf 16980476092) (lf 105564659515436))) (node (node (node (lf 1207006484530069517) (lf 117661166649416) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 106115288719529) (lf 1013431976714698912) (lf 3473719)) (node (lf 86441664369572614550798358) (lf 1441187619047604256) (lf 16040943787) (lf 3408231)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 62129722499121) (lf 15436144742)) (node (lf 11879702695) (lf 1794139) (lf 3219847) (lf 109963377180726))) (node (node (node (lf 10805715081) (lf 15436734566) (lf 10805715081) (lf 10805715081)) (lf 11585104751532957843482) (lf 128108474179749) (lf 3178821)) (node (lf 6510092321) (lf 55530505183301) (lf 68726792429613) (lf 3408241)) (node (lf 92919941079177) (lf 1695823) (lf 811091) (lf 13423018056)) (node (lf 35737416605737) (lf 123709890978005) (lf 3162383) (lf 12482895930)))) (node (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (lf 106114751766697) (lf 105784551419033653416149022) (lf 3178789)) (node (node (lf 88520954929289) (lf 131955757547606) (lf 88520954929289) (lf 88520954929289)) (lf 69823350956063) (lf 136905372803303) (lf 3195219)) (node (lf 1351717) (lf 44535120453641) (lf 139104127393965) (lf 3383707)) (node (lf 102815948431523) (lf 132506252353737) (lf 8523833451) (lf 13892911144))) (node (node (node (lf 84122371432581) (lf 15436636262) (lf 84122371432581) (lf 84122371432581)) (lf 3959840803) (lf 106389051217826615441096736) (lf 3178801)) (node (node (lf 221197) (lf 16644882534) (lf 221197) (lf 221197)) (lf 140200686117039) (lf 9150666052579048063176) (lf 3440993)) (node (lf 125905424130181) (lf 1044949476249731208) (lf 140203907735787) (lf 1597575)) (node (lf 8707709976289488486540) (lf 52232641470535) (lf 2089087) (lf 14228488236))) (node (node (node (lf 1302673) (lf 16644636744) (lf 1302673) (lf 1302673)) (lf 136901614297241) (lf 7181475939) (lf 3391803)) (node (lf 14966595743) (lf 869299194305118384) (lf 68727060930667) (lf 3539303)) (node (lf 100617059377319) (lf 7315497029) (lf 1657386792527724592) (lf 2031751)) (node (lf 12819226795) (lf 6376087579) (lf 3285391) (lf 117659958689846))) (node (node (node (lf 14027071633) (lf 2031823) (lf 14027071633) (lf 14027071633)) (lf 104466222637210) (lf 129757741613220) (lf 3227975)) (node (lf 123708011454623) (lf 125907840344261) (lf 110016824868412175078228012) (lf 3506545)) (node (lf 97318121808009) (lf 909391) (lf 2089209) (lf 14362542166)) (node (lf 62126769446957) (lf 139103322218709) (lf 3293455) (lf 123157785346106))))) (node (node (node (node (node (lf 1204357) (lf 138550948364346) (lf 1204357) (lf 1204357)) (lf 62126769446929) (lf 1135030266232471756) (lf 3277079)) (node (node (lf 1237015) (lf 14363033686) (lf 1237015) (lf 1237015)) (lf 139100906021037) (lf 1612349146651181126) (lf 3490121)) (node (lf 1008911880453079184) (lf 7822338331541218279556) (lf 130307900350637) (lf 3449251)) (node (lf 8560118005452542083208) (lf 1712209) (lf 2089175) (lf 2031768))) (node (node (node (lf 319495) (lf 13422362691) (lf 319495) (lf 319495)) (lf 132503030833297) (lf 123710025162911) (lf 3408169)) (node (node (lf 101165338640520) (lf 126458870415456) (lf 101165338640520) (lf 101165338640520)) (lf 69823216705567) (lf 128108608430249) (lf 3473751)) (node (lf 6778298403) (lf 12101460469257547055112) (lf 62129856929895) (lf 3539327)) (node (lf 837765199746654370) (lf 8855446076609906966672) (lf 1711436586065690716) (lf 126455112319016))) (node (node (node (lf 110512261177481) (lf 16912449603) (lf 110512261177481) (lf 110512261177481)) (lf 1396146124410372118) (lf 123710025212113) (lf 3424565)) (node (node (lf 2214846487) (lf 139654083887216) (lf 2214846487) (lf 2214846487)) (lf 140200551866527) (lf 7449976939) (lf 3375461)) (node (lf 30239321546787) (lf 1794253) (lf 8855513644349823500462) (lf 14362001415)) (node (lf 7449485359) (lf 12617996333166656897046) (lf 1720444884026638398) (lf 131952938975276))) (node (node (node (lf 3288473613) (lf 14362001487) (lf 3288473613) (lf 3288473613)) (lf 864792845495894168) (lf 59930162520133) (lf 3375425)) (node (lf 14966841503) (lf 565315) (lf 68727060930661) (lf 3309933)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 8892402629997261095088) (lf 11275534376)) (node (lf 1450033) (lf 68725987057755) (lf 3482023) (lf 16644489270)))) (node (node (node (node (lf 1335431) (lf 109964048269376) (lf 1335431) (lf 1335431)) (lf 91882494649641645491191824) (lf 53332690034719) (lf 3391773)) (node (node (lf 87421443301523) (lf 16107864176) (lf 87421443301523) (lf 87421443301523)) (lf 1564735) (lf 13208364209366475784230) (lf 3244363)) (node (lf 6644080675) (lf 56630687899719) (lf 132507057823917) (lf 3391869)) (node (lf 32438747504683) (lf 53331750395921) (lf 1761463) (lf 100066832859176))) (node (node (node (lf 1368199) (lf 14362001475) (lf 1368199) (lf 1368199)) (lf 132504104607889) (lf 9371950412022486253726) (lf 3244331)) (node (node (lf 3959676955) (lf 139653010145376) (lf 3959676955) (lf 3959676955)) (lf 106115691405495) (lf 136904835899593) (lf 3342681)) (node (lf 6778363941) (lf 128107132035269) (lf 69826572574767) (lf 11275395112)) (node (lf 11068532859376786243596) (lf 1802453) (lf 208915598770268) (lf 139649252048936))) (node (node (node (lf 3020038157) (lf 13422420040) (lf 3020038157) (lf 3020038157)) (lf 105015642742935) (lf 123709958095056) (lf 3359031)) (node (lf 4228112407) (lf 175926223028272) (lf 109412288176133265261609002) (lf 3506533)) (node (lf 56628540153895) (lf 1794243) (lf 62129856946257) (lf 15301640199)) (node (lf 7449468967) (lf 122060220711062) (lf 3162371) (lf 102266795671606))) (node (node (node (lf 5436219409) (lf 15301640271) (lf 5436219409) (lf 5436219409)) (lf 11584834533905444192282) (lf 13134568224772871192612) (lf 3506497)) (node (lf 53330676293663) (lf 1614019) (lf 68727060930605) (lf 3309935)) (node (lf 1333088032240467976) (lf 13758931085) (lf 1007715) (lf 12886147136)) (node (lf 35737416622121) (lf 6510321741) (lf 3211529) (lf 12482797626)))) (node (node (node (node (lf 873787397950718084) (lf 117660629778496) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751783081) (lf 69825364451415) (lf 3522847)) (node (node (lf 118208171548823) (lf 123159664394326) (lf 118208171548823) (lf 118208171548823)) (lf 35738356211743) (lf 136904835916005) (lf 3440973)) (node (lf 11476967587) (lf 8486466157489704943750) (lf 139104127590605) (lf 3506557)) (node (lf 10994736881380318601250) (lf 62128917192721) (lf 8389615723) (lf 13087604776))) (node (node (node (lf 1188972292932182022) (lf 15301640259) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 417827) (lf 53332690018385) (lf 3457325)) (node (node (lf 120409073868947) (lf 138553766936676) (lf 120409073868947) (lf 120409073868947)) (lf 106115691372719) (lf 136905372803241) (lf 3318163)) (node (lf 125905692565667) (lf 936859236700815496) (lf 110621361578709332567638062) (lf 12483354682)) (node (lf 130304812884133) (lf 1761367) (lf 16980345020) (lf 11543273516))) (node (node (node (lf 112159850864772) (lf 123158724870216) (lf 112159850864772) (lf 112159850864772)) (lf 106115288719513) (lf 123709957996704) (lf 3506487)) (node (lf 10805829787) (lf 175926222913568) (lf 130857723322538) (lf 3424615)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 1657386792662171728) (lf 16107044871)) (node (lf 12819243183) (lf 6376104027) (lf 3227907) (lf 12214460470))) (node (node (node (lf 11879456905) (lf 16107044943) (lf 11879456905) (lf 11879456905)) (lf 11585104749883086422042) (lf 129757943210180) (lf 3227973)) (node (lf 53330676293649) (lf 1459208065542299714) (lf 59930162339885) (lf 3441009)) (node (lf 97318121824393) (lf 663631) (lf 811059) (lf 1245263)) (node (lf 26941055115281) (lf 139103322218715) (lf 3211535) (lf 13893058618)))) (node (node (node (node (lf 13221601413) (lf 131954281152576) (lf 13221601413) (lf 13221601413)) (lf 97318390276241) (lf 105785658223678075989245982) (lf 3211559)) (node (node (lf 101715631349897) (lf 16644751446) (lf 101715631349897) (lf 101715631349897)) (lf 34638576148527) (lf 132506789404873) (lf 3277139)) (node (lf 24741763391523) (lf 44535120437257) (lf 9298240007368016167116) (lf 3408255)) (node (lf 129204227498147) (lf 132505178546321) (lf 8523833435) (lf 14228455464))) (node (node (node (lf 92919001325701) (lf 16107044931) (lf 92919001325701) (lf 92919001325701)) (lf 20669939748) (lf 12986944728738600517664) (lf 3211569)) (node (node (lf 761883) (lf 138553901154406) (lf 761883) (lf 761883)) (lf 140200686117023) (lf 8855486620552901755048) (lf 3473761)) (node (lf 125905692565637) (lf 745549) (lf 140203907735783) (lf 1695751)) (node (lf 8707709974640019669132) (lf 52232641470487) (lf 69827243663423) (lf 117659287601196))) (node (node (node (lf 1433745) (lf 138551887888456) (lf 1433745) (lf 1433745)) (lf 106115288604825) (lf 6778806307) (lf 3440955)) (node (lf 10671579287) (lf 869299194305118368) (lf 62129722712109) (lf 3441003)) (node (lf 127005338443943) (lf 7315628109) (lf 132507192107217) (lf 16912449543)) (node (lf 16040452267) (lf 104576584825608357357961242) (lf 3293443) (lf 123157516910646))) (node (node (node (lf 14027202705) (lf 16912449615) (lf 14027202705) (lf 14027202705)) (lf 103366643761306) (lf 1062977070777794724) (lf 3342663)) (node (lf 106113677861009) (lf 125908377215173) (lf 132507057873125) (lf 3539313)) (node (lf 128104984289417) (lf 1712335) (lf 2040039) (lf 15033630816)) (node (lf 62125695672337) (lf 139103322218701) (lf 3326223) (lf 125356808634426))))) (node (node (node (node (node (lf 1335429) (lf 139650460008506) (lf 1335429) (lf 1335429)) (lf 91880723694654925561987088) (lf 1826911) (lf 3195163)) (node (node (lf 47832447049751) (lf 15034122336) (lf 47832447049751) (lf 47832447049751)) (lf 139101174472877) (lf 1612349146651181094) (lf 3539273)) (node (lf 1335331) (lf 8412634141899923931268) (lf 139104127639725) (lf 3187075)) (node (lf 8560118009301034123400) (lf 53331750395977) (lf 2089143) (lf 16912679036))) (node (node (node (lf 581639) (lf 1695811) (lf 581639) (lf 581639)) (lf 106114751733905) (lf 140202833862815) (lf 3424553)) (node (node (lf 828750302635278472) (lf 131956428636256) (lf 828750302635278472) (lf 828750302635278472)) (lf 69823216672815) (lf 136905372803301) (lf 3490135)) (node (lf 3020234789) (lf 12101460473106039095304) (lf 69826572574827) (lf 1245191)) (node (lf 1417261) (lf 6107619411) (lf 208915598884972) (lf 131952670539816))) (node (node (node (lf 110512261243017) (lf 16913031292) (lf 110512261243017) (lf 110512261243017)) (lf 1396149973036613654) (lf 123710025212065) (lf 3473717)) (node (node (lf 4228128799) (lf 16913465468) (lf 4228128799) (lf 4228128799)) (lf 7084410014100092207262) (lf 8255283307) (lf 3391845)) (node (lf 56627600613411) (lf 1925325) (lf 9372026984762097385646) (lf 14362402902)) (node (lf 4228243499) (lf 12617969311018801217558) (lf 14093884496544365527102) (lf 16644407340))) (node (node (node (lf 3288473609) (lf 14362992726) (lf 3288473609) (lf 3288473609)) (lf 1116998273120780456) (lf 1603340847750594628) (lf 3408193)) (node (lf 1318945) (lf 581699) (lf 62129722662989) (lf 3211631)) (node (lf 1384489) (lf 15906513101) (lf 1085498367919390896) (lf 11543969836)) (node (lf 26941189365801) (lf 6510321755) (lf 3514795) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 12885549120) (lf 1335443) (lf 1335443)) (lf 97318524526761) (lf 69825498701911) (lf 3473693)) (node (node (lf 100615582834835) (lf 2031828) (lf 100615582834835) (lf 100615582834835)) (lf 35738356244535) (lf 16040927463) (lf 3260747)) (node (lf 2886000675) (lf 98530627489893313900199942) (lf 139104396091597) (lf 3416479)) (node (lf 32438613270563) (lf 62128917192777) (lf 16712016057) (lf 102265856147496))) (node (node (node (lf 1630343) (lf 14362894422) (lf 1630343) (lf 1630343)) (lf 7084346957107568115856) (lf 1843297) (lf 3309867)) (node (node (lf 6107389979) (lf 126459138850916) (lf 6107389979) (lf 6107389979)) (lf 106115691405487) (lf 136904835899561) (lf 3359067)) (node (lf 10773348923201055662114) (lf 128106595131529) (lf 69826438324327) (lf 11543085063)) (node (lf 103915728511147) (lf 1745092) (lf 139104127525053) (lf 100067101294636))) (node (node (node (lf 5167521805) (lf 13893173320) (lf 5167521805) (lf 5167521805)) (lf 12282290327) (lf 1013431976714698912) (lf 3408183)) (node (lf 6375596055) (lf 175926223028256) (lf 16040960235) (lf 3539301)) (node (lf 56628540137507) (lf 1925315) (lf 62129856946225) (lf 15301927012)) (node (lf 7449600047) (lf 53332287348809) (lf 3187075) (lf 105565330604086))) (node (node (node (lf 82209907429036952849055752) (lf 15302516836) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11585104751532957909034) (lf 1603340847750348836) (lf 3522881)) (node (lf 4362346513) (lf 1630403) (lf 62129722466349) (lf 3342703)) (node (lf 1333091880732508168) (lf 15906611405) (lf 1007699) (lf 1245251)) (node (lf 62125695688745) (lf 8389402717) (lf 3227913) (lf 13087752250)))) (node (node (node (node (lf 11074084997) (lf 123158187999296) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 52232909938719) (lf 3359011)) (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 69823350956087) (lf 128108608659657) (lf 3457357)) (node (lf 11476983971) (lf 1646665) (lf 139104127590573) (lf 3539325)) (node (lf 102816082665643) (lf 101553310987325458780586000) (lf 8389615707) (lf 109962437656616))) (node (node (node (lf 1188989885118226438) (lf 15302418532) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 3959873587) (lf 53332689952801) (lf 3522861)) (node (node (lf 119857371898002) (lf 139653278580836) (lf 119857371898002) (lf 119857371898002)) (lf 106115691372703) (lf 132506789159081) (lf 3375457)) (node (lf 95119098552453) (lf 1044945627757707400) (lf 110621361574202983892762670) (lf 12885426183)) (node (lf 8707709976289488486564) (lf 52232775720983) (lf 139104060407996) (lf 109962706092076))) (node (node (node (lf 112161729912964) (lf 126457259802696) (lf 112161729912964) (lf 112161729912964)) (lf 136902151184567) (lf 123709823778976) (lf 3522871)) (node (lf 10805829783) (lf 106115691421873) (lf 1941613) (lf 3457383)) (node (lf 100616656707747) (lf 6241787981) (lf 1657386792662171696) (lf 16107233392)) (node (lf 16040468655) (lf 6241869851) (lf 3252619) (lf 13893025846))) (node (node (node (lf 14026940553) (lf 16107823216) (lf 14026940553) (lf 14026940553)) (lf 105016045559979) (lf 129757943210148) (lf 3342661)) (node (lf 106113677910169) (lf 1459221259950268482) (lf 68726792233005) (lf 3457393)) (node (lf 101716168335497) (lf 647239) (lf 679987) (lf 1695896)) (node (lf 62125695672361) (lf 139103053766869) (lf 3244303) (lf 14228602938)))) (node (node (node (node (lf 13221798021) (lf 16644571200) (lf 13221798021) (lf 13221798021)) (lf 132503030833321) (lf 140202833862875) (lf 3227943)) (node (node (lf 828750302635278472) (lf 138552827412566) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638576148511) (lf 132506789404841) (lf 3359063)) (node (lf 2751766563) (lf 48933166948361) (lf 9298240007368015970476) (lf 3441023)) (node (lf 129205167038635) (lf 132506252353681) (lf 8523833403) (lf 117659019165736))) (node (node (node (lf 110511187370117) (lf 16107724912) (lf 110511187370117) (lf 110511187370117)) (lf 1499191) (lf 12986944728738600452128) (lf 3309873)) (node (node (lf 761889) (lf 139653412798566) (lf 761889) (lf 761889)) (lf 105015911309487) (lf 9150634525732254580904) (lf 3490145)) (node (lf 774711505958748292) (lf 876635) (lf 132507192058031) (lf 1695879)) (node (lf 8707709976289488437388) (lf 47834326425623) (lf 1720444884832075870) (lf 123156845821996))) (node (node (node (lf 1433759) (lf 139651399532616) (lf 1433759) (lf 1433759)) (lf 136902151184553) (lf 7181492323) (lf 3522875)) (node (lf 12819095707) (lf 869299194305052832) (lf 68726792478821) (lf 3539307)) (node (lf 127005875314855) (lf 7315496973) (lf 132507057660081) (lf 16912539772)) (node (lf 16040452263) (lf 14967087323) (lf 3326211) (lf 125356540198966))) (node (node (node (lf 7674638256168252833928) (lf 16913129596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104466155389082) (lf 1892455) (lf 3375433)) (node (lf 123705863905425) (lf 117111478853765) (lf 139104396091627) (lf 3359091)) (node (lf 6789194545579406164104) (lf 1695943) (lf 2040023) (lf 15302066276)) (node (lf 35737416572945) (lf 139103053717709) (lf 3490065) (lf 126456320278586))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb40b2442b870210aa183c2ed060d151e1c18546885b0e042164429870210a218ac2ef06290c4617783108a930e0c2a44163805a058a189c2ef0625113e1c0837d089d28e6294865f88b2121a2fcc5f900b1113e227886a8cb319c432f40d98e36196203cc07901b124562ba84688b9b000409785cd0e0e186a112c71b1229084e112821300c128de0cd82788dcf14342b1468b868214cc34587090dcd28d602080a894670dbc1b881ba9463011c0544a2f833e09e2516c76502561dfa515c36506de159a514c12b1161106620c84151271289e09c847c944b0e041be845494470534294848a9443164c2d44661810a00c405042ab8556198402c45f98dd617e250fc12b0f81287611889c494370f8413d4a198ff6201c20787f89387016c08189c305020b8a50bc25d05c519162c98644942b0adc15a806094270a344e24a1193d6178c11e4a0f825a049c3d14a0d8462243a4a7c227129d01fe020807e94170e0c1be8568880b0e3c2ad4401880a0d14200499184520b82322c645132216a2504c3a708120f0a503c5930b8519ce17a8673140b1c1c2e680008ceb1c0c33a4a03808e061a2f7c7030bdd1a8e34f867e8c6b18d43514a018a1e16c24aac25312a927fe47c870a93fb04b427985e3121927ee25a859093f316644fbc3ef0b511a4e349834093eb23dc16749f3825605c24e7c4591376273c234464d8e36193412249f184be16424f7c231048927b61c8832693d715c42ba85ab13d31b2c23449e78972011c19b49e588be1184471495189661642314c9510c51278e497855a93c30c3424448dd844208440304207840e237402c49678b4a1b2e4b386ca93bf13942d345f58bea01624eec30d13b7116424249d987620bc419249d784c61e224eac6690ca227122f2c5e50c51024604880828baf175c0b846278e0a189a4e9c49308ed175e2eb862693a30e3c221468d8d1a0d024e7c6c70c4927360fd82d48b730a1c2dc49cb893211da04dc09b02fd1a3e25b856a8bb70d042ed868e9393052414e82408bc7191432385e30bca1c4436589c78b5615b423449a58932269248bc0f9122d27160a682409387017411082c905c1270647f82cc937f008c0128244937b11a42b685a6937705340b5491d8ae224724dcc14d02d926de1fb83aa936b0fec1d9469f8e361a7a4d9c2ad04f502de1f080b6936303f4113825d05c119862fc86eb0cc126be06d807900c126b617e849708f126ae09d830308f126a627f8560934f0a5c1664919923219624d2c13308ed268e47a870a9343085c030499f89fa11d201fc03f05fe0cda4cec22d04320182344c07903ae01822e7c5cf0d120d024cdc529081e17124ccc45908d1236e46d8240932f08144cac3950ab5264e2c985a693231c1438848d9852e14a446c4069864a01a4190498f8b3e09ba4c6c5710b85262e2b6857108d623c6478823c931304ac45949878542090a4c2c5710b510afe0cb82be93070bf423a49818a521552308c68b06810afe15f82788bcf179c308497f9032142440e4959855e25624bec40f0b8525ee0ad82bf04a1132613181a9897216420cac1a9035a13240ca43d787b60f5c21f493f830e044c0c446d1927e1b424bcc94705a925de28b84768c1b1c3c30649758a1211da4b9c4d707c616c24b8c21f0a2215aa4b7c36b06d216c24b6c15f03090bee309833706720bec1d2496b8b2613cc2d349698b3216a24b1c57d0afe0c52184c9630611259e37c871292cb0bf423c496386720cdc17c83a492c31164235495f802a257617682ef066d256e478846a92b30ac4030495582b625524abc15704a103660ea80d900c1255615a825092a708540ad818692a31794323461386fa0dfc19c45e98bd2184a4a7c21500c1253637986c78e1e1b1a0a0c189030e044c0a0494b8a2216ca184c339066e0d8c18446358bc61aea307c6350df2183a303c7090c0d18c638786309293145c2d949478c86199a415c82b002925161cd83388fdf098c12e881e8d931c1436447358fde1cd400a491d923a0b324a1c5bf128324a435b493f8e361bc249ec2a10b8524ee2958525127301641a085f50e121a2a1a8c351080524de17883ae926b0fec1d6493391fe0b5235fc6c10d7d24c621e870d8e1a1c3c35c492f91fa1bca496c9290de124762e08719923a1c6236ac7050da9195e2f4865692571b14494c71b0e31249e36a87050e3d249638f86518e0a1942491c71f12431c14351491f829a121a48ec71b0cc9192e2f4864a9237135c2d346ff8af216a437f89198e361c2a48bc0ff00c1245637f85788bfb19f42f0c0590bc217f2489c3ef0879244608d823c921f049c11e490d825a08f2485c11702c92426253850d08ed241e1188240920b04ac11e490391ca1c42480c2cf11ff199c47ec70f0e1923ee36288f98e361b4247bc66511eb1c6c32645d78e0a19a22eac0010bae1752479c45908d223c632388ef8df21b2a476c233047923ae118823c8cdf17a433748e981e60b3a163c05b00ba0b1a473c3fb0b6123962f1864491c70d0434985df800217842ef48e18b32169a321c70f0c85237e02c820b11bb17cc383863a91b705440a785d380b217d42e8c5d30ba200021a7c34f002923660a6848711af15d412048d582a214ac24348d387160fb422148d187ce102421e48cf85fa0eaa466c1fb0599) (ReplayFast.packedGroup 6 0x53411882410e0208f24eac201052e27544d34abb8af616042bf88070f9a1fe42948231052e0c3455447358b6616d428387348feb05342948245154e121a39ac7f507ee1cd255cc5090b652ade492883a948f291c54d46bd8c2e1af255ac8f90911175e2eb82d495231fe450c83cf061a0a5c548473587fe1cd24bac4ab12e92ace14a8ab111ee241a558c295155f03b416749a184562682556c231052e090a555c30f0ce21a322fec487090a052c2fe830e955305344e2848b154f18643294a8989c22a22552c3a711c5105e1e485d50d1a105c2ee4aa3825207dc27489ce847308e42e84a91954615d42b989c515220f0a551c14d09121b6c36c86570d0a27142bb83c2926724cc2d6492d925a1552550c993125e155a54fc90f024e191c2f289b8953b23bc38985a69537103c2df4a998b4e24bc2aa4a978b4e240c11e4a95920625a2549c4f314652a4634286549287250c21c493b8ab6155c1ca838b12752a3e11b82a1138a24944254a8d853e0a742ee4a8b91fa16a253ec86914f92a2622d8a32939308dc4e44a878ae61222542c68d08ba175252cc61114de296449c4a8383da0a641664a81823e174253fc237138918fe15085c0841b18fc10646e589f20d043724a7d8e9220c449c4a7b8a4e1702090c45d024129e608e814502d51abe43f8013001200443574a77852229d610082cc8c37218c30d4a718a1216c2405ca71101529ce288851b002929c62848515002b21dc009800900220052405c8b110de143c0098009101529be15482a70be90486090846894db0e542ac4a6b81e2110a534ca5d046e1f42533c37506f61562532c37506f21102531c5170b6d298606380c90b85297e1bd83790b7d297617482eb044929262cf84131491296e2cf82a314b314b42e046638f36198a52bc7210c32121252ac5790e3d294e273868c8cc7002400980110cc52946148884a948b0a1c522495d92ba1562527c407149b14a42df4a4b89b2116c2344a49854a170a523c92d0aad186e004861a948b0b8c16e82b711b91e5640887948fd315ec2c087e8943f049c50f4a438cca24a42e24a418c32191a51fc2990536177251ec59f052225f2519c12908d12816267854492c725342ab495d8d7e1bea491c59f12f9242e24a84769097167c41d48478b7e210e49183c2907f12544bb483b8a52170241bc14d10671164244473580121cd239dc0090e7520be2058413127117de0c784610bed20ae0fa804d0359202e00886908f2b004c00880090d351a1e31586868ee300cc2e9475f8cce190c487475780b21bb4299474f871624e23a5c4cb0e8f000431781928e8707cc16647358026004439a461b8026186a39fc6b308351cee00980110d391cb60c685d28e5315f42bf88988e371e643c985d281bb037404080988e1f07c426d893882ef050c1228085014205dc0514709810a02820abc19b0262055c08c4707811e1b7c04f897b00820182381c2ad0502095438282d90422237404987028e0b086c12e82d88e0709442c5827903360582380c6430c9d1be61e6858906251bde11a85d487630dac51981bb06da0ec21b5c36f06d60ec205ac0b504f51bae205840f0d26176c1d485df08ba089236fc08d0166020a36ec5ad0b4e0fa41f885950d191b5e1f0827c869b08c412140b5816a0d3230dc0110dad0c2617683b0825f28142ea861b0d1a13c409742fb85f60c2200ac75700291ad63a586b48d5f1d7c35746a78e521a9a34ec75b0d391a6e39c869a8daf1d0c41546978e8e1a5a34ac7530d291a463a786908cf71d8c33d46638e5a198a1a9c73f06a50bbe01782ee8d830dfc4b1402d805a242a18ac37f06290c461bf831086270dfc189430f86ee0b9c18743538e760d4a009c01306a500260048352802300441a94015907e005235ac83300291abe42380148d4f1dc400a469d9086005234dc80b00291a5e41780148d2b20ec00a4691906e005233dc84b0029198e3ca8014869b0d3400a42ef85de0052176c2ed0029188633186208be3198c2f843418d6a0d0202cc6b500b1000635a80008bb31bac2ec461f8e06187a301c7030c0519c6381867a8bff1c242ff46118e1218422f9c7070be5074633881d0822319c408840d38ce2034a315c6710c5518de33886368af31c142bc46818e0a1a0232dc70f0cb501be360806e8d0b1b0435346838d821a122fdc6f90bf518e637c86f68c331be436b46178df21a0a1eec71b07b917de38d85f68af31c042bc44cd8dba133230ac6df09990f7635783dc87531a741d445ff8d360ea21b0c69506c117ee34b836086831a441a041d18c720742088c619022117de30b811081a71854069406f8bfe01ba02cc5fb00b117ce2f980588bbb17dc02c40018bba00022ecc5d900010c264ae8308938708844e1468b86f61a2a4f2c2eb13c928ee1308590930f08dc4c3495384a6254a0a9c02502a50226011808882ab00940aa43a985d20ea229ac37b0a6914ce1bd85328a6f0dec29b441d86f2107220dc37908350bde17282f685eb0b9417a4037804200da01cc021007100d60108034861f009c187439786ea0e5a045c02301151a261c18688935f0e044d7496385de258a182c2ed0609012e014804a809300a402443a386fa0e8a1d0c37d07410e961be83a4813300ac04c490b83b2242a0b0c02d02c115161c1854482cb)) (q (ReplayFast.packedGroup 6 0x10d42df43cb92521a7c2c9841507ba0f2c50380cb01112cc60798acb8b2624c61f78930908f0c341e7840f159615b42b98846965f21ec28185150e75143e43d850f09fe1cea596c59509be169a595c3e7081610f2594c38f08712a1622d8a84964f14a42434b25811e0292591c12d142104be092812e964327a44b54b058126028a55dc3e91575261611e8571046a26142ea85a707d20fc45824b1f87ce102c21c4b1d8ff211aa58dc075015125b612c896c81af02a406b80a49633070c221843d00da03442ee4b17838a07042434b13824a1742586c23d0aea11aa568c23d159b04942ea4ac98a220a22561c49308e9200e23288028e1f2a1c1e1463b843e158a105c293052a17842f9863b0e1e0f941f58aff0d26082c2ca84e30b4d1c3e2f9863b0b5216b42ca85970e1e24e427b820a95831b2c4c94aa7840a1c3e275870e93ab05240a285d2900b1a7c1e447fd961216a23fcc2f107551fce55384888f1f1aa435286570c3209142ba84888e6b170c4a0843c847308e41224465959a1cd440284650fd615ec40385810f9a1fe43c787ed0fe61fc60a682970b2608c448389d502d2193c38b87250c86169c2d485c1140e2b14487835d0a5e0f543724169846219bc325865702d20b32232cad10ff21e3c23287f10b021f3439a8805158612cc25684a110021ff43ff84e5029a14a422c848715921b4a3fccac108cb1dac232878f0af61fe24ffc59714122c342d447f984c61fe42c8492f871e0fbc49747f9896a2004403857f13fe1fe24fbc59313ed2c461f28abb8b2e16a23d8c3eb09d616b2399c5a90b4e0d741f2868c82d309040b4823c8d47164c327865111fa1c7c2d48433140d11962c087cd0ed61a8c11882610fd61ccc3f687f308ca1ff42be87ff029a2c4408f87b1094e20041008abb0cca19a447a8627138a05bc14982950ee12aee3b586a304c21fac23287fd0f62129c400820105aa16043e682cd052a0a4c2be87ff1622047c39987ed0fe6174407785f48f6309843f584650ffa15f43ff8b11024e1ec408d8abb08ee14344004b118b021f3411882610fd608f432088f5138a0a5c56844658b021f3439a880502562b14320864711f2179447787f716222c4c2f18465159a2c560a689b906321222589cb1105e20f8c1d54b1188d6116456646a38ed61a8c2bf87f885b30a3407382d8925f164c2d2892f13012ad616682d515620a4c07a89388d471a8c5664a8b83fe03d416a46a38d462b4250cc70b0ae62ad2351ca190d461fac18685810f9a053439a88050b262c443fe845909122a2c3694b118b021f3448e8801161f129c2c84a1996121fda493c529124d247614b89d50a52080448e46a3862e1cd440287f7161e1fec1f783170fee2c3c2bd87fb061a0ed439a8805100e28642c983cf075e0bc435180e712611a8e05480a30062021419286a307912c3e1da8167020215ec1d683f301520ebc00c804b00b601dc2168454961b23f435046358c6a10e2585c3ef13c52c261f183ac922b245411e4b0789ca23624f1c9e30b592c1626f868c93ff1cd440284a3095e1ffc4ff87fc96070a6414d8938960314ac2ac4afd89b62bf257fc1f10e1e24e457ec5950b4d14b62968527127124c649885a895f7192c11e4af98e1a16a257bc4af0272060257ac38f13012bce37b8a3e924f20ec493848a93ff13944ee89ff13252bc6186832695df169438684388c6b18d41e146038c060222576c12b02d5276e29489da95d704ac23749dd8a522772574c993052e2402573c33505e2119a572c52915412b8e244856d0b512b861c7844095bf20ec2b68484878b195432886850e3e0f12529c59b15bd136626c8a5292bb0e5407a820512ba110256fc59d12712b761d7801901492b6e1fb83ac957f16742df4abd85fe0eba3a7c3950e9d2a461e1857309091cd639a876a9223129c23a83630ad615840eb854891b304ac4cc43c5878a15bc4be473591b2200439a87eb15221fc425984c90b221e3c2be825b0af61ffc3e6880704620a5c4e28abd0c9e1ff43218509122211da548cacd11b2200439a87eb157e2b6c4fd858115212b6e39a87eb157e098c12d8a918f1e1f343fd857b0afe2a4440348d991b21e3c5608abf0ff60e3c55f87fb0afe1fe42be87ff0af6201c39a87eb0b021f3414b899b0e4218e439186bf1432260426b85b107c62b66079843e95af0c342424ad58da21562569c2d311ef23dc1a64979871e156246cc7350fd616043e68201157e1fec46c87fd158a03cc4bc4ac58462241246cc7350fd616043e68201157e1fec11880f305aa199433388f511f2190c11e8ac50ffe2364568c57b100d2b3e1fb85b4959b15f43ff4a338ab61bf4379864b0d8e28cc2ba890e95931b1c56446d18da2121239ac57f0ff22b0c55f87fb0b021f342bd857d100e28643ff87350f1e12bc25a84b90ffa20043f884590a520c341e78acb9596121239ac57f0ff22b0c55f87fb029a1cd43fe84ad094e1fc4400830d079e14a42458acb8db21b54342871f078615bc54d4735829a15fc3fc8ac3157e1fec22c8735100212cc3f8830d079e122436d86d90c961a141e1857712092b2609584688e6b2a8c3d882870e6a1fda563c12b08d52b0e5618590958b046c093890b0a2e1ec2561c2610ed52b063f884c90ed52afe49a87f6957b098c3c787018256) (q (ReplayFast.packedGroup 6 0x19ca3f4c2e915491c6e395871a8f5b07bc58045f7847617da3c7c263166d1d8e2c08b328ec31424561473b8a0e29ca360c87b0e7500be01786c0862b00bc18a4313805e0c4a0edc1db03c21352343c11702c101a62bd806911251936100816a864f26e434383268c1f021401880a4866b1b6c315816a80d315ec19a87ad00d21e24263c0050afe160401e826315ba026606b8098866b15ec19a88b70afa22fc22c80690afe22843f4814d02560ebc17882ff08d6217c362830d06bf23e4419433580d201ee18183ae80e701cc02540698af601a403d88c5096a041c17dc2630b21041e2bd878880f715ec3c4854b00d215ec19a88ad0ec61b042bf88a10afa22fc44183af075a0bc41f1807b10be2d4418683cf020e1a0435d835e80f7098c25c804701520bec03d833886bf12bc4f882fd1046217c07981a3879e274205ac5070b6501a605a86530c2e193c321857b00d2232c3f4857d117e15fc45087ad04620cd445683af0c9a0bc4487823d158a1f2c08d88b70a0e11dc17e84a710be23140cdc30d079e041e1c78320816b15ec03488cb0fd215f445f857f11421eb40a68231066a22b444087611092241c122828d010e131c0798293051e11940cd87cb024e07cc1af80b5075a19341f185af020e04fc23b88b7158a18a44dd4107820e17442ea81a30bea18b413f804d0156065430780c0816b15ec3f4857d117e15fc45087ad00d2232c0a68907051a131c147846504f202d40d1864d875e0eb41b483f716e102d613c857b0ec602d41d783ad06d22dc426885b283371d8c14282790336067c05a8b7107fe0eb2263c14d0f12241c14687631106208c130859106be1f2c14382db05ba03dc46e435f829a08c4093835f116e129c46281f708e705ac312864304790d7e0a68459158a2a8c32088c511f212cc244830d10bd01a62bd87e90afa22fc2bf88a10f5a05341188335115a22043b083ef06be01a432686410c8e239447a85e50e22241c1228087098e049c239814d03ce05aa263c7e90af61eb42be88bf029a193432088f5120e0a34118824500d20cd4456835f10460fbc2bf88a10f961e3c26389c9100d1e3e2bd878904c21d8c14082790336067c05a8b8316e20ebc17c8b508c9b15ec19a88ad0f5a0d7c41187e90afa22fc2bf88a1029a08c456288b7075e1e2417e826110be0c341e7860b010a028c05280fd0095182e122878f0ca60f1c30c8a86898f08c444087610c82239447a8711120e0914043847392d20aaa034c57b066a22b43d6835f10461fa4118857d117e0534034864111ea09143c48261010a018c1d780a500960cbc2c8406980c615ec19a88ad0f5a0d7c41187e90afa22fc2bf88a1029a08c456288b7075e1e2417882fd04c2217c025830d079e029403480850c9a19fa1afc3ef0af61fa42be88bf029a08c44408761109203cc55984730b1e0a4c1af81ff05aa24cc33384d70c8623f4562823d0ffa2aec45b811b023e131c23b85df0d26129c27588c486bf17e42f085f50c1619ec32488e50bce1c442d685a91576131c058869306be030233dca810479163e4fa890688e7166414789a2866b19ec2bd833515c6217c3c487e9046215ec441857d075e0eb449a83e313ae232c2c78b7716e61eb45bd890f094e11cc23887cb033a135408c81df0a8d2dde2bd857d117e15fc450830d0fd223943888b770f5a12bc099847709ae16b25bbc14d16ed163e2bd857d117e15fc450830d0fd208c42c782630f5a05345be4b75920616b2571c2fd075d0cd62bd833493af0fcc1fc80128cf715ec33d8335916e0cd45a8857b13ae15ec49a88cb0afa22fc22c8951118a13945a943358af622dc3d6857b0afa22fc3f4814d08b21d8c360857f114208c40958935047a232c320864711f21794477848902da2bbc235830d00622314178885f07360cd233dcb750af61eb433d8b7f17061fa42bd857d117e053411882450c9e194c47e86190fd215ec2be88bf029a15fc45083af075a24d417e83e31196217c1868ae2970715ec04287891703028c1d780a500e60bf40254b7f8fd215ec3d6857d117e05342bf88a11106163c1d783ad126a08c417e830107c60fcc465885f00220c345becb7716f7243c11e87cb02362de6282847696ef190447288f90e222b8a5bac57b13ae2dce257859096e3220c00980110cf52dbe1e78b6d8b1a22725b5c517037d2aae207840b15552da6181847a96cf1b5438f884a9303192c361494d89d22d944a68980862300bc1884b65825a13a44cc4b638a52211a5b0c39101ea110a5afc39108812d7622c89e096b70bcc4714b59881e25f42b783c296af164c2df44cd8a4a064426647f38fe60922368c6d10aa92d56203843e96a70ebc1d682f107c6119c36585ac96a30ebc1d68369060d1c3638685ac969f139454e8aee826f04dc0c44b4d89da264a523c529148d2d2e087815296930a6429885c0968f04ec0c44b45897227c25a1c2a112452d062728aa0967f20540fd87bc967b206c0fd87c2958313945608aee96770a844254aef89ca26622a9ca6f0bea104c2e14551927e05922a7c593081e154c54d85510a9e2bba2a9c71d0e4623f435f85a50aa610e259cc4e50b261694294870b11f2197a59bc4b9166b011c0c44b338b0e1634464840f1139268e11b89c5134616a221ac7130c721c2c49485291302) (ReplayFast.packedGroup 6 0x4f423d4ab781fa03dc030463b893e18ea553c7c70a2614043604a6b8a1613f43604a45827604cc34e4977827225da28cc5190a0a1b02512c0110d4d287e05180a9012a010403046ed852607c41664691801200440098690800314dc00086ec942b01f42b14a0f87f21b024ebc47b0a32141436083f3075521ae283886a934308044bc499d8b22128c25c831292b323f4510487b90f61c5a4a7c50308f51ad61ff86b48d2f002400880130d2d1ad6008800900261ad2435c86b00220024348491786060c041a988dd8022004c17646958022004c004869491070c0428c847c90ff16d45b883f70d81092e125823c90f7192c4874873941e287c3c5486f88e216c20afc15f129d21ae0af8b7e80eb057c03a486782be2682431c15f148900260af80088023057c008470782be1c1a427c15f11b9004e0af80128e07057c381482782be2852109c15f04251f5e0af899c8eef057c48b46af82be2562030c15f00c11a8e14287c68c8b0fdc1ff86c08a4301dc03e81868703191411e4357887a0d5c220437d918e1f1c46085110b6d0d0e45d84b51171057e43d815f10fe0df41c0834310d61abc431434386862e3a1e2c40f07890d0e5c5806906862d8c42787770d4612e429047b98d8e2d923cdc2850b651cf614285b48697187c51f40f581ea081416a4349872a29aa0afc87b171e0d0c2bd88830b260d2c4c9870b125229340af886b081e2e2a0afc77702be0d221a5c6a3069621bc257834309ae13b43dc8373827211da1a5c34b0af6220a1a5c34308b213940af834b0e7a0dcc2c989930a522b040ea870b153204b447c892900da2c5c526883b01a2081a351c34b0f35113e0fd84ed154110ce07982d486ff0c341e1415f956e220c0af829717361f5a0afcab71106164c1a1834b0f360dfc219883b10e6057c3eb8ae90b1e13940a186a310dd057e0af887a88671c9433782ce86ff2adc1bf415f86961e6c0af84a313ad0dfe1bf87d71106164c1a1834b0f36113c272843310de28843858929107621cc0af86a38932275a227c5930686264c385892910762e9c439443387c6039c4418343104e1cf41b984eb089e03b407a843307ca2a9c2968a4305990dfe073837f144a21aa1bfc8830d461ddc1a6808510f60d2c3cd834306fe0e04264857d109e21cc5b183cd10cd2ade55b887a8ba704242e94ab78b7601a21a5c34b10f52a9655288118dee08f21c1c4eb07e216b21a4c34910210d7e55b8a1c86971604034835f10221ddc2bf886706860d24435826106960a343eb83830542213c4018591095a1284437887315461164294814d0f72121c14086db05b618ac0f28aec869715fc433834b10d61ddc5d2835f1022098403483430706213c2c884a110e621de50e892513350e0e1a18b63171d0d2e1af834b10210d7e5d28069171e24741a1c87710f60e0c1be83430ac212cc427849b10e612d43cd8b9d10de15fc433830d174a0534562835f0c812e9e2be887a974b16043eb4b9d868621dc1be838310f6129c2b04b9782f602a25c9c28f11d100de01b85ef0bb9184e30986e496b708dc5ad4a73824e05aa505c2830b650b66207897d05b210f21a1c34310f5202e26b89928d5f0fec226434b8eee0d260808a2486870d0c26b887706920d2c505886f1016143435787b90b021f5c2bd8b931105282e1a184d710ee282c539858109361f5c4398231171129ce3dc812909ae0df41c1856903ca16043eb857d139e21ca505c34310ee0d2439d8a7314162e3e2be88729417135c5054a9d825605b2505c0690b262a721a1c8770f360d0c10f887b096a282a309c693024a177a1a1c3430f3514860238612868721ec3dc887706920d2c1a1887f101615f45ce887286870d2c1a185a30a422e3c408834b0686168c29082cb09ae2e5a5d1c231052e09025cbc4ab172d2e8630881e903f217d25cfc8f108d12e7626b812d17361f5c47988ea9737160443d4b99825a26625cbc811141607942c087d700d22e564d388ff13252e4e4c987171723192c5064b8f895608a45054b8d8c962b125c5c57f10cd2a7654e88d893d327a42d34b89825623c446c4b8783f6258a5a0c23116332d9409688f092c713a44b18b6494532c644cc49bd825622ba125c64711ca23bc38889bc83ab14a45a040df94521e9a03cc8b311821394463407581be01e40ea806100ea0284054824b01b92e162c9897c9707205c40e880d10462d8c40d4b7f8a36141c0094b7d90da20d43ef88af0fe220625bdc4e508dd2dde1668b73928e2b125b8c5b306de16d24f6c03313d92d6e150824086a30d1c1a84af385aa0b3c11e81ff15e52cde02580a09667080c0f7882e963314a44b143678ad20d9c2b14b158b86073c2df4b0180b21bb257fc2af034209e256ec4fd08ed2b0e2688278956713fc2d948b7916e0a5c3ef4aab89e20fac2d64aa5823e1752357c50b09fa1aba54fc98d13892a1e04b878695032c542354a738a2614043574a67833e140429c84d494b3098c4fd49f587ee16c2375ca5d0dd5244628589108e0f002c383480785ce201a4ebc37f07061242375c3790dd527561028afe93a3297c52c43cb874e0f2a49dca671275268e5328b18919708c454f485f85ca2d6a296c37b0a591d3e1ba874e909300944ea441986f21062383c2590e0d20be1bc882e900f0de4555467385ca)))) (q (q (ReplayFast.packedGroup 6 0x25f42e280870b3616740e688eb0212175438d868d07da0e3421f404d973e2cac579804d041e119414b81690e4a28f4079858f029a09ae2be8898841f08c414b820f01e623a42c781690cca199c0128149029a1b0c39288f50c862ab411e8ac502360eb41f183f707fe0b4c135851710d50b4e209840f011620b433d860084d7170c2e2843f087a166c2ce852306f609ac04383cf0e9e209441c89ad106909ae5d38696841f08c414b826b11d21ef4332840f041e15f43e1404d973e2cac01f82d3009a04ee2be87e0809b1f6c207813b01e620fc33586390cce190c14887d50fa21cc45528a3f009a07fc3d7828512961f8c2948a6c907f2e9416a87af04020a144a587e285a71f6c2078ba90f5e0b4c3f087db081e03cc41f42d385a61c6423242d3881e0a144a587e301e60b4a5cfc57f16552e762568982970f11645c0c93708d520fe5d4897f0f5e046c095883f0fbd120e0e684830e9f1d3c299868b0dde0e342f0490181e60fbc4804b3187ee245a316c7310fa21f5431687e696571ea4595803f0fca0a5c07982cf0cce190c4c488ea96572bcc03d803f0fca0a5c13380f3059e199447a8aad010a2e02579caf3102521ee41087b310f616a2044c52901110f161e2834c95e71e74447895f15e6103c2bf888495e70a5c4748665041e290e2be888a85a708042948a4305a52b1e2cf8b5b124a170a557c29702d21c94503475f8ebe1d1232fc14d0cbd2a7e0a68b5a93b3007c19b46b587ee1ad24dfc14d16b924064808a2092eb008c012824692bf00fc3ec401d803a0c1a3afc023078a26fa135c75f0e85093e0a4868a841f23d44948a9e82770a5c14887cc820b2d4400f83ae807f160401f88c8811323e449484870ada293201fc5811152207c01f826b0b16231c2c988bb0b1a0c5444e840f01e627dc1f78b310e161c541e789290d7e216c526843f008e23041c284b7067100fe40f858b04d609642c68315020a1d6c45d889d111e022442d804713b2023c049824f007e23042948abd0d3a083c5c387c6807f011c01f40d38a522e1a044c759108221e411f8b6f0112034c09d8802807f12dc433803f12bd1c1e26b879a820b163418a826b117622cc44e888f00f6041442d86df808e2aba082c75b0eb2210443c8259047e2dbc5b1808901a623044018085095614244ba847502660bb438386df014a01040824aaf85fa12c419b4a938e4a196405e827093b3011c12c80a492bf24fc4af413b810a04ea4c6c5710ada2e7a168c10f05a125fe16786650cce24a4321898d047909ae2c0826a92c32d8c44249578f7a1edc5b187c492930a144a4426b84d618c62c588ba8c5b27dc0cac8330e2d013631686430c6207cc0938ba9121e0a6451f8235009a0652490c8bd12421c5c4fb49218c9619bc3a8883910e21cd2135c26b115120ce337864b0e6b2a945418b9b059e2e7416a46e7903a20644bf86a28d4b0d5c46889388c071164549437d85fa12a4199426b903e09ac401829111d219944948a3d16d909ae13587a90eb2210443c823f0b1a2274207837d118e164c07989f70c061c2c38b885b125219bc3258b57149a2e9416a8af30a4623043e381e5131212a4373461d88b22b1a1bec26b111e1ea4079837d0cce19b432186c70d7e1872301c3cf0c051a8e25489828c3b22744478759047e18745b7885b15c622cc4c4845911b208f423586a1846a0d6c339461d81e6103c3ac884110f2180c21e885b07c60ecc17882fd116626244b0437d8b462e94351837c8c2f04ac4764607895225922fcc1ff0bb912362bc865c87930424244420f826205fc107821d00c10f0e25784b51146277445342d18ba218740a940d3861a103c1e489210e3e034a044c0f3081e0c342cf8291147a08cc39a87250e461c841f683e70cde196434286bf0c320b4413883c907862d7c0568573011104ee079840f061a04ec39186830d0a1afc5048b5f087a0d5c1f1830d108221e40b388470a5e181a044c0890c02181430885f90a5e0704246413b84b225ec5b188c1081e0c343ad8759108221e40b3823f01a6185c146829b0532255c1288143011218142fc806316be018435b86df11f21a7441988b3027625d230bc0f3081e0c3442088790b862d642cd859d0d4a1a7c30b86b716be10f41ab83e30c0f173c2f5803513b1034e079840f061a0f24354869f0d6e2cac5af843d06ae034c14d86a081a7170c2e2859b0a6224e405e80d28c0703cc207830d0c0e1c94391866f0d0a1afc1678aaf07922d7c301460781e6103c1868bab079228241e18b590ade0a6c14c8a9b011214bc30086050c0e18442fc80b107da013c1ab80c10bd21b0a5d5c0f3081e1aa434f866f0d6e0b3c5578b2b16be0d5c350c2991272294c2978a9a8c6b27fc1e186350d420e3c1c388fd0b5216b42ca86e4975307cc16686650cce24a4321898d121d1a1e0ec8686974f067c26a46038c0628fa498c0f312612e960f982d496bf03c45af4b9d83fe28fa5cdc0e901de1772557c29b155d2e3e494869f05ce2d644164a7783e610ca1b4c36914ed03b6076843c94ef1d842848305003e274a4a3ca77128e23b2517c2910e3323a438c8a3c86fb1f1c46382cf05aa0a341008a2f0c8a0df25c5c3ff14492dfe1438948944b00240098a24962f025c05141ad89de01440d64ae9807a011c5a843038606) (ReplayFast.packedGroup 6 0xeb43bc494b8a52080455084db09d620cc37e87170ab22aec1c98b02832b0f8c0ca85a8928b1dd43b785810ed21fc445bc57d0f01143e56d850f11cd04ee2dd8297116e054c09d49218ef62d8c3b946318b0218c2310c45908d61b2c2d44027804e00942444155846e23d406c892916b6263c2e081cd0996055429986210ddd2446278846692032a1c44f47ed8fda167c5344243818a29842b8824282ab08dc2cf815516b5236e24c89768e1f07dc38744cd89ba1332468c97511b521ee1f289fe90ef0a8456342eb85d62a12266c5a109991ad609589ce8d2f0a1434b436d87f61ad200ec36d003921ae020817e872f155c2ac8359072d20fe102883781de0b52227c529089d20960fd89c116991d5e288879a8c3b164c27289930e1624a452f87170ea220e43f08305852e075e337864b059a0b3c10281f10c39054e29484e50b26264c56081d515321c2c10281f106ea23e44948a390b820094084829702a5010e253850908ee2ae401783050736010a0d9c2850f361d5c28385b507ea198a021c3390ac215ac02181b303ae08ba3abc3fd0c990c16253850908ee11d400f830507fa28022e1cac50c8223d45d18149052e2ddc2e185c103fe033c3ab48058f061da448e87808fd7046c09389090f911dde1a3891086970de41a5426b90ca1f6c41687f104d50556137810f02a91d7e17282eb08cd0d2e55787d4809f031402741538696054a0e9c3150e69061625b8047030a06240e988670eee0254053474f8096027a39ac4b712891c6e17382eb09091c662768ae48e1f04a42748a288dcf14342b546ab895e145c51341cb8396121a352c5230ac90da653883690ec11a5e283819f036d193628d85b68b3b167420585c2801f003c2fcc069119102c605880c08ba72ac45d08ab48aa32ac40438411100a1992241c95b11d512060a6864c838300cc424404f859a0b3c483806b0382174a01fc66f0c960b5455285f8801f120c027800f1156164c40b803f0fba22a42be857f114a22541dfc0c3077b1c2c3fe40c38b260a5c47a892901860d341de8a06818708c414b88f5125208945d184810b81003e241804f102e00fc3ee82970e9220c4434800f0aa2098c2be89fb133a15fc45288a70186225442a830d0c1a190433288cd0f7e0efc45182cd059e1bb4035861d81d218d2306c52911f224a456f4551809e22a2241c04f110d119655988a686af2434481896a809f013c30e800f007e119440a835704c615f44fd899d01862e0a232c57f06af013c40f420f92b21c72027c20f001e013c2bf8357052e2404264889f10fa1d74422885d078b0f3c2a84357801e013c107857f007e13243ed840f0fce164c3e983cf1261083e01f804f0fca0a5c48088c6809f1874007803f009e098c2be89fb133a15fc061820f052e03cc474858f0cca19b401289290d7e0f14207897d0b3616744bf810906ae0f3c42b899b10b10d5e4948465171e0d5c47143c5852e23a4332892908ca19ac31c86670c8600944fd882d1132226c42981510a520e3c2e2855908262cfc10283bf0c6a225a107c7e101db1f8c3ed8b630fa5030e131807d808e12e44f3833905f201f2027c697052e030c43c88410eb2227420780f30e3223a42c786650cce23d4494860d155a25f42e280870b3616740e6897f021217442ea85f50c121a3405883ed009e0302061c0ed0d2e0a5c30e88410eb21d6c07988e90b1e199433388f50c862ab404283b511d604241d685d107ee1804355808b07a2030c18b820e81db1a5c11882970c3a03b43af88791082227420783c5010e03cc474858f0cca19b434f89290d7e25f45ac85c511a211042cd848281db0a5c1da88410eb203cc2c7829711d2199447a8aad0cda1afc333864311d604242e883ad0c020f8c076808a8aa30a5c2a84697807e1f9231ac5f50bba2c4c408461d92be204c14b888f001e098c4fd888d0afa222c29488e90cca23d44948aad0b8a266c0428407110a26741e64551881e0f1404380f311d2163c332866d12521afc4be85c516be166c0e686a480fb0e9402e807d0aa21482076c41301d911961bd83790b8910ae2948962877f12bc4bb42d3840213945ca400f85a6003c40b87a1007e1f741df857d11490efe14b8749106221a450e864f11ea190c332873485a722a4007c2d30afa003a06ac7230e42013634286190c59003e0268791007e1f3c40d814d001e208457982d3046215fc40a83bf075e0bc406a8819081e20842c98809101e0eb41d783e305fa21ec40681a7079e0c345108a190c690efe5c289251439003e169857d009a1e4401f87cf1036053457982d30856187415087eb051a08c440a83af05e2003c40c80d58256116423586c511ea23e405bc465048a0efc41b400f875a0fdc1ff8795075e1e4440d814d00f60bf4281880d17060f3c18684a70c161e6c23b8085027e0454007827f016e016c06a8b368c3b1f3c3c8857d102a103c40d814d10ee287432786530caa1b1c30c86850c5a20341d786e705e21872316c3cf061a1c3a2dec40f079e2ca2232c45911f208942de865e885715fc169c04d103d083e21586f8809b00fc107804d007e18b414b803f009a18b459588e90cca23d450e857d1241013601f804d041f2cac2bf879f081e1e3414b872b0f261e6407988e90b1e1994333866d11ea24a432186bf155a)) (q (ReplayFast.packedGroup 6 0xfcc1fc801d09ae1b040cf81b88163010c3d48149032a0eb2040c0430b761e140a480b10102152c027811b00861e140a488790eb2210446380ef0f52011c0ab88b300f2054c4c988bb019212944b687e482af12c44b240ef8102013c08d80430f0a16ec165800f0292262409382fd13ae1f1a040c0430f0a05242dd82cb001e24d40a480ef009e046c02185bb05961e1400788c702d20204401829103660f8c1f98a210e1624a45288156810305a402188c70b260524077804f023616ec1658785001e02040d983e307e6288438589291076055e45d849908ee14640ab41b3875a05220abc8250f8d020602188c70596152c2dd8785001e052414682970fca09642c588bb089e1f1c0ab83ad07e60fe428c86c1033e01ec26a827f0d3a151c040897a82d3010c07787a9118e118c43c8759108205a414b81b30fc9065602188c710f21d6442081948367010c42d88790eb221042c5894b117503be02187850b760b2c0078149126a010c02788b31312152c43c87591082231c03c8153132622ec064858b0fc90326182871681630b2c49a800e809f010c0a485bb05961e140078935008621e43ac8841118e164c02787e5052e03ba027c0b10192013c021878502921b7c2c6858b0629013e02188c71166010c3c281670b760b2c007804f0b1623040a988ba8193010c3d480b1118e164c0a488790eb2210441987170e4a264c2d48abb06ba0f8c06488cf11650326596898511ca19a454181a9160624e450380c9059d06a60ff8836816302c402188c70b2621e43ac884103521f94077c23111d60e0432088e507d20fc447a89290cd21c444838aad140e17041678993039a033c26280ee835305240588043118e164c43c87591082162c45d87fd0e161c5c494866f0c962d241678811173503be07789388163010c42d82970fca163444e858b11760c34463814910f21d644208b0905320a6c14b829114420e043858717046a19bc32585e91022182451f8b9b0ba20b543008065079602c20c2c529090905a62c988330e2e1c944c985a9157617041ae84c50d1a2a94472866914ea1d0c372401f803e0bb20a4c043111d04ee023873504b225b40c28314809f011c2c6858b03a5010e132804f05f6013c0218265027616042e182cb0b76003c0d4854b0afe15f444c88390fc2052445e83fb14e1052614b8593155e0ef40b4841511ea24a438b89070b82264c2d48149098a0fc434541a9859616ec0078935090608041d681b307c606a44d388ff144106ce2be88bc8277099402185bb0596003c49a804f02761eac2c087e7052e08c450e891d0c9e230c32187eb047904ee09d8581078904ee02185810afe09ac1d681a901860ef2069c5290b2623e436a86f10e3e155c2ac8a4d09b613ac1c98418809f010c16585bb04ca003c02780d3126a22d2069c04f04ca010c2dd82cb001e034c2be8935117a16043f3829714b2230c3ae884510fa075c36d8a59118613242bf885d13ba227a069c2650086013c06985bb0596003c2be89351179034e0278265008616ec165800f08b21604069813b0f4e1eac3c683fb0366239c56485b483670fec0d9887311ce23ac26b864711de1fe4236413b859616ec00782d10e0204ea168c297027724d43f340d38596099402785810b76003c069813b0f321cac3c987ab0f1a1e2c14b81b3100629440eb87248277034c0958201123a251c51487e70f5e1c1c401404f84ca164c16981670afa2964168874d106a21b445788b10b021f7c09d883b0e4a19bc3258657059e23ac027834c85a309941698a590afa0b4445c85810c390b4652c816702a616043f182970afe0efc44d412f8b260b4451083e3132613c4596896b0466116455d868d0c3e183409786c51639183606c88f9125209bc5ae8b4916950b46119870b01b223e4494826f16ba2d24168434b807a02a2169c2d3069615f4457434b8f460b2c23f858116f90b4e1a5857d0b021e943f0875110e20b4a2e1c57d0f49120e2be88b8869716041a583c58f1a0a5c2bf879f077f030c1dcc6650e160b3c05f8a208697160422c812b06960ee43f882e509050ee60218581075a06a639887d1069606562c9819480870b2c2dd8265001e16043ec81a9077222442be888b00860bee25782fa80870b2c3ce8043123a22321dcc2970b260ee43ce8a590afa12bc446888b104a20ec3dd871d027223f44058476877320a443087f1148506a62c087d9052e20a4430874111120ee43ce826314b215f40d4857f111a222c428888513ba075c36d43b9852e2b1432088f5143a290a169c593052e2b1416981690c821c5c39288f5165a170c1a6426584ca1d941df8787077222dc2bf877b095e1de42c08769052e1dd43b787270c1a1df435587830a12260c1e287728d571de45b1899b0ee61c9417e866f0d5623343b3460d8afe1dec25787790b021da414b83fb12ee1d9c4678a710ee61e0c18688cd0c1a19921dcc3bf0f0e1dfc45b85810ed20a5c3ba876f100a1df42bf877b081e0ee43c180f3145e25fc3b5812d0eae1d9a1dcc40f04620a5c294899b0e4a1c8432b8619069a276c04383b912ba2342402c9350ef10ef62c983bc877f16043b485930ef215f42bf8781077e1dea132c2cb02ce25143c3858104ca25642be8b0f100925662c08769052e1de43bf895907f61df45b988e892b3) (q (ReplayFast.packedGroup 6 0x10bc20083e11176147612e852d07c60d0c45c842f0af622fc017885700fb15fc2de8898805f00bc03e43e1868622e440d8b3d086506fe0df83718b2e206a0dfc3431172168c3c0851d037e046c09c85c3115d06fe10d828104ba14b42178753037e06dc1b88403032e0f8455b89b30e0a00b443586ae8a3b086c140878104ba168c2968343085e0dbc201835107c214744d988bb15ee00b436b40b5850e02d2220c8b909ca1102296c3ad1115110623187a5137a092a1dec38f163e16f420783ed08822d7c075852d077a156230fc28714c5183e100843284430b8c16e82210d5d182e14185b4868722ec1a187ff0b2e206c2a5878101be15ec2c088bf05421f821a1c5971036183c1418281117a1f0c30584f307de0d0c3d2812b13d6178c487460f8c7e187c2cb881b0ea61f5c15882190c1e0b7231fc59710361d4c30f850f0f01187e3c085971036098445d461d84ba143a1a1c5971036152c45d834313e1183e55b87808c1b00f45a3460b915e22ec2cb881b094e28ec3c046098af622fa303c59f1279171617182dd056e057a2d3c2711232169a2e1c4e50495165e45d858b803a01a22afc4ad12c9151636388fd138d14d6041881e8a3308cc2cf8224882b0fbc20a44f789ee180a287c2e305b603f435744c7898e171c2b9884289a3167c138898f015a1cb206fc4d101be13f42878889094e28ea287c79d0b021f6451d849b0e02222a285c0fd05c513f6130857f0b02164425384b3013113de279896689c7270c3e1409996a20ebc002809881bf22342be87a71172037c50e84718b021f8a06fc4711172098432786c70b2212b445880df170d11c62bd88c50f4e098442c84e30b2215fc2c0889b0afa1f8c45c84bd029a287402688a711ce11c44da404d881e194c026865489c715ec13088c30afe16042c8889b0afa12f445c807b0fc6216446287a70eaa21d441e8a1d01c2193c09388fd0f8a27dc45381011386134e02580a880fb15f42c0807c848313241208590874f0e9c3f4885f1221134613084b113f62232263ca570b8d12c626489f10483131c2578b508117091412080cd0115042e1e2898f0b82132c085874689070f141508b5b131e1704084874a86a72bf455d83831272275441b41dd83ba08f217fc2ff05f22372184c3530026002400883088497092c4c6857513d1052e295814b091505be019820302dd11ce2bd8935089d04f62cf863e816f0c343054083816e020c12d876c810704f43c8881d0f9e020c253849b0966206440d880d02562b1422c86410c8e23e42f288ef150104f605b87ef0ed902de40e89fb016e15f440d881d101a020c25388190afe20542c0879102561f3c0a689bf0eda027436d40b7903a12cc041409d8462195c31582450c1e05b2041c81d0e6e203c40485910eda096c13187cf0f22120c2bd8823016e20642bf857d005e205440d8777010604f4070880d07360ce42b5809d09fa115422b83df0f2904f608d812712121eca070c30d029a08c411e86410c8e23d447c85e5138a12244dc82a9054e11843b840838eda164412d87cf04c61e4405b88190afa206c0a68231103a0794041855f08ee046c239408383ca02dc40c857d1036120c40e85910eda098c3c8825b0f9e1ce416787b31212084c09a813d01f21a6c22a808d01c2020a05bc76d0af6208c2c8825b0f9e08c41318791158a190447a88f90afe15f440a881b029a02dc4e244838eda15ec007444f801e1db220cc9031219026600c8098882b13b42d643d5873a15a21e5c2cd0b690b3e0938231029a11ca166c3f7171501ae292806a81d32aec16682cf01d227521e3c5810f9d01260178048878b0a8c13781c90b810efe5b288fb13b90ef62df85c50386294a1dcc4ab0dcd026604c80a486670a3c53f43058d9611ba067c0cf06990ba61bd8b010a690b9e17382e9078d0b4e285856a85a30a143cd85b507ee1cea14dc6a90db62a4214cc0b510fd020648b8080852f2acc43f42918d1a165c399427d825a23aa135c4f31731099647b82ce84770e7434741dd846208cc3e641d38d8214043e341b392de145423a419589a607742a2411d823a051c2fb41698a321f1a0aaca5f0b2621f20a9c2eb08d5052611d818f131d04ee2ea812f8dee048c11e4049895a0bf419b833300ee012400b896481df164c4ef40c989a209f2061c4f709c61a4a058c12d00850206285847480d7117c242404f881e18b2021c4f3164100762dd82cb00861e14007814901022304287804301022304027811b02920074303801d0086231c2c980811182013c08d85bb05961e14007875b10f21d6442088b3131204b43d487c7008e12dc10f81830276050c3f282971746163c32788f50ca223f4332871f132616a459689a7140e170453084f100d60f540e28938803b010c04088c1009e046c3c285bb0596003c0a480b1003a12ac56e80c90759007605881670086231c2c980810eb60074401829101de1f9409788f5125205544c38a070186021420386f9113904be14883b881df00744018291008622cc058816710b6231c0a488790eb2210411f858d0c6204bc44e401d80860204460804f116604b43e381490b760b2c3c2800f003a22ec53381b301930fcc507401d808616ec1658785001e231c0588149009e046c459812d0f8e0204460821f08b222cc1d683af16a6) (ReplayFast.packedGroup 6 0x157c42a88a9025606143ee82310aea26fc57d86da8aeb15fc44a455f9152055c453806909660dc600e85910e5a205a1b6c4e506a304ac1254157854622a403a87a106da15ec456815711460c8e0958ac082af221c2bd88ad0a520db41a8832307c6288438588f9090e122c2ba83810afe046c44a855f02ad0d4603a87a1029a0dc2191c3ad110d055e186885481371a9c0ad809b12a901d6454857b00ea1cac40b88a9096a1cca03ac8ad06da18743fd8351034e20c43a488a702ae01d415081850fb90a8e19788a8830b1604454415786da18743fd835110d220c44b488e115760e0c57e80ef09ae1a3445186750272006439c82a1054a0a8c3ee8a7d0a520d444518139110e21a43a482f713ca055c2c68855112a0e4c186818515aa1b64033868306451ce611985991526212a03ac2330b321c2c03a87168c3b1cac40b83510502086c30e877c890708cc2cc896907021c2c47a80d91252120a282c4b7166906f60cf850503790d46454835106e316043ee436b83ee2b921a8c7bf06a222a41b6836b0f42283432388ef0e721ccc25383710c06228a39cc36b0f421df440b800f03e60b3c25f473394761df21b5ca590ef90d4645487bf114e0d443d081f7059e0cba1a8c36d0f7e229c27682310b461ccc4518069095e264c38b864b047a046c4438477075a0dac1a8851e8e6704b41b688a7065e2b04399410b89e6042a39ac25d14051cce2bd88ac8e5b09843be472b8b1622a2373c6e70e5303dc31d470789821352381c0fd146913460a484d08df31a9c053436d86da22a213dc47f04f51b9e35782db056a1a9a36fc2830c391b5e34382e08d97135c50546af84aa0b74171822d0d0d1aae0fb8a728d53024c128468b812601821b6c36d110d1196314848086db22ac1b68068878728ec43783aa86db0f0c1b683ac87870f0c00e8817016a1efc19785810fba131c4518465168a1e82263c5031739119600e88170e022a8c15084650506200a1e1c01d102e02d43df8749106221a442a8581065e15fc3ee88950efa28ec13083c30f42049c07043c3803a205c28789fb0786131c451450f895e27c2263c8a70f721b4a122c2630f05070e2cf82a30a62131a01bc14d0462091450e80cd13762a740e18067006d089e110850f01ee1a2a03fc22700fd0056400881d002a2b0c14685c59182037c3c140158b6a0ffc1fb80148007000c2e2434380060d0a0dfc003037d088600182208c3b000c30e42ff80060bfa00fc003003d143e001850e8d4f000c55b469b8006287a0afc00302bd1a5600188668d1f000c431468b8006213a176c00305d90d3e001834e8d13000c37c46878006209a109c003042518fe00186888c77000c3eb4609800626ba23fc0030d5d018600180608613025c12a80a28057104c530843c80530db4184400d8a820aec2e5400b8c3228e2001c00b001a000c23f86a7001a002c001801d0d361d6c014802b04c202922e1c1f7059d165e25e832e88ff01a43ad419588fe065200cc9cb0031162623f8a048b07236c00c436986d200622bec63b0031152623f86868a8f299c00c453f93a6006229ec761003114e648580188a5b269400c451d935a00620aec15d003105660ac801889c714fc00c44c18a72006225ec47f0979125624a8018897f160c00c44bb8b12006224fc49f0031126624c80188947128c00c44a5894a0062250c47f097d12762508018892f125c00c449b893a0062016c47f0059058623f816082cb11fc0b2449189220062249c53d0031123e2478018888311fc2a3431588fe0c52200c47f0a91058e23f816287c311fc25d431388fe0c4a1dac49300310dc624d801886df11fc260432f8afa006217dc9bf171a1b6a085c231121a04b4479402f845212ac2b54019911600bc45289350b2e206c3c0888b117609842c0857f00320bec0858098803300bc45285971036222c45d85810fc208c43c0857b117e28ec13088bd02021e9405483ad075e00641f1832f0702012c09384e286870974141850f05ba089c35742fb85f61e02085c4c90f01032609684f3049501f62ea8b9a80eb0364494864b021623b2017c8bb0a3a0dc411883e111761e04296875304c200bc50582830e52143c1b783b511160fdc34a8ac300ea0322017c8bb0a5a0f8c45e802f11ca1c445108608805f0d0c45c88bd005e110445788bb0a5a0f8c11e811b0802157c2bd8857117e288438a86bf00f91006296842f08010f8645d802f0f4a14b41f188390ea21ffc11983e1117a25a42cc870b0e2e23d406c89290c96243c11e85c3090618222e1c02f0ffe08cc1f088bd0a5a0f8c1a188b912d21c5c325823d02361c5435f8441115e22ec3f0888b0abe215c2c688990b7a18221f0c8bb07c214762c087e087c31ffc44588bb0f02165c40d8729046614b41f1834311720ffc1fb857b14761a5445f80b5081e1f0c30387250e46192c35f890d0b7a22bc2568856857f167c24141bf850e1c0c15f8ab6805f222c3c0842f005e003c2bd88ba805f22ec3c0825d037e22f429683f707fe1a541f088af07c60d0c45c842f0af600bc3948581016a22fc42b87e10f8616f4118898112190f863c088bb0b2e12bc51d881a837f222c0df87ff0a5a0f8c4b487150d7e1e042cb88bb0a3a206a0dfc1bf0a5a0f8c1a188b90f8613b42d687150d7e1c5c33785a30f02))))) (q (q (q (ReplayFast.packedGroup 6 0x80c2fe426d8f8e09b42bd87ca84db1f1c12884af097200743d987bb0006098c12cc57f013109463e38069003a28ec3d9424d8b5e093432388ef0f82135c57582f107661eea126c7c1158a1ebc2c087c6832314bc0c886150cb2263a038c13900e2063e1438b6a82e705cc3c24111831e0442099c4b7026505d610f850482e71ea4001815b903e00742c388c8826f03fc51a4133808e0a42098c0af015a1b4208ac26d0ae209ca04fc58d013d026e020809a813f22742bd8003102a0074450409b81fe027a01ec03d026d025e1cf8444803f0adc3544017820202a2001c581003e200c447801710b6000c04b8a45116618c412c8a310d1604040ad842f11822af434e8587026223243b187c70b3e2d944958a4c803f025c001809b003e0ebc447409b855a000c04b8a451166005c42d811b0c6204540898279085e161c14188c111922b044634097802e216c02382591649005e12c8017012e255404d86f8802f160400b81750d4e254c08080030c62227418b858711922d8c44788c10956041200bc173011e0c5c00180170b021a740998b51111d05d612c80a882e725543538259013e026e001825902e6010434382508007096404d824d013e000c04d8259008205d436b424d8006056c12640038136000c12c879902be0b5c354424d812609344d880608113103c044409b8e7e026a345c6a704b2094c34580a28f4b0fbc2d647a187be10a23cdc0fd01511e6612c817f0136010436b479586b60d64190479381fe03e40304289834e0a22223c8cf0746111a0f4c1f903d217723c0c39b0ac11df610c825d093e05740c0473f842a1a9a166c2830ef21e0c50585b509fe0b32386c10105c107fe01981ff13e514e62ed873e801f092c26f864311fa08f437b800e84f7086c257825f027206dc0c0802d0a7102ce13d80b300c1178e2f18ac48a9b0a3450e410d87de1c344894109821a04244f040e3870a153457340a181c6028230dc3750b61114e19c8363066d0fd62598452865b0cb4222437787ea0ddc30d441f81f6107c03a477786ee16c23bac529125a212a3b8c15f05c11dae05787428427084c2b3476181f6040c030429187360ce206fc291065e15ec449854b0ef2037c14689fb0f3a16043ec823105421fdc0ab87bb024e1d8416d82e10506040437488908ec31de42a580df0af6224c2c087d905421fdc0ab87bb13f61e740f282ce8eb70e7c03a47538d2a15a2232c46511d51ba61f7838084430a0411082db020611fa299c6e90a65113e08180fb089d1d461f988ce80e301c40bf474d85ea1d2633a868c852309843bc400f801e0a42309c00f0c25134600784d0806f003c01b43bd801e0ef203ec00f00f9038600780e0874f003c1d344d9801e13621a9c00f06a503a600780e88187003c0614743801e238a0a9c00f02a5075e00781d68383003c0e04635801e18d239dc00f11bd174e00785d2807f003c01f42eb801e0baa39cc00f1735081e00782068e67003c42f472d801e26122a9c00f0aa51cae00789d48e07003c42446e7801e2ad2105c00f04151b9600787e8882f003c20b42ab801e0aaa2fec00f0bf91b760078a8c8db3003c53746d1801e24e2357c00f0dc90d0600783408b9f003c2e745db801e176a308c00f0c211a4e00786928bc3003c2f045f5801e17d202cc00f00b117ce00785f28d1b003c34645dd801e1772314c00f0db9187600789e48c170dec22245a796b61daa2bac64112522d0a25ac40f1499113622686ae892f14ac0f58558814f011c08080a705c202540af4481857a0ff42e544578202028a22ac4971305114e1cd856a801f003c43c445186ea16d206dc447088a036c081844f80c218ec2718568878b040422243458b32169a121c59f0789031e063824281030d14040409b84ba026a226c2550dcd10be25b844e84a70974381407f81fa01fa001c2530005100e2178402874310bc1d043a5885e0e92214c42f085101d622a80748897114c03a444988a201d2223c44d00e9111622b807481ff03fc03a4103820601d207cc0f900e903ee07d807487eb0fd403a43f387e601d2080c10100e9109e2258074873f0e7c03a4425889201d21cdc39b00e9108e22380748843111403a441f884a01d21fec42700e90fee210807487f3107c03a4399884601d21bdc39900e90de61fc807486ef0ff403a437587f601d20aac4c11351003e19788790eea05543cc800f10da12bc1bc400f801e0dec1bb837508b2120443a84e50da1120643c877502aa29643cc415590f21204440800f06f60ddc0aa87210c32122c0a685810fa905562d18154890315ec43c409d958a290432f400f801e21f449a8860801f0274426800f10f201d41e7857f10c9027643c877509921e641bd83770b021f540a684b5096612b4245887510da1b6c095862b013a1204130880e896b21e41bcc06914760074407400f801e21821b8c4b513e1003e43e800f017f24d403a400f90fa10bc05f86b712520dc41bc85bb14be003c2cf860b10050de6034887886e302fc35b88f910f20f8c034837906f60dd44a1856d06e102fe1bc8375087202fc532455f921e18a4355444f84521cd21b8c37706f61212151c01d0f11089e1c383eb0885003e227801d001e1e220c2c32b075d055e140822680eb0a8c0ab88a700ea22a4253837100d101d603a87a11146) (ReplayFast.packedGroup 6 0x1c9c118814d0f82013406a89070b4e0a9c16687870b262b2c33d80f10aa5061e3e3810704be0384269857b0a960cbc03481870efe28b417d82cd10060dc61508700830f041c269818685f71d243c440e1820e134c2bd854b0f121c9c3b7801d0106095c12f87690eca1de419782fb0efe01242bf87730ef60dc409380e086e3134c3bc832f020e152c2bd8789003a020c12f82fb0efe01243b9857f0ef61d9412b87690ede1c9c3db811b01c10bee269832f020e152c2bd8789003a020c12b87690462097c3b2812f0f0e2e243e184d3020e152c2bd8789003a020c12f8765065e116409582570ed205341188ac51712190432384d711f2179447783f509122a7423583190ee5041e2bf84d3020e1d943bd87c9065e16042c88769094e0bec3bf41078a96041c1b880828f93254426987728f8f134c1b88764820f134c08344fd8a1a11d2269c4d309fa037c269c54b0b16020a002c00509a51f16093823d11ca19a453b47c389e61b2a3e0c6410d3e23e4316877a830f095c3b4416582ca061a3d3c6e10f4d06760ce84d48f7f12ac56e47bd953604f43ed41b980aa06e2005cb7f00151dae3b5800a850f0a1c00543218642002a111c22300151cfe39f800a807b00f4005407180e2002a0bac1750015063e0c7800a8427084c005464d8c9a002a110c22100150c0e181800a8eaf1d5c00541bd837a002a05ac0b500151cf639e800a837f06fc00545478a8e002a2bec57d00150ee61dc800a85330a6400542d185a2002a3ddcb7900151ee64a4800a8b07160c00546978d2e002a3dbc90900151ed6441800a8ec728dc00547058e0a002a1d8c3b1001516e62dc800a834f25c40054141834e05020ccc199001506be0d7800a842308440054057834e015a0cfc19f001506760ce800a8a3f069c28f41b18362002a283c5070015086e10d800a827f069c09f422f834e08ba0d2c1a7034906e60dc800a837706ec005451b8a36002a0dbc1b700150a2e0d3828a8a03140400545138a26002a288c5110015145e28b800a836b06d40054285850a002a10ec21d0015087e10f800a82af055c00546e191820916122857b0ec5091637082450ece15fc3c187b38992143c04c46e180061e0a36fc44906ca0e8a34dcb67147103de12e805f01ee1a6a0cbc19700150d0e1a186de8b9f04943a343e182fe060402383e0819f034406744fb8b9e1b8427d47af8b3629ea3ccc12f0f0d1e2e0fb81f505d110c611884308ed70c0c025465f8cbe04ac36d86570c5600da1e5c7930c150836095803680b301641064287850e02d41e5461f8c3e002a097c0bf0ef101f603e812f0e7115be165876b0f0910f61f780f30879041e00e81068a1b1434005443d926210f42b786b70d3e0dfa3b5c58b0ed917f645a84af0f5514f6197845f897622721b9c55b038a1552190c4ab06e5052e294838f072a0e2c20784130bfa117c417880702950a0617b83208447088c14082de878b0f141ef807486d314f45388b3106d11d9e06f888c8ec7231400e80828e9312e43c3473f851a0a8416d828110050f161cd83c48dd31304360435784620d5a227c44f0ad6112c1fd863a897308c4374413594d6260c09a42ef89da2a5a09ac475122e1304009c4bb06221242008c13500150026009800900220bba101c4ed04050e9654a88ec867315fc034801d10290cd60fb81271446053419a42f98972279c02382f90672094c1d2473588b22954526471983ee1c6224ac85d094e216424a855f829a08c45bf855f001504e609c800a849b139412645218ad20d9c02ec3a10a42017403b8165927e0592266c45f09991cbe11b82a1131d1c0e2308147164d1a3e347800a8df3167c1508a9f124a171a13dc4d709da09ec005423985521b64381823880e70214039443995f210e236bc4e508091b2e111800a8d530ffc50046938502002a2f8c3ef15b1014e02985f10d250b5e37682d70cc91a861f780f31265170627285990596059c22c86a113be1c2c38988f9125218e403485290b82296c01382a504e51a862cc812d169d1a2e1438b190015185626b84e90b66155e143800a8a9f0b943a482f6810f175404385dc8817102c55f41cb839e072a259c59f04e205243b544318cf6180404543c3942a0e82039c0a300e602921d5c1fd13290d6e2bf896082bb05740bf435982e61f921a1c73f06850cb60ae8734865310c42aa42d791f223d446a81510526235a0ebc64b0cde075c41f86ed052a18d215fc2bf11d909ce2ab82730aa90a461ad8359065109ce036820684db23f41c18abb154a2bf43464259801a1d842254251847a2c343508914849b164c2a78a46811305344f7400b8f761d9c3e3858104a2002c3e284b3094e09cc3d9826104b1002e3b3800b0f92022413987b2811309443e385810f5e09b43c5857b0afe1f2c197808906ea186c22883c3049902260a687bd0a961f1c4ab8089151e12b436288030f821b2c46c400b8a961d9c12887c70b021ebc136878b04e61ecc2bd857f0f960cbc3de85930a5205341488957153612b4390800b0f810a462bf87bd065e16042bd87cb04c21ebc3da872f0202034c3db84ad0f822ce41f1832d0755034e2948593061a122c493828d054e0b840f280d284e7162c3e3420396ea23aa0eac59313be1c4c31c870b125223e4272852908b2075457a8a9b1492)) (q (ReplayFast.packedGroup 6 0x231c2b3815b00be0324289405f809a017c0e9415b809a0fe4191825880bf013413980c9118d00de02682410bf2161402682410bf200dc2c387e4806f056c17d804d006e1b041bd8329048217e413988c70216144c112805f0a82084a112c04d07960de4447415b809a0904099c4bf0bf100de026875904e6231c120881f065222740ad87e5006e1ea42fc853b097e0c54099885b044a04940a788eb14822d72112c4590462130c0268759066a190432388ef04d60e9c280822509aa16640cf8802866b08c4261804d0eb209f428084d50316067c4018599051e09bc32e86c9074e15e201bc5f902562b14320864711ea23e42f284bf137e00da0adc04d02b50cc62c385f8865301343c2432387e6223a17dc04d0106223a17cc101142d0b5632080d90e5d0b4e22d84e108d104c61378271031a04c2139c04d04c702fc447424d809a223a120c01d103d08863d481d5809a1e9a076c63b0e19034e58a8532818f0d04317404b84c2055a015c0cf018e2b8200ac0d302ce00ac2fc801d009a088418b801508c6012c41085971475012e00a846304420c5c0ea80d302ce17e400e804d065e12f42c88261017e093429a401584420c5c0ea80d302ce00ac02685f90482012c13985810afe0cbc07682630abe0052139c221062e0754069816700560904025804d0bf2230c1978b630afe227a110c1d501a600ac110824104c209cc42e88b5095a1642139c261009a16442c0832f04c612b424a87d284c722c43ef85c30aae02d42da8b7107ee1a42120c5f9003a11cc4104221865e0754069802b0bf2088413185290481098e0268470848317e400e802b01a6075411083c701a6075401585f9048216043f3424184c204ac2c0857f0fb618544cc86c512520904401859f153602fa120c70f02ad088622c8231002a14a43fa80230cbd005600e804d103a171446182a11006282c141801483ab034c2fc801d009a1d04446881303aa0c5c51d849d095a160429488890cbe1f620eac02b0bf22244069832f009a214400e88130afe2214130888d02ce0c342c88581097a1f6419a800a81a700ac2fc801d009a1e9c069889110261e742bf8261065e1324442885116c604042c8850f1112277436986c705aa052e10d855705c5034e02687a7005617e400e80d310421e4419784c9049a02fa069c5f9005601343d38261029607543d580d3065e132410d857f10ba0b8c44f8b630201075613085810afe2dc42da85b307ee1ecc1978581009a1e9c3c6879f0cc608c40ea84c70a0e2c643d1414b84c217e402687a7029616442ab82830b0215fc19788030a52167c258878d0f3e0a840ea84ad0f4611645b286c511f224a428c89db0776171a0eac04d0f4e17e43cb8b630095052e130802b0f56000c2bf87b281a71eac197804d0f4e15fc51d84c9113e17f41df885c805717e400e802b0296034c0ea8812841f034413941d58bf2007439b88090b2616043e781d50f220cbc136864f0da61c740448a23149a0f042bf881483ab098c12040d38bf200ac0a580d309620752069c0d3005609842c885f902961e7428784a31112170422c88030162041a069c02b04c2164408085f90296059c0ea820f065e2144414874104c216042bf87d9110a0534069420f8bf212742568323111107561308591020217e42c9832f0096005c198844500ea0f8c203820f1499012e19782610afe164402684bd00f6040400b83ad00960fcc02d8077085a01d20a5c01d009a1e9c40e85c50b020984080828d0fc60cbc17082a103ca200c1678156805717e400e804d03aa160401587a7103a17143f1826107de0a8440181570462049c1c0402b865e00ac2bf85f90b260884416879f0e8a052c1698a4c849b00744068b63067100ae2fc801d04c60cbc1268591005612bc40c41d5809a17e400e888d102609842c882f9100607543ce850f0946170444441d58bf20be4401801d102609842c8832f009a22343a081d5111212b42bf896110a10be600e881304c21644026888d02ae13b44c987110d920b543ce836b065d0b56026888d0a1e128c5b2888885a709b438e427b870e1b42110c5f913ee17e4385892904420cba0a5c32f0a521d14416859304f60fbc2d2870b0e2623e431c814b0aa909ee3a2882d09d6136c59989f70a521c2c38988f90c72052c2ac424d809a17e42c980030dc20cbc294802b07de093427689f70e1624a4110857f0f7a225c401869304f509362c985a5065e0134370870b0e2624a431c822115ea15fc197804d062a0be4429402b8a52164c27284590056119c36286c912521c4437a85bf06521692015c2d308b21394294859305ca0fbc2d28b390e161c4c38a8435004a23e449486390d7e093401584850b7e20ec205855512760c3c21b867113450b4e272892e859b1ce416a40e98cd21c44376838306a60a5407440c5818a0d3215ac70b0e2e23d43258430820f097c08342a7810a028a0dcc02d037109b6321826c835b07dc09381ac8547185c4014257896e0f52110c59309690846286853e830f09542ab868f0d4e0ad410882da820f086c11040e186f60b4a06fc197036d020e1f983ac809b152c2bd84d3009a0a8c04140d5852a0a4c118873b0832082a026c10709a6095c3b4818701be15fc083825f09a601243e380e10af6152c3c4832f0ef61dcc1e7840f0ede) (q (ReplayFast.packedGroup 6 0x177434680cb01a20f72029c12b049613c426f80f307de2c44396864911ca179c3348a8b11d210cc0f686d10196014c06040378fca01343f1400d8662003405f8037001a029c13982790fb204cc1418803046e1a2c44640a781f6003401b810305ba029c21b84230b69040e01b8155020603ec171800d025e00dc0818b1b01f7003401b80fb04ba04ba07dc00d006e03ec12a812e81f7003403480fb04e609e43d488c10fca07dc27486b5026503ee00680370aae0dda06ec069111d029e16e82db01f618fa006c2d5001a059c01b829500d205cc3c2825d02020b840ad821b0452029c08082dd086e0a2c099819504fe037422b40a784ba040417082291362107c05386de852b0ff40068037052a0b5601b800d02aa0df4081825d14690a560ad810106f9056e0af815b05c209743c24293819209e20b5c2bd0c7605aa0e5c3790c1505ae08082bd0396055202cc23f004a241c0b5816d053e01620e5c39f03820cac03a400d801a01a4463827909e60d443d4410b87e61b02006c069001a019e19887e4801b01a446387a913121d6401b82cb04f208fc56286410c8e23d447c85e50216135c27284df00f2003422c814d0e0202244dd81cb153a033402cc06700b1003601b86cb04f2106406d856705aa0554006843682171ea41a88278806f00dc05f834c806f0df401b816704f200540b9810a838303fc3ad410b918e042c3f24037806e05c603487a8806f05c401b827882e3125413c817103530cc403487e482e30804095823f08ca2b141188b770c82191c4728293052a23d42f288ef0c7219a4012816b02e2292c0d485e10d321bbc29b8559072e0c744c58a5d038100de01b834b80d2230219dc42507fa108422741f98cd21c4421988e903f2082a196cb05055a03b2183c34b060e0eca191c2e104a60552184c2550e19036e1cd849b093a069406d42cd840203a413688e50cce2a9437682cc85ff07040b842c3896e2af4023814084f322cc00a877e842b18ec285407580ea11120ddc417089505f616182788037006c0dd417b820201040aa82e10452057c10a817d02f60ff421b858908ed07761c381dc84f3065c13c42df84ba055a162c32d0d4d0b060808b1680eb069403a856707be10b420b42bb84e6013446342b984aa007c07642b7834a158a09bc2f90e1a0a2c09b847e849b0a84098422b91ca1b2448a41d98516015c23f839f00fd0696139804d118e06941e588b307aa135c1f18b22834b0134191418583c210040b2804102ab0af415d806081f303e421387528293040415c8687056e0e7c03a83df061210b208bc133022e0eb41264117822e0ebc1264117849a0fdc11585af0aae0a0c0a4849b05fe13041e4815503b206140d28117092109a614b888e84770b6c16f86a704d108ae14b824c83bb13d41f6805105e617ea0a4c04d049a06cc459885b0292054e31887e482930a5c14188030466155c096804d0eb22434150859f0c82191c06c88ef04e2052416980af0e6611bc27a8152836709cc1b48509076a06cc26082fa834f0d0c00181dc808b0b1402682c300c20b041ce822b0476069c20c84d70a1222cc0968459008a0e743f2827d0c8e23bc23682f10675127624d8780892b11cc40f4493825623c457544818256178a107c5290e161c4c47c89290c722354526820f107511ce00a876c88e3148c21b4467879a101c195852916ad113e2808212888310942b342c98b760b2221ec5bb088110062dd8400885b16ec21644378b9617e21fec3fd0bf110d62a185f885870b0c2fc42c5858a17e215ec2bd0bf10aee15d85f885670acc2fc42b9857217e2218c5410bf1109629d85f88833124c2fc44178b9217e2160c2c10bf10fee2c285f885cf0b9c20b41918b4206421fcc3cf08790fd609685ce838b07143c54071843601c2053c25d014d095e172874c845708ac12b43b9843e0ee214bc04d052d08ee115823a87ab013455343cb809a29aa190c50d0641007e12a801e879313fc38343c78ece0d32122c04d04890d361a68812878b140c26a43778b6a11442d9850706ed0f0e3258657086107260e4874a8783216c0268858877f1d64026875487770fe42fc43a78f0a0e66026878286fb01a43c2437b9082013441e436b87fe19321a9c25504ba1f9450687a8868f0e6c08083c481030d1c0404025804600944f78730803706dc00d8054869b162c44743418c1e09b4333433f89922142029cabb165a2aac029433d824a1d0a19cc19f09a90cd619e833f09f100263a882fd073612a41be899f01020022195c3990bf100562bd801485f308a417c432984ba28c217dc3c30ac10b56460805b0bf20e7c109856b0942124a059caff01650afe1fb8a7084d7164c09382ee84b311d427184c10ec2245c1f9844f073e01841fd8448844b246c29f41d9843207642b2832b092100a630d85150a0600a20e9c231057d064e23083c882b7097c3b8410b903e00dc46085a308c601e411887591082042c38b80e90c522394568410b8eb221040eb40c784de09c40c980af018d017e16a88ec801b01343f28231006e1b2c00685f90eb2210421282e10446200c150878504ba1ea4562864111ea036448389c9131e05143a3400d806e013413988c70902017c1bd839f00c200341fc86c10b0e12fc3f2810b0a02066426a405f806e120431d804d04e6) (ReplayFast.packedGroup 6 0x2840688099001e011c0ab8802808f08cc023400189ca292c0008468808f005404f8599001e026410d800d07de09e427285ad0e2a1afc38986390e221b2438588f901b2168c3ac804710b6032c1c783730aaa148c03182e1086e039c5aa406385960a340aa827100c602b410340478436011c51880e701fa1a9c0aa80dd094a0b1206ec45915de046c0bf814303be122424384370616038c5aa40a1825e07543d3822106f60efc1ac888f0d9602840ab8803028203f4353843102b6127c25b83c1022a135c06e411588b216641f785ab0e221b24234811b024a0fbc2cc85ab0e1623e447a8231022a17640a1860516ba022a0adc5630ad20d9c0da8175074105063658322825f03043b2825f0f09045612e80a1043605fc020815505c21a9c21881e3036203762b383a106c628ac1d9409f81ba027c082c8c7002a1e1a04fc099001e0a1c04c800f0aae027a081c8c7009a230a07dc10515d203dc054815f02ba1a9a06bc3ef04f213cc591400188ba000206ac047094a28c406b815f0589034600a87a88133026409940c184ba09843d4406b899a1b54035409981320df2050c0c105b61ca416e40778ace0e8403b879a8133003413c8099002a231c27983ef1645026613c80990142003c03480d11546019a068c3c1077e230444782970506200c03382330e0202744658b89039e0a7c01984e105d10266006827901322d943648711082a034400a88c681a305c4007809904f22d94367864b025a069a065c85b0dae231a04cc0a1001e08840ea800304ba223c1fd809881830af410a81548143028413c80c102e22a8c0d440c1862e0efc11080c1066200da060c12d04622b1432f87010c82191c5c488f50bca138404489bb019a0712053c0850149028613c816701421e9c006800f0992011c12e8b650d921c4420a88c7111e28c412983ad01ae1a9c0aa8645086a029a050c279001e011c12e800308b208a425b842f0a0a05940a1811b0862158c26b89990d8a23e4244830b008e27640a0405180a20e1c1b04053835602ec13a400f801e1252022c85b118e0e3c58540238b6227d4010864500b60b1c2128052804316c41ff864507421102007c37d001e00840b3800d04f2011401180a100d20d62050c1fb09d22d04350832f118d008e0b3824506f60efc463802306b1011609680f302ce00541ac88eb11ca19a44e6834d0dc20a5c14481330dc20a5c0968167002a0d64475864711de190447c869f0eb201141e0899903ba0b4c26b85b10c8a10941fd84d5113a09dc1e78b5d086e053c20386e506fd011622c8015008e12dc1fd8045062a0cdc22982f108da135c4fa86c1084a158c21b82170d2a182405040a582860922011c27d046223944fe86690e220fac1f28b2d0ba5003e010800d001e008c3708511043e09140b38173014a0a141a685b107fe191421285630ace12dc1d0805b058e029e21b83fb0f41029637082970699008e0108023014a0cc43b440a582ce00541ac4023892a00340078279014a0a14401834d0ade005442080230c8a0eb2011c0f3051e099401188e90cce190c475858f0986029c0a88132814f23a43338643159a19ac31c866501b20fd408a80af015a13644cb8634814b12542b7800f069a027e00a829880db216c0d1806587f62272029c43707f610a2007c00f00d2231a007c4950042003413c809f07de003c05284f109be09140b38359077e0dec03287170e2a19bc32585e90d7e23ac09280f3086623a43a180d500da014a032c4f109be0efc1bd8b110b52184c12b898a801f0fbc05284f109be09140b38359077e0dec00787170e2a19bc32585e90d7e23ac09280f3086623a43a180d50722014e0328052801f13c426f8359077e0dec58880a7067a003a053cb110bb61acc33386b915621b9c474820b16c20e441e7841d0be10296122816706b20efc1bd83a70dc2087c125811b024a0fbc2d680a50e161c5c38a83c111ea19bc35f8047096e060c0a180f30d4223a44f780d5159a177c03689a30d5a17c41db83d0814b09140b38359077e0dec2d687170e2a19bc2f486bf156203cc35088e901aa2b345b0839100ca1ac41e785f101820f6c20e409f84f20034010849506fa13941f785ad0e221b243af87170e1623d435081e50496046c0b3809f014a01a40b940a5814a00940eb409f89ca0fbc2d687170cde23a438a86bf0c961c2c47a86a1040a07c4079838f034617c404f80d1004a18d2052c16706b21e3c3e94021804205c2029c3d70181008624a8053001a09e409481f30042029419887e504fa191c2f289bb0265029609481f3009a16043f1827d0c8e17944dd832e80a71254029834d001a09e401082d10546190447a834b0662013440187e5066604ca010c12b01e6080430785d70cce19a4335866d0042190c3638627045618e435f8b0d120a292c1288aed09ce0b9411a86f70e8607fc4d0831f15c2073420685dc80a705c424a805304f200340538787118e013412d88c3040204ac3c3875d01e610cc2eb86650cce19a433580310d3e190c3638627045618e40528905161a09445258aed09ce02144808235063e0c640ff8979039a0b9a053c7e7158a239433488c7009a183c4614053892a09e41b683bf06f6003414983ef0256092c26f84f100a61c2c38b866f0c962a2c4748433120a2a940f685710aee)))) (q (q (ReplayFast.packedGroup 6 0x14bc1fa80450dd500e64638279004a00044fb87850e1624a406c871504620fbc2c9807908b21bfc3d48759003a009c18b808f10060a841218923027a20ec138859d0a5e17fc1d485ed0c7a154c2ed80b9017600e4104838d00dd023e0008099004e0b7a03cc037065e009c000809900f2231c2ab829880f309e40008099004a27dc38587171252192c562812f065e1e1403c88031686117a03cc0010132009c0ab405f879e0b62029c759002a1c9a01bc7e5002a1da2012c0250ef2009400a888e804b000404c808f002a0404012802700f2027c46086cb006e095404a4037811e0054012802700f2027c460875904f200dc56286410c8e23d42f2805f062e0834029405f84f20094013808f002a01e4080809f006e2b1432080d911ea08c446081cb0002164c420898910b6011405e83e307e6284436084df0192200c150805f16b6272408780c68193088c2a68546817b09e456286411252036447a82310002164c0138449088a101c1cf80b110060a8402f8b5b1392171c08784cb018d01162788044816311fc111409f86da09e2047c3a704f200941b6879880f3231c2ab845080c708e41234043811e115a012c02501a21d94012c063004a010c03c4099803a1252031c02500c601e600080150481018e031854b004a0054013800104f2040412e814b00f221043ac835910b6231c118859301de1c2c38880d912521b2404c880305421cbc52d83450f5e02bc1fa804505d611a204cc02702021a4c382825308fd0096000801d0f32125404b802700c6000413c80ef0e161c5c3258025020e1e12012c8f5004a24a406c8001004e200c3f681d30ed1025e2c0817280c7018c11040958e1a1a1c0a4809680c707540008241004e1e9c03181d5013e040412e81cb00860dec1df83590782025404c810b060d025613c802704ba055c40182370086087c08082e1051a00040e5859308b2025444e830d01621c2c18383e30b56137c27880bd054e1fca05ec23702a2053c06386e5091902c6186827908b208dc000802701b223e44c78b5d090a053c0e44095808604040e5825d004e087c17081570006000404183d50d820eb4058868903b6025416440b1804e000407284210592078410940998a02026204fc1d50f090266260857c80c70aec3d340518ef20144197888e80a30144000888f06b60752028c79d067e223a021c1010651009e13c80c900a200543cc800100a2010c13c806300a20054013877280c70e3c4a6832e80a30144021827906da018c028c001003a125444788c7013e0dd40288799020211442248adb0506101c40180990fca0954582858d0859026613c800101322b1204fc279008613a4013885b071e01440fb8a3280a3223c4638051017d026632089290c0d0146013885b00860e3c00087a9111e1d6400e849504f213a4096894d025e1e1404c846f08d20bcc028809f07ce0baa04fc00104f204b402184e90b7a08ac35d409980021ea442d875910821b1436686c912521afc37a8051079e0ef2028c001003a125407d889c808f25f44a085bc804f000402182790132009c2c98050804f026400a879901320cbc000827900861164294831709d204b45b2894d08561b141ca838b03d623e4494802713b61c6c2058047061e263454d406380c60d6204cc099008607dc13c800108560c5c3ac815304f2010c0fb812909d22834118822b0926191c31985e5035a29e433940998f520d6404c8001003a125409780d50f0902660218231163209e2031c00106ae09e2028c12d169e0cba023c6790cfa18442f0859b08262932022c3f105e60c142d54043808e0e9c000801d0a6a011402180d700a20efc1bd81010c6200dc000859304f213cc0968a0d090208ac320864707c60fa41f886330e3e23d4477844910562a2420386110db2241c12785c680a704040e583470dd2036a028c8c10002164c13c84f3077e0dec00e85350c0613dc02886cf07de200c3258a0d0f0a00dc08083530659010e1d38053008a00041ac8231003a14d446082210452168c12e81370002007429a825d04f2164c09683bf06f627dc385871301aa0f040ee80431252000413c845b08ba0bac37585d501a6102a029c04504f211640588000808b0114023c015074d011608183bf06f6000400e85351182003c08b828310060114023803704f2000422c888f025a014427a84e1126e11ac362811d0a321b945b64051846600042cf8279025a236436286cf01b2047431b80530baa20ac0c684d1054a1772023c00106e209e2022c1030002007429a800f0506200c44783a700020d64150801d0a6a23041108229046609e408b845904e604b41df837b04ba0b0c1e0804509ea1384259865d0d922e02022c0010b3e09e422c819113321b1436480d904e212cc05e82f300a1003e13488c0801b0f1c4474001808e0df4007801504f2027c272812b001a0fbc2d687110d9211a42b6812116f62c1c3af85450de61d642ef8677008a0c5c17a838b15320dcc00040458eb209e404f84e5025600341f785ad0e221b24234856d160e1d7c2d1885b008a0e3c0f780011531003e00a83310fca059c04c800f11821b2c031880305661a4c3b18133014308ec0b181970862078a031c00f013209e456286470bca190447a812b0596272402c814d0265011e1be800f025e027c04c800d04f2) (q (ReplayFast.packedGroup 6 0x1d64420885b111e1f945b1838f005a08c444e805d10060a842cf80730eea1c9439084ef09ba196431c824d03fa156202ec283075a03dc129864515fe018202bc01300721b8400e804b019208a42b5836500b900b6009815b0aae0dac10d8139022e03440db8055005a01c2027c0130072015c3ac8841118e216c3f287a913ee053438582b50d3e23e40274057911e004c01c878504ba015c29488c710b61f942c989f7071e1c2c024892904361cfc41d405780261e1412e80390dc200741148057118e1f944fb870b1252017c145880300a604e409a813d00ba1a9202fc7e50072216c46388410eb21b84114801d04ba1a4c4fb87150d7e1c2c47a82310972046c09181810bb217440a18605120e022c36c83cf081e2d7a02bc0130f0a007412e86e10452040c01c8313118e216c3f2859313ee0fbc118870b0e2a23d406c89290d7e017c44e805710060a84397860704e2062c20380ab079a024404281210d3a029408c405780260974370801d045202340818039075a020402b805d080601fc23f8a1a811b004c0298139036e00b40c0404989da2a6201cc08d00722d1451d80490ef1011602280b502c5023607e888e80e72cec009c32f0026223a023c09d0eed00ae12e822901c20be4386810303b10096067829f018a2b82009c025002a18c400980bf026603f442d8013031e23041c780730fca21043ac82410146032c04687a903ee12ec44e802b12f2156c29384ef008e200c14185b707c616f45c886c2808f103c2cf82a110ee011c0a283e70e8502360098241019603f40c788c10462216c420875900e603bc04a80d30976130c44e808d081e0f3c401859f05422d0c02387250e460fb432c86bf16be04c2015c1f7024e0f3c37886fd0df623d4494862b0d7e00ac17f86aa81472b6c009409780ea00a2046c0ef017a0a0c01280e70b6e02541fb82ed01a6094c05940738c62004c0ad8141022a055c012808d04ce063c04b80bf0fca23043d4881f10060a3c10080f300e62b4a04bc12f002502360058013802604ca03cc59904660fbc4fc826d074a1c2c35c811f01b20d2422185d5017203ac13a8271038e177203ac3bb07e61122028c05b00a1004e318801280a30e7c1168074802721040094025865e1e1200ec0510dc100662c58472802702644638785003a1f940518101118208c401284ed04d605ec4c987a902361c2c07780fd003223d405d80970a3e05dc2678012804b08c4012811b16120e02012c7590106054c046807901a60eb41f18483004a200a051c01d0fca028c46080e510b627dc1f787150d7e16f429e408d8176035c069401d8f0a1f94046801c80f7195c053401d81c6040400480dd003a04dc25d831100f604fc089812909220fcc0ba855d088904de16587ef045204da06ec0dd034a0eb2046c593011a028e08d84b8811b05940c387170c9628341a987a90452038c05e80bb030206243be815900821a9c1768061011a028a0bdc59305dd00060bd8000831f06cc0004187844a0002040c081000100a6014800083070afc0004009801200020bac2590001006e00d833482e30f14000402f805e00020b4c7bf00010596108800082c713f400040e181c200020afc76b000104e609c800082bb0f2c000415b8a2e00020abc5830001002e005800082a705a4000414b80360a020a4c321000105061818000826b1ed4000412f8f720002096c01b09f5004600880008257187c0004129826a0002092c50f000101c60388000824329140004117831e000208ac4550001043e00d854e8217006c2e64107888e0002082c1bd0001040e306800081fb2b8c00040fb8d460002077c4990001006600c800081cf14b400040e58a3a0002071c3b50001037629f80008093012400040db8772000206bc7bb000103564a7800080f701ec00040d3922e0002068cb690001032e5978000819329c400040c780361aba05ec9ab000102ee23c8000816b12a4000409f80360bda04ec5150001025e1808000812b11d4000408f88ee000203cc47b000101be23e800080a71434000405189560002025c5090001011617e8000807312b4000402787c625a2012c48f0671007600083b50a1a1b2c12c85628037118c000c001108200543b7400180020264013801b0072011400e827900720094028812b00022b0400640459122061c3bc40398036160400e801b0072231c3c28001004e02642ab800f0a5200943ac8279012e04ac0df88030b3e08cc2c6889d081e2a6c39a871d0e421b1c30c88d914961c0c27386e48073006c00e8001012e009413c812b07de164c49b8620803b18c400dc01b0fb21de44478001004e00940288279013215fc0258885054615d4401401b806e01e40008099004e006c00a801d00720004012827902561d2200ec00101320054013801d0073155c56780b5144a000404c80270a360ffc2dc401d84f20754000802508b20074013810500a6164c4fb84e5041d006e13c8079000202640128027003604ac25c88c70aae003c294809c80371e140008099025e01e401380390aae003c29482970f52086c13c804510060a8409e869b0e4a1c740a186590d8e0f84397811b0316266412983b109ae006a022c0010686026201cc7a90eb208c413c807900020094463859313ee1c2c06c89290f0a00e442d808f1006090c397813d0c0e) (ReplayFast.packedGroup 6 0x15c1e980c30d42043406781e880171e9c0a48220800f000440f40038ade1db4000c00100d2000400a8013000e0174000800300720c4c2c081250f321dbc39380370eca09b432786d30e3a02245118085061a119c3bd400787320002001c01300720004026857f12421e0a000c00306621e14001800f0026003400587e50202001c3d480c1000202a2006c88f002600e4005854b0fca08c4080807502a600340b3814d06de025406980d7023608f4320864711ea1794044866102d9003608087a9018200ba005c0130fca00e442d88410eb200b446087a9029a00341fd800b113a2834167830d0c8207d40f388f511f202242448461010d002e080816b00ea072c3608425086e0cec1d640078b86004a001c00f0f0a002c0b980070006098c01988c68007004c01c80030a960dbc12a888f008600e4041801702a6057c01d80110d39001e009878500160954001800f020200e44608273089a006c14582ad06120ae40768219045a058404980070e9d006e12a82c102021b2c18480510d0d002e009800f0f0a1f9400d800b0b86003c01c885b0f0a04043f2801b0016007c463854b0f52223c023810100720dd412983a30889007e00985290b2601241c98389111e004c3ac8593169a1c2c494883b0db20aa429485bf0e2208c4420801f06f20fcc36084c313a20f642bc84610ba1002e00985290fca00e442d88410eb2002c4638593004e0534136835f0da61c741548a230b7e0c3415a8024804f08c444780130f52030400588c70b2614a40158803027a1c7447e8027075900ae0098139043604043498705051a11fc41d804101361c9403d817e8037004c00787850fca04044208759118200ac00d87a9029a0b3c50688cb03ea190401888f50e12018a015c013118209cc46387e50462040401c885b10821d6401580530d961ea401a8803044602c4349828d055e0ac41cf8a1d0426193c2008643033e08f408d81b6806b004c2c98231153e0a8432786430cb62a94476872f04e21ac408f81c9015a02bc37c8aa9061a106a019c719002500be10d8322805b040400e825d0dc226441148155073e00bc2b481a5037500ae00986cb00a6007406d800304ba04e401e80e1073e06e40c0402595762bf41c18538803f004c294859309da01244c983850e16112c4948a4e803709cc00e802a801f00e4007801b0eb2210442d838f005a002c00f8803004a00d444e83cf00ce004c186812704660534193804f0d5602dc0198623023a021a01ac00f07f50096007803910b60184009802d001e006c00f88030466002c01c885b07f6223c44e830d00d6009435b86c30d761a7c3258681141208f40cd811b05e2043c4db80d506aa1b02012c01306b208cc1c788410eb200d432a86fb0c92009424b823d024617542ee83ab12e60d2201ac013061a01ac1c786830d0a2bc40cd8a09021e0fb4469834901d600d42f585ef0be61b740f5818d0a56125c0a881d10df900b63c2801b001e019c46383ef0072216c1c788410eb20b2c0168059082a13b4101870b0e2a278c09188f50d7e07ac0fe85d10bea03ac067843e805b004c463838f10821d640a6826d0c9e18943798089143a05bc3d680cd055601e41e7802c80b3004c1f7803910b621043ac8059100627e41d2870b11f2042c0c9830d00c9016606082b30d260b740be86a6809f004c14e852b155100b6009814d10821d6415a89f8803f0a0c1598a0b0b6a286c065401b801e0cc4007801b1182012c5058803001600e442d87e50f0a007c3d48013046621043ac8a0d0c82047402f401b8026003c01c82cb0eb2210442d88c10f0a0cc43f2802d04621ea40a6801b024e283446582cf0c8200cc0f388f50112271406682ab0bba17dc2ea401b8026003c4608785066200b43d4803910b61f940a6823110821d64165801b0c82191c47a85e5138a0a3402788031392016408f805f8ba2180402f404f80261b2c34987630141006e46086cb00a6003c4638785066200b43d4803910b61f9411888410eb22a9411e811b023e19ec02786011006017c00d8061879e019202fc01311ea284c02f401b8026166437186b107de08c433f86b70e1616ac00d806100661b7450e864f0cb609bc13881c9015a02e4554830d0636107421d40618026177c33b814d05221d0c04f861d098a0c9448f830d07861b6a02fc013029a23d434f88f9011618b4186840708e2122a02bc15d01a601ba027c2b30d26037c11d402d802600e412e801d045200b429084310d4d00b6009803904ba007411482e10a4210940c2401f84ba015a007c88f0026013c016823f00721e142c687591082216c1ac889d16de2d8c186840f1182003c06482830aae191440181270466070c00f85230536196402f867f13da018411984d10ba20a942fa40618026051c230811080bf004c34f88f906fe15cc56b401f80261aa40258255000600e40b88549003e18ec03b405d80721dca027c02d002600e42c687591082231c42d889d0b262dbc186840f108e14c429783ef159610e443d80f101d609ea008c011011d00b64478013009e1e14016805d0a961f943d48a8f0b86200c2ab812b0c8a067c57f843d02e10176009804f0f0a00b401c87591082216c3f287a9001e08c414185571006049c1508a9f0c9e194c32d85e5137200cc268402d802600e412e80570a52))) (q (ReplayFast.packedGroup 4 0x4005881f01e6003400381fb013203f4219866d0d7e2c2403640078002004c006800b000e210440f809901fa03cc42d80110c1e0804335866d0c721afc4d0840500da14941ae83e702590046000800b000e231c40f88410eb21ea41ac80150022200a00ac13902b6002c39e82850c8a0ffc06881050d2e087402a4011802608c4079828f1726163c333814f0c86003e085823c801b00040058007118e026446082970192012c0c1864507fe109407d84d505f60074006828904ee068421b83fb0852016c1178020801b00040058007118e026446080c90c8a012c21284d501f60a5c3ab81af0662008a005c0010031001e00088410eb2207c00383410002207c4208759000e0d6407e885b00160f3c009830d05ae21ec2a8800d0e161c5c47c866f0c9603d447585f503261742006c38f15fa1ec4395868d0dce19d433486810295001e0008007001a026440f88c1001e011442d83cf0015003600080070132207c006800f8f8a08c4033400d8002004c40f88c110821d64022885b01e6002c1fc830d0812104400687170cde00fc0f68432801b0fbc07987a50b52165406387950d7a089a005c00101320192003c001000e026407e806110b5001e3d38007001603cc3ac884104420d6400e823103f22394328823d0236048c09d81690bbe) (q (ReplayFast.packedGroup 3 0x4009800b103e231c00188410eb21f9400281fb09da0b5c1d683e301d224cc472807c800b000400982310016207c463800310821d6404c80fd01d20b3442d88e50daa00141fd823d02122272002c0010462002c40f88c710821d6407488e5001d000e00080130016207c04c800d0f52000c0f982cf00cd000e00080990662000400180070106002c460815d02820034004809904ce0eb41bc86c1084a135419d819d033207041a78793000900360008003000e020c00588c102ba026400e800d012a034c1d68425056e03e40bc8b968023011c001800706ea09cc0148097077603fc083400d800e020c0b48056800f) (ReplayFast.packedGroup 0 0x180010699000e00180010132001c00840038006000404c83308007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h10 h14 h26 h28 h30 h52 h58 h59 h60 h64 h108 h122 h123 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4061,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1200,(R Z2378 u78 78),Z3424⟩,⟨⟨(R u65 Z424 65),Z4130,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1528,Z2607,Z3654⟩,⟨Z803,Z1755,Z2783,Z3837⟩,⟨Z1018,(R u101 (R u71 Z1999 71) 101),(R u123 (R u121 Z3029 121) 123),(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4077,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1222,Z2412,Z3506⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4146,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,Z1566,Z2681,Z3718⟩,⟨Z868,(R Z1839 u52 52),Z2804,Z3884⟩,⟨Z1064,Z2059,(R u57 Z3123 57),Z3992⟩⟩,⟨⟨⟨Z184,(R Z4097 u60 60),Z184,Z184⟩,(R (R Z1363 u28 28) u59 59),(R Z2460 u64 64),Z3563⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4162 u60 60),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,Z1592,Z2698,Z3763⟩,⟨(R Z915 u90 90),(R u37 (R Z1888 u5 5) 37),Z2841,(R Z3921 u42 42)⟩,⟨(R u7 Z1135 7),Z2188,(R (R Z3233 u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4114 u42 42),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1439,(R u57 Z2503 57),Z3610⟩,⟨(R u71 Z746 71),(R Z1657 u128 128),Z2760,Z3810⟩,⟨Z966,Z1931,(R Z2906 u128 128),Z3937⟩,⟨(R u71 Z1175 71),(R u101 Z2311 101),Z3328,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4065,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1204,Z2383,Z3445⟩,⟨⟨(R (R Z514 u9 9) u12 12),(R Z4134 u42 42),(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,(R (R Z1547 u78 78) u90 90),(R (R Z2618 u52 52) u59 59),Z3661⟩,⟨(R u1 Z814 1),Z1763,Z2790,Z3868⟩,⟨Z1022,Z2023,(R u123 (R u121 Z3039 121) 123),(R Z3959 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4085 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1226,Z2430,Z3512⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z4150 u60 60),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,Z1572,Z2685,Z3724⟩,⟨Z877,(R Z1844 u52 52),Z2811,(R Z3896 u12 12)⟩,⟨(R Z1097 u30 30),(R (R Z2086 u9 9) u42 42),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z188,Z4101,Z188,Z188⟩,(R Z1367 u59 59),Z2470,Z3569⟩,⟨⟨(R u7 Z714 7),(R Z4166 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1605,(R u37 Z2710 37),Z3778⟩,⟨Z922,(R u101 Z1895 101),Z2858,Z3925⟩,⟨(R u7 Z1145 7),(R Z2195 u59 59),Z3257,Z4015⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4118,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1444 u90 90),(R (R Z2563 u52 52) u58 58),Z3616⟩,⟨(R u14 Z761 14),(R u37 (R u1 Z1677 1) 37),Z2766,Z3821⟩,⟨Z971,(R u101 Z1936 101),(R Z2910 u128 128),(R Z3943 u12 12)⟩,⟨Z1184,(R u14 Z2339 14),Z3339,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1210,Z2389,Z3456⟩,⟨⟨Z523,(R Z4138 u42 42),Z523,Z523⟩,Z1557,(R Z2643 u113 113),Z3668⟩,⟨Z833,Z1813,Z2794,Z3876⟩,⟨Z1032,Z2029,(R (R (R Z3104 u108 108) u122 122) u128 128),Z3984⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,(R u57 (R u26 Z1239 26) 57),Z2437,Z3528⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4154,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,Z1582,Z2689,Z3753⟩,⟨Z891,Z1863,Z2824,Z3905⟩,⟨Z1111,(R (R (R Z2168 u74 74) u105 105) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4001⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4105 u42 42),(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z1388 u89 89),(R (R Z2484 u108 108) u128 128),Z3575⟩,⟨(R u7 Z725 7),(R (R Z1630 u30 30) u64 64),(R u101 Z2736 101),Z3784⟩,⟨Z935,(R u101 Z1901 101),Z2869,Z3929⟩,⟨Z1151,(R (R (R Z2247 u12 12) u42 42) u60 60),Z3319,Z4036⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4122,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1470 u30 30),Z2579,Z3620⟩,⟨(R u14 Z773 14),Z1712,Z2770,Z3826⟩,⟨(R (R Z996 u28 28) u52 52),(R u101 Z1940 101),(R u57 Z2925 57),(R Z3947 u12 12)⟩,⟨Z1191,(R u14 Z2349 14),Z3380,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1217,Z2401,Z3486⟩,⟨⟨Z545,Z4142,Z545,Z545⟩,Z1562,Z2677,Z3696⟩,⟨(R (R Z859 u89 89) u113 113),Z1822,Z2798,Z3880⟩,⟨Z1053,Z2051,(R u57 Z3112 57),Z3988⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4093,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R u57 Z1250 57),(R Z2456 u64 64),Z3543⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4158,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,Z1586,Z2693,Z3759⟩,⟨Z903,(R Z1869 u108 108),Z2833,Z3910⟩,⟨Z1125,Z2179,(R (R Z3210 u122 122) u128 128),Z4007⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4110,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1428,(R u57 Z2490 57),Z3589⟩,⟨(R u71 Z739 71),Z1653,Z2754,Z3791⟩,⟨Z947,(R u37 Z1908 37),(R (R Z2884 u52 52) u64 64),(R Z3933 u60 60)⟩,⟨(R u71 Z1167 71),(R u37 Z2287 37),Z3323,(R Z4041 u42 42)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4126 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2591 u113 113) u122 122),Z3644⟩,⟨Z791,Z1749,Z2776,Z3830⟩,⟨Z1007,(R u37 (R u7 Z1973 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3951 u12 12) u42 42)⟩,⟨Z1196,Z2366,Z3386,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1201,(R Z2379 u78 78),Z3425⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z4131,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,Z1530,Z2613,Z3656⟩,⟨Z804,Z1758,Z2784,Z3854⟩,⟨Z1019,(R u101 (R u71 Z2000 71) 101),(R u123 (R u121 Z3036 121) 123),(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4078,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1223,Z2414,Z3508⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4147,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,Z1568,Z2682,Z3719⟩,⟨(R u26 Z869 26),(R Z1841 u52 52),Z2806,Z3885⟩,⟨Z1067,Z2060,Z3158,Z3993⟩⟩,⟨⟨⟨Z185,(R Z4098 u60 60),Z185,Z185⟩,(R (R Z1364 u28 28) u59 59),(R Z2461 u64 64),Z3564⟩,⟨⟨Z705,Z4163,Z705,Z705⟩,Z1594,Z2700,Z3764⟩,⟨Z917,(R u101 Z1889 101),Z2847,(R Z3922 u42 42)⟩,⟨(R u7 Z1137 7),(R Z2191 u59 59),(R (R Z3234 u59 59) u64 64),Z4012⟩⟩,⟨⟨⟨Z334,(R Z4115 u42 42),Z334,Z334⟩,Z1440,Z2541,Z3613⟩,⟨(R u71 Z749 71),(R Z1658 u128 128),Z2762,Z3813⟩,⟨Z967,(R u101 Z1932 101),(R Z2907 u128 128),Z3938⟩,⟨Z1177,Z2329,Z3333,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1205,Z2385,Z3446⟩,⟨⟨(R (R Z515 u9 9) u12 12),(R Z4135 u42 42),(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,(R (R Z1551 u78 78) u90 90),(R (R Z2619 u52 52) u59 59),Z3663⟩,⟨(R u1 Z817 1),Z1765,Z2791,Z3873⟩,⟨Z1023,Z2025,(R u123 (R u121 Z3040 121) 123),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4086 u42 42),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1227,Z2432,Z3515⟩,⟨⟨Z599,Z4151,Z599,Z599⟩,Z1577,Z2686,Z3726⟩,⟨(R u26 Z879 26),Z1845,Z2813,Z3899⟩,⟨(R Z1101 u30 30),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3183 u30 30) u58 58),Z3997⟩⟩,⟨⟨⟨Z190,Z4102,Z190,Z190⟩,Z1373,Z2476,Z3570⟩,⟨⟨(R u7 Z719 7),Z4167,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1606,(R u37 Z2716 37),Z3780⟩,⟨Z924,(R u101 Z1896 101),Z2859,Z3926⟩,⟨(R u7 Z1146 7),(R Z2196 u59 59),(R (R Z3261 u125 125) u128 128),Z4016⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4119,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1447,(R (R Z2565 u52 52) u58 58),Z3617⟩,⟨(R u14 Z762 14),(R u37 (R u1 Z1678 1) 37),Z2767,Z3823⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z1937 101),(R Z2911 u128 128),(R Z3944 u12 12)⟩,⟨Z1186,Z2343,Z3351,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4070 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1212,Z2392,Z3458⟩,⟨⟨Z525,(R Z4139 u42 42),Z525,Z525⟩,Z1558,Z2674,Z3670⟩,⟨(R u65 Z840 65),Z1814,Z2795,Z3877⟩,⟨(R Z1046 u5 5),Z2030,(R u57 Z3106 57),Z3985⟩⟩,⟨⟨⟨Z160,Z4090,Z160,Z160⟩,(R u57 (R u26 Z1242 26) 57),Z2439,Z3530⟩,⟨⟨Z637,(R Z4155 u60 60),Z637,Z637⟩,Z1583,Z2690,Z3754⟩,⟨Z894,(R Z1865 u108 108),Z2829,Z3907⟩,⟨Z1113,(R (R (R Z2169 u74 74) u108 108) u122 122),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4002⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4106,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1425,(R Z2485 u128 128),Z3577⟩,⟨Z728,(R (R Z1631 u28 28) u64 64),(R u101 Z2742 101),Z3786⟩,⟨Z938,(R u101 (R Z1904 u69 69) 101),Z2875,Z3930⟩,⟨(R u71 Z1161 71),Z2276,Z3320,Z4038⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4123,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1471 u30 30),Z2583,Z3632⟩,⟨(R u14 Z774 14),Z1724,Z2771,Z3827⟩,⟨Z999,Z1958,(R u57 Z2926 57),(R Z3948 u12 12)⟩,⟨Z1193,Z2356,Z3382,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4074,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,Z2404,Z3488⟩,⟨⟨Z577,Z4143,Z577,Z577⟩,Z1563,Z2678,Z3699⟩,⟨Z864,Z1825,Z2799,Z3881⟩,⟨Z1054,Z2054,(R u57 Z3116 57),Z3989⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,(R u57 Z1253 57),Z2457,Z3545⟩,⟨⟨(R u14 (R u10 Z657 10) 14),(R Z4159 u60 60),(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,Z1588,Z2694,Z3760⟩,⟨Z906,(R Z1870 u108 108),Z2834,Z3914⟩,⟨Z1126,Z2181,Z3211,(R Z4008 u42 42)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4111 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1430,(R u57 Z2493 57),Z3591⟩,⟨(R u71 Z740 71),(R Z1654 u128 128),Z2755,Z3792⟩,⟨Z948,(R u37 Z1911 37),(R (R Z2885 u52 52) u64 64),(R Z3934 u60 60)⟩,⟨(R u71 Z1169 71),(R u37 Z2291 37),Z3324,Z4042⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z4127 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2592 u113 113) u122 122),Z3645⟩,⟨Z794,Z1750,Z2778,Z3831⟩,⟨Z1008,(R u37 (R u7 Z1974 7) 37),(R u123 (R u121 Z3026 121) 123),(R Z3952 u12 12)⟩,⟨Z1197,Z2367,Z3388,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1202,(R Z2381 u78 78),Z3427⟩,⟨⟨Z493,(R Z4132 u42 42),Z493,Z493⟩,Z1535,(R (R Z2615 u52 52) u59 59),Z3658⟩,⟨(R Z808 u78 78),Z1760,Z2786,Z3861⟩,⟨Z1020,Z2011,(R u123 (R u121 Z3037 121) 123),(R (R Z3957 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1224,Z2415,Z3509⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4148,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,Z1569,Z2683,Z3721⟩,⟨(R u26 Z873 26),(R Z1842 u52 52),Z2807,Z3886⟩,⟨(R Z1070 u69 69),Z2061,(R (R Z3179 u58 58) u64 64),Z3994⟩⟩,⟨⟨⟨Z186,Z4099,Z186,Z186⟩,(R (R Z1365 u28 28) u59 59),Z2463,Z3566⟩,⟨⟨(R u7 Z710 7),Z4164,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1595,(R u37 Z2703 37),Z3775⟩,⟨Z919,(R u101 Z1891 101),Z2855,Z3923⟩,⟨(R u7 Z1139 7),(R Z2193 u59 59),(R (R Z3236 u59 59) u64 64),Z4013⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4116,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1441 u90 90),Z2547,Z3614⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1666 1) 37),Z2764,Z3816⟩,⟨Z969,(R u101 Z1933 101),Z2908,(R Z3940 u12 12)⟩,⟨Z1182,Z2332,Z3335,(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4067,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1206,Z2386,Z3452⟩,⟨⟨Z520,(R Z4136 u42 42),Z520,Z520⟩,Z1553,(R Z2620 u59 59),Z3665⟩,⟨(R u1 Z821 1),Z1773,Z2792,Z3874⟩,⟨Z1025,Z2026,(R u123 (R u121 Z3041 121) 123),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4087,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1228,Z2434,Z3521⟩,⟨⟨(R u14 Z602 14),Z4152,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1580,Z2687,Z3732⟩,⟨(R u26 Z882 26),Z1856,Z2815,Z3900⟩,⟨(R Z1102 u30 30),(R (R (R (R Z2166 u74 74) u105 105) u108 108) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4103,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1384,(R (R Z2482 u108 108) u128 128),Z3572⟩,⟨(R u7 Z722 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2722,Z3782⟩,⟨Z926,(R u101 Z1898 101),Z2862,Z3927⟩,⟨(R u7 Z1148 7),(R (R Z2218 u105 105) u108 108),Z3317,Z4034⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4120,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1468 u30 30),(R Z2566 u58 58),Z3618⟩,⟨Z768,(R u101 (R u65 Z1692 65) 101),Z2768,Z3824⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 Z1938 101),(R u57 Z2923 57),(R Z3945 u12 12)⟩,⟨Z1187,(R u14 Z2344 14),Z3352,Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4071,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1213,Z2394,Z3467⟩,⟨⟨Z526,Z4140,Z526,Z526⟩,Z1559,Z2675,Z3674⟩,⟨(R u65 Z843 65),Z1817,Z2796,Z3878⟩,⟨(R Z1049 u5 5),Z2031,(R u57 Z3110 57),Z3986⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z4091,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,(R u57 (R u26 Z1244 26) 57),Z2440,Z3531⟩,⟨⟨Z644,Z4156,Z644,Z644⟩,Z1584,Z2691,Z3756⟩,⟨Z897,(R Z1866 u108 108),Z2830,Z3908⟩,⟨Z1120,Z2170,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4003⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4107,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1426,(R (R Z2486 u108 108) u128 128),Z3578⟩,⟨(R u71 Z733 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2748 u113 113) u125 125),Z3787⟩,⟨Z940,Z1905,(R (R Z2880 u52 52) u64 64),Z3931⟩,⟨(R u71 Z1163 71),(R u37 Z2278 37),Z3321,Z4039⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4124,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1472 u30 30),(R (R Z2588 u113 113) u122 122),Z3635⟩,⟨Z778,(R (R Z1734 u2 2) u42 42),Z2772,Z3828⟩,⟨Z1002,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57),(R Z3949 u12 12)⟩,⟨Z1194,Z2358,Z3384,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4075,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1220,Z2408,Z3500⟩,⟨⟨Z589,(R Z4144 u60 60),Z589,Z589⟩,Z1564,Z2679,Z3703⟩,⟨Z865,Z1831,Z2800,Z3882⟩,⟨Z1056,Z2056,(R u57 Z3117 57),(R Z3990 u42 42)⟩⟩,⟨⟨⟨Z181,Z4095,Z181,Z181⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z2458 u64 64),Z3546⟩,⟨⟨(R u14 (R u10 Z659 10) 14),Z4160,(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,Z1589,Z2696,Z3761⟩,⟨Z909,(R u37 Z1875 37),Z2837,Z3918⟩,⟨Z1127,Z2183,Z3226,Z4009⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4112,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1437,(R u57 Z2497 57),Z3593⟩,⟨(R u71 Z742 71),(R Z1655 u128 128),Z2757,Z3805⟩,⟨Z950,(R u37 Z1913 37),Z2888,Z3935⟩,⟨(R u71 Z1171 71),Z2299,Z3325,Z4043⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4128,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1498 u89 89) u125 125),(R Z2593 u122 122),Z3651⟩,⟨Z801,Z1752,Z2780,Z3832⟩,⟨Z1015,(R u101 (R u71 Z1988 71) 101),(R u123 (R u121 Z3027 121) 123),(R Z3953 u12 12)⟩,⟨Z1198,Z2369,Z3390,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4064,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1203,Z2382,Z3443⟩,⟨⟨Z512,(R Z4133 u42 42),Z512,Z512⟩,Z1541,(R (R Z2616 u52 52) u59 59),Z3660⟩,⟨Z811,Z1761,Z2788,Z3866⟩,⟨Z1021,Z2022,(R u123 (R u121 Z3038 121) 123),(R Z3958 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4082,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1225,Z2418,Z3510⟩,⟨⟨(R Z597 u108 108),Z4149,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1571,Z2684,Z3722⟩,⟨(R u26 Z875 26),(R Z1843 u52 52),Z2808,(R Z3895 u12 12)⟩,⟨Z1076,(R u57 Z2076 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3995⟩⟩,⟨⟨⟨Z187,Z4100,Z187,Z187⟩,(R (R Z1366 u28 28) u59 59),Z2465,Z3568⟩,⟨⟨(R u7 Z713 7),(R Z4165 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1600,(R u37 Z2708 37),Z3776⟩,⟨Z921,(R u101 Z1892 101),Z2857,Z3924⟩,⟨(R u7 Z1143 7),(R Z2194 u59 59),(R Z3237 u59 59),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4117,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1442 u90 90),(R (R Z2562 u52 52) u58 58),Z3615⟩,⟨Z758,(R u37 (R u1 Z1672 1) 37),Z2765,Z3820⟩,⟨Z970,(R u101 Z1934 101),(R Z2909 u128 128),(R Z3941 u12 12)⟩,⟨Z1183,(R u14 Z2333 14),Z3337,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1209,Z2388,Z3455⟩,⟨⟨Z522,(R (R Z4137 u42 42) u60 60),Z522,Z522⟩,Z1554,(R u123 Z2625 123),Z3666⟩,⟨(R u1 Z823 1),Z1787,Z2793,Z3875⟩,⟨Z1028,Z2028,(R u123 Z3087 123),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4088,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1229,Z2435,Z3524⟩,⟨⟨(R u14 Z609 14),Z4153,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1581,Z2688,Z3733⟩,⟨(R Z887 u2 2),Z1860,Z2817,Z3901⟩,⟨Z1104,(R (R (R (R Z2167 u74 74) u105 105) u108 108) u122 122),Z3204,Z4000⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4104,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u123 Z1387 123),(R Z2483 u108 108),Z3574⟩,⟨(R u7 Z723 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u101 Z2729 101),Z3783⟩,⟨Z932,(R u101 Z1899 101),Z2863,Z3928⟩,⟨(R u7 Z1149 7),Z2228,Z3318,Z4035⟩⟩,⟨⟨⟨Z360,Z4121,Z360,Z360⟩,(R Z1469 u30 30),(R (R Z2567 u52 52) u58 58),Z3619⟩,⟨(R u14 Z772 14),(R u101 (R u65 Z1698 65) 101),Z2769,Z3825⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 Z1939 101),(R u57 Z2924 57),(R Z3946 u12 12)⟩,⟨Z1189,(R u14 Z2345 14),Z3353,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,Z2395,Z3477⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,Z1560,Z2676,Z3675⟩,⟨(R u65 Z849 65),Z1818,Z2797,Z3879⟩,⟨Z1051,Z2033,(R u57 Z3111 57),Z3987⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z4092,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,(R u57 Z1248 57),Z2444,Z3534⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4157,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1585,Z2692,Z3758⟩,⟨Z902,(R Z1868 u108 108),Z2832,Z3909⟩,⟨Z1124,Z2177,(R (R Z3209 u122 122) u125 125),Z4005⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4109,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1427,(R (R Z2487 u108 108) u128 128),Z3579⟩,⟨(R u71 Z736 71),Z1634,Z2753,Z3789⟩,⟨Z945,(R u37 Z1907 37),(R (R Z2881 u52 52) u64 64),Z3932⟩,⟨(R u71 Z1165 71),(R u37 Z2285 37),Z3322,Z4040⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4125,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1475,(R (R Z2589 u113 113) u122 122),Z3641⟩,⟨Z790,(R (R Z1737 u2 2) u42 42),Z2773,Z3829⟩,⟨Z1004,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57),(R Z3950 u12 12)⟩,⟨Z1195,Z2361,Z3385,(R Z4056 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z4076 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1221,Z2411,Z3501⟩,⟨⟨(R Z593 u74 74),Z4145,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1565,Z2680,Z3716⟩,⟨(R u26 Z866 26),Z1833,Z2803,Z3883⟩,⟨Z1058,Z2057,(R u57 Z3118 57),Z3991⟩⟩,⟨⟨⟨Z182,Z4096,Z182,Z182⟩,Z1341,(R Z2459 u64 64),Z3550⟩,⟨⟨(R u14 (R u10 Z665 10) 14),Z4161,(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,Z1590,Z2697,Z3762⟩,⟨(R Z911 u90 90),(R u37 Z1885 37),Z2839,Z3920⟩,⟨Z1128,Z2185,(R (R Z3232 u59 59) u64 64),Z4010⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4113,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1438,(R u57 Z2499 57),Z3596⟩,⟨(R u71 Z745 71),(R Z1656 u128 128),Z2758,Z3809⟩,⟨Z952,(R u37 Z1915 37),Z2901,Z3936⟩,⟨(R u71 Z1174 71),(R u101 Z2304 101),Z3327,Z4044⟩⟩,⟨⟨⟨Z386,Z4129,Z386,Z386⟩,(R (R Z1499 u89 89) u125 125),Z2594,Z3652⟩,⟨Z802,Z1753,Z2781,Z3833⟩,⟨Z1017,(R u101 (R u71 Z1997 71) 101),(R u123 (R u121 Z3028 121) 123),(R Z3954 u12 12)⟩,⟨Z1199,Z2372,Z3397,Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
