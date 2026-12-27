import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2226074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885721152) (lf 57349) (lf 57349)) (lf 1107986125593821334) (lf 1826911) (lf 3211543)) (node (node (lf 46731190542357) (lf 131956831289446) (lf 46731190542357) (lf 46731190542357)) (lf 12953575601) (lf 62129454243913) (lf 3178833)) (node (lf 6375612447) (lf 6241787981) (lf 13577312605488510992464) (lf 3219847)) (node (lf 15704899755) (lf 8191327264458147414166) (lf 139105000063196) (lf 100066027552796))) (node (node (node (lf 1122439) (lf 15435874371) (lf 1122439) (lf 1122439)) (lf 4362559533) (lf 53332690051105) (lf 3457315)) (node (lf 84022336846697872777953286) (lf 55531042086981) (lf 7449960547) (lf 3195229)) (node (lf 53328528793629) (lf 1827023) (lf 2023651) (lf 360455)) (node (lf 16040583343) (lf 119311307448473) (lf 17114800353) (lf 12482723884))) (node (node (node (lf 9887797112474236461060) (lf 14228774996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 69823350956091) (lf 15772475619) (lf 3195197)) (node (lf 10330428900450345582600) (lf 1646665) (lf 62129722662989) (lf 3506533)) (node (lf 106113677910169) (lf 5704933395) (lf 17114783927) (lf 14228185172)) (node (lf 16174686353) (lf 14967087323) (lf 1144052860462039232) (lf 105565330604086))) (node (node (node (lf 5435957261) (lf 126458199326806) (lf 5435957261) (lf 5435957261)) (lf 140200686117051) (lf 61029808136231) (lf 3227973)) (node (lf 119857371906203) (lf 8560262138234951729288) (lf 69826438324327) (lf 3441009)) (node (lf 10847144907794593103878) (lf 990910679573217476) (lf 8389615707) (lf 10200907800)) (node (lf 34638441930791) (lf 53332555702301) (lf 3547567) (lf 109963645616186)))) (node (node (node (node (lf 9518817198302440767492) (lf 139650862661696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 66524816023607) (lf 53332690001951) (lf 3375385)) (node (node (lf 10182981046450943836164) (lf 136355548954736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 565315) (lf 66527500738633) (lf 3391829)) (node (lf 6375596055) (lf 7315496973) (lf 13577312604388730732592) (lf 3441021)) (node (lf 3288719399) (lf 123709622509781) (lf 69826438225983) (lf 13087506460))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 8389091373) (lf 12986944728738600452128) (lf 3309863)) (node (lf 118209782161559) (lf 117111747322053) (lf 16040960235) (lf 3318163)) (node (lf 35736342732825) (lf 62128917192781) (lf 2056403) (lf 12482723847)) (node (lf 62126769446959) (lf 136904298930329) (lf 16980582641) (lf 13422362668))) (node (node (node (lf 647185) (lf 16107044943) (lf 647185) (lf 647185)) (lf 69823350956079) (lf 1603340847951945826) (lf 3244351)) (node (lf 119307817394327) (lf 44535120437257) (lf 68726792429613) (lf 3506535)) (node (lf 123708011454621) (lf 14698586323) (lf 9372063017957162926262) (lf 15033491552)) (node (lf 3959873587) (lf 14698569883) (lf 3187075) (lf 12214460470))) (node (node (node (lf 3288604689) (lf 139652339056726) (lf 3288604689) (lf 3288604689)) (lf 105015911309471) (lf 131407143526599) (lf 3260743)) (node (lf 2214830101) (lf 876635) (lf 110620845065368920025317422) (lf 3359091)) (node (lf 127005875364007) (lf 990910679573102740) (lf 8523833403) (lf 13087473688)) (node (lf 34638307680279) (lf 68725718556701) (lf 3227913) (lf 12483067962)))) (node (node (node (node (lf 4630585349) (lf 1695939) (lf 4630585349) (lf 4630585349)) (lf 4228341811) (lf 105784551419033653416149022) (lf 3195163)) (node (lf 14295474325) (lf 1614019) (lf 16712016103) (lf 3359063)) (node (lf 12819112095) (lf 14832738445) (lf 1007715) (lf 3383707)) (node (lf 7449468967) (lf 123709622509769) (lf 1720444884026638398) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 117661166649416) (lf 40133852274697) (lf 40133852274697)) (lf 8389140509) (lf 15101321377) (lf 3522861)) (node (lf 1253401) (lf 56630687899719) (lf 15772442795) (lf 3440993)) (node (lf 35736342700049) (lf 62128917192721) (lf 1728691) (lf 1597447)) (node (lf 62126769446929) (lf 9150593986187843141784) (lf 16980517057) (lf 15033172012))) (node (node (node (lf 1433745) (lf 14227898452) (lf 1433745) (lf 1433745)) (lf 69823216705583) (lf 1892455) (lf 3408193)) (node (lf 972861642219094152) (lf 12101532526851584983048) (lf 110016824881924623630434348) (lf 3309933)) (node (lf 8265006124671624773776) (lf 46734814781461) (lf 25233924152) (lf 15436144742)) (node (lf 1499315) (lf 68725987057755) (lf 3252619) (lf 126456051843126))) (node (node (node (lf 1543675923) (lf 136354475212896) (lf 1543675923) (lf 1543675923)) (lf 1581121) (lf 9076843046387410583718) (lf 3457353)) (node (lf 85837127537679366701088780) (lf 1794253) (lf 8855513644349823500462) (lf 3375481)) (node (lf 15637733513) (lf 1540282755446358086) (lf 17114816731) (lf 123155503644696)) (node (lf 11437233557518980268054) (lf 121510733455517) (lf 3211535) (lf 139650460008506)))) (node (node (node (node (lf 73735) (lf 14362894422) (lf 73735) (lf 73735)) (lf 1126004372998078634) (lf 8265145767599913156766) (lf 3522847)) (node (lf 30238650343447) (lf 1613893) (lf 16712016073) (lf 3539287)) (node (lf 12819095703) (lf 778319) (lf 811059) (lf 3539327)) (node (lf 11745452199) (lf 119311441666201) (lf 17114833137) (lf 131951865233436))) (node (node (node (lf 13490069641) (lf 131954818023496) (lf 13490069641) (lf 13490069641)) (lf 1423205655862673436) (lf 6778806307) (lf 3424567)) (node (lf 31338296188949) (lf 127008023060679) (lf 68726792478821) (lf 3375461)) (node (lf 87045020344130017658339344) (lf 8855446076609906966672) (lf 16712130775) (lf 13422878792)) (node (lf 16174686383) (lf 6241869851) (lf 16711950529) (lf 16643981356))) (node (node (node (lf 927837191354318982) (lf 138552693194836) (lf 927837191354318982) (lf 927837191354318982)) (lf 96114251522628260181950494) (lf 57731273252903) (lf 3522881)) (node (lf 10404224882845128286226) (lf 119310502125705) (lf 69826572574827) (lf 3309935)) (node (lf 10699552943005631823907) (lf 1531270608053633044) (lf 136905708339416) (lf 16912449543)) (node (lf 1499191) (lf 53332555767885) (lf 3350935) (lf 139650191573046))) (node (node (node (lf 3422740499) (lf 16107044964) (lf 3422740499) (lf 3422740499)) (lf 35738356228145) (lf 62129454243941) (lf 3244363)) (node (lf 990878240020267148) (lf 1925339) (lf 62129856946225) (lf 3473785)) (node (lf 1400875) (lf 122610110882003) (lf 9372081034554964132026) (lf 136349643374616)) (node (lf 135802505322663) (lf 139103322218653) (lf 3326223) (lf 12885549120))))) (node (node (node (node (node (lf 155653) (lf 126456722931776) (lf 155653) (lf 155653)) (lf 1107989974220062870) (lf 53332690034775) (lf 3227927)) (node (node (lf 46730922074117) (lf 136354877866086) (lf 46730922074117) (lf 46730922074117)) (lf 12953460897) (lf 66527500755017) (lf 3211601)) (node (lf 2080595991) (lf 7315529805) (lf 13577312605488510992432) (lf 3375485)) (node (lf 3288703019) (lf 9076770979996205891734) (lf 2089087) (lf 102265050841116))) (node (node (node (lf 1237127) (lf 15436636262) (lf 1237127) (lf 1237127)) (lf 4362559517) (lf 53332555735073) (lf 3522851)) (node (lf 84023517438318590189256710) (lf 55531042021381) (lf 7449960491) (lf 3277149)) (node (lf 35736342749209) (lf 1958095) (lf 2023635) (lf 1105964)) (node (lf 1450033) (lf 136903762026649) (lf 17114800321) (lf 12885426220))) (node (node (node (lf 13691388045) (lf 15033172047) (lf 13691388045) (lf 13691388045)) (lf 35738356211759) (lf 128658297348290) (lf 3244349)) (node (lf 88520954929301) (lf 44535120453701) (lf 62129722662957) (lf 3359079)) (node (lf 88521223381137) (lf 6107619411) (lf 16577781975) (lf 14362001415)) (node (lf 132504104607889) (lf 14832853147) (lf 1144052859925168320) (lf 12214362166))) (node (node (node (lf 2214731785) (lf 131955757547606) (lf 2214731785) (lf 2214731785)) (lf 106115691372719) (lf 13208364209916567371846) (lf 3162439)) (node (lf 119859250970779) (lf 8560262142083443769480) (lf 61030076833839) (lf 3457393)) (node (lf 10847144912193109417990) (lf 990910679573217428) (lf 8389615675) (lf 100065759117336)) (node (lf 34638441930775) (lf 68725987057693) (lf 3383707) (lf 13893058618)))) (node (node (node (node (lf 1589382) (lf 13422362691) (lf 1589382) (lf 1589382)) (lf 66524279136281) (lf 69825498701855) (lf 3424537)) (node (node (lf 10537345173) (lf 138554572243056) (lf 10537345173) (lf 10537345173)) (lf 581699) (lf 66528037642313) (lf 3424597)) (node (lf 6375858207) (lf 14027432133) (lf 16175194321) (lf 3473789)) (node (lf 4228259887) (lf 119311441764553) (lf 1720444884832075870) (lf 109961632350236))) (node (node (node (lf 13745036271621) (lf 16913031292) (lf 13745036271621) (lf 13745036271621)) (lf 8389091357) (lf 1585320401457250336) (lf 3309867)) (node (lf 118209782210711) (lf 112163609419970) (lf 15906726059) (lf 3342687)) (node (lf 53328528777241) (lf 53331750395921) (lf 2056371) (lf 12483354682)) (node (lf 35737416605713) (lf 136903761928345) (lf 16980582625) (lf 647212))) (node (node (node (lf 385055) (lf 16643981391) (lf 385055) (lf 385055)) (lf 69823350956063) (lf 1603338648727339076) (lf 3277119)) (node (lf 119307280507017) (lf 57729796874249) (lf 59930162339885) (lf 3228009)) (node (lf 106113677861009) (lf 14698602707) (lf 2039929) (lf 819207)) (node (lf 3691405347) (lf 9224371956933029675162) (lf 3195139) (lf 116560447045686))) (node (node (node (lf 5436088337) (lf 15033204832) (lf 5436088337) (lf 5436088337)) (lf 140200551866551) (lf 9076870068535266394310) (lf 3293511)) (node (lf 6241394717) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 3391859)) (node (lf 1450151) (lf 1761367) (lf 17114833147) (lf 109961363914776)) (node (lf 34638307581975) (lf 105181121531399715726917660) (lf 3326217) (lf 126456320278586)))) (node (node (node (node (lf 4630618117) (lf 14227767363) (lf 4630618117) (lf 4630618117)) (lf 8254906427) (lf 105785658223678075989245982) (lf 3277083)) (node (lf 116558702772373) (lf 1630403) (lf 15638257865) (lf 3408215)) (node (lf 10671579287) (lf 15906480269) (lf 1007699) (lf 3408255)) (node (lf 7449600047) (lf 136904298930391) (lf 17114718399) (lf 123155772080156))) (node (node (node (lf 9739988966106397196292) (lf 123158724870216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8388976669) (lf 1859683) (lf 3178801)) (node (lf 18143619768341) (lf 98530627489893313900199942) (lf 1941613) (lf 3490145)) (node (lf 53328528744465) (lf 101553901283135817486237712) (lf 1126035161941164210) (lf 1105987)) (node (lf 11216124826914795126800) (lf 9150593986187708924056) (lf 16980385985) (lf 819244))) (node (node (node (lf 1302663) (lf 126458065109076) (lf 1302663) (lf 1302663)) (lf 69823216672815) (lf 57731273482311) (lf 3440961)) (node (lf 972865490711134344) (lf 12101532530700077023240) (lf 139104396091597) (lf 3211631)) (node (lf 8265006124671624741008) (lf 51132995510293) (lf 206716307046456) (lf 16107233392)) (node (lf 1532083) (lf 53332555816989) (lf 3260675) (lf 131953610063926))) (node (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 4362592313) (lf 9076870068535266164902) (lf 3490121)) (node (lf 720662262378037388) (lf 1925325) (lf 9372026984762365821102) (lf 3408249)) (node (lf 1450121) (lf 1540282755446358038) (lf 17114816699) (lf 10201366552)) (node (lf 11437260579666835849238) (lf 139103053766813) (lf 3244303) (lf 12885450816)))) (node (node (node (node (lf 188423) (lf 15033983072) (lf 188423) (lf 188423)) (lf 1126004372998078618) (lf 9371954918371161129118) (lf 3178785)) (node (lf 47832447000599) (lf 46734412161093) (lf 1117024664621465800) (lf 3359067)) (node (lf 14966579351) (lf 909391) (lf 679987) (lf 10200743943)) (node (lf 12819226795) (lf 136903762043033) (lf 17114833121) (lf 136349911810076))) (node (node (node (lf 13490135177) (lf 136352864600136) (lf 13490135177) (lf 13490135177)) (lf 1564735) (lf 7181492323) (lf 3506487)) (node (lf 10330428900450345598996) (lf 7896134315035445444742) (lf 59930565189677) (lf 3391845)) (node (lf 87046200935750735069642768) (lf 1728595) (lf 16712130743) (lf 1105999)) (node (lf 132504104607919) (lf 6376087579) (lf 16175079617) (lf 16912449580))) (node (node (node (lf 1187857) (lf 139652204838996) (lf 1187857) (lf 1187857)) (lf 106115691405495) (lf 61029808365639) (lf 3547567)) (node (lf 10404368998033204142098) (lf 128107668906181) (lf 69826572574823) (lf 3342703)) (node (lf 1368103) (lf 12544200348022960848916) (lf 2056315) (lf 16912539772)) (node (lf 34638441930803) (lf 68725987057749) (lf 3416479) (lf 105565599039546))) (node (node (node (lf 1220629) (lf 16643981412) (lf 1220629) (lf 1220629)) (lf 4362543153) (lf 66527500755045) (lf 3260747)) (node (lf 990879889489035404) (lf 1053962173398220994) (lf 62129856913457) (lf 3506553)) (node (lf 58827026571307) (lf 119311441649815) (lf 2072701) (lf 138548666662936)) (node (lf 855784546461073558) (lf 121510330736797) (lf 3195157) (lf 116561118134336))))) (node (node (node (node (node (lf 286725) (lf 131954281152576) (lf 286725) (lf 286725)) (lf 9076653868811560468630) (lf 69825498701915) (lf 3277079)) (node (node (lf 46731190509573) (lf 138553901154406) (lf 46731190509573) (lf 46731190509573)) (lf 106115624206496) (lf 66528037642341) (lf 3342673)) (node (lf 6375596059) (lf 6241755205) (lf 13577312605488510795824) (lf 3391869)) (node (lf 7315267629) (lf 9076798002144061472918) (lf 69827243663455) (lf 105563585773596))) (node (node (node (lf 1368199) (lf 16107724912) (lf 1368199) (lf 1368199)) (lf 8389140539) (lf 1585320401457348688) (lf 3227943)) (node (lf 84023517546408279781031942) (lf 97926090784102505085681668) (lf 7181459499) (lf 3342685)) (node (lf 53328528793625) (lf 1712209) (lf 2023603) (lf 12214255623)) (node (lf 35737416622125) (lf 136904298930377) (lf 17114734785) (lf 548908))) (node (node (node (lf 13691486349) (lf 819279) (lf 13691486349) (lf 13691486349)) (lf 35738356211743) (lf 57731139264581) (lf 3277117)) (node (lf 119307280507029) (lf 57729796874311) (lf 68727060930637) (lf 3408231)) (node (lf 106113677893785) (lf 5839151123) (lf 16577781943) (lf 14362402902)) (node (lf 1080969475564880016) (lf 14967070931) (lf 1144050660901912768) (lf 13087719478))) (node (node (node (lf 3288473609) (lf 136353804124246) (lf 3288473609) (lf 3288473609)) (lf 106115691372703) (lf 13208364209916567371814) (lf 3211591)) (node (lf 1286173) (lf 745549) (lf 69826438324271) (lf 3482023)) (node (lf 12282355879) (lf 972894631594852500) (lf 8523833451) (lf 102264782405656)) (node (lf 31339772698647) (lf 68725718556749) (lf 3178761) (lf 116560715481146)))) (node (node (node (node (lf 872488965) (lf 13423370312) (lf 872488965) (lf 872488965)) (lf 66524816023577) (lf 69825364451415) (lf 3490073)) (node (node (lf 117108525703317) (lf 139654083887216) (lf 117108525703317) (lf 117108525703317)) (lf 680003) (lf 13282160193960349040712) (lf 3473749)) (node (lf 86441664369572614550798358) (lf 14832738501) (lf 16175194289) (lf 3506557)) (node (lf 7449485359) (lf 136903762043093) (lf 1720444884832075838) (lf 13892812828))) (node (node (node (lf 40133315338245) (lf 17047249022) (lf 40133315338245) (lf 40133315338245)) (lf 4362444829) (lf 1585320401323032608) (lf 3391789)) (node (lf 819742003801809030) (lf 116561924366530) (lf 16040943843) (lf 3375457)) (node (lf 53328528777233) (lf 62128917192777) (lf 1859795) (lf 12885426183)) (node (lf 62126769446957) (lf 9150593986187843240136) (lf 16980582593) (lf 14227767340))) (node (node (node (lf 9961593105864873607174) (lf 117661971955796) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638576148527) (lf 1603340847750594628) (lf 3350935)) (node (lf 720660063086346376) (lf 12101532530700077023300) (lf 68726792233005) (lf 3359083)) (node (lf 123708011454617) (lf 981902380739748034) (lf 25233924200) (lf 1106020)) (node (lf 3691405331) (lf 1810525) (lf 3219847) (lf 117659958689846))) (node (node (node (lf 5436219409) (lf 126458870415456) (lf 5436219409) (lf 5436219409)) (lf 9371810785588751483038) (lf 9076870068535266394278) (lf 3342663)) (node (lf 6241361941) (lf 1695949) (lf 140203907735787) (lf 3506547)) (node (lf 1368201) (lf 52232641470535) (lf 16980598971) (lf 116558433779736)) (node (lf 11437260579666835947558) (lf 105181121517887267174711324) (lf 3178765) (lf 131953878499386)))) (node (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (lf 94905178124557991190806554) (lf 140202833862871) (lf 3440925)) (node (lf 1237015) (lf 1728707) (lf 16712081641) (lf 3424599)) (node (lf 12819095707) (lf 663631) (lf 1007667) (lf 3441023)) (node (lf 11879702699) (lf 123709622509721) (lf 9408965512754617893054) (lf 10469802012))) (node (node (node (lf 9740205138888510980100) (lf 13422592072) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1423172670513840156) (lf 6913040483) (lf 3309873)) (node (lf 31337759301653) (lf 98531217785703672605851654) (lf 62129722712165) (lf 3514795)) (node (lf 53330676293657) (lf 132506252353737) (lf 17114800375) (lf 1597575)) (node (lf 11216124835161333678096) (lf 1794139) (lf 16712081633) (lf 15435874348))) (node (node (node (lf 1433735) (lf 131955623329876) (lf 1433735) (lf 1433735)) (lf 69823216672799) (lf 61029942616135) (lf 3473729)) (node (lf 972865490711117960) (lf 12101532530700077006856) (lf 1957999) (lf 3244399)) (node (lf 6644097059) (lf 1531274456545771588) (lf 206716307046456) (lf 16643981319)) (node (lf 12550856883) (lf 68725718605909) (lf 3285391) (lf 136351656640566))) (node (node (node (lf 3422724115) (lf 139653010145376) (lf 3422724115) (lf 3422724115)) (lf 4362592305) (lf 9076870067985174806694) (lf 3162443)) (node (lf 990879889489084564) (lf 1794243) (lf 1974385) (lf 3424633)) (node (lf 1908873) (lf 1540278906820018198) (lf 16846250171) (lf 126454038577176)) (node (lf 11437260579116744491030) (lf 139103322218709) (lf 3260687) (lf 13087801408)))) (node (node (node (node (lf 319495) (lf 819267) (lf 319495) (lf 319495)) (lf 1126004372998013082) (lf 1843297) (lf 3211553)) (node (lf 47832446984211) (lf 55530505183301) (lf 1925227) (lf 3440987)) (node (lf 14966841503) (lf 1712335) (lf 1666398938913718322) (lf 10201653272)) (node (lf 16040452267) (lf 123709622493337) (lf 17114833089) (lf 138548935098396))) (node (node (node (lf 1155085) (lf 138551887888456) (lf 1155085) (lf 1155085)) (lf 35738356244535) (lf 7181459491) (lf 3522871)) (node (lf 10330428896601853558792) (lf 8486430125394151096454) (lf 68726792478765) (lf 3424613)) (node (lf 87046201075363972919820304) (lf 5839167571) (lf 17114783975) (lf 1695879)) (node (lf 12953460881) (lf 6107586587) (lf 1144052860462170336) (lf 17046683692))) (node (node (node (lf 1140957193) (lf 123159664394326) (lf 1140957193) (lf 1140957193)) (lf 106115691405487) (lf 61029808365607) (lf 3178821)) (node (lf 102815008792731) (lf 7969930299079227113608) (lf 62129856897071) (lf 3375473)) (node (lf 56628540137507) (lf 1531274456545656852) (lf 8523849851) (lf 17046757502)) (node (lf 31339772796967) (lf 53332555767837) (lf 3449251) (lf 12482797626))) (node (node (node (lf 46730922074131) (lf 16912449636) (lf 46730922074131) (lf 46730922074131)) (lf 4362543137) (lf 57731273498697) (lf 3293515)) (node (lf 2214846487) (lf 1679437) (lf 62129856716849) (lf 3539321)) (node (lf 58826892337187) (lf 122609976631495) (lf 68727732019293) (lf 139648178307096)) (node (lf 1107989974220161190) (lf 139103053717661) (lf 3227925) (lf 117660629778496))))) (node (node (node (node (node (lf 548869) (lf 138551351017536) (lf 548869) (lf 548869)) (lf 35737953558553) (lf 69825498701911) (lf 3326231)) (node (node (lf 10182728842672787832836) (lf 139653412798566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1597507) (lf 62129454227529) (lf 3375445)) (node (lf 4228112407) (lf 7315628109) (lf 13577312605488242360368) (lf 3416479)) (node (lf 11068532859376786292748) (lf 9076798001593970114710) (lf 69827243663423) (lf 10469531676))) (node (node (node (lf 1630343) (lf 16644595832) (lf 1630343) (lf 1630343)) (lf 3959791645) (lf 1585320401457348640) (lf 3260711)) (node (lf 100615985504407) (lf 97926681079912863791333380) (lf 109412288176133265261609002) (lf 3277151)) (node (lf 53330676293663) (lf 53331750395977) (lf 2056419) (lf 12214919222)) (node (lf 62125695688749) (lf 123709622395033) (lf 17114603713) (lf 1597484))) (node (node (node (lf 253969) (lf 15435874383) (lf 253969) (lf 253969)) (lf 69823350956087) (lf 13134568226422340206660) (lf 3326269)) (node (lf 88520954929289) (lf 44535120453641) (lf 68727060930605) (lf 3424615)) (node (lf 123705863938201) (lf 14430150867) (lf 16577650871) (lf 15033171975)) (node (lf 1466419) (lf 14967070875) (lf 1135043461647171776) (lf 109963377180726))) (node (node (node (lf 5435957257) (lf 138552827412566) (lf 5435957257) (lf 5435957257)) (lf 140200686117047) (lf 13208337187768711561254) (lf 3227975)) (node (lf 18143888236565) (lf 876621) (lf 69826438291503) (lf 3506545)) (node (lf 15503646887) (lf 990909030104334484) (lf 8523833435) (lf 105563317338136)) (node (lf 34638307680295) (lf 51132995575837) (lf 3211529) (lf 117660227125306)))) (node (node (node (node (lf 1409359877) (lf 1597519) (lf 1409359877) (lf 1409359877)) (lf 1531963) (lf 69825364418591) (lf 3522841)) (node (node (lf 14295441557) (lf 139654889193596) (lf 14295441557) (lf 14295441557)) (lf 811075) (lf 16175145191) (lf 3490133)) (node (lf 10805829787) (lf 13758931085) (lf 8892402629997261095088) (lf 3359103)) (node (lf 4228243495) (lf 119311441764505) (lf 1720444884831944766) (lf 116558702215196))) (node (node (node (lf 40133852209157) (lf 116561655005256) (lf 40133852209157) (lf 40133852209157)) (lf 8389140525) (lf 15101321425) (lf 3440941)) (node (lf 963857191877664902) (lf 1630279) (lf 16040943787) (lf 3408225)) (node (lf 53330676293661) (lf 53331750363153) (lf 1859763) (lf 12886007872)) (node (lf 62125695672337) (lf 9150593986187843240088) (lf 16980517089) (lf 14362001452))) (node (node (node (lf 1187975) (lf 123159530176596) (lf 1187975) (lf 1187975)) (lf 69823216705591) (lf 1603340847951945796) (lf 3375425)) (node (lf 7969714099905612644488) (lf 12101424440460528091144) (lf 110016824881924623630630988) (lf 3195245)) (node (lf 8264866511433774596240) (lf 1744981) (lf 206716307046456) (lf 15435874311)) (node (lf 3959840803) (lf 53332555817045) (lf 3227907) (lf 123157516910646))) (node (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9371810785588483047582) (lf 8781695141208057757862) (lf 3408201)) (node (lf 6241361933) (lf 1679555) (lf 140203907735783) (lf 3252619)) (node (lf 1908903) (lf 47834326425623) (lf 17114816747) (lf 117657945423896)) (node (lf 11437260579666835947542) (lf 139103053766869) (lf 3162383) (lf 138550948364346)))) (node (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 855786745484361882) (lf 140202699612375) (lf 3522845)) (node (lf 30238247673875) (lf 1859779) (lf 16175145161) (lf 3490135)) (node (lf 14966579355) (lf 647239) (lf 811091) (lf 3506559)) (node (lf 12819243183) (lf 136903762043081) (lf 17114833145) (lf 126454307012636))) (node (node (node (lf 10268844169) (lf 126457259802696) (lf 10268844169) (lf 10268844169)) (lf 1423205656265441308) (lf 7181475939) (lf 3359031)) (node (lf 31338296188951) (lf 98531217821735768159698950) (lf 68727060930667) (lf 3195235)) (node (lf 53330676293649) (lf 8855446076609906966728) (lf 16712130791) (lf 13422362631)) (node (lf 12953460911) (lf 6376104027) (lf 16712081601) (lf 16107044908))) (node (node (node (lf 1433759) (lf 136353669906516) (lf 1433759) (lf 1433759)) (lf 96114251527134608856825886) (lf 61029942616103) (lf 3506497)) (node (lf 1269787) (lf 128107668906183) (lf 62129856929895) (lf 3285391)) (node (lf 6644129827) (lf 1531274456545771540) (lf 16712016089) (lf 16644104312)) (node (lf 1458324) (lf 51133398294557) (lf 3326211) (lf 138550679928886))) (node (node (node (lf 5570207763) (lf 15435874404) (lf 5570207763) (lf 5570207763)) (lf 4362592289) (lf 1908841) (lf 3195211)) (node (lf 990879889489084556) (lf 1925315) (lf 62129856946281) (lf 3449251)) (node (lf 127555161342088) (lf 1540282755446259734) (lf 16846119099) (lf 131951596797976)) (node (lf 105015642841255) (lf 123709890928797) (lf 3293455) (lf 109964048269376)))) (node (node (node (node (lf 581639) (lf 1597540) (lf 581639) (lf 581639)) (lf 1126002723126591642) (lf 53332690051153) (lf 3359011)) (node (lf 47832447049751) (lf 55531042054213) (lf 7449976939) (lf 3178845)) (node (lf 1318945) (lf 1695943) (lf 2056439) (lf 10470088732)) (node (lf 12819226791) (lf 136903762026697) (lf 17114800369) (lf 12214255660))) (node (node (node (lf 24740152582149) (lf 14227767375) (lf 24740152582149) (lf 24740152582149)) (lf 35738356244527) (lf 106993846205060452603936802) (lf 3522875)) (node (lf 10330428900450345598984) (lf 8486466157489704943750) (lf 68727060930661) (lf 3457381)) (node (lf 88521357631641) (lf 6107603027) (lf 17114783959) (lf 14227767303)) (node (lf 16174817457) (lf 104576584825608357357961242) (lf 1144052860462170304) (lf 102266795671606))) (node (node (node (lf 2214731789) (lf 14362116182) (lf 2214731789) (lf 2214731789)) (lf 106115691405471) (lf 56631493189671) (lf 3195205)) (node (lf 120409073885339) (lf 8560226109437932765320) (lf 69826572574767) (lf 3408241)) (node (lf 56628540203047) (lf 121510599237781) (lf 8389615723) (lf 85772107743256)) (node (lf 31339772796951) (lf 68725987057741) (lf 3514795) (lf 13087752250))) (node (node (node (lf 46731190509587) (lf 17046683748) (lf 46731190509587) (lf 46731190509587)) (lf 11806208975238511067168) (lf 66528037642343) (lf 3342667)) (node (lf 4228128799) (lf 5436448837) (lf 62129722499121) (lf 3187075)) (node (lf 10994520702001000833058) (lf 9076798002144061571270) (lf 1711436586065690716) (lf 10469343260)) (node (lf 1107989974220161174) (lf 139103053652125) (lf 3277077) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p2226074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97e26d8500821f151c0ff40a185720e1a016c77b005708bc3b04001805600043b440078cee0baa000c001012a018c016805b001e00440068029000e028404580cd028a2452050c80d11ee028438f872f0e8223fc12f8748814323dc0508905021e097e48683dd04bd028640d83a70506002a003c02d101a09c4003854b012a003c008802911ee028404580d107320ef43a0874512461a242ed81d70de607444488550877b022c068839911ee2414045800b1032248c34485db03ae1bcc0e8855104121f121ddc2210fdd0ee6439822f0f610d6e0e881d6814300a404a88f700ce018c007801101420e9c1ad8949021d0d6e38f874112221d22176c54103fd0286014809511ee016c17680a10e3e08b439140a18142043e3c4800a8143034c111823100160bd43ef882b03a615b408780e101410bb640882ec85071fd447f8931092e246212fc61501e1066e12e825e8223101c2c7410f821e028610d821f0222066a003c02d0052203404a800712250126219844a800f23dc1d584991262209c4a28950800714b41b1400180561da4016880d012a00a401682830852257404580cd028a152c4af800103b2082444887f5001500064b180950052257404580d1073223dc008802d00c6019c14184290056012402380070006000405086010c0a17342ea86110cd2036c1de83bb07721ab435785e30bb61a4434486bb06b621341b882b5127223e24b1c0950052257404580cd028e25863a4881b9036002a4afc095005223dc01682830852257c40ac8150e82002a4afc35b127e1a224aec2830f1b1e2438f800a885310a404580d1101a0eac48944298f121c7c3c6878b0f360eac24c88f712a10ee61dd83b908510d6e141802b008e003c00880030002248c05186010b9a184406d83bd07720d6a4adc3db0859256624c895292af059402c49558746023406849538a7615620cdc19b00b125462ac89470615253e36b866885db0bb418e831f055a0b724a6c22d0f61252e15c85430705252600588151222206a4a3c5370a720afa49dc93b0615251639a80270e721d5c47b83ab06150a0e4a08282928708b43dc4941845a1e9a30ac68b0dee1852141c02b05061da249fc5db0de6154249ec51f04351c2e372870a92770b8c17082a9067124e621a847b089524de1328284926b002c498c29105260b8212fc25f00b10a0e1418930921f05944878263126714941014931805a2032141c0d7012a019c0328063005a016c0078011001a00a4141492f8d76176c496c6f30a9924ae088805892330a4414982ef10220ce416e490f84c607ea484c1b702ca05da413c31d063e0b8a141c283104d185e2f08616904f209c3d148a991521aea480c1b700b1209e47f87b11222243a412c6df0c5f1c1c35d428392020a0c24b84991232209441382330c5e20ac0bc822712121f7a48cc91900161d4c119862f0eb605e411389090e5524663ab800a85070a0c148829305de20443fa82e105be08cc1d3882b0b620ce2141c9010506002c012872f02ee24642618485089e24a635d85db0dbe1422141c00b004a1cbc1418756920323dc480891110a1249e1a4836286170b8c170830b0559244648683dd1221249621685dd8bba1ac2491c33d06b1248632988b98bba1bd42a84659890a09fc45c8658923f0ae4238491d8e021842316c7070c59246e28b835885070a0c0bb4919837e245a317c4c3090a18ba48bc753104a002a48ac7f50e5e002a489c757104e002a141c3ab0506034a317c44f0c5e061a488c42d11cf239c344481f8e9a207c005490f8f5223dc3d647a78f4e1c8c00548bd917a1aea486c3dd06b9242e45786f28ed31da438e800a921315b40e9821e920f11ec2a74905902a002a19ac33505c521063a0884100b120364068739001518be31786bd8dee1af2481c7df0e56002a480c86b12020e9c06949019002053443548ff874e23f60a680d291f706fc0bb48f990a223de04783a101a121961d5839910c9189e36b862691eb1c3c35648f3822e0382478c52503ad18de127858e8c1318dc388860889af137426b88ef809a0bac2f887010ced23b60fe8201023202ba1fbc3f706c523ae32b86b38d6a1aca474c70511cf1c1c35748e5868e0e0a36ec70f0db91b1e37b86c68c7b178431e48e38f1623861ee88df825e109a387c7110e1d237636386f70e29236e0e881fe91b315b429948d78dee1bd246ac4650d861bc2469c4db0a0523462038426919f10042c548cd87fa1602465c7150c731bdc31c48c983a2059c0fe847108e611040d084f2918f0dcc462c71511871bdc34a48c1868e0dfa374c6e90a390fa619e83e906ad22fe02680350bde1bfc2f2466d88ca14640f845f98cda176602685d90bf122f62ed86f30a9d22ee1f184269173154c2f086fc8d1f0e6c41845df8bbe1a3a45bc7070e091b0e38886c2916b1c4431b45d1801201342e587010be1173e00485d10b9d22ce37286be9163178432c48af8e0e1a22456c00905d6173c37786788baf00242ec85d691571c14454c7070de5229e02681b30bde1bfc31948a5891e059c0bb48a38fc21fa43f2829f06a90bde17b800a9143026c1ba489f813e1024122889d86e6146c0f7489b86520f84216489987a6100c21348978fa211fc3e94895912621dc23f88789127121423d888091231c9c39782090ead) (ReplayFast.packedGroup 6 0x272619f83cf06ad271e36e8502938b1dfc3d887af067a25e24e1c01b003202f24e0c2490496174a2e4c3330b921a02337c62f0cdd26fe2b48241022126f60fe8201023202ba4ddc13502521e4a4cac44912ff2094281497981020f741ab49478ad2044249ec569103124ee2c588c506e1232614f844a90570f3c1ec867e90470cbc19387c49033136c2c648118ba6203e33382b48f8b101420588ee8e7b25fc1c3473586820d5a398c5ad0b2e2022388c4c312311c1e02686d909d11c0619488ee8bf316b42d587fe856f0c5c2fc82b68dff1bb43bf82210f051bbe29b853910c11bb6111822d0f411bae29483628dcb176435546e3850e174634d85d08daf15cc10c46cf8a4a24f2366c52906c91b2e298836688df11bc29084728d6f0a441b346b58a8a2322005c75b00151aa639386b48d431d1435446698ea21a8218fc31f0cd10bee39e82fa8d371cec34d464d802e1932149c02705250a1e399828686730c7c19c42bf863e0afa15dc31f05750af618f82bc8d3b1cf434e42b7862e0ada15ac31705690ace18b82b2856f0a2c15b42b585160ad2159c28b05650bee39a82fa801720ac00546b58f8a002a354c81900151a86411800a8d3b2044005469b901e002a326c73100150bd617a800a85270a4c0054287850e002a14ac29500150bbe177800a85230a440054297852e002a323c64d0c8d181e32686068bd719342f542eb8d520baa026c6a9009919ae354866a80131b5c00446978dde1b2a312c6ef0c49180e37786028bfb1bbc2fe46678dde199a21fc701087d001e38080068b971c042e5467d8e021b3a331c7010d41197e380865e8c831c0432045fb8e0217ea2f7c6ff0bdd196e37f866282b3196c0ac410d8cb60432318c65b0c61187e383861e8ce71ad434b46718d6a19ca2f9c6e50be5188e37286e28c431b9433844a78e22129a30cc7110c3117de38885f68a3b1bb428e461f8dd61472253c6cd094d10fe35b843e877f1a741df46198d360efa175c67d05d5056631181588bef187c0ac45f38c420562086c619021901362fb804c8bdf17bc02645d38be60132004c5d3001124c6498893a8cef006c4bc44a9863619da191c32309510c2e498830a917f006445f48db892e265235dc47b0d7519a61498668850707241414161803a05820b1c01d02c510fe147843e86670c5419942a785120a9a274c31b09d113ae18d84ea88270c64209441186321042152c289054900d600c80348067006401942b7803e0ada15ac01f05690ace00f82b2814b006c05240a38036028a278c53b11b50ce61498946863b0c7419c4337863a0cda057c023015d02b601180ac88370c8c27843218642106a1a6c29506990aae14882aa89e70c8c2794443852e110a20cc32108310afe14982be85770a4c15d42bd85260af24cbc19d132d178e19085e29373136c21a846488d7150c15c846a936f0cf404d837285c30ae4170421d843a01322e5c5cb00111c161ed87048c7f196c31f49b58aba1c16382857e8dd31c4437449b38aea086233bc2eb09d219dc38086d293631c3c37840ab8a8e02ac0ff47e3804600943ae854104091cae3f1872a915722ac2bf49af81c2086a207c40f081a23ba4d6c35106a90e161c2804c9357109416183708ceb1d1420083808c3714941c34139809a04e41c2c5ef0dfe186a1c0c3810a460e122fac2570cea013210ec6d70be9085e10e852b042d1fc611d898f0eba066c3f842ad85220ab24c5c33d131615421a8c51706a2112a4d4c33d06ad255e0ff81fd014e255a4d3c47f0a992696249846a919f135446749a384ca098c02c4901837a24024d0c0a901a5267e34886f080df00dc037499d8a260d524cdc33d06e9266626484c710f11cae3958058932f12bc0c049958382264e01c817693230d0c2018370931f15742c746618dde19824c6c4850a991bde01d81768deb1bd437b86e08c3b04e432f87010c3917a637785e89317242c1aa4695884e17762ee869493130e0c1c2834b0835261e1b38369068e0ec233fc67f05d5261611787bc93070f34259858093030e7c4b9493f87fa0d8a306c60d0d6a1bec2a8492b840207fc0cf892a8e0b24fc382497f8a5a11d2492c9250de90b8601d82e092fb0f6c1ab497b8a260d5a4bcc099012e17424a8c29f12a125de200838692eb0e5c4b9c4990ab11c2e04d81ee8c1f183c22346bf8afe183e38586be8c171bdc30545e18bc2183a2f8c5f1009925c6158896f886a118a4b6c08f03ad25ae04881d6822f045c07149698de215424b3c16703f925962b5882d905a1d7400549638a9a22a435d48eb91d610b233cc67905d5257e29581d692bb01ec0eb4951886a111a4a4c0a9070525161d585589237108405d4919853e121c2274911826a02ea482c91b089523fe14f835c91f308ec0fe467b80f603ea2eac2eb0baa19ea47bc4c3030d206e2aa80bb0df61ad430647f583a208023efc0a904011e2600d801d03e11a4638886908e830f0c07046758bea1b5c32541c3814e01620dcc1b900b106ee0e181bb00b117262e4867505d51c7e26d84070b211aee21a84488d1706c4344c3310a1119a615f8493057512a625484f30342067410c461580ca018c13f4611893e128422345e3822e0f1c20d45db867a0dca2e6c5150b1d10a638483bd8dee1a2a141c24f03dd09a606e82690435)) (q (ReplayFast.packedGroup 6 0x136c35c86c30dd207742c9450d8efa0e941cb8a0b1506081c28685a90fad2a0e0058a818b5a245253fc5f910e51436103850c8fb3202410387d894171a844b088dd04f6245246ec33d0af60d3c2d185b714fa240c0e981d700f625f441688dd14161f4a53ec2290f4d29ee010802502ed23761de87090d0e0f6c2ae88e90afe06143d7477d91ba1df413d85a30ecd2376541877b0aba23743b689810a6e14e43ba876f14f61c4c53e87710b7216d45404a7d8222283413c84db0ece16dc3bb4a7b91ba1db44c085370eea2a0c3bd862f04f61d9c2db87770ee629e625f8a8491bb29e43b08a7d0ec62a0c3bd8a7f0ece16e43b883db14f61574263857f0e061c3c46e4a8793e217c4205858e950b10d423c844891bb160c4b985370a721dd446e81e1103129f653e877b150716b42d48a818ece1ddc53fc1ad0ec129f629d89810eda12642ac8a7b874a0e5c3b8876f07b613e453cca790eed288e511842691d3101c348870f0bb6078c08844f98aba101c27c44fd8aba101c1ed84f994f6283427e84f911d129ee3898717116e1acc2bf84ff084929e62db827b0ecd29de2d185b7111929d63ff85b710dd29ce2ae840707b6044447a8713017222bc4d44a718ff616dc42a4a6f87ba23d2536ca6d0ab1282e50584c70f3d29b61d285c294171f343e787d70f9615741ed8a0b0afd1b2620384db0b261b2436386730e2a287c1b941f58392093c0fa48dd8ece1df43b787750ee616e42db85ad0ee21ddc3bd84db0aba283446e8593886a11e4232450d8f3e06b43e944698a7614e43e682070edd044e38084fd094d02be08980ae85af11b416b84748883059c2488469088225142868176888314bc22081fd0b2613ca521c16709222934236837b0a5e08024a2c02102ce124423885270a5e277a476c4910ab2059c0e88201004623b41bd8a4291db059c0e882010046124447689450576290e2388a218a4e277a501c1d30435239e4738424926714dc52141fb926607ea49dc2b1080e28842888517127527ce1048551048e280a239c54309260ae423943cb8676144c4f983ca94d725ec2bf4a6986b2145c2234a618a3229842a943d387a610142134a67865a10924fec43713f9080e0de81b713460164053820294cb02a42a3838f11c9298e1e98405084905a62a2816894c322a422444d3814e034a1ffc3ff09a61602188c5b10fd903ce07a80f30622010a52fc06700c610aa45ec8bd0d750e361c6855894bb0f6c21348f58b1e23d421343f781220fda52dc07d0106172a4e3c81909b6271a337c53912e90b36223866f0599296611d811f050917762ee842494af102420188ee94ab111c288857e94a7137c26c88ee94a30cb4240825e949f04ac45d4a4d892211ca511ca230d5d256e25f832d12a2256c35986c093571acc4d5835491d315fc47484248bbb17741b8496f88f2136c4b749b988f226e24b8c4db12e1292e15a899094931444455c8ab0a9905c6104854e823705c406940ad87060dfc08d80ac9453206428884628c7713f438085650b1918e631d86390ce61c545144a4787020e0c4c48531023a02aa463c1fd040208ec04a88c70b2129162f785ed0081290e248855891830cb4215450584fe2304282429b87b20a6c34f88e791ce0d5251cc5651471290619e8370947f17340f649d5849206a413f44b5896a275251ec34706c128ee26d88190b2215943e24a398ace23ba51bc29d059928d62f88641047128ce04581d69463145c2314a2f87de0d8a380c3310e0128b604d870b0a360dca515c517089928a61b985130221289e1578376944b130c2814a23915e0d5a510c4630d921b1c339871506e2287e2898a0c943b22bc34948a3867a0d3c4514a1b825602ea507c225141d23063118654838314e41c688c0833306640c041b9838206e250cc29905b923e60ad88f8942f0acc50ac6670cf12696292852f13491b36366830d0dd5070e28a858c82d3268c0fe81ff02d2070a509c343068a22b2508c1cb039a172a34ac695136d1b762c586dd0a01283e11787a0941b101c2c54a0b8e120ef41ed895d13512826223851706a9281e198813312b5135e284850306620ca426b4a0587b60cf4203897d06e602cc21348cb849e07244a388cb0e15280e4d8858e8c0f181c35541cf839e10e430f4a018a2e119a4ffc0830b9d27f633c84390b9d27ee00389f113b223ba4fcc24f0b191b4617586d089cb13942c649f789b21632176c26705d927d61f284c5898a15fa422c28d05120d523c4c7890e491d2e422881d0e9623ba050c5430141275e35d89cd09d513064e689d70982001a4f9c4010b1d27c612a82530be1276e092810710350fae2ea83ea8f87276c0e487c293df0f3c21349ed8036006405f49eb8b36166443749e9862a0c6c28349e786020bfc1ae49e58db213aa4efc295052e14ca351c315063210aa34fc32907b210922eac357060a0d621f5c5d50d460faa208c9df0bde087434f86a708220cf44918357060a0faa075c0eb06ad278e4ef841093c30a3414483588213048c08480ba93bf0cfc1db83568c330cfc1e784050c31040607f81010b1d04f61c2813c93bb0c6c18c858a93b70a3414786e884a315a412889d989be16324ebc9cd089e0a8400349d5898219e24e9c1d111d9274626d858a939f10ac27e8590939b12d44e5c4370891) (ReplayFast.packedGroup 6 0x21aa1c9c3a507260aea544c107017525fe4bf8a8495071c4c2c64a7f8aea15cc2794a7b8a761f7a404c8a90d7520162ae81108fff1ffc40287f7101224ec4014a77897e113a53ac24f03d929ce0e981d68e6b01f439a46d784c21b5a4bfc4db12fd29c619d83568a4314842314a6d87b622aa07bc29f14d1037e06f80f694af06fc14249b38b1e064c2c545798aee037c10d44ab895626ca1c2c9df05ee0bd42bc413b870a04ea304c0bf0c1207ca31dc3150c75097628f825c8a430a2c29048dd892223724fdc025004e11ba4eec9dd13f5044e18a811288230c64208437f8a860dfa26bc9e909ad256e240895a84bb149412e48238632208a529c31b14a51c0618a870092630c6452b440f8632103a371c64d0dc51f1618c87c4904f209c498452186321482509c28d142524ae3ec892a92e311e44b8495188fa25424a4c5471291293629b8a4c8c33159c30c42b7803e0ada521c091102928c604587688d83074c481431f804e0c7a19cc02706710afe01382be857b009c15e45df85620cf421a847d053e112c35c86c10d2219c42ef837505a20d6404a8029144701ec0684a1b8136286a29ac535105913fe41a893b10bd044e27f811284bb1b3c10f825d0301287624082b1142f1a443618a3106e9247e12d81d503f902ae2a380ae8073124c2a28167057200e423881bd036e02aa01cc167092600e448f4521880e101450b40398a5e14840b384930071282e0b582849407156c2c04a018986069c28140ab8a5e02aa15dc027057502ae4d180ab00b1274e1e685809333088448149958ada160249dc48109b624ea4c2c4f9122925d6116879e871b14e41c6494784621e323e0c5a90f82002a476c22f0f651f0627a850d0f81232623e84351191237629d8a430ab1233e19781370859223e197842a83cb0794233488d880e044428983708233080408c81fc823b04741c348878aba162a28ec3750ce61472439c34d0a6521a633986c0861b0d941b1830d05551f66011802504011f5e48a87cd8a1a002a235c47d086a0a7c35e844a88d328041ba43b982ce080201cca7b03fa05dc01c89a286ff0ae423588cf06fd09e612484e70b19077619e812f07ba288a05bc76903ba1f3424c83b912a60e9429d898103ba02dc33784690ffa1fec13c87fe88d312641dc853b0b5a254c1d289810cde2054234800a87730ee40ee87cd922a1dc62d1882c87730ee43b887cd130220523e6c52503ae205404887bd8f1a1df611987a68ee30ee42bd858303ba02dc27a866f09321dc43fe8a6d016a14dc50587fe8ee319bc2dc846992c21a8405ac40701690ee60ee8a82840f093c4a341dd816e077410383b908d214ec354446993021f2c476885308d221642cb885b0f5a136c428843508f2130c4ca4469930211a2364c9970b290ee633786a1077214342cb800a8a1b08bc3d343b9840e0ee4286853b0f9e16ac3cf822f0fad14364b983a512c10ee641680b709f209e60e8853b103e1b1c4768668817315b450140b784f21f0205ac33d016a02e405b87d912f909e613c86c9077208bc3db43b984f21b242cf898484f309e427e800a85b321cc2d4886e84f309e424c857b05b2143410383b90b6a0e944a987d28a1b1ddc2da877085b3101c16c802b026a02d216cc02b040e0b64234c22f0f590b6624c839f12a608bc3cf40b587b602d213cc66f0ede143416c866f10c616a413c886685b3081c23489750f9909e629d89750a1a08bc3d741dd8efa077429d897505b209e413d850c84f309e413d88688d931b242d4859f111d1b264458597111909e613c84fd8b52245a05ac4270d5a1abc34888af0bb602d44d442798932254c29d8981074a13f400586c904f21f02398c8590b522152364ca7304f629c227ec27b14e90b6624c81dd12a60e9429d897503a226040d18a7b09ea0b6427e86c9128a29ac44387310b06170c3de86c70bf206b43d847bd8ffa06b43d746c7867a1b1a398c7bd035a1cc440347bd8f76165c3de46c7880e1b1c26d815b118d221e3fd81ad0f591b260e8853b04e2168c2d689d314fe223c43e8867110a056c36344fd8346077416c849912a60e9429d8975130229ec50e85a313a6056c364887f10d6214427e885e8d93168c0d182d90932254c1d2853b12ea07444c086c9110e216c42786c71099221e44383db12c1221e4cc88dc8d93168c0d188870d9221b427e8860943b251450e8a6b900606b43da4a1d94f21b042ef827b0ff61ff43ff833d12fa266603d835a928b20040d687b291bb12fc53c86c10d7a177c3848a6a8d9314ec4c082d910a51b1e26d85930d921b1c04a871503fe08ec38f42d9893214ec2ac816702ee0b644a2487590ea16dc2d6888a90eb20142d4880690d329dc404859f10091f6650e85da8a1b1ff42db886283bb1df40ee84f9840e1aa20eec1dd0932068c53d8a8309f216e448a44f989f20e7c40a44f98ab2148c29a853912c21a8440a850d079a20b427c87c1922a16dc48b450d85220d820eec77d093214342ac85350a6e14e413d8a8314161f042db87d911ba07743e747d98a7214d4377885d10be1ebc434886307b629e44cc855d0d7d07763e0833d11ba29d4436886b03ba21d23e0c7ff0ffa1f0440087a30fb20f6c264855d0afe23a43814a0b8b7216d43fe87c110021f644018805067a07762ae843514f2))) (q (q (ReplayFast.packedGroup 6 0x204c08c865b051a124c14986b4851b25840e8854502ce046432d87f705761ad423b87f5012a244c350852f111d034604780d100460a54148836483bb0314414828d0a8e258415f830b08ee1a84489854d102a1bc434884070bb60254068808b03b90a3641480c50fd60afc46f89610d42101c146888310ee214c44088e313190a3620381d110f60a3442b8855134e164c378428d83a21b1c44488950a9a1bc437d870f0d6626fc14687ed1586222a43dc1d110f6214443c8895067a136c4d388c70de2056c47cc6c30e1e119428889d091bf125c1854829818a20a446f896091c71bec35988e111f1237e2a3893f080e237c441887710a620dc24488e291bf20d446f847b08fa20ea46fc8df03fd25c60a880d283ff101c0e8883b105e153437886fb0d66238451981fe927f151c350482992c2031415e87f9105123e654e879690531a844898669103e20a440648e3853e153437886f30d2222bc2ed8923012a288a46fc5df102920d643d885f102e20d20dcc4950371230e54d83728fff120c15887fe8a5f101c348870f06e6144c29741ff8f162b3424181fe837306e40bb48758042034240bc483102d20fe046893e905311ec40bc2b1080e1ffe3ff854c9027008c012805300aa2ad4556826c8fff07fc37847a98f521ed23fec78f0f2e204c3cc41ff8d222a5c0ff471f857a1ffc40187fc8b27136c361870f0b2623e438f48138d8e1e52401c53b0ff302a452347a98f5e1ea449d87b68fef15143f5c0a90526291a1e4c3c9069913c6036842a819710144f740c5905a03144b040c9892a21ac4b8886e818b03241d183ab019602c43f58407018a1fe439688030fee1fec49d82b1067a285443a86930d22230c2ae83db115e1ab438a8816818b101c0e881d70a7607443ec83a301160314278823b102a277c3c6855b14dd1fae1cd86a0851b101c146475992762152233c93b122d0e961d28878819303244b041ff8e1e119a064c9150196032401180a9018a244c0ff83a1153a1a8420381dc83ff0eb435081ff153a101c2a688df0d661bea064c913019603243ac83a10fd621842038a9d03b91fae06487eb080e1a823f5c3a10fd6153423d8a9d03ba217a3f5c6fb0d662a743f581dd86b601ec3c681dd10291fae42688e10f211d6606481d112da0eb20ffc1ff106e122443b41ff890611ec41a40c983a2032c2a3838f07321f640ff82bd01921d642008295070d1d6611d875910a620bc3c784830a9a204c39f883f0de22b3c38783e30b1e21642b48ac30fc91d663ac8797025e0f7447a855d0ad2221456187ea8eb31d6438b87150d66235c2a6848311c51d662c785690eb22b0c48147598b220c6c4c788290eb220f43ce848307ba2b3c2a640c983a2022c06444678d221b0c1b885130a2e163c558846691bf1adc3c683cd11bd1ade14a86b695af176c56ac99f0aa1065e0cb817684f31ab435886910e1e235c1b8859108aa153208ec58d04f213843e240c98152151c3ec81ff040203240cf80cd006e0a5408e805881d703ac2134817884e03ac40b4a6f825e29ba4d5c551136226aa569c1d7011e2052541c43b09c2187c541428d87b60a32568c79b07461e3a40bc9b3084e1094080806b02710a364c78277084d0a2e145828d102e101c1b84acf8df61acc46786f10e1e109c212858f0b22049c19384e714712b363cb82b10f152b2e00d801f06ed2b264cf8372958f180c4e040cb8a8a07443ec81670fea07f408c80a90196196c14b831f03420bdc2794ac5852e068418f4ac383a21f642b689de911f1bc42a6452f880e059c2a281110b1608ec26a81fd0a5e0c7a352c12d111d0ba635286db07da0ba4274466b8cd618a2560c42706020f3c0034a15880e2902408c3171021223638786910516223440b47438036007c4cd8742935b1bec35986f10e1e1a442038111111a262c21285650ace0ad417f8a1493571e444df878291ff0a7c31788af135a23fa495c127084d050e19e87130e2e22bc33989aa819303240a1892a8407059c1014a7b80f603320a0c14b0282016232ec32d053e239a32dc1b9114911b620c859488630ad432d865c82370ea449980a90cde254c15e8949070214c4218811b14f50c7e23a831f08d92afe2978167052611c255dcabb10f2122441c4abd84d607541024abb8916121441a4ab9856e0b4255bc023004e0e0a55ac023004a07ea4a8c86b12a221b2559c107017d2ac60ad869d847607ea01cc69d0071240634e890084071a741014a478d3a291a0b4c69d02d106e634e81b893471a744d147f18d3a1fc24abc69d12ad24ae34e892a93131a744c441bb8d3a06ea0cdc69d03351ad634e86b480b31a7402c48b39166111a180c427060210aa557c3fd0f192ab60ea82009557220c24a88808c73101c31c482592a2209428041c5838a05da4c1c98308592aa6105870a954f07440fe4aa5896e2772551c23b0d9d1afe25f86be82e312140b840e981da03a421340ab83fa02ac0fd4aa1828a0a1254fc4b3030d03ae07480ea953b022c1ad4a9b8a26274254cc1d312d510a614f84bf06aa10a42bf4a97812a0dda54ac18104312a4e0e98a32952304dc2ec4a8f853e24e253ac1c914e92a361b784669517101c0888a59084d1afe1ed86bf12a122f623d88bc925324bc224473d8a861cf227fc487065a24a21d2c87709fe) (ReplayFast.packedGroup 6 0xf642f584f50bee163c2c6840b031a229c30a80c100f6020c03e835312be12a63d285810f6612cc4fe844c823b1a1409a85510dfa22c413f86f10e1e0c64379862f03660f3c1ec85eb09ea039403882c107661fb42c28185034a12a4205841f0fea047415bc28f0d1904762c6840708160c6408e88ef056e128440f829f09120b323fac5110d1a28e2254c5510de21c3c379862f09ea163c28884a90d1b0a24226881c89531544378870f0b1e15942ad859106320f3c1ec84a90d1a207a3f6c1350aa21bf4458827f0de21c3c18c86fb0ce217841ec85eb0bee163c088858d0802102c20f818d114e185406080bf06a6025416a82cf09120abc1c0885e8bef15ec3d28754836706cc3fa871483671a143f687f703661fd432941b3826a17ac27a8913030701b409a827f084e101c21682d901960c642a886f10dfa1bcc2f088af0e6a211427282e705fe279c1aa80830a36144c28b858d031a06cc2e9871f117e060c30185cf017e17dc0ae80a48fef1ac43fac8d70aa2244a3f6c9130aa21bcc043881e8eab15a42b2856704721a0e323867e8c1b1a8c215858f06661594560868289cb0ccc3418681000e17bc2b284e48bd71d5430689ec80270d7400985ea8c6b09fc0d8863489a31544379862f0de21c3c2bd86bb09a212cc501858e8d0b01c43b445eb86ba10b4060806713ce0b2419980350bd61a122f3c58d0bce163a3f5ca5f017d037e1f980de8f770a841ae46c787b20ca421646c594a61b1c362863a8e63136c51d85910d8b06a420f85048c6b275413f86c70816273a2f3c40b14a5172e2e585e7006914760d9858c80e301c4416447d89b61b0c3878a288693144c2ea8a3880e301c44b041e5856211f421a861f0a3a1b140f2407180e22452046c349145d01c6038808d011e17ee0058a73141d0236038808d07ff0e8c068408d80e2023404781d70a62074c41f86fe811b0234038834f044603163608ad2811b0314038838f0d520d3c0468ad104122b4c0e989aa811b1714038808d07fa0e840eb852b0d960ffc155407180e224522d4c3d30e1101c6038800b046216a22acc559092a245a2d4c0710f1a002c5498a0e87a71af41de8a2b06a90a6e11687ba80e3205448a807105260a6c1d582d180761264185429b901a16a43d3881f09fe245a051c40111cd01c640a80711229021e24488fe80e31fac18b80c5048e02c448985510de21bcc45a88af014607bc038809507ba021c1b5888d0535021e3c680870d4101c612385510de21c3c18c88b509e21bec35986f3115e1bf445883d3108a0b640368071045a0b42051c1c71466028a1e9c29b0512262a168c24700da0b640f68071025e0f4c13f82d108590a6e2a886f10e1e22d41238407053628fa038c1ed00e207ba2c9c4db0b210b66205892a836709fc216818d03650b460c481b28537091c2a886f10e1e0c6445a84f10d22101c39882d9113e28542c881370562064414d82d08a5f0f642c88319105612a42c9863480db04dc13f806d08591486244854c862f082448942d98aa21bc43878691116a091c2038317142a16442e6846103d9028e0e3851b03ae01ec1ab83dd0f19021e16c8a3280e30c6403883570a2614842c6860503220872038c31900e2028c30086050bf608740438191002a14ba18cc31b0632164227fc4c3035a13fc38847eb818a1aa23d4c40714cd1e2e0478a728e63101c10482470aa227cc37886fb0a2a144c2b28567116a1a4438786b303da227c1b8859108560644230871f8e0213a425486db06561762383c7bb044a1e82368c4db11f11b1e5298a390b1918ee2c8858f0ace294a14dc5910b1e137c289829b147118d64e7827e8a430cf41a080a289c327f422541b380da013431d86350365134621a847b080a1544379862f0dfa22c4378870f0d8624e414f82a10a42163440c811d09c213442c2c137035609fa290c5650b0a1482346c57b0aa21bec35986f30c5e136c45e84d10966132c2c0867f079a164c213465d832207b2268c8bd12720a8436884d08c43240c2e1c07b14e5164e0938a908a5f26742c644f1803600740f9446b85fe0d5209dc06b027511960e988d8874b1a3428888b280d301a4278431786d6154437886910e1e223450a8111062e0ad42b28567135a19941ec800685b314c429286a90d820a4c2b48387080227ca168c9f30b9a16442b2878906361c1a146c2b7146d09e630f858708c907fe4e9842683bb091c12087be818b031441640c9864a2862062c0c501a2077429d89731266254c15e849510061c7c2e183a50af62a740ff886d109e20cc42e87b105b2032426186c50c5e25420ffc49508ee14ec2a581d10f5207fc20387fd04f2214c41b8aab067a0f7432e42798a7609e4417893b0e6109e620381d111c21b1c358846b107107fe430884d1062218c26d832d09862092068c27901a1077648a81d1018a0774010803704f207fc2a287f702ce255c08c8ac500b109e601d8021011e0a5418641ff83ba09e42a3803b00520b44489828d0d4219a4203847b0ffe07fa13cc0c503ba00ec15e87f9005209e4168c87110da213c419885d10d611ec158829f0a9a0b4431086f884f300ec01b80210d42244c203827910a61ffc417427983a2255c11d8669067a101c13c87ff11c22a743c5428d906a21da0eec1d1018a03440ee854502ce)) (q (ReplayFast.packedGroup 6 0x196c0c189128577220c41b83a912b10ade15b82c103a200042c1834f04e2080415d82c90a8a059c40981fd0232288418f84710342123c13682d989e629fc17c887285931d3c423882110ee218414f8489153a15343cb86f3115e18bc042c33d12460d54042807f07ce0f5c27042b78002244c1d48933056716ac124c50d110907761188798823700ac08d81dd049109ee40c89b1134d0926000891308a2160c1388201057e20341d3803b035622542a686f30c5e207c10fc7a7122e130c35d42058b0212cc35d4201852608120eec20103b908161ca85471292204c14a420189061534379862f151e207a0eec11b122506ae24b8334833f11e425f855d04f6271a08dc02b000214ec1d485ab023625cc286887d10ce177c41e402b8002160c0cf877900561dec3b081ab0eea16bc3bb87730a8a07440b38201012a13d40ee876b09261ad415782b90ede26344cf899a83bb12142a686f30c5e1c420d5c02b0ef6067c00081ab0b5e1dda0d5c7790ec211fc3b981ad098625fa0cfc001032f00ac2d5877a8307124449983930d69047614a8464822b0be42ba89ae819715144b3406d826217c2000c58304e20d3c00087cc80af23142e6403d8b5215fa000c00112c100a61f5897a80031a14000803d005101062588180807b26143d3806d133100a600086850f4e00a412382411206074c2b680570d5100a64cc84fd14e601ec0c181d903a615b409a81ad04fe194432986550c5a182c31180c1005200f40b1805d079a04742c084b30d16061c23b8179043e0454137819f032d00f609a807b0ca6182c05d80990cae1acc36380cb0c9e1c3c18c80410ada00f41e6858109660a1c362418389fa29cc03d856d026a06b413f86530cae182c35980c1017602540c181630662297c1e684070b0212cc28284db0dde19a435481671559060e09a807b0ca6182c05d80950cae1acc36389ed0c9e1c3c18c81d30ada00f41e6858109660a1c35487310a76080403cc1670cd100f632b86b3026a01e401e416383620cc4475827e80f3102c16c88f50d5e22bc4bd406d83a615b402bc53b1026277a01ec42d0196193c32886530e1e22bc305803c8083006c00c801d0c1100f64f6831901820d744bd89e70512060a000c685036601b4342813500e217ac0008079122609d42a886fd0c6217841ee83cd048208ec09a8041007a01ec060805d035500f6123823b026a058c02d86fb0d661bf431885e10ada074c08e82190b0200f4030805d095610ac05f81990302101c04a805702a603ec3c087910a8e0812020c1350aa21bec35986a30dfa18c42f083d907ba0f34124824b048208ec02080c1001a06ae08e8902801b00345224041849609242f785ed079a08ec03d8083008204740b1c35b03b904762b681d3043216040bc8a9e80f30004342806d122604d42f5824904960904123823b0aa21bc437e86f30df61be436185e10c6222bc35988450e6a1a8c0658427085a101c2c4832500f2233c19581ab00ce018406080bf0106029430086050cbe001c52d8627129e12740be843d0566061c25984bb054e0d5428d85f3023a118c0b1411d88ee240c2b681d3043217144cb8181032a143a03cc1350aa21bec35984270b12101c21686a30de622bc39a88450dfa178437886c30df209241258247138217c43018625014a244405f808314b622fc1648823058e0b2c1aa817d087a01e2043c1d3043101e6231851b02c617ca000c7b90af61a1409a806d0482092c12485eb010e0f742a886fb0d661a8c51a86f30c5e22bc37e85e107b2091c11c85f70c86191c3308603023a278405d80c1105600c452f8001080e029403c83410c3e0d6421b82a6823b0f3435183d9079e17ac041807d06a6240c2b684a8810f1a1409a85eb00da15ec3dc824b048e04d42a886fd0de61bec2f088af0d661cd43518427085a101c0438081017603040528067158d021e09a85510df61acc2138407085a1bcc45787350dfa17841258241048e021c03380bf014a08e43208600810f04d42a886fb0d661a8c124824b048228d2036c11d00da1e6c116808683070b242f384e4810f1ee4036c11d0d0a04d42bd820d0aa217ac37886fd0df61c3c45886b304fe021c0c1806d045a06b43cc418381960c641ee83d90f0e18d43cc406d826a08342a886fb0d66032c378870f06321bcc45786fd11622114216806d065218d2043c685026a08342a886fb0d66032c37e88b104fe1bc438783190de618bc2f085eb023a0adc1168185034a06ac3c38087079a1e5426881830aca10dc2c7844908161224346418387b21f14297408789ea08342a886f10e1e1bec35986fd11621bcc0c180870f290ade27a8685026a08342a886fd11621bc438786f30c5e17842f5857b00da0f743f6406d826a08342a886fb0d66032c378870f06321bcc45786fd0bc222c442282b705b210b40368081121a279c06082c909c9047608e85c4856f08342a886fb0d6604d421682d90de622bc42286fd1162032c378870f06321474422851308d61d5208ec685023a06ce1068912823b244c0d983d90d0a04d42f584f501ca154437886fd0de61bec38788b10bc218bc359831904fe04743f68585030a0694306840b0fea16343fb82b70f891fde250881f0d1b11341a982a3117e0302306c58f0c1a144434647ed826a09fc18c83cd079e) (q (ReplayFast.packedGroup 6 0x25e21ddc33f06ad05fe2cc87d282270134315821d0d4e174c2f480c11392044c209817f1182001401a43b9815e070a089c21d0d4e272406089e1082610ac46088bf00220d64289851702250d464258843026a0d4435143a78e8e04d42f5439381fe2a221adc10702162b5a0aaca5b1422055430f41ab83a206aa1a8c8b90d610d2656a8a4086830f1c47940ab83a61f8c1a0821b043202ac17b8198868315cc416415582aa07c219cc7cd00020c6608485af122d0b4e383822f077500b640a802d128209263d38241844207963c68a93120500b608481e50eee16bc01641e58b0609c403880010ed906860f681ef02be057433b419f92861e6a0c1c49705bd015e04d84070c721c2c02b8a2c8193244c0648105153203f2064c0c9102904ee1c483f682630fec1b34129899a12f433f401f82b626e200cc01f00320b4a087c53103ad0426015819f041a154437888b5021e04a40d0810900f60d6c0c1819f005608342a886f1021e04a40d0810900f61bf4458835b0492020c098870f116a04ec0d481ad04820792124c7dd0ad21f0a120c5510de21c3c18c88b50de6020c31787a10f6615a4141848506a2073c33b41e5835a0d6c3cf413b80f606841ad827f016604ec11082830f3d04ee18c87dd02761efa0d0c241120504a6376810f833e04a408785c3021104ee0f78a110a2a27640364109805608342a886f3115e1bf42f089c313c200ac10685510dfa22c409886f10e1e0c6437988af0bc2000420e813b0af60422087c10f03a608ec06581a08253043c0e9819f005608342a886f3115e1bf42f088b10de21c3c094808103ba27b44f0809504920c6413f81e5035a1e7c19ac54507710926123813b0056067c10685510dfa17840ee80950476070c4ba410f8276074c0cf802b041a154437988af0de21c3c000841d01620d3c08782490632075c03d8669050e00a413d42498ada074c2a58583047609240d0824b8a8e2ad44ef42498ada074c10c80b9015e0f240e1854908ca08162588442838715b40e9821903862ad417b410f833e00ac10685510de622bc37e85e111621bc43878129010227b44f0810f048e0c640f2410f833e00ac10685510de622bc04086fd025222c4317813b04e2043c13f81ad040a29ac1e6897b04f5043e19a836b0056067c10685510dfa17840ee80950de622bc04089e1025203044f688b113aa074c37c86230c2e1bc43878001083a235c09d84f50476092c05c80d7021e1f2444b87d109b609d4283806704910cd6015819f041a154437e808102521bcc31788af116204ec138833504fe06b419c82058ada1ed41028944866b09d409d856d047600ac0cf820d0aa21bf42f081dd012a020437c86230de622bc11683350b020ce61e689a90f5d0cd62b681d3043213d425984ab0386225c46987d0838706640fd41b3916a1c3c0e1870a8343091c3544123897e10a41f28122827713d40d9402b805604164cc87a6805703f4549802a81fb25043c6402b8056032448989210ec213d40d989410ebe00041fc871b020a00ac06481a1122615b420e81ad04fe1604259813b0a9e1bc437c86230a061c3c26f80fc827712143b940fd8a9e1bc437c88b50c4603f409d8508820b0cd435440fd81fa040428a81ee82071c3c45a8105020617340f743358ed2250454e878c82c704dc0b1432b8aca2a0a006c01900190b6624982d880531574014431b86361c7a18bc6a315810c562a2844086131204412413b862a04ea0b3c3ab02cd003602e800c851f0a3c4fe42038a8a080a170c525157d0b661cc82e085a3007c408426983aa09a2164c3f512c10aee2a08abc856f0c3c15542b383a21aa2144ca3114e5068612386a905660a2412081a085130a240cf42b3848e1aa4072819f0dfe0a2611d802b03aa032c3d3881f0cd2130c45e4249843a1a9c1a489e30b16092452983e713ce03c4184850884930cfc1eb83be833f032448941098052163c084819e840328440f741e5805604c4000841d025202040ee89d50136026410e86a713c6163c31d83e712f507760948081017506ce064858304e216fa098c131036209fa0d5c0cb0f6906863b28a9d0f0500a62b285670051067e2c6858f09be1042014c5130051065e2a387de82470a7c2438a69088e01f404189fc80db048c036418389e21c9208dc289051e111a015c0c9036600aa08cc4c308f225fa064c0010b561f32015c02b0232000401580c902360ea4499411b8ec608240cb8778819300ac0648119862e1aa2064c0c9005609cc00085b507520d3c08d8167106e046441c4167893225cc01d83390615046608d8001075204640b3853907520d3c15f82d11019059e2d589731079046e00081670d420acc00085b502361f4c00085b5030616ac445418390f20cf42ae81e503ba071c5194167800216ac1248001075214e42ac811b800216ac0058119833e23b2064c02b04e600043b1877504121de43e087770b561dec0cf8772810b06b4512402b805600042c1834f04e2074408d82b7040202142a28167102607f408c8a21063e06841368059006e196c16c408584e2160c000818304021d3c4238821106e0afc43083a7007606ac43b88931102153437986f9115e18bc3118a9d0f2e1ed453580850986032428441838402074415d854502ce204c0fe811914420c7c0d08059006e) (ReplayFast.packedGroup 6 0x1a940908a5300ee141a13ac3dd04e90b4e34f8a5300ee140a165c39913410b1e2b083d10afd0a9e2b48636853715741988aa484ef074c36b42758242109a139c20b0aa106560ca818084d71a0c11a4269802a0a9a12cca490891092e1498a64822f0f1c08b423f891e0b84065423985f60a4414a8360844b1a4438788c2844715a44fc421387b61574203833d00ae026c34a89b704aa094c09986990d2617c431e88af12fa020c0aa41dd8c1e15fa0d2c1dd034a165c03841dd883a17e40d2c8070f4615ec11981a515261e120d8c55f097215fa0c5c40706ed041e04880fa81470d5434388b503da07c411d81070b2a1c04051410b86e60dc404f82d080ef162c2c8818b147101d605d80bf001e022403b80750dd1029637d86b3026a109c08586a3041a1bf42f089ed043a192c35385d30bfa17a421686f10d2208c40068413044a096404d80bb017e003c0448345014a22820d4c0910bf504fe011887481f306a415b82ab05e22a4c04880fb01f204fc07141a981221b2c0eb41a585a6201c3d182290fb5067e334818588f6207a0bfc3c106cd058e047839d01a904ee13b8138822703fc5594105868e04ea07bc1c9047a2aa206bc52b0b290206040859701ad0206040821281af02040cf40ab8a460d9a052c2c70069020605282d3001a074c4b58814801b0ce441683390162003427c810504d602aa006c10506721f344b2800d04d602c40ea821b04960ee2006c7cd02fe00342cd89ba801b05fc10780d7034a03dc006818506721c843d8877f0f561e7c1ee8921010215440b1827f0de21bf437986fb0352178445786b303ba286c04c8112830b06b40c241a58b361f320bfc7cd02fe04d4078417f81ee1f342cd80e5041e15ec06b800d02fe0616490827e82ff00340d681a903621ec439087a50f5608e43cf86430c8a154410e86f10dfa026445a85e103de24440e681cb13fd03de3e680d7001a05fc2a886fd116209fc2e183390f9a166c06b854b001a0e9c1a885510dfa1bcc37d88b10bc222bc31786b3018202ec30a8099013616643db886f030a06944e4821d0bde1a9c340841308560c0419982cb01ee207a109c9470535073e0e782a684230cec4bb41c38a1a1d6a0d5c80f0cf1068604083e8815f0f643dd405d806200bc0d0400d801a0ce441640138912154c45480f6801b09cc00681d303a2017400681d103a614943e68223120608f42cb87d4801b1f3400985970356003410786fe801b08ec13b8213067a084448985510de622bc4bc86fb0d661b1c35186fd0c6217841ad841d06d609d40588783017202bc0e1833912ca08ec10c817906d61e04121809b017e00344e288f70f29084e2cd894d0f2508461df8599111106ae19c87cd12ca004c19e836b04ee035c1ad85510de21bec37c86910d66188c3a180f10d460fac27a86c70356150429e82690426084411f823d0f861ba43e8889708760f241fc85f084d3240c0d5854104ee035c00985510df61acc3e680f107d61b1c35186fd0c6217841ad80e504ea1aa419c8965047608640bc8243013602fc00687a711ee207a0d5c7cd00260ce411d896501ae0fac2a886f90c461bc42cd833d06d609d41eb822304d2084c11082110dd210cc299831707e60f142c0859509661354281847f03550c5e1b5834f069909a611d896506d6166c1eb89028447088c110823d0f3d088e3df87cd0b360c5c48140f18b36258206bc7cd014b165c489401384d2004c0e981d100bb0174481401384d2004c3c8822d0f5d004e11d87cd00260ce4208401384d2004c02ec223047a1e02009c9030f9a0ce42cd826906fa004c2aa86fd0de61bec2f088af0d6601743e7878101020f740ee88e113b6272439a80a50c0e104a02ec7cd067208ec286859b04d209d41be80b9002609dc06b89650b32155437e85e10c2e1bcc45786fb0d66017407886f90c4627a44f68243048a1ec41e485f10bb219043558239010223844e4841281e3155437c862304ea27a413b86fd0bc227b437d86b30de618bc19c8965045a1e043c98243048a0f242ec86db0f2a130c4eb808480bb27b419c817f13d61e644248243048a25e404083dd11c20cfc06080f10826017437240138476166405c80d704ee004c24287b3045a1e52009c9eb0f3202041ee85510dfa1bcc37d85e10c2e22bc359801301e10df62cb819e84d31f341348221047a0acc11d87af067210443cf4269867208ec3e6896506fa0744134824b0fcd09a61be81d10a820ce411d87cd0b3625942bc8269087a0fdc236443d84760df40e883390f9a10464b2824a86fb0df429f86a086fb0df448143c98662260c345437d8f9a166c2cb84110d520c5e3e6823b067225940e98597017203742bc821904ee09d41388243048a0e9c1a889970b2a10644b081d30432265c2a886fb0d661bf42f081d30b32086405c80dd0af202c42ca8401084e0f342c084b309560f24189819906fa0c5c02d8a5f02a619ec060437d8302015414b43178be2154437d86b30802109c1e786f90c461bcc317846506fa11d444a843d0236272c18b443d903a21e426b887688230ce43ab896503a6277a14dc29b0f390efe19e859913d60efc3cc43f992620c5a1fbc1d3132e08621f5c599122d0f9e04d8ad6833b12bc0ce841a87af086405c857901ba106436443c985f6277a1dfc5511216))))) (q (q (q (ReplayFast.packedGroup 6 0x44c00785ca821f04cc3f540f584760b04000820b0aa21bcc31780030e661cec3a882b50cce038427787530e9a121425a844881c314f4029859513f6106416d817e819f000404d840703160dcc28d851303e2283423084d50ea2124c4fd408d8002026c01285270a3e156c070808d0eba2834203818b09aa0dcc16b851b0cd211840f8408d8a5215ac2b985710eb6240c17d822b055204c43c6400392c2000406787690416154437886910006023407a882d12ca15cc3ad8a7d120503d601385290046147c1c1874501c2000402a8053009e101c46589b70e5621042bb86cd05f50386000856f0aea1d7446589028007000c00080cf0ed2082c2a886fb0d661bcc45786fd0bc21bc4387896100a6009c011807b01c21d141c08401084e04ac07a878d0a7e290c3ae85e306420d5c1e0820c81eb01ec00081d9004e008c47280ad14e22052070c07b0002286c4d480a594861e32046c08d0e8a258406787690002082c2a886fb0d66000c013802307021004213812b0f1a047c02980a50a7e043c1c140a58bc60c841e080f4811b000c00080cf0ed2082c2a886fb0d661bf42f088b10de21a4445a896100aa014c02787330e76005c04d8121108204fc09a889f11a202ec05f8427085a003c2018067011a07cc100827f031217c2046c00100aa014c027823b047a090c39586c1014a1d6c046818101c106762cc8752827f04fc39741558e661cec00b85f504ae04cc32480bb017e003c2e7413f809e015402981211082033c3b480010136000c10585510df61acc378870f0d2222d44b08733002e04fc3ae84071196015c0c5825504a6234421283730e561b0411d812b0676146c289834304361e341b181f1141a0f0c1fd846105f6127418d413f8b3a1d6c0eb8a7d0d810486067876900062584006872f0002082c2a886f3115e26a43788691136e101c416859d0eb6100c204807d01060cf404d86fb0d6622dc45a87330e76005c2d28753140e04fc3858515039615fc4fa8120827f0034397882d0b3a1d6c000820b0aa21bcc37888b501c6020c00087330e76005c126856302aa17c2071c6c103ad000e00080cf0ed2082c2a886fd0bc21bc434888b512c20f340ff8745027e01ec0ce826d0006148c1b180e284db25843a2800101361ccc00b870b145a015c0e581cd084220b405f800f001217fc13680ed011109b64b0800d07b61cbc107c59d0eb506761e680010dd620541ed89b70eb6101c4b2400392c2033c3b48001041615440ff8745027e01ec1e686f10d22000c49380e3902a00341ed89b70e5e1d6c203812e800708ec4b080cf0ed20004105855103fe1d1409f807b01360f3437888b5009e0674071800301c203ec2c083130085038602980e10171000e4b08001019e1da410585510de222d41e681ff0e8a026c09f807b00a610640ce80e304761be431186910a960154027875b07c60f6c001878d108224541b48247105a16542e384ed01f60c3c17d40e38002014c48180e3047a0a0c397882d0b3a1d6c11580f50f19067600080cf0ed2082c2a881ff00a625843a2813f00f6026c37c86230df61acc37e85e10de222d4027811f02a602fc0ce8903050620b42ce8a7d0eb50676029841904761d1434889610002000c3ad859d0eba16c4203818b04aa094c3a98a5f044a23041684003879a0154029804f004e00941ed884100060d8c298833b04320dcc20f8407105a16942ca8753033a135423884770e9a12fc28041ff804e008c1c08401079a1bc4387896100020154029804f041e205400683db0e5e1d6c0ff8ab70a7e1d742f185b1054e1d4c3958aa305c1083e013802307021004379862f0de21c3c45a800100aa014c02788e5147a150c29f82990cd21d742f182a70e562a8c4c785cd0b1e16443ad81ed0a22265422b84b3088e1d32106c053009e015400082a70e56147c55183ca827f0f3437e85e10de21a44000820b00aa014c027809b143604fc05d878d108210841b9833b14860d8a0ffc053004e008c291859d131104fe4db809b1235033e1a6881512c2009c01280210046033c069813f023e051403d878d07ba07fc2a6847702ee06fc1858aba83ff009c01186f30df622bc35989a90cea109a067c34d102a2584000854b03b2009c0108023122a22442a886f30df622bc35981ff019e01ec045878d11c20f7420089a907021d120ffc053009e0544045813e83ab1d342428752825f167441640018e4e0154000820f025e150402981d504da2ad20eac727025e1514334853b0eae00042a0875d0ad2008c01281fb047609ec3a981d50de21c3c2a38745022216ec3a441d58e4e04bc29d87570a9a0094010847711f504be39382b30fb10006393805500a6013c01280230e562ab43938023004a014c02780550e560aec0ea85450a76151c18b825b122a00043ad89471526075c3b4800d148500063ae89150a3e04bc3c6800112d60422000c75d122a0154029804f000225ac420412f8eae1d7448a87450cd20d6c4b08071080e04bc3b4820d0e9a241c45e86fb09661acc0ff435b8eae19a408483f506a21da41068995096622f43a64351873a0d36047813e8213205408483398b5e1d4a18bcab50e4d060602a88cd043212ac0c042e18a8614fc33485930eb90b2e01d80a90596243c0a04121896e22b203bc32d14c61ea420383e10856) (ReplayFast.packedGroup 6 0xa644ae835c814322bc39a873b002e0d5c30f8083051e1d32046c7690002082c2a886f300862054006872f0a96000c1d980350e8a1bc438788b5004a0234481812f14ea15a411182a709aa1004050852d0676148c16b861f08ba19a2050c023014219a426d85b10ea502364b087690002082c2a88043102a0034397854b00060ecc03280350e8a1be431186fb0d661bc438788b50e661cec00b81d30ada03b406f83cd079e26542ce875d0b621d4c191808d01e610ac19882d3013209540f740f3804a107c12f84730ea1037e4b08769008620542a580030766000410585510de622bc39a800d0e5e1be4311862f01bd03b6000820b0aa21bcc006872f0df2188c31788af096626541e6873501bf170c05540bf8a7e0e1a02ec053009e054c01a874500060e2c39c834700021da410585510df61acc4b0854b004e008c02e80bf070e100419088c10ea616643ad8a4f0f1a024407d82b7130d017648a87230f9a08b4557404380860194024c05d12c200043b4820b0aa21bcc01a874500060e2c39c83470df61acc317854b00a6009c012802300da02fc1c38401064223043a985990eb6293c3c68091130e0a64067875109de11d4024874c819f24e43a640bf8002082c28f85430cd21e9c3a688bd096613242c0875a80bb258400087690416154401a874500060d1c37d86b3004e008c1e6835f084e10044788386808700d43a2834700aa014c027802700460be402183f10e820fbc1e0878d0eb60e1c11582310e560974397404380a6013c02e891502a60bc402a8053009e1e9c3e6822d0442010c3c680df0e5501b6244874c80bb0bc401a874500060e2c2a58053009e01740a78091017d01764b080010ed2082c2a883b505e200d43a2800307161ce403286fd0bc21bc445a802500421ccc39d806d0f1a033c03d80bb0182025c01787230e9a12240708753037e0a140bb823b091e017433440e18df61acc379862f0e76005c261889b051e1122067c54b017f0aac4c3406d85e2013c05f406580ca01b205fc043020d01b62a5811f0ed22584095878d00060ecc01a806d0e8902ce04883fb020e0c3c4c340658ed201940598001012e258409a872f006a1d1410585510df2188c379862f115e000c1c588150157009401080ab02ee124c24b874d043e19a2055c72313921cec00b81a3037e1d4c046874d09862414224850905fe0a8c147408d890a1d32032c769006a000410585510de222d4001854b03de07c403283b30e8a258403ac12b0f1a047c036c34f14860d1c0278027004603cc54c81d7022e186a032c73b12c21da40998017024a063c10e8645025604d439780350e8a000410585510de222d4001838b102a01943ad823700020a0c097406594fa000410585510de622bc1ed8735024a1cec0998017031e087432286130bb204ac09a86f10e6617d406c89b50c3204a411a403580021da410585510dfa178400189610a960dac1d7834f006a01ec50d80a4806b00044b087690416154437888b50d221c3c37e85e10a96000c1b583b1019e0ebc04d803506e6019405f812b0f1a20b409a872f0b3a1d6c09984030812000404d820b0aa21bc445a873b002e01d403681f1031e044c2b185f480db000402a8053009e01b203ac00100aa014c027870b00db0724033ca990e5501964b080010ed2082c2a886f10d22026c2a5800306d60ec41d7803506e6100c20488a1116a1c3c37e85e1019e20b41a782c10df61acc4588733002e019438581f30a2a14640e581cd00da02340c281310dc60024099861500ce17fc21680750e5e0f8c107408d856a19ac0b0406d8582000401380250322057c3a882b50a7a124c332866708de197c036406592c200043b4820b0aa21bc4348809b0a96000c1b583b1075e00d41b984030802228445a870f011a033c416834f058208ec0328751056a14f433286670b2a197c26a806d89de1d4c16080010416154437c86230de618bc01380250e661cec24984710e9a10cc24284b50262111c28082ff054901964b080010ed2082c2a886f10d22026c2a5800306d60ec41d7803506e6102420088a1116a1c3c379808d0dfa1784067882d069e1be431186fb0d6618bc36187330e76005c0c2874d086a04c403281f10cda14540e581cd039228440c986e30012055403680670bfe02ec21680ed00e9019621a823b0582000439d818f03ce118445f86e902660194033842d0a0e0f343a9849701560a64223857d0b321d6a055c02700420b7c055850b0b2900d600089610006082c2a886f1116a1a44387808d0dfa1784067882d0582026c1b586f90c461bec359833b0a36144c1a18aa903e208ec07a840906da00d409980bb017e003c0328067085a0384334815d033e0f3428b833b0de618bc378873b002e285c1b382990e9a184422383071425038600180e109aa13bc3a68753090a141a01ac18f0002082c2a886fd0bc21cec00b85ef0bca044c05d80bf001e00d2089c73b031e005c2ec882d0002082c2a886f3116e1ccc09a84210e5e16743ad857f02521e9a07ac0010416154437888b50a362aa404d81f1031e0d0c1a285170676258400186910e1e1bcc04686fd0bc2033c41682c106d61bec359862f06ee03d422c815d021e044c3718131017a005409041318002082c2a886f30c5e0044090c44b0e99044e39980170726)) (q (ReplayFast.packedGroup 6 0x13c02a8053001e210439780290ed2026c10580310de222d40158283005d00ae027805500a6003c42080670f7900a60a681628027013c02a8053001e21040018001004e008c082834707122adc1c0853f08020d043ae80130e5e00c42d986f10eb61c3c153872b0fe21b3a009c003009e0154029800f10820e241a38ab70a7e1d74082802700460e041a084010002076413889f304de15742b4875b01721caa007c0030002009c011834f001e1d140098209001a154438e86f1072a1c3c1c08401082a1d74123898f02121d6a009c003001e1d1439780310de21c3c009807b005e29cc0008903054e093c111840109aa00a4334893d0b761d4a014c027004a008c39e40138e5e000c017872f0006003c3a28027004616cc3ad802907020e440098738805300ac01886f3115e000c20e873b0e6600a400787450de21c3c200858b00261ce41c880270042008c2dd842f0ea60b7426d82990ea20d6419d894a8027000401886f3115e000c0078745006a1da410585bb0ea61d3425f80128057000c0078745006a00ac360834f01ca024c0eb40358042008c1ca88fc8057089c3d3400f8006003c48a800d006a1d6c020802b0671010601a875b0006166c4164035801e2454006871d0006008401182310f1a28c40a380cc801f000c007802f8b4e20b2007c00300621bc437988af001e1e34000802f0ed216cc3ad8691136e18bc19e87330e76005c2ae840d0b761d4c01a81230e9900d601886f3116e000c37888af001e1e34000802f0ed2082c04d85b30eb6157401a85bb0ea627d434889b7081a0cf41ba804100ba1d4c000809b00aa009c01287330e76160c2ae8043036601243a882b508de1994279849d000d01760008691136e0edc39c85bb0ea60cf404d83750b66169c3ad875d07ca157402181b30092124c3a840498d8622d433681e708be1ba2021c7330e76136426d81aa8083000c00080310de21a4437988af001e1e340178769136e16ec3a9809b041622dc45a82710e661cec2d985a70eb61d742ae89b5081a0a0c4fa84c7096e09aa018c0350a99003e007871d000605340108023019a01ec1f48008801f000c000820b0aa21bcc45781a1001316cc3ad40038a96009c010802312c2000c004800f102a00c41ee80410532010c01a854d0de61bec39188af0d6601243a283ad135201ec03f80150e9a033408f842d1132038419281830ea5012640a83990e720a7c3a64043801e20544b0803107ba039400480010a960764029804f0042008c48a889100e205442a886f30df622bc35988e10802010c53d83568087009c011833b067a02fc3a24041801e20544b0803107ba0024000854b03b2009c0118041122a2244038855113161bcc37d8745115e1acc29f835504222382020c00f102a258401883dd006a153437988af0c5e0d5428b8120806b0094010847702ee06fc0ea40318062245400482410e4500c63c68009005f0514010802301160332007c00900060e84029804f0042008c047800f122a03340a880f907fa06a2007c009011e008401180cd028a1e34001838f0e8a0e8439c89610002075c360806d0a9a1bc4387822b0eb6081c097400980062584000854b00aa014c027802700461da410585510de61bec45786b3006a1d1402181c70a360724395800f105a14fc2b98009005e21041a3838b070e1ce42998401082e00c43ad8a4f0f1a010413b80490962047c05982fa8083014c02780550002010c4b087690416154437988af0a36003c004802f1082009c01a8745105a14fc0118347070e105c48a813500b900c6200859d122a04d4460819c805f00344be872f025e1d6a004c053009e0154000804303921cac007882d0ae600d43a2853f0ed2000c004838b102a0034397827704c200bc1bc86c8805f071c02a80410a6500260008043001e20b401a87450a7e07340e585190ed2082c2a886fb0d661bcc317800312c2152c0138733002e008c39c83b3069e0d1c1c38401005e00242ff8089025622ec460819d0eb500be00a806d0241003e029804f00aa000402181cd0396146c28a80350e8a1da410585510df61acc33886f30c5e22bc37e85e10de21c3c0018961006226cc2c7825503d2043c371802f0106003c00a884107161ce403680cf157100be02a8053009e02f401780110e720d641c588408063014c02780550002010c01a87450ed2082c2a886fd0bc21bc4387800312c2009c011840108160194420834707160e1c39c85430cd2023403a8001039a072c28a80bb018207a401780310b1a139c371408d806a1d14001804f00aa014c032884107161ce4013840100460d1c1c385430cd2258420584050002010c3b4820b0aa21bec35986f30c5e1bc4387854b00f6028404683cd130e0a6406740a1802a033a046c001039a072c28a87330e76005c50880090bfe0224095842d065e0c9c37189f1115a138c2c6406592c2000402181cd038e1da4001854b069e0ecc4ae800d0e5e000410585510de61be4311862f115e02aa021c9610ed2000410585510de6010c40a854b00060ecc03280350e8a1bec35988af004e008c046875b07b629742168401014220b429f83870a620cec4ae835681430c9420083db0002082c2a886f3115e1bc4387802700421ccc00b80230aba26d4202840b06060a6c3a980a106760e1c292849705be) (ReplayFast.packedGroup 6 0x118433886b300fe0c6c23b8425008e0554026810b03361794314830505aa00cc0028160808f101c38781110aa21bec3598567116a13c41b58691051616442b2889d013e17340f681910a260dc4230831b084a10ac0ad84d5055e01fc23b8671100a081c0238a5f025a04dc16a830502c6191c11b405f80be018421540bb80d61092023c047080e0dac2aa86f10df61be4348870f0d66188c14581110b2201a428985670aca0dc418d82b5084a199433380070daa0c1c28484e880d3101c03440638176018c05e411780f2045a0d5c62f115e121425f8a68835322bc3178a08833b0bfc0ce41a19362162a0cfc6b1084904f6330815280c7018c09e40778d3601da05ac69b016903fe34d80fe833b1a6c2e4419b8d3628e20c9c69b051d04e634d8138831f1a6c54341898d3628ea09ec69b0279060e34d89f083031a6c477417f8d3613020b4c69b05d5001e34d800682c71a6c33f415f8d3617620aec69b0be1013634d804c82ab1a6c2f741538d3619e20a8c69b0ba504ee4f0833d0baa103a016c00d005902d605a821281ff03fc09d40b9892e02e20a7c41d0b79053620e85c08297107419b4149883a10620a3c14d12c105061c88960827f16ec4b04135873a2582098c3a912c104ae2d78960825316e44b041238b4e2582090c14912c104762d98960820f1bc44d340b9837e1bda02ec10700b902b605980b90159045e046891e822b144449440e18126038207cc1d101f103ee03c88db005603ea014c5230a6201c40a582630051044e03880d28213009410d410781f600dc01540fd8502008405381fa81eb1a4436184688003000416540cf8002047205fc001037102de00086b68157000407a40718002050201cc00100710166000838480ab000405f405380020a42027c001052d010e00082f48083000449a403580020bda018c001052900be00082ee805700044d140298002255a013c00103750096000819a8047000402c40218002240200bc40b0202109a007c00104e2004c3b4858300e20bbc17a82f7001e0c6440a40138f9a004c000800d102a1adc52180fc8027003440a8941155d003e20e839d059208e2004c2b10906136c50e80950d3a11f2001c3db090e0a7c25f80350a26145c0ee40018006003c3b4802b122a000400487708003000c2ab8000801f000c00085570006000424c880d103e02ac021802912c20154029804f0042008c069811f001220b400985970082002c4ad88408013000c0008499101a02ac021802912c2014c01380230b0624ec08386a0800302ac021802912c2000c0298027004600c4009882d00020024406893b02110026000800f0052013c004831d0006009c01083ab05c500060148961008600c4009882d0042000c055800f009e002418e800100aa014c01387330e76005c3b480250a721a8449d880d016e0b8c1cf88410b5a084c00540258ed200c40128021000605dc3d3802912c2010c009882d0156136c0d18001001e0154029804f0e661cec00b85ad00161574263802f101a0cb449d848114a2033c35089c70dba1b7c37382fb071a09541298405116e1acc24e884113ea281c477402f800600c42d6800b0ed2004c416800900522584000805500a6013c399873b002e02dc01789810d42084c42040cf8052258402180ab09b6009c011832d1276120435086dd069625da018c009006102ae004800300aa009c01280a10156033c03a84ad09e6004c01841098d420e6c083c5391311000e0018756820b114410240fb847e19a207cc3350cd1032e065866881ef24cc33440f5840619a2079c2d90cd103b618f8668807300e433440e5862a19a2070c37f0cd1037e46e8668819f293433440cd934a19a205fc1690cd102e615c86688167150c33440ab8a6e19a2051c48f0cd1028624886688127124c334408d8a8a19a2044c4510835020623a866880ff11bc334407588e219a2036c451057d019e228849a80cb114415e405d914a19a2024c4510a91010e0048752806b0a7c1ed8429074a0d52007c2f300061d5c02a80090ea600a44b0800f122a0324416853500561c74018847709221264334841b0e9a1ce42cb875b0082205401a827d12b50106001875700a6013c0108023074625544b84035853e0cb421a80010e66005c1ed84bf0d7e0b3418485150ab6144c2b0855f09ba1184051403180aa013c0128021038900ae00180c9010220b2007c02912c2002400187570002013c01380210e661cec00b802b0e8a00c439c8499104e0e7c1d588150ed202dc009875d0426003a018c02900561d14001875712c2002417985a30ea6000c3ab8055004e00943ae84f3127629343a8402b80061d5c2d1802a805f000c3ab804f004e008424c8397104d00ae00187570a7200a44b080090ea60bcc178805500a6009c01280230eba13cc1908989149a07041cb8669102a1ce42d6875b0aba1afc3a6402980061d5c01485b90e5d00a600187570192168441640138006168c3ab400f8b5a1d6a004c003001e1d7406480090e5d003e001859f0ead00260018757092a009401088fa8007013c02a8053001e2104001800906a21c72004c003009e0154029800f1082002400082090aa2004c3a286f1116a03dc39586c1038609c400081d900aa014c2b6859b04de060408a8a948013000c397800900261d1400080210006))) (q (q (ReplayFast.packedGroup 6 0x1e0c3c5878e80af2a4c02b87e480d31db43b28a990ebd017e20385510de21c3c44380050d2202f41b5828b0df61acc37986fd0c6222d42ae807f004e093c123808700d6017c03483df07a202741b7861f019a128415a866702a502760f88461056a199432080070946127c0c38234811f1fbc3ce8a9910b1021e2038691017a1b0c45a825304aa0b4404f845508c2023a013c02700ff00fc3be800a804f1e34002824f004e015e54c8902804f0274002807f010e009c2c3803f0476101c52b81bf028a015c2a886f10df61a443598a8b102a26dc1ed877a80af00fc002825304aa091c203820b0e361db43bd833d11d2015a04ec00500fe021c0138587048e1e14002824f048e1f6c01f88070fe61cb41298255080e2a643fd8801067a02d41ed829f00ae23a44c5408780fe001401f823b080e160c2a587170e2a19cc35988d70aa215340f18377058a10ac08f8a570299009e002824f048e00fc11d8407141a221c2ad8513100e1fbc3ce81d3043603740138aa10ef6026c564827280ef160c03b407f8b0600fc03bc54b029d01260a2804880af0f6c34386ad12fa01ac21380e90271012614281bf029d00fe0028247122a00fc023c5b1122d00fe01f854d0df2188c37d86b301460124002825304aa093c123840700ee01a40358331079a142425989950f42130c3f4403f81460124002824f0476101c01f81e3008e1a1c3568057067a036c1ee80ea808f11dc20386910e1e176c1b98377008e144c1578a0d09aa01fc2b681d3043200d40cc403f81460124002825304aa091c203836b0aa21bc437986fb0d221c3c31786b305162b2c01f8a0d0a22144c2b3856506e2021c035809d056a19940038305060e113440f408785a2066c162810e807f101c00285510de21a4405e8acb06d60a2c37d86b3116a11dc051804904a6095412384d50b0e042c0f8803f0176122c04382d1132204b2043c005049e240c2a886fb0d66101c002824704aa094c02486f10d2202f42c388b508ee135408581f1007e02ec02f84f709f6121411d856d01de05e404340ef8dfa18c40c387b28177101c378869115960dac14586fb0d661bf4318857b028613a436a86d30db6199c34b867d0cc6057c02f806b017603bc244810506de1ba421f81570f66061c18384ce820b1bec359806b14be19c43788691148226441678305020903be37d86b300d61bcc31786f10d22123415a8a4106e226440828517060e0c1422640bb8db6057c36a866706360cbc525406b8176109a01fc005080e1544378869115961bec359825304aa0b9c26c803f084e109403581550d020ccc04ec489103d00fe002824704aa094c2a886fb0d66101c3788691159613640a18587017a1bcc250861f067a128c024847709aa042c37e8159093e0b9c45a81f1013a0dac14586310af604dc0c380ef05d2057c01f85d6828701a40aa8633036904de3db85b10f45042e0ad81eb144e01fa03bc4070de21a44565836b05161bec359870f00ee0b440858991143e04b626c8a530e02043e180842507c204e203bc4070de21a44565836b05161be431186fb0d661c3c03b813911810416212842b025a0fb2051c407013609cc378869106ee0abc45a820b000a02f40f8815b00921c3c1b98513141a135403f847704a6095456586fb0d661bf42f0810f009a1b640c1864105a2145c1b5828b0df2188c379862f0af6093c12380a300ee08da051c47709d2127c22480a310f102f628d81e906e5023e04781f0813f1c3c34884070a2e03341b8408f951a09e2024c09f0b06152c0ec836b0092001412782470476023c05e40cd8a22116c50640bd86221f6a04fc005080e269c23f86f1044a07ac368408f8ada074c10c8105006214ca023c7e50eca023c0714005808e0014105833d017a101c1b5809f0d0e1ab4378854d134e120c23d80cd0e261c5c339828b0bb628540ef84530656187c2b4856701b60f741aa8425084e01ac0ce40cd867a101c10381110b22036c2b3856509ce11541ee82750bba0d54213806b05fe1d2a04fc00504160cf405e840706d61a4438788e905162b2c2ed8a15040e164404f80db09ce11541ee854d0de61bec45786b306aa1094213806b05fe066a05ec0cd026e03342b480bd008e0cf400282090416245406d83dd0b622aec2a686f3115e0d5c2e188a2819b02f4023833d000a0824203811111d21c4c38b86870d5a1bc4339854d0bb628540ef861f0286058c066891482870cf40a1843100c1058e1ed883d0a4221f2066c5b1157502f6002820b008e0b041a7840706d6024c05e86910e1e23a41458a15040e16442b38565055e0ad426a866500fe036c00383dd05fa03340eb807b02da26a415682df077a0c940cf41378aba002a05ec687000a082c023833d017a15a406d83dd0c420d5a06dc1e50ebe0a243b240bd800a082c02386f10a9a1ab434382c1067a101c1b581110e321c4c38b863f0ce60a2c2ed8a15013e02740ef82b50c3e199432f891d00c20f3c1ec83dd000e036c2528437042a07943b9406186ae0d54212844505fe09a2023c0050416011c38a88d70a9a015e40a803300621da4029881f06ca12241d0880c808f081c07188150067023c3b4400592d2015c203836b116a1a4438784f10516227408885910b9a027c28985670aca13540f6855106e2056c0c886fb055e) (ReplayFast.packedGroup 6 0x3e48b800f005604fa007c0b9122e00ac003800f027e022a015c917005608cc02140118ed200cc018801100a600141b2838f0d4100ae021857b005e029400380430aba207c264802b14da1c1423d8489005a0114003802b103e010c264855d07b629b423d848900aa1c0c016870f007a0a6438686b3037e2a2c406876901e61a82022c20b0d5203ec406402d800e0d3c0168914808700d42d8800a806b001c00789148057245c3e0891280270f64265809880230204159896c800f001c3d3400d94c211243c48192800f001c02182330015001e0068013012a207c01a80430112024c48b806309860044354800b00921da4105827304521bcc37c862f116e188c08d82c7008a001c19680670a0201341ef80830055011639f809f0e51004640f800d0126245c261803500c60224008804904520312008c0430015001e2aa86f3008a132437c8623008e22dc163862f022a020c008808500b2001c092806702b902162aa86f30c5e09642118010810300043e54013802600d2022c3db016900d600687711225004e0098917006a207a021c12f0019004e049800d922a250448a808f103e004c2a587d70f4e0224048891700c6003404080ad0d5206b4261817100861be431180850d1622f40b886f30c5e1bc445a8a61139a1e24022400d902a003411080da811f092448a40138fae1e9c0448915011e004c48a881f0152244c40a84ff014d02a61ff8912814f059c4064099854206a2024c3db0091013619684bf058e12140548a55036204cc09280a6808b0114026408f811e024444440118aaa1bcc45b82c70c5e1bf42f08259089e11241ef8437027a0042031c063103d022604c80890fad02e61178914816b18bc264825880c7121448b40518c5e121425f81ab00a2111a02fc0630202206a013c47f09b6269c37a805e8013009c0044095812a0022011c109013a008a04fc07f14e500be0eb802f0d81003e00787cc80770e2c01d809e81031e9c0e8822d00fe075a027c293009e0202056c9850ece1d8c1048778815711ec4b14049809224b2054c9250aa1029e14e8180810b121404240a3845208cc03f80e2813f0d1c056409d81ba1e3204dc583029d0266091882c812b099c41640938b4a20b2048c5991059023e2cb882c80c7270c031402d805a2052045c8070256245a01bc03702c10226078882c80770e8401d4015879e0052043c079011a26f2041c4370976112203fc0910f1901f62d1882d0a96032403e85ad034901f600587a700e708a411981e480e30e6401d406f82421e32035c35314ed01963178918809b01344f2405787b615742038111084e01ac4d9823301fd004e0098768809318bc12c40418aba22aa01dc03b0126010200ac33f080a159c17280650a9a137c37886f30df61c3c30c88af0d66005c02b89c90092299c035842702a2197c48e801501ce01cc2e781cf01b101b62b289f680cf14240c6850080cb06842a64061905e0f6c41e405f898e140a02cc3df0989015e4d9806b02b901561ed857e80a3020c03e819280930f3c1aa4047835e1a2201fc12504aa00fa022c2430cb9010e1048127048a196201fc0990206102c0864011854a005400880c0806f18940a8402b89d605a436c402780f2024c013401f8196007c0fe4029886a136c4b7844705861402013c265005600844c9400980f202345534001800205cc01b80c700a1000601480010012009c0c2892f103e087c54780b9101900d64d384c3101100a601481f903ee096c133823b02b60004013882d030a016402b8046805305940388a0a8013002440a802902d603f2014c045005204d4484807102ee056c49b802704961a840218035101a00040a48055012a00fc2d282670a820bb404480d680530114013824b121201c4000802909a602540108177101a1a840ad8054808b0e840204009801201141d080d0808b002424b885510a20004013898d0de618bc35d84c30f59002640a80270002152c004882d0b4a019a017c22900150026013806514ca2034350802702de0004017813f122e0024083402f8002205c0134029921e044a000c913000200a440640018a76009c01d8001093226041d5806d061500a601480a9121e00dc03880d30736244a014c91300be00a42db80270b4604c41d180950d42012403082b1133621a4464402980be029c1608027008a00bc0a3802900e2030c0b28913017e0c342d185ad00de2134431885f0006219a037c0490bbe0182024c87f127621e2022c17512a6244a017c05f014e0084024806900fe0354045805f014e0084160802f02960114037407f8b6e244a034c1291225017e4878071006e034c489805f026100de0b68037005607ea02fc5b70b46017a030c75910b5017e013882d08ce1a8202ec8650d1e20ea02bc4db04f6153428888d480ab0ac424180f5111d014601b804980560a1201fc06514ca1a8440688171059009e055805d00f20234013805103a2032c0cb8267006a013c27980ec804f074402a4005807e001412a82470476101c2c1854b004e01fc02b833d00d2017c0ed81e30bb61a4c34886ad0de2153403080490ef50186457855d07b6187c03584270c3a0182024c80700921e7202fc40700ae00fc1a4805f001501a610583e680af01fc01f8005049e023c02b80690416026c139805f0de21a440c5405780ae)) (q (ReplayFast.packedGroup 5 0x74c009876f00320a140de8021036e027401182170aea065200cc23b004a01b42c7805b0275004e001800f09ea018c009854c802b001c000855d001e000c019870f103208ec14281a3004d00460398000801715ec03b4005817200060058035023a00d4000800f000613d4031881f0a420cb437d86710032000c40f800f0986000400385210de6019427a8063065a1be4311850109aa005400e8011000a1aa403c808d009d0076001881f001e130c000852100371bcc0328814800b207c00784c3065a13d40018063000e148437c86230a12068c28084d9002e011c379862f02361bec35986710de21c3c00a86fd000a082c01f828d003d005e0078007000613d4031801d103d005637c86230de618bc37886c3001e001c00184f500c6207c26180288003002c01a80010239004e379862f0de21c3c0078007000613d4031881f0986112408a8433002d00060098035103e003c26180030002005435481d10156021a00ac003001e207c26186a9015600e4406400180021aa2009c007001e000c27a854b013600540038003000a004c350864d0035007626f8a008037003c001881f098602ac0ec800f000e000c27a8063103e130c059876904e6082c37886fd0de61be445a870f007e18bc3118449008e10cc21c80cf00361f8401d87e4803729d41288036802700540038003001e13d4031854d0de21bf445a85e10026006c00e871b03ea082c39485c3138500560038003000a0a1c326880d0d420054038401f8f8a18ec52c842a802f050401880e0802b003c003800309ea018c40f84c3117a046454281a7035e1ae435e86c30e1e1b844dc825f03c20ca40c440138006207c00784c309ea018c003854d0de618bc08d80150df2188c02380130de21c3c08a89cd02fe2774025818e8007244c00380c9122a04a401580a3103e003c01580170006205200bc00f000e00ac2ae857b1226032448a802f103e130c417806100aa1c0c384870d0d221b0c38783bd0d66005c3e3853b000207443b5801f140a08ec1318831103203dc05080f900f2037c1bd80e500e9005e40f800f0986001c015855d00aa1c343598709077a1c0c387802f10161cdc489802d01ee005c01e876b140e1cd4114890314e601ec1e9897d015e0eec1518a5313ba010c28b84a6808705ec0be85d0807b02c402b805c805f00ac11980070192245401780688067207c00786b914f100be015802f00fe08a4071402f805e003c003802b103e032448a84c300fa19bc3b488150aba015438187090e1a1a441de86b3140a1a82017c007001e00ac27a857b013500b638486bd001e29e440f402b9226002c00380c91501) (q (ReplayFast.packedGroup 3 0x1041e6823300fe02da002c005001e000c27a8063103e130c00d854c800b00140518000800b00440028815000e003c27a881f0986000c0318001001609c42ae80090e6e1dac119898d008201bc37886fd0de61be41ea83e50452005445a870f0bc218bc31180510fc201ac00b82a3022e00343e3400984e2001c000855d001e000c27a8063103e130c119806f002a002435480410a9a0f541f286f10dfa1bcc37c88b50e1e1784317862300d6005c0d582a300260036105805f012e0032009c81f00060004003800f09ea018c119822900de00542a686f309860104317806b0df2188c00b88af0de21c3c2ae871b0eca) (ReplayFast.packedGroup 0 0x7a7000e000400784f50006018c40f84c3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226074 : (runProg 6 (evenMask 217) (s2226074,get4 s2226074 0) p2226074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h73 h82 h84 h90 h92 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4073 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1391 u92 92),Z2382,Z3424⟩,⟨⟨Z453,Z4158,Z453,Z453⟩,(R u128 Z1641 128),Z2653,Z3689⟩,⟨(R u7 Z714 7),(R u37 Z1907 37),(R Z2880 u64 64),Z3868⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2218,(R (R Z3209 u94 94) u122 122),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4093,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u30 Z1502 30),Z2439,Z3483⟩,⟨Z514,Z1729,(R u37 Z2712 37),Z3743⟩,⟨Z762,(R u101 (R u71 Z1999 71) 101),(R u121 Z2936 121),(R Z3901 u86 86)⟩,⟨(R u71 Z1175 71),Z2264,(R u128 Z3296 128),(R Z4001 u86 86)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4115,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1557,(R u121 Z2525 121),Z3599⟩,⟨(R Z572 u44 44),Z1818,Z2765,Z3782⟩,⟨Z790,(R u57 Z2074 57),(R u121 Z3038 121),Z3922⟩,⟨(R u84 Z1227 84),(R u101 Z2304 101),(R u128 Z3313 128),Z4035⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4142,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1583,Z2613,Z3635⟩,⟨(R (R Z647 u69 69) u73 73),Z1868,Z2817,Z3828⟩,⟨(R Z940 u20 20),(R Z2164 u122 122),(R u57 Z3111 57),(R Z3941 u86 86)⟩,⟨Z1346,Z2344,Z3339,Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4078,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1401,Z2389,Z3432⟩,⟨⟨(R Z465 u26 26),Z4162,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u37 (R u1 Z1666 1) 37),Z2661,Z3708⟩,⟨(R u7 Z723 7),(R u37 Z1915 37),(R Z2885 u64 64),Z3876⟩,⟨(R u7 Z1135 7),Z2250,Z3231,Z3967⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,(R u30 Z1509 30),(R Z2459 u64 64),Z3505⟩,⟨Z529,Z1749,(R u101 Z2729 101),Z3756⟩,⟨Z770,Z2025,(R u121 Z2940 121),Z3907⟩,⟨Z1191,Z2268,(R u128 Z3301 128),(R Z4005 u86 86)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4124,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1562,(R (R Z2563 u18 18) u58 58),Z3609⟩,⟨Z579,Z1831,Z2771,Z3791⟩,⟨Z800,(R u121 Z2096 121),Z3050,Z3926⟩,⟨(R u57 Z1248 57),(R u101 Z2320 101),Z3318,Z4039⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4146,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1591,Z2632,Z3647⟩,⟨(R u30 Z664 30),(R u37 Z1885 37),Z2829,Z3833⟩,⟨Z961,(R Z2169 u122 122),(R u57 Z3118 57),Z3947⟩,⟨Z1353,Z2348,Z3353,(R Z4059 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u30 Z1448 30),Z2404,Z3443⟩,⟨(R u90 Z485 90),(R u101 (R u65 Z1692 65) 101),(R u84 Z2682 84),Z3716⟩,⟨(R u71 Z739 71),(R u101 Z1940 101),(R u57 Z2923 57),Z3881⟩,⟨(R u7 Z1148 7),Z2254,(R (R Z3236 u59 59) u64 64),Z3972⟩⟩,⟨⟨⟨Z159,Z4106,Z159,Z159⟩,(R u30 Z1516 30),(R u128 Z2471 128),Z3534⟩,⟨Z546,Z1773,(R u101 Z2745 101),Z3760⟩,⟨Z775,Z2031,(R u121 Z2944 121),Z3912⟩,⟨Z1202,Z2274,(R u128 Z3305 128),(R Z4010 u86 86)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4134 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1568,Z2594,Z3615⟩,⟨(R Z596 u92 92),(R Z1842 u44 44),Z2777,Z3816⟩,⟨Z808,Z2126,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3930⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2332,Z3322,Z4045⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4150,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1606,Z2644,Z3656⟩,⟨Z674,(R u101 Z1891 101),Z2855,Z3858⟩,⟨(R u84 Z1006 84),(R (R Z2191 u44 44) u59 59),(R u121 Z3143 121),Z3953⟩,⟨(R Z1365 u59 59),Z2362,Z3384,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4088,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1495 u94 94),Z2430,Z3467⟩,⟨Z499,Z1712,(R u84 Z2693 84),Z3724⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57),Z3886⟩,⟨(R u71 Z1167 71),Z2258,(R u128 Z3292 128),Z3976⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4110,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u30 (R Z1525 u26 26) 30),(R u57 Z2497 57),Z3575⟩,⟨Z558,Z1799,Z2758,Z3775⟩,⟨Z779,Z2061,(R u121 Z3028 121),Z3916⟩,⟨(R u84 Z1215 84),(R u37 Z2285 37),(R u128 Z3309 128),(R Z4014 u86 86)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4138,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1579,Z2604,Z3619⟩,⟨(R Z620 u5 5),Z1853,Z2808,Z3824⟩,⟨(R Z833 u18 18),(R (R Z2141 u44 44) u58 58),(R (R Z3102 u92 92) u122 122),Z3935⟩,⟨Z1341,Z2340,Z3328,Z4049⟩⟩,⟨⟨⟨(R u1 Z401 1),(R Z4154 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1611,Z2648,Z3665⟩,⟨(R Z703 u94 94),(R u101 Z1901 101),Z2863,Z3862⟩,⟨Z1023,Z2197,Z3155,Z3957⟩,⟨Z1385,Z2371,Z3390,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4074,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1392 u92 92),Z2383,Z3425⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,(R u128 Z1652 128),Z2655,Z3690⟩,⟨(R u7 Z716 7),(R u37 Z1908 37),(R Z2881 u64 64),Z3873⟩,⟨(R u30 Z1078 30),Z2220,Z3211,Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4094,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u30 Z1503 30),Z2450,Z3486⟩,⟨Z515,Z1732,(R u37 Z2716 37),Z3746⟩,⟨Z764,(R u101 (R u71 Z2000 71) 101),(R u121 Z2937 121),(R Z3902 u86 86)⟩,⟨Z1182,Z2265,(R u128 Z3297 128),(R Z4002 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4118,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1558,(R (R Z2537 u81 81) u114 114),Z3601⟩,⟨Z573,Z1819,Z2766,Z3784⟩,⟨Z795,(R u57 Z2076 57),(R u121 Z3039 121),Z3923⟩,⟨Z1228,(R u101 Z2311 101),(R u128 Z3314 128),Z4036⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4143,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1584,(R Z2615 u59 59),Z3642⟩,⟨(R (R Z651 u69 69) u73 73),Z1869,Z2819,Z3829⟩,⟨(R Z942 u20 20),(R Z2166 u122 122),(R u57 Z3112 57),Z3943⟩,⟨Z1347,Z2345,Z3341,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z4079,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1404,Z2392,Z3434⟩,⟨⟨(R u90 Z478 90),Z4163,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u37 (R u1 Z1672 1) 37),Z2664,Z3710⟩,⟨(R u7 Z725 7),(R u101 Z1932 101),(R u128 Z2893 128),Z3877⟩,⟨(R u7 Z1137 7),Z2251,(R (R Z3232 u59 59) u64 64),Z3968⟩⟩,⟨⟨⟨Z152,Z4100,Z152,Z152⟩,(R u30 Z1510 30),(R (R Z2460 u44 44) u64 64),Z3524⟩,⟨Z538,(R (R Z1761 u66 66) u114 114),(R u101 Z2736 101),Z3757⟩,⟨Z771,Z2026,(R u121 Z2941 121),Z3908⟩,⟨Z1196,Z2269,(R u128 Z3302 128),(R Z4006 u86 86)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4126,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1563,(R (R Z2565 u18 18) u58 58),Z3610⟩,⟨Z581,Z1837,Z2772,Z3795⟩,⟨Z801,(R u121 Z2102 121),Z3052,(R Z3927 u114 114)⟩,⟨(R u57 Z1250 57),Z2325,Z3319,Z4041⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4147 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1592,Z2641,Z3649⟩,⟨(R u30 Z668 30),(R u37 (R Z1888 u5 5) 37),Z2832,Z3835⟩,⟨(R u84 (R u82 Z997 82) 84),Z2170,(R u121 Z3132 121),Z3948⟩,⟨Z1358,Z2353,Z3359,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4085,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u30 Z1451 30),Z2408,Z3446⟩,⟨(R (R Z488 u66 66) u73 73),(R u101 (R u65 Z1698 65) 101),(R u84 Z2683 84),Z3718⟩,⟨(R u71 Z742 71),(R u101 Z1941 101),(R u57 Z2924 57),Z3882⟩,⟨(R u7 Z1149 7),Z2255,(R u128 Z3246 128),Z3973⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4107,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u30 Z1520 30),Z2488,Z3545⟩,⟨Z547,Z1787,Z2753,Z3762⟩,⟨Z776,Z2034,(R (R u121 Z2945 121) u122 122),Z3913⟩,⟨(R Z1205 u20 20),Z2275,(R u128 Z3306 128),(R (R Z4011 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4135,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1571,Z2597,Z3616⟩,⟨(R Z597 u92 92),(R Z1843 u44 44),Z2793,Z3820⟩,⟨Z809,Z2135,(R (R (R Z3076 u44 44) u58 58) u59 59),Z3932⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2333,Z3323,Z4046⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4151,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u30 Z1607 30),Z2645,Z3658⟩,⟨(R Z699 u94 94),(R u101 Z1892 101),Z2856,Z3859⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2193 u44 44) u59 59),(R u121 Z3144 121),(R Z3954 u114 114)⟩,⟨(R Z1366 u59 59),Z2365,Z3385,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4090,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1496 u94 94),Z2432,Z3469⟩,⟨Z503,Z1723,(R Z2694 u114 114),Z3733⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57),Z3895⟩,⟨(R u71 Z1169 71),Z2259,(R u128 Z3293 128),Z3977⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4111,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1553,(R u57 Z2499 57),Z3578⟩,⟨(R Z569 u44 44),Z1813,Z2760,Z3776⟩,⟨Z780,Z2064,(R u121 Z3029 121),Z3919⟩,⟨Z1217,(R u37 Z2291 37),(R u128 Z3310 128),(R Z4015 u86 86)⟩⟩,⟨⟨⟨Z334,Z4139,Z334,Z334⟩,Z1580,Z2606,Z3620⟩,⟨(R Z621 u5 5),Z1858,Z2811,Z3825⟩,⟨Z917,(R Z2142 u58 58),Z3105,Z3936⟩,⟨Z1342,Z2341,Z3331,Z4050⟩⟩,⟨⟨⟨Z440,(R Z4155 u114 114),Z440,Z440⟩,(R u30 Z1617 30),Z2649,Z3666⟩,⟨(R Z704 u94 94),(R u101 (R Z1904 u69 69) 101),Z2866,Z3863⟩,⟨Z1027,Z2205,Z3158,Z3958⟩,⟨(R Z1388 u92 92),Z2373,Z3413,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4075,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1393,Z2385,Z3427⟩,⟨⟨Z458,Z4160,Z458,Z458⟩,(R (R Z1653 u92 92) u94 94),Z2658,Z3696⟩,⟨(R u7 Z720 7),(R u37 Z1910 37),(R Z2883 u64 64),Z3874⟩,⟨(R u30 Z1091 30),Z2221,Z3225,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4096,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1504 30),(R (R Z2456 u44 44) u64 64),Z3501⟩,⟨Z519,Z1734,(R u37 Z2719 37),Z3749⟩,⟨Z765,Z2011,(R u121 Z2938 121),Z3905⟩,⟨Z1184,Z2266,(R u128 Z3299 128),(R Z4003 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z4120 u114 114),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1559,Z2544,Z3602⟩,⟨Z576,Z1824,Z2767,Z3786⟩,⟨Z796,(R u57 Z2080 57),(R u121 Z3040 121),Z3924⟩,⟨(R Z1232 u86 86),(R u101 Z2313 101),(R u128 Z3315 128),Z4037⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4144,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1585,(R Z2616 u59 59),Z3644⟩,⟨Z652,(R u37 Z1875 37),Z2821,Z3830⟩,⟨(R u84 Z948 84),(R Z2167 u122 122),(R u57 Z3116 57),Z3944⟩,⟨Z1349,Z2346,Z3351,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4080,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1413,Z2394,Z3437⟩,⟨⟨Z479,Z4164,Z479,Z479⟩,(R u37 (R u1 Z1677 1) 37),(R Z2670 u20 20),Z3712⟩,⟨Z728,(R u101 Z1936 101),(R u128 Z2894 128),Z3878⟩,⟨(R u7 Z1139 7),Z2252,(R (R Z3233 u59 59) u64 64),Z3970⟩⟩,⟨⟨⟨Z154,Z4102,Z154,Z154⟩,(R u30 Z1514 30),(R (R Z2461 u44 44) u64 64),Z3528⟩,⟨(R Z540 u73 73),(R (R Z1763 u66 66) u114 114),(R u101 Z2738 101),Z3758⟩,⟨Z773,Z2028,(R u121 Z2942 121),Z3909⟩,⟨Z1197,Z2270,(R u128 Z3303 128),(R Z4008 u86 86)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4132,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1564,(R (R Z2566 u18 18) u58 58),Z3613⟩,⟨(R Z593 u92 92),(R Z1839 u44 44),Z2773,Z3801⟩,⟨Z803,(R Z2112 u73 73),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3928 u114 114)⟩,⟨(R u57 Z1251 57),Z2329,Z3320,Z4042⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4148,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1603,Z2642,Z3651⟩,⟨(R u30 Z671 30),(R u101 Z1889 101),Z2834,Z3840⟩,⟨(R u84 (R u82 Z999 82) 84),Z2181,(R u121 Z3138 121),Z3951⟩,⟨(R Z1363 u59 59),Z2354,Z3372,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1473,Z2414,Z3454⟩,⟨Z493,(R u101 (R u65 Z1703 65) 101),(R u84 Z2691 84),Z3719⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57),Z3883⟩,⟨(R u71 Z1158 71),Z2256,Z3263,(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4108 u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u30 (R Z1521 u26 26) 30),(R u57 Z2490 57),Z3550⟩,⟨Z549,Z1788,Z2754,Z3763⟩,⟨Z777,Z2054,(R u121 Z3026 121),Z3914⟩,⟨(R Z1207 u20 20),Z2276,(R u128 Z3307 128),(R Z4012 u86 86)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4136,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1572,Z2600,Z3617⟩,⟨(R Z598 u92 92),(R Z1844 u44 44),Z2806,Z3821⟩,⟨(R u1 Z827 1),(R (R Z2138 u44 44) u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3933⟩,⟨(R u121 Z1274 121),Z2335,Z3324,Z4047⟩⟩,⟨⟨⟨(R u1 Z395 1),Z4152,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u30 Z1608 30),Z2646,Z3661⟩,⟨(R Z701 u94 94),(R u101 Z1898 101),Z2859,Z3860⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2194 u44 44) u59 59),(R u121 Z3149 121),Z3955⟩,⟨(R Z1367 u59 59),Z2367,Z3386,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4091 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1497 u94 94),Z2435,Z3470⟩,⟨Z509,Z1724,Z2700,Z3737⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1988 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3896⟩,⟨(R u71 Z1171 71),Z2262,(R u128 Z3294 128),Z3978⟩⟩,⟨⟨⟨Z247,Z4112,Z247,Z247⟩,Z1554,(R u57 Z2506 57),Z3579⟩,⟨(R Z570 u44 44),Z1814,Z2762,Z3778⟩,⟨Z782,(R u57 Z2067 57),(R u121 Z3036 121),Z3920⟩,⟨(R u84 Z1225 84),(R u37 Z2294 37),(R u128 Z3311 128),(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4140,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1581,Z2607,Z3632⟩,⟨Z628,Z1866,Z2813,Z3826⟩,⟨Z932,(R (R Z2143 u44 44) u58 58),(R u57 Z3106 57),Z3938⟩,⟨Z1343,Z2342,Z3333,Z4051⟩⟩,⟨⟨⟨Z444,(R Z4156 u114 114),Z444,Z444⟩,(R u30 Z1618 30),Z2650,Z3668⟩,⟨(R u7 Z710 7),Z1905,Z2869,Z3864⟩,⟨Z1030,Z2207,Z3166,Z3959⟩,⟨(R Z1389 u92 92),Z2374,Z3415,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4077,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1400,Z2388,Z3430⟩,⟨⟨(R Z461 u26 26),Z4161,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1659,Z2659,Z3707⟩,⟨(R u7 Z722 7),(R u37 Z1913 37),(R Z2884 u64 64),Z3875⟩,⟨(R Z1099 u18 18),Z2222,Z3226,Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4098,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1508 30),(R (R Z2458 u44 44) u64 64),Z3503⟩,⟨Z525,Z1735,Z2722,Z3754⟩,⟨Z768,Z2022,(R u121 Z2939 121),Z3906⟩,⟨Z1186,Z2267,(R u128 Z3300 128),(R Z4004 u86 86)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4122,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1560,(R Z2562 u58 58),Z3604⟩,⟨Z577,Z1825,Z2768,Z3787⟩,⟨Z797,(R u121 Z2093 121),(R u121 Z3041 121),Z3925⟩,⟨Z1235,(R u101 Z2317 101),(R u128 Z3316 128),Z4038⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4145,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1586,(R Z2618 u59 59),Z3645⟩,⟨Z653,(R u37 Z1876 37),Z2824,Z3831⟩,⟨(R u84 Z952 84),(R Z2168 u122 122),(R u57 Z3117 57),Z3945⟩,⟨Z1352,Z2347,Z3352,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1447,Z2401,Z3439⟩,⟨⟨(R u90 Z482 90),Z4167,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u37 (R u1 Z1678 1) 37),(R u84 Z2680 84),Z3713⟩,⟨(R u71 Z733 71),(R u101 Z1938 101),Z2908,Z3880⟩,⟨(R u7 Z1146 7),Z2253,(R (R Z3234 u59 59) u64 64),Z3971⟩⟩,⟨⟨⟨Z156,Z4105,Z156,Z156⟩,(R u30 Z1515 30),(R u128 Z2469 128),Z3530⟩,⟨(R Z541 u73 73),Z1765,(R u101 Z2742 101),Z3759⟩,⟨Z774,Z2029,(R u121 Z2943 121),Z3910⟩,⟨Z1198,Z2272,(R u128 Z3304 128),(R Z4009 u86 86)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4133,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1566,(R (R Z2567 u18 18) u58 58),Z3614⟩,⟨Z594,(R Z1840 u44 44),Z2774,Z3811⟩,⟨Z806,Z2117,(R (R (R Z3074 u58 58) u59 59) u64 64),Z3929⟩,⟨(R u57 Z1253 57),Z2330,Z3321,Z4043⟩⟩,⟨⟨⟨Z386,Z4149,Z386,Z386⟩,Z1604,Z2643,Z3653⟩,⟨(R u30 Z672 30),(R u101 Z1890 101),Z2837,Z3854⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2185,(R u121 Z3142 121),Z3952⟩,⟨(R Z1364 u59 59),Z2361,Z3382,Z4063⟩⟩⟩,⟨⟨⟨⟨Z88,Z4087,Z88,Z88⟩,(R Z1494 u94 94),Z2420,Z3458⟩,⟨Z496,(R u101 (R u65 Z1704 65) 101),(R u84 Z2692 84),Z3722⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57),Z3885⟩,⟨(R u71 Z1163 71),Z2257,(R u128 Z3291 128),Z3975⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4109,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u30 (R Z1523 u26 26) 30),(R u57 Z2493 57),Z3572⟩,⟨Z552,Z1791,Z2755,Z3767⟩,⟨Z778,Z2058,(R u121 Z3027 121),Z3915⟩,⟨(R u84 Z1213 84),(R u37 Z2278 37),(R u128 Z3308 128),(R Z4013 u86 86)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4137,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1577,Z2601,Z3618⟩,⟨Z599,Z1852,Z2807,Z3823⟩,⟨(R u1 Z830 1),(R (R Z2140 u44 44) u58 58),(R u128 Z3095 128),Z3934⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z2336,Z3327,Z4048⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z4153 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u30 Z1609 30),Z2647,Z3663⟩,⟨(R Z702 u94 94),(R u101 Z1899 101),Z2860,Z3861⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2195 u44 44) u59 59),(R u121 Z3150 121),Z3956⟩,⟨Z1378,Z2368,Z3388,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4092 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1498 u94 94),Z2437,Z3477⟩,⟨Z512,Z1726,(R u37 Z2703 37),Z3742⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),(R u121 Z2935 121),Z3898⟩,⟨(R u71 Z1172 71),Z2263,(R u128 Z3295 128),(R Z4000 u86 86)⟩⟩,⟨⟨⟨Z259,Z4114,Z259,Z259⟩,Z1555,Z2511,Z3596⟩,⟨(R Z571 u44 44),Z1817,Z2764,Z3780⟩,⟨Z785,(R u57 Z2070 57),(R u121 Z3037 121),Z3921⟩,⟨(R u84 Z1226 84),Z2299,(R u128 Z3312 128),Z4034⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4141 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1582,Z2610,Z3633⟩,⟨Z635,Z1867,Z2815,Z3827⟩,⟨Z935,Z2156,(R u57 Z3110 57),Z3939⟩,⟨Z1344,Z2343,Z3337,Z4052⟩⟩,⟨⟨⟨Z447,(R Z4157 u114 114),Z447,Z447⟩,(R Z1631 u64 64),Z2652,Z3670⟩,⟨(R u7 Z713 7),(R u37 Z1906 37),Z2875,Z3866⟩,⟨(R Z1044 u5 5),Z2217,(R (R Z3179 u58 58) u64 64),(R Z3961 u86 86)⟩,⟨(R Z1390 u92 92),Z2375,Z3417,Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226074 ok2226074)
