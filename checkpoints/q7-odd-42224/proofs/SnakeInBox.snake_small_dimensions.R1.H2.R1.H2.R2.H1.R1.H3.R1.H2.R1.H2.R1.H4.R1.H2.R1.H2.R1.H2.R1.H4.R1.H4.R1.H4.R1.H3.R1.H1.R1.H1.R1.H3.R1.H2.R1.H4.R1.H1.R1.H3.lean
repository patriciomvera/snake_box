import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13893058618) (lf 286739) (lf 286739)) (lf 103915728511141) (lf 14430134419) (lf 16846119099)) (node (node (lf 1812127763) (lf 139653412798566) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 69825498701855) (lf 3227927)) (node (lf 103914386186381) (lf 9298010295745849426076) (lf 108203214782563847118798918) (lf 3375461)) (node (lf 55528894341157) (lf 11953868503918561476612) (lf 16040960177) (lf 16912539772))) (node (node (node (lf 4630683653) (lf 126456722931776) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 1108007568553951382) (lf 14093884496544902529118)) (node (lf 10537312403) (lf 11437512780695877238806) (lf 6510338141) (lf 3195179)) (node (lf 6375612447) (lf 106115691405495) (lf 7449976939) (lf 3391859)) (node (lf 99517413499013) (lf 1704132) (lf 1007699) (lf 126454307012636))) (node (node (node (lf 86321394720901) (lf 17046683715) (lf 86321394720901) (lf 86321394720901)) (lf 11879702701) (lf 14832853147) (lf 17249067261)) (node (lf 14429905047) (lf 105016045559979) (lf 1153045214564843680) (lf 3473719)) (node (lf 53330676293661) (lf 7084410014100092207262) (lf 13429720636300764741676) (lf 3359103)) (node (lf 8486322024707295297670) (lf 6241755205) (lf 2023543) (lf 138550008840236))) (node (node (node (lf 1302663) (lf 15435874388) (lf 1302663) (lf 1302663)) (lf 3557187619) (lf 105180088500219139439820828) (lf 3293443)) (node (lf 10404369013426501148690) (lf 103916399599773) (lf 13134568226422340206660) (lf 3227975)) (node (lf 8265006124671624773776) (lf 141300197630113) (lf 139104127393965) (lf 12885426183)) (node (lf 129205167038635) (lf 909391) (lf 8523849851) (lf 105565330604086)))) (node (node (node (node (lf 1335429) (lf 125356808634426) (lf 1335429) (lf 1335429)) (lf 8707709976289488486564) (lf 5704933397) (lf 208915598884956)) (node (lf 10403111059) (lf 1387137825643986964) (lf 123710025195735) (lf 3277083)) (node (lf 121508719730837) (lf 35738356244511) (lf 127008828350631) (lf 3359079)) (node (lf 11611185315) (lf 15369543813) (lf 17248919729) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 688195) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 712789) (lf 14093884494345342271550)) (node (lf 12147990677) (lf 100617327796375) (lf 6510321697) (lf 3244337)) (node (lf 10805829783) (lf 106115691372719) (lf 16040960235) (lf 3408249)) (node (lf 1368103) (lf 745539) (lf 13651140118577370775602) (lf 100067101294636))) (node (node (node (lf 95118293049477) (lf 14362001487) (lf 95118293049477) (lf 95118293049477)) (lf 12953460909) (lf 9224371956933029675162) (lf 17249067201)) (node (lf 7896026205551422750854) (lf 9224227824150620029098) (lf 15504023779) (lf 3440955)) (node (lf 12953329823) (lf 9371810785588483047582) (lf 139104127639781) (lf 3473791)) (node (lf 11812520100) (lf 14027432133) (lf 974903) (lf 105565196386356))) (node (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 139103053766813) (lf 3514795)) (node (lf 120409073885339) (lf 106115557138589) (lf 125909316706469) (lf 3293515)) (node (lf 2886000675) (lf 9445602264933595480224) (lf 13503516619794991923246) (lf 1695879)) (node (lf 837765199746654370) (lf 1958095) (lf 8523833451) (lf 13893025846)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 139105067180221)) (node (lf 1220629) (lf 103366241173652) (lf 123710025162911) (lf 3178785)) (node (lf 8117414157133615939732) (lf 69823350956087) (lf 1108016365720846502) (lf 3211631)) (node (lf 125905692565667) (lf 15503909063) (lf 130857723101360) (lf 10469531676))) (node (node (node (lf 882795696851353733) (lf 15033172035) (lf 882795696851353733) (lf 882795696851353733)) (lf 12819226791) (lf 6376104027) (lf 141304358756543)) (node (lf 1237015) (lf 1107989974220161174) (lf 123710025212065) (lf 3391797)) (node (lf 14966579355) (lf 140200686117023) (lf 16040943787) (lf 3187075)) (node (lf 11745419427) (lf 1679555) (lf 2023603) (lf 13087637548))) (node (node (node (lf 918828892453707908) (lf 15435874383) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 68725718605853) (lf 141304224555201)) (node (lf 10738647188) (lf 9224227823600260169882) (lf 15504007331) (lf 3408193)) (node (lf 12953329821) (lf 175926223028272) (lf 15906676941) (lf 11543085063)) (node (lf 1400875) (lf 15906480325) (lf 17114783975) (lf 12080283700))) (node (node (node (lf 11879587985) (lf 125359358771296) (lf 11879587985) (lf 11879587985)) (lf 12148170915) (lf 139103053652125) (lf 3211535)) (node (lf 981871590655615122) (lf 139101174472861) (lf 1062975421309026468) (lf 3490133)) (node (lf 11476983971) (lf 581699) (lf 17114718439) (lf 14362402902)) (node (lf 26941055131685) (lf 1843409) (lf 17114833147) (lf 125356540198966)))) (node (node (node (node (lf 1089541) (lf 12885590080) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 122609976533143) (lf 1153060609606779068)) (node (lf 46731190509573) (lf 1499191) (lf 140202699579551) (lf 3211559)) (node (lf 1302559) (lf 34638576148511) (lf 9076870067985174806694) (lf 3309935)) (node (lf 15369347237) (lf 13960265924) (lf 1007735) (lf 10469670940))) (node (node (node (lf 1237127) (lf 15435874371) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 6107586587) (lf 9445881521099733975230)) (node (lf 12282159251) (lf 11584834533905444192282) (lf 1153045214564942032) (lf 3522869)) (node (lf 1318945) (lf 140200551866543) (lf 68726792478765) (lf 3416479)) (node (lf 15503581351) (lf 1794243) (lf 1859795) (lf 117659287601196))) (node (node (node (lf 647215) (lf 17047347326) (lf 647215) (lf 647215)) (lf 12953460881) (lf 68725718556749) (lf 3195139)) (node (lf 1269787) (lf 139101174472891) (lf 59930430972003) (lf 3547567)) (node (lf 12953329809) (lf 175926222913568) (lf 15906480301) (lf 12214255623)) (node (lf 10994736874783114616866) (lf 15906480269) (lf 16577781943) (lf 126455917625396))) (node (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 12282388627) (lf 1135028616763637916) (lf 3326223)) (node (lf 51129505521691) (lf 139100905906333) (lf 61029942616163) (lf 3318163)) (node (lf 29140078338083) (lf 1630403) (lf 131407411994799) (lf 15301927012)) (node (lf 59926672416805) (lf 1728595) (lf 17114816747) (lf 105565599039546))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482936890) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304812884133) (lf 14698569875) (lf 2072701)) (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 169328347856932) (lf 69825364451415) (lf 3277079)) (node (lf 121508719730843) (lf 1564735) (lf 108203214782563847118798886) (lf 3391845)) (node (lf 55528357404677) (lf 11953940565910645915652) (lf 17248936145) (lf 17046683655))) (node (node (node (lf 4630814725) (lf 138551351017536) (lf 4630814725) (lf 4630814725)) (lf 11879702699) (lf 1108003719927611542) (lf 14093884496544902529086)) (node (lf 12147925139) (lf 11437512784544503480342) (lf 53332690051105) (lf 3244331)) (node (lf 2080595991) (lf 106115691405487) (lf 7315742763) (lf 3424627)) (node (lf 125905692565637) (lf 647245) (lf 1007667) (lf 138548935098396))) (node (node (node (lf 95117487743109) (lf 17047249022) (lf 95117487743109) (lf 95117487743109)) (lf 12953460911) (lf 14967070931) (lf 141304359002337)) (node (lf 100615985488019) (lf 105016045559963) (lf 1153045214430625952) (lf 3522871)) (node (lf 53330676293649) (lf 9371810785588751548590) (lf 15906726117) (lf 3383707)) (node (lf 11879637157) (lf 7315497029) (lf 1040503) (lf 139649520484396))) (node (node (node (lf 1433735) (lf 16912449620) (lf 1433735) (lf 1433735)) (lf 3557187603) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 87421711769747) (lf 139100906021037) (lf 13134568226422340206628) (lf 3195211)) (node (lf 1335331) (lf 869299194305052832) (lf 9298226494919463764140) (lf 12886007872)) (node (lf 102816082649251) (lf 1712335) (lf 8389615723) (lf 12214362166)))) (node (node (node (node (lf 1597573) (lf 126456320278586) (lf 1597573) (lf 1597573)) (lf 8707655931444491223180) (lf 6241820741) (lf 1711436586065690716)) (node (lf 12013723795) (lf 169328347742228) (lf 140202833862875) (lf 3326235)) (node (lf 121508719730829) (lf 69823350956091) (lf 131407143297191) (lf 3457383)) (node (lf 12148056227) (lf 1026932878448541828) (lf 15906513073) (lf 100066027552796))) (node (node (node (lf 11074183301) (lf 1597524) (lf 11074183301) (lf 11074183301)) (lf 11745452199) (lf 794711) (lf 141304358985967)) (node (lf 12147925125) (lf 105015642742935) (lf 6510223393) (lf 3260721)) (node (lf 12819112095) (lf 106115691372703) (lf 15906726115) (lf 3424633)) (node (lf 56628540203047) (lf 876635) (lf 2056439) (lf 102266124582956))) (node (node (node (lf 112711552966797) (lf 15033172047) (lf 112711552966797) (lf 112711552966797)) (lf 11879686289) (lf 1810525) (lf 141304358772929)) (node (lf 10805764245) (lf 9224227824150620029082) (lf 15772459235) (lf 3522875)) (node (lf 15100813471) (lf 9371806279240076607646) (lf 130307900350637) (lf 3539327)) (node (lf 1360036) (lf 14832771277) (lf 8523800679) (lf 13087703092))) (node (node (node (lf 3288604689) (lf 126458199326806) (lf 3288604689) (lf 3288604689)) (lf 3959840803) (lf 139103322218701) (lf 3547567)) (node (lf 102815008776339) (lf 139101174472885) (lf 130307497435301) (lf 3342667)) (node (lf 6644097059) (lf 1153027620231053472) (lf 16040943847) (lf 688135)) (node (lf 1053937981860438178) (lf 15101206733) (lf 8523833435) (lf 12214501430)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 1761367) (lf 139104127525053)) (node (lf 29139004465171) (lf 99517749035156) (lf 140202833862815) (lf 3277089)) (node (lf 8117414157133615939724) (lf 69823350956079) (lf 1071983720075411622) (lf 3244399)) (node (lf 125906229436579) (lf 8486466157489704943750) (lf 1153052362329948336) (lf 13087506460))) (node (node (node (lf 188423) (lf 15033983072) (lf 188423) (lf 188423)) (lf 16040452263) (lf 6241869907) (lf 140203773386943)) (node (lf 47832447049751) (lf 1107986125593821334) (lf 141302345490593) (lf 3424565)) (node (lf 12819095703) (lf 105015911309487) (lf 9224444023324234498218) (lf 3219847)) (node (lf 12282290339) (lf 1794253) (lf 2056419) (lf 11543371820))) (node (node (node (lf 647185) (lf 16912449615) (lf 647185) (lf 647185)) (lf 12953460881) (lf 68725987057749) (lf 17248821441)) (node (lf 1228948) (lf 106115557187765) (lf 15772442787) (lf 3440961)) (node (lf 15100813469) (lf 175926223028256) (lf 15906676909) (lf 11543830572)) (node (lf 32438747504683) (lf 13758931085) (lf 17114783959) (lf 117659824472116))) (node (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (lf 12148170899) (lf 1135030266232520908) (lf 3244303)) (node (lf 981886983952629915) (lf 103915996946589) (lf 125909249589412) (lf 3244381)) (node (lf 12013854883) (lf 680003) (lf 16040911023) (lf 15033171975)) (node (lf 59926672416811) (lf 15101206673) (lf 16980599019) (lf 126456051843126)))) (node (node (node (node (lf 2483134469) (lf 117660629778496) (lf 2483134469) (lf 2483134469)) (lf 3154468903) (lf 135804116066455) (lf 1139548160517701820)) (node (lf 46732801187861) (lf 11437260579116744491030) (lf 8265145767599913156766) (lf 3227943)) (node (lf 2214846491) (lf 69823216705591) (lf 7047274597) (lf 3342703)) (node (lf 12148056197) (lf 13960265924) (lf 974947) (lf 117658213859356))) (node (node (node (lf 1368199) (lf 15436636262) (lf 1368199) (lf 1368199)) (lf 35737416622125) (lf 14967087323) (lf 9445881521099197104318)) (node (lf 14429642899) (lf 11585104751532957909034) (lf 1013431976714698912) (lf 3359031)) (node (lf 35736342749213) (lf 140200551866527) (lf 68726792429645) (lf 3441021)) (node (lf 15503646887) (lf 1925315) (lf 1859763) (lf 123156845821996))) (node (node (node (lf 9961593105864873607174) (lf 14362001492) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466419) (lf 51132995575837) (lf 3227907)) (node (lf 32437539397651) (lf 103916399665325) (lf 59930430971973) (lf 3178821)) (node (lf 15100813457) (lf 106115691421873) (lf 139104127590605) (lf 12214919222)) (node (lf 96218878664867) (lf 8707854109071898083468) (lf 16577650871) (lf 138550545711156))) (node (node (node (lf 1543675923) (lf 138553766936676) (lf 1543675923) (lf 1543675923)) (lf 12550824099) (lf 1135030266232406172) (lf 3178773)) (node (lf 51129505521685) (lf 7084401006900703232156) (lf 57731273482279) (lf 3342687)) (node (lf 55528357404707) (lf 1728707) (lf 140203773452463) (lf 15435874311)) (node (lf 97318390292621) (lf 5839167571) (lf 17114816731) (lf 12482797626))))) (node (node (node (node (node (lf 1106053) (lf 117660227125306) (lf 1106053) (lf 1106053)) (lf 130303739076749) (lf 6241820755) (lf 1711436586065690716)) (node (lf 10403094675) (lf 169328347856916) (lf 69825364418591) (lf 3195163)) (node (lf 103914386137229) (lf 35738356244535) (lf 108203214755541699262988326) (lf 3424613)) (node (lf 55528894275589) (lf 15369609413) (lf 17248936113) (lf 17046757502))) (node (node (node (lf 10000375941) (lf 139650862661696) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 1108007568553853078) (lf 14093884496544902398014)) (node (lf 99516339626131) (lf 93696104730988573316399126) (lf 6510338129) (lf 3309867)) (node (lf 6375596059) (lf 106115691405471) (lf 7449960547) (lf 3252619)) (node (lf 125906229436549) (lf 745551) (lf 811059) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 688207) (lf 95118293082253) (lf 95118293082253)) (lf 1450159) (lf 16846151899) (lf 141304359002305)) (node (lf 118209782145171) (lf 105015911211163) (lf 1859683) (lf 3359035)) (node (lf 10625756950164884652048) (lf 9371810785588751548574) (lf 16980484331) (lf 3408255)) (node (lf 11812520100) (lf 7315628109) (lf 974951) (lf 100067638165556))) (node (node (node (lf 1433759) (lf 17046683732) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 139103322218715) (lf 3416479)) (node (lf 102815008792731) (lf 139100906021021) (lf 13134550210374361710628) (lf 3244363)) (node (lf 2617548835) (lf 1153027620231151792) (lf 1957999) (lf 1597575)) (node (lf 129205167055019) (lf 1695943) (lf 8389615707) (lf 13087719478)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 8707709976289488486540) (lf 6241820693) (lf 208915598770268)) (node (lf 14161207443) (lf 103915996881045) (lf 123710025195679) (lf 3391773)) (node (lf 6936696433977169445004) (lf 35738356211759) (lf 135805189808295) (lf 3228009)) (node (lf 15369281699) (lf 1630279) (lf 140753462198480) (lf 102265050841116))) (node (node (node (lf 13221666949) (lf 14362001475) (lf 13221666949) (lf 13221666949)) (lf 12819226795) (lf 794709) (lf 141304358887647)) (node (lf 99516339626117) (lf 855784546461073558) (lf 12986944728738600452128) (lf 3309873)) (node (lf 14966595743) (lf 140200686117047) (lf 16846266603) (lf 3449251)) (node (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 2023651) (lf 105564659515436))) (node (node (node (lf 774704907479523460) (lf 15034081376) (lf 774704907479523460) (lf 774704907479523460)) (lf 1450157) (lf 68725987057755) (lf 17249050849)) (node (lf 10738647188) (lf 9224227824150619963546) (lf 15369789603) (lf 3350935)) (node (lf 123708011454623) (lf 1581121) (lf 139104127639725) (lf 10469212167)) (node (lf 1441958) (lf 15906513101) (lf 8523800663) (lf 12080242740))) (node (node (node (lf 10805715085) (lf 138552827412566) (lf 10805715085) (lf 10805715085)) (lf 12282405043) (lf 123709890863261) (lf 3383707)) (node (lf 120409073868947) (lf 106115557073053) (lf 129757741859012) (lf 3457357)) (node (lf 11208532131) (lf 1153027620096835744) (lf 17114718443) (lf 1106004)) (node (lf 1053944579064422562) (lf 1712333) (lf 8523833403) (lf 117659958689846)))) (node (node (node (node (lf 1597603) (lf 12885549120) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 52232641470487) (lf 1153060609606910172)) (node (lf 46732801122323) (lf 846776247694688404) (lf 140202699612375) (lf 3293473)) (node (lf 8117414155484147122316) (lf 69823350956063) (lf 1108012517094375590) (lf 3260783)) (node (lf 12148121765) (lf 14027382981) (lf 140753461969072) (lf 10469629980))) (node (node (node (lf 319495) (lf 15301640259) (lf 319495) (lf 319495)) (lf 16040583343) (lf 6241869851) (lf 9445881521099734106334)) (node (lf 10256777031044682629126) (lf 1107989974220062870) (lf 141302345474257) (lf 3473717)) (node (lf 14966579351) (lf 105015911309471) (lf 1941613) (lf 3375485)) (node (lf 15503515811) (lf 1925325) (lf 2056403) (lf 13892943916))) (node (node (node (lf 385055) (lf 16913129596) (lf 385055) (lf 385055)) (lf 1581233) (lf 68725987057741) (lf 1157564759124213952)) (node (lf 1310870) (lf 106115557187757) (lf 8634112179769926238370) (lf 3506497)) (node (lf 106113677893777) (lf 1441187619047604256) (lf 16980484301) (lf 12080021511)) (node (lf 32438613270563) (lf 15906611405) (lf 17114783927) (lf 123157382692916))) (node (node (node (lf 14027202705) (lf 138553498501216) (lf 14027202705) (lf 14027202705)) (lf 12550856883) (lf 1008927827197264028) (lf 3260687)) (node (lf 1286173) (lf 139100905971885) (lf 129757741613220) (lf 3277149)) (node (lf 8338730055520019054755) (lf 811075) (lf 17114718383) (lf 15033491552)) (node (lf 59926403964965) (lf 1712273) (lf 16980599003) (lf 138550679928886)))) (node (node (node (node (lf 4630618117) (lf 123158187999296) (lf 4630618117) (lf 4630618117)) (lf 7449468971) (lf 1108007568553951430) (lf 1153060608667254972)) (node (lf 46732801122309) (lf 11437512784544503578662) (lf 9371954918371161129118) (lf 3309863)) (node (lf 2214846487) (lf 69823216705583) (lf 197919140266084) (lf 3482023)) (node (lf 15369412773) (lf 1622212) (lf 974899) (lf 123155772080156))) (node (node (node (lf 1630343) (lf 16912449603) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 14832853203) (lf 9445881518900173848766)) (node (lf 12282224791) (lf 11585104751532957909018) (lf 1153045214564941984) (lf 3408183)) (node (lf 53330676293663) (lf 140200551833775) (lf 68726792429613) (lf 3473789)) (node (lf 127005875298467) (lf 1925339) (lf 1728691) (lf 125355869110316))) (node (node (node (lf 1302673) (lf 15033172052) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 68725718556701) (lf 3252619)) (node (lf 50031738724379) (lf 103916399665309) (lf 59930430971941) (lf 3227973)) (node (lf 15101075617) (lf 141300197744817) (lf 139104127590573) (lf 12482723847)) (node (lf 102816082665643) (lf 647239) (lf 25233899624) (lf 139650057355316))) (node (node (node (lf 1812111379) (lf 139653278580836) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 1826911) (lf 3162391)) (node (lf 10478164980977407000588) (lf 9298023808194401697948) (lf 61029942616103) (lf 3490145)) (node (lf 55528894275619) (lf 1859779) (lf 9372022478413690945710) (lf 15436144742)) (node (lf 95119232770189) (lf 5704933395) (lf 17114816699) (lf 13087752250))))) (node (node (node (node (node (lf 1204357) (lf 123157785346106) (lf 1204357) (lf 1204357)) (lf 6936768500368374268044) (lf 5704933445) (lf 208915598884972)) (node (lf 14161191059) (lf 1387137825643986964) (lf 105784551419033653416149022) (lf 3244315)) (node (lf 121506572181645) (lf 35738356244527) (lf 108203214782563297027211302) (lf 3457381)) (node (lf 10773348923200854310916) (lf 13758931077) (lf 16040730801) (lf 94568469331996))) (node (node (node (lf 11074117765) (lf 1597519) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 9076798001593970114710) (lf 14093884496544365527102)) (node (lf 10537312389) (lf 105015642841255) (lf 6510338081) (lf 3178801)) (node (lf 10805829787) (lf 140200686117051) (lf 7449960491) (lf 3375481)) (node (lf 8412526040113556504708) (lf 876623) (lf 679987) (lf 98967589650476))) (node (node (node (lf 112711552868493) (lf 1695828) (lf 112711552868493) (lf 112711552868493)) (lf 12953460911) (lf 14967070875) (lf 17249067233)) (node (lf 118209782210711) (lf 7010609527555859234970) (lf 6913040483) (lf 3391803)) (node (lf 10805829789) (lf 9371810785588751483038) (lf 15906726061) (lf 3441023)) (node (lf 11812520100) (lf 100344827939109294114897932) (lf 974935) (lf 102266661453876))) (node (node (node (lf 927837191354318982) (lf 123159664394326) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 123709890977949) (lf 3449251)) (node (lf 102814874558611) (lf 106115557138605) (lf 13134568224772871192612) (lf 3260747)) (node (lf 2885984291) (lf 1153027620231151776) (lf 69826438291503) (lf 1105999)) (node (lf 129205167022243) (lf 1827023) (lf 8389615675) (lf 12214460470)))) (node (node (node (node (lf 1335431) (lf 139650460008506) (lf 1335431) (lf 1335431)) (lf 8707709974640019669132) (lf 5704818709) (lf 141304224768189)) (node (lf 7748434236364146507923) (lf 103366241173668) (lf 140202833862871) (lf 3522845)) (node (lf 8117288054694580748428) (lf 35738356211743) (lf 1108016365720846534) (lf 3309933)) (node (lf 99517413499043) (lf 12027664488512300269574) (lf 140753462198448) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 16040452267) (lf 1794139) (lf 141304358887615)) (node (lf 810733704834072708) (lf 1107989974220161190) (lf 123710025212113) (lf 3375413)) (node (lf 12819095707) (lf 140200686117039) (lf 15906726059) (lf 3539321)) (node (lf 10847144907794593103878) (lf 1695949) (lf 2023635) (lf 11543273516))) (node (node (node (lf 918820095555379332) (lf 15301640271) (lf 918820095555379332) (lf 918820095555379332)) (lf 12953460909) (lf 68725718605909) (lf 17249050817)) (node (lf 10738647188) (lf 9224218816401005428890) (lf 15772475619) (lf 3375425)) (node (lf 10805813393) (lf 35738356162593) (lf 16980484325) (lf 10470088732)) (node (lf 1441956) (lf 14832738501) (lf 8523800631) (lf 13893009460))) (node (node (node (lf 11879456909) (lf 139652339056726) (lf 11879456909) (lf 11879456909)) (lf 12550840499) (lf 139103322218653) (lf 3162383)) (node (lf 837756402579759250) (lf 139101174472877) (lf 129757741858980) (lf 3424597)) (node (lf 11476967587) (lf 565315) (lf 16040943791) (lf 14362001415)) (node (lf 1417261) (lf 15101206733) (lf 8255135803) (lf 123157516910646)))) (node (node (node (node (lf 873787397950718084) (lf 13893107776) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 118211661586583) (lf 1153060609606910140)) (node (lf 29139004465157) (lf 103366241058964) (lf 140202699612319) (lf 3178789)) (node (lf 8117414157133615890572) (lf 34638576148527) (lf 1108016365720617126) (lf 3285391)) (node (lf 11611185285) (lf 13960265924) (lf 140753327751344) (lf 13892812828))) (node (node (node (lf 581639) (lf 15302418532) (lf 581639) (lf 581639)) (lf 8781505959783715651750) (lf 6376087579) (lf 9445881521099734106302)) (node (lf 10671546515) (lf 1531963) (lf 141302345474209) (lf 3506485)) (node (lf 14966841503) (lf 140200551866551) (lf 68726792478821) (lf 3391869)) (node (lf 12282355879) (lf 1794255) (lf 2056371) (lf 11543412780))) (node (node (node (lf 647199) (lf 17046683727) (lf 647199) (lf 647199)) (lf 1450129) (lf 68725987057693) (lf 3162371)) (node (lf 1310868) (lf 106115557187741) (lf 1876069) (lf 3522881)) (node (lf 123708011454621) (lf 1441187619047604256) (lf 16980484269) (lf 12080701492)) (node (lf 58827831877675) (lf 14832738445) (lf 16577781975) (lf 125356405981236))) (node (node (node (lf 936845490254913676) (lf 139653010145376) (lf 936845490254913676) (lf 936845490254913676)) (lf 12282388643) (lf 1135030266232520860) (lf 3293455)) (node (lf 18143888236565) (lf 139100905971869) (lf 1892455) (lf 3277151)) (node (lf 1351717) (lf 1614019) (lf 140203773485287) (lf 15301640199)) (node (lf 26941055082509) (lf 15101206673) (lf 16980598971) (lf 139650191573046)))) (node (node (node (node (lf 2483200005) (lf 125357211287616) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 999917328870719638) (lf 2089087)) (node (lf 10182981046450943836164) (lf 11437512784544503578646) (lf 1843297) (lf 3326247)) (node (lf 4228128799) (lf 69823216705567) (lf 1925227) (lf 3359091)) (node (lf 15369281669) (lf 1704134) (lf 1007715) (lf 125354795368476))) (node (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (lf 1369121227842879504) (lf 16846135515) (lf 9408965512754617893054)) (node (lf 14429708439) (lf 11585104751532957843482) (lf 9445746397716005126304) (lf 3424567)) (node (lf 35736342732817) (lf 140200551833759) (lf 68726792233005) (lf 3539325)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 1126035161941164210) (lf 126455380754476))) (node (node (node (lf 1433745) (lf 15301640276) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 68725718491165) (lf 3285391)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 57731139018789) (lf 3342661)) (node (lf 123708011454609) (lf 141300197744801) (lf 130307497500845) (lf 12483354682)) (node (lf 102815948431523) (lf 778319) (lf 2056315) (lf 102266795671606))) (node (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 6863008549520194945170) (lf 69825498701911) (lf 3211543)) (node (lf 10478164982626875768844) (lf 9298023808194401632412) (lf 61029808365607) (lf 3514795)) (node (lf 29140078338053) (lf 1613893) (lf 16040960209) (lf 16912449543)) (node (lf 130303739125901) (lf 14698602707) (lf 16846250171) (lf 12482895930))))))
set_option maxRecDepth 524288 in
private def p2480437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc42488489077e150c06a84b302b6165c481c24500cd1bc61f8874f0976052c0ad893a883706342778543077e122425c84bb0b12052c0ad8961039105ce3ce83f107420e241c2837f073e1e4c3cc874f08961bc429a854f0aa613ac3d18479087610fc22089a3002e240c20d85bf02e6072a481c74f0f260fc41d083890f320dfc4d180170842176c2e9878b0f4a178430287370cca1b44486816d123e095c481490d815e033c09c815d121a1e3a4d1c0bb084216c42ed808f0f160244051878904ba199c14246f188961e741f883a107120e141bf87930f321d3c2778177031a067400b87890176268c3d18479087611043788421012216c404749a38f3a0fc4301864d0b2e095c4d14a078a86132c2764a058ae206ec2884a01940227e43ce49818be22602500ca010bb9253e12c894e94070fd40334a0193fa1e942e085c50b8e17243d0879b0f16123c06089ff872210924fec5c30bb927ee038822900cd27e6216879893ef097c14149f5898e138a4f9c7330cb127c62f0860693df097c14488cd0c0d27b6396873a9367187430c85450aaa26ca4f5c39112f616e428a46298262111c24e46278c52166431349e98bda0aea4f3c59d0b4618924f2c64d10b9278e2ba82450b2927860a88153103925de119822903991bc633382890b46169c30484110e7619a639686ee8ccf1acc35b86670cd21cec378897693bf173c18d829e92e305744b8493f8c9a24fa4eec5a30c11276e4e8806701ca0cd416549d183ba27424e3c1dd138d276611881cc884f0e4421349d7899a13ba4eac6e30759274e13283050579274619982c883ff07fc08949cf86720cec03349cd885a20724e5c6431393123c2e98638920309dc48049c781ca019a4e2c1df059d270e0a980ce92bf0c8c4af49c188fe18924d1c9a301a926fe1208066937b0b9430c49bb866e0ac24dcc1b706660ab24dbc3eb098526d62f989b38bea0efa4d8c46f135f054c49249a392a21d3c3d1879d07e2052c4c8893b1346019a4d6c32f0662019a0b6c1cd02da073a4d5c1b700cd26a612281cc934f09344d2c199039d268e122894a9343054c06a499f84fa09ec00b499d831a072a4cdc4c909d926660c78294932f1574277468d8e721a324cac5350b21264e2a784ee932309342ab8596931f06544c6c24d039d262e2ea833f056126261e883cf0c29261e0dd81ca930b0bd414749838be218524c0c5710c6d243e145890f0d6124ee1f8839f07ca019c12281cd039e08cc49d497f8bfa0b424bec4290fa525ee1c885d70845243e332890e928b178429e86068daf1b5c1ac493b87e2164427583a0920706744a289030526028c06a8919044a0674481893b002e221427984ef02e20e142c5854f0a860e7c17f83e500ce0efc095860105a125e62f3860892ef10442d0860892eb16b42774973856216ac165473d8e3a1cf24b8c65106d925be0c4824112db06c40e4496b8852206a4b4c1b304ee0aca4b3c1b303892596263851b09c9258e4a38016915b22b427243d9840e08241ec804e92c306c4033495f864a019a4aac1b712aa0ca44aec5b10569256e00b81b304ee0ab24acc22712af04ac033495586520ab24a9c243036e07324a8c3e307ca0e7a335c66b0d1d253e12180668e071ce4381494d885a1f424a5c1cf039a05b40d3494983160a3a4a3c37706f20e724a2c37706fa13ca4a1c271051d2506216885e927f155c30b493d873e0e741e4838a927716e42dd84cd002e028c04749398aa6093c469c3f10ca6165a36bc6d711a6177249bc67f0e661a1249ac27301460a42499c24d04aa1eb2471c8e30e0524c60cc81c8925f2244368492d8e661a82495c26f051d24a628d85dc905720ac00b492787e20e7a492c3f109851c16396870492471ff43af80169243207c0ae8870923f057406a491d84aa163a48dc4fd0c4524660ce81ca922f09542ca44ff89fe188a33ec7310cf9245618d86249227016c1d686710e661b8a488c3110dff22e41a846fd8dfe1bf2487c6d106b12436188835291f723ec3a046c38cd61b0a485c7430e812426396872a920f132428849058e121c9a481c27304e2005a480c279002d23fe3a388fd8e5a1afa47dc7430d9d23e62368467077d23de33586b891eb16a4304871f11e71d0c39a48f188ba1822477c177039d23b60ad806691d719b41fc88e98e3e16a2473c25502920daa33cc0450421198e02d86630cf1239635888e38cca1ca42ee48e1808a01da46fc181050523760b881c091b706a40e448d9829a057c03348d784aa071a46ac7270bb9234e335872e91a30aec30381f306a1233e12b81cc919b227439d48cb8cd21bc2464c15b0981231e12f828483db0844106816f03d923161a988c38da2230639c8736917f067414948bd880616fa45dc5030e021c263a1870891730a7445bc6cf116b1d0c35d48b386a61cac39686d29163000c02d86590e6619c232ec0030cb7197432d48af89c622b635a88ab8e3a1c1a454c25d0509229e33586d6914b119423583be9147000c1d6865b0e4a1b92450c563113f0ef423c489d8cce1aca44dc5e70c0d226630388978bba225639b87390e51224e39488918e721ac2447c05b047e19bc39886a6911b062c0cd8016911706ec0e643bb8776005a444c46908e20efa443c85b08562172442c28f0522028c055818b002d) (ReplayFast.packedGroup 6 0xb342db82c69473170c51c493982ee072219fc33f12712a36216847a938f271c1064a778b8e17243f64a6d87ea238249cc60314da11dc12a8a8c89e30114086433f952a194c1f8824f09e2165449c833f000a002c0cb8a8f039210ec1198a76867f0fc42cb83d5067d0e2e1bb838a867f0cfc1c583a0952b0fc432986030f621d4c3da84290f7228cc260843b0922253c54748f988521ee2193c2d5064e0da23fec7fd11f21e32545c5710b291cae07a847889e3093c53744098fc210242e4844b0bba1cac396873b09e22094377c5e10c1115e62ff83be89e3172422585dd0e561cb439d89790ff21c9c3a186bb09e20fe43d68763102e204c2fe89cd0c7a026c3c7846d08ce0b841df857903c2267c0248197041d18f62e485dd0e5e1b6435c88a88af3097440b88130122026c3c7846705c2270c1df80b103c20a7c18182c889f702ec21044f18b9214d422585dd0e561cb439d860c8963066426484f088130fe43d68763102e204c2168429103a206c2bc88210a3624cc4d2881e87f3112c31e8a8b1026205c3b188250bc2170c30487350e6e1cfc3a187390db21aec38f87290d720fe43f0825d0bba0a1421684290122102404d881d103616a43c789c30af202c441084fb05410fe631e8a8b089620942f086090e761cb4377844b085a10a440e881b07e203042ed83a101a60fe41bf809108210fe640b83f907f6206c0608421096203524d5c2b1055e02f44d54a9382ee0a0a4f6c5e113d92a3e2ca859707aa14a41df4a8b8c0628cc2168a8b151d2a461908300951f11dc536877504aa2902546c1cd00762902545c65307e21304544c3e708760954543c5950b2e0f542948947077d28ce0a8815d08ed26de18185650c4510f621e843b08391afe2e18a328af3175c1c8890d15060e7c4db83bf095e0fcc2bc86bf08492a1604880d695070f3c1ce4a8186560ca40334a7f85ae1e2a19fc37706f20e5a19ec33d067e019a53ec3f3098129ee3b188170baa10a440d848f01820354210815b0b7a255a53ac42914e929e62e38a759436206a538c0cf01220a1235fc0bf00cd18f635f81ef0c060a043238a7504aa05741b5836d064e29c4180463b8c7a16ac31d4a7791b2130253ac6bf07e21d8c40b86470852206c24789e311da130244fc3b5113d29ce1f8848f09811afe21686be94e3192412a836d0212035a537c3e907c61652536c3b1077211ca426c1b90af6144235fc81d0c0611dc0a88649109a1dd40f7844b050229b43f785c904ba29bc1818327065e0cc440380670bce094c1b68109019a02c414f86bf0d761cb43a186c90e761abc15d860b03ea26d2537c60308ee0544426877514160dac1b382430212019c06880bf08f710a4433447788f60ecc23b4a6d865a17545058a6d036e019c05e814905620d9c13a830102120332536c5d5055e0ad42db80c1017a18e421d849a94d70a144f6c6b313da1822534c37f0741299e058847d0841299626484cb0af9298e29881ea94c3067c2774a5f8312077c1034a5d8556073252dc25f051129662f0862494af01140a781168caf1cc432b80028dbb1c9436e4a55842e0a72529c5d10ae2143a528c423084a0ffc24e4a4f84920d92526c3d7009d292e2f38a4988ae1822375c6eb0759291e13782db0529291612e82a092af0acc158823112ad12c6096843b09621272521c2e9052d29060a880d702da28fe05380a1002d1c1e38384e2936f0e44486850f099e0efa4dac25d050522962ff8601077d1cf627087078e7a1c1a446c67100b519b635d866d0d9e0d4a442c5f101e62192332c30306d5183e2e485dc81e717c44218859136a19943c285f70bea17cc2db842d085221dc43788a5110a0bdc30789b7029623b4079888d0526028c05580170362072a446c5b7110a16d4446828d0176023a51ec19d051d28ee06282b2947317243fb46e58dca0eb251bc0c1084528d60cc84ee911310b443b46658be2210c2f988590cca22244da842d10ee0fac0a9864d098528ce2e28880945f16cc2774a27915a27da332c5f10fba1e942fb85f1101e026c12f842910de0a1435886650da2210c42c89b50be616dc2d58a2f085a21dc4528a27136e209409c835306060c143fb8a3181820ac2517c5f1085a28b6326887694570e142764a2984aa165a513c8a502ba26da512c5610c391bd6060897a8dcf06cc157465f8dea0eb432f86e69447012c1084a218b66132c4528614943f0e242794a1d85c6078410748ed829623b250dc0c101a9286606082b2942f13242eb83910a2928562ec85db14272184508c42910d5283e2718a0d8b3e181a488c25d122126ce4d98617079e26d2449c8930505282e0ac825306d524ae169892a9403067c0e5467b825a01c4033409f8006027c32b87310cf527e6175861882e728044fc8172941317c426485770a92144431b853309de06d40dc8327033207a24d1c56d083525862a2856b0b19106e2a2858c82e71e740b9841b0f3624ee1c88926921b1224479c3ff08391bc61888350896723cc36241738f4205cc3cd841b88521e620b9c79d07e2146c3cf87970f261d3c1d08385071205cc2dc83ff08020efc00b8543031a13ba0b9c79d07e20e841c483850f261e5c3a781730b5a13342658017077e02ec244842082e71e741f883a107120e143cb87930e9e05cc20d80170176)) (q (ReplayFast.packedGroup 6 0x221a24ec3e7093913561be84d489370f9c24d439386f20e4a2bec3e90af90c9e1178a6284830f9c314403f807e000412083270cb11a861f980668d270cb4324836a8cb310b4214865908ba1cdc40388050d1e203c2f0857904ba286c3ef468f8c9619c624784bc8cb305cc3c6872f0e6e1b6420686b9118d12de2eb83910a1d0c9e01f82d5096e090401f80010cb20c9c21686710a8e1fba342c391073919c62f082d504ba15e40b987270e861aec12e836306062a8414e42cd859a016a32dc00313e619fa32cc59d0b3217243c5857988ba2a3a193c03f00020c9c21688770a8f194c49243278c920c9a25bc32106c512d60dc823687f3196400141d183a214d41044241848200fa1ecc97901b21cfc15e82fd8db21b2a120c2ed06da10b43298833148102de3a186c4807f00fc3b18817016e090447689cc83ff01c44ac40518b4a138a01fc1ff0ff201443b188170c060a0405b842d085220744f0881b11da1e3c17e85db018206dc22e809b007e0ad20ffc0b700a209d43b1881707b210b4214881d1036056c0608956816f29d4028c7e100a21e3c04d825d050a1acc396873b0d621ce4394845d0b92183433385dd0a6a136c1bf8a97103d01463f08051016e1fe40ff83f888a7161c31d43f987f225e439f86d90d722a1446344098e8623a205bc8170ec602dc2048071028e26fa204c8170ec602dc40982e108120d1612889be816f02dc1a287f8880702c40d482a087f3179c12e85c9081a101446386af0d621acc3a187390e5a1c7c394873b0b52177430384c509b214d451a881e868b10b44f0842d103a1724000842910360cfc23e848f104a0c6c52c874b0e821b643a186b90e6a231c2068978816f02dc0ffc42d13c102de3b18817102600040ff80b683fb077c16440b785c202dc1fc8403009601240fe834488070b844e3811287f30b840228a57041a02840538aa2868b267c16382c901d215e20ffc2e10ab2151c1df80e903fe0b1a05bc2e10422011405b41fb8bfe0b2205bc2e104220824511804903ba077c0f0899f00ce005c1df80e5014202dc201808e80a30144113800103f60d04095813301a907ee1138763102e204c0fd824b00cd07ee170812b025e044c02581fb0092267c45282ce8687037c001865b0d0d01460008051068a0d0c318842d103a278419f434580a21d8c40b8603068a054c0a789cf0ca90d161fc8051139a191c18187e10b92000441285e107e20cfc23e81370c4a0d243a082350e861cd44ca860486870d14032834287f3114c4f0881d0ec6205c40980010852206c1f8833f14da0e7c09b841900ce270c4b78a3e86c30eb42b486e30e661c4219fc3f10975014600089af1399006635587170d25000630183f9067e00643d687530f6a000451982530486019c021c0bd01a90006000860308ee1ed43a98281008612d425b8051004a2a044d5836304ea0c02028c5db11f1009603b80d707ae009402840438002180c1408a3306d62a441b640018ce21a141b0844b01ea00043da87530f62094c121804300ce028405380bd12b51a1622580f50002180c51983630212034406088f88ce3112c07a80010c0628cc1b5836702121d4c3da86031466010e129824300ce02f406640018f6a1d4c3d9875106060cb41908a810f861eac03485e10b86097c4bc87350e861b143a089e9057a188c52c8527043a049421b805b0ce21ccc34286a101be00040ec4019867e238400c82490085031e2ed80c7056110fe21f843b0c710ebe1ea83d70419010e30184771466010c1b584b50502247c06b80b9074200b405740438502180c51989ff075e2a0430184770502010a00cc019067e23843b18603075e11dc12088ed14e9006619f88e107b200643b188130c060ebc23b868f11da056c0db89ab1202065c0e2468f94ea0cfa1ecc5db12d5006600c83f912650066470878f0136180c1d7847708960a044f787f905fa006401fc763027223b411689790e7e1b6434786b901fe296c01f8177040d00664f787f90bce097c30188e105020bf4181878f01361d8c4088761075e0cfc1fc844b14f229ec19e882512f21cd439f87430db21b143a086b905760af43118a5b03a2059c293821d01b605dc0ec83d90d46006432e4a7b867e180c470847713de017c02e8a7b068d27be18188e10ec6180c1d78477067e112c19b8333066a209403385e10b86182439a87430e82188c476856507ee01dc5558205039d238619f8aa7155e0924176815706c60bb40ab844b06060db425a88e104be179c4bc87350e861b1415e82bb01b207444f7810701ad27be2f3810d041a081c048853502ee27ba470c32110021d7c4708a80955f2a9c19f842910362ab606089a09557163c25a8590955317fc0f082c8954f0cfc2168a8d0182278406a4aa587960f542c94aa383be005a242c4850906244a550c1a903992a7e32485710b1d2a6e54d805a953b02440674a9b8cde1cc43484a998aa62a5e0cc84f48697017c02e834a952b15dc31b4a8f813629aa1f1c3e707c6130239bc9790e6e1cfc39c86d90e521ae40b9809b118d10960cb81ce883f107c2d7842493ff003401c8005015e033a1dbc5d713fd0ebe1d783b708f119d605880d0808728cc1f98077008a010c48f80d7010602ba204c0e5058e077c0fd8a3f02190cfe1fc833f08110b3638b8674858f) (q (ReplayFast.packedGroup 6 0x20043268add15be25844194adf95b62034326834d01ea0a042aa846b0c3a264417d4add95b620341a680f5132211942fa864d05020bec30c4adb8b3e169456cc57910052646326899095af05f40c2876507f22b56049828489cb0a0c2d284e495a705f432e4ad188e2155430d4acf8ad6133c25b4acd942e2012565c51b10152b2632983f10b29280e54586a714052b1e0a8836c956f2adc3034ac3891e191c31a46a78ae2174431a81370c6d19be11c81cc889b0c3418786630cde1a9c561844d08aa1bac11f8ac58bc614e43034ac38cde1a9c304860d0bc61794489853f047d0a8655082a095831eac29e8808957f188c47f82a291c3173c28a850f035215944708742957b113455dc5e50c112ae61a88359150e0c340a18912956f167c270405180a20a0a55ac5370dc92ace189831512252ac601581ca955f00bc0e54aab93e20c444624a51945e186a4c2c3cf0715031e20f842314a216f409b80c68bd706544c245e98bd217aa554c0b101a917ae2f58912954f02a41484aa3899e16fa54ec5970b1a08a42be47418a9e185c3a085b309d92a5e1e784f49247066c0c589229523132428a4a8f8b521cea543c30f027a0d4a542c231046618da1edc3ed07b505c61158170850f061414341fd84f607f253dc27d01ce0b2a53cc5cf013629e20b8c17103d5240e12b890294f30c443b84a7584ba0c4414f4a6f832a09bc16d828e94cb0fc41d04a6391ca0a12350c4bd0986124c3504a5b8b46188a52bc1e702e9290613b827906ed28fe133826907f128d6174878c9467093c173836c945b0af4040868b85760af429180df0d161baa511c0c5080225ea496c26d05250c6618c83170cc1219e1c8886682370c2408d83528e2324b438884868e170e3c243870b0ded28862f388f08237046c15e4a1d84320d82504c56d0bf218d2387c5d909a206f428845418636188a1d6c541075a1c3a32fc8710c8e21f2230c65f08c102b609182bc814b1e7405280ad002d27fe26484ee93f7213c41a8777122527d619689c893e70ffc2df44278bae109a4b9c36d12e60d9a42ac04b07b5211e42a80150016004c3964733908e1cca4f7c54f0c2927ae2aa881693bf153c3de49db8a9e1e7a4eac7650dc927460a08352939b0bac17b878e938f09b414849c18c8228b24dfc37b06fa16fa4dcc3f90d3126ce326884a935f047c090862486eb0f841ef862086e70dcc1ba840892df17b4240896e93471594288499f83420a5a4bfc30b0c4923ee47d835292e70cac4a7496f863e18924adc92f05051cce005873291d30bdc30c4817902e23a24a3c8c70616251a4acc92f06a120be005882e928f24bc1a948f986260c5433047cf8f9e23e23f4c7e9002a002c0098724927b17b42e6493784da0a3a2e6c5cd138120ce0058832922304bc09b844892030bbc421c5570c391ed63da85550016210a47cc0150026002c39048e9802a004c005872291c323fc31148dd84e2063c14748a58a4e1a9600186a503b1210e00980150cb120fe06f8937016920ee2dc841c906f242c3114833802a004c491482f802a004c3864733802a1cca415c5cf0539209e2e885770a1d081e1708045040d19d60d48675054119e6170867890271784393872f0e52242c45388c114b20d4c1a88609024210c41c7806b0cc61bea3f2c577099e14ca3e5c0b115391ec6124836283f7077c0fd80148f2709f455480128ee309743a7828511221af23b6c60108911da613a833712fd0ee613e827b07711d9e1fa80768ecb0984131865c8ec71834303845108be178c372475384f60b3a3a7c25d053d1d0e12e829c8a27144c2d685168e7303b41dc473380261c7234bc029009d061e32b865d0d2e1b9429d81868e630b843a140178eea005a396c7810e611c963ad872c8e471d8c39247218eae1c8a38ec76d10551c5e3b887208e2b1df438e470d8e9e1c5a37cc7790e291b363c2870c8cb31d4c37c43bf8ed20efa1f2c7670d990de601e8378872700ec32c437187ca0e4a01bc3dd06e200da1dfc765077d005600a83be8017002c1df401380260efa00bc833002d1cc641f80168e5b1f9400b47259026005a391c7cb002d1c8641780168e3b20ec00b47178f26005a38ac837002d1c3642180168df31ec400b46cd904e005a1dcc3b9002d0de61bc801686f70dec00b43b18762005a1bbc377002d0df61be80168d3f1b3434f468b8d9a1a2a1d6c6f90759016e37c805a80071be400146958df21a52385c7170e291bb6392870c8d371c9434d46818e4a1a02370c7250dc11ba639989d487f31ccc1fc466f8e6219ba2d4c72d0b5119ce39c86728d8f1ce436343c78e3a0f1a33bc71d0e1516a639185a88ce71c842d443c78dda0f1a1d6c6e90759016e33b805a8cdf19bc02d46618ce6016a001c6610005221e5378a868ffb174450447b38b9e24423a1c27513b50d861f083608e830ddc4d94737928e24f238fc37d14411b8e2eb89ea8db309d44b946cb8b8a24a2362c5d11099151e0ae85468d7720043fe46b98a9a2872359c64113451ac628d89f48d5709d44e846a384ea26e22b4c26513bd06b601a81ac835f00d40d7448787c215a21c7c3df090d0e061b7838087070dbc1c14037806e0e3a05ac03301690fa61f48a648cf70fa44fd43e787ce19ea064c0390191196611588dc838300ec0e04629951a) (ReplayFast.packedGroup 6 0x2c32102c9510409094e4a88252877f25441df427f92a209fa501c9511405031e4a880c695cb2544572474192a21d02481c951120525ce4a8897280172544005401392a2004a3c9c9510f2500564a880149503254454041ff92a207fa19ec9510679273e4a889ce935b25444d649ab92a226aa1a2c9510689255e4a88956929f25444a7471f92a21c7a476c95111d9257e4a8895e80cf254403348af915e0a0a5aec137026610825adc075039927b64f6828296b3119c1ff876c96af0fc41cb4b559202154c3e0495b92b60d625a9c30b06a52d4613a82b2938f0bdc4e34a31860a0d42370c5db04ea28c201bc6e1006d1ec60a887b0969f066c5a14b4d849200fa5a5c5e1113122c60b288b09693012408a4b4788be1832598cb310515271e05489c6968b01240538116968702ac14b4a438152290a5a0c19d13252cfe05c82b2948f06545234b3d860a274259dc2df052120ee0be88a28a3320ec28c4b21832e2c82599c195052d2ca61328b3294bf08f448949c589d6073a2e6c51b0b9920ae12e83111055238e0ce88d68e632ca435a46ff91ee27da2e6c8e30d610a8e16f828e841f08e40e441fb8de2230c4f841df83521bfa089c35111862512072c2a305c2003c0ef81fb0e62297c0ff81890b9a083c07281128ea724bc454473185c2077c0fd8731058d0a8e170800f001227140ef81fb002a1cc43a9429b8546167414d4b398d6a2274455873b141d2cde0008818840b0b840fd8a5f05c2003c0ef81fb040a09ec2e680e5058e0b3c0ff869702270f54089459b8b4a166c14e4a67916a242c52b8a670c49081617081df03f6062410741fb801e00244e282e1009608140fd48938c1e09744494895912a27f2398c0e50b9b003c1a28a5e89a717842e6420583be003c00489c505c209ec0258045002a257c4e784d30ea617fc09787310692200411a82050a652cd630b83d50c312cce18d882a93bb224446089dd05092cc604b8764938b0b84074860107722712597c0a901ad2c760a88b1c965b16dc5244b2b8b2a0f342c74b2991561ac255dc89d15752c9e2a1856d0b252c9651c85dc964700b427a4b1d963a194c58f87ee964301241084b1f885a1faa58ec25506d91d4e2ff87529637150c2774b198c0203a41654b178a8a185a27dc40109f52c5643e83110fe12c4e57c82af02ea08b41a34a9b8aa2150c4234a759536051252bc5cf14e9268e0d489a28edb03a43b646a189a6295a242c3df09090f8e1f186a08caf0dbc32b41fb84f607ea4abcaf112ad1ff632287fc854b173c1524a498c922922561c5d3158528de2ed8a3694af09ec52b4b11899228aa587c55114551ed62ab87b49287176c4a149df8a9e266a480c55713bd1f962fc87e49067193c4804827899e209a34bc5ff10650f4e1e9869686e300f41b848598b5616b411682350a65127642c800b09392c3617587409617073c11281c0961302ac0cd8292960f07841674b058a9a185a336c66d0e852c0e466860c8193017406480d4893b216400a80130d99110e09b844309392c061908275055d0316062840108412bfe2a4861695fb16f420e4a4f85de293a57dc4d1036a14424b8c9710e892be61598133055d2bde29a858e95eb17843104af38316066c1bd4af1807200ec15946e784ee1b9a577c1bb05652bb60bc865c8b97172c18985670c452ba60cf81ce95c3062c0cd86cc929309c44a4493d863624f256dc2dd05212b662fb826f05be0b2a56ac39b15930f441c54abb8e762512524c32f147715d431b49f585e60a5a4f9c5290af925c64608944854b099418d82a4869f050c1a782bb02ce0854458496184ee0de24aec5e11491250e13c8a3a905f13240cf818d06f214523cbc797105d0ab64ae82ac91b3168431045178bae0e4428b48338bee18044234801845a08c40ba47fb8bf6174c4f945e38326250a1dfc3bf002600541bd837915c21c5a13fc0150026002c1df827f137d0ad62f185370c0d094e12982431502019c05e82b48db71b6c56d476384aa222a3afc707128915ee2e8857a8db725843fc87630ff6194436d88010ebe20cc2ee47fb8ec625843fc84d710021d7c40687fb0a36202c1f8865304aa234c56489710ad615cc2b188d907aa130a3fdc5dd0b3a1fea4b8c7f910021d7c28d880b159215cc46c803f10051fee2ee859915b11d8e3ae87fb0ffe1cbc39488f7118225c44068ab502fa06144fa8285012619743b1853b0a6e1b94228c451157527d62d189dd0eca27d255ac28b0506024c04b85a304c2277432e89f58c0e114422f8ab49067146c40583f104aa2b24469856b0ae6155441988d908ca130a4b8c9610ff21cbc47b89710f560604145809b100525c6177824912e11b6e2e385c90b8620143ef880f110a27d232bc6570db60e0244ac89513e115ee2bd832f0c6d25864018ae91016171428d809b12c21d743fd87ff0bba1cbc47b828b050a05f40c2825b04ba2b543ef830308522014575c5db14612ba6401842d100e10a449d880495ab17142ee872f114e2b541a84ae781ae04a40694ae58376073406b80d30252240a571c69b0cc12b8624785d308392b562e285dd0e4e1cbc38488a711ee0d4c09d813f15be198432e876515a92b7e10c82170a052b760dd85d9055d25864b08adb900e10b440149818c8217444c0496187e22b6c40684c71016)))) (q (q (ReplayFast.packedGroup 6 0x242c52c847d0a310b3e1648b87059d299e1888a66977f0e2427a4baf87f60ff405a41ab84ba22d4204882b035617a25c3c12f01e1267e055899e96a317b459488ff0c4922f613e88bc9693186459a861708d21e162a2873283c317dc17280a104fa039c53d82cf03c207743c2810d0222012c2348012960f09f40738b0700252b6e054826f15b5296e10b821914b60a723a9c09b0ea60d4a59dc14306af08f41ab49e7805e0e7228cc90b116a0e441db80b10a3125ee110829c8a33175c14d829f0352168c4f3862308fa159428c4443876e25ec12085bd08852bf60538b48928716c457e406181420182462c09b115100d646286ee806700cc01a829a920b068438e406184fa0182417c26f1675018605d80608f0b04ac1a443478aba29f2063c31106161f7a030c4010f09006e00d88651112006e030801a8077018c1ce8737123226741c4803b06ed006e00d80630c5203041e180c712d22efa031c0a30172034a01bc24d11dd006e00d87d5103a00dc3ce877510ba18a404d80c101aa04e44a388070dc20c0c0ff83530da22244477828a806f00dc314401b803620ba01bc5db00c5006e1a380370c52176c06083c3018e018c01c8091071a035409c8b51035223cc21687d10ed620a4422879910c6241422b89471282200c00d84e8806f00dc417c42d10311a360dd85d9105e261a01bc037068f176401c86290376176406080c712862e6c4b48b8106f1018e1e180a100c500de0308036827b240c0e640618bb618a201bcb87068e01845d78b8700721a34263851b0d961c9c3978709114e10ac424876f105a1e6c09e81410db60d4c13a8303055e26ac0d480690a0a00dc47c4b87975e030406a8b5103520184063838d120b23cc263851b0bba24142824b5196a22e1c1564baf9792018c314434788561f4a030c03900c20d1c1b88bc7148326741cf839d0712258c52080b901aa01cc4ab43478786250406080d5007213a41a38b8689d3030406a82b1055a16f44b081b708420f9c57443478182035413a85f70dc2255c0ff807315d2073c1d080af09d2021c2df406180722f240308bc700c703041e180c712d2029c1bc4061979226744b180a715ce2eba01cc039007601840318b6316a20d1a5e4c0b90142034a5e3c42b10d122be2d1859f115d2f16265853297870fd41cf40c78182031a5e0c0a3177f02ac1bc468d885621aa09ec72f11ee231c09e89f68887110c16543c38182034a07fc3c30cad006e0a08303066a0ccc1a980670d9e1b44034890b0d1a224407f82850516006c2d189e70eca172c2408660977b1c9c397890b114e18945ddc4a706a52ee62d486c892c316f44b08a36976f06241a281c4970f04ac5c38346976b06dc0e24bb38316066c00b4bb186a60d44035823b14e92ebe4818ae8975b029c05080169757062c0cd871c9753062c0cd8716972302ac149413d803e097c18585ed0e4e1cbc05b88a7057a2d4c09e8350828f051c5c84b7596c62dd4156497f8bda25fa5c4c1a50326005a5bdc46916dd29f62fb8a7c96ef153c30d4b3188e21272589c42d10b529de11e835889e3003407384f100cd1f3e2aa87ce945b04fc33149c3827604fc330495996620a0a35fc0490e39170605080a70e3902b60568a2c8b3b06ec13684d103162c4a0dec4d10379094e12985c512b221cc35f85c116f617243f980c1091e107c01e8a6d10fe108443085bd0b3216742bc87a113862e22536c48f018210842da841f007a190c5be89c9046a29b419e495984a61714479c42d10c1094e2e4825311e51e16073808e84a706ec12985c101822dda129c7850b8225641968b6304a525662e38785103625645cd8b63017a29aa479c5c10f0a23cc53b4ba794162e865d0863891e70e443428827073e0f243f4849511e52dde15985bd0de928060dd8a0116ed25661818337100a06ec4c381cd02ee08e44ac89f6827b01f409e4ab1829e033a3c2c5c70b86170451c886f01821e140dd8ab1174d2a460dd8ab115212e9e4a182b304ee1b32548ca9112c20aca5d2c3f515152e8e05e898a952b17e454a4ba18932019a129c1bb04a60732383c7070c0d2e7e2fd84950c7d2e762fe8a7a973706ec1564b9982b205240334b978bf6125431a4b958176034a4cbc199132d2e4e1c284f29723053c0334b8f8016004c00a86f8971b07843f24a7d85c6185a1dfc00b077d29ae481888a9387054c2cc859d07e612ec53589c291930fc44644a6d91da29f2128c251029e29b203ac58d00ea163a0dec1bd0a292e2e5788b89867a26aa4cec1b313392e1e02f8160869f2bc419e82af056206fc05e8066827b04f41a74b85829e035a5c1c49b0c7d2ac60dd82ad11162ac40ff80cc9703035406981ff0056071250ec52114392dfe46086ee96fb17c4321863496f717142e3886a96f3190430c4b77837625845484b75836e019a3b6c4950ed92dce20085be92c309e44b04b6b88d62daa5b8c00b0026005438b4b6f8026002c00a8016942f285c01d839107fe10041bd873307122c441e6839a96db004c00a800b0e292dae2ad8982937709d44dd4b3996720a0a33dc3970b2e163401e867a96d315c42c64a6b8896024453549eb8a8a27aa5b3c64113dd2d962aa83ed0b192d8e01c803b05592d8630c854d08d21cca5afc5710a21254613e801681cb25440724b0d92a2) (q (ReplayFast.packedGroup 6 0x26241c540c38b2a165c2a2857c811f030c071808e970f240c0e74aa5833a2a92597c46b0c2919be49380d301820dc21aac13911da0d540dc866e9617054c5974aa58c9a2a92557cb0b155d2a761f889270c9a29941b88b8503362b241c583b515392e160e581cf044a2dde48188ed169302fc06a4b3b81aa06dc4764b03869a187c55f8a1095fb16cc2688b09137d2b5e0ce82a295a314d43584abf8bb603041e18abb12d22f021abc13f06ad2aee2ed80c1078628dc01c89690156028c1bd4ab986e2249a2f4c1950bd12a962a7871f132529e6227860894cf02141684a618dc2297e214886c94a3066c38649f581520a4a373c2b101821b9c38b49d7805a299232cc1950316066c32c49d58bc21b1c46089e903e6181a4dec19313ad0a8e13782a2932b187c1a6801a87af085c10c8abe875f154c2cb422f8aca26520f6c3af07ae2a9411781ec8c3711c430d49a395f2240c0e2491b87221fb247fc949052e0a440cd819504e619622f5c26d0bd523ae117857c91c3155430e461b8ab6186a458c5f7137922265628a5e90cf23045628866806b117401a43fd87fa1022433c89113ba0a1422789d48dc717dc1728b488dbf132c27746b988e2158430d45e9815227d228cc8df0a7a2c0a27fca87158a297c55c41f7803e1d3c03d81f6882b02ac0d28296848310b44324213814602ac366401b8036219400d888883ef0d441a9874300d6085c45840318bc20c4445a890b03be09043a78a590b96177420a8812803707dc018881d0036084c3f744c5862222d4485882b1346188a120c25d062222d4485840909fe20aa109c87510ba0c44214862904821f54109879d08ba00d437781390e7e035c45380a301561bc400b823902d9084e2f083110eea1dcc42580a9078e035c0698213027202c440983530c1e1b3c5c388b5121621cc48d829a848310a42f083110ee6212c0f088b5121620ac52c8623044211f428c881310e6077c30741e18d5e1cd4454840d0ddd077e18888b51216246c415411586220d4c5d8811d135e23fc52b410f86a601ac10c89af14e900c60fb885d103a006c3f7831100621f542f4880704ca077c08787370c521fbc18885e9100e09940ef811505ea1eec08788710bda0e4443984c70a36183c393872f0e5202dc20488a70e0627a4203835103e6138208ac9491165043e132819d1232073c0d48239053a22dc51840e981520bdc03cc93500932ecc14b403183ee217440e801b0fde0c4412e8031100e17b45e9860f0c5201e43ce809b14f20a1405886af116a242c4158623035213f4024407983ee217440e801b0fde00c44038bd30c5210a430785ed062201e4438851b10e6219c2eb8685159e1cdc4708387005200b426285b916de23ac20e84690d9e09041a98139021d01e640e880705021fbc31480790f760be40cc80e880f303d42f6825d06221dd43b9884b0dbe26d41428177012201e42a7899312ea16e42dd84cd06fa02ec27d8241011d03a62a7899314a228bc4ba84cb08d211c413f40798712153c27a403183ee006c3f7825d10ba207403c887100621e7404d8a79050a02c431486af112222d4394882b0c1e06a428d80498dc621ca018c1f7103a006c3f783110ee6212c07a80310f7606044da86af113a22d4369874f06a604745d8403185ca07840728bad002e065c02486b900620e1c5b780e908d2045203cc7ef04ba0a0442e881d06221dcc42584290c5229843ce809b14f21d4c14280b1027204ec357889d019e22d4369882b06a206a411c82170392270c0cf8681015e01e405a4a618bee0b940308b7708d211c45b78549099619fc277818d002d25be00b88fb84e6028c14941df8336073c0e5823903bd22ce49a80168dbf1abc44e80b70da6046c5d8467f8996152453045e985be09bc4a489351612005a255cabb11bd110e0cd872c886f22cc0b94383911a198456b895883ef006c0fb842d0fd6206443185e106220e0c30484a1095223ec52c43c781522e14573806687071cd439f890b114e2eec52c420584ba15e20fcc06101ca1c820fbcbd1085a2064188862903ee2d0c17b82df0f32200c2f689d1177a1b3c45a890b165218940d4847d1232146442f86cb10c107de216842b10322f4418888290ed61f44102879903ee0b940fc4205862203d40a089d10cda1b3c36881a9116a224452b89b5115202c403d8177003e059404880cf07f2072433f8071016a04640b041f7885a1f44215881917a20c443cc81f703f3200c21b86af0d9e27dc5a98a3102ee129c11c88db16a107de21687d10c5220645e88311108a20a43b58061088602c43a786bd0d8222d447e88910d9e1d1c10287b7167626d4543835306a205fc0c081f903ee129c25484ab0476189433185e90dbe0e0c1e342058c06081438e85c1032e012401886b9070e1ccc074846915f9110e03085f70fa22064221886117a61b2c42f8b770a9e2b4423487330996264c530883f831a1c7221bc5ed04ba0c4445a80b71216295c15e896f0c4a020421b883e91d709744758a66850f02741434b43929224d438e8bab16852f560ce819f031a1f1c030872087bf0f841ef862697a70c44393872f116a229c47b882b06a226d40d4823912712f3e0cf8bce97a3006c58f4b9581462e525e7c18d0e492f362a28b6e97971a0405a4bc78b3e188a5c3c3110d9e) (ReplayFast.packedGroup 6 0x31c26f8781147e1c6a063c5c3018e1f6c2f088f10c0310a439a873b1216242431285dd08fa146c1db40c784ea05ac1d5878110fe28fc56e40858b86204a025c04b06060c443f5830b100609d438d81fc8097012c18881fd0c3e021458a80c70c9a18043e286bb11621e2a35dc5c301361aec39787e997ea177235dc3f111ee0a2c0c089910f511806063831116350216025830b060607f4042860110121f1c36d878d0cd719344d84085810a10a45f8408596c6271c16f882f15b224d44a480ab0e72021405e80f080970c4433587eb0616200c13a886310be07f4025844b0606170c5fe85dd16fe1ca2335c1fd0096112c18885c30c3e19ac58a87f50bc21aec3e284df0c121e2c39d842908ce11b448487ed0fd21774567851b0fe51aee1888bf88cd70c2c181866b101210a437088688cd7170c0fe804b08960c2c300880d0bc217643e386db0c121aec39d8429121220142ee8acf1595180649b81fc87df19ac58141fd8b862652025c31106160c0c02587f111ea2022025c90506220c2c181804b100623d43f5404b86220c0c55687c5018e1fd45fb87a909be1e2c0a980e505c207f42ff86010fd2012c1f78117070e02843924aad861624dc3e386db0f1a10a45568804926f0c0c47a44df8bc2170c478845d0136137a482c9370bc20c4418583030b862fec40187eb04de2ff444c853d12092ff628d8add10c12fee18885d917f32fdc4c787a897ef17842e1853d11322fd628d891b8fe610a448d892689bf15e439f873b0b4e23dc33489090516104426f85dc97e714f44a281810e7e1cec47b870511be0a2c2d2840f09cd24de18883030fea09b40b58bf2920b1edc16d8935126e063c48245d9860605ac5ec84290bb12fce56e887e8bb30c2c1818bf110d617645ef4bf1900a2f661368aea977b16942734b078f7e03945838714977302444544baf8a921cca421c2f510852c6e16f8bd895df154427a4a1d93e21bbc1e28431143921564f886ef158a0f1423045598a7e14e437542b583021d7a0c3c17d030a060444888c1050a27c415a845104c6061a1f7c3ef0ab221523afc53d0ebd2aee2658b1a9573240c0b64aab8296010a52ec7350e7e242c45388f70b960d4c4ac89c2947f0cd4199890311da297406a49d7805e0dda4c3c2530da21af43a286f106a61d0c035821717dd24be4938987170a0dc247ac2750e371b8456e8ab88e330e2453246e78bc2094c188825d136a15e4357889d116a242c36987430c4a188c110812080b7097418885e104a627c40fd8aab0e6a1cec03588b512161d0c52b8bd1042e016a34fc9b50d1313744f84683925e26d2292c525125919ae1a6861f0a4a176401c8ae48a4b02a405180ab0e1a06ec0c581ca87f705cc21480a902a603441e180b9017a2ea45c343ab8bc2170c30f834d11e21cd42148a15121600e45818ae504da187c05180ab0dce0c0c31185650e1e0de455d871686af02ac0d28292807719bc4eb803a82d713dc2e189950c3e0d3407ecabf1571016e166805b0d061a745d781af02d616a2070c0990d9e0d5c1a98351027608ec331805b0df61c6c34e80e10e961b0c17e8bbc81c3188c31284870756149c292838f13d20fec5dc409984ca22d405b890b165227a431182210a4e2ef4243869f0e3500762f08995093e00d422e88f1027604fc39a873f0e76242c453866b0cd2188c31286f104320b3402d888d0dee1a2438c8487075614941c783fb11ea09a451f80e10132104400e80fc8bd7030443642918bb22bba042c5f705be09bc1648ad90bd60a3c148894916c600ac04283ba8bd717ac0b882ac97bf09d45758bde959b202c566880897df2f4453a492392460a5a538c74f016209745384aa785ca09bc5534bd1823a26bc2d1829e977b09942f68bd116510ede3e987d901820eda090c35306a201ac0904889847622225a8c5cf16a12a462ec8a90971717545c54b0d8c9e2c321e6c3cb079a1872262c253098907f617081fc974f0dbc5de40c38376030a57ec5d3174d2bc62d68afc93472bc44d141df84a6077a274c5db09d119b6129866c97af19345eb4b5186362d42278c2e109e116762ec859c970300145c0477184a61dc25dbc00f176d0d3e2ec834e94db175453645cd8b8a1732047c279011d1ae617c86b8960f0b845834b798be22de2500c5b114012fb60ac80cc8e9f094c3a7474384a61d0a062c5db01892dae3218b6a973f174c5cf4b978ba62e5a4ddc5d513752a562e88a94837b17640de4b5589ae2d525a2c2eb12912cce1738b329537153c54d49978992265a0feca7b03fa2d143924be98dc22fa25f5c4290f35025604a826305092fa6214876e97cf02e406a4bbd92b22ef41424bbb8e4e1cbc45a88a711ee295c1a988a9177626d25f2cb0b0f452f8e4068a610fe9204e2f087271216188c39788a7132a127c21483510432204a5f0cadb14de1e1a5efc2af037621aa50cc5db143110be217838e8abb157438f899697bb155c53e46e985be0a8c30b8619166a2ea42a284650025135629584d48d331ba434c81ae97b717cc2fa8796944b11ac5124bd98606031c2fb826f15b20b2430c8617166a110429787e897af185c30c8b350a8a11945c748b188de22c2090c12114e92f4615d8bc182d206ba5dec0230ec92c1e58385ff00252eee08e81f6818706dc0e180c281c7))) (q (ReplayFast.packedGroup 6 0x5e4141404b918227c4377853f081a0a2c0bf886680770e145774039938629da018c01900621e6401c866b03f900e600c88630bc200c43cc885f0ed6211402581fd093e170c30f834d00761edc2f487d10082177401c87eb130e2244460869e8083170c393872f1216229c2f540398bba146c01c886080770064431803110be1dac422804b03fa127c2e189450e6a1cfc48588a714b2048402a8bb08063006402581fd006200ec3db83f1132100ee42f803110521dac42285c30c3e0d3401d87d10302010439785dd0a36218401c816b0d061faa01cca1500722aac5354041914e23dc1a8835312b208ec4e1403b8062170c30f8b4305be200c2f6803b0fd605ac49386cf007a0eac04c403b8c3e0d341368abf161200ec13682910b3a02e438e403181ea217c414876b108a170c43185e100621edc12680410fa2030c2ee851b10c2249c44587eb028a26d40bb84dd039227c42868509098a1cd2061c72f0e52229c47b88c106a62ad437780fb030d01064c787b68063218c2f0885f0b8607bc4a287350e7e242c4538a590c4611f42b2811306a60fc411c813914ca164419f83d1114100660fe804100321fc4061879f006219ac43d40318f3e213c3bb85c3093e10a44348927072221e458587d700620782061c01900821fc402581fd018e1ef4061887b01c206f43eb40e18c9a0bd4421893f144a11942f98b8e818f006402087f1009607f4061887b018e1f5c462889d0da605aa063c01903fa012c02087f1018621ec3bc884f0eee127c30f80c710120eac07040c78bee0b7c5eb40c38ef2178401a8205027210a43eb8869170a03540cd818b01761be2042c9351292021455380a9124502163c68a510545006606380c3010a012c0fe849f059a0a6c2e187270e5e22d448588a700660f7c1a8835300d600645e885a314aa29d2166c0c70186021402581fd093e099c14dc66b02e5099e39388b5121600cc1ef85c30e4e1cbc45a890b114e0d4c5e88bb0818f030c042804b0b8607f406382670bba146c21483f113220e7c3df83910f71099e393872f027b22d448588a7076d031e0618085009607f409e83f1073e031c0b586d1112210a410c823f83020cca10cc7d907221f4a063c3f1073e00f4326849f0c3e2a741c880c70d9e22d4485803307be038421488050bee1ba2063c3f1073e00f4326835106aa08e406340e18b8617b413280e0827b19342e1851b0bba1cbc453813c818f031c49241bd813622a40a2c6af113a22d448586d3076d030e042804b03fa030c2e1849f028a086439788a7037908662ee851b059906f62e183530f461dfc41e88530e4e2eec45a890b0fb62f445d885e90f8105162e1849f037a05cc0a981450d9e1b4448588c114b21bbc23e844b067d05162e181bd0852177428d85e106a20d4c035833500321d2c3a286c311821bbc4f8840509b219cc1338269043201541eb8145016a19f4348421980d608fc35486ad0d361a540d78145023a0a6a00cc06b0c4626bc10c8018866b0d441a9806b0b86251411d8735116a242c01983df17dd06f62f085c30e4e1cbc45a890b114e00cc1ef8a590c460cd41a840c3837a146c1c7849f06a20d4c09f813b059a170c2f0810f01861cd410c8836871f1b44460810f059b21fc214893b10d9030e2e1810f08521cd445a890b00660f7c52c82cd01861bdc1d4838e876f0f7c01985c306a20d4c09f813b14b6223a0dec5c30bba1ca4460810f107a1c9c48583df116a00cc39788a717760d443ed82390f02297c5c28b9502da110a042c04b0082170c0fe81bd0f161fa433587f50eb21f9c04241bd8c3e06f43fa86bb0f8a246c3ad83ab89ee2a720dec4df17f21f12087c5e111e1030e2f085c311e2204c39a85dd0a36026400e4041869a187c0fe804101861de421488690bb6030455f810f170a0fc44b4866f132200ac0d340c38082170c02581fd0c3e0d340de80c28667026c145403b86e200ea0dec72f114e05ae326813d86a20d4c11c8139124a0fc4063c465110d030e2ee851b142a193401c83f1125e2aac061813c808307f406380410f3e054c2148a1b10d1043e2ed8acf0dea288c1c885bd0b6a0ffc5ab81bd137e0e1c0054041818e170c02581fd093e0d34020816b06661c9c397890b114e0f7c1a886010efe20342f6810f0c450cd610c81208667170c30f85dd02e6146c50a803907e224bc555839f14ca2f2455c802f06f105ae2e181fd0c3e0d34199872911820cd40b58be504da251458185250cb202e414843358e4e242c1ef87db0eaa0212199c5dd02e6146c2148a1500720fec1db87d3124e10644d04041818e170c02581fd093e187c1a683ab07de1c9c397890b114e18043d183510472054c3c0828114c20ccc19a806707ee01dc0228041129518062e185e117e617ae311835106a6086403589af003308fc00c814487df177428d8429142a00e41f743ab8b86012c0fe83ab0fb61f343aa80850eae177428d8429142a0fbe51f8bde8757031c0b583ee818f170c02581fd01ea031c43d85e1006a23c409c84290e6a1cfc434890b114e176c06083f10c4618941a8856508fa08e419f84210b220ffc1ea8478818f031c1d586db0136137c4a38139085217ac06a43ab8b860eac3ed87c70bc2180451043ab8c3e0d34136816b075621fc148859d01722c2439640c784ea) (q (ReplayFast.packedGroup 6 0xa462f88b6684d7179c35e88b50d8e230436788d084cf0d4c45b874e84630614569422f8a8a1ed2114c3ff092a108210cc067139e28ea100c57112062d6c2ca41f987ea165a0f0c9cb091e174c5be823503c206ac0ba41e183c2174c2478a091396104c1df846507fe1124161861883c3155459741d58ba6272c247867102562df411a8340837b097412f87de835704ac1a04187892e18e20bac64714e505ae19b82ae826315b40988b6e828b26242ad899a827b201c18287ee82631554238898282331e8c2368874822b04c4223849a8227016c45141039092040a087c1a50529040e416876f1225040622c80f081fb14c40b840f18a7e183202dc5e514f1012e1ba85e110a5010613581d513d100e60d88174806b15143cb40338066007401881fd01ea0d342a7864d07e21c7c2c685970e8213bc2768565045208041bf8035154a0bea01ac17704720fc432685f705be18542258429006a1f4c3ab8b76806b170c04d8333121e1abc35b81391216232c260841108fa2362019c01d006207f4019864d0cd615743c3403383fa007414d801d006207f424f803504ce00ca01ac311006703f4335878a803b00c40fe8039006600745aa87c1049a170c1f880fd131e24c42c889270fea1f6c0d485650a160e34415887f0d8223f433b8747178e141a00ec0330072170c01884d703fa127c1f880fd124e00f42148145003a00d4020804b131e06745c287b880971e9c3e38199049a09940e4811303521b0c14e4041885217842e18bd303c2177445a81df105602640d48acc806b17842e187590fbe1ea4126898f02261f1445382fd04be0d441a9811b13d215e4035821514e900760fe803101fa00e40a2842914ca0e1449387190bc200cc30f834d056e00d400e8391009601040878735027a1cfa020c1fd093e2f84020817303f21e9a025c5e10b862f4c10281e10bba05cc48581df14b22c1c23e8b58806b249c01e8a65070a03f438c87a90fda154c0cc824d01e20e440e48231072607041a4820b01ca01740274033806600d440685ed0f021dfc429803103fa127c07e89270fea10a4436839110fe012c2e18bd30bba077c35786cf118a045201ac0330f0200c40fe842910da00d4025c16b0fb500d601985c303fa249c08187f5085221b41c8887f14ca0dfc3bf883d10a600e45e985dd006a026c46287530d5e1adc09f813b03be232c2cf85a10822116c0d5403583fa249c01981030fea10a44368391006229941c286970e321e043bf88530072127c3d1815300c2258c0c680350d9e1b4445a889114e100d613d861f069a0d445d88239023207240d883930692019c16882c902021d9a019c1fd0072040c24f8145085200cc0188927007a012c02d80350ede05ac3aa403583fa127c01c85c302060514019804b00b600c45328385124e10a40c380f5021e00d409d87350e7e04e409f890b114e06f20c3c49f0b86099c0b985dd16161f1c10c8265030e1d2c3a288a713aa0d420c3c5e10b86296431185cb09fa22e4090404b83fa127c0818927007a051421480310eb21f8c3ef87ed00961f140b5c19d1709012e2f085c30096097c36887450af20d4c4d78bb0820700c40fe80fd8e32249c555899d007a240c4b181cd01722cea019c1fd0b8600c401c80fd093e0514081842914ca0e140b5818701ea00ca0c3c1fd093e00c407e814502d6016c15b8927003a1c6430f834d04ce05cc0a98b0b00c22f543aa872104f613344008349023212445d8833f0da2112c5bf416b83fa00c407e8927007a05ac0a2c5e10b860dd43f387450e8e242c460890903c2043c3e68b0b02e5040e0fe849f0072170c01880fd08520adc2f08a65124e0e141c6803d030e00741c8805b02060514019c10f006a04ec39a873f027204fc45a890b114e00cc0deca5906a211f411d833f0cc611e437d842e828b099c0b9410394ca0e1438c83f1056e054c585806117aa1f643908103067e12242488145002a240c3a587490a861a842c886c30cee06a42b2859b0a0d016e2f085c3040a09740f08373116a00cc4c3804b9122012a00ec4290bc2170c01881fd093e0dc43b7882d09ee1324409801d02e62c2c3e986e700b6078426281770a6a25d20c3c927007a05ae21487ed07221fcc5c287e30eb217840bb819d179e1f14030878b14ba043a07ec8f5147e00f4493403980620c2c18880fd007205ac4d387aa82d707f4185831101fa00e418180310c3e24dc3ad87a901e309340cc855307e228bc2c88927126208cc28588ed038215f41b88393002209ec07283bd113e0b4419f849101e103f61818be280730c4418580fd0fbe17643ff80390f8d03f61888303006207f40b5803901fa1d6c3e2819d08522e143f640fd8606187c1a682750dc22b7421480fd0fa505ae3f386e1018f10a442440398bc20c2c188816b0626031c22e810f013615e439f873b0b4e229c47b866908222e9c01c88f882d70c0c3ac8be90eb9031e188830b0606170c01881fd085205ac063878b0dc21e6a0b5c7df100a2d8c27440c782a617841f8871914ca249c1c2803d11ea1f8c3f680610e4a040c25d81450e96031c3a2410384f6119c00a85ff03ce0b2408182d0828b11f424484910c42005448185650a861642089c5e10e7e1d2c4f8822f0c450386061809d813a05fc14540c791ee012a061c65d0eca) (ReplayFast.packedGroup 6 0x2b3c00c47079302006237dc9df00311a9e35380188def2c4400c46f593fe0062374ca9f00311b9e38780188dbf209c00c44b5896a0062362c6c5003112c625880188db72a2c00c46b98ffa00620dfc1bf003106e60dc80188a17142c00c41b5836a00621c8c391003115ce2b980188aef15dc00c456b8ad60062268c4d1003106ee0dd80188ba3174400c45d78bae00621c9c4f70725070627b81c08a27144c00c45118a22006228ac5150031143e28780188ae315c400c44cf899e0062264c4c900310dc627b83708d2b222c00c46658a862f12312c25d11be0604398403d8a861632007c11d06a5003631c85830c7d00160078005001a1c7401e842d124e1dd22a3c0330e39006600c87f30d72218200cc6250122006443088f310e61a5441085470ca205743ec877d085221ac06a80b1017e19943b845478a8e2182312c8f310e61a5431288208a8f21fc34a80190fb2000447988730a8e208235cc69510421df4214869310d51a5e16c825889bf025426f46958d2a21fc00c87d90d72202c2f3825f0d2e1e842bc88608d2f1ae4405869510fe1a5c3f988f310e6054c50d8a128a0f060428346b991e621cc4308033110217f432388f310e61df44308033110210a4435848f0d72272234ac86100661a5235cc8c9139d1a56442888111e621cc3be8695085223b44358575158515f611a857c8d6f02443b846938182286c4aa8b9882cf17b40b3466985de2c1226fc0c300b511b611886e484b30d9c1b6825912bd114e2e989ad17410fde49c8282863f0bc4563409986360262167c2530e4e0c7c2ee42cd87ea017c2ca89f303f10a5612a86490d2617545058b99165a2e2a111c1b3059900760a880d68033218435c83f71042218401988810032007443f85f705be09bc5858643092e2cd430b846516da14bc49a82ce83c302ac14a401d91e621cc30183f71042218400e88810c8e00642fe877d08521a54435815b139e27220eac641130500661fb882108da1fcc405869710fe23cc439886103aa006444080f30c86078450841d5901623cc43983f7104211b43f9869710fe1adc440888516d6190c0ea846508a62db417a8613099615b4334853309be07a431d8223095e2c9a0eac8f310e60fdc410846d0fe6202c34b86b710c2075450846b787ee1ada0eac87f07ee11b444088850c860752360c5ed1229114e23584650db62bfc5b643f78d820b4c40582eb10fe11b43f9826505ce1efc17487a10efa23cc439815d0b92114c43583f711020c6c06e87351442218206ec5e7016e242c4f48125043a0af452c862303ae037438543f7891e0fda229c41306e223cc439865302ba1b0417582e907e2151c54184c1087611e21fbc65309820fdc4d6845306d51b6e2fa85f316d91b0649a8949169e1c52121c24306c91aee2e986368d7310b4439446d88da284a356c0b9014625545cc80cc88db11b43be826d15d62a040ac8a1a8d5314f455b446d8d7223cc439846d14da284a236c6b904da11b405486ad052511b643086b908da0cdc5ec8a1088db1aa417f86b904da2e2c584819500ba23ec23687148d73220435bc82100662182356c0a90d4a062c0cd87148d5309b414789351612062c38a46a5817209e45588b8a8d2f214441c877b0bce03e434f842d0e7e21cc47886970f4112a62f3869f0e5d03e62f3830504ca1a7c39f86090c0e0f1434c86bd116a1b1c36782bd05760d4c21a8523095203e423046998bce172434f873f0c0e18241e2830504ca0a7435086cf016e0af415d8435043605a429186988d430c1413285c9053a0a7c2f386070c120f145188353042e01ac08e84a9111e29d422888888d3f0c1413285c9114e1b0c17e8a3106a60a7415d811b042e01ac5718bc08d2f054c34ac033110210a40ba886a89670af4259860683b31c440ec46918a8615440054689817e033a089c0950225016e562810100b61b92341c25307fe107448684950035108e20080bb084519f61b6836502b2257a338c15906d9134e4b884d28cdf094c5314167843a007c4f482bd0c46149c0b3807d0d4919ae10e801f063615a459489e90c4601ec0b288a48cd3064c2774665929e199232cc1a90e8518960ae80d68c032ce445785a50e0d15062f685408bd703044dd45d98bce10222dac177030224cc0e745a786361dc2144c8ad0511168613889988b3b0b743c7459b951e182a2aec3f50b29152e2ff85be8a6317842e187270e5e1ca448588a7118229643118a1d06a10c7e35787350d120a0a0b5c5d502d5049618f82bd024a1892292c25f11bd14360a083588a1309c414945078a7a251439f873b11ee1c145de828289d3094c2f8801a83cf079c164416f8fca2a540b784df858208b40f4431d919e2e2a10ec31d0576087431144d98ba22d7a262c55f0a96004a24bc5f70c310ece1d983bd0ac511b60d98bb688b717545024447848a2a140e244438a7a283a217c1a503260dea208c6090c1a179c56043fb8bf22a8a1f7c5fb08910ede2f387270e5e1ca405b88a711820aec08d8351076e181a1efc5e70bba2264393872f016e229c15d811b06a20ede10a81f3111d0eae0ce81ce8753056c5cc801a871f0c3411d835086eb0be435c8b610c2d0dce2a586de86ab09f4533433f8ada1cca19ac3051496230c4e8433392f2233446342cd831a071a14dc1811369))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c21f8229001a15d42c280bf0742019c0a383890ece20b40858b18858b0f3c1e583a0841f1eec0aa887100920c0c29e818104ba237c26f889d0e761b4c35a88ab109620c43b98ac50c0e12ac28c85df0b3e179443b84e7064a0f0420586490dd6118440e830f061a22245168358840f13341be41558f760b143a181a902aa05dc0bf8587103a081c1078350840f012442588310ee61b4444888c1040d161e3a181a911ad055602487bb04a60974162829f0e8606a442588310ee626d444e86d30e760554238881c89bf14f4312447184aa0732223c4c909b10d8612985e114b2188c56286ef13e210c41e28360858b1af444888c105890e0e0bb835784aa073a162c7bb04ba0a0c0bf82c4864b17442b88636858b012442588310ee6081e26f885c82ab0d441a9838f158a01ac08e8663176211443758559168d02963ce87a702aa0c9419182d701ca0114052810d09e20b1400b8197040d02963ce80e500921e9c0aa834d014a1f54194c03f10b90be61388273002d07f619481e182921e820d0c1a103c105861c88422821f02ac08741318a9e1bd2074c26d06ad01e62b88634809301e417c87ef0b92006c09887d510ea012416f81fd17660a34074838301a6035c57380bb02c20dc45e143838c8217c438386a706821f944ec42f982621f540fe8063176507f603c881d03fa21dc17c887502621f5447d83831612005c03c881d09d207f443b864110ba03cc0718a8d10160e8424c816d0b0e18d21c1c1310faa21d402482df00f216ec2d885b704da09c43f785c90036190422384710382072a024c1310faa252449a8383009103a643a813101d21f52274c4cd168111c638386a70d8a0d0203cc87502621f541758b4500f20e0e09887d5015622ca03cc1310faa21d41758078830f1f140c3806686ab17cc267856b0a650c2626382530bba1c9c3978709114e23dc0f58383060e2b7c1a842958c8217c42e8856083d70c2409d8352826f094c00d413190ea208414a881d026e04c4314853504a6265443b8497050a1ad445585570f76153c2aa8bcd10e22e5c0c086b10ae104c6274861709d2094c40e899510ee0be42b08281130618a424b828500ea1abc2b2870903d621c428d84c70a020e343418a83026211d20f5c87700ea15b44c181eb13262efc27a84cd06fa262427d843b16dd07ae43b80750aea15b40cf8199031a005c23881eb09f602ec17d863306aa034a24bc25d04be1fbc2f5880685f3174c314413790ba0a5443a882109d2026c3ce8137092e0be430b45618ae201d224bc7bb10ba026c3ce8253103a265443b84e9092e11c4438416f82de1bd2238c98308e211a45b784cb0c2e0b944c981310b1e0634299824503d1125e42e809b0f3a13a430b82e5100e094c40e899510ee260c238846916de060429286b5115618a420789650e1504de42e809b0f3a0a5440e8875104213a42a788710ac2201c17281370f761fcc24b846917991fce29a818107a217343428628826f04dc43a45618ac204dc3dd45618a6a094c4ca88770302149435a88ab0d6215542b8854516de2e5c31441378a9a0be42b0883680eb18dc31a858f00ea04dc3e38227067a0d0214ac821052a21d2166c7fd01a90a5614a87f30fde0b3450588e712a6019a166c2550fb20b3434a43298fc60d9419487fc90730b6433e47f384aa0c7c3ce829510ee217446286af116a1fcc16c880715422ca23f9c25506da0d944ec87fc852b217412a831f0f3a026c2f882950fde18a42e98a490ffa1fcc3b8c30315521dc214ac32d052920de5bd8618904321d4410864f10391a4e349862886bb0d743d0882f817a0ab2416c27b12a1209e12e82530bba1cbc47b8a92904321d41298995138107de05e8066801f003c0fb4697936e0aba0f1c8f70a4901c60388066807309ec0f18038800b001434b4693800a1a4a12cc00504b1114e0028452852b001414a46ad800a1ab21d4c005075110be002842e828f00140a34813800a275a33ec0050cf920360028b4c8433001410c4201800a0802405c005170d1d8e0028762878f00141e34801800a29023fec00517311d1e00287468fe7001457e471b800a1c6a3f4c00515e51c5600287148e1f001438743e3800a0f8a3f2c00512051f8e00289728e73001439c43b9800a0ee21bbc00506ed0df6002837c8fbf00144b143bb800a0eea1bdc00506f50ec600283b0807f001401f47d9800a2a020ffc00503fd0cf6002833c8f8f00144e747c5800a26b23dfc00513550d16002834487cf00141f347b5800a23b23d3c00512bd019e00280668f4300144a7478188ba18323bfc0050b7a16c41b6836716ba253a3bec005091e272c46489ac8ef71f8458e878a8afb0b7c24b439b87ea0e6a27bc4f70af90b3627b82cc8ef313dc4754019909a006222dc45b003105be0b7801887f70fec00c44d989b200623bac4f7155d08061008018828b051400c476595f6006226ac4f709a91d8e57880188ebb2b7400c475b932e0062346c68d00310d3e1a780188eb3241c00c4757940200623aacb8d00311d4e5d280188e8f29ac00c473197360062396ca1700311c9654a80188e432da400c471f94a60062342c68500311c6e5488018884f109c00c45178a2e00622bdc57b00311c663b180188e2b280c00c44b7896e0062388c99b00311c3e57280188e17) (ReplayFast.packedGroup 6 0x7460e8810d05f21c64328815d06431f9c48f80d7000a02c404885a70ffd0be640a803103a10b762eb83910a29074642b85f10c86211421488490efa215c32185f1021a174414083910d0a123c4e58a6d0d061b7c39b838711921f1c13f40fb81f60a12086c18703a2131c086884e859f067c50f42b5902613b20e8c25303a2213c28d80fd05671c2446a41d1821a061e0068175885a2112086c3f114ca0e7c1b8810d10ae045440a8255138a234a08ac033108904361f8864713c61ed40ba40fd87ba0f8428040d98a9a1d52052c46d075901161f68720802f2ed43fe400d808a0294403800d002e207417c887105ba05dc0ca87d504a627dc448872901fa177204cc1f915a21d4a024c5fb030d011600680d903a21f5443b80450f3a01240528807109620c43b981150fde173c13285e7021a026416741d1931e003208ac0170d262072086c25f0b86179c44c866f13fa14ec29b809701261cbc39488f7118227dc228883a814b005c40e800d014a1f540ca892a814b005c40e800d05aa0294086832104ea04540e880670f7e16ac35541d18252049c36c4115802e056440e410d8fde029400b881d001a0b54124867d0ffa0d7c0ee81d111221ca4086811483a301143ce88c510b90436129800d0bba146c06cc9a710e102960248017103a003412483288133146c04c4045801a005c40e82ed01ea092402489e10bd21ec43ea8303014a201c2f3825f008a02445d688c703121abc44e80b70e760aec0e8889a808b097c02485e70606003417681ef10621dcc08680450f8a1f6443b87ef0566112c08880d9025e12cc15e80670a6a1b24116889d041205dc4fb42b384be179c1298979066627b439a88b5016e242c335410d84be179c08b810d08960f6200bc00d002e0ad200dc2e10cf21f1c5ce4017801a269c00b8870801f097412985dd112619bc393872f116a229c007829e802f003412681cf04a60d3400d82b3001a05dc0c48197002e0f6c3f788930a3617440b0862887b702e44dd40f98bce1a7c34c80f90e7e1af43048891081a231a17cc9a700190ace15982dd931a0032162c23303810ad64c787d485670124403834d001a212c418877302ee06240ca81970332005c3ea887104a6006c4fb86af113a224445a86d30e761ca42ee86a10a361fbc2e881bb054309e459f418b942a2c02085c6490e2902260c581b511ad01be26881b509b10076138818b0525003600687d5011202ac051801700de21c42668b8910ba0be400e8b0f157600543fd847a80e706d40e5406f80921eec29e800d0faa022442e80a90f3a117405580a3002e01cc3f785c9176601bc39d81cb121224a40da40898f76012408588710a7a0222085c00d0faa067414985bb143e0be2044c04901120d34150806f01ae2784085879c854300343ea801d011203f403987ef0e761c1439a85c90092035c57387fd0f4209ac26386b109c205dc14b82d310ba201c20382650bb109ae0dc81cc84b7056406b40fd8a36192412a81cd0ea606e43e280dd91ce019a044c0dd001a1f5400e80730fde012442588310ee6207412d873f0e76229c484860f0a36174434c88070bfa09bc06980d715ce04e43f28353039e07341818bb302c2022407e82d084b701242e486070b46034c57380b10fca0a820d2c2d30cf904f612a867c81bb1af4460804910ba03740bb860d0d7a230438180490c0e102c2cf84e681bb1af4460800d0faa01cc3f780490f760a5c037845d0f3a290c16e881d100e04f4132826a80df1834024404d8aa20e141f684f507b6165c0d2806f0099007600687d500e61fbc2e4801b01ba1e74054801c81bb0374314411592ee12d206ec049001a1f5443b85e100e61fbc20981150c121cd415a80dd16120e44159873681bb1eec024800d0faa172412d826f100e0c6c06e42b5809221dc2f087bb022a182439d870500e61fbc2e4801b056621c429e83830d610ace00687d500e61fbc2e4801b02e306741ab41158092042e22e885c80e71a4c03988770b86006a039c00d0faa17541368073056603043144073821600343ea80490f7609b40d481bb171606cc08a88710a7a181c39a873b0e121c1428d84c70b8a1414270838d06fe0e64314807314350456074819d12dd03360a380cc82171a4c00687d504da01242cc85df0bce006c40385d5066e26ec0b58bd9017202f407e8769022a18e431f85851766073a07ec17101fa0ef45c1400d801a042c3f782530d26006a107c51b098e0ad2085c00d0fde042c10780bd0e8d083e085800d0fde17540dd82b30b76116a085c00d0fde042c06085d50092125c4b489bb01a621744038bad0bce15e43ce410b801a1fbc2ea87bb00920dc408581558a7a060428d860082172004438400d841e055418182990092094c42e8629001a11cc1d084ab02160b143ce840b118a227439d86ef10ee174c5cf84950bf6160c31c44ab87420fb45038b6e88e70a64129804906fe0e241c282c516de150c265847310ee006c18d85e104aa201c102816d0f3a018400b44738606174c2b685f90c7e18dc29984990c921f9440e8591027a0fd40f28066861f17e435d42c585320124129810b0f3a231404d845d0ccd042e0858255003a05b45d6410b87fe207400d876d0279003642e830304a60124301800108ee0d3409e801b0bfa174c16284730876)) (q (ReplayFast.packedGroup 6 0x242c38286b10e161a9c38c885b10ca24f43f540dd8a5e019c3d380dd058e049c1b440dd8f4e0b4c16a82d701ba1f443db8799048e15bc0f28457046e163c29a85430c1a217c39f873b030223dc38289b50d6206fa06ec7a701b90c3e5cb87c5061e1cca2d3c3eb07e6019c399856f0a8a163a2ccc3f30019161e50487328b070f8400643df84ca17242ee83050e5e229c518835300d60f7a2bcc40d001908b611680668ab7174c20686388ab3165c31785908a9b0fc4033815b0019151e23686330a831f942ca45198a8615443994117936a1ad444e88ab0e762834273411188ae27b2073c5c101cd03f650a80fc81cf0394088811701ce1afa28ac3c50a420ad2280c4650816016227fc4650e6506fe0df87ea89db03040ae80d489730f840af814d097100f62b5803c80f3174403c44df85d60a5a26cc3810dba0432265c65d020502960ce80330fa1012e02580a481f3012c07c400f8096003a260c04b0d410c260258308897f012c34c44a9809612a2089c04b0225016e025805a87bf012c1ef43b780960eda25dc04b0ab111e6025885488c3012c559412180960482226c04b11111076025888e878f012c27f43ad80962ec21d3c04b13850e960258a748747012c55a439580961132056c04b01590cce025868a8633012c18c43218096244a15ac04b07590ace025846083fb012c37541758096198a08ac04b1119043602586e48207012c33040cb87d61222062c0cb018903f60dd8758818b153c06285f50be616cc00980150569032e2a785b31455031e1af84ba818b16cc4c94059902e004c00a800b0a8d015e0fe87e280a7103420e404b908a10b442280c7020617140ba80c508de103442b804b0e8a1d24460867700a6045440a4053820604343e683a700a601641d183a500ae171407e89fb108a05d4429819d0f4224ac57487ff0642288451e82e90f2903161d383a50746016402b8053019603144fd40cb8206171407e851b0565031625f8815022a215c081810d0f9a0314065833302ea067448c81cf044a07041e38271099a1fec2798385072a11e424544bf820604343e685c5066621140ba8853074e0e941d1805900ae014c20f84bf0f8a1e9c42b87ff00961d143a488c10cee288407e879513f6055c174877f147912fe19983e582ba03541b580bf0f41031606283e4883f0fcc0af800c87cb040c08687cd0bb603041e1896907c9032e0658103021a1f342e28175083e012c42b85d3083a10043f4441f820604343e685c5074e0e941d1805900ae014c3a4867701fa06744fd40cb820617140ba8853074e0e941d1805900ae014c065841d0ba6215c2f0804b0e8a1d24460867701fa27ec4ba85350c0d032e4a1841f020604343e6833302ea0ffc065800d091a0fac4fa84788197032c1494103908a0e9c1d283a300b2015c0298429085a040c1c8818687cf0f9c2454445833a23ea199c845085a101c22283331029111642283fb885a0f821f2c0ab07c903f628d80fc864309cc13883e4830f0fc41cf40fd898e03f20bac187102a05d419089b3088a0fec08a8857097b174c2068a08888b05d40c38815064211142068332888b05d44d983cc87f705d42058444830f05d41af8187021a1f3417583fb0be612f225dc40b0c390fee0ba835f030e04343e682eb162e12ea1e6c3f10915064e1f88596830f064c0c387cc8327064c2eb8321909210a44224193864221141e68815074e0e941d1805900ae014c01884290992264c37d810303260584409438789a206d416e4321908a215c1d383a50746016402b8053097e0fec139827107ca10a40818391083a1b7c1ce8495070e0c821fdc857108a12fc1fd84c089870e7c1ce83c90015130642288570be20f34320857100ea155431a8321085a106a25fc3a7074a0e8c02c805700a616e4214810307221c7a25ec5f50642102c47044bb8c322cd4222c46506410f3625d81870f9a0e9c1d283a300b2015c0298175108a10a4081815d079a102c232870b06410f3617589f90912123422285f3079a0c8225dc17506bd12e603387a1096715cc2ca44af82ba1222255c5e7096508762f6821c824b17b4092449f869a203208fc11f17a10f5e2e783d684030174100449b8b9e15021d4c5cf0d81017e02f83a8826f193c09b4497893e195223ac49f08e9124e24f849a88ef127c23b400d89820032248c4bb0019123e25f800c891b12f4006448b89720032244c4c30019056e0ad800c82bf057c006414b829600320a6c14d001911ee244800c88cf119c006446588ca00320aec15d00190fce1f9800c87e30fc40064473895e0032237c491001911b6249800c88d71234006441b89160032206c48f0019102e235800c87d70fac00644078c8e00320a9c15300190f8e237800c87c3194c00643dd8c9a00321edc64300190f66325800c82af055c006435f8ca2003217cc3d5152d07462b5841a826f19043268136830f21140c381d1085a003421482f902ba21243478856865319441af41d1821a07441948187108a0f6419086b910ae0be41af43d9908a0efe232835f885a0032194c55b0ded061e40a81870652190c199432986520cce08a88568653074408684c916d61b1442287b507c61194214884907221b7c1df4321802a004c00583e483a307440c3413d85b2193c09e42f98ca204340ae87190641) (q (ReplayFast.packedGroup 6 0xd445a989e90236226c035821503e6107208ac6030a12219416b814d01ef0fc40e840cd8fca164a03fc0f7008a1f44401825f04a6033442f851b098e1774337872f0e5223dc4fb8525003e05f43db8799008a1f44401825f04a61dac414809f00fe19cc2ef85e706ea218a066c799022a01143e8876b1052051c432830b0bda03343f5800f03be1abc36789f7118e0d441a98177012204e40e480cf035202c45a883d7094e0482066c99d15d2073438e85c1036e02e406641478f32051c18287eb039e26740cf871d0b821a920a3c799008a1f4447789f70d5e227445a86d306a604e406b85c1031a259c0e486590fd504be182800e822b1f941228239008a1f440a380430fd60c1451886cf0da222d4448874f0f96231a07bc0450fa2200c07b86d1112227dc46381770122073c57387e481ef01143e8880304a603dc44e88910e761ca42ee851b10be045411c812f047a26943db41158a1a0d441ac83f1061604e408a800d10ca11b43f2412f900607ac07a8045069a1dac4148239022a0d4c183841d03de0bec3a0886312f2114422f844c822b04e40a083f103260034244843b0a3103de02287d103d6097c3b5882913ee231c00f8093022a27441a88353027201ac07b812f10ca17b415e86c70e8a172c1d38aed083904be414876b008a1f44097885f04720fc40c9800d08361462097c51b0611045602287d1118e024c4fb801f02ee07ac1838115027e0d64094c239039d04560bb876b105204541fc8179131a1eda087c15d06d5042e062854902de185a038c46911d10136264819d09e600b4574891901ae2b9c1128070808b01343f5826d034a2194022819d1716095c0e7404d834a2194085885b009a01142e9840d1412043c21083f1001a122c094812f172e15d42a6412f8a321ccc1e7867a821f16e41ff84010a3210bc277404d809a1e6402280a9033a09c2026c045021e14640fd80f508ee218c0d288650216216c2e981b11032263c19a88030bfa013419f8074821f07ec07a8477034a2194085885b0ba60a640d880450bf62e5c1ff84950aea0fbc31c812f068209bc16187fb099a043c39c41fb834a2194085885b0ba60a640d880450a9e0314148861705ee07ec149819d05f201d423a8575087e0d0409982288527174c232840d07e9042e14c810b008a0a4c431854f033a13a447d84f50eea1c72149c1b1008a263c301819d16860a9417f80a904e309c414942a5808a067447d81a510ca09bc584871d137a1464215841b10160fc40a5800c83f7153c0fd41b1808a069443281b1033a09541b58331101506c602288e304aa067457487fd11f606c438e41a5808a06741ab81a4846f13bc2c7823307d106960d28045137a06745df88fb0e3907ee06282df0c2d069602288190a9e218c29a819d04e224640e78b0911f608e438e81fb03661faa085c045018f13240ce8a1f039623ec0da871c8133054c06b40458132263c063810b103200c443285710ba2180c02281a503ca1a1438583d10ac506961f8859507421f9456480ab15cd042e4c787b710be0264063860304aa1a540d287eb100608dc43285710dd22cac2b1852b0a5a1b1408542378bce09942e4853d063625142558735116a02dc485821d00820aec1d4849b024a075c2b284870b2a1c4c340869b035e0a9404080b508fe0fc2063c863018e08dc44240c7818e219411bc031037e2062063c0c710c602642e8807909c60bac215885b092a091c2b040c790c60264063823705d62064018850910c9031e44285f30bea00c4123873310320bac06345098be21c1c03c86a70836151c3f285a689c717c45bc80790c2e10ec12343f58816161a0a6c46508161cca06ec14d08de003204cc09907ea0374136858d1716219206ec7eb09c6217c28d858d10ca037440c860f0e5e229c2f282390fca09142ec850d03961e640e080a90a1117960e7816d039a05dc0e085cd0aea2bda06ec58d10ca0264271885f131e1edc12a8471037e05b430181c10aea03722c6c85f0a36131c4c787b70062206412a81bf039e05dc3af409981322194018881904aa11c40e7816d0b2a2eac4bb86ad0381026604c806510be146c26385c50bb2072c0d485e50fd6070430780090e4e1c2428185050aca0e3456a858c8bcb09b45d145d9975616de0518ae68133217c28d84c70b8a1f944f18595039a073c0338565035205dc45d809889c70fc42db88190062219427185cf8296056c4f1806689c716dc40c803110ca0fc442f851b098e263c3db8489001a112c23685cf0a7a183439d870509c605dc40545cf8b6e2064018886507e20034244843b10c6102c35987328b6f0fc40ae8489151200322d8c255110d16ae05580d68a470cc43d040458ae2011403a85fb0bf21cca15ac30504ca179c36786d10da602dc460890905761144304860f0a460f1428d82b48adf2e4438e452f84220824036822d825608b2138c5bb04e609c450f871c89ff00c440c44d38bae0e4421e44b58b8629621b4ca3d00610c3e0a6815f00cd0b5e4318031058f03144f742478aaa1e1211bc9e50c2e186459a854509fd06fe43182eb168503761fa83ed03de135c43181cf0b1e05dc2b1852d0a5e03740df84c70a361d7c432830f03cb10ac42d41bf8e1612d42bd885b0606134c43240dd8a5a14d403380dd1006179c30387350e76) (ReplayFast.packedGroup 6 0x1742ed80c112d206dc02f8a3708460dea02fc1b700ba09dc50c81bb0bb603040b581a700c625a41bc805f09f506de02e81b7078605ac0ff807f8056073a02fc5db0182171402f89bb0c6210b403f427782d6017406082a7170225820dbca1b00b9069e02e85db0182069c4b081b312ae03520d9c15b01a9069e02e816b0bb6030406a8b8102b60a9c4ab416b80ba176c0608aeb0b7a05ac21080d508de056c5ba416b80ba030439882ad03522bac2de816b098e171428d85dd0e4e1c24282838d146d05ae02e8aeb0b762584167894080c7005c02e85db018225a40b587231436005c40c85db0182069c57582ad0b7a06dc210812d00c5069e5c0812b036e018e031806682d7017400b85db018209e440c8a1b12ae018e216815a80bb0a8c2ea82ab10d20b0c1bf805d002209dc0d9816b100a018c263851b134605dc5d48a270fa5018e02e827703660a8c2ea8af90e8d017616182a30baa0174150881303950176161806306ee00b402e82a901a501761518b8b00ba0b0c03188131015018e15182790172262c40582ab000e0ac40f78063034d0ac616182ab054617543dc82cd04f202e45c582b104960b541e883c90ab10b56003838a859b0b0c409898d0f710b0e15182c317160c741cd837103750b0e15185bb08b60dc41ce42ab8546175408a837110010a8e00b881b04da21ba021c0430e8d09b6019885a8493239446f4017802e09243d081cc802f005c151871901820dc40d980b910260e7212ccbe70e390926195882e817b10ac3dc4025804a122200bc01701aa09640db82490179096612480170fc607143d0835b105d02f605e82ab1416019a00bc1e1002d092612481b704b20b0c05e806701721c64136841306e206cc214871d005a0e6421583f285870924151c1b7059909b612481b704b21ff40d9871901aa010c05c80c100ce0dc438b802d10b60e6412dc42d07e509663fe825b03ee0342124c35d038906160ad814b00cd012e12985dd0e5e23dc1d1818502fa012a070c72f0e5223dc02dc8c101c2016a079c0f3018a00c211dc1ef05f508de0ad8598820708f411d81028097012c136414f8bfa0b840508a7b0f8e0ce419d814f09e108860d4856509fa175c3ac4167816209c2090c675039102ce1f987a6815b10ac0598789015a059c3c781730e4e1cbc45a890b114e04840ce803082430c443a682a30f1a2ca41d4849b044204820b3c0b30f1202b408fc2eb126a2d143868a510156137a056c7a302e61ca44608727121602dc45a85e101661e243c8842b0dde27c41e2811f0f1e05741f08167063609942b483a9090602b20b3c78f0f1a0b4c12c411f82e61cbc4538727121622d42f0874d0f22172418885310de210dc3118567023e01ac1d240b38e9a1e44215817301661e8c0b382c30f1d059e0ae85c902e61c9c05b890b0e5e23dc39488c102ce097430f828513e2024411b878704920b541b1825b0f4d08de29a81730e5e23dc12e828302ee0a6c3cf83e104aa08dc0e3416784ba1d343c8878d063627dc463889b13d207d40b340b382e61cbc47b8727116a0974059834d027a095416b8b2903520fda059c1730e5e23dc4538727121602dc45a825d0e9a10ac2e4878f0622295c05982f905ee1e3410e82dc85ef04dc1a382f685f31d341d6878685ef04dc3cf829b17ba1e1a16ec1210751039e07280e685a70b74169859c85bb28d43fc42d78ff21e3412a864f063d0b160b682c4821f0f8408742c38e4e242c45a85e10b860c4441586230a6213f400742a5826e0d1a0c5c1bb03150a4e1398b7284e3094c522421384e204dc109427184e2219421683e284e309c42a288850c2909c6138824105230fc40a9848884e311a459840378c0600da136c2530bba226439485a30b3e1c0c460866f09c218343c080930782195a01bc88310821e0c14887c3006e012c1388864809714ec29b825309ba177439488c108a2012c13180930cdd00de441803704d90a460c0853d04d909c6129809b08ba277414587290cce136c2ee426d8b9a09b4141828b04ba024438787f684db1ad444e88ab0e76181c306859f08ae139c112c3f114d1084e00487dc83f714f430641e388ca1272071c3e114650026432842d085221bc0f181fb110603cc1ee824707e2038c1cf8009005e02ac1c8892d0ee907ee0f1887d044a219421680990f4a1174306821303f6225a04cc0a90131091e1f883a080bf286c060805f12ad089629e898f0f85084e0f1887d0a3608040fd8225036a084c57380d700be019a112c1cb039a2b842db87e4840306e44d441fb8b8a171c51c81bb10de09b450c41e390ca078c0fd40e9833a002457480e9039609140e041fb885221ba0f9c42d02b9023e05c80a11562023c03340218046008414541e390ca0eac3f280bf01aa10b40a540e1812a03820efc0a701421b320d8c86f034b10a4432416f873e0f241ce4075900601fc03a414783c61cba08ac71b01721a3203ac11500ea2194215885b0062175c26482dd02c21a140da83890e3901d60b785710ba2045402287d1069a1dac41480f910c617c403a8247172e079208ac0450fa21dac414811510c6051c43280f902df1fac22d81bb0b7608041a74147822a218c2f380450fa2094c3b58829061603e43f581470c46159407e8030828f0c2c2f3825f0e961d1445382fd1182)))) (q (q (ReplayFast.packedGroup 6 0xfc41b680dd0f41038e04f8789085a0cf200ec09f0f1200143d180e3057a14f43cf81cb03b60074074870c83b7072c04f8789000a1e8c07182bd0a7a1e7c13988be8397027c3c480050f46038c15e853d0f3e14d41468b2311f6038c04f8789000a1e8c15e853d0f3e14d44de870c81c714d400287a3013e1e240e5879f0a7a0ff412781f301461c340c7820903b61ff421680e283e7027c1cd87888397178c49a84150e1900963d2842d07b2027c3c481cb06621f143d083f302be009407141cb84aa07f204fc0050f461e443a6817301c200143d181f3013d001600b878b03ae1e34002878904be05cc39788f705061c9c0bb88b50b8a10b40ae81ca800b0014062834d139a0ca415782a3166a0d2e1df8796800b193c002811f8f3e09543c6864f002e047c3c481730e5e23dc29282f306fa0ad41cc834f06da0d2c1168401041a065c52641bd869a09740de8a7f0ef51086033846d05a908de11b839f081a0dc20e0c1c1039906b60d68502883f00b44c2428f84de0b6c14743d187a224d41fe86f887eb17cc1fa40bd934a02f20f7c425017907a60f781e8804b07bc0124411931a02f20f6c1ed0179100e52380bc81cf039c05e410b83de042a0a7c14f01790a9615280bc880314bc05e40d981b202f20d0c1a101790ff64cf80bc868b0d1405e401b803602f21fcc4b101790fde46e80bc87eb19a405e43ef8eaa02f21d9c1ef07650fa60f7841087af131405e43af875e02f21e8c5a101790dce1b980bc878f2a6405e43ad8bd202f21d4cb2101790e964c780bc87471d6c05e425184a202f2072c0e501790e6e59980bc8733293c05e438b8f2602f21bec833017900fe01f80bc864f07bc1934375934e02f21b1c93101790d760f7894a83b7076c05e435b83de158a105c20b0179083610680bc808f011c05e43378abe02f2104c2090179084610880bc860307bc18042f38aae02f2101c20301790b8e17180bc85b70b6c05e4197832e02f20c4c1890179063e0c780bc8347068c05e424b849602f2126c24d017906560ca80bc85db0bb405e42e185c202f2173c2f301790af617380bc83eb0cdc3ae41d7865200120bfc5bb0ec504ce24f80e10179030e002813301a902662168098813f127c05e407d850605e40bf82850bce0aec15e81d703ea01f4305809f0186113c22c810c81a302ec068435794de02f20eec1dd017900160028838869f191410f40218e521c0c39788f700410d1e02e87e08107035404180d6867b0574071c0e301790cce00082910f1d011602287d085eb0bd405e4215881a07fc2ad411b84ca0c142f3808106a628c4035832b0576046c10a841c86571b2405b88fd0e6a130218fc19d17250c7636587290e061cbc47b851b0302008218bc5450aaa01620a1c4550b860d441ac8143094611842908af486271c9c48585e10b960c4c298430f84ae0fcc2c8430987ba27ba183c5530179018e18b88b5016e1d0c10d806285ab0fc416a42ff87e212e417e843b00190bf61f884ae85f709740884191832202f217cc0150016004c1bc42f789a20df20ccc199017907060b681c082330bdc205811885ef211c1f1879685df03f450a81bb0eae1a5a0fec15d07b20daa0bac351047a2b141d6817508a212ec5a381fc80bf017c21487d085bb0fc4203848a85af1ca4460872f114e1c9c48585c9062217845a584b50de21bbc1a989af0a7e10c422642cd9796040a02fc7c90fa60b343e8805f085a103216ac18500190b363e8805f085a101c1f885cf001903c61c783c708aa03c2161c265063627a215fc5fd0f8e18fa127c24f017909b62a287ce848729f405e416982d218e210fc21f0ffa0cbc121422b836210ac136413386ce0db41a58133044e019a0f4c32703d208ac28842b585de02f210fc3670a460db20d6c21f03590aa60c280d6854717cc57f427b818a0abc30d861708d22eba0f3c5ff04f6079a14ac3f10b6100160f0800484c7107c3e240bd817a1eb43db842d02ba10a43dc83e107e21224006847b0b610766499858e817b098c05e87ab0f6e10b401987c30bfa101c20681d884c70aa43dc422f86e2061a10ec407097907662ad8169846e1f1a091c30d12f502f609187510f5e0a8c3d482bf01021f0418282650b921b3c45a829d121602dc1a681690f8617c4320857100f20a54117841b172e02f20b4c265093608744f4852702d207620ffc1ff0019048e15187a9060a099415f86cf116a1d443d780810f82172414e81a90da6242448582b7069a177428d84fd12021ef424d87c30c821d043db842d1232098c17d40818b920c1413286cf116a0a7c36888c1016e179c25f82bd0c0e18240918081056a10d41e28332857f0a8c3d4830506a604e43db8033085a10a43e1840707e215e43dc42b9826e0b1a0e5c0d50806072a158c3f1001909a613483fc855f031430c42ad87c2064a155ca1503761d5c157426387b60f8c4c140ff826e1b8a028c4070db5008614184e500a20984131802101fd0aa621487b6854f041c12b8694854705ac3db42a1899e152a13bc277057a10d421c859a84ef1b2405b85a90e6a10cc30541f787c20c3c1b5415b885606ca083c1bb142a2e2c19e85bb055a00640fb402582b601dc06b8025020e12220dbc5bd0b5e1efa0b5c42900b90306215805c80c70ae42d182be80bf1f4401987dc80bb) (q (ReplayFast.packedGroup 6 0x10c3e440eb8062207a06fc3dd01ed033606683dd0a8a037a071c15d06d9037e12a8192819b0f7412a81930aaa037a029c0cd00a6102c0ea40df802a002c0098379030d03362aa8053819a037c16e8465029a005400580130852014c2e9871681bf103420d8b7108521cca066c56d07ba033431d82630be20f74066856d0a8a18ec30b86350b5a14cc16088590baa06ac15840d980ea2062066c5450ada0f7423680cd0a8a11cc0ea40d5880e0fc40288595046e15d4210405b9122016a064c81b08522062029c37b06f210a4029871681831f2459b8822817f0cdc39940bd9182114456287030a7a07ec221860708be060c2cf84d909c102ee09f8320815b118429f8b4a80a30fc4028409d8d7a22d446086cf071e0d4c09d817480f30bfc2d840438302135c00480310086026c216842907e2206c1a3809504ba0e8428d84c706fe0a22021c009008601e4001842d07c60a4204ac70b0bae0e440028683098501e626b80311046251439f88f7047e10b4199404389ae002401881370086000c1fd882300ef1784102816b0fc1010e09b84d7001200c41fd84971046054c10789450e7e23dc14d80430fc1018e0a98002807b020c0644039849e0ad41b6403785da000a004c03710fa00243ee807911060904031825d04a621043c18865085202544378003030e0fc41238153070a0e2401c80cf017e106405d87e509221b34044846702c60634033849d0392094428f86750d7a2244460809d0202044a01cc0090fba01e44418241007a0f844128063006e21f44328247070a0dfc04a800302a60fc4214886f053221043c1809103be22a40c684cd0d5e227433388b50da61cec22584c10922203c237847b00721f940338349093a01dc08281e6812b090403c888300121f74031809b118a11741128666806f090403180090fba01e444180370006054c1298187012a177428d83910361025612e82530e4e1cbc45a88f7050622a446f8177012209340904085800a0e24342403d80121f7403c8883048200f40a9814b030a000c3f28037010a21f2044c18d12d902161f88247032616542758233039100f6120818707e2091c0068489079e10ec443849d0fca11bc09a8371019e00f420f407d918201f203cc241138201e443e8063053202144488729164a146c1f8824703a202242458489025a06143f284b281130f3c0f140858426000c03180090fba231443240058bae001203cc0c5048200243ee81370612153c232840b10ca127455d8a0708520634409886f032602ec122818501a9018e03180c10fed018e3fb81a5034d015e0ab800280ab0f041c084d90dba1bcc5628462809327c42f08623096a10c428a404784fa0b2416581dd01da03ac033838b068a011c108400380061e62020c3070de9009612780bc800b0e1c0b087de800700943c7800500061e8c3a680330f4a1744153842d0f16101c0b984a90f1a17f403c86a7064a08641f98546804b001412a80410f4a15c43248b2b0b2a009412d87c48083000c3d180050f221d3400b878b015a1e6c216815d00821e240998172808302242d5870d0146034201ac5c30bc215942b98623060607da012c3250e4a17ec3cb401985ee143a001c005000600643c58025000600643c58275000a00cc0fa87a4804b062c3c7401982e61cbc47b8003056e0014012878904ba00643cf828302ee276c37a40198032000c15b80250f120d340b9872f11ee001426b829b00621e942e880d908521e6c1c8868302de1e5a00cc00303ae1e3a001c01900061e244e680330f4a03cc175800502d6190419286a70682001410040038032001414080030f3e00d411d83a2806b000c3cf80c50f1a097c1298281003200143c8874d056a05cc00b872f0f1623dc0208283050a025404e87a502f202442e886450af61ae432e8035028a02c413f8bed0091000e00c878d00060ad40a381728007135c3c6825f050200143c8874d0f1e08ec01887a502e61c9c39788f7050e27dc04a817702fa08c400186870d3a01543c581bb00ae041a02ac0b7116a097c1298305053a06bc02a80630436037c2f782ba80af092c0e24035800a15ec0b98727116a1d3414f831900d2114c5f5401980321e3c3c680350f4a021402b878b00821e24586811e80830c6c00287910e9a05cc393872f116a02dc47b8b290586010404e809503a626e45e040858c9e0df41fa824f05e607b45ed861680af00643c7864f00ad00d600285f10069006607980330f4a038c01987a5010a001407980330f4a17443018619166a006431a85770695006600280330f4a17441a6843b08ea046423685290e4a133c288801903760d0201ac64100f22de430b8b35087600d2071c617010b10b41ed4005885a0012012c2df0109001607180050f1e00cc3d280250f4615142aa879708ca106c16e40e3804a1e8c002878f00661e941ed80f30c2a11942058797043a2faa04fc24d03250096002878f0f221d3421480250f1a01743c5830504ca05cc1db872f023608f44538a30804b00143c784290f3600cc3d285d3085a10342fe840702d100761f082fc800b027c3c4800502e21e7a002c0050f4600942f0801d0b8a146c21684c701c6027c3c4834d0f221d34214879b09da1e2c0e582d313e21d7c18d82650e6a060c0bd8277095602dc4858269024a0d0a0e5c15d07c2) (ReplayFast.packedGroup 6 0x11612e82530d9e1b4445a8891177219d2020c00f016a007c004834d00a2216c02080d90856101a020c00f008a132400f80090ba2014c183804100aa1c440c888bd1025014e00f8009001e132458780450ba2014c39988bd09920b3c037871c80ab01540d181910e3a0f5c37b83ef0e65015637a8373017d014e007801f0012014442d805500a6042a02ac00f09920b3c00f80090ba215dc3b2871d01fa1fac362805110521dac43181e501f20614401827d0542023404380ce80a710ac1ed4051801e0114264801f001217441a68391096e1b7c16783870e3a1cb42df827d011603643168426808b003c00f8009069a17e42fe85fb01b21ccc31584470aa21bd438883c903861642011c40701b1003e42f800f003e0024414876b00a6146c02886cb063a1ca402280230c82218a029c01f001217442b880530fa2011420381e502c205fc25b4053808e1fac007805310be218c29e834d0302045c1bf809503ca091a029c01f001215c42f886410e0e01d435387c70fca1572011c8c10e0614f43548a0f03f62af405e802300a90146007885f003e0024021840710c605540224047803e002402e82a7082601aa007c85f00a2003c02381890821012e2e9806709320afa023c71d032e1042007c51b0b8a007c004800f0fd6017413c80b902b62e2a007c01f0012177439788a7001e1f440228195075a028c2038003052e2cf4029400f904e007c00488290ed617740978729100623042fe814f0006012c431800f05e60b8c181804680a70b6c4014051803e00241a6824d074a01443e8809503c9012605886b6803f00c404780a509ae014c414876b003e1fac02e841300920c0c155806b86e210ac0c3404980a617843b5882909ae029400f87eb0092229c4ce835106a608e409c8ae904b1012602e84130b861d2c215822f05dd007e2f085c30622007c39f874b13e2182431184b5078a0124290843100d6128404e82b280d717842e183110c4609743a1812309fa0d8200fc311114e23dc36186f106a622a44da874f0e8601ac03d801f023a085c0b284ca814b1f44022819d014a03a457485890de902963e8819d088a011438e89bd0b12073a047c0530c06187c414876b069a023c3f583df0622183c401800f05ae011424b8112811f029408c82390b86014c2f088990bba1ca44608609078a1c9c485853510520c4c3b58539047a0174242822315d225fc25a86210e3a200c18180ad0aca02e42288abd061e1a8c00181b7011d02962e180530bc222642ee8729118218241e2872f114e20a4189876b06a21b5c1858315100602943e8835715b614e405d8002814b014c2e185dd0e5e229c1a883150dae178444c8729118218241e2882906261dac0528539018e02ee22880ba818f170c02985e1113202942ee872f114e0d44185880306061ca44608727121620a43b580c7157a0454370822e818f1784304814308f1029602985c30bba1cbc45383510616200c36b81390bc21ca446086090896029402985c30bba1cbc45383510dae178439488c10c1223dc393870910520c4c44c829909ae1dac22880fb074e14542d282610d3606b408a40a580060b84073405390c6010c052880300a6218c17280c70fa204dc13d8030818f0294401886300a60b945a14053814a200c431803115ae000c01880c70a1a1b3c485814100a6170c3e886d70856129402e885b0fd60c443d982210c4d014e0298031018f08e443180a5100617dc30f834d018e0a94021854f026e03fc15c85970b1e0f2c23a83bd0882047c0c6819f064e0ee416884f7012a08aa08fc5f7132604c42dd877909ee0b42063c863014a200c56b87d080a700c4431854f00a502d606387d080a7218c08f80430fa2218c05288030bee20a43b581370486185430b844b05ca000c0a0850d0da21b5421588910dfa017425687eb00a612041888267136a01ec04b80b502f2196a08fc863014a200c16f8b42814b0d3415b80d910c604dc3e88031014a2d0422284e90b7615ba08cc3750061044e3e882db04de0114203836900110446203800881ef103400440c381862d3c07b80a312921be207bc34d1242035a061c34d1242005c07980f70c3e21ec1af80c2820f095407140f781ee000c00b87f10fae03cc12e8255039e05dc08880e387c2038a07bc15104aa2b1c0b683e101ae10b42e040f38012192410f40ed802e1fc412a8471039e05b40d4817701da1f5c1ae89b500561abc06988b502cd03b60cd8b950df1032e42f80cb10f6037e21680428197217c01880eb000210b400e409f8852217a038c18f051d01663f281c880a71f4445487ea8087010c1ee805908ca0bf2021c3dd00b211941638053001201c407580310f92206402182f300e20f7402c8465058e027a038c0590bea0f7423280710afa032c23d83ff172a1124246812701dd032e1ee80cb030e0dc4066c3f1030e165428581cc81970f7402c84650bea032c30a858b091e11ac3f240cb87ba016423285f50fca04b4245858b0c2901660298009019a0c5c0298009019a0f7406f805907d6165c0298009019a037c02c850107ba09141f583e70195037e06f8053001203341ee80ed058e153c2808abb0cfe064c0c683bb048a061404140ed80a60024066803113d608bc1ee8193048a1f9423782d4813f0f7404f8053001213fc00480eb0062))) (q (ReplayFast.packedGroup 6 0xf40078255021d00f601e800f00ce057c04e8598807b003c03380f7011a057c01e400f8082002403a80f7001e044402383cc801f01d407b8111001e091416a4071822201c203ac11107e201940c3854106e2021a007c3f1001e064a038c3f1010e03d2032c065014900264a0800880d701ac04c80e6803301f42ae8b2b0031002600480eb069a2484009c07500390026004809f00b900263f8865f0012217a007c0130915002600787d700e221ec0408429040a21a42ef80f70012022c16a40818102003c065403b84aa027401d408190be2504031842910d203dc08882b08003000400e407180e2020440f40718c9e250442f800f0fae030c03880ba812f0b142c740718136217c00787d702ba10a443484ed0fe21dc41f2404f8f4219c2007c00f013e21a2007c00f103e013c076833c809f0e94007881f085603b4434403b810e165459583f30031003e00784290eee01c401d800f010221ec04b880908ba0fa439a88b5016e1cfc453804f0bce172418282650852274c51881eb053e036c1664097869a03ac007806b085a10a4434806d01ee197c00480b5046a025c2a6408181be003a01dc03b001d01c605888350eee01c440480a30fe20c140408351032a04a2051c16b001d01c616d826f034201c437c80a3080502c643d82f5016202ac05183f70df102c643d82f507a1013e02e87f0804f08341048027009d01ee0ae8582803301ec0438067003202c2052c0a505a902c6043807d016103fe07f886d0852218a07fc08510f503f6216886281f309ac3fe408f801a0152023c00d008e04441f88043085221b407b82d50116164c11380ac808f135c021800d00620154411400d8026010c023800d1536023c0188822811f0fc400683e10b61004e023853508961784302873b121227f400683d500260f8414a4013808210a41f88013006203ac40b881b0a361c2a009c5430025003602385350896010c019800d07c2162402088230182178430284290e76206c48484d313fa146c1d580ea801b10ec1f8800d02ba0b540328047008600cc060808f0a81011e08880f90116011c07c858107e2044444340f987e2044407ac59507e204442a080a503fe02b2009c69105f200540098377072d002607b806d0011023e1ea85810a52010c0e7819d06b60652033c093011e019a072c3f107c2245a03ac0d7083e091a023c43b05a9006603d85b300ea01bc17c850e8017193c07a82d9056a0bac07f8b6501ca002c07c891c80172854373804700160be40098018808f133c0f4804681f3010c308854504fe002c00980150856175c38b40e581fe193c07287a10aba019c02181b90a2e03ea072c0e507fe03f2072c5f501ca244407c40ff8c9e010c072856b01fe0fb42bf8103085a1cca081c5f50c2903fe1cf850b08e1039607a80bb008603f42eb8391087a2a0c07240cb81961f5a07ac0f5072203f602180fb88562c4a07ac0f5037203ec5e1806681f7095432780f902560db207cc64f11cd03d607a864f0bea185c289857f073d03d607d80f50c9e03f407c801281f7193c07e80f9002903d632780f501f603f62f98b1681f7002c07cc3ed0aaa28a207ac3bb07620014021842b16e103c605e836c814f029c06b40ef814e028439140038152000c47f40e7811602c2072c0f508e9036607a8300815f03d4057404f81ea013a06ac0f501dd000e1738002814f029c00140c7820a000a05fc109000502f60a8800281770bc400140b985d2000a050c0a1000502a60548002801318d400440b58c720022058c637001102b631d8008814b11b4004409d87b2002204cc3390011025e19d800881270cc4004408f865e0022046c32d0011022e2ba8008810f15c4004407d8c92002203dc5d1001101d62fd800880df17e4004406d8ba60022035c5fd001101a61da81ec80c31784311405584aa0ab2028c1bf0081012e12683ae808f15141aa4045833e2efa019c033001d010600788188077026400140238086208a00fc7a102922d2200dc42d001f0d343b588290046011c3f5801b100603641328305001e1f4409b8863066a046c030801f0d9e1b4405b889100f9007e2f3830504ca0cac51884c105761cfc0f886fe801f0a04052800e8037003c00d82810149006e022800f003e0024028803b060e093407282e100360ea438e403b801e1f4402280ff00a2011c3f588630046010400f800910521dac0f28061009600ec007404b809617f43f580550726071a02ac8db00a9018635e88b511821b3c55e80f080ab174c3a18271060602c402a8229067d014601181e5008a003c030819f107d011602387eb0fa2097400f80090bfa008c00788290ed6000c0a080510e7e10ac42d85d3008a012c0e78177033e06344da895b0e3a227411e84fb0da6125424c89d1072a218c54d864103f2086202acb9f0cca1cca025c5d30bfa09143f282570676126402585850c71011601180470fd60104028876b10521f4400181410e7e003c0cc8307049a0d8c01d8bbf03520e4c336820904160b8c027886300d201b41ca804506b101463b588290082008c02387eb0fa2000c00788a711ee14344e88a87115226d411c830d0126025c0bb8051083a0c1c1e3806907a60d8c029c3930415014657681028047007c00480230bfa0104203818707e2035410a83708047007c004834d0045) (q (ReplayFast.packedGroup 6 0x1f9400a846b05a9000e0238002800f00ac013800b1046007c003800d003a002c3e4801100ee032403180ef01a1001e005802100120124021800700361f2402881370c2e02fc0578017005a003a004c027003a05ac005801d00061f243f0825d003e208c06080210122171400488a900321abc44e80af12161cec03183f1001a12442f080290dde11f4202862109f21022004c0030012019c1268031038e00b41c980af0412031c1054021804a010c00d800b000e00dc0008723004200ba015c0df00390096012816b003900a6001800b003a1d8440885c501c21772012c025004f006c019800d8222019401487e5001a064a012c00b00be0304411801d001610b401280190e4600840138029800604441f88187091603dc1b840278006002c00e87e104ba1d8440885c500ee032402d80630d121af433a8058803300641234025804a0934018804f03de0dda012c01d01be000c0058009049a00c400f802506ee0fc401a8111030e01a41b88185019e106401980c10921009600180670052014c0e4401f885a00760058040802f00ac057400b802e000c00580070c9e095404b84708017000c0128371003e002c00e83f1150601ec21d872a804b007c00e83f107c2037400687a10325007e07d80fd004a007c025402580160094013806d0006005c079825500fa036403581c0804f10b43e8806f07060bea005c00b00ae01541f883e1001a1222005c42d017a095401e816d0e3a028406b4003807e02040218003007200140118027008a06d40268376800701d403980710006020403f803b118a0184462889d0e76117404d863d0cce2b14228810100160dbc376810c80c3227439d845d0136199c3c0837f0a6a018201dc03b008101d60018073006601c42f08075008208143f0407f8fd610a403f87ec80eb020403a407381061f42038c08100e601c2041c07f12f901ce039803300fe0322039c08100ae020c05387df004201ca040c42d00fe0792000c207000101fe04280008007000c07f407995760002034c0890001019e0cc8000804b0094000406187f2000202ec31f00010136026800080a30ae4000404f933a0002025c3ab000101260628000808f03a40004045888a000201fc115000100f65748000807313240004037808a000201ac04b000100c61e38000805f264c000402792320002011c4f3000100860c6800080330e24000401389de0002007c4f50001002e001851c80130c1c00040078a9e0002002c19d0001000e26b8001800e00040058013008100060078005000600c400487c9001600044998063007d004e0008037049e038a001c00b0002000a005c009001e00c4020800b0f9201dc011400b80020e92004c15d00250016002800e800f00042168041000e01bc00483a50fa100260208001049e003c018800903de16d40b6871d05f602f40414007800210b44318041049e0ad4179837d0c9e04f4034808b073200e40ac822d004d00060048007001e002c0008255128a1cd448585c3021e0c0c030856501c9002e005800f0002061c0208031072225aa005c0090a36131c00480070a7a00040078247128a0dfc39e4007801e0004002c0310046023c00e40018002001c216800b00820024007895d0e761c1429e82550012073c21581770d620012005c001085a0142003c001009210b405c80a9052e2eac05e842b01a2216a000c0070002002400780430fb6251439d890900ba27f2000c0010012001c007800b0c06083c4a28735121600641f0810704aa036401a810f0166165200cc00f0012251439f88f7047e0102005c007001e00c40118001002e041c12a80430fea036408783030f4e0c8c01e40078032001c004800f128a1cec382805f0a7a002412a81cf06ba10ac0bb802f0fa61ac434240078032003c01887c90fb6000421587d304aa005c09e800b0c9e11c40e7808106ba070411988e706ca001c015802f0b1e0354069839d04da184c30884170832112200cc019001e00240c085c3008e177439788f711be09742ee872f11ee0a2c048842b163e0f0c3b78020808f002428d825500ce01fc1ae4019801e00c400481810b861d8401080090a36011a000c04f00320004004853d001e225402ec0090a360fc402f83e100f20072027c0011299006600087db129a010a000c019009e00240078181128a1cfc47b89b500ba01bc1a6800080bb002400789450e7e23dc0c085070516103c020404f8032003c004894503021cfc47b89b500b9006600780310032013c021882300eb0f8412a80cc809f0064023800b01f9011e0078031008d006600c8017037a002428d800f0b86092200cc00f0062208c06f8040801f003c03a8017049e0d3403e804f08e2073c00c81c10466080c0ec4019810e093c00c408b806e093c078400580ce02ac002885a801f01d4007808704aa0062037c0170fd5019e06b8ae70f4203e2027c04f06ca07841b3404f8126013c033400f8012003c03a8017098e095403e8471011a073c04081c102da06a40a4817706ca022c2c78b2b015a14d426a851b0b8a1ac438087090a0a0e3404c82eb03360ecc1ad849300de02541dd409993ce0d7204ac06d0525023612a807d01020daa010c5dd085a0082040c9d90381011e215804680bb10ac02e8b1e80eb003c024c42d0081011e04a881a807b0aa402481b2801f) (ReplayFast.packedGroup 0 0x7008a001403c80030002004c011804b00ba16241bb801f048a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480437 : (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) p2480437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h76 h84 h92 h100 h106 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u116 := (R u120 (R u100 (R u84 Z2692 84) 100) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4055,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1113,(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨(R u1 Z398 1),Z4161,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1288,Z2392,Z3425⟩,⟨Z686,Z1551,Z2615,Z3775⟩,⟨Z882,(R Z1734 u36 36),(R u120 Z2889 120),Z3936⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1148 7),(R Z2219 u108 108),(R Z3232 u64 64)⟩,⟨(R u76 Z467 76),(R Z1365 u28 28),(R u44 Z2436 44),Z3519⟩,⟨(R u7 Z714 7),Z1580,(R u37 Z2703 37),Z3835⟩,⟨Z907,(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116),(R u57 Z2924 57),Z3975⟩⟩,⟨⟨⟨Z284,Z4101,Z284,Z284⟩,(R u84 Z1209 84),(R u101 Z2311 101),(R u120 Z3292 120)⟩,⟨(R u76 Z529 76),Z1475,(R Z2486 u108 108),Z3577⟩,⟨Z774,Z1600,(R Z2776 u56 56),Z3880⟩,⟨Z969,(R u37 Z1910 37),Z2999,Z4015⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4135 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1244 57),Z2351,Z3325⟩,⟨(R Z625 u5 5),Z1534,(R Z2562 u58 58),Z3645⟩,⟨Z808,Z1652,Z2799,Z3909⟩,⟨Z1058,(R u37 (R u7 Z1974 7) 37),(R u57 Z3106 57),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1124,(R u44 Z2121 44),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z424 65),(R (R Z1313 u30 30) u58 58),Z2409,Z3446⟩,⟨Z697,Z1556,Z2636,Z3784⟩,⟨(R u84 Z891 84),(R u100 Z1754 100),(R u120 Z2900 120),Z3962⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4085 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1165 71),(R u60 (R u44 Z2226 44) 60),(R Z3236 u64 64)⟩,⟨(R u76 Z478 76),Z1381,(R u44 Z2448 44),Z3547⟩,⟨(R u71 Z736 71),Z1584,(R u101 Z2729 101),Z3859⟩,⟨Z917,(R u37 Z1882 37),(R (R u57 Z2929 57) u58 58),Z4000⟩⟩,⟨⟨⟨Z290,Z4116,Z290,Z290⟩,(R u84 Z1219 84),Z2325,(R u120 Z3299 120)⟩,⟨Z545,Z1495,(R u121 Z2516 121),Z3593⟩,⟨(R u76 Z790 76),Z1604,Z2784,Z3884⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R u101 Z1932 101),(R u60 (R u57 Z3003 57) 60),Z4019⟩⟩,⟨⟨⟨Z334,Z4141,Z334,Z334⟩,(R u57 Z1251 57),Z2365,Z3337⟩,⟨Z635,Z1538,Z2577,Z3668⟩,⟨(R u1 Z823 1),Z1656,(R Z2829 u56 56),Z3920⟩,⟨(R Z1070 u69 69),(R u101 (R u71 Z2000 71) 101),(R u57 Z3116 57),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1128,(R Z2142 u58 58),Z3193⟩,⟨Z440,(R (R Z1337 u92 92) u122 122),Z2415,Z3469⟩,⟨Z701,Z1560,(R Z2642 u116 116),Z3820⟩,⟨Z897,(R u100 Z1799 100),(R u120 (R Z2908 u116 116) 120),Z3966⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4089,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3247⟩,⟨Z493,(R Z1390 u92 92),Z2465,Z3564⟩,⟨(R u71 Z746 71),Z1589,(R u101 Z2742 101),Z3866⟩,⟨(R u84 Z944 84),(R u101 Z1890 101),(R u121 Z2938 121),Z4004⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4122,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1224 120),Z2339,Z3306⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z1499,(R u121 Z2529 121),Z3615⟩,⟨(R u76 Z796 76),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 Z2791 120),Z3901⟩,⟨Z1023,(R u101 Z1937 101),(R u121 Z3036 121),(R Z4025 u106 106)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4147,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1270 121),Z2375,Z3384⟩,⟨(R Z647 u69 69),Z1542,(R Z2590 u116 116),Z3713⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z3924⟩,⟨Z1077,(R u120 (R u100 Z2054 100) 120),(R u121 Z3132 121),Z4044⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4070 u106 106),Z35,Z35⟩,(R u7 Z1139 7),Z2214,(R Z3207 u122 122)⟩,⟨Z458,Z1341,Z2427,Z3500⟩,⟨Z705,Z1565,Z2646,Z3824⟩,⟨(R u84 Z903 84),(R (R u100 (R Z1866 u68 68) 100) u108 108),(R u57 Z2919 57),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4093,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1182,(R u37 Z2294 37),Z3260⟩,⟨(R u76 Z522 76),(R Z1468 u30 30),(R Z2482 u108 108),Z3570⟩,⟨Z758,Z1594,Z2762,Z3875⟩,⟨(R u84 Z950 84),(R u101 Z1898 101),(R u121 Z2942 121),Z4009⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4131,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u120 Z1228 120),Z2346,Z3319⟩,⟨Z599,Z1530,Z2542,Z3620⟩,⟨(R u76 Z801 76),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u120 Z2795 120),Z3905⟩,⟨(R Z1046 u5 5),(R u101 Z1941 101),(R u121 Z3040 121),Z4029⟩⟩,⟨⟨⟨Z387,Z4153,Z387,Z387⟩,(R u121 Z1277 121),(R Z2380 u106 106),Z3390⟩,⟨Z656,Z1546,Z2595,Z3756⟩,⟨Z869,(R u101 (R u65 Z1698 65) 101),Z2845,Z3928⟩,⟨Z1089,Z2064,(R u121 Z3142 121),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4056 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1120,(R u121 Z2109 121),Z3158⟩,⟨⟨(R u65 Z415 65),Z4167,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2394,Z3427⟩,⟨Z688,Z1553,Z2616,Z3776⟩,⟨Z883,(R Z1736 u36 36),(R u120 Z2893 120),Z3937⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4077,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1158 71),(R Z2220 u108 108),(R Z3233 u64 64)⟩,⟨(R u76 Z469 76),(R Z1366 u28 28),Z2439,Z3521⟩,⟨(R u7 Z716 7),Z1581,(R u37 Z2710 37),Z3837⟩,⟨Z909,(R u37 Z1873 37),(R u57 Z2925 57),Z3978⟩⟩,⟨⟨⟨Z285,Z4102,Z285,Z285⟩,(R u84 Z1213 84),(R u101 Z2313 101),Z3293⟩,⟨Z531,Z1476,(R Z2487 u108 108),Z3579⟩,⟨Z778,Z1601,(R u120 Z2780 120),Z3881⟩,⟨(R u84 Z997 84),(R u37 Z1911 37),(R u60 (R u57 Z3000 57) 60),Z4016⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4138 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1245 57),Z2354,Z3328⟩,⟨Z626,Z1535,(R Z2563 u58 58),Z3663⟩,⟨Z811,(R Z1653 u92 92),Z2804,Z3910⟩,⟨Z1060,(R u101 (R u71 Z1988 71) 101),(R u57 Z3110 57),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1125,(R u44 Z2128 44),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u65 Z427 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2411,Z3449⟩,⟨Z698,Z1557,Z2639,Z3789⟩,⟨(R u84 Z892 84),(R Z1763 u106 106),(R u120 Z2901 120),Z3963⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4086 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1167 71),(R u60 (R u44 Z2229 44) 60),Z3239⟩,⟨(R u76 Z480 76),Z1384,(R u44 Z2453 44),Z3548⟩,⟨(R u71 Z739 71),Z1585,(R u101 Z2732 101),Z3860⟩,⟨Z935,(R u37 Z1885 37),(R u121 Z2935 121),Z4001⟩⟩,⟨⟨⟨Z293,Z4118,Z293,Z293⟩,(R u84 Z1220 84),Z2329,Z3300⟩,⟨(R u76 Z573 76),Z1496,(R u121 Z2519 121),Z3596⟩,⟨(R u76 Z791 76),Z1605,Z2786,Z3886⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R u101 Z1933 101),(R u57 Z3010 57),Z4021⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4142,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1253 57),Z2369,Z3339⟩,⟨Z637,Z1539,Z2586,Z3670⟩,⟨(R u1 Z827 1),(R Z1657 u92 92),(R u120 Z2833 120),(R Z3921 u106 106)⟩,⟨(R Z1072 u69 69),(R u100 Z2048 100),(R u57 Z3117 57),(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z2170,Z3204⟩,⟨Z446,(R (R Z1338 u92 92) u122 122),Z2418,Z3472⟩,⟨Z702,Z1562,(R Z2643 u116 116),Z3821⟩,⟨Z899,Z1817,(R u120 Z2909 120),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4090,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),(R u37 Z2281 37),Z3257⟩,⟨Z512,(R Z1391 u92 92),Z2471,Z3566⟩,⟨(R u71 Z748 71),Z1590,Z2748,Z3868⟩,⟨(R u84 Z945 84),(R u101 Z1891 101),(R u121 Z2939 121),Z4006⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4128,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1225 84),Z2341,(R u120 Z3310 120)⟩,⟨(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),Z1527,(R u121 Z2532 121),Z3616⟩,⟨(R u76 Z797 76),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2792 120),Z3902⟩,⟨Z1025,(R u101 Z1938 101),(R u121 Z3037 121),Z4026⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4148,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1271 121),(R Z2376 u106 106),Z3385⟩,⟨(R Z649 u69 69),Z1543,(R (R Z2591 u116 116) u122 122),Z3745⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1677 1) 37),(R u120 Z2839 120),Z3925⟩,⟨Z1080,(R u100 Z2055 100),(R u121 Z3136 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4071,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1141 7),Z2216,(R Z3209 u122 122)⟩,⟨Z459,(R Z1362 u28 28),Z2430,Z3501⟩,⟨(R u7 Z707 7),Z1566,(R u60 Z2649 60),Z3825⟩,⟨(R u84 Z904 84),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R u57 Z2920 57),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4094,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1184,(R u101 Z2304 101),Z3261⟩,⟨(R u76 Z523 76),(R Z1469 u30 30),(R Z2483 u108 108),Z3572⟩,⟨Z761,Z1595,Z2770,Z3876⟩,⟨(R u84 Z952 84),(R u101 Z1899 101),(R u121 Z2943 121),Z4010⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4132 u106 106),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1235,Z2347,Z3321⟩,⟨Z605,Z1531,Z2553,Z3632⟩,⟨(R u76 Z802 76),Z1634,Z2796,Z3906⟩,⟨Z1050,Z1957,(R u121 Z3041 121),Z4032⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4156,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1279 121),(R Z2381 u106 106),Z3412⟩,⟨Z665,Z1547,Z2598,Z3757⟩,⟨Z871,(R u101 (R u65 Z1703 65) 101),Z2850,Z3929⟩,⟨Z1105,(R u57 Z2067 57),(R u121 Z3143 121),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1121,(R u44 Z2118 44),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z418 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2401,Z3443⟩,⟨Z695,Z1554,Z2618,Z3778⟩,⟨Z884,(R u100 Z1750 100),(R u120 Z2894 120),Z3938⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1161 71),(R Z2221 u108 108),(R Z3234 u64 64)⟩,⟨Z472,Z1367,(R u44 Z2440 44),Z3524⟩,⟨(R u7 Z720 7),Z1582,(R u37 Z2712 37),Z3854⟩,⟨Z910,(R u37 Z1879 37),(R u57 Z2927 57),Z3979⟩⟩,⟨⟨⟨Z287,(R Z4114 u106 106),Z287,Z287⟩,(R u120 (R u84 Z1215 84) 120),(R u101 Z2316 101),Z3294⟩,⟨Z535,Z1487,Z2488,Z3589⟩,⟨(R Z780 u12 12),Z1602,(R u120 Z2781 120),Z3882⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R u37 Z1913 37),(R u60 (R u57 Z3001 57) 60),Z4017⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4139 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1248 57),Z2358,Z3331⟩,⟨Z628,Z1536,(R Z2565 u58 58),Z3665⟩,⟨(R u1 Z814 1),(R Z1654 u92 92),Z2806,Z3914⟩,⟨Z1064,(R u101 (R u71 Z1997 71) 101),(R u57 Z3111 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1126,(R u44 Z2130 44),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z428 65),Z1331,Z2412,Z3452⟩,⟨Z699,Z1558,Z2640,Z3795⟩,⟨(R u84 Z894 84),Z1765,(R u120 (R Z2906 u116 116) 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2235 44) 60),Z3245⟩,⟨Z483,(R Z1388 u92 92),(R Z2459 u64 64),Z3550⟩,⟨(R u71 Z740 71),Z1586,(R u101 Z2734 101),Z3861⟩,⟨(R Z938 u20 20),(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z4002⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4119,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u120 (R u84 Z1221 84) 120),Z2332,(R u120 Z3304 120)⟩,⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z1497,(R u121 Z2523 121),Z3613⟩,⟨Z794,Z1606,Z2788,Z3897⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R u101 Z1934 101),(R u57 Z3011 57),Z4023⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4145,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1265 121),Z2370,Z3341⟩,⟨Z644,Z1540,(R (R Z2588 u116 116) u122 122),Z3675⟩,⟨(R u65 Z840 65),(R Z1658 u92 92),(R u120 Z2834 120),(R Z3922 u106 106)⟩,⟨(R Z1075 u69 69),(R u120 (R u100 Z2049 100) 120),(R u57 Z3118 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1132 7),Z2183,(R Z3205 u122 122)⟩,⟨Z450,(R Z1339 u122 122),Z2420,Z3473⟩,⟨Z703,Z1563,(R Z2644 u116 116),Z3822⟩,⟨(R u84 Z901 84),(R u100 Z1845 100),(R u120 (R Z2910 u116 116) 120),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),(R u37 Z2285 37),Z3258⟩,⟨(R Z515 u12 12),(R Z1392 u92 92),Z2475,Z3568⟩,⟨(R u71 Z749 71),Z1591,Z2753,Z3873⟩,⟨(R u84 Z947 84),(R u101 Z1892 101),(R u121 Z2940 121),Z4007⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4129,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u120 (R u84 Z1226 84) 120),Z2343,(R Z3313 u124 124)⟩,⟨(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),Z1528,Z2537,Z3618⟩,⟨Z798,(R (R Z1630 u30 30) u64 64),(R u120 Z2793 120),Z3903⟩,⟨Z1028,(R u101 Z1939 101),(R u121 Z3038 121),Z4027⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4151,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1274 121),(R Z2377 u106 106),Z3386⟩,⟨Z652,Z1544,(R (R Z2593 u116 116) u122 122),Z3746⟩,⟨Z859,(R u37 (R u1 Z1678 1) 37),(R u120 Z2841 120),Z3926⟩,⟨Z1083,(R u120 (R u100 Z2056 100) 120),(R u121 Z3137 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4072,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1145 7),(R Z2217 u108 108),(R Z3210 u122 122)⟩,⟨Z460,(R Z1363 u28 28),Z2432,Z3505⟩,⟨(R u7 Z710 7),Z1568,(R (R (R Z2670 u20 20) u36 36) u56 56),Z3830⟩,⟨(R u84 Z905 84),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R u57 Z2922 57),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1196,(R u101 Z2307 101),Z3262⟩,⟨(R u76 Z525 76),(R Z1470 u30 30),(R Z2484 u108 108),Z3574⟩,⟨Z768,Z1597,Z2771,Z3877⟩,⟨Z958,(R u101 Z1901 101),(R u121 Z2944 121),Z4011⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4133 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1239 57),Z2348,Z3322⟩,⟨Z609,Z1532,Z2554,Z3635⟩,⟨(R u76 Z803 76),Z1641,Z2797,Z3907⟩,⟨Z1051,(R u37 (R u7 Z1971 7) 37),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4033⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4157,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1280 121),Z2382,Z3422⟩,⟨(R Z677 u30 30),Z1549,Z2601,Z3762⟩,⟨Z873,(R u101 (R u65 Z1704 65) 101),Z2858,Z3930⟩,⟨Z1108,(R u57 Z2074 57),(R u121 Z3144 121),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1123,(R u44 Z2119 44),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z422 65),(R (R Z1312 u28 28) u58 58),Z2404,Z3445⟩,⟨Z696,Z1555,Z2620,Z3780⟩,⟨(R Z887 u20 20),(R u100 Z1751 100),(R u120 Z2895 120),Z3961⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1163 71),Z2222,(R Z3235 u64 64)⟩,⟨(R u76 Z477 76),Z1378,(R u44 Z2442 44),Z3545⟩,⟨(R u71 Z733 71),Z1583,(R u37 Z2716 37),Z3858⟩,⟨Z915,(R u37 Z1880 37),(R u57 Z2928 57),Z3999⟩⟩,⟨⟨⟨Z289,(R Z4115 u106 106),Z289,Z289⟩,(R u120 Z1217 120),(R u101 Z2317 101),(R u120 Z3298 120)⟩,⟨Z538,Z1494,(R u57 Z2490 57),Z3591⟩,⟨(R u76 Z785 76),Z1603,(R u120 Z2783 120),Z3883⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z1931,(R u60 (R u57 Z3002 57) 60),Z4018⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4140,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1250 57),Z2359,Z3333⟩,⟨Z631,Z1537,(R Z2566 u58 58),Z3666⟩,⟨(R u1 Z817 1),(R Z1655 u92 92),Z2824,Z3919⟩,⟨Z1067,(R u101 (R u71 Z1999 71) 101),(R u57 Z3112 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1127,(R u44 Z2132 44),Z3188⟩,⟨Z436,(R (R Z1336 u92 92) u122 122),Z2414,Z3458⟩,⟨Z700,Z1559,(R Z2641 u116 116),Z3816⟩,⟨Z895,(R Z1787 u36 36),(R u120 (R Z2907 u116 116) 120),Z3965⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1171 71),Z2276,Z3246⟩,⟨(R Z491 u106 106),(R Z1389 u92 92),Z2463,Z3563⟩,⟨(R u71 Z745 71),Z1588,(R u101 Z2736 101),Z3864⟩,⟨(R Z940 u20 20),(R u101 Z1889 101),(R u121 Z2937 121),Z4003⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4120,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u120 Z1223 120),Z2335,(R u120 Z3305 120)⟩,⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z1498,(R u121 Z2525 121),Z3614⟩,⟨(R u76 Z795 76),Z1614,(R u120 Z2790 120),Z3898⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R u101 Z1936 101),(R u57 Z3012 57),Z4024⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4146,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1268 121),Z2371,Z3382⟩,⟨(R Z646 u69 69),Z1541,(R (R Z2589 u116 116) u122 122),Z3710⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1666 1) 37),(R u120 Z2836 120),Z3923⟩,⟨Z1076,(R u120 Z2051 120),(R u57 Z3124 57),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1135 7),Z2211,(R Z3206 u122 122)⟩,⟨Z457,(R (R Z1340 u92 92) u122 122),Z2424,Z3488⟩,⟨Z704,Z1564,(R Z2645 u116 116),Z3823⟩,⟨(R u84 Z902 84),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 (R Z2911 u116 116) 120),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1177,(R u37 Z2291 37),Z3259⟩,⟨(R u76 Z520 76),Z1447,Z2477,Z3569⟩,⟨(R u71 Z751 71),Z1592,Z2758,Z3874⟩,⟨(R u84 Z948 84),(R u101 Z1895 101),(R u121 Z2941 121),(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4130,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u120 (R u84 Z1227 84) 120),Z2345,Z3317⟩,⟨(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),Z1529,Z2541,Z3619⟩,⟨Z800,(R (R Z1631 u28 28) u64 64),(R u120 Z2794 120),Z3904⟩,⟨Z1032,(R u101 Z1940 101),(R u121 Z3039 121),Z4028⟩⟩,⟨⟨⟨(R Z386 u68 68),Z4152,(R Z386 u68 68),(R Z386 u68 68)⟩,(R u121 Z1276 121),(R Z2378 u106 106),Z3388⟩,⟨Z653,Z1545,Z2594,Z3754⟩,⟨Z864,(R u101 (R u65 Z1692 65) 101),Z2843,Z3927⟩,⟨Z1088,(R u120 Z2057 120),(R u121 Z3138 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4073,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1146 7),(R Z2218 u108 108),Z3211⟩,⟨(R Z462 u12 12),(R Z1364 u28 28),Z2435,Z3506⟩,⟨(R u7 Z713 7),Z1569,Z2700,Z3833⟩,⟨(R u84 Z906 84),(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116),(R u57 Z2923 57),Z3974⟩⟩,⟨⟨⟨Z247,Z4100,Z247,Z247⟩,(R (R Z1205 u20 20) u56 56),(R u101 Z2310 101),Z3263⟩,⟨(R u76 Z526 76),(R Z1471 u30 30),Z2485,Z3575⟩,⟨Z772,Z1598,Z2773,Z3879⟩,⟨Z961,(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u122 122),Z4012⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4134 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1242 57),Z2349,Z3324⟩,⟨(R Z621 u5 5),Z1533,Z2557,Z3641⟩,⟨Z804,Z1642,Z2798,Z3908⟩,⟨Z1054,(R u37 (R u7 Z1973 7) 37),Z3105,Z4034⟩⟩,⟨⟨⟨(R u1 Z396 1),Z4160,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1282,Z2388,Z3424⟩,⟨(R Z678 u30 30),Z1550,Z2607,Z3763⟩,⟨Z881,Z1712,(R u120 Z2888 120),Z3935⟩,⟨Z1112,(R u121 Z2102 121),(R u121 Z3149 121),Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480437 ok2480437)
