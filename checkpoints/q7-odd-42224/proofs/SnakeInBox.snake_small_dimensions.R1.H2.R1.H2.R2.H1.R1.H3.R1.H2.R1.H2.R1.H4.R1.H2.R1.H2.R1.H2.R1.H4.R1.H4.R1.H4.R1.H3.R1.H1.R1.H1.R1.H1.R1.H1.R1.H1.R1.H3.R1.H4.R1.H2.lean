import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2459833 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (lf 123705863905425) (lf 8412670172896167502018) (lf 68726792478765)) (node (node (lf 1187975) (lf 102265050841116) (lf 1187975) (lf 1187975)) (lf 102816082665643) (lf 909391) (lf 208915598884972)) (node (node (lf 117108257235077) (lf 138550948364346) (lf 117108257235077) (lf 117108257235077)) (lf 3557187603) (lf 53332555817045) (lf 3277083)) (node (lf 88521223397525) (lf 35738356244535) (lf 141302345375905) (lf 3244369))) (node (node (node (lf 2483134469) (lf 12080021511) (lf 2483134469) (lf 2483134469)) (lf 29140078338083) (lf 99135754491495030974873608) (lf 1135037413930598604)) (node (node (lf 3288604689) (lf 105564659515436) (lf 3288604689) (lf 3288604689)) (lf 130304007577771) (lf 941365585509941392) (lf 1720444884832075870)) (node (node (lf 3691192343) (lf 1695939) (lf 3691192343) (lf 3691192343)) (lf 12148048020) (lf 105180088500219139439820828) (lf 3326251)) (node (lf 2214846491) (lf 106115691405487) (lf 13134568226422340206660) (lf 3277149))) (node (node (node (lf 319495) (lf 14227767303) (lf 319495) (lf 319495)) (lf 11611185285) (lf 12175328519692063703106) (lf 7449747505)) (node (node (lf 10134659219) (lf 109963242962996) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 119311307415701) (lf 3293443)) (node (node (lf 1261025489527668744) (lf 123158724870216) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 104466222637226) (lf 121510330736797) (lf 3506487)) (node (lf 14966579351) (lf 869299194305052832) (lf 57731273252903) (lf 3539301))) (node (node (node (lf 13490135177) (lf 102264782405656) (lf 13490135177) (lf 13490135177)) (lf 15637733513) (lf 5167947789) (lf 2105577)) (node (node (lf 46732801155093) (lf 14227767350) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605713) (lf 14564368585) (lf 3211535)) (node (node (lf 10404369013426501148690) (lf 1695870) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557138589) (lf 123710025195679) (lf 3547567)) (node (lf 53328528744465) (lf 55531042054213) (lf 1908937) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 8265006124671624773776) (lf 8412670172895966150788) (lf 8389501005)) (node (node (lf 1302663) (lf 109961632350236) (lf 1302663) (lf 1302663)) (lf 102816082649251) (lf 1958095) (lf 208915598770268)) (node (node (lf 117110136348821) (lf 109964048269376) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 51133398294557) (lf 3522845)) (node (lf 88521223348365) (lf 35738356211743) (lf 9445746397716005126304) (lf 3424597))) (node (node (node (lf 10000343173) (lf 12482723847) (lf 10000343173) (lf 10000343173)) (lf 55528894341157) (lf 119310502109321) (lf 7449960551)) (node (node (lf 10805715081) (lf 13892943916) (lf 10805715081) (lf 10805715081)) (lf 130304812884133) (lf 5704933395) (lf 14093884496544365527102)) (node (node (lf 86871620378758) (lf 15033983072) (lf 86871620378758) (lf 86871620378758)) (lf 30239992635415) (lf 139103322218715) (lf 3178801)) (node (lf 2080595991) (lf 1581121) (lf 13134568226422339960868) (lf 3408225))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (lf 15369281669) (lf 1794255) (lf 1657385143260479536)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 118761551593620) (lf 3449251)) (node (node (lf 119307280490633) (lf 13422805064) (lf 119307280490633) (lf 119307280490633)) (lf 104466155389082) (lf 9298167940976811278492) (lf 3440955)) (node (lf 35736342749213) (lf 1153027620231053472) (lf 13208364209916567371846) (lf 3457383))) (node (node (node (lf 24740957888517) (lf 109961363914776) (lf 24740957888517) (lf 24740957888517)) (lf 1044931881714614408) (lf 14832771277) (lf 17181769944)) (node (node (lf 46732801122309) (lf 16912449590) (lf 46732801122309) (lf 46732801122309)) (lf 11215908654132681342992) (lf 15101272217) (lf 3326223)) (node (node (lf 120409073901723) (lf 138552693194836) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472861) (lf 53332690051105) (lf 3375433)) (node (lf 87046201075363972919820304) (lf 46734412128261) (lf 7449960547) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 2885984291) (lf 113263053914246) (lf 59930162339885)) (node (node (lf 1695919) (lf 123155772080156) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 6510223437) (lf 139104127525053)) (node (node (lf 7822230218758660702340) (lf 123158187999296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 169328347856932) (lf 53332555767837) (lf 3326245)) (node (lf 121508719730837) (lf 34638576148527) (lf 7181475939) (lf 3359063))) (node (node (node (lf 13221601413) (lf 1597447) (lf 13221601413) (lf 13221601413)) (lf 10773348923200854310916) (lf 7969930299079227113608) (lf 8523735087)) (node (node (lf 14027071633) (lf 11543560236) (lf 14027071633) (lf 14027071633)) (lf 8707655931444491223180) (lf 51132995624981) (lf 17248821441)) (node (node (lf 13745439023113) (lf 1597542) (lf 13745439023113) (lf 13745439023113)) (lf 1396149973036613654) (lf 139103053766813) (lf 3424565)) (node (lf 6375596055) (lf 175926223028256) (lf 130307497435301) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 16912449543) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113556504708) (lf 1925339) (lf 1657384043480219696)) (node (node (lf 29139004465171) (lf 12080627764) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 5570617367) (lf 3547567)) (node (node (lf 972861642219094152) (lf 15034081376) (lf 972861642219094152) (lf 972861642219094152)) (lf 139101174472891) (lf 69825498701915) (lf 3326271)) (node (lf 53330676293663) (lf 581699) (lf 1908841) (lf 3391851))) (node (node (node (lf 112711552966797) (lf 123155503644696) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 13758931085) (lf 8389615675)) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (lf 12953460909) (lf 8255152219) (lf 3408153)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 139100905906333) (lf 1585320401457348640) (lf 3490121)) (node (lf 123705863954585) (lf 97926681079912863791333380) (lf 15906726059) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 10469212167) (lf 1089541) (lf 1089541)) (lf 11476967587) (lf 44535120453641) (lf 139104127590605)) (node (node (lf 5435957261) (lf 10470015004) (lf 5435957261) (lf 5435957261)) (lf 11068532859376786292772) (lf 5436416017) (lf 139104060407996)) (node (node (lf 30238247673875) (lf 12885934144) (lf 30238247673875) (lf 30238247673875)) (lf 169328347742228) (lf 68725718556749) (lf 3309863)) (node (lf 8117414157133615939724) (lf 69823216705567) (lf 106993846205060452603936802) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 13422878792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499043) (lf 8560262142083443753096) (lf 16040706222)) (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 12544200348022960848916) (lf 3195139)) (node (node (lf 10330320810210796666888) (lf 1597566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11585104751532957909018) (lf 139103322218701) (lf 3359031)) (node (lf 12819112095) (lf 141300197744801) (lf 127558718357668) (lf 3391845))) (node (node (node (lf 13490004101) (lf 85772107743256) (lf 13490004101) (lf 13490004101)) (lf 10846928735012479320070) (lf 6241787981) (lf 811091)) (node (node (lf 29139004497941) (lf 1597494) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 188021991850006) (lf 3227913)) (node (node (lf 32437673631771) (lf 1695846) (lf 32437673631771) (lf 32437673631771)) (lf 103916399599773) (lf 8523604059) (lf 3440961)) (node (lf 35736342732817) (lf 1630403) (lf 7047258185) (lf 3375473))) (node (node (node (lf 385031) (lf 10201579544) (lf 385031) (lf 385031)) (lf 10994520702001000833058) (lf 1695823) (lf 8255266875)) (node (node (lf 86321931657349) (lf 116560715481146) (lf 86321931657349) (lf 86321931657349)) (lf 864788446912544912) (lf 14967087323) (lf 3522841)) (node (node (lf 51129505521685) (lf 15301853284) (lf 51129505521685) (lf 51129505521685)) (lf 9298023808194401632412) (lf 123710025212065) (lf 3244363)) (node (lf 123705863938201) (lf 117111478853765) (lf 8389501035) (lf 3375485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 7822338331541218279556) (lf 8389501029)) (node (node (lf 1302673) (lf 105563585773596) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 1712335) (lf 208915598884956)) (node (node (lf 117110136316053) (lf 12483280954) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 68725987057755) (lf 3326235)) (node (lf 88521223397517) (lf 35738356244511) (lf 9445746397716005191888) (lf 3342673))) (node (node (node (lf 2483200005) (lf 12080701492) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 12101532526851584983048) (lf 1067481769849749676)) (node (node (lf 5436088337) (lf 11543273516) (lf 5436088337) (lf 5436088337)) (lf 130303739125925) (lf 1008921229322190992) (lf 1720444884832075838)) (node (node (lf 2080563219) (lf 14227767363) (lf 2080563219) (lf 2080563219)) (lf 103366241058964) (lf 105181121531399715726917660) (lf 3391789)) (node (lf 2214846487) (lf 106115691405471) (lf 13134568226422340206628) (lf 3211615))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (lf 15369347237) (lf 1695949) (lf 7315726385)) (node (node (lf 10403094675) (lf 12080242740) (lf 10403094675) (lf 10403094675)) (lf 3154468903) (lf 121510330671253) (lf 3326211)) (node (node (lf 88520954929289) (lf 125357748158536) (lf 88520954929289) (lf 88520954929289)) (lf 104466222637210) (lf 139103053717661) (lf 3522871)) (node (lf 14966841503) (lf 1153027620231151792) (lf 61029808365607) (lf 3359079))) (node (node (node (lf 7379382255801213173892) (lf 105563317338136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15637815433) (lf 7315628109) (lf 2105561)) (node (node (lf 29139004465157) (lf 15033172022) (lf 29139004465157) (lf 29139004465157)) (lf 4362477613) (lf 119311307448473) (lf 3244303)) (node (node (lf 102815008792731) (lf 123159530176596) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 122610177917086) (lf 3178821)) (node (lf 53330676293657) (lf 46734143692805) (lf 1925227) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 8265006124671624741008) (lf 1630279) (lf 8389500973)) (node (node (lf 1433735) (lf 10469629980) (lf 1433735) (lf 1433735)) (lf 129205167022243) (lf 1712209) (lf 141304224653533)) (node (node (lf 117110136283269) (lf 12885549120) (lf 117110136283269) (lf 117110136283269)) (lf 3959840787) (lf 68725718605853) (lf 3178785)) (node (lf 103914654638229) (lf 69823350956087) (lf 9445746397715736690848) (lf 3473749))) (node (node (node (lf 13221568645) (lf 12483354682) (lf 13221568645) (lf 13221568645)) (lf 55528357404677) (lf 128106595131529) (lf 8523735147)) (node (node (lf 11879456905) (lf 116559775957036) (lf 11879456905) (lf 11879456905)) (lf 130303739076749) (lf 745555) (lf 17249050849)) (node (node (lf 86871553228934) (lf 15301640259) (lf 86871553228934) (lf 86871553228934)) (lf 1396149973036711974) (lf 123709890977949) (lf 3211569)) (node (lf 4228112411) (lf 35738356162593) (lf 130307766132933) (lf 3440993))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (lf 99517413499013) (lf 1925327) (lf 13577299093589848621104)) (node (node (lf 15944596496403) (lf 125356405981236) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 120960574849172) (lf 3482023)) (node (node (lf 119307817394313) (lf 14227767375) (lf 119307817394313) (lf 119307817394313)) (lf 106115557187765) (lf 9298154428528259072156) (lf 3506491)) (node (lf 53328528793629) (lf 1153027620096835744) (lf 13208364209916567371814) (lf 3506535))) (node (node (node (lf 9887797112474236461060) (lf 10201194520) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127554490237064) (lf 15906513101) (lf 8523849851)) (node (node (lf 83418980732527781374738436) (lf 1032246) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702701) (lf 14564270233) (lf 3522835)) (node (node (lf 120409073868947) (lf 14228111444) (lf 120409073868947) (lf 120409073868947)) (lf 103915996946589) (lf 53332555735073) (lf 3408201)) (node (lf 88521357631641) (lf 55530505150469) (lf 7449960491) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 2886000675) (lf 1646665) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 125354795368476) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055131685) (lf 5436448785) (lf 140754468831452)) (node (node (lf 7822230220957683957892) (lf 125357211287616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 169328347856916) (lf 68725987057741) (lf 3211559)) (node (lf 6936696433977169445004) (lf 34638576148511) (lf 6778806307) (lf 3408215))) (node (node (node (lf 11074183301) (lf 1105987) (lf 11074183301) (lf 11074183301)) (lf 11611185315) (lf 8560226109437932765320) (lf 69826438324327)) (node (node (lf 14027202705) (lf 138550008840236) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486540) (lf 1531274456545771588) (lf 141304157438144)) (node (node (lf 18143619768329) (lf 16912449603) (lf 18143619768329) (lf 18143619768329)) (lf 11437260579116744491030) (lf 123709890928845) (lf 3473717)) (node (lf 6375858207) (lf 1441187619047604256) (lf 129757943210180) (lf 3539297))) (node (node (node (lf 9739988966106397196292) (lf 16912539772) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1368103) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 46731190509587) (lf 12482723894) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 6375923735) (lf 3383707)) (node (node (lf 972865490711134344) (lf 15301640271) (lf 972865490711134344) (lf 972865490711134344)) (lf 103916399665325) (lf 8523620447) (lf 3350935)) (node (lf 18143888220177) (lf 680003) (lf 7047274597) (lf 3441003))) (node (node (node (lf 918820095555379332) (lf 125354526933016) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438747504683) (lf 15906611405) (lf 8523833451)) (node (node (lf 99516339626131) (lf 109963645616186) (lf 99516339626131) (lf 99516339626131)) (lf 11879686289) (lf 6241869851) (lf 3424537)) (node (node (lf 51129505521691) (lf 15033417824) (lf 51129505521691) (lf 51129505521691)) (lf 7084401006900703232156) (lf 12986944728738600452128) (lf 3539273)) (node (lf 123708011454623) (lf 117111747322053) (lf 130857723322538) (lf 3449251)))) (node (node (node (node (lf 2483101701) (lf 10470088732) (lf 2483101701) (lf 2483101701)) (lf 11476983971) (lf 44535120437257) (lf 139104127590573)) (node (node (lf 2214731785) (lf 98967589650476) (lf 2214731785) (lf 2214731785)) (lf 90673421184014633310388236) (lf 6510223377) (lf 1153060608667254972)) (node (node (lf 1677910035) (lf 13422362691) (lf 1677910035) (lf 1677910035)) (lf 103915996881045) (lf 51132995575837) (lf 3195179)) (node (lf 8117414155484147122316) (lf 69823216672815) (lf 1876069) (lf 3539287))) (node (node (node (lf 1105927) (lf 1695751) (lf 1105927) (lf 1105927)) (lf 125905692565667) (lf 647245) (lf 7449976913)) (node (node (lf 1812111379) (lf 105565196386356) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 1531274456545656852) (lf 3227907)) (node (node (lf 1261025489527685140) (lf 13422420040) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11585104749883086422042) (lf 123709890863261) (lf 3408183)) (node (lf 10671579287) (lf 141300197728433) (lf 129757741613220) (lf 3424613))) (node (node (node (lf 10268844169) (lf 94568200896536) (lf 10268844169) (lf 10268844169)) (lf 10847144907794593103878) (lf 7315529805) (lf 811059)) (node (node (lf 46731190542357) (lf 13422362678) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622125) (lf 188022797156374) (lf 3326217)) (node (node (lf 32437539397651) (lf 16912449615) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021037) (lf 6376087583) (lf 3473729)) (node (lf 53328528777233) (lf 1613893) (lf 15638241481) (lf 3408241))) (node (node (node (lf 647199) (lf 94568469331996) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 663631) (lf 8255135803)) (node (node (lf 99516339658901) (lf 123157785346106) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 14832853147) (lf 3162395)) (node (node (lf 10477894764999764770828) (lf 16912449638) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9298010295745849426076) (lf 141302345490641) (lf 3260747)) (node (lf 106113677893777) (lf 125907571875973) (lf 7315742765) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 8412634141899923931268) (lf 7315693645)) (node (node (lf 1433745) (lf 10469531676) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 1695943) (lf 1711436586065690716)) (node (node (lf 99516339626117) (lf 12885450816) (lf 99516339626117) (lf 99516339626117)) (lf 3691405347) (lf 53332555816989) (lf 3391773)) (node (lf 103914386186389) (lf 69823350956091) (lf 8302034753247350751392) (lf 3375445))) (node (node (node (lf 4630814725) (lf 442375) (lf 4630814725) (lf 4630814725)) (lf 55528894275619) (lf 12101532530700077023240) (lf 1135037413930401964)) (node (node (lf 5436219409) (lf 13087637548) (lf 5436219409) (lf 5436219409)) (lf 130303739125901) (lf 696403) (lf 1720444884831944766)) (node (node (lf 3691175955) (lf 14228676692) (lf 3691175955) (lf 3691175955)) (lf 103366241058964) (lf 105181121517887267174711324) (lf 3457325)) (node (lf 4228128799) (lf 105565935485086) (lf 13134550210374361710628) (lf 3318163))) (node (node (node (lf 1122439) (lf 15033171975) (lf 1122439) (lf 1122439)) (lf 12148056197) (lf 1794253) (lf 7315529777)) (node (node (lf 10403111059) (lf 13893009460) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 120960776315076) (lf 3350935)) (node (node (lf 119307817394327) (lf 13422608456) (lf 119307817394327) (lf 119307817394327)) (lf 855787295844155546) (lf 139103053652125) (lf 3359035)) (node (lf 1318945) (lf 1153027620231151776) (lf 56631493189671) (lf 3408231))) (node (node (node (lf 1155085) (lf 10201096216) (lf 1155085) (lf 1155085)) (lf 96768164659336) (lf 100344827939109294114897932) (lf 1908953)) (node (node (lf 46731190509573) (lf 15301640246) (lf 46731190509573) (lf 46731190509573)) (lf 3288702993) (lf 14564368537) (lf 3260687)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 106115557073053) (lf 1843297) (lf 3227973)) (node (lf 53330676293649) (lf 55530236715013) (lf 7449976939) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 6912811079) (lf 68726792429645)) (node (node (lf 1433759) (lf 13892812828) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 53331750395977) (lf 141304224653501)) (node (node (lf 6641530511650192507012) (lf 13893107776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 53332555767885) (lf 3178789)) (node (lf 121506840682637) (lf 69823350956079) (lf 9445746396616225063072) (lf 3490133))) (node (node (node (lf 10000375941) (lf 12885426183) (lf 10000375941) (lf 10000375941)) (lf 55528894275589) (lf 128107132035209) (lf 8523735143)) (node (node (lf 14026940553) (lf 123156845821996) (lf 14026940553) (lf 14026940553)) (lf 6936768500368374268044) (lf 679955) (lf 17249050817)) (node (node (lf 1253401) (lf 15302418532) (lf 1253401) (lf 1253401)) (lf 1396149973036711958) (lf 139103053766869) (lf 3375413)) (node (lf 6375596059) (lf 1441187619047604256) (lf 130307766132901) (lf 3473761))) (node (node (node (lf 1122313) (lf 835591) (lf 1122313) (lf 1122313)) (lf 125906229502117) (lf 1794243) (lf 1657385143260282928)) (node (node (lf 29138736029715) (lf 12080431156) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 990910679573102740) (lf 3514795)) (node (node (lf 720660063086346376) (lf 14228774996) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557187757) (lf 1826911) (lf 3522875)) (node (lf 35736342749209) (lf 1597507) (lf 13208337187768711561254) (lf 3539303))) (node (node (node (lf 95118293082253) (lf 13892780056) (lf 95118293082253) (lf 95118293082253)) (lf 127555161342088) (lf 14832738501) (lf 8389615723)) (node (node (lf 86321931657363) (lf 105565599039546) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 1794139) (lf 3178773)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971885) (lf 1585320401457348688) (lf 3424585)) (node (lf 106113677910173) (lf 55531042021381) (lf 7181459499) (lf 3473779)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 6644097059) (lf 44535120453701) (lf 130307900350637)) (node (node (lf 1187857) (lf 10469818396) (lf 1187857) (lf 1187857)) (lf 59926672416811) (lf 6510223433) (lf 140754468831420)) (node (node (lf 7822230220957885309060) (lf 12885737536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1387137825643986964) (lf 53332555702301) (lf 3227943)) (node (lf 8117288054694580748428) (lf 69823216705591) (lf 7181492323) (lf 3424599))) (node (node (node (lf 13221666949) (lf 1597575) (lf 13221666949) (lf 13221666949)) (lf 12148056227) (lf 8560262138234951729288) (lf 69826438324271)) (node (node (lf 7674638256168252833928) (lf 11543756844) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709974640019669132) (lf 1531274456545771540) (lf 3162371)) (node (node (lf 18143619751945) (lf 16913031292) (lf 18143619751945) (lf 18143619751945)) (lf 1531963) (lf 139103322218709) (lf 3506485)) (node (lf 10805829787) (lf 1441187619047604256) (lf 129757943210148) (lf 3309923))) (node (node (node (lf 9740205138888510980100) (lf 1032199) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 56628540137507) (lf 1679437) (lf 1007699)) (node (node (lf 46732801122323) (lf 12885426230) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 188022797254726) (lf 3178761)) (node (node (lf 972865490711117960) (lf 15302516836) (lf 972865490711117960) (lf 972865490711117960)) (lf 103916399665309) (lf 6510338079) (lf 3375425)) (node (lf 35736342732825) (lf 811075) (lf 57731273498697) (lf 3457387))) (node (node (node (lf 918828891648401540) (lf 10201382936) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438613270563) (lf 14832738445) (lf 8523833435)) (node (node (lf 117108525670547) (lf 12482895930) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 6376087579) (lf 3473689)) (node (node (lf 51129237069845) (lf 15301656676) (lf 51129237069845) (lf 51129237069845)) (lf 9298023808194401697964) (lf 1585320401457250336) (lf 3162443)) (node (lf 88521223381137) (lf 125907840344261) (lf 1941613) (lf 3187075)))) (node (node (node (node (lf 4630585349) (lf 11543085063) (lf 4630585349) (lf 4630585349)) (lf 93469629776035) (lf 57729796874249) (lf 130307497500845)) (node (node (lf 3288473609) (lf 11543167020) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786243596) (lf 101553310987325458780586000) (lf 69827243532351)) (node (node (lf 30238650343447) (lf 13423370312) (lf 30238650343447) (lf 30238650343447)) (lf 12617949348) (lf 68725718556701) (lf 3244331)) (node (lf 8117414157133615890572) (lf 69823216672799) (lf 57731139018789) (lf 3359067))) (node (node (node (lf 73735) (lf 1105999) (lf 73735) (lf 73735)) (lf 125906229436579) (lf 745551) (lf 7449976881)) (node (node (lf 1812127763) (lf 12080144436) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 121510599237829) (lf 3252619)) (node (node (lf 1261021641035644936) (lf 13893173320) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 94905178124557991190806554) (lf 139103322218653) (lf 3424567)) (node (lf 12819095707) (lf 141300197728417) (lf 1062977070777794724) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 98966247473176) (lf 110511187435657) (lf 110511187435657)) (lf 11745419427) (lf 5436448781) (lf 679987)) (node (node (lf 29138736029701) (lf 647222) (lf 29138736029701) (lf 29138736029701)) (lf 3288719405) (lf 15101272277) (lf 3178765)) (node (node (lf 50031738724379) (lf 16913129596) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 8523603999) (lf 3506497)) (node (lf 53330676293661) (lf 46734412161093) (lf 1908965) (lf 3441009))) (node (node (node (lf 647215) (lf 98966515908636) (lf 647215) (lf 647215)) (lf 10994736881380318601250) (lf 647239) (lf 2072701)) (node (node (lf 117108525703317) (lf 125356808634426) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 122060556427418) (lf 3195163)) (node (node (lf 10478164982626875818004) (lf 1032294) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9298023808193998979228) (lf 141302345474257) (lf 3342667)) (node (lf 123708011454621) (lf 125908377247941) (lf 68726792478821) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 8264866511433774596240) (lf 8412670170696942895236) (lf 7315693613)) (node (node (lf 1695889) (lf 13087506460) (lf 1695889) (lf 1695889)) (lf 129205167038635) (lf 1827023) (lf 1711436586065690716)) (node (node (lf 117108525670533) (lf 13087801408) (lf 117108525670533) (lf 117108525670533)) (lf 3691405331) (lf 68725718605909) (lf 3490077)) (node (lf 121506572230805) (lf 35738356211759) (lf 9445746397716005191840) (lf 3391829))) (node (node (node (lf 78582687194285503361908741) (lf 1105974) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29140078338053) (lf 12101532530700077006856) (lf 1957999)) (node (node (lf 10805715085) (lf 109962706092076) (lf 10805715085) (lf 10805715085)) (lf 130304812916909) (lf 6107603027) (lf 1720444884026638398)) (node (node (lf 3691241495) (lf 15033172035) (lf 3691241495) (lf 3691241495)) (lf 34638307680295) (lf 123709890978005) (lf 3522861)) (node (lf 6375612447) (lf 105015844126878) (lf 13134568224772871192612) (lf 3375457))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 15369412773) (lf 1925325) (lf 1657385143260479568)) (node (node (lf 84672462880915) (lf 116560312827956) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 120960776315028) (lf 3416479)) (node (node (lf 88520954912905) (lf 138551887888456) (lf 88520954912905) (lf 88520954912905)) (lf 103366643761306) (lf 8265136760400524181660) (lf 3391803)) (node (lf 18144022470681) (lf 9445602264933595480224) (lf 61029808136231) (lf 3424615))) (node (node (node (lf 24740957921293) (lf 13087473688) (lf 24740957921293) (lf 24740957921293)) (lf 127555161342116) (lf 14027432133) (lf 17248887001)) (node (node (lf 46732801187861) (lf 835638) (lf 46732801187861) (lf 46732801187861)) (lf 4362477585) (lf 15101272265) (lf 3293455)) (node (node (lf 120409073885339) (lf 14227914836) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472877) (lf 53332690051153) (lf 3227975)) (node (lf 87046200935750735069642768) (lf 55531042086981) (lf 7315742763) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 2617548835) (lf 98531217785703672605851654) (lf 68726792429613)) (node (node (lf 1695903) (lf 116558702215196) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 5436448841) (lf 141304224522429)) (node (node (lf 7822230220957885309074) (lf 116561118134336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 29140480991253) (lf 68725987057749) (lf 3309861)) (node (lf 121508719763613) (lf 69823350956063) (lf 6913040483) (lf 3539285))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 11074117765) (lf 11074117765)) (lf 10773132750418740527108) (lf 8560262142083443769540) (lf 7449927727)) (node (node (lf 11879587985) (lf 125355869110316) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488486564) (lf 1744981) (lf 141304224555201)) (node (node (lf 18143619768341) (lf 835651) (lf 18143619768341) (lf 18143619768341)) (lf 1396146124410372118) (lf 121510733455517) (lf 3391797)) (node (lf 4228112407) (lf 175926223028272) (lf 128108474179749) (lf 3490145))) (node (node (node (lf 40133852209157) (lf 1106022) (lf 40133852209157) (lf 40133852209157)) (lf 125905692565637) (lf 1925315) (lf 1657385142991847472)) (node (node (lf 46730922074131) (lf 138550545711156) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 6376022039) (lf 3522821)) (node (node (lf 972865490711134356) (lf 15033172047) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557187741) (lf 6510338139) (lf 3277119)) (node (lf 53328528793625) (lf 565315) (lf 13208364209916567142438) (lf 3359083))) (node (node (node (lf 95118293049477) (lf 116558433779736) (lf 95118293049477) (lf 95118293049477)) (lf 127555161325704) (lf 15906480325) (lf 8389615707)) (node (node (lf 99516071190675) (lf 12482797626) (lf 99516071190675) (lf 99516071190675)) (lf 12953460911) (lf 6376104027) (lf 3375385)) (node (node (lf 981886983952629915) (lf 15033221216) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905971869) (lf 12986944728738600452128) (lf 3457353)) (node (lf 106113677910169) (lf 97926090784102505085681668) (lf 109412288176133265261609002) (lf 3539315)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 11208532131) (lf 40136939708425) (lf 139104127639725)) (node (node (lf 1140957193) (lf 138548935098396) (lf 1140957193) (lf 1140957193)) (lf 59926672416781) (lf 53331750363153) (lf 140754468700348)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 68725987057693) (lf 3260711)) (node (lf 8117414157133615939732) (lf 69823216705583) (lf 6913024035) (lf 3473751))) (node (node (node (lf 13221798021) (lf 13422362631) (lf 13221798021) (lf 13221798021)) (lf 15369281699) (lf 8560262142083443769480) (lf 69826438291503)) (node (node (lf 1204243) (lf 12080037940) (lf 1204243) (lf 1204243)) (lf 8707709976289488437388) (lf 1531270608053633044) (lf 3187075)) (node (node (lf 10330320810210796666888) (lf 1032259) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11585104751532957909034) (lf 123709890928797) (lf 3522869)) (node (lf 10805829783) (lf 175926222913568) (lf 1062977070777794724) (lf 3375461))) (node (node (node (lf 10268778629) (lf 1106046) (lf 10268778629) (lf 10268778629)) (lf 56628540203047) (lf 5436448837) (lf 1007667)) (node (node (lf 15944596496389) (lf 548918) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 188022797254678) (lf 3211529)) (node (node (lf 1269787) (lf 835663) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 69825498701855) (lf 3408193)) (node (lf 53328528777241) (lf 1614019) (lf 7047274569) (lf 3285391))) (node (node (node (lf 647185) (lf 138548666662936) (lf 647185) (lf 647185)) (lf 58827831877675) (lf 15906480269) (lf 8523833403)) (node (node (lf 117110136283283) (lf 13893058618) (lf 117110136283283) (lf 117110136283283)) (lf 12953460881) (lf 104576584825608357357961242) (lf 3490073)) (node (node (lf 18143888187405) (lf 138553766936676) (lf 18143888187405) (lf 18143888187405)) (lf 9298023808194401697948) (lf 1585320401323032608) (lf 3195211)) (node (lf 106113677893785) (lf 125908377215173) (lf 7315742821) (lf 3219847)))) (node (node (node (node (lf 1409392645) (lf 11543830572) (lf 1409392645) (lf 1409392645)) (lf 1351717) (lf 12101532530700077023300) (lf 139104127393965)) (node (node (lf 5435957257) (lf 102266124582956) (lf 5435957257) (lf 5435957257)) (lf 103915728511147) (lf 123709085524113) (lf 69826438225983)) (node (node (lf 2080579607) (lf 1695811) (lf 2080579607) (lf 2080579607)) (lf 12617949332) (lf 68725718491165) (lf 3309867)) (node (lf 1302559) (lf 96111964126363120197550110) (lf 59930162274341) (lf 3244381))) (node (node (node (lf 188423) (lf 1695879) (lf 188423) (lf 188423)) (lf 12148121765) (lf 876623) (lf 7449944113)) (node (node (lf 82814444134824463330082835) (lf 13087703092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228259887) (lf 121510599237781) (lf 3285391)) (node (node (lf 1261025489527685128) (lf 116561655005256) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015911211163) (lf 139103053717709) (lf 3473719)) (node (lf 12819095703) (lf 141300197630113) (lf 61029942616103) (lf 3506533))) (node (node (node (lf 13490069641) (lf 10200989720) (lf 13490069641) (lf 13490069641)) (lf 95668720124038) (lf 6241755205) (lf 1666398938913718322)) (node (node (lf 46730922074117) (lf 1695798) (lf 46730922074117) (lf 46730922074117)) (lf 4362477615) (lf 123709622493337) (lf 3162383)) (node (node (lf 10404368998033204142098) (lf 1032271) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557138605) (lf 105785658228184424664121374) (lf 3522881)) (node (lf 35736342700049) (lf 55530505183301) (lf 15638241481) (lf 3457393))) (node (node (node (lf 9961593105864873607174) (lf 10469425180) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 96218878664867) (lf 778319) (lf 1711436586065690716)) (node (node (lf 99516071190661) (lf 12483084346) (lf 99516071190661) (lf 99516071190661)) (lf 3557187619) (lf 1810525) (lf 3244315)) (node (node (lf 10478164982626875768844) (lf 16912466044) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1564735) (lf 141302345474209) (lf 3391821)) (node (lf 106113677861009) (lf 125908377182341) (lf 59930565189677) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p2459833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3845adc1e302752d6645a8607166d2d5e1f08a7696ab14441f084ba96a70b8c1db4b5183c60ec234dc3670d5a1a6a5a7c9dd11692d3607084b696970da40fb869b08ee06725a4c61f0d351dee3d086bf88821afc3bd4b4780e20ada147c2d104360a3a5a2c5b512f12d0e3d886f696830fec2dc4b3f82760eb44d9c9b30de52cf61ad82870569080658d824904d616d42dc846f0056100a0f8c1f104012cee171860b16652ce63388395159e1a0259bc5d10b4216a42c7822911612cd604282f5074e0f22599c67107021a04598c9c5075d2cbe01f8041065d2cb656686829657168c32986809423195c50849b985f626e2594c9b7075d28960f18a250d012c9e07083188f2320243c84b2581862c8e27d816c964307fc17b83c8963f0d2c18e474f8dca1f5c3a74b1d8bba1bb6124826a815f02bc04940eb800603ac35a87f50dd92c6e12483ff0b712c660e283b0962f0e2c1d749f193e21d1258ac9cf1611201e40388090e591dd61ed8a768d6f1adc3ba8440962718b4588c5530d4d2c3e2c785a2961b0cb4195812504ae095435e4b0b85ce126c3284b098cd61a02583c9cf0d012c163f987fe9607027404d83b48bd317942f485a09603129426b4aff8846027c20f4afd81c20c4c32e84b695f7163c2e54af98cee0cda57bc6570d492bd62d28af3935a0c42578c1f703f22442577c7ff0f131fcc3c44209836e0822571c2f115c52bb61ca832c95d7195c3414ae9894e141c25c47778c5a191a383c77708811b36366870695cf0bf418b4ae5872a2462571c23304c92b86141834695bf03f42a184c68d8b1b143be4a9187422a4256ec5530d492b0e0da8343068e06e45614adb85d6024a56cc35d0d2d06161a0818506912b5e2f08ac695ab03cc18f4ad38a862b461b48696959f1a94566ca0b0ff1085e136821704dd28e628785768f8728e43e14acb93de12da564c24304dd2b1e2758668958b27bc18b4ac385a6024a560c04b08212afe30d85b4957b08e453347058ffa1c1255dca6b06312ae627f8692956f09c42f94ab588de11b4349472f89d2297a363c3190d8e1cba559ca8b086a10dc1fa84a2943303bc19046c78d8e2862558c66b0c1e1a02557c51d155b19c43414aa1954229ea104c58104112aae1af831c95531f844004aa785e208fc1374aa587ee16e2551c25d04c92a8621b843507e6128a54fc2fb06292a7610184e902a51b2e36587bc9537005c54cc3d707b210d254bc315152b26b42d24a93855a0abc23b807295230e8c0494a8f8f7a1f843c54a8d8f62200a365c3170d961cca545c483090a10da544c4eb14b51c2636887088e4b1f843924a8785de024a542c7db0f731ff43dc4a83846a0c72540c7b90d8e1f6c3284a7f86c60c7253ec6c70f5215da53dc437086a119c20446c98d921eaa53cc51702fd29de25284b68dfb1fdc37e47238ffa1c8a53ac363063d29ce077831e9437286c3c34a71847e0c82537c2f1047e0992536c61b0d2929ae4c887568e371fdc38d45618ac213f2534c3f70bbe090c2dc4a6786da0c72532c23f115d298e2c785a6924b249400b4a6189ce297e355866894bb177452dc6ad0cd129661fb85b294af210c4a680928f771fcc3dd48f191e220ac00b4a5586c6294e123831c94a3091c1924a4f9226080c4b64a4d86c61a5a525c6af0b1929263648789097516fe2df86a2948f22ec35688ce948b177c123826a9487170c35147178fae1c5a508ca11075d29062ee8668947f27fc1d94a3d8d4228ee50587a6947320243ec4a37872a1a9251ac13b14671ce440486ee946301fc22086e10fee1dda517c4510a9128b626e8a2b8a6e131a513c4dd144d28a62a18696944f14d42634a25938a0eda4dcc38b13720eba511c75d14431ec43d74a1f8ae228763fd8a1b8ffa1ea250cc757076d285e4e187da942b282c3ec4a1381ee0c7a508c6a313ff27fc40347c78fe61f1a3a1c6d10e85283e2ee85b4941b14440ee8570941720244034a098f8e1fcc4064a078aa615c2502c80d0e7b1fcc39e4a03901a28063f9879493ff20243aa49fd8da21cda4fdc13d13f31cbc4fbc7fd0de127d62fa868093e7197c34187e713e320243fc49ef939a1cd24f6c0f1098d27ae28e86828403080404949e98fce197a4f3c4a50a3a12d24f2c07f00aa1b7c3fa86d48647042419149e389fe19fa4f0c06d056d1ba603f86c50dd1277e28b857093bb08a418849db8436097a4ecc1f3040a024a4ebc3db096d275612685b493a7129432f49d185fa1a1c18989cf93321ffa4e6c6cd0f19272e17e8312938f078c4e349c9938a0ec24e3c3b10d0627163ab89c38ffa1fea4e0c247064126fe129821f04cd26f63db89bb90121f0a4dcc32b136f1d544dac8090e7126ce3f98758936305fc0be806902b6056435ec00300fe1ae43fb86e08d77000c35e86ba935f168c4d6c73313571f843de49a985fa0c424d3c2fb0621269617d83128ebf1b443af49a38ffa1e1a4d0c00308821aec3f88778933f0324190499d8a6a1a4a4cdc3630d29266636487308d87000c36286c2932f19c4340499582ce0d1a4c9c739065926463fe872e8e531b7c3fa8728931f08fc18e498d91e623f447c83e10965113e22780169317048426c498984ae18bc2e5498789ae19741964515892214542bb49858a0a153c2b8498387ee13124c0c2e3075d) (ReplayFast.packedGroup 6 0x1af245fc2df0bf228c23ebc2530fae0cba452c2f10781221e0b2834290cf0bec40d83131087264439d483f85fe0c0435d483588e611bc265444d889a0d0a2b0c1690a4e1582418c34d05da0bd4548809302c60d1227dc4fb068d206e17d832c902f0bec195444d82d61132404c0130fdd1ff601880728e1b2f2435d870d0ef2183411847f7921a0a1c005890d05060a1c00987e08feb2acc54c47f381122b0a3f8c4851581005e42380168fdb214c3f647eb902e1faa3f4c8270fd11f8641787e08fbf208c3ef47ef908624923eac84f0fa91f4e40d87d28fa3212c3e847cf90ae1f3a3d8c81f0f611e9641c87a488a720fc229475380761d4a1ecc04b07b10f3641983cc8c73012431c4411890a10423b3c83f0ecd103e23e83d1081d114e41a8452802b0054229400b8016114a009c01308a5005e49480168fdb24d400b47eb90ce005a3f4c8d9002d1f8648380168fbf22fc00b47d59262005a3e9c887002d1f4649680168f9f24e400b47b1914a005a3d2c91d002d1d9e49080168ea720c400b444d889a005a1ecc3d9002d0f361e6801687af0f5c00b47518ea61d42388c7530e211c0e3a987028db71d4c36d407f8f4a01fa001c7a500051c563f887148ec31fc43b347078fee1c1a35cc7f70d711b3e3fa86ce8df71fd437d40bf8ec202fa013c761004d1c9e3b087268eff1fcc3bf476d8fe61db2375c7fd0dd51b7e3fe86de88cb1ff423247478ffa1d1a3ccc7b10f311dc63d887708dc71f8437147c98fc21f7a3dac7e10f911dbe3f0876e8dcf202437344f7901213da32fc7ed0cbd1e763f7865e8eff1fac32f46eb8fd2197a2f7c7d30bdd1b9e3e785ee8dc71f542f746df8fa217ba2ccc7b50b3113de3ce84f688cb1dfc23240bf8dd602fa03fc6e700fd1b3e36f807e8d831b8c03f40278d9e009a001c6c100052a861ee8b9895332a645504b93807e2e4a100c00b04012cd60418b34978b0bd45ee459787aa165a561c08f158529ee54c8a7a93cb00f44f24b4b8a8a2d2a560c3d915812cf630b8b3c841302c41044aed86062bb2522c06114890966020825884b7010412d459987aa16621f8c3cf07e1157e23f855e87df0f3c1f74055807a0152029c03d00a5103e021840e893b11ec24e49db89062f9a201c3d70805018e02280628943120c25044a38906128a095c047025504a602381288c730b444ed425f8092097a200c3d7080110161eb8404880f0f5c2034489891218e22b1c4870ac510461ec8410964b01145e24187830e2c92602c4870906301257dc62d15f5303e252812109ad1b96372807e97a714745e9474f8e9e0e7a606c2531817048419746b98d72000a604c0a50e51301e3ff83370d0209c42fa82ae980b16144a84c03955a055c4028c0186721d363b0874c97ff0ce4396874590121d1256dc2f315b51ad600182310d6a1fd438649e9901227a25fec28306811c8619f82ac8d8b09ec220c4410d8a1c825c2cb8506252fee3418bf9939e0c62582c8f716092fde2ae855914612fce5f9807e97eb15b420a84d497e71b7c3fa870a97e3021404183a697df18b447f4bd381ce2f4a5f6c4870906162a5f5c36507812fa6129832a8faf045c0a7474f8e9e01fa372c7d70dc92f9e23484a297cb154c5e54be389f60d0a5f0c8fb0aa6240a5efc06d03252f760418205166a0d341e54bdb848209ba204c3d708111cde3b0873706212f663358682856b01bc12082b48b6f090c2db4bd7894a12d2398c66b0e612f562368469085d2a1e17b8a86951b182c344478d8f1a2a3434446ed894a136202cc0590dd92f4e3988312960b20ac04947318e622c143414bd1849216d25e7c23305060ab25e6c4ab0a9e13525e5c66b0d492f263fa86b500051d963f887648db31fc436c443989d61784030843894fb175c206841f09aa1e443b447958242075c26b86c98ae21b243ca47fb94fa1fea5e3c2f107852f160548029028e018a5e1c9bb0ff12f0607384a5177f0c4c5dec9ef09691ebe3d787b10eba0ec25ddc75f07612ee61f08978976f19c45dac5170d051df63be8440976704fc4d983b6976317d434c4bab8dee050209cc1390def2eac37b4baf85f62eb6070831297571ec439a831297530bec1974b89971226da5d3c3b10702240a5d2c36106492e8e24d809d0ca12e863de85a2973f12941f084b7151e16825cec35506392e6e27585e100c210d25ccc5d707c6165c2e685c904aa18a44d045978b2a165c4d049b78a1e12d21d6c38106060eb44db8b7c972f139c3344b958caa12d25c9c11d02321af25c8c50f12e52e3e1db81d51131274e1f089d2971b0dac18e4b8b896a2e263c687b110061a0a5c3c315170b197425a4b838d0e2bbc25a4b7b8bba2dea5c0c68116ff285c3284b7d82420cb25bdc60312f12de62ee85b896ef0bd417680928e530ba4394807e96eb1ef42d04aa983ae15da3decaa90f791be630186808de71fcc37946d18da21be2370c6e100fd1ce64fc81408da71ce4369875507612dce2068b718b1e17225b7c37f07912db6084831e93271b4c0908992968f187c5a3498f86da263a5b5c75913012da6511857696cf1aac4b94b65892a15da3bcc779088127de0ea83b08f0f27dc3c349d38b1e16823f3c58f094a12dc4e987e70f092d8e20f84b30ace13523f3c8090fcd2d862b4813a96bf0f842ec85a896bb)) (q (ReplayFast.packedGroup 6 0x357c22d48f18f1626ac3b7878513761e442c7840d0b4213542e48aff0bca18dc5fb445b8d56129455c85d111fa23dc41488ef11ea1a4c48188ff09fe14e4294858f0bc2358c47888f30f0a1e2c2f183e1081a1e444dd876f1356168426a85c9083e2bfc2ac855d0c6e116c5184ab9895e1aac2528ab9197135960ea84b50f0e04ea6b1c4a5095e26326b0c5e111e532e652f84e909ce234c47f886111e62634090840d19721e126afc6ab1aaa17742da824704860dcc29e86929abb35043244d478d2a1a5c30b8d469ab7135c61c813a9a8f23dc2968d469ab3075c09d4d578f321f2a6aac6970d2a14a46a54d538a6a1aac34b4d5198ba34226a7c5e10cd21a3c18f4d4d9a820eda6a5c8f70c2618644784d49937617326a3c53f11e1285e12388fc8d0b1a1450b864c9a8b0e240e883b093df27bc1894d43876619446a0c7c90eb534fe171860b0766271434041bb81ba1b1c1db801b037534f606e8d2b02821bc44c889a3062a00945a64d3b845a0c52695c01b003a34aa67ccb7d19f2303a69cc0e71a6934de2e880db0bc217744a3897b1a6225da69ac38b10cd34ce17d838b065934c61f0858f081a2e7c53b87850f1626ec3b785c90c76107a697cc370b4134b611f835306392bf64c889a315f934ae56583149a5315340e285869a4f048409d4d258bba25da691c53701fa131a690c5cf1a3f1ed439f4d1d806a101268dc6570d45346625584ad1341156e26c84db095a1aec2ad4d17851608722adc7790ab61b02091ca310ef2155435d812316010c1e18283070d711b263648c0e9a2b0d844404d138d42344650a86469a1f2c2450b86489a1b1bcc3d54d0b935620043404d098aa61a82683c681142e191a682c681139e0c42681c361063d340625b8cff8f0e04f205ec339017a33f619b83390bce33ee0af87030ef92e5e2ed8b9699f31e643a04cf7942a193a51eca3d0ad933d6252850f0cfe1fe43ff88030f221e2451084b519d603844684cf390fa0d9444d4cf190f62b543d849e1912a04144f04cef90fe04143f44ced911204143d24a498a1e292433f4a398936078451c4ceb8a1e12942a989b709ae04bc2b84ce9872a0c0c6198ce7940a2df2672c76d0ffd271e28789c699c7281461844f782ba13da524ca490ffd33863ff87890965332e4a78cca93c3225407987d487070bd44f041a1870606841d84cdf8612164c3754cdd861612a437541a183420ce21c9c303023a0e4a66dc6590b9933663bc85930d7531de3838cad18ee28c266bc601113d33562ae8a3099a709345554cd18bca28c2667c3950d45333625384b2999721144938a30999322441b588ac8ef7073c08e813e8a431dec2904cc786c20d7c43d41a983520ce2662c89101e6041400b4cc38a32182433f4cc187a60f3c2594cbf965e209265ec47b0902191a65dc953125621245184cb98f22136265bc1df0d8132d62f5827a87270e4c1964cb38c0a17dc2cf877d0d8612a406784b69963257400a800b00261fb2657c54d0d4920264a68808995b0e741cd86e0995720fc3bc4ca983b615da653c1dd0761323e64184b51922323a652c0f3020a1faa651cc7b0606235a650c5010ae1327e01f803d027d32761b1836f1105326e22c8457097532661b6836f10f5325e5108574992b11ec23f857499271244286856c992312d422f84b6991f1afc3d08522991b0dfc6114c8b87a60f3c25b4c89839a0e0c1d84c878c361a62642c1cd036204ea641c4a709de12d2640c0e1139513de25385010aa213da63fc1a5034e1a920f4cbf303d131f6240847f0d4131ee1e983d513d1318633b855718c131e633b839718ef18c43514c75901e1ed42e44c738efe2032638c24b06492d6e090855316b51c5e33b838106060ec43aa89b50e8a282c576832b15f20ce463686a50d46046408e82c9042613d40af825b0e2e1c02637c0e1189931b61c28c308fc71f8c3274c6b8f921cca634c62d0d41319e2ba86410d4d31962fb85910b45318e2538501096931861cc86a498bf18b46188c5d942a192262dc6130d31316653583109013002c4044c57870a27da62ac49b0ae9314e1b7869698a331444b74c13921a304a626c9cb070a3132628c4a518692a660058a98989f00fc01e813c989b29ac1d84c4b871a0e3c3604c498f721daa623c7c10b49311630c86131829310e33b838515b930564628c149883078c0ea8890987f237c00a800b00261fa261ec9a318692d6e2528b5b1877135c61cc7910ddd30de54286488fc728843f14c3581b6144425a4c338cee2b72618c677184530be3508c2d94061352615c3e10b4930a6280850d0ef9309e33b8385075e27fc6114c258c621b02611c62d0d4530863608761081d2d8609084a50e5a1cd43c88b43139a2d8260fc58f0b992d866078b61096923c600588f0983b15442ab8a3098370d9c34b4ac180162b0260cc4a90969305e3568918982b0054009800b0fbd304e00a801300161f82608c60716bd2f9e11c831c8deb1dbc37a4bdd892228c25ccc5eb1587000c38f827a9583004c00a87b091e3005400988f09533005400987d29013005440449398d5a1aac488493584e61af2498c13d14662bb2496c8ed120222e4494c6ad149924962dc85b5124311bc20141bb93660502062c1bb018a04aa48ec35900da0ab2483c96d044a2366493894f108a) (ReplayFast.packedGroup 6 0x385e2878dc311f138561f183dd0b2d384e3168dd29c23270c3c94e0f8aaa153c5184e0d8f6a1e2a6b1c50f1ac5382e06c81d50e731ce418c4e09819213fc2634e0786320c4406e883e9c0b1b8436086b9107e03341894b7f96fe1a22091c3e10baa163c20689d30b4a2f3457f85c90b9a18342fe822d044a0b240914bbd81c22ef440287ff13fa1e245c24bbd81c22bac3418bad0caa2ef26b3c5d10652359c4804e03961217d43018a5911f9380625585590c5a10346174dff9a0622026fec38d071e28c26fcc5f91bf137ee16f88bf146237e633686809bef240c5f0866b18d137d6318862b14612e26252850f171137ce25280e1136d287e50f86829be30ec44d9813e9bdf00a4019826a9bdb00ac01b826a9bd7177412182669bd312542eb877693bf075c4ef4de7865224043058603113e334c47e4de59612378e3fc8de19416308a6efc2530b9d37763168d069ae335c43d44ddb8bba0bc4121826f070616f401580629bb3180c2ec8b809bab177447f88fd1846180c6ea4dd793862c226eacacd1611359e47f8dd11acd374e6118a090b9d37463018b731b9f2f0c5844dcd8bae10342124dcb894a23ec287890317c219ac34187f90ffe200c3c887891b9328846e3cbf50965287633f8a1d0ad937161948dc11201370e27f8517098e03f44404b718ba618b45b84afb8ba62bea6e0c6031acd36fe081824d06412dce3168b729b7b1ef43444dbb8212131a6dcc9a7117136de584838b139136d66ab84da9b67100c30c846d0d3136c62dc85b50c32100a51aca35103535de6bb8b509b5f1d0c3d94bbb9776204a6d6cc230ca617226d5c6410b8219cc3514d818e821cf43cc880d1b01288e51185749437144461a86dd943615c2035c6cf0dba01aa6d4c15302aa03040954da7892a15d26d2c7a70f66282c3af86a70c7e0ed26d1c2e30769368617383b69a830ed46a0864c99ef0e3431882df19ee1a9a6cfc50d07ba324c6ceca1b096536563398d949b37129426a4d7b883e1724478c9bb0ed1116e1c682df07690ca622d88f111da0ca46bd47e389361f8a6ccc11702a51f8e0f282e70fc615d26cbc62d18461a9c3398c1c9b2b19d45184d9381f60c7a6c8c6590b91363e08084c9005605426c6c52d098d2f7633a86a08b83126c5ee4329920620ac20886610cc6234c47f8be1071623ec58988130e8620443cc8d8910c2203c3e487b50c5a261c194832b0b82135432c84a50b9223e42eb85d311e623f46c5c3f717351706129840d0b8223cc030843704da122c16c864e865318b432b865b0cba0bec1948c2f1172172c20685d311e623f40308247086e2acc059826e9b1304846c3cb7d0cba135a6c2c8fb12062f8446981210716360e5a887550f22282c6c0c4d70caa2b726bfc0d91afb1bdc09d4d5f85f6357a6bdc8f111da116c47d890311a623fc5f0838b162620443cc8d7b1afa23ca6bdc8ff08b623ec24a85d71af535f62f08ad70cd221842708c0f11f135ee22d88fb11fe240c47888ed11a60e2c589880f0f9220445108be11af60b8c44f87770bea1a54349837109fe22040ee85729af7116c47d8d7b11e6125447888ed11fe175c6be864f0fca1d7c4818b1711a535f647f862d120535ee47888ed08b623ec56b886103c6234c48188ff07160ed46bcc9ff162535de53583129aeb181c3244d738a5a1a5a6b8c9a309691f0e3e185c89adf18b451e48f191e2174422d88fb12062f8447f85dd0bc223f4479858f0c5a10346b6c5c90f961f1c3cc880d09aa045632a8d08821f043c00381149ac307ec17b83ca9a8f18f42d148f191fe234c47888b905f6116c47d8d471512218452d84e111f2357e0708b611759352e1978a330279351e47986ad11a623c445c845b11f6296c5f0840d1a8e0da44408d4b01ce036447c84e510c1352e6a5886109ca23e42888d549a970bec0908d5f0625351e34b869509fe351c6b088f901ce129444084d50a621e4c6a589a31ac53586272854310c203644404d4789fe0bec6aa88f909ca14b46a388611a96227c09088fd04520c546afc92d09b5355625284b50d221352478c6ad11a6116c1b18a5b0d2e13fc18f88ff17c2032425f88f9094a12d43c28791181e1354430840d09d623ca348c9a30f25116e22d8d5511fa23c452d84e711e61a442ea88fe91e317442f0869191fe240c6aa88fd0d2223e435584a508b620a447788f511e6357c1f085f50d2a1a4c1b384ff113e263430888f09aab1774355869111f22e5c47988ff081a116c6aa83631172129452d88d309d20bec4308121175a1364496c7990e691a46355845b09ba234c33e83a90a6a24b417d8c1b14b61a4c2628a270bea0f6c2d580c9062623f439989ab166d116e355869108b623e426e866888b7116c47f4cb9939a1d0222dc6ab08b617d44768d6109ce23cc6af88fd0c36227c17185d71206234c3168cb89abf17546af4d618d22297a6aec0e110cd32e66ae8b168d23116c2fa86ab0ba232e447c86911aaa23f447f8d611abf163c2528d5f07c213fc6b5c5a11ad32a3c259469191fe116c3488cb911f21aac2e885f50bc223cc6af8d678bba23f26afc40d094a163c1f08b9f0b421edc3df87910ee2136426a841f0846153424581310b0613a44304cb988b6137429a84c5144e16ac237803515731784202445b8d56116c4ce88f888b7))) (q (q (ReplayFast.packedGroup 6 0x240433584dd1c7623fc2e88dc504c138e635881fd079537fe2838dfa9be3180c5844dc18a1e2ef267fc89f0c1e23f23dec7bd16112e366e082d90462234c0908b8d11da27ec45c8d6319fe358c252832912022f5c4db851d11f6220435881fd1c71358e11880c901b637fa4fdc12105f603844fd8bac971b370411888d302420b8c44f8d631aba22e411f8b8d110207546f84dc191f237046ddc90311f223ec26e8d671c7636ec4764d678bc2359c4794dbb91a608c447c88fb0652240433584dd11de23d41c585e5117236ec711ca0b1c4536ee118832912021d543fc83b10d06075427f8dbb1101380e3fc8b088bcb0bec335812116fa219c39d873d01b2270c4068b090d062f2c35184ef08c617942904dc19c8223b419489011b8213842f08669120623fc6fb8acd1c05370616c856511e6370446982310242198c4818be111fe361c206837f09b60f243cd81c51c871b4409f4dc18462234c0908565065224044818be111fe103426d87931402270c4068dc09c8315946c2cd85046138fe5e58e3d93fe2d4271bc2e7117f182445f4c3b91a638dc32e8231023a30ec71e88fa9877073c2aa8c3b027d38f64698e3705f622e432e8231023a38f409f86ef0f22135c2ae89029c7b08c40e281cd038e23b444086b11c730d841e54e3791a608c408e8e370dde38e409e813f0192073c0e381a711f6220467c8a2d945a23e271dc6b10cd138e64698231023a069409f4e3791a608c44da8b7d073a240a71aca3316f938ce3d1855e9c6314dc51581fd098a16340838467080938be1898e090d0538b61ed804d086937de19489010d6237da715c121081a386c26c865d0cb20cbc713cd1f0b99386e3cd87970e861ed4197865b0b991a463488bd69b0f0ca4480866b11a608c409088fb17c22b7440988110e861e646c34e178da2204a708c65d09b137563528a3b0ae1372e090840d0dd935be40587b90b4134be3018d2e98bb033c06f86b893ab141c51847d7821228aa130cc230c5a3172118c861046223cc194890115ae098447d89d50fae240c47f866b1ade379c33f87f90c5a371e5058d089adf0ca435947d792061f5c4ea8329120219ac33f87f914160ca4480866b04c223ec47f8cd18c5a34223ebc9d506522404481866b0d06218411888f309d6240c3fc880514161d7c6b787d711d9275613088fb046223cc43084eb0652385c4804261846223cc4308ad709d6234c1948901105223bc47a86b1120623b4335838b04c222e43eb82fb0eaa1d5c4da8a0b1322270c18883130d0633443404261846223cc4308ad71206234c35888ed07160ca4480866b0bc227546f288fe84632184118826098931684624841e9b8719bc5e68e110d052dd6344865916e9048e3c889bb0ede26ac091498d8a2637ea130c8d306522404481866b04c226346e38b090ff2370c5058e2711d9371e4c68329120237144eac5f50c16180c44f89d511f9370e3fc880113761f24716498d92060984194890111721f5c476898d0f0a1e2450587ff1b832c246b7c903065224043358bef0d4235bc6e086689adf1ac45f04cd188c6008c335881710362f2c351820f017213bc2f289a08faf22e44698329120219ac41488ef11ea0e2c1d783b11baa071405082d905f619ac6b786831612118c6e1872d06220c4c10f80c904ce1f5c39e880d17961a8c63f84ef058233426e1c4630cd626d4505881717961a8c63f82c909de33426b7c2fb0ff220144da89fd102e26fc188498d9206098419489010cd6263447c8dc70cd21ac447d8dc311fe2f8424a8d6e9b8f359c481498d91a60bec4818261065224043358bd3110207dc4c684ff0a1e23ec358858d0cd2161c24585d10bba2fbc2a688fd0c06344a4c6c261094a12bc2098329120226342ee86690d62372a130c3291c362402118c8610eaa1d5c3ad875d0f2226ec50589a30f92288411888b91c5623b41948901120638b427484e504c223ec47c850f094a371a716c8ff081a38b45208b7111f938b635888fb092a175c6f387769c57234c1948901120619ac713c38b1c472fbc351426189d22f82118c8d305f61d5c3aa89b510c208c440b832f022e09847118e2511d9388e3ae8a210eae270c19489010d62240c47d866b092a388c71388f91c522ed44404e2983ee03f40a74e278eae270c28786829c4723ec194890109ca2f8447c850f0ad9098619489011ac623b470d899111a60bec18980c90622087c3dc866902a2177413088fd1c46277444f4d639c4a234a118c8d305f61d5c4e187b9134626442098329120208c418980c91c4e23f46b186690ba223fc2c786030b421a244e983db09fe133447c4d638652240427484e511f6358c47c4e27865224042ee86691c3713a42728e1a9c470ca448082f11bd6099c47e85d111fe163c30185a113a60f6c47c84e5099108c646982fb0eae0ca448088ef11ea388c47686b1120623ec33589c313220c441898b091bf21a0c011820f0a0608c2711c8d305f61d5c4c883110626008c1078e231c4b0e2c48147118cde1a0a118c6030c16182411887110ef9388e3aa89b511a60ca4480882911de23d419680b90d86387c4814e218d061a0423185030ef1387e3ab89c30eaa282c3358bcb0d462c2434184ef0bca118c3be4e1d8f8a268c2594e1b9b9623e270cc3af076e35141c381e51461) (ReplayFast.packedGroup 6 0x19ac3e54bc3978619fa3e5c7cb0cfd379e1b583249b9f145c0eb8a1e8f2b14443ca4db9894a143c25947cb8c5a1fe44dd8db8822b154c3168db90f961f1c3cc880d022a135a6e2c303072a0cca6ddc6030c5a373c6dcc58f0ba6172a6c3c2e310b536162f088289b07017c13743ab8b82190437342bb83ca0eac19b821105761af2055c267015609aa6b6c0e701b221ba6b3c55303ba358e3358cff8a2e287a5dac66b176933662a98d829533223454c4cd78cb20f846b48b5e995f36742b64c3b8f8e20343e5879909aa19543504c0b881a154c6b686530cb230ba057c1b5015d2fbe32a8caf09f92f8616982d504392ece11e831c971b2e5433f466d8cda17f43404b0f896e19642d0459f8b3e32cc25384b6960f0dfc40d45058a0a15442b84ac9892a15b2553c59119b11c465d08ab08a17142c38841b782aa06dc0a84a958a6a285e26384c501920f6c54a8318931b1c5436048bf85820af42e5482b87c212da414c06104dd0346112822d107e1ae406883128ff707ec0f6809288eb065c0c9847500e915ae04f809b0ae90ca63fd8688846308fc5554133905619842b5804d06522404099823111da182c301889f11fa0bc4564423182660ca448089030cd615ac11888d3105223bc47a838b117e1d543fc8b1716a22c0c1d886831b7607342318dfe917f240c469838b026615ac02689b5131a0b6458b87571322285c129826b043e36e419488bf1201285e469823102420cc24c6c8d30ad60134194890104de09b41298817117222fe123823f19fd04ce469890306522404335856b009a08c434087f9136a22fc16c826d04a62634476838b1b6e04cc198498d8652240441589030cd61a043fc86b111f60ca448089030cd608c44698be10242390a45fc329120220ac481866b0d0220143af87f91416234c58b8df711d920ae4818329120219ac469882b11da0e2c711890311a620ac476838b0ad6013411887550f0a1fe458b8b5107622c1c16c88fb1b7604cc09a866904de139c53b8d5d11e622e41f08a169057240c2b5804d0652240441588b9117e26343fc8b07154e09bc44f8247156223f2583c329120219ac6e28680931b23fc1948901120619ac2b589bb131a17442ee8dc50bc22fbc47e88f316e21064683498d8f2226d4481882b117222fc47f88d30ad60134118812d0cd209b410b825304be021404682d502420f241e1832f06c2197410384d909ce103447948bf91fe0ca4480866b05b2379c3168b091a1e1fe42e885d7141619a447986a109ce2f82415c8d3120615ac02682310652240417d882b05e2227c3058b0716121fe440289b513fa0c4c1888131043e0cbc129826a9057234c17d856b009a08c44c6889f10560f2c1e4836506fe220406c83130e5a1ccc4da89ab102e094c45f498d8ad60134583826d04a62632583c8d305f60ca448089030cd617746e288fd160e27724c6c8d305f615ac026823104de087c4d3872d136a302a415c8d305f615ac02682311056220406c83130e5a1ccc4da89ab181a22fe1368deb04ca17446e288fd043e2c3c47f482b920615ac02688f7105607ec0f6836501260f0c16a8d6704d919be107831087130e2433785031319180633686010d0119be34186890cde22fa516c1e3076d15ae4698231024230ec2b588ed171a2ecc0ea888119ae04f40648a2d11a60ca4480856b11da2e34118882911de23d406780df12060e2c1d78e1f0eaa1b0c4da830516f9335e2b588ed171a234c37987591c4a0eba61dc56b1b0a23b22b5c9030ad637146b188fb065224043358c3b0462234c41488ef11ea2f840908d87073a0e6c72186ef0f4e1fe409f89df0d06078444085030a260d9466b8a309c8726d43c88a0b09ae136c684865d065e171c47f4d638462234c71d84dd09ce23e4479812113f622e46b1813d11fe1bbc720c7911b9515ae2b588fb0d620ca4480866b0d022014368823111a604846b3866909ba04f472288f88ad70ca4480866b0d022014368823111a61dec1948901187619ac340880513fa1fe44da88d3046220a447788f50ad639040f081d711020d841b288b9113e0bec189831101ba04bc110881b07363812720c565100628845f085708ad70ca4480866b0d0220043e488050da22e3411888d3105223bc47a85030a2615ac090813e987708c44698329120223dc415882911de23d461d82f105de0bdc44f80930c16067c481866b1c821ac447d8be10242390c3ec87e50fb61e4450586d11386135c684813f0cfe12ac31581e10a2631da721c8d3046220ac72086b1024223ec1948901187623dc481866b05ee0bbc049819f05e2227c3058b8d105223bc47a8df71026202c4e1867f0a06144c721856b83c215ac6fa864c9bef37dc47f4e4581c2392a720ce450652240461d890311a60bc444f860b171a08c41e2837f1c9223ec72088f902422c2411888d30ff220144da86d1103604f4725cd63117139262b28d869c8b0ca44808c3b105623dc481866b05ee0bbc04981c503e607b447d88810a2e2f8450f4c3b920608c47228c3b11a6048447d8329120220a447788f50cd6154c6c3837f07360f040e2813f0dde1bcc3c88a0b0f56135c6848575095618ac2e04e478ba60982722cb8d04620ca448086b11c720f0c1e5888106fe07144818e4111f2036c28e81410de2268c5eb4e418652)) (q (ReplayFast.packedGroup 6 0x1845c78a5f042e10dc064897f05b2122c2e98603062631ac32841f1861a04e400884dd1d2a07c4086428584c60f2213fc08300b604ac0a941f189ba3a54064897d12f225242ea840d0b1e23ac17d820d10ae25844af8855126e0c4c3968733137626ac60f85c904a6189c0e3829f043e08a410e88b504fe0a0c142890307fa13141ed84050bd211542338d1913d207c42c686710d5625fa1fec5270a66005214fc961142e168c54a85270a6617d44bf80150be6183c14288b4838f0f9411685a480a70714096804d0136054c095819f0d821b6402983e50036169209cc4dd113225f44af8855126e23ac3e780b707fa25e459988d105f604e44a48e950baa03240788879024238ac6be831304ae09540e981c70e6a1b045a186bb009e04f209cc8eb05f625f42c784dd10ae10442f08e7312322e3c06480c301e20c4c43c872d0e6604840ea89b51356219c09c832f06fe0e040268253026610d41a1834907b6174c75c85a5116a087c14f8268971f289c4bf897d0b1e137455bc603156d2cce4be89790b1e1f3c26e88571c8603dc1908535047e25fc45a8607156f174c74b43fd8f9e13742ee8e3b123225f44b088eb14be19a44bf8169116a0ddc76f82e310f203c426484c707ee0ff427f85270afe25243448013029e175c4028801018a1c9c3e486490c4e2adc2da83210be20df41a38b3312052ade10f85b1156e0a621bbc5dd09ba3b7c0b488b51c7624641718b1b11d636fc11b82470f9e234417d83770eae2e3c07a8a2a9b7f04b42ee8b1b12fa23ac55289490bae108671582531d8105a62ee897d11d6090c2da85f502d22344696831d0642240c1b582a7019219c444c8deb04a610845528dbf129221e42b0c5d71c5510864b584a50a3a2e0a1bbc99113862eb418986891c1225aa0b4c16904a60dda0b4c5dd048616d421089190c2a16e423785f510ae25844758edd1bd602ac6f68b3305d60a841538d49026605a4049437791d6177412185b50842246430a85b908de17d433e885712c218e41bb82d9059a0bcc1538b330126097c099801502d305a41a3437791d6177412185b50c2a16e4237830d04de01340158d4906ee0fdc6c2896b13f621e21bbc02b0c7225f442b896111d6252420185d71c56137443c805b1a462a4c1bb85270ac2131c04980f104ba1f3a6a4c961002a004c3e744218bba090c2dc85b508de3b7c4be88eb05e2334c6f5826f11a2094c015842112e638ec73984dd080510862ee826f009a0f6c6a48949092a175c2104d4987ee36144b58d5f10f110862068e8b0842194c6a44edf8bea182c2da824311693b7616c82e31bd622d276dc92111813b664908942875719141d54cb999722df276bcd5f11d53b5656a8a831cc21f3a693c91909ba132426280c90206042427f88791132075434488050da2349c4754ed388ce1282768c58f0baa168a767c3a1068e08641464e238aa633e20b5c16b0022001c228844d1c460d1a766c343068e0e841464d918bae10343c889bb1b2213626c1c2f71b0520ae070882a9a23344435340598bbe0162765c60705ba1922764c6130d29275e32c89d70b713b1e60d88aa8b3f08942cf4ec593fa1eca761c6071d722a143bb4ec18156018c1354ebf9442369a75ec5531b4d3aee2988c449d7308a43038dfe978f0d9c5e34eb787860f1417787fa9243175c3168c0a89831774520824713823ad42dc85b50982248275ac0350b713ace06d8b549d63087c70f4eaf959a30c2756c3571505307e2ea8c1e985717542c78c2a9d57125c2ba4ea98b1e17541f08dcb1d3e1692753c55315ba3a9632a84d49d4719ac35045ef8c5209dc2f74ea1894a147406d8b829cdf111c7374e9f8f321efa6a1c1e3092a350a713ce2706651b2e30382290d9637fa74ec0db1a6136d620681211b6a172274dc229062d3a663388d0a8f871f0c3234e978992131c1ed84ff1b7a168274ac4c9098e11b42024329892a0ca2677ca8319dd3a4e07983208653075c28b83289d23099c05582f89d1f355c26c4e8d8d02195426c4e8b8bae2e0434082d90ffe09bc3b6804d1b993a263018d0b1c3d35266a487689d0f19c45c14995851a2652742c6031aa13a0e3058b0897d70bc45f54d518ba618b46a84637871a18dc3514e8188d6128a6b8c1dd0a2235c273fc5f51611391e33586031c8d18ee28785530cd61ffc3d5880d0cfe15b431d8d0880d70b140354e7d894a2e2a73dc62d1cf539ce2f08e729cf7174c7364e7986c239de56a8e611506005a730c1051cc11e5625287949ceb39bc3114e7389ce38ea738c395186539be22885469cdb180c6874e6b86aa0c7a734c0db0a3a1e3425a4b8b81b614745c54a3f86ae04cc6218385147d399e3e880f3112539961ab83429cc721fc1b78e5e9cc309141924e5f90fe2b5418e831f046a33ba72ec677188631ce1818c729cb713fc34b4e59809a09ba72bc46f0811395648782e31155394e48a8e5185c622c2727c91305c622ba3dec6030f7a387a726c34f0ff60f02725c657062d39264e1867e9c8b243c35689689c87131c26280f707ad389649c89709c470b4c1464dcf8cd6154c6e74a1b894a154c0eb8a1a9c3f180c6ffc58f0ba6168a6b8cd710ae137de10b825e943b19ac2a98df71a12190431e8a1c9bef202c40889c3144219fc322856c9b730f6c6dc47cb8c06) (ReplayFast.packedGroup 6 0x824209862710f204844be89790baa240c181825d07fa032408480f511a21f3c09b8e2b041a246412982571d8219842108ae3038f22d411481c68843098c592806317e20f221fec05303e20824209862710f225f44bc85d511d63a54332842084bb014c0f882090826189c43c88eb043e09743e780f51d2a198c26e89730ca217fc76a823f06c222d448c81e307f917fe47583030bfd194642b896106fe0e0448c8eb706ca0d84128425d843e23ac181805303e20824209862710f2083411a8233116a17fc1bf825c8c4f139407e8e948bff2344188884316f9097646881f112f223ac181897d0412104c029885712c20e041c88919038e3a543318eb706d23ae43038e9912fd071e46885d5081a163c4af8855126e032407e831710f21cb439a873302421e445a189ab027a3b440e380510bfe18442ad420983e225e4029897d11d60824064810901ea23443e782fb04ba087c1198315116a17a639989ab1d7109764758053041203f443c812103e225e408488d101ea1f3c4a480c90bc213844be858f0bd214dc71d8919026e04cc12e88b50452174c50b425d85060d641a3821d0682058c12e83a48bd323ac029820901fa21e409081f112f2042446882fb01ea1f3c4a480c910ae10444b985e91232078c51a813b07021bbc3788133136a2644197831504a608a410e8283116917a617d85e109c225846c187f5009a352c09e82530de2099c4c882f1169d08264a481f112f2014c27084c70a8625fc4be858f156d07c610481f1129213842bfc3f7099107c610480530bd2087c123862712fe177476f897d081a07c443c84e50992131c51583db0afd07c646885dd1dbe23ac17d897d081a0484188872d133207c2313c5430996131c2d886630d2517a610480530bd225fc2a184c709ca36fc43c45e98bba16e41ed85b50bea25f42068dbf10f213942638a2b0aff13fc2bf89728413014c07e80f510f21f3c11b8dbe826f0e04433410d80c2055421b820902a1014e475813711a20bec44c810d12e6014c43c852781b20e2637b85a680a7014c44c810d12e6215c208897d12c2139426484c707b613fc22689491d2a10342ee84550ed61db44e187ab071225fc76f8688889b178403081550fea02c421b43898bba296c1fb8919129207745b2405391d62264086813711a20324293897312fa257c42a83190e5a1cd439989bb16861dc451089ab0b4e21e427280f107122464226897f14b617442f085dd129225e420684950b1e285c212898909fe014c2bb444d93321ffc39989ab12fa145c70f868912f22dec76f438991d622640868973019204dc468852706321cd45a185a710f213944cc87ff0eb2257c42a893703ba1b1c1d882e305ce0dfc1c088b5026611341c4897e8aff115467286888adf185c34a4527843e0324475813711a20bec44c810d12e6215c208897d12be215449b83130e5a1cd439989bb16861b343b88a211356149c4bc858f045222d42bf85a710f2139407884c509fe2e6c4a485d3092a10344c48dcd083e172402983df0c5205fc2b780971c1d169e0908d588aff22640868973019223ac09b88d105f60c4c293897913321d6439989ab07b6130c4be858f11d6174c2d085f50c0625fc3498699182e0d6c0ee8ba68a4f1cd43b8897d0bba16e455283db1292103422ac4950bae107a226c85706b60d0414182870f9e11346a480f10a7e131a14bc32f1c361cfc26c87b519b504e63698816826f04dc44c810d12e623ac09c897f06da0d8c1ab88b51232240c0ee83fd05c60eb443c81030642091c14b43fd91d6139443c837785c60eb214bc4c71a9e3a5209cc137113204344b988eb027222d414b832106ee23ac44c810d12e604dc09c88b5052e0c8410f8517053e25f447583fd07b6132427084e5129221e42068ed10f6e342c3c8865513150ff62c78dbd0b4d0dde307829f848e25e214bc0c901ee040c3e78879041a04840eb851712be215449b813b0dde1bc437989b50e0a270c3ac817f00ce0a5c48c834b12060c0c4d8839106590a5e51682970d1104e6475835f06a6246448181dd070208fc19080c9020621e409089f7136604ea09bca8314261f3a086c899027204344688137047a0c84081887909ba17741bb8a5f12fd04de26e8979026e25fc35585350d26297c262846f157104de47582350642040c43c8121019225f44b0895f10aa24dc09b8949081a083426e860304760f6c1ef83e5098a13fc1fe85e31a3213643c9879713861ed43438c1f0ce2094c68b81328477180c2ea840d0b1e16843db87bb03e31e443ff8e8c826f21e42c785e11ce624642e986031a4e07541ed85a10f821d7c36883b7026e0b6472c410d8272226442b8411021a07c44a4829f10f2036411d429f89ba258414f84c7144e0ff44bf830d002223ac2ee82371c7605a433485b5123222d41be857f0be2053c59d812b037e0d04099429f819208ee26e8a4112fa103447582fb0cc21ac4355897f0bae0c4c396899913761ffc11d86810ca619c42e6813304a608dc0b4821d05123a4211dc5f50c1616d411d88b483e313741fb89830bb610bc2be8b96821b23ac17d830d0272004426e889912c225e40f8829f10f2043409080d9098e13fc1fe886706260dfc39a8e730d9a24640ea838102fa04cc0ab828b06910a7e47582fb09ba215c208897d0bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x25fc22a8899173a0dac4818b3b1169082610484f112310826475806b005225ac14f88d1043e0c7419080c9092e25fc20884a5163e0d7c1b08903116a082444c44f1805225ac475806b053e234410f831d0642032424b897f08220484252897d08aa22645ce890306060e043388b7d0e76268c375858f13ae25e224bc12106de0d8c1ab88991232240c0ea8303070238d409d44558a3a3592208c29f11a2087c014896b12fa1984332868c853f01ac014896b12fa23ac208895f053e17842ee8bb912911046035802912d6038447582fb043e048442b841112fa257c14f83db0b7225e41f0894908aa352c026843509ce3b5c4b9445580d600a44b588eb04a609ac226c04d13f50a7e07082fb024212946808b4d00361e143c789b50f221b445be832f181e372c09d82570366026c4f2416993461dd2035c8790052215c20886f500d625242758ad71736018421b829f12e639cc355849f0b0225fc0aa8153006a03040958a7b0f9e02340b482f9042d0a7e2758061086e25842b28b9b08ce13ac251829f016209fa14fc0071736119c03084eb0946113405881238182054a035c6f510f200a44b5829f11a223ac4be8413024625e411d821f049208dc3e780b700d625fc3978973081a0bec4af8855126e0c4439687350f2226ec3b88bcd15421152035c12312f200a443c86f5082608ec12482370f9e02dc10f896b12fa103414f88d112be215449b88eb134e1cb44cc89bb0ffe01ac1ed85b30bea2a8434484f10d0101ae01488790dea104c09189790476087c14f88d111d6269c39a89cd12d612940358b91096501ae01488790dea104c09189790476087c4b5897d081a0a7c46888eb05f612944af885509d205a471d88b51232182c2eb82e306221cb439a87330f221dc44e687250f92136420f8aff096e0a7414c8649024e123c07380e900d508ee24b8924824700a44b586f510f20a7c468897d12be215449b88eb0b1e17541f086d90cc6153c4bf812312e6180c11d8b9f022e0324073814f03f222622a7c3e10baa163c20684a512be215449b8a5f182e25cc22a84950ee631246bd8a7d0ebe17dc302863d0a9e386236cc02912d60f844be85d50b1e1bd443c829f11a223ac17d895f10aa24dc33484e912e6048c4bf86d9116a08a457a412387c2129428784b30f0a048c3c546f590f200a44b5829f11a225f44af8855126e23ac2e886610cca17842ee894912f210342c7862707c208a41168225116a1b644bf8b7b13a62e7c62487b707fe035424c89bb024e1aec4c486c08db300a44b583e1053e2344252897d0abe0dc41ad88991206039c56589ca8abf0f8434a86970bea13fc6b489d2853f21e4014896b12fa157c14f86610db2087c52085e112f2189c4a446d9853e19842af802912d625f4346c32101921a32369ce0d096d1a362e88a410bc225e44a4858f173e181c30188b514ce25fa14fc55f10f200a442b84110cd20a7c3698321063a032407d80ff113217a4014896b094a16e42da83db0bea1a344bf851d0f1a12e2369c29f10f2157c01488570822091c12285e980c229ea14fc8790abe00a44b5897d129217a410f8627053d19460e2814e8c4f1034252858f0baa0f842d287b70f7e1e443b889cd09b2108c25b8117009a03240a845e9805225ac4a4897d081a129419080c901fe24944bc85d507c212dc3c2878b13761dbc60f842304a60134135455f90f200a44b5897d0cca198c27584e9129225cc206855f0642032407d80ff02922264492897916aa1e144dd8949098209ac4bc8253183d157e4be887909d6252420684e912e600a44b584a5043e091c4bc858f0baa0f842d287b70f7e1e443b889cd16c5125e004842180ae2c741fec26f059a097a104c6710a3a2e0c2fa860f168907c653d81c781fe0914190405389ca0ff2014c20911a207c40e3897900a600644be895f10aa24dc47580290cca138427284dd129221e44b9840d0baa38ac090825304ae0954135804d0842125c377813d0ef6033435e4497936a1e4440d84db09b206cc2f44421892e078421286f5027d00a60e3897904122344029801910ae10444be88eb07fa21e409084210192041c01a80291132189c4da87911036157c4a485e10869157e090895f10aa24dc20685d51c56095c12a84db09b206cc25584ad0d721e8c370855f092e01442d386f50849189e46885ff85f61cb4189442180a60ff443c84c9098e0f6c1fc802b084225222f4c4ad0d7910864be88eb038e25e42ea8e2b04aa094c090820911a20bec0f8858f00a600644af8855126e09ac13283ff16b216841788603123225fc2a18a27113231046bf43ff881a1edc3df87911b221dc426c8629083e123c68c43fd800e040402b8d8f036e04aa104c1f100a6042c19041f180a6091402981c712f2087c12083fd1169071e029824900a60ffc5bc41858bb62a9209bc287068d014e02981f112f208242098627026e071c10f8185084222d41fe83551da9108611983590f9e059444380c7037e04a21fec97d11d6234417d85e9062106160e3821f026e23ac02981f10412104c31388790242032408480f511a21f3c17d831504321cb40c289b5160d071e09b805303e20824209862710f225f44bc85d511d60ff408480f511a21f3c17d8e2b041a094c12b821d0506071a12ecc170d2d04de475805303e2) (ReplayFast.packedGroup 6 0x256248fc023123e20ec23c83b11036205c05c81a31a63083c35e4d2b841e0cba3f9c39d0fe5147e304851f0d11349e30586809a473b3c1a14d198bea0a6a5aacb550631340e32a8c689a03248449e4cf381fe0c92577c3e10c0612cc577867e99b70dbc6c94cd589ba25325afc4e916bd32961ab831e959709045654c6b847e0c925b1c30316c52fb60848d0297c314d42c14b5f84062fb2594c7b90a9d2a2e0308a8a94670bec1c5832a875b07541d649c586ae0c723fecb17138a2c22348c34b176517ce0f18db6887326b44d442d796520b5c1ae848918d6003c014866105561a444888915114222ec21c837f1626202c3dc8eb9122608dc5078be10c32184c1d285f318251a463568c588cc300a41ae84890886112c22488c5121a25644a888df0d5a154c4908a290d2e24f440484ff0bc22a2443680e10d22303a16bcb2906ba12241d4802905ae023c048895912a2237c1d2838b16262ff440988a90ebe0b8c58b42d7875210e416b8237141e2f8430c8613074a00542f9c1c30a621ff221cc2ab06ba0d0c1a081670432086c1458289002a2dcc3308e9085af0aac3f883a906ba1224635800906fe0b5c34c86970bea19843318439098a131c23780c901fa188c145834702c60e945f0821f19aa336c51944398bea0ea421c8b5f190910e672b842f14f602b474042d785ae0dfc15583a906ba122463580090a8615142988409002a0a2c1a385f302c617d41d2808517c23a0410f8cd5194a10e466d88cd12ce25bc43a8ce59abe239a66dc62d1bfe174c3db87bb14161f74353864905c6154c4564b07846e08cc31144898d562c1a16bc2d7091133561d48e4f11962dec4724ca587522d7e5af85d30c5a32941718e55114e153c3dd87dd115a12543bb4ca58ba619243ed87b9194a30dc455854f114d3296463854f11812d7e45888cd1ca6259c4b7894504522d7c540c5d9092a2a02647c2e3186d322e49088a6946723344b78a3311ce21d417d8d76990b25d476c896c98ef0bec579ceb904522bca594cc6b12ba25ec15588cf16520d3c48b802911660b8c3168c3712ee08dc2ee85b50b7211bc3128d1704a626e44744c378c0e30da594cc6b119e257415588b318ee25dc11b85dd0b6a16e4237862514be345c1bf825311d2321448b82e31652205a642c95d001e31dc4bb82370bba16d415585b908de189452f8be105160d1c0b1809312f6360c5438029128e38e4490897098ef25ec63588cf12ba0aac4598eb90f8227f411489a711d131ae1aa8a82986f3ae42e98c3698b30d3c6b08a911d6d283e11b8a0e989312543234c3d875e27145584c35835e04ea58ecb1d1bfd29ae53589a4983f26d41984b2b8e6626644d587ff16552b6e40586a293f327e409d45a38ffe196c3dd85a285570d6414182ab15b6058c1a342ab86b20aac5fe4c1d8c5a39b256dc00f15b62f3a5fbc2b3055a17d410f85a295c30bec5be42ab8506003c570835900e201b400a8a91068e06f41d28be105ae0aac2f94bf5924225ea5f9c91112122f3648c8bc1924224525dcc61f0c2e00525d3cc2311992e4656e88e2971f180c2d44b8d87f2041c2644b8781b207543634b7b85f6316458b4b738d2a11cc34b4b63872a0caa575c99113862bac1894a2f888e28ba5acc52d0a7e30fa5aac0e3107d2b861ac816715c12d3e27089828b3f038469d859f06292d160678c18967705c472f4b3387420d1258ec62d186d2c1e29e869695ff059c0cc4af585fa3a6a571c2d504c92b2e03782b685971a9416586a0958309143f44ab989d219a255bc9a313862e32550c9a3170d2a562a0852f187d29f614082ac94cf059c1a14a5f8be20d02519c97d13a70e2c47349b392f20e2c47249b18a2e07742a98dd492932fcc0f349378c561dea481cad5150639843f648eb827e28cc19848558a222f023fec16709f91e8e23d8daa8ef7322c3d1476187a21dea207c3651bb505ae006816a8147143c33586830ff2282c6848791094a154c26a87ff0f1212cc4018a2117ea2b741658b01035e120401f85710ada028c36087610c5a103a1ffc5d707fd1fd61738dfa8fe731f463b43ab88f60eaa3d1c47f191d1e361e78aa08ef711fc66a44079b66101a3bac4811be9170623d85c08ee711fc707476b88fe2fda392c47f18391bde54587f48deb174c74e46d9801236c2346c6751c0108062eb8d3080b30164100467b8ba62dca27bc67b09ed153e2ea89d287070d941c144f181061fca24bc4df1a4511566638cf2853f03ec652420991522b02035c4710ff900a6014896b00d60824070845511a1082614f8919041200a44b5806b11d612944be854f11a2125c278454f85f60c543968b610f2225cc6e58e73129113c625284f114a622644bc8ea9129239cc4b985a70f0e30d2278c3611da9125e1b1835f06c20d2c4bf88b51132240c305851d1d0d115614f891900d600a44b580c901b60c7c1b08898853f23ac0358209005225ac09084a512fa257c14f88d105f6038418a872d0e6a26d43c88b43065e303c6e5813b027a321412b809b1a56279214fc8eb00d60824014896b024212944be829f048e25e42c78ea91292178424b889901b611540ea897f027629843788c3d12e5125e76a836f06aa25fc4818303070219c4208cb7d0e861e7214fc8eb00d600a44b58121094a0c8418e80c9092e)) (q (ReplayFast.packedGroup 6 0xe1e1c3866497c3002c00980150fa12ee61ad869480bb01745dc42bb83a20aea5dcc1f502a92dde0ee8c4c96cf33845ec4b5f843e0b641334b079b7e0c422ddc6130b752ad629f8a86851b12bc12f828c9533087c4d44a9186ba0d0a545c51d177d2a1e009800b002a005a229c453150b004c00a83d69447004c00a800b0fa927d6064813c93b32cac18849af802a1e924aec54f151e20aa4acc9190d6225ca4aacb6712fd25461718a2c929b14fc609493d83c6288c1d8490d8b561a4a043c08718b123de0438a8691bf021c5dc42ab810e0aaa462c0871c9902be04380ae9153021c75b47fb810e1fea005c0870015004e0438012911b021c5bb4831810e20c200ac087002921b604389d88ecf021c5484093810e024a398c7ff13e91bd64d783108ccb0b7c1d7466186ba28a2243c4c5006a131a242c4c5098e2ad468e44839356168223cc5f7146111666e0897a889727f45d64449815a02cc13644438e620c42214c8e911c2150c43f42a18ae211642ba428d92d2225c2a0852f1961097e2a1852d0a7e2a620a1c3850761021e23c895d0906121c0a189510d56021c4a684dd17c1021e0438958818f0e2c41d40878286254412f80290c5a031c436847912ba021c4868a61127a237c20685d70716372c3cd87970e861ed45be865b0b91097e063886d08f2257435585dd0bc2255449e86f504022234070853d18a62312063c47912ba1aac0148483090e13a4063872f0b0624f42ee895909fe14d42068955129a2dc41f084a51c39050e0a1895882df154c6c04143810e243401484850906248449e85e1018e21b40f18143129a138421b804d11be04841c5813f1c2e2c4a0a1c029010e2434490893d018e21b446f85530716303c5018b12818f17842758a8a8123153c047ca850c8d021e12f847912ba1ab44ac8029010e2b5c5af828c810f031c4aa886d010e23dc23c895d0d5a25640148091011e237c1d38695072a2f1c1b181431152231439d81298f723ae2063c08708f225743568449011e17745078a5b02521a4c34a8bd10b6629541b48767097a05bc08780c684bf021c47b847912ba1ab44ac80290896110c12f8bc70c46177452d88df14aa0e5446282a110da050c41d873d129a203426e8db2854311e44ae86ad0bba2564014872f15ae0a36680895084bf021c048808f074d021e23c895d0d5a2564014808f08960d44700869711be376c46282fb0852097c39d873f0e7a26443dc87b5101a021c2ee861b1c123b341a0818706fe2c4c4a8872f144e3354436425f885211e44ae86ad06a238046ed80290122112c58387b7010e177430d828d06820dfc0a1886d0e5e35244a8414391be2b844624087810e11e44ae86ad088638046ed83a90cc20a84003807306a2097c2fa89590896255431185d30b1e37fc1788bc7043e099c1e5826517ee17845928063067e050c06342a188f225743568e011bb60ea4330842906a2097c2fa89590892023c225876702da0d1c76682a3054229b413383cb04ca25542f08665164a00ac49e84c90a9e2532583c429141626ec46f847912ba38046ed88c505f60d444ac80291c120d041bf8b07162637d44a84b0792b200a42ee8b069c1311e44ae86ad06a2097c700895900520244225828d05460a845368267160f25542f0867b127910a623c895d0d5a0d4412f84430d2e3804224808f0896004400482d7160e05b41a382830c4617742dc8a5b04d612f4214840684bf11e42248091011e097c31c801105ae05b41a34e018d5a37ee1a886949beb1cbc5be886c9bb711e44ae83570896110c696831d048e188a6e6c715189536fe1128e049b672c4c4a84db18c561b8a6d5c1e51b4132a624d8ca89b2703644d24d8f894a039c25a4cd5975a2532669ca53131e188a60ec1c50789302600d89e492c307dc452491f848a33ca387c39d1811162633d89bd0a9d11e64ac89610cd6307458487f9141631a423c855312a111e623c886d0e1e243448f88c50d62080c2c444798e1e243423c89550bba258448f88c5183a2c2440289fd0ff2282c316866b11be342417d8951175a335471d4c1d88f225542ee85f50c1622a45f4c2430b6920ee0908d5c88f3247c46289610ba6163c301870f107611e43358b090c5a1ef460e87f91a0e08a44dd8a0b014a22fc6348c2303661ca248fc70f121a247c4aa802912b2237c6698be9163e23da669c21f123e2554602c7bd00512fa6338860316120e546f1491f8bba091c387890d0cfa112c22185b519a61892387c70f11520b8c5f4895512b2174c60e80288e1f247c46f8be912aa180c69688f7070219c434087f914163012117c0030e1e08ba602cc0500512fa648f824711be0ea433e85dd005216d44ac866b0716308c6c7831d102634b4153874311ee37ac1818be89b1f1774048844b088618947488a0f04bd35fe3168d0e9acb18b46a7c2e30c16343a6a5c40d09a92eee16f8e04923f258448f838b11bd247e4b0866b123e2eec602cc2312b1247e46288df038a258433580910886352c4a8891f0d021a0c2fa86030c1613fc4aa88a9180a090c2ee8a0f09ce13742de825f1bda100a48fc66b0ff220144da8a0b0ebe27f440b86a3162e269c4d282c905ce247a2c4c483090e162c2c484e909ba13fc4368bbd1299352e4b083a90cfa15940f186b310da352656b893d1242) (ReplayFast.packedGroup 6 0x22547908ddb022e01842f08b9b02a610dc0588467094501763f884f71b3e01842f08b9b086e119c02e84a29b3f367c78e838b1e5a1cec3a089a31442154c7908eef022e0aac7818f391e753cb678e8d33022e3bbc1558f031e5a3cee79a87a49e5b154c79687850f4e3ce679c80c901f22d5c3e84f39829e07146d34f2d8f2238d42068f350fa93c767978d9f1ddd11e62758ef107160bec59784791e2f04cc78ac553094a3c846218f151cba049440983d50ebe27f43a689cb01d20aea23cc4eb1b3e11e46ed88949b3f0e2c6cf8ebf8eaa26026cfc38b1e42049c2a98f1505f62cbc4da87911416386c5198e350d4e171c4a289811e3a1d740f28ebe88f30e2c7908127022e154c78a84a505f62cbc2758eef05563c0c78b87a71e5600e41e687a50fa212546cf8ac91b4e14040f284789e57177430d8243049e101e20385bc9e2f0aac1c58f21022e154c27589b50f22282c5198e350d4e171c78b87d5007303e401c4f1b8bb21682726c6130b693516107825a85b71cb43aa89a51a8a035416d4e0d8aae383215dc67702860aec4d441a980ae09040d442c1876a15dc16087a299e7087c4d344a981aa12a25a3c1e5076a02942bb4401950629cc3f78e9719e500e6120805700de00e400281a903d610041758b469723120423f86a685b71cb43aa89a5134e0ebc074822105c20b6c35e4b5f84a62d7a559c35d1c9913de46a88e1156622dc7958e6302663bdc27b82e3131e227227bc51103ba0ecc3aa8a0b09ee318478d4ab391aa23845c8889d1e5a0b8c680887f156623944738f378c5a30da559c5dd0fe23c1c0308ab300bb07d402e80ed04fd2a0630382e315023042794c2491e512e4647088d517223cc6680887e97233cb479788e511c2235433e8f311e6a1fa416b81331dee19dc17e8b91094a202c375858f11cd3cd602b80f9036f06dc09581509e67090411987e89e63235478180ed02663bdc33b8b910aa638244088117144205440a78061038a369c46d4f2f8bba2afa796c4eb1e0d29f61758a7c9e570d5c5418ca5038e03bc3f44ac1846a2b02794c2370fd13c9e41f822106213c964e789a49593154c56440eb841e04940754f23926619ac63d416d868205b41a34f2182de206a4ffcca713fe30c278fc21f1bfd35c628881dd1baa19546b84d118eea36543514cf78d4e1a9433a877488f31dd42ec8cf708f2344278ec6a70d4a18c432a8d9f1b29306606a8c189e3719dc46b882507661d543ae8a0b14421a8c63c862b0b8215da0b6c1bd02d9086610c87e89e3319dc5b18a050d493c5e45882ab049e1f52781c35d01da05944438347050e0a047818193032e01c429880129e2b11f42408e3514061a9a09bc165026e004a127c35d190e14c42a2806f049e2cf40054e6b81f639aa254c4a9177d28362a98a0c9e27039c788ca6b07613c3e33b8132813f027c2bb4ab58a5a2ad2767c5531d9d35c633b8d71026603246524f0d81ce26924e4c9c917b13c2e01f804106613c260188404965f00fc0b78b2e9e0f236c49088e69e0b19ac66187749e0706e41d24f0188c616a2726c1671c993bfe30b801300161e9277ec35d0265120e3c5865309053bee30d8bb89dbb028476e4477833a1a6423b8074835301bc0d44ef9915e0f844534ef787160e144694c8f8c5a323a77ac0611de70fdc2ef843488072f4420185b29de33b6c4664eef991622c237ac6570ca61bd2776c21f0c4d39664478e591c693bae1ad889a9dd30ec43aa87571416264457b83109dcf22544908888929b14b44a6421d84e20872772c1af09ad3b8e62188b89dc30d4c4594edf854226145184edd814a15d2650c55119413b665c2875691e323c421146d3894a0f84369867a9daf177433d896c9dab163c32fc67b0f6a197a767c4ff15913b36490893e9bb724846ed4eb792421e92755c235048a005a753c3b1075e028416d89489d3b03e474e41eb829a07aa389c6b90e260962075c02301d53a7607680169d3308d412287e09d2f08d412287ee9d23282c6364e8d912e25dc6b88247133d3a1e505879117963a1c4a34e8b81fe0c820f5c1eb0125340e3c88a0b1a06135a743c40d1d4d053602d81f502993a06167826c9ad3163c1f08d690b492b6e2ca86330dd62b6a6e1c0e710aa195c5c4448d8cd6154c5ec8a1f1b86200c0e881e5144228c4246856c9cbf028c4bd4b859322268c5c24e59912a10344444e57807e010c26d4bdf801a05945ef80929c9b14c40cb4cff83ba33fa6c7c5111b1d076e0ed8eaa9c8707240ec86c09c730d6c6434e358aa6366a610c47d1841387630f86989c37282c3c883d11d4d2d565aa83109c33310c4404e1798862402707ca0b18850aee15d83ae9c1b07442b84d9d8aa612940518897128e25dc0ee851107c236742b849b18cd626c20bbc60718221f043df875f0e4e27341d9829d02ee12da704c5531866280c5804df592d2340444b4ddb911234062a98d009b931294405881113461e646e44dbf8c5630a26d9c0ed01f21fb26c0cca713fe310a680c4a51a0106a60ce80390a8a100205ec1a90179352619082451d2934762978541182934060738d7099c314a461f4cd591660d9444b4a6d86ce29b2332c00b002a1992658c48b083d2dfe3058b7e98b3015c0308e9497432e843404c5383fe07bc0494abf84862afa332c0130fd5))) (q (q (ReplayFast.packedGroup 6 0x1e743a18a3283b30bec1c589b5141627a45218a3283430e2c4da8a0b0b7e28ca0b9c38b07623a9c0d18c7f140a34ca01cc05d007205cc46484e50fe205440ed41738072017448888e307162114493894f09ca1fc44b781511282175c20681490e5a1d544c088ad1e5e25b40b98adf112105ce1d783b1070e02840a5c1c901a1052631689bb141636b201cc05d1222238c1c580390fe225bc22489410bae052c464848d08f2052447d836d12da19dc51f88ac829700e43f8844900ba25bc4b1891111c60e2c422894f025a0bec0a588fb01d719dc6368c2710260b9c16f875f13fa1d341d88313034203aa0a5c05d11c6244417d8963007225bc316838b108a249c4a7814b1122039c789831303b2072439687351332282c4e687590d460e1c32a8c911b29052e4b789110cfa238c16b814b115a0b8c63b8b7b12da087c2ee814d1249052e33e82d71e063cd400b403980ba244401c88c9091a23ec23c836d084222b20a4c5dd048e1b640a68a19002d00e602e88e312220bec4b184eb12820e2c01c88fb029603240a483130e5a1cd44cc89b5139a1d645198b57075e094c4b682d90bba09b201cc8e305f6258c252838b0cee00e444880e71e262efc189817317fd00e633b88e305f6258c25284eb1282108445683710072101c4b68ed512dd101e2ee861b0486101a01cc37109d6002401c8241029910864b782e3184d05362ee842082970174471891105f6258c25284eb12820e2c4228927129e052c44880e71a723c4c5df8313024a049c0ec851b0e5a1cd44cc89b5139a1d6451984b7075e0af41f188d91b2a08544f4414b80ba13ac4b1891111c60d740a58f0305563cac01c8016829712941c588ad0b761a5c333898105c61d543ab89b9136a2644129881b134e045c10f814d04d6052c02b84768b7713fc2988545150e26043ab89911346269c259821f04520f6c2dd896c89ef184c5e8448d86ae11e65418a73038e005a075c0e71291038e075813880bb038c02e87f102a22fca071c05d01c6063e08184e50fe20c7c09c84c701d72b5c03085e1021a063c0aa40e380ba1fc407181511de1038e02e80e30fe211e41c580eb1362054427286b31dce19a407e80530bba3a52075c7f109ca25ec0a8855312b62144499838b128e03ac7908e87112e045c3aa80fd1632053a23cc05d01c61394473848d15ae11e2246c0e30d6511e62a988e90cd6237446b882511b6103467f887f01fa131c27f8a9517b2178c3fc848d071a3a1a1ecc66b05f60b6e39687f91c5d038e02e80e309ca1fc40a88ef103b7040c09cc321048e3522071c05d0fe20544783838b03b63b9c0ee8ca702721d543ab875d008226d45058991144234cc2a98add024a19cc33a8ee9134a083c0718a0b1722386c15089a083b7139456f41a99242236a0a8c4e500c217845cd843707e606a2075c38b1e42049c2a981da81a31b8436080d116a9017602e8d9902a2243c470838b00ba25a407588c717ca202c4e184011362223c1b588ab156225940f5c6b3098103ae0a8890f11c20e2c02e89691246210409682fb13622f9440989fd0e862694188832b01d634ca0a8c05d03d601746cc805d02a2028c23c88cf094a154c4a3895b12660e2c16d81331c2e19dc1818e091cba204c6e48125024e1d34288850115f20ce42f6815f0e0630a216dc4a50aa639ac6ce859b1d19054602e815108f20f640518df502660d6427b415180ba05440f5c0a3122d054602e8d7100ba11e41c581eb014605420f5c1dd1e25054602e895b10a224cc6bc84790716225c1ec81331e42045c0a888b305b626d43c88a0b146638d458885c71cbd054642982ab1b6605440a7805703d61fb41408165068d367e541891f14e61fa26ccc6b315ad35c60518d709af3028c27589471242397a6b8c8cf1506247c53987ec89ef22cc2a9895b10a224cc1c582db1d0e397a23cc0a311d107d617d8bd280bb13dc02e81f512ce243c1c58b2f08f2223a597c90f06ba0dc40998e55184d07d627b805d121e0e2c4b381f508f335e465341f580ba13dc23c8967121e1004463838b111e1fc47908921022e24fc03085e1173607d421b41db83ba329c09c87550eba282c5108add0d4e076c33982c91dbd11e627582bb927e24844b341458ebe27f43a682ba80bb051402e87f117e6112603085e1173610dc23381a9894602140598df70891051602e84eb17e500e607c81a9028a00e202ec4f7071601740ee8f13150211e251fc2e304c3181c130405d80ba13dc1c58b2f0fe2367c6b8887d112a0d5c64c82e3124204cc51f88891c1207140308d989ae30dbc1ae8d71026601842f08b9b1c1210dc08b81f588ce128c0fa81529b3f0f6477e8d9e965f13ac5978d7106de0d5c70c88110f3239626b8c87d11820d7477188110f3238d420688cc965f0e2c17d8b2f07b204cc1ae835b1116221443d82db0f2239621ecc38b05f62cbc78a405d89ee0e2c02e8a8314e6247c1ec87d31503154c6b843d994e62a0c48f83d901f62a0419284eb00c217841238a7a950329cc54180fb1cc20c943d2821f047e091c3d88a810fa1017627b838b00ba07747898479919a2c4c51d8a0c80bb13dc1c5847900ba233443e87f11de2154c58980610bc22e6c40884370f32119c2518b0103ea366202ec4f707160bec5978d9f00ba3c5a6cfc7f10716) (ReplayFast.packedGroup 6 0x78c4a58923108219f45a8875d1442154c62a82a48843048479042a58eba28843aa8a0b054210842b8424f87162382018c039006221c4127852306b60dc447d83850549148e45684cf02660d7420b82a4899f32041c2899916d5093e018824f082f0e2c471424f807200c443882a5049e23ec640872d141630c44b742a59122310478988e2849f05c433e8417115a171c152817101c22114493867d1322268c5c28bad164e197417f8301043e2d34648824f004a13b435d879f0a45105e07082e313021d543ab8a0b1322268c5d6865d15ee24dc50842a58eae1cec40588910b8e238c6998119023a133c0e284170a62059c0b982a50d31133e17d80e1108a249c4a7845b076a0b9c20b84ed0a62059c5f78d11190e324469e89070f1e117e4fe8a9e882f0aac4238a87026e093c120844e849f0aac4238a87026e2cf4037844e82e714c457f40318062078c63781330b7605cc1ad835d0716093c3ab89511a0221ea127c0e1170a144443f41738062078c0708039049e204c405881113fa1b444d18799144205cc0a08407134603845c2845f1759093e2dd838b1e6216ec1c6838f07160dfc01881e318de04cc0708887082e1d5c37887a90fb628b46d589510282325416c889d05561fa400c824f00de3ccc4f289b3056e12546d385d90bea1a7c32344178062078c07080391322268c5c284cf175a2c9c203850d12a208a43aa87590f221bcc0b98417028116fe2ec89e4899f16ec1c588250062078c63781330b760dfc44380391346101c1c580e10b7e01dc44e82ab0b8e1fa400c806f099e087c59e8c3f02ce2a42267c9a318c62644267831509fe143432b865b107e1a641a087790bea09c431586de8b7f078c637813306fe221c07089a318c60e341c7838b113a0aac2df87e90032093c4d9822511ba268c1c6838f18961b8438d8cb304f21aec31b850d168916fe4d18c631322133c18a84ff0a1a195c32d86990eea0d0463e85f504e21b7c51845bb80620ad60f180e1076235dc3aa865714162b7213ec50d092215da105c7751a2233dc16f85671a81079622d83b51a22155c63341d18d46067e2ab8774806300e40a28030830314440be87050eae2d4a0a2c38b10bd00c60188039028a0dc41ad8859033e21820a2c03903020514430419f9ada2dda0a2c145033e272a0a2c81510ca21ac07480d5028a204c619414585fa05120cfce0f0e59060601c881510ca21ac0c088591ada07742888ca70eaa1d5c50587051322268c0bf83190626008432b865d05fe0c0457b86a309721b0c2a8862b08c21df20c0c03900620a442df85c710e60ad434c85bb0b8617d430b80c9038a06240c0866507621d5c4c8819f063100c601c885b1a022164018835d03a100c601c885b0062074643089810eaa066e5058c32806300e401888591ada144476c8ca68063216c4c0875713220b8c40a886510d600c45c2831306320bfc1808a11044e1b0c6df403190b619f406481d1043e08a443985dd05ae00c42a285311c9a1992018c69918b61864332816702d6066c3f580310b710746074881510ca21ac10581d103ca0b8c4c0875713220c4441f8c251421082e19a881510ca0ec477487550eae1d742a88a0b0e4626444d18a210622195c32e82ff107e1a8c38e820b0d3217d4171862b0c6209f414c420b90ca21ac27f85450a6215dc259866508ae178c3bc419f89da07141168225043e216c40a886510d617b4286863305b20b9c16f82ad04e218d44058811144218dc0cf85570416369c05488690bc209ba31bcd9514621dd42c886de8c6b0b7c173881510ca21ac6cb88748c6707141da87550eae1d6c50589a30f922fbc25b859d0c9218b443a45ed8bda116c1da82e70c66202c40889a31442306470686bc8c6713b45f784b50f121eac2bb8e0d0f4517b63aa87571416268c5f784b48b8f151470e45c38d32187c30b866502ce0664152c2a5068d16fe1558c87049e151429881370fd516ee34c861f0c2e1994292c1671566066c03682a5041606e41a244cf93222a8222fc50d08bd12a63aa8a0b15ed123618084a885830b0435144778caa19cc3bd445f88be105a210c4210a4a1e8435f86730d4a1a8c2ab86350dc9105e32e82ff06022d3400e8bc90ec60fc420b8e3488bf197417f830110562d341f686b90dae0154224c5530ad50ad615585450a6204dc33287eb0c2e0a1c15a44218cea1544352440787a60f3c4918b4d10c90b6e22f8f0082e700fc4208b5d1029038e07d8de680bb008c40d80b900b900e601c802880bb0ebc1d8881701420af4698403980ba05cc01c88c90206139423c84c70fe2038a01cc17300ba00e44b8866b1222238c17d84e512de0b6c0ecc66b071626d450581d91036133c5e543e98c862c220b9c05d007225c4335891111c60e2c4b18173119211e421087f9100a1ffc4da8a0b0ebe1e245e586a30ab215744b786370c661294335838b108a249c4a78b170762101c050851d0dc228c422483e901ca12e2224c3071619108623c8bd9161214743058cc8829b00240a64407871621144a7812d112233247358ea711f61d5c1818b630b861baa0b9c05d11c6244401c897112c62114493894f025a12940b941db85b236120b9c96f0cd60bec5e9838b15b6076439687550ff2269c4d2817316122f6401180d50a0e14643868597041e)) (q (ReplayFast.packedGroup 6 0xe2c1c28133043e0c741ab88e885930ea42578097014600e443b82c902660e145a887551416385a164c3a9095e025c051803900620b2443b8703112e1c041d2470386aa240a380c0a3075212bc04b86ff871623a2372cd2d0db72a0c67846538aa6388c60783ad94062bda164c6bd119e19ac01c89c710b90b066968132833704143f641459c1a0b0204bc1450ca6025c0cd841705920b8c47186db06ae0eb236fc121167d1b6e0ea83b10eae1c8c36d83ad875a23ea36dcca5063a3aac12380c312da0d1c303827105310b264c788ac8337025c329889106de39da0c0c5450335025e3298145012e0d5c099809f813e144406d83850301027e1b78819110a222c64c835702660e1433b81e307621d543ae89b50e8a282c5108c610d46328443f830315da2d8c08c8af906720b24109827702be1bfc38087030d761b9461480df013d0e9628880db0303078c1d24097828a078c32986df012e0dfc1c58385026639940ab86db01b6060236dce65194a030c677409783c6025c06d8511074b329c14dc09f0aed025e04b813303c61c5c7314097994a032473181e305c60ed43ab87590eb61c8c37987c90282013438283dd012e13fc36d86990bea2c2c14d85d104e20d1c0de83a505aa3a02382c1e301921d64379813b023a1d74510827d19421d545058b910e3a15dc27f86990bea082c54187048aef1d7451081e30aed1b7e32986df07160e140998d2d11391b7e0a286530dbe14443d14705910a03cc08283cc8dbf078c38286df013e2c0c3ce8b46813f1d643ae86f31442027c0a043dd85ce126c5b483b4803b0f3c00e877507ba0152382c7050266078c3d08c570f470c7c541831d131e00cc67847a18eba288436f85768f3f19dc6ea855104fa33040cf479d9a1a05023bdc5571c1a37543d4876393462e52382c6df1a5a2d6c44e45778aee32843aa87570eb2282c4d186f30e091c7601f803d008223aa382cc9f09762e5464d83cf033d1b7e064831e8db70d0434c82711a311b66581813e8ca7051401888c90ca61af436bc1e30dae21f43d78a0c8daf078c0b8835d02661c5c45b46538062194c35ec38b116d186e2ee861b0b6d194e01888c9028a078c46188bd10421af427f850d0a021b5c3d387b30f52282c3af87b9076a116c17182e71a22226c0cf8557190e194c6d286a71a8e232a36bc0311192051435e85011192078c45e882116a21d543c88a0b0aa6129426b8add0aea1a9c08f86730c621702363c8c903c6321c35f889b05c60ed43aa8a0b0d4e18b446646bf8aa6232235ec6bd0f661d7c5a846bd83c6281a0f2c3b505ce0792333c235048a1faa14fc29f10b1051601c81450ccd1ae61b786b9063d199e018803910e2217433386b91502216235cc36f15060a7a333c031007221c442e8ca502660c7c1b785cb9b0221620b9cd87075d00c601c803110c6244448781731b82245a2b5c6090ee90fc616385ca82e715ac0b9803900621ae44888863121e03841f8888303ae14445c287a9140d0fc61bf867d06ba0fc416b89130cce08a434c88a10c2e187c5338c128c6f187c609456b82e60dfc01c80311222243c2b584ff0a22220c31b86b991da0e5446a463786ba0fc4489886301c21a642fa86430e6626ac31b4643953e23522b5c0310072243c43180e1164e15a639a89cd17ad0fc61ae83f089ef3ae448a43f18bba19f444382d70fc213dc321856b0d31066e30c869882e700e4018891107e2218c487817311da32040cd872c82e71ae4288888309fe19f4070835d05ae1a642fa856b1226089411682291142171c30b8c1302ce15a432b89ef02e515a6280850d105a241448585691026203c4fe8bad0cb620fc1a3877904e236c20b9c229114208b4112851111060d74070882d120a242c32b86550ce60c4c5a6882b18521ccc2ce86db0d861f2405b87e100de05cc0e28bab1746015235cc0e117ae1e3c4fe89a511a915a6070882d120a242c35186a50c5623542b48c29146a0464361469f833e015433986b70da915ae30986191826059c64383470ad60b4c5484667843e151429886430cba244c11488a1167a04dc03787e08cbb177472646438a8a14c460943f18062243c488803910c60384593873514421cb450589cd17ae1444441850d09fe318c39989ab0cfa24144858c3311da0d7434c82d70c8617d446a8d5d023a0fc2321c9110072218c0708b270e6a27345eb851111060dc427f873313561a6464385f50c6e244a1f8c6371226316c30c8c1302ce2fbc27e8b4d0a9a0fc435287630ce61ada31bcdff12290fc641689051226316c30c8c1302ce05ac27e87e10a9a006467b83f103c2369a2b5cc5b0c322654609419f8d46067c35242b58ad604fa018c2b5006200e4437863592c625a41278b510eaa282c319c66b1846259a2f6c8911882148e28e89c8856b0ad41c5852311c5170e4c88aeb0626141c65545bb8cd6038459386c71332077c3ff8bd9198637e44ea452380620ad41c585231b8223a2291c03910bd0ad601880390a460ad401c852301c225c433588e3134a1cb44cc8a0b0eb21ffc35183af0c7a2c22291c86b10ca205443888770cd6143c5ec87f9100a26d4505875f13fa1a942ab885f134a01744d34031806200e4291896310de093c44780d9194e1d5c4c889a511c1148e018824f02e200c44b1803910de) (q (ReplayFast.packedGroup 6 0x7c2164c97710e63a0c55782c8867b31b440589c30cee17dc3918947155e0cf2391c677070a1c022fbc6f910ed17b62578d2d0bda139c0f8887710e6216c2fb88748bdb34b43918e6b075217b44bd89751ca6180c3a545ed8bda251c4a188a70bef0b8c73d45ed8bda225c44985f710f51d2e4bd87fd11cd17b631685d70bda25dc6a788ae8bdb18b42e588b30cd627ac30185ec8b97175c2e5472390ee21a4439885b0bee21d238dca6b13011c066118a090cf51bce09986b711111b9e30c82088daf004c00589ae8dab229c46f8efe8d9f14e45a446c78c3e30fa361c67b081a23c235fc36d11391af635b88588d3f226c5dc869716e6185c34f46b78a7a2b6234fc5291829194e252847d090211fc617464d940a2bb22fcc1a7129117a60e68cb68337225c079819a8b87084c12d43cf879e0f542d045bb91260dac18e831f049608e4733452b8cd61fe44028a0b0ebe1a8c5e583af076218c40d382e7129109e60b2852b032d06ee661850705be073413c40258c5a19ac1c2838d071e06ec1738c4b004a16ec13cce3705ce1b8438d82e30fea1c1c3fc88050b2a1b9c4fe827905fe2eb2012c0e10a0e00945fd41bb837616ee28c8bbc837703842dd81df076e1d5c0dd85c28b770e3c1c685bb0c5a19ac62586e90f0600946fe85f91bf2343c40085d70f921274326402581c2141c34188050ffe27f43c48bad15d2009441f453b8cd6330c1c58b17070e0ec43418df905ce07344ea452b8a5614ec09b405d83460172126c895049a0dac1928bb313c1170e4e18df90b85148e0ea852281d70bf41c280ea8893373412c402780d208ac0278027188d105e6f78ec0845f180c1f086810ffe1e243dd8b0e81a7176430183e113d614743ff84490f121eec2d086590b2612e407280d3045e1aec7218d3e87fb0ff46f641f18bc201843f881f0859b13a412385dd0a4a36142da87f100c229141668a53086e0a9c24f82f8838f13a40e384af0fe212942f488db128e250c20b858f0cee31cc61845e98bc217a2292c2470bba149475a83208bef2ac430785ed8ffe1eec2a745cb8976181c59487da8b7f30c40994525848e1774492450d80b6055225dc2e31ae90ece3e087bf0ebe27341d984b702f212ca258c9ab182111261f086031a162e3a20bc8f306ae29cc54187a487bb08d43f643a58c0e317a19ec94311122ac407188a68593224c45780e3847e038a14dc3d107aa172214ac4a51a9509f67948243018603b41be8342841710343768d570b9d051612287d2812f0d5c7704055847e08d412287b0803b007404b83a9095e00c4464805512e20d5c47d803910e20dbc20b819f0eaa26d4471811986062df202ac01d11c600741d484af0062232404b803910e2105c2f6835511f605c43358927129e0c0c02a87550eae26d43a289c315da0e4c19c86830d020464279851919f9015600e83a9095e00c44648097007221c420b85ed06aa23ec1818055115a0ebc0a2873b16f90516335874713862be414a868080ab0d4c02a838511f5025e00e83a9095e00c4464814512e2025c0f2c21f0639067e62083b0828b051400e83a9095e00c4464803910e239dc2f64145803a105a04fc1df0dc101561b6836b0bda25c200ec3a9007212bc018809f10ba078c46188bd1042028c46782c90d7a1b5c5a887550eb21d7450586f31442328413e8a0709fe2ec400e8141003611240cf820b0ce6155c35b8da70daa015200ec3a9007212bc018809f10ba078c35e8b510eba288400e849b0d7e15d200ec3a9007212bc018809f10ba037c06781e301460b2446786bd0dae00745a887550eba288450384ff04fa328450588c3117a20840cf867318521b0c11186c71195007604f83a9095e00c401c80a3119e217416486bd0dae230c45e8821113605140f281330cee007427f85010a1a321c465829b0eaa282c771429b8cee078c46188bd10420ed422d82e7033e204c40786d10f9204ec0a0801b023e28c43ba89e50b7e17dc624401d83c61dec00e41e5828a027c1d484af0062226c164803910ba028c46786bd0dae0e9443e81e3118622f441085c703ca13fc280850d0d32321c2fa8617119630540b38b510eaa1d5c3ac875b1416268c37987c917de050425b801b07c21674585869e83cb0a6c5a84145813e0ea4257803111360b2401c885d0146233c35e86d7074a078c46188bd1042032406780df097604cc33b814509fe140428684b1190e232c1178cdf0eae1ea440581e4828b078c1ee81450eaa1d5c3ae8a0b134628843cf41458cee078c6ea85510aae0f74067845b0dc21bf462e815f0612084419e874b0e8e288440581448977027c1d484af00620b2401c885d0146233c35e86d7074a21f42e384bb09fe1a6430b8525182912ee1d484af0062027c01c885d0d7a078c25d875d0aef288450344bb96a221721d2c1e3118622f441080db0a2228343bd87a90ec6007214dc1e3053500760f183dd0aee116c36786d51baa15441d287a70f661ea450586d113461a8c0a0801d09750e960f183dd0aee116c5b2827d03ca204c3688c090281027e164821f063a028c38083a502660ea401c85cb013e194c474471d912e3a4c1928a830335172e43b86b90b95066e0cd8896874b1c0405182c9043e0ea401c89c5063a21dc1aa83a5112d1c06051870105911c165108c948e03) (ReplayFast.packedGroup 6 0x90c09982531a2e305223bc5dd095e0ea412382cd10ee109e3358c230b6a202c2fa8dd68377217c16688b682830504096841301a606ec213805904a61062213c8cf116e19ac6e58a03174d01662ee824700b23b0220cc5d7081a38ac709866b11d106ee1c58ef711d222dc696862d02ef175c6a7889c8283104c06985dd003a12bc1d4840d02820b3446788b70cd618b42eb838b1c26353c129889b00b2090c492414190ee217442f866b048e175c1c58e130292094c3aa826705b22c5a069c14112ea050400e80d30d5605dc46588e5136606ec4a18ad7107621ca0ddc14102ee232c47289b31076175c0a089b311ca007406981771196254c42486ab0aca03ac09986b71126103407381490bfd05de0a0801d01a609e44a185d7081a0ea447289b30292263c3aa8e4f162d05060bb80d3028206ec00e81c910ea0ece06388e683931aac56b8944837706ec06383e115fa202c3ab80e1061a23742ec8b570f1e27f45d684270cae196c1d786a30c7a2e7a0ddc8e707160f8400e86ab037614f435b81330cee21d4274872f03f2161c2a684890d261a941b885f510161ee459b41bb92ae2134497889501ce052c3c78b568283034c0bb8141003a06ec35581c902663204748872c8393007406381c7991e22745dc835b0c2e187c670869683771aac2b281bb15ae236c49d883712360e2c07581c90de5050600e80d302ee0f840e38afd0f26372c1f08afd10161bc43e286ab18da04cc35b80e10baa21fc3168c8f16e2075444e8141177210642fa8090838f175400e86ab037613a425286270abe08a40e381330cee0bf476a41c78d6e0d6c43d80e70da506ee3558565102a2194435885f01d60e2c09981c90d7905de00e80d3037605dc13c894482ef00740e381771199079e35b844910fa0b8c0ea80db167d05de00e8957109a24bc25288e7071604840bb81330cee0c0c57681e719f21cec3a089b50e7a164c2ae89a316861d544068b5718f2027e62e809f0db21b820bbc6ab094a0f841d486b71a5a271444a8e531162087c0bb41c78752233413c8875128a12941f088e70716263c66d88b11ca6225458b83b30eae30444d1821f133e2d5a0ddc0d3038e06ea0f3c3030821071e00e81c7094a163c35581e7116e18b42e9838b08ee195c33b8b7d026626d475f844888ef0e2c3558ba70822203c18187c9026612ec224ceeb0d3d079e13c88db071618b42e984490cae19dc5be81330e7e34b40f3444987161a8c407898f03cf1f2425d88a6838f175420684a507c21b0c33d86d302623a3a0ddc01d01a609e433e84af0376079c1c581c684f3178453041c790d2071c46041e790be22dc39188da837710340dd838b07c217542c7862d029235ec3aa87b7162e19142a741bb90be22dc3168d9f0b961afa012c0250cd606ec61188071901068e17d838b08ee33e20afc66b0c062c243fc8a0b18fa2014426892f11ce0e2c0a5852a81a7034c00e81a3026619dc1c2815f12ee212449588cb05fa079c6378c81039a077c39689990e8a282c3ff83390d462f2c27a8f0483cf254c424856501d625d20afc15f0892233c640872d034f282c636897a82bf00742b2815f10a2256c46780eb12f5057e1c28677003a159430181350d021fe4402874514161d7c4fe8bcb075e0ec40d382e7119a272c17e80d501ce0ce40f384f502be1bec38541a381a6007419a827912ee212449589531196068c2dd897503770384335862d1846204c405875f13862bac1d781bb076116ee4a9892b109215940128974834719ac4a98849003a15944ba89b31846204c405875f0e86270c1d783b113d60b9c16f8949034634cc472427984f216ec467897b0dfe23a417d85ed19f200742b2847785f603840908b7d1a721cec4d184768bdb0bec6738c22813f073404f442787160e341c788b7104a235c21345bb84f2112609a86030cd62c243fc880514161d7c4fe8c7d0b761a8c5e583b10c62069c22445bb871a0e3c224c84d125e2334213cb27175a08b4112833d907e38142f48da084f3007419e88511266256c43b88cf09d225ec64788b30dfe09e40e4889684f30aac6d981f906b2055402b82790fd90726073814b0f1e204c61186570caa19cc33a831313321d641d783b105ce0b7c0e48a3107ce146c25c414b8ebe27f41d783b105ce0b7c0a5433d826a19ac3018b090ff2282c63e801d0aca213446682c913a614aa164cbd3045f0bec47341358ba618b4301866b16121ef473d8d070ff20b9c16f847b1376282c57d86a30082083c1c5844881a7034c1648133026a25dc4ba83850a460ea461385bb1c9d04d619e897b02660e1433b86f90ff220143ff89b514161d7c3b686a3075e0ec431f864105b2394411f8135128a1784133825316c6239a09ac3e1045e04d4213433d826619dc3168c6d0ba6204c405880f0ebe270c3e48c5709761be44598897047e0dac38e42c9875234b41648977115e393c30587fd11c90b2669683a9059225ec72988e70c061ff2164cd2d0c5a174c164833d1166225c47482e303aa036c1c586de867b174c316866b1a9e39f443d42c982e21c0c1aa8d4f1cc21b92069c01d0bda04cc164897505920e1433b830d003a1594257887509d207c44a2897b12ae213449786030e962c2416f80d30a550b2633b801d095e31b440589c305920cf42fb872389ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225c0a587cd021a2b5c33d8946821b0ea4316838b10a224cc4ad889702961f344098b710d4e102c33d84d3128e219c2f080c90219057e50582ca80bb050400f80a103b219ac0af88491256254c4ba88e50b8e101c61188130ebe27f43a183b1134e017440d415f8282007c05081d9075200e42b2813502bd07661d48127119600e40ec88cf07d71aac29a82790909076609a88cc81430ea400f81d90072007447080a107d625a42ee872e87d70e2c00e866b0bba259c04f8c231156202c12189c31cfe16d2050c01d075223841c589231296210401c856512ca0fac4b4827912ce24fc316867b0f9a1f1c3af814b101a0e1c05086a687d7007416dc13512cd07660a08173803a231a093c4e90071007e0a0864503b221dc00f887510be0e2c0938871003a21bc4908b1310d2204c1fb875f0c3605ca093c5dd003a21bc42f838b0a6a2afc42d898310d210342eb898102921d5200fc14103b221dc322885d10e621d442f886b10ca205432688710aa6163c17d838b0c5a174c58988131016203c4fe87430f721ed440d8b711312049c26887e30bfe1bac2f786751b2a08b469d801f0b82181416d83eb08c919362c7801d10de217c3558535144e131434980c907b617d44d287331356174c2d041d98c8a217400e886f10be0f640ec88748c8b007443784dd10e2191443a42cd81ea041c3f5418f8a8214bc09b414182820b341d4818e8b8f0e2c4d98417826a239a1d2c2190dfd0b3600e8141075223841c5803908020b344b289670ba604d44b4835706da04cc4558e5507490506186801d10de217c1c58875082e21dc35c864d10b2218433b81410b8e21c20a0c14104f221cc3808868882f217c1c5866b10ea04d443982470bba0c840c2841710d219e61298667881a175c709464d938a329407b86668c8b138449088688c7f118c67e43dd848a0f722e6c04300821732088c165067e0444019891c8c7b23bc33b8ca28bf326d45058d1b16f908661bf838b1dee39941ab89c5194a0d0401980c30431035e44387d481430ec41d780a10bf1009e06b80268bff19cc56d45fb8baa35a20a6c2490299148e2fd85228bef325476f45e5907617922f7cf0b1619009e1f280268bdb175c6e845cb8ba62c722e3c3851b0102462eb80908b77010c3b041f189d607c22afc3951e3114ee1ea8aa68a570d645ef45238cf217ba267c5d31d8511de1b885c6884f010c610413786b204da1fdc36116750fa629a8ab487670d8c541434986be31aa19ec6b1157109f62388f08849b195c189421b80b609920f3c3571dd5076e1808312834727f43848b55062605ec010883e83430bac049416985fe0cf2075c1df05ce0ed2069cc230b1e35ba063c7f9100a282c3af86a30c7e0eba04fc2e316623a0a012c2e31879007601280d30bba007404f872f10ea0ecc0dd88cc813f027c012897a813f027c06380e1004a19ac473838b05f62694433872d133200fc5058f230eb21ffc63e853a818f034c012809f11ce0e2c1d4897b119a148c12688b11ca6182c3a5409f804a25ec257801d01a6009447383a9013e0bec1c5866b17a617742b28957109a14ac7418b09116217d45f4409f919a0b3443a4025813e034c2ee801d004a1cbc07580c7003a034c2ee80250d562afc04f872f01d6038444e84cf05c604cc35b887f03aa2e1c1db821f0eae05a42dc40eb8d561594257881510d6217c075838b02661adc77d885910b635b438d40258342079c04f80d30bba00743f880e10aca009427384270716101c2af81a3184500964a3893b106e246c01241a183ce0074069809f061a17743f8821b0aca12bc0ed81a110a2256c43b894701d613a456b8061173604cc21b83fb0b02054c0aa80c10fda0b5c08941a18cd616ec0d087550ff20fa41d741db861a17743f8821b10be236c47484e915ae0184335843718461604409815302aa1d7c06083af1e52076a10dc5dd07520dfc1c58ef710be236c2748ad700c22e6c21b83fb0b02054c0aa80c504fa03041a4826b04361fa2203c38b0cd6308c40389a483cf079c23b809f01c204b406985dd003a1594257862d0bae1294206868d02921bbc3aa87850fb2313c4c08b4d080e32441ed85cb12b622cc12185bd13ae17d42e486490f8e30ec17382df101a157468845cb8cd6194c012447783ce0e2c04f801d0aca109e47488dd104a235c01241e788ee109c06985dd0826027c25785d70b7621dc20681490eaa26040f388b28b7718b43358c231026203c3af89fd0e861ed41d889a5134e206c785829b0ca6017223bc38b084f104c06985dd095e18b42eb88e910be353c44e81e7848608ea04fc0d3003a027c3558141037622dc1c5812103ce0c16099864d18d906ee35582790981050635585dd04f21304397885c813f007406981410bba1fc40dd84a508ee109c45e88211186233c45b88c10cd604842738ba7102620443af86d10e861e645be8331181e0c1412b855d013e157e40986d10242157c716813c884f034c12385dd084e0c842dc80c907b6157c6118657197229da2afc80b134629da213c42711d111de1c58ef711d222dc335824717162e7443f41bb8fe2177425783a903760e2c23b88cf10ba230433584e915ae01845cd8ba7086e0fd41fd8813101615ec2be85810e86270c0a981551d06045c06280c111362bb419884fd0fbe) (ReplayFast.packedGroup 6 0x1fa46d380190f661d7c4fe8dab02d22c1a127c38b0432093c45b838d071e104418242a18aa6036439c8319009e1cd43998b43144226ac09d82a10a0a15d408d853b083a106c2d2430598820c1443f441189ba0faa182c8e511ba235c41288e30aa60c12198ceef11590c166d387b30ebe27f46d580d085c30c04255419f845205020bbc38d071e2ac4114880505c21d7c4fe83b71c0e17a2086c721032500f600f803d021a05dc0cf41eb803a25a20cfc971025a23a41c584210242233c0b7805904a60cc20bbc10d007a23a400f812112f60c1400e896909ba251c474838b081a07ac3aa812d0832094c02c88cf130213bc459410d807a007c0868177033e04cc1c2864105b60e1449388e3060619145be88c9136a091c3aa8c5711220424190419f833e0b6c1c58f06833f1904096892711c60e2c0908645119201640cf8253183e1d520cfc247063a0d540cf43d9821603dc00b42a789860bf4335875518f60a9a0d1c5950b9105de01e810d09ba17740d18176839b21fc442888b0bc9068e2b2801f039a0e140d141cd839a239c4ab892f0bc907363358c231026202c505875f13860f641d883af1612236c46e88d7104a07343468e368347007c1c588db11ba235c412882711ce175c3168d4f113a090c208887f0c5a175c0d18d0f0bea16d20d1c38d071e0b9c62586e10dfa068a261c1d501b23132153c2fd070a19ac3aa87570e8a282c4c889c306722f2c4e58b09155a06b427a80cd0c7d068e06c81d50c5a1a3471b8b090ff220146c881a3023605820bbc10d007a007c1d4817702663bdc15388b70cd6046439e880d174d0a9e26e85dd025a0164123825300920c8408580f7021216d42dc831d09860f5c1bc82a7042e2c9403180ad0b0a15342af88db0832239a0bbc177119a156c45b41eb824207aa2adc38b0cd6308c409875f162e0ec417181d51136156c43e41778bba091c6968321019204242da85f5075205dc4738e53112a0e2c090824d83aa2cfa0bbc66b02ee0e2c6f241778c5a05dc46d41eb936a1e442e3410d87520434018810d007a0ea400e81eb118d043601e801f049a04cc1c285a3003a24fc00e89231296259c2eb840d0219168e09685a2849b1594126801d1296248c30dc24f0bca2382127c01d049d168e335801d127e231c4b3867900b10e1e00e88e0849b007449f88c712ce34b42eb8d65115500f601e824d12e20b065fa8946849b00f416089770142007c269822d044a09342d1813283bf1c5c0e681df070e1cb44da8a0b103631e45c94387870a2144499895b1c0a18c41c385f90ea9168e33b838510a224cc4ad85a312f6204c3af89fd184e03ac6448bba849b00f416089770142134c11488b3003e1bfc126460981b2219a277c853084a13bc44b442583aa0364788424d89ba2144499895b084a225c0ea80d902960ec440987570b46264412644d3803e134c09983850cee26a43968a0b0b47308c4bd44d389ba214c47485a3112e0b5c26945a3871612aa268c4d1098d109642984ee88230e14277813285c32ac417088050d8227f4703403d8582007c01e892b12a6186a01ec2c10142007c01e841111b625041c582da882319ac320842508221822212c6410cd60e2c1c7838d11ae209447181e30aa6287c28985030b4608b41128424807b159401e893b1236236c322c38b0bc900f62d18229045a0894322803c88230f4c1ea88d705f61042322c4dd0cd60e2c1c7838d1dee237446b8825104e2274277887f0c06191458489cf01a119063358c7d129e20440f18704884b109433685fd100a200c51289fd14423b7470244258ef237f441f86bb00a203345d54301844a08b411481d501b20ec43ab899113860c4c584866d0a160c04386403d8cd6180c2ec864516121fe440287ff14161d7c4fe876d0f762e4435186a5075e0f3c31886410aba3814021803d0849191617384991bb1168e30185d91612168c4ec461b91ca26cc16d85e48c130b6c2f288e28bff03d408380168be7327c61c8e568957075406c8abb07610b0625588cf128e25dc2ec897b081a18b45b889bb0f8e1f6440684bb18da0b0445945ef9426042c3f644ab8956007c4a1866b12ea103447289b30242308c40988110e861e642e3ce1116f9156e155882309ba134a277c2ab09a714dc51584d1898a121c07a83d68957028400f81350956007c30188e70be625ba255c8cd09ba239c3018db703aa1f5c44a4465916e2324205c38b02423362203c7910ab50b6e2a98e3e842713bc25584d48283183c38840a1803a259400e82db12d1017631685d70b91007e0a083a9003e049c050805d0bba1fc401c872f1dea084c46688e712f60e2c1ec89b5013e205c4588253048637ac2da82d90bea1ff2109c2130c5a101c47489470716175c20681490eaa260458b88b305b237ac1298d21102d101e3358407071637841ec44078c5a177446d85d7081a353c44e82430b6a17d45848d0f0ff20b644dd8ddf1bd5084e45b88cf11820e2c316866b0bae10340a48dd30eaa094c58b82d905c637ac44d41d98a6a2d3a086c62d1a9e19ac1c282fd18da052470988130ff21d345848df917b20ce419b860909e6084c16186c480bb02841d4801f024e00e402e810d07d625da086c05d0282007c05081d9075200e409383eb12f623a41c583a900722144499895b092e)) (q (ReplayFast.packedGroup 6 0x400f85650c8a05cc18e8135048e259204ec0d9029635dc4098af6812f121c26283f308a501a615584ff09a1000604f80970032104c00f81c701d611940c581d503c605242a9840b026617cc47288dd06b60d7444e863f10fe08a41c7838d01b2382c5c38319013a1cd44f286e10d9a288400080690dfa26140b0817a83ab238c4b6838b02420754421881a831713842f0818b0cd107564d389a50452036445683711121071e00f809f06ae04cc0a4801f012e027c1b78c4106ae04cc1b688e306ee22b20c5c68f169d03ae1d4803102e5031e493894f0c8a238a050cbb501b22fe204fc019012e0ea4359809f003e007452084e10c69027e00c85e1012e0ea435980a109c219a204bc019013e007400f83a9012e176c0ec8967070e2cbc316838b111e17e455f81d50eaa39541da40978032139c04f86ab003e025c0638535144e13144ce80c907b617d407581331dee19dc19188e511ce034e2e980d281d71aac18685e9038d031e04f8097003a007c1d4896712ca2cbc647888f1156130c1ad8132813f025c18680190752062c04f80eb0bc2031c1ba40eb81d60ea400c818b012e0c3404f88e90716139c00f826109de0df2075c0970cd600640c5809f049e1fe45058c7d0bc2159400f826905c2031e1218aa4813f027c4bb80970316134c11488b3044a08b400c88e9071624cc4ad801f09ce13bc21281df0265027e335801f012e0c342b283a9049a027c09983751dee0bf41538c8905220ebc07582df039a1be406387f90e3e26d465f807e839b23944958644818f0bf433586030df21fe40638745141608644ec409f849a079c04f81cc849b19ac63e8953049a202a0e6c2e106b2073421284ab11ca235c412830085c32274451864483cf0e2c4d988dd104a235c0f3817710fe0d6444e4269861a0ea4148837d04c314dc5a7424f97b213fc5a7421995f21a8c1128cb483cf19ac37c880513fa1d7c0ea82e1076e116c1c782e701a1062e00e8969012e0074491894b003e159430d40978316006404b8219119a0764465853509ce007c31685d3116e0e2c19185f902661f6425d81e68433062c0dd80978316025c467866b003e22dc1c588cd174e156c40981330e86046204bc01909ce025c1fb8185063613220d3c2470309025e10c80970266007c12788b306d6225c62b81a70ea9093e00c84e7003e1f5c1278c57112604d444a424f8cee1d543ab8a0b138631b437c89748433025c00c84e707520a443eb8378812f0d5404b82191126225c30782e30ffa21fa04bc353003e07541278097115e180c6db889c849f007c17183b70eaa1d5c50589c3049e0e94474897b0c5a17e2127c66b156226cc61189748317007c0c58133070a0074470830312ce338c5be424d93861be20c5c18b06ae05ca10cc35506a621ea0c5c18b02e60d5400e888e8317007c0ea801d12d223841c583b10eaa282c470838b0c6505261c284f4816705bc5be83ad1b1100f6471842511210066130841b003200f400f8331016605240998149060a168c24482fd11c62df439e880d18da25ba0a4c18b049e05242108121115a171c1218e390cba097a0a4c9810eaa1d745058a210292078c2a98b131b4e25120a4c94112de10342eb814883173bc446440b386621774130841b003200f400f83a90d56137429a8abf1aa6267451384c50c3216c410c813306e6062c2c3858d0a9a128405680b304d2094c33b855f11b6199c47342198d56289c064824d0432112609088668433086446d424d8d6e22dc224887d02420b8c126433184c2006400f833109510c1646088c903c63b8c51d83048c7f106409084210b8e224220cc8b711c6106443f45a38b46236a254cc85049e12a42d1c8c108422502254c1210952108477844a9919225bc40d84119a3e19ea198c41b082200f2191c6ab023219dc4da873d0eaa20343528d290285071e45b88e5038e239a130c03d083606ec00c801f025a098402c824704a627141918133049e2d8c4da875513ee3b9c4484261807a106c0dd8019003e12a409982611282310c0f188130ebe263c6d188a684c306ec33b8c8504c20db411f8abd14260c9408587010fa9098633b8c850662176430382e304c2350c4b744a983760d5c75689c51426091475584890f4906ee0dd84108837168c20d8019007a007c00e88c7095217744708abf05f62df445589b51d7d171e0ea80d9146912a61d4801d0952231c35589650b8e223c35b81330cee1c044b345e9824234d22e3c923129621040a587cd0cf6259a2d1c019007a168c0dd8247138a04cc00e896312ce17a44ff888e8b47168c2e345e986de17967308ad515061fba2e3c41b003a259c49089628b47006401e86ab083600744b289670b4604cc33b87008b470d5c4e28ca50d2e2dcc34a8e970a52030c00985858be20d1a2bac90d09891456309880889eb38f462144a98062231a244c4950aa624f2191c36f0645107600e89628837007449f44198aa6036465384a91aed0c1675e88c8803300f400f8385071604cc00c801d11c2236c10c824f9e0e238a10cc6ab0d6e267477d887f0bea239c44e81d50bae18b41718d4d0c9105a62ec80d90e720c6402887350e6628844d58da70a2a319439240198716236c1bf838b043222dc1c6838f0cfa093c1ae88870912239446e88d7104a238c16b81e30aa6) (ReplayFast.packedGroup 6 0x1332210c677199d107630e861518250ebe3558030827f159435983af0061014602881e1027d106e06c85a68833185c31b441789c2139c737440b8f56281a201cb1513490ff65d7892d1b9500c60188918876f2b5c48443b58a1e19ac2a984a5003204843648c0f073a0e6c0f0879b0f261b843a189a3136e037c0a1435586aa220a1c6c31f01860c721c4c1d71ac508f667488d4813f027c11e8912813f027c1c6890e847b00e411e8917013e243c3018388805700ac0db423d813e243c0818a270071027e01c809f04790ec60518028847b12bc0f88913121208f401c84e906423bb448a423d8192244c48c86d31229027e2578525123212942b28b970bb624e448b89c1019203ec07780ff11061f8428e823d17b216e43ff83db013d0e2648a84e907121ffc3dd81030642132410f83db071a298c489438d820627021c4cb0912310df63b2878086a70aac42d432b8aa6136a012c3030e9a1d0c1958025066d06b61cc8339035a1a920d1c62903450b7e143883105650aa61ac87fb05022cca150c5dd0b6d0a2e2ee840284a3036c2d3416985160d02061c3851176030c11980c9043e0c6439989ab114208dc27b8912818700cc3f080f501860e1445d80c9043e0c644cc87ff02d2245c1be8243122637c448c4169818600cc3f0825104860aa41ad88ed122603241c288bb043e0c644fe80f511060b7c34980c906321cb450580f5110603c4431882d120a305c49c8c7903ae05a448484e105422452128c0c9070a22ec10f831913fa00cc3f080f51106094416f8b4f06a61a4c60b837312710d4e2d884c509ba2fca16fc53506a600a2162c397066e0b1435142a181920c6439989ab13fa163c2e98e1f142e245c29a83891231030e1c288bb0066087c061824304661f8407880f511060e34484886312260324416890b076212fc26e891103ae0b7c48b82a104b90ec648985d9122a0ec448b86031d122cac72543b187d624444908918871b244c06484e100520c6448a89fd0b1e174c3de8a17122e0fac1c440c3870a22ec019821f071a08dc3f080f110c617741d787f101860ec448484e114b22d3c5ea85f10d1618921d8c0c90052245446a862d02420c646c8872c8187087c0648385117600cc1c682370fc203c443180c300520d1c48a88d511da18b418c83950bf21cb21d7c5dd0cd224541d6c02909c2137431689091222175c605438d91420e1445d821f07190e9675c838f937a19ea1c6c0c91226245475c87c113fa190a1c4c54306a6220a1c3c44508a2188a1c2c0f71d310de65478b5686ef14d4262437592721a5215fc6a10d4e0afc6ca4373978224221a9c9110072218c0eb87b3066313fc50343298c023882191c0010d5a2282184c02b07f90c1e08184df02a9027604e82271c0d0c1630a85b4860326643988a0e85cf180c4b242e38ce2272c0d0c9cf0df102ae05581a104cd0b865b28aeb0f510b7e301832885b72ab44e789ca854f178445342a585f60e2213cc2fb1af909a611484391d71027641f8313019a0272130c6711a4d093e1148ed0849b08a4744421984a6016210ac58f1b6905ce0b989a483d7048451a41e781b6279a0f1c8a70c3e1b520efce5b17ad076617d82fd11a5075623584a0839b233441d88e6838f038417e8bbe8317129c25a417d8a2205f20bdc1a51869050e62e830702861baa0bbc0e1175e05ce09089f882df0384607892d1349052e23e8d9a829300740144143842a0cba09ace6110f503ae63e866b12b50346184827515f1031e155889c81670aac3ea409f8f1212e204ecf270d7501a62838ccc80ab003400287ea807b0cac196825704aa2e4a012c2530439007e10f87368033048405940018032178400087f1013e13840128d53003e0fdc779842f00be276c5a7401f80d20e2c01e8055003e108446681210aa62c4c0b78a03130d01a601e8553003e239447388d7104a237402a88b7104e078c00c8001013e00946a9867d09c2007431685d30fc601a420c809d054a150c0a1813305ae1342034c055116e239c647889d0c5a007c2a985d30fc6235c41288dd104e078c012867d0032027c270801d00020dfc77b8bfd00d221fc21484d080d30e341c7855301a21cb439a8a0b1442342433985f6807b0154000809f004a354c00f896f11c62324090838b10361cf440680190002354c471838b12da19f4270801f007a30c463b8543026622b434c82d708ee185c2ff8d8d150d0156000809f004a354c02a801e804b006404f84e10fe2007c2f0802501d6031c0f1813511d201a42a983f7049e10bc401848b192d04d61c582db0842233a063c971018e2322034c8e311d2209c45b88dd104a235c47281e30aa619ac16d81771ace287c77b889d00d221fa075c01f00020156509831d1d56102c56040258032027c27087f10bc200941fb842f169e15f43344025803e159404f8025026a0154075413592ae25ec49788e70c8a2332075c01f0aca00940a4813501d505264a98977039a232a09ac0250032138400f8135119e04846998c770e7a22cc40684ef0b7d03ae474813511c901561c589b3082e23a2012c01900022a0c50981a7063a091456080550fa21fb41c58024813f007400f88e112ce0e2c090809f01d61074059c553016503ae13c8018813f0074470801f03d6027c205841c813f0074491894b11c2))) (q (q (ReplayFast.packedGroup 6 0x14607288cd1b82259c207894501da13fc497884d00a222c4305868909ea00a2028c49501ca23346e0896701da13fc4ab892f109a239c17d8121031e1fe44028803136a27f43688a2115c20cbc188805116ca15b40d982c702f5063e27f8aad0d1223fc2fa818e881f13841c4c5e10cd1035e155884f01ad03b6255897b08b221d407288cd097625f40768dc10aa60e2444a89670cd624bc426840f0d0213d44a284f789c2131a27ac66b0ff2282c68488031442154c5648da70a26140c0f081cf0ee9103e2fa86030c1625d44588b4f081d12ae25586ad097512ae22c84f712ce12ac27081db122a2b4c44a848711fe13d44a244f788b221d407288cd0292038448a848711fe32045b088e68957116443a80e5119a12ac6728966895703b4263445981da11644b384e5098d11662b280e5119a12ec292897b05c6121c47f8ad1112a363c3c28a0b005239c44734301951200e216fc24114f9043e3ba82bf0c9103e61a8869681db039416f896701da03e40878149122a0c04568897a86030b7c4b380f910ea03946e088cc85eb0f2c1e282f50ecd03e616f8967076225ec0768ad7128a0b7c4b385650072121c34b897d11ce23fc1b48553112a09ec2888dc881db0b7c4b3830101ca23342b282e312f6143c0648b890cae19545df40b381da03e4059430181ca0b7c4b388cd10ea052448a86ad08b10b8e356803885bf0b7c47f82e310ea239c674897c85c70b8c4a287f10aca0542171c2df11fe032407288cd060225d425582e312f512ae18080c90956225425d84130d5a13dc43a84e5090913de07288cd03ae0de2255c0e5119a0b7c47f82fd01920c4c3968735141628840ed891506d21ab412e85531866369c1bf8c1c86030b7c47f80c9095613d444a810701ea1f54180897b09760da4215430181ca233417e867106020c4a27ac87503ae12e46d387a7141600a4277c27b11cd12ae16f88ff01fa225427284390bba245452d802911ce25ec108c39504210b7e47380e5119a0b7c45884ab12f6182c06489a509a726643ff84c3961200a2255c4bb090f0d44215444186b6121c34b437982e6239a16fc4bb05be2254064834d12fa0de44bd842b8d5a1a5a1bcc0e5119a2ed419dc80513fa269447342df820e03d4059418f85560d94427818f0a8214bc3ea8a2300de0b7a06bc06d00de1d9c06b432985fa0cea04ec09d06510c1e272866885870bec42a40e581ca12ea13dc677146d051e33884f481cb25f40a3835f11620d8c4bd8361112a0d2c47f88e7072a03944b78465159a2f92072c8e7028e0d2c47f827b06be22c41b1897b06c222544ab892f109a03944b384df058503961ca860b0ce20c0c28e84a5155e27cc5b38b3909522e0c3fc855902b603943a28af901a209dc00189a107ce1662161c203060e040c19e80378642132401b85af08563a5213dc14706c625ec1a588ff06be22c44be88e7072a182c43a83031612092e4c987f883a314a451141478abe07444b7814711620c7418f821f0192134c4b38e73128a08e61bc8c1083a313dc47384d312ce092c2dc8894828f13dc0a3837f125e2134255823912ce036c277897b0ab6147413d86b10c0625f44b78ab71492075c3d4880b07ce375451c850503a109ee11c8967095613bc4bd851d028e156c14884f706fe239c4ab892f109e130c4be8bc5024212940f387670f0a1e2447f89b50e8a1e443ff83031b8a303c4f483370d0e15642c98591058609ec306844089df13dc11c896709561ab426186cf149a1a5429486171445061e65289c50746061c2c28d228473284c11c8be709de0c922adc66b12f913de43a8a731506247c3ea44b98aa600a20a3c4d312ce156c427814710ea12e41df88f7115207cc27b44b9828e21d426989670ab6213c25c87fb10da13de44a84c389ee25f225cc3c3063a051c26989670ab6091411a87d515aa023404284c3040d051e2ad884f18a60bbc25c832501fe03bc0a38aa30fa912ae25588948b731594628878704a1156e269855a8b6f09142d1c10b0649157e52989748ab7259c1e286ad12f6130c4b78525814625f2125cad51cc2092a283c511155113de4b78c5103ae1444205c789081513d669388b089df042c3ea44d3863a0c7c0198a130495130e358897d003a245225dc97d0002245225cc31f14e600cc125ca830fa908e612582390fa912ae56a8be713c231c43ea44a9867227c4340448986b20aa40cc44878d5a1aac01c4439800200a20edc00112f9057e3358bd902be1fe20bdc2fb134a10e40978d2a819b180c78d407f819a076a00dc12101c20bec3c2878f136a1e444fe86d115c20cbc3768315027a04ec0bd82c70036026c4f2807f081a1c646a2447785fa19dc4f444658a2e2a32230c3cb078607fc3b340bb81761aa432c8c2c82b319dc19c8af902b2056c49a402b9d2a1324003802a84232f9440589c3176902ee63a86a880470b140118af906721a8c2f5821101762b0a107c2c500460e545768b6315f21a8c05c820f1731116e07b813887f30fe41f98a848833106445044538c220a7423085a88873008c70244298aca00c42708372884b276437a865b174106ee2ee84251212246446a89150c5a2fcc2eb81bb144e14d4355872f1176032443182fb081a04846c88d7d06ee1da40e283db19621632212c3f714b22a9430980c3129a) (ReplayFast.packedGroup 6 0x5c413808b011202040258045106620f401d81371072178437b84e109d61fbc02a8857076a33a406e4137820204be0078005001a005c42b8921109d04060078005001a0404086811381ca1f82086c4dd0a66111404486b10ac6131423385828203209c41e803b001e001400687ef094a011c27384e9107201540a4882f0d6203b441180e100362d5c5a6884b07b617742d940ed829220bc4138121107201240228833107a00ec2608a6f003e212c40f8ea907c2181c115822307fe153a023c00f001a00143f78827008a011c074882f153a39cc71d80551072177400f884b04023aa406480e101b6087c4118ba50fa503a6007800d000a039600087ce81bb2c147008852816b17144f4403383c20ad2016c0dd1a75007e21c8915005a0434458801f01da25bc05a80c90066259c07288cd0392057c4ba8229047102d607288cd0066259c016801f12de02d429e889501ce13fc21c891501da0cf408685d111ce22c417d81c902be25d411483e10c0e335c54b40b5803e25bc21c8915005a1abc0d080ed0406292c19e8155085a02b40ea86928067007c4b7802d034214d4263801f12de068421c8915005a1abc07682030a6a161c2a6810d1162039446680c9006600a40a3869712ea0d4411488ff05fa0c5c3968a0b09dd00ce0768101003e25bc0d08439122a00b41018535149602d4019833c816b00b400f896f03420dda019c01f12de10e448a86af08ce2434202402d834210e448a80ed003e25bc07288cd125e21344bd802d12ce0734473897d092e0bec335889502be0544029897500561be406480f10ff220143ea8745141627f410683171d3608b4458834d11fe0e5463c842106720cdc315815b1585008e3a28a0b13fa008c4e5402d92f610e448a80ed003e25bc19e85d1005a122c01988ff0ce2044c07482d91702180c05a4113839a10e448a8aaf025e2252074c439122a007c4b780ed040604dc1e480e5119a073421c8915034200cc47f87f9136a20144fe867105fa0dfc3a2833701d222c41b282c9112903a61bf80e5119a0bf40768439122a007c4b78203125e213413982750226032407480d5029e000c08b871911ce170c199411381ca233457a80b582be25d2019c1cd01da007c4b78439122a0cf409b84af01ca23340d08203109e0d3c1a688951162147407380330792156c3b3868311ce02b440282fb153a05544fe8e9b018225d40a681128067122c2e882d916fd00b64bd80ed003e25bc21c8915067a04dc25781a1040616342c584ff0a9a00b4142837f0ab61a0c567897c805b04dc00f896f01da10e448a8203034216342c584f9039a03944278a9d02aa070406081910226152c019802d08e6073c1bd888d079202d415882d30125073e00f896f01da10e448a8203034204dc2c58a9d0382213c0e783c9016a1d9a0e7c439122a213c47b41cd81da10e448a8137003e25bc101884f079623dc10183c507960cf40df826315390686076801f09d225ba0bdc35108c20f1417b876682bf03b400f896f026e13a45204151826e2b5c0764147803e25bc29a80ed09be260a011c023135104be1a78365028e23fa086c01f12de1abc00f896f06ce063c367812e81db21d407288cd021a25ec0ed891501da225406c815f12ce14740a8878f13fa2ebc473415f81ca233400f896f09ba38ec47380290bba269433581a112e903b60ed8915003e25bc7398137109e021c47f80ed12ce137471d85dd1c6103b643a80e511ce03b4014415181ca23340708bd6826f007c4b786b10975043625d801f12de21d407288cd021a259c29a88e7090e23fc0148a2702420e540648866825f074434b410d805221d407288cd01c2255c42688e700362f5c27f848711fe03b61ca81cc816719dc10740518cee008a00fc10d12ce007c4ba80b312f6014443a80ed09fe15941718ad7094a25141f084b30f121eac564897c821b014443a85650072014443a80b312f603b4296853f1446007c4ba84ff0aca039446682e301ae063c4be894511ce22c456482fb1d8a277200fc0b312f6014443a8565003e0b8c2ee8306803f0394059897b00a221d407684ff0aca233417185dd15ae251401488e7029a2b2417d8925003e1eca059c12f016623fc07684ff155a200c5108051021a21d2059c56500a221d405980d7025f14944b340b3928a125405980ed09fe22c430586891006288425c856c821b03b427f856512fa0cbc06bc7f102a102ce25d80e5119a014443a80ed09fe02cc06b821f048625d43018689100a27f4117831081af0bc41a6884f055e0a0462988a50c72086c3b340b385e20d3402888750cfa03b42b28473025e02cc2a48a2f0c4237ac31c84fa81670bc41a681f712c202cc06b810c825f03b423985650546090c12082330c4213ec3ea8137145d014625d80ed09fe01440bd897b12fa2f643fc88030f22288417081e1039e04bc19884130aa60cac0af8426866303b427f832f95922512170c97d066203b2028c05101da13fc07288cd0d5a25ec4be833b17b105ee07288cd01b203840bd418f86ce15ba028c051112a075c07288cd01b20de2028c05112f603b427f80e5119a150c298854512ce288c0a480e1122a0da434a86170c2622c44ba82290ad20c620bdc9670a862252028c4bb01ca23346e0896701da13fc207894500a2225406c81d705c1)) (q (ReplayFast.packedGroup 6 0x1dfc2cb88d90a320b942498684828f13942da84c7106a1894517834f14bd02e6114801d003e1ef44b94003915a072417d832d102e000c4cc87ff028d000e00e8927108a0c441898227044202e40018719005219ac3058b090ff2282c3518c230c62096a0e4c8ad0e76270c0a3c01d0c16130a088c891011207ec1d183a1069e0aac0368111032614ac19f801704822472088c11109fe2244155801d12e619ac044809511c60dfc6628e9d0bfe2324438896305f6051c1c185f5049619fa0a3c2fb019200743358927108a087c18a872d0e6a26644da8a0b139a1ffc1968bcb0d4619fc0d88c830ad50446448808900da0aac0fd834f033a051c6628e9d0bfe0442008c1c910e2004423c40fb82060c7a008c01f039221c40e780111d560c840818963003a03ec448851d001219f40e885dd124a361456b83bb0d6507464b181c910e200744b681f10c0625046de854e839f072443881cf14323a2c00b41cf803e091c4b6801d043e30120e4c01f039e25b40e4896302922444529835f115a007473c889112e619ac3058ea0839f25cc00e866b0392258c0a489111cf222440f3878b1356073c1af8ea10c1e22b20e7c01d1d620c720e4c01f039e25b44b9862d003a180c00089110cd621144a781c906960d7c73d8b091d1204cc45682e505ba1fe411189bb14162bec611842118d209640d9898c83932a0c0e441cf834e073c1ec89c0839f25cc0008911003e2504206801d0cd604b4348813311c60e542eb82191c25007600e8439122100760e981d1003a23244b883630d5a073c334831d0d2a2dcc2d683b3131e072473a41cf83a6074400e88c912e2073c73781db86c61ab434a8b7319a507560e183c4839f074c25f81ce83a70074464892912e1074600e88c912e20d8c73b41cf803a232453a89708393284c00b8eab0b4502be17780ae82b303440ac40bb81120d0a027c3510225009e31783f0803b25c40138963009e24e400e8954809f009c4b18149004e25c4014891112c602ec0e48871039e0d440278132839f258c05d8911039221c40708845129e238c00d81de839325b40e4848702660bf456b89410d2e0d9c1b488ad112208a40738ac516ad07260e48ad7128107264b684ff039222b41b3817b026612941f084b30f0a11dc2c7801e839312941148ad712820f8425984b10f1502ee4888963017613fc0e481331c020d445b98613150e14c444888e301ce07362b48f0c8393258c05d89110392258c0e9801f05fa13fc422894f039a25040e881cf062d074e06480e711220da45a585311d922a1a0e8c4a50cee0bf439687350f2227a44e68295096630642ac8e14839f087c2ee823a8177244424381330d2e07344a086930c2618645438369112219dc17e88e3072a007c206862d0bae02ec2a684fd02ae0ce43a489991e1907362ed8a89039321c4027c8e3072a20ea013c9710052000471280011222009c1f481c9039a21c460d88ad090e04cc17e8845124e253c00f8b4f15a6238c4a08891072a048420680d90bae2b840f5829712621cec0e98255009e1d1c0ac41cd89ca15d418341c992da0004488801f004e0fa460d88ad090e09a409941c182422bb2013c1c1004e1a4c309896d12820004488818f115a0e9400f41c18002244427085e114b5009e0008911031e22b456988911282007c0138871060e000448881c11dae04a44b640279282103447182fb0bc600044888845124e253c06c81211afa074c0e0896d045217542c789dd10ce38ac0138a970e5a0e6c12a83df080d070630985dd0b6612f452d412982521f120d0c9990ffe2c244b94191881a1bb474f854e82f7053c08981ef018d05b60088283055605b20afc0d91e4a2ed20a8c0d908050016002817a829f001417a4147800a122209bc005055104be00283f88227001423040ab800a02aa086c00509a104060028c52810f001404340ed800a2312057c005015d03a600288a881bb00143fd40c7800a223204ec00507ad024e0028a9a811700142274089800a1d9a040c0050125015600288f68097234c063887e80931384264404781b23562022c3570d2d00ee2a686a8801f19ac04e400d8a1e17641f0860316ea044a002c00f000a00343e7800f000a003401d85e10f4a007c0238921002d00ee00f800f000a003402380170f9e3adc01d8055008e0204251804b008a13ac21b403b801e00140068047002e04043e78049008a09ac00f80550102128c413808b0112012c419883d00761fac49087a5086e10cc67484e1081216c40998a571c020ed43f64047801e0034002804709d21fac040808b0112137452b81490fc21ac427387a5094a209c41e803b01da1f7c070801b10561f4400f85dd1b9624943cd821f08bd011e0078005001a03a402a800f000a00347398e3b0f4a177400f87d1080a011c1f587cf0fda131433d86030cd613fc5e14055826e20e409780dd0bea209c0248045107a00ec0078005001a043427484dd00aa1fbc0a4882f0d6203b441180e100362d5c42586190bba214c00f826d0052175c16c8d7e821b003c002800d021a03a607487e0821b04bc0868046826f04bc06e846b08de012c02284e7086104be06e846b08de012c022812f10721784219411387c2143c5778483096503760078005001a03740894101801e0034002811281bb003c002800d0202) (ReplayFast.packedGroup 6 0x14d4001414b89d2000a09fc6b1000504de26e8002822707f400141118d56000a086c6af000503ae273800281c7008c00f40d794022034075895e8047008c071810d12a6177421c890b08fe120423e833d0006257c7518921102224ec3cc80d71c6a252a086c023090211f423d858f0c06174c3e140e381c621ac011800308fe120423e802911ba3a8c09088110f320caa06ac60301a9038e43580e3021a008c23f847d09ba139c4a5893b0292038414a890b1aaa1e6c28e89fd1116272c0438132821b1ac405b40e3816e2374435847f090239cc71d85dd1276174410a8952816f242c000895e8047256c011894b016e03744358149121639cc46e8d5f000503762f0872f060102de011894b08fe24ec06e8953016e21ac46e814b05f6112c3cd40dd890211f423d858f0baa0f846bd40b78046252c23f814b0f3627f42ee814d11ba33cc49240398f2226ec26a86590071008e4ad8023000602dc01440d58b1e1f0a05bc4dd0002242c52d85dd07d5008e4ad8565016e1e9c5058023016e1e9c3c884ff005211fc240847d08f63a9451e40b792b6159406a847f08f615b464a84ff016e037417e813315b2121c44581dd121502de23f847b0ada13fc3968a0b12b61594011c029004631f424380b681bb11fc23d856d192a159406a80e311162b4c06e40e382f20c4a06ec565004503563568022817b138c06a40b78cee23d201cc47d09021722011c4390006008c01c813f122500e601189170c062464335803910c6018c00f88d500062464416890b0c5a174c2a980191aa2344c1cd870e80d724844844063845200c63de801e8047000c48c803910c6008c11e8132804719f400180311232008c2a1842905ae0432011c02311050096490801e804700e4431800301b2075c0b988d4803b1a8c350839b0ed5005e1a6817a80230e54012400785e60bac040400392e6007400388fb00060a4449388450022232400b8023072a238a00bc01d002e224400388fb000610e448882f1155a265c285851f1bf237c42fa896d0486007c0318399072e332c04a82a10bba37ac035830503a5018e17e86711862204c4fe874d139605d419c402385fa19c43fc80231009001e21c89110006001c464823f163d001e05b8017112210e44888003069a0bc447182fb000e21c406c89a50e5a26644da87ff017a025403183c306fe2df2031c01d134a26643ff872d1416249c42289590a16147c6fc80630cd61fca05ec4391222000c1a6801705e200740448207078606d44ac83451be225b431c8dea800f007421c891100060d34178811303de04040ff83b912b20a043358345000e26643ff86f9161225b42fa8243055d001e0018281087224441a682fb002e22441788f0d134a0c444b180c9043e29f4549806b000e2c8c26540b788722444001834d002e2244178801d124e21141e583c112b20dfc044866b11c602540fa896300c6032406c887109ca0682031c66b134a219c396899914161ffc35286a30a161a040d8856a802f000c21c891105e205c41b2806311f6005c08883c0802f000c155836501ba04dc0b2818305be005a031c003087224441b280b701d2000c00e81891192018c10f8243135225b44cc87ff1be225ca031c0bd087224440018365016e038c17882ad00de01b41e580dd05aa099c13285e100c502f621c891100060d9405b82f105a603741e540b7800610e4488836502e202dc46480bd06910626001843912220d941a48171017b2f9c66240b781c621c4001843912220bc400e82fd016e1d243a289990ff22eb44e589a9132e258c064821f037a02f40d5896c816f000c21c891105e202dc0c481bd877206f20c4c01d0312265c3fc8805136a282c4fe89cb13520bf400184390522249c42289590166238a0d5c0e3000610e4488836505e207442ee83c1163609bc0fd80628313000c21c891106ca0bc41e08003087224441b282f10bea2b2c07180dd03f6062405e896c8313090c15782d104ce09942ef8062817b180c00e40b785fa007433880e310e2000c21c891106ca05c4178894f124e03244e582db13321ffc4cb85f508c62b2c05e81df03120adc1598233048609c400b896d066e0ca405b85fd035613cc67d41df800610e45f58910817b118c17e801d0ce205c44a7892706fe0cdc19c85e709e6148405e8d5d11c5038e001843912220d940b882f1003a2bc4071896111920dfc08888fb0ce20bf40de80c91d3a272c119872d13321d1460341bd85fa0074338837f00060d941488927108a077c036897311c6083427f819702ae06f42548339010217d43a482d313322a64157420d85fa19c455682db08861fe44da87451416083a0efc2fd0ce206740c984ff1805074e14782b083a329a400141cf88ae0fbc1be849c8007000c00888c88393177c5a041a183fe14320a3c34b0225000e00188e281ab0fdc0308185046e092404980f1099102e60738a8a80070bec00e88ad0c16000c05c896d0342277205cc01d0c160bec05c84d3062102e6438801d0c160bec10f85dd00522c243fc8805136a27f45d68963030a2c6c6068ec08007000c05c838b005102e600e88ad0c16000c1bf82fb0cfa253c4228911017225b401485dd072a19ac584839d073623ec3fc88050ffe282c4fe801f0c5a31a42ac83110626087c11382210192051c4b184a501aa)))) (q (q (q (ReplayFast.packedGroup 6 0x10343e18db50f8a122c2a689c313c6080a05cc0eb114e0cec09f8213003e175c2068137115612941d4826b103a00a4260889d0cd618b444d8121185e364410582fb01c2157437782570172026a109c8af0c06084a1aac01b1055084e09b88ab094a03ac453833b04d6007c100895d0192036c44d8455063d047e206821309b2352c11d811f1c650b6e2438e0108e60b6a135c26b10b5082630985ab041214b4262432391660c8c45a426b916a007c13585dd115e163c2f088a70ba2000431688a1191607bc09f835511563be41b588b30c0619ac69780d305b22dba1b5c89d0b1e001444f83030cee129432f4355827e052c45788a70bda22cc1a4c173090909ae00f834904d622d41918ad7191509ae1a4801f11660d5445a866b04d622ac27287f106a6154c03086030c5a174c689848b086d09ae45a850f0cd6003430187cb114e19fc12980610ffe09ac3dd8f1e86ab22bc00f88b3069200a41aa8307014622aa1aac0290aa61fc41a98663017a01845cd88ab086e0f6c28784a5091632ba1a9cc8b11690d260a58669027e0cea19ec85b067a22841a88369113e21ec45a80d9113a0e54224433d800222d219dc8b50002228219bc9fd19010cce2ea819e80bb103431686a91022203c3cc87b509aa196402e43319d5e0982197c3c90786044c1bd4035806a0552196c6190c26004a195c23b1c650ca6303819080a326a402889ca8643015c5ed431185fa1b2a0bcc1ef02f20552182c92112f10c06773889885eb0184275815285e73adc3e741618dfa058207fc36314e60ecc3e9814501fe07a2177c4ad024a135a14bc2971a110b36430885906a60b32175c34b14a50b8e171834b06a90b8e68a88ec82030bbc08042d5858a0c720e4c24903910b463288570858b0d5c1b188ec827b231c42e88c11b16232a09dc91707ba2c7c480409b8276026c09e42b187f621fa14ec14b0cd109de307827685330bc42ee8243055e18e41334265827e0ac2053c34d029e0bc45e38089014e02a4156863904c909de114842484e704dc263405580aa0bdc0b180ba845705cc34941cf886e119c21a40678a9a122c1014023856a238401182470bba130458f81e5158e00a416a88f8806307d40da8808804710e4487803112d20d8c01188f905c60b82011c0290872243c01882c512d20d8c4b281cf066a179403382d907860f2c0dc802317e2081a011c06705b20f0c1bf82d111560b942f2888f003e174c303884112462384181822b0f6e16a40f2893f07ca19ec011874d0f9908ae4c9886e81331ddc50a8c3080cf19dc00f862d05a222ac2f2888f0ba6181c42089230132192c3ec87e50fb6282c39387b905320a74229827704e6019c1154099803e18b42e982d11156181c04c87e50c9107962f080eb0cd1026633b801f0c5a0b4445586071082248c3938299053a09dc139845d01320794505822b84561c94634422b9082248c16f837f0ed61aa20f2c6070f6e37fa0e7c439121e00c44b4836303c900c64b282d11156181c4b5866b006223e413087f90ffe26ec50587bb003e163c2e9862d0f7a35fc5b88c690b42341c11582e5082a154c0e7403192d610e44878965163e087c01842e385a225a46fd818714990b861e183c509e201520aec15b02ba0a8216fc3c3078a07cc02a42db8c46114410742d78bea1a5215bc1b9056d0b56674886e85a310e4118890e859307cc0fc8080858b25a41b18400857f19c44e842b785a6020215ac96b0002243a158c34d029e0f0c0fc8088816f07d40da80b683d30d8c19241778c2e1b1a0acc2fd06261cb44da839316c22df40bb89fb0722026e04d81e88047008c0ac400f8046003a155c0230769006e011801a8553008c15f42a18046268201ec02300790a5e0118d94851f008c29d428580461d3a13ac0230b3d09c6011872884df008c61442698046365a131c0231c0907a601181e884b7008c656424b804628c211dc0230e0d08be011877c83ab008c37440e580461b02071c0230b2d035e011878c81ab1ab41d740b79826004c00a800b01c901f60a4807d01e604143f0836b17cd01f60a488a08073091c53240238072252c252802312b611fc240847d005219ac6174039807201f449d8025005101f6011895b01c6230c03e886b0206138423f84810052131c3358ea309fe2cb203ec02308fe11f446e812101ae136a01cc039027e02da01cc07700fa254c01c801e80fb01dc4a9807b8ba6007a03bc137148100e6011895b090211f423d80d48047007c03b81d500721e9c01188c308fe11ec4af8001121615b435684ff149901de117894b003e008c461843f087a10ec03e807b00ee174c65d8247138a257c47a86770ca508be00f8023118610fc21e843b00fa01ec03b85d70ba624ec0d38cba83ab10e400f80231186242c086836308fe11f418f8a4d019213fc0b98d551295074634b81f503a207542b1403988fe11f401c422182e61a5a087ccbd021d086e33b82c4835b19dc0d6421980821c4a10ac5650d65081e2b28206841f15942a3420d8aca128a001c58b000508162c380028407160c00141fd8b1a000a0fcc205000507ce0f9800283eb14a400141ef8406000a0efc57d000507762c0800283a7127c00141d18af2000a0dec57b000506d629c8002835714dc001418983f2000a0bdc53d000505e626f800282e7) (ReplayFast.packedGroup 6 0x7a043c8d1000222ec067813f0f26268c06f88cf03ce021c43e40df91a2000445d813f019a37ec24381f502f6311443e88cb01b62d5a067c0cd11a2000445d88bd1042154c1558c0f119e1e4424387a71d9d03364688001117622f441088c1027a033c27080eb10ba231c2a980cd119622dc1558121181e233c523879b0da21d0c1288aed10fa04cc07c8ebb1bf5033645b88d1000222ec06f88cf0286291c09e88c109c2231c07580cd0ce619d42528553019e217445e88210242303c3cd87930f221b444d187a709660f9c11d80190066096a0a1c13d1182138446384a501d623442a980cf10ba22f441088b70242303c3cd87930f222804368874313461e9c40680191926342401982cb073a096c31581d5049609bc0ae818b07da050a06fc13d1182138446380cf10ba03ac468866b0c0633d2067c8c109d604f2066c4ff0a220b1a034c3e1094a268c3dc8b57096601a406680df019e1464147424d85120932153c14b04b10a2646782a7029604dc42e88c7051205ec43e80db05ad0a261538137118e052c42e8289119e0b3c16bc201003d0b3e06d82c795a221f2153c59b04b10a961a6803880cf19ac3ff87dd101a19fc32386a109fe019a12cc2a504b204fc12642a5919604f401480011176007c15285ed119d0a9646584131db609dc33d83490f8a2ca446342898872291a12cc8d1003e248409ec13d049b10e445d419f8bea181c058cbb9007100d621b8a7b086a02c401a413d803e067c468862d0752291c335813f116e154c684824d0fe2204c405881111721d0c4d18799072a03fc09e8d8910b909360cf88d10c5a0ea4523866b027e22dc4608d090fe2204c4058811101e1d0c4d187b90f3228843da85e1049a180c70f8afb16be3542126c13f11a2154c1d48a471182232c09e885d1b12303c4ef837f118e21f45a78a59069e297c68e413d918204b45cd8db90279067e1c488c082830f141e58bf1037e0b3c04040ff8c0619c41d4858f0ba603fc37c87f9100226ec50587c9005218b43518c790b9a0e6407440ff8ba6163c301867101fe18b40cf8331028239ec6dd8d0710420b1c1ca839904460294072c0e504b103fe338824d11a102ce44980b301fe225c144813f03ca222400f85ed00510a2605980ff112e224c44c86710df21fe45058be5072a21fa0a2ca83028903fe1d486ad076632740a280230d2a03fc42c86ad003e224c2fa828903ca222443f819182420642144c6ad149a0ecc1d48c9d028a11cc107898f070d02ce44980b3005109de2fa86070d2a097e1b38038816721f4059889704ee007c17e86770b1e1ab433d87c50f721bac75c84a50072223c1b3825e84ef1ab444480dd03ca21640148ce910fd02ce43e807b0c06265c40289fd0ff2282c3a289b505fa221440c827713520c4c44c80b310fd09ae1ca8330828b284c0a285a30fa5097e34b818f04bd09761a683671201095e1ab8220843315445ee415d8a0212ca068c677067203440ae40118cee0042101cc7711a9025e2708096830300e4101890f06d219f47228023003e238446382fb15e6259434b81810d2a14c428a42038072080c10c836906de22ec1ae88ed05fa04dc0dd8213122508661b48bcc84272bcc00f420384061ab4569420b8f9237a2101c20300722db445d820b1226150c12e8495099e007a105c5430d2e198c0dd4203822228a2080c2f7011100160808004838f159c323415f86960b8209ac5a1135a2692072c71501c903b605989a881d3192432380a504e102e6086822080ab01fc10c82ff0cdd00e6074820300aa02e410a8039198e1b6c0748055040602e410a8039198e04d201cc03904d602e40eb80e91166145c45a8577100500e605c80e91166145c02a8203042a22d43358bb70cfe04cc3018039163d015644e80e9116602e4135889b0676015445a815f10f5015644d80b9038e03a4459889d04d602e440e8055041622aa02ac8b5113a02e413584e1171a0064674837f02660d3c443834100aa1ec414480ec8417006c6f942098cd628746a842038406229c2f0866909c222ac07488b3017209ac451881d113a0aac45a4203882602e40e3c353003d03a619d867d064602e413581c7115e03a444d8363040621ec00f83b3063e0824455820b114e178452d81db082e1a5a105c3631d661e2c4d582d70a9d0826509810b0f61080e074889b02e20d8c1d98e6119e103a644e820310f619f4191836901d222d41bf80b9003209aa101c26b01b20a9405c41c78cfa0c8c05c826b038e21ec0eb8029113a295444d812101b228d41bf83950266121c1a88e0117c608220e3c3690d2a1a5c29882088173007c05c88b3067604fc1d4826b040604dc45584a50416380444f83750d260d8c27f81c71135082e44e85f5040604dc45580eb114e0cec09f826b0242372c0c8879b115e13044fe8baf1135080e19d813f04d622740148121041617d410188af042622ac0c881e5114d084e05c88b3067604fc135812d02e60884526833d1135080e19d80b9116604fc44e8029041609ac10481f5090e293444f889b072a20ec455820314b5082e05c88b3067604fc1d4826b045638041ba88ab113e0d8c1ca883b1135082630986e68407186410440b9867604fc05c8669054e0cec09f80b90cd2174413585dd003e22bc301858f00522274335862d0cf6)) (q (ReplayFast.packedGroup 6 0x21fc1808a8900662162004c5dd027e0794520813716f224940048308865b0614196888e830b08dc0c28300865b028c44c4237846e092621c8882846f091c03485dd10320ea444c82370266092444b8a5b10fe0cb40a5813710b20564447432d803e18b452d86771dce342454484e11026216419b888e84930cb444c40498412087c0244237846e09243e982090002220c0b58897065b0d5c43f416b9c020d440b5832c86af091c03482fb0412087c335804886ab04fc52043538cd63a12191c97705e325940518978852b063c5ac415981c20562136c21f045229fc0344255802201a211fcc2b0f7e1dc43db879107c2103431384a5052a052c20f85670bf508f66fb826c836312941aa415b9abe21ca0a9cdff0b961edc16c8a0b191a0f0a0a3c2a7079503de2058bd681a724243568946802308fc12a8010816f075c5038d0d0b4d004617884390022062c052c13300fb08f448c401184620042033c6030cd2174400f831d0c5a087c03387bb1c3d004621c88d5002210e405b891900fa245c301866b120a062c0f289090bb2007c12a862d026610840a983031026391c06980990e8602941f2803c816f004405b81230197079426040b7828e0c7c00881e50022051c11f82df054e0f2c1648b2515c501f60d88697016e0abc1ba4011819610e409f88d5022204fc48b89190646054c1a9807d056a03dc08583850fc20044409815a80fb2abc03e888286a704fc0a989190ff2282c0adcc31003d00e60ad8038869b29b401c4243848600e2026c04d007108c6118803886430c8401c429185220e1a16dc29105b50cbe148832e83030a440c0425d84ba00e20bbc17700710cf670e803884cb099401c40a7814e00e200bc017007105b60b68038800f001c01c41878522061a0c7c18f00710cee2208038829f053c01c432b883a00e2193c29108e90c8e5388038862b29f401c40ab815600e2185c8df00710be65fb803885ef2ff401c416b852205aa178caab00710bb65e3803885c31fdc01c42d7914a00e2063c0c700710b3e5e7803885972cd401c42c78d3600e2036c06d00710ace1768038850f0a1c01c42af8c2e00e2151c2a300710ab6148862280df01bc01c4283850600e2155c37100710a9e178803880eb0a4403a429985220be214bc2b3007101c60388038851f187401c428b8c3e00e2144c2af00710a061ad80388483090401c4233846600e211fc23f007109d61b2803884df0d6401c414786be00e2080c34b028e0404170415b86ca2582065c255026502fe185815b019612b405f879b09b1098e0a58003040a11a425042559a5a00e2094c12915f504ee1408038809f14442a9813a800b001402740bd8bbe02f2126c2ad0071054e1c08ae48183054c06081548473008c46342278d5a09320d8c36d0071049660c82a081af0934088825501d604dc11c887301ae1a4c0da828a81af044411c887304c60d44430836310ba095409b886f06d221646b68367007203ac43486190c261994276885f094a035c396878515ce12dc10f83db16f1035e00f840d0bae0bf425288150f2226ec26c812501ae12dc3c7878b0f1227f43b78ae7083e089c24787910e8a129440a8865003e103414a815d09b206c419580d1072a217a11cc11104de08e460d8038847309bc12a813701d621a4088886f149a1a5c42e8369045221646b6823884df095409b886f01d621a41f084a5022213fc25982770f1626ac12cc54f003d095600f811104b21a5c088825904c621cc42f817b02e6095442c886f031e00e4137885d10f229d406486d303ca21a2137c2fb1ada1b2a131c6971d92095212cc11106d20d8c1a8836710b221744308039003e09641888a4110e509660648d6d02e6131a12ac1f5036a1992128cc870071093621c88628487177c1218828849707d45f041ff85c60c7a091c979022b0004489404d86fe0e541e1834d026501263058d04806b1fc4474893310a204fc4bf89210aa6251c01a808710ee04840198d0312d21bbc2708ef307ee01344fa8048806700641cd839d0242154c3168c0f1a06280437787a7101a324c0198296810f17842758b9b00c20fd421b820d03fe09fc09181a0806b251c2f08977022a25a404384eb00c200d40e7c437039e0832043c8e910ee021c0f0cce9026504564a381e1022a21da0f0c4e10bc22e6c03083f3086e08340ff827f01e2068209dc6dd1b1d021e2a9893310a223a46078795021e021c3818896821f03842a984a50032048460782fb00362d841ce8d5b0f2e280418a84b7192209d463181e10f9220342ce810e822b251c2f0897712662144270801f0cd223a409f8ce9003204842a98133073a0e6c08a8d0304aa0c9c377872d0f4e00cc09d8069005a098a09dc3a90696284c09d422f8cd2139456b83b1127d0826121803883ab180c104418b813e218a0aec5950a45050e2aa8ee4819f154c50589bb0c5a163c5898d0318d2086401381af0cee08bc3a8839e819b0c0c1ca8af880ef143c7244069803e050c06688d11042057442e80771196093412c8137118e19ec03487c480ef234400088bb028604fc0678077118d033e0ae885d019a234431688b71b9628044068421019d057646880011176050c09f82a7029629020a1c0cd08263bc4468413d9bd2007a07cc2990071037e287867e819f04cc06680871b96) (ReplayFast.packedGroup 6 0x9c201ac0290072007c03180350bc20092031c4eb004900d60008917006a19a201cc029003a000c01b80690002018c48b8039027e005c09982fd0cee052c33485d103de24cc42882a703ca007c47482cb07960f2402689470b1e18b41318cd507c215340e180e70d52020454b881310160ae411682250e9a1ee466e80cd0a9e179c5614063807200a400e8003006e018c09f8017026603fc00f4063805200740018039006e01a400088d5000600a46f8880513fa052c00e82fb00c617840308077043e08cc12083170126039c03380c080ef361416c8e7b003d018e01480031be21ffc3018003003a1eec014800104b2242201cc003005200e400e803700c601a2033c189016500e600f80290002245c0a5813f0cd21744001801d006e01a4114823f007100de000812d0022062c3038037029607bc09f801f00ce2b5c2c4894680cf18b409f86690ba20044033834b1cda04cc16c8b6f0661017614985570755016e3168090806f166c25780a303e20b02001c01d0052000c275814b006e004402d801f0c5a01740128d090c1601dc405405b8006052c275805b0006049c01b86ad09d6130202ec0290cd6009201bc0690006052c275803700b7250c182801e806f052c014801d024e13ac257801f0c5a17740a681a905f6198c492821f0412016c00281330cee342401b881302ae27f418b80c901ce02cc0fb83691ac20c9a02dc14b09d624841178946806f0bec33b8d09072a30044094003803a12bc0148001000600dc09185db00b62b5c10a87f1029a018421b81df03ba06f40e982f5018204ac06287e1011a13f4507821705320caa02dc5db013e22ec06a8ac6806f000c01b8049827e079201dc25f031e090c1258696806f000c01b801d095e037419140378fe2021a001c01f005200dc01d866b003a18b40248001122604fc5278943094a1034617854d0005015e02d80c104fd0126014801d0cd612bc0008355013e235445d82fb0bba0534024892480a704fc0f7800384c6000c04180ad1b5100ee00f801d006e00a4287863b094a154c0c28789140226dc4088b010192288408b82d0806f00dc0298057003e297401d405780a600a40ca801e80a700dc08880531482048a029c037022200a40f7801f000a2904099894311ca19dc1ca805d0a9a098c5f88b20806f00a4000891712ee0d541608028804b24844a3401d803a00a4000802512d23914487801f01ba24fc490814b03de29044b2867b0f8a1ee407e802b854e097c1e54025803a00a400084e5004a245c0dd801f01ba0654272811106910096014801d006e00940158057003e03ec56b82a7128e0f2c49081ee80571394356801f01721a5c34a852d01ba29040298005005604cc078810306160bca012c029003a00dc012825f06a204cc081c4e5003e1ab406e8a4100560d24064831100770c144a140258052007401b84e5003e23a4316805704ba19dc1ca80fb060e2b5c5208d25128e00ac012867b01e207bc3e3827f101a00ec13140fb803e007401a4057803e00d400f830715ae34941d28946806f1394000812d00d200440c580fb0206015c01b83630266007c4e088e912ee31641ca86070ba6055404c83bd092a00e656b8946803b00a400e84eb09ca0aec0a5401d8052000401c890f00520004335801d1226180c6f887f90ffe20044dd8a0b0f761f24000809f117620b400f862d0b1e174c6348c231d72009c05ec1b301d100760148001105a2414335801f0bba02f446a862d1212175c20680751612341c3fc8499091e26ec50581a3003901d62fa860b041216d201cc029007219ac09f81ef00ea007c0298ad714823a54078827f04c61534634880b13861a0c27f84c51da607f203ac039006e0c3409f802915ae290400f893f12ca03fc2c781330666099201bc13f0cd201a411c8103006e05e201cc075007205120cac00100d500e60148001003e00e433481c70bba244a0a2c07500520004011890f028a04cc520801f01fe25920a2c001121e005c3058b090ffe1eec07ec2391482007c75c896480eb19f4014821500ea03f40998145003e1fc40438ecc828b00040a288e1108219ac4b282e71be21fe43ff88011376282c3dd87c9003e18b42e9858f18d23ae44c4855701d10516034834b080103f601480750cfa085407e80690022100400f836111c218b405984210a2e2b3454640fd805201d415d80750cfa0854186801f005223841ca80ff066205144b240758cfa00e410a4057869603ea01cc029003e00e45ec87f91416061201cc4ff0a2e0c044f680b301fa07dc71481a1036e04ac0628057037e065401c847100e9071e316866b0c06163c2e981d50b421edc3dd8a0b0ffe1f7435081c70cfd07561ed81d5060313fc28b84cd01fa02ca127c2750165092633080b2835706ac0594113822602ca121c1b50679046643b8119120108de086822a830b19ac6684145854e090a059c249003e061444980b3110208dc1328607005204fc0f28889075219ec3e287b9049e153c0348145111d09961538264846f08dc180414585c6051211bc01f030a224c11b86030bc22264335862d06a6342416c880b101e1ee43da8dff137e2bea11bc5e1030a02cc44088851032225c52d86ad000a00a4270801f10b221fc019888e830b221440c85dd046e092444c8009030a0cb44478897003e))) (q (q (ReplayFast.packedGroup 6 0x17b473d8dbb0f7a242416c8253043e1784133408f84c2119401ac03503fd01f600f801b075a0ad2035c01b056a00a400f80b700fa1384035407d803e006c15a81bb005202dc05288bb122623540028863012a08a431680fb00fa00642f088ed06fe023c14083430682033c08b82e0816f007c05288bb00360ad409b8173022206ec48985d30b1e1314263822b11aa0f6c06485f502690296014801b056a02940dd84e106e604da052c01b056a02dc088818b0052029446a40b7816e242400d82b511aa062c01481e5014b33a405240b79226062c014801b056a007c490867b04ae1f34476874303822352058c12d0d2d0296162838c812b080c052858f0ba623540588c1700360ad400288631242154c09089091a061bbc3db80951bfe04b45d840b180360ad43478a16814b0014431858f0ba602dc20c80b1014902de00d82b50a5a285a047c01b056a1384047800510c6006c15a8029098e154c46a80c90242169c04dcd030ddd023e04784ff00360ad427086690052085446a80050d1e218c18e80b701b222ea047c7f100360ad427080c309920f6c10f84ff0136244c2e9808f086e03ac2d487bf1442018443181d7025f281c01440eb87b6087c489858f0ba6180c3038917002222ec2d287c10da2025606e88d50836218a047c01b056a138406184c908da0f6c10f809b1226163c2e98905105a122c1068095011e18142d287b70f7e1eec4dd8a0b14421f743278603122e22fc29684ff025e178c3b9857303960aa4014408f811e16a204dc01b056a176c1fb84e1154a030c264401b91aa006c48481311226026c45d882d0362058a00dc029003604c4489809b1176241441680eb122e0374431810f11a903ae00d809b117619f410a8ad71b82218a00dc09b117603ac46a800510c6178441684a500362d341ed87f1089a10d2098c131000a218c00f809b1176059448b811103ca23541fe890882cb059401485dd02cf01d45844165813622ec0028863100a27f45d788d482630014431801f120a20b4098802882c70014431409b803e00a404d818b120a20b4098c03311a9026e04d818b002200a40f288d50222245c305866b1d4209ac0ff82e301e63a6418e409b813600a2065c6070a9e1efc3b883e10bae103410083290262108a04dc9090316004446a809b1226181c0c8409b83162354484809f0982091c02c831d04a6026c24a8215193a0b142838daf16c5026e0088111122e182c58487f91416032c4ac866b184631a40d9818b0ffe1e2440286d11382235406481e702420e6c04d411f881a1e444dd81a3023d05860b8820682b305c4107407382e201ca059c193016505560cc80b282a7065c059414f855602ca0a6c17b0165052e0f680b280db01b40594149831a02ca037c06f0165041e08380b2820b0414059414583f602ca0a0c1f7016504b62a180b282570d3c059412986d202ca093c361016503d607a80b281e703cc059407180e202ca092c5410165046e2a280b2822f059c059410982c602ca081c183016504060b280b28137313c04d40ff86a2061a07ec14902b100ee086803a817f046c05f40fb832a00a2078cec7056903be152814e81db097c66a40d588723912067c53f06790146505874505fa014201fc03f00822ea441240c584de02ca060c91f01820c9411a8a730fa1030648f80ef15061f42056c0d901c2060405940a3833a02ca049c3030efd02360598275032d021e0b0825a81072fb405940798a6202ca03bc52f0165019e17d80ed1395018e09088e080a723f40e088e4806305cc0184007800e0904126403984820c5201ac109016500761ca8331003d001600f803500520004096803902960444002801d00d2062c1b181ef03a2050417a8052803b0014099803500720444001801d0052018c033817b0166039c03b81ef0055019e014801d000600d401c80050266018c08880670d2e0aac05980e700ef000436983b680cf04440a581ef04be074410240638b1e3ae43db84a508ed001601a8039022200a40018001066a067c03180670f6e1f044dd89fd000a121c33d83b6800b000c03b80690452044400e8029000205ec05980e7062e0bec00288d480ef04440148001025a04040c540679bfe087c11482d500d1018e088833b016207d400b8418807300a431680030ba6163c01a801d0b3612bc00080370ce619dc33a8133007201a406a819f00c60cec27f8067045a089403b87c51376268c3dc87d9079e16843bb864907ce126c11d872b05d201e40924077800600a4000801d095e166c01a80370cee04cc01c80690ce619d406a819f00c60cec27f86550ba618b414d858f0b9a019c112822d0aa635ac1f382a118321e143c882ef019d019e31685d30b1e37fc2e587b70f7e1eec4dd8a0b14421f742e6829b117e1ddc2e0849b0922155c13481a50ae1018e31685d31d7204a461b84cf0f6e010416e82e509221e444dd8a0b16e20a6c2dd85c104d206bc5804039825a00440c58e6b05b500de000812d006e01a4008818b06c6181c356826d02a500de2c784af00020354668880b101a268c3dc8eb9094a363c3bf80b305fa0aac0998697033e13fc6ff830f096900d6001801d0052000401b8069007200d4335860301be1fe43ff88011376282c3dd87c9003e163c2e9862d1d7217346348c230eee19242ab80270936) (ReplayFast.packedGroup 6 0x6c038894701a624fc00f8083026601140af40c580d2031403888db003e000c11480290c0e0e3c6ff40c5818a01a206bc851015e06c401040d18052000400d80c1827e0534094869680f701ec001407384fa132a038c0730052000400d80490052000400d8071003e138400280d10bc2296c060887703c223a2068c0290006174c316860701a201a2038c07100e7007c014866b00061be440087c90ffe1eec3fc8a0b1376000400d86070c5a163c2e98e891cf631a42e68d0705363b2c2d082e50526115c37187250091008e06a802280e300a4000801b0092007c01480710002006c0398069000a03b44b48a1b10ed01ce0148073000503461148eb90f6e282c37a8d08810700a41ca808281930fb41f380d08107000c2c78303005219dc618880b094a1baa038c0290002006c038804880ef000c01486071c0501c601480770cd6000c000801b019201c40418068819300a403b80030002006c30380c9024e001454180d70562038c674813303fe2c7c0798e9681c719ac06f87f90ffe200c3c88789144233aa064c0290cd6000c0348071845201c202ec02910021f243ff87bb0ff2282c4dd866b0006181c316858f0ba6387c63489890c92191c10c805c80ef00a4000801b009201dc01480690006007c039c4cf0c5a163c2e98f3700e63ae203bc0290002006c0938a83019200a4000801b0d5a01da06bc29f063d03260cd831e818b000c17d821280e7126c24887b705ba1e444dd8a0b0b9a0a6c13485531a1201cc15440c1869602ec18f40bd87960f0c0a28088815f04fc14e408d80f2202203fc14b01d501de1b18b7313360ab41d98a7501e60414045407590d2364c46d40738caa050a038ce89003d01b6002887680b3087c6c288da80a7044c1e4404d8ce226443a389c313960ce434380c902ae05d427f808c8077044c12783c68043035c43b400380a600ec4bb80bd119601340148bb5100a1c244fe892b1092000c43980a103ae036403f8a790626008417f80c10d690136026802911ca014c05e88cb000a01b402c8872809b23940148115054e014c05e88cb027e0134002887302421822029c071007625dc014866b00a601b43fc8a0b19a2007a038c02911ca014c03881ab017a232c036880513fa2694064827280e302f4465800510e6014c01488e505f625945d689990ffe01b601d8e8312ed014e21c800510e6014c07188fc80a701cc489824f00a60ee41df8145029603ec0404053818a027c47280af018a244c127807100a601d4036815302d2045c5f040539226093c062807100ee2f841438053068a042406383c080a70014439802900a60dfc00c407381fa23f44898073028203ba07ec91300e605140a58081018e093c04480fb82760d14080810300720b3c3e8407380e623f400280ef90e6038e014805319d22392062c03b12ee0bc4029407580ea02be07a81070fa101b6127806d011101d606281530146040407d406d80da01d405181170202041c0b687d080e703bc489405380a600a409f811480a701cc09188fd022623940578005026e06ac43982050a9a00a413d8a0500a502be4b288e5017a232c424800501fa21ca039c43904ca244a01dc1230d5a239405e88cb00760d4447e82fd00e6000c4398527025100ee472803b11fa02f44658073000621cc07189650d2e04b406c81d703d60e54014403b80e6000c43980e312ca044401d8291075202f4465806b049211cc06c81d717c207ac2f8837f078a0f0c057834481c723940398003017a056c4654073800621cc00f80bd119607944a1807312ca0ff447240bf881a02fc17e84a50bae2eb45df872d0e6a142428d811f08ee273407183e314ed01ce09b83488077044412f82af05162f846b9803b00e61a5c4b280a701fe23f2053c25f014e0a8c27d4111800a1a4c27f86950222259409480bd119621cc06c81cd11c904464398e0111fa08dc4728ce9005103fe05e88cb05fa2152022c04501fe37ea038c12500e2028a07dc06f0fa103ae0a28080819f0f0c1e282b3059102f600880cf12ee10e448980bd069623f4014801d11c90306232851703ae200c510812e817b004406789770c160304541887301f602f43e8832502160414075896481f703044398011019e25dc3058a13063e259407980eb894a39a2067c43912260d8c1d980cf142602f43e8810b03d1033e21c891301d6033c076c6ad06c60044526869516e60a440ac40eb8872244c1b18a75063a03cc05e40cf8872244c3568363019e053434b40cf8872244c35683630442008c002887301b6030c1bf801f03ca250c4728dcb0f2628044d1880d0d2e13fc5ca8c230051030e1b186ad05bd02f612282350fa101ce34a869716e60abc03c8be0805f0a5c144802f00e502ee1a580b7950617ba04ac0ed00da01bc04482f70fda040405d407d82021fb2035c48700d501d6036815480b320144fe8d928037007c0028863012a244c05e806b122e016445d807d00360ad446a85dd005202dc03a8150817b032404a891300d6245c02c88bb0bba23544d289990ffe059c01440b78afe131c07d81aa812b0254014405f886a10bc02f820c814b18b43fc88011376282c3e4898918d202f4611409f818a0a0c0b68117068d016600d82b5013e062c46a801f014a244c0d380591212094c2b040a58052007c04ac06b122e)) (q (ReplayFast.packedGroup 6 0xbe528800080572954000402794a60002011c613000100761478000802316f4000400d848e0002005c3f50001001e1fb80008007176c000c029003a00dc02880011246000c356825f007235cc0c780150016009a001c001000a0042000c02b001a00bc034801f00020174003800311d1001e0148051003a1ab412f82950045000e0018007005600a45da804b0141000600f802f00d200a40288005003a0004356825f1ae6063c01c80310cc900e60148051003a0a2c29f82c68003000c2e980290056163c0008007003a00c403680650cd62ed430180a4806300a40158007005b154c20d81210135001e0148051006e00740148003000e0f44491802d1266180c00f85d316e226f41e7402d849e04b4215402780260f32008c01d002201a446b82fb10ca00a41ea83d307a224cc33586eb0f26262a011c6ad00b1001e0038067003a093c013802302ee1ab46b9402380de001c033801d004601ec01385f5002201a400f8029072a0bf4015800318620264409849b13fa1d0c016803c804f001c00e8067025a093c34c4023825a0ea40358132800f01bc01580290062008c47481e1003a0a9c1278095017a0b3c01d8007029605141dc8081027600e403e8344800f0074153824f059e01141e080b3051a0e8c080833f000e022a011c003003a01bc018801100d200a40118603003e009c46989970f7a012e6dd8e7b100a08b415e89fd00a9009e00e82a7049e0cd405e804b004e01c40a581450772020409d83450206040401c87e880e3000c30180290cd600741278045078213fc1bf8de30cfd008e00e801100d20ea400f80030b1e174c011803f1a3e1732011c0290006174c301858f0cd600740114045803a011405184e100e501be037801f075200c4002887710be00ac014866b000620542c7801d0c06174c052867f132e13fc166892109ee21a2037c01d049e019c00282270161019e33e8037003a0354078818f00690196002881480bb001442f4037895e00c6006802b803a00a401b8001003600ac09f805d12d203c40c7803080bb00ac01b801d002201a401480010036210400182e70092099449f88f90bb20bf44cb87f910021d1450587c9043606b4074862d003d00ae00280290002006c00e802b00b7093c089813f028d00ae0148001003600741328133000600ac28e802f00d2039c30182be805f0074008402b8052000c000801b003a008412a8c810e6a2734017802b01b601245ab8946805f0074014800100360954640873313561cd436680db000607140f982c903f2031c02d825f00ba13fc0da817f00ca019c017824d0bea087c6ff801e80cf00a4000801b021a007412f82d3019d017600180290002006c00e825500b6097c086869680b7012469b894701ae23a202cc2c71ae605da022c09f008900de014803700a3000400d4037809200da022c0a3099a054c0378101013900de00280368057043401540378052000400e80370036011412f80b8808b007413281330052000c4a388e9003e0e542088118807703d408387ec806f007400d8011003a0a9c01480031be21fe440289fd04ca01a44da803f14161d14014801d03b204cc31e831300ce014442f837f027e036401d402781ea041c3f4400d801a0ec4470800d0762007c014801d1082000c301866b0002163c2e98023814a1be2006c01f001a008c4b4887711d200740088069005224cc428810f0005008e01480010036007400186ad05da00ac0c781c50372008c07884ff006a05840138b650f5a1f2413b8de8804f00a40008026806b046c04640238052000400d801d0d5a0bb401581b90c5a000c0118161010a0e9c013819f092a0242013c01d0d5a00ac054808505da06e4153823d074e1784700806b014e078a011c01d0d5a00ac176837f04be000c2e9858f00520a9c05e814502660adc618880b0f720be40a48696802f020409d8344801b007c00b80030c0600a4000801d0cd6163c2e9800d108223840528b08801b000c2e9858f0c06006c00e82a7005219ac287800d01be1f2c3ff80410f76029402c8e1e802f007c00b89210051005e0118017003d008e4b480dd127d005e00e80290002006c0018023128e034c01b80171e1d008e27580610052000400d801d054e178419087f114f5007601480010036000c06280230cd6007409f801f0b1e174c03b89bb1416173457d8c2318d20dfc01381b302be04cc7448e7b04d6088c17280e4803b00a40118003018a00040388607008a023c40087c9003a04f446d401d8006008c01480c50002011404788010f9201c4303813d00020014434801d1b9e00d2022c023000601142ec8495003e00a433580030c0e3772022c071127e236c00186070052008c33580df00e2246c41b805d003d008e06280290002006c038800300b604fc002801f0042163c2e98023026e020c22d8139069202dc08580bb063623a43f681330cf610340908303072a1f34713874d04a6087406640238006031402d801f000a008401180cb018a008c00180290002006c02d813f003e163c002802100e2251c41b891b01a2129406180db06fe011446d81330cee0c0c04987e70e920574064405b803e00a4000801b00e2031402d89210107251c1b183b3142616dc3d2405b818a01c4011805b0106236a02dc495003e000c303805b0051020e06280290002) (q (ReplayFast.packedGroup 5 0xf410f88e9026e25a409080e100261cb454f400b803e005c00785d70c5a001c09f8069075219f4335860b1d06002c6bf87f9100a126416c82dd1376282c4fe8c6918460dfc0d9801d1b260cbc19a8285008601042e7401d827e014a00bc00700aa0002004c0070011003e0348003000e21a40078009127e236c00b8947018201d4396801f0f2226d403482fb024220ec0b784a50dda2ea434e80b4802f0114741400f8006001c0348027128e002449f800f0a3a2f6440289fd00e9003e003805a801304fc09b803c800f007c4908007000621a40348003127e038441b83a911b6370400e894701a604a434b803b16e601e436b4007803e01a400181a90012007c490801f000e000c0d48069075221a448d88370aa604846748d0302661cb43fc800f004a034c1244007803e000c0d48069000e0026490801f005a21a2003c01f000606a41278009004a005c00340198416200200bc01f0bae1254335862d1a0e17d40254007849e000c434801919d20dfc099800705ad005600f8d91127d004e00f8d91128d002e3058d06800f015403f801702060c52001c00b0d5a000c1b1803b03b5000e024802900d2002c0018a89000e004c03281d7009d004e00f800b0072000c54486ad02521a5c01d8b7300f200540098c3f0cca0f343a98032800f00a400f800300162a243f8800710de018c47085531a0633a43778133008e380424380230069007600f851103ae0bec3168f0d170a12345df82790e6a1ea44058655094e04743668ca908420074611400b80920014005804d10ee015c4b480db0a22075c07b8028809b007c005805f04aa00a4335862d009a119202fc00b00ae00a46e18dcf10dd015e3f8800789c2001c001805f17aa131200ec08702f9002e001800b015e050427587f100c2015c0e7400b80920044014801f0016214449988770fe2007403589688017002c00f866b0c5a182c0268680803b000c00384e100be11142238125012d002e00f801d10ee002c4b4893310a201ae01988e8803b007400f862d0296031c335824f0006015402580ab0bea18e41268103002e04cc4cb804d9b8e1fe200ec069003e19ac127800300aa012c16b8d830bea0dfc0448c2302660764026880a8017000c00384e10fe2002c02f40178256005a005c055000600740054067934e217a032c2c310bd0146079831e808b273c5d74027821a0142008c127004d002e0058010802f05140a58089002d0026096814f00890006004800080bb0bac000405982d6000202ac209000101461a68000809703e4000404584a2000201eca41000100ee76480008073072400040379e520002018c4c10001) (ReplayFast.packedGroup 3 0x439003600a4002800d00020014015800700060b02003c007000a000c09f8030800f007c00380090a2e002c546860b0031002e11880048013004400240078006236c0038003000a017410888f2800f00140938003005e2a0c0288cec800b00a40028069000e005c00480211d0620144fe8001043e019a004c01f001201a400b8007001e18b4005801301820ea405685d70006000410f83190e5a26d44dd803f0536005400e803700b202fc099401d803e000c3168009000e003c00b800b002601a41d480ad0002087c18c872d1c8200560318014802704fc03480030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459833 : (runProg 6 (evenMask 217) (s2459833,get4 s2459833 0) p2459833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h43 h44 h56 h58 h59 h60 h64 h84 h92 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459833 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,Z802,Z1759,Z2762⟩,⟨⟨(R u71 Z319 71),Z3964,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z481,Z4063,Z481,Z481⟩,(R u57 Z1245 57),Z2330,Z3446⟩,⟨Z679,Z1554,Z2481,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3903,(R u1 Z41 1),(R u1 Z41 1)⟩,Z869,Z1841,(R Z2800 u120 120)⟩,⟨⟨(R u7 Z342 7),Z4002,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1106,(R Z2060 u120 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u43 Z503 43),Z4084,(R u43 Z503 43),(R u43 Z503 43)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2351,Z3525⟩,⟨(R u7 Z707 7),Z1581,(R Z2562 u58 58),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z902 84),(R u37 (R Z1888 u5 5) 37),(R u56 Z2869 56)⟩,⟨⟨(R u65 Z415 65),Z4022,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),Z2158,Z3325⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4107,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1495 u89 89) u125 125),Z2373,Z3578⟩,⟨(R u71 Z749 71),(R Z1653 u92 92),Z2604,Z3783⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3944,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1006 84),(R u37 Z1912 37),(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨Z456,(R Z4041 u91 91),Z456,Z456⟩,Z1196,(R u124 Z2263 124),Z3384⟩,⟨⟨(R Z625 u5 5),(R Z4131 u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1538,Z2412,Z3620⟩,⟨Z776,Z1726,(R u124 (R u84 Z2693 84) 124),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z808,Z1763,(R u56 Z2767 56)⟩,⟨⟨(R u71 Z327 71),Z3968,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1060,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z485,Z4067,Z485,Z485⟩,(R u57 Z1253 57),Z2336,Z3458⟩,⟨Z689,Z1559,Z2485,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3907,(R u65 Z63 65),(R u65 Z63 65)⟩,Z882,Z1859,(R u56 Z2807 56)⟩,⟨⟨(R u71 Z365 71),Z4007,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1120,(R u57 Z2074 57),(R Z3237 u59 59)⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4090,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,Z1355,Z2358,Z3545⟩,⟨(R u7 Z716 7),Z1606,(R Z2567 u58 58),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z906 84),(R u101 Z1895 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z440,Z4027,Z440,Z440⟩,(R u7 Z1148 7),(R (R Z2167 u105 105) u122 122),Z3333⟩,⟨⟨Z587,(R Z4113 u127 127),Z587,Z587⟩,(R (R Z1499 u89 89) u125 125),Z2379,Z3593⟩,⟨Z761,(R Z1657 u92 92),(R Z2615 u59 59),Z3789⟩⟩,⟨⟨⟨Z264,Z3948,Z264,Z264⟩,(R u84 Z1019 84),(R u101 Z1933 101),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z460,(R Z4048 u91 91),Z460,Z460⟩,(R Z1203 u20 20),(R u124 Z2268 124),Z3390⟩,⟨⟨Z641,Z4138,Z641,Z641⟩,Z1542,Z2439,Z3652⟩,⟨Z782,Z1730,(R u37 Z2712 37),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z817 1),(R (R Z1817 u107 107) u115 115),Z2772⟩,⟨⟨(R u71 Z332 71),Z3973,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,(R u56 Z2025 56),Z3204⟩,⟨⟨Z490,Z4072,Z490,Z490⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2342,Z3496⟩,⟨Z697,Z1564,(R u57 Z2493 57),Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3912,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z887 u20 20),Z1866,(R u56 Z2815 56)⟩,⟨⟨(R u71 Z369 71),(R Z4012 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1125,Z2124,(R u124 Z3309 124)⟩,⟨⟨Z548,(R Z4094 u115 115),Z548,Z548⟩,(R (R Z1366 u28 28) u59 59),Z2365,Z3566⟩,⟨(R u7 Z723 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2586,Z3763⟩⟩,⟨⟨⟨Z159,Z3935,Z159,Z159⟩,Z915,(R u101 Z1901 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z446,(R Z4033 u127 127),Z446,Z446⟩,(R u71 Z1167 71),(R u43 Z2185 43),Z3339⟩,⟨⟨(R Z596 u92 92),Z4119,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1530,Z2385,Z3612⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),Z2647,Z3803⟩⟩,⟨⟨⟨Z293,Z3953,Z293,Z293⟩,Z1023,(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨⟨Z470,Z4052,Z470,Z470⟩,(R u84 Z1219 84),(R u37 Z2284 37),Z3433⟩,⟨⟨Z652,Z4151,Z652,Z652⟩,Z1546,(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨Z791,Z1735,(R u101 Z2736 101),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3897,Z35,Z35⟩,(R u65 Z843 65),Z1825,Z2796⟩,⟨⟨(R u7 Z338 7),(R Z3979 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1098 u30 30),(R u56 Z2030 56),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z496,(R Z4078 u127 127),Z496,Z496⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2346,Z3505⟩,⟨Z702,Z1569,Z2511,Z3722⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,Z895,Z1870,(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨(R u1 Z389 1),Z4018,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,(R Z2142 u58 58),Z3319⟩,⟨⟨(R Z568 u44 44),(R Z4102 u127 127),(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1470 u30 30),Z2369,Z3572⟩,⟨(R u71 Z739 71),Z1642,(R (R Z2591 u113 113) u122 122),Z3776⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3939,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z938 u20 20),(R u37 Z1907 37),(R u57 Z2926 57)⟩,⟨⟨Z452,(R Z4037 u91 91),Z452,Z452⟩,Z1182,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3353⟩,⟨⟨Z602,(R Z4123 u115 115),Z602,Z602⟩,Z1534,(R u43 Z2394 43),Z3616⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),(R u56 Z2659 56),Z3826⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z3959 u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1044 u5 5),Z1958,(R u57 Z3123 57)⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,(R Z1232 u120 120),(R u101 Z2304 101),Z3439⟩,⟨⟨Z665,(R Z4157 u127 127),Z665,Z665⟩,Z1550,Z2465,Z3665⟩,⟨Z797,Z1753,(R u56 Z2755 56),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z803,Z1760,(R u56 Z2764 56)⟩,⟨⟨(R u71 Z320 71),Z3965,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z482,(R Z4064 u127 127),Z482,Z482⟩,(R u57 Z1248 57),Z2332,Z3449⟩,⟨Z680,Z1556,Z2482,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3904,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,(R Z1842 u44 44),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z343 7),Z4003,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1109,(R Z2061 u120 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u43 Z506 43),Z4085,(R u43 Z506 43),(R u43 Z506 43)⟩,(R (R Z1339 u89 89) u122 122),Z2353,Z3528⟩,⟨(R u7 Z710 7),Z1582,(R Z2563 u58 58),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z903 84),(R u101 Z1889 101),(R u56 Z2872 56)⟩,⟨⟨(R u65 Z418 65),Z4023,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1141 7),Z2161,Z3327⟩,⟨⟨Z577,Z4108,Z577,Z577⟩,(R (R Z1496 u89 89) u125 125),Z2374,Z3579⟩,⟨(R u71 Z751 71),(R Z1654 u92 92),Z2607,Z3784⟩⟩,⟨⟨⟨Z189,Z3945,Z189,Z189⟩,(R u84 Z1015 84),(R u37 Z1913 37),(R u124 (R u123 Z3084 123) 124)⟩,⟨⟨Z457,(R Z4043 u91 91),Z457,Z457⟩,(R u56 Z1197 56),Z2264,Z3385⟩,⟨⟨Z628,Z4133,Z628,Z628⟩,Z1539,(R (R Z2434 u107 107) u127 127),Z3632⟩,⟨Z777,Z1727,Z2700,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z809,Z1765,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z328 71),Z3969,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1067,Z2011,Z3198⟩,⟨⟨Z486,Z4068,Z486,Z486⟩,(R u57 Z1254 57),Z2339,Z3469⟩,⟨Z690,Z1560,Z2486,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,Z1860,(R u56 Z2808 56)⟩,⟨⟨(R u71 Z366 71),Z4008,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1121,(R u57 (R u43 Z2076 43) 57),(R u124 Z3302 124)⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4091,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R (R Z1363 u28 28) u59 59),Z2359,Z3546⟩,⟨(R u7 Z719 7),Z1614,Z2579,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z907,(R u101 Z1896 101),(R u56 Z2882 56)⟩,⟨⟨Z441,Z4028,Z441,Z441⟩,(R u7 Z1149 7),(R (R Z2168 u105 105) u122 122),Z3335⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,Z1527,Z2380,Z3595⟩,⟨Z762,(R Z1658 u92 92),(R Z2616 u59 59),Z3791⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3949,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1934 101),(R u57 Z3106 57)⟩,⟨⟨Z462,(R (R Z4049 u91 91) u127 127),Z462,Z462⟩,(R u84 Z1209 84),(R u124 Z2269 124),Z3410⟩,⟨⟨Z644,(R Z4139 u127 127),Z644,Z644⟩,Z1543,Z2450,Z3653⟩,⟨Z785,Z1731,(R u37 Z2716 37),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z823 1),Z1818,Z2784⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3974,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1077,(R u56 Z2027 56),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z491,Z4073,Z491,Z491⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2343,Z3500⟩,⟨Z699,Z1565,(R u57 Z2497 57),Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3913,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z891 84),Z1867,Z2817⟩,⟨⟨(R u71 Z370 71),Z4015,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1126,(R (R Z2138 u44 44) u58 58),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,(R Z1367 u59 59),Z2366,Z3568⟩,⟨(R u7 Z725 7),(R (R Z1630 u30 30) u64 64),(R (R Z2588 u113 113) u122 122),Z3764⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3936,(R Z162 u20 20),(R Z162 u20 20)⟩,Z917,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨Z447,(R Z4034 u91 91),Z447,Z447⟩,(R u71 Z1169 71),(R u43 Z2188 43),Z3341⟩,⟨⟨(R Z597 u92 92),Z4120,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1531,(R u43 Z2388 43),Z3613⟩,⟨Z769,(R u37 (R u1 Z1677 1) 37),(R u56 Z2648 56),Z3805⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3954,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1025,(R u101 Z1939 101),(R u57 Z3116 57)⟩,⟨⟨Z472,Z4053,Z472,Z472⟩,(R u84 Z1220 84),(R u37 Z2285 37),Z3434⟩,⟨⟨Z656,(R Z4152 u127 127),Z656,Z656⟩,Z1547,(R Z2459 u64 64),Z3660⟩,⟨Z794,Z1749,(R (R Z2748 u113 113) u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3898,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z849 65),Z1831,Z2797⟩,⟨⟨(R u7 Z339 7),Z3999,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1099,(R u56 Z2031 56),(R Z3210 u122 122)⟩,⟨⟨(R u43 Z497 43),Z4079,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1331,Z2347,Z3519⟩,⟨Z703,Z1571,Z2541,Z3724⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,Z897,(R u37 Z1873 37),(R u56 Z2862 56)⟩,⟨⟨(R u1 Z392 1),Z4019,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1132 7),(R (R Z2143 u44 44) u58 58),Z3321⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4103,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1472 u30 30),Z2370,Z3574⟩,⟨(R u71 Z742 71),Z1647,(R (R Z2592 u113 113) u122 122),Z3778⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3941,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z940 u20 20),(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨Z453,(R Z4038 u91 91),Z453,Z453⟩,Z1184,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3359⟩,⟨⟨Z605,Z4128,Z605,Z605⟩,Z1535,(R u43 Z2395 43),Z3617⟩,⟨Z773,Z1712,(R u124 Z2687 124),Z3827⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3961,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),(R u57 Z3124 57)⟩,⟨⟨Z478,Z4058,Z478,Z478⟩,(R u57 Z1239 57),(R u101 Z2311 101),Z3441⟩,⟨⟨(R Z673 u30 30),(R Z4160 u115 115),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1551,Z2469,Z3666⟩,⟨Z798,Z1754,(R u56 Z2757 56),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,Z1761,(R u56 Z2765 56)⟩,⟨⟨(R u71 Z321 71),Z3966,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1056,(R u101 (R u71 Z1997 71) 101),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z483,Z4065,Z483,Z483⟩,(R u57 Z1250 57),Z2333,Z3452⟩,⟨Z684,Z1557,Z2483,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3905 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,Z873,(R Z1843 u44 44),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z344 7),Z4004,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1112,(R u57 (R u43 Z2067 43) 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u43 Z509 43),Z4086,(R u43 Z509 43),(R u43 Z509 43)⟩,(R (R Z1340 u92 92) u122 122),Z2354,Z3531⟩,⟨(R u7 Z713 7),(R (R Z1604 u91 91) u127 127),(R Z2565 u58 58),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z904 84),(R u101 Z1891 101),(R u56 Z2875 56)⟩,⟨⟨(R u65 Z424 65),Z4024,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1145 7),(R (R Z2164 u105 105) u122 122),Z3328⟩,⟨⟨Z579,(R Z4109 u115 115),Z579,Z579⟩,(R Z1497 u125 125),Z2375,Z3589⟩,⟨Z758,(R Z1655 u92 92),Z2610,Z3786⟩⟩,⟨⟨⟨Z247,Z3946,Z247,Z247⟩,(R (R u84 Z1017 84) u92 92),Z1931,(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨Z458,(R Z4044 u91 91),Z458,Z458⟩,(R u56 Z1198 56),(R u124 Z2265 124),Z3386⟩,⟨⟨Z631,Z4134,Z631,Z631⟩,Z1540,Z2435,Z3635⟩,⟨Z778,Z1728,(R u37 Z2703 37),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,(R u43 Z1773 43),Z2770⟩,⟨⟨(R u71 Z330 71),Z3970,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),Z2022,Z3199⟩,⟨⟨Z487,Z4069,Z487,Z487⟩,Z1288,Z2340,Z3488⟩,⟨Z693,Z1562,Z2487,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,Z884,Z1863,(R u56 Z2811 56)⟩,⟨⟨(R u71 Z367 71),Z4010,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1123,(R u57 (R u43 Z2080 43) 57),(R u124 Z3303 124)⟩,⟨⟨Z546,Z4092,Z546,Z546⟩,(R (R Z1364 u28 28) u59 59),Z2361,Z3563⟩,⟨(R u7 Z720 7),(R (R Z1627 u28 28) u30 30),Z2580,Z3761⟩⟩,⟨⟨⟨Z141,(R Z3929 u115 115),Z141,Z141⟩,Z908,(R u101 Z1898 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z443,(R Z4029 u115 115),Z443,Z443⟩,(R u71 Z1161 71),(R Z2169 u122 122),Z3337⟩,⟨⟨(R Z593 u92 92),Z4115,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1528,Z2382,Z3596⟩,⟨Z764,Z1659,(R Z2618 u59 59),Z3792⟩⟩,⟨⟨⟨Z287,Z3950,Z287,Z287⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1936 101),(R u57 Z3110 57)⟩,⟨⟨Z467,Z4050,Z467,Z467⟩,Z1210,Z2276,Z3412⟩,⟨⟨(R Z647 u69 69),Z4147,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1544,(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨Z787,Z1732,(R u37 Z2719 37),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3895,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z827 1),Z1819,Z2786⟩,⟨⟨Z334,(R Z3975 u115 115),Z334,Z334⟩,Z1080,(R u56 Z2028 56),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z492,(R Z4074 u115 115),Z492,Z492⟩,(R (R Z1312 u28 28) u58 58),Z2344,Z3501⟩,⟨Z700,Z1566,(R u57 Z2499 57),Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3914,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z892 84),Z1868,Z2821⟩,⟨⟨Z386,(R Z4016 u127 127),Z386,Z386⟩,Z1127,(R (R Z2140 u44 44) u58 58),Z3317⟩,⟨⟨Z557,Z4100,Z557,Z557⟩,Z1447,Z2367,Z3569⟩,⟨(R u71 Z733 71),(R (R Z1631 u28 28) u64 64),(R (R Z2589 u113 113) u122 122),Z3773⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3937 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,Z932,Z1905,(R u57 Z2924 57)⟩,⟨⟨Z450,(R Z4035 u91 91),Z450,Z450⟩,(R u71 Z1172 71),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3351⟩,⟨⟨(R Z598 u92 92),Z4121,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1532,(R u43 Z2389 43),Z3614⟩,⟨Z770,(R u37 (R u1 Z1678 1) 37),Z2650,Z3806⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3955 u115 115),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1028,(R u101 Z1940 101),(R u57 Z3117 57)⟩,⟨⟨Z473,Z4054,Z473,Z473⟩,Z1222,(R u37 Z2291 37),Z3436⟩,⟨⟨Z659,(R Z4153 u115 115),Z659,Z659⟩,Z1548,(R (R Z2460 u44 44) u64 64),Z3661⟩,⟨Z795,Z1750,Z2753,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3901,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z859 u89 89) u113 113),Z1837,Z2798⟩,⟨⟨(R u7 Z340 7),(R Z4000 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1102 u30 30),Z2033,Z3227⟩,⟨⟨Z499,Z4080,Z499,Z499⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2348,Z3521⟩,⟨Z704,Z1572,Z2557,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z899,(R u37 Z1879 37),(R u56 Z2863 56)⟩,⟨⟨(R u1 Z398 1),Z4020,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),Z2154,Z3322⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4104,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1473,Z2371,Z3575⟩,⟨(R u71 Z745 71),Z1648,(R Z2593 u122 122),Z3780⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,(R u84 Z944 84),(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨⟨Z454,(R Z4039 u91 91),Z454,Z454⟩,(R u56 Z1186 56),(R u124 Z2261 124),Z3372⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,Z1536,(R u43 Z2401 43),Z3618⟩,⟨Z774,Z1723,(R u124 (R u84 Z2688 84) 124),Z3828⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3962,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1971 7) 37),Z3158⟩,⟨⟨Z479,Z4059,Z479,Z479⟩,(R u57 Z1242 57),(R (R Z2325 u105 105) u125 125),Z3443⟩,⟨⟨(R Z675 u30 30),(R (R Z4161 u115 115) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1552,Z2475,Z3670⟩,⟨Z800,Z1755,Z2758,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z806,Z1762,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z322 71),Z3967,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1058,(R u101 (R u71 Z1999 71) 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z484,Z4066,Z484,Z484⟩,(R u57 Z1251 57),Z2335,Z3456⟩,⟨Z685,Z1558,Z2484,Z3708⟩⟩,⟨⟨⟨Z61,(R Z3906 u91 91),Z61,Z61⟩,Z881,(R Z1844 u44 44),Z2806⟩,⟨⟨(R u71 Z362 71),Z4005,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1117,(R u57 Z2070 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u43 Z512 43),Z4089,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1352,Z2356,Z3534⟩,⟨(R u7 Z714 7),(R (R Z1605 u91 91) u127 127),(R Z2566 u58 58),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z905 84),(R u101 Z1892 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4025,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1146 7),(R (R Z2166 u105 105) u122 122),Z3331⟩,⟨⟨Z583,Z4112,Z583,Z583⟩,(R (R Z1498 u89 89) u125 125),Z2377,Z3591⟩,⟨Z759,Z1656,Z2613,Z3787⟩⟩,⟨⟨⟨Z261,Z3947,Z261,Z261⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1932 101),(R u124 Z3095 124)⟩,⟨⟨Z459,(R (R Z4045 u91 91) u115 115),Z459,Z459⟩,(R u56 Z1202 56),(R u124 Z2266 124),Z3388⟩,⟨⟨Z635,(R Z4135 u115 115),Z635,Z635⟩,Z1541,Z2437,Z3645⟩,⟨Z780,Z1729,(R u37 Z2710 37),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z814 1),Z1788,Z2771⟩,⟨⟨(R u71 Z331 71),Z3971,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1075 u69 69),(R u56 Z2023 56),Z3200⟩,⟨⟨Z489,Z4070,Z489,Z489⟩,Z1296,Z2341,Z3495⟩,⟨Z694,Z1563,(R u57 Z2490 57),Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z885 u20 20),Z1865,(R u56 Z2813 56)⟩,⟨⟨(R u71 Z368 71),Z4011,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1124,Z2117,Z3306⟩,⟨⟨Z547,(R Z4093 u115 115),Z547,Z547⟩,(R (R Z1365 u28 28) u59 59),Z2362,Z3564⟩,⟨(R u7 Z722 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2583,Z3762⟩⟩,⟨⟨⟨Z156,(R Z3930 u115 115),Z156,Z156⟩,Z909,(R u101 Z1899 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z444,Z4032,Z444,Z444⟩,(R u71 Z1163 71),(R u43 Z2183 43),Z3338⟩,⟨⟨(R Z595 u92 92),Z4118,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1529,(R u43 Z2383 43),Z3610⟩,⟨Z765,(R u37 (R u1 Z1666 1) 37),(R Z2619 u59 59),Z3801⟩⟩,⟨⟨⟨Z290,Z3951,Z290,Z290⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨Z469,Z4051,Z469,Z469⟩,(R u84 Z1213 84),(R u37 Z2278 37),Z3432⟩,⟨⟨(R Z649 u69 69),(R Z4148 u115 115),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1545,(R Z2457 u44 44),Z3656⟩,⟨Z790,Z1734,Z2722,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z840 65),Z1822,Z2788⟩,⟨⟨(R u7 Z335 7),Z3978,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1092,Z2029,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z493,Z4077,Z493,Z493⟩,(R (R Z1313 u30 30) u58 58),Z2345,Z3503⟩,⟨Z701,Z1568,(R u57 Z2503 57),Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z894 84),Z1869,Z2824⟩,⟨⟨Z387,(R Z4017 u91 91),Z387,Z387⟩,Z1128,(R (R Z2141 u44 44) u58 58),Z3318⟩,⟨⟨(R Z567 u28 28),(R Z4101 u127 127),(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1469 u30 30),Z2368,Z3570⟩,⟨(R u71 Z736 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2590 u113 113),Z3775⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3938 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,Z935,(R u37 Z1906 37),(R u57 Z2925 57)⟩,⟨⟨Z451,(R Z4036 u91 91),Z451,Z451⟩,(R u71 Z1175 71),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3352⟩,⟨⟨Z599,(R Z4122 u115 115),Z599,Z599⟩,Z1533,Z2392,Z3615⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),(R u56 Z2653 56),Z3823⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3958,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1032,(R u101 Z1941 101),(R u57 Z3118 57)⟩,⟨⟨Z476,Z4055,Z476,Z476⟩,(R u84 Z1225 84),Z2299,Z3437⟩,⟨⟨Z663,Z4156,Z663,Z663⟩,Z1549,(R (R Z2461 u44 44) u64 64),Z3663⟩,⟨Z796,Z1752,(R u56 Z2754 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3902,(R u1 Z40 1),(R u1 Z40 1)⟩,Z864,(R Z1839 u44 44),Z2799⟩,⟨⟨(R u7 Z341 7),Z4001,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1104,Z2055,Z3231⟩,⟨⟨(R u43 Z500 43),Z4082,(R u43 Z500 43),(R u43 Z500 43)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2349,Z3524⟩,⟨Z705,Z1574,Z2560,Z3745⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z901 84),(R u37 Z1880 37),(R u56 Z2866 56)⟩,⟨⟨Z410,Z4021,Z410,Z410⟩,(R u7 Z1137 7),Z2156,Z3324⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4105,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1487,Z2372,Z3577⟩,⟨(R u71 Z748 71),Z1652,Z2601,Z3782⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3943 u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z969 u91 91) u115 115),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z455,(R Z4040 u91 91),Z455,Z455⟩,(R u56 Z1191 56),Z2262,Z3382⟩,⟨⟨(R Z621 u5 5),(R Z4130 u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1537,Z2406,Z3619⟩,⟨Z775,Z1724,(R u84 Z2689 84),Z3829⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3963 u91 91),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1050,(R u37 (R u7 Z1973 7) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z480,(R Z4060 u115 115),Z480,Z480⟩,(R u57 Z1244 57),Z2329,Z3445⟩,⟨⟨(R Z678 u30 30),(R Z4167 u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1553,Z2477,Z3672⟩,⟨Z801,Z1758,Z2760,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459833 ok2459833)
