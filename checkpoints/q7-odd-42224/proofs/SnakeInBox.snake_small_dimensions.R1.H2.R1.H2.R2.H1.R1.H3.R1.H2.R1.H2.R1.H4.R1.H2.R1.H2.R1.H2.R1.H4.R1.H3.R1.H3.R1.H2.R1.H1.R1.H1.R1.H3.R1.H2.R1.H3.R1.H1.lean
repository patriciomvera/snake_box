import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s1723680 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1810525) (lf 139654889193596) (lf 141839281831940)) (node (lf 35736342749209) (lf 7047258153) (lf 35736342749209) (lf 35736342749209)) (node (lf 12282388643) (lf 8523800679) (lf 12282388643) (lf 12282388643)) (node (lf 12953526449) (lf 3285391) (lf 12953526449) (lf 12953526449))) (node (node (lf 1433759) (lf 139103322218701) (lf 1433759) (lf 1433759)) (node (lf 1368103) (lf 59930162339885) (lf 1368103) (lf 1368103)) (node (lf 101717107875993) (lf 16980599003) (lf 101717107875993) (lf 101717107875993)) (node (lf 181426532859980) (lf 100066027552796) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 30238650343447) (lf 1013431976714764496) (lf 30238650343447) (lf 30238650343447)) (node (lf 57177826205704) (lf 16040960233) (lf 57177826205704) (lf 57177826205704)) (node (lf 12953428125) (lf 8523849825) (lf 12953428125) (lf 12953428125)) (node (lf 1513262256791060496) (lf 116559775957036) (lf 1513262256791060496) (lf 1513262256791060496))) (node (node (lf 12416458905) (lf 59380406698052) (lf 12416458905) (lf 12416458905)) (node (lf 35737416605737) (lf 811091) (lf 35737416605737) (lf 35737416605737)) (node (lf 140200686117047) (lf 3227927) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003002018649834406084) (lf 125358553464916) (lf 9003002018649834406084) (lf 9003002018649834406084)))) (node (node (node (lf 1677795333) (lf 68725987057749) (lf 1677795333) (lf 1677795333)) (node (lf 53330676293657) (lf 1908967) (lf 53330676293657) (lf 53330676293657)) (node (lf 65424633159703) (lf 16376463576) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704818693) (lf 92369177608216) (lf 5704818693) (lf 5704818693))) (node (node (lf 3288473609) (lf 139103053652125) (lf 3288473609) (lf 3288473609)) (node (lf 56628540137507) (lf 16980484325) (lf 56628540137507) (lf 56628540137507)) (node (lf 12953526441) (lf 17114816699) (lf 12953526441) (lf 12953526441)) (node (lf 1679437) (lf 125354795368476) (lf 1679437) (lf 1679437))) (node (node (lf 86871620378770) (lf 1013430876934635680) (lf 86871620378770) (lf 86871620378770)) (node (lf 8560118009301034123400) (lf 15638077617) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 138551351410844) (lf 3195139) (lf 138551351410844) (lf 138551351410844)) (node (lf 1728595) (lf 102266795671606) (lf 1728595) (lf 1728595))) (node (node (lf 10404368998033204142098) (lf 57731273252903) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11879702697) (lf 2007219) (lf 11879702697) (lf 11879702697)) (node (lf 140200551866543) (lf 3326235) (lf 140200551866543) (lf 140200551866543)) (node (lf 5973385241) (lf 1835104) (lf 5973385241) (lf 5973385241)))) (node (node (node (lf 2751668233) (lf 105181121531399715726917660) (lf 2751668233) (lf 2751668233)) (node (lf 123705863938193) (lf 15638241449) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015642742935) (lf 8389615723) (lf 105015642742935) (lf 105015642742935)) (node (lf 14228750533) (lf 1245208) (lf 14228750533) (lf 14228750533))) (node (node (lf 14027071633) (lf 140202833862875) (lf 14027071633) (lf 14027071633)) (node (lf 127005875314855) (lf 16980484269) (lf 127005875314855) (lf 127005875314855)) (node (lf 1531963) (lf 1139548161054703836) (lf 1531963) (lf 1531963)) (node (lf 14832771277) (lf 100066832859176) (lf 14832771277) (lf 14832771277))) (node (node (lf 17593863946248) (lf 6778806307) (lf 17593863946248) (lf 17593863946248)) (node (lf 1450157) (lf 130857454665904) (lf 1450157) (lf 1450157)) (node (lf 35738356244511) (lf 3350935) (lf 35738356244511) (lf 35738356244511)) (node (lf 119860996235410) (lf 125356540198966) (lf 119860996235410) (lf 119860996235410))) (node (node (lf 50579682598924) (lf 4353927053985891008550) (lf 50579682598924) (lf 50579682598924)) (node (lf 106114751733905) (lf 1728691) (lf 106114751733905) (lf 106114751733905)) (node (lf 7084410014100092207262) (lf 3350935) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101272217) (lf 2080894) (lf 15101272217) (lf 15101272217)))) (node (node (node (lf 9887797121270329483268) (lf 139103053766813) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1368227) (lf 1941613) (lf 1368227) (lf 1368227)) (node (lf 855784546461073558) (lf 8255266875) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7046995977) (lf 138548666662936) (lf 7046995977) (lf 7046995977))) (node (node (lf 1237139) (lf 1843297) (lf 1237139) (lf 1237139)) (node (lf 1035927981531652258) (lf 17114718439) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953542813) (lf 140204511707358) (lf 12953542813) (lf 12953542813)) (node (lf 15906611405) (lf 125355600674856) (lf 15906611405) (lf 15906611405))) (node (node (lf 10805780631) (lf 1876069) (lf 10805780631) (lf 10805780631)) (node (lf 16040583343) (lf 974931) (lf 16040583343) (lf 16040583343)) (node (lf 69823350956087) (lf 3260687) (lf 69823350956087) (lf 69823350956087)) (node (lf 48384216547396) (lf 1523770) (lf 48384216547396) (lf 48384216547396))) (node (node (lf 14966595743) (lf 1908841) (lf 14966595743) (lf 14966595743)) (node (lf 450611) (lf 2007253) (lf 450611) (lf 450611)) (node (lf 4362592289) (lf 3342667) (lf 4362592289) (lf 4362592289)) (node (lf 6107586587) (lf 126459138850916) (lf 6107586587) (lf 6107586587))))) (node (node (node (node (lf 1335443) (lf 53332555817045) (lf 1335443) (lf 1335443)) (node (lf 35736342732825) (lf 15638257893) (lf 35736342732825) (lf 35736342732825)) (node (lf 12282388627) (lf 8523800631) (lf 12282388627) (lf 12282388627)) (node (lf 869299194036617376) (lf 3252619) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 11678236816) (lf 139103322218653) (lf 11678236816) (lf 11678236816)) (node (lf 56627600613411) (lf 15906726117) (lf 56627600613411) (lf 56627600613411)) (node (lf 12416639145) (lf 16980598971) (lf 12416639145) (lf 12416639145)) (node (lf 1925325) (lf 102265050841116) (lf 1925325) (lf 1925325))) (node (node (lf 1252017190694215698) (lf 1013431976714764448) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12416524455) (lf 16040960209) (lf 12416524455) (lf 12416524455)) (node (lf 16980123805) (lf 8523849793) (lf 16980123805) (lf 16980123805)) (node (lf 15101206733) (lf 1409068) (lf 15101206733) (lf 15101206733))) (node (node (lf 14564139161) (lf 59380608049220) (lf 14564139161) (lf 14564139161)) (node (lf 35737416572945) (lf 549504032302579762) (lf 35737416572945) (lf 35737416572945)) (node (lf 140200686117039) (lf 3277079) (lf 140200686117039) (lf 140200686117039)) (node (lf 1777753) (lf 126458065109076) (lf 1777753) (lf 1777753)))) (node (node (node (lf 22541666230281) (lf 53332555767837) (lf 22541666230281) (lf 22541666230281)) (node (lf 87046200935750735069642768) (lf 15638257833) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 531458844581576742) (lf 16376463544) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6778560517) (lf 100065759117336) (lf 6778560517) (lf 6778560517))) (node (node (lf 5435957257) (lf 8265136760400524181660) (lf 5435957257) (lf 5435957257)) (node (lf 56628540203047) (lf 15906676941) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953526425) (lf 2072701) (lf 12953526425) (lf 12953526425)) (node (lf 6241755205) (lf 138548935098396) (lf 6241755205) (lf 6241755205))) (node (node (lf 1253401) (lf 1859683) (lf 1253401) (lf 1253401)) (node (lf 32438747504683) (lf 130857723298000) (lf 32438747504683) (lf 32438747504683)) (node (lf 1564735) (lf 3227907) (lf 1564735) (lf 1564735)) (node (lf 6107603027) (lf 116560447045686) (lf 6107603027) (lf 6107603027))) (node (node (lf 10404369013426501148690) (lf 65427854647335) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953460911) (lf 2056419) (lf 12953460911) (lf 12953460911)) (node (lf 140200551866527) (lf 3178785) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510288921) (lf 1867876) (lf 6510288921) (lf 6510288921)))) (node (node (node (lf 92919001391241) (lf 123709890978005) (lf 92919001391241) (lf 92919001391241)) (node (lf 106113677861009) (lf 1908905) (lf 106113677861009) (lf 106113677861009)) (node (lf 855785096552530086) (lf 8389615707) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15302492357) (lf 123155503644696) (lf 15302492357) (lf 15302492357))) (node (node (lf 14027202705) (lf 140202833862815) (lf 14027202705) (lf 14027202705)) (node (lf 127005875298467) (lf 139104127590605) (lf 127005875298467) (lf 127005875298467)) (node (lf 549473243359494186) (lf 2089087) (lf 549473243359494186) (lf 549473243359494186)) (node (lf 15906513101) (lf 116559507521576) (lf 15906513101) (lf 15906513101))) (node (node (lf 48380659310614) (lf 15504023779) (lf 48380659310614) (lf 48380659310614)) (node (lf 16040468655) (lf 129757943038128) (lf 16040468655) (lf 16040468655)) (node (lf 69823350956091) (lf 3178765) (lf 69823350956091) (lf 69823350956091)) (node (lf 1744981) (lf 126456051843126) (lf 1744981) (lf 1744981))) (node (node (lf 2214846487) (lf 130857454854370) (lf 2214846487) (lf 2214846487)) (node (lf 12953460905) (lf 1126034062429536434) (lf 12953460905) (lf 12953460905)) (node (lf 9371806279240076607646) (lf 3195211) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123159866671256) (lf 125359358771296) (lf 123159866671256) (lf 123159866671256)))) (node (node (node (lf 148437157003280) (lf 123709890928845) (lf 148437157003280) (lf 148437157003280)) (node (lf 15235080355) (lf 68726792478821) (lf 15235080355) (lf 15235080355)) (node (lf 106115288719529) (lf 8255135803) (lf 106115288719529) (lf 106115288719529)) (node (lf 396360752371892232) (lf 139648178307096) (lf 396360752371892232) (lf 396360752371892232))) (node (node (lf 14295474329) (lf 3579091739248066953248) (lf 14295474329) (lf 14295474329)) (node (lf 1384489) (lf 17114718383) (lf 1384489) (lf 1384489)) (node (lf 16980123835) (lf 140204511707326) (lf 16980123835) (lf 16980123835)) (node (lf 15906480269) (lf 126455112319016) (lf 15906480269) (lf 15906480269))) (node (node (lf 10268893321) (lf 486445941139456068) (lf 10268893321) (lf 10268893321)) (node (lf 1450033) (lf 974899) (lf 1450033) (lf 1450033)) (node (lf 69823216705591) (lf 3326223) (lf 69823216705591) (lf 69823216705591)) (node (lf 50583239802948) (lf 1572928) (lf 50583239802948) (lf 50583239802948))) (node (node (lf 12819095703) (lf 7047274597) (lf 12819095703) (lf 12819095703)) (node (lf 483379) (lf 16980549861) (lf 483379) (lf 483379)) (node (lf 4362477601) (lf 3178833) (lf 4362477601) (lf 4362477601)) (node (lf 14967087323) (lf 138553766936676) (lf 14967087323) (lf 14967087323))))) (node (node (node (node (lf 872488965) (lf 51133398294557) (lf 872488965) (lf 872488965)) (node (lf 53328528777241) (lf 15638257893) (lf 53328528777241) (lf 53328528777241)) (node (lf 1499191) (lf 7986798647) (lf 1499191) (lf 1499191)) (node (lf 1613893) (lf 3187075) (lf 1613893) (lf 1613893))) (node (node (lf 1187857) (lf 139103053717709) (lf 1187857) (lf 1187857)) (node (lf 30239724216359) (lf 16980484331) (lf 30239724216359) (lf 30239724216359)) (node (lf 12416639129) (lf 17114816747) (lf 12416639129) (lf 12416639129)) (node (lf 1925339) (lf 1277980) (lf 1925339) (lf 1925339))) (node (node (lf 1252030385236402194) (lf 1013431976714698912) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11342766217) (lf 16040927409) (lf 11342766217) (lf 11342766217)) (node (lf 16979959965) (lf 8523620417) (lf 16979959965) (lf 16979959965)) (node (lf 15101206673) (lf 123156845821996) (lf 15101206673) (lf 15101206673))) (node (node (lf 119307817394313) (lf 9003074085041039229124) (lf 119307817394313) (lf 119307817394313)) (node (lf 11879702701) (lf 2056437) (lf 11879702701) (lf 11879702701)) (node (lf 140200686117023) (lf 3195163) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510288981) (lf 138552693194836) (lf 6510288981) (lf 6510288981)))) (node (node (node (lf 1677860873) (lf 68725718556749) (lf 1677860873) (lf 1677860873)) (node (lf 123705863954589) (lf 1908965) (lf 123705863954589) (lf 123705863954589)) (node (lf 531458844581576726) (lf 16376332472) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 55531042086981) (lf 105563317338136) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 10805715085) (lf 9298154428528259072156) (lf 10805715085) (lf 10805715085)) (node (lf 100617059377319) (lf 15906676909) (lf 100617059377319) (lf 100617059377319)) (node (lf 12416524441) (lf 8389501021) (lf 12416524441) (lf 12416524441)) (node (lf 7315628109) (lf 139648446742556) (lf 7315628109) (lf 7315628109))) (node (node (lf 18143619768329) (lf 6913040483) (lf 18143619768329) (lf 18143619768329)) (node (lf 10994736874783114616866) (lf 130857723297968) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 35738356244535) (lf 3252619) (lf 35738356244535) (lf 35738356244535)) (node (lf 5704933395) (lf 1490998) (lf 5704933395) (lf 5704933395))) (node (node (lf 1286173) (lf 4353927054535982596134) (lf 1286173) (lf 1286173)) (node (lf 11879686313) (lf 2056403) (lf 11879686313) (lf 11879686313)) (node (lf 140200551833775) (lf 3195179) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101272277) (lf 1884262) (lf 15101272277) (lf 15101272277)))) (node (node (node (lf 11275468937) (lf 139103322218715) (lf 11275468937) (lf 11275468937)) (node (lf 123708011454617) (lf 7315742763) (lf 123708011454617) (lf 123708011454617)) (node (lf 855785096552530070) (lf 8389615675) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 4765294601) (lf 125354526933016) (lf 4765294601) (lf 4765294601))) (node (node (lf 7674638256168252833928) (lf 123160269373598) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 819750800968704162) (lf 1957999) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 549473243359494170) (lf 4686022498755334094910) (lf 549473243359494170) (lf 549473243359494170)) (node (lf 14832738501) (lf 1376296) (lf 14832738501) (lf 14832738501))) (node (node (lf 48380189523976) (lf 15772459235) (lf 48380189523976) (lf 48380189523976)) (node (lf 12819226791) (lf 1007735) (lf 12819226791) (lf 12819226791)) (node (lf 35738356211759) (lf 3162383) (lf 35738356211759) (lf 35738356211759)) (node (lf 414379549934633028) (lf 138550679928886) (lf 414379549934633028) (lf 414379549934633028))) (node (node (lf 2080595991) (lf 127558852821158) (lf 2080595991) (lf 2080595991)) (node (lf 11879653521) (lf 2072821) (lf 11879653521) (lf 11879653521)) (node (lf 1581121) (lf 3244363) (lf 1581121) (lf 1581121)) (node (lf 6376104027) (lf 126458870415456) (lf 6376104027) (lf 6376104027)))) (node (node (node (lf 1302673) (lf 139103322218709) (lf 1302673) (lf 1302673)) (node (lf 11544101026) (lf 68726792429645) (lf 11544101026) (lf 11544101026)) (node (lf 106115288719513) (lf 17114833147) (lf 106115288719513) (lf 106115288719513)) (node (lf 468422745127436296) (lf 92369446043676) (lf 468422745127436296) (lf 468422745127436296))) (node (node (lf 1237015) (lf 123710025179345) (lf 1237015) (lf 1237015)) (node (lf 57177826205734) (lf 140203773452463) (lf 57177826205734) (lf 57177826205734)) (node (lf 16980074669) (lf 140204511576254) (lf 16980074669) (lf 16980074669)) (node (lf 8707854109071898083468) (lf 138549740404776) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 119307817394327) (lf 59380608049250) (lf 119307817394327) (lf 119307817394327)) (node (lf 35737416622125) (lf 1007715) (lf 35737416622125) (lf 35737416622125)) (node (lf 106115691372719) (lf 3162391) (lf 106115691372719) (lf 106115691372719)) (node (lf 50583441154116) (lf 125357211287616) (lf 50583441154116) (lf 50583441154116))) (node (node (lf 14966579351) (lf 57731273498665) (lf 14966579351) (lf 14966579351)) (node (lf 3959873587) (lf 16980549845) (lf 3959873587) (lf 3959873587)) (node (lf 35738289045536) (lf 3277149) (lf 35738289045536) (lf 35738289045536)) (node (lf 16846135515) (lf 139653278580836) (lf 16846135515) (lf 16846135515))))) (node (node (node (node (lf 1122313) (lf 53332555767885) (lf 1122313) (lf 1122313)) (node (lf 35736342700049) (lf 128108608659625) (lf 35736342700049) (lf 35736342700049)) (node (lf 34638307581975) (lf 15638143161) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778691653) (lf 3219847) (lf 6778691653) (lf 6778691653))) (node (node (lf 1140957193) (lf 139103053717661) (lf 1140957193) (lf 1140957193)) (node (lf 56628540153895) (lf 15906726061) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115288604825) (lf 17114816731) (lf 106115288604825) (lf 106115288604825)) (node (lf 15705260236) (lf 123155772080156) (lf 15705260236) (lf 15705260236))) (node (node (lf 100615985504407) (lf 1013431976446263456) (lf 100615985504407) (lf 100615985504407)) (node (lf 15637815465) (lf 15906709713) (lf 15637815465) (lf 15637815465)) (node (lf 105565599924380) (lf 8389402689) (lf 105565599924380) (lf 105565599924380)) (node (lf 123159329734800) (lf 126455380754476) (lf 123159329734800) (lf 123159329734800))) (node (node (lf 7969822190145161576584) (lf 1892455) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751783081) (lf 2007267) (lf 106114751783081) (lf 106114751783081)) (node (lf 140200551866551) (lf 3277083) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332287332377) (lf 139652204838996) (lf 53332287332377) (lf 53332287332377)))) (node (node (node (lf 2751602697) (lf 68725718556701) (lf 2751602697) (lf 2751602697)) (node (lf 106113677910169) (lf 15638241449) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015777091751) (lf 15571026104) (lf 105015777091751) (lf 105015777091751)) (node (lf 55531042021381) (lf 116558433779736) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 14026940553) (lf 1826911) (lf 14026940553) (lf 14026940553)) (node (lf 127005338443943) (lf 16980484301) (lf 127005338443943) (lf 127005338443943)) (node (lf 864792845495894168) (lf 68727664902236) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14027432133) (lf 94569274638376) (lf 14027432133) (lf 14027432133))) (node (node (lf 48930482233367) (lf 7181475939) (lf 48930482233367) (lf 48930482233367)) (node (lf 59376849494028) (lf 130857723101360) (lf 59376849494028) (lf 59376849494028)) (node (lf 35738356244527) (lf 3285391) (lf 35738356244527) (lf 35738356244527)) (node (lf 14698586323) (lf 123157516910646) (lf 14698586323) (lf 14698586323))) (node (node (lf 50579682598938) (lf 4353900032388126785574) (lf 50579682598938) (lf 50579682598938)) (node (lf 11879686289) (lf 2056371) (lf 11879686289) (lf 11879686289)) (node (lf 140200551833759) (lf 3244331) (lf 140200551833759) (lf 140200551833759)) (node (lf 14564368537) (lf 2064508) (lf 14564368537) (lf 14564368537)))) (node (node (node (lf 9887797112474236461060) (lf 139103053766869) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8264866511433774596240) (lf 16040960235) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855785096552431766) (lf 8523833403) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 7047012361) (lf 126454038577176) (lf 7047012361) (lf 7047012361))) (node (node (lf 1812127763) (lf 139652943790238) (lf 1812127763) (lf 1812127763)) (node (lf 1035923583082487970) (lf 17114718443) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12953542829) (lf 140203773386943) (lf 12953542829) (lf 12953542829)) (node (lf 15906480325) (lf 123156577386536) (lf 15906480325) (lf 15906480325))) (node (node (lf 48380659310600) (lf 15504007331) (lf 48380659310600) (lf 48380659310600)) (node (lf 16040452263) (lf 974947) (lf 16040452263) (lf 16040452263)) (node (lf 35738356211743) (lf 3211535) (lf 35738356211743) (lf 35738356211743)) (node (lf 50583441154130) (lf 139650191573046) (lf 50583441154130) (lf 50583441154130))) (node (node (lf 10805829783) (lf 130857454854310) (lf 10805829783) (lf 10805829783)) (node (lf 12953460881) (lf 2007269) (lf 12953460881) (lf 12953460881)) (node (lf 4362592305) (lf 3260747) (lf 4362592305) (lf 4362592305)) (node (lf 6241869851) (lf 139653010145376) (lf 6241869851) (lf 6241869851)))) (node (node (node (lf 1433745) (lf 123709890928797) (lf 1433745) (lf 1433745)) (node (lf 15302230184) (lf 68726792429613) (lf 15302230184) (lf 15302230184)) (node (lf 12953526455) (lf 16980599019) (lf 12953526455) (lf 12953526455)) (node (lf 468422745127419912) (lf 94568469331996) (lf 468422745127419912) (lf 468422745127419912))) (node (node (lf 30238247673875) (lf 123709890961617) (lf 30238247673875) (lf 30238247673875)) (node (lf 57177356419080) (lf 1144045712696983726) (lf 57177356419080) (lf 57177356419080)) (node (lf 16980074653) (lf 140203706269886) (lf 16980074653) (lf 16980074653)) (node (lf 1712209) (lf 139649252048936) (lf 1712209) (lf 1712209))) (node (node (lf 119307280507017) (lf 57181383442500) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737416622121) (lf 1007699) (lf 35737416622121) (lf 35737416622121)) (node (lf 106115691372703) (lf 3211543) (lf 106115691372703) (lf 106115691372703)) (node (lf 121510599237829) (lf 1736788) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 14966841503) (lf 7047274537) (lf 14966841503) (lf 14966841503)) (node (lf 12550856883) (lf 16443547861) (lf 12550856883) (lf 12550856883)) (node (lf 12953575609) (lf 3342685) (lf 12953575609) (lf 12953575609)) (node (lf 14967070931) (lf 138553901154406) (lf 14967070931) (lf 14967070931))))))
set_option maxRecDepth 524288 in
private def p1723680 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12c09783ef0472106c18e82c106760ce40b78235042e073c0c944cd839e069a208c3050799103e24082a903be099412a8410821f057c15c810f04ed0b06184831d056e0b0419884c3081d113e26483cd060a113a264c1ed07d1113e184828b07d90fde1fb8400886b094c1f843f7868e0fda0dac1e9089d064e0f081b50325094e18183cd06020fb412980b1076900ce01780330191094e264825306060c0417c83db086a0fb2265c11f0871132612983db06060f3408f843909830f7c23dc44b07d510d61e6828908f50d7e01b806906be0112129c34307de0c041f68435068a11bc1f481ed07be112c12983ea886b0d140c2846f03c60b641f481ed03b20f7a1d0c3d50796089c1d0403980720452042c08500ad03f607e8434870b03e40ac8384886b056c1c241b385a206cc166436b82561302192c32508690d8e077836300890af61fe815907a102d613b827305d6095c1c382bd0169047608e811481170dac045426f84fa09ba245c303091509be1268305014e09ba263c1f1025a0de2262c309061a0a4c09744c388860bf410b833081a70aac17b80d288a309ec22844978512125a129c2a904a508de0fd8236898307c4187418b8316097a246c24d04f60972143c2870919126e1fd8143075101fe03f823485c70bdc24d416586160b9419e416381f60b8a07bc16301ed01e60118165030601e419e44bf83ce0fa225ec0ef06ce0dcc0348319026912ee0448458897308c4193833c802b0054033425b83b20b8412d434b849e0d2a15ec2bd02c60cea25bc121008e019a25ac1e10813061412f428385fa1022129c28304a60bec13242c585720ce403f833a81ef0aec19d40f181ee03ac16280f089670be41a4445f85f2117a258c293061112be0c281e0895b0a24255c2b902be119c13b825701aa02d224bc49708cd12a6144830e894f020c02b44a582460d22251c1610943060c24fc16101d60b140dbc387067e0bbc03e81b6893b0cfc193823489370a4418540b182460a2c0588146885b061c13d842c89330a2c13b449785ce0c22165c19104c9005e00d8353002d034e1468265035e0b4c16580d3057d00d607c8159006911ce144825308e609d20a3c28b061500ee01d8146892b0bd4186449383da0c22225c281030e07a4225449183e20c22247c2f50615123612982748903110c24044658112119207ac0d501ae0cea074c0f501d1122e07c81590219112610d844886c3047c23d82e902290a56008843a850b0a7c12e41a1826a00dc0998135052a01a41b081a081330a14129827504e60af404c4489839a07621bac2b7064a0ce21a5c37504a20d2a1b6c36d06ad121e07e8034890b058408a448380ea04d2240c2fb05520cc21bec2a90751002e005808700ad0d3e1a781ab83ae06ac0ec434f869e0df4108447f830e10b223ec44f0771080e0e5820303ad11ee08f830a88f30a0406040398072012223bc08901060e9a23ac1e70416075a239c27301ae026604c80b488e30a24185446f85ea11b61448308870b0c0c0854383838a0b4a1b8c0f902190da607c810a824f058c093436186e20da21aac38306c1006e1c283550035104e13e841288ab086c22a442f81fa10ba230c12908c1101e17b840688d30934136435982c2060a077c3590035039607780e5004507f60fe81fb067910d615b833a837306c40dc82ce87030ae4166436b80360d541c2836a82e7007c00e817286b30e041ac415f857210d4233415d82be05740114437850611a2078c165086d039e07880e688d705b40b78022834b068c0d2446984a6119a058c2e70161119e15c827282370abc19840ad823602b21bcc293061d06861bc81a088cb079c02b4463808200fc0004451830e1142230c2e50691117e0f6830c888b07ac222445d8482116e03c823686af0d5c00d445983d610fa20bc12b082d115e096841688ab0bb41728249035e0782229c01101810dd61ba81a088a3093412d444f830e0762226c1e70112014a225c25f05c20762223c20b03ca111a224c1c30491111e0c381dc888b021421f4443863a0fc2220c1e9087f004402b443d824a07c41864377830e097a1a7c1a1069e0dda10ac2fb05d6095410a83308877029c13f80be88730bdc146830a886f08cc19f40e981d2008a058c0b104e910d6175833a88430c7421040eb81ee03ac011443385be075a16ec2dd04bd10c606b80d3019110be181815b021905ae1a383b682d305a40b5802282cb058c0b28022885b093412f442b81320322214c2f50611109e07480c8884b03b415882d2836f05bc08a41b5836e06d41984423863a0cc220fc2a9083d108615c833a883f0c7417d8330870f058419d40ad815a057408b40e781ce008a1afc35f06cb0e1c1b2436d870e0db220ec31d06710d761c2835c86e7006c0d08357070e0dca20dc28d0611101e142830a8587029c1364245858609121adc0f90069049e0b0812686a3006c1a8835a824f049c0b280f30046004c2034035860a029c0854007800e00d220cc125082f07bc17c830c882b07141224413849a09721a6c0e102f90d26149830a8003000400d8349070e0d5a1a5c001069a0d2a208c217081f08940d3440d82c2059c0a34215842a08840d3440b803a007c0b84409843a0cc20d2c1a50459101e0648099017110160e280f505a1100e048808d0045) (ReplayFast.packedGroup 6 0x10c01b83ec8087030c2034037806a003c059833303a6099c10b82a9035608540fb8190806b0fac10b82f5001e0a4c252842d030e00d40f483cd02b203e408583ed014209d40ee824b05d60804198829904c100d6059800f05ea0fb41c8828b0921003e1da800f0166085c0e9833300ea1302007c0b3042e0bd419981d300ea010c0f8843d08de08e401a83f907a60a040c382dd02b203e412f82e104a2093c245838504c602940078037078d003e0c380e108f20a840be800f00e6022c0ed8372806b00d413f809d88fe0f42021c1d3066602cc10b804300eb0bd414682a9042a09940c881a30386034c169847301a20272021c217072a0a040c382dd04c6097c12582e1049a0e5c237828903c612240ea818f04ea09cc0d680a1056a02f40bb8334806f04f41ec8133026a033403a803706de0d5402141db840a076a0bdc27f002211040bd80c083ef068c06941cd85a20b4c15282be83570bec14782a9042a0992035c1f9039a01aa00bc34f08650016002801681df0d941ab406986a203bc1bf836700d206ac0eb40698396073403441ab835607dc10841d984aa0e9a0c6c18d03b9063e0c781d884af04f41cf41f5839a075a053c0a708d103f605380fc835b06b40fa834a84ab05141e2415382b2054c1e44253852603a406441a1827e0e920cec24d04fa0a120c2c3470802051e149848e823b0f6c1f880b3868a0fa204ec0b3013903c624181a08167095c05940a3864e069a049c093011e008a00cc147033a061400c80a3008a037e095809506d603c41ac40a3828e028c0ce8019030a105c1ef804502c2037c13c82d701c60ddc1f540e3825610e206fc0450256035e1b0805d008e03ac0c140a3803204ac0ce8185082e1254186830f05d20b9417b80d70146037c0bf80e30412095206bc161023a0e1c089804701ae008c04984a0833b0a2400c812b04ee067200cc0190721067600c819d080e0b5c1298391083209ac1f7828703e20fa4058834107fa0f9c1df81870502097a143c019033a12a2135c019033a0786144848e833b04ac08f81e0828f0a1c02282ad033a00641c8812d04d6051a156c287055a0672159c2f708350ab6256804485370c7419d40b3816609d2143c29b00320e4409281f108320c3418783df05ee09e4143429d83e2125214dc3db07d2026400c8391024a0bd420c830b07be09e4146828787d6061c16b825e84ef0c2c173846684d70b9c028425d821e0c2a0cec19d04a5095616c818703ca0752129c3f106060f320f0c39b06060e2a0cec19d04ba094c12a81f103c20c3a12ac01904a909761298019024a09561cd838d06860e62129c19d0032094c24a81f10721094e00c8125072106760ce83db042e0fda10fc3470801085e1a183ee833b0bd40ce830b03c30a240c2419d803204941cd838d03330d141c9418587e20c041f6416d826a01d41af4115868e0f3a038c2fb044201c205fc2b7034d021617f822500e30acc21140558576008a00cc01905f20bdc16c816c80a30a24233401980320c34129808500a20fc403883db008a04241ef816103c60b640da83eb05c60ed40088055007a045408b82ef0309021600c808506920ed2042c0bf07de01c41ed8019061a078c185827905ae004404283a502820f0c142818b88720faa05fc019069202fa0c2c10101ea02da05fc0bf00320c340f183b5002202140a183a4817f0f6c038c01905b202fc084807102db0f7c0da83ea8213117c1f440bf817e00641a440bf80320c340f1830b04f20ed400884a7074a05b41e1814501330d1c1f74071803210e2028c47100330064091818b05b210440da83ed01860faa00cc3b50032014423d401980a202fc03881e300320f2c1f0801105020422028c04b017e04bc0ba809900a105fe1fa8305079d026605f80990869059e0bf833c817f01c40f1801905b202fc0b3847d0765059e05f847b031502fe1da816700e2014418381e3086a0b640c581d703b206140cc8209017e067406d80e107860ab413282d307060bac11e81bf88d60cf20cec011018209fc1f640bf87ea09fc008816d078a0ab405f80c08333062c16c81e303ae0804129848107dd062e00c83de817f036c16981bf04fe067413580be82db0384060416780e20c1c08784348213015408480be81c70ffc18283d481bf0f2c18283e280e30c2400c82d900e20ecc14681b5077101c61848019051a130200cc01900e204a41ed4071803210d40388307076a014400880df07d60a0405f80a1057209da06fc43700a1028e1fc830507a101c6236801900a30f6c08f804588220fb200cc16d0032048c1a3844e8033085c0ba804b0032048c262401988360c2413c816d02ea10d4025812f08da0d1c08282d7076a0fac1f48011018205ec07180e101be05dc05f825d04be062c196829d05360614051821f074a01bc038805100ea00dc00c804506ba0d4a051c0a100220b5416d81e105e2014401e83ed0232028c0b383d9026604d4066807506d9030e061828682db05d421a825300960b5c0b68123089e022426281e3060e0fbc208831d081e0fb415c82c501d20b3414c805707d609840cc825c82db05b410bc1ed076a12ec1f441df83be099412a81a682db10d41298175009604bc1f7831d0612085c160833b02da0fa410e8283058e0ac412484030819085e129843502ea)) (q (ReplayFast.packedGroup 6 0xe8409f83310532107c1e8848d07a6108415c82c502e2035424c402b802e00a4113813f07b2107c1da814d063a089c17a83310532006e1f58035091a02841f682b90931005e04c800102ea012c00d83e9002e00a600083de80370ecc1db812f08bd005e149800585f2124a000c0cd000a000417a83ee80030d1c1f480010036001417382e500a20bdc01c801702de07140e983ed00e601d414c84508037001417b83ea80170bd41ea4005800a002c02581d3094a07cc1598072801700140e981750096002c09781f30619002e025800503a60a4c060400583d200ac0ba800b0036020c0028045079a01ac1f6401788d60152005c03b005200fc00583a708ee00140f38105001e110c252839d069a0e7c158808b06620e8c10080fb03ae0b7c0e5816d0899002e01d8029027e00fc19581d300960f640748145097e0014005808907860d341da400b800a0f141db800b069a020400b403f807e00a401d81d3094a0e74225837d07520854038828d0595005e07d8017026604d40658068807f00ec01f8028802f0c6418d8016807f088c21182a501ea069c068846b0462024420a4029874a003c01d844302ea013401482290432069c15b837500fe0cea014c175000a00ec007804d027e05141ec804f097e12041f4808908ca1134101817d005200141e683c307d6010401f80dd097a01be103818c809b088c211813f01ea0a9402681a7011a08c425c841d01b205c2027c0f901f60f22026c223084603d415281a70462091420e403b87de0004015c4a500560fb40bd83b480570a2412e4001800202940ba801b895a0a4c15c805102be126420282eb015e05a4162817080030014015811503d20d1c0bf83f501f200dc020803f000e00d402b80a90156021c0008189003500ae00280450056020404383cd047203e401b804d009e0fb401d8035031202ac00dc1dd041a006c0cf8269033500ae0228005079a03e41f681e9005501ae07c802b80ae001e00680090075001600783f102f201bc1ec8151029e01ac082800f0296001c221833d045e0bd40e9804b013608e40f38465089a00ac100820b040e108c14c82b1078603a400283b501c2033a015c1f5047600ac1b1409b801e110c01c83e880df01ac00382f5001e110c0a581d3009603fc08583e901d2113401e8421013501ae03580b307b101ae003806f00d60f32037c083034101ae0ab8155000e07a400784430296042c02b813102960cf411783e9027e0e94105847500de08ec035802b01dd042e14d82f5056e0342003c00707dd03d61578229084503a609181f30929026e19e811901ea02dc001809b05e607fc0e840d18972069c1578221084501be105806e800f001c066c00f07e103060f98308800f029406082e502f2001c252844107690306003814b0073012c01c833b056e12e40d381c305720fb40e983b500e6004413f828d05560b4c06d80c080730cf41198123094a0ba401c4007800e02ce0a683cc800f001c052c34707d10096138819704d9001e1ec8329000e0c44189814b067612e415b83cd004a06a40d34025829605540ab802506e5001e0f4800680eb03a414982d2800f0f64194817902960cec15b833d046612e40ba804b03a60154003812f087201ca003c1c501d20a4c1c18299065e083c0d383a503760244003805680e713041da4025804a015619e833b0466015201dc10b021a02ac0548462801f02cc0c7800f02ee085a007c217001e05d408e82f5066601d40f6841a801f085c01d80cd07b20ccc00c800f00e60ecc068823903da08740a9831f064206440d34073802201cc052834507e611e425380e103b10476199811c80e70064007831705ea0f7c0f6821d018601ca0c8c1c308ba1152039c3eb07da0a0403940cd831e033409f8477014a0d1421f83b6819b0c8c066418f8032003c1ef417785ea07b425841638246051a0acc28108a5054e1db80cd83da087414180cd004d006e00d837b038105260ba814880e7093403940d385f2030c25283ba81a30d141db40c385f207b423640a583d60fa201dc0a5018600ec199817505f2029e053841a807705d419980a5014e0d0c01d83fb01a20ee4096849481a300ec052833302ea0d0c1fd80a701a211bc1fc40d1814a030c01d833308320f4415e835a8077029401d833302ea131c08e403b814a030c01d81750666029c17c806188da0fb201dc343014a030c1998175023a0be4053824d083203441de80d300c20a0c158803a80c30c7c190845f034e0184224407380e6072425a40d3843a0c8c1418299055e0a940d381cf095e0982068c175049a0ccc08e82f9014e09f4069827d049a0d6c1ea80d1043a0f6425a8317039201ca069c2f902b2054c068c3d50646087414184b5019b0abc15284cc8187029400c800f02ea0ccc05380c3079604741a183e5019a131c1d940cd82b20064007835b08de0f8a061c019001e0ccc0ba811d024a0a741a183e4814f07c408e40a5814a029c1c48019001e0e3c05ec2f90961029e05283430732066400c800f071e0be4184827908360064007838f05f20874053846f072d029e1ca824d096a0bb419882990825029600c800f071e07b40cc408b827e095a021c305008501ce00c8162804f0bf40c94005804e0012021c27d014d00de00c8370806b00641b4401785be005a007c00f006a) (ReplayFast.packedGroup 6 0xb2404780b080330f6c00bc00f0011001e0018017000e0f6c00783d7024a01c410f4007802e04ac038800707dd005e00b8019079a00ec1da4019802e000c1ed800f07ae0efc0928184802f005c001801b07b6003c1eb841907cd005e13f847f07d5002600183f0800f0d1c1a08006800b030c1fe400380120fac001842d0009000e0018051008a04b4034400980060acc0318438800b0f7c00181ef00520f7c0018419079a000c00282f903de003403040058006115c1da40038722000c1ed8009011211640024009805a0acc1f58003004200241ed8019002e0e4200cc0030042002401a8023003202ec097816f08d6027c016804308260a6405f80bd004a0cdc0188091034d010e21683de805b000c004802d07b500d601080bb00be0062011c0230012000c1ed8029005b13240594023864a008413e802506760cf415d80990136008c04f81a708260a6421683df0992023412680a9005a10240de402585ca0bb4193827d049a10b40d383df0992023425a40098042006400183db024a01fc02e8025006a010c19483d900120f32021c33b056a010c1e6403580fe00a615983ea804b01fc02e8019024a00840a5835b0799008600c800307b600141c8812d0769006608483df0872006402e842d07d50066084800307b600a403f8390800700640018021025200d41f582f7051a012c012827f00920aac0d982d3056a06bc132824b05860342024c049056e028c02482b7034e012c0108129004a04ac0ba816706660264003843b00220e42024c021025200d400183eb051a0acc16882cd0546016405080a300920cea02cc0a30671012e010803982520ed201ac1810043062c001c059006a000c01c83cc80070e4401a8059004202ec025844b07be042400183cc806b008405d803480b3008405d802500ab003408f83cc809f013c0644021876a03cc09483490526014417c827b07be061c02c839100aa008202cc12906920be41ef846101ee03cc03c801d0082078c02580b7013e032c03a40218256014c045802105760292029c12b012d01261998175000e052c012835b076900d60068024800f0f6c1e6811f01a60fc40b0805900060aec01a80930945000e0b0811f00b2009415d800300a6001c024835900fa127c0b2405382c2014a001c0030206021a069c3db079a00ac020803b016d034626583cc80b305840db8058808f011c0c140bd817a0f0a05fc0bf0785033e10781dc812f024c0c1401f803e008404b40cb8532096a063c3fd001e0f72059c029072100ce16881b3005f02d4019801f005e013e215804e80fb0584010807d00a7014c24240a5867e02cc19d40318132029401881be818b089408d40c1826e0f0a047c01d011e01f400a40bf854e02fa05cc141078502be24d83dc815b050c1ed406782b603c4217405f808a01a202dc2f9015d01660b0838701660cfa023c2d105a60a5c01f403b80ce016402f803b008e048407382530222060a02cc06700b60164056405b80b6019a056c12100ce011c07380c102220a4c0644067824202b404980c500ce02e403f40c582420314009815d022d02e60568093017204840a383f106820fba061c34107f502e60b080b9018e0d82060c121030612dc07340ab888e0eaa045c0950305009e26484010886022c17e8259004e0c241638330804f13240458027015202ac0e7845a80af015c21340bf856e0dd404d80bd81ca0b3a029c1170202014a059c327016502be26483088123024404680aa806302bc01880aa8173047c1ac40978472025a05bc23903e502d611c81c6816708e411a40b1848e0fa2057c24307d102ae12083e8815309241f440a584260fa204ac09507d1028611e83e8813f07141f4409b84660fa204cc23107d102460e183e8811b086c1f4408b843a0fa203fc1f107d101b603f83e880d301b4034408780a6044a028c08305ce0142026c12b06160b9c0264085841e10cc197403f84ce00fa041c47107d9009601283ec80a301441f6408184ce073203fc0c307d901de23983ec80e307841f6406d821e0fb2035c0b107d901a625583ec80bb125c1f64057815e0fb202ac267024d014e13380b6809f099c05c404d84ea0fb2022c28907d901060948378807f036415f403b81260174056403982c2037c01a849f06b2023c04980f70576127201ac12b01ae0c3a012c289057202d200dc41707bd005e0708158801b0a04126826f0876065412f4001801e0f9c000839a80130534243400780ee0122002c001000a001c00483b305ea0c7419982b108460a0c2618225034e0adc1ba807f05350026003800500120bd419982b1052603b421184c3059a089405f400985ea05140ba82b105261294258813d084610940d8823f0456071c20581fc800f0ed4014800703da02941f74007817a00a2002c3b5005200ac1da8017000a0e941e68029052600d421481e301060fac00c80f900ae00240068053004a05f400d800701b60a641c083ec804b052c0aa81070536108423182b507da0944012403585ea0a44214808506660aa420f84c303bd005e0a480058002005c00281630766089c20f809e800b00140008017075e00ac1e04005802e00d41de816b000a0ee414f800107661234069400580020ecc146800502d500d600b80290057048c25940178002005c18e82f5065601b40ba802b0762))) (q (q (ReplayFast.packedGroup 4 0x3140178047003e0202005c013000e002400b83db002a0ef4149830b0036002c216806a8037061c0f380f9036a111c101806f05be0b841d5813907b2019c1304015885a01c2009c007000a0e640a38388800f00141c88017000d003600b80b907b5001e1f780ad088a0e92002c003000e001417b80a6800f038c002c005052604b400381050006002400783db008203cc03f8341001a014c009807107dd004e04980f3009e011c00980b5034600fc0d9400d800a010403f80f3052604b40038105001a060c0328057086200ca006c005008201fc0798293025a001c08280d501b200cc0264005801a00540018005003a0f640068019002a000c1f7802101720d041d684470035008614f831500360824197401d801a006400a80030272030400e83df00420ff420080230759008601080c28047079414f808480430d04055401d882e0062006c3eb003204ac0388007001a0ed200ac01900fe001c08280030256025418780450042022c20b8015013e05cc05880a9027204ec0fd81a5045a00fc0dc4015825601fc18780210116052c04a8007002a00f401b4007800e01fc00c812b00820c3c13c80450042022c00d8023000e01fc00c812b012a0104187802101160074001809f016208dc054402382ba027200ec01d00f60052010c09501d6) (ReplayFast.packedGroup 3 0xfaa008c0110027001c0028003052604a41ed805b0001004600583b5033a0faa005c00700160f6c08f812900ee001c00583db025200441da400b800a000c00580008023001c08f8009002210ec1e6400b851a016a004c0050721001e00283910012001c1a0800b02120f7a005c0070316002c006c29f030e06d417082608017062c0c381e9000e003406783a4800f0fbc24a83ef0016062c00384c907be001422583908017051c1da4007800e004c21c800b028e0ee2005c0070015004e003843907f5002e00b800508720e5422280ae800f001c00583ef07be0ed400b83db05f2020c0028003052603cc230802b0286)) (q (ReplayFast.packedGroup 2 0x600b8001000e006408f8013001201dc00180c107b20fc407e83cc801300240088013076a0fac036800700aa0062005c0cd07b5000600280030016003400a83db018e003c0138000802b001c08f83cd002e005414a8008802f004c1da401580da00240058011802601ca006c0110012002c03683df001a) (ReplayFast.packedGroup 1 0xc005800307e200041a0800502ea02b41f74005874a001c0008005088a0e42003c039000d))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723680 : (runProg 5 (evenMask 217) (s1723680,get4 s1723680 0) p1723680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h43 h58 h60 h64 h74 h82 h94 h100 h107 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u26 := (R (R (R Z4026 u43 43) u90 90) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s1723680 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2329,Z4167,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z764,(R u36 Z2663 36),Z764,Z764⟩,⟨(R u121 Z1276 121),(R u57 Z3010 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u94 Z1643 94),Z3823,(R u94 Z1643 94),(R u94 Z1643 94)⟩⟩,⟨⟨(R u71 Z330 71),Z2369,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z917,Z2772,Z917,Z917⟩,⟨Z1428,(R u121 Z3137 121),Z1428,Z1428⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3963,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z499,(R Z2482 u128 128),Z499,Z499⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u120 Z2886 120),(R (R (R Z996 u18 18) u28 28) u148 148),(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨(R u94 Z1540 94),(R u64 Z3267 64),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R (R Z2035 u39 39) u56 56),Z4008,(R (R Z2035 u39 39) u56 56),(R (R Z2035 u39 39) u56 56)⟩⟩,⟨⟨(R u74 Z584 74),(R (R (R Z2566 u18 18) u58 58) u178 178),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1193,(R u57 Z2926 57),Z1193,Z1193⟩,⟨Z1586,Z3425,Z1586,Z1586⟩,⟨Z2164,Z4134,Z2164,Z2164⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z2341,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z777,(R u124 (R u120 Z2678 120) 124),Z777,Z777⟩,⟨Z1361,(R (R u124 (R Z3099 u123 123) 124) u128 128),Z1361,Z1361⟩,⟨(R u36 Z1727 36),Z3940,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨(R u7 Z340 7),Z2375,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z932,(R u120 Z2790 120),Z932,Z932⟩,⟨(R u124 Z1438 124),(R u121 Z3144 121),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z1905,Z3974,Z1905,Z1905⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z2487 u128 128),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z1021,(R u120 Z2904 120),Z1021,Z1021⟩,⟨(R u94 (R Z1552 u90 90) 94),Z3319,(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨Z2064,Z4034,Z2064,Z2064⟩⟩,⟨⟨(R Z621 u5 5),Z2604,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u120 Z1215 120),(R u121 Z2934 121),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1594,Z3449,Z1594,Z1594⟩,⟨(R u36 Z2238 36),(R (R Z4140 u43 43) u107 107),(R u36 Z2238 36),(R u36 Z2238 36)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z2353,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z799,(R u124 Z2688 124),Z799,Z799⟩,⟨Z1384,(R u57 Z3110 57),Z1384,Z1384⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R Z3952 u43 43) u107 107),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩⟩,⟨⟨(R u71 Z369 71),Z2411,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z952,(R u120 Z2794 120),Z952,Z952⟩,⟨Z1447,(R Z3205 u128 128),Z1447,Z1447⟩,⟨(R u101 Z1933 101),Z3982,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u57 Z2497 57),(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R u120 Z2910 120) u128 128),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1556,Z3328,Z1556,Z1556⟩,⟨(R (R Z2112 u97 97) u107 107),Z4044,(R (R Z2112 u97 97) u107 107),(R (R Z2112 u97 97) u107 107)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R Z2620 u179 179),(R (R (R Z678 u10 10) u30 30) u142 142),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,⟨Z1225,(R u121 Z2944 121),Z1225,Z1225⟩,⟨Z1600,Z3613,Z1600,Z1600⟩,⟨(R u124 Z2268 124),(R (R Z4146 u43 43) u107 107),(R u124 Z2268 124),(R u124 Z2268 124)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z2365,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2753,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1393 u123 123),(R u57 Z3123 57),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u36 Z1834 36),Z3958,(R u36 Z1834 36),(R u36 Z1834 36)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z2435,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z969 u67 67),(R u120 Z2837 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u94 Z1529 94),(R (R Z3258 u123 123) u128 128),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u101 Z1939 101),Z3993,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u74 Z573 74),Z2541,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u71 Z1175 71),(R u57 Z2921 57),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1560,Z3386,Z1560,Z1560⟩,⟨(R (R (R Z2141 u10 10) u58 58) u170 170),(R (R Z4057 u43 43) u107 107),(R (R (R Z2141 u10 10) u58 58) u170 170),(R (R (R Z2141 u10 10) u58 58) u170 170)⟩⟩,⟨⟨(R u71 Z740 71),Z2647,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u124 (R u121 Z2975 121) 124),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u64 Z1616 64),Z3670,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u37 Z2294 37),Z4153,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2330,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z770,(R u120 Z2674 120),Z770,Z770⟩,⟨(R u121 Z1277 121),(R u57 Z3012 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1657 u128 128),Z3854,(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2371,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z921,(R u120 Z2780 120),Z921,Z921⟩,⟨(R u124 Z1429 124),(R u121 Z3138 121),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u101 Z1892 101),Z3964,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z2484 u128 128),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u82 Z998 82),(R u120 Z2888 120),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u94 Z1542 94),(R u64 Z3268 64),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u120 Z2051 120),(R (R Z4009 u43 43) u107 107),(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨(R u74 Z588 74),(R (R (R Z2567 u18 18) u58 58) u178 178),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1199,(R (R (R u57 Z2929 57) u58 58) u185 185),Z1199,Z1199⟩,⟨Z1588,Z3427,Z1588,Z1588⟩,⟨Z2223,Z4135,Z2223,Z2223⟩⟩⟩,⟨⟨⟨Z158,Z2342,Z158,Z158⟩,⟨Z780,(R u124 Z2682 124),Z780,Z780⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u36 Z1728 36),Z3943,(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩,⟨⟨(R u7 Z341 7),Z2377,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z935,(R u120 Z2791 120),Z935,Z935⟩,⟨(R u124 Z1439 124),Z3158,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R u37 Z1910 37),Z3978,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z546,Z2488,Z546,Z546⟩,⟨Z1025,(R (R u120 Z2906 120) u128 128),Z1025,Z1025⟩,⟨Z1553,Z3321,Z1553,Z1553⟩,⟨(R u57 Z2070 57),Z4041,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R Z625 u5 5),Z2614,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u120 Z1217 120),(R u121 Z2939 121),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1595,Z3469,Z1595,Z1595⟩,⟨(R u36 Z2241 36),(R (R Z4141 u43 43) u107 107),(R u36 Z2241 36),(R u36 Z2241 36)⟩⟩⟩,⟨⟨⟨Z184,Z2356,Z184,Z184⟩,⟨Z801,(R u124 (R u120 Z2691 120) 124),Z801,Z801⟩,⟨(R Z1389 u123 123),(R u57 Z3111 57),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z3953,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩⟩,⟨⟨(R u71 Z370 71),Z2418,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z958,Z2796,Z958,Z958⟩,⟨(R (R Z1469 u30 30) u157 157),Z3211,(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩,⟨(R u101 Z1934 101),Z3990,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u121 Z2516 121),(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨(R u71 Z1165 71),(R (R u120 Z2911 120) u128 128),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1557,Z3372,Z1557,Z1557⟩,⟨Z2117,Z4045,Z2117,Z2117⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z2641 u99 99) u123 123),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u120 Z1226 120),(R (R u121 Z2945 121) u123 123),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1605,Z3663,Z1605,Z1605⟩,⟨(R (R Z2271 u100 100) u107 107),Z4147,(R (R Z2271 u100 100) u107 107),(R (R Z2271 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2366,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u65 Z853 65),Z2758,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1425,(R u57 Z3124 57),Z1425,Z1425⟩,⟨(R (R u36 Z1840 36) u164 164),Z3959,(R (R u36 Z1840 36) u164 164),(R (R u36 Z1840 36) u164 164)⟩⟩,⟨⟨(R u74 Z479 74),(R Z2457 u176 176),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z970,(R u120 Z2841 120),Z970,Z970⟩,⟨(R u94 Z1530 94),(R (R Z3259 u123 123) u128 128),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u101 Z1941 101),Z3994,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u74 Z574 74),(R (R Z2562 u58 58) u178 178),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1182,(R u57 Z2922 57),Z1182,Z1182⟩,⟨Z1566,Z3390,Z1566,Z1566⟩,⟨(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R Z4071 u43 43) u107 107),(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R (R Z2142 u10 10) u58 58) u170 170)⟩⟩,⟨⟨(R u71 Z748 71),(R u36 Z2650 36),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u121 Z2977 121),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u64 Z1626 64),Z3689,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u101 Z2304 101),Z4156,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2336,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z771,(R u124 Z2675 124),Z771,Z771⟩,⟨Z1341,(R u57 Z3014 57),Z1341,Z1341⟩,⟨Z1712,Z3866,Z1712,Z1712⟩⟩,⟨⟨Z334,Z2372,Z334,Z334⟩,⟨Z922,(R u120 Z2781 120),Z922,Z922⟩,⟨(R u124 Z1430 124),(R u121 Z3142 121),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u101 Z1901 101),(R (R Z3972 u43 43) u107 107),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z2485 u128 128),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u82 Z999 82),(R u120 Z2892 120),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u94 Z1546 94),(R u64 Z3274 64),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u120 Z2057 120),Z4010,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨Z590,Z2588,Z590,Z590⟩,⟨(R u120 Z1212 120),(R u121 Z2931 121),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1589,Z3443,Z1589,Z1589⟩,⟨(R u36 Z2234 36),Z4138,(R u36 Z2234 36),(R u36 Z2234 36)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z2346,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z788,(R u124 (R u120 Z2684 120) 124),Z788,Z788⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z1729,Z3945,Z1729,Z1729⟩⟩,⟨⟨(R u71 Z362 71),Z2380,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z948,(R u120 Z2792 120),Z948,Z948⟩,⟨(R u124 Z1440 124),(R u64 Z3172 64),(R u124 Z1440 124),(R u124 Z1440 124)⟩,⟨(R u37 Z1913 37),Z3979,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z551,(R u57 Z2490 57),Z551,Z551⟩,⟨(R Z1046 u5 5),(R (R u120 Z2907 120) u128 128),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1554,Z3322,Z1554,Z1554⟩,⟨(R u57 Z2074 57),(R (R Z4042 u43 43) u107 107),(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z652,(R Z2616 u179 179),Z652,Z652⟩,⟨(R u120 Z1221 120),(R u121 Z2940 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1597,Z3519,Z1597,Z1597⟩,⟨(R u124 Z2261 124),(R (R Z4142 u43 43) u107 107),(R u124 Z2261 124),(R u124 Z2261 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z2358,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z803,(R u37 Z2710 37),Z803,Z803⟩,⟨(R Z1390 u123 123),(R u57 Z3112 57),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u36 Z1822 36),Z3954,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩,⟨⟨Z386,(R (R Z2430 u103 103) u107 107),Z386,Z386⟩,⟨(R Z964 u67 67),Z2806,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z1470 u30 30) u157 157),(R Z3237 u191 191),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩,⟨(R u101 Z1936 101),(R (R Z3991 u43 43) u107 107),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u121 Z2519 121),(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨(R u71 Z1172 71),(R u57 Z2919 57),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1558,Z3382,Z1558,Z1558⟩,⟨(R (R Z2138 u58 58) u170 170),Z4048,(R (R Z2138 u58 58) u170 170),(R (R Z2138 u58 58) u170 170)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z2644 u99 99) u123 123),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u120 Z1227 120),(R u124 (R u121 Z2973 121) 124),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1606,Z3665,Z1606,Z1606⟩,⟨(R u37 Z2278 37),Z4148,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),Z2367,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2770,(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨Z1426,(R u121 Z3132 121),Z1426,Z1426⟩,⟨(R (R u36 Z1843 36) u164 164),Z3960,(R (R u36 Z1843 36) u164 164),(R (R u36 Z1843 36) u164 164)⟩⟩,⟨⟨Z493,Z2466,Z493,Z493⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2850,(R (R (R Z992 u18 18) u28 28) u148 148),(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨(R u94 Z1535 94),(R (R Z3260 u123 123) u128 128),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z1957,Z3997,Z1957,Z1957⟩⟩,⟨⟨Z579,(R (R (R Z2563 u18 18) u58 58) u178 178),Z579,Z579⟩,⟨Z1184,(R u57 Z2923 57),Z1184,Z1184⟩,⟨Z1584,Z3422,Z1584,Z1584⟩,⟨(R (R (R Z2143 u10 10) u58 58) u170 170),Z4073,(R (R (R Z2143 u10 10) u58 58) u170 170),(R (R (R Z2143 u10 10) u58 58) u170 170)⟩⟩,⟨⟨(R u71 Z749 71),Z2651,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z1248 57),(R u121 Z2978 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z3746,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u101 Z2310 101),Z4157,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z2340,Z141,Z141⟩,⟨Z775,Z2677,Z775,Z775⟩,⟨Z1358,(R u124 Z3098 124),Z1358,Z1358⟩,⟨(R u36 Z1726 36),Z3868,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨(R u7 Z335 7),Z2374,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z926,(R u120 Z2783 120),Z926,Z926⟩,⟨Z1437,(R u121 Z3143 121),Z1437,Z1437⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3973,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z525,(R Z2486 u128 128),Z525,Z525⟩,⟨(R u82 Z1009 82),(R u120 Z2897 120),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R u64 Z3280 64),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R (R Z2059 u100 100) u103 103),Z4012,(R (R Z2059 u100 100) u103 103),(R (R Z2059 u100 100) u103 103)⟩⟩,⟨⟨Z597,Z2594,Z597,Z597⟩,⟨Z1213,(R u121 Z2932 121),Z1213,Z1213⟩,⟨Z1592,Z3446,Z1592,Z1592⟩,⟨Z2236,Z4139,Z2236,Z2236⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z2348,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z790,(R u120 Z2686 120),Z790,Z790⟩,⟨Z1372,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z1372,Z1372⟩,⟨Z1732,Z3951,Z1732,Z1732⟩⟩,⟨⟨(R u71 Z367 71),Z2382,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z950,(R u120 Z2793 120),Z950,Z950⟩,⟨(R Z1441 u90 90),(R (R (R Z3183 u30 30) u58 58) u190 190),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u101 Z1932 101),Z3980,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z553,(R u57 Z2493 57),Z553,Z553⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R (R u120 Z2909 120) u128 128),(R (R (R Z1102 u18 18) u30 30) u150 150),(R (R (R Z1102 u18 18) u30 30) u150 150)⟩,⟨Z1555,Z3324,Z1555,Z1555⟩,⟨(R u121 Z2096 121),Z4043,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R Z2618 u179 179),(R (R (R Z675 u10 10) u30 30) u142 142),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,⟨(R u120 Z1224 120),(R u121 Z2941 121),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1598,Z3521,Z1598,Z1598⟩,⟨(R u124 Z2265 124),(R (R Z4145 u43 43) u107 107),(R u124 Z2265 124),(R u124 Z2265 124)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z2361,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z806,(R u101 Z2729 101),Z806,Z806⟩,⟨(R Z1392 u123 123),(R u57 Z3118 57),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u36 Z1828 36),Z3955,(R u36 Z1828 36),(R u36 Z1828 36)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z2434 u103 103) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z966 u67 67),(R u120 Z2834 120),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u94 Z1528 94),Z3257,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u101 Z1937 101),Z3992,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u121 Z2529 121),(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R u71 Z1174 71),(R u57 Z2920 57),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1559,Z3384,Z1559,Z1559⟩,⟨(R (R (R Z2140 u10 10) u58 58) u170 170),Z4049,(R (R (R Z2140 u10 10) u58 58) u170 170),(R (R (R Z2140 u10 10) u58 58) u170 170)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z2645 u99 99) u123 123),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u120 Z1228 120),(R u124 (R u121 Z2974 121) 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u64 Z1615 64),Z3666,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u37 Z2285 37),Z4152,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z2368,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2771,(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R u124 Z1427 124),(R u121 Z3136 121),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R u36 Z1844 36) u164 164),Z3961,(R (R u36 Z1844 36) u164 164),(R (R u36 Z1844 36) u164 164)⟩⟩,⟨⟨Z496,Z2472,Z496,Z496⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R Z2858 u103 103),(R (R (R Z994 u18 18) u28 28) u148 148),(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨(R u94 Z1536 94),(R (R Z3262 u123 123) u128 128),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2011,Z3998,Z2011,Z2011⟩⟩,⟨⟨Z581,(R (R (R Z2565 u18 18) u58 58) u178 178),Z581,Z581⟩,⟨Z1187,(R u57 Z2924 57),Z1187,Z1187⟩,⟨Z1585,Z3424,Z1585,Z1585⟩,⟨Z2154,(R (R Z4132 u43 43) u107 107),Z2154,Z2154⟩⟩,⟨⟨(R u71 Z751 71),(R u36 Z2657 36),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 Z1274 121),(R u121 Z2980 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u94 Z1633 94),Z3749,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u101 Z2313 101),Z4160,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1723680 ok1723680)
