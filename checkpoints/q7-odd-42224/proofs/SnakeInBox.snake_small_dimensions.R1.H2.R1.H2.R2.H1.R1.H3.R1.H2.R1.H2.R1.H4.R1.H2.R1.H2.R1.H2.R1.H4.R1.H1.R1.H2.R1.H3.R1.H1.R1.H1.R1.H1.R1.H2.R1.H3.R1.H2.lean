import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1859764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 17046683727) (lf 11208532131) (lf 11208532131)) (lf 69823216705591) (lf 1044961022799544484)) (node (node (lf 9887797121270329483268) (lf 3375481) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298467) (lf 12027736546106338197510) (lf 17114718439)) (node (node (lf 117110136283283) (lf 125354526933016) (lf 117110136283283) (lf 117110136283283)) (lf 7449468971) (lf 14430150867) (lf 16712122584)) (node (node (lf 10404369013426501148690) (lf 136351522422836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387137825643986964) (lf 1794139) (lf 3227927))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 24741763391493) (lf 17047486590) (lf 24741763391493) (lf 24741763391493)) (lf 105015911309487) (lf 9076843046387410583718)) (node (node (lf 1433759) (lf 3342721) (lf 1433759) (lf 1433759)) (lf 97318121824421) (lf 1044953874094915720) (lf 974947)) (node (node (lf 47832447000599) (lf 15033663516) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 14295916741) (lf 115457138711704186634747998)) (node (node (lf 4228128799) (lf 12482797626) (lf 4228128799) (lf 4228128799)) (lf 105015642841239) (lf 1745101) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 11806492703664705503264) (lf 16712016103)) (node (node (lf 7674638256168252833928) (lf 12886007872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736881380318601250) (lf 1925339) (lf 135255098540210)) (node (node (lf 6715326495144419672198) (lf 15033761832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879686313) (lf 9076798002144061571270) (lf 3187075)) (node (node (lf 1318945) (lf 117660629778496) (lf 1318945) (lf 1318945)) (lf 11584834533905444192282) (lf 9371954918371161129118) (lf 3195179))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 55531042086981) (lf 7449960491)) (node (node (lf 46731190509587) (lf 17046683655) (lf 46731190509587) (lf 46731190509587)) (lf 59926403964941) (lf 1827023) (lf 17114783975)) (node (node (lf 88520954929289) (lf 125355869110316) (lf 88520954929289) (lf 88520954929289)) (lf 3959840803) (lf 15101272279) (lf 3514795)) (node (node (lf 106113677893785) (lf 15302418532) (lf 106113677893785) (lf 106113677893785)) (lf 12148121757) (lf 15772459235) (lf 3408183)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (lf 69823216672799) (lf 61029942616103)) (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (lf 8486322024707295297670) (lf 15637995717) (lf 140203773485231)) (node (node (lf 99516071190661) (lf 92369446043676) (lf 99516071190661) (lf 99516071190661)) (lf 91277957943850287122169894) (lf 14698569875) (lf 8523833435)) (node (node (lf 1286173) (lf 12214362166) (lf 1286173) (lf 1286173)) (lf 12148056213) (lf 1794259) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 55528088969221) (lf 136354877866086) (lf 55528088969221) (lf 55528088969221)) (lf 140200551866527) (lf 66527500755045)) (node (node (lf 1187857) (lf 10470088732) (lf 1187857) (lf 1187857)) (lf 97318121808009) (lf 630851) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 139648446742556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416605737) (lf 972894631594852500) (lf 115457138711701987074490430)) (node (node (lf 6375596055) (lf 116560715481146) (lf 6375596055) (lf 6375596055)) (lf 135802505322647) (lf 1826911) (lf 3359011))) (node (node (node (lf 73735) (lf 3375461) (lf 73735) (lf 73735)) (lf 99517413499013) (lf 12953575585) (lf 1908965)) (node (node (lf 3422740499) (lf 1695879) (lf 3422740499) (lf 3422740499)) (lf 129205167038635) (lf 5167947789) (lf 8121147479)) (node (node (lf 13745439023113) (lf 139649252048936) (lf 13745439023113) (lf 13745439023113)) (lf 12953460905) (lf 9076798002144061472918) (lf 3252619)) (node (node (lf 18143888220177) (lf 136352327729216) (lf 18143888220177) (lf 18143888220177)) (lf 11585104749883086422042) (lf 123710025113761) (lf 3522861))) (node (node (node (lf 9731907717) (lf 3244399) (lf 9731907717) (lf 9731907717)) (lf 56628540137507) (lf 11953940561512599404548) (lf 130857656139946)) (node (node (lf 46731190542357) (lf 94568200896536) (lf 46731190542357) (lf 46731190542357)) (lf 11068532859376786243596) (lf 14027432081) (lf 16577781943)) (node (node (lf 7969714099905612644488) (lf 100067638165556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170899) (lf 14564384921) (lf 3211529)) (node (node (lf 123705863905425) (lf 17046683715) (lf 123705863905425) (lf 123705863905425)) (lf 864793395117523100) (lf 15772442787) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 15034138710) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 108203214782563847118798886)) (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (lf 26940786663433) (lf 14027382921) (lf 16040730801)) (node (node (lf 6641530511650192507012) (lf 102265050841116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040468655) (lf 46734814781461) (lf 2089087)) (node (node (lf 1279039888305635348) (lf 116560447045686) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 34638307581975) (lf 1843419) (lf 3195163))) (node (node (node (lf 78582687194285503361908741) (lf 3178841) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894275589) (lf 9371810785588751483038) (lf 1621361843598295080)) (node (node (lf 3288473609) (lf 11543830572) (lf 3288473609) (lf 3288473609)) (lf 1044928033423917192) (lf 12175328519692063703106) (lf 679987)) (node (node (lf 100615582834835) (lf 102265856147496) (lf 100615582834835) (lf 100615582834835)) (lf 11215841098488869093392) (lf 48934106488855) (lf 140204243271902)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (lf 1107986125593821334) (lf 123710025195735) (lf 3260711))) (node (node (node (lf 1122439) (lf 3506533) (lf 1122439) (lf 1122439)) (lf 6641602578041397330052) (lf 581699) (lf 2040041)) (node (node (lf 14161191059) (lf 14362402902) (lf 14161191059) (lf 14161191059)) (lf 837765199746654370) (lf 1679557) (lf 8523800631)) (node (node (lf 10330320810210796666888) (lf 105564659515436) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1466419) (lf 48934106603545) (lf 3326211)) (node (node (lf 10625473221738958618640) (lf 1695939) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1532085) (lf 1859683) (lf 3260721))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (lf 88859811120685952352403462) (lf 15369674949) (lf 1639370194860736556)) (node (node (lf 29139004465157) (lf 105563317338136) (lf 29139004465157) (lf 29139004465157)) (lf 11611185293) (lf 1712273) (lf 70926621024345)) (node (node (lf 972865490711117960) (lf 13087703092) (lf 972865490711117960) (lf 972865490711117960)) (lf 12550824099) (lf 123709622493337) (lf 3211535)) (node (node (lf 8265006124671624773776) (lf 14362001487) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244511) (lf 59930162274341) (lf 3473723)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 139652339056726) (lf 29140078338083) (lf 29140078338083)) (lf 106115691372703) (lf 128108608413863)) (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (lf 89464347790445215167578120) (lf 15638143185) (lf 15973613744)) (node (node (lf 30238247673875) (lf 10469629980) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 12544182333624451366932) (lf 70927023726655)) (node (node (lf 1286293) (lf 126456051843126) (lf 1286293) (lf 1286293)) (lf 11437512784544503578646) (lf 1843413) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (lf 99517413499043) (lf 70922862469153) (lf 128108608659625)) (node (node (lf 14026940553) (lf 12214919222) (lf 14026940553) (lf 14026940553)) (lf 32438747504683) (lf 1794255) (lf 2023603)) (node (node (lf 118209782161559) (lf 11274936360) (lf 118209782161559) (lf 118209782161559)) (lf 11879702697) (lf 103367511405016791359471638) (lf 70927023808577)) (node (node (lf 14966579355) (lf 13087801408) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 140202833862815) (lf 3408169))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (lf 8412526040113757855876) (lf 1630403) (lf 1925227)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (lf 1417261) (lf 778319) (lf 17114800375)) (node (node (lf 10330573015638421438472) (lf 13892943916) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3557187603) (lf 123709622509781) (lf 3424517)) (node (node (lf 106113677910169) (lf 14362894422) (lf 106113677910169) (lf 106113677910169)) (lf 12953493677) (lf 7181492323) (lf 3473717))) (node (node (node (lf 6198790635083801870468) (lf 3473779) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617059377319) (lf 125908377182341) (lf 13503584176538449985582)) (node (node (lf 86321931657363) (lf 13892780056) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 6107603027) (lf 1693419988264484952)) (node (node (lf 50029725442067) (lf 117659824472116) (lf 50029725442067) (lf 50029725442067)) (lf 1387137825643986964) (lf 16711950553) (lf 3326223)) (node (node (lf 2886000675) (lf 15301640271) (lf 2886000675) (lf 2886000675)) (lf 69823350956087) (lf 13134568224772871192612) (lf 3277119))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 17047347326) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 125909249589412)) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (lf 127005875364007) (lf 15503909063) (lf 16040911023)) (node (node (lf 86321931657349) (lf 126454038577176) (lf 86321931657349) (lf 86321931657349)) (lf 4228243495) (lf 14295916691) (lf 136905708339416)) (node (node (lf 102814874558611) (lf 139650057355316) (lf 102814874558611) (lf 102814874558611)) (lf 169328347742228) (lf 6107586587) (lf 3277079))) (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 126459138850916) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 9076870068535266164902)) (node (node (lf 1695903) (lf 10200743943) (lf 1695903) (lf 1695903)) (lf 92919941079177) (lf 1044953874766020744) (lf 974931)) (node (node (lf 30238650327059) (lf 125354795368476) (lf 30238650327059) (lf 30238650327059)) (lf 26941189365801) (lf 14295916693) (lf 115457138711704186634747966)) (node (node (lf 6375612447) (lf 13087752250) (lf 6375612447) (lf 6375612447)) (lf 100617327796375) (lf 1745053) (lf 3178785))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 11806492703664705503264) (lf 136904835915945)) (node (node (lf 1204243) (lf 1597575) (lf 1204243) (lf 1204243)) (lf 129204361732267) (lf 1053962173398220994) (lf 2023543)) (node (node (lf 7895918115861830975622) (lf 125355600674856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953460909) (lf 8191327264458147414166) (lf 3195139)) (node (node (lf 18144022470681) (lf 15033958464) (lf 18144022470681) (lf 18144022470681)) (lf 11585104751532957909034) (lf 9371950412022486253726) (lf 3391789))) (node (node (node (lf 9739988966106397196292) (lf 3309933) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 56628003282983) (lf 46734412128261) (lf 16040943843)) (node (node (lf 46732801122323) (lf 17046757502) (lf 46732801122323) (lf 46732801122323)) (lf 59926672416781) (lf 1958095) (lf 17114783959)) (node (node (lf 119307817394327) (lf 126455380754476) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 136904298930391) (lf 3547567)) (node (node (lf 123705863938201) (lf 15436636262) (lf 123705863938201) (lf 123705863938201)) (lf 1482925) (lf 15369789603) (lf 3424567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211591) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (lf 96114251527134608856825886) (lf 57731273252903)) (node (node (lf 385041) (lf 3506553) (lf 385041) (lf 385041)) (lf 1384489) (lf 13356277897) (lf 140203773452463)) (node (node (lf 117108257235077) (lf 94568469331996) (lf 117108257235077) (lf 117108257235077)) (lf 11879702699) (lf 8043744303020015894674) (lf 8523833403)) (node (node (lf 18143888236565) (lf 13087719478) (lf 18143888236565) (lf 18143888236565)) (lf 99517749035156) (lf 14967070931) (lf 3424537))) (node (node (node (lf 2483200005) (lf 3408215) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338053) (lf 139653412798566) (lf 29140078338053) (lf 29140078338053)) (lf 140200551833775) (lf 57731273498665)) (node (node (lf 1140957193) (lf 11274616839) (lf 1140957193) (lf 1140957193)) (lf 792726454291169416) (lf 745551) (lf 1007667)) (node (node (lf 84023517438318590189256710) (lf 94569274638376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 26941055115281) (lf 1761367) (lf 115457101795695841518534718)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (lf 855784546461073558) (lf 69825364451415) (lf 3457315))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (lf 125906229502117) (lf 12953460897) (lf 15638241449)) (node (node (lf 82814444134824463330082835) (lf 14227767303) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102816082649251) (lf 7315496973) (lf 8121147447)) (node (node (lf 48929945346069) (lf 98967589650476) (lf 48929945346069) (lf 48929945346069)) (lf 11879653521) (lf 9076798001593970114710) (lf 3260675)) (node (node (lf 35736342732825) (lf 139650862661696) (lf 35736342732825) (lf 35736342732825)) (lf 12819325099) (lf 15101272273) (lf 3359023))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 14295867589) (lf 59930565189677)) (node (node (lf 29138736029701) (lf 98966247473176) (lf 29138736029701) (lf 29138736029701)) (lf 11879686315) (lf 14027432081) (lf 16577650871)) (node (node (lf 972865490711134356) (lf 102266661453876) (lf 972865490711134356) (lf 972865490711134356)) (lf 12550856883) (lf 136903762043033) (lf 3227913)) (node (node (lf 123708011454617) (lf 17047249022) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 8634112179769926238370) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 24741763391523) (lf 125358687682646) (lf 24741763391523) (lf 24741763391523)) (lf 106115691405471) (lf 108203214755541699262988326)) (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (lf 26940786647049) (lf 15638143175) (lf 15973810384)) (node (node (lf 7822122132367603810436) (lf 105563585773596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11745452199) (lf 48933972254741) (lf 70927023825007)) (node (node (lf 1279038238836817932) (lf 117659958689846) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 65424633159703) (lf 1794261) (lf 3244315))) (node (node (node (lf 9463472261) (lf 3227993) (lf 9463472261) (lf 9463472261)) (lf 95119098552483) (lf 1581121) (lf 15638257893)) (node (node (lf 3288604689) (lf 12080021511) (lf 3288604689) (lf 3288604689)) (lf 1044931881915957384) (lf 1695949) (lf 13651140118577370775602)) (node (node (lf 118207768879251) (lf 105564391079976) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 52232641372183) (lf 140204243271870)) (node (node (lf 14966595743) (lf 136351925076026) (lf 14966595743) (lf 14966595743)) (lf 1107989974220062870) (lf 140202833862875) (lf 3309863))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (lf 8412526040113757855906) (lf 680003) (lf 16712016041)) (node (node (lf 10403111059) (lf 1835015) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 1679501) (lf 7986798679)) (node (node (lf 10330573015638421454868) (lf 11543273516) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3691421747) (lf 66526426882073) (lf 3350935)) (node (node (lf 10625612834976808763408) (lf 14227767363) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 12550774941) (lf 6913040483) (lf 3375413))) (node (node (node (lf 10268844169) (lf 3359091) (lf 10268844169) (lf 10268844169)) (lf 96218610196643) (lf 14295801989) (lf 1957999)) (node (node (lf 46731190509573) (lf 10201096216) (lf 46731190509573) (lf 46731190509573)) (lf 792728653582860428) (lf 15101206673) (lf 13872528070710259417176)) (node (node (lf 1269787) (lf 12080242740) (lf 1269787) (lf 1269787)) (lf 12550824083) (lf 16711885013) (lf 3244303)) (node (node (lf 8265006124671490523280) (lf 14362992726) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956091) (lf 13134568226422340206660) (lf 3506491)))) (node (node (node (node (lf 1597587) (lf 3195219) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 15302656100) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117047) (lf 9076870068535266394310)) (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (lf 10920940888539839889416) (lf 1044953874766020804) (lf 130857454665904)) (node (node (lf 47830433718291) (lf 13892812828) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 1531270608053633044) (lf 70927023595583)) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (lf 11437512780695877238806) (lf 15101239453) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (lf 125905692565667) (lf 1441187619047604256) (lf 16712016103)) (node (node (lf 11879587985) (lf 12482723847) (lf 11879587985) (lf 11879587985)) (lf 32438613270563) (lf 1925327) (lf 1859795)) (node (node (lf 100615985488019) (lf 13892911144) (lf 100615985488019) (lf 100615985488019)) (lf 12953460911) (lf 122610110881943) (lf 211114890608704)) (node (node (lf 12819095703) (lf 12885549120) (lf 12819095703) (lf 12819095703)) (lf 34638576050203) (lf 140202699612375) (lf 3424553))) (node (node (node (lf 13745036271621) (lf 3539303) (lf 13745036271621) (lf 13745036271621)) (lf 1368103) (lf 1728707) (lf 7449976939)) (node (node (lf 29138736029715) (lf 15436144742) (lf 29138736029715) (lf 29138736029715)) (lf 26941055131685) (lf 909391) (lf 16712130791)) (node (node (lf 88520954929301) (lf 116559775957036) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 14564384981) (lf 3449251)) (node (node (lf 123705863954585) (lf 1835075) (lf 123705863954585) (lf 123705863954585)) (lf 1581237) (lf 6913024035) (lf 3506485))) (node (node (node (lf 24740957921293) (lf 3506547) (lf 24740957921293) (lf 24740957921293)) (lf 127005338443943) (lf 8412670172895966150788) (lf 16040943847)) (node (node (lf 99516071190675) (lf 116558433779736) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 5704933395) (lf 1693423836756508760)) (node (node (lf 50031738724379) (lf 15033860148) (lf 50031738724379) (lf 50031738724379)) (lf 169328347856932) (lf 15101272217) (lf 3490067)) (node (node (lf 6644097059) (lf 15302516836) (lf 6644097059) (lf 6644097059)) (lf 69823350956079) (lf 13134568226422339960868) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 117661971955796) (lf 12013838499) (lf 12013838499)) (lf 69823216705567) (lf 127558718357668)) (node (node (lf 918828892453732493) (lf 3424633) (lf 918828892453732493) (lf 918828892453732493)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 17114718383)) (node (node (lf 99516339658901) (lf 136349643374616) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 14698602707) (lf 16712007896)) (node (node (lf 102815008776339) (lf 102266795671606) (lf 102815008776339) (lf 102815008776339)) (lf 12148170917) (lf 12765696389844703002650) (lf 3326231))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902597) (lf 136354743648356) (lf 29139809902597) (lf 29139809902597)) (lf 140200551866551) (lf 9076870067985174806694)) (node (node (lf 1695919) (lf 10201653272) (lf 1695919) (lf 1695919)) (lf 128104447402149) (lf 1044953874766004360) (lf 974899)) (node (node (lf 47832446984211) (lf 126454307012636) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622125) (lf 14564368581) (lf 115457138711704186634616894)) (node (node (lf 2080595991) (lf 12482895930) (lf 2080595991) (lf 2080595991)) (lf 105015642742935) (lf 1679517) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3342687) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 1441222253865205792) (lf 15638257833)) (node (node (lf 1543675923) (lf 1695751) (lf 1543675923) (lf 1543675923)) (lf 102815948431523) (lf 1679437) (lf 8523817079)) (node (node (lf 7896026205551422750854) (lf 126455112319016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11879686289) (lf 9076798002144061571222) (lf 3219847)) (node (node (lf 35736342749213) (lf 125357211287616) (lf 35736342749213) (lf 35736342749213)) (lf 11585104751532957909018) (lf 15101321433) (lf 3440941))) (node (node (node (lf 9740061023700435124228) (lf 3162479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 56628540153895) (lf 55531042021381) (lf 16040943787)) (node (node (lf 15944596496389) (lf 85772107743256) (lf 15944596496389) (lf 15944596496389)) (lf 11068262641749675245580) (lf 15101206733) (lf 17114783927)) (node (node (lf 119307280507017) (lf 136350985551916) (lf 119307280507017) (lf 119307280507017)) (lf 12282405043) (lf 123709622509721) (lf 3383707)) (node (node (lf 123705863938193) (lf 16643981379) (lf 123705863938193) (lf 123705863938193)) (lf 1482909) (lf 15772475619) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (lf 96114251522628260181950494) (lf 61029808365607)) (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (lf 26940786663461) (lf 14564335815) (lf 9372022478413690945710)) (node (node (lf 117110136316053) (lf 98966515908636) (lf 117110136316053) (lf 117110136316053)) (lf 11879702695) (lf 1744981) (lf 8255266875)) (node (node (lf 18143888236557) (lf 12214460470) (lf 18143888236557) (lf 18143888236557)) (lf 1499191) (lf 14967070875) (lf 3490073))) (node (node (node (lf 4630683653) (lf 3473751) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 139654620758136) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 66527500754985)) (node (node (lf 3288473613) (lf 11275395112) (lf 3288473613) (lf 3288473613)) (lf 1044931881915957412) (lf 876623) (lf 811091)) (node (node (lf 84023517546408279781031942) (lf 98967321215016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416605713) (lf 48934106587159) (lf 140204310388959)) (node (node (lf 10805829787) (lf 15033909306) (lf 10805829787) (lf 10805829787)) (lf 1107989974220161190) (lf 69825364418591) (lf 3211559))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (lf 125905692565637) (lf 106115624206496) (lf 16712016101)) (node (node (lf 10134659219) (lf 14228185172) (lf 10134659219) (lf 10134659219)) (lf 129204361715875) (lf 14027432133) (lf 8523800679)) (node (node (lf 48929945346057) (lf 100067101294636) (lf 48929945346057) (lf 48929945346057)) (lf 12953460881) (lf 1777753) (lf 3285391)) (node (node (lf 35736342732817) (lf 1695811) (lf 35736342732817) (lf 35736342732817)) (lf 855786745484361882) (lf 123709622460577) (lf 3178801))) (node (node (node (lf 10268778629) (lf 3309935) (lf 10268778629) (lf 10268778629)) (lf 88858040197222780681601030) (lf 15369609413) (lf 59930162339885)) (node (node (lf 46730922074117) (lf 100065759117336) (lf 46730922074117) (lf 46730922074117)) (lf 11611234469) (lf 1843409) (lf 2039929)) (node (node (lf 972861642219094152) (lf 105565196386356) (lf 972861642219094152) (lf 972861642219094152)) (lf 12282388643) (lf 15101272277) (lf 3326221)) (node (node (lf 123708011454609) (lf 14227767375) (lf 123708011454609) (lf 123708011454609)) (lf 35738356244535) (lf 1876069) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 126458199326806) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117051) (lf 108203214782563847118569510)) (node (node (lf 9961593105864873607174) (lf 3359103) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 57727649128457) (lf 15637995657) (lf 15973810352)) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226795) (lf 1531272257522516036) (lf 70927023824991)) (node (node (lf 1279039888305586188) (lf 15033876534) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 11437260579116744491030) (lf 1794205) (lf 3277083))) (node (node (node (lf 10000343173) (lf 3342681) (lf 10000343173) (lf 10000343173)) (lf 99517145063587) (lf 70922862583857) (lf 136904835916005)) (node (node (lf 10805715081) (lf 12080701492) (lf 10805715081) (lf 10805715081)) (lf 1044931881915941000) (lf 1679555) (lf 2023651)) (node (node (lf 100615985504407) (lf 11274838056) (lf 100615985504407) (lf 100615985504407)) (lf 11879702701) (lf 103367511432038939215151174) (lf 140204243140798)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (lf 9076653868811560468630) (lf 140202833862871) (lf 3326247))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (lf 8412490009117514285188) (lf 811075) (lf 1908905)) (node (node (lf 14161207443) (lf 1835143) (lf 14161207443) (lf 14161207443)) (lf 1053944579064430763) (lf 1695823) (lf 7986798647)) (node (node (lf 10330573011789929414664) (lf 13087637548) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959857203) (lf 66526426865689) (lf 3391749)) (node (node (lf 88521357631641) (lf 14228676692) (lf 88521357631641) (lf 88521357631641)) (lf 1532077) (lf 7181475939) (lf 3391797))) (node (node (node (lf 11342585993) (lf 3391859) (lf 11342585993) (lf 11342585993)) (lf 100616656707747) (lf 15369543813) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 1728595) (lf 1693423836756623464)) (node (node (lf 32437673631771) (lf 13893009460) (lf 32437673631771) (lf 32437673631771)) (lf 6863008549520194945170) (lf 14564368537) (lf 3260687)) (node (node (lf 1335331) (lf 1835087) (lf 1335331) (lf 1335331)) (lf 35738356211759) (lf 13134568226422340206628) (lf 3522875)))) (node (node (node (node (lf 1597603) (lf 3375445) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 15436873830) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117039) (lf 9076870068535266394278)) (node (node (lf 1302663) (lf 3539327) (lf 1302663) (lf 1302663)) (lf 10920940892388331929608) (lf 972891882010476680) (lf 15570960560)) (node (node (lf 30238650343447) (lf 116558702215196) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 1531272257522401300) (lf 69827243663455)) (node (node (lf 2214846491) (lf 139650191573046) (lf 2214846491) (lf 2214846491)) (lf 11437512784544503480342) (lf 1843405) (lf 3473693))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 125906229436579) (lf 1441222253865320496) (lf 1908967)) (node (node (lf 14027071633) (lf 12483354682) (lf 14027071633) (lf 14027071633)) (lf 58827831877675) (lf 1794243) (lf 1859763)) (node (node (lf 118209782145171) (lf 116559507521576) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766697) (lf 122609976631495) (lf 211114890559552)) (node (node (lf 14966579351) (lf 13893107776) (lf 14966579351) (lf 14966579351)) (lf 67624193450011) (lf 140202699579551) (lf 3457321))) (node (node (node (lf 22541129293829) (lf 3178857) (lf 22541129293829) (lf 22541129293829)) (lf 30239321546787) (lf 1859779) (lf 7315742763)) (node (node (lf 46730922074131) (lf 16643981319) (lf 46730922074131) (lf 46730922074131)) (lf 26941055131661) (lf 1712335) (lf 16712130775)) (node (node (lf 84122774184073) (lf 117659287601196) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 136903762043093) (lf 3457285)) (node (node (lf 123708011454623) (lf 1835203) (lf 123708011454623) (lf 123708011454623)) (lf 1581229) (lf 7181459491) (lf 3522869))) (node (node (node (lf 24740957888517) (lf 3539315) (lf 24740957888517) (lf 24740957888517)) (lf 127005875314855) (lf 1630279) (lf 17114718443)) (node (node (lf 117108257235091) (lf 117657945423896) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 5839151123) (lf 136905708339416)) (node (node (lf 10404224882845128286226) (lf 125356405981236) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 169328347856916) (lf 136904298930329) (lf 3162391)) (node (node (lf 6644129827) (lf 16643981391) (lf 6644129827) (lf 6644129827)) (lf 69823350956063) (lf 127558718603460) (lf 3375425))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 15034122324) (lf 15235063971) (lf 15235063971)) (lf 69823216672815) (lf 1892455)) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (lf 8486285992611741450374) (lf 14027382981) (lf 140203773485287)) (node (node (lf 117108525703317) (lf 139648178307096) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 14430134419) (lf 8523833451)) (node (node (lf 981886983952629915) (lf 105565330604086) (lf 981886983952629915) (lf 981886983952629915)) (lf 12148170901) (lf 1827035) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 139653278580836) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866543) (lf 1908841)) (node (node (lf 927837191354318982) (lf 10469212167) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318121824393) (lf 647245) (lf 1007715)) (node (node (lf 47832447049751) (lf 136349911810076) (lf 47832447049751) (lf 47832447049751)) (lf 35737416622121) (lf 14295802005) (lf 115457138711704186097745982)) (node (node (lf 4228112407) (lf 13893058618) (lf 4228112407) (lf 4228112407)) (lf 135802505322663) (lf 1008926177527169180) (lf 3277089))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 12953575601) (lf 16712016101)) (node (node (lf 1812127763) (lf 1105999) (lf 1812127763) (lf 1812127763)) (lf 129204227498147) (lf 7315497029) (lf 8121147495)) (node (node (lf 1253401) (lf 136350717116456) (lf 1253401) (lf 1253401)) (lf 106114751733905) (lf 9076770979996205891734) (lf 3227907)) (node (node (lf 35736342749209) (lf 126456722931776) (lf 35736342749209) (lf 35736342749209)) (lf 11585104751532957843482) (lf 15101321425) (lf 3457325))) (node (node (node (lf 92918464454789) (lf 3211631) (lf 92918464454789) (lf 92918464454789)) (lf 30239724199971) (lf 11953868503918561476612) (lf 15772442795)) (node (node (lf 29139004497941) (lf 92369177608216) (lf 29139004497941) (lf 29139004497941)) (lf 11068532859376786292772) (lf 1712333) (lf 16577781975)) (node (node (lf 720660063086346376) (lf 139649520484396) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170915) (lf 16711885015) (lf 3178761)) (node (node (lf 106113677861009) (lf 16644595832) (lf 106113677861009) (lf 106113677861009)) (lf 1417373) (lf 15504007331) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 139652204838996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405495) (lf 108203214782563847118798918)) (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (lf 22542605918217) (lf 15638077639) (lf 16040927409)) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (lf 12819243183) (lf 48933972369477) (lf 8255135803)) (node (node (lf 10477894764999764770828) (lf 13893025846) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 30239992635415) (lf 15101288661) (lf 3522841))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (lf 55528357404677) (lf 7084410014100092207262) (lf 66527500738601)) (node (node (lf 2214731785) (lf 11543085063) (lf 2214731785) (lf 2214731785)) (lf 8560081976655523119240) (lf 876635) (lf 811059)) (node (node (lf 87421443301523) (lf 100066832859176) (lf 87421443301523) (lf 87421443301523)) (lf 35737416572945) (lf 52232775720983) (lf 140203773386943)) (node (node (lf 10805829783) (lf 125356808634426) (lf 10805829783) (lf 10805829783)) (lf 1107989974220161174) (lf 12913148743045081579550) (lf 3227943))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (lf 125906229436549) (lf 565315) (lf 15638241449)) (node (node (lf 10403094675) (lf 14362001415) (lf 10403094675) (lf 10403094675)) (lf 129205167022243) (lf 1712333) (lf 8523800663)) (node (node (lf 48929945329673) (lf 102266124582956) (lf 48929945329673) (lf 48929945329673)) (lf 7084346957107568115856) (lf 66526426882133) (lf 3293443)) (node (node (lf 35736342700049) (lf 1597519) (lf 35736342700049) (lf 35736342700049)) (lf 1581243) (lf 1013431976446263456) (lf 3244337))) (node (node (node (lf 11342520453) (lf 3342703) (lf 11342520453) (lf 11342520453)) (lf 88859811084653856798556166) (lf 13758931077) (lf 1639370194860933196)) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (lf 11879686309) (lf 15101206673) (lf 70926621139033)) (node (node (lf 972865490711134344) (lf 12080144436) (lf 972865490711134344) (lf 972865490711134344)) (lf 12282388627) (lf 136904298930389) (lf 3162383)) (node (node (lf 8265006124671624773784) (lf 14228774996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738356244527) (lf 59930430971973) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 136353804124246) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372719) (lf 108203214782563297027211302)) (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (lf 10920940892388331929636) (lf 14564335813) (lf 130857454665904)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 1531272257522515988) (lf 70927023824959)) (node (node (lf 10537312397) (lf 125356540198966) (lf 10537312397) (lf 10537312397)) (lf 11437512784544503578662) (lf 15101239501) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (lf 125905424130211) (lf 70922862583841) (lf 15638257893)) (node (node (lf 11879456905) (lf 12214255623) (lf 11879456905) (lf 11879456905)) (lf 1400875) (lf 1925325) (lf 2023635)) (node (node (lf 118208171548823) (lf 13087604776) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 103367511432038939215151126) (lf 140203706269886)) (node (node (lf 12819095707) (lf 12885450816) (lf 12819095707) (lf 12819095707)) (lf 1531963) (lf 123710025162911) (lf 3375401))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (lf 8412526040113556504708) (lf 1614019) (lf 16712016041)) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1053944579064422562) (lf 647239) (lf 7986667575)) (node (node (lf 10330573015638421454856) (lf 11543371820) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3557187619) (lf 1549304248486510616) (lf 3416479)) (node (node (lf 123705863954589) (lf 14362001475) (lf 123705863954589) (lf 123705863954589)) (lf 1532061) (lf 6778806307) (lf 3424565))) (node (node (node (lf 11342651529) (lf 3424627) (lf 11342651529) (lf 11342651529)) (lf 127004935774371) (lf 125908377247941) (lf 13503516619794991923246)) (node (node (lf 46732801122309) (lf 10201194520) (lf 46732801122309) (lf 46732801122309)) (lf 3288719403) (lf 5839167571) (lf 1693423836756623448)) (node (node (lf 32437539397651) (lf 116560312827956) (lf 32437539397651) (lf 32437539397651)) (lf 1482805) (lf 136903762026649) (lf 3293455)) (node (node (lf 2617548835) (lf 1835215) (lf 2617548835) (lf 2617548835)) (lf 35738356211743) (lf 13134550210374361710628) (lf 3211583)))) (node (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 16644833400) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117023) (lf 8781695141208057757862)) (node (node (lf 1433735) (lf 3178881) (lf 1433735) (lf 1433735)) (lf 10920940892388331913224) (lf 1044949476048404616) (lf 1007735)) (node (node (lf 47830836387863) (lf 117658213859356) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 14564368595) (lf 69826438225983)) (node (node (lf 2214846487) (lf 105565599039546) (lf 2214846487) (lf 2214846487)) (lf 105015642841255) (lf 1843357) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3244383) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 1441222253865320480) (lf 15638257833)) (node (node (lf 14027202705) (lf 12885426183) (lf 14027202705) (lf 14027202705)) (lf 10994736874783114616866) (lf 1925315) (lf 1728691)) (node (node (lf 118209782210711) (lf 117659019165736) (lf 118209782210711) (lf 118209782210711)) (lf 97318390276241) (lf 122609976533143) (lf 3162371)) (node (node (lf 14966841503) (lf 116561118134336) (lf 14966841503) (lf 14966841503)) (lf 67623924883483) (lf 8265145767599913156766) (lf 3522857))) (node (node (node (lf 22541666164741) (lf 3178861) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 1613893) (lf 7449960547)) (node (node (lf 29139004465171) (lf 16644104312) (lf 29139004465171) (lf 29139004465171)) (lf 59926672416811) (lf 1695943) (lf 16712130743)) (node (node (lf 119307280507029) (lf 15033794604) (lf 119307280507029) (lf 119307280507029)) (lf 3691405331) (lf 119311441764505) (lf 3482023)) (node (node (lf 88521223381137) (lf 15301640259) (lf 88521223381137) (lf 88521223381137)) (lf 1581213) (lf 15504023779) (lf 3359031))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (lf 100617059360931) (lf 12027664488512300269574) (lf 16040943791)) (node (node (lf 99516339626131) (lf 15033630744) (lf 99516339626131) (lf 99516339626131)) (lf 3154468903) (lf 102157552558725185994768402) (lf 16712122600)) (node (node (lf 10404368998033204142098) (lf 126455917625396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387137825643986964) (lf 16711884953) (lf 3211543)) (node (node (lf 87650737709102135901454371) (lf 16644694136) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638576148527) (lf 127558718603428) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p1859764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25da592c96d15c626fa591c94b15c6256a590c08b00ba0efc5688b150112016c136838f0726096c08b80a9004e00940148059163a0dfc58b8b210bee189c584c2b306822c22590c0890116016c02e826d072202c40578b1f90961d5c3ff843a9613252c4aa88b10caa0ac451980fb161205b258ec08b00ba2c54044805b004e00940148005000600043ec87db0ebe1d8442788250bf2197415f87c10e8a1dfc577812a962b001400085d30baa09bc15f8b070f592bee28685ed0312254457d82570032045458a4b17962e2c7411f896d067a0acc31386450cae25fc4c085d30bee212c3ab88830df215340b781eb12f52c7615882ab0c4e191432b833d0666271c4e489bd1182029c2e985f710961d5c44186f90a9a2c6e0b78b1983b6270a58bc951129625544588afb146603ec58ac16703d6257a57dc95911620ac415586270c8a195c19b896312ca029c2e981d90bee05bc425854d0eae220c37c4ad18112022c02d805d04da0e3c0578027004a008c5688afa9627090432782ae962310ec1bc8b0f946a1ffa585c57516152c362ba801f161703f40b64b05822e02a402c8b0510ba193c1208951116225641598337014e07640b78b098af6257a582c059160a193c1584b0791221f02582c9c512c20cf41554afb877e0224045805b00ba09b41c880b1015e00940118afb125624b457c83d987b224ca57dc3bf04b6016457d4b038a322c06523888295f72bec57e4aff86820aba57ec655056129ce539879895f72bec4be824112952bee56e823f12c12b4e569896c877f0224045805b00ba09b41c880b1015e009401183bf15f310ec57bc7ff10631d5c4184af595c608d407d8af393aa007a576c4ed09452b962a786f6945f25f44f08a2e877f0224045805b00ba09b41c780af004e00940118ad1077d2b6e46689ef014d2b6607e801e8e9b140c06b43bf80ba000408b825b0112016c00183bf025601640118029004a02bc3a64ad585d217e43e288871099268e4d188bd003d2b4e318897a913f217456e889592822b6444a485d9436217444ac57b02dd1cf632a873c8e9b06543cd875b10422bbc3a6485d938a07ac50d48318f3206523a6c74d11e2239c3d8c65515cd1d363a6892d0efb1954574474d95c6281c4df86318af607ac0b743bf8112022c02d805d04da0e3c0578027004a008c002800300021df43bf87810f061d043a287490e9a1e443e0883f0f6209bc5688ad503022b4c1df889f10ba20c4044808b00b601741368393072202c4057808d004e0094014802300b206543cb87990f361e743b287570eb61d7c44a87ff110620843e3843b05d219b43184a8b8e0a251a39ecadd05660d244e2463184b6045c3188a8b0a3a153439e854f0b5e1cac3398ae51202192456d4ae595ca2bc45744ae582de2b6456e89c50caa0d2434a473d8aae1cf4297872495172a2c5788ae515d92bc6324897c95172b6c5728ae88c63181c08b873b0c622a2c28e8aef0dea155a577c4f70a352a2e5458aed91f62bae2cc88fe9517045c37a8ae512fa26043268ae88c63189c3188adb15d22b9428e854d0a9e05bc56c82b1048a2a2a56cc93303d62502545ca8b15b12ba64b6892d15cf0d241594ae595c6282456e893c95c704342ba816c95c31b6452e4adf8afe15a450b4adb9202239c56d88ea9517138c4e288d91286289c3428a8a95bb193c56dc24505612b6650d8a2714262b5e2da86e30e612b56257817b05812b4e4098791011a0224003800303020af42584ad186f22b3e3eb8acd8eb61e6c0ca426d800a000c000812904da1e0c43587b095971b7c3804ac98c8e1c1231ac6db0c6a1bf2563c3ed14d12b1653187b6958717a43604ac188021c9255fc153157b1f7c44b8786957702542588771157322444094ab7875a0ec40dd8142956b1b6c559c63b0df92ac621f8a6507312abe32386fc955b1b6437f4a6794ce10f2555c5770e052aa628085468fd31d8c3f44aa7912e2252552c365075d22164438884954729ac4404aa186d20d9c00f4a9f91361f8e44387e2953b09943084a9b8ec61f7254cc5010a812a5e3ea88930f112a5653b87da952707a40534a8b869228f45478a8b089928f620d8a3c90e721cc3594a9186421a3c14b82110bfd2a3e1a481d90899019604a80650ede223c3b34a8d8daa1844357839a8ef3203c3a9c0950ea61de2545c1e7014d2a2610f837a950f08b41bd4a858fba1be4541c763111928f620f8349014e01c451e4a8188be146253fc24b0bfd29f6190869c94f70d2c03882b294f3089c1bd4a778ec2209253ac58f0b2e130a539c8930ffd29c62bb870094df298c4404a6d909229ae44b885494d31b5419482650876299e1cb8a658ffa298e44b87de94c3192c1a58a5f856a02e434e45eb801e006412a4207840e17aa52ec6530dfd296e21f8a59910a221c4004a57832a064403e817702ea295600580950e8622443b8474780161d243a34a538fb22946438884e949f0d4c1be4a4d8876292e3b188029493106c21283e8948f224c40f4a458b2216742614a438132026c2174a4188c228fe00584b10e8e21fc40a4a3d85660ad4100828894771d6c3eb4a399126220a51bc883146b224c3ea47cd812a0cc43b7888f0f9907960f281d7014d28ce11a8243003d28c631f827d056512fe25f801e945f03ec0848235003d) (ReplayFast.packedGroup 6 0x3ec0b380d703e213d435b81b1075e281c545c519132a207c3ab87ff07a210ec517c3ed13590efe0b981170152016401083bf12ea25ec2bd816f03b627ee053833905660c6c42e43938726111242ec4ed0d2d0efe42e89fb067b09141df8245067927ee4fd8a1b0af605bc0b681db145e029c18682b090bb0ad45ac82450af6286a003c655022e01640108a8b000e21745a7898090bb06242bf885d0bda2d34119823f168225c44ba85f90e062c3636d86dd090921762bf816d10ba0904517485d8afe05b415882b5061a2d3c4b8897d10ba1c0c58681149517230c02a8057116a237c56e8ae31515001e02c8117000e2b444f38981146603ec57f816c800f008402c80230052045c0b980b100b602340448027000e000c00082b116c217b4568896513fe279c4c08aa115c60e2c07d83d1003e26cc13b817b1452174c56a866d0cd612c440987450efe04ac295848515fe17e25b0cad1144a279c19e898096bf1ad42ff4b598566015415a816d01f62cf4519438f80b60e3c3e28b5896bb15e43824b5991e22d161ed88ea961b006436d86df05110e3e08b80a9004e00940148059071e2d145864b57969227125aac4710c012c3632a8b0c967709d41b683b0961b2d545ac88c1137a0b645ab8241138a2c340538333056609ec13c89c71676261a5adca9b06fd2d6616c896d047e19545abcb2705692d564e48b538afe2d4632b8704969f08fc5a6c34105692d2e1a9837e9693174c31485f6968f07ac2be816e968b0f741c74b4388361b943994b418aea2c2c59fc01f167b115c22c84a096770d4c2e9862916730dfc59bca530bed2cd641287610fb60e0a599c4b313a2137426f847b093d104e20980a69663213c4388822964309e45908417165f1ae41d94b2d84ea0db41d54b2b861e2ca60d880a6964b076c591c339014d2c8620b83aa963f0cdc13c82b2963b1d7c3ec4b1989ba137c25147a18ec61e82569c8710f8d0e3e08b8059071e2b4c4a84a399472212a57cc337014d2b4e318895e871f09b408b80b1004e00a4011805900420e3c3e28ad2959f224c425485d8aea11c40b68ad90c0203f411b801e8f8b02bc013802500462b3c1c144b5856a0acc1008256871f19545718189071e115c22c84b5097a12842bd85a6871f05cc1c7885d15f21f1402a8ae711811f163e28a3301f605b42bd8b0987b6270a3e2caa105620ad41c580fb003e09d413b8349130e271c36585d30c5217dc424884d0eca1d6c1e887df0f8a267c172835b07760e5a57ccaf915a2237a57ccaf9146603ec0b6857f15ff15ec50f4af9856a0d2456889c8871f193c122838f077f115c22e8600871f2b74327824500aa0cf658485fe84db05cc08b80b1015e017402d808b0112009c0128029004600841368391071e0efc19e88e715fe2c444968af912562c644a18b1d0c4e18f44a285d3163e17da58ec05d004a009c05780b10112022c02d826d07220e3c588892d11ce22b449d8117015201640108b1d0aea04340b4894109da076c05383350d392c7649b89410af613b42528b1b89a211ea58cc8ad126e092c5848b138c9217fa584c6bb0d7a178c00f80fb01ad2bfe02e805b11ce045c02c889495f707ac0b44ad98d76178c56c852895d3153c541c4f70a311df61a18b16867b0efc044808b00b60174136838f0722096c08b80b1015e02a40138025004601643be833d16222a0c57f88e89507009401380af01620224045805b00ba09b41c8838f1622096c08b80590caa2c22401c6e30a890f660ed897a8727200c54186f4867b01640118029004a009c054805b00ba02bc058811704b60224045826d07220e4c1c783bf0efa0f6457488e911e20cf4589890106fe1f643af884f15f623fc58bc4ed0d392bee31386450bee174c4814ae980b2008c0148025004e02a402d805d015e045c12d8089011609b41c9802101620e441c783bf0efa0f6457d8ae8962b120c3104afb8caa0ddc1598afb137a23044a88333014e2c3658d857b13852bee19e83371162256457d80a712b60764582c57502dd2ba602c8023004a009c054805b00ba02bc08b825b0112022c13680b107220e3c1df877d16090f661ec88e911e22c8447543d9962e0f623becae90efa2be621d82e50ffe1f0e44987c295d30de4172873d0fad1df63be87b111e11d36080874c8efb1df457e865505660d244dc89bd118228cc19c80fb014e2c640b34ad18afe1c1239ec8870f890f6639e897d0c9e2ba21dfc0890116016c02e826d072202c4057802500460efc5688b0d15f20f62545c57f0bf3128c25084e708f50f6602e805b11ce24ac0458b15011209b41c78027004a00a4002800107b224b41bf87d9163a1d7c49e884f0aea17dc2fc86270cba0afc3e087450f5a09bc3148a8a961b022c02e83bf15a2022402d826d071e0e4412d80b1015e009c0128059161a23a459188f116222bfe475823f0caa2bfa591c05b11d2022c02e8b1504b6009c012802900b20cf459088eb06fe1f643af884f0bee189c1594b21867a08fc1554b0d811601741df8ad10112016c136838f0722096c08b80b1015e009c012805900422c845928b111646195458682b0964b022c02e8b1504b6009c012802900b20084592837f0fb21d7c42785f70c4e0acc593c34106922542592cb23164a0cf41558b0d847e08cc4b888b5161a)) (q (ReplayFast.packedGroup 6 0x16c0828b1b120a23e447a83bf0e7223fc483865509da2bda1dfc7990eae1ffc05780b1088905f63b0879e820b001c08b80af00ba02a401380250052008c02c802115fe0efc0be83d9020a059c0f0874887b3104c5848ae30af618c45c18b8102de05b41ec818f03b603ec3cd80a71466007c3ad8273109a227c1588b490c8a271a0bec3bf07ca05f24e8c245071505f60be857b00b2045c1df8ae3000e02bc0128029004624840c7879b0eb620845ac417d80b2045c1df8ae315fe001c0578027004a00a4011802102fa230c02a805711522b740c788d90bf21e6c322875b11b621345a4417d8042016408b83bf15c60f640b680fb02de02a40be89d515ea007c50381db172105f60108059022e0efc57183d915fe001c05880af01520094014802302f90f664e883d882fb05b407d816f02fa245c519801f16822e124fdca6d0ded05f60b680fb02de063c3cd875b10422ba40be8739170228cc00f8b41014e076c0d981b1142227ec5104b9986aa0e02213c4270852029a5cbc5b513f71b8c39a47918802272a1dfc9fb004201640148025004e02a408b83bf0f212e562cf88d49633259c5ca8a20904b1cdc50147658b3e26521eccb190c9e0f621dfc3bf07061f6c4ee88d513ee19543b08765104a2e3e2ba8b588827230431888d486f30d541bc44118822104a4fdc0590046009401380a9015e045c00389fa9703195459e49fb93f624842bd8655169b2e040b749fb8fae22d45a6816f12f6076c32a89fa95ff02a402c8021171e045c5a98aff02de05b407d8b9703b6287a5cbc8df13ce28cc00f89ff17232d040534b8f80b22e3c08b8b90972b19545b24b93884a0eba5c8cb53077e287a5c7c007015e009c012802316a6260449387d7831e1e6c3ad87d7070529ce13c842107550de60c7837914761e6a0beca73031d001e02e817d000e2e2c48442c185ca0ba432e82c0971b194437e4b8b8b3e25025c4c3bf128105f6003805b02fa2dde472859f11fd2c6e47f833d8cae2d720bec17d07ca0cf2427c6c914210cf60108059022e05cc003817d15c622a448b89210af6195427684a5067a2c6a39ec57f143d160e174873d104105f65bb805b109e23ac00388e502fa1f6c3b088250b06168c47d4b878aea281a5c1c9130c6224823a4c1e3138505f6003805b0112009c012800300022d2c1bf812906aa1e040be87490f251e462cf897a8b07001c02d8089004a00a4001800115d204ac3bf87450f2205fc2c1851a96ef2e0c2bd897b0aea00940148b770fb61d844128b58970719545c14b85814e076c4904b8380b22c6459e811702de001c05480211702078c46a8764970322a449081db13f5107e20e841f014d2dfe159820105692df620783ae96f709e40534855952a1462427c05b109e23ac482865700b6016442a88fb0ae62dea42ac05b004a00a402c8b770fb61d84412885516f71bf447c88a511ea2c3425184ed11fd21562a685670a3213dc47e484f804e00a442a86270c8a193c32b8a29144a26042e985f7109e1d7c3ec8b77804e00941c14855800e045c054805900422b4449389ff11be279c57f876582da05bc07c81d5003e029c139853186720aca1dfc57b03c605ba136c2370561001e08b805d00b6016400388e7112a0efc313805d00b6001c473826d022e009c0148b770c9218f44a189450d8e174c5a488491096213c3b287570ebe215444188230c2611f45bd85750dea1be439c8531129224fc28086e30a8d2dee23e805d00b6239c49b802500520164010894116b213b458d849c96f316d42a44b778ca2251a3e2c6cb0f892dd651b86f4877f017402d800711ce045c02c83bf11292dce2ef85fc8f8b1bd451b8b4a877f0164054805d022e001c02d88e70f8a22b449d89410af613b40b781db014e0efc39c89490d0a1a4a5b8c8930f312dbe2228aeb961e0e0a566c6d90df91f165688946800f195402d800715d6016c00380af004a00a401188fb11fe1f142a6856111fa13dc28c8acd10412db61a0869c96d71b9421683ae8f8b001c02d88ff004223d43e288eb11f2016427684a509a211ec12285ff16d317845224b6784fa0ac2003c7c5000d2d961a08b1696c71b845b0c6810e652d662a6857b0ad2281c5418a1094e729cc22249fb89da128c26f89fa968309cc19c82aa800f19540034b338ebe22221ecc4b309ba137c23d849c800f045c02c8021000e230c02a8057116a2b7457185f90af623521c7c3ed0875001e003826d022e02a4013802900b200841c78b4f169a0f62592c4830dce151a536ca5908890f660b783d914da2d0411982b116660ad2536c97d12ea25c42fc847d12f6076c0538333056609e413d896914da25fa1ecc97504820ad419983d895ef1a4c545c67d14890efe05880af004a008c57b8444871f001c1c7826d02e6045c05880af0152009c012802900b200841df8a8b164a05bc5a6c57b12f52c961c7802100b200a40128027015202bc058811702e609b400383bf151617b425a8975164a25ea599c975061a0f661ec80a695172b8c599857b0ad227745a682b10a9a281c5508a1109ee0e2c54580fb04ea007a599c5ed15c62ccc0b7816d01f62cf4519801f056209cc5ac81db014d2d662f6801f0bf209d413b847d132a2874536c6cb0c52174c5a48a6d0c252d362bd854d15c610cc0c48aa11466) (ReplayFast.packedGroup 6 0x9e41d64c4b819a31260208114988f16242c38540975f1b145d74c4589a2133c24d4c438832105c0534c41845a087c4a14c3f86a62a225bcc6e316f130f637185b50e6a173c398831d15252be61a38af8987710ac21680a6987304e40b74c3784b2220261ac071018130ce3518516986313dc29c4c2f84f61a2c30e4a7580de29d2616c6a50d463032615c1170a8930a62ef8c16984f0d242264c25917a029a611c5df0bc21a32610c66505a5307e12385fe983b0d2c03a82b28e7f223c39f800a98370be41cb4c1980ee0aca3b5c87f0ed52c065808514982f1b84340861a982b1b842f386c09827151c2a485050b81304651586d51339303e50c86d7133930361be8c0b952a145a604c0f5141d301e37b88831126207c07a8b1d1701206640c84b0980b0df454b81508fbf225c3ef839a9807056454b837c98030d541be4bff86a60e6a594c3b1075e0c645944a5b94b61bda5fec0ef02b12fee03b84a097f317642ed8a3e97ef0fb41ad843b14ca2fa25fac65116b92fce354851697e3047408c8a5497df089c5a547d58faa207c5f6c37f163b1ac428b47bd963a1ef25f5c5630e012ade13a8ab697d3048436b839897cf19cc34c4be58ade1c023c5c8870f152f8e150869c8f1f22340ac87638ec61e3a3b8c77101292f8654b815897bf174c3074bdd95ee1be25edc8010fc62e0a5ecc88d0fd22e0a599cb330f791d7e3af87bc97af29bc37c4bd586160b525e9c31d0d352f4636484f70df22f3e5808516979b11b432485fc8f77221c3dd4bcb8c6617fa425c35b07da09945c18ac505391d5e425875711061be435086a30bee2cc428c4bc9827a0ec25e3c6cb1339205640a84b0978b072c21f484b903e212c5dd4bb99772241a5e1c1390a8d2f062bf8702977f096c14b4bbd80b20a7a5ddc5f70d5a14625dcc57d14412ede1f583ac976b15ac3804bb388be14725d8c57d0e012ebe3638a2a975b04e41d74bab8c7217fa5d4c0ef0a312e9e59b879897032e0437b4ba5845a289a5d1c16105552e8632a869c973f09d41d64b9d84420a7a5cdc26107fe0e5a16bc31304120b5a3c6c8470f192e4623a860097170d545444a9383b62a4a5c4c13907612e162ef86e7090618dc3104b838daa09941cb4b81946e0df25bbc04b009a0e6a5acc6e90dd6282c2a78a14969b18ac132829695ef28dc1bd482981de0e0a12cc8971051094e129801104b11fe60f383470899103604a840d0eea21ac3fc4a75848e0ac20d9c1b30176029a522c6c50e721bda519c5df0d0e187439986690bfe09dc13d841504820b423ebc7d714ea2484313891b122e13b451986f716362914489873915ee24a25a0c67d0d252916313891b122e0d24484862d124a2bd45224b1b8c4e1a72571c91b122e291253ac9210c4e246c48b854d15c629d448f84830dce13b424d84a30b622c6c261867b0bca186a58dc46b08da247449185550c5e239403b89088b6316c4282854094eb2b8c31389171236153c48e892109da2bd453a4aff826a029a57ac67b0d252b8e2a689210c4e246c48b88a9124a18a449184ed15c6247c242854f093611c448e4ae3924213b431489230c5a24242a686271236245c4548ae3123a15544728077094a11d457a86bb0a0e007c11b85fe95eb189c49084ed00ee129423a846d122e246c4548af50d6a178c2f0801f098604cc2d8854495eb189c49084ed00ee129423a8917115217fc11b801f026601dc49084ed0d3a0d2c5a64ae388e229d4550c5e10bf92a2e085852894db01b423984a09467189c36186c50d8e1b243658929124a247c48786810906186c31185df04fa248c3178908913f1a0413e861c8faf24843eb86c9123e1b1c49286c512521b0c410c5b50d021cc23ebc6f50df21f5c49487391226248444f88e50aaa208244fc4ed113e153448d8917115207ac2cc8a450b3a24742a7891f0b6e204434c867f014e01cc060803f07ba021a4eac019022900fe01d803f02d214fc24e489f904215342aa884d11c922564108920909b13b40f585ce8faf1be43eb891f1242153c410c599123920461a6833b014d1f5e3e089208f8f13c405347c18dc61e7e2da891b122e2a2c398479d89e6173a3a0c741102212c23cdc1390906151a3ccc35506f51d6e2e985f48e8b191424241f389062c9435d862083df07bc04c81f28e5302c405784428b1b196c32f85f2837306e42c685c08e4f13dc29b42c18e521a7c39341058e160f0a045c6a50d561c92044ca5306f5016e4c082271449001e34283390d350016443882080071b442008398800301740828b8b00ba016c08288e7022e016400084331129000602e8105121224cc010805d020a22b449b87d715421e7c02d88e71276001c08b80b1015e02a40458089004e0094014802300b20014001800115c624f44a0857b02da05bc07d81db003e029c1f1892b031e1e643cd879d0eae1d6c3af87ff10421f1c574812b127e1dfc3a287c105820e3c497827f0dd60ec23ebc10500ba24b402d88e7000e045c0578027004a008c02c87d7171224223cfc05d00b6041447389470ec315fc1dfc6510e090de623885fc820b016c08283bf11e20f6c02d81050046009401380af077e23c400388eb079e0f7c477837911c91d2637583ae8827178c2ff43d9902612c21dfc0af00b604140118025000e0efc0c78b76877f))) (q (q (ReplayFast.packedGroup 6 0x263c00e8013003621c266cc2590f0d335e09f85c10a81335618c828699a7194437f4cd18ac623fa667c759101a1202666c6d504ca18ac2e986129943004c6504ac780262b1a665c2bb0bb607fa664c05f0535331e2a88c4e998b0cac03d82e89953004c6544cc389f6145a660c6d9171932fe00e801b0026219265ec01d0036004c4354cbb8ffe32e651a8a88996f03bc1be4cb5920632ce36d8caa9963159c37e4caf822e000a656c5430a8a015c2828507003a116a655c63b0dfd32a600d801d1065329e35d8540994b0ca421e4ca384ca2e0c56282969943007400d89a29933007400d8842912300744484a3384c228ca5fcc7bf11392fc65f4887d07d616a439a49e387fe278a586ca170ac2287a579c15302422842563c01d003621d251ec2b914a928ce12e803e93d7088c14f49e78da20e5a4f1c35b04c20ae41cb869f0785278637086870c35277650d862f128127664ed89f511a629524e7c6870bca19a23d1c1170f450b161b582c5046609d410786b507620eb409a8421014e01c419f82aa937303f409888a902ce29cc03880a6931721dc2a9885892e328442a988fe92ab0d4c44b837d126f28d43f049178bc21b0247ac36b084a0f32466c07309e20302464c35706b21d1a463c6c5175e0a0441c406780ce0302461c5d710e522a61b98503025e061406b489786a60e62449c353072d187e30f86b50c45224600d887a911f107451e40338ad200ca443c639146521fe1ad8ac690fb1b5c64c401f91aa007a43bc8a510ed21d646f887490e322e4438486b918221aa432c8b510c921ee4668af290b3234442c484791b6211a421c8a9108520ee46c883a9073238c41c4837915a20da419c8b110651d1626f87448987232426147fb918e1fea22cc05708b121e626f8b0c890b137c242448189ae120223fc4d708fd1206228848088ff114423f44c39186130a00ec01d0985004e00984c28037006c261401f93ba007a43bc8f5003d21d64f3801e90e3262c00f486b9372007a432c971003d21664ec801e908f278c00f4843922e007a41dc9e1003d20e64f5801e906f24dc00f483392aa007a3fdc9cf003d12f625e801e88b3116400f445b88b6007a22bc457003d117622e801e8ea31fec3a847b58ff61ed23b6c7fb0ed912c642184b0812b210c04a400b9086002a3a5c86b0e95206e43f88328f5f21fc3d7478190fe1e02406c87f101913fe44884fe87b322441ec474391221d0a402c88f10c91efe40287be8f9320143e447a9910e1ea2018c88700611dee449877a8ee7224c3b9474f91261d3a3f6c8930fd91dde42387768197211c065475d90e21d723aac8710ea9205e43888588b0b225c2c24309912e0c220ffc89703fd1ace43c86b28f9721ec35947ab90fa1aca3d4c8770d651dee43a86b28b0b20dc2c24777907616123b9c8390b0913fe40d84fe8963205c25843098f960c220ffc7a903fd1d763d581fe81971dec06540958eee02523acc773012900c63ac80308eab1d74018474f8eaa00c2005c74f00151d2e3a5800a8ea31d44005403f80962fc2019c033007d28ce3708a329027136c4094bd188aa2fe259ec54f17a12b6622e8ad88bf32cf42fc40658092019264cc55119312ff62aa8bfc96d311745b441f38dce07ca60ec655183930be3708c2e94db15d4536475b8c521d6a3a2c4590e8929ce1b58a7280070d6c001477d8c921df256ec07715b909c602682708253012c094426f809a09ba27fc45309fd19e626d867888d3113c234467789b619da2d7c4d90b5d119e227846680c701240314481809e120223fc04f08fd04b6025812c8257012c0954c2389c6308a552c6df154906ce27081b2961b1164586407980a201e20a1c0530285051602981448283014c0a0428780aa0a1a142c05505090a2602a82889843317450345c189c21702285c45b0a15081e22e82068b8713842e145bf89c216fa242c45909091a36271868c862f0c5c61041b989c206e264fc5d30c21327620d844c99371b9c241861a993313dc090853697f7120c5fd47758eea02523c2c7850ff621ba64bc35906ae08943a34c958d6a180a649c2b702092ae62d784b1157220f23a1c74300151fd640287f48fd7225c3f54b2b81762caa648c5e3041d323e35785f4991b04f41d74c8b8b661cd2644c57b02d521ce44b8872990f0d1419a80a6990b117c28a4813896219dc409889110cd1f463e8886b0f4d320e2a7855511f93206375813f075d31fe3ee86f8903f161c39a47dd911a220c40288930fba207c58ecb1d06f91f562aa87d498fb014c02a88e30dca0ed263dc131022931e600a8053001a014408a816698ef1a1434c4c758272150a612c9a7184931ce03b817098e31aec3344c6f8cfa1cca605c4cf0d311f5607787d51126220c37b86a50d46302c1bf4c6d84b60aca3b7c76f01291e8e06c81688edf1dbc44787a298d71a1c3994c69826e16dc2a1454989c213742e745438a861adc2a44c678dce120c2a4477590d61dd2299c5330c252f1e3628bc698cb155447f4c6384220aba630c22712c1317e1a98b8298bb153c5084c5b8d921b2c4c9447b88ae11ea62cc63d0d021a6a62bc67d0d3131561a986cb0c5e089c5ee4b0189ee153c58086f698a70dfc3dec7bd052d144635685110bed31460998544989f13dc28b4b7b875e0eb409a8b7a989b) (ReplayFast.packedGroup 6 0x386c37b835106a610fc446898507d61d8c13e86e919fa0ed2653c6451b8226cc36186c90d961b144d58985136a120c13e89ad0c4215842da8ca698f719146e089b318f61b0c36486cb13562614241856904fa370c3104c7b80ee191470a89a901ea06241bb89ad0af6381c70e835106a638344c2827d0dd20ec46e48c7a9c0f37044d9873909da381a70ecdc113662e042a789ab09062bb270dc7ff100228d4442837d0d4a1bda708c6c70dea22345258e110879386609a816e835f05c40d7816c9c2f09f4159817102da06bc5914e0d934e22f41a98e0d130a09f41598b2b02e138562cc89ac9c2717dc2fa84c708cd384636386f5110222345358a4b153610fc0e281cd1c1e1d643a388c91c05383e17e82f90c2138361a88353130a382e13e86e9075938262e989b10c7a26b427685d31362269c57ac5910b3a2bd46504e07936a1a043494e05843a08c446487431c07037c1be4e0186f61abc2fb4df99b8226cc37c86c70d9226c46fc89aa9bff08743a34dfd845a2f726fdc63316e535ae3198d6a9bf31b9c6e089b3148a26d441089ac9bef19ec2f28c9a98b319ec2f2861c8f8f31646fa87c6985318cc6144df58d021b846f9c731037e1cca6f8c6c70c5a1bd26f7cb8304ca1abc3084a3994721be26f6c0e916791c0e1a9837a8abb15743814deb86420aca6f4c26104ba2952147c28f02a9379e2da85410a86141c0a081bb0e6937966be87709bc715e4276849b094600e403c80b70d39188e3408b61182e188c2f383190509378635885389bbf117c6bd4ddd81ba03b43a14ddb8db22ec26ecc6b70a51375e0e081669bab045c1d84dd39ac619e26e8c0e703962f865f083829b9f1b7c52e4dcd8ae62e326e5c7710eb21d0c46480db06f9323e647837a9b9300d402082b09b8f00e402282b09b8b03140944dc38d761ad45e14cf58ca233d26e0cbf513592afe55f88969b7f134423d4c138a86151c60986bf037e32026ddc7071b7536f627b85349b771c2455d4d918bee01646c84db9821614a401c816c9b6f11cc545468d8d3a1a4c188868c9b6b19446584db38d3a1a4c1888c2299cf089c6734db18d621a8c5194daf8db636b632186fe94f30d4c53c4dab8db615cc5594cb18dba32c26d4c0ef12a9369e2cc89a899ef03bc67b4da590e61f4a54aca951051368e2cf83e899b314dc66c8152956f0d9c55b4da1848a36626cfc4d10c0936762be8ac89b37177c3104d998c9617fa3a5c39b072e1d2c0d387830255365e18c831b0e6503ae35184f709f6184c3a1880b08fd00a6075802902b21e2451a8a4706fe00bc5d44d8f84620dfa014c0270052363a6cac6d101ea3652591c34b164536561fc89549b270d4c1fc83989b23117c24e4b7d86d62df267bc22719ee1abc3568d8f90aa0dfa67bc22719ed1de6308860f04c61de423f4d8d89da12926c5cb7506f936261328b830c2a205c3f24d7f827235fc31840e580be03940ac4d8781ce0df26c2c6ab0e452bfe62183ad075e0a0c57f4d698cd635a26c1c365076136061b6836f08ad046e08f811b14a935fe0f58073188611326bec35d06be1d0a300c4711af61802637c4250dca31ba6bdc6bb0a511a2634487329af30c6c14246fd8dba158c37e4d778c9a2d726bac13d0a0e2c92541c551150535ce1b2838a838705d40e181909ae301fc55d4d6f890628426b6ca11143a120c6144d6b8bbe29fa6b4c5d519c506761f8819d087d2c1e58388670ced359e1b085d70ef535961b184fb0ef5358e18282fd052d06760ce83c497370d6c5cd4d618cfa1cc26afc8150bae1d1a6aec61104ca26126adc32707f610f26accb070ee1355e31e8d558dd2179c140861c9aa708543a14d5186b62e0a6a7c4010e45353625888629a9723844f48aba9a930cbc0e7844487c324841f0895e9a8f0da44384d4588a6113c28a4b7796ee22da694c5d71a512f2e2ef8bca99e733cc6888aba950303645404d4393f2277c46b8aba9a83106c5cb4d3f94b210f269ec5050d8134ee37287349a7334dc3a38b9d80be2e7269bc21304ba0a5a519c39714660e6269ac05f04520a7a699c5a90e4922464f788909a63347c4744d2f86560a7a0e4c06103920562696c6c90e4d34ae20484070ee134a610b85f49a4f0d5c1ac82250e8e33a2692c061039e0562691c3550789348614b80270539347e1f98ca49a3b176c3094d1b809601240ab4d1987b60f944894d1787c60f9448548c388b61174360446990321d043a8880706c2230c2344d159a121dd44208c4f0b5d344e68485ae9a23114c22785189a1f0c8414b4d0d838e0fc421f4d0b864e0fbc21e4d0989f2145a683c0ef180133ee38581a919f534160d081a30e49340e26d84d90e4134061b082170bae14444394cff88ca1d0a41bc93b106d2fae36e8bea906f004c00e801b106d09c63d7827099fb045c0a94cfb880a1c92236c46d0c6e17f267cc6cf142d22460098890978b0fcc5e24cf78bee214c4288a9b14ee0dfc3588ba8997b26f465e4cf198020fcc6784c998026326267ac5790df9318610f8c6099e7012c024815499e32c3c21f4cd799ae151a677c80d119211fc1bf860f19db205c3ec4ceb843e2dba674c3fb07fa1d62673c5d30c5617d2669c6df19a533962b38700997f25d465f4ce3844617d2670c11702a9337e4bd8b97130533760e5892099b7)) (q (ReplayFast.packedGroup 6 0xe561ce86a507293aae374828107593aa649e8a090c5e283254bca9702a53a9e36789789d4b02dc03c4ea38d5e1a841cb4d358d9a174c14f8d3500c233bc6744ea18dbe2e2274fc0ef12093a762a6817084e309c46744af79cb60d4c57b4e9b8b561c9274cc35317d13a5e07381cb16dd3a5620089e69d2703c44644cc381de145a06ec0dd19853a4611588c896b72d6c4464d478cfa1cda628c3671a8d17c65238bec8bdf141c628414989ee331c3938515029217c42f7829e9d1f1dd43c1812c9d1b289c1fc89969d17395c1d6820f062a10c22b7c56f15953a2611282150e8d3a1e2e98a3919c51dbe3b781d0957b2af41cc4e8587d61cd2741c08b17052ef631585d3044e1d7c52885f708be1a742528321177939fe3158e7e9b271b446c94e818d0a1a5273fc5d30daa09945f78ced0c250b26164867b0cd139f635d85fc9cf735ec2fe445386f211c42ba8d7a81d7114c07549b9802a26e255bc017156d0b1600b82c496031b24580479b8dd61e6a43cc879171939e602a80570c3d11a622784689a2b136468a40eb8d5a03aa70bc63f1c2d2d760248b5c9bd301346f44db188a636c26f7c6d51bdd046e025811a9b131b546c4413b802a04ea233c44f08cd188e3708622956f006455b4d4b9402352a66bc6eb19ad2ca67258b288f3715a43cd4b2f8c722cba72dc6cb0de9378e3288de29b0f0d546c34ccb86c2332a71ec64f1c7939263728e4897871bac5e1446d8bbe11b2696c54f1a59231e4638bc697931bac5e44df78dd6396a654c63d1bed27862f289e09943256465449a7934e3282563c9ff158d22a607e88a88e8b015c3a2487980ae21e2242c057090926ce6e089b29cef1ad418a831d0cd1398650180131cc139d62bd8d8c9bcb1ad45dccbb30bf9195e328865717721b6447188790516051c73a4b5d80c2017c6f246578db2252436c865716ba288273acde3144139ce05780649ce3161c2e14bb98ca22ee43824e6f87a237025dcc6d9177139b615a830d051139ae0848e6984860e2a733c3ed12a9354e1be837b01e2354a730ca03003a006c41c4e2f86de21d258ac6450dd209f42418b150c420d1c19b8e608927152c2498544962b09f43228e2f162929d63278a749c5f1af435a827d0c8a38ba732c64f0bf9398e238864f1541366e31c8d9a9cc31af46218c81014d397e1b5827908420eb272ec6bf0a81157636e855c9cb7141c09e854a9cb315bc47f4e57876206ec1d64e55884a1cca71bc4b71c6d394e39987311ca306fc2df4e4f8a06393435f838a9c9b08d4121845a9c97014c02a83b09c9309e421583ac9c8f0ab401b82b29c8b198c3604b9f86da2e7a721c6650799390613e83b0836b08643a340d381a606d2717ce2f075a0acc03a8c429c7f1b341fd86750e4538f60378e3b848e0ad271cc235048620e271bc4c10b4d38d612285fe9c6711940324e3189061282717c05100aa0aca716c4f10d3938ae20e86850e6538a62648aba82770dbc621813b014d389e27184e10e61389647f8a071c471544508413b82760eba710c0770569387e1e883db13660fcc4e441b5836a050a70ec36d05020ec270dc16b006a05ba70ac03908f538461b684589c1b0ab405b82b0993303d407388fa97930dbc5e44b2f8bbe091c11b84590c41246e48d8c9887572cbc1d54e098d521c82142c2850dd20a1a703c3150632083a0a0c4c30036007422d845910b216d4371854b0a8215940a04375803a0dd26fec01b002604426bfc21f125d357e1a986cb17b90dd600d801309860dd44614d4181ea2cf2147c28f073522ee45d89ac99fb1b2c1a98dfc994f17546af43b3868e0cdc62180a7026a0eca4d0c131161522f609c86eb0abe2aa245dc9a11176267c1a488bb133e329c6a08dc11366381c37c854d1342269c45e8cfd11de07ac22683eb0b3226a407a854f135601dc6bf816f130a045c4aa4cfd9176267c6538d411b8226cc7038cfd0df12de63708b789c0f22ec4cf89a10c4e369e1a48b169a8322ec4cf888d15360f744a7822d070603d46d349a19176267c6e089b3126218bc11389a111de039c4d68ca71a821be46aec88d15360e0a6a0cdc11366268447789ad19fb15546d34ca79b8226cc36486cb0d8a26ac4c28d41136930f614b8b3396661be257fc6e915fd268649889a113592d8633e8b42900f37d43708b61102210743e344678e7e201c2334af596660a7a4d0c9a7134226c431e84ed15e92de6345841d0e6526866d385d31b8226cc36388bb133e089c31780f507061f4c51a8a6b11061be42a789ab1b8226cc363857b03d6269c45e84ed0b9e16dc40886991afe19cc6ae48bb9b8226cc4d388bd1c2a26a407a8b79136218a44d688bb0e7226d427689a11262089c1c18a35110637e42a6854f0aaa26ac61e88ee934313b46e089b30c5219545b6894f045a0e0c3ec8a3514a2220c5a48df908be15342aa8d8d00ee23ba45dcdc1136638544d48b7913621b1c31480f51c1222ec4d089a50dea223454d838306fa0874118835106a638444c283eb180e37044d9854f0aaa26ac4778c7b8dd62eb25bcce15135203d46e089b318f624c43178227070628d44418df90a9a153c2aa89ad135623bc2418ca70f8a1bd44c286c502722de44da4ca78c7a381a63dce15135203d46e089b30c8a31ec47781cb0aaa329c4d68e071702) (q (ReplayFast.packedGroup 6 0x11e423b84c31d83006c00e84569d7b3ae469e86cb0d8e020450e899519ef106c5b14847803600740098846982f11c46fd4c05869a38b205dc68115ad020605d8c17010233dc2aa8c0497270dac5c94c179bfa305a717c6c90d8e2854687c4ed1011305e05d808119ee301636386c3180a1b242cc8a04980b16d439885990d02282a05dc567010233dc3618599141a02ec2a88a17177f16d4398867d13df16744c7c591158d02ee35283770ace251c05d805b0102166450680ef06fe1f6c53b86a319852026340863d0d2502ee0408cf70ace1b0c2cc8a0d101215342a88a170b6a2e5c398831d09da19242e7869d16d217fc17780bb069d25d650b86070906263c6f348098ace16646fe8a0c810333dc0408d3d140e03bc36589950d8e28744a086c90d4a202450d89dd1ade089c1bf87d90d0218f45b1875f1cf2187c21587c704b6343a404c5550d8e287435186a513dd1db65df83aa8ddf18f460b46a18c4e305a265c36d1c5d02064a08d3d0d8e287469e86cb19ee3af42ad85010a1a051c1bb86a10d4a1b0c2418b251532045c2dd8ec11d863b1450d82270b46337449080e706fe30143ed87d900c2017c3c6817d14a225d40a981950bea202437784cb0eda3a5c19480809d8b1b0c4c385a1197a1a1c2f2862507461b02761c6270c5e265c5b18681074a187a760c4830ab6140423886370a5216842d189e119593af64278d3d8ace287a67bc9f312923ae44f98599141e27cc2b38a2d0aaa1b2450c8561175e120c5e386c313ee34f422f8a270c5e33da75cc9f3144134f665488e31bf6177c5e684751cc2360469e4eb380a6015c2a34eb198761cd439985bd1d4b1a140534e9580a601541d545678d861c042b38e938d8632aa718ca070b3e2472713ca210b3e24a270bca2b0da62862709ca1d0daa26522b3c5670af234fa6fec0ef185936c6340861c9b5b264436a8a0a9a57256c1f3891c98c331846954d3f943a1b4c5084c618daa3182695c9990dae2852630c6d3132531066208c611255148635d85210c05028e0518eb0962b028c58a4af981462be21d9c0a3076532b60518dfc8283028c0a0437581460dd209dc0a302751f1e05187c69827028c6094c978146385a403c0a3100d2bfe0518afe9647028c59140138146004a00dc0a3003526e605189b8858b028c1624c87814632b200ec0a30039310e0518c429657028c5954c3b814630ea213c0a3084d107e051841e96f7028c5bd4bad8146321a594c0a316512046051881096d3028c5b44a9381462a4a208c0a30821223e051888e814f028c05341e5814607925cec06f08de38c2586c59f144113a60dc854480d301a423784e9094927ce36886c5161a266c3668a2913e6251c3678a170d862e744ffc27d0c8a15846ba84830b6218842f285e7158e27fc43a4b9d8d8a287c586cb0d0d9e1b345ce8a150ac628725cecb0d13e61b3c5ce85631b5e24fa5cec6c31b5a27cc4a04b0d93e61b3455a8b5112892aae2f282c894ab166450f498f944a285c514898f0ac218dc1408d7510ea11d45b94a038c8e1bf24ffc46f09ca126a4f9c9f30d9a27fc4de8a1c93ff2ad42b386cf0af228424f9c9f30d8a1b3c50b86cd1452287c14581470d8627fc24185b1195218f42768ac709461a742378ea493ff1b143678a170d9a28a450f848313ef18f4276849a93e71b143678b0c93df32dc3ed8a771752273622f8dfa937b1b0c67a498f9452285c5c28a2492eb1a84709495987e610fa49dc36b0761190e32186db155523e61f6843c918b1bac1b58bac8a93203423f44e38ea2203a270c1211b51137e0fb8a5489bb3a4c1c144bb8ed6018a25cc50308b5028e75c80a28967325c41440dd82620ec2052c21f0705028e05184dd09c61a4a051c9ff01ba27dc26e84e30d320c847598627097212ec25980a31c4e280c39c86f5111a292c05289a70b3227bc2cf891b07a211144ba81c1180e15342a440a587e610f2051c4dd09c61a641908eb30866263c26f80a30e7234fc37a40a38972029405184bb09c212cc2718a0315ae1cdc2cc89f3085e27bc1e883d712ea350448d482580c61dac3ac44df89c2138c41244d584ca0e5206ec4dd09c626f406e893b06921a6206ec9bd0c4e27fc25c84bb09ba12cc27184df131e27dc34c8321068625642cf8e951236280c2cc89ef1d823af4440888d1106298c3b187bf148e3b0c06e88f90aca27cc59e80f507b625d206ecd37139a231426a8b9d01d203740e485170e8634ac6d84ec389c2137422585ce9d8315342aa8ec29d2b1374271869909c2111c39b4bed86b63a5226fc9bd1d8223e426f8bed13ed3af675986f889bf137c270854d0aa6155475e4bed89ba138c34c834312b23acc76088f90c4e12e425d84b30df222344418a9b148e167c48d859913de03a41ed8975043e2fb2760c62713ee3b04759854d0df2223454d84dd09c61a641a18959097212ec25983db12ea2e2c1e789a69d671b0c3628eb29bcf1b8c6f34ec391f23b060f58548904b0fac1fc88249d7f089c14d4ebd93e627bc3758a989d7703141cd49e786a60fe44f34e278dca389a75ccbf513ed2fde0e58bf69d6f0d7c08c839a9d6b1fb43f04089844e02246734eb389c613843988a0294cf096c5334eb19cae397c0534eaf92fa24b431789809d5b069c0a94ac5961e293a1cecac51699) (ReplayFast.packedGroup 6 0x292c6ad88d313b627d4303814701161dbc197843d07e63bd61eb89ac81171ce437b888d1496356c54d8881154e0ff40d18d050582022c3838b8106f619dc0718e8910d104a600a800d003d03266e2812901922e02667c4d7199d3bc6025804f1862233a26ec4dd06f53ba61948c3c9dc311642a54e1d8dd238726fbc0fb021221d20b2ce5702ca3a82655ca1f0dd232aa675c32919d51086374828308420ed2124c507027a035c0dc8df68473084414f832912ce08e412488389da308d4121887489d30dbc283813d09d2035a753c27d06ca179c11a8e8a9d27179c7494cf9806e011424f46cf941e1b3c502461999f228b205dc0811d4e260a040c6c30102186437686c70d9602ec75c8baf1206266450e8e2f8b6a04e42b2854300ae1cc45cb831d1da1060e0c180d69b731fe46cdcee90e69321e116895e93e704e42af88bd1b721162034c56900d1213e009801d1dc102ee6cd884f0176213c4f980810ad223fa427c9f30c321b2404088fd0af6213a4f9cef113e6366c30c86cb0d8638bc2da87310d0e321c09c85911de7167466d4c878b6a200c282859d0026321a717cef10c3238bc6cd4ef1909e27cc30c86cb132a18646cd86c91ade370c37740698272120c3cd8d750c6e2e1463389e10a0a015414182810b7a116c053806900253bbe3cd8d750c6e2e1402a828108b611d473e484f909e18624f9c0810c321b2447e8d9b017627ca6cdc6190d8a1b2450c8081120e366c2b28a209b3718643628d9b0102241c3648a19178e04e436286c914322f1c31e8d75195207cc2ce85910026231a6cdc6190d8a2882616c27d185a366c4ba83b09ddb09f41d54a8b88f22a2a775c13516d50ece13e83b29dd316f40534ee784fa0ecc15941d983ce07640534b7d82722df24deca210d9e2842320c07302e1186632089bd13361b5c50b86d5145218643618a1f0b6a1cc434389ee9937177c3198c9a9dcb091c11b88749dc709042ff4ee1803621da668c1df014d3306009801b003a20ea0a0c013028119064de86190c8233442b58cc08c8333442bf8c610c822b32668c08111da1b5c47e8cd10d861c0276fc10301f221d276dc565143d3a865918a308d171a2c3a249bd937a18647508081120a237c50f85b50aca2e5c2158ed198762a4c3ce4ec78d2602fe05f86949d4326f430c8eb91a1e287a614cc291bf6121c4044e938502188269fce4b18762dea136c27504d926f64de8e931a7d399604d81f09a7f34fc04086c3176a23fa70bc8fd0da6240a6fece4b18760eb41d78283026a029a6e4c073014d304660886cd0da22662607cc0f0da21b3c4c94d3d920e1b444764c2d80d609f41d583b11cf23724595816693ff01ac70d816d1656010415549f3810223fa42ecc1d014d186642e86190102241451686cf142e1b3451486c30aca120c65485b113ee263e2688ac68c33217450f455d827218642ae485d8d861bfc380885d0ad618ec2b3485d8d861bfc040863b09c920860e089588c33140445e8db90c3225d475045679c2e1b343678a1489cb241c366890283cb132c64688748103159c3618d3d0102208436386cb1d8e139475c89990b6a0792410c0811a7a159c4f986c3145a27fc75c8a290b6a1b544cd81e588361cd2040c4e503ca1b1c0408dfd1415020627281e50d8e1b2c4cc8d3d13e6159c76c8eb90b6a020436185590a023acc2a2813f0caa13b4352cb230d391a8e32a885c83cb159c4108a2509ca28a436a899b1392237c46e89e513fa34f44f98ed91d7216d4351869f0d4a16645cb8a0d07d610942158c3b01de32dc4d980a90fa61f6c51d87eb02fa29dc40083c50786158427785cf038207942ce85910876249c28d8ac705ee070c0bd84610cb22aea410c5671a7a020435186a50b32167450680ef196e1f6c53b898f0bc2146c22f8e6489cb34f4040856713e61a8c35286c310423b4c76d89ff0d96316c4c88555196e1f6c53b8ba908be158432284830b62278424d84e519b527fe4f9856710423b4c4cd85670dae285c3408d3d0b6a1b0c39847458c4a1d1430e48219a7a1b0c76389ff10423b4404049ff9a7a02042b386c313fe159c50b8edb141a03bc2a88c2c9dbb1a1c2f286249d8f27cc2b38a2d1d8e3b6e2cc8d3c9db32ebc5164ed78b3e243a76ac59f124d3b4e5e38a2c9d733ae436386c914293ae650b86d3145139e635e827d0c42391c4ba4d3d9a7a1b1c50e86cb132a020475c8ed10c7e1a0473c86c31d620d2c34a4ed18c7e1a0473c8c5b16c63b366fa842b16461f1a764c5a11d893af6212836b0769384613c80a699ef16842c98e6092eb0dbc70840818ace27cc0408975128e252436486cb127e24bc20d8b971d7932b6656852892eb3af404089751d9a33da6f3c5610b9d33de2b3814719ee285c5cb841b13361b542b08a290906379a67bc5670da61b5c5148cf7133525d60408ebd12ea159c4f98a2d175e289c36482270c5e28642cc8a0f01de15543ab84830ac2117c4fb497592ea3b24766c6cb0d8e1b0c2ce8ecd0b6a2e5c398841b13321a1c767c59119b53b3636486c70d86316c50a841b1686322c3438ecb8026006c00e88589d9325d44f985991d8f283c6fec0ef0aaa30b24bac5ed0ace27cc0a38a2d0b3228346fe854d0aa225d450b8a29172e1b5420d899a9d8b006c009801d003d3b0e009825088ef))))) (q (q (q (ReplayFast.packedGroup 6 0x4c409a801f014e1d145cf418f8dd238741d8836f003d040e50e8a1f12f6270c39c88d507a6022c0818921031e24ec0ef848500ee3ce450d86290dea223454d81d492771ce446a8a07184203d409c807702de070467889ad118a0fac595843f0ffe200451a888507061bd410886270569063e50f89c311aa0f4c0458a45111a2a6c0c78a0703be12140eac1d5026204d449d41d580ee05b458580d90216007c60081d483bf1bac09c8b8f0a022cec07e89f2831f1ce46034103943e0f4c0458103031e168c610418f81160f4c50f897b11aa063c6278a1a831f270c39c80771e8204d4522888d153623547a180d903be0e0c13a818f190d3d0e4e1873900ee29144468a4b02e20f5c0e0895913593d060b6816f01b2077c0e08cf103ab07544d64f3f999e2712081c6eb02053cf6585810b08b12cbe13e86e90c722cbc5b347458bce1d12776c27d0dd204e46558bc91dda2cec4ff845882072e3c07c8102927701dc32a8b2314da24ea79dc0771e7311c432784a09e6f2c8c1594f358caa3562799c10b10e924ee5bf8b3e815b24ec05683aa9e5f01dc327826d0946128423a8b3f1b0204c40b780bd1651040e09c8b8f19562cec0818458989f01dc797864f04da2cfc08181af189d3cc60298055013a027c74a893b08613cbe09880f902d93cb63ae86b29b4b0d546d243d387a61b7c04587009e0b0f544a54d5989e2128a655c13918250f4e04583d3143a25044e18a1f19563c1439c89411ab23cae40088851e531ce47944f059e4e1ce46108f05148932ae50f897b13861ce41e98a1d19563bbc794c6f50c4e27742ef83789ddf270c50f87391282234c4ed89f51c0722345258a9b1c062172655ca1f13861ce41e98a1d0116281c6558a450dea317477789dc995725ec4e18a1f0e72250446989db13ea051c440888d0fd6292c54d8e03124232ac77a4f2786ca1ba409c8afd18263874792c0fb1e47042422c4f2186ca04e457e8e1d1bed3c7e5258a9b1c053c7644686f49e372a6c52589ed1196274c7014ef987c6257a1e9c9c3143e1ce44a088d313b627d40a383d3135a3be44bd8df10e723c1277cc7391be2220444687eb14962a6c7018caa87a725041e98ef787a225ea1e9c7390c5a234c4ed89f5028e37c44468a4b15361efc70183d31241380e74d8ef906b2380a74dcd5b1df610fc77e8444971f1bac09c8c1315fa2e3c0b64e658652253a667c4710c92126a5c7c06d12e92bf637581390df705b40b580b51651114e32484528de7131c23343338f521fba11fc6bf12ea2f0a045c08b1441063e11982ab06660cfc053408b8116373c37d40ad83623994218408b815a1bec03b808b01f604240c0801f04ea2bf2045c08b0df6270c0568569142215d450384f7143e1ce446989f5143a15346b98211047e09140c0895f1436030c31486f31102220c5538acf0eb62d24263866b08ca0f444d6870b07e63a6c2344181846a090c00f40c98212007a056c9c3143e1ce446989db13ea022c50e86fb0a9a25ec37b8881111a220c12c8aa714962a6c3d08a470192045c09c8a110aea281c69685ab0b5a333c49080f51dee30045c08383171e1aac1ab802f1c7e1d1c4ec87931df6060422280ad031d333e4e187390a9a1bdc4468a4b11022a9c46989f5028e06241eb89ad0e160fcc4ac8e3f199d3c6659182aa9e2f10fc21e80b3064a1dba627cb231c7921762d189208193287c39c854d0dee220c52385691422032406c8575189e281a0efc1031e2d075653988d504ea2cb4211885c8193287c39c854d0dee223452588d50aea01dc5038167038225644d68a730192077c0ea4f1781f2007a78ac23504862162789c109071507560ea80a69e23189c63641df80e2077c0b34cd183aa3342124c36f04913c3e6968c37986e1bda6ebc0d91bad384674a8e1107551c76353871d0c21335616f85f48df7288437d89c28e7b33546c146fb8afe25040458a1d0e7a153450f87390c5a3c1437d4dc987a226b239ecdc90e7936966d287989e1b16947624f0b8b2a3b1258eca35148e2c7277fc43d087e0cbc3b74dc99386022c2a6897b144227d44ed88d312821ce4522888d14962a6c6e489211dee3be46ad8efe9b931534510897b148a22343df8a4b11021fac4a08a1d0c5a1ce446989f5028e062465589ad07a737241e9895e9b931ce41948ca5043e3c0c6ad83fd053e342e057876e99571c2c1aa89591a1606743b783f3016610f20b2c0511b91022e374808b06ca392c655827d02ca360a784c6e904fa360c098813906ca395c1d68e4b07160f4411a8243086211743a2c31d0e8932ae65589c29e0f03ec084886a995732ac2a68a21128229146558a210e72022c782c88d149635661f183d11ab2257a781c32908893c0608b8d2c9ab3347c4d6408b8116270a5c3c88d14962a6c5c3408b9956288439c897b0a9a1bdc4468a9b14962e1c0454bb79ab20afa5c3c27d0dd201dc3228b6705660844190837b087a0d445db408b938632ac0458b869dff3bec4fd843f1dfb0cbc6744efb838a07343ac4ef99d12137277bc35901be2e02667c43d01661dba045ca210e7215344bd808b0193301c490408b8e7215344bd86f7111a292c4a08d5b1102096446989f50c0e0e340a385691422022c4fd843f065e0ff46748ccf0f020324618408b83121ce42a686f7111a) (ReplayFast.packedGroup 6 0x67450d8629143a35bc5fd8ca9158a17e20cec9c3135a01dc1bb8a1f132a1ce432782c9148a30840ce895f048238120cec7390c9e0624385835307f2235446989f5028e0674381837d042203646b58b1316be1aec35e85e308ba04cc2f781b901ad38163278b1316be17842ca85a506e935ae3278ee881f3287c3a2899506a6281c4e187390c1a035407c8a1b1ad6248407a8d9517020df408b8c210fa628d4531888313ce396c12d86270c52363e0f98a1c9ad7270c3a2899507f2234c4fa814703120f544af822d0e061f4c51d8a631002225c21f819f1e2d2b162378f0a81f301dc4ca835306ee281c50f89c30e720fe446989f5028e193c1648a450a9e308407c892101ea3654562837d022e07040e287d3147605a4531880113ce10f412d832105f20abc77d82470f020454061812a81f303e42ca85a51d8a17843bd85ff046e007a306c57f0c1933ee1b480fb0715299e121806b056a0ac41908a66833b1f4c51d87eb1002067478b4c1f8bc2180a3bdc5e1183d18362a68a0713861d144ca80d5143e1ce437b8881111a220c5318aa71496291c67d84f71ad625ec30680d90a2d183603b83f907a226b4385835b17da000c391877b04b6045c3068167143a07043228deb088535ae4e187390a9a1d144ca86f71102298c1fc88d313ea051c1a988971ad6279a67dc5691421093639c89950dee22345258881154e1fac53183f911a627d40a3870b06b62fb4001872319f60c141f28921087e0f1477d8177049935ae37b888d149610f421f8b8105f202cc0cf80f50edd2f7e31f8bde9a9b1dc43ac8e0509b9318e035816c97bf177c71a4b878bc217fa585c62917bd215607b846510aa12f231bc0e31d0512f607b8d8e87c3136c26c82c085930fe4440888d14c6292c54d89e7087a1c0c12d832118c503561f083bf01aa12f44bd89c30e8a265450f87390c6e2874585895f19260b243f788851ad6277437a4b0b8c6e28744e18a1f0e7203544a08745132a0fe47958ca48c6f270c50f89410e8a265446989db13ea051c11d44bd8e8a265406a89c312820fe41f084bd156a287462f87e1146a29e450d8aaf0c8e1ad41bc44bd81aa270c4a08745132a0fe450f8eef0e7229bc7948a1c81ab03541f083be849b1e0409540d5828e27d44ed88d30e8a26544a089c3143e08ec50e80d512f612f44ee8745132a25044e18a1f1df21ce437a888d149618da06ac0d5028e27d44ed88d30e8a26544a089c3143e281c11d8a1d0e720f841268a1b13ba089c37a87c51102223406c80f714c6292c6c98d4d022e2c94508424d828e27d44ed88d30e8a26544a089c3143e281c11d8a1d0e7209340a389f513b6234c3a289951282270c50f823b197628724e6c5890a15035606a897b028e27d44ed88d30e8a26544a089c3143e08ec50e8739097a277437a888d14963be44ca863787f23292299cef5124112f65038a1f13861ce465d824d939a284211dc73907f218b46f88881111a14cc3df8b0a81ab287c4e1873912821d144ca83f911aa0d4c5c3895f14de287406a80d901a208ec50d89dd044e1f1211dccbb1796142c11d824d097903563a289951282270c50f873901aa286c4ee848b844e2bda06ac745132a25044e183f9143e1ce45378a1d06a62e1c4af86b70d760f8431b8bcb16e6186c022823b0916116406a816c94df37c45378c5e9ddb1b74380464d8c9a0de2774c4750c093b2627b84fb02553a0e27d8c0c993f099464f4e5d84ca2fb26c2c2f905fa36141cb4ac581ea2b1421f4c2b8d7230aa726c5f9008a12825c7c229171d35e611e824f10e930ae1a886bf18560e626a6c35307f2364c08b812702d6313c0e0832f088532ee24186e70c6e177c30d8b129957353433841838d72397207cc0f90305324e2c98ec88593270c1fc85e5059219ec4d6866906b6324a1f0c57f12821d144ca83e1124215344e183f9143e1ce437b888d149632944af89f513b6234c78f83e312f5321e19781cd08851ca607a8a4e809b012c026839487c315d42bf89c3143e1ce42a68745132a250450386f7111a1efc54d8a4b1102298c1fc89db13ea0f844bd835318be225c50e85691422049c4e689dd1436089c5f780f7189e0cbc394829e87c306241f0418386e604cc0c144e389c612025c3ccbb1949186e310861b040235e24e6ca1f139a2c02299ca6b14c609943168b8709aa3a8c29943e1994a0f82585ca6b14c60fe41328b83170e13546f7835d06be06a433a812b0efe1e0c5858742989f0e5c1cc81251bd12e3e23285f6970f298c5538e8296a70fe41f9898496171dd41978d2093e7099477441838a0e060a3a2c08b14410f4e1168382815b0d9403b81d513e5022e1e98077015a0d941e9808b03aa27cc3a286e904fa3cc472b8ea093e704340b6838b1cd6014c11a8e4d08ae14a23a2c08b07a602b41b287450dd6121473586551277075425085f915ba09b423a805508ad1d1604583d3015a07547988745090a3cbc1b28655031e17e412182b48e8b04e45c78cab16763c8a0efc3cb041d075607d813102d9063e591834b026a2ca470c40ad87a62d4c05641038ca63cda056c3d30116270c46a8a1f12f6040c374827d1dda063c0ef8a4518421d140ea80ac8e8b23540838c9683bf270c39c8b86815b02b40b741d5826a3a820c7c27d0dd223540358071031e)) (q (ReplayFast.packedGroup 6 0x1212736c6551646297c13c82ac94bf19545918a5f014d061e0c380d69c6b16745634c658af601dc576816d0272121259bcb37096918d66328f0884ab319431a836518ca0e2c37483e311be15ec31e84ed1d6a095434183ad061e1a6a12ac28305022a4c12a803702e131963748df707120a042f38e3497f32f542bd8a7f15fa12125eacb6907122c4a332c07d00fe28fa14cc3891bee0d942bd84ed1af61c441e882990dd604e42db8d8318ca0eba14cc3651bee04242bd84ed1af616a44a383e312ca28941118a290c563654388848505322f5435a820f0b3a164456385c3059a199404c834f0d312f561b28e570b22170a14cc4ed0af6096c10582090b3a164423d8ac7093a19a402c867305322fe439543878c7e0f8c1e880fb1bee0e1c7478277041e0ab462c8bd49b8f39b46e34f2580ee15ec32a84ed15da39d4242830d048611ec25b868c861b195403b857b05620ad41868f2396462a4c09b816e9d07291c7414f1980e205c2777c16f04f22a4a768c57b0f3918d631a86e906ca3ad41c5828301ba35e231ac57d0c6938d61b28e349d6b15ec549816b02e204d40b24e8f8bce39ac4614e8389ee145271ac3d11d1529fe2bd84ed0c922da43468a7f09461a7434980730cfe0d3a658c3650aca1bac09c8afd19622cec7924e058af601dc5764deb88c21452220c1cd088136563858d8f87a226ca6bdc8df0b9e16742c88a93158e19fc34c830d061e0c2c1d68ce38d6a19a2658c3650aca1bac09c8afd17863cc459d810901f6116a220c32d0881319613f843097f71214576c65515d92f4e1b288df0af601dc32a84ed03aa128c7688485056a2cde375818e95e7114422a860e958b1ba41b2827d1cae0eb431f83d10862026c27683cc955f0914532cb691b310f3679883ad1cae2c8c5e980a6819f033c1e647cb9da2251a38ac5d30c56338a36ec4f70a9e145a34bc035008636320fec711086614340fe45ad839e1dc2209c23d0825012e0258e8e859303b4164435d8a0e04f42a241fd81f229940fe8aaf158a1a5c07481cb166e373c4ca8ef915e636bc50e8a5d0ca62d4435a86dd0a9a38d45088a1b09ee04842e9815319b21e1c3c4878b0f1a1c542d68a63148e20043e583950a3210ec1af835d04d6119419689d895e7072c6e78995087e20043c58a5d16a21b742a68af2966f250407481cb19a626541f1895f065210ec400878b1b6a38945794ac583fa2ac61f28920955f07f453280f9143e1ce46328a45111a292c1f283d112422f144d64a679cae3c623b2c765121d07f60fe897a94cb03e447f44e98dd613a234bc3f31cdd18361f9860987a223ba0fec1fd13850b2602f815883fb281c072c2c901f223fc30483e707aa248466e89ad1a0e1c2c1f983550fa628ec3f58801020a0f1421d817502ee1a5c17b88ff1a0e1f6c3c680ef11a6276c4fa832f0eb23a243288cb11c4a28440a980e509ee046c0fe8da48c1323fc077895f0c1a337453283f9132a373c4a0821f0c11299607786970c6f0ca410f8aeb0875183647f80ef03120f5c30689ad0c8e341c38583f306aa1f4c3ed8a3b0fd61e3453b8801020a0f1415c863711a627d436f8dcf155e25042a683291a4a10ec0e387750f2a145c410c4f909f605fa34bc6971281183647f860d14351a5e3298dcf0c6f26542708cb114211836077822d0c130e0c3ed8a770ca232c46638a108bf332dc74888288be328d42f842c98592287a26fc46517510e761ac8636859303e439c88ff140e03bc63282c78fba1bda161c0b1004e372a097c02b112e031409740f981f22882126c0fb021220e20fbc10b15b106e659b8702833b0e745c1412f887a10fc44980b305f2137a07cc0d501f204bc0ce8a1e825f1d144ca80d5025e25ec1e889ad06b6270c07c810d07f21ce42ba807702e205b40e08117156104be07c80d5025e06762bb8b50825f1d144ca89c306a603e41fc80d5143e1ce403b819d135a19541648e5b0372286c3148a1d0b4624840fb824d0682324c2ba88d50bca19ec3348697056e0b1c16184f1020a007c05387eb01fa04bc3fe882102d107de2ba835307f2042c2398db71af61adc6498c590cf619a412d82b713ce3ad4082419d81aa01dc07c8a1f13861ce43a289950b4624840ce86270372286c3148a1d03ee09345558c92849b286c1bb83f911a627d4145895f045a1c0c3e98a3b14c620044f3843d087e096c19082f9065a0714157875904ae1ebc0fa826e83ef01dc2ba88d5021611cc6db84a50d6e324c2788c5904f606bc05341b99cc6324a0cec73906a60fe472d8af7110222345318a4b1536225c4f3843d087e0df406281f705f2071405980f113b103e606a860d16a2183450389c30e8a26541fc80d5143e1ce407c897b07a226b41ad865500ee299c0ce85f90372308437b8881111a298c5258bed087a096c6f541b9932a0fe41e889ad06b6195439c83e312be067450d870b0a56120c1268a1d0ba618a472d8881111a220c3f5887314962b3c082850f087a0b7c2f9419d80ee0d6c1228add056a096c190839714ca23e207cca07143e270c3a289950e7218341fc80d506a601dc07c89ad0e1619541648e5b148a30840ce892101ea36541be81170fa6298c55389e70e46096c3048d8e833b287c50389c30e8a265406a873901f201dc32a82c9148a30842a78e5b0c1a) (ReplayFast.packedGroup 6 0x3d2434945819ed237a2184c35b078a05d47a78a2504460ca44fe89e511ba07f4184843b039a197a184c35b120a1ff45318873000613d427b8117142e1594592425591be095214cc6071e9e07f446f89050e22143414c899b1a7a0f444d9835b0c0e0f8c4b283e5124e36544fe89e511ba2414388843305160ca45c1887f0fc21f940e281cd0fda291c3af8105078a0ae415d82bd02ee05ec0c58efb1576206c3a38463044214745a68557144a29fc29584848533181c7a781fd05322f4c4a342999e9e07f41f189650866143438886070516278c512862b06520d941e889b313fa279446f88dd061235a4276857b05323ad44228d7b15fa02841b083630b861604409484587c6259438886070516278c512862b1ad2088c2e98d9513fa279446e88450fde1eec3d4829709f213ec12f881286130f8c4b283291092214c1848a4c93c70d945fc484586ca0f8c4b283d113660f944938d9513fa279446e8105078a0aec15e817302ee05ec4098a2517aa21141c581e91af204c4428c0d70d6e2ca2409c5d30c56088c2fb8b8f14810c261e889b307c6259419483090fd60f944938d9513fa279446e81c1038a07344228a250ba618ac111865f0d620d841b18812908b0d945ea838b1af204c464443098572098c33a830890271d643a380f308ca2e3c4288a770a35197e08283c505720aec15e817702f606343b887431576118c3368ad485073d3c4c08ab30506266c5ed8f4f07a226cc1ad83e312ca0f944938d9513fa279446e8813095f1ed43fe8441087e10f40e283250ea60254422886f0f660ccc44e87e90fea3a3a199c7230e4a19dc25786610cbe16bc08284f706651ed61ad8a630fd62a9c5f681050e460c143308e8f0cee1ed4437481386b6347c3fe87ff14c61fac5538b7100062fb44f18105078a1c8c39281a904ba19840bb817b0cee204c434886f00fe1d1c3a980f3039a06525edcf4f03fa0f444d983e312ca237c48287110a1a181c5ed8d3d928e2abc7924bdb86b62f6c68f42839e9e24144c08ab31a7a26cc1418f5f1e9e24140fe8bd30e163d3c482836503fa251c65287fd154e1c942d484ed0af635ea141c3651e9e07f438884330dd218f42bd82831b060eb472b813108620c746aa8df710ea01b41c580451b190a0e46f8281050637dc75a4d3d9e9e0f444c04ab39a7a0fe43888ab307e626cc1f5871106d63dcc4758c7b017534f67a78e1f13012ace3618d3d13363044607856b1565012e0d280c7009533a63558d028bf303a40e585f919d201ec0ca4f799302251c67589649eef0fcc7bac3e5122139063748e40957b2af47a94f7387e6363a7b8c51d099206527b7c013003a230a7b6c16509393dae0cf8d050d560e62747c35b0e163a3c5f64f6980fa03cc0ca4aef88c614723bbc1c51df6206c5778dbb157613e43bb4aef9ed21d4c4228aef15753da62d585571a112bbe2d7846115dd3d9e1e889689dcf0f5c1ea890a9d6304e463341a3887e10f405981a2829315440a44be3854a2f8a49dc07712753a1e3748ee6993f1b1c7434c138dd2304a051c36b01451b5636a8c9e9a7f1b9469f4b7d8dd62df269ac62b1a6933be0408cee870f29741c34c4f8dae313a332c44f0cc924ee056893a9b731b8c6dc4e8b86da3a2a52dc08114b5299e7258a669b4b02046d24e878c563a1a603c081180d329e22a8ca69d4f1ba475349ff801a27fa0f2c6eb03c930b63728eb0982718e461640a39c96028a55fc081157d2f763758c1292ab02044aa4b8181022f7238ec08117011a7e34f871c993f18ac64f43b38dd20eca6fec6e91bf938be3728e2e9cf31ae473c455d8ad61572270c6d709c12e763228b9c9ccf02047334da9810236a2768c1e91da136de2ba8db69e6b01d479a4eab86da3aaa44bc081112d224e040889298d31594634435d8dd60d72649c599192510861b584209ecb1b643994ebd8dca3af25c9c6e5172531ae3708c6a9dbb1b8476e4e938dd23a4a628c36518a13d8e03882aa9ec31ab428d4f0587a23c127afc96507c62602071c0e31ebb0d641be4f5b81ea2a6c1be86b119d23d6c49a86650a353d6e07a8f1f089e146a7accf1f1e393d162ce8f449eaf01fc0c94f55839a1112332c4dd0cca0df252dc1cb14b53d4e0e580e902a5044e440888d14c6292c54d8d93087e293c08987029ea3045c6184d0b839e27ea024c0491a152e263758b889e9f2fd40fe4ee396d23b8a37ec6530dfa12142bc84ed15da126c2688e148b5b071c2d64f4d86a632da7a5c14710f13d26188834e9e8f317c49b8a789cdf0ca4111819d06b639ba7a2c591109d3d0e2cf890c9e83126c79cc4a3188a3852795c6df176121e62bc88791bc5068e0d1876e9e5316ac09543cd94960f32747c3c303f209ba693c44f08aa17ca259c4b3196d199601788c8879b2a6c6a48cb71a4e20a2089c19f025d03461fe876e80df01bc374827d183a0f32037c4ed128e195455783650a1a01bc1c587cb04862f8c5e484851b7e127c154869c80df2abc5128a290ba60f9449380e907a226cc70f850d09da19546ca83e312ca0d944fe88dd13ca051c0378113018603443758a1709ee16742c88cc700361a4c40e88270cb219cc55388730f421cac1b081950b561992037c04300dd034627680d10b3a164400d86c10cc61a4a037c4ed0caa01bc34b849f0ac2))) (q (q (ReplayFast.packedGroup 6 0x4060878101003d17260e580e719e116060908a6304b216022c1c1cb01ce2bac21f45819bc22fa2172c9650caa2db20fbc0fd1e65022e238864f16aa07dc3004005800a2414045898101021c4421980f90b320b922bbc65516462dfa2b5c1db1c31159e1978f548abb177c3198bcb0bfa3a4c184c04508ad07ee1fd83fd14961efc78f81fb08890b960458005130202043888433120a03e41848b6905ca14be1088b1285cb00141848a0d0116260404087110866241407c8b6911be27f446e82e50fa61f6c553817d14ee15ec32484ed162617f434e869308be0c441778673152625942e7859f0b52249c07a851b0a3a1aa427b87210e56155c21b83fd07f620d40ca807b0ea513962bd807715da2d9c186848488c715ec03b88c51c162fea21cc64900da11d473a4309800a0c24514808b130202043888433120a03e4276863d0d2619ec4f7427187f609c2184c005144a022c4c080810e2210cc48280f911be181c1848463133610e403b865509da36345b68965045a1c0c3e98a631b26045c349868d096e19fc23d8a930d2e05a221cc0810871118e002808b130202043888433120a03e451283090c0e237c23180770caa13b46328aed16da1a5c2428975166d118e0028905011626040408711087310cc2bd80f88613022c0028981128e0c244cd83f91e8d0c260028905011626040408711086603e45068947044e15ec31585d30c0e0b943e987d914761fac3af8a5110022e3c67385f708be1184184859f000a241409c86eb000a249c045898113fa279421c82d907aa26cc1f9870b06aa0f141e1817b0cba32aa21cc92713fa2374219896507d20ca41b5829f052e096c13183b507d610ec0e6838789763bea184c08b000a260404087110866241407c8a0d09da285c24284f7093a016414f832912ca0c241ea89b286131c2c6d242e5870603d476a42dd961e1c0a05dc329065e2eda002c08b05ba001405d843301021c4417240bb88661c4417287110d9a1b4405d897f0aba25a2002c2dd000a0204219871106110016045800512ed0b7604588eb11fe02047a7859911f5022e1bb80050e2210cc04582dd070e28344cd86d105c90e1e16e808b0e2210cc1c3843917ea03e43688c110c8624ba21cc2dd070e15dc045871108660a2c5fa80d51dda303a1c3c377000a0b74045871108662644368830997ea03e2173c3e312b50b760458377000a23ec48282dd11ce39645a842dd996a23b41fc8e590e0a191c4808e6f05330f8c474408b86ee0014388843305ba0a641738a0d128e02b42af85710c32022a173c29905ba0ddc002843305ce1b7c388893d1b5e2ec450586cd0e890b761bb80050e2210cc145829905ba28341848a29070e3c8430c82e4870f1c442af85710c320352184c71108661b34172c59901f10b7614c828b06ee001438884330dbe0b745d880d505ca0b9e2bb8aca85cb282c367856b1e4d0b7638884330d9a3cac07c429986ee001447d89050ade23fa141c6e90af609f464b80710145099e084824f07150956632857b0caa1a5c49d41fb80920a7a0c6c45f15d100c66f88883159e18b42e98b8f111a1efc525822306523c0c14f81cd00c5001638880050d9a1b440188981120a1864514899b1db63c82018c0050e2232cc36184e5176a159a002cab31e9e26041418f4f053228a40fe83e312ca0f444d983e5124e36544fe89e511be23744828711086600144a3863f0c6a266c1ad803106420cb421c832503f61fbc3f1800317da045c12d82ad05660e243e58071031a066c09380a7142e1a0c37385650d3617bc2e4816a831b1dd404a87830f6606320fdc35b020a0f1415d82dd02ee05d404a87590f661d1c74780f310621f82018cf4f03fa0f444d984330e22241451489470c6a266c1ad8bdf144a18fc1f1896507ca249c6ca89fd13ca237c46e80310fde1fc43f587ed0fc62b4c3fe889900062fb421d811704b607040e281fb0572099c182872b04aa030c09287cb142e1b9c2b2838702d509564fe89e511ba241412a821100ee0ac212ac2e505ce01fc03e866b0e8e1d0c40a877f1e5107ee0e28efb0f021ebc0c6cec904de07ec3d4403186b604141e282b905760af40bb817502f600c421d81cd1df6063455d87af0e8e19b4747822f05d22b4c3f2403186b6041415d82b90ffa200453180031d1e1eb43d98743012a03cc03e822f08ca000401840059e9e28a40fe83e312ca0f444d983e5124e36544fe89e511ba2414388843305160ca412a899b06b6001431985df1bf6104c2ff845f1bee08446bc838501860c2408283c505720aec0b984630fc2298c52387fd0876070477d818b031a1d1c3a7851d00b23a72231c00317da045c12d80d70d6e142462c898e86130ca43f787eb0fc61ff40018bed0876045c0e081c5039a059c6f4805901e601f4018400586b63d3c4b28329145227f44f288dd144a0c243f787f30fd61fb43f1800502fa1ff444c800317da2e6c21d81c5039a3bec04a878110da3b243d485d50cee1cac231817701c23d5c3bb44639d9237a409580f308ca14bc28c43099e9e2594512822306b60ca44fe89e511ba07f408283c505720aec15e817702ea05ec18486ad0b02073477d818b031a2aec3a384630cda160c28d458192ca0ca414589fd13ca10cc21d87fd0ffe298c5b88bed0c7a13b42c080a90d3a) (ReplayFast.packedGroup 6 0x3fc01889af12d622ec08fc59f122100c60f283eb07e60b9407f80050d8a1ce41b5803111ae277c4fc897d0b3e248c2bd84ed08c6250c78f888d0dea1bdc6f886270a9e288c0e18a1280630dac0f283eb07e60b9407f800500623d0c23184210b3e242431780050d8a1ce437a8881111a220c5538a9b159e0e0c1bd8e0101ee1aac2278d030b3e2424453811f11923bf2018c57b06d6001436283eb0e7200c407a84ed08c610841c18a3511061bd437b86270c5218bc2a78945127e070e0e18eb088430f54620403186d60fac1f980ff000a1bb44b988b308c624b47578f05000a1ce436286f5111a292c74d876b0ace1efc018822306521194138c063053d00c600287390d8a1bd44468a4b0ace3a6c3b580050e721b1437a8883159e22343df83f904460ca401885f7052e175c13840ff87a203fc00287390d8a153c37b8883148e223452583d11d2a039438884ed0af616742c886dd134e036475a80a10cfe170c34c85cf0642070422242e5800a1b141f981e50e72240447783d111d6167c4728c9904922234148c6f50dee18a4641890319523d12124c0050e7213b447b88f311462a6c78f838311ce08b432a8b6d11d107ee28c86b10e39079600286c50e2210cc07c81fd11f5070e2bd81390b6e120c21081650945047e00286c50e72047a0a8c36b0dda118c754411f83f63c72087c077169d03fe47789ab01cb0d9463d406f872e0e641358269007d00160878a550009016e3248378800b043c0028a0d00b61924037899b07f21b440fe84ed16d2167c34e8b13124e0c8410881cb08761ffc51a882901ca2602037c10f141a016c324871100de249c2cf81fd01021b3430c89811452197424180ff049101be0878a1f021e283400280e90396062402d864911be10cc2768b690d3a1a4c5898bcd0bfa0c8410882ef008a3604037898107d220a43ed8a3b02fa20042c8843b03222b1c1f581731c8501be02d810f141a19245b485fd08be2c4c02284ed0d3a0bbc34983110642001407481cb0e2210cc70f8413155e0f4421d834f0ffe0264523843103ca2a0c50b405b821e2834037899b0da207f476a810f13361b440fe84ed07f2001451281cb01d203944c0805b06a61c0c58887d3064229ac34e86990caa18f433989470daa28a2072c0050396043c36881fd09da0fe46ca83d107c626cc4b284df0d4a10ec3fe8aa70e5619cc34986550c7a251c43f8a2880df043c5068711086601bc4c0808101ca3b54002810f141a01bc4c0808108661c4407284ed00b620a451d88010fb605f43c687d314d603bc172811f071a28944fe81cb08760c840e18a170c6a28a42e9829102a21a7431386551c1e251c197858380960642148c5d30642020434e86990c4e195433986110522251a0e1c0050aa2160a037c10f0d2e043c50f810f141a001407481cb05ca047c4fe88dd13ca13b46ca83d107c626cc4b2865f09be01bc2a88a170c6a28a42ce8591158e1a9432c843b0ffa1ffc5538b710e5606440ca81c30cea05ec03d8d7080df00140878a0d023e0b941e889b307c6259426f84ed0cbe365407481cb13fa01bc50b8635145216742c88ac70cb21a9421d87fd0ffe20045538b71148e1e2c39581950386342433a807b00fe33ca26fc4ed0396137c3ff843b0d4b0c84194869d0caa251a32fc7110d9a186431a8a2889bf291c5b880e913fa27942ce8591198e070c0c88195158e05ec03f865915710b960878a0d000a1c442198f731302020407284ed00b620a4002810f141a047c1f583f313663dcc4c0808108661c4407280ef09da016c1b5859f124e0b9438d8719086a289446f89fd11ba27943ec875f09be154450b86350e9228a409f8d35128e195435244df8fb629dc3c687d304b2016c506898101de02046e88f5300b2045c3a48a17150636f422f847d09390b961ea84ed1302072c74b8f7906422e8208fc10f141a0014388854d143e13b42b08a170c3213dc172806f1302016c26f406597c2054c21d811f00c9160e27b800509bf20a43ed8a77198501960588637064a0192037c10f09da0014388843306ca0f8c1f28965124e072c26f89470caa01ba26fc00501d2072c27b832908761ffc523851685cb043c50682e5143e158450b84f70e221864276854d000a0fac21b84350e363dcc4c0805b01de20a45f08cd90fa61f6c3ec8059022e096453b875f1b7a2ea423e845f093e189c32a876d128d0b962a6810f141a289400287110866197c4c0808101ca13b42b08a1709ee137c02d85831da9016e4c08a2500b608b4172894689bf043c4fe800507e60ff41fd89b307aa259476a81cb01de08b467588291d2e37443ed832d14ee137c032465f821e28347b9865f0d2f0f94493465f821e00140e5843f0ffe287c52380e90ac2331c50b465d882635e477488748c6b120c6ba863d1d26126c251887508de3852300ca3501ce293a05cc227070501e623884a1093602e403c8037006a1802087cdb50cba1c4432f8c0f1e9e043c503857316a1043e08785731592043c2b9865d0cbe18d44bd865d1282286c4ca8b8d07f23d1c36d8a1c8c6b197400283d107c60f944d986351281197e08785731595043e32e8711021d19766bb865d0b3215e455a86fc8cbb3d2c00246438396039c55f4635942224844af899506522fda2eac2270f31043e4de8f4f140d)) (q (ReplayFast.packedGroup 6 0x1c2c0a889910af6195403b82e515da1ff402b81a90f69054649e871108660d946588e6b04aa0d947208ea7026221ea087c655021d0256002804d1412274c46589ed00621b1439c862f02a21bd44bb888d14963294173404d809a025449181c38b3e079204ac04d061a265c01881e5012a25840e183e3052225f20e1c9f913be235c48083e312fa001439c8f1f113a1ca451d880109c90256026830d132e27e44ef88d7000a1b1401881e50e7202544be81130e521bd451d8627024720041724095809a07940188901061a265c04a894311b227e446b871107a226bc0d48442812b0134186899713f2277c46b8901000a1b1401881e50e7208ec6528a231002221437a86f70c4e15342a784ed1426120c4fb84a300da36fa026c1c3012a00c41868123000a079416d8261000a1b1439c8881111a298c5538a4b009a0f8421e843f016607447b586ab18361dba210c59f12110b6e0e18095006200140f2824904c3167c3eb4249800a1ce44408a63154e01341f080050d8a1ce4440888d14c62a9c525843f1ed63c5a0e1c09500620c340918249000a1b140f287390386098437a86f70c4e18a42a6854f05b613b403b8b6d0946258c241895c85b7251416d893e84c322044468a63154e292c13041c3812a00c418681230492001436281e50e72070c220857b09da195403b84a308420b943ff8801146a221437b854f08a208b431a445192fe120c4bc44218caa13b42bd80770946015c00286c50e721c44792848308421ff44008a63154e221402683e10dee110c2a7844f87a226aa172c4ed05c9110e00286c50e721c2c1ad84ae8883001436287390c521bd44468a4b084310f4190833389da2e820e1c0050d8a1ce449c88ab126a15ec27681c30c4e18a44a282db127e153c37b888d14960b9653e843c85b713b42bd848318d2128c0b286830d25070e00286c50e721bd4440888d11062a9c5258acf087a10fc2208325038207142e781c31a650a4607a8a4f0fa628ec5318aa7100209820e8c0b30e46341417e81d084c3001439c83e1009a1b1421e843f039a07146c287cc83871a9c6dd84610cda17ca04ac031061a048c12481e5125e3b5c00286c50e721c440e189691ece261438580950e46226c44286f704c215342a782e5133102563398095051b189c2768692812b070c7b389850e1610844b48989116e263400286c50e721c4437a8881111a220c5538a4b159e110421e843f05fa07143ba80950ee2210443682610cee0ccc2c6836306c233fa130c8b90353181c7924123800a1b140f287390c5e1bd4440888d14c62a9c525812305223b5a091c1e50492001439c86c50c5e1bd44408aa707c2220c567888d149629ac5318ca5190e108402682db02461c8c16086ab0d4e1c1c3848399072e2e3c0d482610eea025442088630b5e313c25486711a4d048e22880050e721b1431786f51102298c026888d1496321c55383e111062b3c35586a70e0e0e641cb8b8f04c2097433b886f10da1d4c0e281230886002c146844f0bed114633980050e721b1431786f5110222345258aa70e4a16a42bd84ed0b9e070422183210d3110860e1894d07c625a216dc0050d8a08ec2288ccc85230134002873907c21b146ad843f1ed63bfa124c1e511da108428c81e5000a1b1439c8291111a0b6c12488ea85b7001439c86c50522220c567888d149622043f583d107c623bc474870b06b61ed408285d30c5210f416d8cd48843001436281e50e7218bc37a888d1496175c47583d107c634c4477430d83ca137c32f84330e22001439c86c503ca118c26f80310c32250c186888d1536292c4408aa713f2277c46b842112fa03d431a837d087a10fc35581cd038a1c8c17e8efb1d221f32210c4330e22001439c86c503ca118c26f80310c32250c186888d1496236421e83211e4a0d947848e4102ba28c2186c8d90dea1bdc313854d0a9e284c37581391962108418684ed167631945b6804104ad186600286c50e72197444686190cbf167c491465d91b21bd437b8df10c4e15342a78a230842284a30cc9f913be235c002873914963c7c652897d07c6258226fc463000a1b1401881e50e721c44219861909bd18d607a838284ab121412a4619911a292c4408aa709cb13b42bd80050e7210f421f83210382173c2d48be70581137e37a86f70c4e18a4317854d0a9e2d6426f88ad128a108449f44df8c4e3cc4276807709ca15ac5f18f3688c70014362803103ca1ce4480846311d6137c44685190493079464c82488baf23dc47988a3000a1ce478f85198b3e239226fc6f50dee18a42a68c8312062d6465484830b62213c26889f688c7001436287390e2210cc1e883e311de23a438584630dea22044468aa714961c8c21e8d1f0ce60c8435188e688c718a43178903158a239a210c6eb19521e6c6ba84830d7e14144fb8e93118611bc00941d186621f440e84151800a1b1439c862f1eb103fe00a800d10ed00c60188e31000a00c41f583f9132223ec1f989a907a225dc1b581e50d8a1ce40a884630dea24f478d888c80630fe40f28711006223b474680ff12d23b5c0e1c0050d8a1ce407a857b0386223437a86f70c5218bc2a78999125e0b964c9807709062bb20e1c4ed131222dc4c680050e722a6c78f8383125e08b432a8b6d129903fe1e88b5280630fcc1f581e505ca) (q (ReplayFast.packedGroup 6 0xcc659e862716810c362a883ed024221f4488882f0ec63d4a16ec67d1de504fe261813e82af0fac0ab82dd022e0d9408f8c7d0dca154427b852b16c6334c17e87351d72249c2d4839085bb0d9437283ae84932d8c39a8d97050e006410586c10b16142a0abc24902ae1b6416e899a82af0fac2958331061a0f9466e855109ee0fac5b187350b521c9c66c882f01d21d8c3f4890f124e246448a892502ae0fd41fb8ae1121209945ae839a861b0fac29583310aa213dc39a859f0b520c341c8c1cb01d23362198cb6318c10c3648782dd87da363a124c12113362fd44ca413d87d60b741f6813d0a9a155412489931596285a124cb97132a09244bd413d85ba0fb41f5813d05cf264c37287330cfa2844172cc8b0b3a3b2a09ec2dd07d62e5c4bd83eb172e04f41f28cdc827b0fac1f683ef05ce0b941b2811f18fa2e5c09e8b63185a27d44a08a1d01520f94363862d12421be4074888d0ec61e842c18f5285fb1694399881f0cfa04fe00d8f6e827b0d9408f8c7d0dc61d245cf813f027a230c1218e6c85cf2e5c1728249943e1b8c12442e5972e265216ec3eb05ba3bdc4d642dd972e113c4bc42db8b223b2a05cc56301de047c0a38a03144e2d444a480b909da378c32884830fb22ef451542c189b20982148c1ab05210a660d08eac82372aec2ee811a8053234c4fa8753101e3d343ed878d0fa629ac1a980ef0102054c1c8811905261ab42ed802913b10a4e23f8616852306840d38cd8835327c40d4428381de3d342a88121152d09ce0908cd884c3135c6de89f084ab1cd439985b91d49092655287350a762b2a0e8c6c9186e36f20d4c9d7119e2aea0a8c0ed15dd048e3648f0e823f001439c86c50aaa1bdc4468a9b03fa06a40a8811f024605460a881d107ca229a0e8c0050e721b142aa86f7111a292c0d481511eee10f44408aa7087e02cc0e38d17064a0f844418a470fd616b40e88d451bba3dd411dc361057604120a8c1a902a20a2c00287390d8a155437b8883111a1d8c52581fd039603a45e28f53087e11140ac89a5022e0fac1fe83fb16a62abc1b28749135e26ac1248e82835308ec1e88151000a1ce436285550dee223454d81fd03523d0c4148211045a299432f423b87a2048e0a8828b000a1ce436285550dee220c523888d0f421d8c52581cb01d23d4c091843f088a05641fc83fb016207ec11d89730dba012a124c0b11c6508ee00287390d8a155437b8883148e03a4688888d0ec6072c68d8a4b087e1e8454d8881154e32dc67485f883f703a40c84123800a1ce436285550dee220c523888d0ec62a6c52581cb01d210fc2228d1b02b20ff41fd80b106621f343e7812312e507463628bf31a2a1c920a8c0050e721b142aa86f7111a2a6c52581fd03a205441f181fb023f3d0c683811e83f7001439c86c50aaa1bdc4418a47111a1d8c52581cb01d22f1421f8d1b1a2225ac4d283cd126105460fd8421000a1ce408f8d1f02a107ee002873903962f142228e651261074600286c503fa074421083d507a2001439c86c50aaa1bdc4468a9b149622045538d491ab607ec1f0843d087e0ca40e3894b115e254c259875883f7001436281fd0e72155437b888d07a207442cf8919122a229c1e6890c83a30f541e880050e721b142aa86f71106291c44687631496072c074843f088a346c0ac80b103a224b449c8f5a83a3001439c86c50aaa1bdc446876301d2072c0ac8a4b088a2a6c19482931052252a0e1c273041d06a61ea81518b3e242a068c0d10516025401881e50e2210cc2bd859109da19245b4869d0d262c4c1778311069e02640f480731da2128c2e181138a7e05ba068c0d1012a00c40f2857b031210cc276864916d21a4c34e85ff0bfa19cc18882ef08be044c1f48aaf071222b41a78a930c81044e108832109da15ec002873907a22c04089892d12f222d403b8f2282270014362873901ea18d45b787d30fb607045538a770b9e146c2d48e0881a3044c1458095000a00c40f28739086613b42cf864916d21a4c34e8919114e1f5c58982ef06222204446890b069e2a9c5258f03015213946ad80d0822700c40f281130842193c2cf8ee31215044e0f2800504c2025401881e502a20924089415187f2044e76b859f02262422091c0f50cca07ea089c64b0af610e403b8aed0ad609b402b8b23167e0acc0988eee812b0014362803103ca1ce4089812311ce164404a888d1496175c21e88eb06520a62091c113006207940028739155e192c53288eb0422054431a8a3b0245054628c81e4822700c40f28b69114a001439c83eb07e60fe430688ef11da23ac1b5859f11ca3d146038c830dd61b043248b130a0e39f402284bf04020eb204ac6f71be2320c48185df19522f344274031809a00c40e1891c8063013447d803103ca025449e80051412274c46589ed0d8a1ce40a8895b07c625dc0e886f50352044c4c841d18c4e2d920d4c93d13da232c4bb8189000a1b1439c86f5110222345358aa714962a6c21e843f038207340e28c790f9a0be417e872305821aac385869f06fa22ec50580d905050546504893d000a274c46589ed0d8a1ce4388843302a225dc11681a9111a1bd437b86270c52282c03b81d105ca0b744c841d18a9a2d64798856b1d4106a65258a9b087a10fc26e83251df5054649e80050d8a1ce438883d11352) (ReplayFast.packedGroup 6 0xa4c49083d70526052405f8dc11b6a2b841f38d071c461f4c12c808105823bc40e3428392ba18dc49f41c79a0e1f6c53b878d0fa61fac077802312be25046928637038e0a4205fc29305061b940a480ef010200a42d285950fba02fc76282e51ac21ccc21685be817f16542d28a1f0df223547628627185a0b9405f8b408527167c14186e5052633d44934293829203bc2aa87dd0fad0a461aa8bf307860f1415c87750f2a208460642838292008c08f82910cae0a0c48784e119ca247a141c11f0522195c0a480230b3e16942ca8293050619f46b08e510e650a4e08f865719c90a460a480ef0522167c01485a50b2a1f741eb8243181a13d414984f714210a4e040837708661b8c1ba867d1ac21ccc2de842f061e1a6434a8627091e126437c8df90a8e266c08b8e668523243c4938f4d146e1f5a141ccdb09c23b2a121c35306aa261208dc11b142d05260a4897b1e8605260a48ab083f71b5c2c041cf836210ba0a4c59f02922fd44934149839e1b942cf87d71106291c44687bf110209642aa850d03f60364276879f123e1b2412189090506248c571867d1ac21a6468785a90642345c4928149193d0a0e2768ae304ab19245a042438dca1e7c2768365155e19541c582431b7e343c34e84850552127a0fdc6e5148e167c3cf86dd123d073e2cf890f039e1f0448f41cf8b3e1f5c4408a6300462fa41e8835b1221050e5e886110cc21d7203ac075093d04f627685b51bcd04b637288df024730ec12a411b930213844cd40d38ca22ab205cc425075902ae2f086c10cd2142c00c82d08053155450f4023824603a40e5811f0046195c05c855109ee00a41f580ab13060a0c58e8c0d133a1e241a884391ea502ae09180e9023e008c05c855100520fac1e889b507da267455281171ea60f343c440238052047c51680b90046260c09181cb05062674077855109ee0fac6a08b1d198630343138789104e0d441aa8f53153626d408b882907aa0ebc108896716be2e92011c029023e28b409183d107c626d44b383ef017213dc2a886c901d20a440e5811f005227a450088e1198e207441387630f423d4c0ac80d3032a0ef40bd83b9004602ac03f811b10e5048e014811f1252047c0148b0c81a7072c0fd40b9823e00a450c81231306034c05c8a2081a7047c0148a21145a1554091898301de286406986eb071a27a450083eb0b3a389c2c8839d163a072c73087890cb20a647a98117025a1dfc1d78351196e30343ed84f902fa29dc7b883d8824700a408f81231441012e074876300960562091c029023e28645f58a2d0aaa00a408f859f125203a41e889b503960fc41f780d3071a28041f1859d0b22259c7308659027a05640258123104e30ca09ec78916e2291c0ca8d0900fe01ec6a541238aaa03a41c68029023e286450080590096209c446851d0df2117c31385611b19012e07481cb0ec61e847a98191032a02ac02540d3823e00a450c8a2117d600a408f899d07da26d42cf892907a2260c1a98cb70fb605f407481cb07ee0fd451685551806167c49483d50b3a16444b38c0d032a398427c807f015619646a54029858e154427b852b023e00a432b83eb0dda048c0778147027a073c39a8f651726034c0de83d511ea050c00c8316827b047c0918029058e0a4c09e81cb0ec90a4e09182c70aa2047c014865707d61cd42d484f701de02043768cd9022e0a4c163812301de13dc0408551023e00a432b83eb0e6a16a466c81211eca0b744ca42e58cfa3c32163c029023e195c1f582c705c90b9e2688b7285cb36d450842c79eca2e5c1724029824603bc04080290aa20b9c21b82c705ce072c493859f143d0f365238cc685cf00a409183eb05060b9c1e680ef09ee02042a886e50e6a16a466c8117075e154427b80ef081b0d4460643cd824603bc1f583cd13290b7664582dc85cf048c014828301de154404084f707d6266c37287350b52336408b82939726073e4d9815786aa3032014c12301de0fac0ab8029039610dc0e78b97142e247c38e835507ae26aa0e7c3eb023e055c0148437039e071c09180ef0102287c4ed88d313ea1bdc38e8881111a220c35786b106a60d541ab835914d62a6c5238ba9081a20a4017830706061d44407829316c628720abc555142e2e5c50f40298052285c09183eb02ae0b9a172c67d05c9055e0408f4d146a284444186f90c4e13b42ce859116823b2a014c02907d62e5c50f88d50dc6048c07783770866051c39a8733185a16ec2de867d1d8a13ac0ab8bfd02a6016408b83af06d616941f481ef09a62eb40604157963a1e22014c3eb172e265409183f707ea0fac5cb88d50dc61cd43998b630b7a19cc3428a1d014e02a4014413d9e9a1f4c12c8a6306a6195c5f84123827a048c4bd813d0246055c4b486e507d6322c399867d0b3a32fa0abc13d024604840ab86d9130225ec186c5510b3e243407482fd9ea61e2452386dc82af04f409183eb12f604842a887350b5221f441787631ea63d0a091c157061a0bf41f586e50d92154427b87350b5211040918727086e096466c888101d21f5a220c6e506ca0fac21cc117075d0bf6186836507d6047c63e86e505f90c3618683d1084328bc4ca430d8b3e055c1f584210b220fb42cf83eb0b3a0f4418689a70b52351a210c90f01d20f362ce859107230b7439b8cdb0b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139638583c5020a05d40bb8a3c89c738ac0ec44df926e293a26ec23d16251326722873288d711cc2358ec085d319b417484c90bf512e60158dca89671c2c6a744af8b6a3582254c6cb0c5e2a145f7449f8c5e1be224cc0b71c59124e2008954891f0b54107448d8a9a0cc4373850109062c9454c81bd0b0e170204ac09511f502e637280b883430684024448191ce0f741ed88e911d60d5410f8b8088c70d54543445186ca2742206c59908190b2637282c90759113e0028a0f0046241a221c385049e08f425c89168883273c6358203062b0f2c18a82d08603100c1e183010e4510e63708db0886f153c27b84370b56205451f880d024a120429c44378a9e13dc6968535024a138a214c6e50c7e227a206c54d09d225c21e6c3391b2e0aaa01cc0391b8d0ef64e28951044624ca1dcc27b0d150e861f68d50873b093c11e845a87230d9473443758c5220ea1b9c4a5093a18f4242433192e2287a102c201040a0eb2186c6491ab10bf60f481d901f10be6113829e85bb0da47668e0a8593307461d42c186b60fb45f440cf86e6033a14ac36f19190a4e1528bc884e7195c6e6412d825a046a0f7c6bd0bc204fa0e4c237055904b601187110cae373467a8a06823f2e7c419411b943e008c2cc8a0c817f08c46ff406589ea1b02014c5050b761512011c0bf0aaa00a4011811f025a260c04080ef03de24a40e58065129218dc4b383d5136a341c1aa8a3b18061f7440086f9052a10ea032c029023e07bc49481cb0392267405f812d1306020451080ef0aaa238c500802304e6289c276865516da259c11688290fb628ec51a878d14ee200444186f90c5228ac08d8a1900ca2a0a139c0ef14ca08440fdca9503f507be014811f1619072608f8029017e04b44c18a210b3a03bc2aa89e9140223840118f4d1b5204743e987db1476298c3c6817d14ee20044498e270b22330c28e81cb1cc213e45fe843b032a196405882f91c5104b608f8029017e155437688e3004604b44a48a210b3e24a41e883e3039603a44da8967065210ec3fe87ff1002298c523878b110a0b240e481ef03f6289c31786f90d922ebc08d8a1883f72da43248bb883df27a4500899d1da60d6c519412d823e00a405f855500462884557859f144e24a40e581ef06ca13b432a869d064210ec400878b110a3d4c08b8e4114562ebc09641ef8052047c05f8a210b3e24a40e58aaf144e16742aa86ed133a3b4c27686550d261a741e88591064226d4730838f0cf620045158885025b18a437c411b8c7a13b42b084831aea27dc2518e930072115a05fc029023e28b408f8029017e2882069c25f03fd030655186f88053034c01440bf823e195c67a404b89e22e82014c11b03f600a446a80bf00962d8c3408c3b0c7a3b1a05fc11b005202fc06088010f163d4c0fd88d5110a09cc4ca86811bea1b2c09086f91422189c64d89dd16461a52060c0bf023600a40fd81cb004610ec19088d50182012c5b1842b0f8d030601180bf039610ec190811b031214340968b630dc21a041608730809702fc074804b0ffe20045238885143a1b1c37c86270c5a18a44a08a1b0376091458e897a809702fc0e580230876287436388d513ea0c84372838d017e10cc0c4814703de03a40e580c1084a30ec4d682931106291c36e804a85271b1c37c86271c59030646a850d0182207c50885a7167a133c58d4273817e046c0fd802901d204b43ff8801146a291c4428e13143a265437c8f4d0c4e18b4314897b1282286c12281bb97661812096c0bf023607ec01480e90396008c21d83211c26265414982730a1a062416089951c2600a4074802308661b8c398868505ba04b408b81bb0c863bdc21742dd8a1a13d428285170b4e291c26782db91061a74163c6270df10b0639785871816169a149c8d5086606240a381ef01d2072c28680c104e7284409082fc81831b8c3998735103e1a142de85a7014e133c269869d0182189c02c878f0df107ee08d8a1e825b200c2a58493091a1a7208dcd0f017e046c0fd859d025a155407481cb00463ae413984f3058216443728ecb027e13dc1b2840d197d09ce2ce86e5024609cc6b082838b22130a139c59d0b66130c2e382c083f7167437285b5172e35842c8813f0036007400986bf07423b82091c6e50245012e28b86b117e6072c011888100962232096c591017e046c0fd8a1701d2072c0118e35025a19f42798699064210ec1e687fe83f71b945df404b8fd6012c17b83c28237046c1498c5b050607ec2ce8555017e072c0118ecf09da0b020fdc0bf0396316c2ce855501d210cc0fd8b630dc21a046fa8731085e16cc18a89cf04e507ee2aa80bf00460b1c1ad89b1135604847a987870f1a298c0fd888b072a182c37c42c78b3a155405f81cb00462af409084ed05b60b0633e8b410d32189c19086f914b210ea141c0bf18b603a414189930b220b02032c46500c90b0645c859d19b60e4421384f3066109ce13984f71d950a0e141835307a225e4090830c84e716a42d982731d950a0e2ce8555017e03a40e58023157a048427682db16820f5432a83d1050625e2149c433038d0a461a98c0c838f2e5c2da86e30e620c740a481cf027905262ce86e30b6a35845cb852b085216440a0411b817e008c4cd81490236285c1e8855102421b5c4d9835b157905263718bbe817f) (ReplayFast.packedGroup 6 0x237c45a8017001a00542d188430b1a229420884f28b1b015c00b800d00a600540a380e70e3a1534554898a8adf12bc45c8017001a00542b7801e895f22e402a8017001a014c00a887b07621afc257854d1d6623442a78acb11bd12be029828305860fec45a812906aa005c00a800d10f6014425788a50b1a237c38e80d901ea059c0f088428b1b014c0288017001a00545a3801e895f0a0c1fd88b502520d5400b8015001a21ec077871d11be33d446a42c391720b0c3888f308587005c00a800d10d60a0c45c809f013a025c02a8053095e0ec4161854b851a2b6a161c8b906ca22d4040800d0252014c02a83ab07d6008c45282c3111a1bdc2a6854f047e2342257c017001a005425788388987166456d44af91be22e404f809d012e23542a58be515b50a0e00b800d002a007c45c805500a6360c45a8017002a0034146887b1172163431f886b0046229441c8129076e025c02b80550a96167446f82831a7e22b42c884c31dba12bc02688d10c5a167c6a088428507167435e82830cfa35843348da305d617ea31fc017001a005441c8b43083619f464586118b3a130a2c6c28d19ea237c39c88c107f6163445281eb0b3e31e22c6c28d19ea237c39c88c107f61b14094805500a216343d888ac8b1f1954159458d802e0054006887b0aaa22d407783550516163446c862f044e2d6c37c458d802e00345b4877d04a22c4a2a5c055002e014c79580ff0046230420d83aa851b005c00680150519104602880530a9a10440b744f380a2014c38e80d902ce10460f588d487f722e40068c511c950b0e028805314962a6c21f8dd718010a362cc801e825322e40298055013a025c04f8c251d7a04a420788e3002e0054006886b003e16640fdc017001a0054095c58310f504a674a88b881a3005c094404d81a2271c146804d12fe04ac1618a0b01ea1634492412b83f604ac3b08a2882930fac4aa412b943a0fec51181fb025612143088a1505862cf4505412b83f628742b280d1138e07ac095854b143a07ec06889c703d6236c2db8811089904ae0a481fb143a159429582d901a2271c0f588db0b1e16a42db8811025613cc2ce859f119a00cc043412b87d601344bf83fb144608b406889c703f6051c04088db188610440538999048626c417a8b4b0e161f4c4aa87eb154e0f141e1872b018e069415e86770f0a04aa0a4c1fb143a159406889c711b628ac2da8b970292107a1fdc3fb142a28740fd80d1138e159446d858f0b6e20443248b168b1f03444e38a1d109a07ea2a5c4ed0b9d0fee1fd81fb143a152c6ce8a288a9701344bf852b090a152c4a2821f07061f6c53b86dc8a97287470281fa8a8f02046c5428d87ba258a0a4c1e90f39034616181fb143a034451485471761034650e8a0b03f6051c0688a2b051a152c2c689250b1e26640a4863e8b1f2874637858e8c7f01344bf8353142a13dc31bc0f518190a36219804d13620a3416c83e90b1b167c50e428d8b1a28ac50e8963009a25fc2cf89250b32282c07a8c01146a220c1468a290a8e33d2146c04d143a166450581fb12fe020446d854b0df2189c19a8a93051a2c5c0fd8a1d11b62eb434885b90af6173a19ac3351d01152e0fd8a1d11b6152c2a78a93142a0cce3428ad683f701344bf86371452240c50e8081066625141618a0b004603bc2aa89c70c7e1be43178a230efa258c10f81fa8c7f0b0c31f8a0a8c871be4320c5f111050cce1618333141518fe481863714521554026897f01de1f722c7c59d0b1d0cce4818023138e28741a483328c6f287419e88788c3301dc09c858b1642076230bc5250a4e05c20b1c1d902c62c82306c5751e75162e2b48c388ad71b8c20f8d9a8a7f10043da44e38692327437284e2839301ac71d40ab84ea0722026c3d101560f6c4e3804d000a28ac514854714e214fa055c3db138e01340028a2b1452282c011856a809b0f6c4e380ab13321b2c50e85991416008c481858b1446013451581c70b3a121450a854f09ee0f8c30689628c2318bc70289448c1b1644423860d0df2189c2768b408c1b19f444688830f7e291c28a845f0af613b45a08699093a189c32a832100b227ac4a2458b943a16642c58a2b0b3a164442383e30bc219f426e8669062a0b4439b830b0bf7171c62b458b87b6162c4e345f986d21d322eec70b1581175e276856d199d163e2c8884682471b8c39940ab87b6271c1618a0b0046240c2c786e5143a0d9446d8e2f090a167409184f3013607a42c8884718de19f46b086990b8a0f8c05b8171015616fe0848dbf093916ee4468a4b178916b62cc80308b1f28ac4e3858d8586162e5058583804603422c0c365003204c439e83ae8ad7240c6ed8a1c8ac70db413a8f631a7d152e28680230a9e034450a813d14550afe58382be8a8f28a400286568a7f1bb4096890287f7282c161c5991439056639c81cb01ce02045228a5b0e3a27ec44683fd07f60d5c54d876307060b0c0ac453b8b2e14e62c78cac8a0b18f433d869481b7036c7ae41d18a9e0742181c0770c8a0ac214cc5df17550a3e03b855f0dd604e445e8b3b1e7a05b20aac0810a0a15042d885bb01f1054e5928a1c804f04840778353010220744138a6315361d8c74c839b06fe05540a9829906060a3c0138e728a3302041aa870b10e513ae31f8e791c1513a628381330a8d)) (q (ReplayFast.packedGroup 6 0x2d243438f0a86e30dc4441841101ea17c2243c4110516281c1bb83cf135a0d541bd87db14ee0f741ef892101ea121c322867b08be011457482511422080430f448788220f3c4d6835506f619241ef87d314c628843168b810a9a308471b868d09ce169c2c384871cba2652243c1390dd62f742438e7d0a89104610f868282a70d4c371854d01020fac1cb889704b6045c0a986cf0d761cbc2084803826a0eaa3f9c27d06050fee09a80a6825f0fec0974273932a108462f402784e6281c3b088ff01de27d46da8a111c4a334c4ca8027198d1a0e1ee895e8c9b03d41b8c3df124109ce1398c930ae61a0c56589950c9a286c1b88b51128119362f0864c86e31bb400289c31e8e100417dc3cf13650b2e132835301020e6c62f81a7169a3afc17d80b11049070e1b882cb03851fc61a38c348c3314042c686c0801b003430c4163801a058a2b5c00d0ad5138e00684e285fb003417e439d801a0e72221c00d088511ae006846a8fa3003466842dd801a0b72164c00d05910c2600683088f9f00347b7408b801a022a2bbc00d0aed1f1e0068a5e8abb00342ae47c1801a39b23dac00d1c9d063e006818e8f6300347974103801a040a1d9c00d0765076600681d88e4b003439247af801a36e23d6c00d18591b7e00686de8db7003436d46a5801a1a923cfc00d15f11a2e006868a8ceb003433a479d801a3602332c00d0cc91e6e0068b2288af003422b445d801a11723cac00d167d12fe00684be88b7003422d478f801a310a3c5c00d16551e260068c3a884f0034213441f801a107a3c3c00d16f51e160068bac8f07003440841b3801a06ca3c0c00d15251df60068ad88a9700342a540a7801a029a3bbc23f0272386a3b7c5550df1181e23f8d1c8973020425c832d1a1512e61aa80810dee223454d837b0432292c38e8d0d09720fbc192843c883b18b44f9412b81021b2c4328075801a21c462886e51185014e00684bf192604aa028c00d10ee008c43d84bf1925005e32a84f100e90056342841d0e6d003600a800d002e007c029857909da0142029c05311bd160636280048a0b181c2c0404d8a0a01321dcc3b900990a6614c804c891b1234026430386060132275c4eb00990b7616e804c885310a402644418882013221cc439009900e6303803885cf0b9c026455d8aba01323b6ce4100991d965ef804c8ec72cbc026461b8c3601323aeccbb00991d3e70e804c87670ecc026474d9bfa0132034c06900991d2660b804c8e8b181c6d6473d8c0e385a393ce7900991c96750804c8e37181c76c470998d60132383c80900991bf6687804c8ddf3b7402646e98dde0132373cc2900991b86749804c8dbf3a1c02646db98260132350c6a100991b665ce804c8daf3aac02646cf98ce0132352cb1500991a8e555804c8d3f2de4026468d8c0e1a32311c62300991a5e5b9804c8d17325c026468799520132341cdab00991a065b1804c8cf737ec02646779bea013233ac8070099199657f804c8cbf35d4026465d9ade0132236c46d009919165e5804c8c7f355c026463d9aaa013231dc9cf009918e64f0804c8c672ad40264625985e0132310cc15009907ce0f9804c8c3f2e14026461d910e013213dc27b009909de13b804c85030a04026448389060132308c683009917ee343804c8bcf19ec02645e58bce013213ec27d0099177e370804c8b1b1b9c026456f8db601322a5c607111d150e31c804c89e7191402644c38dd20132242c63d00990a1e30382868513181c14444118c4a0132161c61f00990abe30e804c8507188402642578d020132103c607040d04a62f2804c81ff177c026409f8c0e121204eca310099025e319804c80af18ec026405180a6237c02b80510ca2128a029c257001a005400b8b951086025c094838d013e027446a859910f6014c4358739107219f456b88d10a9e13dc02a88b507c60f4421782d119c61cca02ac3530c6d014e1ed8017002a003446a859910f62e5442181290d9622d408a805300aa350446882c301fe155463f405591aa0f7402a4257802e003400a801f0b22184202ac627002e003402a88d916d22c5c2ff834904a10156313805500a2005c00685ed0c5e095c14188ac83f70d24325869c81a3087c3168d5e812f03442cf81290d9607ec15788b50dee223454d80d1013e027404b8017001a005442187290985014e06c809f013a025c028805301ea039c56d88a50ae22bea1fdc19f087d0abe04b809f013a0abc2a542c380a2014c2b28afa855f0abc1ed88c0855f008c45281290d9607ec37b888d149601540288017001a014c00a83e307a222c44d183ed11f210fc6528321038222b4155838902cd0a3661e80b105350a0e1a482ae83f7153402b8051002e00340298015051a21ec2a7855511a2235445285430b6a238c0fd8631118104a645c809f02520edc14186e5013a0b0c2188e9485872e540068015002e210c16183db11690b0e0948017001a005416183fb111a2a6c20888ad17160f74419441180aa01443d843fb91720a0c36f88df08220fec36186f8895f192c12b43fb91720a0c36f88df0dd2013402a80510c4e18b457388ac858722e414186df11be04a4029805507561ba402686eb0d86014400b800d002a03fc4c58d87146a220c37c86270c5a22b422382b2850704a416183fb116a0d5414184af0ade) (ReplayFast.packedGroup 6 0x1a0464985a307d20f2c31d41bb943e25041398433059e26b40dd8a21068b177c25442cf8d46324a0ddca1f0e2206ec42e427391a6276c4fa82730e72380c6f84273859e28842c98c930cfa09cc3728e530f5a0d14278869884e7324c16783d5135a265413984210fc23d1c51a8a1b0f320f9e2f0852e859f18b4219837712be0ca410f82411442168c64983e90cfa0b3c4ca8c3f04ca1ef2167c6e51ca9090610f832908660204388873901f223fc74b885c82b3009c50f80cf02b22174120843306ee06241f483e7192610cc04080f90cfa19542ba80770d2a07cc3cd86b50d6e22a43348db7059e1e521f3c24112be10cc04088ff01ce0f9c51082d3143618a41e98a3511061be41f8c9710caa1b8c649867d03e50f9e47f80e70482257c39c829105cb286c169ce6319250a46040862916ea0f4a120c3d50b4624841a089ad0376324c33e86550d2906ee2198081144203e439c85c911fd056601380cf0866287c0dd84330102234c4ed89f50b4624840a88a2101f2056447f41bb8102324c343833101f205462ef853282770fc40e2843e819f009c50f813b02a225041f38a070102270c0fe8a21052214cc01188ff06ee06ec2a68c210ad619541be81f30fa619cc53580cf143618a42e9860f08fa055462282e50b4d033e510865503e619f450389c3004623fc03b80cf162635ac30285e308ba13442f785871d89033e51081f30d0a19f450389c3004623fc1238241046e007c27082d30bde04cc1f4872f019e05b20ddc081138607f45108533004623fc3ee86f90c4e18a403b81f3143619f425d8a110ad215ac1be87db14ee14740dd845f048e08dc252801f09ce17bc2c3801a8ad70d4c1aa8995135a109446244bb89ee1b74606882706a20d4c54d8995070634fc1088a608523281c37186e5142230844ca84f705210f9e0a88941140e04ec01380f512420f9c25d453384ae13cc0f944bb92be281c07a89210102270c0fe8a21143e12ec50d84e18b4a165476285e107ae192c6cc82e50d2a08dc334833905a112ee50380f512420f5c4d68081138607f451085a50b2a3b1411684630fb228d4528888305ca054c37c8c210a262d2434341538c4e18a42ef81f282a304ec5038027143e054407a89211dea281c07a8921051602044e181fd14420d540a98a1b13ba089c2ea8b810fb230842898a510dc62d24254c4850823095c0f94153810207f451083770c920f9c14585950b4a3b142f085fd0bfe0114128820305ca19a20a8ca07010204ec4e181fd1442008c47f8027143e05441088227043e286c4af83d507ce26b471b8c010fa61f6c5318a770dba284437186490bfe181407f845f09a21474762854d005204e413941518276009c50f8d5d140e02044e181fd1442054437c8c2102a6300431a853282a702044e181fd1442054437c854f0a9a008c46989f50fa61f645318a6b0822286c25487ad132a187c340865d02a512a6528875f11fe020405484f100e612a424285d30eb62d245c7845f093a11f430786731ac6196c34c8679064221a425d82f889532ef432e84a2882302044e181fd14421b8c0a886f90a9e153437a802311fe19246b681f30cfa10444ca81390f5a00a427880731d8a1344252441186a6317c132843518a507ce39987310d2a3b1c0df8427061e1e242174151851618b437389dc8277281c0138a1f010207cc0778555027625040a889950952286c2088b4b0c821f6c3b7864914ee18b46f286970c8a03fc22f861b150619720a8c13b004e287c0f98941140e15540778081082219044a08a070ede189c31689dd098611b434b864501fe0f7c2d380450f3a1624360413b804e287c0f98a070aaa03bc040834902a226541ef8921079e26b46c387db146a1e3453b88830ede189c1b88629143602ac71e8de50096007c3c7836f189a04ea1b8c27d09861c9c04e83b100b233820a8c08101de15542b5876f0c4e0dc451083530692234c4ed89f50d2a19cc1e783dd135a3d344af870b08021f4c3ed84e112aa1fac5538a77023a046411d83c30e56342415e8d13107e20f43a3815107b115ae4468a9b149d0dc61a980ef0102293c1a4837114221b8c715804b0ad50dc609085550fa628d4531825911062fc41cd8c310ede182c2ef41f3804e287c47f81f312820d241b889950b1e1fe4547844d1c22029c0b08655163d163e1a4804b0f1d121e27580710f1d0dfe3c7844c86e30d241ef892106e2288450387290fa6298c1e789ad17da096c03b858e86e3281c1a483df124203d404084e3132a0d4c1b886e31c5607643d7856b07d601c44aa8729022e1f4c51a816f14c6220c2a683971e221be21b8ca071422308427b80f5079e055c4d641f391fe281c0138a1f01020a2c0f9837f1842121c4ee83710df1121e50886e70c9a18b459e437f8dc638ac0ec856b069a32744ca83530dc638ac2b5834d082211341f5837b0fa6298c62f867483e70f7c040828b11fe121c4ee85f10df23084503854f0a9a104450d8a2111a627d449080f506fe1f4c3ec8a51079e26b40f9899502722f7432e8b490ba6143c28c41f38fa6298c5f680030c3e096c08b848503e5187e3ec8a510ebe1f4c5318b4908ca0b2a2f8c8ff090e1044503888d11062a6c567837118420dfc07a85f112410dfe5a5837f132a0d545be89ac8be3104450d85130b4a))) (q (q (ReplayFast.packedGroup 6 0xf3437c854d18ba19543e384a50b7a2dfc34887308223000c4bd802119f60f4401386bd0d720d941b38995003e1b2c03580f9079a03c414482ab05621e6c3478df281cf000c1f2897a818f1a1c649404b8d961bb4388873907f210fc4008885148a1bd4314848c8043009c4e188ff0516000c4bd802106ce08d41e883e5135a24840638a210e722f14400888501ce04444ca804b143604662f18da0822309d43758e570f81039e37683311489031e001897b00420f4401389c311fe008c503806f018e1b9455b40c7938623fc0118a0705a6286c4d68995008e18a42f280f080df000c4bd83670a021b8c36085e91925011e36588ff0dda28441988bd70581008601389c311fe008c503828b000625ec4ed89f507a20f8c1f289ad12be248466e8101008e265421086cb06b6039c1c586bd06d2368400f8a1b0042012c51080c701e218a437c8881111a298c525806f065a10ea078c4f30d0219dc312842e81cf000c4bd8027138623fc0118a0707ca337449083e312be0f444d6828b042209140c08a1b009628840638151019f0d6c36586290df22204446888314c61fac5258acf073210ec3ad811705be17e40b983c0818f009c4e188ff00460fc4503404b8d961ce43858bc50ffa200429f88850c52396a023c00312f6009c4e188ff0046281c08083e512420f444d6836507220e2c00f804b05ba011a025c00312f60d9401389c311fe008c50383e512420f444d68389048a06043da80470dca1b0410384c10cfa07cc1498e52808f23fc0118a071442103439c85bb1489009e00183db12f5000e0678593004e033c0ac81bb12be011c0258995000625041a980c7151102162a186968007270c4ca8353143e23fc2868081069202142d1892101ce293c3e98a3514c61fac53588830df2154c32a8c9307520f3c7318695135a286c339867d0ba6183c510851908fe1004385800310160f1408c817b09fd02161a486270d2a324c25485e68097287c47f895f13860204042894100960cc41ef892101ce04443ed8a350f1a220c37c8627069203c2088c8ff0222270a025c8ff0096223454d885d1b0e0c7a088c3df079e24846c389ac8097140447f808106920f7c1e78921135a039c6c387d30fb629ac3c681110a9a324c35286551cc612a4025869514361eb433985d319ae11f430741118df2189c078c3710c520b92042ca1f1386020404283510d7e0dac1b6836f135a007c5c58a3511060444078897082230a2c22540f18b4624842398b8b146a220c3ec8a510fa629ac3f58021043e0a2c28680810ab6324c2948041183e286c4ee86f516c214ac4698a2119ae1c2c23e865d0ba62d243ad86130c1e19b412f871908ce05dc1e24085943e270c042821f051623fc04082bd0fa61f6c3ec8a3502fa1d7c441844b12e2105c3758c81075a1e0c12d844d079e0a5c14d83df038226b41958323029e248446989db13ea324c52b8ccb00990216145808106ee234c4ed89f507d6106c207878f083228844d680a90b820d545c587d3146a1fac441834d09e2112c2a689710a021bac1ae85410d3a122429485a31242044401082ce808f06ec4af81591386033c0138a1f01020ddc46989db13ea051c1398941043e069415e87d30fb61f6451a87eb02fa1d7c5288883059a112c02383eb0836103c3c78a21135a02a43858355078a0f0c11d83df05722484167817501e21dd43d381d314ad011e2a68941082e114c50d8253008e140c07e81310a520ebc22f8b490985011e023845f08d611cc5a485e70c7e007a023c5a302b6096c23b82970536007c19080590216113402385a103ce02120adc3ad02b6376223bc25b04fe0a5c0ec83210899056e1d5813502b61e0c22644538c92114c238837902161df220bc4171281112e4a086f9082f18b43a489dc859b1afc1b6836f1b6e007a15ecb8b063d06960dd895f004e033c0ac8273128226541a98a89004e033c0ac81bb04e62504063c027143e02043e98a63019e05644e182cd079e26b45cd81bb12be1f64569875f0fd60d4c10f88d313b627d420b8bed00061004385825d020a0f1415b82bd018e06942248ec5098a1694490817b147e1d0455d885f198a0004195866f0c5e0a7a224c1290bce19a220bca210bbe1a7c12b8c931ca604a431d8619041a0b42166c3530376257c10f8027143e05644e1808111a627d43168265059a0a5c195832315121f4c51a8a6311062e0c1cd8df1034e1d4c450873b17da0c7e1e789ac859b32e43dc427392be270c50f827308be0b347628477099a286c11683490d3a0f3c27989ad1692294c3cc42cd84e60b3420b8994859b270c293852500ee0c7c30b816d03b2112c0988279059a0c24155431f80ee185c0ec8449089609e433f831e882f257c20b89c2897717846cc427392be270c6498273132a105e20b83eb06a601dc7318a1b150e1f4c53188930692195463644a98c52398c50d43a989e60ea220bcc930692195434a8c05151e19fc05343a98692179c34a42738aea09ca167c23b09c909ce1398c930a5203f4085801f0bd20db436082cf082e1e3c1d481d900e205ba167cb2d026a056c3cf844c84e71afc35b851f0a4609cc0b880710f1e1e1a139c6b70d7e07640f384170f0d09060ec816e837705641ee89c282b3033c0138159128210cc50f837704e606ec4af82411442) (ReplayFast.packedGroup 6 0x28040c081a58b0627b20cec4ed000e1e0409e418f8e720fe41f041738006051c3258377031e165c0b9418f8c9627b401181819b4e26ea0b9c4710bae15b4550809f0a02166c29c415181020ddc316815914d6220437c854d006a23dc3b78553000627b44f8864908e2166c2808aa10a7500d631680810df215340ad89bb051605cc4f68151013e00d20a8c501151619240a8837882e715342a7800313e207ac2768649162e173c2db878282b718b404081731be2056c4408a6b02b105ce2198739000628042cf8599123227b40118d4111ee27c471781c682b717440ad88f70046016c4f6415b8d5e37c44468a9b1512255c04084db11021a9c26c8aa70e42280400184ed0af6192434e83350f0a1e042dc85ce82b3135c26d860e80f30d545c040358c9211c402d84a100f239ec01a815188e215d43be414f83b209e45d18b20813b121c04e412f86a6020437a8af70a8e22044468a63149604bc1cc412d82622e4a088c6551c41040616b82f281bb0dbc06e40d59a720a7403087588187193c5c8408b83ce3c62037c0770e49012e13e8349183a1e3c275402788e201dc045860d046e091c04f87950a0203f4294401f812e03fc21c40038006287c00f876111fd007e01389c30046281c0018a1f004e270c002865714e223fc0968a208007000c4bd801f1611011e24184e8803f000c4bd8ef9003e288436281fd140e011c50d8c930043178402d401f800625ec1e8806f008e286c00f86e5000625ec1b28c930886148448b401f803e23fc4d6806f008e286c0108941132a1b9c025887e803f011c50d806f000625ec08083e51242030c06a801e8203000c4bd824f08f2307c64940c380de000c4bd8047143600841b48503018603fc2ef86c08187030c0a389ad12820ca446989db0c5a03c44ca842106b6099443f884b170607343f2875f1a6e348439f876700c503c637285048193036459e406f80de281c0238a1b01e2040406486e68203000c77b40c98042250431689950d96008c47f804714360ca4001897b135a10841ad887f10962e0c0e0805914c6220437c854d0c9205c420980c881e301bc4ca8a07004623fc01089410652000c4bd8cfb07a208444d6842106b603c43168ca281e3011c3738a1a80df281c01188ff008e286c010800312f61b9403785050dcd01be001897b008e286c503802311fe039c03786e506ca007c2f189cd0d81039e1b2826680df011c50d802311fe000c4bd86e506ca008463d813908560ec4037828701ab08f42f18b12819f2c0c37c406f8272000c4bd836501fe1d3c3608507073a3c4c00f404780422504001897b008e265406780e7124201bc47f80d50222042407d801f01e21b1c364874f02722842078c8ff06ca088c317832901e20a5c61e87bb1842200463d83eb085610b421d81650382162a078ca0711fe1b94111862f0652234c4fa825b1b0604e45088c2101e2040437c411181aa281c0238995000625ec03788ff019e039c49086e506ca00844a082230c5e0ca446989f501f2284461086c901e21be461e81018b5222344418a4b0f7e2b3c14f86e50c5e1cd4398825707d61e242e98263087602a45c7838681f315a457e40f18d92153c37c8c3d1102096c12c8f011b0503560238995000625ec03788ff019e1b941b2810d01e203542c98e5281e3157c57e406f808e265406780e70dca000c4bd836500422504194802319ba281c037843b07d61ccc06ac67d192501be010894104461ffc567800312f6324c2c9867d1ca6156c280868700de1b045a481011bbd033e01089410c5e10cc51087390d8a035437a81fd11fe22345038a4b0b46337478140bd84ae1cc2023c00312f6372405e88ff0046281c023804b8b463372023c0bd11fe008c5038021128218bc023852b06520d6c11183ed033a0e34025865d1442121431140bd80422504194835b04460fb40ce83b70d960e343178433000625ec46989db13ea03e43408677148610bc17a83e5124203c41cc811702221be42a680bd00b20a7c3db87b90f761fac3e18acf1002033a088c2230652220444688830fd6292c3e48acf019d03c611183290fc2298c3e187ed159e1ff4067c2e91ad210ec0e281cd15761c3c0bd83c4817b0f940f8816e8043009c01080bd132a1b2c07c89c3000625ec1e8842101e2091450d8181071208441f1895f135a039c4908111019e153403b816d02e206bc09981f1013e3cd2088c4f30d02095c33b842f0f360c6400382b309220b0a067c35b0d9618a437c888114c60e6408b80cf038201dc0b340cf86b61b2c31486f91102298c1cb826904d6220c5678b490ba617d44468a4b0fd6030c21d80cf065a0b7c50383c108ca05d44ec40bd800625ec0788021070a06041c4802702621db436380f90dca34fc6c1807105420a940b380bd0d3903c6001897b0042051c01389c319f604441c58e6b021a007c0f28a2101e21b9469f8b3b0ac601c40af818e81e30084001897b02220e2c08680271386051c0f28a2119f639ac00f83d1135a265421086cb06b6046450d865500ee15dc158867704b6082c314839701e2298c371888118421be2078c00312f6008467d81111cd6007c01389c307a226b41f189950716043408c8a1b028e07945108a0701e218a46df835b0d96108407383cd029e2204531839704b6083c71b82d4829f)) (q (ReplayFast.packedGroup 6 0x1b242438983143207a41b281391651121e04086c91306286416e8486891304e40f5816f0eee01cc3c78c7a890f2f1c1b28b8902722bf470d80fb118d01a6160848505ae120c79c806888e311c45508cf685cb1bb431682e50df111e6235847782a2283a235c023139611ac1ee896688d7008c4e5846b07b6260a239c1411cc111ae2aa80ef08d603bc10f80810aaa190a235c6270c5a18bc51380ff08a5067632b819c88d30d9426186c0817b177c05e44538bfa17fc22f8211166a1472097c12f0b0625da097c2450b0624f2013c027025d035601380d4859f009c16742cb804e0b2a225c027097110de01384368343009c0d04009804e0022221c027147d02ee01380ba8347009c0d14049804e0122210c0271a99105e01387cc8827009c78b4411804e3c7a206c027194d0fc60138efa87c3009c3bc43d9804e2aea1e6c02708d10ea601384b0873b009c1ec4391804e20621c3c0270ea50e16013877486f3009c3b84371804e20521b4c0270eb100fe013803e86cf326447280ef12390d7674f8a0c867b153c4bc433384020a1a0e8c37b07060d540e84331801e0064128432784ce006a191c6c517ae39720e8c9a901ea24420e2c91d196e2392029ccbd0036007400980528377007476141a9858612720d2c8e9004625420c7c6e304e60b742a0413d83ba029a049c2c303da000a048c2890e6d01a624182d7093500d61228cfa804f009c4dd803502a201a40d28a01010b1b8c1398d6080d3099c191403593e2021401a8027137500d603489fd000a195c38081fd006901a603486d309b2135c0a889ed004613dc2a788f70a6a096444082c10df20b5400181db012102160428a01004e26ec0a881a4804f01a40138326810b1c4404289fd0cae083c3804085851201a44f88091010a04f44408092827b1b4c26c84d7027902162a78084812701a436986f8812301a4313862d12721e6c046c2c10d3901a625684ab094e024c048808d037626ec19881c5066625cc03480850a1a008c0e888f7035216342418047031e00c42ae875c831f0ccc4b981bb1376021401188f7095a02340498091094e12ac19881c503a206a42b4858d09060554500833d1a86025c2368639031d0cf60dd89bb06620714199897300d224e4042802311ee12b404680930122129c25581d10352280419e898d0c5e122a19ec5690906370c3744333867a1214199433d837626ec19881c50b1a27c40e8808486670ccc04281bb13760cc40e284ad0956129c0498091011a1434011803103a223dc07f8b130cf606a411e804706110cd625184a1099a004a199ca01037610420e8c4d909ae0742198c1bb137627f4002856f00ae28045e08acd006b23dc2b98034837706ec193c3db12e50c8e0a0818e828709cc39840098012050a180c70b060102ee19380ba82e719540b940478ad2011a0f3c1e70fe10c7e36884b285fb1b442ee42f381360bf2174c1511c610b96366871a8007173c00141e983d2000a0f6c1ed0005075e0eb800283b7076c00141dd83ba000a0f5c1eb00050b7e2ac800285bb159400142d78ac2000a16ac57b00050b4e2e58002859b173400142c389de000a160c4ed00050af62e38002852716dc00142898b72000a141c5b3000509ce2da800284cf167400142618b36000a0f1c1e30005093e2cf8002841f1714001420b8ae2000a0fec57d000507962b68002837712140dd41c583ca000a0ddc027000613b409485910b3a063a094c5e70d2502160a889ec80d3009c094846d00d207140dd89fd010a27b40a0818f0c3a280432282110faa23dc0fe800282831644001408588e20212034c9bb000601a45008599034901a60948027037627f40e284f30b3a16644f6802311ee16442cf8919180e153c4f8848300d231a431c8140838b009c0dd89fd000607144dd81e58e721bf450041c58416000a0c7c01d0036004c3fd41298006009c27981bb13fa136426b808103ca071410789bb0e7229144408259154e063c681898d0d521c2c261827d0a6a26944f8836b090615840f8865f0b621b8409487fb0db21f3a107c027041713cc6d3420786921a720fec02709e615ec03b8206838b079401384f3037627f42a681c500ee07f4103c6df03d626343188171079e045c06c84931349071647b8555038907f64dd81e5028e16b20f8c58d09060a0a0f2ca01004e1bf20ddc0270ade06ec37f41c78af2000a0ddc02700ad060653c8ced0da9009e0c0854d004e27f438280270ca227f20c0c02713fa05444f6818112720cf40014181810213640c08261105a205c4158a4713e213dc01389fd0376330c47b41bb89b6135c568857f0c4e2b2c30a8265131906762bf87008303009c6da89fc82b70fac0accb97000505462cc8002827b096453585350d5a056201ac02313d9009e09e85d313f2020401389390c5a056c4dd83cf134a0544001803511ee1dbc0e24151911a2a6c5c5819c804f04f42e9802713f104f6040815113f218a40ac8a6b11021bd4040815113f218a40ac8a6b110206044dd87390df2000c500813d037607162cc89ec8377008c2a788f713e20ccc3c0413d9402166409e89ed0a9e27c20c0c181033b0f744ab418182a227e4314808102b2216c54d8463079e26920a8c151004e24e20b9c3491831009e001817311ee192c2bd802700ee13b4251809f033a) (q (ReplayFast.packedGroup 6 0x1d7c528875b16922e3c22f84c700ca19c41948297053e098c12f8059093a11f4307867910d2219c3b58747073a018c0bc81cd032101964f488e110c2217c67788051ba5016e1bc832f00b6267413381511c4e05045078d4101ea398431a8a190bc21f6c3758649162629dc550804508be0bdc032851a86f308441138a2704ce05042758e60868b0cbc04086f902a2389c50780f50fb906860628a27034228d41138151141e18d471341a1818a289c113832f01021ee444181a10df10cbe316862f018a289a02dc32f146a016a197cb0d12520a76394847680b70e3414e80c5144e089c02d429d8f721f8413283a118be26d421a8297043e0f544b3405b933a1c0c3e987d914c61d7c02d829d04ca18b462f8435052d0a764ce87030fb21d7c0628a270c5e31540d0c4770a9a153c50c82c1090a120c251805914fa0a7a062c09705ce050410c8e6080b72674040828b018a2bdc381862d0c5e28d4513888301fe1bdc3ae805b1432153c50740c5933a0d4c04089e911c208441138a2703423a2432282650c5a37c42a38881018a1f7a0d0c227144e08444ce88e10c8a09943168df114de22341fb83f514961efc1b48d49065e159c22281a105390bde1b6836f1071048e00389771322060432d862b000e25dc113899104ca0d4c50787451196060453c8f470ce61f4c3ec83eb060e048c531875f0cf228141cd8b4d1d7e21bc09380b1070d02ce0598344856b1b6c098876284330b0409440b38166001c21981d7849e0fa209dc73305861e22059c0b306820232059c0b30e72283c003843305d2062409d84e10bc219f41f4866905da2c4a09dc9a901661ce449e862d141e001c4bb83551412089c2ea85d317022e9c3e98a6307422644372813b12b60b0427081b58cfa358414484da8277001c4bb89a90baa1f643af845f0a9a0ca417c80590a6a027c097c2c1093902ce003897713520d54059812f1be2223454d8a891a5504be05989a9127a2474097808c804f0fb4013412f8682256c3cd8321000e25dc1aa80811196274c097854d08961c7437b89fb11f6036444681c100ee292c47c8991026a059a097c34112b61e6c19c8321000e25dc46589d3027623ec097844a82771f4403b8e1913220fb447c87fd0ffe298c51a88970f463002097c8fb0aa60b040eb8525140902ce0038977135210cc0c480b30ffe200451a88850f3230046f88211193224f4088834107d102ce0038977135202040598a35110637c437b893d0a9a04bc21e844505820fcc0e0808d0006283c144879a825f24f4190808c81bf0b641f440b3800e25dc09d83551196274c3cc8c010056037c10c843d087e02cc0c5812f141e124c38583c50fda226471f83f1036a105a097c00712ee0c84097862d0a4104be60080df19321e6401583550102232c4e986f5004e22044c887eb025e0bdc1e04219800e25dc60080df19321e64015821102760d541f983ed07de283c4c8812f039a159c222893d06420442097c2111196274c21083791412354c3a1893d0432192c4ad83410569001e13383e3000e04bc50781cb13221b940a088910bc219f433484dd062a1cca0e5c38d07b626fc0978a0f094e001c1f1895b039623ec2468a0d07a226a4262893d065218b413283a10fca1d7c0a08267052e0f9c44844eb8bc22c4a262c2450c96046467d8605007221ea246c6471559072e1ed89bf094e001c1f1895b07ca0f4448e89a9039621fc49e82450c962e1c6cf848c802b0b5c00a412f87b604ba18dc5ff0d2a0c6c611412f800e0ddc4df8649098a04bc5c38052898b26fc1e889a907e61c2c0038649000a1ce425386cd07c6256c68f87fd154e1c8c33984c4894f001c1ed86e7094e283a048c783088e0242003c4ef000e0d1621984a7068a283a003c3e312b6148c1ed89bf0652001c47d84ad141a282411186290ba61b1c16084eb141e14d4502809f0aa6107437c89910a021b9410785288a6b09cc37185299ac213860a084e083bb0774292c2930005005616082730126005409e80028a4724f40468523127a001c47d84ad141a282431486c706421e6c1a489bf0a4a0b0414483d1135214a437c888d149610ec1c783eb1a762642294c54d0aa6000c502878b02b114960e582e88a4724f45078521069213ac4df4521811a24f2275c00711f612b45068a090c521b1c39c86f5111a292c275450386ca3baa003c14707c6256c16083db137e00c450785030382076c0f480a70d0a001c49e83d1135221fc4c886e50a3f1e2439940078caa001a281c14707b626fc0188a0f05820b540018273013e0a242c38267112219f434c850702ca140a283c30f0616338c34445038b7e05c2280c88d11061efc5678d91053d13fe32a820689df0f6c4df44ed84b62e22275c3e507a224745e289a889cf05dc0bd844289cb1a14053442d885a0a2439a44e184ce224226dc7850d3113660ee81ed014d124e00284930e72160446589d312ee104478e44d78582128a262c2c10d2512e616180028967071c31944b183d61132166c2c3059a0dfa256c651038e1c12255c93d09530d24046c65501190ad63728563056a01ac038887b0f120dbc3c344a78582121409480538282099c02944938dda0a2c313862d1d5203fc5e682c1025212360a08890891703fc2f38b87154219a4351833104060c22243c6c30102) (ReplayFast.packedGroup 6 0x57c0ae897904ea0b1448f80b912ba1c9400889c11432001439c80410522189c1368a1280cb00444e08b9314e628642c0806502162cb421180a700e20bcc582406594e6082c0b6816b00e2076a020ca190e72020437a806513560274035813101fa26e40b680b5008101ae50c873901021bd403289ab111a2a6c525809d011604d40558859021601ac0b881c105e60e4c053832104f2397c15583091bb102ae39c80810dea01944d5888d1536292c4408aa713ae233c162895d029e0e4c21f8321065a0c941fe84211426192c055414f83ea1ce40e08c7301b20df41c186ab06b208ac71f81a280cb223454d8a4b11021fac39c895900ca062c600408b829e2cb41f5843f038205bc0b5807101b2300404589aa829f21640858c62813b160c502403b80d601c401d8858811729cc033c423014d01061b78a730082029c06b84230d6e0eba032c70b07e6348a020c18514e6029a01ec065006100ee1b68d3e802300440a7803b055205841f34011802204e416e808a8023004403381e10f3e138c738809c8023004401e813100ce065c1d5401182c6019c0f0879f0076004411984b1059a1e3c61a84d307be021a01ec16300ce07843cf803b00820fd4161803c808301041bb806703c21e7c159803b07ba12ba020c04107b62192033c03b054205cc1d284b0807b00f4033417382e609e40ec819702dd05ce01d82a10961010632a8b1f00760104178813502e5078620c880282e71e7c05382b3074a1fe204ec1eb096212e43c7408b96420902006cdcf001a00ec04581731dbd022e00681e104b90036145803b05461f2c4c08ee5144a02742e9800d142e01dc1088927011626cc0fb8a0d189213dc07a82f117321f4c28c8a2d0836079a0fbc03b0a1a09ec0b981f684f707ac13d408b854600ec153830910ea0cdc02085750116376472f433780760a8c207828b0f9601dc62481e705e32c840ec8166854f00ec0b9c20102e50a8e0988b2103b2104a0f3c1350f3e12c20cbc78f068e00ec59081d9029e059c02082cd186a0bc40cb837e829f00ec15180710f1e0eaa085c0fd0216216201dc03b029e0cdc153816702de309c223878f032e0b340f3403b854e053c19b816702de309c223878f059a30d401d83dd06ff134c04342a787de053c03882a706fd104e03b82d502dd0cde1f78279066d0fbe1f7879f088e200a19bc135074a1fe4053414f866e053a1fac78f0961022e0ec808b07f605aa0fbc1f714190ece45d8910813b0ecc04e43ef8556053c1f3c07106fd0e760f481db83b6029a147c077051e183404f82b4870f14342c1437984e61eb4182c1e909710bf65318c5e84ef0204229862718fd07c62f2827703e1068e3a383f081ef03dc486837912261ce43eb8881111a298c5538a4b07f2051c45383d112222fb417e831f060a068a1bcc0f707b624321a2c2d502d5097616a8c7281ef03dc48487d7111a2a6c4408a6306a6051c12e8433079e0d241a28bed07ba096c1bd890b0422118c156864b124509763eb888d1496220455387eb14c60d4c45386cb12261ce41fc8d93024e0de41ea8911060209721bcc8a70826242a12ec1a305f903de3eb888114c60de4449825d18be225427b854f0fae220c523888104b2229c48a86cb04ce050436e8515123603dc22f86590cf6248c230843686f30fe42008913079e244219bc33703b1030e12380c2868b267c1ef891086070f6c49942f787a20f6c4cf427b80ee15d40b84263824204741b4803f101a181a114c0f308ca3d845c741af845233220bcc08117fd043e5e386f4815b09145c3402f88ee00bc483802300730f6c4e5402f821e15340a88a0f015a28b42a78a19005e01dc32a821b058236fc2518011008a04242418d730071043e0878a4711060b540bc80ad145a06bc37c410f80ee043c22f82d5043719540f1c2c1094906f62c5813905e62ca2087c10f05aa06be03b8627005e289c0568a2d0c5206e40bc81bd04ee09340d7817105e6029a0dec0ad145a00bc51386290c4e01dc18182b31c721e6c07d81ae837309ec298410f821e00bc5138151141e06f40dc85f2837b05e40568a391459043e0bc80ad145a0f944948a39005e289c0a88a0f13d2238428a851d09f213ec28880f30232043c4b341198cda19ac08c41b98d5a14520bcc0ad145a1b1c3648bc704fa28641b28b888233086c22140ad8cae2972032c20b015900d61f6839714c61ff4440838f0df2070474e402f8c961d9401a8119005e039c41c402f848a04643028039107100b6017802d0705016e02d894900ca05e4513864b04ce05447138141141e03d473081a18bc2114a0bcc06500b625240a88a0f0046241c16a8a0f0bda0b0432a807716da12944b3845f045a05e400182670d3a11ec3cd8043037a05a20bcc08103b60bcc0f1879b014e24a434d80f50c2218a43ab406580b625240bc8a2700ca08b458c41798de2153402d89490c96099c0a88e270282283c6a08e61004628643bd8b87120e08dc16080770d3a20e43cd813303b605ba032c6f10a9a016c4a4808102a2283c011854f120e2864160865500ee1294251845f08fa120c5a485d3109206e45d38a6b133a26d4309836b09d9016e23b81a100b6289c1a283790a9a0cbc2a782c10ba611e404089e911c2099c713814101ea18d473087d30fb61f6432c8a6b02fa))))) (q (q (q (ReplayFast.packedGroup 6 0x37ac1c8413d823e256c49581a5002e14ac4a8858312ce1b944b0812f80ee0ad404f82d50f6101be086862900de020a08fc0e506ee09841f440e581ca0402010c5930b420084650410989e607c2072c94b12a214340d2858312ce140c0728109007b0b5401e4109834a2544286858312ce140c072842b02ca1b941b28b8901ba0b541ce817102820424285826710662b0c65040e586ca2544286858312ce1b940d283ad01ca09241b283af026239ac08f411b821a2544040873900b6093c372890b0cfa03d43ee82c703e504462a685550a9e23a4244895c821b25940e383bf12c9042e0a38107834a04060a8895a81e303c40a08267194103ee2f68c41059503c626085df0e1217ec31d8731062a083400c862104121bbc29e81510a15035e1608002809709e4025400d928e03c406b800d04f2163c02540f985be2aa2025c0fb027a1132006c0d701e2012c006894701f226040a88a0d06ba04040838c1d0f1d041e1ee83ad0dd6285c27b89050aa21b94516898111ba27944b2844d0382330c1ef83cf103a209c49389b30a322a6c3d085db0bb22e640ca8191045601fc2734101928e03c426586551c8d03ee0f6844c81f30f6c06b40f1928e0d2406bc00d120a046c4e4404b928e0034482811b00962722006c94701ae09f4279800c81af035c4a340b58caa1e6c3e380a7016a12d206bc0170a56033e04f80b8801b00344e48005145a29ec69f878909960eac72381350f3502e632a806a816b13c467c40ab8bca1bbc247407587c60d941c5838d048a039c11e807501e203fc234850908820c9a045c477129202d4516808b06ca10cc05c8a2701ce121c0558cfb1072178c07c80cf1432039470380d681f3178c1b284c305021b5c64883cb1d15033e27b854f0716036431680cf08be180a055c0e70422092c11e8967049a20e419480c91432153c16a813103aa02ac02c84c30c5a2bd417240c986ca03e205cc08b129202d405c82d5145a18bc1b2848701f628642a786f91102220c12c80c908be03f4080810b075609fc083410b945a153c2438117186211f41b2838b02ba04ba080c48701f60d9401e810102160ec40ae838a82171ad47038107849a0e2a081c47d013e30c42618dd482030b041b940fd814e05940f481a902de11f47a8403d874a0c640538165007903ee1b286eb01ca2e240de831902c9035e1e884308193291c1b28ae901b20e2a05cc2d5129202d41088a2d0c5e17b428684870172045c09881391432153c37c8881111a220c12c87bf159e30c411c847d00b2393424280c39692117c09740b9929202d4516862f0bda0d9405c8afd015605b450c84c300b2153c172888d0f7e08e41f185ea817318bc1b280d9049a08045c48b3d143102d60fe8aca81570d9437d408b8a06022c002819d1459022e09a80a106ca02d404580b901560e2a045c0b5015606c405a808b026a0d940a3838b02ce05ac03685750b0600c411e887a816b140c09a80a106ca02d4507810d071602e40d8834481730eac1d78333098502d62818949026a02841b280b501ca0eac1d78a1904b61b0c261854f09ee18b41728333111a0e2c3df80d9019e117c1f1896706520a5c1118c95144d02d628181b1129204d41b280b51712360c50c84c30c5a0b54064816a816b140c0d880b5011604d405c874f10720b5470d40b9874e06fc0d88949026a0b542a2816b143203642a784f7017102d60458503026a02641b284f50d6e395c59483af037e02d44a482d51c3605ac0b7845b01b204341408a0f0172153c50c8c750922000a05ccbcf05c902d609a83650d6e026459482d502d602ae0868583000d022e09a836501f6022c1a2409d8032028435b828501ae06dc1d5408b813206b4428408384fa130c00b852b1a7e1e2435e83ab07720fea037c0990e4901ae03b82d509ad01960bd817507b101061e086ab078d00ee4bb85831305005e00b86eb02720b7401d823f00822ca4209404180e200f60f4816e8077005c16e803b0dd604e470d89ff03d20e7c594403b802e1bac09c8c7b0d7e0b7411f85451c360a4c0f48e10802f00f437280411426005c22f806500320db413a803b0172395c4d5806b0ba6040c50b862914ce084478a8ba712f101ae032836d04ea00f43728e5700dd019600b803d0dca019406e803b06120ac415586e506961a3c28f406580ca005c22f8041142600f413e85d300d600ec22b804301060d941b583a312f226ac0b6822d15be18a45d34083807a34fc04c801700d60c243e0406b807a0dbc0988b6b0f82005c020803d06de34fc0388083099a2f8a032c017008200f4372895d00ca0dbc09680dd1a7e01c419f8083099a01ac152869c8107003c4d0847a80d712dc041810080cb005c184895d0682044200bc655007a019469f82c9002e027c13e406580ee00f435e8429013e0b542504041807a01dc32782b504da027c02080171a7e1af41b780c310b1010601e86e500ee0ad404f87b10c9e11d43ce84971a7e0d2c34e403d807a093c48f403d8022270450c8147008225e401e801113821144086809c808300444e08a19013a01041478a12808300444e08a19013a082c00889c1143202740028739008201dc06c806513560d546788547038218a470c8724808300444e08a19000a01dc345862900810196032813506d60364086810b020e) (ReplayFast.packedGroup 6 0x18244754185830a23ea0b9c8fb120e05cc31386f9030b320c042816682e7241c0b6c2c11682059e0a08267109d02560a8809480830ffc53187eb11260bfc020415f8d8e2c2a09dc2c1027503fe132862702be18bc07f81638582099c0948141198105862358a0e81ff099407f825b0c4e10e40af828b065e19ec23a846d0c8a0b0410c81410d3a014c00e834307b609420afc2650966099431382c1025205040aec267158d055e011890082a723f40118a04829f099c127891a827b0a24001413b873a000a096c8811cb5047e696853709fa119a08dc4ad130215540a8897682272a7c39541119aa225aa086c67d027606d2085c141197d041e3c483ac81bb037439a4105861e1cca080c54906d103f63168b808133192416a82c10d3a1a4c0a08267062232f41ce8b870cfa04a400182ef01320d3c053806b0526027a04cc649013212642e18113061903e618b82d106260aba078c3dd0041039633b85df04ae1a543c181f280f319dc2ef825709e614cc3cf8694809b18b419140378e160f1411d84e6804300dc4a680e5129605444ad802112a203e4010895102a2256c08680fd0a9e25742a682c103ba1e0c01b894d01ca252c3e98a6300f224ac16082670282328434e8699009a1924339818112c101e6010895102a2256c08680fd0aaa23a40f580f1006e25341e78079082503f601b894d021a03944a5802101fa31544958b27011903f601b894d01ca252c0a8895b0042254408080fd111904064b08037129a0434072894b02a2256c01089510d961be431383df04ce05044858ca101ea0682078c037129a0434072894b06a605444ad80f112ba153c27b81010c6e242a080c02107be2542078c0f112cd03f654d80f987be1ca448540f1804200544a840e580420f6c4a840dd860a109a056c3f707310086010894f1e0a00844a78101006e25341c38ee712ce1ca407a87db14ee02b205ac67d0cd20f2c39940ad821a050413386dd194202144ae40218042043401b894d016a0fb41ad86cb0ffa298c1cb825b1002221455387eb086602b407280dd12cd03961ad831f0602041433081f9057d037601b894d021a007c12b896102a6396a056c10d0e7203c44b34021821a00dc4a680b5100222143fe8a6307da0d6c1db84330d962e0c49580210e72259c05686290df21534086815112b6153c4ae827302b20b04046878b000502b64b0864b049e050413383e9015a3282010c037129a0fb4086835b016a1ff45318b8312561b2c1cb825b100222141db84330dea18a44b0802112b6069456e81d6816b02d4190814104ce0544650895b0b06259c33e82c10d3103060118030816b00dc4a683ed021a02d439c896702a210ec086895b006e25341f6835b076e10cc365814104ce093c65080f112160fa4042867d12ba153c0608d610e6e1ad433482b7062a13744b08153167a1be40c588810fd60102060c10d006e253436582bd0d26189c32a86f917b224aa05ac03711f22532051c62914722d2203cccaf129d00ae37180f8804b0094015829a80e30d7c75d406f8a960d243fc8a8f09ca1a52033c6cb0c5a0304025c6cb0c5a2a7201bc06f01ba012c03886eb040a0a54419803706120b5c108806707b60f3c4a5894f00f2189c0f14071814623a406e810112ba13dc05a80ef00e2055c4a740b5816a019a037c0dd00de019a039c4f705aa026c03980fd150205c2051c06705aa07ac06e804b02021434051807302e205bc0cc83891895028e06e804b0422019c038894f014602d403cc0dd00f20432051c0670f1e1134008892b01ba012c080850d021a18b4332878306ca0dbc09a80a3189205aa06ec10100ce0444086404b80ce012c037c41b081e1e3c4b3894f088e01bc05ac3db129501be08686c50202019c1aa83df12160b0c07a837d146a0b6a025c10100de252c051890b01ea012a051c3df00cd012e037894b010201c44a7835506fa28d4441810d0df2189c025892b0c5e18b4322896080e30f3c033406f87b6019a025c06708662c9c02582ac80cf0404086895100ce039439c805b0dca05041338ca11ac2046c139854f12b9019e0a8895b021623a4033896112a204340728649070e259c37281f30cfa01bc603890b0b4a1654650406f821a15342a7837912b9019e0728067021a020431786f5111a2a6c4418acf044e22bc01680e500ce0434040862f0dea223454d85d5129e089c31a8ee680cf041c037836b125602d44b0806704ea01c40518967025a34fc419834b0391028e05a896112562544147858312b501c649580b50c962582033c92b016a258432580b512c224ac03780710d6a29d40518067026a04c40538833046e070a033ca7300ce0eaa051ca7b125501c606e80a300e238341368247106502d6495806f016a130c13e84f314f6028a05ac92b00ee17b400b852b028e254408680e5010218a404f80b512ce00c439c85750dea22344418a9b159e047c32a813c805b0dec7008c8f06ae0d6401686f2827b0ac4250821108be380208fc0771342005c295809f04ea20cc32a8a6c816b24ac00b852b013e01dc2f6806f06d603941bb8d3f1c92026405a406f925625444a7811f12b6160c4b3813d021a069400b854f01ca0d5427b88550102254c457807700de1be45c08881111a220c108821d1536291c3f980e30ba61d44439870f0e1a)) (q (ReplayFast.packedGroup 6 0x18c2a6876902de1d0c08b8177019501860308d2e807f1b2c132862d0ede2204531888d0f7e29ac12c80290aaa00fc14d828d1ac6017c13184d5073635f4033403f84ca3adc11082130e86202c01f8ea3072a184c090847e807f084c1328eb704421d0c18380670736047401f832b01a9019e18387f71016008c357835b0c2611fc43e871f0356102a027c0811b0e28dc3b7404b8a162b0a015c987002e24ca014c02b00ce0b74025827302b21b8c398831d073a000c26783eb04ca18b4365814d099e09cc37184d51856045c014814a80970094025804f00e206441fc82f680e31ce417b404f809600941e889b4809701c41ad80bb17061f843f287ed102e012c35383c306b601c405d8b830fca1d7c0c882650c5a174c027873902e62712027c6a706b601c405d8b830fca1d7c3f087ed0c5a36240278e2701620f1205dc3ed0f2102c6038802500ce14ac31686cb012a0d6c1dd8b830fc6226c0bd817502ee17642ed84550d4e099415c80b10b5e1cac4e5887f01760fc46908746816320fc4208747070a0cac690407187b6009601280710daa03dc42d87e90162260c39c8e5d021625b2058c0710daa216c3f480250056019c16e86e304e602c44b683a101ba25aa038c02504ca18b44be807103421f92038c02500e225b403380b113063974085c3cf12d502c60ac83eb082a0442038c02500ce01c40c883eb07f2337a038c73913060214133810a804b00ac03382dd04ca18b43658353025a009403880b10e72016c3718273010a056c3f288170c2a11f40aa818304ce04fa0adc15b170500961a9802b028e18b4365838d0daa216c3f48b77004902c6015807101322712038c17900e200ac0f5806705ba035c365862d04ca06043f288170c2a013c02586a70fc6226c2d4872b080e1024058418186a60994365838d16ee0e6c5c181a7080e02c2080c293027502c6033852b04ca18b436583dd0042087c61f87d30fb229ac3af8615052e0a6c058810082f300ac0f5835300ce0b7413286cb0dc609cc00184cf02f23a145c1417984e61b8c316814d8fca205c30a847d0306311c0a5c085027d01c6513835300e21f8451a814a80e327a4470802b00ce14ac0a382650c5a1b2c0d1835300e208541bd412d86a600ac033852b028e099431686cb071a061472d8b77110222345358a9b15e6012c2ed8070819b05bc066817080e30d4c1bd8a4f044a01c2089c2c10c921a72012c2650daa089c42d8a9b0fd21efc0128bee81ef18b409686d480cf060403380f704ca1ce40c289e681ef03dc4e08151049e281448f80f5079e26ac26f8e5c81ef0b0401582d506a6027c132862d0d9603dc08987e5111205e462f86f90dea14b438b854f0d6626fc2e98f3e822709943af881702e61b544e240f7858200ac16a862d0d9607ac0018151049e16a407b8d41079e26a472e84010e16044a033c18104ca18b4365814d0ba61b54033885b14d61fa44408bed0dea1ce40a881970a9e27041e789aa829b00ac0d28151032e160c0a88197005609943168173013205341ed833c834b051c4be815100620f6c4e2418183022864132862d02a2283c0d2854f035e289a0c0c18102a206940d681b109c20b0412a41b184ca18b42a781af829a05ca0d6c1510c5a1b2c504854f0df2220453181ad12fa0f6c1e889c5074226ba0d6c24f1a82248a0d2c38d0ba61b5403388570a9e2b3c0cb812319cd06060a88a0504ca18b40c08a13049e099c0a0891f1d9606644bc872903471f640d0c75f02e506662f0867d0cd20f441f184dd05a20c541858737057a315a0c0c6d50302216c4bc87e907b60f444e083a11355065e0038976804b00941654191830a18b46f7812d94d604b20c2c62d0d96298c44086f482970f745448020805718b413280570056052c0c2418b8046330c28b80e91a3224320c2c02b029a099431681738c920b04349826702821a7454886b503dd053631686cb1665052e2aa81510296072c3dc82e90c0225da0a5c5550c920b0434e869309c2198c548402b80ae099431686cb00561edc440876f02e6154c0b386d510b61fa40a8800713a625dc0a68179029639fa0b3c151141100ae02b82650c5a1b2c1c68a6314d637bc54686d50c2a045c090847d1426059c0118e8d005628220b3c05714d61b541328a63009627140b38bed079e26ba0b9c62d0d961be20a6c1af1d6e013c23f880b1afa1d0c1cd8217029a0a6a0b3c2650c5a1b2c35785d3144e27140b3888114c63a8c1cd83eb0242056450941678df2154c00a8a1280e301c43a5409587c6008202bc10d120e02544788b450582059c02b816d890a04a202bc24f11ca054464c810d120e015c48286c511f60b0404a88f102da239c3168d4111fa0f3c1ee88ef00420b5c5c5870b06aa120410f81dd0fa61e0c34e86491202174c59c850f10e505b60868907012a12a447840578582059c0a8824f11ca0434483809511e20f3c1ee83db11de00844758c9900ae05b44738653040d05b610f8b990fa6298c66988ed0802317a02bc057025104360b68167010a19f431382c1090a194432486550d321cf404f89051202174c086809111e104360a881670cfa0b0434c832111ce1c440c288ed02e61b940868d610042083c1118500830b054416081850e0e1b1c38881731102298c0b686490caa24044738c550742) (ReplayFast.packedGroup 6 0x18bc3ec8a510ebe1f6c53b87d314c6087c0a3800d11c2389c0a08267045239841658686804f016c0134017801a00bc4c18353002e289c01689cb03d60d2422680f107d62a1c3e98a63112e045c209402d802e289c006802f13060e34040805b005a28d4441810f0dee189c314854d00ee0b0410d812909a211ca016c24f00160034017829d1305007e2c6801e802f00bc4c1824f02a2192c00b800b0282099c50787db1cc203d453b84bb15421b7411b83091432044c0998339073a104a00bc02f1306093c005800d06a61ca41bd8a0f042212ec67b400d808e26740168949002e14ac0068035013e192c0354035898600d2006c049146a220c023802f130600340168949133a020400b819d145a2b9423b4049805e260c513806f136a0124600406f819600bc4c183d3005e260c024c151141e03d47134035802e14ac097400d805a25244ce800d13960044023400d805a2674017898300b604fc006402d933a00d40178983095a28b402d89cb01e200b402489cb07be002a016c049139600b448384ad145a0544507832f005e260c04080f500de2a14052406f8a9a153c2448a18809300bc4c1805b005100d671380290092289c01a888d153600bc4c18227070605446044049806a223454d802f130605441338141141e398407a85e10a5e0e0a01cc5e10986025c32285e70892122c31e80f9017500d6017898301020cbc37a402f88ee00a4023802f07b6272c045899d1292051c01c89e911c20f941e88095001626d41948035018900e601c8095144e054450780290046241c16a802f12920ca4111808b178e267431780490f6e1d7c53188890df2153c50c83d104ce05044da8e6107421a1a024c2c1169a0a7c2428059094a04a46df846f0282004a023c02d120d00a62568a2c8017002c174401f89e601dc08480470f29002e00580490016007c4878029070e24a4212868080930f3c48940418cda110a00fc00b0196007c25689270fae223454d800b187e0f44486401f895a249c3eb888d1536002c014890907a224341a9801f12460dec1088298803f007c48480290a1a17b406080791251007e48983cf00171434005890d1a32160c494802311ca345c1ed8911005212b449387d7110222345318a4b0f7e010448786cb07da0d6c1cb839904b61a0433b801f085e248c17a806f12120ca407f8223071e0a7c0cf804880df00a427980770371010625689270fae220412c850d0016243468c85831252008c4728d1700520d943a6809b008224243b6827d002e39ac09c81310a9e1b244218103046a02aa020c00b121a346401188e506ca12b449387d7111a1efc4408259005214342c189290bbe345c194804100de248c317829704b6360c5c48117123e34b42d480bc80df01d41c486448083345c10882230c8a248a005c911005212b4493800b12461f5c4468a9b0f320844322400b922212b449380710bda24441aa8377005212b4493850d122a229c48980df0046030447289290fae22044468a9b0baa12f43cc80e31212084410e80bf00161e4c3d98041121e09f4037808280831fac531835501020fb41cb826f011e010417f817f0e1e0f0a037c07701620aaa014c02900de244c28685831252008c472814104ce246c04280ce805301bc489850d0b0624a4256892701461f5c4408a6312120e8401489110ce6019c48f854f07a2243406880ca814712b449387d71106291c487806f122614342c18929018e008c47284ad124e0b541bc891f013e153c27b80a3014e059464281a881471b9421586890e6a0a0c0a740738a9e031c4418a4711020964372807301461e246cb8735075616a478040c78dca10b2051c883148e220412c8073014d01be1ed890d079e244405180f106aa12b4493850d0fae223454d81c506f62e2c10889090c960d24037831b0559028e1e78923122212b449383db121a01c63eb888d1536118c07840098ba6220c5678b8f148e220453588891ace3404694836104be085c27c8bbb098e332c00486710752218a016c151095a28b40168983005e05844a4402d895a28b40168a0f00e211ac4a44071805a283c01184a9139500b6286816f095a28b404089e911c20b040bc8a270302028c29580c70c52174c37c8881111a220c5358a9b159e036c0168227043a08c411689490e8601c4405847f0c1e19cc34d4181895a28b404088e10c4e195437c8949111a220c1138a9b159e00b2051c18102f2289c0f282c102de12b45168081013e126c22f80a3044e08b44a4818380e202320c0c2c1025233da0bcc64908e105be2568a2d0aaa11da093c05905f102b609380ac82b709a412f892e8247065c4c88353024602220acc5930b42014600e80508087149c0218dbe82af050465e40e189f6038428b414d829a2822076c46501da2eea028c01b002601420a6c1571389052e0a0814384ce20da09fc6ed000a195c6e6870103fa113a088c11119f503e616c80f881f70b6407d40ab85b202aa010c4db004104b616c81ba82430b64198411d85b20c52088c2d90bd5042e16c83bc81ef0bac010408785b2021a075c2d9069d037616c825281ab0b6452440cb87aa008205dc2ed004102c619f802080e30d0401040678dc6050a01ac2650d8e18b41d0887f06b6212c3f287e714c607040e680590ebe205c44080351a6e348437c80d901d6))) (q (q (ReplayFast.packedGroup 6 0x87c195807b032a02bc14f403982ea1fac00f8355043e0a2c25688dd13ca0b3c20084030776266c1b4803901a61d1a022c07d0eaa064c0ca805f00ba05d40e9855710361e92021c3db003e05442568a0d01ea020446e8659001e003411383cf13661c2c1aa8b990fa61f6c3ec87eb14ee294401786ad0ba6112415b83c902f605dc28d803588c211941e6402f8a32143c2fb402180420bea016c2c102d900861ed8020805312b40164021802605442568a0d003e03d40108a2501e217840148b99005b084410f8d99128d00a63ed8a770a3a008e22f86491541008600981510cb203c42f6801f06aa12b450680f511ba279411683810fa61f6c3ec8a7714a20b046848bbb09fe118423280e10a2e251c1b88747081a13dc15d81ff142e097c0344013895a004c0ae401d81d2342200dc5550ede03bc320401384ce004a00ac3c3078a0ae40324013829e054427083cf134e0f6c65f8013009e015a009c1eb02a213840a7824f0026007400d845908b612b465f811501ea008c16e8bc302d6336c08b8137029200b2007c2c1004200540a884ad07b6003c0a08267029e1384563801d0026006c65f812b08b6117422c80f5031e00a42a786dd005e291c41b88830df218b4350402f87b632fc00d8013003a12b4563801103f601e466d80f119820dd467e402b809e24c200ac021028200540078267095220da011c141029e13840118028802b054400784e10582008401a81410e0e005408683db00561534017834d0d3a189c00784ad04ce053c0148ded158d00be0108141001e12b405380c704ce2b1c65f8cdb01a203c2015c021058200d4015802e806b0cec63b402f814e136409e402b8042005416083db001e12b41a6869d0282099c0a780290c4e008e01a8ac68043099c007814100560a24009801d0036116422b8cbd00a2008c15e80211eda1a140828698804300ac15e800f02a2050444884ad158e09cc765854f0512004c00d801d025632f437285df0e5a336c34c869300421e6c41b8649083a088c660402b801e05042568ac702a2224465e8023017a053c01786e50dc6336c014854f09ee015465f809507a2269c1f6835b058200ac00181c114d100be0078141197a014401187310d0a04ea015c01d0026006c028883708b202e2011c00f0056008c01740359a8232fa017c00f005e082c270402f801e0564270402380460b5402b402b84ce055a007c67d001e1cc439b86b50dca39dc33483cb00560b4c5a08699012203dc521865501d500ae33e800f0e6e00ac049841e805719f400787310e6e1ad433483cb1cee1b940e780d68033283405989be801f054433e808505120af434c80210a0e029c05b820f049e006431d866918e2027c35a86bd0bc2132424e80431b7e01140078d7301a9003e33e80190cd217840a880850c76027c15e86990512141c05380b7041e2d043cd849d1b7e003c021824f001606cc3c186270e2205140b4802a8033006437282890cfa0af434c87830f36141c0a88b41014e02dc10785df010a027c127800b0366189c3888649093a010c0b8802b821a0534015802e8033199c144867d057a1a643c185070042054404284c10e6602d408e842f00320db4025402f824624f2015c4ad0056008c6f689c88057019c28682c1005e2d0438386990c92027c283802b051206cc3c180a7138202dc0a982d5093a010c0b8402b80ce1cdc3c584470056000a017c067005100ae4e082d502a500a60a082671d95007e2568980800b00144e440018002054449e40018a1a0c0c2c1800d000224fc033867d0295000604a83d11262011c387870d0d560f94005850d0606160c00684f70056153c364802311ce22ac49a802f128600a437c88811106222401a8a63148e24bc1f680ad07320e5c092801f04d6056c6f583d9088601ec00080f308ca08bc3aa404787a224c428683030b06003427b802b0a9e1b2401188e7005e250c01486f9110200d4497835b10e6174c00fc485003d00d636483650dca01cc1ce81e91b2e041a017c50d0606160c00682670282066441b402d8f0612c2015c4ad128d00a616086290c4e10cc094805301ca003200fc141058204a40a14017845a17b4006850d0182005c07a80290a9a153c16089c1005a24cc015865500ee007c1a984a50c52174c22f8b38805b17b428680c10052153c4e080f5058215340c488bf136e08b40408377028e0a2c31780dd07a61f4c3ec8a351536298c535875f14a2220c37a802d1692174c5de84650a1e146407d83b3130e0dac09c86eb005e030c23e815f0c2619cc389825b04be1a643d583b506420d6418782f90e8603ac3b480a900c500be375813906d601640368495053613a46e1825b10d6077c1da402d890a120c34e84a30642049a014c0f5005a00a451b83d2805b17b428680c101ea0204499807707a61f6c51a8a7711061be4314801f05aa086c0c689c08053020424f401f8ad201dc32a86870b1a120c00f81550669009e7388002801b00a40068046802f093c005400d805a005c006802f130627a447080cb01e226d401389ca805b005c01a802d144d005e00b832f129100d60a88a0f005e260c00b8949043e00341a9837b0fb21d7c1c68b810a9e28643ae826502e500b60a88a0f005e260c00b8949043e00341a9837b18aa153c50c8151141e00bc4c180171292) (ReplayFast.packedGroup 5 0x153c27b804d130e0d94088802308be1184232849d00da12fc0fa85e909ce009440e80e10dba110c3a180d90b561dcc3bf838b10562264101811f0cd2371433984050e55009627b870b10e60d8c00d402389ee153c28a8b3116ad006e27b870b08c2119400d803480430b54046833902021e6a00cc8bf136e174c3148b570be608bc08c401580220544007800d095a00140098629002a060c0658020802b003c00684ad000a004c3148015137e00644bb873900620f5c148814706cd00560068013018200544b64021801e003400985d3095a001400c80c1133e25b44998355044e093c07e81d10fa61f64528802e803f003c029800c8037139c00bc5ab0b09005600686c5002e08b400d8056802727140608a08802312a425680130022251c00a802d02b90056313800f095a18ac51282c102260f3c1ed80f10d1a36cc1ef87831366007c0a88aa10052002c1aa8a0d08be03d41c087db14ee147428d854d09ee077450b40138022189c219800f0952054400a862d00260c0c49e892d0582044c34683cf07be1e0c5c38aa11262002c108845f06aa03d41c087db14ee2ba428e893f0a9a077200ac0110952189c00a83db01e20b9c322802d02590056254801104ce0054317802d106d00563138162802718a431689428023004c127800b00420044254800f001a015c01680f1079e1b14127800b02a20f6c32c8015125a065c4b788b3023625ac074876f007e1c2c4418969148e007401182230011008e0a8819701e20f6c4be8af10bc2044c58985fd1bca111c0908205061100263b78883159e291c2e98c9f01da00246b28040802b0b04007800d00ae1b1464c8023043e029400d87d30fb228d446589d313521fac535875f11061c2c1aa80610df215342a98a0503ba1e0c089869902ce19cc2e9808907c219b42028014804700ac49e4011802600b40f58013049e03c425b801105ba0b040ee80030f061a6433f80a7119a00cc0434011849e002c0108023002207ac12783db02a2003c16082d5004e028409a81e102d6386c4ea82868047003c006815107b6093c00583cf01e2008c3628025007212a4496403981ea090c1be8a3511061be42a784a9127d00960a884aa8047008c0128977135230fc49b8e5c804b009401c896b12f2153c026403981ea029410f87c50fa61c6417e4023851625a44c88993048635fc2a78b808043004c2568021004612a44a34023895a010c512802307b6007c0a884ad141a03d402180f1043e0f3c4d98b990fb21d7c3ed8a7702fa1f4c3f58355144a23744f286590866003c006851b0d5a13dc27c84fb008a011c1678039080610147ab83d8808f)) (q (ReplayFast.packedGroup 4 0x26dc45f82f70012270400980570aaa00fc3b7898711060d943758a470d8213d40c54013801e00340a880070b060262004c62d00a6093c2a7804d130e0d940048f0701ce12fc09885050d6e02740c34009849e002c6f680568007054400a800f001a0044029800f001a001c06088bf136e004c2e984ad000a18a404a86c50cb20bdc68c870b0042155400b89c100060004085876f0012220c523801c80070b5c074824f0582003c006808d0caa1e6c349819b0ce60a4c7a0800308fa0704307885b10ae1fd43d08a47032a062c684807f00f601f4358803708060f6200bc0e90e1622fc4db85d30d8a13dc663881d104621cc528836306c2006c00c817b002d008602b80230172008404f402380ae0b54007800d0026001c0608d1905ee19642568005012a0b04000810b0046009427a8027130e013472e850f0fc22b3c5ab402786ca03243758ac31e0d009602b82d5001e003438580070182004c2e984ad000a0254362802514c621cc72e8351130e31ec5c4803d06320402012c6c50ba61c2c01488bf136e18a43cb87b7103a21245ab82290e2a1184012851309ce009c0c9836305c21ea43f783c880530d8415d825f1e59009e27387430ed2064c171807b04e100960268517130e0364064402382161c2c32c88bf136e174c362809f1382) (q (ReplayFast.packedGroup 2 0x1ce42c1803b1196274c004893d0c9612ec3bd8113042208dc15484bf06420ce474b805705aa0e7406640098e7210444468df0800f003c00684ad00a61784127800b02a200144df896d01ea026402b855504ed00060018011001e003425680530bc2054412780050d8a13746d0809507a2001c00085830c5a) (ReplayFast.packedGroup 0 0x504008801f005a003c00684ad00220014001824f02a2014c0058001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1859764 : (runProg 6 (evenMask 217) (s1859764,get4 s1859764 0) p1859764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h92 h94 h100 h110 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u118 := (R u126 (R u110 (R u94 Z3204 94) 110) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1859764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),Z4130,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1566,(R Z2591 u122 122)⟩,⟨⟨(R Z270 u5 5),Z3858,(R Z270 u5 5),(R Z270 u5 5)⟩,Z958,(R Z1788 u36 36),(R u120 Z2837 120)⟩,⟨⟨Z476,Z3954,Z476,Z476⟩,(R u7 Z1145 7),(R u121 Z2093 121),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z625 u5 5),Z4031,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1313 u30 30) u58 58),Z2276,Z3425⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨Z876,(R Z4152 u48 48),Z876,Z876⟩,Z1590,Z2644⟩,⟨⟨(R u71 Z330 71),Z3892,(R u71 Z330 71),(R u71 Z330 71)⟩,Z997,(R u100 Z1868 100),(R u57 Z2920 57)⟩,⟨⟨Z503,(R Z3973 u48 48),Z503,Z503⟩,Z1182,(R u110 Z2148 110),Z3232⟩,⟨⟨(R u7 Z713 7),Z4051,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1379,(R u126 (R u110 Z2372 110) 126),Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R Z1630 u30 30),(R u100 Z2681 100)⟩,⟨⟨Z386,Z3910,Z386,Z386⟩,(R Z1049 u5 5),(R u101 Z1901 101),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z540,(R Z3992 u48 48),Z540,Z540⟩,(R u120 Z1221 120),Z2217,Z3318⟩,⟨⟨Z758,Z4071,Z758,Z758⟩,(R Z1468 u30 30),Z2432,Z3519⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,Z922,Z1729,(R u37 Z2716 37)⟩,⟨⟨Z447,Z3937,Z447,Z447⟩,Z1086,(R u101 (R u71 Z1999 71) 101),(R u121 Z3036 121)⟩,⟨⟨Z577,Z4011,Z577,Z577⟩,(R u57 Z1253 57),(R u100 Z2254 100),Z3337⟩,⟨⟨Z796,Z4092,Z796,Z796⟩,(R u94 Z1543 94),(R u121 Z2519 121),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4134,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1572,Z2601⟩,⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,Z969,(R u100 Z1847 100),Z2847⟩,⟨⟨Z480,Z3960,Z480,Z480⟩,Z1151,(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨⟨Z652,Z4036,Z652,Z652⟩,(R u94 Z1331 94),(R u110 (R u101 Z2307 101) 110),Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z880,Z4159,Z880,Z880⟩,Z1595,Z2649⟩,⟨⟨Z334,Z3898,Z334,Z334⟩,Z1008,(R u37 Z1874 37),(R u57 Z2924 57)⟩,⟨⟨Z514,Z3979,Z514,Z514⟩,Z1193,(R Z2167 u122 122),Z3236⟩,⟨⟨(R u7 Z723 7),Z4056,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1386,Z2382,Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z907,(R u94 Z1635 94),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u1 Z401 1),Z3920,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1058,(R u37 Z1912 37),(R u57 Z3002 57)⟩,⟨⟨Z548,Z3998,Z548,Z548⟩,(R u120 Z1226 120),Z2221,Z3322⟩,⟨⟨Z769,Z4076,Z769,Z769⟩,(R Z1472 u30 30),Z2470,Z3534⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3821,(R u100 Z180 100),(R u100 Z180 100)⟩,Z932,(R Z1735 u36 36),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z453,Z3941,Z453,Z453⟩,(R Z1102 u30 30),(R u100 Z2050 100),(R u121 Z3040 121)⟩,⟨⟨Z594,Z4017,Z594,Z594⟩,(R u121 Z1271 121),(R u100 Z2258 100),Z3352⟩,⟨⟨Z802,Z4101,Z802,Z802⟩,(R u94 Z1547 94),(R u121 Z2532 121),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z4140 u48 48),Z864,Z864⟩,Z1581,Z2616⟩,⟨⟨(R u7 Z315 7),Z3868,(R u7 Z315 7),(R u7 Z315 7)⟩,Z976,(R u100 Z1851 100),(R u120 Z2895 120)⟩,⟨⟨Z487,Z3964,Z487,Z487⟩,(R u71 Z1165 71),Z2126,Z3211⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4041,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1358,(R u126 (R u110 Z2358 110) 126),Z3443⟩⟩,⟨⟨⟨Z61,Z3725,Z61,Z61⟩,Z884,Z1603,(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u7 Z340 7),Z3902,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1020 u92 92),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57)⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,(R Z1205 u56 56),Z2179,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z739 71),Z4060,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1391 u92 92),Z2409,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z911,(R u37 (R u1 Z1672 1) 37),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u65 Z422 65),Z3924,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1070 u69 69),(R u110 (R u101 Z1936 101) 110),(R u57 Z3012 57)⟩,⟨⟨(R Z567 u28 28),Z4002,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1235,Z2227,Z3327⟩,⟨⟨(R Z780 u48 48),Z4084,(R Z780 u48 48),(R Z780 u48 48)⟩,(R u126 (R u94 Z1533 94) 126),Z2488,Z3548⟩⟩,⟨⟨⟨Z184,Z3830,Z184,Z184⟩,Z943,(R u100 Z1752 100),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z457,Z3945,Z457,Z457⟩,(R u94 Z1119 94),(R u120 (R u100 Z2056 100) 120),Z3069⟩,⟨⟨(R Z598 u92 92),Z4021,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u121 Z1279 121),Z2262,Z3384⟩,⟨⟨Z808,Z4116,Z808,Z808⟩,Z1556,Z2560,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z869,Z4146,Z869,Z869⟩,Z1585,Z2630⟩,⟨⟨(R u71 Z320 71),Z3882,(R u71 Z320 71),(R u71 Z320 71)⟩,Z993,(R u100 Z1861 100),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,⟨⟨Z496,Z3969,Z496,Z496⟩,(R u71 Z1172 71),(R Z2141 u58 58),Z3220⟩,⟨⟨(R u110 (R u94 Z697 94) 110),Z4045,(R u110 (R u94 Z697 94) 110),(R u110 (R u94 Z697 94) 110)⟩,(R Z1364 u28 28),(R u126 (R u110 Z2367 110) 126),Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,Z895,Z1626,Z2677⟩,⟨⟨(R u71 Z367 71),Z3906,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1025,(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨Z529,Z3988,Z529,Z529⟩,(R u120 Z1215 120),Z2194,Z3271⟩,⟨⟨(R u71 Z746 71),Z4066,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1459,Z2418,Z3509⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,Z916,(R u101 (R u65 Z1698 65) 101),Z2700⟩,⟨⟨Z440,Z3928,Z440,Z440⟩,Z1076,(R u37 (R u7 Z1973 7) 37),(R u121 Z3026 121)⟩,⟨⟨(R Z572 u28 28),Z4007,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1245 57),Z2250,Z3332⟩,⟨⟨Z790,Z4088,Z790,Z790⟩,(R u94 Z1537 94),(R u57 Z2499 57),Z3568⟩⟩,⟨⟨⟨Z188,Z3839,Z188,Z188⟩,Z948,Z1758,(R Z2830 u56 56)⟩,⟨⟨Z467,Z3950,Z467,Z467⟩,(R u7 Z1135 7),(R u57 Z2070 57),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z606,Z4026,Z606,Z606⟩,(R (R Z1309 u28 28) u30 30),(R u100 Z2266 100),Z3390⟩,⟨⟨(R u1 Z823 1),Z4120,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1560,(R Z2566 u58 58),Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4131,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1568,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,Z961,(R u100 Z1799 100),(R u120 Z2839 120)⟩,⟨⟨Z477,Z3955,Z477,Z477⟩,(R u7 Z1146 7),(R u121 Z2100 121),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z631,Z4033,Z631,Z631⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u37 Z2294 37),Z3427⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,Z4153,Z877,Z877⟩,Z1591,Z2645⟩,⟨⟨(R u71 Z331 71),Z3895,(R u71 Z331 71),(R u71 Z331 71)⟩,Z999,(R u100 Z1869 100),(R u57 Z2921 57)⟩,⟨⟨Z505,Z3974,Z505,Z505⟩,Z1183,(R u110 Z2150 110),Z3233⟩,⟨⟨(R u7 Z714 7),Z4052,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1381,(R u126 (R u110 Z2374 110) 126),Z3469⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,(R Z1631 u28 28),Z2682⟩,⟨⟨Z387,Z3914,Z387,Z387⟩,Z1053,(R u101 (R Z1904 u69 69) 101),Z2999⟩,⟨⟨Z541,Z3993,Z541,Z541⟩,(R u120 Z1223 120),Z2218,Z3319⟩,⟨⟨Z759,(R Z4072 u48 48),Z759,Z759⟩,(R Z1469 u30 30),Z2434,Z3528⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3816,(R Z163 u36 36),(R Z163 u36 36)⟩,Z924,Z1730,(R u101 Z2738 101)⟩,⟨⟨Z450,Z3938,Z450,Z450⟩,Z1092,(R u101 (R u71 Z2000 71) 101),(R u121 Z3037 121)⟩,⟨⟨Z579,Z4012,Z579,Z579⟩,(R u57 Z1254 57),Z2255,Z3339⟩,⟨⟨Z797,Z4094,Z797,Z797⟩,(R u126 (R u94 Z1544 94) 126),(R u121 Z2523 121),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3644,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z853 65),Z4135,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1577,Z2604⟩,⟨⟨(R u7 Z305 7),Z3863,(R u7 Z305 7),(R u7 Z305 7)⟩,Z970,(R u100 Z1848 100),Z2850⟩,⟨⟨Z481,Z3961,Z481,Z481⟩,(R u71 Z1158 71),Z2112,(R u57 Z3118 57)⟩,⟨⟨Z653,Z4037,Z653,Z653⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2313 101),Z3434⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z881,Z4161,Z881,Z881⟩,Z1597,Z2651⟩,⟨⟨(R u7 Z335 7),Z3899,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1017 u92 92),(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨Z515,Z3980,Z515,Z515⟩,Z1194,Z2170,Z3237⟩,⟨⟨(R u7 Z725 7),Z4057,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1388 u92 92),Z2394,Z3483⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z908,(R u94 Z1646 94),(R u120 Z2686 120)⟩,⟨⟨Z410,Z3921,Z410,Z410⟩,Z1060,(R u37 Z1915 37),(R u57 Z3003 57)⟩,⟨⟨Z550,Z3999,Z550,Z550⟩,(R u120 Z1227 120),Z2222,Z3323⟩,⟨⟨Z770,Z4078,Z770,Z770⟩,(R u94 Z1475 94),(R u110 Z2472 110),Z3536⟩⟩,⟨⟨⟨Z181,Z3823,Z181,Z181⟩,Z935,(R u100 Z1749 100),Z2760⟩,⟨⟨Z454,Z3942,Z454,Z454⟩,(R u94 Z1104 94),(R u120 Z2053 120),(R u121 Z3041 121)⟩,⟨⟨(R Z595 u92 92),Z4018,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1274 121),Z2259,Z3353⟩,⟨⟨Z803,Z4102,Z803,Z803⟩,Z1553,Z2537,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z865,Z4141,Z865,Z865⟩,Z1582,Z2618⟩,⟨⟨(R u7 Z316 7),Z3875,(R u7 Z316 7),(R u7 Z316 7)⟩,Z982,(R u100 Z1852 100),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨⟨Z488,Z3965,Z488,Z488⟩,(R u71 Z1167 71),Z2132,Z3213⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4042,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1361,(R u126 (R u110 Z2361 110) 126),Z3445⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3727,(R u65 Z62 65),(R u65 Z62 65)⟩,Z891,Z1606,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z342 7),Z3903,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1021 u92 92),(R u101 Z1889 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z523,Z3984,Z523,Z523⟩,Z1209,Z2188,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4062,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1392 u92 92),Z2411,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3783,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z912,(R u37 (R u1 Z1677 1) 37),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z424 65),(R Z3925 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),(R u110 (R u101 Z1940 101) 110),(R u57 Z3013 57)⟩,⟨⟨(R Z569 u28 28),Z4003,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1239 57),Z2233,Z3328⟩,⟨⟨(R Z783 u48 48),Z4085,(R Z783 u48 48),(R Z783 u48 48)⟩,(R u94 Z1534 94),(R u57 Z2490 57),Z3563⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3833,(R u100 Z185 100),(R u100 Z185 100)⟩,Z944,(R u100 Z1753 100),Z2806⟩,⟨⟨Z458,Z3946,Z458,Z458⟩,(R Z1125 u118 118),(R u120 Z2057 120),(R Z3073 u58 58)⟩,⟨⟨Z599,Z4023,Z599,Z599⟩,(R u121 Z1280 121),(R u100 Z2263 100),Z3385⟩,⟨⟨Z810,Z4117,Z810,Z810⟩,Z1557,(R Z2562 u58 58),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3699,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,(R Z4147 u48 48),Z871,Z871⟩,Z1586,Z2641⟩,⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z994 u28 28),(R u100 Z1865 100),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z497,Z3970,Z497,Z497⟩,(R u71 Z1174 71),(R (R Z2142 u46 46) u58 58),Z3221⟩,⟨⟨Z705,Z4047,Z705,Z705⟩,(R Z1365 u28 28),(R u110 Z2368 110),Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,Z897,(R (R Z1627 u28 28) u30 30),(R u120 Z2678 120)⟩,⟨⟨(R u71 Z368 71),Z3907,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1028,(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨⟨Z531,Z3989,Z531,Z531⟩,(R u120 Z1217 120),Z2203,(R (R (R Z3288 u48 48) u56 56) u62 62)⟩,⟨⟨(R u71 Z748 71),Z4068,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1461,Z2420,Z3510⟩⟩,⟨⟨⟨Z152,Z3792,Z152,Z152⟩,Z917,(R u101 (R u65 Z1703 65) 101),(R u37 Z2703 37)⟩,⟨⟨Z443,Z3930,Z443,Z443⟩,Z1077,(R u37 (R u7 Z1974 7) 37),(R u121 Z3027 121)⟩,⟨⟨Z573,Z4008,Z573,Z573⟩,(R u57 Z1248 57),(R u100 Z2251 100),Z3333⟩,⟨⟨Z791,(R Z4089 u48 48),Z791,Z791⟩,(R u126 (R u94 Z1539 94) 126),(R u57 Z2503 57),Z3569⟩⟩,⟨⟨⟨Z261,Z3840,Z261,Z261⟩,Z950,Z1763,(R u120 Z2833 120)⟩,⟨⟨Z469,Z3951,Z469,Z469⟩,(R u7 Z1137 7),(R u57 Z2074 57),(R (R Z3078 u28 28) u58 58)⟩,⟨⟨Z609,(R Z4027 u48 48),Z609,Z609⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u100 Z2267 100),Z3408⟩,⟨⟨(R u1 Z827 1),Z4121,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1562,(R Z2567 u58 58),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4132,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1569,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R Z297 u69 69),Z3860,(R Z297 u69 69),(R Z297 u69 69)⟩,Z964,Z1817,(R u120 Z2841 120)⟩,⟨⟨Z478,Z3957,Z478,Z478⟩,(R u7 Z1148 7),(R u121 Z2102 121),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z637,Z4034,Z637,Z637⟩,(R u94 Z1319 94),(R Z2299 u46 46),Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z878,Z4155,Z878,Z878⟩,Z1592,Z2646⟩,⟨⟨(R u71 Z332 71),Z3896,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1000,(R u100 Z1870 100),(R u57 Z2922 57)⟩,⟨⟨Z509,Z3975,Z509,Z509⟩,Z1184,(R u110 Z2154 110),Z3234⟩,⟨⟨(R u7 Z716 7),Z4054,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1384,(R u126 (R u110 Z2375 110) 126),Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R u65 Z71 65),(R u65 Z71 65)⟩,Z905,(R (R Z1632 u28 28) u30 30),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z389 1),Z3918,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1054,Z1905,(R u57 Z3000 57)⟩,⟨⟨Z545,Z3994,Z545,Z545⟩,(R u120 Z1224 120),Z2219,Z3320⟩,⟨⟨Z761,Z4073,Z761,Z761⟩,(R Z1470 u30 30),(R u110 Z2462 110),Z3530⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3818,(R Z164 u36 36),(R Z164 u36 36)⟩,Z926,Z1732,(R u101 Z2742 101)⟩,⟨⟨Z451,Z3939,Z451,Z451⟩,(R Z1097 u30 30),(R u100 Z2048 100),(R u121 Z3038 121)⟩,⟨⟨Z581,Z4014,Z581,Z581⟩,(R u121 Z1265 121),Z2256,Z3341⟩,⟨⟨Z799,Z4097,Z799,Z799⟩,(R u126 (R u94 Z1545 94) 126),(R u121 Z2525 121),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4137,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1579,Z2607⟩,⟨⟨(R u7 Z306 7),Z3864,(R u7 Z306 7),(R u7 Z306 7)⟩,Z971,(R u100 Z1849 100),Z2858⟩,⟨⟨Z482,Z3962,Z482,Z482⟩,(R u71 Z1161 71),Z2117,(R u57 Z3123 57)⟩,⟨⟨Z654,Z4039,Z654,Z654⟩,Z1341,(R u101 Z2317 101),Z3437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z4166,Z882,Z882⟩,Z1598,Z2656⟩,⟨⟨(R u7 Z337 7),Z3900,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1018 u92 92),(R u37 Z1880 37),(R u57 Z2926 57)⟩,⟨⟨Z519,Z3981,Z519,Z519⟩,Z1196,Z2174,Z3254⟩,⟨⟨(R u71 Z733 71),(R Z4058 u48 48),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1389 u92 92),Z2401,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z909,(R (R Z1657 u92 92) u128 128),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z415 65),Z3922,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1062,(R u101 Z1932 101),(R u57 Z3010 57)⟩,⟨⟨Z555,Z4000,Z555,Z555⟩,(R u120 Z1228 120),Z2223,Z3324⟩,⟨⟨Z772,Z4082,Z772,Z772⟩,(R Z1499 u125 125),Z2479,Z3545⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3824,(R u100 Z182 100),(R u100 Z182 100)⟩,Z938,(R u100 Z1750 100),Z2772⟩,⟨⟨Z455,Z3943,Z455,Z455⟩,(R u94 Z1107 94),(R u120 (R u100 Z2054 100) 120),Z3052⟩,⟨⟨(R Z596 u92 92),Z4019,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1276 121),(R u100 Z2260 100),Z3380⟩,⟨⟨Z804,Z4114,Z804,Z804⟩,Z1554,Z2541,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z4142,Z866,Z866⟩,Z1583,Z2619⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3880,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z989,(R u100 Z1854 100),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,(R u71 Z1169 71),(R (R Z2138 u46 46) u58 58),Z3214⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4043 u48 48),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R Z1362 u28 28),(R u126 (R u110 Z2365 110) 126),Z3446⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3732,(R u65 Z63 65),(R u65 Z63 65)⟩,Z892,Z1615,Z2675⟩,⟨⟨(R u71 Z365 71),Z3904,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1022 u92 92),(R u101 Z1890 101),(R u121 Z2936 121)⟩,⟨⟨Z525,Z3985,Z525,Z525⟩,(R u120 Z1212 120),Z2191,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4064,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1393,Z2414,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z913,(R u37 (R u1 Z1678 1) 37),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u65 Z428 65),(R Z3926 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1073 u69 69),Z1958,(R u57 Z3014 57)⟩,⟨⟨(R Z570 u28 28),Z4004,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1242 57),Z2239,Z3330⟩,⟨⟨Z785,Z4086,Z785,Z785⟩,(R u126 (R u94 Z1535 94) 126),(R u57 Z2493 57),Z3564⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3835,(R u100 Z186 100),(R u100 Z186 100)⟩,Z945,(R u100 Z1754 100),Z2824⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,Z1129,Z2064,(R (R Z3074 u28 28) u58 58)⟩,⟨⟨Z602,Z4024,Z602,Z602⟩,Z1282,(R u100 Z2264 100),Z3386⟩,⟨⟨Z811,(R Z4118 u48 48),Z811,Z811⟩,Z1558,(R Z2563 u58 58),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3707,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,(R Z4148 u48 48),Z873,Z873⟩,Z1588,Z2642⟩,⟨⟨(R u71 Z327 71),Z3886,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z995 u28 28),(R u100 Z1866 100),(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩,⟨⟨Z499,Z3971,Z499,Z499⟩,(R u71 Z1175 71),(R (R Z2143 u46 46) u58 58),Z3225⟩,⟨⟨(R u7 Z707 7),Z4049,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1366 u28 28),(R u126 (R u110 Z2369 110) 126),Z3455⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,Z899,(R (R Z1628 u28 28) u30 30),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u71 Z369 71),Z3908,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1032,(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨Z535,Z3990,Z535,Z535⟩,Z1219,Z2207,(R (R (R Z3290 u48 48) u56 56) u62 62)⟩,⟨⟨(R u71 Z749 71),Z4069,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1463,Z2427,Z3512⟩⟩,⟨⟨⟨Z153,Z3793,Z153,Z153⟩,Z919,(R u101 (R u65 Z1704 65) 101),(R u37 Z2710 37)⟩,⟨⟨Z444,Z3933,Z444,Z444⟩,Z1079,(R u101 (R u71 Z1988 71) 101),(R u121 Z3028 121)⟩,⟨⟨Z574,Z4009,Z574,Z574⟩,(R u57 Z1250 57),Z2252,Z3334⟩,⟨⟨Z794,(R Z4090 u48 48),Z794,Z794⟩,(R u126 (R u94 Z1541 94) 126),(R u57 Z2506 57),Z3570⟩⟩,⟨⟨⟨Z264,Z3841,Z264,Z264⟩,Z952,Z1765,(R u120 Z2834 120)⟩,⟨⟨Z470,Z3952,Z470,Z470⟩,(R u7 Z1139 7),(R u57 Z2080 57),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R Z620 u5 5),Z4028,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2268,Z3422⟩,⟨⟨(R u1 Z830 1),Z4126,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1563,(R (R Z2588 u118 118) u122 122),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z4133 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1571,Z2594⟩,⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,Z966,(R u100 Z1845 100),Z2843⟩,⟨⟨Z479,Z3959,Z479,Z479⟩,(R u7 Z1149 7),(R u121 Z2106 121),(R u57 Z3116 57)⟩,⟨⟨(R Z649 u69 69),Z4035,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1320 94),(R u110 (R u101 Z2304 101) 110),Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,Z4157,Z879,Z879⟩,Z1594,Z2647⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3897,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1002,(R u37 Z1873 37),(R u57 Z2923 57)⟩,⟨⟨Z512,Z3977,Z512,Z512⟩,Z1187,(R u110 Z2161 110),Z3235⟩,⟨⟨(R u7 Z722 7),Z4055,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1385,(R u110 Z2377 110),Z3472⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,Z906,(R u94 Z1634 94),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z398 1),Z3919,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1056,(R u37 Z1911 37),(R u57 Z3001 57)⟩,⟨⟨Z546,Z3996,Z546,Z546⟩,Z1225,Z2220,Z3321⟩,⟨⟨Z764,Z4074,Z764,Z764⟩,(R Z1471 u30 30),(R u110 Z2463 110),Z3531⟩⟩,⟨⟨⟨Z179,Z3820,Z179,Z179⟩,Z928,(R Z1734 u36 36),(R u101 Z2745 101)⟩,⟨⟨Z452,Z3940,Z452,Z452⟩,(R Z1098 u30 30),(R u120 (R u100 Z2049 100) 120),(R u121 Z3039 121)⟩,⟨⟨(R Z593 u92 92),Z4016,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1270 121),(R u100 Z2257 100),Z3351⟩,⟨⟨Z801,Z4098,Z801,Z801⟩,(R u126 (R u94 Z1546 94) 126),(R u121 Z2529 121),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z4139,Z859,Z859⟩,Z1580,Z2615⟩,⟨⟨(R u7 Z314 7),Z3866,(R u7 Z314 7),(R u7 Z314 7)⟩,Z973,(R u100 Z1850 100),(R u120 Z2892 120)⟩,⟨⟨Z486,Z3963,Z486,Z486⟩,(R u71 Z1163 71),Z2119,(R u57 Z3124 57)⟩,⟨⟨(R Z673 u30 30),Z4040,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1355,(R u110 Z2356 110),Z3439⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,Z1600,Z2662⟩,⟨⟨(R u7 Z339 7),Z3901,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1019,(R u37 Z1885 37),(R u57 Z2927 57)⟩,⟨⟨Z520,Z3982,Z520,Z520⟩,Z1199,Z2177,Z3257⟩,⟨⟨(R u71 Z736 71),Z4059,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1390 u92 92),(R Z2404 u48 48),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z910,(R u37 (R u1 Z1666 1) 37),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z418 65),Z3923,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1067,(R u110 (R u101 Z1933 101) 110),(R u57 Z3011 57)⟩,⟨⟨Z561,Z4001,Z561,Z561⟩,Z1229,Z2226,Z3325⟩,⟨⟨Z775,Z4083,Z775,Z775⟩,(R u126 (R u94 Z1530 94) 126),(R Z2486 u128 128),Z3547⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3825,(R u100 Z183 100),(R u100 Z183 100)⟩,Z940,(R u100 Z1751 100),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z456,Z3944,Z456,Z456⟩,(R u94 Z1113 94),(R u100 Z2055 100),Z3058⟩,⟨⟨(R Z597 u92 92),Z4020,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u121 Z1277 121),Z2261,Z3382⟩,⟨⟨Z807,Z4115,Z807,Z807⟩,Z1555,Z2553,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4144,Z868,Z868⟩,Z1584,Z2620⟩,⟨⟨(R u71 Z319 71),Z3881,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z992 u28 28),(R u100 Z1855 100),(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,(R u71 Z1171 71),(R (R Z2140 u46 46) u58 58),Z3215⟩,⟨⟨(R u94 Z695 94),Z4044,(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1363 u28 28),(R u110 Z2366 110),Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,Z1616,(R u100 Z2676 100)⟩,⟨⟨(R u71 Z366 71),Z3905,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1023,(R u101 Z1892 101),(R u121 Z2937 121)⟩,⟨⟨Z526,Z3986,Z526,Z526⟩,Z1213,Z2193,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4065,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1447,Z2415,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3786,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z915,(R u101 (R u65 Z1692 65) 101),(R u100 Z2693 100)⟩,⟨⟨Z436,Z3927,Z436,Z436⟩,(R Z1075 u69 69),(R u37 (R u7 Z1971 7) 37),(R u57 Z3015 57)⟩,⟨⟨(R Z571 u28 28),Z4006,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1244 57),(R (R Z2248 u36 36) u48 48),Z3331⟩,⟨⟨Z788,Z4087,Z788,Z788⟩,(R u126 (R u94 Z1536 94) 126),(R u57 Z2497 57),Z3566⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3837,(R u100 Z187 100),(R u100 Z187 100)⟩,Z947,Z1755,(R Z2829 u56 56)⟩,⟨⟨Z460,Z3949,Z460,Z460⟩,(R u7 Z1132 7),(R u57 Z2067 57),(R (R Z3075 u28 28) u58 58)⟩,⟨⟨Z605,Z4025,Z605,Z605⟩,Z1288,Z2265,Z3388⟩,⟨⟨(R u1 Z814 1),(R Z4119 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1559,(R Z2565 u58 58),Z3608⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,(R Z4150 u48 48),Z875,Z875⟩,Z1589,Z2643⟩,⟨⟨(R u71 Z328 71),Z3887,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z996 u28 28),(R u100 Z1867 100),(R u57 Z2919 57)⟩,⟨⟨Z500,Z3972,Z500,Z500⟩,Z1177,(R u110 Z2144 110),Z3231⟩,⟨⟨(R u7 Z710 7),Z4050,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1378,(R u126 (R u110 Z2371 110) 126),Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3753,(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,(R (R Z1629 u28 28) u30 30),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z370 71),Z3909,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1046 u5 5),(R u101 Z1899 101),(R u121 Z2944 121)⟩,⟨⟨Z538,Z3991,Z538,Z538⟩,Z1220,Z2214,Z3317⟩,⟨⟨(R u71 Z751 71),Z4070,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1467,Z2430,Z3515⟩⟩,⟨⟨⟨Z155,Z3810,Z155,Z155⟩,Z921,Z1712,(R u37 Z2712 37)⟩,⟨⟨Z446,Z3934,Z446,Z446⟩,Z1080,(R u101 (R u71 Z1997 71) 101),(R u121 Z3029 121)⟩,⟨⟨Z576,(R Z4010 u48 48),Z576,Z576⟩,(R u57 Z1251 57),Z2253,Z3335⟩,⟨⟨Z795,Z4091,Z795,Z795⟩,(R u126 (R u94 Z1542 94) 126),(R u121 Z2516 121),Z3572⟩⟩,⟨⟨⟨Z267,Z3854,Z267,Z267⟩,Z954,(R Z1787 u36 36),(R u120 Z2836 120)⟩,⟨⟨Z472,(R Z3953 u48 48),Z472,Z472⟩,(R u7 Z1141 7),Z2086,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4029,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1312 u28 28) u58 58),(R u100 Z2269 100),Z3424⟩,⟨⟨Z833,Z4127,Z833,Z833⟩,Z1564,(R (R Z2589 u118 118) u122 122),Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1859764 ok1859764)
