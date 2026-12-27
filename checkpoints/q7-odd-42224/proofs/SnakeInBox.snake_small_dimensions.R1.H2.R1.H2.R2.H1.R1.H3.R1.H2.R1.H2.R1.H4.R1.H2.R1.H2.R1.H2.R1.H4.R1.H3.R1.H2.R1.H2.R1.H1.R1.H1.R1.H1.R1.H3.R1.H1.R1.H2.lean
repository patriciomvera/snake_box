import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 101717107974313) (lf 1925227) (lf 15301640199)) (node (lf 927837191354318982) (lf 8560262142083443769540) (lf 140754200232120) (lf 13423181896)) (node (lf 7969822190145161576596) (lf 12618104422856248672326) (lf 3522841) (lf 16644595832)) (node (lf 99517145063557) (lf 193520556802128) (lf 3506535) (lf 99517145063557))) (node (node (lf 4630618117) (lf 103916399665325) (lf 130307900350637) (lf 109961363914776)) (node (lf 29139004465171) (lf 5436448837) (lf 208915598770268) (lf 13893009460)) (node (lf 1279072873654419468) (lf 123709622395033) (lf 3178821) (lf 15033172047)) (node (lf 8486285992611741450374) (lf 15772475619) (lf 3252619) (lf 8486285992611741450374))) (node (node (lf 1122439) (lf 1728707) (lf 1007735) (lf 13087506460)) (node (lf 99516339626117) (lf 647239) (lf 17249009888) (lf 15033876576)) (node (lf 123705863954589) (lf 68725718605909) (lf 3391829) (lf 123159664394326)) (node (lf 103915460059301) (lf 61029942616135) (lf 3539325) (lf 103915460059301))) (node (node (lf 7379382255801213173892) (lf 56630687899719) (lf 8121147495) (lf 1597608)) (node (lf 1253401) (lf 6107603027) (lf 3195149) (lf 16912957564)) (node (lf 15235063971) (lf 139103053652125) (lf 3375457) (lf 15235063971)) (node (lf 1387137825643986964) (lf 7047274569) (lf 12080701492) (lf 1387137825643986964)))) (node (node (node (lf 1597573) (lf 136901614297257) (lf 16040960235) (lf 16643981319)) (node (lf 14027071633) (lf 8560262142083443753096) (lf 8389615723) (lf 14362706006)) (node (lf 1269787) (lf 119311441649815) (lf 3522845) (lf 13893173320)) (node (lf 125906229502117) (lf 141302345375905) (lf 3457387) (lf 125906229502117))) (node (node (lf 11074084997) (lf 139100906021037) (lf 130307497500845) (lf 117657945423896)) (node (lf 29138736029701) (lf 5167947789) (lf 1153060609606910172) (lf 125356405981236)) (node (lf 121506572230797) (lf 1794139) (lf 3227975) (lf 15435874383)) (node (lf 828755251310133384) (lf 59930162274341) (lf 3449251) (lf 828755251310133384))) (node (node (lf 1122313) (lf 55530505183301) (lf 1007715) (lf 10469670940)) (node (lf 47830433718291) (lf 1695943) (lf 3252619) (lf 16912924796)) (node (lf 123705863938193) (lf 53332555767837) (lf 3539285) (lf 138552827412566)) (node (lf 1062952877763674276) (lf 108203214782563847118569510) (lf 3473791) (lf 1062952877763674276))) (node (node (lf 86321394720901) (lf 127008023060679) (lf 7986798679) (lf 1376340)) (node (lf 153933305790472) (lf 14698602707) (lf 3260687) (lf 1695939)) (node (lf 1351717) (lf 53332690034775) (lf 3490145) (lf 1351717)) (node (lf 103366442524836) (lf 8121032777) (lf 1523847) (lf 103366442524836)))) (node (node (node (lf 1597603) (lf 136901614280857) (lf 15772442795) (lf 85772107743256)) (node (lf 10134659219) (lf 1925325) (lf 16980599003) (lf 16644407416)) (node (lf 120409073885339) (lf 999917878962077846) (lf 3195179) (lf 125357748158536)) (node (lf 161630826807302) (lf 1859683) (lf 3441009) (lf 161630826807302))) (node (node (lf 11074183301) (lf 139100905971869) (lf 7449960551) (lf 136349643374616)) (node (lf 46732801122309) (lf 14832738501) (lf 1153060608667254972) (lf 1523894)) (node (lf 8117414157133615939724) (lf 16846135515) (lf 3408201) (lf 16912449615)) (node (lf 1044936279962452104) (lf 13134568226422339960868) (lf 3187075) (lf 1044936279962452104))) (node (node (lf 92918464454789) (lf 55531042021381) (lf 811059) (lf 126454307012636)) (node (lf 118207768879251) (lf 6510223437) (lf 3416479) (lf 1523791)) (node (lf 1008894837821472912) (lf 51132995575837) (lf 3473751) (lf 138553498501216)) (node (lf 11745452199) (lf 1044962122311188646) (lf 10201653272) (lf 11745452199))) (node (node (lf 112710479093893) (lf 1646665) (lf 25233924214) (lf 15436415078)) (node (lf 101715631349911) (lf 51132995510293) (lf 3227927) (lf 14362894422)) (node (lf 95119098552483) (lf 12913153249393756520526) (lf 3391845) (lf 95119098552483)) (node (lf 846777897163456660) (lf 136904835915977) (lf 1695751) (lf 846777897163456660)))) (node (node (node (lf 1409359877) (lf 137451571470506) (lf 8389501029) (lf 12215058456)) (node (lf 945840594210685075) (lf 1925315) (lf 2072701) (lf 12080144436)) (node (lf 1279038238836817932) (lf 136903762043081) (lf 3506485) (lf 688207)) (node (lf 127005875314855) (lf 6913024035) (lf 3539313) (lf 127005875314855))) (node (node (lf 73735) (lf 680003) (lf 131407344681134) (lf 98966515908636)) (node (lf 99516339626131) (lf 15906480269) (lf 1720442135784570974) (lf 1491023)) (node (lf 10805829783) (lf 1810525) (lf 3195211) (lf 15301640276)) (node (lf 102815948431523) (lf 1044961022799544484) (lf 3416479) (lf 102815948431523))) (node (node (lf 110512261111941) (lf 1026932878649893058) (lf 2056403) (lf 12080971828)) (node (lf 118209782210711) (lf 1008921229322191048) (lf 3178761) (lf 15033909344)) (node (lf 3422855203) (lf 139103053766813) (lf 3211615) (lf 136354877866086)) (node (lf 3557187603) (lf 7047274597) (lf 1376391) (lf 3557187603))) (node (node (lf 1302673) (lf 12101532530700077023300) (lf 141303956185273) (lf 1491116)) (node (lf 119309428072601) (lf 12544200348022960848916) (lf 3408153) (lf 15302418532)) (node (lf 125905692565667) (lf 1843297) (lf 3359079) (lf 125905692565667)) (node (lf 12349530262) (lf 136904835899561) (lf 14362001415) (lf 12349530262))))) (node (node (node (node (lf 1106053) (lf 101717107974297) (lf 7449976939) (lf 15301927012)) (node (lf 10805715085) (lf 8560226109437932765320) (lf 136904768684216) (lf 1409103)) (node (lf 7969822186296669536392) (lf 12618104422856248672278) (lf 3277083) (lf 16912449603)) (node (lf 125906229469349) (lf 141302345490641) (lf 3539303) (lf 125906229469349))) (node (node (lf 2483200005) (lf 103916399665309) (lf 139104127639725) (lf 10201194520)) (node (lf 46732801122323) (lf 6241787981) (lf 141304224768237) (lf 12080283700)) (node (lf 88521223397517) (lf 136904298930329) (lf 3227973) (lf 15034081376)) (node (lf 128104447402149) (lf 15504007331) (lf 3375481) (lf 128104447402149))) (node (node (lf 1237127) (lf 1859779) (lf 974947) (lf 109961632350236)) (node (lf 702645114753925252) (lf 778319) (lf 3162371) (lf 15302312036)) (node (lf 123705863954585) (lf 51133398294557) (lf 3424597) (lf 125358687682646)) (node (lf 95119232770189) (lf 108203214782563847118798918) (lf 3359103) (lf 95119232770189))) (node (node (lf 7379454313395251101828) (lf 98530627489893313900199942) (lf 8121147479) (lf 13423149128)) (node (lf 13745439023113) (lf 5704933395) (lf 3162383) (lf 13422362691)) (node (lf 11476983971) (lf 1135030266232520908) (lf 3408225) (lf 11476983971)) (node (lf 169328347742228) (lf 66527500755017) (lf 1490951) (lf 169328347742228)))) (node (node (node (lf 1204359) (lf 136901614297241) (lf 15906726059) (lf 16644104312)) (node (lf 936836693155217544) (lf 12175328519692063703106) (lf 1007723) (lf 15033794656)) (node (lf 155037179535378) (lf 999917878962176198) (lf 3309861) (lf 13422461000)) (node (lf 8412526040113757855906) (lf 9445746397716005191888) (lf 3285391) (lf 8412526040113757855906))) (node (node (lf 10000375941) (lf 139100906021021) (lf 139104127393965) (lf 123155503644696)) (node (lf 46732801155093) (lf 7315628109) (lf 1153060609606910140) (lf 126455917625396)) (node (lf 103914654638221) (lf 6376104027) (lf 3260743) (lf 15436734566)) (node (lf 1044936279962468516) (lf 13134568226422340206660) (lf 3473785) (lf 1044936279962468516))) (node (node (lf 40133852209157) (lf 55531042054213) (lf 1007699) (lf 117658213859356)) (node (lf 1252013892092182534) (lf 1827023) (lf 3293443) (lf 1523779)) (node (lf 123705863905425) (lf 68725987057741) (lf 3359063) (lf 125359358771296)) (node (lf 1062952877763674252) (lf 128108608413863) (lf 3506559) (lf 1062952877763674252))) (node (node (lf 95117487743109) (lf 7896134315035445444742) (lf 2039929) (lf 14362673238)) (node (lf 153933305774088) (lf 14430134419) (lf 3326223) (lf 688195)) (node (lf 55528894275619) (lf 6510338139) (lf 3514795) (lf 55528894275619)) (node (lf 103366442524820) (lf 136904835916005) (lf 1597575) (lf 103366442524820)))) (node (node (node (lf 873787397950718084) (lf 136901614182553) (lf 1941613) (lf 11275534360)) (node (lf 10403094675) (lf 1794255) (lf 16980598971) (lf 16912842876)) (node (lf 981871590655615122) (lf 999917328870719638) (lf 3375413) (lf 126457259802696)) (node (lf 100616656707747) (lf 6913040483) (lf 3457393) (lf 100616656707747))) (node (node (lf 13221666949) (lf 139100905906333) (lf 909419) (lf 138548666662936)) (node (lf 83418980732527781374738436) (lf 15906480325) (lf 1007711) (lf 1491011)) (node (lf 8117414155484147122316) (lf 14832853147) (lf 3424585) (lf 16913129596)) (node (lf 1400875) (lf 130307766132901) (lf 3219847) (lf 1400875))) (node (node (lf 110510650499205) (lf 97926681079912863791333380) (lf 679987) (lf 136349911810076)) (node (lf 100615985504407) (lf 6510223433) (lf 3449251) (lf 1695930)) (node (lf 1008894837687255184) (lf 68725718556701) (lf 3490135) (lf 126459138850916)) (node (lf 16040452267) (lf 1071984270166769830) (lf 10469212167) (lf 16040452267))) (node (node (lf 112711552966797) (lf 44535120453701) (lf 206716307161192) (lf 16644374648)) (node (lf 119307817394327) (lf 1531274456545771588) (lf 3277079) (lf 15033172035)) (node (lf 99517145063587) (lf 123710025195735) (lf 3424613) (lf 99517145063587)) (node (lf 101717107859607) (lf 136904835915945) (lf 1695879) (lf 101717107859607)))) (node (node (node (lf 2483101701) (lf 137451571470490) (lf 7315693645) (lf 12483493912)) (node (lf 1220629) (lf 1925339) (lf 1711436586065690716) (lf 13087703092)) (node (lf 1279072873654468628) (lf 119311441666201) (lf 3522869) (lf 1695828)) (node (lf 100617059360931) (lf 15504023779) (lf 3359091) (lf 100617059360931))) (node (node (lf 188423) (lf 811075) (lf 7449976913) (lf 12215091228)) (node (lf 86321931657349) (lf 8707854109071898083468) (lf 141304224751841) (lf 1695926)) (node (lf 10671579287) (lf 53332555817045) (lf 3244363) (lf 15435874388)) (node (lf 129205167038635) (lf 1062975421309026468) (lf 3441021) (lf 129205167038635))) (node (node (lf 92919001391241) (lf 918844288368394372) (lf 1859795) (lf 1491112)) (node (lf 6715326495144419672198) (lf 1008921229322190992) (lf 3211529) (lf 15302344804)) (node (lf 3422871587) (lf 139103322218701) (lf 3277151) (lf 138553901154406)) (node (lf 1482805) (lf 66527500755045) (lf 1409031) (lf 1482805))) (node (node (lf 1695889) (lf 12101532526851584983048) (lf 141303956054201) (lf 1523884)) (node (lf 119309428007049) (lf 1531274456545656852) (lf 3424537) (lf 15435874371)) (node (lf 99517413531813) (lf 1585320401457348688) (lf 3408231) (lf 99517413531813)) (node (lf 101167352037526) (lf 128108474212521) (lf 14362402902) (lf 101167352037526))))) (node (node (node (node (lf 1204357) (lf 136901614297269) (lf 7449960547) (lf 15435874311)) (node (lf 10805715081) (lf 8560262138234951729288) (lf 1153058409375531192) (lf 1695916)) (node (lf 7969822190145161576584) (lf 12618104419007622332438) (lf 3391773) (lf 16913031292)) (node (lf 125905424130181) (lf 141302345490593) (lf 3359083) (lf 125905424130181))) (node (node (lf 4630814725) (lf 139100906021045) (lf 139104127590605) (lf 13892780056)) (node (lf 29139004497941) (lf 5436448781) (lf 141304224653533) (lf 117659824472116)) (node (lf 121506840682651) (lf 136903761928345) (lf 3342661) (lf 15301640271)) (node (lf 128104447402121) (lf 8634112179769926238370) (lf 3408249) (lf 128104447402121))) (node (node (lf 1368199) (lf 1613893) (lf 974931) (lf 10469629980)) (node (lf 810731505810817156) (lf 909391) (lf 3195139) (lf 15436529766)) (node (lf 88521223381137) (lf 53332555767885) (lf 3473749) (lf 126458199326806)) (node (lf 130303739125925) (lf 108203214782563847118798886) (lf 3383707) (lf 130303739125925))) (node (node (lf 1155085) (lf 98531217785703672605851654) (lf 974951) (lf 1376335)) (node (lf 153933305790484) (lf 6107619411) (lf 3211535) (lf 13423370312)) (node (lf 15235113123) (lf 1008927827197264028) (lf 3440993) (lf 15235113123)) (node (lf 103916265447589) (lf 8121032805) (lf 1491079) (lf 103916265447589)))) (node (node (node (lf 1335443) (lf 101716973658265) (lf 16040943843) (lf 16912449543)) (node (lf 1543675923) (lf 1695949) (lf 1007707) (lf 15302230116)) (node (lf 102815008792731) (lf 999917878962176150) (lf 3211559) (lf 117661166649416)) (node (lf 8412526040113757855876) (lf 9445746397716005126304) (lf 3375473) (lf 8412526040113757855876))) (node (node (lf 11074117765) (lf 103915996946589) (lf 1067481769849749676) (lf 125354526933016)) (node (lf 29139004465157) (lf 14027432133) (lf 1153060609606779068) (lf 136351522422836)) (node (lf 6936696433977169445004) (lf 104576584825608357357961242) (lf 3342663) (lf 16643981391)) (node (lf 8560118005452542083208) (lf 13134568226422340206628) (lf 3506553) (lf 8560118005452542083208))) (node (node (lf 1188989884648439812) (lf 46734143692805) (lf 1007667) (lf 123155772080156)) (node (lf 1252047976952643590) (lf 1958095) (lf 3326211) (lf 1597626)) (node (lf 1008894837821505688) (lf 68725987057693) (lf 3408215) (lf 126458870415456)) (node (lf 8707709974640019669132) (lf 1071984270166999238) (lf 3539327) (lf 8707709974640019669132))) (node (node (lf 95118293082253) (lf 8486430125394151096454) (lf 206716307161192) (lf 15033761888)) (node (lf 101715094462613) (lf 981902380672499858) (lf 3227925) (lf 1597524)) (node (lf 55528894275589) (lf 6510338135) (lf 3539297) (lf 55528894275589)) (node (lf 101167217803412) (lf 128108608659657) (lf 13422362631) (lf 101167217803412)))) (node (node (node (lf 1089541) (lf 1116994424494424216) (lf 7315742821) (lf 11543969816)) (node (lf 10403111059) (lf 1925327) (lf 16846250171) (lf 12215287860)) (node (lf 981886983952621714) (lf 123709622509769) (lf 3391797) (lf 136352864600136)) (node (lf 127004935774371) (lf 7181475939) (lf 3482023) (lf 127004935774371))) (node (node (lf 13221798021) (lf 565315) (lf 909415) (lf 11275567132)) (node (lf 86321931657363) (lf 15906611405) (lf 974943) (lf 1597622)) (node (lf 8117414157133615890572) (lf 14967070875) (lf 3457353) (lf 14362001492)) (node (lf 19998793762) (lf 1062977070778040516) (lf 3375485) (lf 19998793762))) (node (node (lf 92919001325701) (lf 112713432342661) (lf 13651140118577370775602) (lf 138548935098396)) (node (lf 118209782161559) (lf 123709085556937) (lf 3514795) (lf 1523796)) (node (lf 1335331) (lf 139103322218715) (lf 3359067) (lf 136354743648356)) (node (lf 16040452263) (lf 1071983720075411622) (lf 10470088732) (lf 16040452263))) (node (node (lf 918828891648401540) (lf 40136939708425) (lf 25233924200) (lf 16912810108)) (node (lf 119307280507017) (lf 1531274456545771540) (lf 3326231) (lf 15033983072)) (node (lf 125905424130211) (lf 123710025162911) (lf 3457381) (lf 125905424130211)) (node (lf 101167352037526) (lf 128108608430249) (lf 688135) (lf 101167352037526)))) (node (node (node (lf 4630585349) (lf 1126003273486385306) (lf 8389501005) (lf 10201096216)) (node (lf 29138736029715) (lf 1053962173398220994) (lf 208915598884972) (lf 109963242962996)) (node (lf 1279072873654468620) (lf 136903762043033) (lf 3350935) (lf 14362001487)) (node (lf 127005875298467) (lf 15772459235) (lf 3391859) (lf 127005875298467))) (node (node (lf 319495) (lf 1614019) (lf 909421) (lf 12483526684)) (node (lf 99516339658901) (lf 1695823) (lf 17249042680) (lf 1491028)) (node (lf 14966579355) (lf 68725987057755) (lf 3342667) (lf 16643981396)) (node (lf 129205167022243) (lf 1062977070777794724) (lf 3473789) (lf 129205167022243))) (node (node (lf 110511187435657) (lf 1026932878448541828) (lf 16779067602) (lf 1523880)) (node (lf 7895918115861830975622) (lf 1728595) (lf 3227913) (lf 15436562534)) (node (lf 11208532131) (lf 123709890863261) (lf 3318163) (lf 138555109113976)) (node (lf 169328347856932) (lf 57731273498697) (lf 1409159) (lf 169328347856932))) (node (node (lf 1433759) (lf 12101532530700077006856) (lf 140754200363224) (lf 1409091)) (node (lf 6789122479188201341064) (lf 1761367) (lf 3473689) (lf 15436636262)) (node (lf 95119098552453) (lf 193520556818524) (lf 3424615) (lf 95119098552453)) (node (lf 101167352037526) (lf 136904835670185) (lf 15033171975) (lf 101167352037526))))) (node (node (node (node (lf 1335429) (lf 101717107875993) (lf 109412288176133265261609002) (lf 15436144742)) (node (lf 14026940553) (lf 8560262142083443769480) (lf 1024123) (lf 1409108)) (node (lf 7969822190145161560200) (lf 12618104422856248573974) (lf 3440925) (lf 13422420040)) (node (lf 99517413499013) (lf 141302345441441) (lf 3391851) (lf 99517413499013))) (node (node (lf 9463472261) (lf 103916399599773) (lf 139104127590573) (lf 10201235480)) (node (lf 46731190542357) (lf 6241755205) (lf 139104127525053) (lf 123157382692916)) (node (lf 121506572230805) (lf 1117015867454570696) (lf 3211591) (lf 15302516836)) (node (lf 128105521160357) (lf 1876069) (lf 3424633) (lf 128105521160357))) (node (node (lf 1630343) (lf 46734412161093) (lf 974899) (lf 13892812828)) (node (lf 1237015) (lf 1712335) (lf 3227907) (lf 16644489336)) (node (lf 123705863938201) (lf 68725987057749) (lf 3490133) (lf 136353804124246)) (node (lf 846771849111306380) (lf 108203214755541699262988326) (lf 3441023) (lf 846771849111306380))) (node (node (lf 147339658502148) (lf 98531217821735768159698950) (lf 974935) (lf 1695912)) (node (lf 1261021641035644936) (lf 5839151123) (lf 3244303) (lf 1695811)) (node (lf 1017906985415508131) (lf 1826911) (lf 3473761) (lf 1017906985415508131)) (node (lf 101716973625493) (lf 7047258185) (lf 1523719) (lf 101716973625493)))) (node (node (node (lf 1597587) (lf 136901614280873) (lf 16040943787) (lf 16912539772)) (node (lf 3422740499) (lf 1794253) (lf 16980599019) (lf 15436447846)) (node (lf 102814874558611) (lf 972895731106496662) (lf 3227943) (lf 123158724870216)) (node (lf 1368103) (lf 9445746396616225063072) (lf 3408241) (lf 1368103))) (node (node (lf 13221601413) (lf 139100905971885) (lf 1957999) (lf 126454038577176)) (node (lf 46732801187861) (lf 15906513101) (lf 1139548160517701820) (lf 138550545711156)) (node (lf 8117414157133615939732) (lf 14832853203) (lf 3375433) (lf 16644694136)) (node (lf 1044936279962468488) (lf 13134550210374361710628) (lf 3539321) (lf 1044936279962468488))) (node (node (lf 84122371432581) (lf 55531042086981) (lf 811091) (lf 125354795368476)) (node (lf 100615582834835) (lf 1712209) (lf 3350935) (lf 13423296584)) (node (lf 1008894837821505680) (lf 68725718556749) (lf 3424599) (lf 136354475212896)) (node (lf 1062952877763625100) (lf 1071984270166999206) (lf 10200743943) (lf 1062952877763625100))) (node (node (lf 95118293049477) (lf 8486466157489704943750) (lf 206716307161192) (lf 15302197348)) (node (lf 119307280507029) (lf 51132995624981) (lf 3211543) (lf 14362001475)) (node (lf 1315106069256880132) (lf 6376087639) (lf 3375461) (lf 1315106069256880132)) (node (lf 103366241058964) (lf 128108608659625) (lf 13422878792) (lf 103366241058964)))) (node (node (node (lf 872488965) (lf 103366643761306) (lf 8389501035) (lf 98966247473176)) (node (lf 14161240211) (lf 1794243) (lf 16846119099) (lf 12483723316)) (node (lf 1286173) (lf 136904298930391) (lf 3424565) (lf 138551887888456)) (node (lf 100617059377319) (lf 7181492323) (lf 3506545) (lf 100617059377319))) (node (node (lf 7231862348606289805445) (lf 581699) (lf 7449960551) (lf 11544002588)) (node (lf 99516071190675) (lf 14832738445) (lf 909407) (lf 13423263816)) (node (lf 10805829787) (lf 14698569883) (lf 3490121) (lf 15033172052)) (node (lf 102816082665643) (lf 1062977070778040484) (lf 3391869) (lf 102816082665643))) (node (node (lf 110511187370117) (lf 125907571875973) (lf 2056419) (lf 1409192)) (node (lf 118209782145171) (lf 123709085524113) (lf 3547567) (lf 14362820694)) (node (lf 2617548835) (lf 123709890977949) (lf 3440987) (lf 138553766936676)) (node (lf 3557187619) (lf 1908841) (lf 1376263) (lf 3557187619))) (node (node (lf 18120032262) (lf 44535120453641) (lf 141303956185305) (lf 12081004596)) (node (lf 119309428007061) (lf 1531270608053633044) (lf 3375385) (lf 15301640259)) (node (lf 99517413499043) (lf 1008928926708908190) (lf 3506533) (lf 99517413499043)) (node (lf 12349530278) (lf 136904835899593) (lf 1106004) (lf 12349530278)))) (node (node (node (lf 2483134469) (lf 137451504222362) (lf 139104127639781) (lf 13087473688)) (node (lf 46730922074131) (lf 1679437) (lf 208915598884956) (lf 12080242740)) (node (lf 10478164980977407000588) (lf 136904298930377) (lf 3547567) (lf 14362992726)) (node (lf 127005875364007) (lf 15369789603) (lf 3473779) (lf 127005875364007))) (node (node (lf 581639) (lf 1630403) (lf 1657385143260479568) (lf 10469531676)) (node (lf 99516071190661) (lf 663631) (lf 17249042656) (lf 14362787926)) (node (lf 88521357631641) (lf 53332555816989) (lf 3375445) (lf 16912449620)) (node (lf 1053937981860438178) (lf 1892455) (lf 3506557) (lf 1053937981860438178))) (node (node (lf 110512261243017) (lf 1630279) (lf 991351) (lf 1376323)) (node (lf 7896026205551422750854) (lf 5839167571) (lf 3178765) (lf 16644522104)) (node (lf 11476967587) (lf 139103322218653) (lf 3342687) (lf 11476967587)) (node (lf 169328347856916) (lf 8121032807) (lf 12080021511) (lf 169328347856916))) (node (node (lf 1695903) (lf 128106595147913) (lf 140754200363192) (lf 1597612)) (node (lf 7969714099905612644488) (lf 52232641372183) (lf 3490073) (lf 16643981379)) (node (lf 125905692598437) (lf 193520556818512) (lf 3457383) (lf 125905692598437)) (node (lf 12282282134) (lf 1049465172316979368) (lf 15033491552) (lf 12282282134))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13601c804c84cf00fc1334265807e0992131c03f04c5033601d80cc84b708f412d40638082018a030c04100c10b6e16382da85b30b1c16c40dd8086037206fc04301bd036e02180da834301140d0437785960dda176c24105d9096611e825888730b3421c43a584860e92137c23f04dd09ae11f826a84db08fc1364127824e208209ec2cb02791e460218790917310d41c983c4916f1b741f186ce916b05fc36d48b384d20f32274c4e900ed204e000881309dd145e1a98516898b13140004215842a07da2cdc5c50b3520460dc82188b4f125410c45418b4e121c408451f81b207e228dc5af0b4a147c2dc851b0a82217642e81de856f0ad415b81ca9163127c2a381e290b7216c24f48af802a131a456c043008a07d2455c2270f5f12540dd821888c311843d748a986de1e9a139c37b04e60c02453c17f0779145e0578516914b121c24f458b84d20c42274c58b09d10cc619883330435228e36c836d0dad2286036812c913f02ac308425d847a09723dbc2df0f6e11c244ec2450779226e037817d0399226616f82f48fc307e40fb80d30fc1225e1ef83e90e251e2633087890c69225633183e30ce1224e0c685a291230b7c18245178a2e077a447c48708be22362db849e8a2f145c408c811093d222e0b881b9038d22260dc8166910f01b40a28134898716c426180008a471684291488588c60f942364883818e0c1226ec5a109b91ede3db82f28a9f0f8413082790602063429744d386fa134c2a74881825e04b419782b706c521fe187831105d20dda43ec20f03e121ee2bc85b490f3077c43bc78505e914f623885a50b721504057885d0ed50a2e29e828a90eb083c2414873844207ba438c4bf090121be10281f890db03ac28ac51503bd1f6e20984ae8b6f1f6c2db47c185a611d43e085a690d702ac075486985be092c17b88678f960eaa432c22303d1218e19283fd00be0a123b9c39707321dca430c34705e9217e0c781fa9097092c425485d88a60bd242dc80505e91f4618b84808b7f09841e345758fa215d227fc5bf09fd140620c849c89f716a427d44d789ae1402272c4e500ed2166130882387260f0a239c82308e5215e1f8847c90ab0c7c2404853885620a2428c0c703f1213e16983808a7714ec145484d8f7620ea425c3930755206e24784571035212622c884781aa0c3a422c24b07ce0ec2421c20903f12106057883f869220ea41ec24b0f7d20ee12582fa907303540fc483787ee11f241ac20b06461202419c0d51063081c0fc482f81560bda3b5c76b08e10e3e190838e905b064c0fb482b8ed611d2414c073039d209e23a80e50eeb16b42b584fe873b115c1ce877509511e0611481bb0399050e0a18780904b03540fd43ed873609a41f683d082a70fc40a9476b8ed6077a411c76b03b9152e05581e2831b17142a5418b8316001c0c648218126207e1998112903b0f9420c876e90370f341e881d508710dce1b982e9061520660cc83d0902f117c237481581aa0e22409c5b3098920462d485ba866b102421c81d30431054e134838908b60f420a6c14d00f2054a09ec13d066a0dda407c2df0605203605581df1017114c17b4809872611941e2480788be11c2402c5bb0a8716a42a1414f8272053a401c43709712006226849e8fff1fec04087fd821a086a3fdc1b704311fe6170834105f11fde21a843e8a7314e414547f5890e12723f9c18303d91fc611881ea89a313442a082f68fdf130425647ed83720872283c507023104de09b821a8fd708ac25647e9832e07d2242c21307fa1212283c7710a0d1f9e05c81ea871f0b541c747e5835e05740d847e3868e0e023f0c197010112161928484835b05d40d647df87360ed23eec427076d14162dc85048fb713442d284708fb305ec11781e88faf0c8c3d947d586420c6c39b87bf0e8114ae279858b0a551f4e21a83c4871309a4187414f8712053a3e8c5950b791f3e00987cd847a08fc14247cb8aea16542a247c9832607d22dfc56b0b7d1f1e16382c9050d142626b85088f8b163c2b8c5b90ae11f0e0b981e8855b0a1c14282ad04b91f061c084d389a615923dfc2df05ed1ef605b81ea8f770e043cfc79f0a811ee621384aa8a2316cc28847b78eee1692376c6ed00251ed634e81830e211ece25d84848f630c9439e47af87be11ba3d6c5f70e3602022b9c5a90ae51b3636685e900251eae192831b0e8d1ea61f5847c8f4f01dc14584e50b6614e23d2c3eb08fd15a62b585688f470df43d0c5b70f3f16e42b1479d8efa163a2bec5a90af91e6e1fc83b68f330d241be45c38b8a170a3cbc49308b91e562d485a68f270e6c1f783ce8f2304ec04a80da8f1f06640fb478d8b8e1e2e2d4854e8f130d741ab829c8f0f135c28d45158a2a16e427c478589aa14623c1c353093d1e060a580808b37166c22a44d980ee013427185b109b11dfe03681ce89d714b4267c077099e13aa2a3c7710b75135626a85468efb16e42db477b840a11fa2bcc5c50af113260008077098a16cc27244c78002132426347798b2a15d23bbc5b90a811dd61aa835b05391dce000828b098e168429d477189a6145a3b7c49d08de1db62db85b90b491dae2d287698b7214523b3c149028202023b2c6cf0db61b5412582f285330a640094369867e0da41be476387be1b123b0c3e507be1d4a3afc3e50d85) (ReplayFast.packedGroup 6 0x257c2548491091e1a6c14f896705ee20bc04d81ed0d2d259e12584bb0fa21b5c16f83d70bce1b2c368896712d3258c36e49678a8a1de429f8579031a119c1c9826107560c041e184031151257e36784bb0fa21b5c1eb86db06be18f40538963127a1b724acc1e512c1233618f847c83cb256432e41a78976257c4ae86db034e24b423f847d0dae0c8c18f82df0c361b3c12581e4834f05a436d84bb034e1f4424086d706460c7c16f861b0d9e092c4b3863d046223324b3c7d10dae0b7c4b380a705ed259e1eb85450ef2258c36e8393075e092c4b2c8550d9d258e1f9865c92c312ec23f41a7834e19724afc6d3095612c4248848f06b61a6a0f2c16903ca2336466869692bb12ec32e83f912b711fc4acc2090d612336466854a92af09843c648c5860623140724955897624b24a9c201105925462a985808fe7083c3f9494f8da6253c248848f12921a6c1ad84b0929f12b42558355129125360c081730d99252e29a856692931b4c20f84250d35251e1cd83d090eb0ff443a47858f0a077a4a2c20f127524fe0e8893e928705b40f04941821e086a49fc163037d24f6125839308d2098443487bf0a7e15142bc8535078610ec13c493b82f608840f449398ed21ddc4064937840a1b2249ac20303f524ce06484c88b7b1de42de849c9263119c1b684b88f3b12743ce843e925f0bec46982470f4d24b618b847c92570fdc18f88be925318dc3f3856a922f19440608916924f18ec06085a0924b03042ae492381ae0bac1c44921845a02e40f74919868e246424d491f840a07b248ec77d093d246e1a9888e923316ec2a182fa911b0d1c44649178ca202e42ca491585c60bda489c6db07da1b3a488c34d0c91243e06080b90b7124361ca83aa9217063c0fb49098c9a02e40608012920f0d3c20e849a920b0afc161837a92071a0c2ed867d0f4d240622f876a886310c41e148d5831a0c12127c8d5049e106c29c48ff883610541d4828b099a0b8c04f82f691fb1ccc0088009001e16ca2eac71b0ba923ee231880e91f317bc29d48f78172030436648f5817203042d848f386760df201cc03b007203a2478c24104861172477c2bf05860dfa476c2d1068a0dea153c2f5054e0bda475c025098a1432472c8e506e123a611c823505ed239e21384ae91cb0b8419582f491c70de426044e385c20cec1b584e291c30b1416184b8849f23541d8824f0a71237e122803691bb199c0048011001e161a46dc2d310991ffe18f87fe91b307ac0ae8031017216ca46bc43508ca12e246ac415072a0eb2469c2e106760bd2468c4670e8d233e247841f095d175600485d48cff002433f48cd8a32135441740e7807600e4073437784661ad2187c377061d232e2f784ca8df31a8437c48c981220372463c6bb0022002400785a0918b063427b437781b20ddc18548c3814e0d2417a48c187360fac1db48bf840a120a45ec45708b20f440f9830e917708140f441d5879a0f440ea84388f1b12e43c68300906f0cec1a2828a90430c643ffc3f109051dfe265852904c91c161c983c68dd30c6441b469b80121a6a330c0090cc11b9639786e90dc91c061b587a68dfb0b8c17a46f98022003c004859e8d6b1b4c35a46f58156077a378c379097d1ad637486b48ddb0b443d346e9895a12c4247849108560022178c27d05e20e02372c4ad0962123c248842b0cc11ad625684b1091e1244215869b8022003c366467f8022003c2c945d580221752330c011001e16a2133c2c109d6099a320c6650cbe132230fc6f30e4217f42644607882e1e9a301c2270efd17ee0dc85a7002117de3d7800e8bdf075c0ec84c6842f043410b45eb80a2022a2eec4190cdd176638d81b9037600242eac00f0b7117460db81b90a3a02022e2c2270ffd004e2ff80128b67183c2d945b18ba216c22d4c60b0b5116862f285a08b3f17842cf45b98bee1bb22cec5fb0b39165630385948b2717542c945898c0616222c3c5d90b0d15ae2ee856a8abb17bc2ae429d8be60a7211fc047047d09be164826e84d70b24135426d859209b228ec5f30a39099e160826684cb0b0413242638582098a133c23704cd099611b826484c708dc131429d8bd60a72008c01105390026004829c801f003c14e40138dea004a2d9c705002516c630f80128b531c0400945a18d6a004a2cfc69b0025167637880128b2b1bf400945938c82004a2c4c6f90025161e33080128ad719fc009455d8dca004a28ec6e900250a5e14b8012847f08fc00942418482004a11ec23d0025090e1218012899b147426644f58a3a13d2000c55d0001143e2d0850e89e3168427844ed8b4213b2294c5a10a5114e62d98538898b16cc26244e18b66138203bc5b100ed14ce2d485328aaf16e42ab44e78b72139a2a9c56b0aa514de2b585368aab16542aa45858b2a164a2bfc5950afd14d62ca8534880f171420344e38b8a138a22ac59f08a9155e2ce8454880f161420345558b12101a273c587080d0cb62ab832c89c71554196407789c601da265c4e700ed00062658000899b133400047e184021e3a3e6c2070fc1153e234854e8ee708ec3b947c187d21f0219ac2cd06690ab63e682ac89b300e426c439d84860e723c4c46308e11e06333878882a70c640a9414f88461e02044c089029d064601e8190819700ec0654253846a094a1b8c2c306e1)) (q (ReplayFast.packedGroup 6 0x18f2411c3d702b61b841f983f90dba166436d436f85ca0dbc233843512ad122620b84889013181c3d38489891212723f8c4330f4d1f8e16f80ab10c11e863d1849e8f3f0e8421c4701841207da1d6c3d907591bc61f983d28ddb063c1e445678ace1b5a2e5c8550ac5172618c859787fa120a2b3c5670b92165c36c45c98b921b6c2b3857502b61b8418c86cf0daa0b4c1a387e30cba158c3bb877d0942127c209844b0cf60bcc0bf889c8b93159c0ad86e10832172436c857506321b3c36a82d3068e1f8c3d084a08b93159c2cbc3170aeb12a4241456792ce1b3c36a83d702b61b8432e83f307f21b7436d84190fea15d442544558416159c10584550646120c4b386cf07ae056c37085970dba25942ccc4190a9e21ec3fa459788aa082c19189630905163604680ca8b0b0f642328435104515b61ec88b88acf20e436b454f88ce10d442c453382b61bc222ac15b097d027604e842f9196077a04ec09d09910dde1a688a4865306740ff4309895e115c1db42ef873e0ee41db842504b50796169837e82b707940ad42678a3e21fa124c39b0522107c0d3c8c10a9e0ed20adc2ef04ce056c1bb824908ee069c194830911450ca60d386d912be1b542b1877702b60ddc1248477034e1b6418486d705be115415386cf01360c9430d88c3015618f43f8869686130c6436783e707c21b6c36e865d07360c22177c15b06ee092423b81a70db20ca41b582ef0a6615842b1842f0eee1b5c18c86cf0daa0f9c1f0833b05c21b6c36e82f30736252412283b48a6724341bd442f85ca119c1b5818d0ace0c0a177c36b085e158447986d484cf09240d386d904ce1b3c18c86d711461b5423382ef086a14cc24589310b96154c4078567818e07e435845338bce1b2c36887a685df1b3c36a83190dae0b7c2f386cb0da214cc29d852904ca0bbc0c685610a6b1bb41bf453388ce122c219877f0f19099e0ad8377049211dc1f383e104ce1972251c4271295099e36e827104cd0c26358819903fb07f418483d084cf1b6c1cd85e904ce0f4413586b1049f0c240fe415b86ee092423b81a70db2056c1274455868a091c47682d18f3e0bca127c5e70d961b4412782d305a21b3c18c86d70daa0b7c217856106fa0cec22a846709d61e9c132848b08661e3222ac4670bce1b2c368843508aa172c2e485530afe203c35880c70f4e0e5c42f83c488ab10d4498848b0f4d10be16986cf06321b5c16885e70d961b440c685c305de13ac132843512620bc6245895c849f0dfc2b08565031a14cc127842f086a1b7417882670cb90bc61e783d30736097c36d82ef12b61b3a177c3190dae1b54233827d85be0c02133c1990d61093e1bf856d0ace16142b2853309ae15842bc86b10cba19ec1338049049e1b3c192861b0daa03a407580c7015621bc34b424f84fa093c36a4267835e06c40c7819902fe1b7440486da849f1974122824b049e1b6a0adc377049211dc0d388a3063a0c6430d86cf0daa056c122824b0db6099c36e839b076a252425182e908b9099e12586db048e091436886cb0bce069c36c859705a6119432e824f0b1a0bc42bc827507860e5c380424f887e104c453867a82b71b4436585e7034e1b641bb824911460c6436786d5063a186c23b859705a60dac133865d02b614d43bc827d009206c433d84e502d205fc12786da82b7197423282d30bce1b2c36885670702132c27283450a1e14e424583970d6222d413e804902b60f142bc858d087e10542cc81b082b713f40c7819103fa056c063845505de039245ac3970a5e14cc2bc8591078a10fc0c784150356166645a867a84f315e429742678da21b2c2f3859705a60db436e85990ace0e041a282670e0209e42998591087e104c20a865d0cf61b6c4a5c17f1181166629a826704f1165e169836d086a10cc1338701068a091c1c0894b04f10bc62cc85910b2e135c299856905e203aa124c48304921b3c4b3c3fd0cb90926241824912d1243619d86d48837023c06542498d62069c24183d70db2179c36586d1086a119420d86d503ee063c32e83f90db609241c9824b0e020f1420a857b0ae2243220dc465086a0b4c1eb85e70d961b4420d84b9091612343d3824912cb1b6c1fc865c92bf23b436a441b8b9615a41bf424985a60e4c20d82490fee1f141d5495d891a1e9a4adc27904961b524acc44f078521a61d0845c8a9f00d412d4377834e1b6432e88690d9e0b4c0f2894f08fe120436e83f90db60ddc30d831d0daa1b5c12582df12b2153a1bbc65d03ca19ec1bb87d90d2d0dde1bb86d492b3069c1b686d886ef069c36c865d03ca11fc1fc86db10d21b3c169867b049624e42b1838106720d241bb863c8a2b1454072494f87e611fa434c65d07fa256a42ac77705e9213605281e28f970f0c2c0857d0aa6171c18086b5889624c234dc0a7069221320d3c1a712b112a6104865c894f0f7425441a7834e104c25d83d703ca1f4436b86d5094e253c36d89630dba2594254c39305be1a6c125833907561f2c17944a792d2069c25386d5097607943e886d707ae104c42a86cf0d3612a436d469b84c211a416f8393049621a41d5856f0aee063429b8305060209e413d8367059e038c1c583230c3512a6213867a853f1ad433d41a78daa25740d381e512b212ec36d86d30fa21b5c16f848106460c7c30d86cf0496) (ReplayFast.packedGroup 6 0x72c10b89830932262c078826907aa0cd422c8815042903c615b81b9044e085c0ce800d065207dc07880dc856f089c14881b9131a0adc2fd498d844e001c0dc83a3033a059c0bb8889001a04d406280ed833a0ca407681f6931700341f883d104d21ad4194820b01b9262623386a4930f082c4124983844e0a440dc88891116072c4c186749027204c2c6498589260862444c291044e01cc2fd476d832a2222210c76d102d07363aa84190eb905e60bc8421039926061f3866e884310844c049838856108c0084981885200424bfc66d0cc619ac3c6867092fb19bc33a83ad0ce125ee18e832504d5250e107894e810712ac15a84ac80eb04bc099808300e920063b4877d1002077a3f6c0ad0bdd0a461138111092e1fb20f0c0ab12860a440f0497981560bd204fc09f0df925de24988cf095e1094463497580de073a4b9c1b7038d169e24b81110435102e20585a692e301a409a44f389d213cc066496f86a60b7c42d4949817a25224b2c7e70f8621f42d94889874605c444447b788b60ed2231c4630f6d093e1f9824e925f083c25048f785920b341e947a3868e121c24f836d0f451fc647b892e8a6f23bc265446988d214da162c2c50fe124ce01d893291530b0c454440988d21022141c185050512361ec896485df001c177436f891a0dba49ec3e1127925b6103882c8c83175c320481586362052127c209049d21ee1f7887a8a9f0f642a7484b87ba212a4b5c2090f95256e104878e89c7123427148f5817a23d2330c72f0cc122de45b86de914f01144534861892a2182137c04704dd09b6023826c8dbf056c36f443185c20b8c26684308aef058c0d044318a5a0a2c13184308a6f098416f839307ba092c1d7856f0aee063429b84d5060a09ec17b80c70092026c0814959817e06040f640b383760872044c05f020e0a1c04481028047008c05942bb8d3a1e3435241c18e221e343a1412586160c4422d84590f2222cc4ad81d4805301ac0028035005207040e2821b01160aec0928112928f0f841308409831a15e44ac830485070fec12b828305b60ef21e6c19906d70fbc4a3429182d60daa0d3c39b079a07541488409034d09ae023826a832f065c0fb41e58ad20792460c4190d86104c460817f0cf11e361f084350f191c161ee8704922f247c48c891686270bac06b8312849f093c2414969844e043c09945bf87ba0e4c2df4967890e12e2030c0610fc92596053893c92c702e40f6495f92a20c124aec05102fa06c24adc40f043d0a0e02c82570505255e20983b49173025445c494d83ee15e40c788fc8f67109c0df42db855e0b6a2e5c3490b9510ee18f87b286f70d1c1b684870b7615942e3849b06f610ec498494b85be246243ec0c110f9252611181ea9233029c1a9885a922708940ad490d8926089410d487d830221f247fc33909590976159825c8aa7242c2a943ad883209341d6455388ce21442a943ad88320e4c1d645cb8b960df22c0c419090e160235ac4830d6a11fa2c0c49b08ca160235ac31f097d160621a857d8b6a15e447e455386da10d447e85810afa154c2e386b5060523f61c983d9078923de11c823505f123ce11286de917304ec06e48b5833a07ea453c3cb04d9227600381a08f4302bc05286268de30d343d0424f8332093c378487b873606140ba823f07a119fe323867e903712c4257847710350b46168837a8f970fcc241478d84c2119c1b687cb0892113c3c648778e5e107c212866090c3124c24b88fc90b30bdc22783aa86d70ea447f82e105ed0cfe19f836b06f92156169837a8edb1db43fa4823869214f209cc1070272040a23ac15b08ea1b7a40cc1910a1e132a3f1c199040e07da3b2c16b02da17bc26280a103bd1c0638081990cb91c060ad86df07d20f9448946078efa0d1c45245e982d607722ccc41d0c0d15d61a3837c82b7056c3584567845a07a2253c3f909050aae24f849d05560cf429d43b18af61ddc179439188320ec20b7c3eb0905056e32e83910d2e08140b7894f0dba1dec1fe86cf0a161b6c0ad86e108320f5c36a884b0ae616ec2bb84d50ade06341258481094e026c48f81a3129a07ec24e80c701ae110422586d704c20c12054c1e303ba02a42f743918daa05bc1c886db0cba142e10484a187f211fa22ac34709510e4622a815b0dc210641c886cf06320c9418f86d70c361b643f183470a8616ec250439182b61b8420c845504960e4418e83170c361b64055850b089624621c8c15b0dc210640b786d705be142c36c865d072214ce104894e8a17092c1f3827108320e9c1a387650a8a150c3bc85bb0756112424d44a9815612a42e085bb0f0e150c42e44a98156200424f86f5089621da253c15b0dc21efc17d86d7068e0c5c36c4455895205bc240424d8ae609321c8c4a70db909362dd87f482df05bc36789670a661b640b786cf063e15d20b7c56705fa17a4138826b0cba208c0b783e107ce1b7436d839b103105be2b3815b0dc2197441186d505be115430d85e70d96166434b83910fea17042dd87870a86152c37a882f03ae0764125824d00030004285816e8723119c0ad86e10826106433d86db02fe23041de83b70dba09141c8843504c224e42bd83c28b33159c0ad86e10cba1b5423384870fc21c0436e818f032610d4130859907921b6c2bd81830efa247c24f88f706a6))) (q (q (ReplayFast.packedGroup 6 0xdf4151837e80ff1d6428583fd0ea61c4c39d8027849620ba002c005004e1cbc232842c804f117c002c0050e5e049c23840058e360014399807f0e4612ec3338421129e1cac013807f0e46034400289610e6503460688625000a1ccc25d866707f20ff43938709091a24f432380ab06be1a8410781aa81a3001439984bb0cce0b1c1658213064603443eb894f07161c241fc872b06720984393871b0b0a092c16f83b080ff10b438d80270f1a1c2406886250d76199c10482df06da0bf403f855303f21c9c06388c9118a0cac05586a081b7082424140d18cce0ff41928174804f0014399866705920a4c03f82cb051a1c7c38d802704260c742e48481094e120c188830b0e1212ec393825907ae0fcc06884590e461cac16984350da6018420986850452204410d84af0a3a044c094829102fa015401b406190961f1421f40278e3e1c6c00287330cce0b3401386bb049e082439585c90e120184391807b89761f42030c3e1086a104c002873305a610fc2c7857110961c9c2138684804f1c7c33382c9059610bc013820908f6036a013c71f085e1aec34282cb05920c4c33380050e66172425d829300f606e41878477004e018428e4027800a1ccc333817d0362009c3698229039d06e600287330cce0a4c14684590da608a425781b9042e0d92217c625094210bc39144a18cce0b2416587d1062e082406d442f8cce10842e4842f0e1110862108666885f0b4c38d80050e66199c14684a10e4e1a6c32386d310c208ac255442d8e56129435d442184121aea15ec323052b12ec2404127857a1a8409386bb000a1ccc3338295051a08043ec86d310c2089425781e9030610b21eac2310765049e15e86a10da61a140028733044a0a34430866700fe05ec439812704350e1e26084aa857b0af400287330da608a434242bd8e36199c1c3871f0d7620cc31280ab0b4a1ddc2d787870dce17c415e86f502b3152c229815905ee009404e43878e360b7c002828d0da621842d287770b5e1e1c2d587330dce17c415e838705ea0a9c17b83390d0a2044473872707aa094428e89410432191c0d9834303be078c22684510bde0ea429d84330aa90f5600a85af0f0e1b9c2f882bd085d0e360ac81d9004a13221c3c6d3015e191c05180ab0b460634002828d10c2086431287330be20af434284cb07aa13c439180cb08f10dae0c780c703e90cae3f98666800b1aec1b5872b08ca10d433380050e4e10641ec87f5084216d439785790412242c47e400586d61cac23284350932199c00287f50b6a16ec3ca84610e5e08241fc850b094e07e435a84bf062e031c38489470e3d001633384130d0a05fc2c883bd071a001419584610e5e08242858387094d0cae24386e70be20af4195438d8932199c37385f1057a1c8c25f850b0e5e223c19e8598800b1264333807f051a0e343978209094e07e435a8323062e0374002825a8b23121c33386e70be20af41eb83f90e5e205c195c5a30b4a170c3be88d7093e0cac2cc436b8cce0b240cc84a506d623dc397872707ae126a252c66703320fcc47b438d89320b1c165846b097a0e3419c888e89371064210447986da203a1eac4930be601fc03d835f028e25041cf85d0879f1fb40f143b3817a0aca1cfc06f017604d21a6c44b11ad0cbe24984ae85df0b7c1b685ca81b7036c18541ab852a0a3411887e7096207a423f83b3035610b215cc24b08320bcc402849a81b70b2403f82cb06220bac06d42b7818e0c1a159c20303d50a462f9807f00f602ec05a81270ba2087212ec22503d509362f484c6842f05f44ba41c7869a223a0e0c17d0056073a0dcc5f300fe01ec28e85d102e207220d5c177030e14720cac201127505d602f87c682cf08040f4415186c20d640084087856e0654003407584ba0a04156808705b5001e249822b02a2071c00384af06720d841ac817500ea0a54350872b0e461c6c39388c70326059a0bac39f0499059e10485530e3e261c2e486250e1202ac46d40078456001c146829505261cac0b384a502ea124c0068811043210b40b283f905de117437482ec82cf124c11581510e460a4c14a828d095a231c146829502ea0b241658209032607040dc842702ce1c9c22d81ab0aa61c7a0d5c209061611dc0d541c183260824148842c82eb05d40b8842c82a312ec1af84ac800f124c115800700eb085c03a400781e208ac249828f01060d8425d84af0826109415c82b3055e001c22e81650431001e006800702a21724176415182a220b436141518d1e0f643438681109615cc2c8868b05a61fda09bc68b018b03143444007838e0824109847908f6001a062c78d0d0102163a981c10e95001e003800d018a0bb409a8133026e054409e8791010a0c44144826c80eb03c41158493038e001c006801102220d6410e84af00ea058c21682910426031215bc73301e21a4a0e3c223038d0a460ba83f9035509360ba879a832b0e8c0ca83f3079e23dc14884930456117419a824c84d70c7c18b826a85231db4349424d88b212bc19783610022085e0de8218842b0fc445941c7841e1f0a078c1790eda03c432d4179844e06e4444888b130612641488179038e072e0b4897c81e303c40dc8889044e072c2098291074606740b3876d02f205a44c1866f0cd2198c126884481e3089c0dc83a3033a059c0bb876d1112) (ReplayFast.packedGroup 6 0x111c32144a18e86111c327447d8cd619a431a844786da0fd2217c42f0cda10e421fc66b0f4619a221cc6750456056a217c66d0cd619a416583d38f4619d2165c20b02b622b41e9849301e2054c21780b5059510be036814501e2124c443812d06b20d8408782ed11e20e2c004442d816a02ec2d94425831a21444074421816a02ec2ce43d38926250412481f7043204441e9893e862702d405d85b88133033c087809906262202207c653081b1ab439e83f585be0e0a1e9c2ed07150f4618e8672879705a446581dc876311741d182dd009e01a446f82f287470e743fe8080873b067c0ff431381f207e2175c2eb01ae026409e831280ff0bac06b807f01310dd63e181eb06ea07a21c5c48f10d10e260178658870b00bc4c44383815e172a185c42b039d0a7600480110615014e14e8052805f117c0174375806216a21b9c4650eb50cae2338740862b119c3a4430f82fe1f72185c00f0b610b5611484aa82a318d40a88656859b02ec05a85a8859702ec47841ad832606b203ac18500d200da02ec05d00e90b1e02e808080eb0514083402f80ea1b1c1498287005e186418e865b04261f2a149c4650d890a1e23386be80eb00bc14380750c62119423382070eb21d1c0cc882480eb0a4c03a82c705930c8c4b580d50412172406d848104da0c441c28987034a0412163c32312d60a42149c209052601d418e828d81aa074c24183f307fa09b203ac02f05260a3403a802f04121f2c146429384121e3c14842878ce60a1c1498467107219aa151c3cb130d0a4e0178612852311942338744851b11943174287805e082c309428186b20d8446342698856180a133c35906c2198212ac42b0cc1093e20983b702fe1a42124c22b0435090e004800f0022167210bc23311cd085639b835f0c9107f6256842306b217520a8c35908462372002c00502a103c600280f082f300140bc41f3800a260a0eac0051035074e002826680130014004400f800a003a008c005002106e600287cc8357001443f41a7800a0e720a1c0050285054e00285c4810300140404129800a1d9a092c39b076d01fe09e830c80a700143d785f7001223c2022c0ab01c900be017845f0ce611943ac84670e8e1b1c09280530e2a01fc3ae8445088e011437a851909aa009c3aa83ef02a5049622f802f00fe1d743a784550e7901fe22f86df08be00bc33986c7008a11943ac84670e8e01fc0298715088a111c24986f50a3213544178027048a1d541f7839b0fbe1174174887680a706641fa8315124609a41b983d107420e8c33080530b5101fe017845f0e9e011409484c106721a4436f82290dc9016626088fe808b117c39e802f808a00bc03f86c8805f011401784670d7e1af4055831700b21b0203fc045005e119c35f83190d6e0c5c36086bd08ca1b1432d845f088a110c09483390cf21b7c25182290d860cbc1f3824b004e104c4334045805e119c23280450e8a0c5c39d874d0156016403f875a80b31114220805880ff1194022802f0e7619c422f8445088e049423b81a700fd04960028465008a00bc2338745062e1d3439d86710412117c09486df0d1e0ce41a4849304520cbc32888ad11ce108c0bc85c5074a257422e82eb11e101160178467008a0c5c4ad866a808b04940228209097e253a092c045088a110433686750cd202ac02c40758332082412783f3032e1e7c0fe404592b619b401784670cd60c64334812906720d2432e865703e618d4249822b11cd00be2338465088e011436286bf0cb61af41f9802f12aa1b2437a87710b7623043fa402f808a1af4055844508821b0401786c900b30d1c42d402f808a1af436084650d8a196c1f984670d7e117c0708445088604a419c83490dbe18ec249822b095e104c01786b70cf2128c36183e7035500be1158269024a04f40dc807500b20a14019802f026506e61cd88cf03a9011623280450ce21cec121820903720a543ad8419088e1fd42a386f48373001423280450e7602ac33882090486119c3a284450b921c4c136802704ce152406384d701c906ae013824b10cd01162328467037206ac022896b0cd2074c4b58669015606ac140867504aa19bc0a9c39b02a5074e3318445088e12ec3d4866f034e009a0d5c96b0cd219b40d58339025106ae4b5866d0cd2111422181ab07ae085c1f583f104aa009c12585450ef20eac2ee867503e619720d5c96b0cda19a42328467037211f424184bf0cba124c0e981f30736117417481aa83e7198c1698493088a110c3378981004e092c34d85450c6a1de411587db075506ae3348445088e092446e842503561eda0e9c269042a116c1d08389061607cc09e83d3043e074c21c421584d208540ea83d1081e07cc10f813d0b150a06223828707e60a02143c44708fa036c25d82818cea10640ef85470fe909561f983eb0cdd090e33887530412129a10bc3f307e2198a0dcc66b0e8a25ac35f41ab848a06aa0a9c445088e02ac37a85190ee213542dd82f70fea09144ab404587e224b41f8831709060c5c491815307e201120a9c005062e09a41b983f107a6054c1e8840d00860e8c121800900a7095416a8280808b001413488bd124601140ce819f03e623c42c58375070602040298286835720bc0d3c5490f0e1bd20bac3eb034d04a622289790a86159425a837c824f1a1c473873881a3)) (q (ReplayFast.packedGroup 6 0x94c0c883db078913b605d84ec860f081c3e440fd8e821d3c23885a50eee16bc3c385a30af217fc2fe86f30e42081c296805f0e6e03f416f87e9060e1934057853d0faa1dac0f182a70686009422885ef02d207d40d8853b031e0f5c21b83c4860f1464183452d8e821d3c23885a30af2081c38783e304c20c6c295c4b70dda07d2293c4c50a1a0642276c0b5002511ce0b981810b71113e0f683c182e606042ce43a1813607b218dc18d0af20c04227885f078d0c1e09f808085cf0c6c293873c85571e3438a402383ca045c01186ab0d3a1a941f1826108da224c183402388e2168c2d2818d0b861df417580230c0a1ca41d0875a804711c42d1818d05d616943be85c30a560c0c183845308960b9c160826109721c5c21b83c1055611cc41584ed004514ae38e87490bf2223c4b3834b067a14a621b87a68a4f0c6c001848b018e035439a873b06da11842d1818d0b860d361a6830285cb1bbc2fc812d02d206a40c78193078a16741cc88ae85770aec35541e585ca1c4c23881e50b590b9623885a30b5a06342e1856905d60a2c16e8303060e112c17282c1097210dc29a451d85e2200c3d3428b81a223bc2fc864b05e2133c19f84b9086e0a2a28cc05b028a03f2251c3d10eb510b61e8874883bb06f40ee88230f461aba193c3d108590c6e00183270916031c18d87590f560db4407818d0f1615842e3836d0c121bfc39684a28637002c193848b00060c6c06382c309ab1d141b688fb112611c2161c4610b4606342bc836309aa0db41618271040e10d41ef84cb03ee14a40c78263079113d60cb808089ab168c2d6818d0b8615a4175836311f61c74251c8d711da0bc2245c831001510fe05d86cc864f0c9c00543cf8d56208c328432790660c9a005c66d001610fc339831d0dbe122c1e7443f8cd2128c33a834709aa10fa271c9490c691356001831b112a150423644a380160f5431a84a30cd60db416f85cb0136134e15982250cb91326130834909a609f225ac0cf10dd128e1d8800a8917080c11281eb03d203bc49a815d079511e63c68746884b1e8c3ad400b8016000c339831d064a25fa16ac49305a910163b4877710b9100e3c684a2848712c4255835906c2123c12141638926058a1c3c78d0e15002e005866c85630ac40e3c649038e1cfa005c00b067719d41e8866885d708dc11c86ef06da0c02005c66d00160354063866b06da201c33485a3031a23ea005c00b0cd90ae6249822b02c703dc15c407182c60ae2005c071001611f432c42dd807600fc18341bd8d4a192c411873482a3124c07cc22b0fdd002e32e846b001603de1158493043206f400287ee8017124c11587fd08d6195c3fd81f90cae08ac249811701ee03e4005858700de04d41b08151070d07460fa81d104310b1e02082c68017002c08788a1010101c60fc86590cd2208c31a807106761972038c66906361964411863500e203dc001826d05d603e42c3865d05ba0ae219dc4930456058e0ff816304310ae60ff821903a20682001c00304061e3c33682b90676201a1d9c48706da1bc219dc2b907660cec00185a3031a101420180c70836223c1e8891088371d2423c873e8807100c0014405880603bc159822f044a19ea201c20303f10f2e10188ad044a124c15980b7017e23c219dc2b900060ecc1e5833a879f10fc33a43cb840606341e581f911461b5c36a80c711f50f2e10189488767000c1d8c20310710e8e05d859e8677168c40340038fc6000c33640a183b202843b540cb8452239a001c2b9077e038400182710636032c34c869f0d4a1a8c1b682df08e2168c2d6818d0ad209f447d826584ca149c29684f507460df4068833b0a710e8e2e1848b1262101420d859a8743223c3fa80998132259a065c0030cd20ae423885a3031a0c6c13883bf01c219ac1b6827d11f60994295808f8b1a032c047876a84fb0db413e438b85821dfa1b1c03b007e22442fc42b1904607761e88654825b0f3c0ee400380060ae408686390d461a741a487c0821b19a407dc8230c69026619e834b08061e9a001c6690572000c03883d10ce901c6115865c80070ae4235832701aa000c07b80b5017622d4366847100e21694303842c80e307ec24988ad033a23c2001c2b9076603e407d8003084a11ac19380d506520264235832701aa0e7423885af0f0e0f4435787030c1a1cc430785b3056202041d1810d10c201c409642b1802a01a409a812d06660d8c15883cb006d000e001865c85bb1244247800906c201c409a4003876603e415c846b064e03542498941065211c42d287770b5e1e1c2d184930cb2199432f85d70cc6161c0018015074601a409a812d06720d641b0810911ba138c20083a107160ec416e816905e6077412388f8884b1b841e8c48711190ece15c846b09690ae63f183d104060ae43a783b30ca613243d584250f6113261e882b9040612d641c832687a702dc05f85a887670f4410189490dbd0ae6192897b02ea0ecc18e820307a61d0438787370c9a1d2c16f84b503d6244c3a8848706a60ae225ac0b7017e03bc009819d12690f4e334831d094a12d41e9866a896b080c48981ea894b03bc43743b38766088c0ad43d18fc60f42217c8410a86159442743d187a219cc105842f094a1a9c35286a30c7210961b6834906fa10942b044a5885e11f433644a38e1a) (ReplayFast.packedGroup 6 0xfc407d847d08720b2a07dc20b01f503f610584830ce203dc335897f07ee154c33740fb81aa03d445381f481ef082c41c40f5841603ce06a81d281df124c07888ad11e103b606781f8805b00b433640d188ba0874023c33705d900b6339802d0006011c04d867101da080c05b80bd017e034431a866905de19aa076c6690cb200b43388047104618d405d80b501da161a068c0d503a622d411f409989461cea03fc3cf0e75011e023820309a619d423885a50efa19741bb84e2808f175c32f8665008e19ac1b687890b4616942e1877d00fe19d43fa8099114901fe023866b0cba124c32c87890b5a15a42d1818d06da197c332802d01c219a423e827d05be203c115826506da1e242d1818d0b5a15a402c82df04e6118a023c65d067619640018047021901e6110869280af10b439a40478456124c3fe80d500fe0ae40d5839d008e02040a280ff009e0ca411f402d8cda197401680790ce619a4016883900ae026c06883d50cd60bbc31a40d1805a20e402b88070b5a15a406886a506da1e6431c80bb016a03dc2cf40d1877e11f405d80b50b0e05e432b407d844a07a202bc02d00ae01e641c833b00c71cf43ae87a30e8d015e01680570cba097432c40578cba076c016883900ae018c3a3836d0819018e08b81db104606f438c85f50dd600fa02bc669000600b433988390926201c2d1818d0c6a19ac11587fd06da09f447d8261018e198c08181d1058d00b60168668807f0db43c485a30b5a170c2b480d106d2147201ac36d0f12223c2d1834b067a170c2948966805b19cc32e8203005a19641e888230cea18d405d80b501ee161a016c02d06da0b7c01a80c7060606342d184710ce500d6016836d040600d4207836d08e216b42b487990c6900d601687a3077e195c33a865d0466058a016c66b0406196401680fb0ce500b6001803f00f200b433983bf01aa0f4432e807d03fe06840f980f70d2500b600183bf00c600b402b807f01aa00d2016c02d00060efc031807f01aa03fc09f81450356011c04080ef01e61f3a077c6730cba0f4407784710b4615e42c2866e81df095c1de8289006e0abc095812310c2086a016c003077e018c03f80d5005a010402b80f501de08fa07ac0d5108e0904077c15d03fd00d60d580f5058d00b61df806300fe035410180ff027e05140d58673008e020423883d10b5a15a407a8035005a0a24167837f07020d9c19c830d08b6116417480ef0316054c3708115046604ca077c2db076901e61df80d504be21240d5831100fa04f40ff8577043e197201fc003077e018c06a83d701de09fc42481ab062201f409e81ff0aee087c01f80790b4611d203cc3d700f100fe1388263058200fc27540ef8006035407f813f01dd03d611f80f3833607fa077c1ab04be0f5c03c85a301dd01e621a807881df11b4339407983fe15e4376406381aa09b40d5807d00f204fc07f81ff113a018a005c27904f5001e0b881a8800703f4003800b040e000c3a680ef03f1010e16f83f900861d2c2bd824b09a103be18e8741064a1c3c1308737040e031c06780f5112215442bf80430fca06bc0d88013031e06142df874a80870fe42a7874a800f03f40058003000e010c252891f01de05cc0c084b50b2903be48f8183064a0c74103847680870c741038043016e02fc07787c90b39010e18e891f096a0f02003c0fd0016081c001800701de1f2418e80430d561cec3a282df06da0e0c32880bb016a1652021c325063a010c0348403099101a605d80b505cd010e04d8325063a1cd4352870d0842192c1a4884f080a158a003c48b01fa0c740058003000e1464192831d0992100c07a80cf064a0c741038043105a167429681b080870c741fc85270941001e24580f301a6033c02180c701fa0c9418e846b0016081c00180690e761c4c3a282df084a0db4181818d0ac21b7c0cb822b01022154003833912e21652034c48b01fa0c940058243070e0db407980d3019e010c063832508d6081c16f880f0a9a06343bb85610dbe065c040882d0f461e342f687070aba1c5c265801500d208ac29181350672154c476825305e511de2a980848487033c0218325063a081c39a8243105a11dc2ce452d82fa04da23bc2070372257409b42438e1a0f5c23b83f90e8604dc169843500c2104c20c87490466090a264c6a50d3a1a8c31c836d0991149e192831d0a4b1cd4386864b069210ba201c403070d1466355873b0e8a111c32844cd8b3e16742dc84470b25128635484a10e7110de2ce82e78f1a157207ec00b040e0b9c07e84cd019e03bc21b81ec899b03f4173800b040e133405b850d817e1f2400944cd85ce002c07e820703da05ec345443782e6060400940fd85ce1d3c001874d00161a9c23885a30b5e16940c687870eee03f406380d5019e03bc07a826f0e8210dc39b82df11f6133432680af01421dac0f187d503ae009430f44cd840e0a0c1eb83db0e9606b403a8012850711c42d18207050620b400942838af217f43798015096e12cc03a874b0726166c1e281d703b2149a03ac25700ea0a0a21bc7410e9e11c42d1870f07c6098421a840881fb1d3c23885a50eee16bc3c385a30af217f437987210e9a20cc3a080fd013614b413887d50e6e0b7c17a82a7060e13b432680a106861dac0f1845103ae009426384cd098a14ec292850d086e)))) (q (q (q (ReplayFast.packedGroup 6 0x8943e1825d12b202dc2d040c58c76031411887e702e606042d040c58c7608c40f440b38006196a04cc0a30df902360af8218811308443588493044a097410c81e9016e02fc042c15f0b4101fe249822b128101d608780b3001d01a634a8063842221c202bc493045606ec0e28281095d0126171887880870d9426080828083124c3f7403f8d6e05d43c686c4806b000c360403382d20eba016c42705a9001e0c381ee800b1b1c35e83d10d91000e001802d040e0014003887512d609b424080f5097e1f64062868a800f00b4003805b008206e2003c02d0fc6001a011c09b1079001e0118003005a081c00288ad106609bc07680070e961d3c01f874c800f09bc1038033000e0db4021875900ba1cec01a888480870db40778042807f00fc2304043840e1d543b0843508c207dc2d1818f0af2170c1e2844911ad001e138820700661d1c38e85f90dde1d1439a874307260f6c003844f08da192c04d80bf0b4616942d683490b3a15e43bb856905f6055417a83810542094421840358b5a1e542b4837b0f32010a011c26d000600b41038005006603cc011874f0e9a1cdc387874107c6098423685a3031a2244063850d0205008e001802d040e09b40798005006600d4042802306da154c39d871305be092c16982d106920d1c021c65107aa1d6a011c7470e8a0f6c1c98022806b081c0c181ed017e20b401a4033816e033c0814023840e1d1c39a870d049611b42d287770ae20ebc0b480070c960e8441f4007840e02f407d844e800b000c016800512d6081c25380070de617f4353874b0e9a015c3a080230092017c387873704c20f7407082df049611a413d816b02da14bc298818d0eee224417b808d1025008e001802d000a25ac00386a7040e1cdc01185970e1d008e4b580570e82081c3a684830086026c01180af0c99001e003802d040e001400180570b2e0aea003c003000a00b4019805f04da03d402a8007040e018c067882d0999018e10381fb034a120a019c007005a081c0028003094e015c1378063090a0ff4431808900660ab2031c02d040e001400184a7000e015c250852506da100c39d83f50ca1015e103828c800f00b4003805b005a081c456883101a613d201ac4370b29001e001802d040e00142cb8003005a001410388ad106600d406980fb032e02040a281070176001c02b882d0b29015e103882d00d1001e10387450842064c0038136806b081c07d826f02061f2405d84210b2a08f44318068800b00b43f18004804717fc10381390229001600286a7004619343a785fd0de61c8439b88070b4a1ddc2d78787015e1dac0f18453071a0bda011c003005a20cc13780050e821d343a786a70bfe1cdc16f8023006a015c03a874a80af017c10383db00ae13b40c980070d15015e02f820701f60a0a01ac003005a00143a7873700460b7c40385a30af20634103870f07c6098418280c70a55008e40385a3031a081c068880f0e1e031c02f8103060e13b2002c005005a008c4198062804700b43f18005020a008c0ee82b10d45008e0028105005a081c00180e1006a010402d805f0046031c3f48081027e04043e4807e806b0014082805701fa031c1b68099100e168c0c682eb11f6106c16e87190069008e02b836d00461354068810c81fb0014016820700061f2407e4115820e051427a410d8e2e0f4438540fd820601fe1938312800b00b43f1800480bb1d4c1fd8285035a095c2ca403f81fa168a002c02d040e001402e810502460db4207836d00fe0f6c3c485a3031a043416e82eb058200fc324885111f50416419802c80bb00b40958005040e22b4001883300ba1d643a380ef840e154a02ec20700be03ec40385a3031a04541b6805d0daa23ec06387c9087e040a02ec20700be03ec0cb849304561ff4040805d028a02ec08280ef018e23ec3434115840e017c3a287350dae065c249822b0ffa02040a28115020904ae0168207115a000c13680f3025600b4103800304da03cc45681330eb211e438a4133840e201c2d181330dae0db436e86cf116e09840864133840e065c249822b0ffa020402d814501f6041c05d882d11e100160168207115a000c0028133106609bc07687550ea61c9430086f70c9e00fc3a140ed80be081c1fd81ad050a095c07687ce826700b410388ad000609b4079812b8266081c09582ab0eb104ae1b6812a8267081c3a386a50e1a1d1438e85f90dde192c1f180a1100e168c2d785ad0af2170c3c38569051612dc0dc81f900b6033c17284ca825721440f24123837a1d1a002c02d040e22b4001800500be01d43aa875310661b6c0cb849304561ff40408145020a1ce408ac0c7058501d6103805f01f60fec0d687cf107202ec137807481f7033c05a8102800b00b4103800304da03cc00287430eaa1d4c388836d01a30f8c4038261021a168a002c02d000a05fc213823309820342002c003005a081c13680f30d1200143ac873b10a21352002c4c1000a1e343674005892608ac3f7808309560d6420f80050012003c17340c5818a1a3a068c7b90962115c247849106c20eec004825a805b19b4016820b0006120425f802d01f6056c006c20b079608942498839001a22ec0b0815f01a104360c682b7063503fe114867681fb10d44a640fb800600b407d820b10e103ee016820b00061264241865901fa) (ReplayFast.packedGroup 6 0x11c42d6856911de006203fc60900721dd423840598052016403f80ff02b501fe02c80290cb21a9c02880050d2a056c1048493043207e40cb882d043604ec04a88b905fa01fc16980530c72044c40f869b05360cbc3d986a880a7014c33b40598052016407f869680b300a435380510d5a1a7c2ef86970926016400cc8070b5e16b42b485a50eee135c1be809f0f820db426584f1019a03a4072801909b10366048886e80a30014014861700a218640ad820510de07dc112825d03d202440ae80310b61020e10281ea80a3001430b84c10c36124c112890d095612b4041833308160a72022c4930fd500a6022802900a21cfc35e84bf0cd2082428581f70e7214cc0c7841901b21cea022c0510052011425f87510d8219b428582090a661d2c0fb874d0832063c06cc4350afa1fd202ac7691002077c1a088f8808b00a40288055097e115436486750a160824299875703f207dc3ad80c7031e10d402288fd0afe13f202ac4bf000a18ac3198619068e184c28582090a6618b40fb862f031e1602028c055005201440ad82290d0d01ae0fc80c701c9014602a8005005203e40ad814d09261af410d868710221fec334820903f222e406b80d90b9216e43d6811300a201ac045828f05b103e601480f900a6056a07cc68700ab015407c868b04521b6207cc00500aa18ac01486c102b6124c10d8219021206cc34580530c9a02ac2fe86f30e42037427c80e50cda031c42140dd815614143b4840502321bd42a5833906860d4400f844d08a2075c0ec84af098e104c06e40a9884606ec0e4408787fa036a02ac029000a03e40ad8087045208ac05580fb09f2158c02a80e511de132c31b84f1015103ee0558405069218da043c02901f2056c0558005010e03f427c856300aa039447784cb018e13c405480fb0c7502a62238349015103f624980ab0ed21ddc20286f50a9602b4469833906920d14226845108a612bc2e98645043220bc20981b3004a17bc06ec0dd0a75021e01480f902b602ac04384f901ca031c029867903f2082432b40fb908618d2043c02902b6021c02985da810f00a407c80050eee02b404340dd8866139a043c15b010e014e249806301e222ac124811100a5021e0ad849312821ddc05584990d0619e426782190ffa195c0438209032e07e40df80dd0802172441b87f10d0103e6014800502b603e4114861481f318640ad84930436042430a87af01f218443d084470692046c31485050ac6213c30986210412172207cc49300c6044414e40a185e21e9c162839509cd018e1b0842b095d00a6002802900c6189c39b85f50dd61c6439e873f100e071c2d785a50f0e1df436a87f50142104c0b48687044e07244148603036e17643d684970ff9018e014800500c618ac37985fd0e9e1d44000c0ab0ed611c422981d703b216bc2d287870eee1df40f1882f0fea00941d4800080c703cc22a80ab0e0618343ae847100c60d1428d40f38c620f4431940b383321e4a014c0290e7a1d3c36f849301660ce41a480f90ca502ce00280290c621d3c39e80ab0c12101427c856301ca0df429b836d09e202a6066804983b20122014c005005218ac39086f30bfa1cdc020c0ab08e216bc2d287870eee05643b54029800a11c42d785a50f0e135c3bb8055015a00a419c80410c4e1c6436a80a102a21924052876b01d6075c00dc01b0139028605484ca80830014411834500c60104308406388e216943bb85af09ae1e1c2d1818d10d61bd402280f301f50106002861b04560102014c00508e216bc26b80550b5a15a42848905005202cc32480a1067e018a059c823113e146a014c4710b5a15a405986d5092608ac1c082cf04920444014868681670014238851b0156184c30d822b092602cc30a40fb88a6075c0ec882f003a131426184ef0a42094c13a827d019903ce22981d703b2009c4178251098a136c026404186720102014c4930ffa1fec3d6849903e622ac4a082190baa16e421580290c0502ce3f7849903e6124c1b0835900ea0a742d884230376226a056c239046a1bac417861c80ab00ec2fa80450b9d00d6051878500a90016002803480d3139426587650259018e1c084e900ee140c26f810b0236047405682a500cd001600180050d7900de18e8062800b02cc002803701e601a207ac5c90d7d01a6002803700d1026625f892e80d3000c36487a30d7e0c7404c806881e712fc2424099800602cc1a388a50b76150c04c85c10f0e084c25386c30d721acc2f186b7049620ec17980b108a609342654005806e000c00240df8d5e0f44356407f8d4a172434e40498146012202ac0a3122900de059800301e600dc01fc69501de056a01bc0030cf203cc059821300061af401f84a70d8600dc31d8349088e1afc2e4842f0d6d00de00180b301e600fc24c80f500fe00dc2d0808702b500de1198213094e015405d806f0272040c01b80df0b920c2c12c407f82fa05c42d0403f8d7a0c7435f836d05be0e0c31d80fb02b60c944bd831d0d7e08cc01f86b7093207cc03f85a100aa02ec037878d029e00dc362828104b210ac0ea40fb863a1afc16f836d070618ec0be81710b4203d603f815a81e7000c35e80b301e6000c36385e5093202cc411863b0cf208cc35881f300fe16840be80bb00de053c1408135110e04fc4b9808081e71a5435880ef841a)) (q (ReplayFast.packedGroup 6 0x41e00a801302b6041c18f8874820f2514107846b020e18544a487cb02161c4c08686c482171a0431b868d0d26121c3c184190265041e19186330c4218b424380bd827a05a408540158026005425d815b0cae124c11482d5017a108c256835511b903e61148680817b0d6c21584b080171a942a782610015013e02787a880a31844022c35f0089006631a8657045a033c07c80510031015e33c822d0b4e18ec111867901e2037c0c381e70b420146090896900e601d200ac67500a2005405e86590156199432f85d7090e041c1f5839b00ae0d3c1a0880907360fac2e085bb0f0e150c2a581690772091440641078bba19bc3fa85c10f0e1bd42a581d703b205b432040bd817a004a067c65701f221ca05ec4870cb6081404087ff027502060b780bd009f09ac0ba40158cca014400986130646197c2eb84870cb6082c45681f903ee034c067819f033a161c0408143002a013c2658107017e02ec32c86350bde145a097c0f1026a04bc037810f0b3d01e630b820500f207a209cc0c71121015e24f85c10b761e1c2a181e303be05a422983b9048a0be2028c67500a2175c32f86650ce2015c32c8139029710d424384cb029605342cc84e50a22202429c85b50b820e5c2038787036a075c37a414b81560d040a588b0829b0d3c254414b81560d0424f85c10b761e1c2a186f50ff2051601285ee8273184c105865a82430d5c1ae807580ea125400740df8c762484493887280a3196c02885d70cbe199433a867101be1964055810389520d3c1a081f9018e202427f80e481bf10d42438139093a16d42bc815b03ee063c47e866f01be195a05ec31f07ee120a028c01300a2184c338832309060fdc33181f9018e0354335890b020502de1ae813480a3014432c85d70cca19d4338866f12fa17740b587f50b6a15e440c856c80a3014448f80b70312195a05bc0510396247a028c01300a202dc4958662816f184c2eb86650cea19c433780bd017e02dc31a858706a6055440c858080a3004c13881210c2619d405e8635090e21bc0ad80df00a1048609083230c2504f61f381ed013604f209fc1f7018e063c081410b87ce042a09ec419049612742dd85430ae6216209dc6630cde17744c0824b021612740b485bb123e150c2b9809b10b104e62ee865701be056a09bc7bd003104ce2dd8573109504ae191896a824715e442f8704816b02d41d1412187fe120a08ec32302dd040619081430202041c06982c6822b0c8c253410d821a1e3c3ac410d90720c8c06d896b052a0f5c3a987450eb6121c086810b02d2247a086c09b017a25bc328410b849610642de8390820b08dc11d83c281a303441f18261096e11b420485a2820710d41f08090811b1d741e984930119030e30d863304ba0894249890d00620864049815f0b610246130889112a20f2203fc8ad0372016c0a5810680f321bc04181f7012200c403f80c280d7089403c405181aa1a2404d896e8057186c1108614803300640bd8173030215aa00cc657030e05dc2c340138032001431580290d4e004c33686d90d82089411182010ea219342438353014e127c2e084d700d5004e00c866d00521a9c36080130e9e0144015875080a3246c0284013840a22ec437808303ee00c4048815d002503f6249821b0f5e124c2f0811102a609a437c40fb8d92080433a40f38d62019604f867a80b307bc07c82010cf218ec0788921124d015e102865a803300a4015801900b2015c49b801902b600ac02b8675003200a402c80f30caa0d2403240f384462592032c057005619d4014801900b20014319860f0d92065c0fc81f7105a031c079814d0caa029c07284f709f213ec0c685050aca106c09083810a3e035c03282cf010217ac2d940f3844623640f440df844206240f4403b807613ca02bc019005200ac02c80df00ae15d41b6846b0dbe0d1c07986570d121724427868081e7088449d81e903d619ac32d803102ee07e406b858681bf0814107865a819b24ec3e1892880ff088c04188bb02ba23d202cc6af068e1a5425f86590412142c0fb86a9031e06642c086aa80af0d1c243891d0ac5006600280290056037c02c80cd00fe015c00c80b98d221b7c0ca86c680330d1c24384710b46170c470801880af1a4c02b86c90dc205ec1a48201044219540f880f1017203042d940cd8c6618c430a86190c36246c0bd82010442184404ac1f101e223d202cc005005603cc03f86750ce619941a3801880af01fc04a875c8087056c2498225121a010c10c402b80560164345866d013e1b02028c2010f8624240f5402b80b200ac112815b00b200ac0288231044a18f41a4822f00fe025434840438106024c07d402b8086014402c800502b6124c4868219027a015c08b80a70206024c07d80c30cf21e440c3802b037607a4082867902b6124c06684af08f610ac463833701f904161988365056a073a081c493010609740f786790f22057c0c381c50b4212ac04b847b01fb0bbc18686be80af124c10c890d00ae024c07d86791022249a07dc205117622b4018815f11e1015e041805703dd03e631a865701e202e40608586809b08d400e82c5048e013202bc67900ae18ea074c20104ba024c1ba404380860ce426080cd895a124c14f404380a201fc02c80950dbe1a443d78493121a1fbc19982670085027e10087d8812b) (ReplayFast.packedGroup 6 0x6ec2d4812900de1982027c00100c2246c02786b10d2e18f433d820102f6159a027c00100c211c42d1818d1236013c1ef83e507d2016434a86ab0d521a740cc83cd07da07fc12f81390d49016602c87630ebe19e43b6818301bd016610081950f1e1a3a027c00100c2016434c85df090e11c42d185c311c2013a037c06f016d016624384710b4a1df4483891b111e0d04043817b0442016449d408788e216943be84891205018600580b90d59008e2e7883306c500560118207006618e433b81470b4e25b445580b5002900ce09b81e88047185c3088615040205ec04a40018cea008c00584bd0016175c32f86730002197400586730cca197c2eb80130c26195c02783e90cc600cc31a8147044e22ac2d38781071e2372027c48708de1dbc2d285990efa0d0445240338016246c339402780e60b3409a40238cea002c33986591236195c0118487001619cc40e866e802b005409740238cba0624067401586ba1be2005c023002a002c00980270976142c0308271009e1b12013c027002a008c3ad895b0d91009e01980870046002c00a809107f21b141cd88c10fea17043c386f50a96114c0b480268123021c01980ab00460054104895b0e52181437d8102810f0054009800b004600cc03f86c50d2a083c040407f87f208244ad80510eb61aac3a2882d090e060c16f89168067004c00a800b004600cc362861904260202019c209022a02043174027876e0ee420982450fea201441740238026005400583f9004612ec013850b0cf1009e21381a7061d008e013802300fe00540098033063e021c08340338e2e1c1c2f686e30295009e00a80910046004c00a800b006604cc08a86208047005401180270412041c03f40278026002c00a83f900a2008c03f80db004e041e36486b90bc61acc0a540db8e9217e438e86ef0295008e00a80910026002c00a83f900a2005400580130066002c011801480ff0054005801300fe12ec2858695097624ba03fc01500160fe4009807f01b6041c18b8483041e1a52083c013002a002c03f80db020e1afc16f80db0d621b2434a8487041e060c48c88650c75041e06d810b0065036e1fc83a7041204cc06d81150e2e1a7431087b5062e121c4a9891f0e1a0b7c48c864312c6249203fc01500160fe4009807f062e036c083407f802a01fc083c6b10d2a251433c407f802a009c03f40e38b321fd203fc6a50d1225140ad4051862e120a019c1150c31008e0098115004e18a2005c00b004600cc3a940238016004c01184bb002a253c10486c28067002c36180130046002c25d8015041204cc3e887110e86009e00a8209027e07e2005c00b00460054009802700660144030c01309761adc18f88570d890146099895b0e2500ce009801500660144030895507e61b12030c0ab03b61ae435f883d0a921e1c09040518026005401986190d8a084c1f987d68067076c25d8209106a256c3e8862f0e521d14055883d0a921e1c03f40278046002c0198013002a009c25d86b707fa2332013c013097600541048133106a188437185ed0e0e009a019c0130046002c0198051049624e427c857b0976056c05583dd086a161433c80eb05aa09dc209806080a3002c1258023006624e42bd80150412242c2b640338026005401986190646084c14a40338976082441a87d10c5224f40ad80af00a1002e011800b002a00cc01fc6ab12b61a52019c013097600544a186c502461dea005c023007e004c25d801500161f4410782090d29002e00a80130066002c34a820f0d6e03361fe843a801700cc00a80cd07ba002c107848d01890336352820f0fb21a22019c01309760054104813308fe00cc091869c806700541048013097611fc1eb810d0066002e13082df0496002c2a7893d01c6257a019c2df04960e4c08380cd013615bc019891e824708240fb815b034601f2086c6a5013e1a22085c213021500fe01f80228217083c30b403f80260054085803f0c31042e25d88350c2e027c30a410785be20f429f80cd84c20634441812280ff07dc0cc810a804f07dc0c7856d0b061e1c0834023819a005401187570d52009c39286f70c021b0c0a5895b0ea5009e00a80130c5a0c8c10987cb0ea610d400a80130646084c3e587530d860b2409980db03f207dc3a1871107ae01fa011c023021a1abc39887030c1a005400986c9041207dc0c781990eb615b42c1857b0f0e1ddc2b881330e2e009c425845303c104ce18f8086821b008c00a810d0412106424387f50b6a17042e1878711c2048634a85e30d66041a086c023007a1064243801500261fd42da85c10b76170c3c3854311c2042c3ff878f0d2a1adc125880c8217181437d86ab020f152c0b6816b0139008e00a80230123084c10486188047005400980230c660c8c3e5875b086a0f6400a801306461f2c3ad86c90592021c0fc81f70e921c5c03fc0c7031e0242011c03d002a004c01187cb06461e3c30c402388321fd42dd8543002a004c31783230d8a0b24043807f0e8a008c389403d87b210d420c84870fea0eb43ce85b5057e15e42b6803d02ae2062066c107002a004c0ad89450d1a083c066810b07fa0c7c3ff88bf0d89042e085875b0fc21b22085c20f090e02f438987e10d6d03364a2820f019a042c1fe831f0b9222fc36484870d12252c31b40cd841e045c111887d0199))) (q (q (ReplayFast.packedGroup 6 0x1d4c285807f097d003600a802f08ca117c0158037001a1ab434a86ab070a082c06a831d00f6120c15181d2801b00dc015801508be003404486c6801b00ac00a845f001a0ec4468400d802a00ac01b845f001a1b7a01bc02b002a117c017803711a21ab41d886c6806f00ac00a802f006e1a5407b8384806f00ac00a84430882084401b86c905260a1c03188210d861adc20c83e704960eac2b985bb0a0100de015801508ce119401b402b802a00bc22f802a806f00dc4ad83b10cd500de1488671059200da031c7a5023a12fa015c6df0c3218c430b802b00f1015e02b863a80bb027c02e405f846a027202cc22700b1017611980fc80b70894074403583b200d202ac20b0229013e1198062804f08a40544025844e01d2011c22501fd00560008013009e005430c86b10c76124c1af8147045619e44a08811073e168200ac04f004a000404780150c36081c01183df0f1e1b72011c61b0c7a0f5434b809b0b46170c2bc818d0c36081c2f386cb0da21e3c41c86dd00aa1b5a00ac08f009e00940008013092600541eb83df07ca008c10388330f1e09bc44b86510642017c115894100b9008e24986110c5e021c316835f045625040cc833510f60c2200ac46f0b460634011846f0b4615e400a84930026009c1038833115a1e3c04880950146250402d8683015d016e0a3849312da239c0a9805b110e01b404580bb08420b5c2ca85890a9e1572057c46f0b46170c2bc818d0d121a3c33e8054814711bc2d185c30af2063431f86450ca201543254091845208ac31b40278926184411589410b4e185440888ab0b620a740be8852802b004c04880270c7208ac00a408f811e197204ac35f06b60d5431b87af0cfd023e000804f092618d4124822b0222195c455806311b901961ea80b0809f0094000804f0c321ac432d80ef0d2a11c42d785a50f0e1ddc05781df08a61ac424985e30d661ae42658069013a1b0c17c8339019619e2027c02500ca02bc04780950da21b2c2f3865d040e026c2d7878703be11343c788390dba013c36b409b88de1e241ef86d70e021b7204ac02500ca023c04d820710661e3c05185a3031a008c04782070f1e028c2d185c3015e16bc3c381df089a23840eb85a50eee15e4265850f032202cc1ef80950e8a02743df40b3815e077c22880b3013a1efc3e98744816708dc1e38094814711bc3c483df0e89026e057800108e2168c2d785a50b861e1c3bb81df089a23842eb80af0f0e077c22984930996197c034809d0cde0be40518656811f173c3118613015e132c278809b07be0f941f4862f071618b4310819908e2023c3b583ed0b46114c46a86288137173c30e80af08de16bc2d287870eee077c04e880a80cb009400080b30136019434b409b8122081c419878f004e1a9435585df0d3e139427084cb09e21e242d287770b5e14244568493002619dc11487fb04360424010809b0b1a0404068869c80430b7c3df82a7023200840334027840e126401340918c2e080404840b38cba045c00086130cb202c62498225121a080c15982190f7a22b403e80bf02be0a5c08980d303f10236274855b00d6239425c80b1058a0d4404682fa81630b841a1832c81231264061807c804b000400580130c621b7c36384930ce60094329822b0d2201644b682cc804b002c339800100161b7c36380250d5a081c3c7875910661d1c00582df0121028e19c80ca813b04b40a281de8123182439684cb015e10d436f84930dfe1a44114821b043204240d9801f0a9201ac048401f8f0e142409681df0232007c2f74091815e1cb430486ff054e0bd419c834311ce1e9c3aa839700d210542038512811b0aa408f406b889601aa012c49911e6080c159808d03d1000601280330002002c3ae87310e0618340204001804a0004357406b854e0bc2000c001004a01aa037c0a701c901ae37080fb12761a4a030c2df08e216943bb85af09ae168c2bc80a70f7e209c07582a701920bfc00e8773078500ce00080250c66002c3ae87310e06183437086c91066081c3a4878f0f121d6c2d183df031a15e42e180330d5e01560278435089212cc1e2836b0699013e3c485a50eee16bc3c385a30af20f7c21a82df00c202c405184cb0bde131c1cc85568067081c013c06b006500960278487004e01bc07080ab0ed612a42388453069e168c2d785a50b861e1c26b87770efa23842a580e7015a0bdc244802500a901be0138001012202743fa806f0826106433c86c50d8605fc1f78124813b16dc01340918b6e01bc04880958c3a1f8c37d4091890e16dc23885a30b8623840c68023114a0d044838808810f18bc059862c80df22941a08489090e241c0098379086a0f7c23785a3031a15e42e1810511c2235c29c855906e20bf41b18808804f013c000800b0dfe182439680270c62052c3ac806f0fea07341f7839b049d01be39686090dfe17042dd87870a861bd42a5806f004a2032037c1d70139009e36f800b0d8e182437f860b0026081c419878f0e8e09bc3ac803d0eaa1a444b6806f004e021c1f08715064203b2013c4870f0622943298339028e089c45585a7004e1982043c4350b6a17042dd85790f0e150c030406f8c16026c0578653044e22ac2d3866106ba221c0dc406185be077c0f1845103ae07641e2819111d60bda02cc0f10c16169c10c8941036e) (ReplayFast.packedGroup 6 0xcc39c4003804600d400a8003063221d400b801d005e002c0204017806a00540018319002d005600f801512b600d200ac003006a082400c82910016005402180cd004222ec04180d908e50056148800b000600d4104882d003204cc00a80210052020a00fc287003d00a639a890f0766192200bc875002d006601f8019002d00861c280290079006600c802080871cfc18a800a804300fc0238003007e12fc01083f700021a8c3bd86bc804300fc0238035007e12fc00086a30e7e1ce44a18020807f00fc017800b000619a4020c1330d7900fe36f801d044200e6000868680570004324401f80161af200cc2250dbd000e0018022802f0004351802f00521a8a00ac32b00161cda001c01500061b7c00c801f002e00ac1c2800b0d461af401484bb0a15007e00f80148033007c00b8019005700740178029001601ec10486bc8033007c24980e100321adc10481f9117203e410d4019803e005c1c2800b0e6a1a8c35e87390bea1c643758029041212ec4ad804508fe1cec32483d7072609840158018802f12641078043002d007e01c801f003900e6021804080570294130804b0072075c1cc81df0a2615e4015401580460054000873e802b00fc00a8047805e00a200ac03f002a00d400080990d4500fe00a86df007e00bc005870b003e0fe4017800b0dd61c642fa86bd0412256c02881f90e761cd406383e1086a09841b784090b6a038a01fc03f0083000435e403f806a0fe4104895b00a20a4400586a3128a1a1a01ec6a3070a002a00cc0a5005e03ac43684f708a606342bc8019060100e649984cb0bde145200ac039005e002c39f87390cd2005439d895b0d7900e600e803500721194000873b0fc21af201cc039006900ee000873a8073002c35187390d7a002c39f87e1007a1cea01ac0010cd100c624980ca805710d41f083c28007000c011c0010e79006625b83c280070064001802f00161af4017800b000a008c39c80550cd1008e017800b000a008c0958668804700bc005820b000a0af439f8021802a1cea00fc02f001619a2001c003003b000435140198006185c017800b0c4d000e00180190c62080c3634019840a084430c4017808e1b22001c0010d7a000439e800d0002005c334873f0fc60af439d84650005005e000800d0cd21f8c39d8465000a015439c801588ca00f2006c6270003000400a8697001a1b7a000c01900020036006845f08e216bc26b80ab01ce03842d28777015a1e1c2d185c30dea00740204001802e000424980150c721a541158941003e19dc078805d02fa167a00fc0150cb1006600b8001002a006401786390456014a00cc0170002004c00586530ce608ac2d3849312821a4407880590f5e16a412a81c0802f0034053801708be11c42d2877711d216bc26b80390b46170c00c80411202007622688e08033005434f800d002e117c23885af09ae00e42d287770a12029c000849309ca008c270821b021200840364017802e005400c802f08ca00fc356401980161824396800d002a1ab437f800109261a44114821b021208640d980dd09f2132c00680a7003e17342a484cf0abe139427084dd00260de403580eb01ca0064472803b0972012401a83430099006605382df0f7e0a9c02f801d00ce141a00bc00d002a029c00b845f08e216bc2d284d70eee00e447486590cca010200bc0150ce60e240054015802a0004079865c802b00ac00b8001002a117c00980190fc2015a015c00d002a117c23885af09ae01bc0638001121a0424015805b0d7201b4000800d002a117c23885af09ae01bc063802b00b61ae448681090b4a1ddc05380390a12139427080208057000448681090926089410c800d002a117c23885af09ae00e400b85a50cca00ac17e806c805719940d98777014e23a411284930cd600ac16f88990f2e0a9c19c8343073612bc33784130141005e000801508be003400980e1002e0894249801900c200c402bc057008d00c6100806303d207ac3e188ad01ae00c447840618926089410c890d117200ac02d863b06be169c3cb8977082205941d2405b8926089410c890d040201840f481eb0f8622b401880930531006611286350b4e006200bc05b002e0bf4006801508be11c42d784d700de031c000890d0212018c35c806d88be003423885a50eee029c47485af09ae00e428485a30b86004c1bc87950119018e10081f880b7003400a845f08e216bc26b806f018e0004112849300e2196a00bc00d002a117c23885af09ae01bc06380a701d600e400082250926142448682190212016c08c811b002e0ce41a884af00ce102c26f80610d7201da030c09f040224fc0fa405b802a117c00684710b4a1ddc05388e90b5e135c01c85a30b8619943358671113210d41ef834300c201ac46b4015802a1b1c000800d001611142338293050e196c1f9820f018a03d44aa86b700c61b0200ac015000219cc36f805b1219018e16988c306921eea023c6b1121a124c112807d04ba08640188093010900ae04b8046802b010c000c001005e119422f80150d5a1a54355895b0cb10056000845f002a0a4c14386c70cb60fcc4a1820f00a212fa00ac00108be119400a87590fc219ca00ac00108ce110410280150fc219ac33a882102761e9404084be802b08140008465005e11040068373052219c42e48713017a)) (q (ReplayFast.packedGroup 4 0x142498169006600d400e884d0056043c10e8025007a005409840278cd21cfc36a800308d6006601680310046009c4718018807300dc4c24009808200bc2d38008801f003c01c4007800e00e2023c8530071005e00b8038806300c401c402d805a00e2013c0270071011604f80388087176401c4041915600e201fc829007100f60e18038807710a401c4037845200e201ac17d007100ce0b88038805f089c01c4025836e00e2005c00b0d45008e0bf8038801f003c0148216802b008c00a401f9066000439a4015805e007a005c6870daa088433480150d79001e0788227121e169c00580070b71006601a8033001100460128018801f124c00086d48013003c00880090039008e0a08022806b0d54011403386b6008a017c149004500a61af8022804b000438c402380021cda010c2070f1e00ea00fc0010f59007600085b880370f9424d4019814a201c48085af03ae1e1c26b81e3003603aa00bc233009e07f4255401582f6059a003c0c1000d002e4b480730049001600283790016000431386d50926005410a864904561a1c3fe87fb10221eb41898886802b000400586bd0c4e1b5403286a30e72004e37585f50e32000c22f83e508de16bc3c38068800b000c22f80050026189a005c00308be002c001845f006e1cfc243881c8017) (ReplayFast.packedGroup 3 0x8003000a001c00d8738800f17d43758007001619a401180030daa0024008802a801300bc004803b007d001e0068005090e000c22f800708de1dbc2d185c30d7a001420e8417090e000c22f86eb0bea10f433484b91152007a003c00307be19a401086bc800b0074002802b0daa1cfc334800308d6004c00c8738800b1b5439f803700060014334849308be00a40078127000e0f94351846f0b5e1e1c00a80470daa1cfc01b8017008600e200bc5a70da9001639f86d50926000c235800511c6005a002c025004e0012012c02b00061bac2fa80110015007635186690e7e011435e4015806e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h31 h32 h44 h56 h58 h63 h89 h106 h122 h123
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u23 := (R u31 (R u24 (R u7 Z1137 7) 24) 31)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u16 := (R u32 (R u31 (R u24 Z1614 24) 31) 32)
  have u64 := (R u32 (R u31 (R u24 Z1615 24) 31) 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1422,Z2700,Z3927⟩,⟨(R u71 (R Z333 u69 69) 71),Z1865,(R (R Z3101 u122 122) u123 123),(R Z4005 u22 22)⟩,⟨Z595,(R Z2191 u44 44),Z3439,Z4098⟩,⟨Z904,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3791,Z904⟩⟩,⟨⟨(R u1 Z42 1),Z1531,Z2786,Z3948⟩,⟨Z446,(R u37 Z1906 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4024⟩,⟨(R (R Z678 u16 16) u30 30),Z2267,Z3632,Z4118⟩,⟨Z966,(R u121 Z2525 121),Z3854,Z966⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 (R u65 Z1703 65) 101),(R u57 Z2919 57),Z3967⟩,⟨Z483,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4043 u27 27)⟩,⟨Z788,Z2335,Z3708,Z4140⟩,⟨Z1107,Z2600,Z3879,Z1107⟩⟩,⟨⟨Z189,Z1773,(R u57 Z3001 57),(R Z3986 u20 20)⟩,⟨Z546,(R u57 Z2070 57),Z3373,(R Z4063 u29 29)⟩,⟨(R u65 Z847 65),Z2375,Z3758,(R u65 Z847 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u56 Z2653 56),Z3904,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1429,(R u101 Z2729 101),Z3933⟩,⟨(R u71 Z369 71),Z1870,(R u57 Z3110 57),(R Z4009 u22 22)⟩,⟨Z599,Z2205,Z3458,Z4104⟩,⟨Z908,Z2481,Z3806,Z908⟩⟩,⟨⟨(R u65 Z64 65),Z1535,Z2798,Z3952⟩,⟨Z454,(R u37 Z1912 37),(R Z3205 u122 122),Z4028⟩,⟨Z687,Z2276,Z3645,Z4122⟩,⟨(R Z1017 u88 88),Z2560,Z3861,(R Z1017 u88 88)⟩⟩,⟨⟨Z141,Z1724,(R u57 Z2923 57),(R Z3971 u106 106)⟩,⟨Z497,(R u101 (R u71 Z1997 71) 101),Z3322,(R Z4048 u27 27)⟩,⟨Z799,Z2342,Z3715,Z4145⟩,⟨(R Z1124 u88 88),Z2619,Z3884,(R Z1124 u88 88)⟩⟩,⟨⟨Z284,Z1799,(R u57 Z3013 57),(R (R Z3990 u20 20) u106 106)⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R u121 Z2102 121),Z3386,Z4084⟩,⟨Z864,Z2383,Z3762,Z864⟩,⟨(R (R Z1336 u89 89) u122 122),(R u56 Z2664 56),(R Z3908 u29 29),(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1436,(R u101 Z2745 101),Z3939⟩,⟨(R u65 Z415 65),(R u101 Z1892 101),(R u121 Z3137 121),(R Z4014 u22 22)⟩,⟨Z635,(R Z2221 u123 123),Z3519,Z4108⟩,⟨(R (R (R Z938 u20 20) u23 23) u27 27),Z2488,Z3828,(R (R (R Z938 u20 20) u23 23) u27 27)⟩⟩,⟨⟨(R u65 Z69 65),Z1545,(R u56 Z2807 56),Z3957⟩,⟨Z460,(R u101 Z1936 101),(R Z3210 u122 122),(R (R Z4034 u27 27) u29 29)⟩,⟨Z702,(R u101 Z2310 101),Z3653,Z4128⟩,⟨(R Z1022 u88 88),(R Z2567 u58 58),Z3866,(R Z1022 u88 88)⟩⟩,⟨⟨Z179,Z1732,(R u57 Z2927 57),Z3975⟩,⟨Z523,(R u56 Z2025 56),Z3331,(R Z4054 u29 29)⟩,⟨(R Z809 u96 96),Z2347,Z3721,Z4151⟩,⟨(R u71 Z1167 71),(R Z2644 u123 123),Z3896,(R u71 Z1167 71)⟩⟩,⟨⟨Z291,Z1818,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3994 u20 20)⟩,⟨Z578,Z2135,Z3425,Z4088⟩,⟨Z891,(R Z2404 u15 15),Z3776,Z891⟩,⟨(R Z1340 u122 122),Z2681,Z3918,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1495 u89 89) u95 95),(R u56 Z2764 56),(R Z3943 u27 27)⟩,⟨(R Z436 u89 89),(R u101 Z1899 101),Z3158,Z4020⟩,⟨(R (R Z673 u16 16) u30 30),Z2257,Z3569,(R Z4114 u106 106)⟩,⟨Z952,(R u57 Z2503 57),Z3832,Z952⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u1 Z1677 1) 37),(R (R Z2856 u120 120) u127 127),Z3962⟩,⟨Z472,(R u101 Z1941 101),(R (R u63 Z3232 63) u64 64),(R Z4039 u27 27)⟩,⟨(R u71 Z736 71),Z2329,Z3663,(R Z4134 u106 106)⟩,⟨Z1054,(R Z2591 u122 122),Z3875,Z1054⟩⟩,⟨⟨Z183,(R Z1759 u106 106),(R u121 Z2940 121),(R Z3981 u20 20)⟩,⟨Z538,(R Z2058 u120 120),Z3351,(R Z4058 u29 29)⟩,⟨(R u1 Z819 1),Z2365,Z3752,Z4159⟩,⟨(R u57 Z1245 57),(R u56 Z2648 56),(R Z3900 u20 20),(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1839 u44 44),Z3096,(R (R Z4000 u22 22) u27 27)⟩,⟨Z591,(R Z2142 u58 58),Z3433,Z4092⟩,⟨Z897,Z2435,Z3784,Z897⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),Z2688,Z3923,(R (R (R Z1390 u89 89) u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1423,(R u37 Z2703 37),Z3928⟩,⟨(R u71 Z362 71),Z1867,(R (R Z3102 u122 122) u123 123),(R Z4006 u22 22)⟩,⟨Z596,(R Z2193 u44 44),Z3446,Z4099⟩,⟨Z905,Z2469,Z3792,Z905⟩⟩,⟨⟨(R u1 Z43 1),Z1532,Z2788,Z3949⟩,⟨Z450,(R u37 Z1907 37),Z3186,(R Z4025 u106 106)⟩,⟨Z680,Z2268,Z3635,Z4119⟩,⟨Z1000,(R u121 Z2529 121),Z3858,Z1000⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u65 Z1704 65) 101),(R u57 Z2920 57),Z3968⟩,⟨(R Z488 u106 106),(R u37 (R u7 Z1973 7) 37),Z3317,(R Z4044 u27 27)⟩,⟨Z791,Z2336,Z3710,Z4141⟩,⟨Z1108,Z2615,Z3880,Z1108⟩⟩,⟨⟨Z190,Z1787,(R u57 Z3002 57),(R Z3987 u20 20)⟩,⟨Z548,(R u57 Z2074 57),Z3382,Z4079⟩,⟨(R u65 Z849 65),(R Z2376 u106 106),Z3759,(R u65 Z849 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2655,(R Z3905 u27 27),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1430,(R u101 Z2736 101),Z3934⟩,⟨(R Z386 u88 88),(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3116 57) 63),(R Z4010 u22 22)⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R Z2217 u123 123),Z3495,(R Z4105 u106 106)⟩,⟨Z912,Z2482,Z3823,Z912⟩⟩,⟨⟨(R u65 Z66 65),Z1536,Z2799,Z3953⟩,⟨Z456,(R u37 Z1913 37),(R Z3206 u122 122),Z4029⟩,⟨Z692,(R u37 Z2278 37),Z3647,Z4123⟩,⟨(R Z1018 u88 88),(R Z2562 u58 58),Z3862,(R Z1018 u88 88)⟩⟩,⟨⟨Z156,Z1726,(R u57 Z2924 57),Z3972⟩,⟨(R (R Z514 u15 15) u27 27),(R u101 (R u71 Z1999 71) 101),Z3325,(R Z4051 u29 29)⟩,⟨Z802,Z2343,Z3716,Z4147⟩,⟨(R Z1126 u88 88),Z2630,Z3885,(R Z1126 u88 88)⟩⟩,⟨⟨Z285,Z1813,Z3052,(R Z3991 u20 20)⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R u121 Z2106 121),Z3390,(R Z4085 u106 106)⟩,⟨Z873,(R u63 Z2385 63),Z3763,Z873⟩,⟨(R (R Z1337 u89 89) u122 122),Z2675,Z3914,(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1440,Z2753,(R Z3940 u20 20)⟩,⟨(R u65 Z418 65),(R u101 Z1895 101),(R u121 Z3138 121),(R Z4015 u22 22)⟩,⟨(R Z647 u69 69),(R Z2222 u123 123),Z3563,Z4109⟩,⟨Z945,(R u57 Z2490 57),Z3829,Z945⟩⟩,⟨⟨(R u65 Z70 65),Z1546,(R u63 (R u56 Z2808 56) 63),Z3958⟩,⟨Z462,(R u101 Z1937 101),(R u63 (R u31 Z3227 31) 63),(R Z4036 u27 27)⟩,⟨Z703,(R u101 Z2311 101),Z3654,Z4129⟩,⟨Z1023,Z2580,Z3868,Z1023⟩⟩,⟨⟨Z180,Z1735,(R u57 Z2928 57),Z3977⟩,⟨Z525,(R u56 Z2028 56),Z3333,(R Z4055 u29 29)⟩,⟨(R Z810 u96 96),Z2348,Z3722,Z4153⟩,⟨(R u71 Z1171 71),(R Z2645 u123 123),Z3897,(R u71 Z1171 71)⟩⟩,⟨⟨Z293,Z1819,(R (R (R Z3076 u28 28) u44 44) u58 58),(R Z3996 u20 20)⟩,⟨Z579,(R (R Z2138 u44 44) u58 58),Z3427,Z4089⟩,⟨Z892,Z2409,Z3778,Z892⟩,⟨Z1375,Z2682,Z3920,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1496 u89 89) u95 95),(R u56 Z2765 56),(R Z3944 u29 29)⟩,⟨Z440,(R u101 Z1901 101),(R (R Z3179 u58 58) u64 64),Z4021⟩,⟨(R (R Z675 u16 16) u30 30),Z2258,Z3570,(R Z4115 u106 106)⟩,⟨Z954,(R u121 Z2516 121),Z3833,Z954⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R u1 Z1678 1) 37),(R u56 Z2862 56),(R Z3963 u27 27)⟩,⟨Z477,Z1957,Z3302,(R Z4040 u27 27)⟩,⟨(R u71 Z742 71),Z2330,Z3665,(R Z4135 u106 106)⟩,⟨Z1058,(R Z2592 u122 122),Z3876,Z1058⟩⟩,⟨⟨Z184,(R Z1760 u106 106),(R u121 Z2942 121),(R (R Z3982 u20 20) u27 27)⟩,⟨Z540,(R Z2061 u120 120),Z3352,(R Z4059 u29 29)⟩,⟨(R u1 Z825 1),Z2369,Z3754,Z4160⟩,⟨Z1288,Z2649,(R Z3901 u22 22),Z1288⟩⟩,⟨⟨(R u71 Z322 71),(R Z1842 u44 44),Z3097,(R (R Z4001 u22 22) u29 29)⟩,⟨Z592,(R (R Z2143 u44 44) u58 58),Z3434,Z4093⟩,⟨Z901,(R (R Z2456 u44 44) u64 64),Z3786,Z901⟩,⟨(R (R Z1391 u89 89) u123 123),Z2689,Z3924,(R (R Z1391 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1424,(R u37 Z2712 37),Z3929⟩,⟨(R u71 Z365 71),Z1868,(R Z3104 u122 122),(R Z4007 u22 22)⟩,⟨Z597,(R Z2194 u44 44),Z3452,Z4100⟩,⟨Z906,Z2471,Z3801,Z906⟩⟩,⟨⟨(R u1 Z45 1),Z1533,Z2796,Z3950⟩,⟨Z452,(R u37 Z1909 37),Z3198,Z4026⟩,⟨Z682,Z2269,Z3641,Z4120⟩,⟨Z1006,Z2537,Z3859,Z1006⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1712,(R u57 Z2921 57),Z3969⟩,⟨(R Z490 u106 106),(R u37 (R u7 Z1974 7) 37),Z3319,(R Z4045 u27 27)⟩,⟨Z795,Z2340,Z3712,Z4142⟩,⟨Z1109,Z2616,Z3881,Z1109⟩⟩,⟨⟨Z247,Z1788,(R u63 (R u57 Z3010 57) 63),(R Z3988 u20 20)⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R u57 Z2076 57),Z3384,Z4080⟩,⟨(R u65 Z856 65),(R Z2377 u106 106),Z3760,(R u65 Z856 65)⟩,⟨Z1325,(R u56 Z2658 56),(R Z3906 u27 27),Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1434,(R u101 Z2738 101),Z3935⟩,⟨(R u1 Z389 1),(R u101 Z1889 101),(R u63 (R u57 Z3117 57) 63),(R Z4011 u22 22)⟩,⟨Z628,(R Z2219 u123 123),Z3500,Z4106⟩,⟨Z916,Z2485,Z3826,Z916⟩⟩,⟨⟨(R u65 Z67 65),Z1543,(R Z2802 u120 120),Z3954⟩,⟨Z457,(R u101 Z1932 101),(R Z3207 u122 122),Z4031⟩,⟨Z699,Z2299,Z3651,Z4126⟩,⟨Z1020,(R Z2563 u58 58),Z3863,Z1020⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z1727,(R u57 Z2925 57),Z3973⟩,⟨(R (R Z519 u15 15) u27 27),(R u101 (R u71 Z2000 71) 101),Z3327,(R Z4052 u29 29)⟩,⟨(R Z807 u96 96),Z2345,Z3718,Z4148⟩,⟨Z1127,(R Z2641 u123 123),Z3886,Z1127⟩⟩,⟨⟨Z287,Z1814,(R (R (R Z3073 u44 44) u58 58) u64 64),(R Z3992 u20 20)⟩,⟨Z575,(R Z2112 u106 106),Z3415,(R Z4086 u106 106)⟩,⟨Z884,(R u63 Z2388 63),Z3764,Z884⟩,⟨(R (R Z1338 u89 89) u122 122),Z2676,Z3915,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R Z1446 u96 96),(R u56 Z2754 56),(R Z3941 u22 22)⟩,⟨(R u65 Z424 65),(R u101 Z1896 101),(R u121 Z3149 121),(R Z4017 u27 27)⟩,⟨(R Z651 u69 69),Z2254,Z3564,Z4111⟩,⟨Z947,(R u57 Z2493 57),Z3830,Z947⟩⟩,⟨⟨(R u65 Z71 65),(R u37 (R u1 Z1666 1) 37),(R u63 (R u56 Z2811 56) 63),(R Z3960 u20 20)⟩,⟨Z467,(R u101 Z1939 101),(R u63 (R u31 Z3230 31) 63),(R Z4037 u27 27)⟩,⟨Z704,(R u101 Z2317 101),Z3656,(R Z4132 u106 106)⟩,⟨(R (R (R (R Z1044 u5 5) u22 22) u23 23) u29 29),(R Z2588 u122 122),Z3873,(R (R (R (R Z1044 u5 5) u22 22) u23 23) u29 29)⟩⟩,⟨⟨Z181,Z1751,(R (R u57 Z2929 57) u58 58),Z3978⟩,⟨Z529,Z2048,Z3337,(R (R Z4056 u29 29) u106 106)⟩,⟨Z811,Z2358,Z3733,Z4155⟩,⟨(R u71 Z1174 71),(R Z2646 u123 123),Z3898,(R u71 Z1174 71)⟩⟩,⟨⟨(R Z296 u69 69),Z1822,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z3997 u20 20)⟩,⟨Z581,(R (R Z2140 u44 44) u58 58),Z3430,Z4090⟩,⟨Z894,Z2415,Z3780,Z894⟩,⟨(R (R Z1388 u89 89) u95 95),Z2683,(R Z3921 u106 106),(R (R Z1388 u89 89) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1498 u89 89),(R u56 Z2767 56),Z3946⟩,⟨Z443,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4022⟩,⟨(R (R Z676 u16 16) u30 30),Z2259,Z3613,Z4116⟩,⟨Z958,(R u121 Z2519 121),Z3835,Z958⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 (R u65 Z1692 65) 101),(R u56 (R u24 Z2863 24) 56),(R Z3964 u29 29)⟩,⟨Z478,Z1958,(R (R (R Z3312 u96 96) u120 120) u127 127),(R (R Z4041 u27 27) u106 106)⟩,⟨(R u71 Z746 71),Z2332,Z3670,(R Z4137 u106 106)⟩,⟨Z1067,(R Z2593 u122 122),Z3877,Z1067⟩⟩,⟨⟨Z185,(R Z1763 u106 106),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R (R Z3983 u20 20) u29 29)⟩,⟨Z541,Z2064,Z3353,(R Z4060 u29 29)⟩,⟨(R u65 Z840 65),Z2370,Z3756,Z4165⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2650,(R Z3902 u22 22),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1844 u44 44),(R (R Z3099 u122 122) u123 123),(R Z4003 u22 22)⟩,⟨Z593,Z2170,Z3436,Z4094⟩,⟨Z902,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3787,Z902⟩,⟨(R (R Z1392 u95 95) u123 123),Z2693,Z3925,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1428,Z2722,Z3930⟩,⟨(R u71 Z367 71),Z1869,(R u63 (R u57 Z3106 57) 63),(R (R Z4008 u22 22) u106 106)⟩,⟨Z598,(R Z2195 u44 44),Z3454,Z4103⟩,⟨Z907,Z2480,Z3803,Z907⟩⟩,⟨⟨(R u65 Z62 65),Z1534,Z2797,(R Z3951 u106 106)⟩,⟨Z453,(R u37 Z1910 37),Z3204,Z4027⟩,⟨Z685,(R Z2270 u106 106),Z3644,Z4121⟩,⟨Z1011,Z2541,Z3860,Z1011⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1723,(R u57 Z2922 57),Z3970⟩,⟨Z493,(R u101 (R u71 Z1988 71) 101),Z3321,(R Z4047 u27 27)⟩,⟨Z797,Z2341,Z3713,Z4144⟩,⟨(R Z1123 u88 88),Z2618,Z3883,(R Z1123 u88 88)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u22 22),Z1791,(R u63 (R u57 Z3011 57) 63),(R Z3989 u20 20)⟩,⟨(R (R Z570 u28 28) u44 44),(R u57 Z2080 57),Z3385,Z4082⟩,⟨(R Z859 u89 89),Z2382,Z3761,(R Z859 u89 89)⟩,⟨Z1328,(R u56 Z2659 56),(R Z3907 u29 29),Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1435,(R u101 Z2742 101),Z3936⟩,⟨(R u1 Z401 1),(R u101 Z1891 101),(R u121 Z3136 121),(R Z4012 u22 22)⟩,⟨Z631,(R Z2220 u123 123),Z3501,Z4107⟩,⟨Z917,Z2487,Z3827,Z917⟩⟩,⟨⟨(R u65 Z68 65),Z1544,Z2806,Z3955⟩,⟨Z459,(R u101 Z1934 101),(R Z3209 u122 122),Z4032⟩,⟨Z701,(R u101 Z2307 101),Z3652,Z4127⟩,⟨(R Z1021 u88 88),(R Z2565 u58 58),Z3864,(R Z1021 u88 88)⟩⟩,⟨⟨Z178,Z1729,(R u57 Z2926 57),Z3974⟩,⟨Z522,Z2011,Z3328,(R Z4053 u29 29)⟩,⟨(R Z808 u96 96),Z2346,Z3719,Z4150⟩,⟨(R Z1128 u88 88),(R Z2642 u123 123),Z3895,(R Z1128 u88 88)⟩⟩,⟨⟨Z290,Z1817,(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z3993 u20 20)⟩,⟨Z576,Z2124,Z3424,Z4087⟩,⟨(R (R Z887 u20 20) u22 22),(R u63 Z2394 63),Z3775,(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2677,Z3916,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1494 u89 89) u95 95),(R u56 Z2755 56),Z3942⟩,⟨(R u65 Z431 65),(R u101 Z1898 101),(R u121 Z3150 121),(R Z4018 u29 29)⟩,⟨Z652,Z2255,Z3566,Z4112⟩,⟨Z948,(R u57 Z2499 57),Z3831,Z948⟩⟩,⟨⟨Z87,(R u37 (R u1 Z1672 1) 37),(R u63 Z2817 63),(R Z3961 u22 22)⟩,⟨Z469,(R u101 Z1940 101),(R u63 (R u31 Z3231 31) 63),(R Z4038 u27 27)⟩,⟨(R u71 Z733 71),(R u101 Z2320 101),Z3658,(R Z4133 u106 106)⟩,⟨Z1051,(R Z2589 u122 122),Z3874,Z1051⟩⟩,⟨⟨Z182,Z1754,(R u121 Z2939 121),(R (R Z3980 u20 20) u22 22)⟩,⟨Z535,Z2055,Z3339,(R Z4057 u29 29)⟩,⟨(R u1 Z814 1),Z2359,Z3737,Z4156⟩,⟨(R u57 Z1244 57),Z2647,(R Z3899 u20 20),(R u57 Z1244 57)⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u5 5) 7) u8 8) u15 15) u23 23),Z1825,Z3095,(R Z3999 u22 22)⟩,⟨Z588,(R (R Z2141 u44 44) u58 58),Z3432,Z4091⟩,⟨Z895,(R Z2432 u127 127),Z3782,Z895⟩,⟨(R (R (R Z1389 u89 89) u95 95) u123 123),Z2687,(R Z3922 u106 106),(R (R (R Z1389 u89 89) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1499 u89 89) u95 95),Z2784,Z3947⟩,⟨Z444,Z1905,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4023⟩,⟨(R Z677 u30 30),Z2266,Z3620,Z4117⟩,⟨Z961,(R u121 Z2523 121),Z3839,Z961⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 (R u65 Z1698 65) 101),(R (R u56 Z2880 56) u64 64),Z3966⟩,⟨Z480,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z4042 u27 27)⟩,⟨Z785,Z2333,Z3707,(R Z4138 u106 106)⟩,⟨(R Z1072 u69 69),Z2594,Z3878,(R Z1072 u69 69)⟩⟩,⟨⟨Z187,Z1765,(R u63 (R u57 Z3000 57) 63),(R Z3985 u20 20)⟩,⟨Z545,(R u57 Z2067 57),Z3372,(R Z4062 u29 29)⟩,⟨(R u65 Z843 65),Z2371,Z3757,(R u65 Z843 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u56 Z2652 56),Z3903,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z1854,(R (R Z3100 u122 122) u123 123),(R Z4004 u22 22)⟩,⟨Z594,Z2188,Z3437,Z4097⟩,⟨Z903,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3789,Z903⟩,⟨(R (R (R Z1393 u89 89) u95 95) u123 123),(R Z2696 u120 120),Z3926,(R (R (R Z1393 u89 89) u95 95) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
