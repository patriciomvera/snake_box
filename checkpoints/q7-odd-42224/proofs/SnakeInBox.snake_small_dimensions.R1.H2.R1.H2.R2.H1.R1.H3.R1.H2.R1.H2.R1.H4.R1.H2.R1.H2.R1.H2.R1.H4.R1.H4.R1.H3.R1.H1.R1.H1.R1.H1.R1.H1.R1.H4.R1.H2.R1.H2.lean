import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12886007872) (lf 286739) (lf 286739)) (lf 1351717) (lf 1614019) (lf 860201)) (node (node (lf 647185) (lf 98967589650476) (lf 647185) (lf 647185)) (lf 1400875) (lf 5167947789) (lf 1126035161941164210)) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 1540282755513368598) (lf 3162391)) (node (lf 86322065875085) (lf 3557105689) (lf 794719) (lf 3473751))) (node (node (node (lf 10000343173) (lf 2064391) (lf 10000343173) (lf 10000343173)) (lf 125905692565667) (lf 125907571875973) (lf 15906726115)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 26941055131685) (lf 1695943) (lf 8255135803)) (node (node (lf 84022336846697872777953286) (lf 14227767375) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550840499) (lf 119311307448473) (lf 3375405)) (node (lf 10805829787) (lf 35738222026805) (lf 123710025212065) (lf 3506533))) (node (node (node (lf 1368199) (lf 125354526933016) (lf 1368199) (lf 1368199)) (lf 8412526040113556504708) (lf 99135754527527676485877768) (lf 130307497500845)) (node (node (lf 1204243) (lf 13893025846) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 1728595) (lf 25636585534)) (node (node (lf 119307280507029) (lf 16913268832) (lf 119307280507029) (lf 119307280507029)) (lf 12148162724) (lf 1810525) (lf 3473723)) (node (lf 53328528777233) (lf 4228341807) (lf 811043) (lf 3482023))) (node (node (node (lf 7379382255801213173892) (lf 16912711708) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 89464347790445215167578120) (lf 1695949) (lf 1007699)) (node (node (lf 46731190542357) (lf 12885450816) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 121510599237843) (lf 3285391)) (node (lf 50031738707987) (lf 135802505322647) (lf 123709890928797) (lf 3162443)) (node (lf 123708011454617) (lf 4362592305) (lf 1062977070778040484) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 647175) (lf 1335429) (lf 1335429)) (lf 24741763391493) (lf 1613893) (lf 57731139051561)) (node (node (lf 647215) (lf 13087637548) (lf 647215) (lf 647215)) (lf 58827831861283) (lf 15906513101) (lf 136905775456473)) (node (node (lf 117108525670533) (lf 15302418532) (lf 117108525670533) (lf 117108525670533)) (lf 106114751733905) (lf 5973385241) (lf 3522841)) (node (lf 121506840682637) (lf 67624059232299) (lf 778271) (lf 3490139))) (node (node (node (lf 11074117765) (lf 94568200896536) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 7822338331541218279556) (lf 1941613)) (node (node (lf 5436088337) (lf 13893009460) (lf 5436088337) (lf 5436088337)) (lf 90673421238059478307651596) (lf 5436448841) (lf 16846250171)) (node (node (lf 100615985488019) (lf 15301640271) (lf 100615985488019) (lf 100615985488019)) (lf 12282388643) (lf 136904298930329) (lf 3211569)) (node (lf 10671579287) (lf 33539064504349) (lf 141302345474209) (lf 3424615))) (node (node (node (lf 40134926016521) (lf 94568469331996) (lf 40134926016521) (lf 40134926016521)) (lf 3154452519) (lf 128107132035209) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 16644489270) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 745555) (lf 141304224751841)) (node (lf 88520954912905) (lf 12148048020) (lf 53332555767885) (lf 3375425)) (node (lf 88521357631641) (lf 96111964126363120197550110) (lf 1053967672365564066) (lf 3391859))) (node (node (node (lf 24740957921293) (lf 102265856147496) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824393) (lf 1794255) (lf 679987)) (node (node (lf 46731190509573) (lf 13893107776) (lf 46731190509573) (lf 46731190509573)) (lf 4362477615) (lf 121510599237829) (lf 3449251)) (node (lf 102814874558611) (lf 1107989974220161174) (lf 139103053717709) (lf 3342667)) (node (lf 8265006124671624741008) (lf 141300197744817) (lf 7047241799) (lf 10200743943)))) (node (node (node (node (lf 1335443) (lf 14227767303) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 55530236715013) (lf 128108474212521)) (node (node (lf 1433745) (lf 116559775957036) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 15906611405) (lf 140754200477912)) (node (node (lf 7822122132367603810436) (lf 2064579) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691421747) (lf 53332287332425) (lf 3326245)) (node (lf 990878240020267148) (lf 105015911211163) (lf 53332690051153) (lf 3440993))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 1630279) (lf 7315693613)) (node (node (lf 11879456909) (lf 16644472884) (lf 11879456909) (lf 11879456909)) (lf 130303739125925) (lf 5436416017) (lf 139105067180253)) (node (node (lf 13745439023113) (lf 2064463) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 1117015867454554264) (lf 3473717)) (node (lf 14966579351) (lf 35738221912093) (lf 9445746397716005191840) (lf 3391851))) (node (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (lf 88858040197222780681601030) (lf 8560262138234951729288) (lf 7047094321)) (node (node (lf 10403111059) (lf 109963645616186) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 14698569875) (lf 141304157634784)) (node (lf 972865490711134356) (lf 4228309031) (lf 12839366271999406604316) (lf 3178821)) (node (lf 123708011454623) (lf 106115691372719) (lf 13134550210374361710628) (lf 3252619))) (node (node (node (lf 86321394720901) (lf 109962437656616) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289445) (lf 1925339) (lf 2023635)) (node (node (lf 99516071190675) (lf 16644571200) (lf 99516071190675) (lf 99516071190675)) (lf 4362477613) (lf 990910679573217428) (lf 3211529)) (node (lf 120409073868947) (lf 4362526773) (lf 9298167940976811344076) (lf 3391829)) (node (lf 11476967587) (lf 140750441922720) (lf 1612345847780524070) (lf 11275395112)))) (node (node (node (node (lf 1089541) (lf 15301640199) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 117111747322053) (lf 136355079848104)) (node (node (lf 1433759) (lf 16912842796) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 663631) (lf 1007723)) (node (node (lf 1677910035) (lf 123158724870216) (lf 1677910035) (lf 1677910035)) (lf 3959873587) (lf 123709622493385) (lf 3375401)) (node (lf 4228128799) (lf 1126004372998078618) (lf 12986944728738600517664) (lf 3375461))) (node (node (node (lf 319495) (lf 10201194520) (lf 319495) (lf 319495)) (lf 6641602578041397330052) (lf 44535120453701) (lf 130307900350637)) (node (node (lf 11879587985) (lf 12214362166) (lf 11879587985) (lf 11879587985)) (lf 130304007577741) (lf 123709085524113) (lf 140754468946140)) (node (node (lf 2214797333) (lf 16644735060) (lf 2214797333) (lf 2214797333)) (lf 4094074901) (lf 16846151899) (lf 3277113)) (node (lf 53328528793629) (lf 4362592311) (lf 1859683) (lf 3375473))) (node (node (node (lf 110511187435657) (lf 116558702215196) (lf 110511187435657) (lf 110511187435657)) (lf 783718705347707014) (lf 876621) (lf 202317387923504)) (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 12544200349672429731860) (lf 3187075)) (node (lf 1269787) (lf 105015642841255) (lf 139103053766869) (lf 3424585)) (node (lf 106113677893777) (lf 864796144299262110) (lf 130307497681061) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 8560081976655523119240) (lf 6241787981) (lf 2056371)) (node (node (lf 117110136283283) (lf 647235) (lf 117110136283283) (lf 117110136283283)) (lf 4362477585) (lf 5973368903) (lf 3244303)) (node (lf 51129237069845) (lf 4362526745) (lf 9298154428528259072156) (lf 3539285)) (node (lf 12013854883) (lf 565315) (lf 860261) (lf 12214255623))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597575) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338083) (lf 1630403) (lf 7047028777)) (node (node (lf 385031) (lf 100067101294636) (lf 385031) (lf 385031)) (lf 32438747504683) (lf 100344827939109294114897932) (lf 16712130743)) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766697) (lf 1777753) (lf 3211543)) (node (lf 121506572230805) (lf 4362412057) (lf 6510338079) (lf 3490135))) (node (node (node (lf 11074084997) (lf 2064519) (lf 11074084997) (lf 11074084997)) (lf 125906229436579) (lf 125908377247941) (lf 15906726059)) (node (node (lf 5435957261) (lf 13087703092) (lf 5435957261) (lf 5435957261)) (lf 59926403964965) (lf 1827023) (lf 16980599019)) (node (node (lf 87421443301523) (lf 14228774996) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 136903762026649) (lf 3391789)) (node (lf 10805829783) (lf 35738222026797) (lf 141302345474265) (lf 3539301))) (node (node (node (lf 1630343) (lf 16644243480) (lf 1630343) (lf 1630343)) (lf 8412526040113757855876) (lf 99135754527527676485861384) (lf 139104127393965)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (lf 1062946280693907596) (lf 696403) (lf 210014908956734)) (node (node (lf 88520954929289) (lf 16644866148) (lf 88520954929289) (lf 88520954929289)) (lf 12148162708) (lf 53332555817045) (lf 3522875)) (node (lf 53330676293661) (lf 4228341791) (lf 15772459235) (lf 3506545))) (node (node (node (lf 7379454313395251101828) (lf 94569274638376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318121824421) (lf 1679555) (lf 1007667)) (node (node (lf 46730922074117) (lf 13087801408) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715651750) (lf 121510330785989) (lf 3350935)) (node (lf 10404368998033204142098) (lf 135801968320663) (lf 139103322218701) (lf 3195211)) (node (lf 123708011454609) (lf 4362592289) (lf 1044961022799544484) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 1695751) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 46734412161093) (lf 7047028777)) (node (node (lf 9961593105864873607174) (lf 109962706092076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736874783114616866) (lf 14832738501) (lf 141303956185305)) (node (node (lf 117110136348821) (lf 2031683) (lf 117110136348821) (lf 117110136348821)) (lf 797232803100295312) (lf 6510288969) (lf 3326235)) (node (lf 720662262378037388) (lf 94905178124558541550665770) (lf 123160269275294) (lf 3277149))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 8412634141899923931268) (lf 7315742821)) (node (node (lf 5436219409) (lf 116560312827956) (lf 5436219409) (lf 5436219409)) (lf 90673421238059478307602444) (lf 6510223437) (lf 16846119099)) (node (node (lf 711652314142883974) (lf 15302516836) (lf 711652314142883974) (lf 711652314142883974)) (lf 12282388627) (lf 136903761928345) (lf 3260721)) (node (lf 12819095707) (lf 33539064438813) (lf 141302345375905) (lf 3457383))) (node (node (node (lf 40134926082057) (lf 98966515908636) (lf 40134926082057) (lf 40134926082057)) (lf 3691323431) (lf 8560262142083443769540) (lf 16040935630)) (node (node (lf 10403094675) (lf 16912924726) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 679955) (lf 141304224751809)) (node (lf 119307817394325) (lf 1499191) (lf 53332555767837) (lf 3408193)) (node (lf 106113677910173) (lf 106115691405495) (lf 1876069) (lf 3424627))) (node (node (node (lf 24740957888517) (lf 105564391079976) (lf 24740957888517) (lf 24740957888517)) (lf 128104984289447) (lf 1925327) (lf 1666398938913718322)) (node (node (lf 46732801187861) (lf 116561118134336) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 121510599237781) (lf 3514795)) (node (lf 120409073885339) (lf 1107986125593821334) (lf 121510330736797) (lf 3440973)) (node (lf 1335331) (lf 141300197744801) (lf 6644359207) (lf 10201653272)))) (node (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (lf 55528357404677) (lf 55531042086981) (lf 136904835670185)) (node (node (lf 1695889) (lf 123156845821996) (lf 1695889) (lf 1695889)) (lf 129205167038635) (lf 14832738445) (lf 136905708339416)) (node (node (lf 7822230218758660702340) (lf 13422420040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959857203) (lf 53332287332377) (lf 3211559)) (node (lf 990879889489035404) (lf 138001528610971) (lf 53332690018385) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229502117) (lf 598087) (lf 7315497005)) (node (node (lf 10805715081) (lf 16912908340) (lf 10805715081) (lf 10805715081)) (lf 130303739125901) (lf 6510223377) (lf 141304224653533)) (node (node (lf 1677910037) (lf 2064591) (lf 1677910037) (lf 1677910037)) (lf 4094074931) (lf 6376104027) (lf 3506485)) (node (lf 14966841503) (lf 33538661785629) (lf 9445746397716005126304) (lf 3441003))) (node (node (node (lf 110511187370117) (lf 13087506460) (lf 110511187370117) (lf 110511187370117)) (lf 96218610196643) (lf 8560262142083443769480) (lf 202317388120144)) (node (node (lf 12013756563) (lf 12482895930) (lf 12013756563) (lf 12013756563)) (lf 11142112670088899674150) (lf 981901281160872082) (lf 141304157438144)) (node (lf 972861642219094152) (lf 4228309015) (lf 123709890978005) (lf 3227973)) (node (lf 88521223381137) (lf 106115691372703) (lf 13134568226422339960868) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 11274936360) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 1053962173398220994) (lf 2023603)) (node (node (lf 117108257235091) (lf 16913006656) (lf 117108257235091) (lf 117108257235091)) (lf 3288702993) (lf 972894631594852500) (lf 3178765)) (node (lf 981871590655615122) (lf 3691421737) (lf 8265136760400524181660) (lf 3424597)) (node (lf 12013838499) (lf 1153027620231053472) (lf 196819561267238) (lf 11543830572)))) (node (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (lf 99517145063587) (lf 125907840344261) (lf 1925227)) (node (node (lf 1695903) (lf 100067638165556) (lf 1695903) (lf 1695903)) (lf 1053937981860438178) (lf 647239) (lf 1007707)) (node (node (lf 2080579607) (lf 125357748158536) (lf 2080579607) (lf 2080579607)) (lf 3959840803) (lf 136904298930389) (lf 3408169)) (node (lf 2080595991) (lf 1126004372998013082) (lf 12986944728738600452128) (lf 3391845))) (node (node (node (lf 581639) (lf 13892780056) (lf 581639) (lf 581639)) (lf 8412526040113757855906) (lf 48933166964805) (lf 139104127639725)) (node (node (lf 14027071633) (lf 13087719478) (lf 14027071633) (lf 14027071633)) (lf 130303739076749) (lf 1008921229322191048) (lf 139105000063196)) (node (node (lf 84628054144109948558278664) (lf 16913170516) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3557072917) (lf 14967070875) (lf 3359035)) (node (lf 35736342732825) (lf 4362592303) (lf 827491) (lf 3408241))) (node (node (node (lf 110512261177481) (lf 123155772080156) (lf 110512261177481) (lf 110512261177481)) (lf 819750800901554310) (lf 745551) (lf 202317119488048)) (node (node (lf 46730922074131) (lf 125356808634426) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 12544182333624451366932) (lf 3195139)) (node (lf 32437673631771) (lf 105015642841239) (lf 139103053766813) (lf 3457353)) (node (lf 123708011454621) (lf 864796144030826654) (lf 130307766132933) (lf 3359103))) (node (node (node (lf 918820095555379332) (lf 125355600674856) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044928033423917192) (lf 7315529805) (lf 1859795)) (node (node (lf 86321931657349) (lf 1597519) (lf 86321931657349) (lf 86321931657349)) (lf 91880723694654925561987088) (lf 1540282755513466950) (lf 3260687)) (node (lf 85837127663781805736230924) (lf 3691323417) (lf 9298167940976408625308) (lf 3359063)) (node (lf 15235080355) (lf 581699) (lf 7047258185) (lf 12214919222))))) (node (node (node (node (node (lf 1106053) (lf 13422362631) (lf 1106053) (lf 1106053)) (lf 55528894275619) (lf 1728707) (lf 7047258185)) (node (node (lf 385055) (lf 102266124582956) (lf 385055) (lf 385055)) (lf 32438613270563) (lf 14027432133) (lf 141303956300009)) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (lf 97318390276241) (lf 6510288981) (lf 3277079)) (node (lf 121506572230797) (lf 1405158271735889944) (lf 6510338079) (lf 3539287))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 125908377182341) (lf 15772442795)) (node (node (lf 2214731785) (lf 109963242962996) (lf 2214731785) (lf 2214731785)) (lf 90673421238059478307651620) (lf 1958095) (lf 16980599003)) (node (node (lf 100615582834835) (lf 15033172047) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 136904298930377) (lf 3522861)) (node (lf 12819112095) (lf 35738222026781) (lf 123709890961569) (lf 3359079))) (node (node (node (lf 1122313) (lf 16912678936) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 119310502109321) (lf 1135037413930598604)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 1062944631225090188) (lf 6107603027) (lf 25636356158)) (node (node (lf 119307817394327) (lf 16913301604) (lf 119307817394327) (lf 119307817394327)) (lf 99517749035156) (lf 53332555816989) (lf 3326271)) (node (lf 53330676293657) (lf 4228309039) (lf 15369789603) (lf 3539313))) (node (node (node (lf 7379454317793297612932) (lf 98967321215016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 92919941079177) (lf 1794253) (lf 811091)) (node (node (lf 46732801155093) (lf 109964048269376) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 121510330785941) (lf 3391749)) (node (lf 87421711769747) (lf 855784546461073558) (lf 123709890863261) (lf 3244363)) (node (lf 8264866511433774596240) (lf 4362477601) (lf 1062975421309026468) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 1105999) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 55531042054213) (lf 136904835899593)) (node (node (lf 1187975) (lf 11543371820) (lf 1187975) (lf 1187975)) (lf 10994736881380318601250) (lf 15906480325) (lf 1153058410315186392)) (node (node (lf 117110136283269) (lf 2031811) (lf 117110136283269) (lf 117110136283269)) (lf 864788446912544912) (lf 6510288921) (lf 3375389)) (node (lf 990879889489084564) (lf 94905178124558541550665754) (lf 122610177917086) (lf 3375457))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 8412670170696942895236) (lf 7315742765)) (node (node (lf 9731940489) (lf 123157382692916) (lf 9731940489) (lf 9731940489)) (lf 97318390292645) (lf 6510223433) (lf 141304224768237)) (node (node (lf 819742003734659206) (lf 2031695) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550824099) (lf 1117015867454554312) (lf 3375413)) (node (lf 14966579355) (lf 35738221977645) (lf 9445746397716005191888) (lf 3506535))) (node (node (node (lf 79790579942186610048679940) (lf 100066027552796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3691307043) (lf 7969930299079227113608) (lf 16040706222)) (node (node (lf 12013707411) (lf 105565599039546) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 14698586323) (lf 141304224555201)) (node (lf 119307280490633) (lf 3691405351) (lf 53332555702301) (lf 3522881)) (node (lf 106113677910169) (lf 106115691405487) (lf 13134568226422340206660) (lf 3473779))) (node (node (node (lf 42334217805837) (lf 11274838056) (lf 42334217805837) (lf 42334217805837)) (lf 128104447402121) (lf 1794243) (lf 2056439)) (node (node (lf 46732801122309) (lf 123158187999296) (lf 46732801122309) (lf 46732801122309)) (lf 3288703017) (lf 119311307415701) (lf 3547567)) (node (lf 102815008776339) (lf 1107989974220062870) (lf 139103053717661) (lf 3178833)) (node (lf 2886000675) (lf 106115624206496) (lf 196819561496646) (lf 10470088732)))) (node (node (node (node (lf 1597603) (lf 15033171975) (lf 1597603) (lf 1597603)) (lf 55528894275589) (lf 55531042021381) (lf 136355080077512)) (node (node (lf 1302663) (lf 125355869110316) (lf 1302663) (lf 1302663)) (lf 102816082649251) (lf 15906480269) (lf 140754200363224)) (node (node (lf 7822230220957683957892) (lf 13893173320) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187619) (lf 48933972287513) (lf 3227943)) (node (lf 1302559) (lf 855786745484361882) (lf 53332555735073) (lf 3490145))) (node (node (node (lf 73735) (lf 13087473688) (lf 73735) (lf 73735)) (lf 125905692565637) (lf 113263053914246) (lf 59930162339885)) (node (node (lf 11879456905) (lf 102266795671606) (lf 11879456905) (lf 11879456905)) (lf 97318390243469) (lf 101553310987325458780586000) (lf 1153060609606910172)) (node (node (lf 2214797335) (lf 123159530176596) (lf 2214797335) (lf 2214797335)) (lf 3557187605) (lf 104576584825608357357961242) (lf 3522869)) (node (lf 1318945) (lf 1564735) (lf 9445746397715736690848) (lf 3539307))) (node (node (node (lf 110512261111941) (lf 109961632350236) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 8560262142083443753096) (lf 202317388120112)) (node (node (lf 7748434236364146507923) (lf 13893058618) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 1744981) (lf 141303889002688)) (node (lf 972865490711134344) (lf 3691307031) (lf 139103322218715) (lf 3375433)) (node (lf 106113677893785) (lf 105015911309487) (lf 130307766132963) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 13892911144) (lf 112710479126669) (lf 112710479126669)) (lf 792726454291169416) (lf 1679437) (lf 2056419)) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (lf 4362477609) (lf 990909030104334484) (lf 3162383)) (node (lf 981886983952621714) (lf 3691421721) (lf 9298167940976811344028) (lf 3473749)) (node (lf 15235063971) (lf 1153027620231053472) (lf 196819158614054) (lf 12080021511)))) (node (node (node (node (lf 78582687194285503361908741) (lf 2031623) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130211) (lf 125908377215173) (lf 7315742763)) (node (node (lf 1695919) (lf 102266661453876) (lf 1695919) (lf 1695919)) (lf 1053944579064422562) (lf 778319) (lf 1007675)) (node (node (lf 3691192343) (lf 16644636744) (lf 3691192343) (lf 3691192343)) (lf 3959840787) (lf 123709622493337) (lf 3522857)) (node (lf 4228112407) (lf 1126002723126591642) (lf 12986944728738332016672) (lf 3424613))) (node (node (node (lf 1122439) (lf 116558433779736) (lf 1122439) (lf 1122439)) (lf 8412490009117514285188) (lf 99135754527527676485877828) (lf 139104127590605)) (node (node (lf 14027202705) (lf 109963377180726) (lf 14027202705) (lf 14027202705)) (lf 792728653582860428) (lf 941365585509941392) (lf 140754468831452)) (node (node (lf 88520954929301) (lf 125359358771296) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 14698569883) (lf 3391803)) (node (lf 53328528777241) (lf 4362592287) (lf 7181475939) (lf 3441009))) (node (node (node (lf 110512261243017) (lf 125354795368476) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 876623) (lf 1657384043480219696)) (node (node (lf 46732801122323) (lf 16644522042) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 12544200348022960848916) (lf 3227907)) (node (lf 32437539397651) (lf 105015642742935) (lf 123709890928845) (lf 3490121)) (node (lf 106113677861009) (lf 860289795624386718) (lf 130307766132901) (lf 3383707))) (node (node (node (lf 918828891648401540) (lf 16644374568) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957384) (lf 5436448781) (lf 1859763)) (node (node (lf 99516339658901) (lf 1695939) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 1540282755513466902) (lf 3326223)) (node (lf 88521223397525) (lf 4362510377) (lf 1826911) (lf 3408215)) (node (lf 15235113123) (lf 680003) (lf 7047258153) (lf 12483354682))))) (node (node (node (node (node (lf 1204357) (lf 13422878792) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 1859779) (lf 7047258153)) (node (node (lf 647199) (lf 105564659515436) (lf 647199) (lf 647199)) (lf 58827831877675) (lf 14832771277) (lf 141303956299993)) (node (node (lf 99516339626117) (lf 15301640259) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 5973385289) (lf 3326231)) (node (lf 121506840682645) (lf 1531963) (lf 778331) (lf 3359067))) (node (node (node (lf 10000375941) (lf 92369177608216) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 8412670172896167502018) (lf 9224444023324234498218)) (node (node (lf 5435957257) (lf 12080242740) (lf 5435957257) (lf 5435957257)) (lf 90673421184014633310388236) (lf 1712209) (lf 16980598971)) (node (node (lf 100615985504407) (lf 15034081376) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 123709622395033) (lf 3522863)) (node (lf 14966595743) (lf 33539064504365) (lf 123709890896033) (lf 3408231))) (node (node (node (lf 40134925950981) (lf 92369446043676) (lf 40134925950981) (lf 40134925950981)) (lf 2751782947) (lf 128107668971721) (lf 1067481769849749676)) (node (node (lf 82814444134824463330082835) (lf 125356540198966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1062946280693858444) (lf 5704933395) (lf 210014908956734)) (node (node (lf 119307280507017) (lf 2064632) (lf 119307280507017) (lf 119307280507017)) (lf 99517749035156) (lf 51133398294557) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 4228309023) (lf 15772442787) (lf 3359091))) (node (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (lf 128104447402149) (lf 1925325) (lf 811059)) (node (node (lf 29139004465157) (lf 12885549120) (lf 29139004465157) (lf 29139004465157)) (lf 3288719405) (lf 117112149942421) (lf 3416479)) (node (lf 102815008792731) (lf 1107989974220161190) (lf 139103322218653) (lf 3260747)) (node (lf 8265006124671624773776) (lf 11806208975238779502624) (lf 1062977070777794724) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 1695879) (lf 1335431) (lf 1335431)) (lf 29140078338053) (lf 46734143692805) (lf 136904835899561)) (node (node (lf 1302673) (lf 13892943916) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 13758931085) (lf 140754200477928)) (node (node (lf 6641530511650192507012) (lf 2064451) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466419) (lf 5973286937) (lf 3178785)) (node (lf 990879889489084556) (lf 105015911276715) (lf 1843297) (lf 3408225))) (node (node (node (lf 13221666949) (lf 102264782405656) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 8412670172895966150788) (lf 7315693645)) (node (node (lf 10805715085) (lf 125356405981236) (lf 10805715085) (lf 10805715085)) (lf 130304007577771) (lf 53331750363153) (lf 141304224768221)) (node (node (lf 1253401) (lf 2031823) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 1008925627771322520) (lf 3424565)) (node (lf 12819095703) (lf 35738221977629) (lf 8302034753247350751392) (lf 3539303))) (node (node (node (lf 92918464454789) (lf 102265050841116) (lf 92918464454789) (lf 92918464454789)) (lf 3691372583) (lf 8560226109437932765320) (lf 7315529777)) (node (node (lf 14161191059) (lf 13087752250) (lf 14161191059) (lf 14161191059)) (lf 3154468903) (lf 14295916691) (lf 141303956119745)) (node (lf 720660063086346376) (lf 3691405335) (lf 51132995575837) (lf 3547567)) (node (lf 123705863954585) (lf 106115691405471) (lf 13134568226422340206628) (lf 3506547))) (node (node (node (lf 9887797112474236461060) (lf 13087604776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318121808009) (lf 1925315) (lf 2023651)) (node (node (lf 86321931657363) (lf 125357211287616) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 990910679573217476) (lf 3383707)) (node (lf 120409073901723) (lf 9076653868811560468630) (lf 139103053652125) (lf 3375445)) (node (lf 11208532131) (lf 140750441922736) (lf 196819561496614) (lf 11274616839)))) (node (node (node (node (lf 873787397950718084) (lf 15033491552) (lf 873787397950718084) (lf 873787397950718084)) (lf 88255274378863047984037892) (lf 97926681079912863791333380) (lf 128108407095464)) (node (node (lf 1433735) (lf 16644407340) (lf 1433735) (lf 1433735)) (lf 129205167055019) (lf 1695823) (lf 2056315)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 53332287234073) (lf 3260711)) (node (lf 2214846487) (lf 1126004372998078634) (lf 12986944728738600517712) (lf 3514795))) (node (node (node (lf 188423) (lf 109961363914776) (lf 188423) (lf 188423)) (lf 125906229436549) (lf 1646665) (lf 139104127639781)) (node (node (lf 14026940553) (lf 105565330604086) (lf 14026940553) (lf 14026940553)) (lf 130304007577765) (lf 123709085556937) (lf 140754468946156)) (node (node (lf 1677910025) (lf 125358553464916) (lf 1677910025) (lf 1677910025)) (lf 29140480991253) (lf 14832853147) (lf 3522871)) (node (lf 35736342749213) (lf 4362592315) (lf 9445746396616225063072) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 13892812828) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 647245) (lf 1657384043480219696)) (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 12544200349672429731908) (lf 3162371)) (node (lf 972865490711117960) (lf 11437260579116744491030) (lf 123709890977949) (lf 3408201)) (node (lf 123705863938201) (lf 105015911309471) (lf 130307497681093) (lf 3219847))) (node (node (node (lf 95118293049477) (lf 116559507521576) (lf 95118293049477) (lf 95118293049477)) (lf 1044931881915957412) (lf 5436448837) (lf 2056403)) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (lf 3288670225) (lf 990910679573102740) (lf 3211535)) (node (lf 1286173) (lf 4362526761) (lf 9298167940976811278492) (lf 3490133)) (node (lf 11476983971) (lf 140750441808032) (lf 1908841) (lf 12080701492)))) (node (node (node (node (lf 9463472261) (lf 2031751) (lf 9463472261) (lf 9463472261)) (lf 99517413499043) (lf 117111478853765) (lf 13355992207901063921706)) (node (node (lf 927837191354318982) (lf 105565196386356) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 1712335) (lf 8255266875)) (node (node (lf 3691175955) (lf 16913072200) (lf 3691175955) (lf 3691175955)) (lf 12282405043) (lf 136903762026697) (lf 3195179)) (node (lf 6375596055) (lf 9224227823600260169882) (lf 12986944727638820388896) (lf 3457381))) (node (node (node (lf 1237127) (lf 123155503644696) (lf 1237127) (lf 1237127)) (lf 8412526037914533249156) (lf 99135754527523827993837576) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 12214460470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693907620) (lf 1008921229322190992) (lf 25636585566)) (node (node (lf 84122774184073) (lf 16644833376) (lf 84122774184073) (lf 84122774184073)) (lf 99517816152213) (lf 9224371956933029675162) (lf 3440955)) (node (lf 35736342732817) (lf 4228341815) (lf 876643) (lf 3457393))) (node (node (node (lf 6198790635083801870468) (lf 16644276252) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 2751782921) (lf 12175328519692063703106) (lf 1007715)) (node (node (lf 29139004497941) (lf 16912957498) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 12544200349672429617172) (lf 3252619)) (node (lf 50031738724379) (lf 135802505322663) (lf 139103322218709) (lf 3539273)) (node (lf 123705863905425) (lf 1581121) (lf 1062977070778040516) (lf 3408255))) (node (node (node (lf 385041) (lf 16912810024) (lf 385041) (lf 385041)) (lf 1044931881915941000) (lf 6241755205) (lf 1728691)) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 1540279456575832086) (lf 3522835)) (node (lf 121506840682651) (lf 4362510361) (lf 6510338139) (lf 3424599)) (node (lf 8338730055520019054755) (lf 811075) (lf 860233) (lf 12885426183))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149434a4b0d8cc213623b8c771087e1f643ab4aaf881a2aba585c25513792c2630785e2960f10cc2f84b05860e0bfc04f4a058a2e2812384c66d0a361b3c34846ed8dda1c2237bc6f701152c0e4b185ce960310cc57fc5bb0bd92bf6082834292c7258c19e4afb82160d0a0d6c1ad02e92be603c82c495ef14ac3484af581161db43ea86f495e71d341f34af18cda2bbe365868e95db07bc4de49678cf219b400880c912ce0dac16f836895d7122424386bc95d30ed41f84ae781ae1362572c0c906852b8e33c834095c319e45234adf876a0da2502c4ad0b3d1d963b2845e93df281456947c78b76130c26d89ef0ede1f743e34add8a561a4a56dc40d0c0a174a55bc0d1156d2b662a58ad295af16ec31885ce95a714445694ad5881a281a569c40d09bd2b461da8366959f14a43484acd8d961af2565c1d503252b2633a86110bc12b1e07284da958b01d40c74ac383aa1af4560c49503252afe0a18274957b18f42f04abb84aa0d9a3b3c4230bc91b8622f86e10ecd2ae616d81f705392ade0d48174956b10842f14ab1953a08bc5584ab3863e0daa558c27b0bc2178c2468025085126060e78980955f16ec2e6476181220c1c1ee83f48de70e5c1ca86ab035205ca037c4ab0966117c03787610faa1bca54fc559153d2ab62c0865b09f61ee43bdc7dd0ef5090e19383cb073108ee11d800904852aae0658aa98a6e05ca553c1dd06120fd2552c60f154708bc13d4aa18172027a54fc4cd09e92a7611784250bc52a6e26684ee9533040c27946d98db21d8422f4a978b021b1254ac5bb0b9d2a4e3eb86da9523130c27e4a8f887e029c21e4a8d848a2a2e2dd85ee95131a741c54a878cc61b0a542c8b1041a250a3b9c7d30ee528e60d18a3895070c0c5344a8194ea027c53fc16707ae0e6253ac28f14e929f618083ed14f70b7c13e4a79883a177a53bc5c50bc11d8e3b1845e94eb0f541cb4a73929229c652a882c94df147c3494a6d863e0d0a373c6e70ee2136a535c735067929a610c827494cf0a441ce4707864e059c1eb8a368dc71c1c22f86e30ed1299614a839694470f345114a638b021b0a529c1a107320e740d28a528fb70bf404f46ef8b021bbc3ed86c294c3095c1ea836494bf184c4f84a2b945623b252ec3ad074222124e1c27d03de09fa3d2c9c30f49296e1e5836894b3184c52a4a5784ae027a52ac6830d25294e16e809e94a3087413d4a4f808610d2526c21f068d292e31f85e09493123424586b4948f08b41a04a458a5227a2521ca1908a2114c20d84be9483140c5034a3f92d61742516ca2d141128f63398340947719bc2f04a398b56079a51bc369146b19b41cc4a33883a178a518c21905fa094c13c4a2f84aa0ca41b54a2d88a6114420c84be945727a44794a2983c214a40aa4a27802e2896200840308a1288e1e7809e8f3f1e7c3e087749437095c50d83d1144319cc1b6499584aa0ca41b2494d900e23dc19889951299287e16c8a1d834a027a50dc3d106c9286624f84a108a5285e29589e6929b229440388f712992856180809e942719742e987bb0f371f643cd4a1184360d02507c32306812836191821f0681282e26684f09413114c2288485085d1ba6374879093c319ec2e289e109e5281e26184da82f70ea40bd47238fb21c8a502c59f136326c43b84a03864a2806078834292e725cc3cd49ff8606089413a49fd8d4e27ee31f86b693f314844fbc0f302a51c7e3eb871e93eb1e6c37387bb0cb927ce190834093e314ac34a49019202005a4f7c4c30cd527b629289e893d714ac293893e93d31b2434a49e78d961a524f2c8131246027a4f1c52b0a4224e24f0c0f3002d255647b880712a91e763e9879c919f233c3fe801693bf08b41a449dd820a14840a949db8c1e24724ecc89f13af22cc36588b08e2f1edc38b49d58d061a424e9c60f0d29261e4c383e68e031d443ea870093a31afc4e7c99f0f192736336869093970c941a149c98cfa178a4e3c58109f9271608286730685270e3ee87b893830efc36149bf8116117c37b87d70ec526f61b3836b035e04aa4ddc673068926d628d89b493731a9c4dbc56d0d7126d62af84f08f2b1e5c3ca49b38a461a4a4d8c7d90f1d26be32a86bf135b267c3dc49ab864a03e41a149a98d82261e4c387da8f531f4c3d447378dda1cda4d3c60f0bc126962a581c30b31268e0e183e693431e644cfc7dd0fb52676086834893371ea43e987e093330c7c1b449978d4e1a024cac3250646005a4c9c5810b31264627e898f8fc226363e9877e9317133434049898c521ada4c3c7dd0e911cd63768734930b1bac399498381e6133c278498183be027a4bfc7c70cd525f608583468dfb022c37186fc92f701cc04f497983ee096a3bbc0d706851bae375877692ef130c26c4975858e0b0c0f8829c92e71f643a549718a461a424b7c4d10d0125b62dd820b0496173c2f7896b8f3225a63ee87a492cf005c12c80c906d52596003801104791b7e001808b0db61f5c37b46dd80061b7c36e49638e6225863e0879e8e9b1bb43a6495f8fb21dc24aec00308be1b743e8876492b7157c35a472f8dd21cba4acc16b0739255e112834092ab086c115801692a7234446d88d7081a135a237c46f002d254612785ee929f1074277494d86820d0c07881010436005a4a5c371116125261b883791055) (ReplayFast.packedGroup 6 0x2e8608380f50f99203e46a880e973f18c456d40d3831a0d0c0698b9d86461f42407cb93101d2e165c98b8497370c945ccc0f506852e5e34e86c0972b12ac4df4b938d721af435186a50c86002a5c8c19300520d225c7c013002a1ec25c6c20106812e2e34e8a629713267c3604b878d721af435186a50c862df25c2c6b90d7a1a8c35286431707005400987ce97032d1c2cc480f8d721af435186a50c86082600a8013119d03a600a80130f7d01ae35c86bd0d461a943218047802a203a00ec0e900d6103c023820900392dfe428854b098616045974b7d802a004c3e64b7b8d961b244764b7985061b7a5bbc63112d92dd61058ad696e7141441f4b7186ee0de44134b6f8bc617845b6c48d08512dae1428a8896d31b2c1f88b5987ee0b645aac3dd163f023c18549cd939a1ae2589c1a901a204b2530c0730579294e33b84f0949f0c1417e8b58946b0c9c148821904aa07fc337836b06ce049c1ea809f00ae0c1413a412381e60494091814f1472015c04f4967879628941f682ff160a049c4b34a2586060fb24b3c32706ca0da4336839705220962488c29116be0052486c32f16aa004a484c4b9017d2416355853e92030cbc196846c91fb23ec5ae82c3091e13d247dc491091a13d2409c6ab10260e6247bc16707ae0e52471c2ff060e228a45dc6731469048e19784cf024605b406a48a39446027c0b38394906b14dc355883511130cb41ce486f8cee13ca429c67f09e920d6355846d10260cbc1ce481382e211b2407c0130fa9203620084f4900723a4149800b11d20a4414987ed80261f223eeca4314491f6600689668faf025452944a18942293a00bc817002d1f4641187d08f9f1fac3e747cd903e1f323e5c7fb0f951f2640087c88f831fdc3e047d5902624023dfc7ed0f7d1ed640d87b48f671fc43d947b18fe61ec23cbc8070f2d1f4e3528a6088e7203c2394747901a1d1a201c0430805192e020864a886b128421a4763901e1d8a239c80308e5005600a84728017002c2394013802611ca00bc905002d1f4648880168f9f20d400b47cd921a005a3e5c8bb002d1f2647180168f83228c00b47bf90a6005a3dac909002d1ece43780168f63222400b479791ee005a3b1c8fd002d1d1e47d801688db11b400b44038806005a202c405002d118e23180168803100400b4407880e005a3a2c7470e891c463a387108e171d1c38547158fa21c523a7c7d70ec51b6e3eb86da81171f5404542d38e9e0b4a063c74f018d1c763a7871c8e4b1d3c392476b8fa61daa3acc7d30eb11c9e3ec87268df31f6437c401d8fb2007239ec7d90e791bd63cb86f48f071e5c3c1475d8f2e1d723d5c7c10f7d1e263e087aa8eb71f043ad45358fba14d2335c7cd0cd51e1e3e7866a8ed71f2c33547278f9219aa30fc7b30c3d1bfe3da861e8df31ec430f45358f0e14d237ac7890a69120e3b5848285a71c9c16940c78dfe031a045c6f501151b9637c808a803b1b9400e4a2d88162c4a21cc50b087128965128a2c92cf004c4b3406f893201ba558c00b15611d86047876095030c9c5404b1187fe2c42529c09b14a5278620389e0941328945044ac39482278a4b6c5fd12d92a4e2848a9294eb15bc5614a4f8806293a51bc327146d29862668b1e949b0c9c53a4a39864e29824ccc0bb1471105e1918a4c84a300e41284121806e0482026c3f9082d00d601a804c896b126425a49798d062662214c4010851018e01e806280bf00f402f4061807a018225ec49f097912fe24f84be8977127c25d412b807e04aa096c03f0259192e16d897884b3010412c425b8082096a269c40509a5109e200842688571004215442d880210b2252c4a50c951936252864c8b93101c2e4458d894616322c5c4a30b1510d6201843480cb00f40324b29807a2ca20a4c03d02912aae0c18aaa9527130c08e84fc87370e6c045400380062a4c3814b678cde179236dc6db0005013e027827496cb1cf43ec87de96c70e343a1c74f0e851cee3ee873a943f02e450f497f8fba25fa5b0c291072d2d7e354839696bb124424982c296b7089c13a4b59967e027c193803f00820d9259fc8d5167d2d5e02e815696ab1aa414983968f6f209c10688408e5716242c389be8873165c21c84fa8e1f1edc39541c78116071c37a87d50e1d2d4e048808f07b92d46251849f0b691bee12585f287371edc37d4395873619e41ca4b478b022362217c401085d295e1b48367024e295a218c431168d2d3e0ea81e10ae92d3601681149697122c243844a96930f4c1e8809e968f10242254b458422081c43d4b43861228525a0c057017d15ee26184fe8aeb15ec2328574954701545514b3f8ffa027a59ec669066a136a59dc22f0bc12ce610c829105792cde03981d303251b5e3ea86d700051d4e3e88752966b16042cb4b3380ba09f222ac52b0c26017422a4b318bfe10cc21e84fb0ef61d52597c11d037a13f43bfc5990dd31ba43bf4149816600840a4805e965b1a0c1b6826d0d1d2cae18183ee965302cc010814900c126164b487188ed3261426c445f8ed2117a593c51f02212c963698690964719c42774b218ada13c258fc5590a7d28761b5836905be287258ec36504ca0d1258dc6a904852c6633f8346962f130c283840d09b61e7c2e64b158a56184c02e8450962717fc20785ed162316fc2e0895c961f)) (q (ReplayFast.packedGroup 6 0x21a436586c910d621e40e2851317992ffe1db871d0fce1d341f382f10f6e218a5eac31f07460e945c2834310c6211c01680f5141a1eca5e6c31f0d06130c5f885810fca1e0c3ca84fd0b32045c2a5836b108e2e141a181ef005a2e8e07a87b2850b21dc14288268eb3002c00a80130f650a16142837f10d51c761db8b9685431a744bf42858fe221d43658c0310c60a1434186910a062fd42fb831301ca2e8c438871d10f2130c219869d179215f42d984a70eb20b941fa83b50d821f9c3a1873515120a8419e475989861d6432d4bc98d3a2f423acc4330f721d643bd813709fd1c76365871d06261b2c5fa82850fe221d46018863174621c425685f717992e8e2fb86cb01ca18345a2833d0e3a2ffa142c8750fe20e9c1f883f71802218a069cba3050a251c46588df108a305460e893b18322114069871d85ca0fda069c69d01a61a0c34885030d1e17dc38e894518361834430891f00962f0c4a084c308662f225e1c1bd0a9612b45e1471d8d3a140c2fb831f0d062f5460b89410a4a247c025840d0986136c3b78779133e1c74130824506ce307e1da86c0982f1a7428185f71262243c41085bb0986160460b86bf0ede1e643ef84db181616f43938413082a0c6c18e895c9833211460c8c1d870623ca60cc8450d9e2504289831f0d06208c57284c3182e1dbc5ed8861170a0d0c0f7802d1831306e18f8b85068608dc1118c1981ea1f4260bc5810ef6267c5488b8b022e0ed44bc4ae5863e0dac57289bc982b21141c088b29823130c3934ac58b021afa142cba3050a2b144218c0d870222c2315c4a70b3916f631585bd0b9d302e262854309b130163158654970f0f0c3614ac591ba301435c86a3125e1a945be866d11920c7c35e8b870c5218f444b8943181623c41a18341005a08f456280110221302e30382ed18153016464831f11ba24bc60288f10d9a0d0c1a0893f005a1a746068c110cda1a8c3528b7d158a304e3ec8110958b0c7c40f892f174207bc1b3836b16922adc5624c11912e0bb435d8629181f16044d7c601135d3036366831f06860d040168a0d0f9a1f6418f8343068200b450687cd0196033c49786bb0c76190c15b8b7d07da14fc1e9858a97fb2ff435d4c0b876e30265cb8c07935a1952602c38310852e9e35186370d750a165d18285107a230c5d383811155011e0058046974f20f45d3806b17ed2e9e365838311d50a165d18285174d300e1fb83f118030f4c582428587020a1256bc88315ae231a5ffc7310f561af45fec6290ca92fee5fa888297f322f45fac6830d1d2ea64748ba897b30ed45c440e9801603a2372c3bb077a1b925e9c5bb0bfa173a5ddc77512c217425d3cbbb17462f645fa8bd3113e2e9c341868f0bee220435e86b907ee0fc431486970d4a0b6418583b507a62fcc05e88af041616342d988ad14c61f7c3cd8a9497a72f645fa8ba5974a2fda5e4c75917a6196a3acc4330f721ef43bd875909f62f24220475f8866130c3af87850f5e110421f84fb09fe17b4254840f0b0e04645884bf78d061a3c18f86bd0d722e141a186a30d4a17740168647047a125400881ef02220dac55b818e97eb226c45b8b69974a2da2576c6830d1e0c7c3fe880f15d92fce31e863717552fc634e83b714c52eae4548baa97df082c2e74bed86ce0dac0d78beb819204aa5f4c8c1002a002c00987ca97771b2c5d1828517762f9e1c188cc97cb257c5ed4be383de09625ddc6cb17460a145ec88b716f6276434185130d3a0c7c2c08bbb0d7d2f861058bc78c622f1a5e1cbc30cb52f7e3ca87c297bb03d43e44bdb8a2603842a584d897b30e0c1424bd785be09625eac20117092efe12c8bbd802200240884b85863e0d023dbc23306810a16417882d177a2efc5ea88410f6e0a1212fc25f087d0a16261831310721fa44198607170a20a41d382ed0c6216ec2e787990f461e6c4bf87250e6a1eec34f86a105560a9419e865d08fa0a1406e80ed12b92f56341837d10622e1441486910d1e0bb428185f70c1a20dc297843309861a745e68bd3894e16cc2be8bd18d7e2f3e4c784fa94270bb431884ad14252f3634e865b15d31ee44cf8ae90d812f2e20685d09783150c2a4845e977f1b2c1be8830977b20b434187eb105e20ac18f8bbd0d1e2efc5d28aed86861af41a0802d0bba08f40088aec977f1a0c348831f177e20fc292883709861a3c2fb8503178210cc34e83b70d821f943f187830f5613ec32d8bc98afa129c2d94bbf8d1e17dc348858f0a5e18344208bc10b762efc5c68bc78b9e2f163cd87bb0ca92f0e3e187950b3d2f0617682f5174a20a25dfc6290d792ef6416831f0d0620bc36586c9106220fc34e83b70a0a16043618bbb8fca1e0c548811706d20dac16f825903de0d025d1cba317730dec4224bb78eb21ef25c8c5bb0be1034e06b80e110c22e440694bb58052064a104c00b04112e8e5d18bae97671a9435c4b7d80162df25c3c92f170d2ec64978897170f2e4c5c34baf86f6210a2bfc57f0b0a26fa5d1cb7106f62e8a035c923172601aa5c7c00b171d2eb626384d897570054009800b0f812ea600a801300161f225d3c89f13b222a456686b9172618ec32186a5002a004c3e04ba58d7a1ae433c87ed07ee0adc1a047ed8d721a9435e86430c7623a45c980150fd92e8e1a588310d962da45c2c83b1709) (ReplayFast.packedGroup 6 0x142c2f687ad0f521e0c3f0850106a62a5a61ccae30d6d27be3ce87bd0ca5235646a86bd0d6e156c2b78c9e8a2f145c25680e1037a152c4f74a15995230e45a481cb142a0fba654c1d906120fda63fc0d701ca29b444e420984121ae435e86a518fd082646a855b0ade31fc10486a30d6d328e3658bf5116a328c44e8cab142e32a2655c8d10d962fd445a8ca3113a2ddc57889e7168e10cc6554cad8a963292655c5030d721adc2a08cab195a235c07584c3109e13ec2ad877d18fe32be4af8952995b148c2b6882f01be213a655c5410a06329446b852319530dd44174ca58986136464684fa99471b2c5fa88b516ee279c578868f0a061ae4339854106862d1c06b84eb11ae130c26c876f0ef62a4c27d882f086614ac4684c8d92be1df25bbcca916ee279c2928caa96ef1b2465188db195a235c5bb852519492dde3648c8d195e221465188db13aa22d4655861316ee21a2657c8d5101e158c2aa8caf0d6d32ae65188db195a235c3648ca591a232cc3148ca4991b235435286a304121b242b186bd191a236c314866d195a235c348852519662342654c6c9195232ac46b851b0d2932ae3648cab0c5232e429288d11966323446d4cb38bf632ca65cc9e9195332ac31488cd0d9217dc65688d7191a236c6598ca911a132ce2dd84c30a0e32cc2068541196f173465ac79f09ad32ce2838433098616ec2068b170b9a1e643d0877b0eba13fc27d843d087e15f425381310b5a14a44174cad99561b2428d855f195a1ae254ac5f7152932c640786b90d46191a657c63b041132b646a86770d4a1a8c277848d041132ae3648ca492a7130c26a88d10a0e254a654c6130a4a21a43488683194f0ddc45a4ca591aa1adc35e86a50d46158c1044ca38d923232650c60d0bbd327e3518208993b040407888ce9937146c3484c878a9612b428881c3190d31f62198bd08ecf325c2ee86370ece31f435c4c99992e203c31d8c7c992f1adc35e86a318f91d9e46a86a50d4631fc3b38208992b0c8c5854c938cde07ec349827704f6147c05a806098fb23542ac8c7c8ddf0ed4377878c992310cc5564c8f845a183c1a286730d1d323646a8c8d0d4a1a8c63f82090ac61af2646c6b90d6e155463f4c8b8abe1b2435c4c89980e2b12643c59f17be1972642c6cb0ce61a42641c4ad168e2cc2640c88505da2ab263fc8d50c6e18f41044c7d8ad2082263dc52109e52bce0da8af298f3184c3494c3b9876221a63ac2db18e92d861968b6098ef0cbc0b4839898eb07dc14d4c71886616042f6859d0f2a1eb200ec5f701c2007443f86130c1e247c4a28c6f881a16ec2198a070c3a1dba635c22513e530761128b84803b31ac00e86cf1839319e0168110977f0c7c1b3401d84ba13540bb812f18e22514306891f0a2a00743c1838311e60e0445984330af6045c08e88cb0d060c7c633897906d60f445df401d8702007252dc32714b500764598c71128a183448f804b0a2a17dc4988821003a1bb43af401d8f5a31c44a2860d123e10cc261804b0a2a31ac07085f7126220841bd8c6f11961a2418f87b7113231d408b813b09fe06d43be8781003a1d6c22084a70986045c27f877d12be03840978c3d08fe15042a385b3036204ac0608b110bd931d618f836b18e709142f94c718b96097463586170a4a31ba568c24515a131be1bd8c6d93aa232a635c94118d3152c0de8513132631862a580e118c1319e18f8c4518cb25e41b58c6383de0f4412c4c618f1e317e4af8c3c98bb184c2974c5b805e10aa437c86f0916294a62cc4c90996257262bc29903fd3156194832b08011b7e08d81190dbd314e20e85e318a319ec2794c4f8d7e31364d686528e172d1c4e8461d92d217b20b1c38d018a0e2c1c6861d02c61c2c22f4b0f8c1a2c3a625c60d0a4a29524e8c9d10b2d31264248b9b0f61311e42681070f95281e2848a06988b0c7c1a24c438eb61dd2620c37b070622da61fc32506461f3261ec50912ed30ee18f8b85068600b410f8bdc98732d241f844c7898e136a0cbc197033e166261bc10701ea1f5261ac589137d306e1a08349064a0c8c60d4c33864a1f3a0cdc19b071930c642d80f5020e005a617c3250f95241e24c8652903324a44838819137d30b65d386a50c7a1d62615c5c50bc92bd657a84b4985324cc00a800b00261f42613c4a70b5d011e491804697071a94351883b00162e0a612c6a30d4a2eaa3f6c7ed110d308e17682f5110d308607a8c1b820e233a5c1c83b0d461a945c145338a66136423f8534983303d408387ce982f126432d478b880a101c34046e1893212742ce4551895615242cb447f89b211fc26d45358dc21e2c2a844c5898a057c2a385330a6930061fe83f909b52ffe31f86ba8a67131429984d8970f0ff41ff897e96d31a742c28b86850b1a741e086c081a7034c43f887d050a2da45b888668eb321d43ac4b69850a219c5ff886b16d2209c1ba886497ff1b2c5b8886a97ef1f8c3c485ec97ab1c745e6c76b0fc12e264318a0d17120c943d98ba5820e2e8e118834897130d041a1823117450a16434828510ca21dc4138c01174a2fdc42381bb050a21945ea86830d22140c4138877063e1ddc5e6887109861a741db8bff10f6103426d8b890edd2fde18f887517ee0d0c5068b93174530562c7852e979b1a0c34885030a4a21e40e28bcc9803))) (q (q (ReplayFast.packedGroup 6 0x68c0a94d09859617ba682c1d91a09341e10488dc9a0b072c04f40a7831a062c249807c814b029c052859c9a0709d432582bc9a031b3c0ed83f699ff266c5804cfd8d9e1a5267dc40909dd33e620784da99ef323461e4cf58d86273c2cc40e3823a10cc2bd40db81b6038c36d4c07980e1b02679c60f0d2533c633884f299df1e9c4af84d699db103c2058b1099d719c44b84ce981ae01140ab4ce78f1217ca672c7890ee9338e341897096ef07640e58b4916ed33863418cdf8c1e1a3a66ec54109b131f6264858718f9336e1dd83bd137d33663098a6e99af0084016827a99ab0094018827a99a7011413e4cd1895a17fc3294ccf8bf2173a4b9c97307cd310e06b8c448887310c22147678ece1e3a5dbc049096232fc5db865a999b0eec1248ccb8d82266c2f94cc38186048265fc5ff0866110221cc7950872135a57fc5f915fd32f62fc8a8a98ff268435f4c1f983e0fba610c5250d252f863418c9a91bf10242e642098412237a5bbcb0507dd2d1e214863d09162ab635d86750bc11ff6256859c8bab1b0432f85ec87c726343f086c4841308242ea88cd16ee1ff455686730d0610d43428687197a22d45a383e306ee0de41dc83710d8a2344434882f113a1f8c02e8cc30f56114c44284a705e2196a556c5d5119a2ddc55685f717c20f8c4684be1955a17dc2ea88cd0c26183443488db05ea0e0c1be83770b7620bc44e88b5063e330c5f0888487c7236465f850b07c52ab62ea88cd16ee1a4c2818c2111a217fc63f83e387c62ab2638c4330be52ab62ff88d9095a31fc2198c7107c219945564c218a0617544668b7711b214ac28f882f168e235c0e2838306f20dfc2618869116a227418f8cc704aa3084427854b19932f6c4d8c9b10b3130866108342998f0d9c1b583b5022e26443624cc5820a29b2661c3410462283450088ce998305540ab80c9025932fe46c850b18fd32f62ea88cd0ce61a0c45a837706e217e4434889d148e236a659c67d06d132c64cf8ac4995f26c426b4ca7952e2b141de8699137d320e34c8c829947130c27d4c9f8d362b1264cc43d0bda25a43aa4c97822e0552648c6c10d8a1a642bf4c838d3626fa640c0fd068531fe46c8b47152e10cc3f287e30f061e24630c4fb183719942f64be7820613cc012815297a715642784b958fc21afa5c0c41f15312cc62598b948e172f3435f4517841a2f4a104cb7711b208244348be717022344256868f0d22183c28188db0a2e20bc4b888d7081a130c65f8b308a2f08244348be70d1e183c46d8b8111a21754466870b05e222145bb88d918c222741128c1b1932213c28b88d698c317541bf88cc9827184c3474be7841221a42ea88cd16ee236434188b5168e0ee454b87e50f062f9c60988d097cf2ddc46c84ad0bfe2f9a609c61314be1a54417851f1526235a5f3cb7711b217544668683116a0ee454b87e30f5619b44c486528e172ddc46c85d5119a2e0446884ad0bfe1c2c34188b50772196c54ac9ad152d1c2e5c088d10bfe2ddc46c84ad0baa233434885030e1620bc0e2865b0f861e5454a470b8d22140c5c088d10bfe2ddc46c84ad12e21c2a4a9c9530cb52e0610488690baa23343098a5f105e2fd41bc88b495db12b4305865a91ab1a942ac86b8841317544668209194d203e407888484131a0c10485f70d1d1d9e4af84d884131a0c3b3882f0d222ddc46c852b11a212b410486290baa233417a88d50cb52a565a3859c91ab1a0c348850316ee23643e187950d7a150459a47678baa23345bb88d9038a08243148c970d7a235446b8541109e144c6308b8084131a0c34786830baa233417a8b7711b21d9c4428a95105e1a444b8852b11ae234464384ad109e197440787bb041215046574a958baa2f9a3b3ca950ece234254ac5d5119a0bd430688db0b762f145f747678baa233417a8b7711b21d9c1c1882e8ecf12b4341869112e2140c385c8d7098632422eac6cb19461c2c2ea8aed10d2185c28f8a948bab325c2ea876695db1b2c3858c970c52328c2fb8b7711b2183c30988db11a216ec25684330ca6254e3d285ec8e172ddc46c870b105e143465188d70986254c434860f0c26236c64188d092a71c2c6518b7712a618342978a9492a71c2c4178953070222724a9c70b105e254c46d8ca30d961c2c2dd825d11ae20bc2fb8c7f15da29b45c2831f0a8200b461e877512c232cc31486b711aa304a54ac70b105e1b2c4ea895386f622d2385cc9f0a5623445bb88d91946254c46d84ad086632f4434852311ae130c28185f70e1618fc640470b96ee236464f852311ae1b2c4a988db0412213c2a5852b11a212b428186b70d2e1c2a4a9ccbd10d2327c29588d10a06328c3658b7711b212b44a987750ee625843c88cb1152a18c4442880f0a822d1c2cb4cb184020834105889d110a283464ecc9d0691254e64f852311ae14ac468840d0b96130c28186cb16ee23644a984db0a82152c06b884f14ea32c435e4cbf96ee2d1a65ecc9f0a46235c261852b11a2328c2818b7711b2183c46d8c83881a320a65dc5ed0f5a1ea43c187e109f632e63308ac49967173c100820d0682227264fc6cb0d222ddc5a3866d0ce6275445a8ca311b2327c4348373113a0d0c1a086b90d6e040407e810501e2177424888cf0ae6087c655c4710c8d327e2fb860f0c26236c46885bb0866) (ReplayFast.packedGroup 6 0x86c1ab8d8b1356363e3e48d8d8d961f426c5c8eb1b131b2c49d4d87877e2e5a6c2c4f109de03e42004d8185f208941ab834f0c2636046a18d8389aa35545ee858f19fa28aa6c0c2f9044a0d5c1a785030a4a350c5eec4d51afe2f74115821b0fa20c9451e4bdd898608ac10d86cb116e1f242c0832517ba2cbc4284d7f96f625026a1c3791a8535f616e829a9af7230c1ba88aa9aaf22b4669c3751189332601e804104f92f963098bf496ff0dfc47546fd87960fba374c4c317b61dbc3bd858115250d5e30986950a4a147c281834f0dd21bf41bc835711da2dfc4754b9997ca1df21abc6fd0dd20be41a786130d2a147c29282e5182619cc3418a3d0cda0d5c10d822b044a0fbc1a18b9902221adc06583cd073a188c14d435786ea184c34a85250a3e140c3fb88ab1ad622b442584c3023a16046bc80e1037a13f41048785077e0c64376873706ae04ec1228cd28dfb1ba41a786130d2a147c2928c130d06140c46188c5109a130c2c086fc97330fbc5a983f7034a079237ec54b037a3322374c2f9069e184c34a851f0a4a0b9460986730d0628f433686e90dfa358410d822b068603d43e546fd8c261a5429288c50b0223043fd85031af21ae41f783f7041215041da81b50df91ba617c834f0c261a5428f852505ca304c3398683147a19b41bc837517ba047430986950a3e1ae41fb8187068622ac2618525115a140c2c084fd0dd22e625eecd61043608ac5ee83429733184c34a8503165928f649d89411196130c2c08375152622cc3be821b0456257c3e88bdb173221821a7c2f9069e28f44168d571089333e2dd8cce9aaf1b2c418894905e208944144a3d9aae28f44204d5785f20d3c1148829108a1b2c1788830947b1a0c66c883d069e0be430988450d961b243498831107e140c1f082f1098616041f1882909fa089c10c81170f9e0cac1f2c36b048a355c54b434f8c262fd4309882d0d2a140c28f883d0a4a20fc4228a3d0d1e19b43398581098620ec3f582f905ca0d3c34e82091af220c41f289490d720d0c2a080d70ecf1d9c2cc4d7987de288c1e6805b1ab309f46a4c9c304b50d3e2c084c306a61e3453187df0fca1e0c548834f0e4e16ec420822d129220c4596c6b907ee15040da8598947b0b941da83e107de20c21a9c5810ef6267c548835314c50be617286131a7a09dc13f82451a920be441d8a3d0d2a1114292883f1ab220c4596882d0d1e19bc2f18841197a353c3d483531ae31f8454b4d598d1e19cc34183411a8f25244164a3d85f22f0417c8a3d0a4a20fc343861305ca09fc2228277048a20c41f0883105e220a46b48a970fc61e2465e884114e318fc2f34a3d85f22f044188a71105628f463c4bc18d96211237ec69d19e90be66a38d490c260b9413f805504ee1a4c22285251ab20be2328c54b19e90be63098d471ae20b9469e827704fe1a3c3498525088a35a466c8d4900aa01041228d611aca095412b809f1aba0654094832b06d20ed41eb82090d3a35d445087f5114e22ac456889f0b02298c1f282f905d21f943f18cf50dfa1e543c48bc10b3a16fc32885ee9aeb1a741bf831311d62dec2618a971aea1f7c2f185b90e4d35de1bf88f29ad31a4c6b4868e9aeb0dfc18988eb11de130c2dd8d73979a1b026b8cd470c260b9413f805504ee34f46b84d598682091433e831f03f20c942f180170f6a35643e54d718c262bbc6b7834103f20c943e84b2d8082095c5a4809f07ea068c5964d6f808224cc45983751196095412b87d11ab70cac6ad4d6d99621dba6b5c8a906ea23026adcb491ab535a629286d29acf0c943e44d6591520dfc4744d619a8a354c45b4d4586fe35126aec7c106fe1f226adcd4d013d351e34186731ab60dfc6a34d5b8d0619cc6ad8d61116d356e34186730cde352430982e504fe09dc1228d5d088a147c29285e30682356c44d88bf0ff222e446288c7118603942c08d4f197a04d408d87a70f5a1ea44af87950fc2302c362859d158a0b3434c8b309ab70dd46ad8d59115d3576341861313ce232c1ba8673068222ca597c54b165d356608e8d4f8b0232f43d687a90f061f8465cccb909f9352630985031a92353c6a58d590a061a4c1ba86731ac233f46ae4d6386320efc1ab4d618682354a6afc5030d2a14345bd4d5d8a1a356e1a088ac9ab320c44f388449aaf266c65e4d558a062dcc67e88eb0a1220c25b9cb730a12143449a4b7396e620f26a9c89f06ea20c26a8ccfd097d353e2818a589a9b04a41b44d4b8a0620b445b8cfd0a1a23126a4c6130a0629c434986730d06351e1a08d459292226a6a1c2f1110529c6309837f06e229c26a0c6131a7f017413f4d3d8c2634ee02d827e9a7306a40954d3781fe148427b4d3580c60552699c15100420552698cd2f10d60dfc4134d2f86fa0e044184d2d9a5221ac695c37110cd34a61be8373116d349e43b850510f134960038011047d348e13b80b504f5348607580df1079347e1d788f2995f0c841cc40e990ae03a2510ccaf0b2d0d9651083649a3b1ea43f087ad0f0613ec68dc6610d7d32ee219850b0b0232ec32f866517a1346649786370c7a2df2550c1a1154130a635386ab1851345e16e82df03fd34561118a0e9a270eac1c6453f89a2032c29f4d11895a165a1b6c30906022d2404f812706d9343e09289f89a1b049c0aa4d0b82ae)) (q (ReplayFast.packedGroup 6 0x2f422744d190761a042f185e10836108431b87cf09a2004a1a9c6d907c620ac41d87eb05f2184c4a48d5306120c0404f884515de1b2c57889e70ce6140c28f883d06a61a741048a230ea31f5c1f8435389860c442c08353158a2f443dc87df0e4e17a44c486548db30f8c3f586d90cde19c43368683086a20b44a48d530e021d4441e851f1aa11d462c0850506a61e3442286cb16591c0641d87eb0c261a7442282090d9635e236cc613186616042e583e31056163c4198839086e336441e8b730986360439687490ede1e343dc884515de20c44a48551105a0ccc34b869d0d321a6c10486d9064e1d44663825704aa1f3c32c84d909ae03b402646598a82152c412859582d21aec5d3839d066b18fc14d43338c260f8c5778831129220b42c08cd9107a20ac2c78b730aa2130c34985cb10661fa441c82f9086e2b143ef87e50fc21e0c54881170e02150c19a8a4108121b5c00d83330e4e0cf42dc83ad0bc608a441443338a820c3c189833306d208241da86a707ce1aec2ca86290cb11b5e02687510db216fc3b58317062a1b5a19ac0ed01ba0cd458887268e03136426b819701da03740268701024136062c78cd916e620f42c0877b133e3604548882d022e21143098aef10622fc41048a97064e2b7a6c0c3e31292354c3098aef108930ce02a822f04fd2b9624484be87c70f8c309884513da20fc2c08a3d15ca035c4208a1118322094619867319b22bbc41e8b731062357e26187669867284460c882501ae20fc4ab83411052080411586310f9e03e441e8b730986152c26c877512c2333a3b3c1c30a961d9a572c22d147a0d0468a867d064a178c01787ce947b0d241a1821b045630ca4b9c7e115890f8e3098a3d14aa14943418cd912e60f8c47588ed170a360410d822b037a1f245cd885087c7184c51e868315de2954292850317ea336418f8b8514da291c11583e30222003457243e394da1a0c1f14d558c26368a5eecb9b178e005c508c32314212f1e0838d9e947b25cc3098bc71abe33643478c791aaa362c2928d7f17ba360c2c08a3d165e0c9419188610fa2041c1a44d8395de1604597885106820d245cd8323020e1f22597c4c3165d357e4b98bc705f2184c339866d1b0636ac6af89e70a4a36ba6afc6731b56255c3098d5f11d6221c08e851f1456366c47785f91a9e18c41a88a95952a19526d7c6130d961ae44f38343148e0d0435b851f043608942488c371b5b36643234dab8ce219cc3378613127623cc411811d0a3e10d434a8cfd1aa235fc4a2850d0bf2353c1a88a970fc61eac32a86311b53255c44c4d838ce625cc5e386131b0623cc51e89411b47149467e4a3d89aa163c2c08a3d152627cc4c682090fc2364e1df8b8a9b07184c4b984d51aaa19cc5e38d930d2a360c1a04d938cda19cc29286871b261ae41a1854106821adc06b86291b461e7c61e4d939b2e364a6ccc4710ae5364e08e84c30b0213f43be895f1b252f1e30988b711961b2c4f38da10a3e149446188c5037a36624b9c2f906f225cc5e386730d06230c1a0821b045626ac3e54bc799b2230c18f8341044a2244100822d126e16ec2fc8bc69b4f10d42274da3840208b4667893c92e70de417c8da312e526a64d483e692e7184c4b98683118a14944f488ca92e731e429288c5063e2e141a18201043608ac11682251862005c49e889303760ec4064863112f20ed44b98cce9b4707146d18d81863e1a0c2848b850686086c115822d1b0232c46d2c7b501ea21726c0c5810a1236026d1c581038a14241bc8d811b4132be3538cae9b4321345cd8d9d06461f2c6238d9f84560d226cec84d17360d041a1821b188d366e3398a469b331604284868f0cda0d5c6cbc5410d71364e3bb8c3c9b03152c1ab43e3904603d40838c950fa10d5e2cc878d0f1e1dec4af8a91026630f21a7c48d085d0be6309834f1b02295429285030d060c7c17c8225045a33641ab82e519922b941f18c4f0da632c45bd82f1112532c626185811b2e09146634c4f91d60bc44484ae5863e1a0c1ef86cb15ca35fc4a282451b2d0f8e47782f111290d3e6c08357069e0be417283e507c52f6e658872c8c5734141f643e586fe1a0c66c8d8b01ca184c66483e511e62dec6af8581098610d4627827d138609146c987c917b60ed454b87df0fca257c3c18795140e2a4420481350c56113a5edc32b098616043418369022e2a443be898d12be1f845ed8ac510a21a5c34e8c770411365e65e8d4f0f52045c3f083691b2b0ed454b4d93840208bc11388ef1b26221a627c02304ca331c194832b0f910f963418cd91b161b2c3678d7f126603943098cc90402313c1f283b507962d24104805b06262e5c13e87e70fc6091439a8789067a32f41d3894504522262627c61306520cac19387d1041210d40188055045e089c34e844f0b02251444c84a70bf218c462743e58d0608041b38369048a07bc1f287d1045e089c4a288991b2732f431887a70f36333a1f2c1170a2603442c08a91131a1f8456286970d3a090c10443e38d06336445586131166276436483e105e21a4c45688810a0608a411382190b02130c45787c107c613f4195811707c936061a78d8106ae35144ec834f1b020d5c6b086cb1b230dd44654d518c26107453c894f08a2112c248805b1aa136061a782f9044a350c6c082f90456) (q (ReplayFast.packedGroup 6 0x1342643c3791b42321c4d58a7098430d041908208979721341bc8850972317ec5c8433380220cca5e4c5fb0b762f2a257c4af0b392f060188852960f17ec2dd8b06973316ec2fd840d01c625cc2e84b7f91d220ec1bc88c0965b0dac0d7836696331e9c3d6895f0f06281c099857a961735846a3883095bf23bc1bc88c695a736444224ac790ba041c6d24abb917a0dd445247878f061e1a30fc2870c3d2ab6462837911d9110e20684ad08862b4a538c8c306f223aa515c4671b312886269868092e71e0c3d0496f8c6208444b18cce92b303846374949899e2c64451c21b045610123d2c4f309e2122c21547519aee22ca2ebc03f00820daa2cac34914220d0433e83250bc600bc3e544d191960de447943e591ca0de445e43e384ee348c186435791ca0dfc452433386522c2a17cc329157509be26780c909e906a6456837f11d904ae3d2865482530ccc1f1861302521a74104812b0fee22a445981a91a8a35844ec8aef1af20c241808a23013e22ec0d083f083530ccc09583e30c2604a445989ed115a14342c087f70d3a082433086970d06336457788ab113e07141ab85410a96212c0d4809100b609bc05e80b90162064c0c780cb022600bc6d3426f8d76184c3418cd911560c9c4f688ad0a1a270c65888af0c7e2e9c5f9829b12b106a6309868319b222ac19389ed115a14342c088a90fee2a0465888af198e2e9c12b8255053623dc04f412b8666184c1bf837503521a0c66c826f02560be4476852514550be63098d55114509be4758aef127506a6094869d04121a5c19983e30c2635846b587fb11962bbc365867309a235e2095c33302521a74104837f0cc21a5c1f186130d0604ac6b288010d1e06a41da83d707aa027c02d8b2d017a0dfc4008509086a2a5c22787df0812257c56341a9864e0da4539839882570c9c341850907962bbc1b488231266045c0d4858115222e64430412986660f8c3098949025235146b0812b06ea352c1ba861304de35ec07288cb0d962bc456284c30fbe257c6cb84d884df184c28f89e7119504ae19983e3025235144a48613025622ac28f89d90d2904ae44d8581152626344b94129866625241f1812b07ca227c0e287f705f22f943418cd9148204a42898d650c26160426188b30d2616544578435158a1f943c18795152216642ce81170a82129c2eb826904de11144e48cc68baf1b5c3fb844f18aa106c1b58c2504ae095413187c1174e2ab400985d712dd1b5e02a8421089d16561f1833312921a0c66c812b1482144c2618cb10b761d4456243e585f20f8c199894917ca04ac3418cd9148204a4289861306fe23cc1f28209064e165465886588b2b130c2c0837f1002144c21a8ac5198e1f7c12b826304d2257c56384090bc6175c2f343e58d06336452084c30b020dfc289861306260f944778bc9158a1f7c3f1895f0e4e1eac56385b90bd2102432a86290bbd0f96189868319b2290426185130b2a1dbc563841507c916562dd897e87cb0dfc47387ff11c21a0c66c8a41086e130c0728513158a1f7c3f0895f0e4e2b1c23f8c0b0b761b5a094c12904120c9c3098cc91aca1a0c2ca837f07ca09dc69e827f04ae095404f80550f920f5c6a645958986160419385130d06184c44f88b3038a1a9c6588ac5198e22bc3f2825704aa30cc3ca87c10b3215042a58595109504a628986830c261a4c094889f11662fc43f387e30e9a1e2451083a3110229c41148227043219646ae832b196129c613b827f048a111465e8a71115d04a630986830d2633246b28cd906fe23cc1f282771a7a09fc12b8255013e015422287c91aea0cac0948ade94430edc0e283e682572f94341894906660f8c3098aef02562f045108c890c261a0c5778b7f184209da644c61300aa09fc610c3e511652886309868315de0c0c1f48c21144222cc1d3889898430c0418486130d062bbc41189331ade356c1b383290fa12886289868319b2184c00280551166226418980e518420d9c1318a21086a10842f3844f0bc618842448648984330845edcbdb0679308633e820104222ad44a24bc18c261a0c5778b1b99b224ea095c20917ca1a0c19383cb06d229cc1b3825504ae0ccc1f1839516360a6c18183ed034604ac0038b7f8c261a0c57788b31ade2cb61f28d3c94e7034469c4a4196fe22aa510c93b196225124a4ca210d062522510c33307c6184c6ab8da31ac1252619983e30c262524456837f11da228e577894083530c9c1e5836906ce095c12a862b06060c2404f88a303522c6c14d49498c26308232cc8af06fe23ba199c3e30c260ccc41f852519fa29cc41843338b1e0ccc42086590d06336441e89490d3a08241938b7319612526420868319b220f42c785bb16e6130c5628cb10ea31f7c18787268cb30f8c41689491aa620ac188833310822f0432c47018bf2322232cc6130d2a1a3c28f86730cda20f42dd84c30cb21b6639387df1589196641d87eb0d3a1c0410484d186120c045118751013d0d4e1dd86c086670d4c41686d90d06134456287e70fbe1f943f1874d0e6a257c3ca87ab06662112268c58f0d0633645b9883d0c261a5c34e869b108a08245778831064e130c2c088330fd61fa441c8435198e098c13482d704aa13442eb85e7081210843e7865909ae28843b784b30956267c65383bb152d175e31f85d7061a) (ReplayFast.packedGroup 6 0x1da419e4d6f80a232245524d6592fe1e626b0ca091ab7040411583449a771e642e84c4d8676174260dc523183504e609c87989837001c3418671020601445f38d0b02592e9e337860d14652d6e149839c957719b43398396933301740ab84531332054a4e8c63b0d6d26f6047805711bb04b40aa48138a3610a236bcb6d114910d65b6891a86af121425e43358b7617ec2e74333879a0e740f8829a82e305c41978011000e11c44098d7d073909be45d839d079a0a6a09cc5ff086604d63bd8969183613fa033cabb06ae359c09c88dd064e0dfc47883cb181a21f40338943103e163c3e9850d0b0210d4137877d0f1e1f7c35f86970cc2251c27e8117026a0e5c50d89950b3215045d383350d7509be30883cb025e257c19986d7043a08bc3e6826f137a19bc4e88d610a622b9422549d1845e08743e689bd0cde18441e58a7915ca113c132836514e622ea137c30900b6113c05d83ec82730d5c6b38abb181a21f40338943103e0dfc478858f025e1a742c0850d0fa6184421a86bf0fce1f7c3f2873512be1e54199821d045e1f3436b813900b611442278531094e133c4e8859d0a8206f427a80f710bd04e61148897074e08bc10e87cd0402207c1bf88f1086a18442868313125e163c0978b49137a19bc6b08b5b097e113c22582650a620d9413785410b3204e419e46d78812107462689388667184440f812f0e1a1b5c69d8333137a1f3269dc66f1466178c49c8409189b039450349bd903e24bc5a489bd04ae356a5adc63d128d1b5e30884210dae2b942f349bd95460d9c46fc32b0f991f4e5b6891c8e1b0c2469d410982121f32312c0e5081a136a2c5c605095a35320bdc3cb064e0d9a033cb6d00cd046e62686c4809f089c0274067925e207c1bf88f1025e24742c085f91ade1e6467d88970606046c6ba833300ce0dac1b2832b16921f3402d8b5a80cf35d42fc812f1ade1e6467d88970a1a0c0c2dd892f103e163c53980670cf20d9c59689bd19622d242c5893900b609d410085d1128e10243e986a31aca09ba033c12f0bf235bc3cc8a731aea1e3438685bb0486237434e8313158a1f7c39384c1098624e40978a7319f6225c286824311ba207c19983030bf216ec2e5892f11be2d241ad86810b92188431282c3128e019c03986bb10be15040de80df02f535d609785f91ade1e343cc8cfb112e143418185bb0ce219b46ba8365022e29cc12188df11ba24e434e831309861e1c54848df8b1e0fbc1f686d1036a068c2cc8beb0a821aec27a862911bd35d633685f9025e35bc3cc8cfb112e1434181878d0b7624bc40f83b516920f2c54b805b11ba1f8413a869d062608043b58ccf098618a44a389390d7615042b68599037a217a08dc50d025e17e46b787b90f1a24b440e890b048a2a346a787a9026a046c3f085990b3a1afc36285410d2e1a6434d894716620b345fe4d6f92d2267c54686bf0d8a1a5c34e83b511ba0d9453982429acf0d5c4584aa38c222a8a6b2c5690025358630885de985b1af461686b89abb1a8c31b86b69aa71ea46a8c7e1172d01ae03588909a9b18c44f78cfa9a730f2c3538d389a97175c4de4d479a46018413d4d45864e095c1ea83669a871a9c35d435796da0d5a69ec569159934e6193824314e60da267fc56f0d790d5e55d868306ae2c0c67f8865070634e4281851f1156130c4ec8bf50c1a22bc2dd8cb1061e0c9c104869d0db134e61ab8abb160633fc43283830d0627643484cff870204bc698868319fe21ec3068aef10fd33fe1c0812f1a621a0c67f899f10fe1b2c4ea85030a3e21dc6588ac5064e1a741044cff870204bc698876f0f3233ec431887f10ea1fc43658c0313aa2ddc28f884710ee037c2a58c3c960721c41c088a486af2aec341812f025224544038357114a247c57786cb0c1e275448d8503199221540de80df06661604581878d0f3216642a08cfb11162b3435c8b930c8618ec35280130f2d33ee1088631199d2c0e3418aef0c1e246c4b4899f197a2a5c12283b5160533263658a1496071a0c577860f123616ec2fb86cb06ce0c3c19382091656222c1d382110c622c0a55dc12f1632323c0948b6d1575323e45883751191321e1f783f10602341258cca7111362b7e1bd886494e30dd41c088668b2b21ec45783e586e6231a09bc12916160f942ca89c915be04dc5b68aac826f17fc58084330f5a1d743c18b1914e2321c28d8691026e19c467d41378866143c2dd85ff193210fc25381370a0215f42d68c878abe134258cc50f081a2c625b6c5ff1975272630789d319be08b4647866f194e178c2f084ed16d916565858595190e272456f4ca78012008466b8c8984fe0b5c12d49c98c1e08ac1a48341005e2722643cb0b0b2a3224643820895b3038456c4c89845627ca643c12907ca181464388b719fe1c72643c69d02520f9430283bf19fe1b022cac59509a12f2e3028cff172d16560948b0b0b2a32244438bcb14221f225e5c12907ca2dec5858c8715be18c4192834306822e6c4d580d704022f2c5388ad90f3e2b6a644ca0d1ace255a643cb0b064a04a4364860f045a366c1a2869301f214ba2cac3e506f2329c6448aad0b2a2b7c3028cc91a86220c3188c8714221f2a664ca0d185e255a2cac60f06f21652653c379043608b411287cb15be350c44186050c62321c5568c898d92))))) (q (q (q (ReplayFast.packedGroup 6 0x1a84196897d11ee060433b8291072e0e740d58a610c72138c161817d023619042c685610c5221ba2b0c5610b5d190605b864090df0ed44a088b3128a2a5c4d085168237019428f8181065a0a4433b839714c205f4007839d0356138c161862912fa23dc27384a7094211442fb864112120ed44a08581023519065118ae51502158469b8b0a89c7147c50f82d909c5139e250844c89c7027c05a80bd094211340bec4e709c6064a032c291065a003c032851b10de19ec33b8397073a29840d5817d04322ce41828d17013d05f600780090d420a4419680650a3621bc33b839714c218e4056817c8c73088431c82c482fb146c4bd4065815a0cb4148800f00121a8403280ff0a4621bc33b8397073a29840d5817d0c820b0c31c8a729acf0bd44324a738a4625ee30b86928c8306ac50f82d9013e02d40ab417d94c20a440078b39146a25ea032c00f00121a84032891116c20cb44be80ad05220e54539867702ce05f41b48b0a82fb2c1447e817d07d9019653082911ace0b140f78065001e287c32081ab05b2238c056832d0022352c1ed4d6780ca003c5308a1f0c8206ac16c809f060a0a4447188f7015a002435086390da6185c3474a319ace20aa320c291001e0024350818f111215ac00a46398c721902032ca610522019451882c3057a177430b4a618522003c00486a1065a01e403980151446171c44486a903562a041ed8d1705c20aec3134a318522003c00486a1065a086459c8a6100f200542e388891a2e372a032c291001e0024350806504322ce4530807900c2005451888891b9706ac04f4dc991da371e5b688e480cb019447bc00f00121a84353856d0d7612ee321863b002902fe148832d001e004447b8d4b07aa07bc530809e80cb02b4347800900ca0a4400786d307d6288c03980bf0586122425d40ad865a25f4148800f0ce219b43418181072e0e7428d85230a3e1a2434381ab136e25ec0568dc7188d02b600489c3167202b4030497d843e25f2320c6410029371e3418dc3115a37161b988c49b872db448f4c4790f22be65b6887083030a4400780090d420cb44378c47002a24442e388890d5206ac340868312f6060457c82c3043e18ec59c86831b6f36dc43f418594c623120c0c185030213c24bdc2d912f5370630085f910f536de4598d9d86e6232a57cc291065a003c68b82bd12f7238c1ed486f8522003c00486a1065a21bc57c82210b8a345c6ce8423002a18e444482c5035625ea6cec5c5044213bc2f2856b0c72005257cc86f0522003c00486a10f4a2be4277856b0306222400a4af985220cb4007800908561234245848f15f20b0c0fa8a1f05b2238c0c7839303561a0434183da90df0a4400780090d422d8448883950d4e21bc2b5807902ce03fc08584ef091a0b0c58287511089182e303860b1235311e20c856b09dd2b5e35b84910d71253e1908342920315642b48be890a718fc35286ba8d4305ac355890114cd0e2628f894e80df05dc03788c31356042c6e08343185e00c4429856d11950a9e1e6839480df05dc5cd806f0686311c68a88c71b3a219c3038dc1020e36dc441863105da08045e28ad680df05dc5cd8dc106420cfc6178231005208ac03788c503b6064c0c5855702ea026404781ab06160fb2037c8c900de1b2c465406f82ee2e6c6e08c2f0462220c115886705da08dc46386070c62006419088b5061e080445c82a715ae16ec3d1879d12c2130c39287bd0cd60aac32e869f0d4201ba153c17717363704617822b10ce08c411b8019064222d433c830f0402232c35b86b90922191c30d888305da231c303863111722b5c2dd87a30f3a258439287bd0986197433586a1071201bc1534a13881a284a6e0c34906820c8c6234dbf8b0233d26dec299111130be1918c2e9b7714a434a4db98e661bac61e48898d5222226dbc0f5043e1f2a6dac6ab02d60e625afc62316bd36ce2ad86b89b630c8c1a14daf965a0d9c0ff82dd07b12f863678be09b5707bc3e84da7843e08c43e84d99816609e2482c16b120932c602b814e992719cc6404c358a0a32c23afc5ff0ebd14ce6008532976f0fec61a42f785ee2eda5e1c0091785284e1058a1284df19b413744438a22110a091c00d024531be0078c6e946b003c51a4171801a05c261bc5c7186d1d7e283875e8a6712742994a2d87f228b261ac49d18692ede3058bb6978707d46494b478a2a2f0a509c60b142509be339826e888718142214b2f8a262cba216cb4708592cc624c8b308dbf00dc36f472b893a1caa262c6a1098915fe24e857e8fbb28643ee4c9587d236625ccc50f173125662fc895898fb1a6c63e4c6f8022325262cc3fd18b1315e2ff8c6e956309740694911865a244250ec5d714392a8e5518ab0939333844e44b018bf22c02071c50701c51f6600387d882e31aac0b8404f860a013a557c5fb155d30ce3088c32826f04bc09b4c37865a315a3ebc08f0fad3036606887c9833042c61b4b8f81fa3062447c88f171d2df64978b7c98531aa46144da38c5210245b3490980e624226ccc2d506ca36460fb82589b0703240aa4d81881a19b435b86b90c52150465a8aae9afb16ec26184330a0e10342f88ce599ca136a6bcc05d141135de2838433098616ec2fd840d0ba21e643d0877b0eba1bac27f843f09b6045c02280d702a535d63378b6e8ed3) (ReplayFast.packedGroup 6 0x24ac339866d049632f43d487e1152e0ed41df89331a0e1ae41a18aab0731242607e834891c7241445486830d220c7c5fa8b6d122a147c30688e3124524161be88e907020dcc41d88c105c6249c45d88f78a562752471cc35125522ee5b6891491131cac35f486f90760b8e29482e29027045c28045c7864232022b0c21f04621d8a252cb8518ce29b21f1c55f0b590b8e0f08b5085c31e6c55741f780ba28620bfc36b01921d8a089c6cd03b6159c2d94075865a01d4353811303ee0b84230846b11d21b2c35b86b919be191c1488303073a05fc1fb42e1801e15840fb86a705c20cb400884a11b920b8c25284710b8e23dc34042e38ade1aec2468b15025107de35382e114220cb4007866f0ce21a0c1a780650ac223b4443889f03ee0ed454b87df0f3633ec477821d05c6345c31e863707b60f8c5d445618d9624421a7c6830d4e0b84230846b08d222a4474892711821b2c2c08b6d13721ae448a80470a82184c50b883b01ca33dc549411380ea28440898683069e22a41b888c0869f044c34186710cde0f7c19681f7069e08741718d170c7a18dc1ed801507c706cc2ad890483ef0194353832d11760e5c0b581f103ee0a6414a801515ae1a141f1434f80ca044c25086830ce219bc1ef86a705c228441968009076a21bc35d86b90c521a14343834f09de123432382991112059c409434f8c520f7c1a785610c550d3e1a7844b141202dc572486f83f60ed403281130d0619bc1ef86a705c22844196856f0ab6005414c88890c4e059c314881387b6345c10081e9199e17e43cc879d133e1ef4362865505e21604449411387be1a9c1708a11065a044c35d856d0ade156c1718813094a171c14c862703f60e5a409c32d08d622a44938923125630d440942e38b8a238a089c6a705c2044c35382e1124e2844454846908d611841ef82e310270dc45f442e388c211ac04e832d05c618fc4958b6d186a245466c892285c709541714455843a086432342e18d92159c35c41fb85c219320f4c8af06e2231a089c3df0226129431b832d0d4e171c340847100ca204a089c0650d4e2844196846515ae15bc36486bb0c5218f424a848d0912204c34081fb03ea07f41cb839d02ce044c277868b0a462f0a089c3df022621bc3154113801e0024008861308aa044c0c981e9143e3662409ca110022204c47bccd909a521be1ef85618bf221bc1788c4f11162abc3ce87bd0ac2224a437c5f90caa1eec3cd886f07262244557888a90df22ac55788a48c0b181425689f4902718ac386c70d115a1f6c449470d8dae1c341c986488e1b0bc4324cb6d111518ae21a893c894b0194353832d002a05ac2ad839d0d7607dc14a82e385c6191a1c9c631072501d650888b31266019444c890f10420cb400780750b7219d42e281fd0b8e25141cb839d19f617e41da816b02ce1e6400a8969133e11d43ed88f30796288c5a188cb0142340436086c512a2250434c857e80eb24cc032832d00ea251410e860f0bc2178c246864905322d7c4448c371a2e059c12a83db1266003c1968075128a087430785e100ca178c246864916be345c14c888902ce027c3868b43123e34045b6894080eb2844459893300ca226467d85bb0c6217e43cc879d12d2267c3de84a511e601d4336868311960e4c4a8886e894b2844459893300ca22641ef837111961a0c47982f111ee00241c98945043a183c66f8cf30bc2178c6b486d3091a204a1c9ccfb0bf22f12171c21d0c1e0f8a03ac93300ca226447b890f126220840078a1111662444367894112f6242417282f305ce0b8c1da8a2307d601d41c9886f19221b043dc84ab0cbe25a46a685ef128a091410e860f1a450e4e3ef87e30f361eac67d8653128a12b410e860f0e1a247a03ac009002230a41c98075031e062c2b584871682044a171c32d001e18ac1298295072e0b8c35484a492f724cc196800f0bee17e42ff8945123e08742f1870d083617845118b5f0c9124466548a23190d242650888b3113223dc19686550f761e6c67d8945043a183c66f85e30bc21b3c246864912822d7c1da8a9491ef18a4318894511c708744d3486f9266019444c832d001e0b941798d01128221bc532862a90df243c4988821076a194c2558c908fb733ec3ce87bd0bf21a8631882f10ca919065968d45013d18e656d86050f3a1ef42b0c4ad0ca5138e5e28cce858b0dcc464411b9a52227c05fc3771135019600780090d420a4408d80650976251c05f8b39057a21fc0f7821f11660b146ce817b8d0605ea162c00f00121a8403284bb0522046c05f82bd043e22cc59c887f0c72251431488f305ea181c5e28516830314a42d740bf8012003c35082910236019425d832d11c60adc0c0887f017e059c1ca839d143e30a4248818e830323cc1be88b3065a0d02032c06502360a4416282c3001e087c459821910fe238c1be88f280cb1a9c35d8291001e046c16188e30d4e0b14196839705b20e740d581f500ca002435080110ace1adc1ed86d50d0628820bec0ed01ba000e0018cc28237003c00486a100f2298448840bf801e2ce418287da815b0b0c15e86290402173a032c8f7128e02b4032851f0d2202b4032800f065a25f447b82910a3e060433b839714c233641ce81ab09c6046c1f586d303ae02fc6db411b91ee01940568cd910fe019428f800f0012)) (q (ReplayFast.packedGroup 6 0x217a601c22f043a1f32525c22914952f8e00987ce978b074c04f4bc38016004c00a87b49303211c4c088629727074c5bfc14f16ef03ec5a8c0ef0f992cde40f836b06ca2cdc46f4a69809e0c1453487cc83af075c42f4a5184aa29425a4c09103cd2ce6282850b122d016602c8b389687016404f4b3983a6055a59bc0511a66054c325802d04e92c161d683a1112e27f46834ae590d6362c6bf88e511de284c443446b81fe15b459b846a821303dc0844aa18c762df254aca95075e0e8442748cf8742233a54ac8cd07522142540c55b0ade2df2539c6370bc929962b48a5694c3095c04f4a578026002c00a8016949f002c11c4423884a108c524c473146b004c00a840094471ae456b855916f9287e20f84f691bf0ca446f4a1d874221a209dc3af0276050a50ac03f00820d92312caaf0f3e18924f7caaf127926e649a856710b1269e35c863b0ab6011a4c0c55b0c761d624b3c11712b709141da83648c4b145431249338812139a320c5691751166e2a0859a8bb7176c35a401f803e1902497c01f168512ee00f84ba80cb007c032492b803e2a821b6c01f06d9249e00f8cc89247007c50a4915803e2dda486c01f1a0922ee00f8c028017007c0054013803e004a454c01f1725215e00f890c8247007c091483b803e2c123b1c01f149d1d7e00f8a34802b007c00a4709803e259a376c01f1691192e00f8a1e89c3007c52b44a3803e287224fc01f130111ae00f8a8088d3007c511409f803e027a230c18b032614dc0ba44459a3e2182216c3a706790fae277802f09e10f8e2ac856916f90e4627784f11492316a1c7c9610b990d3e05b80bd04f90b8e1f58368855f1a8c3528b7c84df0e3468341fd805e11320fbc4210801050e1d083ad1a0e225c3538bfe827724e442f856d128d044e2b685590ad203a204ec32706d5007e00f892e81270c7c523401f9266127c251809d124e1b2400f89230a360f8a00fc09d124e044c04989330d92007c347868316fd044e049883b12661b2409d860f0c2624ac48a895918ae215c07285670ebe22a2049c9330d9204ec24f84a30a52024c52285ad122a183c2a0855f086624ac4918aff081a141c2618cee813b04ec5b689150252024e09d86130a5607da030c9ef155d007e00f89330d9604ec0308a5f05c61bb2030c9330d9604ec24f84a31076024c49580610c2624545b689270226215c4ac89230e12256a030c9330d96018204dc79b19f5024e09d89330d96183c030caf10d6d007e49986cb027611ac230801f1656191c66f8ce10ce6291c53089330d9604ec3078a4514be1bb200fc629003e24cc365813b013a026c1ee868317ea3384309892b122a2db458089270f4e326c3cd838e803f007c49986cb027626e42308c291432269c216879900c2183c6b5883b148a22ec4934061812604ec49986cb08c230a450c89a707be11141a781fd000e01ec338801f1372192c314846b1256191c2fc85bb199e0c0c595820104ee0fdc13a80ad0c262ca40308391028603520fec13b12661b2c2308c291432269c1ef8445069e19c400f81fd1372192c3148469013611ac3b18173073a09bc15882af13f609dc1fb82751256184c3448b29004a2454279838e888b007c0fe893308c230a450c86290d961ae409d846b19be1a44577892b0b92184c340891509c20e3e5578922803f24cc365813b1372192c2308c29143211ac339832d065e337c3b1864706062cac1138275071e007c15e442d83fa267c4b489b9126611846148a19134e11141cb83b5085a2a5c4938a4514c335ac41d442d8276183c216444592661b2c09d89b90c9611846148a19013a11ac14d82b1055e27ec13b842d9256184c580891483fb24cc365813b1372192c2308c290d722864234809b08d60044004807508aa05cc1ce829103fa191c30785e313ce09ec27484450859192e2308c29027611a404e809b04b6192c0088075065a05cc1ce4a198d961ada4fac6c90d2126e6341893302761b2c0bd83cb15de09ac1f749a7864204ec235846118d60d04116864692f700c42154911948e255c32348e98456241243acb0112d62aba09dc13b10e9238e21984fa917704ec43a8a5f117504ee09d892e86670ccc1cc48c1849632f20bfc1d507d904ee499813b0d9623a40bf837d11511586267840482ff24cc471825d013a15844bd831f170a34541a1823702fd15862b088c111d2238c12e891108d61184323809d01360c7c5c28343005a08f40f881ef06ce0f64353839d15561aea2b0c8c111d204ec234846b08c224cc364892712f60c7c5c283430ac2035c07c80f101ea248c5b980e91343130c2c0876692f7230448888e882ff09640bf495186422bea460c8c102752416080834891c704ec4a888e911831b2c499486f97c60daa405c0fd14d91d7e23584610d7219e43368b9b0d7a0d0434785dd0ac2191a376c8bb124d125e0f78d4a8277241445488e3124e25ec41d838311d20dec460886f122a012c12e8be112460c7c5fa89150a1e202c24b809d0126185c3af87b70dda0c2c1fb81b517c2248c18f868308d20274235846103b603a4070813b022e0dac4becd1504b125ee471892705c62b3c47489518d0624461bb88c090df238c49385250d221a0c460837706f621bc47448e3920a22a404d88e311820dec41d8b6d122a14ac4f8860d0d22) (ReplayFast.packedGroup 6 0x5045178071113e23944758581032210cc165885080e3148c295850300e2064607d80ef119d013600d852b1b92006c026842680e30e6c370404d8322006c291852b0eee37cc2c08145024e049401f81170a561a0c28184c315221df43bd898d12be1e343f08bf11a0e0c9c6a2809f01421dfc17c8a9716da201448987970dca006403887530326150461a8551009a135a3bfc503022e1604548898d0fc236520c8c01b0a5606446e442cb81d632b20e4c14f052e34a40e48dfd14c1064600d877703220b2c213c5230a56140c21386e1914a22ac42584af8b021dfa213c5230a56140c1cdcdcf1be50b2e341832b06d20dac12b800d000e148c29582970736027c0a783d702ca099413680d50cf613045b782090a560b2c18986d685971a74281858117e21f7c3f287270f0616ec27d8433123506463bb801b0d0628bc29185030322109c02882ca884f1f043ea8db70f7d0b2e0c8877700361a0c51785230a060d2c0a7842704120edc5a4836506d2095c33e830f1816082434e81b50a4614ac281812f14ba0c3425785bb0b022fc43ef87e50e4e1e0c3ca84c31bde1b84455891705962162186ccdf0c1e09fc05c86d314960c325a4c1a516920f621d0c3a50742212a213c777029e064400d8683145e148c28183270bae0da425183b50c9602bc2138c0b8f821f543df85811a09109e291852b0a062974019827f0c1e109c257848d058e1c3252ec5230a56140c11782270e1a12be4578dcd126d064600d87770d061c1c1048a2f0a4614ac281819100a21f543cb8bf108661f943c18de083231ddc00d8683145e1c1c2578209052e14ac281814f036a36640e4830f14c20f641ac82d904ea0644467cb6d0f2d06461db869d005216045f88cf50fce15043a1838d02b20642257c8cf14ba001402884af05fa089c12b82748e0f0a5c1938a390e0e0f5c2eb809e8037006c49f4bb5843608ac00b4b7f81e2040400b4ac381f62b0a1cdc297073517d64cf85f4958703bc00b401b803623c24adc21b04561f22406c21b04561f5200dc01b0eee140c6ec85210b02202c5368a1101ae03c408087bf1abe1f5200dc01b11e117d63bd896909f6198433286c312b617c2257c05101f60a5c0a7839b8392027a00dc01b1bf10b2e1d781c30b0210cc34e83b717e20c4c3f387e50fc61d343a187830f2a1e241f3838d0a0213ec257815b018a1994090870507360b2c2fa4707852e1c1c530435f880a203214bc05703a6053a00dc94709aa1ddc2818dd100ba006c08b803f024a049c0a081450b0235ac548885f0ef626343c687e117e2341c19386a706be027c12b83d5072e0a5416a82970f9a09d45408bb486bf160440e890b125a028454b86bf0aa21a6434d8cda80371ddc6e8805d09aa140c5bf866d116224b440e8581098635ac42f835f029e035c07780fb0f9a26541da8dff1a0e1a7418983a117e2263c3f387df0e6a1d0c4af8727067a0e345618c0b08fe031400d8b109bff1d7c44b86d505e21ae435b83930ab634644a1435f903e01740e981c914c2027c1af864b147209f468386110d3a0c4c5f889431beb1f7c2dd872696ff1ddc6e8805d09aa140c458892d103a16042618d6b10be2dfc187832b06520c9c46f8d07003203ec34e83b707422fc44c78df50fce1f7c2a485430e861c9c1c680c516212dfe1b58d9904aa2dfa530ca1514c20d926fec32706b20f6416c827c9a0b152c0e18cf50cc234126fac7cd1a0e014434e83b7029e06d467a47779bfa37d43bb8e031bfd32d62dd840d196a1742701c683170a29b407881010282380c00b4dff927e1dde6fa87770d06381429585031bfe1604405891f10c21dfe21981c30a961dfc6f04dff8a561a0c281880b1bfe341c34e83b70b022fc43f287831bc237c4703c1c30ca11dde6fa8777198a24e2702c31f06860d040788101020a05043ea8e0383de2aca3bbcdf5063e140c405877710bd380606b87669bff0c7c1a1834102822acc0f78de29beb37d46fec8f11bf714ac6e44df59bea37ec4564d738b7e35ca6fdc37d10f137d66fa88b10a561b5a5ebc327013a2f5c1b44df993c61f4a6fbc52b1b8537d61be887d0a56311a6e7cb6d1b9d3646193839706ce0b6e16d8d909be72db448b43fd87f60ff42c084fa9be310cc42a4def806e00ec2804ded8cda37726f5c3d506ca0b6c1cb4b43807a2d0a615c63f185537a623081ab0315379e08087c89bcb08c400b4de3863e175c3538a6d01e204043c549778a9603ac4bb44af838212ba6f0c5811945377e01b803b0af50c5e18b81209bbb1b5435c4a5d94ba22741d18880919f233c3e04a1d943a21926edcdd50685376618f8dd11baf2bf449c4987930e2fc26eac0f102021f326e9c6a70d6d374626a852c8eef160426187770ecd263e2c08b8b131e2a426e7cdb710a937366db885c9b9721dc4238db78b0235a221cc4c30fbe1f944af8783087136660a28d289ad722c449c8d6989863412694c1d30945066e10d822b0f99058e0cd81629a470d1411587a499df28441a18cef0681284e4208a131051347e07c810d0f15345e02882749a0b03ac3b34d018ad22f8a67bc02f0bc52f8e005801517c52a662128a9899df00b43e64cc98c6601b41554c87884a319e11a85e498b7136c02280d7029d313e0ee81cd013d30de3218b82960b2c144a34c299502))) (q (q (ReplayFast.packedGroup 6 0x2f12055c8b10036022c1ec87d300ba0bf425a830510be16ec3b68117024a049c05581791a0e1a741898bf10fbe1f8c393878909f22bfa0bcc3270d4e1b54444879919f6225c6e9863b144502ae1d781c30b0216ec40e890b125a1dfc683869d076e0c4c5f88cf50fce1f7c3f2854d0a8a1d3439a87430e4e1e541f3838d1512132c2ce815b02f20b2405589bf067a1bdc14482150db51dfe1938d45013e353c44482450f3229a467d88968edb0174517815313f21d4e08187cc896b16040a6c9390a0a053217ec3d900360bf425a470785e20f9a25ac8b1127216ec26184b509a7341c34e8313179a2fc225ac32718690f66045830500361f4c250894300ba1844528845308a210845138c55024a055405d84a2860b00fc0208095012e285404e83d8859f0494077815283db002c214408b81160c14341801b1649022e0f688ed10f20c14341801b0d26134c4058cc510b624d416788d9074a0edc34e82f50bee2054492871d180e1f9c3f287e30e9a1e0c3c487ab07ce196c0df81b708f61c1c21b860d096a24f43b68cbd0492022a383c815120624642618507086613ec66686d98bda16fc39544d383da21e4476837d115907b6182868300361a440f686d2851708046bb41ed860a1a0c00d81ed14aa0c7c66284d3051623aa327cc3511dd134e1828683003607b44058a55063e0b3c104869d076e134c306858114c61f9c3f2874d0f2a193c0e183a507ce19ac17a88768cd714144d2464f8e0e2162269c30503da0b3c104880b076e1a7459c858114c61f943c1879509a6070c4d2859d095a245a269c8591be23782167c31f0d06378c3538011170a07d426941ed860a07b416786d319c517d63bd88130be9166e4c68b9483db07b400d8305059e160434186930bee227c4358dc90c1a23bc10685bb0b36233434e83130d7e1f9c3ef87350f361c9c66785d1098218a420484f3061a035c54a833c8b3716ec435820d064e1a9c4448799199e33ec2e88629110e10245268d910d7619341eb85590ad22ea4401839d0c4e2aac62842cf860a07b444f88eb059e233434e83130d06006c3498dc90c1a23bc1d0c5bb09861b62167c1ed060a006c19388eb0d061a4c145cdc9186a183447741ed860a1d4c67186d3060a1d4c1d088650fde21b434189b30bee0d2c623860d10f616ec2cd8209143a1a741db831317161f9c3ef87e30e861e6c3938789071633ec2658cbd059e07b412887130e3e1b6c14582150b79166e18286831366006c623860d10f616ec2c085f7064e1a9c3bf8889108e1d243c687990f72070c1d78cfb10c629346c883b507ae0f9c5a1859b0ca6173425389328b3718a4327859b1a850e8600d83050ea60df46b38581102e0824335869d076e1f9c4d7874d0c520c3442583a11345205e34189b30dae18344578d67064e1a9c3bf884b0386205c444874907ce0ed46c8488992d2267c65e8ad1152d205e34186d70efe212c3538327136618344578d670fee17dc1d88d9111020ed41ea83d7152e2d0c3f187890f5632f432a865b048a18a4253836b0d76139c0928aa9083e299c200477f864e175c35380ff14fe01646c883d5013d0c3607f830c8eef2db442a4753860a006c3a9868310ee1a4c62384c30c1a21ec2dd8c35061e0c9c104869d17a91d4e182801b0d061a4c1be88ab0dae130c30688af0b7630d41878327041219ac34e8bcc8e0f30d442e46418ab2190217ec0ff05f914f60ce84fc89a707c4340839d0a7a134a335cbf111390c1649f88f10cd621f4383810506091c1e53683048dcf04943e6466b8cd6035c49c85810a0a130c371880b0ece217a371c30510f919ae3358a6d116119ae1be887c861b15b452986ba860b0df445842fd8ada294c6ee4165822621620a6cd6b10bd045610c827505fa0c1404f404d84aa08643af827505fa0f6200dc77700361a0c2958523009a23b448c89350cd628bc08a8ab3048a05345bf8c44829b0804116893d0b7617ec2068a3f160d04563bb801b0d060134476866b145e148c49a84c30a5624642198903124a140c1a5812f115a059406b814d15861b842ff8c7d0c9624f418686e302290c3666b802d005e091413f85e70be60b94314812a82cb006c291804d126a1ddc34188ed0cd628bc261852b123210cc40b8903124a140c1a5812f02ca216c07586e10bfe31f4325893d061a005c371c0c106560dac1b48245076a17cc3d387ad0f5234744af87830fc2162423f857b0d82048434c86e2861b0144186814e8c97130c2068ce516010c363418aa5045e095c13f830d0c9632ca370c4c30c1e072449e87a7081a1b9a335c52b123210cc2918935102a240c2818117024a051c2bd8781131a1e243d587e1039219ac17285ff0bda196c32f85bf096212a41a988888cd7270c13e827f002e09141178b07127907263078b011279059600d8523009a24d4261852b1232205c3418777052e0724003832b1b320dac1b4814f048a095c1368265013e0f5c0b288d901aa1a74189867b16de24f42dd8071160d07263bb801b0d0628bc291804d126a130c2958919002e1c1c02888d903921a74189860f127a16ec213cb0100e31e24335404d803614ac3bb804d1b92160418f83430d060c7c2eb85230a0603c407e8101028225e451783b50faa1e2c3df86971c0d013600d85230a561a0c3bb8503009a) (ReplayFast.packedGroup 6 0x1f9c43181570e9a0e8c17881b507cd10c62618597094e1b143ef87e512be1e0c26b84311bc1204e14980031a551db606e8bac85270ddc1498003118616043b64173835605ca3b6c003119634b444d876d076a030c3bfc6a706420d0c1cb834101e204040f887ca8edb1b14335c66b0fc90e3e0808ba285270ddc3b6418d8d4e03bc197816918ee0e74149828f071e062c0c680790ab6004a3b6c4a3000621342c081e70006046c3b3c0fd06920d0c1908c2f0412030c11880230d3a1b0c441815705ea1f9c1d18af28eaf092c545466b8f2a1604335470d8d3a1b864a78d068dab282401884508ac31a7468344af8ab229920f3c1e70a4621f400181e70a4610a20f3c00303ce1582165c3771189079e0f38503000612bc45b88eb10a223c429588e50b020b2c44f86d50b02152c21c86c48dab0ed41df88cd11e6182619086a706860d041cb80f1020207c43e442cb91ca23ac21982ca895f079c2818003095e219c43b88470772152c0e1887d1b9621942c0859d898633d434e87670412035c4a744af83ce000c2ce852b0a060ddc461884d095e22f22cec00308510f6e00188c883cf079c29188f103ce148c43e800303ce148c1ed402b805610aa0f3c00303ce1586476854d918a0ddc43c41e78a06000c251852b1a5a153445b889f01fa23cc47288eb03ce21aa2a6c003094614ac623837709a5079e5cd8343069219e41908323119a1f241df8237046223bc572860903cd140629584d396da22f2251c00308d721f4214c8f107b70ddc464439b84621eca1c7c1a507b50b3e2ee86b685930c844cb429799ce1e02136c63b0026002c3cb41e7881a130c2c086b90d6e1504314843909ae298c3ba865f071d05e611b82230f65030e1dc83b71169022e11b82230f99006e3d2803109e5000e00d808b00060c7c01980c30d0631e46798a550c56255c0bc89351232224c0e486310f4e1e6c4f741798d0637cc18f8c3480670c7c0cf80330321030e4788003063e022c00d81790186067e02e8051007a04141a2821b045a15843d240c38116000c18f8a01018624fa0bcc003063e022c00d803302f206460828153068a356c01f821b1146100427941798036022c001893f0066030e0558581063e066c49c880b10be0d142618e008157141449c404f92d2267c2f7865f0d7d00ce078812502a5000e045801b0156000c3418c791b91000e00d808b01561a0c1828cf30696013c4818815115a24f4019804500ae017448c8003126a26cc13681c90f521f8438e88d9064e007a001c4330bf604bc2618507081a35dc21f8205042a1d543ab877b12be15ec27d84db033e030c00140338036022c055804f115a1a0c679893d060a05e467189b319b217dc48c86d303921c343d487e10e3a23643af81910066005c09289f68067040c685803283231a9c23541798d0624d40bc8c79123105e63418cf3127a141c6bb869306761b82027c04f011602ac341801b18f21b5a027c08b01561a0c182801b19e6013c028805700ba05e44d9826d04e606440928127027e027c3d28d450cf619fc6d78404832328bc164836a82f3022c027805d02f22ce41cd404f82f2022c0558683060a006c6798191052e26cc66c85f70c560b3c09281270a161c3401984290f2d00ce2dd8103044e055c0f380b9015e013c0198245081232f43d3879b0b9a18a416342978d0633cc2508297167106460bc808b01561a0c182801b19e6064466c862b059e045c092812709462db46a7870d0f2e091408a44a38d0633cc66c862b059e049c08b810302ae079c6a7870d048a013a214c25502290b3e0a98a2f01e6040c467419182f2022c0558683003633cc2508191052f297c3098b15133200bc5044191873605e6055808b003605e4028805700ba0a5c59c8190852f017402b80510d060c1467989b301fe0a5c3d2826d04e6049433d867f080a007c6d741918036022c0558683060a064408b81270852027a0c8c683145e06440a884a305930cac46741798036022c0558683060a33cc0bc82c919c6336407f8d0b02ae18ac36981d305fa027c2608d4504121a741898df517e10b263418c79167105e600d808b01561a0c182817919c603fc14b8d0b02ae045c36981d305fa027c2608d45041216044c88bf082f3006c04580ab0d0631e400d808b01561a0c18282cf024e045c67984d3013e074c0ab858101ae1a0c0c882c904aa0be408a8785131a0ed432487350fc218ac1d6821102f1134e34184299a8a08242c08bf10fca1e0c164ca9105910b3e16784a10d06054c51780fb08022c540c840ab815624fa1b1cd1b09f902ae0558946852f03fc0a98151052e0144251867f18aa13ca055c0ab11e105e6543833c829b060c1ce40ab8116006c055867102f210a440f88b10b0205345b6891d00ba134c092812706c62e043e684f9822a12d2269c05d13f22f9c0aa87cd132a2d243af84b58fb6225a214c1790942022c00d89430b0205345b6891d07b3017420e861108a105e605586710116006c17e83d9085222c449c85bb0986134c40f805d0cda19cc0bc83610daa1ae435b8b5f150110a659c891d127216042fd8433081a130c2fa876f09ae15046f643d98942022c00d87d300ba0b3c0fbc81f128618442288a5103ed0ebe21485de85fb03fc59042c98a0210cc48b41798cda19cc53f81551bd6)) (q (ReplayFast.packedGroup 6 0x6365298a7f031a1be42a681bb130e2ab41c1831f10f2255c44982f107620f9c3a4874b133e1c8c5cb82090d4e0c844a78341176a08b4065893d073a18c414082a4930f0ed41dc83b7118a1e2e104831f0d4e32bc55283968a9b063453f885b17ba063453f86f90036153442d8683063e29b45c28b9b092e30c237cc18d127d0a4e5068292831b294c2898a7f003626841bc8383151629b45c2802d0df205dc08880c912f20ed40c646f986f20e0c54586f90f1608241d183b7038a0bc44c34a8b826e219a3c5c94f06420d0401686a70d060c145458a11045a04a43c58da501ea181442a4a8b8d06253c0168321108e03d424b87b28df31be44318867108e28345458a6c8df31be46d04aa594da032c3418b85060a00b40f8878a951703d408387b28df32a045088b85183a00b4624428985121be2540ca1106920d0c1158225064a1ec2407c6b90d4e203a4d0ca530a262a044d0885e950329fc529837907062e6c4648a8110f92a1e35c86970d812a0618f8cee94ff268c456806714a5268607089a094cf181c5394a61843608ac3e74a53803620fc4d1882b147e299c530854b104a28f45298826947b299451e4a538036268c415883f147e299c530854b104a294c5c78d151082292c30382f50036087c4148a738c62138a529c01b1346294c4154a67876a0ee44168683063e25e41b38343068203240f7802d0f9d298600d8b7314c129965088b8e94c3298406b801b107e130c6b8877309b129864d1801b105629765298a3d104d294e5368a4294972e14521c377105928fe00d884285a30b442f74a2f8c862ea24d1c01b1346289e476883114470cc40334a1d8d4e1ae24d1c9a300360dfc41f49a386fe268a2cfc5490956167a4d1c9a3003634c4500c12913f32db441b49f7961a1b024e1c56f0ab62f8a4d9c56f134b190c35d49a380360dfc42140a58b020292174c6f705d219524ccc101131f08dc1a449338cfa0d121a7c009069d17565b28a888b3b25a44cf85d48037006c0f3859d115a23a650888e91406005a2cec003003623141b888ec869f183c6b7419f8b8629ca0c2c5c30c6e2cea00dc01b030a079c001819f09420d3c6e443db899a2f4a0cfc8f1003706140f3800307b6167429184a1069e1b5c08281910ce619fc679801a832304140cf8191099e204e1a2822d1a4516762ce83db830a079c00183db09420d3c1b884d2869f148c02e8613162a114c20c834e87b70dc41ed4185830a23cc0c281e7102606141b880031195228e50187ca902722cc335ca1111d2074e50187d0830b079c0e9860903a6061447583711155100e3b987911145074e20181d303ce204c00184a11b9201743098b1508a612141a7c4bf012202f46a4834e8807074c6fd881283a714140c283b91026079c0e98a11140623a4201818d0f7d100e5018a1111d2100c07e866b069214ac02e8613045a2822335ca03142203f45e383490f2e0804112822d0f6218143da41d3830a0ee40e9866b152d074e0c283b903ce204c499898f1096128436b8581152e01743098b150fca114c3c18485097e2a440e98c96931f0dc40c249338a560dc436b481391e2079c263894b030918265088a030faa2034482459d83ce140645884c7942237541a48343064a066a1d2c0dd098d0e6e24e86c4830b079c00188b707b6061444d839b1b42082406183a505e2220c4ab8225120a30ba1d2c3a50d3a070c30483e6831b16042ce418587b6079c00188b711860614441850105e2063442688130726231a409c60f0942134c02e8a4303a6016407789bc8c0b18c41788605173d0b2e11782ca830b000c46188b7030a21340c6c5810a0a35a20c2c00303ce0f6c2808813118e230c45b818d12661f2c03a820901861a741898185098637d2499c05101f62366685812d02a5063600181e7116e0634077820901861a740c285810a0a263c3f281170f2a054c0a8805d036a1ff445e481399e6183c31f822914750e6e1908a110686356c07887ca859708743e541e783ce23b443c800305950a4e42d8c31173637941a441e785260e6c43581e711b2204c499889e8037006c1a44933800622dc44488cd077e0414279893311de2a5c4cbc99b118126463ab8798926710746e448d98cfe0e6c149881315fa227a451c5810a1634423abc5fd12d21d5a3b3c55902e50e6e1cd876710fd128e1bb88ca8737128c14981e700061d9c43383b91a5a2194082888904122fc43f3874d1146211c0e183a507ce0bc44318a0d069226ac1cd48a385fa19fc640476789460a4c0f3800306ee046c44485810412030c3b38bf1109a1f9c0e183a50e9a0bd41f34889820a253a0b9c39702e60e72349c48d0c8d18263a4899f030910c63068a7885270a4c21888f28bcf03b45884431852610c41da8003116e0efc4668609023621aa210c4210bcd10c6251829311d621ac0f386930b02000c45b85050a96372454b87e50fc61e543c488c111de1834218469389460a4c43581e710a2204c44f80fd0b8e0d245cd8c81119a19cc191869d0d261f242fb8231046e221c61188ef0c62301a409c0031a590a4e25180030526219c4098d2d10ca160443b83b91a4e16762a581c30b39204e2c08812902f320c360481389460a4c423800310ce0ee40f3881310ca03f42e3834917360d0c10483230d3a1ecc36182310046) (q (ReplayFast.packedGroup 6 0x1b043f387e50fc61d0c3c187890af617b42f981170cce2c4412280c5013a09ba302c5bb081a313456a45f5886616721f3cb5110bd0f8621f8ce909b50c5e261834b0ef617d44bf857b0b120c5a17cc3b1030203540c686830a520bac4fa88b305f225121d8c1810dc61a0c0c680d50a5227d41cfc8b306fa21fa17bc6c9159d0bbe293849f02a2055c0938b4285d71a0c2948cf2836f25845cf418181aa030c0c68181036e0baa105ca110f6906fe1d881bf04150bae263887d05de0bac34e8d0713e6280c04542eb863e1c8c44b82eb1016217c1d8891d0a4e163c17b8345011604940a881b513510bde17583b1125a2074078808b13e6341c36086010fce301c319839f04920a0c16942ef863e1c8c44b887d05d6250c12fc5fd14b9082e17783e6836f06dc0c084c701a906de0c080d50186082c18f8723112e202c42f887d07c210dc30c83b105d624b440e890b0a0e10cc17b8c7d0b3a1d243dc83e70caa06dc31486330c5a18144df8dd50e1a3332105c31f0e46225c43e83e1128616ec206820b0ba21e643d089690eba35dc281843304be2c1a391ca0d1bb50f86301887c830303540c686830a5227d40c08c7919e6251448f8d770a0e0804621864a8303063406a852914aa17dc34189f5063e030c1f0887f128a0bd4625891f0e461a7410485c70f6e218444c8763076206023b1c6c50fca1e0c23d41818d361a64330865f1262243c0c6834b0afa141c21985890b3a17b44a987490ede1eb425384a907ce1e0c3a781b509fe1c0c0c08cc30a822c32391c683031a14a44fa8931121e208436087e50fc61e0c3c487ab075f0bd4283843308f6162466683ae87f70fec1ff85ec88f7130c28388e287c306342948a550bee1a0c4fa887f05ea297444c8b851406369a1cfc7e70fc61d343d583e70cb606dc0df8af481ab0354421433b85e218c460384e30d3a1c8a06ac0c3031a0f7c34180d5105634c40948837108a1b244fa8ce10d1e140c42085f7086616ec206864b0b3a0cec69d40d5831a0c7c06a8129106e2114364895719c220a442082c98c6221d206ac0c301aa21120ddc2c913e6253c067802d080903560c686c90d0627d429288370866130c5fa85f70a06209c18f883910661fa417a859d0c2e1ee406a836b198e045c2c481bb0af609243c08789075d03561228297022e25e416f897c818706341ef83b901860354585889b119634b44648529148a184c30788bd118e0be62838d770676192a06ac3b70186341c1f083bd07760ed40c6832714ee0be437180d506ca045c09284a1073e11ec48e852700ba07dc3738393112d1b9e1b281250dc6341c3af8763044e1f3223dc92d103a242c28384330af61e043c487ab075f10cc2ff8c7d0cb619542f6847b096216fc4df439f876e341c1da832705f222c20a0c541184d03561da83b71a0e0c9c17c86e3142a0f840c6824504aa095c250849f03fa251c48e80d501ae05041cf8265005a1b9c0aa439f954a0e7c1b440d5942a095c24f8255048a03543e68051029e0e7e08b81ba82831a9c0c68a150dc6095412b84a103fa247412284d5064e035c0a083690cde2ab44a18aa504ce00b44d0822901960e7c63a84670c460eba556c5fb1af92a9621985070986192c2ff85f312861e9c4b4895f0f72136c6d1865494ff18a45b341fd893e1b8c293805d1a1a055c0aa809f019212e40fe87cc85f30634341852906d20d9c4fa8117024a0914459837d10fe0be44c38cf30fa22514250802f0bf22c5414b891e94ef06341ef882b108a34c4421868302521b241b48367106e1a3c08b82450bee0a5a539c0cb073129966ba8cf2934300b43e681f115751d8e1b28127024a1b8c683875f0ec6345c3e640d5864e28540928369029e19c402b80d502da027a3bfc117048a06ee2ff829681870ee41da81bb018620b43bf88ca837706ec14f83b7076a063418f8b8514ca2684683831f0686251c6ea86a703e20e5a4d0c31f0d0625e42948367159e27d40928a5503de099c3e88101046e008c0ab85ab134129964178845129e1a9c657802d072e032c0f887ce852f141c21982970af529761058a728337066c43e4a53908e08ac3df4179845a05e2525c5bb0bfa2fba4d0c23d0c2e00c42734987942a138402b81df02ad10a65cf884083770ee41db83b5031a0f7c0dd8987134210a4061888318d6219a4d0c9a1170928fe51f8225043608ac3d84a3f90c608c410f87b29343225c10f8dd514d9261e0c683b5076e0ee442181bb84120c841a18341005a06ec5018529130e1f2c10f8882930f280c190834301fa0d04341897914aa0d9c379826705b506ee016882d105225e410f80c90f9d06360dd83df09aa268c456801b1282063410083df107e2e145564605844629da0e1cb850d0625e45368367005a03240f7801683770f7c00d89a3146218140dd81c304020de45c288c88c0b070c30246f9939e1ff20e1c9a1037608041ef81c30a230de45c28a8a8387268437c82090d3a261c1ef801b14ba209c5328129104a20dc0e1854b0a2236fa2a6c54d10c126860dd820107be006c1c18a4a8df31be40dd498783761d2e1db87239a0e1be61908b8c8da72e8442f460587be28fa0ddc3df09aa063400d81bb134622cc42283df09a20e0c18f868310fe04a448f86d319be25143028da88a9b041c3e841bb928e) (ReplayFast.packedGroup 6 0x50e307822d1a8e050c4998aa284f718842e4426f8c2627b2136c52514b1085e2838ad484171b044cd8b0083fb1a0c4fa41818d4e06020fbc63d111d07a644584bb04d9075e35186a501d106fe3218be8831b18a46e94181859e27ca0a0cbed14d904ce261849b093a2f42062c86101ea1532026c3f907fe1732000c04d000202761c1887d06fe22c41bc88c9183a225c18f8a4705e2250c31885f909c61d2c19d404d80020de41c1837f025e06341ef8a8b013a219409488a50a2a1d443648ce10cb210cc62b8b01026601343d6409d87be00041c1837915160c7c1a183df00020e0c1bc8a8b0d0604bc0c6809d0d9203145fa831f17da099c5c240c580020e0c0c683df06f22a2c341809d13ea1494364850317ea04bc43885f7063e1a0c30b843302820ed4062836b17da045c4a7857b041226346a840c5876a091416f8ccb04b21a741118c20813b0004097809d0252247c000809d018a08b41ef83830a21050e66b8d4682830c7c34189790efe0d9a062c00107be0e0c1bc8a8b063e0d0c00080d718ae251204ec38310fd00d61ef846a8003000401a809d018a131c090c94b119103b66448cd4818b000401a809d018a063429480ed0c1e27a400080d481db063429480d5148a27d40768613117a0dc445240ed83d203540c686c90a0e130c2ff8d8081ab22cc1b888ca818b063406a80c481bb184c63c805d0ce612846b040d58a52366c67940c5818a063429480d50ce6356c26a84a1129a184c6bc40d593ea31e448f40c3845a183c67980c3194e26ea062c437031a14a426a80c50ce6356c06180d51406082a06acb8d1aed03160c6852913ea19aa061c22d0c1e299204ec0350002030c0c683df105a2c2c4218129106e17fc04e80c50986141c42286c91392360442040c593ea211204ec129106e17fc28184330b3a1e6404e869d108a20bc3648c6b13e627244148201085102763608ccb0fca0d54026c7830af500d600080c307be00d403f804d08d501fe696811b10c901360c6852900fe031404e86730cda013426180dc809b1a740268209148a1b2464089f3129e17dc306820114061adc35c810101aa18a42aa84e302e60bd40f887b281bb0634294807f018a027433980dd0c1a27a402640dd8d821f8c3d587890fbe03546e085bb197a1a84393834d11060d0450682311145031645e837710e101fe0c684c30a0e0314336807f0d3a01341048a450d9227cc2fb8d810d6e177406ac8c706ee21ea03fc5ff00fd03160c68529013b27d4026407f8a0e130c21986c10b3a332c3f287e317a21ee401c87830f1212742bd83fb06aa0ebc433404d894621fa01acb711059007e02b815680030ec40c080d50186063426a8001006a22c440f891d128e007c33684a1098601fc026869d1a0e1f6c44b875f149a07f2026c6c10fbe1f8c3c4804c80ff0174293894303ee1844092845302aa16ac2d386b8809b1e6c02e881f11620f7c2dd85f919f62a34393889706261b9c683836107ae013451c81fc803f01740c68527103e22c403f8125024e12840fb84c3003e1a746838d4503fa095427c401f8bf216ec40f86c10fbe1f8c3cd87270f1233ec1878313151a225c6838a69003d01fe40f8b3702aa095c24f403587be1a0c29489f5060a128448f82eb0a52184c02e8b150daa28246a0827b005e0b5c1774001876209740c080d50696030c0c6858f05f222c440f890b103a24b44a385ff006a130c283843300fe198c32f86990d361a740768d070e5a1d243aa876f0f321ee43028943018a02742f687ad1a3a1e0c2be85890af6045c0008a39087a135c24f8140813b0c9c21985070986207c0c68d4504de127c1f0407f8866141c2618181125a207448588b10762097406a834b01860a8c4a1809d0d8231f42ce8bd10fc61cb43aa876f0f7216243c480c500fd02762198507098606342fa87550ede031404e843f09b6011406b80eb03ae055a062c33919ba050a01ac947030224b440e890b103e22c41d8825d01aa0d2c061818d0b1e140c2618433006a0374331865f0d321a6c34e80ed1a0e1cb43a487550ede1e643dc8605128603142f687ad1a3a1e0c2c4857b022e28e424f800118b610fa000c409081e102c3a7845f0e061c446618121067a14cc0008201042e06fc16940dd8302063421984c30a0624b440e890b11620ec412e834b01860a8c4a180c50d8231f42ce8bd10fc61cb43aa876f0f7216243c4807f8bda17cc03f843d09b60e9425485e680ff17042df86670812103c205874f16221c4c06e8251067a01fc10082d394fe0ba2151c3b104ba0a8c3b787990c090a8e2dd843309860d2c4b4899f12fe0c5c5c88353062a1c1438b8250806b06040c684330986140c4a3892d121622c41d880c30b1e00d4331865f0d321a6c34e8d07064e03b439687490eaa1dbc3cc87b90c0a250c062826f087a136c26b80eb08f214d2137c433098624b440e890b04ba0d2c0c6858f081e102c3a7845f0e061c442f687af0f5a34743c185890af6330c08b8121067a14cc1b58001042e06fc12282f10dee0ba415182d281db197c30e40358302063421984c30a0624b448588b10762097406185f50eaa1dbc3cc86051286031404e843d151e10fc59e84db09ae35cc0768479006a1bc463e874e813b10cc496881d081e102c63e809c818b2c142d18142813b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c205fc0bf028603540018379076e0c7c4644143800603541c1887c817f02fc06ac143000606a40e283d7095e03520e2c143000607140d4c12f07be0dfc51881a8838b0f5c0fe842501a9050e0fe83d7000604bc1ef81c50286010409b868318de0b020e2c0d503fa0f5c169840700060f7c1828d07041624645f881c50fce1d3409b8c1d11160e8c383420b85a61a74105862a860b04bc1ef86a706420c1409b42d385a610921ebc3d708b2000a1ebc1fd01aa0f5c169849e87af0f5c24f44d1978e2e6c50887d4893f127c0008b6d12690f5e0fe840701aa1b2424f8001126e0f5c353832113e6253c35c8ad70d6e20342aa80cb002612d6311839c83fb03540018383188e00040fe8876895f146c2af8c8b024719dc35186a5024507f60fe826e89470dec426449f8002245a182c683170a29b41828bed03de347a22cc00106fe22aa203c0d5080e000a212c51b04d9101e09783df06fe09bc3418459146222b43648c9b0002290206ac0d5128d0f5608680f90f990ef63b884da813b027400143bb863e0ede4d58cee86fb232c1bbc37b10fd0d3611689f28583183c52a822d188a13b408680f9080e178a151c5bf0bd90a362ff860110e109be1ef83790699035606a825186fe000a0f5c9ab039f369c44c40d580060f7c06a84d0827b284409e40d591660354001812f0d060c7c1a18341135604346d58bec827b26ac09dc10d0fa104861f58d84822b0d241a0832318310356000893a817b00ac215848d058101fe07987528007000c03f812100fe210c06a83df00360ddc2af851d13060df405e839f00ba1f3408a89430c22294208ac07f1086017406a800311620f7c00d855f0a3a260c1cf87cd04aa04ec08a84b48277073c68640bd86fa01fc42180d5000622c41ef801b06ee157c28e898309aa24741ea813b0546237c3e68255043a171421981ff050217fc05e813d1a0e0c4c2ea871c827b01fc1be8377000622c41ef884300360f5406a855f0a3a260c15187cd043a247421985ff09aa04ec46f82550b8a07fc05e859d0f721a9c3af889705e22ff205ec25503d601fc421825d069603541ef801b0abe147440f892d103a242c1da83b7077a0eec13789951a0e03fc093813f027a1d7c14a885f04ea225c04f82e5017a02842d786e50dee15f438a871f04a217cc02787a90e421f841468c830d7d0f561bb837d094601fc4a1891d07aa0f5e5e58d0687ab01fc421837d01aa0f7c00d83770abe147440f8327084a09bc1eb83d5093e12ba212c07f12860ddc1be80031162210c06a83df003614742af89830849128e03f89431086035400188b107be006c2af851d13060ed41db8d07064e09bc212c1030fb61f343af8896873f040c50f42a3884a0a8a1bec00300fe1b8a1bbc07f128d0a8e08184f684df14744c3867109e105062ff85ec806300c420040d580fe02fe000893880ff000c1ef8141032202fc03f860f003629143078a5501a9048e21184ee817f0a8c1ef81410322006c05f8945024609b443d412382820a8c05f83df003625143648ce306ee231a05fc00302820a8c05f83df0036064403f812301aa09b6364855f04de0dc44fa412387be006c341826d060a0bdc48f8b010fb61ea444c87e10e3a341c6a2875f093e048c1be87d080ff000c1ef8141054601fc1ef801b19c61b241cf437d80a2040c0ab40bf87be064400d88b30d92157c05f826f12e20dc6338866d072102fe45983df00361b2467180bf10c90a8e0a082a300020df41b888c286fb00041ef85348547000c00088aa832314a400d414180060f7c0c8882702822114585868314b227d4299883683230df44154141800220f428d850b107d00d625d86ba800700041ef80030282064449c881f020a006c28e89470abe13c44a48034832305041ef82a30946006c29181050772208c43f8949032233cc11689ba832313c429381570b522b3c52f86730321149e02e80510f49128e0a082a300060f7c12e81e7020a128c1dcc2f70ce226d2151c0010282000c151860910ed0a8e1bb88c28283000c1988001107a210c41683b91486209c4228141105e1a741518a01107d0a8e151826f1082082c41b414193e6253c07c8a608067042c2b684f10cfe0d0a001c00107be149c0a0854d127221f4019851d000515360a0800107be331429ac68312760bdc001453396da20fa293c31f000205046eb814104ba0f7c341852705ee079a293c00102820c7c57e893a8283000441e884302822112288c10d01f21f3a0a0c1fd107e142c52a814116da2104306883682831164341831f152e1f8c3c48cbd048a0502285c51f13f107f628d81fc807700ec01c85f08a030e0c1bf886489f3150461e44e383360d2222cc3df076a0edc3c542a999ee2dba146c4590c6601b414682a8898f21f42808842895f007c04f425f85da097a23cc5fb19690d3e117834e875f18b41d7446b8a0a25da21cc221185510a61cd881687ff142c21c43f98bf2138a1f0c5070c9501862ff8060876300ec5db40dd8a5603721d7c69f0c3d0e961178ca686ab17e46a641c3863e070a08ac00f02290d4e2488980869b3104545433b8a422e0219cc55b10a50c5e0ee8cb0862b157c25742f98d4e2862177c6cf1b7500ae247802a85d70c7c61742e9869e35d2169c6c904de2722151c6c90c1e09bc4e48a451055) (ReplayFast.packedGroup 6 0x201c307881b18ae2e6406b80e504020d243fb45d7801e001400687110bae0dbc40f8097012a023401e800f000a00fc006824b0e0e1fac5148717002e201c306881b197a1ea42c087e10b521c4a383c37b06dd175e1b7800f0bae201c3838717903e00f40078005007e0034514871596da005a2ebc043103e0dbc01e8005007e175c1b9837b0fee1fac4ee852b14111c4e59f82f91045175e1b780430496180440f803d001e0014006841b0bbe113c22885b9096e140c29585ef002e0b4c3d687a90f061f842eb470786f60b4a2ebc36f023a160465c436f8ff61c1c40f882306de1c343fd800f000a00343658be10d22005c28f8b6d100d0dbe3fd870d0bae1fdc007800d000a1f54411836f05a603941c0881f0fe21b2c0948ce1100e315c40d436f8ff600fc020870d06de003c00680050faa0d941da836b0cf21a74411803d103e1b2c4ea8a290a56005c403858114c6365c1ff470d801e003400287108baf1fec00282eb0bad0dbe3fd8097012a0234020800f000a00fc0068b3f064e1c341b783cb0e2302743e4470d8ff61c1e341881e853b005414e4705819606b2372c62b07e20c24234464d8dca1a42313c6a70e12293462741fb88e205cc33e862703f619341ca809915511c0e1e58327072d1bc60bd8a5b07960c9c38482db024a0754379401b942e006a0a2cc4f028a286a1ecc52107b11b9e1668654860f0fdc1f8830708d11b96365801a8dc71a9c36586b88d430e1c08d880e8d1b0f2c51b46818a461a522d4c69d13810aa61a483410cfa0aa21d1c5a9173d0cce190894f13e60f3c55583a3066519ae348868f0a56185a331c08f016a23720dbc4d7036e1dd216ac22b13390ab615682d5053519661fb83f107a624ba2fac7730be9192e33c8c8082371b2c08d463581fe064a29dc56b083234da210c611084106b629d81ac85430c4c150462b87ee0fbc0ee84688c3f187c3638665179d0e3634e838d1512056c0ae8b788c4734cc69a40258f4a13cc00380248c3f2fdc363461d883e106451a44818c3a221a239c473002a002c0098401080a13ba215c635055612042e94389936e1af433b86a50d4613d447d800b08550d8e3bd899f06c5090612485f2819f033c2af86c902460902067c0cf0c1a3722067c3891b92163c06743898c3e19ec2e186410711187e20e8a79146618dc03a864109ed187631d8a2e8c0b147c2928a2a8beb1e4412c45d59776085a1dcc1a51bd104de09b8c4110d50d161a1807506810a2e1bd88b682a7054c4794025804a23620a9c0c311d604141dc801a8187006c479815301860bda0a9c8f302a6135406e886b11de006c17b85d50f4e1e6c2038887141a17d45018de682a723bc4728153003614a447982f70ce60a2c1a245f5941a280c1a482310f91054e06b83e111dd030e26a8683116e19cc29485f511ca030c146886b04960a5c08b815301e2040468a87c882a70d140a88153046e077c03145f58b1e2c3c2f8cb7b11e517662ac8d008b5711a45af44ed85be09d2272c6c9134511163068adc83530c7c34181a917d90a6614c839684831ae435b8ad70ab218dc5d441e78d7a1ae435284ba82371b2400d40cf96f6322c28d866d0d1901d62d5889f005a046c03a822904321f2407988f102522394067851b144d033e479826d03cd01d6016811b00ea08743e480cf01e620c4478860f048203342228cf309da13ac27286750bb21aec47944e58d02177c35688f2888b1a0c09b42418c1e1a5411fc51f0a3637220f3cb6d11d901d64438075023616ac01682410022079c087423b99f607d64b58b0083cf23c429188f304da006a03ac1e7023616ac44f802d01ae080407b87c9043a23bc03a88cd062607ce19e873112c233ea0f3c11b0b56227c01681e7110e0e9c1d988cd10a203dc3e4807580ea23c20f3c5ab113e00b410c87c90196033407b8445152a1a9c1ce82b10d7615642b48802823723cc08d85ab11e2322c47681e700ce20c208dc11b11e619d435186a508462ea42b4863d0246177c35e868b11e1046e43585ab113e00b411d823f1a4a07d40f9811b01fe34c208dc10f11e2046c34184e511e6179e33682f700351396340898b09ca00d447945d58d06230445b45c988ca32aa2d5c2010b5600b407c87c90446087c443886b1846299c47745af8d062fb22d5c0f912b516a63cf82168b472dec35b42cd8d7e1b141668c828a9b027444b86cb110d14e635386a502e903b601280ec8a6b0f2c04e88f28a6726cc4d386b68a4f1e143d78c608a17190c550450184220cd226dc107189112d629c858c895f1d5421f427b9116190c0f441bb942206ec13d86b6893f0e0443c445984222b6a212c311062622d2203c60116e90f5e1088207127a338443c4379893a126c651426f86f209bc46441c3927e070c46243b797ba21e218dc31b16d5094e352801283ff094c0ff43a38d5212d21c1c6a916b50c16009811085a7003400287ce858307bc5f642598a1a264a04ec003013902fe341831f1736352a001c0bf04b2000c097812884b3000c2808003025e07f4137405f8a3e183402f425187d613bc20c8a488417147c30684a100bf1074228844b016e017c011802118a507f63418b85063e29b40e2cbed03de06a612c8683063e2fb404c82df17d625e20a1cc79045a2e9a06ac3bb127102fe06a80bf04a2)) (q (ReplayFast.packedGroup 6 0xc6c0064399808601021b8c6710cfe16b40ee83d100810ce601f8398853b0fa427081c9824e0d920dbc127001d01264a081c9126a01240008b7a8093072449a8001039201244a0407185421e6467d4049926a01244768071107e06dc48c883f093e20fc3098bf519a506de072893d11da103428a849f0b7617ec0db854109be1dd44b089ef0ba218a4100821105f2224c1818b2b0b460b1c15f86a50d46124c16e829c836f1b8c10483130d7a1ae431486a3155e079c3d188930e6a08442164071927a01c40db89190d721a943518a5703ce224c10883a301ae03ac53a885a836f14ac4e64071898624f42a081b711260a5410483130d3a0ce448c852b14be275443c88c50b7601c44604339927a15040db8893052a0824261840d0a0e135c3b785bb05410ba61d4833c836f130c10882e91232103428381b685d314ac52f89d51b8a21e2024c8ed126a01242a083391a0e1a9c17c89fd15ae18dc4498a570ab614dc42d824301d60ecc462831119a620fc17489190c1a285a174c935098610dc28382e90ed10ce649a804911da0ce41b8883f067201242a084750d4a27ec44985b907ae334a2dcc0e5062636e419e447588ea1adc56b863714ad11d6336870c86730e9c1d4889310b618fc4fd8cff06721a8c52b4371926a170c261869d0626150440a892506e22464283847509b20cf43b7820105d225fc44985b90c7e27ec2f286a50d46122c52b45c381ae03ac42d8a750ab6357452b44758a0e130c34e83130e5a1ccc3bd897f0dd611ec26b876d0b0e33b2174c201040e0f5c43c8cdf0c1e0ba2024c0490d710dc63068a1717ea334c41f404991da1b8c10486750cda1a943518a5703ce11d431e8cff1126216c024824188363282024c313074e337c43c820701d60cf4399875d0e5a25a43bd88151206246434886030866140c23d82a304821cac02484b1197d07264a0809d1afe0dc40e48cdf0b8621e20e4c1c9062a0dc42ed883f06621a0c6ab45db8a4625c434081230bb62c8a1b8c1c9062a170c43c87130a4625c452f83708e27027447685c310f2072418a81e711260cc441f8d5702521a0c38989188b870e0441f8ce31b89079e0f388a9159a1ae400b864304a5072635185c303921ad431b893d1232274411d88928b870274476851f13aa23141b988790c26279a274c6370b8610c20e4c6a313a2224c48c87150cde1a0c4628cd3107e1a040e4837310f1072604e88ed09d2072404d893c89d318dc30785df09d2279a38ac6a313a2224c4b8883f0e271c3449e83810d1e21e40e4809b81361e9a386ccdf093d1c261a48341064630c230fc69d0782187a383c3f105ae068c05c800e852b0c1c31581cd080107fe196829503fd05ce1848b4080cb0044148806502e51bc6231818e8cb3148430c4005800a1962372c0050dc9189e00286268ddb00143784145800a0512183c005060d16ae00285aa8c3b001430e4031800a00c2315c0050c5506ee00281ba8243001409045d7800a25221afc00506bd16b60028c4e89c30014497446f800a24aa1b6c00506d911b6002892688d300144914465800a2452231c005121911360028c54880b001445d4401800a20ea1c6c00508010dbe002846c85a70014237409f800a101204bc005106902560028462811b00143844043800a1bb2020c00509c100fe0028468807b00144f0400f800a027a006c3ab071900160078005001a00fc40f803d0c26119201ec00f000a00340208017119e02541698041011a12fc40f8043007a14ac2294095801e00140068041002e00fc40f8b6d02521e5a01fc005001e00343d9836f0496025440f844d0f2e010400b8043007a00fc2d687c113ba025a2d6c005001e00343d9837306dd025e3e7805f023a14346a787b4812b02540078005001a207c04e8d8e812b003c002800d012a1f3c04b84658f2e11360078005001a010438a4097903e0b4c002852b13e2025c306842e84db0dec3d9409780820b4c0468043007a12fc2264095801e003400285ac8083207c0078005001a09b429487cf0b5a207c007800d000a09b429487cf011a025c04a851b13ca02743e486cf0a4a140c1b7804106ea1f02136c00f000a00343888465103e003c002800d19fa183c389826d0fa116b638387b28913185c34a44658e1a0014007800d0f660dbc007800d000a207c01f803d1452113e1bd87ce85a71c5c227881f06de003c002800d08ca140c294851b05a61f5404e88010d9e122438e87f08913003c227881f0a521c1c1694465801e00140068711012a119422785d70912124440f86cf0b1a16b238bc44f0bae1224246881f008600f4292844c889f175c244848d103e0dbc021803d001e001400680170e2e1c84403844d089e140c309860d0fe2206c08e871f8496353a38bc7eb0e2e175c244848d103e010c01e852b08991c5e40387170e19175e002871f0bae1fc440f808d008600f439188070c261f7429581288e471c7c390c00f000a003438a471f8bae1fc40078005001a1c7c388881f0a36157423280950d9e1a442c68b23090a16b238fc81f06de003c002800d0faa1c4c28185250a520b4c04e88010d9e1c7602083750fed010604e880106de0474403881f008200f44e489ff10361fcc318813982722aba389c00f001a00143ea881f06de00f401f809d100228a46aa8cfd05a6) (ReplayFast.packedGroup 6 0x18fc203c015149d0dfe35183e30d4a1a8c336837f0c7a1ab40238b83024625c432c437f8d7a1b2c30c89390246148442142f594da1f6425242ef81ea041c0a1809d141a1f220a1c09d110d04ce0e8800e811312e40f180168103020449840878ac61af2040c2ef114e127424d837f010e050c49485bb085a1eb43c18089124204cc040866109f6143441c888908c504ce1bf8133125a184c2f64081810e050c49485bb085a25a43dc813310e6185c04082f511cd02061bf8087028624a42dd842d0f5a1e0c0448921125a147c3d487e111f2117422b808110121b2c4ea8407117d050e099892d06fe18342f64133810e0dfc09988390a1a11d43c6892d093a126404e88e70b2e1b2c5788d96826724b41bf809d16da239c50b89128113127424d85051945021e1bf81431242141417788a708ba116c22b8089010e02042fc8601103221cc11689f311a61a740994143925a0bbc453845d08b6115c0448087010217fc2fc8601122620640a1887286ff24b404e88e707360bbc45384411072149450181e113aa1a4434a83f707e219cc336866305b20d042d1837f04e218ec185444191ce0e6c17788a708ba116c22b8089010e0204237850306f214644898921088214e443989c9103111be17788a711ce0e6c24e849b0d2219cc33683430d72035c2a085291242142465241a78ace1ae425a81a708dd159e2aa856708de163223ac49d093611d21bfc6b915ae15541bf4315862a170e29486b88b73241c373400d875600322dbc6cb0bb511660ea8634870b18c422c4335834a0cd20b9c1dd02e5050e28f8142862b0e1418a439f8a420e7a2dac5291371163e2c786d08a5b163c29645318b1e14c20f2c58f03c915de2c785768ae7163c2b945718b1e15c225fc58f097d15d62c78574802f16d400b45b38b66005a2d8c5b1002d169e2db801683bf077c00b41e383c6005a0e8c1d1002d155e2ab80168aab155400b45538aa6005a2d2c5a5002d07860f080168b43169c00b44b98972005a2b3c5a1002d15762ae80168acb159400b45638ac6005a25bc4b7002d157e2b380168a3b147400b45298abe005a292c529002d146e36780168a33146c00b41db83b6005a24fc6c9002d0e6e3668016870b146400b437f802a004c0058746862b19dc35186a506290bd617a8c1686f3149400b42f795de139434742ef8b720bbc494892d09360bdc45f837310e62bfc3d387a90f361f8467d888d12620e6c36583b516550bde1bf82ef125216ec4968683070a21cc2fe842d0f5a1e0c17b89310d961934671850306f2248217bc92d0d060dfc17b8930870b0d2c1ef837f025e0bbc49480890102126c12e83850e7217e457f870f0f4e25a43cd87b919f60bec60b437f85de24a4496833110720e041bf837510e6239c45f81291226019c00b8be10b862482177c92d06620bbc41c838106fe0dd443988e7117e33843678067002d0bbe2dc8931125a0bbc4398373117e1a0c222891305ee127a177c92d0c1e0bbc00b8931003617b65b689128b87145429c45b9813a239a00dc613148a006a29cc49b093216ec2fd840d1931127e5b680168883127424d84990096180c220875508eb1dec4b484fb0cca10b2231c69d11a510b624d85ec880f1b0435f83c50e5500f620e852100790f662878cbe879b0c1c0e5846308020f341f742df85be096a1dbc5ad04ae2afc50d43358346068451b401f83ba007a0f3c31f14360c5c2d68043163a053a0e1c5bb1aca0cd2082c4a107b1012650181050a460d0c1a4867f064600c42794017802e02744764017927e25043658049115a0edc00b88e90cd60edc00b8049115a24fc4a086cb03ce070c339866d138a0d0c35b8ad7145611d45068646876f079c0e18049115a24fc4a086cb107e0edc4ea86910d2a19cc33683410d6e2b5c2ee853910f228444ab842d1b590ede41f81e703860124456893f12821b2c1db8a2b093e14bc43c84070c1a2fd429cc37b1189101e4a08049115a24fc0f381c3107e0edc515849f0a5e21e442d893501c2150449e8c3d0eea25842038893141a0dec46281a914d914be365861315e22bbc35b8ad70ce6244224fc83f076e14ba237c1b307e10ede0f38049115a13ac536846f0b7223120f3c1c3009222b449f89410d961ae435e86790cda1a8c57883430682079c2ee83b7118a127c41f853913562ed42dcc37b10f114e601686cb0d22044462e8964893f250402488ad127e1b2c35e86b90cf20d0457885dd127a1a8c0f3889304020d0c06b866d0d22148c2958935074624621dbc941009222b449f86cb0d7a1ae433c834115e2177433683b711d219aa1dbc941009222b449f86cb0d7a1ae433c834115e2177435181e70cda1a441498a110c2610b4297429386820d0c0168965092e08f20e1c049115a24fc4a086cb02ee0edc5cd870905261ae435e86790cda1a94351864b0686295c41f8c31092a07bc1bd88c503862cb41e885390de10a4e02488ad127e25040bb829311260edc365856f0ab6295c35186b70c5218dc49e849f12da231224fc9410ade156c52b893f0d96012445686a30d6e18842b68b9b0d060c7c5104017809222b45018d15002e263c23ac04916fe22b2237c049115a0d0c1a48325176910b64d58017176a2672024c049127d0f5e35386fd0796090c1f8830108dd0c5618a8250801b))) (q (q (ReplayFast.packedGroup 6 0x1a8c35281090006158c51185fa802307b4008822104820dfc1cc86a50d4619b43658acd06ce08d43ac88710ac6288c22b882684830dfc1cc81ed0d4a1a8c33a860d0482177c0098030846b0d9c1bf801107322b340f6823504421a9435186970702101c5b686218d9619b42b18b830a4a1a4230cc31308df0ea411cc0eb0471101e3658797002633fc2b188551ada11aa1b3c37f07322b3461282410dae158a008c37f000607b410086a50d4619b433c8011080e09041b389d9113e22044328af1114a17dc176846f10561a4436b852488df04bc025837b1136352c21982450be6261413043678d461a940f6840700220e6433a83670062177c120837f0bee11d43538209073207b410086970cda19e467f863506261a441c0864b08de0ea4075833d0e5a188430c446f88de2092310c691062625a41d382ed0c422bb43e28735067a03ac3bb46218a4a0dcc2198c730c41192e189888b10aa20dc1d380eb17b6149231ac5f70626218c4388847074e03ac19e872d0ef625a431a824518e10d9e1bf84750d4e082418986a30d4a07b4203824100220e64100866d0cf207bc1b3886310e233fc1d3884701d60cf4396877b0c6b115c4138d4b01c6219a1b3c1ed06fe11d435186a5080e0904336836707021a4430cc8290c9214921b3c1ed06fe11d4353820906261a8c3528407048200441cc82010cda0e9c30c8cff06ce2154075833d0e661bac1c08691106e137e235852486cf0e641bf847519fe1a9c10483a703da07bc189824104021a5c336867907020dcc34885030c42149426987770a960d9c07583b500860cf4050872d0e661cec3bd8b870dd6377c26f840f001918866a5882c8c330dfc00183810bf7179c418424186fe0e6433a824086ff0dfc040c09d11e10036040800c859b020416645ed810225722f0c0811905071e04081c68bb7020464841638102058a2cdc08118b114e604086de89cb02044df449981021d3a22fc08108bd123e04086f6891702043b2446381022c4222ac08114590dfe157846306fe0b141cc808706fe09740f680750d2e19b433c8455022e24e426185050b02166c27e446388c622c222ac36b18c60da20bac175032508e619e87330dd611aa0bac08f03b2034c0c780ef02e90046003801104710dfe1578399010e21f41bf86110fa50dfe23188b10d4e341c0f68229112e0e9c189807512720e6404382010cea177c247848b090a0dfc46484e51086115424c833c88ab035c075845489cb0dd4458437f86fe288c42140878736021a25acc01098611fc395449b83c6010a231c1ed045a022c43e8a0310860dec46487d914d90f8e1bd88c887331a8c35281ed0bba18f4009800b002a01d402380010f920e645f98af101150e660f6866d0d4a1a8c31e800b002a18fc35683310472337c68c41ed8d4a1a8c336867507320f8c231847503da18f4009801500161d641c685e30c1a1e5c1c08457170507b603a839908c611d435286a30cea17942f086bd0c1a122c0f644758d961392237c7770a49118e1f186a50cea346415785e50bc2106c30c44559596217a1f1c6a50cda19d41f184231a320abc2f28ac909161af448e8b6d0735108e3658cde87c7027435286a30cea0f8a1ccc09d0cda19e41cc8a4707790f8e4788ba90c1e2af21dec9d919be22c21ccc09d00ea1a94351866d0cea2b8c4ec88ab17e62eac458886519fe17942f0884b0812106c2fb88a50d221b5c28185251056012c07084c308660ef21bfc1730cda19e41cc412381322c7a03ac6a50d4619e433a842300ea048c2f2863d013a2ea41bf834117e5048e35186a5084619dc22a83e30ad213d40918463044603e404a446380ea22c404e837f11e1048e1f185690246118c2ee868b0d790f8e35186a50846115423185dd00ea19b433c8013002a02743e4837f175611bc35e83e3068613ac348446f8d960aba231c6a30d4a108c33686750bbe1ab43478d1888ab1a943518677005a002c2b484f4821302745d4407580ea042430889da821301d435186a5084619d42ef85e3153a18f435884550026048c3cb851f08dd01d635186a5084619dc33a84750bbe178c54e863d0d6208b400984f517e6027403a84630211043e0bb810e88eb1a8c35284230cee19d423a85e50c7a1ac40098015001613d4231809d0f922b845f98109821e05dc08444758c1e1a8c117821d04ce08b423a83e308c511d635183e30d461a94211867709ea19b433c88430f9a03241b58c8e88c7048c216cb6d0a390dfe35186a508460cc4216846308ea0dfa084c49b0d461a942118677022613d407f8331021210b4231849d981a210a24dc6a30d4a108c1988109093610b2084c6a30d4a108c33a810903ae18f42ef849b88c6217a084c6a30d4a108c33a8677022613d4336849b0bbe178c31e86ad08aa337c084449b8d461a942118677022613d433a8463093634642f2449b843a04221bfc33109aa0dfa24cc72d133e364a23ac38110f9118e231866d066211d4365860f0c1a25c4581883688eb247426a83310c2230341bf446f8d4a3462231cb6d0a521464091445b88b611761c0887688b70cc41bf883d127219b4365860d122e115e348844196da14921bfc6a50d4619b4211842d06fe1b2c30689710bb220dc0918b6d0a310dfe35186a508460dfc216c6a50d4619d42ef85e30c7a) (ReplayFast.packedGroup 6 0x95c0a285ad0b0201445c286cb116201fc1348b770156217c5b6846b123a1dbc02e8c9706c501460468051128e1a0c6798b6d128a247c61a8b1a828b16b400f81b702a1033614e827500ae010c1db83ec811b09fc02e808d053a09d2046c27f13c614ac4f5805d028a140c028824504aa023408b8125024e1f342708c331a9e250a046c255048a130c0a78dd516ee22c442f846b0ede25a420882a11a0e02341e58a5b0cda251c1f68397019a32f41358c750f9a06144a1427f86b20db402183e900ae09d413f825506ba1a2c18b807f0a590db60a2836d089b049c27083ec86db01441ac83690d061f4a1acc52502070e6c4a3405180a2040c13a83b706b20fb2134c07f1271040e27081cd00a2049c0a7867306da09ac33e8269020600bc2f1844c89730e9c4b7444d863e19cc1b6826b089a22cc57788b0889b19cc1b6826b048a0c0c22689430ce62bbc4a2444d864e0c3c65e85bb0f4e1e6c67d888511221a7460842698ce60db4135824506060ca4195831f0cfa11343e087b10bc61ed404dc09b19790146339805104d20db2028c05700860edc1fa832b00ba0ca402887970bfe32ec28d88de86af13dc1ab80b702ad027e267809e83bf077c25c8016890b133c20f809e88fb1a9c2da86b888b7280c4238a110f7e294c482439593d62d5a0b7c16f0729047e265811f09f902a605481c70b310c0618085ac819b0334539442b93e621a44178a11193902a605485988823267c32f8ac4880f01742908156815302a42cb40f981f2043404a432f941a0cba1ccc39b000a0e640e884e107dd0cbe4d587bf0462267216bc89b055b01bc42642a58d160bda084c51b021105b6197833902da003a057c30706060f5c595803f015e02cc681428f8aea07440f18401007e003c1478b5d072a14dc2bc424196a607920f3c0f1024a079a110c5290d69084e229848508a1052e4b481350b3a259c2f9406980d2084c0a5883d140626643ea414b848221dc0a58220848324e4034860f139227c409442139a2a01a20a5c93900d22fd44ea860d122e11040348ce114da34540d440bf8aaa158c02340b98ac61ad2034c069048224e40a5834112ca0d0c01680b9022220f411e81ef10ee02fc11040b9848224e404e88eb127601a410980b902960d0c1a08965005a19ac3368683054a2d62155c2d90615052e0348877127219cc18f88c306f619ac41e40b98426235c49b806910ee181c120889105da18c434e80b9063e230c1df8c06817324ec49c809d11d60fbc120806907e202e418582d710ee0d041a18965005a0a943368691177e052c461837b10790a9635c86b715ae061c323811108e215cc0f04213813a23ac49d893904820c8417c86a7055a2b5c5af864680d30274475806911ae0ab40d04069813a23ac3048939126e084c1c385f909a20904448863100d20b941f783f7076a069415281e501462d4c2568bf50c26245a152c06905ca0fbc1da824111220bcc26888590bf218c440888ff0732230c18c82a50f32174c22b891708222c0400687430f5d0a964b48b010252245a051c653135a2e5a034c69d048222442688859075617e4318881111fe028c32b87b90f8a1eec4cf87250f360a94155842b050e0a0c0348406814717e412088910c62028c3e2865488af184c1dec3790d29028e34e82411122134442c83ab0c62204447f8725054a0aac143828308fa028c1de899f080f101c2bf86be880f204447f8335076a1cac36343bd8bf218c43dc865484270274475893b1272134442c89370bf209044488631102223fc100821306820c3c33986790d221a3c35c86b715ae184c323891708e215cc19a85a5076a0fdc21982e515fe1ebc4b487430f7200342588656855b090449d86a71ba60ccc35c41a186420fbc1f884e10fae0684354839513e6284415643998086078c002437f82ba057c2f6433587de0fc40e884e085eb191c23885728483088c12082f510ee0894595830306fe0fda17ac939141a0bd441e833504ba0dec461831f0d062e1411887d50192319219aca0d06920cd41a1437f858e0afc05781ed834a07b219ac231064a1f52120c93b066a20f449c86430c76011c35286b90aaa14cc1208a0d06fe1f54192834112ae0d0c15b80c9013a23ac1fb83ef034a07940488b530d0621ba1bfc53310b206f449c86b90a82090446b8231170a0d0446186730d22140c34e8367877e36fa19aca0d05eb0e3c50187d4848302744758295107a02744758241118631ac1bd887684830f2c18383ef066a100211ac1d103c6003a111c09d11d507b616e800e837f016c13c4109860e0fbc0f1803e818715542b1810880eb02dc00b40118c7606fa001c66d03da0dfc0018011045a183c17b83bc80230dfc001839903da01d435286a30cda004411b82230482030c43587590d960bd434840c3846a0dfc00181ed0022088c1b380c3106208dc3e4867906f622dc3ec834286cf07b40088223048208cc11b837f073201d435286a30d2e19b433c86cb06861a4435e82f50026223c3cb82ed06ce15cc292811086cf157c0c38ae915d90bd604a80871406305211ac1ed0022088c11b837f00060e6403a86a50d46011c6c587d519fe280c41e82f504430dec461401186fe000c03a8011115623ac22d807506fe000c57888ea80230dfc0018011113e0dfc23a83990d7a)) (q (ReplayFast.packedGroup 6 0x4bc3418b85063e125c13241b783be06dc1c08862836f225c134835b11060aac44a81df08d206dc424435b86ea077a155c269112e077c155860f08462fec3398a4706ea2202155c1df10c60aac1acc37b11050aae431889704d2077c5fa829307022202149c003059e2e12143c31f052507de28c8690810f225c44c814307be07dc2d18899028607dc35186a5010e223a0fbc89705560de444584330a32224444c862903ee000c44a8aaf12d62bfa0fbc629112e0aac28c889109860de444581430a36077c1ac888317f617dc0fb88950b760a1c58b41f7912e050c44c851b03ed0d6631488970556146444883791116140c44c81430a36077c08e813903ee2252155c8970286146c0ef89d511060aac336811d06b218a41ad889506ba224428481391116115c1bd886286bb226444b81430a36170a1adc143112e226428d82ab0cda0d640fbc1f70aaa1ae21acc899112e050c1ef85a28557050c12a889683ef18dc0fb429d823a04e2143c62501ae29b444042659102212426d8a6c83bf09a415581df112e226414e882904ca027444382870c9218344f8428791060a1c448889509860c5c442869d063237d46c943178dc60be424882f4850f220c43181d507e20fdc16c83170d721adc09183dd06660a1a18bc1d507e20fdc16c86a716a90aae0ef889710521a0c348852b0c91077e41488970a4a226414e889104ca218c04e888703c2275434a88830bee092c0ef88950c1a222c21982970be6079e08b87ad0c4605543c180b703ce11ea0efc82903c2172c30b81a707ee0fc40ef82aa853b20a4134829c85d3156454d429d912e338c441826510c625c43398afd050f0dcc44042698a9a2262132c89704ca183c44a861311160274443864903c2146c1348891000a220c2dd86e5110a0c6434e84c3084d09a628d852512e219c4336889904cf14a41c84265912e099444c854d14be1922132c8970a4a1a5428d8142836f06dc3418375110506de06f8aef0d22184c445864907c21464448419b90fa26ac508819b07aa0d2206ac2870dfe1d0c54440cd90fa0204134827310fa03540db84a1048a024c5c2894304ca099c11583bb14da24e429880d71412033213ec067108504ce1cd827d02660fd213fcb9718221f7a06ac0d504e721f404081b704e6210a13ec1e307360fd2139c94700ce0e62135c4330d8e1f943f187830f1213ec3328140828b143c2ff8433029612ba06ac87d01aa21f40408b85033606dc4218509028a19b45cd885f14da0324065836504860ed4683869d128e0e642c081bd0ca1051643e8081170a08b44a1831f177e0dac0a282698732251a0f3c57d002d07260178156836f21f4002808082f718f431b801282b7057c0ad84e4828f158c081c555002501c61e981c880830c4c25c403183c214740ab4005808200c40db800500e2245c67180ef8d96247a002c00504e6040c0a38a5480e300c40db80410d0601c448d8423123d01c601881b70082130c0f388a5000a16ec13480ef0f2e07bc10c817b111601c446840ef8b76130c01881b70082079c4528683024a286c52d827f0b5a2344077815505422154292876f08d509a601881b70082079c4528683000a089c4458cfb04d21e8423682630dd6137c42a4269806206dc020891e83cf00c40db8041000a079c4aa42638d961a420dbc683000a01743098cd9088a14ac25086d48063010448e803103aa06dc07f8406836f00c412e8005036e066c4588c03128616ec49c84c304c62ddc10c889719f61e6413483cb0542341a134c25d000a06dc0cd88b11806250c018893904c62ddc10c889719f61e643bd84c3132a09ac08b80ab138d098e01881d5000a06dc60189430082247402e827f072a049c270817f028b0d6c1b08c348063097400281b7033622c460189430b76080442f80311a0e051449c84c301d60614150872c828b097400281b7033622c41898c03128613540a280d704d2086425c8896828b010448e8005036e300c4a1825d033622c420381e106e20cec3e682190b02225c34e8c7f19f500c60db8041123a001413180310f9a09f40168521028a33c46a2427d800a06dc1e5885f04ba066c020891d00ba2d3413e827f943616b40a7427d9272130c12e8005036e066c458811704d602ac2c0846b191a13f2135c1e10899098e19383cb000a06dc0f886f3132906de020891d00ba001410081e71a1e04944588939143616b4028814f01ae03bc065885f08d61de439a81850d1a341a0c2c31305d101061318005008208040c281170a0604946018943036e10b449c4263888201020dbc4330af625cc5e44041808206dc09fcb6d03c101060c28125086e0014100802300ae09cc09f804314aa237c3e68041043a19c44a187a51aee24e20dbcb6d036d095e169836f012a15dc23941b782ae061409384e1089a0d741b0827d000a00b40c28125086e06dc12ac51b0d2106de3e6821d0c29061650d85ad020605540028a1b0b5a06141b2826307d906162208b6d0a3a24e42618005143616b4081814f103a242c28180d704020ed402183cb0142341c1f08943045a08a410e88b1112e2e4c18983a710be0cf439687330e761bac67c800c82070014132805700860d92066caad1239014602e89eb02a9001606680510009033618083b680a30144046c51b0205014604680cd04aa) (q (ReplayFast.packedGroup 6 0x149c135861f0f020f0c3ad878907b210fc2f98141054611dc258840f048e085c33384e5091e1b6c06d8161018d04d61ca807510560304432837b11361a0c04e889f1a72227402584330a2a17fc45087f50b0e162409a82170be61e9c3d687890eba0f6421f84770962102420787a9049a1f8c5cb424d80ea20ac08c87f508c6045c34e868311420ed41e0836909ca093433e832b06520ebc31487c118ce021a144c405010d093627282890a71085e08b88a1048a091c124836b06ca0cac19480430f82028400c8538826b012c21985150bfe04d42bd82970eaa1e0412483d9087e1e2423b84b10db103061ca83d7086601d441585150bfe027444f851b086e22843fa8ce10c1e337c44d866f01c604743be8781131a0a5c4af875b0f121f84122824d049e085c0a082a31546351c44e865f043a0efc3e086c70182161c1e98455151d01d61ca85ff013a227c1eb851b086e0b8429281e10d2a2754307889b0866219412581b70f5a22cc3c1841111560a5c23d81170afa055403a8622882314a42db43d787ae0e5210bc09d113e146c1ca8dd30dc615542af8bf3109622bc070821687eb04a458c4395872a22941bc8a31114a14ac1ca41c987ea0722170c52505c10fd645984110a4a146441588ab07ea157c4ac884a87eb104428c88ab0a4a20ac1fa88b318ae035c070884b03b6064c35c86bd092a3092208c5cb05c107363ba8961155d06c604781cd0362188a170c8b307ea0e5404e889f04c619c433688af086e1b5c4c48b0104ce1e9c17088aa87eb02744ec43d7886e1b5a1cac3950393027444f40bb88a6282422880bb039104ae09588c087a7162428484b501b6123a1cac9d7072a226c45286950c26183443288af0d2219b446087a70f5a1e6c3ca88b313120f5c34e8a4b1a0e021c37183d3060e0a542a081b504b220aa1ebc6950c26219430688af116623043d487e10f5e1cdc1258ac507a622741df837b1ac61b1c41581170afa07840aa8449002d0f4e348866d0ce6374c3718ad7034e15545d580890b550eee32a86c105ca0e7e1da83ee872b1a0c13188b286ff0fc41fb8b53035e0b64007436d83c20e6c1f8430d918603fc019830d07b60042089c51b03ed03a61c3811301d221820ebc25d14220db2074c85f10ba09743658a1106da01a407486bd0d6e19e457881d712ae0d043098563010e080442a86310c7103a612e845b104a1b2c42e862901d2115c1cc8855109a0a7628a829c81d318a4365885d01d21ae433c8af10682184c100863910a903a612e8a1106da124435885730b921b2c56b86b904ba116c1818c1d165627441fb81a516a603a40f285548227217c42e884b10c20dfc189869d072a16ec3658b010f4e1e6c3938cfb0986021c42c81130cda07da1cac4370eed0dfe42a801b02510db64d58a53133a1efa089c6b913a2044a18dc25d07ae1b2c066427387561a74689831b06fd094619282d280fb19dc35186a50c3a13d202cc51f04a100ce1dd856d01ee016401988b115f6045461f810b178100ce139803300fa276433689b684e7147c28c836d11c901f60198263113d01661dd80f700b201f412e8d2f07020dcc1c886cb072a20b428f89d480fb0cc403e8273071101f6198807d106e2394438837508da22f203ec12910d6209c033831480b30eec07b80590a460f4c17e867104c6239400d886a80b30eec07f856d01ee23c448e845913c614ec1cf805900f90f4e043852305fa19c41318c23019e0e4c47743bb81ee245c49c8d8b00d222ac1cb89e30036275443b83b786e6230a1cbc83d0252117207bc0f711d62db42af839b03b601a41fb83f1072e21dc1cc84e11af606cc41e85b10a4a24e21cbc39b00d222ac1c08373127220f4461852513a90e5636589b715e21b2c2b682ab0c2d0e46198849c87130cc41b8cc8f10850db6365836d02161b5a1b6c56d05560e2207bcb6d01ed0a9606688c8835b1a1c15240f781ee06b41b689b6835b15b400181ad06db127c47841ad86b2146447840f78ada05dc1cd81db04ca11f433b86a30d4a03dc00a801308e6002c28c87cc81ef15b435e8aeb11f612542d980f7035a063a14cc6a9065a0a62180c3010dc90d861cd85290d461ae218ac39b06290d7620f810d09e50d6e2af86b8868f13d447d897b068d0d662e186bd0cee1a8c34984ee85eb103c2f642ab80061ae2134c70707dd09961cd85c283bf121427b41b78c021bea043c0871131050e12385ee810f050c1348897010e077c1558895036e2204132884905ea218c5088a8106b222441ad888b0c26279c578852f0c0a1ae21adcad90eea25845e48aaf040218a461c4359935604343d842f583be021c1328849036e2204155889505ea0d6c445804b06ba22440868a6d06b10d762a580e108850d6e17a800703be099444b81b7110209a4097835b094a0d621adc51f021a107c678869085eb225c13481df06b60bd428f89d506b10bd644b81b7110209a40ef812f0556099412e835b06ba1ae456b86b705ea021a1aec6790cda0d0c1a0826312ca2c9a1adc25d04ca06dc4408897055609a404381df025e12241ad866d050e0d621adc6b70d722b5c32384710ae626ac2758db10f6109960db888106b60994431435b82ee28445e38c4884cb077c1328883023a021c28682ab0e3e2252132c897036e22045cd817703be) (ReplayFast.packedGroup 6 0x21a17fc2ff010d0aee15d8086856f0adc04344198c76021a158c2b1010d104614f864680ef01dc04342918522021a181c303010d08f614f823c86170a7c185429b853e0a6a161c2c3010d01e603c8086880b190c04342bf857e021a163c2c7010d089e113808684330864043421f843e021a118c231010d0896112808686b70e6c1ad431d879636420aec62b03420c2401f40d98d4a36ca063c31d02ba036426580c70f0a13fa1f9c525002e16c424384bc83a3074404343d99aa632f215ac54b0b020ad2180c3010c5509de13a827700ba185215ec2bd010d0f264668a1d1aba030a19dc1550192055a01ec67b067600f20e3c06911550606314863f030219520ddc1c70b3d06061768086814706ec41b83d70d6e1ae40e6883d0146270c51e863713a2284c41340a3837620dc34781cd014606041e741bb8d1e18340dd884081470ebc416882f077e073434785f707ae1adc31484ad014506ee2e583af105a0f5c35b8629039a0f6441381bb105e0efc1e443d9875e20b41eb86b70c520f641008991199d0f6641e84c304c6140c1d7882d07ae365c1a480d709b21d5c3b743d78cda0b721e9c6b915ae15ca1e7c9f3062e0be437182310c860ac404b857285bb000c42082dd010e0ebc41686a7105e0efc0e6863110860dac1e4825f104d0f2634785f90146184c256883685bb2e0c32183c9104e0c0c16e8acd10850b765c186430d4e1a8c0e686af1386124c5ae89750122026416e81e507e50f260e686a7105e000c42083af105a265c6c943af90860ebc1b5c6cb06d50ee63c384fa875f210c34783af1082183441b8b6d03990ebe42186910d1e0ebc2e586170a3e20f41b584c3039a34e44178581186a1a7418781e2875f210c0e6809d10621b2c5fa861313f10e5602183ee839b210c0e6836b813a20c20e6c49f039a0e5442041cd893e07341b58087159a30dc35c436b839a0dac28c883d06f220dc24f86b90cf22e0c1d7882b06860d0406b820107450ebe10883a301ae03ac4128cff03b62b020e6c36b0a3220f41bc8837081a130c281849f0a82188426b898903990dae24f836b0d7219b4131436b893e0e5442089d5105a157c294836b0c42209441e89d11312021c1d7882b04c619cc1a1896d01ae209c1f08457106d0ebe1888d21042233ec1d98962872b0aac6ae836a86fb14a4278436b8aaa158c5f142338466021a1b2ca0d010d0d765ff808686572514307887e811327ac04442298c2208a469f42478c02091c13042498c0212cc255877b133e160402786c50d7e092433081430bc105be1e7816e865315545e14307813a23ba170c9c310490a3e2aa856316f9095e68a8a031baa022c1a4412b8c0e04aa05dc4a104ae146c5b6891f017604a4109c6130a562c5402e841b08a612fc0ee89bd1b06007a05dc91f0c260a3c094852b00ba02ec2298213097d0a3e48f82570252147c3098b1500ba106422984bf03ba26f4079801e84af0a3c309891f04ae2db428d4257851e184c48f8005108a095c430801d12761a0c5b681f6851f095c4308005108a0a3c341868f0a3614340de858116da247c537893b0a960ad64d8846a851f1a0c03a831f17ea146c5b6891f14de24ec61a8a471289095e00284690a362db4094891e849b08ec48f41e38b761c2a0e8c00313f5070e48f81c303930dcc03a41c38d96000c14986b71a2a22f42ee834106920c943cb810103570dec41b40018002239448f86cb00062bbc5fc86730496013c3b7837300ea1ae41a1854115cd05261148086822b054c418409593561c42037ca0d00de146c04a89ab1b4e26ac26a8349022a095a04aca0d0aea2e6c5d2832880df15040d5806f00d22d3c04a8575051e07240e881e3046a16842d2820908021a441f7867305ba0d043db83430d3a2d74100822504620524217807b09ce0b0c314824d105a210441b84c30632070a126c24d10e221ec261850908f1025650681db1736061c1a48231065101be0d58a0d053e135402489ab012a11940378115147e08c4227409583560ad41f789ab141a025408684eb01f2095c169869103c619cc0f6807b0f6e19141614095935628341a48343046219cc04a836f0aee07da15ac049080207440e5832a8357283414f840507ee0c1c1f88761080206cc0d582e1009226ac15a832b0aba14640fb80170ce619c425e834106860d7451f851106f61f2a195c9ab141a0a7c12b8349068628fc11887cf06f60baa12bc10d09d6095a15ac10b05690ca604a836f0ae10b8620282e107ee0c0c1be42b586920ad40c542e187e20fdc18383290aea0b82194c401141a2e6c5c783b9056a0d22170c3f107ee10040d98303060e1d841bf8a0d042e0b842ab856517362e3c1dc8be300ee0b4a170c30706fe1d841fb830307e210040d98217104e20941f883f7080206cc18183070ec20dfc0bb8575042e0b46422824d86f6232a10bc52502aa188c00b84490d29072628d89d50b4a10120b0c5bf075d050e2c1853c828316044cf89690b762a5c1b186bf193e0b440ce869d08be1d141e4413580ea22c206dc319077e2a22060c5c1028501d61eb839500ea0724457407580ea20ac04e889f07ae146c06088ab0a32275444d89d315bd0306459807510560e5428a85ff013a227c45087f50866130c060886500960dec44d86831a72227434e813511c6))))) (q (q (q (ReplayFast.packedGroup 6 0x17b20d4c485120104ee168887e8243169435c411d840208441a0807481e330544ea40c980b201d2003c00700c60cea051cbc90f421d743cc877b081a10cc6bb8507098611ec292843d0b2211e204ac6b915ae35742aa8ba880df1f3402cc12100b2047406b806f00d20d9404a8b8f0276172c051810101e21efc28284c30a9613643b7896901921e5c57b80dd0d061ecc46087ca819301640378069023a035c09080a301e20d9404a8b8f02021efc2a585050986100c26c40a3812a03241b281a90f9e0c941a08225104e01640378069024204745c788250a9604ec06b8505098613643b7896901461a0c460882c8353032404a805900de08c41a086730147028c422413b812a01640378121027619cc348868f035221043068c14835301bc09d8673023a0c941b2812102022bdc467413b812a0d9408e8341089a08c442080f10f6902561b2811d025e08cc136813b012a0d0422682250352231a04ac67d063e0cfc1758095118d04ee136823300de0d2c09d86730d1e184c0e9413b84da04ec1a0426d8b960324037805902420b8c136869d1a0e0f341e7426d85c6048402c806f05ba01a4064812f06ca047406b82b705de08041a0867904da2b1462f87de85df333c1fc879905ca267c60f42b780de03245778af10ce61adc1a085bb0bf2080415b85cf07de2f643cc42e380b201bc16e8069025e0d9408e830517ea1a3c33983410b7617e410082250b9e1e64465875710fd0b76314805900de01a40978365023a0b74171830517ea232a171c0c900de04bc1b2805900d2047406b812106621adc56686790a8211640d481cf05ad0b76314805900de01a40648365023a035c0908581165e2a4c062877d159a257c27c426d8a821ae41824233824204bc02c806f04660164037826d0b960484097867306823054112848884db09b4339868306821134463813b86f604ea136c121025e01640378233982a1a420e9c60d10f605961bd88c6819301640378069013a048408a811d05de21440de854b01ae0322037c11d01ae01640908165013a08cc03781d3044630ec42882538a96073e0de80c98bea30f2037c6cb02ca232c365805906ca01bc0e7811d063e1a0c5c2846504621f440648a5b05c6034a119c1cf03d1074e04e88b6839f04bc0e786cb0465073e0b2811d01e2232c0e78b8482cb05940e98233813a04520e9c23302ca1b2c1b281d3108908ce0b2811d020207a61b5884482cb02741a58491024208cc08e81e902ca002436586e9018908ce02c81eb9b12088a0f4c09d0696124419286cb068208941bb40ef81de23920b2c12f023a016408883651b1a0bba08ec343064a0d241188417023a1f3c1758a8104d9047608e8417069208c41a1832506de19e402c81210fa21b2c1e986b703aa0adc1fb413b8466089443d411d813a105c1a48231092d02563068ab480b301641b28095021a08c41a440598276012426a81210d9612141b289ab00b215042b685590ad205942ec800b037a160428682590f1a04740efc51f119d04764ea87cb023a0d8a02cc13b02421b2c24283651356012456686b908820d7c20286790cee19b434b82dd0d4a042c1a080590b02143419782b703d206f41f786ef0ff904ee0f58a0f135604ec1a441b3894620920a3c1df09e1048624e84a5095e0d2c0a386910ce60d04112812104a6078414a83f106fe0fdc21184010366085a090c49d028e1a443368671094a0d94132806f0241094e0a384a5093a1a443398343068200b4336869506ca01a41298305908a00740624253890a1ae456b835b0aaa0c120a3c5190a4a0de4257844f0962127425783790a4a113c1b2891f090a051c3cb84410aaa158c0054147893a129424285250a322e6c0a38252889f0d941a4834304620c942278a3e895f1274257869113aa19b446586b915ae12142aa8be8895f14641bc8525095e22f42588343069208c417544af94da119425744a5893a027425244b1893a027425884a5894a23ca258c49d096212e425a887e8973089419a830307ee08d459484ec896b12742428b8904a615542b18758890b1a8c242425388822b3435c8111080a106412944b1896207360e6884489630974257849d00d2027419884b10ce619e4347837b05ae007435c85a30aaa0042258c49d00d2035c22683410402180c1bd88c70b7610342ea44af86ca06a2252c7ed01861a8c20c85a2893b027428d85f0892f272c3e44491826e0452246c48d092213ba1acc3f716a60b6418542298d6e124c1e940878452021a037c06f010d0a7e14f835889270a7c2e44317853e0c5a07bc29f01ed00ce14f803280230044043448f934a021a084c109010d0cbe1978086890f321c04340af815e021a091c29f02450f361e68086852b0a54043438f871e021a032c065010d0a1e14f828686670a7c199448593a2021a23ec627010d11de376808688db0a7c4b240a7853e029a01ac035010d11a6285808688cb307404343838706021a05ec0bd010d10e621c808688bf12ec04340ad815a021a22ecb61010d05c614f817088b72cac043445992ae021a22ac29f18e911363db808688930a7c61144439006021a220c8a9010d10be42b8086885b289404344018802021a213c8fd010d108e3b08086883f2a0c0434417882e021a20dc9ff010d01ce039808685670acc04342b98572) (ReplayFast.packedGroup 6 0x2d141d3823901d2075406c83f707e2048c1da82d90d86003c1ff80b10a8205d2053c6cb05f21b8c14a86290a820bb432e8bdf0b2d00060c88525004a14ac36581d105da1804001825d0a06130c5b6858106e6000445e8689063a1adc68386290d3a26ba047c0071bee1492027c5810151011603a80070a4a14ac21a8525004a064429584d515f20014307834f09a60c44027868f1aea08040a483011a0e1a7456283a7008a1f9c0ac8735067a035c07580e903aa32a4053404f835a02ea022c3110d3a2b141df83a716c61f9a003c007008a0c1c04e88f30c1a054c44f847513e1011600380450a3627c422b860d128a2bdc336804f011307841f883f7034e0b640918089001d013e24281e706521ae2022c025000e023c03a8059016a111430686830942324c50b821301d2152c465887f0a0a160412582ed0c02013c38c878d0f72165c32a84a70c52114c51d80450402098205ac05909aa251436582630cda324c114408f800e023c05a8263128902d6003808f016902de2c0850508d60ad40e0876f0ee606e44cf8791158a2a5c2a883c50bc102d634188c7128a0dcc00d887a811f111430686830942285c109805791960dcc43f403180ae0cec4de40178a36078434183f3002e023c05b8cc0800f00c400380b50d96279c4ea84d3086a1b2c4e98af916da070a05ac2b7000f00c404e849f000e0c1c04ac0030129001e018849f004a07844ea80070602274c683891b118e1a741df850704d615f41f98b53154d001e0f089e7093e185c0e880d101e604b419d800702f6024405a8b53026503ce04c81af024604ca068c1e10c46055405a83f68063009404e88f3128a247c2ff8dc30a3607844ea869513a6232c1958433049606da012c1c70362034421b81c70a46009412e809d01e600c447940f3824a172c0688437038e009412e80f3023625c2079c6170cda148c07989e7056d04960688437038e148c012825d00620492068c1c70a460094068812503f6247c4a2841d088a183401e84310ce2128434a848d08961144136851a83f7148c36589e719c60f9430681c31179049604e88f3019e0c1a068c09d004a071c1b9824d0b9609746e0820d0a46049447988e5116e1a0c67185e7093e097c14b88cd064e1a842b685690ab21acc320844300ca0e0c0fd80d117ad0a5e2c085bb0d3a0c4c56281e30fce1f7c26087350f360bf42e880e90812061406b8c7a824b172c012825d1b8208340e38523052e243c465868313aa146c12f858108ee341c092869d062603a456281e30fce1f7c3f184c909961cd43cd8789030a145c2de80c101ce18bc2f64297841a148c04e86cb04c6338c338866d061a26240748ccf0f321e8c4cf8735052e341c34e8185158a035c1be429784be0a52126c8210ffe20143fc86cb11ed071e012809d1b16071c14b852b04990a5e04e8d8b004a245c0e38b6d0a4a09364ea83b6804b0274012893b1b1623ac43b801b122e2db429281e113a624dc58087a70f360a5c09fc30307ed009604e8523004a23cc43580cf0036179c4728b6d01e7148c24f8ceb04cd00960d8802510fe093405d8a5f0606247c09f83f6804b148c365826319c619c4336826515ae1ae435b855905c6006c4e98c1b0602009468380f305ba117c46742e38d96338c43687ef10ce1d6417184e9083221ec127ccfb01360d543cc824f06a212cc255899f0bb50b8e291887100632db401842dd8a46098c33686710d96338c00d89d3004a099c06b80410869093643f80bb10fe1a0452f824d065506c6024807480c7297c48f40318a3625c43388ce30d2a078430b8a99006203cc0318155025a023c0d883f280c7018c04780b70b4e005c2a9858c8063078401884f100c6154c04780b70b1a005a15bc09d1b8d0a5e0e389d319f624da136c0b7097d03fe07f80e884ab000c1ae417f875a0ecc01980e882a3183c17b41278e0a16ca092c1d501fe148c0a88125024e1004230817f00e6010a110c2ed040e33220edc1db01d1079e2b1848e83af000c56b40e981d2217a0d9c39b044104ae04f8c7a810f0c0c0434109851216b41e882ff07dd03a6074884710c2042404e8851036604ac42c81d70d1e079c42e861715ee20942c084c306f6213461a8d39061e082434e81e283cf04240eb868f036618343bb41d78366027442880e9108e0424430866d0d0621343bb81d710ba183450b837b104904ae0d9809d10a2042443080e9108e1ddc28f826313ce2754336860d109a21741258cbd13121ea409587e105ca0e7c54b41b3813a21440848861036621640fb866d04c906ce430809d10a203a44238601021206cc29281e104c6279c4ea866d109a092c0eb885d0c1a21546f881b7852e079c0db41d7849632f44c487a712da1e6c02c851700e906ce074884703ae1a0c0d941d7904a218408480e9108e1a3c34883790c2e06cc149838100e9042643086cb05b903b6292825481d30b74076885d01d2213c13681090c62146c22b885516021e9c3cd8501155e01d40eb885882130c0c084426d8eee03b4074884f10c21b2c180812881db183c15b82dd001209b443040098c1e146c22b8cdf17ea274c337851916122dbc00480ec856f0adc16ec09d10a10ade11680750c1e21844f382f70d062134136852506ea2092136c7770467285c094417b85f205c40bd41d3993e)) (q (ReplayFast.packedGroup 6 0x44203dc17700f503a60c580e882a3063c074414d8abe03a20a0c1cb01d101ce03980e882730624074407780ee03a209bc18301d103ee07d80e8820f041c0744133830e03a2096c1d901d104960ea80e8823f15b407440f581ea03a207ec0fd01d101e603c80e8823b15ac074411b8ade03a208cc16b01d104360b380e8821705a40744033875600ca06ac69f01a9040e155829e806f00dc0be41018a0a0ad2063c119018d03e62eb881281ef0ecc11040f38a0e04e2076c3e909d9037e341815080cb0cb403240dd87ea323a06cc6a70b85029e2aa80a681a308bc21040bf84de04dc47840bb81f223ea05ac569091d02c618f8bbf04d20da2053c39b1765026e16f8274811300044a1408581be039407b80e8810736d407440538f9a014c46c406f832603a2031c3190ed50146162887c809b0e3c501836500dd009e2ad80e8804308c45408021004e106c1818ab90579012607084c4807314a405f40338716344c141815a804b042c074401790fa0036003887f0d96003468a887b06460d0410080331a0e1a7402c801705dd00360198d070d3a0004413802510ee21fc365800d0092144c0268179185a00e45cd854117ea03a443381bd06cd013643f800d04021b2c0198d070d3a016400b82ef10f50126365802510ee0164026823d009200b4070834301d219e41ad404d82f230b46ae81d702050126100802510ee016443d823d074600b4438834306f2321201cc003059d003643f8341170a0d241878673064a219c57787b30032041c07480331a0e01642fb83bf0d961a7400b87ef10da00e400687410e7a1eac3ef83ba807317dc02c82f3180d00ce02c894f13e600b401987b3047a05ec43f403393e6253c1908001004a2ef40f8804d10fe2874353814c804b009404e8050804b009419089ab129e25441a0810d0f6607c443f8a1d0d4e1d9a012c04900b2341c01282e505e221ac4d5803900c60fbc1fb8033021604343d98323068207bc43f81a50106079428c8529053d020e04880830d060f72041cbed16a500ce02c8d07004a0bc443582e500c60fdc1f781a5009213541a18a6d0ce607dc43f80330481018e02c802505e20146435804d8d9621fa01cc9ab1a2a05e44ce87b2804b21fc04e886b0092209c26a805900661b2c0748025007219b413181f7050e140c28f8581037a219c43886f91b2500e643d809d10d61b2c02c869d002e1c042e14025813a21ac365800304162be42e140178c5218c443f887b00061adc3658007813a21aa000c007013a04bc01c8525093e0134000807500b20454076836d13aa07841fb81a706fe0b645a9801700a20c2a000c04d1a0e001c01c849f0a4a000401280630106157c07480eb010a078408483f70ace108c1bf8303042d020e0128001000e00e40268d0700c6127c04e80830fd9021604e86910d060f8445b88e506e6297c4354083893e14940f081a70b61018e2dd8cfb0f32130c150404d800e00e424f8001013a04bc1c3818d009a018c3cc87a30f4225a439a86eb15fe2874000808300ea084424f8525004a02742a0855f01d203ac1d9833d0cd20c4434884d909ba1a0c21d88b7117a0c0404440838d4e127c292809d025e045407686b902ba02242b3801680c717e42dd8ccf040208445f7842b00e9013624f86a11ba6155414a8480807300042fc85bb000e00942e584d5013a011434c869d0d36341c031807508ea063401c86a10a82026c1068215040a029c3d389690f52257c3cd87b90fc201342e686530caa104c25984990e520bec04180850bda0b342c9876c814f000404e802509aa172c00380450d3a341c03180750d321a6c23a818d00721a842a086610bf20fec2dd803b0136081410a85810a0a32dc20985ed0eda1dbc3bd811f0281026e2fc85bb199e0fe43cc87a10f3a25a44cf87950f7a00ec1fd8d090ca62cc425984ab0b0a176c0cc85050b3100e62fc8cfb01360e4c1aa879900720b9c17984ab0ef625a44cf8aff07f60ec459885db033a14145484063825e016408a85c7062d011626a809d025e011403a8059022a18c43658a0305de080408e8909069219e4191810106de0f4a022c5bb08ea2b143ef87e112be1e6c67d84c30a0a1dac1898d07101e06342a08ccf066e1362003c045004a0004031800700ea0844318809b04be0e4c31c824510fe0b9448f86131665018e02280631bee029c3098dc2814f027447980bb0d29028e1df83d880c700940008063014614ac52a887f000e367403a40a39b860112031c0250002001c03a80630d0a028c683887f013a23cc23b8d9c814700940008045000e01d4047c69d06260e82031c87f000e01d42e586170a560dcc6364045804a00040038075013a0114479851b00c621fc0f083730512232a031c09d11e6011428d81e1027d011604e88f30a4a146c34a85f7000200940038075042218c43488683119625b4051806310fd001e04e812f00b2045431880070a4a146c4ea88cb12da21fc52f8875123d001e02c85cb09aa370c06e825f10fd0006003852b0a4a370c00385250a5610d4003819100021b2c29280250a56140c00189c905560a3435b8af90a8206043dc87c30ef61e541fe8ddf04922cd2000c04504ba009403a8007032214942958503011e1b2c000891b0c1612b42c080a71a0e02c4084859481630c4c34e858109aa) (q (ReplayFast.packedGroup 6 0x142403187c70e7e041e20a841304e5015e01685bb06321a7413f402592720a94011802d026a08441d9831101d607ca011c09d017e0094083851b01420de4093887f00ae04d401189d5039a0dec16b405786f2027405f80a1013a02fc28d89d500ad049e1bc851b03b6053408e85a70d7212dc3518410820f027405f802503b6251c1cd814d023a1ae450e82af096e028e24a8126804b027405f802d02e6050c0128a6d055a05dc08386e1002e092c0514177813a02fc0a18173004a29b4156814f04ba008c5d74143813a02fc0bb8001026a00b41aa85bb0bf20e4c67d84b309560b9417387990ef625a44cf803b07f6176c2c08ac5059a198434e81431a0e14340f480fc82ef00b40b9825f013a02fc033816b90fa210c092816a82e705cc0bb8107002e054e12f802c820f184c5088153013a02fc3658af1020d05de016817304be053a0a9c0c51b3e054c1a1414f802e28440a74173805a097c06fc0df005a04d4108809d017e18c41aa85bb199e0e4c25984ab0f320b94173877b12d2267c01d83fb0bb6160456282cd0cc21a741e381431a0e0a9428281eb01f9053e36989cb09c503f61fb83ef025a00fa074c12f01ba22f206fc5f9005901ce03981728043016400b822508b227cc0108c3e808f0c0c06f4029804e011a011c12501fa0d0c4a78349064608f40118029029e01bc0748537156d05d643b8005118505be0b087a90545041e56b86b70822284408383431b3e0942083c0f5020e0b4a018c00503ba00c20b5c0ff080d059e53d8d5881f703ec1f34165832e160c5484131880a04c20a8c6b706a61ae2093c14d00de049c0a8415d870204d20a0c5090a1e245a09bc059009a210a099c5550eb104c620c87588247027405fc0bf11e1028628d8456805b2514016830680870f7c1da8043014206ec2144089880a04c2016c123011221040168066824702244208123005a22bc1ba8399118d01b62a7806d081611fc2548773090502be2618ca50772151c2a784628093143c21980c709861cb4399872f05421bac0b085c10092281c23f82f4812f02bc1588227012d048e43d802d115e02241c08840823b053435e41118d4e28741998dd281370a2424d809a805b00b44a1410d823a01e4037400f8672043400740d3851205040968401072902c6096800e81370fbc1f882ff046900b64a2816711de016436580d30162022401682e505da0fbc1fb887b034a056c50880b3013605744d580e30cda098c6098c1481372e1404d402d805a284408889ab02ba26743da411182ce23bc365802d0112210405880d300d2038c3368af1182617dc5a3891a81c71b2c02c86b90d6e2b5c2498158805b022405880d302ce23bc36580590222124c091802d0cf2038a091c16711de022443d88410d96048c35c813314da0592099c16711de1b2c044884109d627540b2412382ce23bc0588089022218a443d80d30d2e303a088c6cb00b21adc35e86790cda0d0c01684eb04c5038e35c8ad702b102c60b388ef01620c7c1928323118e2b1c3da83491b3e008c014887b06f62104092814f162603a2058c16711de1b2c02c8343068203f407a8ac702ba07bc0588027023604dc0998bc307e20fdc6de812305b216bc1ee40b182ce23bc1a0834301ea057443d86cb004a03f442086b9143a19b45588141025a003c1bd88c707a202c2069c16711de1b2c02c800102d2038c08881db029a1ae450e867915e2034c138834081c7059c47786cb00b205a40348001108214240708121076a05ac01684570732246c46380e30efa26344af87e1150e15044fb416b82ce23bc09083b50d9619cc33c832115de098c35c86b711b617dc2d2862907ee0b94604412180b21b2c0b48001066a0fc401686730cf2048413141698a521464081416787be0c1a0aec22b04361ed203dc2c3057e00a403d4153864a2e7204ac5190129052e000894680ef01dc07d806e828b047c35c403581fe0f6c01a41158cf219dc1a3411183b60fda079cd07074e04d204cc47101320a6c0b7402d86820d0c236802d0221037e09283f6819f046c35e404b8dc6012a05fc04b11e502562a98a0a80b71144225805b097d0196148806502320e72025c04b012a227a04fc035013d012e0258223017e08fc06740bf817e127c5b688e50096088c28f88ef00b2097c4358c790ce60d1205fc0bf11ca012c111851f01e502fe025822316da146407940958096088c0008831066202fc3418067093e07da025c115012a21ac0258381113d025608a809511de037c472804b113e039462b40df800204a204ac0df11e6127c04a413180f20b1a06fc8f3000220c4025889f01be037415b4115800220c2025c153092229b45c2804b063e1a0c0e2404b89220c7c341804b0126193a025c5f100960de4079c11513aa02fa061c631155e1e843ae840d0bfe14542198c5701e604c421f404b91ca045402c80c3116e012c47786310539012e02584d50c1e08b415440c38096239402c82c9012623ba025c16710d605744728169086604540258059089217fc28a88e10ffe31f40a2814b08121034205840f0e321ee447786550c5218b44798003093e1ad41e480c3029a067c0638201048e17b20b4c15309aa30520b3c86b02ba23942ff89d511e632ec24f415d85160452079c63101e5056e0bb81e482b305dc2b9411182ee) (ReplayFast.packedGroup 6 0x8c09b81350072001c26a801b150a210c4a3809d017e010c23e86191a0d010e0118137026a001c26a82c5003500e642184d5013a02fc0118137026a001c00d8947058a11f4683869d062600e401685bb182100e626a80070156001c01c85490a86251c421802309aa027405f8137026a006c162847d1a0e1f7c5b482850f761e3c38d802d0c0e0494542881d1216010c1f682e50802301403884e5048a029413040398046135409b8135000e006c16284d5000e02ac4a388430046027405f847d1a0e001c3ef8b69050a1e3c40e804e800f008c003809d017e018c49c851b127601ac242803880c7027405f8023005a018c02c806500e601d40e680e506ea315c07440658002018e04e80bf00460194031894707220e641c44065813a02fc01181e1009a04d44a3839b0512019402840738a36026a031c13500b2251c1cd8485051e2ec2003c0070245011e02c8a6d06ca0f52003c02300c6032401180630042011c1b98006808f232c29488c91196146c008cacd11aa0042003c047000e011c011887f073614a446a81310d79018e0318946808f011c0008081008e000401181e1128e01961cd813e808f027401180bf008e012c09a8ad300c70e6c132866d03ee14a45d8406187360362025c0590335011e06680218d06044a00dc01b013a02fc011802110fa005c43f8877104e04d43658057090a05443528131019e1d62010c0230042016409a809d0036011c49d88450096015e0de81008097211405f802300b204d402588cb0d06015c68385351a8a296c21681a30161015e047802c8097008c02c8040808f027405f80230d96116c09f8485076a06d40d28047107a01ac2a0802902b6012c502878d0f26267c3d586c119a21a5c4c4404b8d96027448b8be5009500a608d8028808f027405f80230d96116c09f81a500b200b4023815b0122015c1ee804b031a12b403040578d06019c1d7404b80461b2c09f80b30122116c0d283031ab20f7430982f90096025c13d404780461b2c09f845b076a00b42fc85bb00b20c0c07e812d1a0e07b45cb87df0f3602b409c80790d72019c5c14021928e008c04e80bf0036210c152804706ea04d4010846708e21a8c20c81590d75011e42182a5029e01061ba813480372db400d800110f9006e02089391276006c48b40418046027405f802d0082247448f8025008a0a542b04041813a02fc00280230606013409a802d00ba0104295890b103a0a942618581016e0c440f181250d3a0fb46838167007e111c0394041813a02fc0028023009a04d402080470036208448780b71195011e04e80410046013409a890b103a02dc1524041817e00140118303024a011c216802500ba055c0aa8167035e184c4a380fb0432107c04480ed03f20abc03283dc804b03bc48e402382a6010400b809d017e009401180570a36018c28c81f70ce619c433680f904ce04f2031c02d004a010402b8001039a00ec0618025008200ec0168017013a02fc02b851b0b7600040e68023123e201447a80a30282130c09080e107320ed408888bd1a0e1a7418c80630f8e1cfc0b0810680af008c020801700ae2db450889ab05aa1e5a02bc041002e009404e80bf004600ec06f80ef00ae22f400280f081bf12b4016863100c1015e0208017004a027405f8023123e03bc48b80571a0e04440d04041826a009404e80bf0082037c28d8169005a0844011863101c6247a06fc135005a162c0128001004602ee03388368083008c09a802d0176037c020893b022a247a020c09d017e008c01680a3008208ec01640e383ea333a06fc1350046037c071891e81bf02ec09a8023013a02fc01680df0b1601064388917117a03ac18d80411a0d02ee09a80bb020504561c2879912d22c040164103804a03561ba80010399028e012809d017e146c0ed814d023a1b8c35c86a30146104205dc0d5026900960128023013a02fc4a3812702520e6c294814306c21ae435e8103082219e433b866d022a147405d884306f623241608b848287027405f8025128e04a4294839b024e097460681cd0a3a040a094c0230fa5049e0128947004600b443e82a5019a066c09a812704220dc4294809d017e0e6c18884d502fe078428e83010b4e16c4683857d02520cf406b835682531cb44cf85a881472bac05141278046247409a80e38b1600b2050c39b024e04441b64025805a008c48e82c91271008e0a980250046027405f80e301420c5443f40e3804a00040718129002d038e01280010252019c413402382a6008a01dc1eb00d1008e0128023013a02fc016803b0a3602841bc801710ee04d44ea8211076633ec07588670f460c44535403b804a008c04e80bf0076050c09a8001002e184c071893b18d221120a1c02d19f61e84375846b10ee05d4094403b804a008c04e80bf01aa04d400b861301c6243c01d893a81c72bc4071403b805a035409a85f90b7618c402b8d0713e608041fc8ccf05ce0bcc3cc879d12d2267c3de803b0ca612ac2ed83c70b0216e202bc3bf00ad035601685f90b7633ec3cc896900760fec06a4127873607841ac836c804b054c012819b004a251c04e80bf062a242c40e82a5026a0356127802c804b21f44a38023013a02fc49c80250662131c634839b066a0ed40888d0700460eac15283190d3a038440e890b005a18c42dd80d50986)))) (q (q (ReplayFast.packedGroup 6 0x1ec2c080cd0c02242c40e80030796090c041870307da042c0258c950d76045c2a08c2906c62a4430d82990ede1e343c0898d0f9a1db42a887890fc2006406081d28027004449c800f069604d4485802b025e00b4040847d0a82341c189869d015616042618ac50fbe1f944af87270f061e5426c85c11522059401b4011801e0334300813512162074015802d00261484023805f1a0e1604189869d158a1f9c3f287e30e861c943d5801105da03dc32a865b0c5a12cc01983c3078213942a2815f09921bd2008c0130a420ba4025803d0112014c033400f826a014403581351192018c49c831112162074015812f07be004402e80ab0b02130c05b812514fa356417284e1032a003c0798d071b0e1a741df87e70fbe1f943f18bd10e4e1cdc3a187950f5617a42f58d6301b6154432a828302c6150c054400f80560174008802d024a29f46ac83090006006c007816d00960cb403787cc80d704d4015808700a1018e015807306e621f202fc0050006090c18e8703164633c416d8071155500c63d58030808f03fc08f84f6805700ac020c0b1005900ae13e8843005624e40168003008229b45c280a300c606f42a580cb0486341c34e805e808323240358011007e01040238c3e80d70dec43e402b80562324536804f07a900c612482ed0cb500b60168947001600c2033c07f025500b64a380010059017e56289cf04b100b6016884500be31a449d405f928e128402dc05f0a3e004c005805b19b22d2c591402d928e00040164055832e00da016c947001600b4018c51b077900b64a38031006a00b41568bb9001900d603581fc8063019c422402d8022005404f803f0cfa00d200dc171003600c4016836e803704640b884710022006c04c836f09c2015413c825b08aa0a9a00dc1190d5611c4008801b03fe0cb40078309037e11541ce40b3864a03d41a140a3970a29b407a806280f7028c03d4083864e0f2c04140b18736000c053804b0d6d02b62be853e8047000c01180b8814b0e6c001814d0d71023e1cd808e805300a41a440a380ee30a204fc03f0082013c19280470719027601489048013000c13240078012001a04dc34d000d025e0bd8006812705240034087810e001a01ec03d000d02460c08006811f0744003408b84ae001a044c487000d020612a800680fb274c003407b8556001a03cc293000d01de6ae80068007000c0034073820a001a037c0d1000d017e02f800680d7024c00340658596001a031c08b000d014e21c8006809f3454003404b9a32001a023c3a5000d01164e4800680873384003404193be001a01fca47000d00e631b8006806b178c0034031843a001a016c22f000d00a611b8006804718f4003401f8bca001a00dc5c5000d005611680068027107400340118c22001a005c60d000f048c01c80070046004400589390036016403a868304ba24ec0f58aef02120e5c30b400b8022004c341800b002a013a009c011002609740118047026a251c1c880230246001c40e802d002617f40238135041a00a423e8d070d3a0ea41898581158a078c3f387df0fc61cd43cd8789067a145c2de80c101ce18bc2cd40158022004c011804702b9004e0668683003e002e091800700461b2c01f826311aa121400a800b0026077a00fc007008621fa008c0390022008c49c805900ea230c00383730035004600f88cb1192048c01186cb0352004200fc035026a007c0918001004600c436588d5090a00fc1ba8be2807f048c01184051a7900c61ba804e803f00d409a8373000e1f4c02088430246008c4a38039006a04d443e8303062200b42dd802913c601740188d070d3a0ea41df8d8707b21f9c3ef82450e861e6c3938277083e036c260820100fe0a04667801f084e18a403d40318072278c01181230d4e02d4018803f08ba01fc02983db085d0106020803580460164464813700570dec0cd40298246008c003802b006a0114014804700cd011601a802b004600a408f804506f6004646486cb0021011600380350056008c014804b00cd00d60118035007224ec023802b00ce001a021ccd91b8500d6015812f0046011401a804b15a604d201ac0231196251c02c81c88057010c01a802b075e1a0c4214035908a00d4021c043009d011601c893a805700ac01440358046001c06980010b1d00ae08f8023024a03fc0378077006a00ac54f84f50cee027a01ac0ff023e148403e8035028d010e0218029008a210c1b583d702890116014811f004604dc09a812501fe00040378077021a0abc35d846905660aec15c8a9f017a0dcc0b540298072008c49c81eb00d612140144043919200044164039800e008c01c805900ea01142a580eb039e00e404e80bf0046018c34180430d9604241d74063804600e402c8075008a001c26a801b005a08340318d07084a11ba031c4d5013a02fc01c80430d96008c02c8075000e006c14a83731059011600384d50036008c01c805900ea0e04011809d017e00e402280d30d96010a027c14b1089011600384d50036008c01c805900ea0e0401184d50072001c02c807500360dcc011809d017e00e4021804f0d3a001c01680451059013e36584851a0e203c14a82e0808700e40008844807300e402180e104a6001a021c039000e135400d825d0046010c6068b8514da087c3694043800e135400d83e30073) (ReplayFast.packedGroup 4 0x1c1008065012e082402481848047146c01186e300ee04ca015c019002201d40098027014a0e0428d80230006146429481b300c201f401c820910ce11cc34e83bf012a13341f5810f0a1e02b41354027802201d41c080110a3601d443f804315a5006e00981cd0022004c015801b004e023c28d893b003a21fc5fa82d08057024c003401b8022004c28d81db027e034c00d40278022004c28d851900fa008400dc08f0275006600880130a36001441b801900862c0a00cc01100ea001441b83751179004e5b6800501750046005800f8162251a006c0e7041e0612005c7d3000b00b4001800500161b2c00786b70d72279c57780770a82140c28f83790ce614bc01d8343001a035c30080910f721eec4cf895f161a2b12007c005005a002c007837913cd003e0028075001e00b4365800b142e2fd4008801300320dcc02b882c8033001401686cb00162fd400186b900ee2b5c013837317d1004e06e882680230014016800b0465003e002800b005a285c250805b072d0016020802b0116003c0668601026a242c40e802b005a004449c801301560014235876f00621dd2002c4c30b0203341768135040e00141a5890b025e000c09280191a0e03cc189869d158a26bc3f387df0fca18a439a87270f061e5435d833d0b822a442a080548033)) (q (ReplayFast.packedGroup 3 0x232c02c86cb0bfe000c02286b900ee2b5c433890117d20bb401d8b47014d001e003800f06f60732007cb6d000a06aa003c00d002e00540088007001d004600680170022026c68380151b0e1f8c3d58cd10c52004c0018a11007e0d2435b867d064a1b2c00f802f0f99004e0028dc28023003400283df004a011448e400d801a0004008400d8026073400d80190bfe0044009851b00ea0f7c01380a5010a0ecc1c0802b0042010c4ea88770fde21b40118503041210cc26183130d3a0124063816f067a003410180af0dba161c245863300d900ae00d8019002201d41ef8013004e0214052802b01aa29c46bd87f91172) (q (ReplayFast.packedGroup 2 0x2c0018007128e00745fa400b800a0232004c005000600840048946800b003400180050016003c5fa80791b85003e00580050d96370a003c00d009e02cc3e880c50051000e001814b0006001c12e800d009a001404e80a11406013c4674007825e00341988001098d000e0068005000e232415688bd105a) (ReplayFast.packedGroup 1 0x246003400180010115000e00281cd00060034004800b00d2001c01a80b0800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h51 h56 h58 h60 h62 h63 h64 h92 h94 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3910,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,(R u101 (R u65 Z1692 65) 101),(R u56 (R u51 Z2654 51) 56)⟩,⟨⟨(R u7 Z306 7),Z3999,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1023,(R u37 Z1912 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z480,Z4086,Z480,Z480⟩,Z1213,(R (R u43 Z2195 43) u59 59),Z3422⟩,⟨Z683,(R u28 Z1408 28),(R u63 (R u43 Z2388 43) 63),Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3935 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,Z1754,(R u101 Z2732 101)⟩,⟨⟨Z334,Z4020,Z334,Z334⟩,Z1077,(R u101 (R u71 Z1997 71) 101),(R u57 Z3124 57)⟩,⟨⟨Z514,Z4114,Z514,Z514⟩,(R u121 Z1268 121),Z2264,Z3527⟩,⟨(R u71 Z733 71),Z1501,Z2465,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3954,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z915,Z1843,Z2798⟩,⟨⟨Z387,Z4040,Z387,Z387⟩,Z1125,Z2064,(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z576,(R Z4151 u62 62),Z576,Z576⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2329,Z3594⟩,⟨Z773,(R u63 Z1568 63),(R u57 (R u51 Z2503 51) 57),Z3830⟩⟩,⟨⟨⟨Z189,(R Z3978 u62 62),Z189,Z189⟩,Z993,(R u101 Z1889 101),(R u57 Z2924 57)⟩,⟨⟨Z453,Z4065,Z453,Z453⟩,(R u71 Z1175 71),Z2144,Z3324⟩,⟨Z618,Z1386,Z2368,Z3661⟩,⟨Z803,(R u28 Z1611 28),(R Z2589 u122 122),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3917,(R u65 Z22 65),(R u65 Z22 65)⟩,Z876,Z1712,Z2663⟩,⟨⟨(R u7 Z316 7),Z4004,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1041,(R u101 Z1934 101),Z3086⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,Z1225,(R u43 Z2227 43),Z3439⟩,⟨Z693,Z1456,(R u63 (R u43 Z2401 43) 63),Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3941,(R u65 Z67 65),(R u65 Z67 65)⟩,Z903,Z1760,Z2753⟩,⟨⟨(R u7 Z343 7),Z4024,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1100,(R u56 Z2023 56),(R u121 Z3149 121)⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,(R u121 Z1276 121),Z2268,Z3546⟩,⟨(R u71 Z742 71),Z1506,Z2477,Z3787⟩⟩,⟨⟨⟨Z160,Z3961,Z160,Z160⟩,(R u51 Z924 51),Z1863,(R Z2803 u120 120)⟩,⟨⟨(R u65 Z415 65),(R Z4047 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1132 7),(R u57 (R u43 Z2076 43) 57),Z3302⟩,⟨Z583,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2340,Z3614⟩,⟨Z785,Z1574,(R Z2537 u115 115),Z3835⟩⟩,⟨⟨⟨Z261,Z3983,Z261,Z261⟩,Z1002,(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨⟨Z458,Z4069,Z458,Z458⟩,(R u56 Z1191 56),Z2154,Z3333⟩,⟨Z631,(R Z1390 u92 92),Z2372,Z3670⟩,⟨Z809,Z1641,(R u51 Z2597 51),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,Z1728,Z2689⟩,⟨⟨(R u71 Z321 71),Z4008,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R u101 Z1939 101),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z488,(R Z4100 u62 62),Z488,Z488⟩,(R u57 Z1239 57),Z2234,Z3496⟩,⟨(R Z703 u94 94),Z1487,Z2437,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,Z1765,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z363 71),(R Z4031 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1109,(R u56 Z2030 56),Z3192⟩,⟨⟨Z548,(R Z4128 u62 62),Z548,Z548⟩,Z1288,(R Z2272 u107 107),Z3568⟩,⟨(R u71 Z749 71),Z1514,Z2484,Z3803⟩⟩,⟨⟨⟨Z181,Z3965,Z181,Z181⟩,Z938,Z1868,(R u56 Z2878 56)⟩,⟨⟨(R u65 Z424 65),Z4053,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),(R u121 Z2109 121),(R (R Z3311 u120 120) u127 127)⟩,⟨(R Z595 u92 92),(R u28 Z1346 28),(R Z2353 u62 62),Z3632⟩,⟨Z794,Z1584,(R Z2565 u58 58),Z3854⟩⟩,⟨⟨⟨Z284,Z3987,Z284,Z284⟩,Z1009,(R u101 Z1901 101),(R u121 Z2937 121)⟩,⟨⟨Z469,(R Z4076 u60 60),Z469,Z469⟩,(R u56 Z1197 56),(R Z2166 u122 122),Z3352⟩,⟨Z644,(R u28 Z1395 28),Z2376,Z3708⟩,⟨(R u65 Z843 65),(R (R Z1655 u92 92) u94 94),(R (R u51 Z2618 51) u59 59),Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z891,Z1749,(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u71 Z330 71),(R Z4015 u62 62),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1067,(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u43 Z497 43),Z4107,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u57 Z1248 57),Z2260,Z3508⟩,⟨(R u7 Z713 7),(R Z1496 u94 94),(R Z2458 u64 64),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3949,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z911,Z1819,Z2786⟩,⟨⟨(R u71 Z368 71),Z4036,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1118,Z2055,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u28 Z558 28),(R Z4137 u60 60),(R u28 Z558 28),(R u28 Z558 28)⟩,(R u28 Z1300 28),(R u101 Z2316 101),Z3585⟩,⟨Z762,(R u63 Z1560 63),Z2488,Z3826⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,(R Z966 u115 115),(R u37 Z1876 37),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z441,Z4058,Z441,Z441⟩,(R u71 Z1163 71),(R Z2140 u58 58),Z3318⟩,⟨Z599,Z1378,Z2361,Z3654⟩,⟨Z798,(R Z1603 u127 127),Z2574,Z3875⟩⟩,⟨⟨⟨Z293,Z3992,Z293,Z293⟩,Z1019,(R u37 Z1907 37),(R u121 Z2941 121)⟩,⟨⟨Z476,Z4081,Z476,Z476⟩,(R u56 Z1202 56),(R u43 Z2172 43),Z3385⟩,⟨Z659,(R u28 Z1400 28),Z2380,Z3715⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1666 1) 37),(R u56 (R u51 Z2648 51) 56),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3914,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z869,(R u101 (R u65 Z1698 65) 101),(R u51 Z2657 51)⟩,⟨⟨(R u7 Z312 7),Z4000,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1025,Z1931,(R u121 Z3029 121)⟩,⟨⟨Z481,Z4089,Z481,Z481⟩,Z1219,Z2223,Z3424⟩,⟨Z685,(R u28 Z1411 28),(R u43 Z2389 43),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3936 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,Z899,Z1755,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z338 7),Z4021,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1083,(R u101 (R u71 Z1999 71) 101),(R u121 Z3136 121)⟩,⟨⟨Z520,Z4115,Z520,Z520⟩,(R u121 Z1270 121),Z2265,Z3528⟩,⟨(R u71 Z736 71),Z1502,Z2473,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3957 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z916,Z1844,Z2799⟩,⟨⟨(R u1 Z389 1),Z4041,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1126 u94 94),(R u57 (R u43 Z2067 43) 57),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z577,(R Z4155 u60 60),Z577,Z577⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2330,Z3596⟩,⟨Z774,(R u63 Z1569 63),(R u121 Z2519 121),Z3831⟩⟩,⟨⟨⟨Z190,Z3980,Z190,Z190⟩,Z997,(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,Z1177,Z2148,Z3328⟩,⟨(R Z621 u5 5),Z1387,Z2369,Z3663⟩,⟨Z804,(R u28 Z1612 28),(R Z2591 u122 122),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,Z877,Z1723,(R u56 Z2666 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4005,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1046 u5 5),(R u101 Z1936 101),Z3095⟩,⟨⟨Z485,(R Z4097 u60 60),Z485,Z485⟩,(R Z1231 u120 120),(R u43 Z2228 43),Z3449⟩,⟨(R Z699 u94 94),Z1469,(R (R Z2433 u107 107) u127 127),Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3942,(R u65 Z68 65),(R u65 Z68 65)⟩,Z904,Z1761,(R u56 Z2754 56)⟩,⟨⟨(R u7 Z344 7),Z4025,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1102,(R u56 Z2025 56),(R u121 Z3150 121)⟩,⟨⟨(R Z541 u107 107),Z4121,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u121 Z1277 121),Z2269,Z3548⟩,⟨(R u71 Z745 71),Z1508,Z2481,Z3789⟩⟩,⟨⟨⟨Z161,Z3962,Z161,Z161⟩,(R u51 Z926 51),Z1865,(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z4048 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R u57 (R u43 Z2080 43) 57),Z3303⟩,⟨Z585,Z1341,Z2342,Z3615⟩,⟨Z787,Z1580,Z2541,Z3837⟩⟩,⟨⟨⟨Z264,Z3984,Z264,Z264⟩,Z1003,(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,Z1193,Z2156,Z3337⟩,⟨Z635,(R Z1391 u92 92),Z2373,Z3674⟩,⟨Z811,Z1642,(R u51 Z2610 51),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,Z1729,Z2693⟩,⟨⟨(R u71 Z322 71),Z4010,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1058,(R u101 Z1940 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z490,Z4103,Z490,Z490⟩,(R u57 Z1242 57),Z2236,Z3500⟩,⟨(R Z704 u94 94),Z1489,Z2440,Z3761⟩⟩,⟨⟨⟨Z87,Z3946,Z87,Z87⟩,Z908,(R u51 (R u43 Z1773 43) 51),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z365 71),(R Z4032 u62 62),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1112,(R u56 Z2031 56),Z3198⟩,⟨⟨(R u28 Z549 28),(R Z4129 u62 62),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1289 28),(R u37 Z2278 37),Z3569⟩,⟨(R u71 Z751 71),Z1517,Z2485,Z3805⟩⟩,⟨⟨⟨Z182,Z3967,Z182,Z182⟩,Z944,Z1869,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4054,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1151 u55 55),(R Z2112 u107 107),(R (R Z3314 u120 120) u127 127)⟩,⟨(R Z596 u92 92),(R u28 Z1347 28),Z2356,Z3635⟩,⟨Z795,Z1585,(R Z2567 u58 58),Z3861⟩⟩,⟨⟨⟨Z287,Z3988,Z287,Z287⟩,Z1012,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121)⟩,⟨⟨Z470,(R Z4077 u62 62),Z470,Z470⟩,(R u56 Z1198 56),(R Z2167 u122 122),Z3372⟩,⟨(R Z647 u69 69),(R u28 Z1396 28),Z2377,Z3710⟩,⟨(R u65 Z845 65),(R Z1656 u94 94),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,Z892,Z1750,Z2700⟩,⟨⟨(R u71 Z331 71),Z4017,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u43 Z500 43),Z4108,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u57 Z1253 57),Z2261,Z3509⟩,⟨(R u7 Z716 7),(R Z1497 u94 94),(R Z2459 u64 64),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3950,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z912,Z1820,Z2788⟩,⟨⟨(R u71 Z369 71),Z4037,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1121,(R Z2058 u120 120),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z568,(R Z4138 u62 62),Z568,Z568⟩,(R u28 Z1302 28),(R u101 Z2317 101),Z3589⟩,⟨Z770,(R u63 Z1562 63),(R u57 (R u51 Z2490 51) 57),Z3827⟩⟩,⟨⟨⟨Z186,Z3973,Z186,Z186⟩,(R Z969 u115 115),(R u37 Z1879 37),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z444,Z4059,Z444,Z444⟩,(R u71 Z1167 71),(R Z2141 u58 58),Z3319⟩,⟨Z602,Z1379,Z2365,Z3656⟩,⟨Z800,(R Z1604 u127 127),Z2579,Z3880⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3993,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1020 u92 92),(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨⟨Z477,Z4083,Z477,Z477⟩,Z1203,(R (R u43 Z2191 43) u59 59),Z3386⟩,⟨Z678,(R u28 Z1402 28),Z2381,Z3716⟩,⟨(R u65 Z853 65),(R u37 (R u1 Z1672 1) 37),(R u51 Z2650 51),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,Z873,(R u101 (R u65 Z1703 65) 101),(R u56 Z2659 56)⟩,⟨⟨(R u7 Z314 7),Z4001,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1028,(R u101 Z1932 101),Z3083⟩,⟨⟨Z482,Z4090,Z482,Z482⟩,Z1220,(R u43 Z2224 43),Z3427⟩,⟨Z687,(R (R u28 Z1419 28) u60 60),(R u63 Z2392 63),Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,Z901,Z1758,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z339 7),Z4022,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1098,(R u101 (R u71 Z2000 71) 101),(R u121 Z3137 121)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,(R u121 Z1271 121),Z2266,Z3534⟩,⟨(R u71 Z739 71),Z1503,Z2474,Z3784⟩⟩,⟨⟨⟨Z141,(R Z3958 u62 62),Z141,Z141⟩,Z917,Z1859,(R Z2800 u120 120)⟩,⟨⟨(R u1 Z398 1),Z4043,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1127 u94 94),(R u57 Z2070 57),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z579,(R Z4156 u62 62),Z579,Z579⟩,(R (R Z1338 u92 92) u122 122),Z2333,Z3612⟩,⟨Z777,(R u63 Z1571 63),(R u121 Z2523 121),Z3832⟩⟩,⟨⟨⟨Z191,Z3981,Z191,Z191⟩,Z999,(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨⟨Z456,Z4067,Z456,Z456⟩,Z1182,Z2150,Z3330⟩,⟨Z626,(R Z1388 u92 92),Z2370,Z3665⟩,⟨Z806,(R u28 Z1623 28),(R Z2592 u122 122),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,Z1726,Z2687⟩,⟨⟨(R u71 Z319 71),Z4006,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1049 u5 5),(R u101 Z1937 101),(R Z3099 u122 122)⟩,⟨⟨Z486,(R Z4098 u60 60),Z486,Z486⟩,(R Z1232 u120 120),(R u43 Z2230 43),Z3451⟩,⟨(R Z701 u94 94),Z1470,(R (R Z2434 u107 107) u127 127),Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,Z905,Z1762,(R u56 Z2757 56)⟩,⟨⟨(R u71 Z361 71),Z4027,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1103,(R u56 Z2028 56),Z3186⟩,⟨⟨(R Z545 u107 107),(R Z4126 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u121 Z1279 121),(R Z2270 u107 107),Z3563⟩,⟨(R u71 Z746 71),Z1511,Z2482,Z3791⟩⟩,⟨⟨⟨Z162,Z3963,Z162,Z162⟩,(R u51 Z932 51),Z1866,(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨(R u65 Z421 65),Z4050,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1137 7),(R u121 Z2096 121),Z3306⟩,⟨Z587,(R u28 Z1343 28),Z2344,Z3619⟩,⟨Z790,Z1581,(R Z2562 u58 58),Z3839⟩⟩,⟨⟨⟨Z267,Z3985,Z267,Z267⟩,Z1006,(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,(R u56 Z1195 56),Z2158,Z3339⟩,⟨Z637,(R Z1392 u92 92),Z2374,Z3689⟩,⟨(R u1 Z823 1),(R (R Z1653 u92 92) u94 94),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3925,(R u65 Z33 65),(R u65 Z33 65)⟩,Z884,Z1732,(R (R Z2694 u115 115) u120 120)⟩,⟨⟨(R u71 Z327 71),Z4011,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1060,(R u101 Z1941 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z491,Z4104,Z491,Z491⟩,(R u57 Z1244 57),Z2238,Z3501⟩,⟨Z705,(R Z1494 u94 94),Z2450,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3947,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z909,(R (R Z1817 u107 107) u115 115),Z2772⟩,⟨⟨(R u71 Z366 71),Z4034,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1114,Z2033,(R Z3205 u122 122)⟩,⟨⟨(R u28 Z552 28),Z4133,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1291 28),Z2299,Z3570⟩,⟨Z758,Z1553,Z2486,Z3809⟩⟩,⟨⟨⟨Z183,Z3968,Z183,Z183⟩,Z945,Z1870,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z436,Z4055,Z436,Z436⟩,(R u71 Z1158 71),Z2117,(R (R Z3315 u120 120) u127 127)⟩,⟨(R Z597 u92 92),(R u28 Z1349 28),Z2358,Z3652⟩,⟨Z796,Z1590,Z2568,Z3866⟩⟩,⟨⟨⟨Z288,Z3989,Z288,Z288⟩,(R Z1017 u92 92),Z1905,(R u121 Z2939 121)⟩,⟨⟨Z472,Z4079,Z472,Z472⟩,(R u56 Z1200 56),(R Z2168 u122 122),Z3382⟩,⟨(R Z651 u69 69),(R u28 Z1397 28),Z2378,Z3712⟩,⟨(R u65 Z847 65),(R Z1657 u92 92),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3903⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3933 u60 60),Z61,Z61⟩,Z894,Z1752,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z332 71),Z4018,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u43 Z503 43),(R Z4111 u60 60),(R u43 Z503 43),(R u43 Z503 43)⟩,(R u57 Z1254 57),Z2262,Z3515⟩,⟨(R u7 Z722 7),(R Z1498 u94 94),(R Z2460 u64 64),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3951,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z913,Z1839,Z2796⟩,⟨⟨(R u71 Z370 71),Z4038,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1123 u94 94),(R Z2060 u120 120),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z573,Z4147,Z573,Z573⟩,(R Z1313 u58 58),(R u101 Z2320 101),Z3591⟩,⟨Z771,(R u63 Z1563 63),(R u57 Z2493 57),Z3828⟩⟩,⟨⟨⟨Z187,Z3974,Z187,Z187⟩,Z970,(R u37 Z1880 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z450,(R Z4062 u60 60),Z450,Z450⟩,(R u71 Z1169 71),(R Z2142 u58 58),Z3321⟩,⟨Z605,Z1384,Z2366,Z3658⟩,⟨Z801,(R Z1605 u127 127),Z2580,Z3881⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3996 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1021 u92 92),(R u37 Z1909 37),(R u121 Z2943 121)⟩,⟨⟨Z478,Z4084,Z478,Z478⟩,Z1209,(R (R u43 Z2193 43) u59 59),Z3390⟩,⟨Z679,(R u28 Z1405 28),Z2382,Z3718⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1677 1) 37),(R u51 Z2651 51),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,Z875,(R u101 (R u65 Z1704 65) 101),(R u56 Z2660 56)⟩,⟨⟨(R u7 Z315 7),Z4002,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1032,(R u101 Z1933 101),Z3084⟩,⟨⟨Z483,Z4091,Z483,Z483⟩,Z1222,(R u43 Z2225 43),Z3430⟩,⟨Z691,Z1447,(R u63 (R u43 Z2394 43) 63),Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3940,(R u65 Z66 65),(R u65 Z66 65)⟩,Z902,Z1759,Z2748⟩,⟨⟨(R u7 Z341 7),Z4023,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1099,Z2011,(R u121 Z3138 121)⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,(R u121 Z1274 121),Z2267,Z3543⟩,⟨(R u71 Z740 71),Z1505,Z2476,Z3786⟩⟩,⟨⟨⟨Z157,Z3960,Z157,Z157⟩,(R u51 Z921 51),Z1861,(R Z2802 u120 120)⟩,⟨⟨Z410,Z4044,Z410,Z410⟩,(R Z1128 u94 94),(R u57 Z2074 57),(R u63 (R (R Z3237 u55 55) u59 59) 63)⟩,⟨⟨Z581,(R (R Z4165 u60 60) u62 62),Z581,Z581⟩,(R (R Z1339 u94 94) u122 122),Z2336,Z3613⟩,⟨Z779,(R u63 Z1572 63),(R u121 Z2532 121),Z3833⟩⟩,⟨⟨⟨Z247,Z3982,Z247,Z247⟩,Z1000,(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨⟨Z457,Z4068,Z457,Z457⟩,(R u56 Z1186 56),Z2152,Z3331⟩,⟨Z628,(R Z1389 u92 92),Z2371,Z3666⟩,⟨Z808,(R Z1630 u64 64),(R Z2593 u122 122),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,Z881,Z1727,Z2688⟩,⟨⟨(R u71 Z320 71),Z4007,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,(R u101 Z1938 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z487,(R Z4099 u62 62),Z487,Z487⟩,Z1235,(R u43 Z2232 43),Z3469⟩,⟨(R Z702 u94 94),Z1484,Z2435,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,Z906,Z1763,(R u56 Z2765 56)⟩,⟨⟨(R u71 Z362 71),Z4028,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1106,Z2029,Z3187⟩,⟨⟨Z546,(R Z4127 u60 60),Z546,Z546⟩,(R u121 Z1280 121),(R Z2271 u107 107),Z3566⟩,⟨(R u71 Z748 71),Z1512,Z2483,Z3792⟩⟩,⟨⟨⟨Z179,Z3964,Z179,Z179⟩,(R u51 Z935 51),Z1867,(R u56 Z2875 56)⟩,⟨⟨(R u65 Z422 65),Z4052,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1141 7),(R u121 Z2100 121),Z3309⟩,⟨(R Z593 u92 92),(R u28 Z1344 28),Z2347,Z3620⟩,⟨Z791,Z1582,(R Z2563 u58 58),Z3840⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3986,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1008,(R u101 Z1899 101),(R u121 Z2936 121)⟩,⟨⟨Z467,Z4073,Z467,Z467⟩,Z1196,(R Z2164 u122 122),Z3341⟩,⟨Z641,Z1393,Z2375,Z3707⟩,⟨(R u65 Z840 65),(R (R Z1654 u92 92) u94 94),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z887,Z1735,(R (R Z2696 u115 115) u120 120)⟩,⟨⟨(R u71 Z328 71),(R Z4014 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1064,Z1958,Z3105⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,(R u57 Z1245 57),Z2241,Z3503⟩,⟨(R u7 Z710 7),(R Z1495 u94 94),(R Z2456 u64 64),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3948,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z910,Z1818,Z2784⟩,⟨⟨(R u71 Z367 71),Z4035,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1115,Z2048,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u28 Z554 28),Z4134,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1296,(R u101 Z2311 101),Z3579⟩,⟨Z761,(R u63 Z1557 63),Z2487,Z3823⟩⟩,⟨⟨⟨Z184,Z3970,Z184,Z184⟩,Z948,(R u37 Z1873 37),(R u56 (R Z2882 u55 55) 56)⟩,⟨⟨Z440,Z4056,Z440,Z440⟩,(R u71 Z1161 71),(R Z2138 u58 58),Z3317⟩,⟨(R Z598 u92 92),(R Z1367 u59 59),Z2359,Z3653⟩,⟨Z797,Z1591,Z2573,Z3868⟩⟩,⟨⟨⟨Z290,Z3990,Z290,Z290⟩,(R Z1018 u92 92),(R u37 Z1906 37),(R u121 Z2940 121)⟩,⟨⟨Z473,Z4080,Z473,Z473⟩,(R u56 Z1201 56),(R Z2169 u122 122),Z3384⟩,⟨Z652,(R u28 Z1399 28),Z2379,Z3713⟩,⟨(R u65 Z849 65),(R (R Z1658 u92 92) u94 94),Z2647,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3934 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z895,Z1753,(R Z2722 u55 55)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4019,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1076,(R u101 (R u71 Z1988 71) 101),(R u57 Z3123 57)⟩,⟨⟨(R u43 Z509 43),(R Z4112 u62 62),(R u43 Z509 43),(R u43 Z509 43)⟩,(R u121 Z1265 121),Z2263,Z3519⟩,⟨(R u7 Z723 7),Z1499,(R Z2461 u64 64),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3953,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z914,Z1842,Z2797⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,(R Z1124 u94 94),(R Z2061 u120 120),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z574,(R Z4150 u60 60),Z574,Z574⟩,Z1322,Z2325,Z3593⟩,⟨Z772,(R u63 Z1566 63),(R u57 (R u51 Z2499 51) 57),Z3829⟩⟩,⟨⟨⟨Z188,(R Z3977 u60 60),Z188,Z188⟩,(R u28 Z978 28),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57)⟩,⟨⟨Z452,(R Z4063 u62 62),Z452,Z452⟩,(R u71 Z1172 71),(R Z2143 u58 58),Z3322⟩,⟨Z609,Z1385,Z2367,Z3660⟩,⟨Z802,Z1606,(R Z2588 u122 122),Z3882⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3997 u62 62),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1022 u92 92),(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨⟨Z479,Z4085,Z479,Z479⟩,Z1210,(R (R u43 Z2194 43) u59 59),Z3410⟩,⟨Z682,(R u28 Z1406 28),(R u63 Z2385 63),Z3719⟩,⟨Z859,(R u37 (R u1 Z1678 1) 37),(R u56 (R u51 Z2653 51) 56),Z3909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
