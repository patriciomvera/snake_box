import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 123158187999296) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 1556630) (lf 1843297) (lf 141304358904001)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 97926681079912863791333380) (lf 128108608643271) (lf 3506473)) (node (lf 14966841503) (lf 62128917192721) (lf 69826572574827) (lf 3375461)) (node (lf 58827831894059) (lf 1117015867454570708) (lf 17181909224) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 16912449603) (lf 22541666230281) (lf 22541666230281)) (lf 2072749) (lf 141302345474265) (lf 3227907)) (node (node (lf 14429659287) (lf 16913465468) (lf 14429659287) (lf 14429659287)) (lf 1477220814650114056) (lf 7449976939) (lf 3473729)) (node (lf 53328528744465) (lf 14698602707) (lf 140203773485287) (lf 3285391)) (node (lf 11611185293) (lf 9224371956933029675162) (lf 17114816747) (lf 12885426216))) (node (node (node (lf 647185) (lf 14362992726) (lf 647185) (lf 647185)) (lf 12953575583) (lf 15772459235) (lf 3162383)) (node (lf 972865490711134356) (lf 6241787981) (lf 68726792478765) (lf 3195211)) (node (lf 2886000675) (lf 990910679573217476) (lf 132507192107217) (lf 3391869)) (node (lf 16040452267) (lf 8389369941) (lf 17249050861) (lf 11543273516))) (node (node (node (lf 5436088337) (lf 123159530176596) (lf 5436088337) (lf 5436088337)) (lf 12953575585) (lf 130307766132933) (lf 3490073)) (node (lf 2214846487) (lf 663631) (lf 139104127639725) (lf 3408215)) (node (lf 10846892702916925472774) (lf 119311441649815) (lf 1007715) (lf 12482723847)) (node (lf 62126769446929) (lf 69825498701911) (lf 141304358887615) (lf 13893058618)))) (node (node (node (node (lf 4630618117) (lf 16644571200) (lf 4630618117) (lf 4630618117)) (lf 1531963) (lf 1585320401457348688) (lf 141304224751809)) (node (node (lf 5704425477) (lf 126459138850916) (lf 5704425477) (lf 5704425477)) (lf 15302492357) (lf 131407143526599) (lf 3375405)) (node (lf 4362346527) (lf 132506252353741) (lf 69826572574767) (lf 3506533)) (node (lf 128654538801323) (lf 1794139) (lf 8523849851) (lf 13892780056))) (node (node (node (lf 79791760533807327459983364) (lf 14227767368) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35738356244511) (lf 9445746397716005191888) (lf 3350935)) (node (lf 1253401) (lf 745551) (lf 15906726115) (lf 3178821)) (node (lf 123705863954585) (lf 46734814781461) (lf 9372026984762365821102) (lf 3408241)) (node (lf 3288719403) (lf 6510321755) (lf 16846119099) (lf 1695784))) (node (node (node (lf 1302673) (lf 15302516836) (lf 1302673) (lf 1302673)) (lf 17114325167) (lf 59930162274341) (lf 3293455)) (node (lf 3959676955) (lf 7315497029) (lf 68727060930637) (lf 3178833)) (node (lf 24741763391523) (lf 990910679573102740) (lf 132507057660081) (lf 3506557)) (node (lf 1450033) (lf 139103053766869) (lf 2089087) (lf 117659287601196))) (node (node (node (lf 10805715081) (lf 16644735060) (lf 10805715081) (lf 10805715081)) (lf 581699) (lf 1062977070778040516) (lf 3326235)) (node (lf 4228112411) (lf 1712335) (lf 139104396091597) (lf 3539287)) (node (lf 26940786663461) (lf 999917878962077846) (lf 811059) (lf 14227767303)) (node (lf 132503030833297) (lf 52232909938719) (lf 1153061709118554302) (lf 125356808634426)))) (node (node (node (node (lf 73735) (lf 1695811) (lf 73735) (lf 73735)) (lf 11585104749883086422042) (lf 1585320401457250336) (lf 141303956250817)) (node (node (lf 14295441557) (lf 139653278580836) (lf 14295441557) (lf 14295441557)) (lf 98531217785703672605851654) (lf 1071983720075411622) (lf 3359035)) (node (lf 53330676293663) (lf 1008921229322190992) (lf 110621361578709332567638062) (lf 3424615)) (node (lf 59926672416805) (lf 14967087323) (lf 8523833451) (lf 125354526933016))) (node (node (node (lf 1155085) (lf 15435874376) (lf 1155085) (lf 1155085)) (lf 69823216705583) (lf 9445746396616225063072) (lf 3514795)) (node (lf 1261025489527685140) (lf 1794253) (lf 16040943787) (lf 3342663)) (node (lf 123708011454617) (lf 1531270608053633044) (lf 62129722499121) (lf 3506545)) (node (lf 4228243499) (lf 53332555767885) (lf 208915598884956) (lf 15301640232))) (node (node (node (lf 1695903) (lf 16107823216) (lf 1695903) (lf 1695903)) (lf 35738356162593) (lf 13134568224772871192612) (lf 3211543)) (node (lf 1812111373) (lf 100344827939109294114897932) (lf 68726792429613) (lf 3342673)) (node (lf 55528357437477) (lf 65427317907479) (lf 8892402629997261095088) (lf 3408255)) (node (lf 62126769446959) (lf 139103053717709) (lf 69826438225983) (lf 131952938975276))) (node (node (node (lf 14027202705) (lf 125358687682646) (lf 14027202705) (lf 14027202705)) (lf 46734412161093) (lf 1062977070777794724) (lf 3359011)) (node (lf 6375858207) (lf 1712209) (lf 139104127590573) (lf 3318163)) (node (lf 1333091880732508196) (lf 119311441764505) (lf 2056403) (lf 15435874311)) (node (lf 1080961229026328720) (lf 140202833862871) (lf 141304359002361) (lf 138550948364346)))) (node (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 123710025212065) (lf 9482770506746634698944)) (node (node (lf 1252047977422446598) (lf 139653412798566) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 44535120453701) (lf 136905372803301) (lf 3350935)) (node (lf 4362346513) (lf 6107619411) (lf 132507192090799) (lf 3359083)) (node (lf 11068532857727317475340) (lf 14967070931) (lf 17114833147) (lf 138548666662936))) (node (node (node (lf 5167751181) (lf 17046683720) (lf 5167751181) (lf 5167751181)) (lf 11732696719070832476190) (lf 6778806307) (lf 3326217)) (node (lf 119307280507029) (lf 1925339) (lf 68727060930667) (lf 3457353)) (node (lf 1008911880453079192) (lf 119311307530437) (lf 1657386792661942320) (lf 3449251)) (node (lf 11879702695) (lf 6510321741) (lf 141304224768221) (lf 16912449576))) (node (node (node (lf 5435957261) (lf 16913129596) (lf 5435957261) (lf 5435957261)) (lf 1441187619047604256) (lf 128108474425509) (lf 3375385)) (node (lf 6241296397) (lf 15906480325) (lf 139104396091627) (lf 3473749)) (node (lf 15302230181) (lf 12618104422856248573974) (lf 1007735) (lf 3539327)) (node (lf 62126769446957) (lf 1826911) (lf 14093884496544365527102) (lf 105565599039546))) (node (node (node (lf 1269911) (lf 138552827412566) (lf 1269911) (lf 1269911)) (lf 55530236715013) (lf 13208400242012121219110) (lf 3375401)) (node (lf 10671579287) (lf 62128917192781) (lf 9298240007368015970476) (lf 3473761)) (node (lf 1333091880732491784) (lf 136904298930389) (lf 8523800663) (lf 17046683655)) (node (lf 1343636) (lf 140202699579551) (lf 141304358969585) (lf 12885549120))))) (node (node (node (node (node (lf 872488965) (lf 125357211287616) (lf 872488965) (lf 872488965)) (lf 1360022) (lf 53332690051153) (lf 141304358772929)) (node (node (lf 1677893637) (lf 16644833376) (lf 1677893637) (lf 1677893637)) (lf 97926681115943859833552900) (lf 128108608643239) (lf 3522857)) (node (lf 8191210140627843104918) (lf 101553310987325458780586000) (lf 62129856929839) (lf 3391845)) (node (lf 10994520702001000833058) (lf 1008925627905638552) (lf 17181909208) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 17046683715) (lf 40133852274697) (lf 40133852274697)) (lf 138551351525548) (lf 123709890961569) (lf 3252619)) (node (node (lf 1302679) (lf 17047683198) (lf 1302679) (lf 1302679)) (lf 1477224663142154248) (lf 7315742763) (lf 3506497)) (node (lf 53330676293657) (lf 1761491) (lf 140203773485231) (lf 3309935)) (node (lf 15906218149) (lf 1810525) (lf 17114816731) (lf 548904))) (node (node (node (lf 647199) (lf 15033172047) (lf 647199) (lf 647199)) (lf 17114341567) (lf 15772475619) (lf 3211535)) (node (lf 972861642219094152) (lf 7315529805) (lf 68727060930661) (lf 3244363)) (node (lf 3422904355) (lf 990910679573217428) (lf 132507192107185) (lf 3416479)) (node (lf 12819226791) (lf 8389369933) (lf 17249050845) (lf 11543314476))) (node (node (node (lf 5436219409) (lf 125358553464916) (lf 5436219409) (lf 5436219409)) (lf 17248559295) (lf 130307766132901) (lf 3522841)) (node (lf 4228128799) (lf 647239) (lf 139104396091621) (lf 3424599)) (node (lf 10847144907794593103878) (lf 999917878962176198) (lf 1007699) (lf 12885426183)) (node (lf 132503030849709) (lf 53332690001951) (lf 141304358756543) (lf 116560715481146)))) (node (node (node (node (lf 4630683653) (lf 138551351017536) (lf 4630683653) (lf 4630683653)) (lf 11585104751532957909034) (lf 12986944728738600452128) (lf 141304224686305)) (node (node (lf 1253525) (lf 131956697071716) (lf 1253525) (lf 1253525)) (lf 1630279) (lf 1071984270166999238) (lf 3391789)) (node (lf 6509830175) (lf 132505178579089) (lf 69826438324327) (lf 3539301)) (node (lf 128655344124075) (lf 6376104027) (lf 8389615723) (lf 116558433779736))) (node (node (node (lf 79791760605864921497911300) (lf 14362001480) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 69823350956091) (lf 9445746397716005191840) (lf 3391749)) (node (lf 13745439023113) (lf 876623) (lf 16846266603) (lf 3227973)) (node (lf 123708011454623) (lf 51132995510293) (lf 9372022478413690945710) (lf 3441009)) (node (lf 3288719399) (lf 68725718605909) (lf 2072701) (lf 14227767336))) (node (node (node (lf 1433745) (lf 15435874383) (lf 1433745) (lf 1433745)) (lf 17114325151) (lf 1603340847750594628) (lf 3326223)) (node (lf 6107389979) (lf 5167947789) (lf 68727060930605) (lf 3211601)) (node (lf 55528088969251) (lf 1761367) (lf 141303419314353) (lf 3539325)) (node (lf 26941189365801) (lf 123709890928845) (lf 69827243532351) (lf 123156845821996))) (node (node (node (lf 11879456905) (lf 138552693194836) (lf 11879456905) (lf 11879456905)) (lf 680003) (lf 1062977070778040484) (lf 3391773)) (node (lf 6375596059) (lf 1695943) (lf 139104396091565) (lf 3359067)) (node (lf 22542605918217) (lf 999917328870719638) (lf 679987) (lf 14362001415)) (node (lf 132504104607889) (lf 69825364418591) (lf 1153061709118423230) (lf 126456320278586)))) (node (node (node (node (lf 188423) (lf 14227767363) (lf 188423) (lf 188423)) (lf 16845889723) (lf 1585320401323032608) (lf 141303956119745)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 98531217821735768159698950) (lf 132506789404901) (lf 3522875)) (node (lf 2214797329) (lf 1728595) (lf 110621361574202983892762670) (lf 3457383)) (node (lf 59926672416781) (lf 14832853203) (lf 8523833435) (lf 126454038577176))) (node (node (node (lf 3020038157) (lf 16107044936) (lf 3020038157) (lf 3020038157)) (lf 69823216705567) (lf 1859683) (lf 3547567)) (node (lf 1261021641035644936) (lf 1925325) (lf 9224444023324234498218) (lf 3375433)) (node (lf 123708011454609) (lf 12544200348022960848916) (lf 1657386792662171728) (lf 3539313)) (node (lf 7449468971) (lf 68725987057749) (lf 1711436586065690716) (lf 15435874344))) (node (node (node (lf 1695919) (lf 2031695) (lf 1695919) (lf 1695919)) (lf 1441187619047604256) (lf 1603340847750348836) (lf 3227927)) (node (lf 6241345557) (lf 14027432133) (lf 59930162339885) (lf 3375445)) (node (lf 55528088969221) (lf 12618104422856248672326) (lf 9445818464107209818288) (lf 3441023)) (node (lf 35737416605737) (lf 1008927827197329612) (lf 14093884496544902529118) (lf 16644407340))) (node (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 55530505183301) (lf 1892455) (lf 3178789)) (node (lf 86441664369572614550798358) (lf 53331750395977) (lf 130307497500845) (lf 3375457)) (node (lf 10920688686960707141640) (lf 136904298930391) (lf 1859795) (lf 16107044871)) (node (lf 1080969475564863632) (lf 123710025162911) (lf 141304359002353) (lf 139650460008506)))) (node (node (node (node (lf 22541666164741) (lf 15435874371) (lf 22541666164741) (lf 22541666164741)) (lf 2072763) (lf 123710025179345) (lf 3162371)) (node (node (lf 1253527) (lf 16644964464) (lf 1253527) (lf 1253527)) (lf 40136939708425) (lf 131957033582820) (lf 3375425)) (node (lf 6509830161) (lf 14430150867) (lf 140203907735783) (lf 3162479)) (node (lf 11068532859376786243596) (lf 16846151899) (lf 16980599019) (lf 139648178307096))) (node (node (node (lf 9887797121270329483268) (lf 14227767375) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953575611) (lf 7181492323) (lf 3178765)) (node (lf 119307817394327) (lf 128657491869900) (lf 62129722712109) (lf 3490121)) (node (lf 1008911880453079184) (lf 121510599237829) (lf 1657386792527724592) (lf 3187075)) (node (lf 12819243183) (lf 8389402717) (lf 17249050875) (lf 17046683688))) (node (node (node (lf 2214731785) (lf 17046683727) (lf 2214731785) (lf 2214731785)) (lf 1441187619047604256) (lf 130307497681093) (lf 3408153)) (node (lf 1279072873855795220) (lf 15906611405) (lf 132507057873069) (lf 3490133)) (node (lf 1368103) (lf 119311441748167) (lf 974947) (lf 10200743943)) (node (lf 35737416572945) (lf 53332690034775) (lf 14093884494345342271550) (lf 12482797626))) (node (node (node (lf 1728663) (lf 139652339056726) (lf 1728663) (lf 1728663)) (lf 55531042086981) (lf 13208400238163494748198) (lf 3408169)) (node (lf 12819095707) (lf 62128917192777) (lf 9298226494919463764140) (lf 3490145)) (node (lf 32438747504683) (lf 123709622493337) (lf 7986798679) (lf 10200875032)) (node (lf 12819161239) (lf 8265145767599913156766) (lf 141304358969569) (lf 13893107776))))) (node (node (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (lf 12752044182) (lf 53332690051105) (lf 141304224751857)) (node (node (lf 5704458261) (lf 138553498501216) (lf 5704458261) (lf 5704458261)) (lf 125908377247941) (lf 131407277777063) (lf 3195179)) (node (lf 1318945) (lf 101553901283135817486237712) (lf 69826572574823) (lf 3424613)) (node (lf 10994736881380318601250) (lf 1117012018962530456) (lf 16712007896) (lf 10201137176))) (node (node (node (lf 40134926016521) (lf 647240) (lf 40134926016521) (lf 40134926016521)) (lf 1564735) (lf 123709890896033) (lf 3293443)) (node (node (lf 1761431) (lf 139654889193596) (lf 1761431) (lf 1761431)) (lf 1477224663142137864) (lf 109412288176133265261609002) (lf 3522881)) (node (lf 53330676293649) (lf 1794259) (lf 140203773452463) (lf 3342703)) (node (lf 15906218125) (lf 53332555817045) (lf 17114816699) (lf 589864))) (node (node (node (lf 647215) (lf 15034081376) (lf 647215) (lf 647215)) (lf 140200686117039) (lf 128658297356515) (lf 3244303)) (node (lf 972865490711134344) (lf 5436448781) (lf 62129722662989) (lf 3342667)) (node (lf 87650737709102135901454371) (lf 972894631594852500) (lf 132507192074449) (lf 3441021)) (node (lf 16040452263) (lf 123709890978005) (lf 16980484317) (lf 13892943916))) (node (node (node (lf 82209907429036952849055752) (lf 126458065109076) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1153027620231053472) (lf 128108474179749) (lf 3162395)) (node (lf 6375612447) (lf 778319) (lf 132507057823949) (lf 3473751)) (node (lf 15503581351) (lf 999917878962176150) (lf 1007667) (lf 589831)) (node (lf 132504104607919) (lf 69825498701855) (lf 140204578824383) (lf 117660227125306)))) (node (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (lf 11585104751532957909018) (lf 1585320401457348640) (lf 141304224555201)) (node (node (lf 14295441557) (lf 16644866148) (lf 14295441557) (lf 14295441557)) (lf 56630687899719) (lf 1044962122311188646) (lf 3457325)) (node (lf 35736342749209) (lf 132506252353681) (lf 69826438324271) (lf 3359079)) (node (lf 1417261) (lf 6107586587) (lf 8389615707) (lf 117657945423896))) (node (node (node (lf 1179785) (lf 15033172040) (lf 1179785) (lf 1179785)) (lf 69823350956079) (lf 9445746397716005126304) (lf 3449251)) (node (lf 10330320810210796666888) (lf 12175328519692063703106) (lf 16040943843) (lf 3211591)) (node (lf 106113677861009) (lf 1531274456545771588) (lf 1974385) (lf 3457393)) (node (lf 4228259887) (lf 6241869909) (lf 1711436586065690716) (lf 14362001448))) (node (node (node (lf 1695889) (lf 15436734566) (lf 1695889) (lf 1695889)) (lf 9371810785588751483038) (lf 1603340847750594596) (lf 3440913)) (node (lf 1270064576834289691) (lf 7315628109) (lf 62129722466349) (lf 3244369)) (node (lf 55528357404707) (lf 52232641470487) (lf 9445818464107210014928) (lf 3359103)) (node (lf 35737416622121) (lf 139103322218709) (lf 69826975227967) (lf 125355869110316))) (node (node (node (lf 14026940553) (lf 139652204838996) (lf 14026940553) (lf 14026940553)) (lf 811075) (lf 1044961022799544484) (lf 3522845)) (node (lf 4228112407) (lf 1827023) (lf 132507057627309) (lf 3391835)) (node (lf 26940786663433) (lf 123709622509781) (lf 13651140118577370775602) (lf 15033171975)) (node (lf 864788446912544912) (lf 105785658228184424664121374) (lf 1153061708313116862) (lf 131953878499386)))) (node (node (node (node (lf 319495) (lf 14362001475) (lf 319495) (lf 319495)) (lf 1126004372998013082) (lf 123710025212121) (lf 141303419248833)) (node (node (lf 47830836387863) (lf 16644882534) (lf 47830836387863) (lf 47830836387863)) (lf 14362984647) (lf 136904835916005) (lf 3277119)) (node (lf 4362346521) (lf 5839167571) (lf 132507192090855) (lf 3506535)) (node (lf 11068262641749675245580) (lf 16846135515) (lf 8523833403) (lf 131951596797976))) (node (node (node (lf 5167521805) (lf 2031688) (lf 5167521805) (lf 5167521805)) (lf 11732417495893935505438) (lf 6913040483) (lf 3178761)) (node (lf 1261025489527685128) (lf 1794255) (lf 1941613) (lf 3408201)) (node (lf 864779649745617040) (lf 1531274456545656852) (lf 1657386792662171696) (lf 3359091)) (node (lf 4228243495) (lf 6510321749) (lf 208915598770268) (lf 16107044904))) (node (node (node (lf 113261375897744) (lf 2031823) (lf 113261375897744) (lf 113261375897744)) (lf 175926223028272) (lf 130307766132963) (lf 3277079)) (node (lf 2214764557) (lf 14832771277) (lf 68726792233005) (lf 3391829)) (node (lf 10773348923200854310916) (lf 12618104422856248672278) (lf 9445818464106941382832) (lf 3473791)) (node (lf 26941055115281) (lf 1135030266232520908) (lf 14093884496544902529086) (lf 138550008840236))) (node (node (node (lf 1237141) (lf 131955757547606) (lf 1237141) (lf 1237141)) (lf 55531042054213) (lf 61029808136231) (lf 3227943)) (node (lf 10805829783) (lf 62127843418185) (lf 139104127393965) (lf 3408225)) (node (lf 1333088032240467976) (lf 123709622509721) (lf 16779067602) (lf 2031623)) (node (lf 3959840803) (lf 140202833862815) (lf 141304359002337) (lf 12885450816)))) (node (node (node (node (lf 40133852209157) (lf 16107044931) (lf 40133852209157) (lf 40133852209157)) (lf 1581229) (lf 123710025179297) (lf 3187075)) (node (node (lf 10671562903) (lf 138554572243056) (lf 10671562903) (lf 10671562903)) (lf 44535120437257) (lf 136355080093924) (lf 3408193)) (node (lf 6510092321) (lf 14698586323) (lf 132507192058031) (lf 3211631)) (node (lf 11879686309) (lf 14698569883) (lf 16980599003) (lf 11543085096))) (node (node (node (lf 11543904397) (lf 14228774996) (lf 11543904397) (lf 11543904397)) (lf 140200686117051) (lf 6913024035) (lf 3195149)) (node (lf 119307280490633) (lf 1679437) (lf 68726792478821) (lf 3539273)) (node (lf 1008911880453030032) (lf 121510599237781) (lf 132507192107241) (lf 3219847)) (node (lf 16040468655) (lf 68725718556749) (lf 16980599021) (lf 102266124582956))) (node (node (node (lf 3288473609) (lf 17047347326) (lf 3288473609) (lf 3288473609)) (lf 175926222913568) (lf 130307497681061) (lf 3424537)) (node (lf 1279072873855795212) (lf 8707854109071898083468) (lf 139104127639781) (lf 3539285)) (node (lf 56627600613411) (lf 119311441748119) (lf 974931) (lf 327687)) (node (lf 62126769446953) (lf 69825498701915) (lf 141304358985967) (lf 12482838586))) (node (node (node (lf 1728667) (lf 125359358771296) (lf 1728667) (lf 1728667)) (lf 55531042021381) (lf 13208400242012120989734) (lf 3424553)) (node (lf 12819095703) (lf 53331750363153) (lf 1957999) (lf 3514795)) (node (lf 32438613270563) (lf 136903762026649) (lf 141303956185305) (lf 94568200896536)) (node (lf 12752044182) (lf 9371954918371161129118) (lf 141304358969537) (lf 116561118134336))))) (node (node (node (node (node (lf 1409392645) (lf 131954281152576) (lf 1409392645) (lf 1409392645)) (lf 12752044182) (lf 53332689952801) (lf 141304224751841)) (node (node (lf 46730922074117) (lf 139653010145376) (lf 46730922074117) (lf 46730922074117)) (lf 14228750533) (lf 128108608413863) (lf 3244331)) (node (lf 2214846489) (lf 101553901350691461298487312) (lf 62129856897071) (lf 3457381)) (node (lf 102266259734699) (lf 1117015867454570648) (lf 2056315) (lf 10201194520))) (node (node (node (lf 40134926082057) (lf 1695816) (lf 40134926082057) (lf 40134926082057)) (lf 35738356244527) (lf 123709622460577) (lf 3326211)) (node (lf 14429708439) (lf 647245) (lf 16040960235) (lf 3547567)) (node (lf 106113677910169) (lf 1744981) (lf 8855513644349823500462) (lf 3375473)) (node (lf 1433647) (lf 68725987057755) (lf 16846250171) (lf 647208))) (node (node (node (lf 9961593105864873607174) (lf 15301640271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 17114325179) (lf 1876069) (lf 3260687)) (node (lf 1269787) (lf 6241755205) (lf 62129722662957) (lf 3457357)) (node (lf 1351717) (lf 990909030104334484) (lf 132507192074417) (lf 3473789)) (node (lf 16040583343) (lf 139103322218715) (lf 1153060609606910172) (lf 116559775957036))) (node (node (node (lf 10805715085) (lf 131955623329876) (lf 10805715085) (lf 10805715085)) (lf 565315) (lf 130307497435301) (lf 3277083)) (node (lf 2080595991) (lf 909391) (lf 132507057823917) (lf 3490135)) (node (lf 15436464295) (lf 972895731106496662) (lf 811091) (lf 1695751)) (node (lf 132504104607917) (lf 69825364451415) (lf 1153061709118554334) (lf 123157785346106)))) (node (node (node (node (lf 78582687194285503361908741) (lf 589891) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11585104751532957843482) (lf 12986944728738600452128) (lf 141303956250849)) (node (node (lf 1745045) (lf 138553766936676) (lf 1745045) (lf 1745045)) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 3522861)) (node (lf 53328528793625) (lf 1080987069898670284) (lf 69826438291503) (lf 3408231)) (node (lf 26941055082509) (lf 104576584825608357357961242) (lf 8389615675) (lf 123155503644696))) (node (node (node (lf 1245321) (lf 15301640264) (lf 1245321) (lf 1245321)) (lf 69823350956063) (lf 9445746397715736690848) (lf 3482023)) (node (lf 10330320810210796666888) (lf 1695949) (lf 16846282987) (lf 3227975)) (node (lf 123705863905425) (lf 1531274456545771540) (lf 62129856946257) (lf 3482023)) (node (lf 7449485359) (lf 8389369947) (lf 208915598884972) (lf 15033172008))) (node (node (node (lf 1433759) (lf 16107044943) (lf 1433759) (lf 1433759)) (lf 1581121) (lf 1603336999258325028) (lf 3490065)) (node (lf 119859250970779) (lf 7315496973) (lf 68726792429645) (lf 3260753)) (node (lf 24741763391493) (lf 52232641372183) (lf 9445818464107210014896) (lf 3383707)) (node (lf 62125695688745) (lf 139103322218701) (lf 69826975096895) (lf 126455380754476))) (node (node (node (lf 14027071633) (lf 123159664394326) (lf 14027071633) (lf 14027071633)) (lf 1613893) (lf 1062975421309026468) (lf 3440927)) (node (lf 6375596055) (lf 1958095) (lf 139104127590605) (lf 3211615)) (node (lf 10920688686960707141640) (lf 136903762043093) (lf 2056419) (lf 15301640199)) (node (lf 1080969475564880044) (lf 140202833862875) (lf 1148555359906676926) (lf 16644522042)))) (node (node (node (node (lf 581639) (lf 15033172035) (lf 581639) (lf 581639)) (lf 1581243) (lf 123710025212113) (lf 9482770506747171569856)) (node (node (lf 1252017190694215686) (lf 138553901154406) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 15436726471) (lf 136905372803303) (lf 3326271)) (node (lf 6509830169) (lf 6107603027) (lf 140203907735787) (lf 3539303)) (node (lf 11068532859376786292772) (lf 14832853147) (lf 8255135803) (lf 16644243480))) (node (node (node (lf 3020005381) (lf 16912449608) (lf 3020005381) (lf 3020005381)) (lf 11732696719620923834398) (lf 7181475939) (lf 3211529)) (node (lf 1261025489527668744) (lf 1925327) (lf 62129722712165) (lf 3424585)) (node (lf 1008894837821472912) (lf 121510599237843) (lf 13577312605488510795824) (lf 3252619)) (node (lf 7449600047) (lf 68725987057741) (lf 141304224768237) (lf 2031656))) (node (node (node (lf 1187857) (lf 16912449615) (lf 1187857) (lf 1187857)) (lf 175926223028256) (lf 128108474425541) (lf 3326231)) (node (lf 6241394709) (lf 14832738501) (lf 132507057873125) (lf 3424597)) (node (lf 15369347237) (lf 12618104419007622332438) (lf 9445818463007429755056) (lf 3506559)) (node (lf 62125695672361) (lf 1135028616763703500) (lf 14093884496544902398014) (lf 139649520484396))) (node (node (node (lf 1728661) (lf 16644751446) (lf 1728661) (lf 1728661)) (lf 46734143692805) (lf 13208400242012121219142) (lf 3309863)) (node (lf 12819112095) (lf 44535388905489) (lf 8855504637150434525356) (lf 3440993)) (node (lf 1333091880732508168) (lf 136903762043033) (lf 8523800679) (lf 16912449543)) (node (lf 1351829) (lf 140202699612375) (lf 141304359002305) (lf 12885491776)))) (node (node (node (node (lf 40134925950981) (lf 2031683) (lf 40134925950981) (lf 40134925950981)) (lf 2072769) (lf 123710025113761) (lf 3195139)) (node (node (lf 118208171548823) (lf 139654083887216) (lf 118208171548823) (lf 118208171548823)) (lf 1477224663142154308) (lf 1925227) (lf 3440961)) (node (lf 35736342700049) (lf 1745107) (lf 140203907735727) (lf 3244399)) (node (lf 15906250925) (lf 16846119067) (lf 16980598971) (lf 12482723880))) (node (node (node (lf 13691617421) (lf 14362001487) (lf 13691617421) (lf 13691617421)) (lf 12953575599) (lf 15504023779) (lf 3244301)) (node (lf 720660063086346376) (lf 5436448837) (lf 59930565189677) (lf 3162443)) (node (lf 2617548835) (lf 119311307415701) (lf 141303419363565) (lf 3375485)) (node (lf 11745452199) (lf 6241820749) (lf 16980599005) (lf 105564659515436))) (node (node (node (lf 5435957257) (lf 117661971955796) (lf 5435957257) (lf 5435957257)) (lf 12953575601) (lf 125909316706469) (lf 3473689)) (node (lf 1279072873855746060) (lf 1695823) (lf 130307900350637) (lf 3359063)) (node (lf 56628003282983) (lf 122610110881943) (lf 974899) (lf 11543085063)) (node (lf 62125695639569) (lf 53332690034719) (lf 141304358985919) (lf 12482895930))) (node (node (node (lf 115459056910484) (lf 126458870415456) (lf 115459056910484) (lf 115459056910484)) (lf 97926090784102505085681668) (lf 131407277777123) (lf 3457321)) (node (lf 14966579351) (lf 62127843385361) (lf 62129856929895) (lf 3539297)) (node (lf 58827831877675) (lf 136904298930329) (lf 140754200363224) (lf 102264782405656)) (node (lf 1556646) (lf 9371950412022486253726) (lf 141304358904033) (lf 117660629778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229e1d483db0819 0x22a617c83b90825 0x1fa43f182750659 0x163c2d748ab8fba) (w 0x22be15c83d6915b 0xab431087370d85 0xf3c15d48b18002 0x1d0c36a48b3878e)) (q (w 0xaea45bc69d116b 0x1a9245cc3c907a2 0x1cbc38346a58c66 0x431186209177) (w 0x37c01d863f0c43 0x187c39e86428c47 0x32431fc001008e 0x22f606f80db006e))) (q (q (w 0x7e245fc7390d3d 0x1d410148c182b2 0x1c32462c1671187 0x232638088c78e9e) (w 0x80a465c4450ae9 0xdf42c148cd8136 0x23463a18740919f 0x95c2d888d38d3a)) (q (w 0x235e469825691ab 0x1b6a46cc12311a9 0xddc41548db8c62 0x237e45b832e91bb) (w 0x2386273815708d5 0x192a471c3bb0819 0x1ac4325c0470c52 0x15b639a856c8d63)))) (q (q (q (w 0x16c239ac12f00a9 0xc7c1a148e58782 0x196a046c08d11cf 0xc6c1b148e98e86) (w 0x23b63a7869a91d7 0xaea477c31d0ae9 0x1ce437148f189de 0xd5447ac75311e7)) (q (w 0x23e608a825c91ef 0x103247dc31f0ae9 0x24c10048fd87c2 0x1ce43a948ff844a) (w 0x1d3c3a649018e22 0x241608e82589207 0x241e1da811d0819 0x802484c0a106cd))) (q (q (w 0x2436112890b8136 0x1d32388c7390e21 0x240c393474d91da 0x243e29a85d311db) (w 0xd9a488c8d10e51 0x1d0c37a49138636 0x103448bc741122b 0x246e1be85849233)) (q (w 0x24762be84650689 0x1a8c37dc6fd0df5 0x972490c40d123f 0x12542c0492391a6) (w 0x249e24c8580924b 0xd12494c4990afd 0x1cf4360492b84de 0x24b602382ad0c86))))) (q (q (q (q (w 0x160a497c74f0e4d 0x240c379493186de 0x15d249ac5d31267 0x7e203bc1f900ee) (w 0x70c0b349378116 0x80c49dc2011273 0x24fe3a68258927b 0x23c24a0c4950afd)) (q (w 0x17ec43448f189ba 0x1c124a1c86110da 0xc7c03f47058e72 0x1a1639e8684928b) (w 0x104c48ac9150da9 0x25260478944928f 0xcc2345c7430d15 0x18b437b494b862a))) (q (q (w 0x253e3a18702929b 0x14ec22989518e52 0x1a36397868c92a7 0x18cc33649558e8e) (w 0x255e07b80548cdb 0x1b624acc6fd0e91 0x17a24adc7070e5e 0x10d4227495d8486)) (q (w 0x2586397874692bf 0x25560cd89550b5d 0x16c24b1c5630b61 0xc7c1a249658b1e) (w 0x162426885ae92cf 0x25ae2d2821492d3 0x171a4b6c51b0bd1 0xb5c2e3496f8b32)))) (q (q (q (w 0x92c100497185b2 0x12d41d185c692e7 0x19ae3a1866a92eb 0x13c60ab84f108d5) (w 0x8024bbc43f08d1 0x24bc38649798476 0x24be1d984128e1b 0xaea4bdc9030e7d)) (q (w 0x9624bec59b0b3a 0x91c100497f844a 0x260e1f085d69303 0x195c15686290d89) (w 0x195e1f885ea8c53 0x1b0415649858bea 0x261e4a8853a8d83 0xd924c4c5050a65))) (q (q (w 0x1ce436b498b8626 0x9624c6c7450daf 0x15942eb498f91a6 0x1654105455f8abe) (w 0x176c2ac85d89323 0xa8402f829e8bb3 0x264e18a83548bb7 0x4e609c80490279)) (q (w 0x14ea09ec5890b5d 0x187a4cac1e10602 0x10d422649978e7a 0x14141f085d89333) (w 0x187435f82ac9337 0x1afe27482ba8c3b 0x79402a499d89b2 0x16644b6499f83d6)))))) (q (q (q (q (q (w 0x122c2b785e892db 0x110423449a18486 0xc741a049a389ae 0x269e04e8054934b) (w 0x26a628a84430915 0x26ae28b84d90a99 0x1a524d6c08f068d 0x11c11c86470e42)) (q (w 0x1b7e3a786de8473 0x26be09189230b5d 0x12644d8c6110b01 0x11342b085ae9367) (w 0x1c0e3818741136b 0xa8a3a0c0a10405 0x4a439a49b785f6 0x16cc2b0844c8253))) (q (q (w 0x26e645f865c8e6b 0x89405889bb84a6 0x26f610181ff0126 0x15bc22088b30b8d) (w 0x26fe37e86609167 0x11ba0c5c1bf0315 0xed444349c1850a 0x27160e285289387)) (q (w 0x2da4e3c37f0b05 0xc5443d49c9804e 0x273608b89c89397 0x8024e7c3770b05) (w 0x9d419a49d18142 0x275613a894a93a7 0x275e1b9883910f6 0xcc24ecc1dd04b9)))) (q (q (q (w 0x11324edc44f0ace 0x274a4eec435098e 0x48c05849df876a 0x278e13a845293c3) (w 0x122c24686051389 0x166c2cc856f0b02 0x131c11087d6938b 0x10d444c8497113e)) (q (w 0x166413a844f08a6 0x279e21a844a93cb 0x8843eb81510f75 0x270a4f2c59913ca) (w 0xcb24e1c33513ae 0x221c43d83b5062a 0x2143cd837f06ee 0x1c1c31786d91386))) (q (q (w 0x160c13a859913ca 0x275e4a7867a9387 0x197a36ac8e90da9 0x2dc474c67f0e5e) (w 0x27960ee802702f2 0x95a4e1c5bb1385 0x1b0c15649e9822a 0x16644e188a28d87)) (q (w 0x27ae05282029387 0x104a4f6c95b0661 0x9c0bc49ef85f6 0x27ce45f86b693e3) (w 0xbec09182a504b6 0x27de2dd858093eb 0x96c45fc8bf0cf9 0x27da4fdc17913f3))))) (q (q (q (q (w 0x270e2cc88a31386 0x1a024fec607110d 0x56c33081770c62 0x45404289bd016e) (w 0x1eec318c1dd004e 0x22442c08499113e 0x104a4ffc5991386 0x280e12e8a01923e)) (q (w 0x281617d811d076a 0x27fc3cd837f110e 0x227c3dd81dd0b06 0x270c44885810932) (w 0x89410049c38b32 0x281e10f880c93ff 0x27324e1c5991386 0x26c05f4a09810a))) (q (q (w 0x16644e188a29417 0x283639c867c9387 0x270a507c8bf02f1 0x18242c049c38b76) (w 0x80c0e182009423 0x962462c075118a 0x18bc33f4a138d4a 0x16644e18838942b)) (q (w 0x10c416983409387 0x2032218c57106f6 0x285e2cc821f022a 0x10c4443811d140d) (w 0x25f40828a170f36 0x166c4e1886d1172 0x228a218c59910ba 0x15c4048834306fa)))) (q (q (q (w 0x166c4e1886d1172 0x11ba503c59910ba 0x23a40bc4a1783ee 0x1f5c0e989cd02a2) (w 0x9c10f8221101a 0x286450b88909433 0x15bc1a380811072 0x1e6c2cd88b90ae2)) (q (w 0x21744e1886d140e 0x23fc05a4a178b32 0x1a7c32f82531433 0x19f433f862d0c5e) (w 0x74c316c15102f2 0x87c110880d0fae 0xa1441c8891004e 0x21b442e897d142e))) (q (q (w 0x281c3cd84311386 0x23c43644318b32 0xd1c2cc89c30c5f 0x25f42b8843105b2) (w 0x166c4e1886d1172 0x11a218c59910ba 0x10c43dd46438c86 0xde42c144318b32)) (q (w 0x18ce31986628cfb 0x10c4443867d1145 0x10c62cc89c310da 0x26b2331c08f0685) (w 0x22e44be8571050a 0x21742cd89c310da 0x1ce432e467f8b32 0x22e626185ae8cbb))))))) (q (q (q (q (q (q (w 0x1c1a330c9590cc1 0x25862d6870792c2 0x112a4bec1170825 0xa3423d4a078e0e) (w 0x286e488853a942f 0xdcc2c14a1d8b5e 0xcba510c613143f 0x28962d98a23931a)) (q (w 0x279a513c56b065d 0x56c10149e784ea 0x28ae2b1832e9453 0x22c2516c3b3065d) (w 0x22c2517c43b087a 0x256c2254a3189fe 0x28ce18a82750662 0x15a42d987070899))) (q (q (w 0x1bdc2094a358aca 0x28b44c685b0946f 0x8040e189569473 0xbf415149578406) (w 0x3dc07a82009477 0x1c0e3a1870281eb 0x2d451ec9b904b9 0xab636282ac947f)) (q (w 0x163c362c3bb0b61 0x290e46386789483 0xff2522c8c70e7d 0x291e1b383690642) (w 0x1aca371c94d0dc5 0x253614f83530dbe 0x91c2f44a49851a 0x293604983569497)))) (q (q (q (w 0x2355c7370d55 0x175a30dc73b0c36 0xf6c1a94a4f8b12 0x12c40c44a518632) (w 0x295621f848a94a7 0x222a52bc2fb0a75 0xd5a52cc4d10996 0x158c1964a5b862a)) (q (w 0x25642da4a5d8b62 0xba42aa46db8db6 0x92c02a495985de 0x8fc02a4a5f8492) (w 0x24c1024a618482 0xd52531c225040b 0xe441b14a658126 0xc541974a678726))) (q (q (w 0x159c194844e94d3 0x29ae27685528653 0x1f9c3f983e10fc9 0x191e390864694db) (w 0x29be15782b507ad 0x11f2538c5890b61 0xba42174a738a0a 0xfcc1b44a7585da)) (q (w 0x13f429c409f813e 0x29e629085e894ef 0x29ee204829906a5 0xcb253ec28b136d) (w 0x9d42254a7f8652 0xfac1f3892c9503 0x2a1628b85e89507 0x16c2543c0a106d1))))) (q (q (q (q (w 0x29c1004a899446 0x2a36137832c9517 0x78e0f481e300a9 0x8022b6c74f0ad9) (w 0x1d3c3484a8f814a 0x1a4e35386928d23 0x14ec28081df1259 0x9d41504a918a66)) (q (w 0x187e30f80009527 0x194254ac5a50bdd 0x11a4cbc001132e 0x28ac2d846478c8e) (w 0x2a6621a8478952f 0x7045294a9b8a0a 0x14ae177852a8383 0xffa1fdc2ed07f5))) (q (q (w 0xbbc29443ff85da 0xff617683fc8a53 0xc3a293c2ef0a4d 0xba4188430f85d2) (w 0x294e1238a948623 0xc1a04cc0130131 0xb84181430785c2 0xa3e00b828e8607)) (q (w 0xa4a148c0170521 0x440144293802e 0xae008802a8053 0xa0a13fc26704fd) (w 0xb941f6428384ce 0x144e173851287db 0xc12140c2670501 0xb9c288430585c2)))) (q (q (q (w 0x25e00980968a23 0x58a0b0c01502c1 0x17cc4d54163802a 0x28be1368a2e9357) (w 0x14a2524c57b1491 0x2a562f084a70a7e 0x2313c6270001 0x18ac00740018c4a)) (q (w 0x18963228046801f 0x11a315c641008d 0x193c03240478c92 0x19632680648c83) (w 0x512079c66f01e5 0x1b1c16841458ce2 0x1916376838e85a3 0x12921c7c6eb071d))) (q (q (w 0x1d3c0a244a58e32 0xe3e3a7838e828b 0x1ae2252c74f0949 0x1cbc38946498e5e) (w 0x193e397872c8c9b 0x1aea168c72f05a1 0x1bf4373466f8dfa 0x190637e86408ce3)) (q (w 0x1912007c743001d 0x1ce435b46458e86 0x1a3e353868e8d6f 0x1992341c6a70d05) (w 0x1cec38d46658e76 0x18ae39d862a8d4f 0x187a31ec73d0c79 0x1cf4360461f8e7a)))))) (q (q (q (q (q (w 0x1abe39b86ae8d73 0x19d2329c7370ca5 0x1c8436746758e6e 0x637880008d77) (w 0x18e2023c6f1008d 0x1a6433446398d32 0x1a5e34c86968cd3 0xa3a313c6990c4d)) (q (w 0x9a4148428f84d2 0xa4e13482928523 0xa42147c2e3051d 0xb8c149429185c6) (w 0xa5e17582968527 0x2a5214ac2eb0529 0x15c41a24699838e 0x1ec426187b48d83))) (q (q (w 0xb6c16c83468d8f 0x1b9e123896a8d9f 0x12ca375c4410ae9 0x24b2376c5210886) (w 0x36a378c1d10972 0x56237ec3bb023a 0x5440bc471388c6 0xcc17e86408e33)) (q (w 0x1c6e24b857e8c83 0x26e405b47218c0a 0xb64143472d84ba 0x125421f846d08d6) (w 0x1cbe0ec853a85b3 0xa4a39bc15113b9 0x1caa39cc2e30d62 0x14ea39dc53b141a)))) (q (q (q (w 0x197451b473d83ae 0x18242c1474385f6 0x25ae13b83348e9f 0x131c4eec21f1005) (w 0x2a560bd863e946f 0x2a7630486071001 0x2a7e11283d90bd5 0x9dc00f814f001d)) (q (w 0x26da007c089006e 0xf644c54aa1804e 0x2784206832f0126 0x214415882d076a) (w 0x1d0c504498b822a 0x9523a1c117076a 0x77412d4aa383a6 0x2a8c3e587d10246))) (q (q (w 0xa941958412954b 0x9c17d89c90657 0x1602554c123154f 0x2ab63028aab892e) (w 0x2a9e35b86fb154d 0xa82557c2f91259 0x197a558c65f0c92 0x2ac405b4ab38c92)) (q (w 0x9c0ee89f49563 0x2ade26389e2956b 0x203255cc7fb0575 0x66a55dc6090be2) (w 0x5d255ec1d50066 0x10f40a24abf8036 0x48405b414582fa 0xf944964ac18042))))) (q (q (q (q (w 0x1adc3a94ac387ba 0x2b0a563c9b7158b 0x9d44ed4ac98762 0x2b3621a847a9597) (w 0x1752567c6b70e55 0x260a568c5770a0a 0xa2c14f49838af2 0x13f4234848b04de)) (q (w 0x2b4e29d8539096a 0x2b5621f86490c9e 0x15d2569c43f15a5 0x10fc4e28ad78646) (w 0x27dc2ba49c5892a 0x27de2c289c506b6 0xed408e8a0104b1 0x1e3c3c28a0185f6))) (q (q (w 0x18143ca81dd0c0e 0x1df256cc6090f02 0x2b762638adb8442 0x193c29c82fb0f09) (w 0x1e3c2828ad10eaa 0x1e043ca81dd0f36 0x2b86239816695bf 0x1e043cd822b15b1)) (q (w 0x2b663bf86090be2 0x2b6a571c15115b5 0x25444f14adb83ae 0x2b9656e8ae30a76) (w 0x17242ca822b15bd 0x1bec2094adf849e 0xed408e8ae78e62 0x270c2e384b50a76)))) (q (q (q (w 0x24943c9852d15be 0x1e3c17d8ae50f22 0x2b7e2c1878506e6 0x2b7c572c21f0f01) (w 0x4742094adf95b6 0x9456183b115d3 0x2b0a575c275054a 0x2bac576c2fd05e6)) (q (w 0x175c2ea850f0a16 0x2bae2ca822b0aee 0x17a40e9811d12fd 0x171c110853d0efa) (w 0x1e0c575879b1386 0x1bec57287870eb6 0x1c2448186a50cde 0x2b8c22787010e16))) (q (q (w 0x1e4c3c88275086a 0x2b7c3ca84970932 0x160c1b9878f0f0a 0x10041c14adf8b02) (w 0x66a577c58315d7 0x8843be8af181b2 0x1a3c46d8331065a 0x2b8c4f1870b0e12)) (q (w 0x10b256ec27515ba 0x14e4579c3d905e2 0x1d54338864f06a6 0x8ac2828ad10eae) (w 0x1da57ac57b0b2a 0x171c03bc45508c6 0x1e4c1468af51386 0x2b6c56e8791124a)))))))) (q (q (q (q (q (q (q (w 0x1e143c683150b02 0xa7a22acaef0f1e 0x1b7c337835315e6 0x2b8c22787010e12) (w 0x15ec1468275086a 0x125c24c87930f22 0x1e3c3c284550f2a 0x1e3418a858115de)) (q (w 0x1dfc56c8adf15ca 0x9543a68ad088ab 0x2b6e2ca822b15b3 0x2b761d283b10559) (w 0x254a0dec1bd0a4d 0x254e0eb84c705f6 0x2b7e2e988f506a5 0x2b8e178842d07b2))) (q (q (w 0x122c24681c50a51 0x8ac1108aa495df 0x1cac56982fb110e 0x2854506866f0d42) (w 0x181c01381790d02 0x12540ee86050be2 0x10fc41389f6954b 0x170423549f7892a)) (q (w 0x12544fb8aa5028e 0x71c24749f7887e 0x7fc0538361049a 0x28340b8815b0406) (w 0x8ac2c2825b0d3e 0x77441688390246 0x8ac554888686c3 0x19bc37d86a113d2)))) (q (q (q (w 0x5e43408a15137e 0x7742f88607004e 0x197437d898a954b 0x1a7434f86a3116a) (w 0x20e4091822b04b6 0x2a941b0857d105a 0x7742f886070c12 0x8843e143618696)) (q (w 0x2aa24c5c82f02a2 0x1bec34f86b70cba 0x8843e54aa58d46 0x2b4e43e81511553) (w 0x48c12e8aa51315 0x181c4fb836115a6 0x1d344f4436183ba 0x14142ca822b0baa))) (q (q (w 0x17c441888390aee 0x2bd62ca8ad093ef 0x2a94481888710fe 0x17c430389e90d36) (w 0x8ac3a1888695ef 0x2bde2f8860715ee 0x97257cc08513c1 0x48c0b88a150d42)) (q (w 0x8ac0ff888702b6 0x24c49d4afb844a 0x27de57b89f695fb 0x214198436186c2) (w 0x11a4189826f15ef 0x10fc2dd85c10aea 0x12544f4869d116a 0x270c03d857495ff))))) (q (q (q (q (w 0x2bfc112822b0402 0x8840ac4aff887e 0x1d4581c1f91603 0x5c40ad8203160b) (w 0x7744f4869f141a 0x17c43038aff15f6 0x12542354afb83ba 0x5443e44aff887e)) (q (w 0x16544c14b0790e2 0x22440a887d69613 0x8041128b071612 0x240c32e89e10126) (w 0x48c12e869b0d3e 0x17040408aff15a6 0x2bec0a3822103f2 0x7741b085f10c0e))) (q (q (w 0x24e649c820286c3 0xd8622a836113ed 0xd6c4fbc5bb0ae9 0x12544e2858506b7) (w 0x2b4e30487fb087e 0x9d44a982210f7d 0x18243fb8ad31006 0x5444014ad3953a)) (q (w 0x8842e087bf15fe 0x17065698609028e 0x2b4e04283b5065d 0xc543a88afb916a) (w 0x2bec3704b0b953a 0x894100809306aa 0x15e41f08b0b1306 0x18242e087ff062a)))) (q (q (q (w 0x24f22e0ca9d1576 0x1bec3984b0b814a 0x2c3e5738538961b 0x2c4605383fd06c5) (w 0x14d2589c225151d 0x24c49e495192a2 0x1d5c3388993162b 0x2c2c3ff83e10ba6)) (q (w 0x170440285770a0a 0xd8454e8abb0b2a 0x96a1b0c60908aa 0x7743ee8aa51626) (w 0x17063ec87e70246 0x1cac3988633154d 0x2a7617d85390e66 0x170630486070b81))) (q (q (w 0x1a72553c6df0cb1 0x1bec2064afb95f6 0x9743518b17876a 0x77409185c114da) (w 0x11541b087d90fce 0xd862f886070c12 0x95c34f865d1411 0x2c6644085c18246)) (q (w 0x5c458dc15b1379 0x20ca58fca0d163b 0x201c44f822b1632 0x17c430283610fda) (w 0xd8622a86090c0e 0x7740918aa504b5 0x2c8625385269633 0x262c08a80851639)))))) (q (q (q (q (q (w 0x20404980b29317 0x51c0ad81f90406 0x262a58ec17902ee 0x77456d8831124a) (w 0x2c960a8844c9647 0x92449281671379 0x262c08a80850bd2 0x12d429a84fd1072)) (q (w 0x9c59189c30b8e 0x1974506864f163a 0x77447c869f0d42 0x165411589829647) (w 0x2c8e5918454964f 0x2b4a594c1dd11f1 0x9c3ee4b2b862a 0x19745068b1d165b))) (q (q (w 0x7745918b290d3e 0x12843144b2388aa 0x32406582cf0132 0x37c057853b0a72) (w 0x19b4319864f01b6 0xbec20986ff0df2 0x1fdc08b83b5004e 0x1fd41a583731002)) (q (w 0x1132314c0850ff2 0x16f403b4b2f92b6 0x1a0c3198b1c80ef 0x9dc1f38a2e8b7b) (w 0xa841a9847705ea 0x1af437487170546 0x1414146857b062a 0xd4c57982a29663)))) (q (q (q (w 0x1cac36f86b715e7 0x2cce146857b0e4e 0x2b8e5998ae30a71 0x171c2c384310a0a) (w 0x20142bd828d00ee 0x1fdc3ff8581124a 0x27b44f14b33843e 0x200c0a8827513db)) (q (w 0x1fdc0138b33146e 0x160c3ff83150706 0x21411087bf03ae 0x18a43ec4a37843e) (w 0x87c3df81d7146e 0x2c8c22a82210b06 0x12644c5462986c2 0x283458e80271066))) (q (q (w 0x262e12e869f0cba 0x28de32d88b513a5 0x282404283b50f9a 0x1f2c3e887c30932) (w 0x88408a898b03a6 0x2c8e2c1858106e6 0x13d4599c8510575 0x4544c544eb89d6)) (q (w 0x2cd63e881d31317 0x454042828d1561 0x1f243e78275004e 0x262c0e987cd0f86) (w 0x88459a8499092e 0x262e22a85811646 0x9d436c88bb089d 0x20043fb83b513a6))))) (q (q (q (q (w 0x253c35a4ab186e6 0x2cd6150844f1647 0x1fdc146802704ea 0x10d40a88ab10ffe) (w 0x125c0428803100a 0x87c40387bf0932 0x262c11085830b02 0x28dc504445588aa)) (q (w 0x9724c5c085076a 0x18a422a4a0982d2 0x8bc312436186c2 0x13f42454455845a) (w 0x2c441b346298516 0x2ac656385d2946f 0x2b1e40083730ffd 0x2c72102c15b0409))) (q (q (w 0x28344148b11804e 0x96c59bc69f0cba 0x219c091822b03ba 0x18143fe886110da) (w 0x2ce630486070be2 0x1ff408a8b3704b9 0x8843e3821f03ae 0x1a8447c4b378f16)) (q (w 0x1f1c0e98179142a 0x87c3fe48f98442 0x9c0a888f91677 0x219c24c882910c6) (w 0x160411087c7166e 0x23e63c587e31672 0x14d411284fd0bd1 0x2ce611589e8966f)))) (q (q (q (w 0x22c21b0c36111f1 0x272441a48f98712 0x2cfe4768534967b 0xb725a0c57910ed) (w 0x14144874b4385e2 0x2d1610f8808921f 0x2cf634f865d1679 0x2cf44f44b4784ba)) (q (w 0x2cf61158115010a 0x74c08a8085168d 0x87c11088090fa6 0x175a5a3c79710d2) (w 0x10dc2264b498466 0x15dc2e94b4b896e 0xd845a34b4d8a0a 0x2d1e10e87d486c3))) (q (q (w 0x253c5654b4f82a2 0xbec15286b5116a 0x2d4641b802704ea 0x1e643098885169e) (w 0x225c24a8ad496a7 0x1be432785390a0a 0xed441b82fb0826 0x22145a9888f022e)) (q (w 0x2d4e3cc80850c26 0x19745068b11106d 0x8ac5aac2550d3e 0x2d4e3cc8b531016) (w 0x7743ea821d1015 0x188a5a9cb5303ae 0x5440a583b51152 0x1ddc4de815b02e2))))))) (q (q (q (q (q (q (w 0x1bec34e866b1042 0x2c74010801b0d46 0x97434f8a0d0cba 0x202c04281dd0246) (w 0x974552883696af 0x22145acc1dd0246 0x22942fe85fb1016 0x17525a9c79916a6)) (q (w 0x56c29781ff044a 0x22ec0b982a513c6 0x1b6448186830c92 0x15e419886d30dba) (w 0x21e40138275062a 0x2d444428373106e 0x14e25a8c595169e 0xbec5874b5b961a))) (q (q (w 0x2b8a587c117076a 0xdcc43c8315051a 0x15dc0138b0f110a 0x249444b88370a0a) (w 0x2142c18b51111e 0x75c5a34ae38b2a 0x278c4eb817296a3 0x59a4ebcb4f098e)) (q (w 0x275c4478b5d924a 0x8743ea8837004e 0x9940ff81b902b6 0x2d4457188a50486) (w 0x275e4358b530f32 0xdcc43c831515ed 0x2b8e5ab8275110a 0x7740918aa504b9)))) (q (q (q (w 0xa342bd8af2954b 0x22141b98879062a 0x223c4928897154a 0x1af436e86e915c6) (w 0x77441b80270b7a 0x2d4c2c189d71016 0x275e3f8879910d6 0x21e41b983b51109)) (q (w 0x236c1508335051a 0x10d422787090cde 0x225c5a78275004e 0x160c24b888f106e) (w 0x21430885811366 0x2c9c3a6825695c7 0x221411585c095e7 0x20dc2fc860f114a))) (q (q (w 0x11ec0b4844e8b83 0x1ad446385bd129e 0xa3415086b30d7a 0x22141b988790af6) (w 0x225c13a84351316 0x160c24c8497111e 0x20dc01385c10b02 0x275c44e8ae31016)) (q (w 0x21ac3cc87f11142 0x14143d9416986c2 0x171c3d88431124a 0x14ec29c84b5098e) (w 0x17061158af486c3 0x2c9c1f08b170ead 0x2b8e1f2873893af 0xa7c20881e103a2))))) (q (q (q (q (w 0x192437a85c104b2 0x1b6445a89030d4a 0x9d419886d30dba 0xd6a58bc2fb0456) (w 0xd6e3d489c5087e 0x12d43ce815708e1 0xcc429981d904de 0x1a9445a864f04b2)) (q (w 0x14143ac87510eaa 0x1ec41ad87b30b82 0x1eb4115875d162e 0x1e842f887bb13ae) (w 0x181c3d782fb0c12 0x8c39c435b8afa 0xa9414f81b301d6 0x264410685d70baa))) (q (q (w 0x1a7c34889030d6e 0x15742b585950d36 0x2d46110879c938b 0x2d5e12c8b5383b2) (w 0x8ac091875d138a 0x2b224e2c27505f6 0x2b260f081d10946 0x26444e9844b0822)) (q (w 0x22d44a786fb04b2 0x1d443ab86a50d26 0x9d44e285c10eb2 0x48c3d1875d0f4e) (w 0x159c2b582fb0456 0x27de21f89f6938b 0x10442098ac90a65 0x1bec32782591322)))) (q (q (q (w 0x1d5c3aa86a50d26 0x1ecc2e085050eb2 0x15ac4e287b113ee 0x1d743d3835b0626) (w 0x48c4eb822b0f46 0x1ebc17d85f10f76 0xd6e30487a10c0e 0x1d64349c6a516ad)) (q (w 0x8ac24a87b30b82 0x1ec44e28b168f47 0x1d741ad85850f46 0x1eec09189d7010a) (w 0x1e8430387af0be2 0xd6e3cf87a50c12 0x9624e2c21f0f41 0x1b64352864f166e))) (q (q (w 0x2b9c1b049d78dba 0x8843ce81d9076a 0x1eac3bd812305f6 0x1a4c36e43618f4a) (w 0x1e8c3d882750662 0x1ec2349c3150456 0x275c198827500ee 0x88425a879d03b2)) (q (w 0x1a4c3dd89c30b8e 0x1ebc1b987ad062a 0x1eac04287a506c2 0x4542c185810ef6) (w 0x1eac3bd835b138a 0x6445a8435b8f3e 0x22ec12c844b089e 0x64636e86d90d4a)))))) (q (q (q (q (q (w 0x1eb41b983b50f5d 0xd861988335062a 0x112c4e184b50b8d 0x1b640c888bb0456) (w 0x9d421a811506c2 0x125c3d287b10f66 0x16042c189c50932 0x2141ad87b50c0a)) (q (w 0x6463d5877b0f3e 0xd6e3aa864d08ed 0x1eda349c7a90575 0x5a60b487b90322) (w 0x17520c8c1530c3d 0x1e8e2ca82310a12 0x52c21c83290ad9 0x16541f28b4893af))) (q (q (w 0x191c32a809893ef 0xb9c17285d29593 0x38c07285d695cf 0x265e4cb809881cb) (w 0xc5c1d283dd071d 0xc5c1c5832e962f 0x7341138254966f 0xeb459b838e9693)) (q (w 0x187a59bc3170196 0xafc2094b5183ea 0xcbc163833096af 0xbe41d88408858f) (w 0xb84172841096bf 0x26fc351825696c3 0xb0415f833496c7 0xb8417385388583)))) (q (q (q (w 0x4c00880b496cb 0x2da604c80b496cf 0x2a8a1d2c3a50819 0x140c3614b6b8456) (w 0x140e30f86210c86 0x95a5b6c6a504a9 0x46c2094b6f823a 0x2dce0a5844c96e3)) (q (w 0x1efa5bac21f0fb1 0x1afa5bbc1d703ba 0x2cca35fc88b1092 0x2da599c4e309de) (w 0x28a25bcc0210226 0x2df60ba8b7b8126 0x171a35fcb330d7d 0x20f415d4b3389c6))) (q (q (w 0x2e06091825696ff 0x18825c1c8590575 0x12dc4584b8582ba 0x90c1004b87898a) (w 0x2e2e12181fe9713 0x1c742894b8d82b6 0x2e460b18176971f 0x2e4e0bc813f02ed)) (q (w 0x2e5600d815302f1 0x9725cbc1f50ad9 0x19cc0aa4b998246 0x19ce12185ec82ab) (w 0x15d25cdc21f0f71 0x1dbc49643218642 0x2dca5cec8471032 0xb9c2994b738872))))) (q (q (q (q (w 0x99c1964b9f85c2 0xb942044ba184d6 0x13242d64ba385c2 0x9c1514ba5877a) (w 0x2ea610e87c6974f 0x47e0ed811f04b9 0x2eae3b688171259 0x2eb63bc88231259)) (q (w 0x17525d7c58f11c9 0x2943c6450d8a1a 0x4340db892c9763 0x9542c5858d077a) (w 0x47c2d785b504ba 0x9521dec1dd0a6a 0x95a5d9c1cd045a 0x2ecc496810d045e))) (q (q (w 0x2ede0e98b98976b 0x132c5dcc21d0f79 0x1b0c21c86209777 0x145c2d085e6977b) (w 0x55630d8154977f 0x112a5e0c56708f5 0x3840594bc3886e 0x384077840c978b)) (q (w 0x146628c855281c3 0x2ed25e3c4371649 0x10fc4704bb5823e 0x2eae4218baa91c3) (w 0x2f263a286d70659 0x2f2e3a286d70669 0x15d258bc0cb162d 0x7744d74bcd864a)))) (q (q (q (w 0x248c2d84bcf8b1e 0x23661d988d897a3 0x159c19683ab1161 0x5c13482f502a6) (w 0x114c5e1844b173e 0x193c15082a516e6 0x1d1c35b86d70e0a 0x130c13a85af0e8a)) (q (w 0x1adc3a24bc3804e 0xecc17d85ad054a 0x2f562fe858097a7 0x73c0ef850515c5) (w 0x26dc29d85330812 0x1d2435b864f0df6 0xbec2d687450e8e 0x9c13a8bd295c7))) (q (q (w 0x45c4974bd38986 0x41c06d4bd785f6 0x48449741078192 0x245c5eb4bd98602) (w 0x192436c4bdb975e 0x24d649a840897bb 0x2f7e26581d71439 0xeac5f0cbc90b61)) (q (w 0x4544e44be3862e 0x159c1964be5810a 0x2fa613a8be78896 0x2eba5f5c4d11649) (w 0x2f2e04283c11796 0xab44eb81530c4d 0x12f42b5855d0652 0x2fa45f1832d099e))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c39f827513a6 0xecc2d887450e0a 0x56c0a3816e8653 0x275e040820303f2) (w 0x2fb605a80b70126 0x240c1a986290ba5 0x2f3a314c5790dbe 0x24442994bcf8986)) (q (w 0x174a5f8c5af17df 0x122a5f9c57907c2 0x1d1427e86b714fa 0x29f617d85af17e2) (w 0x2fd645d87470b5d 0x11da5fbcbeb09a2 0x15342198bf989fa 0xa8c13782f108d2))) (q (q (w 0x2fee146857b0542 0xbfc04a815d0a05 0x11ec23b827704e2 0x1c5c15082a314b6) (w 0xa3401386bd0dd2 0x2ffe488853497fb 0x2eec5714c01827a 0x14142bb893507c2)) (q (w 0xbec3f484950fd6 0xecc3ee802717a6 0x184c3f987e70b12 0x17a2601c7610bfa) (w 0x23b42994c058a46 0x16d2603c5d311db 0x91c54249239246 0x29aa542c5a70bfe)))) (q (q (q (w 0x18fa0f4c1e90616 0xfa43124a6b812a 0x28448943e98d86 0xd6431083e89813) (w 0x303618c88b09817 0x269a5e3c4bf178d 0x29840ff820102ca 0x6c04180b6934f)) (q (w 0x18cc4e48836981f 0xbec41b4c118dfe 0x262c4474c138826 0x305624c87b9106e) (w 0x804101823f02cd 0x1ee46088c12982f 0x22741da8117010a 0xa3a608c885182a))) (q (q (w 0x57451846b18d62 0x2e1a518c47b08ee 0x304e22581530296 0x11e423b815f0d61) (w 0x113c4ad894a8d63 0x305650f8b4f10f2 0x21e45f286d51295 0x21460a8a1f1016)) (q (w 0x20dc447843504ea 0x125c24c88970f72 0x1b0a60acc110c1e 0x190a147c28f0d5e) (w 0x37c074803b0c7a 0xc0c29b40e981b6 0x306e239849a9833 0x236c4a58a1f10f1))))) (q (q (q (q (w 0x159c6094c1d810a 0xcd41988acb075a 0x2d1a609c275010a 0x202c5a789e3098e) (w 0x304c36e863317ca 0x20dc13a8c1d0e12 0x304442b88210eee 0x22925a3cc15113a)) (q (w 0x80c121815b14e6 0x28bc5184a738402 0x29a416383ad1463 0xd5c37088b5010a) (w 0x3c2bd83150126 0x29cc04983570dc2 0x20843bb821d0faa 0x15ec60a889d10ae))) (q (q (w 0x225c43c828d062a 0x2d1c4478837092a 0x3e6088a1f0e2a 0x4540ee8b1b02ed) (w 0x2274042800f1016 0x1a0441b8027182a 0x9dc5178bfc801f 0x29a44a582c7075a)) (q (w 0x18cc042857b062a 0x305a163c65b116a 0x15ec1468a5b0126 0x2f944058a1f10f2) (w 0x20dc00789bf0ce2 0x2d1c4478495112e 0x1a7c594400f9822 0x202c31888369043)))) (q (q (q (w 0x2274608800f0c26 0x14bc14f400f982a 0x1b64463864908ee 0xa34519894b0da6) (w 0x29ce13a84350af6 0x622007c00f0f71 0x197405b4189837e 0x70c0e285e8837f)) (q (w 0x2d1e1b788ea9637 0x9645a7c8d30b5d 0x2eba5fec1d90996 0x288e04283c11446) (w 0xea608c64f0d41 0x29b42064007800e 0x305601382a49827 0x304a60ec4311665))) (q (q (w 0x2fb2609c7e706de 0x307e34f865d141a 0x5da507ca0f04b9 0x1f844784c21917e) (w 0x2fe65fc85e69847 0x30961a182d70511 0x27c2613cc1104b9 0x192437c4c2983ba)) (q (w 0x30b62f885829857 0x14ea617c5c30b05 0x2d2586c413161a 0x30c6013817911d2) (w 0x4540e98a3d17c9 0x1f744e3877f0f3e 0x8843de821f0fb2 0x181c2c04a3d8c0e)))))) (q (q (q (q (q (w 0x30d60a381f89867 0x17a261bc09b1279 0x1fcc4e18c398be2 0x2a7411284fd0a0a) (w 0x2a760ee81231632 0x160258cc6710e29 0xcfc2c24c3b8c0a 0x16642ba4c3d88e2)) (q (w 0x308c4e082ba987f 0x27063f0859d0b36 0x2c2620c31b0ae9 0x6fa553c355154e) (w 0x2c320dfc69f004e 0x2c361da82fb023a 0x249a621c0930159 0x11942bf4c458c0a))) (q (q (w 0x171c2b889c10682 0x1f844598379079a 0x28f43f148b38c0e 0x2f943bf48b39166) (w 0x160c3ee879f06fe 0x22aa4e0c6dd0c66 0x2bda51ec315064e 0x287c3f283151382)) (q (w 0x1dfc3ee82751383 0x1fa4303858306fe 0x2c2459c8b30fb2 0x4541978af78daa) (w 0x312604081f8988f 0x181c459867d0fc5 0x312e34189f09167 0x19f2163c2c717c9)))) (q (q (q (w 0xdfc3bf4c4d8c0e 0xf6417880ab0852 0xd5c1a9829f0542 0x1c0438486df0cde) (w 0x10d413a8a330896 0x2ae146857b062a 0x1d843ed87df058d 0xb1c4e3877e858f)) (q (w 0x1fa427187ed0f3e 0x12d43ec87dd0156 0x1f8c3038a1f0fca 0x2ae45985c5189a) (w 0xdfc13a89c10efd 0x12542c187dd0fd2 0x1f8c3ec80ab0fd6 0xcb2055c607189a))) (q (q (w 0x2ac61942c792b6 0x22d437040ab843e 0x22ce18a832f06a6 0x2fca4e0c2210f79) (w 0x19c43a983530ac6 0x30ce23b87150e22 0x113c150816b08f5 0x1b944a786490c9a)) (q (w 0x1c3423b4c4f8dc2 0x3146091825a8e1b 0x7744678b0d0fc5 0x2ac3f3821f0fb2) (w 0x314c5cc877e98a7 0xbec29d87330d4a 0x77405587e70fba 0x2fb2629c21f0fb2))))) (q (q (q (q (w 0x14ec39986330d06 0x48c0ee82fb004e 0x315e352825c98ab 0x26da4e0c4c71381) (w 0x9c29c817708ea 0x12543ee87eb05f6 0x26dc23a87ea98b3 0x9c29c8ad502ee)) (q (w 0x31642c04c5b85f6 0x283435b89c10fd2 0x314c0ee825d0d3e 0x1f6405587e70246) (w 0x1f9c0918c27043e 0x87c3ec81dd0156 0x94077892c9383 0xd5c5288353036e))) (q (q (w 0xa3412c8539136e 0x1a9435b864f0af6 0x1bdc37c87eb0dbe 0x104c24a86f30dfe) (w 0x13341da811d0fd2 0x8843de84c70976 0x1f743f282fb062a 0x160c46783770fc6)) (q (w 0x314c4e0877f0b02 0x1f9c3b087db0fbe 0x87c3ec81dd0156 0x27062638534899b) (w 0x96a629c2fb0a71 0x8942088c5d923e 0x317e2f385e907b2 0x11da386c70d0a71)))) (q (q (q (w 0x13343cf4c61851a 0x313e21a8c4e899b 0x231c1d186d31479 0x13f429e84770b8e) (w 0xf6453685990bce 0xa3418a8c4f06a6 0xddc3cf87e50af6 0x13343f685810b06)) (q (w 0x9d421a84470156 0x318c49387e898c7 0x1f8a631c4cd0fda 0x1faa631cc63119e) (w 0x13343f68c631556 0x1d346284c638fba 0xd542b1898298cb 0x2e0434d86df1206))) (q (q (w 0x31a6463847698cf 0x1fa2228c56708a1 0x1f7401381d30c5a 0x48c2c0879f0932) (w 0x2ac11087bd0fce 0x13343f68c630efe 0x2aba266c21f0fb2 0x7743cf462d8602)) (q (w 0x1dfc60487e2955f 0x318e22185749813 0xd4c635c56708ed 0x1d5c3aa86710c9a) (w 0x1f94536899b051a 0x266e3f985050fce 0x943578293136d 0x2db43ac4c6d8d86))))))) (q (q (q (q (q (q (w 0x641514b6d83ba 0x2841b480c50516 0x314412d877f020a 0x1ccc39586a50d6e) (w 0x29b43ee82fb18a6 0x1fcc3f385d907b2 0x9cc14f4c6f83ba 0x31c61f08ac30e72)) (q (w 0x1f9c10f811d0fb1 0x31b46384c738156 0x13141c583e107ca 0x1bec29d84130822) (w 0x1a8435186b70c9e 0xbec639825b0d3e 0x141428485010fba 0x1f6c3ef8b6d18de))) (q (q (w 0x2ac3f987e70ec2 0x18143f681dd0be2 0x131610f87d9099a 0x31441ec8a870efd) (w 0x1ccc48186a50bb2 0x15dc4cd8c530e4e 0x1fac14b87dd0a0a 0x77426287e9092a)) (q (w 0x16143f987ed0fce 0x2ac10f87d90c0a 0xd02262c4cd0be2 0x13143cf4b6d8636) (w 0x10441288538898b 0x1d5c3aa86fb0c9e 0x7845ad841084a3 0x48c6044b5b824a)))) (q (q (q (w 0x1bec3f2841116be 0x314c3868731051a 0x1584496879f03ba 0x174c2c8859316b6) (w 0x1d843ed87df04a2 0x141417d822d045e 0x94623982970aee 0x1dfc54eca9d0f3d)) (q (w 0x2d1c1b487e30142 0xa5c12883d914da 0x18143f687e708e6 0x87c3ec84c50156) (w 0x94626685f10fe6 0x12dc2528b730305 0x31c43428437178e 0x9720c1c2fb0c86))) (q (q (w 0x253c35b8183024a 0x1ccc394872b0d4a 0x172c2e88c530e4e 0x8bc3b087db0fbe) (w 0x1bfa0c1c1dd045a 0xbec639841118ae 0x1fa43cf818303ba 0x161412887eb092a)) (q (w 0x2ac3f386050fda 0x13342f887f3098a 0x60e3ee821f0fb2 0x1adc37d832b016d) (w 0x1ccc39587310c66 0x9d456a87e884a3 0x1fac12d89f50d42 0x94429c85050ba2))))) (q (q (q (q (w 0xbec09181e10046 0x946615829e8047 0x2b0c1d882710826 0x141428485010e72) (w 0xcae17d83e507c2 0xa7c29c81d10e71 0x96a25bc6490c9e 0x14e2262c22d03a2)) (q (w 0x1adc39585cb955e 0x1a842628739053e 0xbec1f283e1096e 0x1f7c3ed87610656) (w 0x11dc46386b28657 0x2a7419544b7853e 0x1dfc091857d0046 0x1f8c10f87d906ee))) (q (q (w 0x60c53687dd06de 0x18143f685f10fe6 0x8e05587e7099a 0x1fb410f8a9d0fb1) (w 0x2ac3f384cd0c0a 0x308c2db83208657 0xcac3f5843f08d2 0x8c13782750fd2)) (q (w 0xdbc3bf87dd0fc6 0x2ac2f88a6d06ee 0x8e26681830afa 0x1f8a0c1c31506a5) (w 0x27643cf432b84ea 0x131620886ff0d4a 0x131626282fb0fb9 0x13122dbc9150659)))) (q (q (q (w 0x1fb43f38023023a 0x2ac10f87d90c0a 0xa1c2344023899a 0x131619c85748157) (w 0x89404988f70bb1 0x2a2a266c1ff0406 0x23de1b48a470202 0x2456568856108ed)) (q (w 0xd624fac2fb0821 0xa5c47b4a479632 0x160c51085fd1517 0x2fca54ec3770fc2) (w 0x14142c482a3158a 0x643f387f305f6 0x160c06286130bfa 0x2abe14680230fe2))) (q (q (w 0x9c40058a310f3d 0x22d45288a2d065a 0x1acc35a86df118e 0x15ec3b087db0fbe) (w 0xecc18a87dd051a 0x28c601187f10fc6 0x22cc562cb8914d9 0xa8c00c80bf0102)) (q (w 0x1f8c17d83b31462 0x2abc1bf837d0fce 0xa342bd80230fe2 0x11cc54e87e50fba) (w 0x2abc0968956955f 0x2fac5dc4aaf8fc2 0x2d7e01187f116b7 0x962604c5fd0b05)))))) (q (q (q (q (q (w 0x1d2c352866d01d2 0x20408e83bb0b6a 0x11340a3800d03f2 0x1d843ef844b17d6) (w 0x308e2828c00801b 0x51c62bc08f03f1 0x1f6459487ec98db 0x160c309860f18df)) (q (w 0x17f46374c7186f2 0x16c42c487f30bf2 0x1fc463887e70776 0x1a7c33d88d10046) (w 0x2bfc3f44c6f941a 0x24b417f87dc98e3 0x174c116822f0716 0x15dc2828ad10a72))) (q (q (w 0x130c3f48aff0fd6 0x16c425a82cd0972 0x1f6c3ef8589027a 0x77401187f10ec2) (w 0x234434d89030fb2 0x31ce350864f0d3a 0x28343cf81dd18b1 0x1a84327869f0d6e)) (q (w 0x2fcc47a835898b3 0x2843f28a6d051a 0x1fcc2bb85050126 0x23d620085fd155e) (w 0x8e2062c1050189 0x80a63ac3e107c6 0x16b43f84c778126 0x11dc49680230942)))) (q (q (q (w 0x100c17982fd0fde 0xa8c2b1856707c6 0x1924528835706b2 0x197c36f88c711a2) (w 0x48c05a86590cb6 0x15ec3b087db0fbe 0x2d7a63cc027051a 0x10d432d8c7b929e)) (q (w 0xbec3f689b30fd2 0x31f60af8c790fb2 0x101c1ac8c7b0dc1 0x1fa421a8c7d016a) (w 0x15ec17d87ed1366 0x31e43ec8027051a 0x10142d8440782be 0xd5c1ac80b50ac6))) (q (q (w 0x1ad436f863311a2 0x101c15186b30d7a 0xa342bd80230fe2 0xcaa202c7ef004e) (w 0x26cc30887e9119e 0x160424c88aa8657 0x1c1c2da4407919e 0x7e40a3844d18f3)) (q (w 0x276609189d898f7 0x80263ec0a51225 0x55c0fc45e38bc6 0x132c3f487bd0122) (w 0x121c1014c7f8986 0x932641c2971903 0xfcc10082030386 0x2841f9cc8306d2))))) (q (q (q (q (w 0x194c04b4c838fca 0x12f426786c301da 0x4f452883591306 0x1c4446886710ea6) (w 0x1c462c4870f0e2a 0x1cfc36f8b7b06b1 0xa342c4857b0b62 0x10d4388847b0776)) (q (w 0x29b43ee87e9051a 0x1f7c2fc84990fe6 0x2a401187f10fb6 0x1f942bd85850fce) (w 0x24c00c80c48e23 0x1bec1ab82a30826 0x1d143a486df0d6e 0x1bec57440c58e7e))) (q (q (w 0x1f641dd85b10e92 0x1fc43ee82fb11ea 0x23d63f687e70046 0x2ba60118c7f0fe1) (w 0x2ba41dd80c50b69 0xbec2bd80230fe2 0x1b8c1a940c5851a 0x4441f1840f0dc7)) (q (w 0x943868507125a 0xa8c138879f03ba 0x1f8c51883b3053e 0x1f7c17d828d018a) (w 0x8c3f887610fb6 0x1fcc2fe87d90af6 0x28c61dd85b4818b 0x1f72574c72911a2)))) (q (q (q (w 0x16242c5858d018a 0x1fc447a85610ac6 0x1c443f687e70046 0x2ba429d40c58fca) (w 0x17f43ec81dd0e23 0x1fc426185890fe6 0xe9c54848f58046 0x27d420480e3076e)) (q (w 0x17f43f98a6d1306 0x240c32786fb0fb2 0x1d1c3a481af03ba 0x16bc5f88a1d0e7e) (w 0x1fc43b087db0fbe 0x1f9c17d87e50046 0x16b448b840881c7 0x130c47a80e295d3))) (q (q (w 0x1f743f4879f05f6 0x1fac24b84950fda 0x1f9c01187f1018a 0x320454e40c58b0a) (w 0x2843f085fd11ee 0x77447a8a1c953b 0x1fa43cf82fb0986 0x125c24a87ed0fba)) (q (w 0xda247ac0230fe2 0xa5c1b4c0a10bc6 0x23d4011852d0c32 0x16140628a9d0fb2) (w 0x17e454545e38fce 0x1f6447a85e30fda 0x161406280a1153a 0xcb2062c7e70fc2)))))))) (q (q (q (q (q (q (q (w 0x1b7c36b86fb14f6 0x16c439f87450e92 0x1fcc53685890af2 0x1f9418a87e70766) (w 0x2a2e14682a28bc7 0x10fc23484b514f9 0x29f617d8a8b0fd6 0x296c2bd8a550fd5)) (q (w 0x2fc2e5809309fa 0x41453e80190536 0xcb4209808104de 0x193c37d8a3d145a) (w 0x1d2436f86b70dae 0x16c439f87450e8e 0x1f7417d83150766 0x77456a87468537))) (q (q (w 0x11a425a879f0b6a 0xf8c04b45cb887e 0x1fac146835306ae 0x9c436186530b96) (w 0x23cc51e832d04de 0xecc3ed87df0dae 0x172e3ee82fb062a 0x1c3614685070e19)) (q (w 0x10fc24584fd18a5 0x192c378870d0fd6 0xf8c09287e9055a 0x102420984c30992) (w 0x1d1437b872b0b6a 0x15842c5858d0b96 0x1fb417d829b0ab2 0x1f6c3ef85e30bf2)))) (q (q (q (w 0x1f742be80a90ec2 0xecc1bb87e5052a 0x1f9c062837d0fc6 0x18a214dc0230fe2) (w 0x22d43f58a3d087e 0x24d437986f50a0a 0x16242bc82fb0812 0x18443f98a6d0fda)) (q (w 0xc5414d87d90bfa 0x1f743f287e30766 0x3141bb857d06fa 0x31601187f10fce) (w 0x2f8c2298c6d0fc5 0x24b418c83530532 0x1c145418a4f045e 0xbfc17a86df1206))) (q (q (w 0x1cfc3a285090a02 0x77409e8c01143a 0x12543f4879f0986 0x16243b087db0fbe) (w 0x16143ee80230fe2 0x1f6430787ed06fe 0x17ec3f985790c26 0x240423e429b818a)) (q (w 0x1414116815f15a2 0x2a2c56785388b97 0xd6a314c02505fe 0x2a0c56f85d30ace) (w 0x12e42e584c90c52 0x14143cf81dd1802 0x15e414d87eb051a 0x16243b087db0fbe))))) (q (q (q (q (w 0x8c3f885fb0fe6 0x1f6430787ed0fba 0x161464180c50c26 0x31430985fb06fe) (w 0x29412783f2818b 0x8c127852d0c32 0x30a214dc57d0b92 0x1a7c6398a0d028e)) (q (w 0x3143bf81dd04aa 0xedc006435b849e 0x14d449189950a0e 0x193c3f484c3086a) (w 0x1a743508c59129e 0x1fac3cf81dd04ba 0x17ec3f3812311ea 0x3143bf829b0fe6))) (q (q (w 0x1612006c0230fe2 0x2a943cf429b86e6 0xfce1b787dd0fc6 0x1612386c64f18b5) (w 0x34062877f07e6 0x12e41d58bb487e7 0x162409e85b1174a 0xfcc14d87e69203)) (q (w 0x73c561400d801a 0x1fa413884b90e1a 0x2f4c20482a515c6 0x300c3ee82fb004e) (w 0x16243b087db0fbe 0x1d1c1d985fd0fe6 0x1d1435b874b0d06 0x1fc43a486fb17b2)))) (q (q (q (w 0xa6e30987e70046 0x28721f9c271053d 0xa6c3cf470d8986 0x1624062877f0b62) (w 0x1f9c1d985fd0fe6 0x1f9400687d90c26 0x2b8a14dc0230fe2 0x1d843f484c30776)) (q (w 0x1f743f887f30b12 0x19bc1524a3d8f3e 0x174c1a0875704de 0x23ac51b83d90722) (w 0x1fac14b85050aee 0x1e7c0138a3d092a 0x1fc42c480c50efe 0x1f7417d831b0046))) (q (q (w 0x17f43f9836f0b0a 0x343ec86130fce 0x2f74152400d8fca 0x3414d87e2947b) (w 0x8bc179892c801b 0x10445d9811f0a16 0x1bdc1c485d3149e 0x28dc1ec89030d3e)) (q (w 0xc6c47586590cba 0xca404987e3016a 0x1fa42bb88f7004e 0x12643f582970f3e) (w 0x1f6c3ef858511ea 0x48c3f287e10ec2 0x3143bf860f0fce 0x1fcc2c486110fb2)))))) (q (q (q (q (q (w 0x1fc400687ed0bf2 0x2da214dc7dd0046 0x1154329879f004e 0x1bec12e841300c6) (w 0x1d2c3a486a50c66 0xecc46c85b1045e 0x1f7c14d836f0fc6 0x1f9c09187e50ec2)) (q (w 0x1f64062877f0c1e 0x17e43f985890c22 0x8c3f8800d0fda 0x2eec3f8400d8fba) (w 0x45c471429b8046 0x29f648b85b08713 0x1fc43f985891826 0x26e405a4a9d8046))) (q (q (w 0x2b8e0918aa584ae 0x123424784430a51 0x1fb42bc899b0fd6 0x17f4308823f0fe6) (w 0x8940498ae30fb2 0x341a581ff0406 0x3143bf80270802 0x1414558499b8f3e)) (q (w 0x1fcc53687ed0b12 0x8c3f885fd0c22 0xa544cd4ab18802 0x266e006834b0fba) (w 0x18cc12b8a630169 0x12f44964a638d4a 0x293c09e822d045e 0x12643f98a6d0fd2)))) (q (q (q (w 0xbf417987ed0bf2 0x1d6415189b714a2 0x298c35e86e90e96 0x1f6c3ef8027051a) (w 0x1e7c200834b0ec2 0x15ec062877f0246 0x8c3f888f50fd6 0x2ac247ac7dd001a)) (q (w 0x1fcc2bc834b051a 0x240c52749b78bfa 0x7fc38082251563 0x13f4248843316be) (w 0x12543f484c3180e 0x9c17d89b70fd6 0x16242bc87dd052a 0x18443f98a6d0fda))) (q (q (w 0x1fc447a87d90bfa 0xd2c062877f0046 0x266c3cf8401001a 0x246648c85b091eb) (w 0x1fcc53681230b12 0x1fc430885f90fb2 0xd2c062877f0046 0x2ed24cdc401001a)) (q (w 0x1a7c2e9813d0942 0x196c32e890311a2 0x2da571c5890cb2 0x1f7c0918ae3165a) (w 0x3143bf87610fb6 0xf842bc80230fe2 0xecc51c4ae3801a 0x2543164a39862a))))) (q (q (q (q (w 0x2c420885090a02 0x240c31986fb0ba6 0x15e439f874b0e92 0xa6c09e462d87c2) (w 0x1d843ed87df0c5a 0x18443f680c50efe 0x342c48ae30fb2 0x24b2316c0230fe2)) (q (w 0x174c596c5090a02 0xa6c09e873f1206 0x1f7c3168121021e 0x3143bf87610fb6) (w 0x15e401187f10b12 0x18443f6800d07c2 0x104a087cae30fb2 0x1fc41dd89230a5e))) (q (q (w 0x97435186fb0046 0x28bc23c412183ba 0x51c638462d8af6 0x14d40b884b50986) (w 0x1fac571c0230fe2 0x2dc00d81210c5a 0x231c32e8a0d0c9e 0x97434d869f0d42)) (q (w 0x1fb43ec81dd0246 0x43c3f985f90bfa 0x3143bf87610fbe 0x43e47a815b001a) (w 0x1034090c1d118e9 0x1f7c091825704ba 0x34062877f0ec2 0x972316c99b0fda)))) (q (q (q (w 0x16ba090c2570242 0x1e7a5afc4b90b16 0x29f4204410f821e 0x341ed858d05f6) (w 0x1fc41d3899b0fda 0x1f625b4c7dd0046 0x16d43f84ba58bfa 0x48c5d24bb58046)) (q (w 0x1bec204841314da 0x132417c8bb50e92 0x1fc41db899b0fda 0xd2c062877f0046) (w 0x18b2536c401001a 0x1a9437d825d03c2 0x1dfc091874b0e92 0x18b64cd87ed018a))) (q (q (w 0x11e43f58ae30f3d 0x1a844638a0d0c9e 0x14c4090869b0d3e 0x104c20683010a5e) (w 0x56c00687610fbe 0x3143bf812311ea 0x15642da899b0fda 0x1fc431685b10ac2)) (q (w 0x2541aa45318046 0x9740f086f10242 0x1bcc37f86df0d4a 0x15642b1858d0a62) (w 0x1fb431685b10b6a 0x1d843ed87df1336 0x8c3f88a6d001a 0xeec062877f0246))))))) (q (q (q (q (w 0x24b2090c0230fe2 0x1312298c22d045e 0x122c5778469095e 0x1fa424a843f0b0a) (w 0x1fac07184b50986 0x1f7414a8027136e 0xd2c062877f0f3e 0x162430887ed0802)) (q (w 0x17f43f980230fe2 0x3600681210fb2 0x43c00680850fc5 0x2da453680c50efe) (w 0x14141468ade801b 0x38e18c83e70af2 0x43e0ee80270b79 0x7fc0ad8c6f02ed))) (q (q (w 0x774013835b044a 0x1fb4062877f0f3e 0x1fcc30987d90c1e 0x1f7400687e70bf6) (w 0x56c61089008243 0x8942de81ff0e96 0x1f7c0ee802706b6 0x3143bf87610fb6)) (q (w 0x183c3f685fb0fe6 0x343f386130fb2 0x4843f180230fe2 0x8e2006c7dd0f3e) (w 0x97412a81b5021a 0x802062c177023e 0x1f9a086c5eb06be 0xcd43f283b306e6)))) (q (q (q (w 0x48601187f11296 0x1d1422585610b59 0x22ac36c86d71176 0x130c22383270766) (w 0x286c2da41b584ea 0xd6e3248a8a8473 0x13162f685a307f5 0x151c2f680ff12e5)) (q (w 0x3122a3c243133e 0x8e2062c6a50d06 0x55c3de862d83ae 0xbec1d9879f03f2) (w 0x1f9418a81b50fd2 0x1f7446787e306ee 0x342c1837f0fce 0x2c32378c0230fe2))) (q (w 0x2e455787d903ba 0x24943f5879f0de2 0x1f9418a81b50fd2 0x1f7446787e306ee) (w 0x1fc42c1837f0fce 0x378c00d0046 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994135250518020),(3,9887797121270665052173),(6,141303955800122),(7,9298280537558256099353),(17,139104932544570),(20,9740205143287027277828),(21,9740205152083120300036),(35,14942214005766452543494),(50,126940162754778232313184264),(59,139104127623397),(70,120960776315033),(75,152834129723415),(76,152837887868951),(79,8302007728899599098009),(85,8707908163813708038348),(98,71947021048606925044518542973775970310),(112,1585320401322631191),(113,38387896287281850276831305),(114,14093884496544901898271),(116,3166831055063889969479783024677028596887371780),(121,126940679326662691903455254),(122,1319071),(131,10478164997470417002516),(134,9445881521097787760830),(135,15975389314726901391385),(143,1441187617638129681),(144,841874490353054241851974303764),(148,1013423177534283929),(156,123158188531864),(158,208915733127276),(162,1022569604466520189188582965283),(170,30225580658762185879633924),(176,1324083581899038754),(177,1324114368627269666),(180,8117522257818525302908),(193,12618104422856248696902),(196,128654404575399),(197,128655344099495),(200,118780688316700323622436870),(218,3772837705444913127234975637774394),(222,1080995317913796785),(223,11843138480636466241556),(224,16040427691),(241,1085480771773636766),(244,9445818464105129156753),(258,12751003671),(284,4612194984565083340848),(296,1589814653826416708),(319,11953868503918762827780),(320,11953940561512800755716),(321,11953940565911115702276),(327,262470492332633250670297276482),(328,179227241021511),(329,179227241136199),(330,1753287),(331,1884359),(333,9187347845697604788282),(342,15053020595190753755202),(352,1531270607986597908),(355,1607835650211070020),(360,128452353245149422426816524),(364,1121523316177928356),(385,12396644407632368042000),(386,12396716465226405969936),(387,12396716473473078755344),(391,131956429430988),(392,123159329734800),(400,137454121869527),(404,20771662138204163540983990606809604102),(405,616566984466032124407656783930),(429,15680196381248863150088),(432,102767882123120040154038292),(436,9482774990553374834841),(452,1585335794821480473),(455,124826092304153396034289690),(466,12986944728738533384224),(478,34714767659307675080410635846483564718424234074118),(500,65798935962006227264636643665237901318),(502,12913288357932669026334),(505,12101446962307425443910),(509,1008928926708973726),(510,1144037465621479582),(511,1144036915530088606),(514,30906640230375134618493438315968274454),(515,6896653165806206498250657423310906),(536,140754468954238),(552,13134568224771864559652),(554,119688341966159519812812806),(594,124826092376219787239112746),(603,292187098531859823111512309828),(610,633902378396452638231413375134),(614,50175107518487068454608978),(629,9335119983066211524720),(632,1139538264443338925),(641,153826074712315707139986416394822559514628),(646,115457101795695841316945967),(648,13503584177088541573166),(649,13503584176538450182190),(652,77380144848958513820860591),(659,1080995317913796782),(660,1144046262788374702),(661,1144045712696983726),(664,21103644591356310488466182758950109190),(675,77380661380309476179452081),(687,1720444882952634419),(694,15237560108916392214578),(731,1589821251701588036),(734,1950085029682159624),(736,14093884491596093202491),(741,2576168112700828883329844200726569),(748,1720444884026638398),(749,1477220814650114065),(753,628941247698915800686099243066),(781,1751936541212590084),(782,14352044320389790793794),(783,1769950939722072068),(784,1787965338231554052),(785,386576056485764172289083108724077131513860),(786,14610172612439680614406),(787,1842008533760000004),(788,279807698138956476916651335697),(789,14351918195407746891782),(790,37783101313557162728202281),(791,139647976980564),(792,4169347006763221983257),(793,3547417),(796,3350793),(798,3219725),(799,193138595101796557928003584004),(800,1062181872851422762905802776584),(801,14462598659850004201478),(802,126035018123768025208995866),(803,14794640053176776130566),(804,3481929),(805,15089787958356128956422),(806,3481959),(807,3481969),(809,3252503),(811,9445881521098324631742),(814,3449113),(816,3121433),(817,120960776315090),(818,3186971),(820,3350811),(821,3416349),(822,3547421),(823,3514697),(824,3514711),(825,1153061708313116865),(826,3252519),(830,140754200305877),(831,139105067114622),(833,3547433),(834,3219755),(837,3416365),(838,3481901),(839,3547437),(840,3383611),(841,128657491853352),(843,3350847),(844,141303285129407),(850,3547457),(851,3187055),(853,3252549),(855,3252551),(856,3991994022093142498183660141172383771250524166),(859,3449161),(860,14499618272979467206722),(861,3285329),(863,9335119983066211024996),(864,1130522268021588116),(865,14610298737421724516418),(866,208915598884961),(867,1080989263283986472),(871,1067470223769706644),(874,2793753),(875,3449173),(877,187475122028636),(879,3383639),(881,13023932792477858807878),(883,140200283291802),(885,137454725931218),(886,9408965507256858501290),(888,9187316302358271328314),(893,3514721),(894,10478313637151122866196),(897,1878069771338817572),(898,3449189),(899,3121509),(902,4612235519711112724528),(904,4612194984565418885168),(905,130307765665957),(908,10920927381589718278152),(909,1153058409979633880),(912,1139547611097522392),(918,2398292919958219423752),(919,13577312604387119996973),(922,114861087508179586625798180),(923,13134590743870720811049),(924,30830781559934586322026502),(925,1337631218984419376),(926,13577312604387119833129),(928,14429765785),(929,4169401056556357066777),(934,3137857),(935,139104932790465),(977,14093884494345543311407),(1040,1891573970264989721),(1107,1585320401255981088),(1108,1585329197751574560),(1110,208915598770235),(1111,1135036313546424524),(1112,262470492037476332791580901380),(1113,35666780080896418228256788),(1114,3416405),(1115,2793793),(1116,1711436586065731685),(1117,3481957),(1118,3166831055063687135480226230592248869193646086),(1119,2629929),(1120,15302230164),(1121,1360021),(1122,1884309),(1123,3383655),(1124,2941285),(1125,1126028565139980498),(1126,1360025),(1127,140754200207513),(1128,3416445),(1129,3121473),(1130,4612235508163824566304),(1131,209461327675424),(1132,37783433305407044301864985),(1133,3514709),(1134,1121515614495227976),(1135,1445706063625732116),(1136,1085495069049135277),(1137,1585335794821480480),(1138,208915598884949),(1139,120960776315028),(1140,2433305),(1141,999917878962200774),(1142,1724940787072729168),(1143,137454121869525),(1144,1139541013222342862),(1145,3449175),(1147,76775054659769705311027350),(1148,542249776619250733435481800708),(1149,16779067605),(1150,12987079838376689066016),(1151,516119),(1153,3383679),(1154,1441205211435089968),(1155,1585320401457291329),(1156,972895731106496665),(1157,1556633),(1158,1253439),(1159,314473646569925403548094021680),(1160,3121521),(1161,972895731307823254),(1162,7748766872050815147557787460485182),(1163,3121505),(1164,4612235510914550038560),(1165,136904768659609),(1166,636376444422170651739676778644),(1167,2892097),(1168,1445708813008863264),(1169,4612172457769041264672),(1170,140754200355045),(1171,140754200436965),(1172,1153058409979617496),(1173,972894631594459205),(1174,2150158270771006118235229424582662),(1175,12987070831176964505632),(1176,140754200223957),(1177,3137889),(1178,314473646569911886701293961296),(1179,1343641),(1180,15436603542),(1181,15436406934),(1182,1884310),(1183,1724914395571945504),(1184,1153058409308528856),(1185,1157541660923265108),(1186,117108324352148),(1187,1535780805421957152),(1188,14295449750),(1189,1531271707766587412),(1190,292182262238213496642069905476),(1191,3416421),(1192,1607847196761096240),(1193,279804977834438361972730044452),(1194,37783433354926297895436300),(1195,113260503416976),(1196,1153054011328946352),(1197,2924885),(1198,1153061709118554305),(1199,1603338098971279396),(1200,1607853794636169308),(1201,208915598639187),(1202,208915598639163),(1203,118761551593620),(1204,1711437685778587693),(1205,12544200348022356475909),(1206,9445881522748665946302),(1207,1153061709319864540),(1208,1153060609606656197),(1209,17114062998),(1210,1153060609605869661),(1211,1062977070912282820),(1212,12953542806),(1213,3137917),(1214,1585320401323032601),(1215,1441256888481480736),(1216,17114292374),(1217,14093884496543493054526),(1218,9408979025751650787518),(1219,1607847196626649136),(1220,13577375657532561612880),(1221,3726679198787327827993),(1222,3121493),(1223,1715907196317204512),(1224,11585127269531094761514),(1225,12618104422856248696854),(1226,13577312604388260847633),(1227,25994340245071138465562628),(1228,1603340847884836900),(1230,1139543212782469326),(1231,1085480772847411358),(1232,77380661366798129219289281),(1233,1085496718383685828),(1234,990912329042010308),(1235,1040444776573509776),(1236,1085496718383702214),(1237,9408979020804519690448),(1238,120960574963908),(1239,37783433354953237272592409),(1240,136905372795073),(1241,136905372770497),(1242,14021128846213328445476),(1244,2629913),(1245,1265547233580154912),(1246,6124611792837776973844),(1247,3514649),(1248,13577312605488040771629),(1249,139105066270805),(1250,16979066920),(1251,140754200305817),(1252,10330505466592283009044),(1253,1144031961552691283),(1254,10330613570576129925140),(1255,140754200223897),(1256,14429962393),(1257,12544240884268099248148),(1258,12544240881519320178708),(1259,10921148057971190833160),(1260,11806425167262682259481),(1261,107606942186582415216246804),(1262,139103522553920),(1263,12544240887016878317588),(1264,10330613566177009647636),(1265,13134568224771998818340),(1266,279796514172965306069961351188),(1267,13134568225872584286281),(1268,175926223028249),(1269,1761446),(1270,267425576998903236601678430228),(1271,12987016787981905764384),(1272,10920801280799883427865),(1273,2695489),(1274,12987016787982039982112),(1275,14093884494344469569567),(1276,1337604827618082848),(1277,19647332181198188591710216),(1278,9482770507296993689696),(1279,1228863),(1280,34155733455309678701953072),(1281,3579082725450198679584),(1282,4169401056556357263408),(1283,1715930838434857028),(1284,11806208963692498034720),(1285,87971199090824),(1286,3449129),(1287,2398292924906760044552),(1288,139104932921537),(1289,1950094376940470304),(1290,3481897),(1291,108203214751035350118375462),(1292,1261042532427702280),(1294,4612235519711582486576),(1295,140754200305879),(1296,136904298913985),(1297,562996688168902681),(1298,37783433354950489835978772),(1299,1531274456545517588),(1300,1228839),(1301,1531291499445788692),(1302,12544348973407935283220),(1303,31133492715770148257054724),(1304,208915598770273),(1305,32644723813298474989461524),(1306,4612172462718655553572),(1307,76775054668777454925660358),(1308,4612235510914080219156),(1309,12101501001654192971784),(1310,1535771458297954312),(1311,2398292919958219440136),(1312,208915598680123),(1313,2941225),(1314,3121511),(1315,13245293721362373328918),(1316,31133308234820811571667012),(1317,1153061709118554299),(1318,12618253054838091432006),(1319,14093884498194169839678),(1320,12618104424505784590406),(1321,140203706269883),(1322,1071984270167023814),(1323,13577312604388260913200),(1324,1080989263283986477),(1325,12618104419007823659030),(1326,14021056788618216644676),(1327,140201558532240),(1328,113262651236496),(1329,15975628001106890792968),(1330,12618253054838561235026),(1331,995415928669397190),(1332,1531274456680013844),(1333,14456936645532034035208933836733857796),(1335,138553297895631),(1336,208915733127260),(1337,34155954888303855178162196),(1338,1153045214162182304),(1339,1657456062095818800),(1340,9445881521098995851454),(1341,58492968690803916469930165103328043077),(1342,194072191909980),(1343,881516070392514679996881862677),(1344,13134568224772871331913),(1345,21103644603738431038246131263311314950),(1346,1148550411903049915),(1347,999917878962077849),(1348,4612235508165166907412),(1349,12101528030949210136584),(1350,1531332181376016466),(1351,1761470),(1352,33615953909756450065076478832108030424091254308870),(1353,12101519022649973981192),(1354,12961311744027297408778765592730583044),(1355,14021056788618216644628),(1356,13208400242012121243686),(1357,108203546859990918712041510),(1358,5152348601174941151775706705248288),(1359,1153061709117382719),(1360,99136086609449551411879961),(1361,1441187619047579689),(1362,2398355970353002627080),(1363,292182262238213470250569220116),(1364,139103254085676),(1365,140754200436967),(1366,139104932995303),(1368,15237582630764162039870),(1369,2695449),(1370,279803768023152512159233417241),(1371,107598567364772951415431204),(1372,1053962173263904832),(1373,1157564209166270528),(1374,11068532857727250366481),(1375,10920657160113913798661),(1376,10330613552982870097937),(1377,21103644608692609047026881621257224198),(1378,67707741974179774202634298),(1379,9187455935386055524416),(1380,25994783020972103023329286),(1381,107606942186582415551791124),(1382,13208400238163696074790),(1383,3023177),(1384,14093884496544566927422),(1385,1531277205324840985),(1386,1052319159613538030652645515312),(1387,16779067607),(1388,38387896287281848531796016),(1389,4685981958109330366512),(1390,123314344747336099095494722),(1391,314473646569911885051556675654),(1392,11678310503),(1394,139098421985304),(1395,1720444884832141391),(1396,37783433354953239219109968),(1397,977398781111894113),(1398,21103644608692609157716357112402395142),(1399,76775645036654204836135110),(1400,90673421386678266010828821),(1401,38386973832963681820303392),(1402,14093884491596093177915),(1403,1535745066797285396),(1404,10330613577174810304534),(1405,1445708812404801561),(1406,15436406807),(1407,1121526065091354788),(1408,16980410533),(1409,16980410516),(1410,16980410519),(1411,8412679162495584509989),(1412,14093884482798926413883),(1413,1884375),(1414,34156139337729093447196720),(1415,34156213124705388285263897),(1416,10921733539667114270745),(1417,1761343),(1418,1884183),(1419,124826276897697671475273787),(1420,2941271),(1421,1153061709118038183),(1422,10921733525922749030408),(1423,1042365159893931027643347705876),(1424,1080995318115123374),(1425,2924873),(1426,13134568224772871004201),(1427,14093884482798926438459),(1428,1441214007527940121),(1429,1531277205459083289),(1430,21103786620220644551435978661649580038),(1431,1535786853340037156),(1432,71780887918210702827416759064143659014),(1433,9445872513900143747292),(1434,30528992835909094002163720),(1435,124834135210669772806512660),(1436,1441221704109482009),(1437,139102448681024),(1438,74958086671943437472047129),(1439,1724940787072729136),(1440,136353804181623),(1441,8707854107422026203217),(1442,16980574272),(1443,1121518367436087494),(1444,1441187618846269481),(1445,1603343596932341796),(1446,14093884496544566927454),(1447,176480005865580),(1448,14499438111950129643524),(1449,1139472832494182440),(1450,76166901721019981836394521),(1451,12986944727638082101280),(1452,623959260669640768609394696217),(1453,881471645504738962491144880169),(1454,1153058409173860519),(1455,208915598811243),(1456,193520556695584),(1457,154485746286624),(1458,202317723459632),(1459,153933775577095),(1461,11806488200064876781609),(1462,990910679707459780),(1463,175928370536510),(1464,1585320401323032593),(1465,1603340847750127651),(1466,139100703686714),(1467,864785694038827049),(1468,1261030437329993745),(1469,319511),(1470,1333088032106143752),(1471,1053962173800874068),(1472,1441205211435089945),(1473,1135035763589218428),(1474,119989687923291247769337860),(1475,2292182186669900681325678885388292),(1476,17114341526),(1477,17114341542),(1478,17114341415),(1479,14462814868371346866222),(1480,732949363068038787095003938824),(1481,1333091880732483592),(1482,10920927381589449711621),(1483,124826092412243085021896739),(1484,1441205211434975257),(1485,12953026600),(1486,564532698138107373520033136656),(1487,202317723697231),(1488,186923151433795),(1489,193520556802127),(1491,12101424440460527869977),(1492,116561185243180),(1493,554629177676250378731163729936),(1494,5152044032257279188555372718964752),(1495,208915598581819),(1496,83573017853976),(1497,1441221704109383721),(1499,11806353092075116109849),(1500,106115354804268),(1502,2150185511799247512471834858668036),(1503,1153061708514549982),(1504,13208400238162488115238),(1505,309521886228262385869476143129),(1506,10330325317109160247304),(1507,1603340297994346537),(1508,1715922041267961924),(1509,562996687229378585),(1510,16779067611),(1511,309519165702428369790238531609),(1512,4612235508163824451616),(1514,140204444549313),(1515,106390084321065884673712153),(1517,37783101264013718066782233),(1518,2793801),(1519,4612235519709703151657),(1520,4612235508165166907460),(1522,10330559527382212223001),(1523,107606942218116410311876676),(1524,107606942218116410311876681),(1525,13134644785966536302633),(1526,89470841044359160527003656),(1527,1715933587817988176),(1528,4612235519711716933712),(1529,14093884496544365551703),(1530,196271215165548),(1531,4612235513113841344553),(1532,7261736540485657498807324350627910),(1533,487338852971504678199288353649029175386120),(1534,37783433377453643022049312),(1535,1715933587817988144),(1536,4686036006805437251632),(1538,9445881521098995515567),(1540,140204444418241),(1541,255925562459823666745485889574633388269659750064504836),(1542,2150150844642001512495152994762756),(1543,1261030437799796741),(1544,3023169),(1546,12101424440460393652249),(1547,15436619926),(1548,61151302975540655438302022750599249936),(1549,131957033566311),(1550,9445872508951536042110),(1551,11843025890645781979144),(1552,1445681871416770568),(1553,4686036006805302992944),(1554,8412688192243150397588),(1555,202864257794080),(1556,89464679944441726964629529),(1557,2892105),(1558,140204713124056),(1559,139104932831448),(1560,22064667280065436634521622),(1561,2576158206762294003673759683895366),(1562,1212453),(1563,1884313),(1564,9408979025753261588670),(1565,139104932995304),(1566,75264340179174478960689301),(1567,140204712935634),(1568,137454121836757),(1569,10330856742414945779720),(1570,139104932995301),(1571,27808430166959906892202004),(1572,1343509),(1573,15975209156996300570649),(1574,139104932864213),(1575,849262534061933683024857694249),(1576,11806353092076257017881),(1577,13577312605487772540976),(1578,34156139337722495840362521),(1579,1745060),(1582,1589806406750830624),(1583,5192928283521507985457252730798112),(1584,108203214782563297027350601),(1585,137454725947602),(1586,14130642845363660521497),(1587,2576158202832952998975697859059734),(1588,15237542090120171896902),(1589,13208400242012121096262),(1590,1744933),(1594,1967628966458690805827462896943110),(1595,1359895),(1596,196271215050844),(1597,5460799255151855288412),(1598,118761685950662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef4455c157126d 0x6d43f486f10996 0x1f743f287e7062a 0x233c1bb837f0fc6) (w 0x342c180230fe2 0x45404081be836b 0x55c0fc87dd1652 0xa6c3de87e90fb2)) (q (w 0x8c3f884cb0986 0x6fe0da877f0f3e 0x1f6408a81dd0e59 0x6d43bf879f043a) (w 0x88a14dc1f90102 0x1f92378c023049e 0x1b5c3f38a691442 0x16d411c874505f6))) (q (q (w 0x6fc01187f10782 0x1c4617d87108e5b 0x1cb43f183790fce 0x342c180230fe2) (w 0x1bc43ec872d837e 0x20414d87bd03ae 0x6d43bf802703f2 0x8e214dc7ed0f3e)) (q (w 0xd1c3f383a305f6 0x305c3f1807b06f2 0x1fc43968081010a 0x1dfc00685830046) (w 0x1e7c0eb81bf036a 0x1a7c1de87e28de3 0x28341bc87330e96 0x315461487e70b7a)))) (q (q (q (w 0x1ef40eb86f10fb2 0xa6c0a3815708ca 0x1d843ed87df124a 0x160c2c080230fe2) (w 0x1dfc01381bf001a 0xa6e3f6879f036a 0x16bc13a85610895 0xde4385874b0fc6)) (q (w 0x1fc462a87e7021e 0x1e7c00685830046 0x43e0df81b50efe 0x2145e185611465) (w 0x28841bc87e50fc6 0x342c180230fe2 0x6fc0da877f0f3e 0x7fa0dac10f0fb2))) (q (q (w 0x1fcc121895d090a 0x2ee20dfc5870b12 0x6d43f382fb17be 0x1f643cf80230fe2) (w 0x43c3ec81bf021e 0x1fc414d87e90936 0x1fb400685810046 0x18cc5f2410f8fba)) (q (w 0x30d20dac79f0fba 0xa6e22781bf8102 0x6d436e870b0242 0x125c3f584350b06) (w 0x1fa42c087dd04ea 0x6d6006810f124e 0x231c1dec3d917f1 0x178c36983530b0e))))) (q (q (q (q (w 0xecc2038c4f0652 0x1f9c18a828d0af6 0x1dfc1bb837f0fca 0x1f6c3ef8275036a) (w 0x1f743cf85830ec2 0x160424b87eb086a 0x3408789270fd2 0x10120dac0230fe2)) (q (w 0x1032202c15b18ee 0x47c12b81cd18ea 0x1c5435280c50df6 0x1724202847b0e2e) (w 0x15ec09183bb153a 0x1f943f38027051a 0x233c49883790efe 0x1d843ef81b50fc6))) (q (q (w 0x1e7c2c180230fe2 0x125c3f584350fba 0x43c49387e90b02 0x253c5ad40c5801a) (w 0x15ec202847b0e1e 0x6d621a87dd051a 0x274c36c88bb16b5 0xdbc3f180850766)) (q (w 0x8c3f881b50fca 0x10d43ee879f0b06 0x1fa42c084970fd6 0x1f64006810f124e) (w 0x2f740904023818a 0xa3413a80850542 0x28841bc87e50fc6 0x160c01380230fce)))) (q (q (q (w 0x249c3f487dd0f3e 0x160408784970fd6 0x8e06287d9001a 0x296c1a980931589) (w 0xc54146857b189e 0xdfc19587e30fca 0x8c3bf88cf06ee 0x1fa43f580c50fb2)) (q (w 0x249c24b879f0fba 0x342c08583021e 0x8e32686d8801b 0x3161f183db1259) (w 0x1b82087c6e30811 0x17f4467412191a2 0xcae13a894c836b 0x1612202c60f1251))) (q (q (w 0x24444c44407892a 0x22d419645e38b5a 0x1b0a378c70f0dc7 0x16c42d782cd074e) (w 0x1d862c685b08e5b 0x16c23cfc5fb138d 0x4862c68a510242 0x1f6e2258b23053d)) (q (w 0x2cfa3eec5f90b01 0x2b23efcad10a0a 0xe441fe47e58102 0x175c499840c91eb) (w 0x2d431987589203 0x10324c4c1231306 0x26de091899b8766 0x2e021f6c6ef07d9)))))) (q (q (q (q (q (w 0x258c51646ef8e9a 0x258e46888b50766 0x1fa250dc7070279 0x16ba510c7bd09a2) (w 0xd0a519c58b0982 0x1612528c31b06de 0x158c2d94a6d86de 0x2abe28f85e8953b)) (q (w 0x179a562cbc106a5 0xa0a571c3f10bfe 0x146c5714005800a 0x238624988e095c7) (w 0x25b2591c49312ed 0x6ac23c496d8be6 0x19d431241ab835e 0x18c0788624835f))) (q (q (w 0x18e0d68413081a 0x6b630d86a904fd 0x244a23cc3af0ec1 0x2ef23b0c0a106e2) (w 0xbec2044b3f886e 0xea41ee840c96b7 0xcc42b3844a8753 0x162c25e85ae96d3)) (q (w 0x2ed651585ac974b 0x2e0a190c5a30641 0x26722cfc59f0b52 0x2154478499d90aa) (w 0x15842b38ade91e3 0xa342bc83e11866 0x15d403e821495bf 0x2bbc24585a70962)))) (q (q (q (w 0x102203ec43f092a 0x253c4ed42158b6e 0x16243624bb9916a 0x2ef61dd89189777) (w 0x16c25e1c3c114d1 0x121c14b4bd38766 0xfbc2d185ea97b3 0x1b0c0c0862497bb)) (q (w 0x2f8e09189c88303 0x87c3f7822b1011 0x28c1004bf98436 0x301e33080ae9807) (w 0x304e17782ed0bcd 0x300e5308c0300a9 0x219a619c3b51201 0x220262ac7fd0c22))) (q (q (w 0x28e262cc8010c22 0x184444f4c5b8102 0x130c4cc4c6f8bfa 0x29961ec8a6498e3) (w 0x1602557c245155d 0x18244354c738be2 0x184443a4c778ffa 0x18444024c7f8ffe)) (q (w 0x184c4034c819126 0x17e44034c838c1e 0x202a637cc6f101a 0x2272642c8070c0a) (w 0x321664286110c12 0x286e2618a1b18e1 0x321e3ea85f10fad 0x3226435860510cd))))) (q (q (q (q (w 0x322e44e85f1113d 0x220262dcc5b03f1 0x30ca646c8850c0a 0x24fa619c5950456) (w 0x86c0068b270456 0x2141e08a88991f 0xf0436d832e9923 0x130c60046db810a)) (q (w 0x10242978bf29927 0x1d1437b87530b5a 0x14be1d983e10b12 0x32562c484c30fbd) (w 0x17524b9c0a312e5 0x8b62bb822d0a1e 0x2a6264bc9110b59 0x1c9c0ff88c702b6))) (q (q (w 0x130c64a8535044a 0x4f254cc5770a0a 0x2f041ab4c958996 0x326625685749783) (w 0x2fd62618bf518e1 0x158c23d8b1906ad 0x12638c57b0ac2 0x2a2c14f84c90d56)) (q (w 0x19bc2d78b5f0e5a 0xbec387871511a2 0xa6c4e944c9851a 0x10d413a86d70e0a) (w 0x1cb603c86e68537 0x245e20989170b69 0xd1264dc1170776 0x234452e4c25984a)))) (q (q (q (w 0x47448b4a5d916a 0x31e44f349178776 0x16c0624c798766 0xa8c209840909fe) (w 0x1adc37d84770356 0x1cfc3a28749118e 0x15ec17d82390b6a 0x1c145f3405b851a)) (q (w 0x2f9e2d987450dae 0x1c2264ec2fb1935 0x106c0394c9f8ce2 0xf4c2e34ca1883a) (w 0x149c15982b9094e 0x16642f585e7038e 0xf040428a2487a7 0x16945254ca3862a))) (q (q (w 0x32962c485d29497 0x329e10180fd03fd 0xf844c1856306a5 0x9cc13c88b09953) (w 0x285e21a8a169957 0x32b617e81250825 0x32be19180a506d5 0xa2207dc0fb0499)) (q (w 0x23442d94cb18566 0x278e4ad89e29967 0x277a65ac97b15e9 0xed44a389df810a) (w 0x141456f4cb7822e 0x1a6634c848a9973 0x2aa51eca3d0659 0x122c57782b3094e))))))) (q (q (q (q (q (q (w 0xf741474cbb887e 0x8ec0ff428f87c2 0x231c6358356997b 0x32fe1468c6b8dbe) (w 0x3306434831b10ed 0xa7a661c85d0575 0x3d409d4cc585f6 0x4ee040892a81eb)) (q (w 0x1ad2495cab30169 0x126444f46e38dc6 0x6404080c29567 0xd5c15083310126) (w 0x1c2436f866f11b6 0x10d413a844f0e02 0x302663c28d062a 0x8c1984cc9820a))) (q (q (w 0xc54146827508f6 0xf046234023886a 0x2d4474816e988f 0x1fbe00687ee9997) (w 0xaea2cfc5a70b3d 0x1f8415d4ccd90aa 0x1bb62d086ec999f 0x2c8a275c4e109d5)) (q (w 0x320c62c4b2389c6 0x1ce600b873898b3 0x512557c601155d 0x165c58b414583ea) (w 0x3d603480f4962f 0x2eb208dc11b0c81 0x9ac606464190b6 0x38e2c980e284d7)))) (q (q (q (w 0xa3a0d6c2670359 0x15ec635428f85ca 0x2b0e1728ac28b27 0x2a0a2cbc597166d) (w 0xb941f44a8385ca 0x243e2bb890e87d3 0x312535c01314d5 0xb9c59640c585ca)) (q (w 0x2cde1728c74965b 0x2bb25d6c5791951 0x99c6554aed85ca 0x31ae2bd8cc6981b) (w 0x151a633c3e118cd 0x15dc2e545478a96 0x18e5b080628a97 0x1332281c2e70a05))) (q (q (w 0x2e7c54844cd8af2 0x7bc02581f28b97 0x1b24282830483df 0x1abc14882bf0c56) (w 0x103420480610c4a 0x264c07682e70026 0x1bec53d8983036e 0x1d1436b832d0e92)) (q (w 0xc542bc83e106a6 0x1cfc4818bf30dbe 0x1861d985890b62 0x6de17582ef091d) (w 0x254a0f9c269051d 0x15e4633428f82a2 0x18a60ef8628891f 0x171a357c085188d))))) (q (q (q (q (w 0x2e0a4a9c4310792 0x2e0a548c4ed09b6 0x19f25cfc4e509ae 0xc545444c478c26) (w 0xf844804c678782 0x32a61dd811d18eb 0x2ac65c08ab10d35 0x2ed645a88d11769)) (q (w 0x32ae268827517cd 0x2552023c0470e45 0xdaa391c4d102a2 0x9d4147436b852e) (w 0x2546282895092ab 0x331e3da8cb90f75 0x222a51dc0251475 0x226a668c8910bf2))) (q (q (w 0x334e45188830bfe 0x335640685fb1001 0x335e3e985fb0fad 0x114a66cc3770529) (w 0x331c3d94cdb8986 0x331e3d787a50f5a 0x1fdc4068cb91009 0x124266ec801100e)) (q (w 0x16244c14cdf852a 0x1ebc0ee888099c3 0x339617d870c99c7 0x223444d84c31141) (w 0x186e30d863499cf 0x175231ac74119bd 0x23a40594cdf8ea2 0x2da2474c02702ee)))) (q (q (q (w 0x179a674c8b5129e 0x2b2675c4150842 0x25444cc40ad9372 0x33b61b9829492a3) (w 0x261a677ca6d0529 0x17cc609498785f6 0xbbc52a4cf18b32 0x294c42e4a5585d6)) (q (w 0x163c2c48ccf19e7 0xadc17682af05de 0x2c9c4204ccf856a 0x8745a387e10ff6) (w 0x209c4f3883d0432 0xbac1768497109a 0x474115825699eb 0x18443fd82190fc2))) (q (q (w 0x1a943828cf512b2 0x1cfc3a587451206 0x76c12c4cf5827a 0x210453a8a83020a) (w 0x20f41398b4706f2 0x17544f3844b0a16 0x1a94382822d149e 0x1cfc3a587451206)) (q (w 0x1f843fd822b027a 0x10d42bb8219043a 0x155424b884d104e 0x162467a88450c1e) (w 0xbac17482ed05de 0x29ba67ac8110ece 0x7e4216842f067a 0xbb410e89c7026a)))))) (q (q (q (q (q (w 0xcf6028804d05d2 0x18cc4678be30f11 0x31e4040874b107a 0x1fec1dd81f90b6a) (w 0x209c19e8845043a 0x17e42aa8497109a 0x68c0cf8cf510ba 0x2a4425a82e905de)) (q (w 0x25844f3419f856a 0xad4275819e9523 0x13ea0cfc7a910a2 0x111c15b82af1876) (w 0x30ee0b3820689d7 0x93467ac16703fd 0x125c678821b043e 0x111c0cf84fb09d6))) (q (q (w 0x14c02882b7055e 0x14c67a419f90a2 0x972157c24d14aa 0x1d2c35284eb823a) (w 0x17e4422885d027a 0x7b40e989590c1e 0x14c02689b10ff6 0x139c5cf84990f8a)) (q (w 0xadc0cf88490d7e 0x1ea425a8851056a 0xad60988a74833f 0x13ea15bc6010ce5) (w 0xbbc33946bf843a 0xc7c1a3467385da 0x67e0cf885492b3 0x29d61a384650511)))) (q (q (q (w 0xaba678c1250c95 0x7b42fc80510432 0x1544029854d0c22 0xba417788550932) (w 0xabe026819f10a2 0x271c41e83291089 0x20443b382df119e 0x333c42a82af1092)) (q (w 0x1f841158ca899eb 0x20f45a388410432 0x33d430788450652 0x1d9c17582df05da) (w 0xabc42488511022 0x21342bb88550f52 0x8840f64cf5999e 0xba417786050aa6))) (q (q (w 0x67c4288053009a 0x47446a4cf790aa 0x67419e88450776 0xbb417785ed044a) (w 0x93c0f68ccf0b56 0x308219ec04d00a6 0x8ac0ff825502b6 0x14c02887e1049a)) (q (w 0x9c10c885d049e 0x7243d48cf50f12 0x134029824f03da 0x21442a9833d10ba) (w 0x2154174819f05de 0x1f841158ab0809b 0x2d1c420821907c2 0x33d41948789107a))))) (q (q (q (q (w 0x211442e87c50aee 0x13430785f917ee 0x1d9c17582df05da 0x333c42a88511022) (w 0x21243d4884d086a 0x30845cc404d855e 0x20f448d8789004e 0x72430788450652)) (q (w 0x6dc2a8854d02b6 0xbbc413804d092e 0x20443b382df05d2 0xabc424819f10a2) (w 0x13666788550f52 0xd4a0dbc09306b1 0x33dc42c41ed989e 0x2fda026c24f009a))) (q (q (w 0xc540f6433d999e 0x13410f87fa83db 0xcf621a833c9023 0x212419e881110b1) (w 0x125c42687a9055e 0x154c0f387c50a9a 0x67c17788550c22 0x214402687fb05d2)) (q (w 0x67e1bf82b4809b 0x14e2157c49514a9 0x8743e242b59822 0x2134157884912aa) (w 0x16b219ec04d1972 0x9d4261832d131a 0x8745ef87c49023 0x304c2c3859910b2)))) (q (q (q (w 0x273c420833d10ba 0x20f219ec04d05f6 0x80a19ec33d119e 0x214057809302ce) (w 0x2146623883d00a6 0xbb4216821f14dd 0x41442842e985d2 0x2134598863305d2)) (q (w 0x2104026876705be 0x311c41e8827143e 0x1f842ca85d690a3 0xd3c1008979044a) (w 0x192405782a10126 0x1b7436c89030c66 0x15e4042894b0da6 0x414623883d04ea))) (q (q (w 0x2144157884905d2 0x311c4208827004e 0xba6339885d143e 0x27d40eb85bd0dfd) (w 0x210410e83e10f8a 0x9c3a1883d168e 0x211417582ed104e 0x19cc42e804d05d2)) (q (w 0xba61748845022e 0x67c422833d104d 0x283a0cfc2e90f12 0xbec50142e9828e) (w 0x20f45028826867b 0x1344e388cf108a 0x2c740138826869f 0x97434f865d141a)))))))) (q (q (q (q (q (q (q (w 0x7741a78789022a 0x67e0cf87fb009a 0x1f145ef82fb104d 0x184c422804d069f) (w 0x217430488590b12 0x19ce10e819f0bfa 0x56c0b9829d104d 0x1a0c382849108a6)) (q (w 0x2f7c3a587450866 0xbbc66785af17ee 0x19cc3fd81dd05d6 0x21240a8804d098e) (w 0x25544134743855e 0x323c4208b47107a 0x17c4422885d023a 0xbb43a188590c0e))) (q (q (w 0x1fec0ee819f05d6 0xabc424804d0ce6 0x17ec126890a85d7 0x1e2441382fb108a) (w 0x28743a586a51652 0x1f84261858f0b5e 0x1f14110821910b2 0x144157884905d6)) (q (w 0x1fec0ee819f00a6 0x294a028c04d0ce6 0x3a2029c2ed05de 0x47428382591892) (w 0x19b432785350776 0x1d1c18082f90d4a 0x28740a381530e96 0x163c5fb8bf50b5e)))) (q (q (q (w 0x17ec42280530fc2 0x10d42618a9910ba 0x7740cf876705be 0x14442686730ff6) (w 0x316c4204053809a 0x244100883d0142 0x2ca412c8789044a 0x29043a586a503f2)) (q (w 0x1fec0ee8157023a 0x14c424804d0ce6 0x163c026834f0b1e 0x17ec56d885c855f) (w 0x7740cf82af108a 0x14442686730ff6 0x2472157c7e1009a 0xb7e48d81f9063e))) (q (q (w 0x141442285fb10b9 0x193c2da85350776 0x13434e86a111a2 0xb7e04882de85d7) (w 0x193c29a850519e5 0x20f41e085b50e8e 0xbac594878905be 0xabc10c87c50996)) (q (w 0xbb417780531092 0x19cc3fd81dd033e 0x14e0268051109a 0xabe115893f15e9) (w 0x211442e87e1023a 0x216430385f10436 0x774028884d00a6 0x67c02686730ff6))))) (q (q (q (q (w 0x1460d78162809b 0x2152029c4cb0b5d 0x77412a404d809a 0x13602687a882c7) (w 0x30020cfc28d06a5 0x31e20d7c1d90996 0x16242f142eb8986 0x2dc2176c2fb0766)) (q (w 0x78412e42ef8602 0x19d422a4125824a 0x178e3038582869f 0x96a339c2710659) (w 0x294443542b5856a 0x1a9c364467590f2 0x1d0e32980988d4f 0x160a3b3c39b0ae9))) (q (q (w 0xdcc43c47898c1e 0x2c923d4c8a1110a 0x5d23e2c55b098e 0xa2c48947e1942a) (w 0x209e24a87b08ff7 0x112a41ec4c317e1 0xf4466648419176 0x13402a48458792)) (q (w 0x4a6026812880ab 0x255a424c04d133d 0x1340f1484d809a 0x21460268a5e83c7) (w 0xaea42ac04d14c1 0x1344d342bb809a 0x151e026854690b3 0x300a42ec04d11ed)))) (q (q (q (w 0x1564362404d809a 0x1f242bd87ce8d8b 0x23de2bd886e91ab 0xcec23484410575) (w 0xd261d183489237 0x24763ff857b1009 0x217a4abc5a10575 0x267e432898d8af6)) (q (w 0x21aa4d3c1d91731 0x2212501c86d0be2 0x2292502c5f10bf6 0x21ea4feca0513fa) (w 0x8940fe4a058af6 0x297e0498a5582b6 0x298630985fd110d 0xd22502ca051131))) (q (q (w 0x298466a434984de 0x29be58d816694c3 0x152086c2430219 0x17a41fc8b718a3e) (w 0x2cca1fcc8510bd6 0x24c05a4bf58be6 0xf1c6664c038c66 0x13bc4b74c13879e)) (q (w 0xaea66ac3d1199f 0xf3c6674cf3850a 0x33d61378976999f 0x33de2d18cf308d9) (w 0x137467cc4ef0575 0x33f61e882ba99f7 0x225267fc5a10dd5 0x11ba680c8770af6)))))) (q (q (q (q (q (w 0x17d42f34d0389ba 0x2f746664d058b32 0x1e6c2bb87929a0f 0x15dc2bc88729a13) (w 0x121c3a04a05940a 0x15e43ff47618ec2 0x15e43c64d0b901a 0x33cc4bb4d0d8f36)) (q (w 0x1d863b08a6c9a1f 0x314a688c8d114e1 0x2ffc2d74d1383ba 0x59404e805497ff) (w 0x345642881ff0402 0x345e3c6857b0f25 0x153a68cc6eb19e5 0x166461c407180e2))) (q (q (w 0x2f4e2ac8bd28a9f 0x220261cc4e10575 0x3a268dc5f90bf6 0x1ad414f4d1d8012) (w 0x139426b8ccc8d6b 0x13b426d8ccc9a3f 0x15e443c4d218fa6 0x15e44374d23914a)) (q (w 0x2844bc4d25910e 0x22942bb889692f3 0x227c2bc88749a4f 0x34ae2a382649a53) (w 0x49e096812700a9 0x4b600c8081017d 0x29e2696c4cb0471 0x2045444a798b42)))) (q (q (q (w 0x34c626f846e9a5f 0x142699c1fb0bd9 0x9242f74051802a 0x2d044514d358a4a) (w 0x20e42bc882a9683 0x21b42bc885e9a6f 0x318e2cd8c629a73 0xecc46c85cf1231)) (q (w 0x186269dc1230ab2 0x34f62c28583092e 0x8ac5b7874d164d 0x32ee24a8cba9a7f) (w 0x35063d680610f55 0x1f5444e8955111d 0x20da6a1c0610f72 0x1c1c2294d4580c2))) (q (q (w 0x3408e8c329a8f 0x30ce1f08d430432 0x350e43885890651 0x20543d68d4990f2) (w 0x2c0c619876b107e 0xdf465d83770116 0x8643e34c3399b2 0x2c9c29d800d098e)) (q (w 0x1bcc37c89030c9e 0x77417d811d13ea 0x1eac433886307c2 0x32ec1bb8c3310be) (w 0x20da619ccd906fa 0x1bd44688c8f14e2 0x4741da81dd081a 0x20a43d2883307c2))))) (q (q (q (q (w 0xdf41bb8c331056 0x9d42db89ee9867 0x227c18a811d076a 0x21ec41c886d1122) (w 0xdf465d83771866 0x3541984c3399b2 0x1a3c46d82590336 0x2adc38587090d4a)) (q (w 0x343e5822b098e 0x35613a821b0442 0x22142c483c11021 0x22c0fc814701aa) (w 0x21f44408ce3062a 0x221c437882d10c2 0xdf465d83771866 0xbec10a4c3399b2))) (q (q (w 0xf8418a83b504ea 0x1ff43fb8803100e 0x30cc40687ff1002 0xdf466c83771976) (w 0x4740e98a129867 0x17643dc87d50eb2 0x337a509c3e100c2 0x21e41da858914ba)) (q (w 0x16246544a139426 0x284c42f886b1953 0x9bc04d8201044a 0x122c27e853f12ee) (w 0x1604556843f11c2 0x16dc2064a13892e 0x223c08e83b504ea 0xf8418a8061106e)))) (q (q (q (w 0x1eb46a4882a8b6f 0x16dc3b5883f102a 0x16245de45b786ee 0xf846a4c11d19bf) (w 0x16dc42f886b1a97 0x2ab41be83771426 0x25fc10045b799b2 0x9bc52e809b0d3a)) (q (w 0x1f5c29f81d312ee 0x160421f88e10916 0x238655688a5092e 0x22ec5f582190fad) (w 0x15842c786d9001a 0x224413a8329065a 0xc5408e83b511c2 0x21ec41c886d114a))) (q (q (w 0x1de4411885b0f76 0xdf466c83770b6e 0x14fc24545b7955a 0x9d443e843f12ee) (w 0x1d1436b832d04de 0xc542c483c10b62 0x21bc4168861110a 0x33641bb85b7110e)) (q (w 0x125c2c08aad06fa 0x1ff4030880a8b6f 0x16dc40687ff1002 0xddc1be8c33155a) (w 0x3dc01680be8b6f 0x74c4c740f78092 0x22843e985890b62 0x3dc126821b0432))))))) (q (q (q (q (q (q (w 0x8040b282250116 0xed41c080a10406 0x47445187b7064e 0x2c9a470c8831012) (w 0x1f4c3f781d3127e 0x263e5fc82210436 0xf844c78cdf1141 0x2384434837110ee)) (q (w 0x202408e88a30f6e 0x22822dbc5b71106 0xa1c59148e18436 0x30ce088840c9427) (w 0x253c45a8a7f13a5 0x2c9c3f849d384ea 0x318c15d4a7f90f2 0xcde1e483d1066e))) (q (q (w 0x2052509c2d71425 0x240c36f8269175a 0x2eb61f0818284d3 0x318e08481190c49) (w 0x27ba66fc1db08a9 0x4745de4d4d8df6 0x1f2a6a8c3e11a9f 0xdf442f4d5383a6)) (q (w 0x9d46274d5590ee 0x355e050893c989f 0x10d413a82c7089d 0x16de2db8c369ab3) (w 0x1754116850b1585 0x175c52a847a9ab7 0x231c1a985630ace 0x11ea52ac9030dbe)))) (q (q (q (w 0xf741d24d5d827e 0x304034884c874b 0x357e05080698186 0x2faa6b0c473186d) (w 0x4744c74d63886a 0x359604d80c0931f 0x318c12b8cdf04b9 0x8643ea4cdf9766)) (q (w 0x35a64688bba9acf 0x357a6b5c4fd0bb1 0x124c2a64d6d8116 0x132c44682f11136) (w 0x25a420784fd096a 0x234437d8ca50b6a 0x1a6c34e86a31206 0x103c4868258881f))) (q (q (w 0x1f4c08e83bb03a6 0x263c45083e10432 0x1d42207cd6d10ee 0x1fbc1158b091ad2) (w 0x263c30b88a1081e 0x22543db8d6d10ee 0xd52207cd610b6e 0x103c40440ed81da)) (q (w 0x32e43e8440f9106 0x217230bc7c90f86 0x77456d498f8142 0x35be30c85829ad3) (w 0x33926b8c1dd1531 0xa345234ce583ba 0x263c3ff4a47942e 0x295266ec29719ba))))) (q (q (q (q (w 0x24fa0dbc6df036e 0x21d42e081dd023a 0x20a249fc22b10e6 0x10446448a5585f6) (w 0x1d5c37d811d120e 0x331c49f83e11306 0x8ac2ca8297131e 0x101c0458b02927f)) (q (w 0x160c30285ab127e 0x103c2db821b001a 0x24461788e6927f 0xf8418a821491cf) (w 0x35b440187ff04ea 0x1fdc66e82fb080e 0x24fc64287fd076a 0x160c2d5860511ce))) (q (q (w 0x350a10ac40f0b6e 0x1eb441f876b102a 0x24fe43c882b10be 0xed4483829b0ded) (w 0x21ac44b888f106e 0x2c0e49f83e11a92 0x162462d814718d5 0x201440187f70ffe)) (q (w 0x160c5818c850ffa 0x316e21a8bf69607 0x1eb443988710f92 0xc7c6124c8990f2) (w 0x21e42c48c8899bb 0x24c0ad8a469913 0x3372523c20103fe 0x263c5818d438122)))) (q (q (q (w 0x18642968499052e 0x16142c182151a7a 0x2a0a10ac40f0b6e 0xd4c2a584770876) (w 0x263c4378315051a 0x1db440b882d052e 0x464161887f0a0a 0x193432782590a72)) (q (w 0x1d5c3aa86a50ce2 0x14142e087df0eb2 0x8ac2ca81dd10fe 0x7740a880d48a97) (w 0x20b443783151552 0x152c2038d6d10fa 0x239c430821b0fce 0x16dc2d58583191a))) (q (q (w 0x85440087af081e 0x31ac0df8c6681ab 0x152c6a188608a97 0x12644c7887d10de) (w 0x35bc43f882d052e 0x22142c485851a7a 0x16dc207821501aa 0xd64146882881ab)) (q (w 0x26c06142159326 0x35445140c38116 0x27bc5598584881f 0x1b7c62786f31122) (w 0x30a2a5c28d14b6 0x86c6b740c38b6e 0x124448824d0932 0x56c0e1802d0046)))))) (q (q (q (q (q (w 0x80406082030102 0x226441c854b0126 0x203408e80f50f76 0xa5c4c7887b076a) (w 0x16dc20780c30b0a 0x8e06a888710da 0xbec13a83b51479 0x21ec44f8839062a)) (q (w 0x22442c28d6d092e 0x30c00c8023080e 0x21b420788870b6e 0xb7c66e402381aa) (w 0x24445188cf005b 0x8e01180d50b6e 0x1f0a061c27512bd 0x210206ac7cd04ea))) (q (q (w 0x113a07ac6d90ac2 0x1a94551440f828e 0x167467983468a97 0x1d6646b8a708b6f) (w 0x32088c11119e1 0x46412d47df8436 0x31744fa484183b6 0xf2467e495f83ba)) (q (w 0x17e02f8412947b 0xcb2559c6051251 0x1b8c14f4b038da6 0x1d3457a46e384ea) (w 0x1ce41f9474d96de 0x32361e48cf287e7 0x33c608e83bb0eb1 0x2d6a67ec73f0b61)))) (q (q (q (w 0xa345624b5b87c2 0xd9c07f88f4958b 0x23d65288297168e 0x1d54338864d1589) (w 0x261c55b47558eae 0x17624c3c4c703b2 0x27ba2ecc2e705ca 0x30ca6a4c1d918ba)) (q (w 0xbec3974c3387ca 0x1144196472f898e 0x11463a287050dae 0x340a5b6c28916d9) (w 0x240c48a4d038882 0x190248ac505118e 0xaa320c1db039a 0x11aa6b7c61f0c6e))) (q (q (w 0xf94596446b8882 0xec417c84129ae7 0x9ee13d83349aeb 0x284e5998a131645) (w 0x1d626bbc64d0cbd 0x175a3acc1150782 0x1b426b9c5d51ae6 0x86c3bf46398c72)) (q (w 0x1e5a6bdc22b1af3 0x35243c24d7d8046 0x1e3c110877d023a 0x8ac3ef4d498046) (w 0x35fc1da8d489aff 0x3526011878f1afa 0x9546c0c1d30ef9 0x356c3c94d838442))))) (q (q (q (q (w 0x153465682f3092e 0x104c27e82f10f0a 0x240c37d89010baa 0x1a8c08e85950b8a) (w 0x4e400681690d36 0x1e0c2d5821b1b06 0x18146bf878f0eb6 0x35f43bd878f076a)) (q (w 0x32b60118d490f2a 0x24ee03a893b13d5 0x2416581d301d1 0x97412b8bb3023e) (w 0x22d434f80df066a 0x21432d865d0cd6 0x2ece48f825681d3 0x14326a4c1d30e31))) (q (q (w 0x1b2435c862b0b22 0x1eda286c3050d96 0x35cc286459183ba 0x28ac1608267053a) (w 0x2d9c2ec80b7066a 0x1a7c48188b50cba 0x104c1d2869b0d3a 0x143645a8a2a8583)) (q (w 0xf9461989010dea 0x1bec02f80b68bb3 0x17e34f86a30cba 0x48c56081db1375) (w 0x48c2ec82c09203 0x17c160c6a30df6 0xbec65b405f96de 0x17e091805e8bb3)))) (q (q (q (w 0x2fe4560c3b5010a 0x1fc0e180fa9867 0x30ce6198cac81f7 0xed4042822b00bd) (w 0x86c619800d00bf 0x32de4418c33995a 0x1a7c32e89c91059 0x2aa40e98d7d84a6)) (q (w 0x35fc3d78085022a 0x2aa66568c33196e 0x16b2619c58911b1 0x16b2228c27508a2) (w 0x33c43cc4cad92f6 0x2ec265bc0231552 0x32dc112820100c2 0x32de55480230f32))) (q (q (w 0x13f425a8cad0ba9 0x32b62c485550aae 0x93c1938c33196d 0x344437a4c338b92) (w 0x2a3c3d64d118766 0x194c04c8af89b0b 0x1d2c3198b6708aa 0x2d8411785890b62)) (q (w 0x26dc1f083b30246 0x16c4469811e88ab 0x26dc1f084551b0a 0x8941d985891a22) (w 0x93c1938cb71866 0x4c56444558b92 0x1df40e98904936f 0x3ec1004ac98432))))))))) (q (q (q (q (q (q (q (q (w 0x3ee05289eb0646 0x9c66581d31acd 0x8040498123106e 0x1fc411281ff02b6) (w 0x8c3cc8ac10456 0x93c1938aa908aa 0x2aa422a87b90b92 0x2aa62e4824f064e)) (q (w 0x1a7c06f818f04b9 0x278432d865d0cd6 0x45410083b50126 0x86c10c87990faa) (w 0x340a381f90102 0x8c470822b044a 0x17245548455049e 0x1e620c7c22b0fde))) (q (q (w 0x1724011821b1582 0x2be60c78455049e 0xcc01c8d730f29 0x1e442e180df124e) (w 0x5a44818b170cd6 0x1a740a8811d076a 0x2043be81390d36 0xc9c0fc82211b06)) (q (w 0x16540c78aa9028e 0x1e643ad8af9001a 0x1724011878308aa 0x4e40b44033849e) (w 0x2e0448082c10746 0x8c19381f90102 0x2aa40a3824f0b92 0x2be4019818f08aa)))) (q (q (q (w 0x8c02f877a8067 0x34019824f0b92 0x1724011879715f2 0x63c5604033849e) (w 0xf045e840338066 0x1f2c08a858903a6 0x1f9c10d8219110a 0x8c019878f0456)) (q (w 0x221202fc24f0b92 0x35f20c7c2210eb2 0x1f2c0e98115010a 0x8c3c7805f031e) (w 0x1ebc019824f0b92 0x8643be40338066 0x86c6b3405f8efe 0xb061c680cc831f))) (q (q (w 0xe360a884c712a1 0xa3452d8b1908f9 0x1f9e2658c2288ab 0x24b2480c50508a9) (w 0x11dc16182ff0876 0x141407185390a6a 0x285c3c84951851a 0x287c49387850f1a)) (q (w 0x240c56887950c1e 0x1cfc4724aa9918e 0x2aa62c4815b1552 0x2b0610c84cb0ef9) (w 0xa3457ccc4f14b5 0x249c3c2878d0f22 0x2a0a58bc60f143e 0x2aaa339c3150ce6))))) (q (q (q (q (w 0x2bf422a4b198c1e 0x2bf6282847302b6 0x57c372864d12a1 0x24c1f5890114b6) (w 0x1c9c57e8203099a 0x1d6c0ee8505122a 0xc543bd87870f06 0x287c3c68785051a)) (q (w 0x2c5a266c0330c0e 0x11cc2668795162a 0x27b2266c0330ef6 0x1df404084c702a2) (w 0x240613a822103f2 0x67a4a8c3ab0b61 0x20463349ed862a 0x296c04980c115fb))) (q (q (w 0x24c4264bd1851a 0xa345e88a5b025e 0x293c1ec8a8710ea 0x183c1bf86df1206) (w 0x2a1a426c589138e 0x21043394bd186ea 0x1adc0324c338782 0xbdc13880250bb6)) (q (w 0x1ae43238c63006a 0x142c32886550ca6 0x8b41f383eb012e 0x240c0db83570baa) (w 0xd614683150dbe 0x1fba032c3751ad9 0x1c1c66d40978436 0x21d417bc27511ca)))) (q (q (q (w 0x142433943eb90e2 0x293c2ea88410a02 0x1d1448186a50dae 0xf04472873f0e96) (w 0x1dbc40c85db8b12 0x2f8232ac58905ee 0x222c13a86738782 0xbdc32a882697c3)) (q (w 0x16241f5831517c2 0x183c24d8937028e 0xcc1bf8585138e 0x1956019837f1ada) (w 0x25a426881511a8d 0x32de18a867298c7 0x9d465b806510ed 0x16240198655111a))) (q (q (w 0x206c3b885da9997 0xdfc20284071126 0x25ec472481b8066 0x2a1c4bdc3d9149e) (w 0x1ecc14b881b10e6 0x1624019837f080e 0x11a434c8cac9037 0x19cc44d826f0926)) (q (w 0x1b403583c10bb6 0x5940948055017e 0x26c101820101ee 0x21dc14a831515fa) (w 0x1dd440f85890066 0x2254032843f0f6e 0x1ae0198ccb1036 0x96419880d70659)))))) (q (q (q (q (q (w 0x1c2c38486a511b6 0x3dc0b2824c817f 0x35e04d82010406 0x22c05f8ab7031e) (w 0x22740ee8275062a 0x51c3dc89c70c1e 0x93c1bf85e3126e 0x4a46b688788253)) (q (w 0xdfc2f18897111e 0x2241d68b3e8253 0x9d42278acb065a 0x21040d98a828113) (w 0x1a944c885d50bae 0x1b4c36e86911206 0x134c10d87ef0112 0x2f1c22985690ac2))) (q (q (w 0x21dc18a80bf089e 0x9d44298775103e 0x8843e9815103a6 0x1edc44688a100ca) (w 0x1ac01985c90252 0x178c20388968113 0x86c06b40bf86fe 0x2fc44a88a10116)) (q (w 0x1724127806b0112 0x181c4e3406b8066 0xdfc2f188368113 0x35e1bf8406817f) (w 0x126a0c7c831106a 0x176e2c285830c1e 0x1a664638a291599 0x19ca40dc1d91381)))) (q (q (q (w 0xf3c2e346738b12 0x2b2e4ce8ccd1453 0x34472822b1969 0x1624265879d0432) (w 0x9d465b4acd8f6a 0x1c140408b6895fb 0x51c3a281f90dae 0x1b1c13a82f70b5e)) (q (w 0x1b1e3d287b50f62 0x1e543c98d710f21 0xdfc3bd8cad8f32 0x2b046004cb58bb6) (w 0x7746b485050efe 0x1dfe3cc87950f26 0x240c4868ad11099 0x162401988e50e7e))) (q (q (w 0x2b06045877e909b 0x1dec3dc884d0f65 0x2b62426c2971582 0x132c3e14ac183ba) (w 0x2b6c0068c010432 0x20cc3d281dd0a0a 0x21364268831106e 0x1dfa56cccb50065)) (q (w 0x764600477f986e 0x1ecc3ce8acd0a0a 0x55c3bf87b90f6a 0x1dfe42681f915b2) (w 0x23920b0c34f02c1 0x2136594834f91a6 0x3c2c24ad98b12 0x9c2de8b310f52))))) (q (q (q (q (w 0x215c3bb8401106e 0x1dfc01981dd15b2 0x16f43a588e49663 0x1f440e98833004e) (w 0x2c4441945bd8432 0x1d62588c65d141a 0x16242de800d0456 0x16f63bf8b31113a)) (q (w 0x16f444b8ad91125 0x6bc3ce45bd8efe 0x240c2e0800d0432 0x162456685af0e7e) (w 0x2c22e0c7b50a0a 0x17043d946618cc2 0x5da2dec5bd0f72 0xdcc20345c1804e))) (q (q (w 0x319c0a8878d0f22 0x51c0fc808100be 0x23943a5868302e2 0x8640ac477f83ba) (w 0x56c3bf893701ae 0x16f4019800d03fe 0x1dfe11582250b12 0x2b362c4834f04a9)) (q (w 0x19523bfc77f03ba 0xcc48687a501ae 0x19562de877f0ef6 0x101c3bfcced1975) (w 0x195656c86549663 0x32d6133826d0895 0x17241938b310d8d 0x16f432a80330b12)))) (q (q (q (w 0x34115806a8cab 0x9d463187d10432 0x11cc06b888b1066 0x318e3da87950066) (w 0xf04074c0e917c9 0x1dcc4198cb7822a 0x1ed46318ccb909e 0x4a232ac5bd0caa)) (q (w 0x172406b80bf121a 0xcc32a85bd08e6 0x23a205fc6550f32 0x24c0ad8837010a) (w 0x774112820103fe 0x283458e45bd913a 0x1a7c12a48e98cba 0x318e0138b1d91d2))) (q (q (w 0x2d5644e81dd16a9 0x9d46148bb90cf5 0x1ee42de8b549773 0x2e4205fc0bf0caa) (w 0x24c58b45bd9726 0x183c4e382010f26 0x2c6411280330cab 0xdfc2024b918066)) (q (w 0x24c55482029a23 0x183c4e38793162e 0x2c6405f8b910066 0x2392554c0bf0066) (w 0x198608a80850cc2 0x8942c482010126 0x351e474869e9723 0x2aa65548b910eb1))))))) (q (q (q (q (q (q (w 0x271a5c8c1530c41 0x2bf43d64d678c1e 0x160424c8a1f0f62 0x1e9457ec5890c1e) (w 0x2aa605f8aa90066 0x35c60198d67017d 0x183c6b9c00f0b01 0x10043d487889afb)) (q (w 0x35c46be87988f53 0x2fe01980bf1552 0xc543c88b011201 0x33b43c687931976) (w 0x35ec2c18a1f099a 0xc9c4e387950f0a 0xcc05f86070b92 0x1dfe3bf8940899b))) (q (q (w 0x1e4c58b80931271 0xcc2668b190caa 0x2fc0448032899b 0x77458e44cd899a) (w 0x2f9436a89d48cab 0x24064dc8b388dab 0x30e43e1493997ca 0x2c062ce82ba9553)) (q (w 0x27544ed8a1f160d 0x2f9432d88b5129e 0x88413a8607010a 0x2f940e989ba93b7) (w 0x276c11087cd022a 0x2fc10d800d0456 0x2c7c34f49bb8066 0x2140e9815104a6)))) (q (q (q (w 0x276e11087c3022a 0x20ba583c4e90575 0x86c006822b13b6 0x26ee26680bf1376) (w 0x276e10d89390019 0x1f7a58bc607124d 0x20c441981dd15b6 0xc9c58b877f13b6)) (q (w 0x26ec3efc6070b92 0x13362668033017e 0xb1401486390605 0x66c0bc853b006e) (w 0x1a2c506864f157a 0x2a8c34e869f0d42 0x5440e9822b098e 0x1f446b487ce8c73))) (q (q (w 0x181c4e3877a9377 0x276e2668033017e 0x2144f488b706c1 0x8ac3d887a504ea) (w 0x276c2f1821b001a 0xd8601980bf099a 0x1dfc3d98b5315b5 0x86c00687b50b92)) (q (w 0x2fc01983270c0e 0xd8458b8361099a 0x1e6205fc033017e 0x4fc0b043619172) (w 0x240c54d85d5002a 0x7840e882e1118e 0x286c54c8bf10e7e 0x14142618589027a))))) (q (q (q (q (w 0x1b7c5268698827f 0x27543698161851a 0x103c0fc41d1862a 0x7440b080810e02) (w 0x74618a8275086a 0x27520f0c4a90889 0x103e08a808515ee 0x141464981dd027d)) (q (w 0x1e5c4868acc827f 0x2fc3db81dd017e 0x81610280b4899b 0x2fc3db8ad90999) (w 0x2fc45080bf1136 0x45404280b0899b 0x46608c825c8163 0x1a6626680bf17f1))) (q (q (w 0x5da3bfc21b0999 0x8843e948b783ba 0x286e2718b9e93b7 0x27a54cc5f5199d) (w 0xdcc3c4409f86ea 0x285e2bd8a168f13 0x2eb24f6c57b13d9 0x15ec65f4a9b8af2)) (q (w 0x3de07e80f6959b 0x852136c26d167d 0x15ec3aa42158af6 0x24562bb89148eab) (w 0x32a222ac57b08a9 0x15ec5624ad98af2 0x4861d38120958b 0x33721c6c1d70719)))) (q (q (q (w 0x2fc3cb4adb82ae 0x63c31c888c95ef 0x133405f806b13b6 0x2b0457b80330802) (w 0x1dfc3f785950d32 0x63e05f87b70a5a 0x17a31cc43f15ad 0x2a0234cc799035e)) (q (w 0x1e3c59887910986 0x1a943828259023a 0xc9c472874b0e8a 0x1dfe3bd81dd0a5a) (w 0xfaa540cd571409 0xa5465d8937028e 0x3021f5c559064e 0x2bde05083770116))) (q (q (w 0x1a9412c810507d6 0xfae2ac88e50e96 0xddc69e84070251 0x4a612783eb10f2) (w 0xfae0828af71055 0x1a7446888e5106d 0x156409483eb04b2 0x7742968a810253)) (q (w 0x2a061bb8d6c87d7 0xbec10c8bdf0fa5 0x35b41ba8883106a 0x15641f588a11682) (w 0x186414b809e95ef 0xddc0e18583049a 0x27e50289d10e82 0x2c7649280d70c31)))))) (q (q (q (q (q (w 0x27a58fc3771abd 0x93204fc24f0252 0x594045812981ee 0x22544e880a10406) (w 0x14b4127809f1682 0xddc69e409f83ba 0x2cfe3d987ad00ca 0x28022f1c3730bc5)) (q (w 0x28044154b9f83ba 0x2eb60448a8110de 0x173434c4b5396a6 0x156c2ac82090efe) (w 0x1e642e487851a12 0x1dfa34cc18f0f2e 0x156c2ac87ef0456 0x1e642e487851a12))) (q (q (w 0x1a6634c818f0f2e 0x1e3c6bd8b9f0f09 0x172468686990bc6 0x1a663bd818f0f2e) (w 0x28144e8822507d5 0x21e464988708eff 0x15e411285cd13a2 0x1dfc58e83eb03ba)) (q (w 0x15dc29685c9049e 0x2cfc34c818f0af2 0x15e42bb85c9049e 0x27a1f5c699031e) (w 0x274411287b715ee 0x15dc2e483eb1682 0x27e34c818f0af2 0x8ac5a981dd1759)))) (q (q (q (w 0x27c2bc821b0fde 0x20d21f5c18f0d32 0x76411288831402 0x35b44ed89d106ea) (w 0x63c2e483eb1682 0x21e204fc09f0d32 0x15e45898559109a 0x63e04f852d099a)) (q (w 0x63c296884d16a9 0x27c29684cd0ab2 0xfae0138654831f 0x15dc3d945cd813e) (w 0x19560c7852d099a 0x1b1c4928b310c31 0x93c0c786550f72 0x13342ac85c9064e))) (q (q (w 0x63c3db44cd8a5a 0x2bec628418f899a 0x1fbc49c882a899b 0x63c05f85790436) (w 0x8ac2e64655813e 0x17360c7821b0fde 0x178c2e684cd1059 0x86c3f7822b0caa)) (q (w 0x7740c780bf0aba 0x86c0c744cd813e 0x2da418b8b868b9b 0x54c45a894f0662) (w 0x2f945dc865b0296 0x27a198c08504ea 0x13342e687ef167a 0x17362f187ac899b))))) (q (q (q (q (w 0xbec56983b5128d 0x173408a87a50f5e 0x27c05f855d0af2 0x13343db84cd031e) (w 0x63e07389b6813f 0x133643c80a10f31 0x173668489d11409 0x19563ca8b190f2d)) (q (w 0x27445a08b191a51 0x1e3a2e6c5cd0caa 0x21ba32ac5591a9e 0x156432a89d11a9e) (w 0x1e5a266c201099a 0x1e5a32ac0bf121a 0x86c26646999216 0x89404f85c90b9a))) (q (q (w 0x8ac3f785cf0af2 0x152c3db44cd8caa 0x2f422a5c8e50e96 0x1624019829712f6) (w 0x152c10c87d28b9b 0x238426680bf0b12 0x133c225454b817e 0x142c61988348b9f)) (q (w 0x1b5c2ea85d7045a 0x1d143db89030d4a 0x1dd4472873f0e96 0x228405f8895103e) (w 0x13343f78595017e 0x173443b46558a96 0x22843cb84cd0caa 0x1ac41a45cd817e)))) (q (q (q (w 0xd2035c0bf08e6 0x1654429881f0eea 0x2a8c34d81d310ee 0x2fc41a80bf0f6e) (w 0x276c03280bf112a 0x152c3f7806b0b9a 0x2fc3cb8033099a 0x1e5454088748067)) (q (w 0x183c14b898e806b 0x342450283770b06 0x3ec564877a80cb 0x2a243a580810d4a) (w 0x1e643c783b317a6 0x15742ac824f1a1a 0xcb429f8cf480d7 0x1d1421f86d70916))) (q (q (w 0xca41d98bd310e2 0x20543b5883f10f2 0xddc3d68d3710de 0x16142c0806b19b2) (w 0xd403284971632 0x1564266809f0b92 0x1ae01985790aba 0x1ac01a8aad00c9)) (q (w 0xcc2bc809f0b92 0x9341098638806b 0x1dd4194406b81ee 0x4a2109c853103e) (w 0x223410988a10436 0x1edc045816500d6 0x80c1008883106a 0x22540508d6d06ea)))))))) (q (q (q (q (q (q (q (w 0x15dc01a87971682 0x172412780330ab2 0x5c00a847a8067 0xd628281ae802f) (w 0xd43be815718ad 0x11cc2d58cad0f2a 0x4a6307867c80d7 0xf8420681b70de5)) (q (w 0x15dc536878d051a 0x293c4208d5a8427 0x1d2c11589030d4a 0x16c4267805f0e7e) (w 0x1e4421a8c7b18b6 0xeec04782130932 0x1e14094878f023a 0x1d6c2bb858900d6))) (q (q (w 0xcc3c587970f06 0xdec56d406b9ac2 0x1a2109c09103f2 0x2441bd84cd8136) (w 0x113c38385b08a97 0x152c43445cd886a 0xa6454183528c73 0xc6c66d878d1a1a)) (q (w 0x7e461281470626 0x1d1436f8705011e 0x142417a82ff0e7e 0x324c38683610a02) (w 0xde43c284070f22 0x1d6c2c485ab0b92 0x1e421b0c1dd0f06 0x1864492878519ca)))) (q (q (q (w 0x93c3ca83610f1e 0xd862c485ab0b92 0x1e3c5368d4b0f19 0x1e4c1b08b19092e) (w 0x1ac019878b0f2e 0x5cc0ad863486c3 0x336c226829d0866 0x1d140a386830e0a)) (q (w 0x16bc41489370e96 0x324c26184fd143a 0x219c431886503ba 0xdfc6a146358b12) (w 0x24446046358c6a 0x18d443482130cab 0x84e1b0806b0066 0x271c58e82df10c9))) (q (q (w 0x172412782130c72 0xd8403585ab0066 0x84e1bb8d5480d7 0xdc46b646358b06) (w 0x18d443486399682 0x1ac01186190af2 0x16ac01985c9049e 0x84c69e406b86c2)) (q (w 0x359c011857900ca 0x18e401140658b92 0x1ac03288690a96 0x172412785ab06c2) (w 0xabc6bc40658066 0x31343c781dd023a 0x8846c08c8e80d7 0x1814498878d023a))))) (q (q (q (q (w 0x31343c7806b0f2a 0x1e3408e8c8e80d7 0x2942109cc4d0f1e 0x84c1b7808f185e) (w 0x1e4c556879503ba 0x1e2c3cb879900d6 0xb2035c03300ca 0xb604888cf06fa)) (q (w 0xcc032806b10d6 0xabe5408d388427 0xabc1b0c37d11cd 0x93c10980890046) (w 0x84e03580330b92 0x8a157c3cd0119 0x17241b8837b1682 0x2d0415780228a97))) (q (q (w 0x21a4450854b1ada 0x93c032806b0426 0x1dec032c0330b92 0x19401687aa80d7) (w 0x1943db803300d6 0x19656d81f88067 0x114c0bc829d0a75 0x1a844a78a0d0c9e)) (q (w 0x131c0a8869d0d3e 0x84e307871a80d7 0x15d2157ccf30681 0x46222bc34108ae) (w 0x182c599411983b6 0x34e404f8d288a97 0x2d3c59446358b92 0x219c31cc5890986)))) (q (q (q (w 0x1b1e43588630f56 0x20cc2ac855d17c1 0x1b1c04f80bf113a 0x1fbc48080b68d8f) (w 0x4540fc82190102 0xd340db47078066 0x2ce4552869b02c2 0x45410c87ef0456)) (q (w 0x217c62d828d0f8e 0x183c58c8a1f10ca 0x2fc3d58589004e 0x20a443588630066) (w 0xd3601986c7017e 0x183c58c8a1f1409 0x1b1c2e4834d0e37 0x29449f434d8066))) (q (q (w 0x353c11283e10402 0x2184435858919e2 0x1dfe1a680bf0d8f 0x19ce2ae82750ce5) (w 0x19ce3398d3b1059 0xcc3398d3b10f9 0x20dc4c588848ce7 0xcc339888f0f72)) (q (w 0xd361a6877f0d8e 0x1a9450b8b8519bd 0x9e439f874b118e 0x19ce2c485cd14e2) (w 0x142c5418531149d 0x15dc463890308ee 0x5d40ae8a6a8d8f 0x196433c8c0f016a)))))) (q (q (q (q (q (w 0x19cc1d783c30d8e 0x45450781cd03b6 0xf0e1468027086a 0x19ce1c5831906a5) (w 0x2e9423c84cf0a61 0x253c46889990a63 0x2d455281db0cb6 0x1b1e0138115141e)) (q (w 0x11cc3bfc3790bb5 0x24c4ff8cf09083 0xf0e1e186c710de 0xf0c00b8d7716cd) (w 0x5e08a84350aee 0xb9c41f8adf1085 0x205c1dd85cc8787 0xf0c2c4801704ce))) (q (q (w 0xac41c88b6c802f 0xdbc18d8b47146e 0x20b46a8882a8b9b 0x172442085cd002e) (w 0x5e23982970b12 0x231c3528a09142d 0x22c2363c73f0e96 0x16bc5d28479099e)) (q (w 0x52c0a981150d8e 0x1c1e3838c888297 0x2eec3b688170295 0x162408a87070d8e) (w 0xcc013814708e6 0xd3400b88410786 0x14c42d740178066 0x2d40ed865b11a2)))) (q (q (q (w 0x4542c48aa5147e 0xf0e1b78c7c8297 0xd342398297002e 0x1fbc69f882a802f) (w 0x4a410c85cd105a 0x172400b88330f86 0x4fc2c48c5b069a 0x5e23982970aee)) (q (w 0x56c12b88bf02e9 0x4fe1008203044a 0x197a109c3790425 0x2d400a85318fc2) (w 0x9c09f80930296 0x4a45d54015822a 0xaa4155884f1a9e 0x76c1728043054e))) (q (q (w 0x31b45078015039a 0x18e408a80270b12 0x354440b40158066 0x5440e88150252) (w 0xd342c480330c72 0x173469e8296802b 0x29409f414b86de 0x54013811518da)) (q (w 0xd5200ac033069a 0x18e441946c78632 0x352c41646398426 0x1c1e019882b0c72) (w 0x93c38386390295 0x20c41a680330b92 0x1eb200ac017002a 0x1b1a00bc7af1a96))))) (q (q (q (q (w 0xbfc1008b2d0126 0x89411785d105ea 0x7640d78bfd0e1a 0x32d439f86df0b12) (w 0x130c09e87450e0a 0x8be0478064835f 0x15e40d786398f3a 0x6be1bc875d0f5a)) (q (w 0x1b1e3bf82130f69 0x5c3638115035d 0x5e00a834d0066 0x6be23982970785) (w 0x2ff21e1c36f0c71 0x2a3c11283c3022a 0x16243d982130f6a 0x172412781af0296))) (q (q (w 0x6bc00b87a4835f 0x5600a834d0066 0x5e2088c2b0545 0x77455089f318a1) (w 0xf0e6a38b28835f 0x4a4445863983ba 0x20bc01980270253 0x197437b88e28d8f)) (q (w 0x8941008093016a 0x21f409183e11562 0x9c43885790d8e 0xd343d8882f0066) (w 0x93c094814a8d8f 0xcc2e4882f004e 0x543d8834d0d8e 0x84c31c889c802b)))) (q (q (q (w 0xd3401383790bb6 0x4a600a88370066 0x31b40ad85310169 0x9c10081ff0126) (w 0x4fa109c0330246 0x894247809318da 0xcc09180270426 0x123e0e98a0e8427)) (q (w 0x221441b821310f1 0x1ee400a834d0252 0x31b45074129802a 0x20dc01381dd022a) (w 0x52c3d4889d0f72 0x84e1a585c9049e 0x1adc5f1813b0541 0x4a209dc0270cba))) (q (q (w 0xd3401980150426 0x9c0ee8a0e802b 0x18d405f882910ce 0x84e30789268253) (w 0x27c2094c3730252 0x7745948829117e 0x332c433434d813e 0x4540948405069a)) (q (w 0x7740498a3e8253 0x20a443380270402 0xdcc1098635017e 0x14c604f8cca869b) (w 0x2ca404980810159 0x219c013820103f2 0xd3420285311052 0x2b608a8129028e))))))) (q (w 0x1e9404f8afd0f69 0x2b611280ad0f56 0x219c5608b3110c9 0x1eac3ac85890b92) (w 0xcc05682130eb2 0xad802a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994135250518020),(2,11953940565911115702281),(3,9887797121270665052173),(6,16711630906),(7,9298280537558256099353),(10,1135044010596884545),(11,29319919473868721944264712),(17,1144037463540572278),(20,9740205143287027277828),(21,9740205152083120300036),(22,16711852185),(25,8523358232),(26,4686036006804967137325),(35,13540261456164526620678),(38,12953436304),(40,30830486299435568262791184),(41,1711436586065731629),(42,11678236816),(45,11419241680770494336881260865708833897926850265094),(47,83566776385560),(48,572025878663061589),(49,980554900165229981190756499462),(50,118761551405204),(52,118757524684948),(53,97020466443138347389263913),(56,77380144857966264442298513),(59,139104127623397),(62,628948804444721803116758417595),(68,139104932864153),(70,120960776315033),(75,2072634),(76,152837887868951),(79,69826572361793),(85,8707908163813708038348),(86,76171514127696818277949505),(88,1261054629270200342),(95,1121466134123159617),(97,13134545706773861965860),(98,2150175607069896720337866078683142),(106,1026915278745280556),(107,1121523316178034841),(112,1585320401322631191),(113,4685981958111075426377),(114,14093884496544901898271),(116,21103360625242458861541463510336348166),(118,103367511432038389123637279),(121,126940679326662691903455254),(122,1535795100147032132),(123,105014032015508),(125,1144032515738517652),(131,10478164997470417002516),(134,9445881521097787760833),(135,292183169190877664491053121606),(136,123616244075262640916799494),(140,175926222856209),(141,129660873150808442737401864),(143,1441187617638129681),(144,4612217496515839189062),(146,1441214009675620369),(147,106114550341785),(150,720660063085305865),(156,123158188531864),(157,69955004806081515492473335851950350361),(158,208915733127276),(159,5534315978631049117704),(162,124825391170226766032961571),(165,628949711471114393868891234496),(170,30225580658762185879633924),(176,124825944770738150538100809),(177,1441214007528112169),(180,8117522257818525302908),(192,65798611401359282513404559324264660998),(193,12618104422856248696902),(196,128654404575399),(197,128655344099495),(199,3173191286739557343248),(200,118780688316700323622436870),(207,103367511472574634396368969),(213,13208400238163494576175),(214,25390246441303525124259844),(215,279803768023161519358488158233),(218,1148554808472903833),(219,124826276879686571702018118),(222,1080995317913796785),(223,303125),(224,16040427691),(232,4353895527688249712713),(240,130307564798179),(241,132503030833310),(244,9445818464105129156753),(246,19608202276108986149908894951907295273),(247,131954281685164),(249,38387305919409498479984711),(258,10331032386649173729288),(266,12618527766169493626902),(278,14093884496543895527471),(279,14497259693),(284,4612194984565083340848),(296,1589814653826416708),(308,15237974445029845393470),(309,262469585527588075253608267780),(310,30529029805962833669701636),(317,12544240884268099280916),(319,11953868503918762827780),(320,11953940561512800755716),(321,11953940565911115702276),(327,34155881083305464107999273),(328,179227241021511),(329,179227241136199),(330,1753287),(331,1884359),(333,15532622436356573536329),(342,15053020595190753755202),(343,70730610047153344981147858),(346,34156213048133198765490208),(347,1148550412104351937),(349,15705260236),(352,1270060728543592475),(355,1607835650211070020),(360,128452353245149422426816524),(364,1121523316177928356),(367,1157562008801550489),(372,6087718304690961907720),(373,37783101291044113534853193),(374,314474553079800153035560886345),(375,1585329197751697425),(379,37783433377473435775082532),(385,12396644407632368042000),(386,12396716465226405969936),(387,12396716473473078755344),(391,131956429430988),(392,123159329734800),(400,140202900938967),(404,20771662138204163540983990606809604102),(405,2393574425531799634104970014957638),(408,18777394174305288948998133474478202886),(411,1139537714150580437),(414,34155733486834876093431840),(420,972894627433259077),(423,176480005865557),(429,15680196381248863150088),(432,139104932765849),(436,9482774990553374834841),(437,1035949974516023446),(452,1585335794821480473),(454,4685981958111746170921),(455,124826092304153396034289690),(466,12987079838376621940768),(468,1585336894333083680),(478,7261736540485657030424716431319110),(481,4169256921025168482312),(489,633902378470248625024712556756),(500,8032096675049588280127517135863814),(501,4169292959169445699609),(502,14462814860124271362078),(505,54500416845912502642017419343834628112),(508,9445881521099398373520),(509,1008928926708973726),(510,1144037465621479582),(511,1144036915530088606),(514,1121528813736173784),(515,136904701681880),(519,30528587061584316986499094),(536,140754468954238),(552,309521886043794948981476892708),(554,33249260460541388196724758),(555,75566460940097947514347730),(565,1062978720246833316),(572,25502392411),(583,2398279414107877933064),(594,124826092376219787239112746),(603,292187098531859823111512309828),(610,633902378396452638231413375134),(612,4003153924592726426188447635123972493644734530),(614,14496768148),(629,175928370536496),(632,1139538264443338925),(641,18777597010780121137247816918254010372),(646,1878068670753316884),(648,13503584177088541573166),(649,13503584176538450182190),(652,77380144848958513820860591),(659,1080995317913796782),(660,1144046262788374702),(661,1144045712696983726),(663,126941897095542867908812885),(675,1148550411768570033),(677,9335178533710396661980),(679,1148557009912447166),(687,1720444882952634419),(694,15237560108916392214578),(712,136347025678385),(713,15237506057473788264470),(715,15238541878790879404052),(719,138002401026172),(731,626473528607690908850982633620),(734,89471357796391453502808072),(736,10920801280799883444249),(741,4103509998749566658334531033603039021064503302),(742,76775977051021534723481798),(743,13134644785966536564804),(748,4169419077552741883929),(753,139104932864215),(779,72543445158030259979558956),(781,1193490187418648580),(782,14352044320389790793794),(783,1769950939722072068),(784,1787965338231554052),(785,386576056485764172289083108724077131513860),(786,14610172612439680614406),(787,1842008533760000004),(788,34156213151728085561057297),(789,14351918195407746891782),(790,37783101313557162728202281),(791,139647976980564),(792,4169347006763221983257),(793,3547417),(794,8855401042257598406721),(796,508942494772437000),(798,3219725),(799,193138595101796557928003584004),(800,5152044032257279179542126351687710),(801,14462598659850004201478),(802,126035018123768025208995866),(803,14794640053176776130566),(804,3481929),(805,15089787958356128956422),(806,3481959),(807,3481969),(809,3252503),(810,125358621163673),(811,9445881521098324631742),(814,3449113),(816,4612235504315533565974),(817,120960776315090),(818,3186971),(820,3350811),(821,3416349),(822,3547421),(823,3514697),(824,3514711),(825,12618104422306761334854),(826,76171514105143635567362132),(830,140754200305877),(831,139105067114622),(833,3547433),(834,3219755),(837,3416365),(838,3481901),(839,3547437),(840,3383611),(841,128657491853352),(843,3350847),(844,16644554776),(850,3547457),(851,3006801),(853,3252549),(855,4612068869480053415958),(856,3991994022093142498183660141172383771250524166),(858,1873541430350757956),(859,3449161),(860,14499618272979467206722),(861,3285329),(863,9298226494919463764161),(864,1130522268021588116),(865,14610298737421724516418),(866,208915598860385),(871,1067470223769706644),(874,250090185208498724754474344468),(875,3449173),(877,563009332754137113),(879,3383639),(881,30528771529030002891366470),(883,140200283291802),(885,137454725931218),(886,1148547663124029610),(887,1724931987959431193),(888,1616842849465811012),(893,3514721),(894,10478313637151122866196),(897,1878069771338817572),(898,3449189),(904,4612194984565418827824),(905,130307765665957),(908,10920927381589718278152),(909,1144051210724843639),(912,1139547611097522392),(913,37783433323401100503883788),(918,140200283291799),(919,111225344823623436009480237),(922,114861087508179586625798180),(923,13134590743870720811049),(924,3763523139640452431888),(925,1337631218984419376),(926,13577312604387119833129),(928,14429765785),(929,218258829721623),(934,38387564200849226951278651),(935,139104932790465),(938,14130669882906021273638),(940,4686035991409254187033),(944,1121523315238412441),(947,124259781009618),(964,136905372737751),(975,140204444491929),(977,14093884494345543311407),(994,13134617770966043172905),(1005,32644723813294625893433412),(1006,140204444623080),(1007,5132066193082741516410130172026905),(1010,10330847735215691055112),(1011,4686036006804966998061),(1015,1523770),(1021,972895731307429959),(1032,309521886228262389718572482633),(1037,13577312605488040910893),(1040,1891573970264989721),(1043,1121524415822856232),(1054,4612235519711716876368),(1058,1139547060871864533),(1060,132504104607902),(1064,17114325136),(1066,12953575568),(1068,127006546272400),(1070,9371954914522669039766),(1107,1585320401255981088),(1108,1585329197751574560),(1109,15369347225),(1110,208915598770235),(1111,1135036313546424524),(1112,262470492037476332791580901380),(1113,35666780080896418228256788),(1114,3416405),(1115,10920981434130827100168),(1116,1711436586065731685),(1117,3481957),(1118,3166831055063687135480226230592248869193646086),(1119,2629929),(1120,15302230164),(1121,1360021),(1122,1884309),(1123,3383655),(1124,2941285),(1125,1126028565139980498),(1126,1360025),(1127,140754200207513),(1128,3416445),(1129,3121473),(1130,1035945573583085612),(1131,209461327675424),(1132,37783433305407044301864985),(1133,3514709),(1134,1121515614495227976),(1135,1445706063625732116),(1137,1585335794821480480),(1138,208915598884949),(1140,1896041834153713672),(1141,999917878962200774),(1142,1724940787072729168),(1143,137454121869525),(1144,1139547061073256666),(1145,3449175),(1146,5152348602988588149141432323162260),(1147,1008923972261961824),(1148,542249776619250733435481800708),(1149,16779067605),(1150,12987079838376689066016),(1151,516119),(1153,3383679),(1154,1441205211435089968),(1155,1585320401457291329),(1156,972895731106496665),(1157,1556633),(1159,38387896287284599861264432),(1160,3121521),(1161,972895731307823254),(1162,15237582624166085443646),(1163,563009333559427137),(1164,4612235510914550038560),(1165,584377824689841339382474907852),(1166,1035945574925262912),(1167,2892097),(1168,1445708813008863264),(1169,4612172457769041264672),(1170,140754200355045),(1171,140754200436965),(1172,1153058409979617496),(1173,1481701871268839432),(1174,2150158270771006118235229424582662),(1175,12987070831176964505632),(1176,140754200223957),(1177,3137889),(1178,314473646569911886701293961296),(1179,1343641),(1180,38386531048055517806403609),(1181,15436800149),(1182,1884310),(1184,1153058409308528856),(1185,1157541660923265108),(1186,117108324352148),(1188,14295449750),(1189,1531271707766587412),(1190,292182262238213496642069905476),(1191,3416421),(1192,1711436586065551445),(1193,9445872506202085826686),(1194,34155881083312061513310249),(1195,140204578652364),(1196,120960574849172),(1197,2924885),(1198,1153061709118554305),(1199,279803768797938281253171437600),(1200,1607853794636169308),(1201,1878069770600488980),(1202,208915598639163),(1203,118761551593620),(1204,1711437685778587693),(1205,12544200348022356475909),(1206,1148557009375518910),(1207,1153061709319864540),(1208,1153060609606656197),(1209,2089119),(1210,1153060609605869661),(1211,1062977070912282820),(1212,118210453528729),(1214,1585320401323032601),(1215,1441256888481480736),(1216,17114292374),(1217,14093884496543493054526),(1218,9408979025751650787518),(1219,279804977834492407918379769892),(1220,2576168106353008928520021565685768),(1221,3726679198787327827993),(1222,963886876476629076),(1223,9371954914522669039769),(1224,11585127269531094761514),(1225,12618104422856248696854),(1226,13577312604388260847633),(1227,25994340245071138465562628),(1228,1603340847884836900),(1229,12987070831177568526368),(1230,1139547061341757658),(1231,1035945576267440212),(1232,77380661366798129219289281),(1233,1085496718383685828),(1234,990912329042010308),(1235,11806425167262682292249),(1236,1085496718383702214),(1237,9408979020804519690448),(1238,120960574963908),(1239,37783433354953237272592409),(1240,136905372795073),(1241,136905372770497),(1242,14021128846213328445476),(1243,3173191286739758669840),(1244,2629913),(1245,594280738437862327375974727721),(1246,6124611792837776973844),(1247,3514649),(1248,13577312605488040771629),(1249,139105066270805),(1250,16979066920),(1251,140754200305817),(1252,10330505466592283009044),(1253,1144031961552691283),(1254,10330613570576129925140),(1255,140754200223897),(1257,15385039471619370197028),(1258,12544240881519320178708),(1259,10921148057971190833160),(1260,11806425167262682259481),(1261,16980574252),(1262,139103522553920),(1263,12544240887016878317593),(1264,10330613566177009647636),(1265,12581165902560712269860),(1266,279796514172965306069961351188),(1267,13134568225872584286281),(1268,175926223028249),(1269,1761446),(1270,12618036868861838139465),(1271,12987016787981905764384),(1272,10920801280799883427865),(1274,12987016787982039982112),(1275,14093884494344469569567),(1276,1337604827618082848),(1277,19647332181198188591710216),(1278,1157562001888608352),(1279,1228863),(1280,34155733455309678701953072),(1281,9482747966750614061140),(1282,139653413519479),(1283,1715930838434857028),(1285,87971199090824),(1286,3449129),(1287,2398292924906760044552),(1288,139104932921537),(1289,77380587633869977712107732),(1290,3481897),(1291,13208332683068834390054),(1292,1261042532427702280),(1293,1085497817693896828),(1295,140754200305879),(1296,8412553061708635938874),(1297,562996688168902681),(1298,37783433354950489835978772),(1299,1531274456545517588),(1300,9445872513899808170189),(1301,1531291499445788692),(1302,12544348973407935283220),(1303,31133492715770148257054724),(1304,208915598770273),(1305,208915598762029),(1306,4612172462718655553572),(1308,4612235510914080219156),(1309,12101501001654193168401),(1310,139103926198485),(1311,2398292919958219440136),(1312,208915598680123),(1313,2941225),(1314,3121511),(1315,57428330327222574518034505),(1316,31133308234820811571667012),(1317,140754603065531),(1318,12618253054838091432006),(1319,14093884498194169839678),(1321,140203706269883),(1322,954825249919762513),(1323,13577312604388260913200),(1324,1080989263283986477),(1325,12618104419007823659030),(1326,1878069770264944708),(1327,4228177943),(1328,1157562001888378944),(1329,15975628001106890792968),(1330,12618577332155284381778),(1331,995415928669397190),(1332,1531274456680013844),(1333,1764762774112797123438590556241924),(1334,136904768676053),(1335,1153061709118488743),(1336,208915733127260),(1337,34155954888303855178162196),(1338,70428046519326764671738004),(1339,1657456062095818800),(1340,1153061708111863998),(1341,58492968690803916469930165103328043077),(1342,194072191909980),(1343,945862360236710454566627057729),(1345,2576128491667288936085706539925510),(1346,1148550411903049915),(1347,999917878962077849),(1348,4612235508165166907412),(1349,12101528030949210136584),(1350,1531332181376016466),(1351,1761470),(1352,309521886043803961129003819081),(1353,12101519022649973981192),(1354,12961311744027297408778765592730583044),(1355,14021056788618216644628),(1356,1148557008570163405),(1357,12618144956902162473030),(1358,1711436585126035539),(1359,1153061709117382719),(1360,99136086609449551411879961),(1361,1441187619047579689),(1362,2398355970353002627080),(1363,292182262238213470250569220116),(1364,9335119974269178150956),(1365,140754200436967),(1366,139104932995303),(1367,1148555360107765935),(1368,314474553264218049226805329945),(1369,1139547611097506008),(1370,279803768023152512159233417241),(1371,107598567364772951415431204),(1372,1053962173263904832),(1373,1157564209166270528),(1374,11068532857727250366481),(1375,10920657160113913798661),(1376,38387896287281848531796009),(1377,2576128492272046993798200480104454),(1378,108211478892378172974243878),(1379,9187455935386055524416),(1381,633901773896694388112871923930),(1382,15237506057473788289046),(1383,3023177),(1384,14093884496544566927422),(1385,1531277205324840985),(1386,1052319159613538030652645515312),(1387,16779067607),(1388,4686035998007800373310),(1390,123314344747336099095494722),(1391,4685968447312595968073),(1392,11678310503),(1393,9408965510005369086167),(1394,139098421985304),(1395,1720444884832141391),(1396,37783433354953239219109968),(1397,977398781111894113),(1398,2576128492272047016320048250077190),(1399,76775645036654204836135110),(1400,90673421386678266010828821),(1401,38386973832963681820303392),(1402,14093884491596093177915),(1404,2393579379407576959946722193514518),(1407,1121526065091354788),(1408,139105067155660),(1409,1855533629716447300),(1410,16980410519),(1411,1139543212782600410),(1412,14093884482798926413883),(1413,1884375),(1414,34156139337729093447196720),(1415,34156213124705388285263897),(1416,15533239435549884096537),(1417,1761343),(1418,1884183),(1419,1139547611097506017),(1420,136905372786913),(1421,1153061709118038183),(1423,136903627317396),(1424,1080995318115123374),(1425,1139543212379906244),(1426,13134568224772871004201),(1427,14093884482798926438459),(1428,1441214007527940121),(1429,1531277205459083289),(1430,2576145827663652890332513010057222),(1431,1535786853340037156),(1433,9445872513900143747292),(1434,30528992835909094002163720),(1435,240189082819596848264240037894),(1437,139102448681024),(1440,139654621479031),(1441,8707854107422026203217),(1442,16980574272),(1443,1121518367436087494),(1444,1441187618846269481),(1445,1603343596932341796),(1446,14093884496544566927454),(1448,14499438111950129643524),(1451,12986944727638082101280),(1452,623959260669640768609394696217),(1453,106390158108042179981795401),(1454,1153058409173860519),(1455,208915598811243),(1456,193520556695584),(1457,154485746286624),(1458,202317723459632),(1459,153933775577095),(1461,11806488200064876781609),(1463,175928370536510),(1464,1148550412170936464),(1465,1603340847750127651),(1466,139100703686714),(1467,864785694038827049),(1468,1261030437329993745),(1469,319511),(1470,1333088032106143752),(1471,1053962173800874068),(1472,1441205211435089945),(1473,1135035763589218428),(1476,17114341526),(1477,17114341542),(1478,17114341415),(1479,14462814868371346866222),(1480,119989614136314952797143046),(1481,1333091880732483592),(1482,10920927381589449711621),(1483,124826092412243085021896739),(1484,1441205211434975257),(1485,12953026600),(1486,564532698138107373520033136656),(1487,34155733455309678701953065),(1488,186923151433795),(1489,193520556802127),(1491,12101424440460527869977),(1492,116561185243180),(1495,208915598581819),(1496,83573017853976),(1497,194068164886560),(1498,15385147566806989971476),(1499,11806353092075116109849),(1501,208915733127265),(1502,563017030140936224),(1503,1153061708514549982),(1504,886468435639804847612737404950),(1505,1531292598621872148),(1506,10330325317109160247304),(1507,1603340297994346537),(1508,1715922041267961924),(1509,562996687229378585),(1510,16779067611),(1511,309519165702428369790238531609),(1512,1013431976379072665),(1514,140204444549313),(1515,106390084321065884673712153),(1516,15637995687),(1517,37783101264013718066782233),(1518,1153061707440677054),(1519,4612235519709703151657),(1521,84628386370172851560062996),(1522,10330559527382212223001),(1523,37783433354955438108090436),(1524,107606942218116410311876681),(1525,13134644785966536302633),(1526,89470841044359160527003656),(1527,1715933587817988176),(1528,4612235519711716933712),(1529,14093884496544365551703),(1530,9408979025752724644060),(1531,4612235513113841344553),(1532,139104864952383),(1533,487338852971504678199288353649029175386120),(1535,4612235519711716933680),(1536,4686036006805437251632),(1537,1950141653927010312),(1538,9445881521098995515567),(1539,14056563113100126093320),(1540,140204444418241),(1541,255925562459823666745485889574633388269659750064504836),(1542,262473817026211141840735059974),(1543,1261030437799796741),(1544,3023169),(1545,1139547060871897309),(1546,12101424440460393652249),(1547,15436619926),(1548,61151302975540655438302022750599249936),(1549,131957033566311),(1550,9445872508951536042110),(1551,11843025890645781979144),(1552,1445681871416770568),(1553,4686036006805302992944),(1554,1026939476592181396),(1555,202864257794080),(1556,89464679944441726964629529),(1558,140204713124056),(1560,22064667280065436634521622),(1562,1212453),(1563,1884313),(1565,126456589303958),(1566,75264340179174478960689301),(1567,140204712935634),(1568,137454121836757),(1569,10330856742414945779720),(1570,139104932995301),(1571,136904298897601),(1572,1343509),(1573,15975209156996300570649),(1574,139104932864213),(1575,849262534061933689622128803881),(1576,11806353092076257017881),(1577,13577312605487772540976),(1578,9482747966749674209344),(1579,1745060),(1580,1157562000948854848),(1582,1589806406750830624),(1583,5192928283521507985457252730798112),(1584,108203214782563297027350601),(1585,2693517402825455640601),(1586,14130642845363660521497),(1587,563017029469773844),(1588,15237542090120171896902),(1589,534836342184368728903346888740),(1591,1157562001888510016),(1592,4538362960727622598678),(1593,140204713124072),(1594,314473646569853337156889067552),(1595,9482747966750479515712),(1596,37782916823603376439337033),(1598,118761685950662),(1599,9482747967849185853504),(1600,9482747976645279006784),(1601,1157562008532287552),(1602,1157562001754292288),(1603,9482747944760381505580),(1605,9482747982143776850032),(1606,9335106469518751998149),(1608,563017029335531545),(1610,1711437685778685997),(1611,1661896990164615260),(1612,137454994415826),(1613,563009333559427097),(1614,4612194984565418827801),(1615,2924887),(1616,68010305578557651431817352),(1617,4612235516961394171929),(1618,14093884498194169970782),(1619,1360031),(1621,37783433323425292444311597),(1623,14899929286),(1624,15772451013),(1625,1878069772278399068),(1626,195720318328899),(1627,2576175530366135176594904024555526),(1628,4685981958111478079561),(1629,76775977105068579482140870),(1630,12953542822),(1632,136353602519124),(1633,1144042962843959422),(1634,12101573072442572193860),(1635,9372026979813892472872),(1636,972861642219094049),(1638,136355147104460),(1640,9482747975546706985060),(1641,1157561452132696160),(1642,9445881522747860492493),(1643,1157548810836099116),(1644,136903761911961),(1645,13134644792563807584292),(1646,125358822826132),(1648,14093884498192760496190),(1649,1080987062314213425),(1651,1135043461647204461),(1652,15385071001764564074516),(1653,9408965508355698958553),(1655,136904768659655),(1656,572025878662881342),(1657,1053968221517553861),(1659,631425288764845945698136006820),(1660,1139541013557977306),(1661,139104127590618),(1662,226507784929372),(1663,140203505000658),(1664,136354878636151),(1665,1139539913710534820),(1666,1148557009174143198),(1667,77380661411835224602017982),(1669,1144031965982154816),(1671,71335257478451739890499797),(1672,1121528813736173721),(1673,111225344864155832655814697),(1674,140203235942544),(1675,1035945572240908312),(1676,9224403481030506987717),(1677,1157565308677783648),(1678,25942680003083386751714930726305629449210267017222),(1679,1117025214645706970),(1680,1117025214645616684),(1681,1144052858179518583),(1682,1144037465016688736),(1683,1144052859253260407),(1684,1144046261109710960),(1685,77380661380309475307012256),(1686,4612194975768184750125),(1687,5497692750995251699794),(1688,8671001163216125796516),(1689,9445881514501053145239),(1690,1148555359436914863),(1691,139652338999368),(1693,38388006994764591360647193),(1694,76776087826065418050273472),(1695,572010484829003835),(1696,7896161296496068403240),(1698,9297731023634443182152),(1699,1445681871416664072),(1700,10920927390935567114248),(1701,572025878663061569),(1702,15827815375333176713248),(1703,563017030140936257),(1705,8264916016938707460137),(1706,977398777151930452),(1708,31133566511757491043901476),(1710,108203214751035348977229859),(1711,118761685459092),(1712,1253479),(1713,13134644787066249257001),(1714,118757994471572),(1716,4685981958109330366505),(1717,1720506457818644542),(1719,178283314409011058047648317444),(1721,9445868009742907645977),(1722,12987016787981436035104),(1723,2941209),(1726,76171514199761558939803673),(1727,1139547603445751871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c4168cb70f5d 0x4a605f8d3b0eda 0x24c3e381d3147d 0x9c10081230432) (w 0x4a441488610f56 0x307c5514129844a 0x48c10c87c703a6 0x20a443087ab004e)) (q (w 0x3ea094c1290eb2 0x2f8c42f80fb8102 0x1a7c481865d19c2 0x1eac09182570d36) (w 0x8ac3ac882910c2 0x172412781290fde 0x1e72056c0ad0066 0x2082094c7b3006a))) (q (q (w 0x84e0ee8177141a 0x4540e98c2104b9 0x84e10c82130fa2 0x20c441980350f85) (w 0x8640198213004e 0x4a609487b4806b 0x23a2109c3d9168d 0x20c434f834d804e)) (q (w 0x16240ee8ac104aa 0x19743f281f884ab 0x74c4fd869f028e 0x1f4401381151546) (w 0x24c11282551066 0xd40ad820303fe 0x101420382190252 0x2b400a803306f2)))) (q (q (q (w 0x9c08a8a3e806b 0x954588869e8a63 0x95611581d316d6 0x26ea2edc027116d) (w 0x2b40198255045e 0x95600a84070fde 0x101c12a822f0251 0x5420280ad002a)) (q (w 0xd601a80ad06f2 0x9c4688bbb1059 0x45412e8a3f0d3a 0x24c3e5812983a6) (w 0x8be3d782010432 0x1d2c0138c030401 0x352c5dd87ad1056 0x95608a8225045e))) (q (q (w 0x354c5f646c786de 0x1c1e41680270432 0x20ac250822d15d9 0x33842da841310e6) (w 0x175452783bb04d2 0x16242e48a051206 0x8b438387ae845b 0x197450686fb16ce)) (q (w 0x1a7434f86a311a2 0x454116c2570d36 0xe22134c6c706de 0x16241f08bf31266) (w 0x1f2404981288d8f 0x1b1c3d682190402 0x4a61b78225045e 0x23442ea86c51a49))))) (q (q (q (q (w 0x95c34d869d1206 0x8be2c485c9022a 0x10fc24584fd0252 0xdbc14a8269092a) (w 0x9a621d84768253 0x2a92362c5a919e5 0x9c1158115162a 0x51c09f46c7905a)) (q (w 0x20455281f90126 0x19744158be3004e 0x2e04558869f07c2 0x172450286c70246) (w 0x13f4117413f8456 0x4fc24a843f0916 0x1eb209fc22b052a 0x8ac09f87af15b2))) (q (q (w 0xdbc09487ef027f 0xd405680150066 0x45412a822c8253 0x8be2d488ee845b) (w 0x14fc28a897719e6 0x10fc4a0848b0c32 0xa541168255892a 0x244a116c5c9049e)) (q (w 0xc6c14b88f500ea 0x8b4383cd3d0d8f 0x4fa116c5c9049e 0x1fbc2e4824f0e0e) (w 0x540198129045a 0x11a201ac035015a 0x1e2469140ad89ca 0x172404f80bf113a)))) (q (q (q (w 0x227401386388253 0x4a44358379080a 0xd400a8033106e 0x2fb2094c0350f72) (w 0x1f5432c867903a6 0x48c1468219036e 0x17246918837004e 0x257a09fc87907c2)) (q (w 0x1f644e807d044a 0xa1419c859f0ae9 0x25dc1178a1a845b 0x93c12a807d045a) (w 0x225c21f8495110a 0xa5441b8123027e 0x21ac442887907c2 0x1f62e48d23017e))) (q (q (w 0x1fbc53f822b0ddd 0x4a4442801500fa 0x1b1a03ec033006a 0x349c05f886b06de) (w 0xed4074413f8b92 0x3a6091877710ae 0x169c2d48a1b1a1d 0xc6c2bf85750c32)) (q (w 0x10fc074886b06de 0x1724127813f092a 0x3a63dc8885106e 0x1a7c32e80fb17c5) (w 0x48c2e4824f04ae 0x1fbc1158837110a 0xcc3dc807d01d2 0x5601a8129002a)))))) (q (q (q (q (q (w 0xd631586c9060d 0x198a03ec151091d 0xc5c54440e986da 0x5040ca40fb8756) (w 0xab4313814902de 0x28cc23c84d501b2 0x2dc607813d14e2 0x1a2c468865d141a)) (q (w 0x45412e869d0d3e 0x22844298775103e 0x5441a8033004e 0x5410c87d303a6) (w 0x21a206cc0150f6e 0xcc3db88351272 0x4a600a80d90fde 0x83c10681430c4d))) (q (q (w 0xb3425080d3055a 0xf9c2c4813d14e2 0x293c2ea8c0f016e 0x1a4448188d10cba) (w 0x27a434d869d0d3e 0x214c3ba881f022a 0xcc11580270b12 0x1edc2e488771682)) (q (w 0x228406c87ef106a 0xe8c07440d3802a 0x22846788a711106 0x1a74468831b002a) (w 0x34c115803313d2 0x5606c87ef0252 0x48c4af40d39afe 0xfac43340d987c2)))) (q (q (q (w 0x4a631a80bf0f56 0x4fe03e82210f8d 0x9c3d58863022a 0x4a438d80bf0f56) (w 0x2fc43341298b92 0x27e438c41438c6a 0x2fc414416f83a6 0x21820cac5c91a6e)) (q (w 0x2fc3d5885f01b2 0x1d5206cc6350286 0xf84593898916f6 0x217c4308865004e) (w 0x1c8450280bf0f56 0xe0c2ca85c901b2 0x4a605481950252 0x83e438816f0f91))) (q (q (w 0x96a116cc4d0251 0x34fc43a422f9a8e 0x45411781dd19c6 0x34fc3e44255804e) (w 0x8bc0e982210f96 0x2bca12dc027022a 0x1eb4166c7af0246 0x2c9a116c22d04b6)) (q (w 0x774626882d18ca 0x313469f882c84b7 0x1fbc094822d1056 0x34c00a80330436) (w 0x1bcc4818d6a8253 0x27d424a843f0916 0xa542e487b5198e 0x1eb43d783e10f4a))))) (q (q (q (q (w 0x32ec6b48864845b 0x313414a85c90286 0xde420241438fbe 0x50e58b8142860f) (w 0x95206cc0d90329 0x34fc44041958286 0x96c415425590ea 0x50c06c8255032a)) (q (w 0x167415740d9988a 0x1eaa0a1c5710b36 0x1eb42bc80bf189a 0x1ebc091822c832b) (w 0xb320cac0d9032a 0x2fc3d58195060e 0x1fbc06c87ad0af2 0x5401981290436))) (q (q (w 0x27c41940d981a6 0x178c00a41299052 0x2654596419581b2 0x112432783e507ba) (w 0x27ec4af82b504e6 0x48c17d8ab50d42 0x1da4409886118a2 0x9c04f81dd10c6)) (q (w 0xc6c0478c24845b 0x24e4433425586de 0x4ea116c129045a 0x2a9434f80930ff6) (w 0x9c1f5888116de 0x4ee1b781150636 0x12042ba85b90cc5 0xc6c2e685851262)))) (q (q (q (w 0x20cc3a6883106de 0x1724116813b105a 0x540ca821b0fde 0x4ee01980d901a6) (w 0x2fc2bb8aad1061 0x48c09f422d9052 0x9c49c886310c2 0xcc10d87ef045a)) (q (w 0x24c40ca813b002a 0x5409d860501b2 0x15dc55687b28277 0x2fe04f80bf0f6a) (w 0x36405f82550f55 0x219209dc13b002a 0xad414585051976 0x77417d81af0246))) (q (q (w 0x1fbc49c886710c2 0x34c2e481290436 0x5406c813b0bc6 0x4ec00a8c450066) (w 0x4a6203829681a7 0x34c09fc36f18fa 0x1eaa069c0d90276 0x5406980bf027e)) (q (w 0x5205fc0d90276 0x4540b740d38436 0x8ac01382210fa6 0x1edc44680d30fde) (w 0x5405f88350066 0x4ee0e987b681b3 0x165456887a30b79 0x15c42cd85b6827f))))))) (q (q (q (q (q (q (w 0x19dc09f889b0a96 0x21a404083cd0002 0x2f946078b93016e 0x1dd440f802703a6) (w 0x197400a80d9106a 0x1a6c481869f141a 0x2d04019811504ae 0x1fbc11585c9017e)) (q (w 0x8843e987b701a6 0x220a000c0bf002a 0x2fc43b80011a7e 0x1eda000c0d30fde) (w 0x1fbc41a80331272 0x34e05f80150436 0x21a466083cd01d1 0x54000834b01a6))) (q (q (w 0x9c0b740d3817e 0x19445a8820a81b3 0x3a64db809902f6 0x3241f2855f0419) (w 0x3a451f413f8b2a 0x9c0e98c0f0236 0x197435185950246 0x1a44481813f0d3e)) (q (w 0x1f4c3db8b6f0d36 0x86c5fc82210fde 0xd2c4298775103e 0x34c44180150002) (w 0x601980bf106a 0x22e200ac18d0445 0x7643da40338b12 0x34e2b98662817f)))) (q (q (q (w 0x26420b7c59b1601 0x215a0cac1f502fa 0x25420d7cae70b12 0x158c357422b8b1a) (w 0x234454b422d8cc2 0x335c32b4255916a 0x8643eb87cb0f92 0x96e46888e50b0e)) (q (w 0x622157c65710ed 0x1aec33342b58962 0x7060e085e8859b 0xc1e40a876b1259) (w 0x17ac1d5c35f0b05 0xe0c2c143eb8402 0x11262fc87b4880b 0x89410080930459))) (q (q (w 0x11e632482a2845b 0x1eea240c48514dd 0x74443d448f8002 0x17a41fa8b7083a3) (w 0x20fa250c5ff0bd6 0xdaa258c2e30306 0x287a1b5c3f10ae2 0x13b43e9454b8bf6)) (q (w 0x167e0e481d30aa6 0x22422d4c1e30aa5 0x20e444c8a1f03a2 0x1c6c58c860f124e) (w 0x333415e892c83a3 0x16de40f877510a6 0x12c2183c83f060d 0x16943f844b185ca))))) (q (q (q (q (w 0xed406d45b98b32 0x2c4c10d88788b7b 0x21e22e6c7ef045a 0xfaa2f1c22d1626) (w 0x5740a243eb8be2 0x19ac45e81458292 0x24c05886590cb6 0x1f4c04287b71876)) (q (w 0x26744b782210746 0x225402b804b07ee 0x17cc4b683f90bd6 0x207c3ba889b0246) (w 0x26141f5888310a6 0x241a313c0011386 0x5c231ac5eb07b2 0x2de40c7463982a2))) (q (q (w 0x2141da80b101b6 0x1a7c335865d0f6e 0x214c5cc81230d3a 0x189c1f585911106) (w 0x89c00089c3130a 0x63e2f185cd044a 0x160420a853d0b8d 0x17a42f584050b06)) (q (w 0x88438943eb8be6 0x1d420a81f90b8e 0x10142c185810bd6 0x21dc2e6c5f10402) (w 0x2a42f189c3031e 0x63e1128001064e 0x269c09288a91a39 0x1a7c37b80df066a)))) (q (q (q (w 0x196c32e866b116a 0x178e04280b1076a 0x2a42fc8d7d0809 0x1602313c22d064e) (w 0x7fc4fe85e90902 0x2c44dc89a68903 0x195e11682190faa 0x195c3f882270bc5)) (q (w 0x189c44e84810246 0x24c00088570eee 0x8b445082250402 0x178e00787dc8903) (w 0x8b400089fd1ae5 0x269c0928d1c8c4f 0x22d434f80df066a 0xed432d865d0cd6))) (q (q (w 0x189c09180850162 0x89c15e85e3113a 0x168c2d085b91706 0x228410080930902) (w 0x1ddc0c7834b044a 0x2a9a092c22d10ae 0x34041ec8115010a 0x17cc4b683eb0bd6)) (q (w 0xc541a583270152 0x226a1f5c0011386 0x80404983eb0b9a 0xd2c11283270152) (w 0x14da1f5c0011386 0xcc450683030e56 0x171c44684b50c72 0x270c15e83cf1532)))))) (q (q (q (q (q (w 0x1dd440f88530002 0x29e40b344818802 0x8843e98481199a 0x15402b864b0da2) (w 0x1dd44298bdd07ea 0x56c2f484fd0bd6 0x1edc00089c31636 0x2e6448f86348903)) (q (w 0x81a2dcc0011386 0x270c2e685910902 0x120605483270002 0x10fc3db87c51119) (w 0x196c6808575129e 0x24c0588aa700f6 0x220c11087d30902 0x8a408a80850b72))) (q (q (w 0xf6410d87ef044e 0x17342c883150bd6 0x8941a580011386 0x16e61f580a9064e) (w 0x2e6434e88b51655 0x16e42fa88830b22 0xd2c00089c30b9a 0x2a4193822507d6)) (q (w 0x81e537820687d7 0x4960c783eb0249 0x63e4b884ef12ed 0xfae1e784f512dd) (w 0x36e08a808501b5 0x228a2dcc31311bd 0x21ea2f1c1250002 0x189e09280011626)))) (q (q (q (w 0x196c32bc8b514d1 0x89410080930162 0x171c1d180850c4e 0x8b409288a51386) (w 0x197405846618002 0x269c100869f0126 0x181464582210fae 0x494452822513fa)) (q (w 0x178e2f18001045a 0x30743dd85db113d 0x197c2078a151122 0x24c0ad80b11072) (w 0x8942e2820103fe 0x189c1168125114a 0x4962f186610002 0x8b645089631105))) (q (q (w 0x16ba256c4ad15ad 0x91c0ff45db91ae 0x189e49582a08bc7 0x804101824902cd) (w 0x1282333c0930cc3 0x128666688510b42 0x81a33bc4970fb9 0x91c2d285eb14ca)) (q (w 0x1aee21f8bcc840f 0x95a13dc3b104f5 0x13a4514434f869e 0x1b1e26c86ec8763) (w 0x2b8c1f88297195d 0x4ee09d87d28d93 0xcbc18b87430301 0x82c08380b1116a))))) (q (q (q (q (w 0x1a7c348866b0cba 0x214092869b0d3a 0x16ca0c0c58f0782 0x19ac46880df059e) (w 0x21408a869d0302 0x16da0c0c58f0782 0x41c2d981a90946 0x19ac46882530416)) (q (w 0x196c02b81810d22 0x1542b583170cb2 0x29c28f86af0162 0x4941b585ed0126) (w 0x214c3ba8085022a 0x2efc1a583c1103e 0x1fbc2d1858707e2 0x22d451340a78b4a))) (q (q (w 0x606129869d0302 0x21442f281e90445 0x1694450824f014e 0xfc45df85a3199a) (w 0x167c02b8180814f 0x146c2f687b710a2 0x21408a8125014e 0xf0440f88530eea)) (q (w 0x16943f7834b1142 0x2efc2d18ccd0612 0x81a053c6c907e2 0x29a436986df062a) (w 0x22841e0808510ee 0x60644d80a71a02 0x64c2b681f50c45 0x163c0658a25145e)))) (q (q (q (w 0x1dd415e81810fde 0xc54369881f10a6 0x1a94129805d01b6 0x18cc05b8003024a) (w 0x29a436e866d01be 0x22841e0808510ee 0x226c0538d01022a 0x91c6834181912a)) (q (w 0x28bc5cb4207950a 0x28940c982cf0c46 0x81c3f7858f0196 0x1dd468088950302) (w 0xc54369881f10a6 0x1a94129805d01b6 0x18cc05b8003024a 0x29a436e866d01be))) (q (q (w 0x21444d80a710ee 0x36e08a88a10782 0x163c2a984b51449 0x91c42887ef061a) (w 0xc5406d851b0bd2 0x1b7435282530392 0x226c053887714d2 0x45445083c1010a)) (q (w 0x6a431540db824a 0xec0fa863b0416 0x1fbc0c982cf0c46 0x36c2c385a5144a) (w 0x2dc06f805d0006 0x1a94319866d04a6 0x1b4c36e80950d22 0x21dc18a8a690d5e)))))))) (q (q (q (q (q (q (q (w 0x49445083c1014e 0x214c3ba8085022a 0x10a2001c89b103e 0x25bc2f38541070a) (w 0xc9c05483c707de 0x195c34e405d8d92 0x154c0e480a784a6 0x171c28b830d0746)) (q (w 0x4944ce8acb0942 0x21dc1d88085022a 0x17400089c30d92 0x444d80031386) (w 0x32bc24483208007 0x214429285e880bb 0x1aec27b40db80aa 0x29a412382ae8303))) (q (q (w 0x161c2c788b50fde 0xf0412b834f0d3a 0x21408a81251142 0x94c2dc85748327) (w 0x149a0d4c7d303b2 0x26142f38249095a 0x64c4e1852d07e2 0x12020fac0010006)) (q (w 0x17a42968527034e 0x30ea0d3c0011386 0x24c04a81a70a46 0x17a42f583d9154e) (w 0x64c4e18085022a 0xc5468080010006 0x35ba0d3c1f510ee 0x266405b827d029a)))) (q (q (q (w 0x253c32e894b0e6e 0x94c34e869f116a 0x22343e98a7303b2 0x4540928a9907d6) (w 0x1dd40018193010a 0x7d443b8895103e 0x5360d3885100ae 0x141c365864f1831)) (q (w 0x94c49686b90d42 0x6a40ec83ad077e 0x13842548a730fa6 0x333404a888d093e) (w 0xf641f78aa711e2 0x10040428115024a 0x214c3ba80011386 0x214402b8315103e))) (q (q (w 0x2c842f34207896a 0x25bc25a814d040e 0xc0c989c30a5a 0x340443b88950002) (w 0x5360d3824903ea 0x5341d18591014d 0x45409281f510ee 0x33a20a6c003010a)) (q (w 0x94c41a869d04ea 0xfac44687d303b2 0x69e4b784b51532 0x14840d3805d1999) (w 0x148460983f10bce 0x1eda02ec3f10bce 0xeb413e826d164a 0x22d44a78a691296))))) (q (q (q (q (w 0x1f4c0ec82530d3a 0x214c3ba82bd07d6 0x2140a6805d10ee 0x44e18125022a) (w 0xc0c9896f096a 0x1f140c141a7911a 0x2dc13e82910056 0x253c32e894b13aa)) (q (w 0x1a7434f86df116a 0x94c35686370d36 0xeb41df81d90d72 0x110c27081a90fa6) (w 0x15c0d38ccd093e 0xfd447880db111a 0x207c42983d907de 0x53402e887708e6))) (q (q (w 0x270c0928115010a 0xc0c9896f0002 0x64c54c81a68057 0x33341108180834f) (w 0xac2f38521034e 0x270c0a6852d12de 0xae00181930002 0xe8c2c888df04a5)) (q (w 0x17443b83150056 0x270c0428115024a 0x53400080030326 0x8b434e8b6e8007) (w 0xae4418085024a 0xc01582210275 0xec074809680bb 0x2404c86510c7a)))) (q (q (q (w 0xcd405880e70596 0x19742de80df1456 0x1a7c348866b116a 0x174129869b0d3a) (w 0x4941a583f900ae 0x214c3ba8085022a 0x270c44183b5103e 0x226c00080030056)) (q (w 0x21dc02e80a68077 0x21408a81250076 0xee0018883076a 0x2144039822103dd) (w 0xc431a801905e2 0x1bec06f80b70826 0x1a7c351866b0cba 0xec29682570d3a))) (q (q (w 0x220c1da802b1386 0x21408a81250002 0x93c05480030272 0x17cc2ff822c8007) (w 0x132c123825a8057 0x2ebc2da8a690fde 0x10042fa88a10782 0x226c46888b50002)) (q (w 0x45412b869d0056 0x20d201dc085024a 0xec44183b513de 0x1a8c01586fb1136) (w 0x45409282570d3a 0x1a72001c003010a 0xf0412b834f0a1a 0x21c201dc7b90057)))))) (q (q (q (q (q (w 0x21d441587ad0662 0x1763b5883f102a 0xcd41e08221001d 0x9d432d820f116a) (w 0x20ac4388be5004e 0x21408a81250f5a 0x3a04bc0030932 0x198404986af160a)) (q (w 0x160424c8097062a 0x25e00185fb0a96 0x1eb40fd81dd1379 0x3c4e185cd0cc2) (w 0xc9c05488750056 0x40428115024a 0xc2fd854b0b02 0x199c35740a7812e))) (q (q (w 0x116461f40e7862a 0x198403a81f900f6 0x29c073800f0936 0xc2fd8581012e) (w 0x494015800e812f 0x1ed2053c085022a 0x214419888b0daa 0x25bc0d2879c81cf)) (q (w 0x7240ec80191942 0x94c05b8d0519d6 0x80c3528633090a 0x103c4ea80930dba) (w 0x45409286310f62 0x2a42e68851010a 0x419380a71386 0x12542a5805d01ce)))) (q (q (q (w 0x160c04b8b190b02 0x2aa200cc0030bf6 0xfbc4b787c309ea 0x28346828ceb0c72) (w 0x26f434f815b090a 0x1e9441781dd04a6 0x29c4e180e70032 0x25c58c849500ba)) (q (w 0x4942c185810a96 0x17ec0008085022a 0x2145e140198006 0x25e490825680bb) (w 0x20b43d786311101 0x39e5d989ee814f 0x94c27881d30fa1 0x222c34f843f092a))) (q (q (w 0x1ed44e6898b0cba 0x39c0428115024a 0x39e1da8115024a 0xf04074c2211109) (w 0x74c13a87cb066a 0x21441687af10fa 0x3c2228c3e8277 0x1a7c129813b12c6)) (q (w 0x2efc32d865d116a 0x24c1af835d0162 0x160c2c086610932 0x17e40428115024a) (w 0x248a058c0190006 0x64053413b8986 0x2d8c4f040b18162 0x49405886610126))))) (q (q (q (q (w 0x179a058c085022a 0x25c4de83d9090a 0x39c41987a503ba 0xac2c0800f1386) (w 0xed40928115010a 0x40588677014e 0xea073c0190006 0x39c2f88c8b16b2)) (q (w 0x45409280a70056 0x2c433b8019010a 0x161201dc0030002 0xc9c054800f0706) (w 0x49408a80850056 0xac1c18c2c8057 0xec00c83270152 0x234c2da40038006))) (q (q (w 0x5dc0af8a6a8033 0x1acc150402b9726 0x29e1cd83fe8077 0x2c6001800103a1) (w 0x249c41c898b1121 0x400180b1110e 0xbcc077864081cf 0x16340138bed016a)) (q (w 0x1bec04b84130b16 0x236441c865d141a 0x229434f86a30766 0x494073860504ae) (w 0xc05888870246 0xc45187bb0002 0xd3441c40978002 0x1eec0ee81630d3e)))) (q (q (q (w 0x404b889f024a 0x274c37a40038006 0x2c61ec8bbe812f 0x2fd2073c5fb0cf9) (w 0x15bc67b40ef8b32 0x21841b7886e824b 0x132c00c89a6829b 0x58e16d84f88033)) (q (w 0x138c07789531235 0x317a077ccd50b92 0x2b20c0c2fb14ee 0x130c64e40ad99e6) (w 0x69604788c08327 0x189a0d3ccf308dd 0x218a00ec279003a 0xeec4f741a98986))) (q (q (w 0x7be2c787ee83a3 0x24a20fac4df08d5 0xd6c37241fb8bf2 0x155a002c353000a) (w 0x704373420789ca 0x11c28841c18b4a 0x17ec1fd404785ce 0x2494537420f8bde)) (q (w 0x13c0e284c4845b 0x8b64928167045a 0x159c06280051299 0x11f423b86a902be) (w 0x130c25c84c90c3a 0x18a414682fb17e2 0x1da4409885f133e 0xe9c1d983b71076))))))) (q (q (q (q (q (q (w 0x5b4629400588e6 0x1adc327847d1516 0x1cfc3a28747118e 0xbec2bd828d0b62) (w 0x87468987fe84b7 0x2f7c3a387c90c9e 0xbec002825b0b62 0xe6c15c88ca800b)) (q (w 0x163c510425b87f6 0x2fa13ec5b10b6a 0x21442f540bf83a6 0x1efc0a887a08523) (w 0x13444da42af9006 0xed404b89ee859f 0x18243df4097823a 0x18e218bc0010fa6))) (q (q (w 0x256c4ea432183ae 0xac415c84fa8663 0x5ec0e58196869b 0x1a3c55e88bd0397) (w 0x163c2d9874b0cda 0xd3e08b83bb09a2 0x8c410581b30ba9 0xd6e1be8c2c8463)) (q (w 0x1e6a1b5c31f19fd 0xe0e000886d0006 0xabc13a82c7156d 0x2ab449288071006) (w 0x20419742c78f7e 0x18fa1c2c14703f2 0xe140b8815d02be 0x1d8c3fc87f50216)))) (q (q (q (w 0xfea1c2c8b5062a 0x10f42f4810111f2 0x11f423d84fd09fe 0x16643b187f90fea) (w 0xeb40b68384875b 0x1bcc5458a3b0816 0x9c434186490c9a 0x1b8437286df04ee)) (q (w 0x27b41468a490dd2 0xddc3ff891d062a 0xf642f884010b06 0x1e8440382fb100a) (w 0x55c5bb8178870b 0xcbc04081f9028e 0x162c2c78184875b 0x18842d981970d0e))) (q (q (w 0x7e40ab87bf0996 0x1d8c3fa832f0102 0x285418a83ac865f 0x313c40186e1116a) (w 0x56c101809314b6 0xf4a1d6c28d0af6 0x8c2f88385870a 0xcbc40580891002)) (q (w 0x7c0b5816d0f02 0xc5419383ad004e 0x57c0ae868d0a5a 0x200c37088d1116a) (w 0x80c0498a5b189e 0x2014146857b02b6 0x2241da880082db 0x201c6428926865f))))) (q (q (q (q (w 0x16145ec885c875b 0xddc3a080a1185a 0x32ec50243b18112 0xe121dfc2950046) (w 0x1fdc1df85f1124a 0x14b41d8832f064e 0x22440085ab075a 0x9a627f8268865f)) (q (w 0x175a1c2c4d108a1 0xeb6119820d01d6 0x6021d8c3e106b1 0xa7405b41818246) (w 0x196c04284130fee 0xefe08b86f50782 0xefa1e9c6ab0d99 0x2141e0833504aa))) (q (q (w 0xab433480cc877f 0x16c407582c50b16 0x16f406f8baf0456 0x1b7436b866d0e8a) (w 0x1bd420988e3077e 0x2143fc87f504aa 0x16d2075c1170782 0x1e7c400422b8996)) (q (w 0xab609e8a31101a 0xb160118b1f1a15 0xed46ac82c71009 0x20040fc8221028e) (w 0x1ffc18a85f10fee 0xb1e1628c2d06ee 0xecc18a8c351ab1 0x160c1758c6e877f)))) (q (q (q (w 0xbae1df87ff06ee 0x1efc2c782190fb1 0x31bc3d0828f0652 0x1d8c3fc87f50b06) (w 0x19dc403428f84ea 0x1b5c3a282ad0986 0xddc3ff8315065a 0xecc1758805051e)) (q (w 0xb142e482c71016 0xa3e3fb82751002 0x271c6418c3505ed 0xa3c3cf880d0b12) (w 0xab640187f70116 0xa3c15680891015 0x24b2044c8030116 0x1efa147c1df039e))) (q (q (w 0x12d4265847102ae 0x9bc138828f0472 0xab63b187f90fea 0x12162ca5d0d69) (w 0xc9c156858b09fe 0xc5408783e30242 0x1ffc14682c50af6 0x163d083b305f6)) (q (w 0x10fc24585e11215 0x16046378005100a 0x203414a87f70112 0xa3a002c7ff00c2) (w 0xbec11c805b0876 0x132c45587be80b7 0xb141f1827100b6 0xbec1468121021e)))))) (q (q (q (q (q (w 0x201c3d08805123a 0xc540028499092a 0x1d8c3fc87f50ffe 0x20043fb83b30112) (w 0x1efc5bb8d2c800b 0x48669781f880b7 0x10241ec83630626 0x163c5d787490df6)) (q (w 0x16c10c81570fb2 0xa5c24c880705f6 0xddc20385850f42 0x20041d987f7000a) (w 0x5b423e40058112 0xf645e887ff051a 0x1d1c46389030ba6 0x16242bb8a710e7e))) (q (q (w 0x344440385050f42 0x1fdc3cf880d100a 0x22400280d7052e 0xcbc40540058782) (w 0x2f7a002c089000a 0xb43fe405b85f6 0x281c2d64089800a 0x31640308c6e81af)) (q (w 0x1efc26586da82db 0x7e4044878102ae 0xa3e3fe816d0626 0xa3c40184c30db5) (w 0x2243c087fd02da 0xe220b6c31f0626 0x2243c087490df6 0x7e2147cbbb07c2)))) (q (q (q (w 0xab60ab84e7187a 0x117455c83950ae9 0xe22162c4d70d9e 0x201414681b70de6) (w 0xf841a382c512ee 0x88c2d386c4836f 0x5b40db845f0aea 0x1fdc3ff8d0b03f2)) (q (w 0x1e041568a6d011e 0x18142fc8c590112 0x201c24c8c8518de 0xf840a587fe82db) (w 0x1624302816d1232 0x3ac3fe81170776 0x1e046428c5918de 0x320c40385f90112))) (q (q (w 0x12640b6c5810297 0x201c58c88c4836f 0xb166bb8a16855b 0x230c402815b139a) (w 0x20040408581092e 0x1e844678781055a 0x24c43ff814b100e 0x125c49d42c78296)) (q (w 0xbae0a588070b02 0xcbe0a580890809 0xab615682c705d6 0x201c15681b71005) (w 0x21c4b541b78fee 0x12640778928810f 0x1c2446d89de81df 0x2aac40342ad889e))))) (q (q (q (q (w 0xd6447980f2858f 0x179a079c3e30192 0x2efc2a28ab90b46 0x15412680730616) (w 0x924147880c85d7 0x96c09c880b05d6 0x8840ce81a10432 0x3f40ac831f005e)) (q (w 0x200404487ff0932 0x7142f6880c81fb 0x7fc0b383d907c2 0x200419780fd148e) (w 0x247440384991006 0x1ffc0db81f9127a 0xb1c3fb816d100a 0xde457c87fc81fb))) (q (q (w 0xa3449e809301fa 0x20143d087ff123a 0x5b424c8803058e 0xab207ec7f7100e) (w 0x10d40db81f9028e 0x1ff413a80890f02 0x24c41b988010fee 0x5b424c880301fa)) (q (w 0x160c1638805100e 0x59e28d8a4a81fb 0xcd20b6c28d1669 0x16b43a4808511b6) (w 0x52c07e41b78782 0x286050898081fb 0xa5c65c8c7d0ffd 0x20343fb80fd100a)))) (q (q (q (w 0x52e2c284951002 0x11842e289a51571 0x30b40a5425b89ba 0x171c277825a8297) (w 0x52c1e686070286 0xbec53041438b0a 0x52e29a853b0a0a 0x96e283815f08f9)) (q (w 0xa3e1898a4d0405 0x134c0cd82cb08a5 0xb1e2d08c04855b 0x17a2165c4fd18d1) (w 0x2662175c5a11932 0x173a185ca171192 0x9ae18c826b181a 0xcbe14b837d131d))) (q (q (w 0x234465e8a410fd9 0x33843aa875102b6 0x224c1978c7f07c2 0x320c41981b5113e) (w 0x302197c24f18b2 0x30647181050122 0x2fac3e8809100c9 0x30404983550ace)) (q (w 0x1d5c4a786710df6 0x34a41f08ce10ea2 0x6d444f837d18fe 0x2274445824f18b2) (w 0x1ed419784070ec2 0x196467889d06fa 0x219c0328609119d 0x306268896080cb))))))))) (q (q (q (q (q (q (q (q (w 0x1844467432f97d6 0x125c28d89a086ab 0x2ec69543bf8c22 0x302430882430402) (w 0x1f1c6b1886a8177 0x1f721f5c21d043e 0x16245fb40bb8176 0x1d444a783ea87f3)) (q (w 0x217c10f886b19c2 0x160c4e3837710c2 0x2ec4368aab10ca 0x218a05dc6110f56) (w 0x1941aa80bb1366 0x26440648a9480cb 0x358a05dc595041a 0xeec11540c18182))) (q (q (w 0xfae191890886ab 0xffe0a4814f1161 0x1cd2202c0fd1011 0x112a205c94f11a2) (w 0x8643f5440f8986 0x544167444b9482 0x17aa167c8d1129e 0x112c3e7444f8bfa)) (q (w 0x248c34e84cb11a2 0x112e1dd811d04ba 0x23a4228c69f04b9 0x1e4c3d98831004e) (w 0x117608e858306fa 0x117e0018c370f25 0x2012230c705081d 0x774225445f88be)))) (q (q (q (w 0x18cc50c89e88897 0x1fac520874b0d4a 0x74c01387cf0432 0x224c2fc845d1062) (w 0x47461b87930896 0x1ecc44b80011132 0xf6c065838e8897 0x1d143828453181a)) (q (w 0x159c21c84370e7e 0x13440a8832f0b66 0x24c4418888910e6 0x1dc44498c811366) (w 0xeec2c788051096 0x132c64e88308873 0xb7c46044398872 0x10e43c988cf0122))) (q (q (w 0x85c10e87eb0f9e 0x225c3d9844b100a 0x226400088048873 0x1ecc0e9845c8897) (w 0x201400088990be2 0x10e4110821f0f9e 0x222465588308873 0x16c418445d9366)) (q (w 0x1ecc1da845d1126 0x4fe119813e88d7 0x225c3e7858f08d5 0x85c10f821d0fd6) (w 0x8ce21c886508be 0x117451284cb1125 0x225c3e7858f0782 0x85c10f821d0fd6))))) (q (q (q (q (w 0xc0428315100a 0xdfc1b9879310e6 0x224a21cc23310fe 0x183c44c8805013e) (w 0x160a04fc5fb0c26 0x8cc43f809f0872 0x311c073844a813f 0x8cc43f809f10ca)) (q (w 0x39e469827c813f 0x260204fc09f1129 0x22c50542338136 0xd3e0a8834e84fb) (w 0x160221cc3b512f9 0x278c4ef444b8936 0xcc61988ab688bb 0x12e025804f026d))) (q (q (w 0x4de2c683a70b59 0x233a1d3c5f312dd 0xdc41a142df85be 0x5fc0cb445f8636) (w 0x3ee2c680fa88d7 0x2e3a0e8c11d03a1 0x4f42da83b70d72 0x259209bc13716be)) (q (w 0x17dc2f544718766 0x14a240c5990486 0x30445cc40538b1e 0x130c29944898302) (w 0x55c2208d308937 0x3d607a832c893f 0x128613a83b31022 0x27a251c925013d)))) (q (q (q (w 0x124c04f4497892e 0xa5e23982968927 0x27a256c4730a55 0x110c04f443f887e) (w 0x111623984448887 0x27a241c483013d 0x146c04f447f88fe 0x122e245809e898b)) (q (w 0x27a246c48d013d 0x11cc29344918922 0x1276239849c8993 0x27a24ac495013d) (w 0x148404f44d78a2a 0x1216242809e89bb 0x27a26fc51d013d 0x59404f4487890e))) (q (q (w 0x138656a809e82cb 0x2c2a273caff013d 0x11cc60b44f188e6 0x13de42c809e89eb) (w 0x27a203c407013d 0x25dc04f44f99646 0x1436577809e8a0f 0x27a16cc2d9013d)) (q (w 0x1d8404f4511904e 0x146e556809e8a2b 0x281228ecd35013d 0x11cc46a452188e6) (w 0x14962398d168a47 0x2472293c4731a01 0x345404f452b88e6 0x152e65d809e8a8b)))))) (q (q (q (q (q (w 0x27a19bc337013d 0x11cc0f0456d9426 0x16364d4809e83c3 0x27a2c8c4731275) (w 0x63c04f459f8cee 0x169e363809e831f 0x198206dc0db013d 0xefc04f45b788e6)) (q (w 0x16e623988c4877f 0x27a2e2c4731279 0x59c04f45cd9556 0x59e239844a813f) (w 0x35a0dec4730379 0x130c25085630ace 0x289206bc3b304ea 0x17b2225c5650ad6))) (q (q (w 0x1432122c51f048a 0x1032239c6110afa 0x265a072c3e501ca 0x6a443340138026) (w 0x10fc24a846c8353 0xddc1b4858288db 0x226c032879486d3 0xc7c04786ce8943)) (q (w 0x1b7c4638bc08acb 0x56c05a86590b9f 0x174e10081ff0126 0x95a2eac85504c9) (w 0x152084c2290212 0xa54246451d8a3a 0x187626285e68baf 0x2ada311c43f0ae9)))) (q (q (q (w 0x87c442462782a2 0x236c578832c8c53 0xcc438587090d1e 0x131c318c1510c4e) (w 0x220407487cb03b2 0x9d44e7886f062a 0x1e3c00089fd105a 0x220c31488010006)) (q (w 0x18d643e88610f5e 0x18de06c88ff1861 0x1ebc0a88115105a 0x76431a88cf0f1e) (w 0x27f444080e90f96 0x220c31488010002 0x69443040e990fa 0x200444282210006))) (q (q (w 0x14f42f341a58c52 0xe8c1ec8635874e 0xc546ac8c4f0306 0x218441688f7051a) (w 0xd6c639851b10de 0x5440d2878f139e 0x3a411087af0f96 0x2214218888710fa)) (q (w 0x18a4400800113fa 0x358425140e99106 0x44fe80e9034b 0xd6e44186291002) (w 0xa342e9869f12fd 0x53425188e911ee 0x9c671811506de 0x3a407787af105a))))) (q (q (q (q (w 0x1e3c0018861110e 0x444189fd06b6 0x160c3148801110a 0x18a4400800113fa) (w 0x45422840e99106 0x338c416802711d2 0x302440087af03f6 0xd6e0eb87e683f7)) (q (w 0x3a424c87af1102 0x161410e87cb110e 0x221c0008801080e 0x308c44341fb83f6) (w 0x7fa228c88101d2 0x114412185fd045a 0x22043e584cb03ae 0x1ebc07489b3043a))) (q (q (w 0x338c68d8926845b 0x174c112822f03ba 0x20040008887022a 0x23dc3d78027045a) (w 0x534416828d06de 0x2002116c32703f6 0x12bc44384730002 0x122c25188fb0bba)) (q (w 0xa541168495087e 0x283a0fdc1fb06de 0x874400811519c6 0x23c0fc814702b2) (w 0x8b63d7802703f6 0x20b2228c82d092e 0x4443422d845a 0x14b42fc8c590c53)))) (q (q (q (w 0x8b62288581045a 0x8b42968c1b0b09 0x346c2c1445183f6 0x31642c1445188a2) (w 0x18e622888870002 0x1ebc1c6821d0f95 0x221c00088010c72 0x8b40fd887d08a2)) (q (w 0xa3c4618346871b 0xe8c0ad826f0dbe 0x3041858b350e02 0x163c26881511ac6) (w 0x85c10e800d0f96 0xa3447b843501d2 0x197c178847888a3 0x24c01780b500e6))) (q (q (w 0x11e605485c50342 0x230c05b815b0589 0x72423c81f90102 0x2144123822f0446) (w 0x4e408a85d3044a 0x11444008001110e 0x2a407485ab004e 0x7ec43e836f11ee)) (q (w 0x534116882d051a 0x2de3d78327071a 0x6f4264804b04c9 0xd7c1ae85ed05d6) (w 0x5361e08caa8097 0x1b5c3828be91059 0x3a41e085ad0e8a 0x17320dec0b710c2))))))) (q (q (q (q (q (q (w 0x6f20fdc88118b2 0xc07481fb0986 0x1fba0dec0b710c2 0x8b62c781fb842e) (w 0xc40080e9037a 0x3020dec0b710c2 0x8b410e87cb0782 0x2184001880101d2)) (q (w 0x6f60de87af016e 0x1f2c26581d71801 0x298462c8505043a 0x2184001880101d2) (w 0x16da117c7af016e 0x308c44382430096 0x1b5c02e886f0b06 0x132c0eb85b30e8a))) (q (q (w 0x8bc3d780a90a5a 0x342c7821d0f96 0xc40083c1042e 0x12e05b886101d2) (w 0x21f402589271101 0x21ba025c22f037a 0x345118315151e 0x12c251821704c6)) (q (w 0xc40081bd10fa 0x12e07480b710c2 0x98c2f08d250045 0xddc245809b0402) (w 0x128c24a843f19b2 0x8e025878f080e 0x2de62c8d1b0c51 0x12c3c78d610045)))) (q (q (q (w 0x2dc6b085cc8047 0x2de025878f1102 0xbdc430837d19b9 0x56410c800d0b1e) (w 0x21f40fb814701d2 0x1e3c41680b70046 0x12c3c789370096 0x1d1454e83328047)) (q (w 0x114c384870511b6 0x33642a5404b84ea 0xa3463840b7880e 0xddc094836881d3) (w 0x9fc1e983028253 0x2b840ff41bd857e 0x27ac11f8ae0845f 0x8c441427f951e))) (q (q (w 0xccc2b3840e8047 0x22ec20742bf84ea 0x992162c6d90ac2 0x139a175c5fd0486) (w 0x45405a4333896a 0x268c661435d8126 0x12641e883c90676 0x104a19dcab3183a)) (q (w 0x141a1b4c2f3076e 0xe36245850d094e 0xede17182e708ed 0xeda1e4c0031075) (w 0x1b7c46383530ace 0x9c15186b307a7 0x103e17282e305c2 0x114642d80010ff1))))) (q (q (q (q (w 0x11e642985fb0c26 0x139e0ee8c2716c9 0x8c1d98315021d 0xb841bb837f107e) (w 0x1fe2286c2e505c6 0x1716091885b0bfa 0x7fa195c3150655 0x17145b04629890a)) (q (w 0x1adc48186f7194a 0x8c17282e70d66 0xf243c3447988f2 0x171630680228793) (w 0x8a2fdc5fb0045 0xde401146078c0e 0xdce1b9802286f3 0x8a301c6030045))) (q (q (w 0x17d4011460d8c26 0x182e30580228beb 0x8a1bfc37f0045 0xdec01143cd879a) (w 0x183e307802286f7 0x8a210c4210045 0x105401146138c2a 0x17fe2ff8022882b)) (q (w 0x8a1e7c3cf0045 0xc2401143cb8796 0xfc61f880228613 0x8a1f7c3ef0045) (w 0x105c01143f587ea 0x106620c8022882f 0x8a20fc41f0045 0x109c011430d861a)))) (q (q (q (w 0x10962128022884f 0x8a20dc41b0045 0xdb4011437586ea 0x107620e802286db) (w 0x8a098c1310045 0xf1401144238846 0xf1e1e38022878b 0x8a095c12b0045)) (q (w 0x4bc01141338266 0x10a62148022825f 0x8a215c42b0045 0x10bc011442d885a) (w 0xfee20083fa8047 0x4e21fec40107f9 0x100418741398802 0xc462008310861f))) (q (q (w 0xf521c3c401070d 0x10041c043d58802 0x100620086188703 0x3ba122c6010489) (w 0x91c0e040ef8c0a 0xec62bc83b08383 0x128a0cfc57b033d 0x3bc19d442f8be2)) (q (w 0x2b615880ac81df 0x8c219dc5950759 0x17f423942318b2a 0x3ce08580f2875b) (w 0x174a085c57b02c1 0x137c2aa41618af6 0xaea239c0551092 0x87c3fc45d3878e)))))) (q (q (q (q (q (w 0x186630484a28c2b 0x160a31cc0010c29 0x139c3d3463b86f2 0x454429851b109e) (w 0x1b8a273c21f0ff2 0x211c41f83b5062a 0x128c4e7883b06fe 0x214c2f888cf0b06)) (q (w 0x18e442d82e305c2 0x139e2738787104a 0xb9417182e10655 0xb9417183d28657) (w 0x15042f343d38af6 0xdfc1bc83c88a83 0x185442986070b06 0xb9417181828793))) (q (q (w 0x103c46787868307 0x60c41d88250f4e 0x10d41db87150ce2 0x139c41f857b108e) (w 0x216a0c1c8530c0a 0x87c3fc800118e6 0x60e42981830932 0xf4c3938d130c29)) (q (w 0x139c17387a7104a 0x60c42783c9107e 0x20945d387868307 0x60c17182e1139e) (w 0xc30a43b78be2 0x273c49887871076 0x60e42981830c0a 0x216c29c8acf076d)))) (q (q (q (w 0xb9c170800103ba 0x18544298183109e 0xdcc2c141838f4e 0xf261e785d2876f) (w 0x160a1e9c3f1177d 0x1bc21444e78c0e 0x18ec429406f8856 0xa8c01387a68ba7)) (q (w 0xc241e584288c2b 0x18fe1e282ba8c73 0x214c30685fb08a1 0x213a2e9c5d308a3) (w 0xb9c1708497107a 0x19062ac818310ae 0x214c2bc859f10b5 0x194453683068ca3))) (q (q (w 0xa9c02280430082 0x194642982ab0552 0x215c17382e11079 0x194232bc5590306) (w 0x195c42788530c82 0x15ec49883068c83 0x19042bb885b0bf2 0x10c0208657109e)) (q (w 0xaac15482a7008a 0x353c3fc464190a6 0xc1c42d836f1812 0x104172857b0aee) (w 0xaa415380450086 0x174c0c188570556 0x214a328c55910a6 0x17742ba465794da))))) (q (q (q (q (w 0x122c42d8581063e 0x195c41f82950af2 0x2e74328843f092a 0x11402180410c82) (w 0x214c15582a9054e 0xa8c23c89308c83 0x60c42b82e305c2 0x2094013882510a6)) (q (w 0x19463c387a70c82 0xe8c13782511745 0x1944048845f068a 0x20942e982e305c2) (w 0x946429836f0636 0x117e048837d1849 0xc4c4a68349021d 0xdf404882df08be))) (q (q (w 0x214c17282e305c2 0x2094128883f0c82 0x1cac24d410f8ba6 0x125435b884f108e) (w 0x9c20782a3092e 0xb9c17182e10f4e 0x1904429818310ae 0x1e1c4128251107e)) (q (w 0xb8430a4251821e 0x9442c0885708f2 0x214c0c1810f0f0e 0x43e1718641104a) (w 0x103c3c3850d0b05 0x43c41d818310ae 0x1734261884e84a3 0x9d42ad857b0fb6)))) (q (q (q (w 0x20ec17182e10656 0xb960c18857021e 0x20ec1d98a7d1745 0x15640c18857021e) (w 0xcae2518b9c8627 0xdcc41f857b05ca 0x10418984510b06 0xaa415380450086)) (q (w 0xc1a189c8250556 0x10c02082e5076e 0xaac15482a7008a 0xdcc18342e5904a) (w 0x10c020858304a2 0xaac15482a7008a 0xb941958313104a 0xa9c02280430082))) (q (q (w 0x1063d382ab0552 0xa8c4e780270f0d 0x1bdc36f86b70962 0x1041d98ba30de6) (w 0x215c17182e10f4e 0x2094087883b0306 0x344c42740418626 0x216c2fe85f90ff2)) (q (w 0x1be4481864f035e 0xecc5d187a70de6 0x2094189804108a2 0x20ec0c1885705ce) (w 0x1efa020c853021e 0x15d2021c77d0006 0x1d9a022c39d073e 0xf845a6410f8732)))))))) (q (q (q (q (q (q (w 0x16742cd8cf88307 0x5bc1e889ac835f 0x16742b8859b19e6 0x9462dc81f882df) (w 0x202412885bb0945 0xa9e33f8001043e 0x1b0a154c0410c49 0x10431542ab8082)) (q (w 0xb8e020864285c3 0x192a172c0410c8d 0x10435c42e78082 0xc4e020892c860f) (w 0x1ac2194c0410651 0x104535432b8082 0xe660208c0a8693 0x30321cec04115b9))) (q (q (w 0x104088440f8082 0x9b6020826c8223 0xd2228c041136d 0x10445840358082) (w 0xae020802a88bf 0x2ea1ffc04107fd 0x1041a740bb8082 0x1460208050869f)) (q (w 0x4da135c04104d5 0x433f40418082 0xdfc2c14137968a 0x40b78b3a88f3) (w 0x2dec23e449b8cfe 0x12c614688c7159a 0x29c01e80670859 0x56c1788ca705ba)))) (q (q (q (w 0x19e435981731516 0x32e42c084650962 0x13c43ff85bb0b7e 0x51c2cc85770a0a) (w 0x166c2ce82bb035e 0x9c07e815716ee 0x87c3fb80050f02 0x4dc33f8001054e)) (q (w 0x312c35e403d8936 0x11a4145826f0542 0x9c01e84950a96 0x1fdc2968b770f02) (w 0x126c10f80fd000a 0x51c0b785990ade 0x4dc33f8001035e 0x44e282a702ae))) (q (q (w 0x188415440058cfe 0x21a44a18478807b 0x27c4000878b00cf 0x19a053c67b03ba) (w 0x34c62040678002 0x5be35582aa81a7 0x1f5c24984cb113d 0x9bc25a82190a0e)) (q (w 0x11c452e85b50fe6 0x327441c41af91a2 0xa2c05b879a8517 0x227c53088a50996) (w 0x20344d984a31422 0x1a74482428b892a 0x89445283b3035e 0x26c100860f0c0a))))) (q (q (q (q (w 0xe0c0e984a3016e 0x1eec451886d0516 0x272a0d7c2df1ac2 0x1b5c2c2832d06ee) (w 0x16d463c8745092e 0x18141da88a509a2 0x189a145c2750c1e 0x8ac3a287bb0e0a)) (q (w 0x131c58689fd0782 0xa2e145889f03b2 0x634145865510d9 0x6bc145c8391122) (w 0x128c0ab87d7035f 0xa9e16f8d6105b2 0x184c099812b08e5 0xb760488c2485b3))) (q (q (w 0xa52239c58f0181 0x17842a8449b86e6 0x168c5bf44b18aae 0x21442f38bbf03d2) (w 0x97c2a9450d8bda 0x145c5df85e9082e 0x25bc1e783c716fe 0x285a2a8c6010b32)) (q (w 0x231c1db885f171a 0x125c3008d630e02 0x126443188290f56 0x179c1f78b7e8ab3) (w 0x154429e84e909b2 0x18042ac886b0b32 0x156630085808aa3 0x15462ac85511751)))) (q (q (q (w 0x160c1fd835f1711 0x13c1228aaf0b46 0x302027c5510c22 0x161c2cc886b0776) (w 0x9140868c08848b 0x1264431821d0f8e 0x18442a884970f56 0x4345758c08821b)) (q (w 0x894695410d8aa2 0x13c086812700ca 0x18442c086110a5a 0x1f1c5fb886a809f) (w 0x1f8c2ca821d043e 0x1eac4318435042e 0x18442e689b10932 0x1752027c04f10da))) (q (q (w 0x2cca032c30d084e 0x4cc02a410d826e 0x74441441278256 0x1e2c59487aa8257) (w 0x1ff2095c12b00ce 0x1bec0954133843a 0x16bc3a587490d4a 0x8643f1886b0b1e)) (q (w 0x644171412b8442 0x4645a48b731332 0x1d1435287050212 0x1eac43185af0e96) (w 0x4ac43384970932 0x163c3b488130b02 0x1f8c434822110d6 0x245a095c1330432)))))) (q (q (q (q (w 0x31740e8413385f6 0x318c3c58067023a 0x1e2a09bc1dd10d6 0x80404980b90a62) (w 0x7e44148137044a 0x1ff43d581dd0b06 0x21ac0d48157043a 0x2e609588670442)) (q (w 0x285c42f8a4106e5 0x196432d88c711a2 0x4de08a8027016a 0x217c50b8a451481) (w 0x4dc3c589cf00ce 0x8040ff809302b6 0x4de2c1886b044a 0xf6439f82cb0a19))) (q (q (w 0x26346a7828d1482 0x21b44e7806710be 0x163c02787fd0002 0x574135419190d6) (w 0xa340858a17003a 0x1a7c5c0837310be 0x196c32e88c7129e 0x9c04980b50cb2)) (q (w 0x6443c585b7022a 0x218c25e8435026e 0x160c24b84991052 0x21ac3d587690b02) (w 0x4ac000886d0442 0x13c3fe82190fc6 0x117a00ec8690172 0xb3c34e40b98196)))) (q (q (w 0x245a095c7ab1652 0x4ac3c5806714aa 0x219c263821b10d6 0x2a7a033c01d0f8e) (w 0x88c12c89f50862 0x764095c24f023a 0x1bec00e87c710da 0x1cbc39987310d4a)) (w 0x1f1c2c1837f1052 0x21a40008867003a 0x9bc86300ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,5704785945),(2,16980599013),(3,9887797121270665052173),(6,16711630906),(7,9298280537558256099353),(9,3173137236947160457220),(10,138551351525421),(11,29319919473868721944264712),(12,37783101264017565820493849),(14,140751716851796),(17,9445732883617782431840),(20,9740205143287027277828),(21,402911438009569929644002749787042639577092),(22,16711852185),(25,1711437685778686053),(26,277327586008310771481005129734),(29,1855523183349235720),(30,19948973277235043740205060),(32,7707625168553706173911159334780974),(33,864785696656367660),(34,15168397467),(35,311994743918519630106273644550),(37,309517654545131344501689057300),(38,12953436304),(39,1121528812595060820),(40,3763342978062366261264),(41,1711436585461309485),(42,11678236816),(45,37783433377471235946291241),(46,1531292598621872153),(47,83566776385560),(48,572025878663061589),(49,980554900165229981190756499462),(50,77380144763375826243027040),(51,77380107847357579884396609),(52,118757524684948),(53,97020466443138347389263913),(55,9445732885817342435424),(56,77380144857966264442298513),(59,139104127623397),(62,3726535061606871859208),(67,12544200348022356516869),(68,136902083813440),(70,120960776315033),(75,34155881083312061513474084),(76,152837887868951),(79,1153061708514156646),(80,140202162479257),(83,8438007315851448454916545418960932),(85,8707908163813708038348),(86,72846414752968926645887181),(88,1153061708514549855),(91,76775977105067478829178982),(92,262466260354309245034119086084),(93,427415755685924351888863206409816185552900),(95,131945757810733),(96,37783433332437439970910249),(97,13134545706773861965860),(98,2150175607069896720337866078683142),(105,1126020867618955477),(106,1026915278745280556),(107,4612194980717128228937),(108,250085953230210760012963512345),(109,9445881521093827756134),(112,1585320401322631191),(113,4685981958111075426377),(114,945892580172179116144766713887),(115,11843836618302697742428),(116,4538362960727823925270),(117,7084112727589907857433),(118,103367511432038389123637279),(119,77380587629366377950388350),(121,292183168932524154521877995542),(122,37178453904783913989587012),(123,105014032015508),(125,68725584338964),(126,136902083477568),(131,10478164997470417002516),(132,175926223003679),(133,15237474531176885141577),(134,9445872512800632119516),(135,15168430299),(136,15089873537195483340806),(140,175926222856209),(141,129660873150808442737401864),(143,1441187617638129681),(144,6051095073206538248274),(146,77078282319927483605622948),(147,106114550341728),(148,1148554809546825881),(149,3925366758911516814275441717856914747312054320),(150,720660063085305865),(151,88520954880096),(152,106113677860960),(153,4612194984565418827841),(155,77380107919428921307332673),(156,105563922038881),(157,37783101282031964330000416),(158,208915733127276),(159,14094726672422590177311),(161,76473745600617078876274752),(162,15237474508084322050083),(165,7464563110583809123090600611545136),(166,4612235513112969158701),(170,30225580658762185879633924),(176,57427776852825722602070024),(177,9298240007368016109740),(178,11745419366),(179,1153058409912500327),(180,8117522257818525302908),(182,255046177085687297767272382472),(183,1463728159052103746),(192,61149680734389647049874559749948047385),(193,115457101795693092269727831),(196,128654404575399),(197,128655344099495),(199,77380587633865029775368294),(201,4612194980717128130585),(202,11585127269531094720547),(207,12618036868861838114889),(210,140754200338585),(211,71335257464938191491080356),(212,8855464092652247294036),(213,13208400238163494576175),(214,25390246441303525124259844),(215,77682855977709797238120493),(218,1148554808472903833),(219,4612235516961259814937),(222,29017319088586640263872516),(223,303125),(224,1153061704890155162),(229,90673421233555328924459044),(240,130307430572135),(241,132503030833310),(244,9445818464105129156753),(246,19608202276108986149908894951907295273),(247,12483272827),(249,38387305919409498479984711),(250,1058473471150235812),(253,1581114),(258,10331032386649173729288),(259,77380144830940816776732848),(263,5213210693125566119334245354160286),(265,1121514519011049567),(266,12618527766169493626902),(277,1711436585461579821),(278,12953034875),(279,12752109671),(280,115464000900497403604779055),(281,17114292377),(284,4612194984565083340848),(296,1343591),(298,1878069770264944660),(301,108203214796074094030086185),(308,13208400243661657137222),(310,3726688208735562678276),(317,12544240887016878350356),(318,10738671752),(319,14429986919),(320,11953940561512800755716),(321,11953940565911115702276),(325,636377956169736443794236645421),(327,12618523297206093144134),(328,1153061709118423184),(329,179227241136199),(330,1753287),(331,1630311),(333,15532622436356573536329),(339,9372067511656017543233),(340,1783450743219552262),(341,1783483732595408962),(342,107605466447052119063502884),(343,1026926279699988517),(346,131403183644839),(347,1148550412104351937),(349,15705260236),(351,7221379655909810011544118534676500),(352,1270060728543592475),(354,12581242475850884751428),(355,1153061708111528111),(358,2760987),(359,1878069770868596777),(360,128452353245149422426816524),(364,72846340857886445178503264),(366,1026939476592181401),(367,136904567333017),(368,1751925545827958790),(369,1765436344710070278),(370,1805968741356404742),(371,1841997538375368710),(372,6087718304690961907720),(373,1148554807130587296),(374,314474553079800153035560886345),(375,1585329197751697425),(379,37783433377473435775082532),(385,12396644407632368042000),(386,12396716465226405969936),(387,1769972933713297474),(388,132505178579040),(389,32644797613785567904186404),(390,132505178087520),(391,131955422756961),(392,114912656490593),(393,262470491963644309505084358662),(395,1157564203998896172),(400,10920981453922304860198),(404,2535603288355000432246273041833990),(405,487303957775041808860310048788066070560774),(407,37783433323428591448727593),(408,279804977465557526442846486548),(409,1121522212303380582),(411,1139532216323973222),(413,115464000900497403604779039),(414,34155733486834876093431840),(420,215421515808933400127878594564),(422,1135037413527871660),(423,170157966931473173767296646547882488528902),(426,1711436585461620781),(429,4686036006804966973481),(430,1261090913153916936),(432,139104932765849),(436,12987070831176427577376),(437,140203505000661),(438,119311441764448),(441,136903762042976),(442,119311441272928),(444,136903762026592),(445,119311307055200),(447,136903761535072),(448,1117012018962530401),(449,139652205051969),(450,309521885785499995703800602660),(451,1117012018962038881),(452,1585335794821480473),(454,628946084066470756173240369254),(455,124826092304153396034289690),(460,31240913386208943653937644807277480940447350177796),(462,15053020599040051159106),(466,12987079838376621940768),(467,1148557009375559900),(468,1585336894333083680),(469,1153058408771543191),(470,636376444459050631286431948902),(472,12618144956902162350102),(475,140754200223840),(478,7261736540485657030424716431319110),(479,9408961006403526860902),(481,4169256921025168482312),(482,121510733455456),(483,139103053766752),(484,139103926198368),(485,121510330736736),(486,139103053717600),(487,139103053652064),(489,9445881516151193395296),(490,1135028616763637857),(500,8032096675049588280127517135863814),(501,118761685827737),(502,14462814860124271362078),(503,140202699612256),(504,140202699579488),(505,54500416845912502642017419343834628112),(506,140202699120736),(508,4686036000207561662505),(509,1004422578033639521),(510,1144036915529629793),(511,262470491963644308956066914310),(512,9482770506746634436705),(514,12885819456),(515,136904567357542),(517,15385147566807594008612),(519,32040260867454665727688710),(522,122610379333728),(523,122610379268192),(524,122610378874976),(525,122610110832736),(526,122610110439520),(527,122609573568608),(528,141302077005920),(529,121510598811744),(530,121510061940832),(532,9445732885817342951520),(533,9445732885817342558304),(534,9445732885816805687392),(535,1148557009912373350),(536,140754468954238),(540,1585320400853270553),(543,15369789542),(545,15772442726),(546,128658163130471),(548,1157565308677783592),(549,4612172457770383466516),(551,9408965514402811355326),(552,387334858734755856),(554,33249260460541388196724758),(555,75566460940097947514347730),(558,32644723808793775044853785),(559,32039854976030798694629380),(560,15532721522146049540164),(565,90673421449734708309368868),(566,1121522214451314790),(568,1711436584387780667),(569,37782732347150489736290345),(572,140754199715936),(575,131407277744230),(576,140204712902849),(577,128108339716198),(578,131407277252710),(579,128106460668006),(580,5192928283516896299434977052196889),(581,1071984269831225446),(582,1044959371652808806),(583,17046183976),(584,1071980969417031782),(585,132506789388390),(586,136904835899494),(587,136905372803174),(589,136903761911904),(590,136355080077415),(591,129207985799341),(592,8855306411686956089368),(593,140754200338534),(594,124826092376219787239112746),(598,1144045712696524903),(600,77077913394053207259865264),(603,292187098531859823111512309828),(610,140203907735654),(612,1080995317913337959),(614,14496768148),(619,132507192090726),(622,140203773485158),(623,132507191599206),(624,1052319159539228630753718378544),(627,139104932790368),(629,175928370536496),(632,1761383),(634,12953239655),(635,106113140916326),(636,1139543212245418086),(641,18777597010780121137247816918254010372),(643,1062977070777794662),(648,1121524407165812776),(649,13503584176538450182190),(650,1121514519010680934),(652,77380144848958513820860591),(653,139104932995174),(654,9408965499555109011558),(656,139652338999399),(657,963864886244073516),(658,963853891127795736),(659,136353804116071),(660,1144046262788374702),(661,963875881360351296),(663,126941897095542867908812885),(672,77380661420846272952910033),(674,140198001377382),(675,1148550411768570033),(677,76775977105067478829547622),(679,1148557009912447166),(687,1720444882952634419),(690,15906545869),(694,77380587633869977577750630),(710,1085496718383431782),(712,14429626471),(713,15237506057473788264470),(715,15238541878790879404052),(719,140204444622950),(723,9408979020804519182438),(724,77380144857966262831390878),(731,17113989223),(732,1220711),(734,10478187529762272133140),(736,10920801280799883444249),(738,141304224292960),(741,4103509998749566658334531033603039021064503302),(742,140754200436838),(743,124825944770730452815495190),(746,1153027619291398288),(747,1044959372726550630),(748,4169419077552741883929),(749,4612235516959917588512),(753,17114292390),(762,141304359002208),(765,141304358969440),(767,141304358903904),(769,141304358510688),(771,141304224751712),(773,141304224686176),(774,141303955857504),(775,141303956250720),(777,141303418986592),(779,72543445158030259979558956),(780,1139547610291904614),(781,1193490187418648580),(782,9445881521099398430822),(783,1769950939722072068),(784,1787965338231554052),(785,137454323122278),(787,107598567364772951415431209),(788,131407277441126),(790,37783101313557162728202281),(791,139647976980564),(792,153825576474946079078083154580095587688489),(793,3547417),(794,633902378470293667068904194268),(795,2048704128861370037192133494177817),(796,77380144785897674012991584),(797,140754200207456),(798,3219725),(799,1053963823135424608),(802,126035018123768025208995866),(804,3481929),(806,3481959),(807,3481969),(809,3252503),(814,3449113),(817,120960776315090),(818,3186971),(822,3547421),(823,3514697),(825,12618104422306761334854),(826,76171514105143635567362132),(833,3547433),(834,3219755),(837,3416365),(839,3547437),(840,3383611),(841,128657491853352),(843,3350847),(844,16644554776),(850,3547457),(851,3006801),(859,3449161),(863,9298226494919463764161),(864,1130522268021588116),(875,3449173),(877,563009332754137113),(879,3383639),(885,137454725931218),(888,1616842849465811012),(893,3514721),(894,10478313637151122866196),(897,1878069771338817572),(898,3449189),(904,4612194984565418827824),(908,10920927381589718278152),(913,37783433323401100503883788),(918,140200283291799),(919,111225344823623436009480237),(923,13134590743870720811049),(924,3763523139640452431888),(925,1337631218984419376),(926,13577312604387119833129),(935,139104932790465),(977,14093884494345543311407),(994,13134617770966043172905),(1006,140204444623080),(1011,4686036006804966998061),(1015,1523770),(1032,309521886228262389718572482633),(1037,13577312605488040910893),(1058,1139547060871864533),(1060,132504104607902),(1064,17114325136),(1066,12953575568),(1107,1585320401255981088),(1110,208915598770235),(1111,1135036313546424524),(1113,35666780080896418228256788),(1116,1711436586065731685),(1117,3481957),(1119,2629929),(1120,15302230164),(1121,1360021),(1123,3383655),(1126,1360025),(1127,140754200207513),(1128,3416445),(1134,1121515614495227976),(1140,1896041834153713672),(1141,999917878962200774),(1142,1724940787072729168),(1143,137454121869525),(1144,1139547061073256666),(1145,3449175),(1149,16779067605),(1150,12987079838376689066016),(1153,3383679),(1155,1585320401457291329),(1157,1556633),(1159,38387896287284599861264432),(1160,3121521),(1162,15237582624166085443646),(1163,563009333559427137),(1164,4612235510914550038560),(1169,4612172457769041264672),(1171,140754200436965),(1175,12987070831176964505632),(1176,140754200223957),(1178,314473646569911886701293961296),(1179,1343641),(1185,1157541660923265108),(1186,117108324352148),(1188,14295449750),(1191,3416421),(1193,9445872506202085826686),(1194,34155881083312061513310249),(1195,140204578652364),(1196,120960574849172),(1198,1153061709118554305),(1203,118761551593620),(1204,1711437685778587693),(1207,1153061709319864540),(1209,2089119),(1210,1153060609605869661),(1212,118210453528729),(1214,1585320401323032601),(1216,17114292374),(1217,14093884496543493054526),(1219,279804977834492407918379769892),(1222,963886876476629076),(1225,12618104422856248696854),(1228,1603340847884836900),(1229,12987070831177568526368),(1235,11806425167262682292249),(1237,9408979020804519690448),(1239,37783433354953237272592409),(1240,136905372795073),(1241,136905372770497),(1247,3514649),(1248,13577312605488040771629),(1249,139105066270805),(1252,10330505466592283009044),(1254,10330613570576129925140),(1255,140754200223897),(1259,10921148057971190833160),(1260,11806425167262682259481),(1261,16980574252),(1262,139103522553920),(1263,12544240887016878317593),(1266,279796514172965306069961351188),(1267,13134568225872584286281),(1269,1761446),(1270,12618036868861838139465),(1271,12987016787981905764384),(1272,10920801280799883427865),(1274,12987016787982039982112),(1275,14093884494344469569567),(1278,1157562001888608352),(1279,1228863),(1280,34155733455309678701953072),(1281,9482747966750614061140),(1286,3449129),(1287,2398292924906760044552),(1291,13208332683068834390054),(1297,562996688168902681),(1298,37783433354950489835978772),(1301,1531291499445788692),(1302,12544348973407935283220),(1304,208915598770273),(1306,4612172462718655553572),(1308,4612235510914080219156),(1309,12101501001654193168401),(1310,139103926198485),(1311,2398292919958219440136),(1312,208915598680123),(1313,2941225),(1317,140754603065531),(1321,140203706269883),(1323,13577312604388260913200),(1324,1080989263283986477),(1325,12618104419007823659030),(1327,4228177943),(1328,1157562001888378944),(1329,15975628001106890792968),(1331,995415928669397190),(1332,1531274456680013844),(1334,136904768676053),(1338,70428046519326764671738004),(1339,1657456062095818800),(1341,58492968690803916469930165103328043077),(1345,2576128491667288936085706539925510),(1347,999917878962077849),(1349,12101528030949210136584),(1350,1531332181376016466),(1351,1761470),(1352,309521886043803961129003819081),(1353,12101519022649973981192),(1357,12618144956902162473030),(1360,99136086609449551411879961),(1372,1053962173263904832),(1373,1157564209166270528),(1374,11068532857727250366481),(1375,10920657160113913798661),(1377,2576128492272046993798200480104454),(1378,108211478892378172974243878),(1379,9187455935386055524416),(1385,1531277205324840985),(1391,4685968447312595968073),(1392,11678310503),(1394,139098421985304),(1396,37783433354953239219109968),(1397,977398781111894113),(1402,14093884491596093177915),(1409,1855533629716447300),(1411,1139543212782600410),(1412,14093884482798926413883),(1415,34156213124705388285263897),(1421,1153061709118038183),(1426,13134568224772871004201),(1428,1441214007527940121),(1430,2576145827663652890332513010057222),(1431,1535786853340037156),(1433,9445872513900143747292),(1435,240189082819596848264240037894),(1437,139102448681024),(1441,8707854107422026203217),(1443,1121518367436087494),(1444,1441187618846269481),(1445,1603343596932341796),(1446,14093884496544566927454),(1451,12986944727638082101280),(1453,106390158108042179981795401),(1454,1153058409173860519),(1463,175928370536510),(1464,1148550412170936464),(1465,1603340847750127651),(1466,139100703686714),(1467,864785694038827049),(1468,1261030437329993745),(1470,1333088032106143752),(1472,1441205211435089945),(1476,17114341526),(1477,17114341542),(1478,17114341415),(1480,119989614136314952797143046),(1482,10920927381589449711621),(1485,12953026600),(1487,34155733455309678701953065),(1488,186923151433795),(1495,208915598581819),(1496,83573017853976),(1498,15385147566806989971476),(1499,11806353092075116109849),(1501,208915733127265),(1502,563017030140936224),(1503,1153061708514549982),(1506,10330325317109160247304),(1507,1603340297994346537),(1508,1715922041267961924),(1509,562996687229378585),(1510,16779067611),(1511,309519165702428369790238531609),(1514,140204444549313),(1515,106390084321065884673712153),(1517,37783101264013718066782233),(1519,4612235519709703151657),(1521,84628386370172851560062996),(1523,37783433354955438108090436),(1527,1715933587817988176),(1529,14093884496544365551703),(1531,4612235513113841344553),(1533,487338852971504678199288353649029175386120),(1535,4612235519711716933680),(1536,4686036006805437251632),(1539,14056563113100126093320),(1540,140204444418241),(1543,1261030437799796741),(1546,12101424440460393652249),(1549,131957033566311),(1553,4686036006805302992944),(1554,1026939476592181396),(1555,202864257794080),(1556,89464679944441726964629529),(1560,22064667280065436634521622),(1567,140204712935634),(1568,137454121836757),(1569,10330856742414945779720),(1572,1343509),(1573,15975209156996300570649),(1575,849262534061933689622128803881),(1578,9482747966749674209344),(1579,1745060),(1584,108203214782563297027350601),(1585,2693517402825455640601),(1587,563017029469773844),(1589,534836342184368728903346888740),(1594,314473646569853337156889067552),(1595,9482747966750479515712),(1599,9482747967849185853504),(1602,1157562001754292288),(1603,9482747944760381505580),(1605,9482747982143776850032),(1606,9335106469518751998149),(1608,563017029335531545),(1610,1711437685778685997),(1611,1661896990164615260),(1613,563009333559427097),(1614,4612194984565418827801),(1615,2924887),(1617,4612235516961394171929),(1621,37783433323425292444311597),(1623,14899929286),(1624,15772451013),(1625,1878069772278399068),(1626,195720318328899),(1628,4685981958111478079561),(1630,12953542822),(1634,12101573072442572193860),(1636,972861642219094049),(1638,136355147104460),(1640,9482747975546706985060),(1641,1157561452132696160),(1642,9445881522747860492493),(1644,136903761911961),(1645,13134644792563807584292),(1646,125358822826132),(1651,1135043461647204461),(1655,136904768659655),(1657,1053968221517553861),(1661,139104127590618),(1662,226507784929372),(1663,140203505000658),(1665,1139539913710534820),(1673,111225344864155832655814697),(1676,9224403481030506987717),(1679,1117025214645706970),(1680,1117025214645616684),(1689,9445881514501053145239),(1696,7896161296496068403240),(1698,9297731023634443182152),(1700,10920927390935567114248),(1702,15827815375333176713248),(1703,563017030140936257),(1706,977398777151930452),(1708,31133566511757491043901476),(1710,108203214751035348977229859),(1711,118761685459092),(1712,1253479),(1713,13134644787066249257001),(1714,118757994471572),(1721,9445868009742907645977),(1722,12987016787981436035104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153c2c08c1b0c51 0x21a4000886d044a 0x64408a80d88323 0x218c00e87c71052) (w 0x64609b878b0f56 0x2f3c16780a71051 0x1eac0a8819110d6 0x19c3f181370f16)) (q (w 0x218c00e87c710ce 0xa641a4839880cf 0x188438f40a780b2 0x9e405385370a26) (w 0x114c5e38b7302f6 0x65c0cd82ad0f8a 0x1b7c345894f0e56 0x131c33c867b141a))) (q (q (w 0x2e340b940a782a2 0x5440138c1b014e 0x219c43187691026 0x1f1c3d588290b92) (w 0xdfc3c58bd5003a 0x21a41db885f1812 0x1eaa053c0670ffa 0x1f1c43380a703ae)) (q (w 0x2f7c3d540a7803a 0x219c41480a705f6 0x1f1c03387fd045a 0x85c3f140a7803a) (w 0x29e03387fd014e 0x4de03382170ff9 0x2e41d785d1071d 0x2419d8b2d0176)))) (q (q (q (w 0x30042b4856700b2 0x2f1c5b982ad08a6 0x2f7c5fb87230f8a 0x1624263815103ae) (w 0x1eac05dc9030d22 0x1d2c3a2868f0e0a 0x4dc3f180530e7e 0x1da440980a710da)) (q (w 0x218c00e87c710ce 0x14144768af480a7 0x21ac0338b3a814f 0x19e2e6805380a6) (w 0x16dc08a80931861 0x1eac3c5800110da 0x218c0a880671052 0x13c3fe87ab03a6))) (q (q (w 0x19e00e87c700a6 0x4de0b88a43142d 0x30fc10a80b10889 0x2c61018093051e) (w 0x57c02384bf08d5 0x1a3c3268a1708ee 0x15c05886e90dca 0x24c112885101e6)) (q (w 0x544296820303fe 0xa3421a858306fe 0x2c6c57040478b9a 0x10c410d87e3008e) (w 0x1eac0e988630ed2 0x263442f801d0f8e 0x19c41485cd139e 0x13c3fe800110da))))) (q (q (q (q (w 0x178c3f1404780a6 0x2fdc185858f02b6 0x544023886b09a2 0x217c00e87c70f56) (w 0x218c2e68435139e 0x443680671052 0x11e029804f0ffa 0xb1a029c3cf0b8d)) (q (w 0x11c43440678376 0x2c61f7861c808f 0x3ce12080a303f9 0x1f720c8c1c503fd) (w 0x22fc2e041bb8932 0x11a4169854c83a3 0x11c4938868842b 0x9ae0d28046848b))) (q (q (w 0x26fc3c5835d0b6d 0x9440a381790d02 0x21b4135878b004e 0x1eac0eb84950002) (w 0x743e3824510ce 0x21a402385811052 0xbac20e85ec82f3 0x9ae12181b9038a)) (q (w 0x21b412181ff15c2 0x21ac2658c9d1846 0x12542c1878b043e 0x91443387ab03ae) (w 0x1604414801d0f8e 0x5e43fe8d61008e 0x21a40238581092a 0x245452f847c803b)))) (q (q (q (w 0x11e28288c70b26 0x22ec22981bd0a75 0xdcc1b141798c9e 0x9161e685c6837b) (w 0x2a2c53480930259 0x1b7c35b86d714b6 0x4b6146873f0e8a 0x16d214cc3b50b69)) (q (w 0x184c03242c789a2 0x28344eb8be280cb 0x28fc34f80930cba 0x1eec0e9802709d6) (w 0x3592175c1230597 0x474082837f0116 0xc2c08a879a8617 0x54e0a98abe8617))) (q (q (w 0x1e6a1aec6110b99 0x8843eb82eb0516 0x309a175cabb088e 0xbac4fe439983ba) (w 0x4c413242eb914a 0x86c5ba43af8c26 0x1036664840c884f 0x10b2235c0051665)) (q (w 0x44e142d985b2 0x14c61e082548a1b 0x20d229bc39107f5 0x184447455191ba) (w 0x296c64f80c28ab3 0x16840c54593851a 0x160a0c5c5ef14a6 0x166e1bf85958bf6)))))) (q (q (q (q (q (w 0x8322cec30d00e5 0x11c22b4c5690ac2 0x2d5c22f45af9792 0x1d2400583db0df6) (w 0x11c42d78a391a9e 0x2e1da8315023a 0xf6e06580c90625 0x3da22ac4fd08a9)) (q (w 0x3de04e82010116 0x227c66d81bf057d 0xca436b87050c1e 0x1fbc5d7858f0e8a) (w 0xbac3eb82190782 0x9d441187790516 0x6fe15388911072 0x86444f89870fad))) (q (q (w 0x70c570824d092e 0x51c12782010406 0x125c29085928387 0x70c0498097113e) (w 0xdfc43d8937028e 0x6fc2c08583139e 0x2244016886d1072 0xb63dd80f7054e)) (q (w 0x124204bc0910999 0x1141d041bf852a 0x34e1b680d28387 0x2eea07cc0f90741) (w 0x328a126c117180e 0x11c01d428b89a2 0x108c132403b851a 0x49c13242a78842)))) (q (q (q (w 0x168c1fd43a18c26 0x1086121895d0bda 0x2ea211c72d1301 0x1d2c3a2868f0e0a) (w 0x1efa05dc0330e7e 0x1844290c7d70002 0x183429045938bf2 0x185c3eb45218bf6)) (q (w 0x1f4a2ddc6110bfa 0xc5c64345938b26 0x1f2218bc7d30faa 0x1f0c16e8b5b0636) (w 0x1f3445c87490df6 0x1efc30683bb05be 0x1f4c1be80010b12 0xb762c987d1062e))) (q (q (w 0x1f343e184c30e21 0x2ddc2fd837d080e 0x6d43ce85930fa2 0x1f4c18b82dd0fae) (w 0x1c143a28a308b7f 0x130c0fc81471332 0x17ec2c987d10122 0x1f4c18b82dd0fae)) (q (w 0xb7c3e642dd8b7e 0x233c3e9877d05ba 0x1f4a16ec77d0fa6 0x5ac54945bf8b06) (w 0x125c1468a171ab2 0x1b6446386490b02 0x1f3406a832d0da6 0x1f243e18315124e))))) (q (q (q (q (w 0x16fc1bf83770766 0x1df43ce87d30fa2 0x5ae16e87c70faa 0x1f1c2dfc0d70f85) (w 0x5ae0b587d505ba 0x1df22e9c5810fa5 0x64426445e19ac2 0x90c22785ed0b42)) (q (w 0x174c2f08494889f 0x11e43e9816b0f9a 0x1df20b5c77d0fa6 0x1f322e9c7d308f2) (w 0x185c54d8927189e 0x1f0c3e4828d0a46 0x1044088839c8bdf 0x31410f87bf0812))) (q (q (w 0x28ec12d826904e2 0x192432686f3198a 0x1f043af86e50dbe 0x2802062c2fb051a) (w 0x1efc5bb8111844a 0x27b41ec84810bd6 0x1bc2062c7d1018a 0x13f425b84770806)) (q (w 0x313c4f683d90bce 0x249c3e680d5086a 0x17bc3eb89c3018a 0xc543e18523051a) (w 0x174a062c9cf0f92 0xe7616e87c7076a 0x1efa23bc11d13dd 0x1b5c37b8477043e)))) (q (q (q (w 0xc543e1839d065a 0x125c3e889cf0f92 0x31425180d50b02 0x1f4c3ce816b0ba6) (w 0x31616e87c70efa 0x138428386d91519 0x8e425a85e1092a 0x1f3409487c9062a)) (q (w 0xecc3e180d705f6 0x1e740ee82dd0f8e 0x164c12784010fa2 0x1f4c06283170b56) (w 0x16fc3e840d58efa 0xc5c16e87c70b26 0xf64543416b818a 0xa5c17d8377126a))) (q (q (w 0x15dc28287c30b76 0x17f43eb85890766 0x5ac3e680b70f7e 0x1f4c06a87bf0bfa) (w 0xc5c16e87c70efa 0x148406285930fa2 0xfb2062c7d3018a 0xd5c0cf8307012a)) (q (w 0x2ffa06ac28d0ce6 0x1f1a0b5c58b09fe 0x31405480430c76 0x1efc00087d70bf6) (w 0x2ebc3de42dd8fa6 0x17436b82170e8a 0xdcc1bc87c90f8e 0xd5e3e982dd018a))))))) (q (q (q (q (q (q (w 0xb741cec60d0b05 0x1f521abc3570fa6 0xb7616e8357043e 0x7743e8892702b1) (w 0x5840fc822518c6 0x24c43e4828d011e 0x10c3e387d30246 0x9c2d583170152)) (q (w 0x1f0c10f87bf0f3a 0x12221abc0c505ba 0xd5c28d87d116ee 0x1f4c3eb82dd0f86) (w 0x16ac18b80010862 0x87c3df80c50f3a 0x130c1cc8a56862f 0xb7409183170faa))) (q (q (w 0xd5e062879d03ba 0x3143ce88e90e55 0x33cc174846e8733 0x12d42b785a10b46) (w 0x7740918a570302 0xd5c3e68399004e 0x1e740ee87c3004e 0x400187d70f8e)) (q (w 0x141a0c0c2dd018a 0x45c4f742e9892a 0xb741dd82dd018a 0x1021abc3170faa) (w 0x130c52b8533039e 0x193c54584a30f9a 0x1be43e488d10d6e 0xd5c49886f50dee)))) (q (q (q (w 0xc5c3ea87c10f8e 0x31401382dd05f6 0x2f6c3de40418fa6 0xb740628041042e) (w 0x6043df83170faa 0x1f4a020c7c30f3a 0x31d43eb41819262 0x73e16e82250486)) (q (w 0x24c0ad85cf19f9 0x163c0e7820103fe 0x85c3de83bb022e 0x1f2418b87d5051a) (w 0x173429182dd018a 0x60402087d10fa6 0x39c5b741cf8f86 0x249c11282470776))) (q (q (w 0x1734013828d02c2 0x409187d70f86 0xc5c3ea81cf0f7e 0x1f243e980410fa2) (w 0x1f1c16e80c50302 0x310c2db40e78f3a 0x2eec36e87d70c66 0x1d1408b808513be)) (q (w 0x1f0c3e680270536 0xc5c3ea83b31366 0x39c02185cd05ba 0x1f443e980c50152) (w 0x312020c79d0082 0xc5c3ea82dd17ae 0x1f0c02085930fa2 0xecc2d887490df6))))) (q (q (q (q (w 0x17f43eb858905ba 0xc5c3ea80410fa6 0xa5c1098b4c8087 0x164c3e882dd0b76) (w 0x1f4c2fe87d70b12 0x39e18b87d50082 0x141c3ce826f1829 0x240c35b80e7092a)) (q (w 0x1f3437986f7096a 0xbec0c989ef193a 0x3141dd81170f86 0x1f4418b87d505ba) (w 0x10c3e380410b26 0x27bc3e140438fa6 0x276435186fb0246 0x1efc16e80c50f3a))) (q (q (w 0x1042c987d10086 0xc5c3ea82dd0776 0x78422d83468083 0xf342fa8245011e) (w 0x11d468940438aea 0xb2416182a4818b 0x17a408083fa81cf 0x17fc1e941018bce)) (q (w 0x6061dd897c82c3 0x27c20e7c2ff0a75 0xc420f0c4c70e76 0x17e4175407180e2) (w 0x84e64280011916 0xa6e209838b0821 0xc4a152c36d11d5 0x67c1ac8319012a)))) (q (q (q (w 0x5bc141419f851a 0x5441c2416f84ce 0x248a141c5890766 0x2042161c3bb023a) (w 0xc5413a832d058a 0x79e0f38040858b 0x7340af81d11691 0x74607f83fa82bf)) (q (w 0x27b2164c0ff1711 0xa3436f88c7077a 0x11843a242dd8af6 0x130c40885ad0ace) (w 0xe32175c2750b12 0x12bc3754311887e 0x15f421f83ad0916 0x142b643178672))) (q (q (w 0xd5e1d98cb28673 0x3b21c2c3730afd 0x59402a40ed87c6 0x2e0411280a303fe) (w 0x1bec20982f100e6 0x16c43a587490d4a 0x84a051c1230b1e 0x1ee441b8c3103ba)) (q (w 0x28e09180930146 0x33441c5c1dd0679 0x28c1c6c7b1105e 0x48c2ba8445005e) (w 0x28e054831f0002 0x202c40181930fed 0x4e4051839981fa 0x2243c040a38152)))))) (q (q (q (q (q (w 0x1e546a68748877b 0x17e408e85b107a7 0x1e643cd87850b1e 0xef40008c2506fa) (w 0xe541cb89490146 0x28e18f83a30572 0x1e6c2d885f907a5 0x1e14000858f023a)) (q (w 0x1ee21e9c3bd0f32 0x1bfc35289d90326 0x1eea1f1c12313de 0x2df405a43ed8892) (w 0x18cc34183ed004e 0x84c2c785b10e96 0x84e091800107c6 0x20e45e785f91065))) (q (q (w 0x410987a5106e 0x84e0008123071a 0xd141be83d30732 0xc7c05183d505ae) (w 0x6740d081f7001a 0x51c10e83a30432 0x20e2051cc5702ae 0x18cc0fc8081139a)) (q (w 0x1eec2c785b10e96 0x56c53142d78002 0x1a0c013834582ea 0x51c520874b1072) (w 0x1eec467879b0616 0x48c1c5438d8002 0xe66265862c8717 0x5440eb82fb03c1)))) (q (q (q (w 0x1e34001885e83c3 0x1046001879087c7 0x16ca051c0a30081 0x2ef2224c58909a2) (w 0x116e2c4811707c2 0x118644880011005 0x11d644f800101f9 0xce2240c04f10cd)) (q (w 0x43627c810d191a 0xc1a19cc3cb0575 0x1ce4356802501ce 0x7cc12d40e78526) (w 0xf94195843b1586 0xbec18082f907c2 0x5740b941f38a0a 0xc061e883a68527))) (q (q (w 0x4740ee833d0f09 0x1e6a195c3bb0f02 0x1e5424c80010fba 0xcae3bd87810656) (w 0x77417d84c30471 0x10ee110804087a3 0x102244c0010f35 0x127c02044b78432)) (q (w 0x13e621f88fa893f 0x10227fc1570081 0x139410a41e983d2 0xf6413a81ec842b) (w 0x1e443bd8525051a 0x1e5c24c8497177e 0x1e2c0b0878d0f0a 0x58630583cd0792))))) (q (q (q (q (w 0xfbc15d84e912dd 0x58431a860b02c2 0x25ba0f6c60b0b32 0x182c0b081ed09b2) (w 0x7b6305896e82c3 0xfbc2cc860b0a81 0x141e27484d90576 0x1e2c4f382dd0e01)) (q (w 0xe141bc87850f1a 0x58428384290f2e 0xfbc30e8435096a 0x7b427484d90576) (w 0x182c2cc8b330f22 0x26ac20b8bbe83db 0x182c0b081ed0792 0x1e6c0008ae482c3))) (q (q (w 0x181c1db416182c2 0xc54318877a83db 0x9d426381ed0f1a 0x87c3c081d90f22) (w 0x33fa0b0c1610f2a 0x1dc2e383c900f6 0x10c43cd85810b6e 0x128c10f87810002)) (q (w 0x1de3c281610c0e 0x181c03b863b0f15 0x1bc14840778876 0x1e6c000878082c3) (w 0x1de03b879683db 0x27021c2c4c70e79 0x111c60d442983ae 0x171a283c7970b02)))) (q (q (q (w 0x7e4231836b147a 0x2b82290c005011e 0x178c5258523838a 0x1e5c29085808a83) (w 0x77450080768a43 0xd7c29181fc8adb 0x142b682250bd6 0x2bac3c5877b0f0a)) (q (w 0x1e5c2c180770a42 0x7f4088854e83fb 0x77424485210f16 0x1e443c2821f0f02) (w 0x1e543cb80770a0e 0x249c3cb41118ef6 0x16e446041118222 0x446088822103fb))) (q (q (w 0x7b62f8860903d9 0x4aa244c9550875 0x1ccc39886a50df6 0x171c11084b514ae) (w 0x12243c5821b066e 0x4218879b00ee 0x1e442c1877b03ba 0x4442c08785092a)) (q (w 0x8863c0879703da 0x444110851b0f29 0x44610f879703da 0x28ec0ef80e70a75) (w 0xb9c36840e785f6 0x88610e804083db 0x201a0e3c1c70991 0x1fba173c003043e)))))))) (q (q (q (q (q (q (q (w 0xdfc3ca82171446 0xedc43a83150b06 0x226c43384750c1a 0x328c5ae8a58866f) (w 0x2e2c10e826b0082 0xc43a8807045a 0x166c2c1879506e6 0x226c19b85fb10ce)) (q (w 0x65c0d88b36866f 0x1bec4838259157a 0x1d2443a86a50d1e 0xa6410480a10e96) (w 0x2fc52c81510446 0x22743da8773031a 0x201c08e80030f2a 0xca441940a19116))) (q (q (w 0x10410c87ef0b1e 0x20743b9888b0142 0x3122050c89d0f6a 0x163c1118c6702ae) (w 0x8cc3f741578412 0x284094887502ae 0xcdc40380030f2a 0x286433889b113a)) (q (w 0x1082094ccab1065 0xb241af887508aa 0x222c251844f1066 0x24c10e80410252) (w 0xecc5c58b8902b6 0x28460485fd045a 0x219c44e83371136 0x20743b983288143)))) (q (q (q (w 0x222c41985890f6a 0x93417e84508253 0x128a0d8c0270302 0x2a3c052826309ea) (w 0x4a444d806110ea 0xcdc050889f08ea 0x28644d8867113a 0x102094c19d0081)) (q (w 0x68c020419d8342 0x68e27680408343 0x102104c4db0081 0x6340c3421989e6) (w 0x7c60c681f0830f 0x13ea0acc18d02b1 0x63401f421d831a 0x78e0f18040807f))) (q (q (w 0x622111c18d16ed 0x63415a4189831a 0x7d60fa8040845b 0xaba0e0c18d0381) (w 0x6341a64233831a 0x58e0c68162849b 0x4aa020c5a90081 0x6340fe412b831a)) (q (w 0x172410f8474831b 0x226a0fec89d1136 0x56449b41a5834a 0x227421d81a50533) (w 0x69644d81fd1916 0x22740d282e70f29 0xee2bb803a834b 0x259c0fec3830ff9))))) (q (q (q (q (w 0x20342c487f705ee 0xde464887fc855f 0x336c2b3826f055e 0xcc3a28705089a) (w 0x202c261880d0b12 0x183c30684750c0e 0xce3068089077a 0xb41c1837919b9)) (q (w 0x13fc23080330002 0xce30681f9028e 0xabe306808f03f9 0x101a15ac2bf0fed) (w 0xdcc15a84610b22 0x1b5c382805d0ffe 0xabc5d783c10e8a 0x181c04483bd1016))) (q (q (w 0x204307860d08ea 0xb41c142af8066 0x18bc1578001064e 0xce01982af0002) (w 0xcc157c4b70fdd 0x160c1bf83828067 0x288c15742b58c76 0x8841de843b1016)) (q (w 0xcc00e82b5062a 0x160c1b983790ffe 0xce01982b50442 0xd215fc4111005) (w 0xafa01ac09504e6 0x173425180a1058a 0xb1600e80030f32 0x10d413a82dd1605)))) (q (q (q (w 0x55c3c842dd862a 0x1e343c282c505ba 0x1e641e0858306e6 0x55e2fd801d0006) (w 0x9d4196810b0da5 0x13fc090410b862a 0xc54162810b0f22 0x16541b9878d0f0a)) (q (w 0x55c3cc85870782 0x1fbc21d82210006 0x17ec00e8479096e 0x319c3ff410b8066) (w 0x10ec405858f06e6 0x7404284b70fde 0x42c1de80330bf6 0xcc2fd85830442))) (q (q (w 0xce01985fb0c76 0x7d4679812511dd 0x42e21f846d092a 0x42a090c1dd0275) (w 0x1774245410b89fe 0x34cc24841258afa 0x4ec2f286288277 0x33c4a281250b02)) (q (w 0xa542ba85a307f6 0xfea092c97306de 0x1cc2f3830f0562 0x167c2c080db08fe) (w 0x1cc28e40db8ade 0xa2415882d307f6 0x15bc06d80a3068e 0x4e40178973024a)))))) (q (q (q (q (q (w 0x674612836f06fa 0x12dc21d81f70252 0xcc0858c57063e 0x32c422240db849e) (w 0x15cc1a381f909fe 0xcc2f880a3011e 0xf5453a410b81b6 0x13fc22282b30572)) (q (w 0x36c01981f90b02 0x10ec047810b0ae6 0x4962d188ee8217 0xaec18d84a70201) (w 0xcc2b289570aea 0x2dc2080c10b024a 0xd1a09dc04100e6 0xaec09d82d505a6))) (q (q (w 0x67460d802f12e6 0x36c0fc85810252 0x15d42d08101024a 0x93c46781390216) (w 0x13fc0d3413b8066 0x55c047813a82af 0x42c09285750b42 0x23ea080c31f0202)) (q (w 0x33cc60d413b8b4a 0xf4a0abc5850682 0x51c12780330426 0x77409b419d83f2) (w 0x223c6458675106e 0xca09bc0010776 0x4dc3dc41a78776 0x7e40a3819d034e)))) (q (q (q (w 0xc9c0198cf3067e 0xd1a09bc1ff02b6 0x177c0ab81370b72 0x17e406d85750b42) (w 0x10ec01981010146 0x42c092813b0fde 0xdf404640db863e 0x10ec08080a301b6)) (q (w 0x1a0c1a2408d8066 0x290416b874b028e 0xdf43cd8839004e 0x12dc3f787bb0616) (w 0x10ec45280330776 0x28c3318001011a 0x23c0fc838d063e 0x229425b87ef0066))) (q (q (w 0x23604680010876 0x200c051c4ff03f1 0xef404787f70326 0x10ec110880b01fa) (w 0x202a046c033011a 0x1ff406dc43b01d6 0x4060468033077a 0x167c41b8b9f0141)) (q (w 0x273c18a87ac8217 0x35c13a83ed0b5e 0x1ee41d980010f4a 0x12dc3f7843b0066) (w 0x404001877b0202 0x163c1948784824b 0x4443cc813780be 0xc019875b0f06))))) (q (q (q (q (w 0x26c2a880688277 0x2dcc40787650016 0x2841e884c31696 0x1d143828d610b3e) (w 0xb41d984710b1e 0x2e0fc81470002 0x358404d89ff0215 0x12dc21d87ef0016)) (q (w 0x40468033005a 0x2e08081250276 0xcc1dd83d11051 0x21b42f885f90142) (w 0x234000801d1406 0x404046800b0f56 0x42e19587988017 0x28c092c2bf10c5))) (q (q (w 0x28209dc00b011a 0x35842cf882f13de 0x11c408e87490df6 0xecc23084b70fde) (w 0x223c04688630066 0x4ec080800b0146 0x20da005c2210876 0xb209dc7f70c12)) (q (w 0x11dc415402d8002 0xecc12a8a390dea 0x64e045800a82af 0x13fc2da85b90665) (w 0x48434e886311a2 0x21ac3d583bb1652 0x23401980030246 0x11dc3c2419d8016)))) (q (q (q (w 0xecc23887490df6 0x6743c5879900be 0x17c42fc80a10202 0x64c04680330bfa) (w 0xe0c11083bc80bf 0x4060c9808d00be 0x40411080db03f9 0xcc0c9805f0706)) (q (w 0x1bd44f7405f811a 0x4741d98531105e 0x273c51581568203 0x1d1436b877b0766) (w 0xc26181210b6a 0x55a0cec11d0766 0x42c4e784b703de 0x2c040819d0202))) (q (q (w 0x23402f801d0006 0x1e62080c5ab0066 0x17c00e80030222 0x2c0458101011a) (w 0x249c09b87908017 0x1d6c046801d0066 0x1e6402f877b0f06 0xc00581930f2a)) (q (w 0x10ec046805f003a 0x17c06d801c8017 0xcc00583bd011a 0x162443d400b8442) (w 0xb242f6403390f2 0x8ba02fc2430842 0xa5402f83bf0a3e 0xeac15b405f8486))))))) (q (q (q (q (q (q (w 0x23428f8ae0811b 0x2365c5835d0bf2 0x23402f826b0741 0x17e460482011716) (w 0x100c6ac405f8486 0xc544f6837f053e 0x1b7c13a828d18d6 0x30c384866f0e02)) (q (w 0x151c02f408d82a2 0xc414405f8fba 0xc43540c38f0a 0xc0415d40db8f32) (w 0x2a080c5c912a6 0x172407785cd031a 0x444001801d0bf2 0x14b402f80fd0bf2))) (q (q (w 0x17e42a0809e81df 0x42e36f819e813f 0x3bc02f80150015 0x273c43c405f813e) (w 0x6ec14c800a813f 0x1564448405f80be 0x3f4005808d043e 0x236296805f005a)) (q (w 0x21c4141821f013d 0x3f4005808d10f6 0x236296805f005a 0x20e42a8821f1a89) (w 0xddc00e80fd011a 0x14b42c188cf005a 0xb407e408d80be 0x14b40468611013f)))) (q (q (q (w 0x123c07e408d80be 0x3be046805f0a5a 0x273c3dd8d411735 0x3bc308805f119e) (w 0x14b404f835d011a 0x183c23c408d80be 0x27e4d9808d811a 0x42c081af0015)) (q (w 0x23424c809f01fa 0xb2a046c05f0a5a 0x183c41c81230002 0x234000879b124e) (w 0x2a04fc00b00be 0x28343dd80271a92 0x23441c879b0d3e 0x93c04f84610002))) (q (q (w 0x183c15a409f80be 0x2edc00540ef80be 0x4046879b01de 0x43dd809f00be) (w 0x5640fc409f80be 0x2c223818c81df 0x14b404f80fd06ba 0x184449387b0826f)) (q (w 0x55e296809f01fa 0x14b404f821f01f9 0x564493888e82b3 0x27c07e81370c22) (w 0x18442c141378a5a 0x566296809f01fa 0x63609b828b0015 0x6340c9c927105d))))) (q (q (q (q (w 0x18440ac83790902 0x1e14296809f01fa 0x4dc41c8589011a 0x3f20acc82b00be) (w 0x636296809f06ba 0x5620cec63b009d 0x27c07e8611076e 0x8c40f641598a5a)) (q (w 0x41c06f8059060a 0x9ec21c856b0aba 0x24c42408ad3010a 0x240c33686d70df6) (w 0x1d143a4882b0d22 0x290422d873f0e96 0x67e1dd81170eca 0x16418282cd0199))) (q (q (w 0xe942de80df07ca 0x21413d899b0872 0x19b436b86fb0902 0x1d2c3a287491262) (w 0x162422d85b11056 0x5640cf83bb022e 0x2343c2805f1072 0x14b404f80fd0c22)) (q (w 0x3f43088193026e 0xcba02cc52d013e 0x85c3f783bb0b1e 0xd7421a87bb0016) (w 0x3f44d98891026e 0x33602f852d013e 0x14b404f89b101f9 0x5440b6887a82b3)))) (q (q (q (w 0x10d4013800b076e 0x9d40ac84970f76 0x2244066863b0902 0x23402f879b1366) (w 0x14b404f80fd0c22 0x534005405f80b2 0x16409b805f0b12 0x21c418a8c90819b)) (q (w 0x184424c80cd076e 0x1624296809f01fa 0x18442c0813700be 0x674296809f01fa) (w 0x14b404f80fd0c22 0xbf408586f2819b 0x45c1c4801705e6 0x2b7c287850b051a))) (q (q (w 0x15dc09b80cd07c2 0x26cc40c876f00be 0x9c296809f01fa 0x246200bc05902ae) (w 0xecc02f8589022e 0x5c43889310902 0x27c07e86111366 0x42e06681370a5a)) (q (w 0x32440d8856b0461 0x240c3488589010a 0x11c43a486fb0e7e 0x85c08587ef07ca) (w 0x5c43889310902 0x18442bb89b302ae 0x4dc296809f01fa 0xd7402c80cd00be)))))) (q (q (q (q (q (w 0x5e296809f01fa 0xecc00584d11521 0x17c066858900b2 0x1660c68137002e) (w 0x17c06688fd0f59 0x184402c804f1262 0x45c296809f01fa 0x1d2438286fb1ac6)) (q (w 0x3342c485ad0e8a 0x2c268818d00be 0x3341dd8137002e 0xfe40054017826e) (w 0xd744d98791086a 0x1dec296809f01fa 0x23400b805f026e 0x13e1848206802f))) (q (q (w 0x1660a884d10815 0xc4202fc0ef0015 0xb3c33d408d862e 0xde424d854a813f) (w 0x232066c0170bf6 0x101c24a801719de 0xc24020408d8946 0x4de22880b48217)) (q (w 0xeda0abc5890305 0x295c41c41598c1a 0x132c1aa87470c9e 0x1eec00b889f03ae) (w 0x87c452416d8016 0x183423c416d82da 0x32720b6c16d0307 0x87c452818d8996)))) (q (q (q (w 0x5c44f800b1072 0x5040d641939146 0xab42298321032e 0x544263872f172a) (w 0x1a744a7868b0006 0x1a84327869f141a 0xffa0cec1d709d6 0x30a414d83b90976)) (q (w 0x20e417d838b14ae 0x1a8c506864f0df6 0x1de4275869f0d42 0x227c00581d71046) (w 0x48c3dd88a3002e 0x139a0c9c193101a 0x288c452419f86f2 0xc5410b821f001a))) (q (q (w 0x56431d887b10da 0xf0a0d3c80d14c2 0x227c0eb8839004e 0x69c00587bb002e) (w 0x2220c9c8a30326 0x1e6c0b6802d805a 0xe620b6c8a30326 0x132c52b419385f6)) (q (w 0x7cc29c41a783ae 0x1cfc3a388c70c9e 0x2a0d6c5050aee 0x7cc29941af8996) (w 0x1cfc3a388c70c9e 0x20540d783bb0b6a 0x101c28285770ed6 0x23440d78a308363))))) (q (q (q (q (w 0x101c0d88b4d0ea2 0x463f87ad10e2 0x23441741b18b12 0x240c37d815716b6) (w 0x16d40b6873f0e92 0x8d2046c3bb035e 0xc6432286950196 0x394179831305ca)) (q (w 0x1bcc3a98a3b0812 0x1b9436f88f30c92 0x15e41f085890dc2 0x2b7c285850f051a) (w 0x24c048806881cb 0x20cc14680e50762 0x1dcc250888b080e 0x6c404687b5103a))) (q (q (w 0xeec0b680010152 0x2362d580170802 0x29b416f8c1b0a29 0x17a046c08d002e) (w 0x23402fc4470122 0x243c0d68354811b 0x75c05d8863080e 0x162400584cb0f56)) (q (w 0x23462a88130ed2 0x10040fd816d0002 0x74046c5ab002e 0x72046c08d119e) (w 0x224046860d119e 0x2ba2046c16d0002 0xf8417d81a90776 0xddc6aa8cb9016e)))) (q (q (q (w 0xdf400b882910ce 0x2341bf816d0b12 0x463b801c811b 0x21e2072c08d02da) (w 0x223a0d4c8371972 0xef410f805f05be 0x4054808d01ca 0xfac43c405f82da)) (q (w 0x2dc14b88371972 0x5c44e805f064e 0x202c447839d02da 0xb2046c16d0002) (w 0xbb2046c08d0e9e 0x24c20640e5835e 0x1d5c4c980810df6 0x55c36b88f3145a))) (q (q (w 0x20ac297831507c2 0x3942bb83b31066 0x18443a40e5802e 0x2341f5801701ca) (w 0x39614b816d00be 0x16240d78bef0b59 0xfca0abc2fb0766 0x1adc32785cb01ce)) (q (w 0x1d1c1f283e107ba 0x16242d68ae90e8a 0x14040d782fb0766 0x20643d881570a12) (w 0x2dc445882f0ede 0x5c193816d01ca 0x2240c1805f011a 0xbb2046c16d0002))))))))) (q (q (q (q (q (q (q (q (w 0x3962a888790996 0x16240198cb9106d 0x87c050403382da 0x55e10f802c81cf) (w 0x16241d984cb15d1 0x21c444782fb07c2 0xd5c3a841ad905e 0x6a40728bf30996)) (q (w 0x6b405b85050066 0xb400580e702ae 0x5b4046837706fe 0xb602f8327002e) (w 0xce41b89550f71 0x2a046c00b00c2 0x25e43f740338066 0x1d9441587a50176))) (q (q (w 0x2a400083bd101e 0x2c019808d01ae 0x405483bd0306 0xb6016805f02da) (w 0x4054821f0779 0x39a016c16d005a 0xb4403805f064e 0xb60b68001002e)) (q (w 0x5b2019c0b102d9 0x193c53b405f9302 0x27bc11286f90bd2 0x4741da82fb1402) (w 0x5b43bd85f108f2 0x1e942868003017e 0x2c10f87a10002 0x2363db80170f6a)))) (q (q (q (w 0x2c26580bf14ad 0x2a63db80170f6a 0x14443d6857b0259 0xb46048bd506ee) (w 0x2a43d08c9b0ef6 0x35c17d892f020a 0x1d2437d87470c9e 0x1ed426583b30b6a)) (q (w 0x5c04687b90016 0x1dea054c7a50f6e 0x4001816d0b36 0x166c01640b78f6e) (w 0x1b5c02e877b01af 0xf042c785b30e8a 0x85c0ac87ef0f5a 0x132c05480b70f42))) (q (q (w 0x2c3da808d0f72 0xeba046c7b7002e 0xa342e740a99092 0x39604780ee816f) (w 0x17f431d8c9d0ef5 0x5c3da816d036a 0x416306863a81cf 0x1724016877b193a)) (q (w 0x132c04687ab01ce 0x5c3da821f0f72 0x39e3d287b70016 0x1d1c3278a570f49) (w 0x2fc49885fb06aa 0x2c00b87b50996 0x5b43db808d0f56 0x4b607387a10002))))) (q (q (q (q (w 0x70415c80ff041d 0x1e40c4822d0316 0x260412385e30846 0x5b400580150b4a) (w 0x1edc07387a10002 0x4aa03cc12d0b56 0x1ccc39886a50df6 0x3354349412b82da)) (q (w 0x12d43d8895306d6 0xbec095853b0e5e 0x86c2f8863b0f4a 0x2fc0b680790f72) (w 0x1ed407387a10002 0x1eac3db80170016 0x44044079811a 0x39e0d38806811b))) (q (q (w 0x4ae0e98223100d 0x39e3fb80e71015 0xe9a096c3e30ffd 0x61a0abc4d9082e) (w 0x154c03380411496 0x182c28b84d902ae 0x110424e406787ea 0x26ac03385a70966)) (q (w 0x136428b801702ae 0x30c3fb40678b32 0x145c03385e68187 0x10a033c5990c16) (w 0xaec2cc801d063a 0x182c30e806709d2 0x40400e40438b32 0x10e033860b0086)))) (q (q (q (w 0x1dc09783c90859 0x182c03380430006 0x5c404404390a2 0x166430585eb0086) (w 0x10c18682908087 0xe9a021c5990c16 0xfbc5838043082a 0x582021c0670086)) (q (w 0x182c15d83ef078e 0x10e02180670b32 0xf3c1d3406789d2 0x10e10f80670086) (w 0x82c106817b07b5 0x10dc25f844c80cf 0x49c21285188203 0x5f40bf845e82af))) (q (q (w 0x5b400b808c82c3 0x2c2021c21f0086 0x23466940b18b46 0x5fe00b852d0c26) (w 0x357206dc0db1015 0xe545e64183887a 0x1fc04d8bb0830f 0x155a0c4c325008a)) (q (w 0x62e42a825f061a 0x102051c0a31119 0x130c6738cd3098a 0x1b413a83c117ce) (w 0xdec13e883510d2 0x6840518447025e 0x12dc3f7858f01ee 0x5b42a289db1142)))))) (q (q (q (q (q (w 0x26c0348221011a 0xe02036cd6103f2 0x177c6578575063e 0x12c42a984870906) (w 0x774178889b098a 0x1a9437d82590826 0xeec3a5874907b2 0x1b408e8a411a9e)) (q (w 0x163c0348201044a 0x1fbc04d88cd02da 0x4a40d0808d1012 0x35840fc8221096e) (w 0x22c4ed88a10f6e 0x155c24e84c480d3 0x5b4669830d0082 0x3482036c89b0092))) (q (q (w 0x5b444d8cd30162 0x74c03584ea8147 0x1c6038854c80d7 0x2024013809f1a91) (w 0x163c65588348163 0xfc40b640f78766 0x4be2ff816c8253 0x5b209bc027026d)) (q (w 0x2c43441a1848e 0x1cbc3818728835b 0x69c41441af898e 0x1eac00b88670e52) (w 0x6c446883548363 0x720d8c01710ce 0x2c00081b11406 0x6c44a1801c8363)))) (q (q (q (w 0x2b20d8c8690002 0x45c06f40ad8566 0x17d40b640df810a 0x207c00b881c8377) (w 0x1e5c00b87948383 0x7be1f7816c83db 0x7ce3ba80170ee5 0x7d641a80171065)) (q (w 0x30920dfc43f037d 0x6c43fe41fd8ae2 0x6d60da802c840f 0x1a2105c481040d) (w 0x6c463b40698016 0x84e00b8d1e841f 0xb2111c0171a41 0x5c086402d885e))) (q (q (w 0x8b62bd8c60821b 0x3aa06fc3b501bd 0x15ec05b40eb8006 0x8be30982d8816f) (w 0x59a0c5c2630315 0x12e40b54167802e 0x11e2bc804682d7 0x5b206ac57b01a9)) (q (w 0x16940b642318b32 0x91e2d0816c846b 0x5b212ac5a302d9 0x17c40b642598bfa) (w 0x9ee2fb816c84d7 0x5b213ec5f302d9 0x18040b642898bba 0xa6e262816c8523))))) (q (q (q (q (w 0x5b214fc51702d9 0x90c0b642b18a3e 0x8f611e816c8487 0x5b215ac3f702d9) (w 0x9240b6424b8496 0xade26e816c8493 0x5b215fc5fb02d9 0xfd40b642c58c06)) (q (w 0xb2e2f6816c8593 0x5b2166c5e902d9 0x179c0b642d38bd6 0xb562e4852882db) (w 0xff216bc5c90959 0x127414d42d98b92 0xb7620d85530aae 0x7e2104c2090081))) (q (q (w 0x51c0ad820300ea 0x1d601389f102ee 0x1b7c463826901a9 0x94425140d5851a) (w 0x1d20bbc13d14c2 0x5c3fb87a10256 0xef4005874b0d06 0x128c066858480eb)) (q (w 0x1f9c4054251892a 0x2b7c27887fe84d3 0x1fdc2c182690c0e 0x5c09580fd0a0a) (w 0x2baa134c7a10016 0xb7e044832709e2 0x340c0a3829308bd 0x1430385c70792)))) (q (q (q (w 0x12d426584bb1016 0x19e439388030a6a 0x9bc13a827104ee 0x1d8c071803b008e) (w 0x4ac07e85050fea 0xef4013800b002e 0xb7c1b987ff051a 0xee13487a10fee)) (q (w 0x4ac60d814b0b01 0x279c382872b002e 0x3f40058803098e 0x2b82023c7a10fee) (w 0x1ec10082030492 0x7e42c084590aea 0xc45a1407b94c2 0x66c151846308ca))) (q (q (w 0x35434486b30b02 0x1ffc2958315051a 0x4ac02380fd0fea 0xef4013800b002e) (w 0xaf401d8a610fee 0x4a40de4031828e 0x3541d1803081ab 0x2ae403a81770b66)) (q (w 0x15c42c3824704aa 0x132c023803b052e 0xc600580fd1016 0xc403ac5b900f5) (w 0x1d2018c03b008e 0x11c01d8031000a 0x1cac55d80e68063 0x5c55086b70b06))))))) (q (q (q (q (q (q (w 0xa341de800b01fa 0x1ffc57587a10fee 0x71c16940478112 0x13c4023407582da) (w 0x1e8201dc03b064e 0x202a018c03b0062 0x9d42ec8bcb0c0e 0x1174563403b81fa)) (q (w 0x160c11987f70662 0x2c40184c7077a 0xbaa023c08101fa 0x109c530880b0782) (w 0xef407e803b0bb2 0x3bc40180470fee 0xc4128403b8016 0x170c0b440478076))) (q (q (w 0x224405821b0b02 0xc9c09c80eb092a 0xc401d83bd0112 0x4a414a4031808e) (w 0x110c15b816d0922 0x9c5e289c88077 0x1ee27e82ca808f 0x2261b380ff05b1)) (q (w 0x230c2ba845903f1 0xf640b640d5851e 0x56c23e8ac509fa 0x1acc36f88c701aa) (w 0x128c146852b1516 0xbec2c08781004e 0x81c49887ff01fa 0x2c0cf80e50062)))) (q (q (q (w 0x8c43d083610fee 0x35601882071576 0x1cc437d811713e9 0x67c17d83e1070a) (w 0x354018820701fa 0x38e3d083bd0016 0x81c07189310ffd 0x38e3fb88030062)) (q (w 0xef400581e101f9 0x1fdc07186071006 0x32e427c40e38f42 0xdbc1bc87f70ffe) (w 0x3f40718143000a 0x35606a8031040e 0x602071caa10f41 0x35440586b70dee))) (q (q (w 0x1fdc17d837d0f02 0x3f4018820706f2 0xde41be878101c6 0x1ffc3fb828d01fa) (w 0x38e018820706de 0xba41a384a702c5 0x2ae41748219002e 0x12bc16a825519e6)) (q (w 0x35400b831f0aea 0x10fc245848d038a 0xc4103836f052a 0x81c04780e3092a) (w 0x312c39940e38062 0x2c073812b02a2 0xdf43c087f7002e 0x200c018820706f2))))) (q (q (q (q (w 0xc63d080d501c6 0x1fdc013809f0e31 0x4ac06a880b077a 0x200a04fc00b002e) (w 0x27e018809f080e 0x32742c18c2314c1 0x202c26583bd0062 0x2c00b812b01aa)) (q (w 0x1e8404f87f701fa 0x27e0d082cc8063 0xa8203ac1ef00e9 0x4a41b240d5851a) (w 0x1c2071c31b06da 0x138c249818f09ae 0x1c60218005021a 0x39e43b83711abd))) (q (q (w 0xee401c827305a1 0x75408d40eb89a6 0x3fc07c4025804a 0x3f612182cc81f3) (w 0x3fe12a82470575 0x21dc0f685891945 0x12ac47d410d9142 0x90c169411b8952)) (q (w 0xc3416b85548257 0x4e642a823f04be 0xce1ca8d610065 0x40e09881030151) (w 0x118c01180bd03f1 0x97c09c830d00e6 0x2f6309813110aa 0x2f4054809d0205)))) (q (q (q (w 0x934019803f0c46 0xf5c15c8395072e 0x184c16d80430442 0x106415882ca813b) (w 0x184c12182650742 0x2f6097816c8153 0x14b40f680031011 0xf140d64103802e)) (q (w 0x88466680690206 0x50e25382db002e 0x7404680330205 0x642019c017078a) (w 0xcc05482d70272 0x8742a1853d0c46 0x333429f8393072a 0x5c0a182db094e))) (q (q (w 0xb6c31f40338086 0xc342ea40a98236 0x40e3098549084a 0x10c21f818707ad) (w 0xf5a08dc0a905b6 0x15540f3811b049a 0xcc16d80430206 0x1afa081c6130152)) (q (w 0x40c24982db0086 0xb6c02180a9115e 0x40e00b87b68153 0x2de422881ab11d1) (w 0x159c3a280b3008e 0x16cc651870f0cb6 0x9c0428bb5144a 0x7b441a87b70b12)))))) (q (q (q (q (q (w 0x10c00b852d1142 0x2a42bb84b50746 0x22340608222808f 0x228400b85890426) (w 0xf143db80b3802e 0x10c00b8047003a 0x11e05486130746 0x2a41d180430165)) (q (w 0xf1404e40b380f2 0x11c05983910726 0xe4401980bc808f 0x11c0464033872a) (w 0xce00b8033013b 0x40a04ec0170139 0x85c3f7858f065e 0x22841d180a9086a))) (q (q (w 0x84c44682230086 0xea054c0170066 0x5440e9817102b6 0x12ac0bf87b70182) (w 0x1a0c04e82db199a 0x20242c785b30e96 0x84c44682230152 0x10c00b88a10066)) (q (w 0x27c3f784b50746 0x333425584a7013a 0xb6c00b817f0066 0xee094816c8067) (w 0x6c204ec1290549 0x5c45040a98006 0x624067807e8167 0x90c162826480ff)))) (q (q (q (w 0xa6c14882cc8183 0x11602280ce8237 0x4e6245803b0529 0x3aa0a1c12905a5) (w 0x60c0ba40eb85e6 0x264310828d02ba 0x52e005888c8133 0x5761bc82bf0b05)) (q (w 0x52a04bc37b012d 0x25d419e41638532 0x8c4135882f14ae 0x7640008355111e) (w 0x52c44680171116 0x2344327815d022a 0x45412e869d0d42 0x93c0b18791024a))) (q (q (w 0x5c44581d90002 0x2774092c88d0296 0x193c0d3882e8297 0x2c3d883550e8e) (w 0x52c44780171116 0x1fa42c78ca282c7 0x218c0ac8871042e 0x296406b87910c76)) (q (w 0x52c44780170016 0x49440181630c1a 0xf6403d4125911a 0x4ae0f7812a80f7) (w 0x27a0a5c23d0599 0xc4404409f846a 0xc005879682c7 0x1dc3cc416982c6))))) (q (q (q (q (w 0x1040d182ba80ef 0x78c11182dc8083 0x1020b8c2c903de 0xb2c12a82470496) (w 0x7a415d4041817a 0xa7c01d41758412 0x1bc09a403b848e 0x9541e280f90856)) (q (w 0xdb431c803b0576 0xee09480e30636 0x2f1c2298b73081d 0xa630d802880df) (w 0x134413a80f51955 0x3d614c806881c7 0x6cc18186a70a25 0xab45e386270e6e))) (q (q (w 0x1a3c3828abd032e 0x206c163874b0e8a 0xf0402c83990e52 0x5a426381d302a2) (w 0x3d40f6800300ee 0x58c09282070006 0x226a04bc09701eb 0x13f404f40f98086)) (q (w 0x22b429a87ef013f 0x1a7435088d10c9e 0x18ec0ee87971652 0x22b415741358986) (w 0x2ca434e88d1059e 0x130c09a82bf0f2e 0x5a615f8cd2826b 0xb34165817103f9)))) (q (q (q (w 0x1520b8c0f50016 0x92c12481e300da 0x28c14d808f02e2 0x3d40b4800b1136) (w 0x88c08582ba80db 0xb2c12a82470592 0x8b441a40a3859a 0x17020b8c8770217)) (q (w 0x20d40bbc027040a 0x5c438b86330d06 0x7b408a80a309fa 0x2c0b4889b0076) (w 0x5d40f7804082e3 0x9241258055061a 0x10427e810a8083 0x894129869b118e))) (q (q (w 0x21dc0f6811502e2 0x2c0b4889b0076 0x10602080a280ab 0x35405a80350545) (w 0x18cc3378027051a 0x7340ed87170e2a 0x13f441a8055045a 0x21dc03684350082)) (q (w 0x494005889b0076 0x7b408a81f301ea 0xd60b48163012e 0x20d201dc63b1135) (w 0xd401d80170162 0x25c09a81ed02d2 0xd60b180f5024a 0x9c00d81790d41)))))))) (q (q (q (q (q (q (w 0x54403e825d0042 0xafc66984c703a6 0x2c21d88a08037 0x65c0be83488043) (w 0x27943458083157a 0x364618867b044e 0x74c0a881151852 0x34c43b8835098e)) (q (w 0xf3431d881f024a 0x3e4118821b0fde 0x8403b863b1142 0x49419380210036) (w 0xd403b811501ea 0x6e03c8163012e 0xf040a6856301c5 0x2c03487968043))) (q (q (w 0xee1238ccc806b 0x2cba020c2c50c75 0x20ac145805d0ac2 0x1da010c0210f0a) (w 0x16042638021001e 0x35c0ac80a102a2 0x5c005801d00f2 0x15600d82c5024a)) (q (w 0x1c1422982751069 0x163c2d980698e8a 0x54426882170fde 0xf0400d8125006a) (w 0x25e110801a80db 0x544268804b1069 0xf040368085012e 0x1543db88a110d2)))) (q (q (q (w 0xf14666404b824a 0x8d447d40558796 0x28e1e58ccc80db 0x12e02580e5012d) (w 0x25e12382b70599 0x6e025821f0035 0x12e0e984d10585 0x1e12058c2990069)) (q (w 0xd40f68151035e 0x58c00d81250162 0x34c058879881a7 0x1440a940b180f2) (w 0x2dcc2268621086a 0x8a415486830e0a 0x7340ed874b0e8a 0x48c4d788ad0bb6))) (q (q (w 0x4840f981c10b1e 0x2dcc5c883bb0246 0xaa43a287050382 0x4840f9811f0212) (w 0x29043a586a51692 0x1bf2028c1230776 0xc4c06580dd000e 0x19b41dd84bd099e)) (q (w 0xb8c31e8a410e96 0x47c0848b4900a2 0x1fbc520874b0d4a 0x4840f981c1096e) (w 0x6c1dd8123024a 0x6c09281630096 0x2c45040078162 0x2cc44e404b800e))))) (q (q (q (q (w 0x1ddc025819d00a3 0x6c09280071016 0x10ec003c0790162 0x1e04058c2990097) (w 0x9ac13e889a8167 0x99c0a0802881a7 0x66c2298321006e 0x253c5068abd032e)) (q (w 0x1a7434f80110d16 0x74c12e806b141e 0x494263811d02a2 0xa6059804b0036) (w 0xa601480b103d9 0x211429b829f02d9 0x440ce40378462 0x48c092804b00fa))) (q (q (w 0x4601481630036 0x6c091863703e9 0x49421d815103a6 0xa7c12582cc8097) (w 0xde1188845006e 0x1c0b180110095 0x52003c0790052 0x3441084011813e)) (q (w 0xeec23940298332 0x1ae10f88a08097 0x59a03ec21f000d 0x1fba04fc00704b2) (w 0x27c45082170096 0x1c00d807d00f2 0x8d40a5404b824a 0x2c61218a8e813f)))) (q (q (q (w 0xf2059c01701ed 0x1b041b8887701da 0x894108811b02f6 0x3ac13c80670172) (w 0x2cc4348091106a 0x114c2ad856704de 0x2af45e38b73164a 0x1d1c348868f0e0a)) (q (w 0x16cc39f874b0e8a 0x16451a858f0dc2 0x5c10b83bb0fde 0x54402580070036) (w 0x2ce09284d100f2 0x2cc44d81b50141 0x704003807d00a2 0x87c02840b383e6))) (q (q (w 0x9b2068c0070173 0x3740788039071e 0x5ec15480c9041a 0x159c04180290c42) (w 0x2af45b98b25069e 0x1a44336868f0e0a 0x28d439f874b0e8a 0x163c1dd81170b66)) (q (w 0xa4414d809f0fde 0x54402580070036 0x7b40f981c100f2 0x49406884d10166) (w 0x229c382806e8053 0x1642da86f50e8a 0x7d443a83bb022e 0x226c05082591262)))))) (q (w 0x3442d584d10052 0x6c0f980b303da 0x49403c8151000e 0x96413d88a08053) (w 0x22846b987988073 0xe414c801d00fa 0x59800e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040449),(1,5704785945),(2,16980599013),(3,15302393982),(5,2039852),(6,16711630906),(7,9298280537558256099353),(8,9445867978406960685101),(9,3173137236947160457220),(10,138551351525421),(11,2040049),(12,37783101264017565820493849),(13,15301853280),(14,17181605972),(16,529884280607460576283649744932),(17,9445732883617782431840),(18,15827743304541844873233),(20,125352782200877),(21,402911438009569929644002749787042639577092),(22,1139547610291576934),(24,16711680064),(25,132507057758304),(26,360472),(27,5192923331156999173113311810011233),(28,141300197212284),(29,1130539860543242366),(30,19948973277235043740205060),(31,13691363373),(32,1121513418156654688),(33,16980516960),(34,124257297481883),(35,8892398118148678606944),(37,125352782127149),(38,12953436304),(39,77380144830940816575168608),(40,16912449648),(41,9445872513899808006240),(42,1117021365281136736),(44,1026937271729750061),(45,37783433377471235946291241),(46,1531292598621872153),(47,12550586494),(48,572025878663061589),(49,980554900165229981190756499462),(50,8892308039559061831776),(51,427414925729758034899672418378553644679174),(52,14057535936254672805924),(53,16644579452),(54,124259109658750),(56,1153060609002872934),(58,633900866833331733170140012640),(59,83571205996568),(60,40),(61,1153025966668111967),(62,16980410494),(63,559612373225422098920458862616),(67,12544200348022356516869),(68,552187151948410429119451357281),(70,16644571263),(75,1153050709974827110),(76,297103373210452632701299116579911927297446803639681028),(78,968391031161602144),(80,138554572963952),(81,9150639024383408644192),(83,38387564223370524629647419),(84,14227611673),(85,8707908163813708038348),(86,8892375604550803562701),(88,14429986942),(91,15237474523479363862550),(92,12953026672),(93,2576175538829464432596203228962822),(94,9224457535221755002976),(95,131945757810733),(96,869291495844200544),(97,116561118691400),(98,7464206539726112064183526400270375),(102,9482747976102569623648),(105,141304223744112),(106,12101528030948740333576),(107,16711360608),(109,1135023667216056444),(111,1279075626191626252),(112,1585320401322631191),(114,15302565933),(115,1117009815845109846),(116,4538362960727823925270),(119,15302033453),(121,12953370783),(125,68725584338964),(126,1153058959533809790),(127,16845996158),(128,1603340297994346532),(129,1974312),(130,136903493427296),(131,10478164997470417002516),(132,175926223003679),(134,623996741096538846075544240213),(135,15168430299),(136,16979787800),(140,175926222856209),(146,1867876),(147,106114550341728),(148,122609975935072),(149,9445858986055609335904),(150,963886881375977558),(151,141303418437728),(152,106113677860960),(153,4612194984565418827841),(155,5679287636773818297199455648292880),(156,633900866759535753524337754208),(157,1157562001753964608),(158,208915733127276),(159,14094726672422590177311),(161,9445858983856384753760),(162,15237474508084322050083),(170,30225580658762185879633924),(171,5192893616969057504202394837459040),(172,136903627645024),(174,136903492878432),(175,31132533372477877369774105),(176,222852179097177082285734805508),(177,1572928),(178,11745419366),(180,141295700803680),(181,563012083009773616),(182,1153058959534047358),(183,32040223973972566092587012),(187,732945135074409683955969425433),(191,17248952416),(193,13208400238161615429667),(197,8892393620596365713504),(198,4612194978516494032921),(201,37783101264017566357364777),(202,11585127269531094720547),(210,131949717749845),(211,111225787599524400567001129),(212,76170222414210515675701345),(218,136903493427353),(219,4612235516961259814937),(221,141304223744096),(223,1071982619758215270),(224,917571),(225,9224389972431117967570),(229,90673421233555328924459044),(231,13577312604386650095633),(232,1004422578033582177),(246,10201464856),(247,122610244370528),(248,1080961229026099245),(249,917511),(250,917576),(253,1581114),(259,14228652116),(261,136903425654868),(263,1157562007659970644),(265,132507057823962),(266,77380144857964065217855693),(268,130307497500716),(272,1581100),(277,1711436585461579821),(278,13208364209366475923529),(279,596757224824436216000735395936),(284,4612194984565083340848),(289,12953575550),(290,9445872513899808071776),(291,16846250110),(298,16846119038),(300,141303955857534),(301,108203214796074094030086185),(309,141304224751742),(318,141304224686206),(319,14429986919),(320,11953940561512800755716),(321,314474552637028745773414981673),(324,141304090452094),(328,141303418986622),(329,89464310896957067614248968),(330,1753287),(331,1630311),(333,132507191197798),(339,8154438267814385418336),(341,1783483732595408962),(344,132507191599230),(346,122610245099646),(349,15705260236),(351,141303955308640),(352,1270060728543592475),(354,141300197212256),(357,1153052361390276734),(358,1153058959533785214),(359,1878069770868596777),(362,1080995317913337983),(368,1751925545827958790),(369,1765436344710070278),(375,1585329197751697425),(387,1769972933713297474),(390,132505178087520),(411,1080980467190988896),(412,1053963823471042656),(413,115464000900497403604779039),(423,170157966931473173767296646547882488528902),(426,1711436585461620781),(429,4686036006804966973481),(436,12987070831176427577376),(442,119311441272928),(444,136903762026592),(450,13577312600538829135913),(451,1117012018962038881),(452,1585335794821480473),(453,34155733486834876093374489),(455,124826092304153396034289690),(460,4612194975768184725545),(468,1585336894333083680),(470,636376444459050631286431948902),(475,140754200223840),(482,121510733455456),(485,121510330736736),(500,8032096675049588280127517135863814),(511,262470491963644308956066914310),(514,12885819456),(519,32040260867454665727688710),(522,122610379333728),(524,122610378874976),(526,122610110439520),(527,122609573568608),(532,13577312605488040747049),(541,2072620),(543,15369789542),(548,14020097521898190766125),(549,4612172457770383466516),(555,75566460940097947514347730),(557,572025878663061529),(565,1153060609002873052),(578,131407277252710),(581,1071984269831225446),(582,1044959371652808806),(585,132506789388390),(586,136904835899494),(591,129207985799212),(593,140754200338534),(594,124826092376219787239112746),(603,1531948),(612,1080995317913337959),(614,14496768148),(623,132507191599206),(624,1052319159539228630753718378544),(635,106113140916326),(639,15369281580),(641,18777597010780121137247816918254010372),(649,13503584176538450182190),(658,963853891127795736),(659,136353804116071),(687,1720444882952634419),(692,1414184712981143578),(710,1085496718383431782),(715,15238541878790879404052),(718,72844274606351017906864224),(734,10478187529762272133140),(736,10920801280799883444249),(738,141304224292960),(747,1044959372726550630),(774,141303955857504),(777,141303418986592),(780,1139547610291904614),(783,1769950939722072068),(784,1787965338231554052),(785,137454323122278),(787,107598567364772951415431209),(793,3547417),(797,140754200207456),(804,3481929),(807,3481969),(809,3252503),(814,3449113),(818,3186971),(822,3547421),(826,76171514105143635567362132),(833,3547433),(834,3219755),(839,3547437),(840,3383611),(843,3350847),(844,16644554776),(850,3547457),(859,3449161),(875,3449173),(877,563009332754137113),(879,3383639),(885,137454725931218),(893,3514721),(898,3449189),(924,3763523139640452431888),(977,14093884494345543311407),(994,13134617770966043172905),(1015,1523770),(1058,1139547060871864533),(1060,132504104607902),(1066,12953575568),(1107,1585320401255981088),(1113,35666780080896418228256788),(1121,1360021),(1123,3383655),(1126,1360025),(1144,1139547061073256666),(1149,16779067605),(1150,12987079838376689066016),(1153,3383679),(1157,1556633),(1160,3121521),(1163,563009333559427137),(1164,4612235510914550038560),(1176,140754200223957),(1179,1343641),(1188,14295449750),(1191,3416421),(1194,34155881083312061513310249),(1196,120960574849172),(1203,118761551593620),(1204,1711437685778587693),(1217,14093884496543493054526),(1235,11806425167262682292249),(1269,1761446),(1271,12987016787981905764384),(1275,14093884494344469569567),(1280,34155733455309678701953072),(1286,3449129),(1287,2398292924906760044552),(1298,37783433354950489835978772),(1306,4612172462718655553572),(1311,2398292919958219440136),(1312,208915598680123),(1327,4228177943),(1331,995415928669397190),(1334,136904768676053),(1341,58492968690803916469930165103328043077),(1345,2576128491667288936085706539925510),(1349,12101528030949210136584),(1351,1761470),(1360,99136086609449551411879961),(1374,11068532857727250366481),(1378,108211478892378172974243878),(1392,11678310503),(1412,14093884482798926413883),(1415,34156213124705388285263897),(1428,1441214007527940121),(1430,2576145827663652890332513010057222),(1443,1121518367436087494),(1445,1603343596932341796),(1465,1603340847750127651),(1488,186923151433795),(1498,15385147566806989971476),(1499,11806353092075116109849),(1501,208915733127265),(1510,16779067611),(1519,4612235519709703151657),(1531,4612235513113841344553),(1533,487338852971504678199288353649029175386120),(1535,4612235519711716933680),(1536,4686036006805437251632),(1543,1261030437799796741),(1568,137454121836757),(1602,1157562001754292288),(1608,563017029335531545),(1610,1711437685778685997),(1611,1661896990164615260),(1614,4612194984565418827801),(1617,4612235516961394171929),(1626,195720318328899),(1630,12953542822),(1638,136355147104460),(1644,136903761911961),(1655,136904768659655),(1657,1053968221517553861),(1661,139104127590618),(1676,9224403481030506987717),(1703,563017030140936257),(1712,1253479),(1721,9445868009742907645977),(1722,12987016787981436035104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xb34165825503a1 0x90c10081ff090a 0x1f445085811262 0x1c00d803900b2) (w 0xf7c11b40398096 0x614065820d071e 0x1c9434283070d2e 0x15842b385130e3a)) (q (w 0x11345a58b730366 0x1c142148197196a 0x1ca417c86910d1e 0x8e439f874b0e8a) (w 0xeec1aa82cf146a 0x1c127801b0072 0x49426381510096 0x6e03c802903ae))) (q (q (w 0x882014c2550075 0x21a2003c0070036 0x87c202401b8416 0x20d201cc0070002) (w 0xee00381250506 0x7d407383e114f5 0x159c01d88690122 0x5445fb84530ab6)) (q (w 0x1b7c38286fb0f6e 0x16c439f87450e92 0x14426885890776 0x1c09280170072) (w 0x82c2d581a48073 0xe444d81b50142 0xe60038001080a 0x1c00080b90809)))) (q (q (q (w 0x187c0e582e28077 0x2dcc09f834f0106 0x1c1439f89030d22 0x13440a88abd0e8a) (w 0x1c4b4874b0d1e 0xec08181fb024a 0x7040038001080a 0x12e01c81ed03e6)) (q (w 0x2dcc22983a9081d 0x1c1437d81f50202 0x13445dd87450e92 0x1ed40a881170076) (w 0x7cc01c81ed0096 0x112201cc007024a 0x1c26883c100d2 0xec03c812502a2))) (q (q (w 0x394434404b802e 0x226a025c0170096 0x1c0008163020a 0x12c01d8039066e) (w 0x403581628073 0x83c00e403b800e 0x16605d81fa8097 0x207c3ba803b0f6e)) (q (w 0x40b18039024a 0x87c41b403b800e 0x494025895500d3 0x40b1803900f2) (w 0x58a037c03b000e 0x1f6003800100d2 0x1c000821f02c5 0x27dc3d18738813f))))) (q (q (q (q (w 0x1fbc5848057014e 0x7fc65e822510aa 0x9c550817302b6 0x1adc3e2809f0f32) (w 0x1cac4818683129e 0xe1439387330e52 0x1bc0da807d05f6 0x1c0008163098e)) (q (w 0x1e40eb81510076 0x3ba037c039024a 0x1a0c0b9815b1186 0x1f401386270e16) (w 0x160c03b83790096 0x58c037860d01ae 0x54401d80070002 0xe4092807903ae))) (q (q (w 0x1d94407805880df 0x1e401c812500de 0x16c003800102c6 0x1c2c4803900f2) (w 0x8400e405980de 0x18340ac80d70c76 0x1e40a8806f00b2 0x1c00081630076)) (q (w 0x860928039098e 0x299c01cc08906c5 0x600081628077 0xa8202cc1df039d) (w 0x884000401f803e 0x111c003c021000e 0xf1418e81c28043 0x23ea02dc25503de)))) (q (q (q (w 0x10fc24980ad01fe 0x954095406f800e 0x904022407d858a 0x85c54780a51292) (w 0x1c21f8877008b 0x134186822e8113 0x333426f83c5021e 0x116c14a858d0916)) (q (w 0x2b43cb80890696 0x2260038493087e 0x1a04fc441000d 0x11bc00340a788b2) (w 0x2ce2348006815b 0x1a05cc465000d 0xa1400340bb88ce 0x32e27780068193))) (q (q (w 0x1a068c219000d 0x8414040d789ca 0x376231800681b3 0x1a071c6eb000d) (w 0x11ac00340e589c2 0x3ae5fd800681cf 0x1a076c8f1000d 0x115c00340ef99e6)) (q (w 0x2ae055800681e3 0x1a07acd19000d 0x124c00340f7892a 0x40621f800681f3) (w 0x1a081c619000d 0x854003402d805a 0x1600280068217 0x1a08dc02102dd)))))) (q (q (q (q (q (w 0x128c003411d99f6 0x860108154823f 0x1a090c49f000d 0x84c003412589fe) (w 0x13e02780068257 0x1a066c0cd000d 0x188c0034135837e 0x1e03880068283)) (q (w 0x5ca022c1010089 0x4d441a815b004e 0x30043a584fd0d06 0x8840eb84cb192a) (w 0xb52022c04500f2 0x12342458165095e 0x51c02240718202 0x1e5c44d808f03f2))) (q (q (w 0x26c4a440458112 0x22209ac39f0113 0xc7c0a08135019e 0x11427b82170092) (w 0x3bc0518346808b 0xb1403e831f012e 0x20d404784cb193a 0x1bc11087971136)) (q (w 0x90c100809b0486 0x27ac2eb4045808a 0x11445040498202 0xaec06880ac808b) (w 0xc7c071408981de 0x22602d8089048e 0x1b6080806d0029 0xe2a051c2470671)))) (q (q (q (w 0x40409280890776 0x1e5c44d883500da 0x403788090f6e 0x7e4036812480df) (w 0x2284000806f0122 0x1c41444045808a 0xc7c67785750916 0x11400b80f70b02)) (q (w 0x9f400340458202 0x1418f8140800f 0x132c64b4045808a 0xad4095406d834e) (w 0xa5407f80ab02da 0x3e4148848b0216 0x1be02281010536 0x40414d812f0271))) (q (q (w 0x4bc08580fe80e3 0x1c603881010536 0x1c200fc277003d 0x32c029407181f2) (w 0x2f3408e4053800a 0x17c00a4089800a 0x22405940158136 0x121420a816c80bf)) (q (w 0x37446684cd0b8e 0x24dc0dd800503ee 0x8ba02fc28700be 0x4c0574089821e) (w 0x21408b8027010e 0x1e5c045807e8123 0x1fbc09f81950122 0x294112823b0482))))) (q (q (q (q (w 0x18cc36b8a8f0646 0x1d1443b86911206 0x2eec030873f0e96 0xecc3db881f0202) (w 0x186110804510d2 0x226c1aa8911034d 0x1edc110806100de 0x5401a4061906a)) (q (w 0x23440480030f2e 0x21a4450806100df 0x13c01f4061808a 0x13418681eb00e6) (w 0xbc0248165024e 0x88403080f902fe 0x2cb4348833a8093 0x1574138875105fe))) (q (q (w 0x2f7c5ff80fb0e7e 0x1b6c0db8bb50896 0x226c26581d7027a 0x1dd43cb80850092) (w 0xf0441a87b7103e 0x1fbc110804510d2 0x1264508589042e 0x62c01980890255)) (q (w 0x13dc08080f9061a 0xdd443b40339216 0x157c1ec8a830046 0x1404348890300ce) (w 0x1cfc17882f50a12 0x75c09e8bdf17fe 0x98c019889b0996 0x4c44858057044a)))) (q (q (q (w 0x1dd42c4804909ee 0x20d403087b7103e 0x85c3f788a10442 0xffc28184a48047) (w 0x5cc0b085670292 0x41c0438a250b2e 0x1cfc0eb8085004e 0x1b5c3a586830cda)) (q (w 0xf0426585b30e8a 0x15c34c80338b1e 0x49c15e80c103e2 0x226c0ad8165199a) (w 0x1f416281ff012e 0x1fbc011824300e2 0x207c3ba8221042e 0x22843db804510d2))) (q (q (w 0x21a4037883500c2 0xc34c4023808a 0x21a4011821f1012 0x280444d4049808a) (w 0x74c0468835000e 0x202400180350f6e 0x1144348023043e 0x17a003c049044a)) (q (w 0x1e5c00381bb00a6 0x87c04688090006 0x11408088690046 0xacc25380aa800f) (w 0x8e66c848b075a 0x21ac414818d0f15 0xb843d182c08093 0x1d941f286a90cca))))))) (q (q (q (q (q (q (w 0x16f42ae800901b2 0x327406f83891aea 0x21408b8c91036e 0x261da82ef0b12) (w 0x243c2806d00f1 0x1d24481866d0df6 0xd54265873f0e96 0x261da800b0b12)) (q (w 0x1be403c81d701c9 0x20dc08b82fb13de 0x1241da80090f32 0x5c02280a10016) (w 0x16142c08259019a 0x1614011800701ee 0x3dc02281010b02 0xafc08f4009800e))) (q (q (w 0x4ca011c0070002 0x36c024c0c30996 0x40508023002a 0x11400480310016) (w 0x40c004c007002e 0xc0884015800e 0xb400a8031040e 0xe02280070012)) (q (w 0x1eda003c2590b01 0xa004c00306b6 0x35c2a9401584fe 0xec1cd80f08047) (w 0xc6c1b78a6d0072 0x297c4c1402d968e 0x231c4818ac506b2 0xc14683e10dbe)))) (q (q (q (w 0xc0d480508063 0xee1ad81f48073 0x11600182b900e9 0xc647e80310de5) (w 0x16241dd801510ee 0x1e5c08b88350aee 0x282026c06b0006 0xc2d5822106b6)) (q (w 0xc01d8220809f 0x21d408b80308077 0xb42c4857703da 0x5c02783bb052e) (w 0xc02680790076 0x1e41dd803b0326 0x75c03c40318442 0x1414016804b161e))) (q (q (w 0x4ec64287990072 0x88414b824f0c12 0xb60018031009a 0xe4498800f0039) (w 0xb42c0821f0f32 0xc6b0804d0062 0x6a018c0b1005b 0x174040826f12ce)) (q (w 0x1acc36980af01aa 0xe1c43b80b70cb2 0x63408b80270062 0x8843db8797106a) (w 0x80404981ff02b6 0x1ac001802d0486 0x246403d8bfe8037 0x7d408b84cb03ae))))) (q (q (q (q (w 0x1e412182210f0a 0xeec10b87ef0b1e 0xc6016801b04b2 0x16d404184c10235) (w 0x2bc06a8369114e 0x196435986f30e7e 0xc9c4988875016e 0x1e540508117004e)) (q (w 0x24c0ff815b0442 0x87c00b82430402 0x6c12c83bb00f2 0x64c0018031005a) (w 0x1e411083bb0062 0x2a2c05b86b28063 0x9c00e893110f2 0x1a43cc82fb001e))) (q (q (w 0x87c03c8031113a 0x6c00b8259000e 0x80404981ff02b6 0x3584001802d0486) (w 0x2444d40078006 0x2600382210c26 0x215412f82610b39 0x31c4a4400f800e)) (q (w 0x159c1a985d10ad2 0x2dc23d847d0126 0x15dc34886df118e 0xc14682170fde) (w 0xa9c01f800e8037 0xc7c0e483470796 0x7e44b3814702e6 0x9bc04780070442)))) (q (q (q (w 0x6c33c86b301aa 0xbc43b8797004e 0x155a00dc0030f6e 0xd1c03280b90176) (w 0xb60fc80070686 0x3334007815704c9 0x11c1e583c5007e 0x8840798849005a)) (q (w 0x56c047831f000e 0x1882007c02f0036 0xaac0a28649003e 0x130436986d907ce) (w 0xf0402e88b309aa 0x3c434810d010a 0x1fbc00a8877051a 0x15dc2d5852d042e))) (q (q (w 0x1dd43cb82210012 0xc41a87b7103e 0x8841ad889a8013 0x2600480030f6e) (w 0x41419b835b00f1 0x1c1108009002e 0x8c15d40098006 0x3f41658247083e)) (q (w 0xb140f282b10182 0x2b84121800700fa 0x3e001824303fe 0xb2c20c841d0685) (w 0xc7c0dc81c50182 0x7fc00382c515c2 0x2404780030486 0x91c0e284c8802b)))))) (q (q (q (q (q (w 0xc09481430596 0x21dc0748ca28037 0x742658797106a 0x24c1108015066e) (w 0x3c00d815b0402 0x2412182c503fe 0x20aa00ac003000e 0xca011c7851946)) (q (w 0x2bc19a811304e2 0x1e343b58027010a 0x1b5c5d08023016e 0x1cfc3a587450c66) (w 0x163c26583c10b66 0x3403c8337003a 0x3c00d80150082 0x7fc10b809302b6))) (q (q (w 0x2412182c50402 0x2600180070442 0x24006cd610005 0x1c082806a8013) (w 0x1834450400f8012 0x5600480070b8a 0x540048d731141 0x3c00a801d043e)) (q (w 0x3584004800700ee 0x600080078006 0x2b421980110459 0x2600180070002) (w 0xc7c2ba80a3068d 0x58a007c0a700b6 0x9f40734011800e 0x6e3298098802b)))) (q (q (q (w 0x1a0c129822502ed 0xa00ec6a50c66 0x4dc03183510036 0x95c0848c0f016a) (w 0x1a0c37d811904ba 0x1d2446386a50c66 0x29046a7873f0e96 0x9c2c783bb022a)) (q (w 0x1fbc41a800302be 0x10ec4508079096e 0xd40058775103e 0x13f405e401b8022) (w 0x231c0f78433045a 0xc7c35980f50aea 0x9bc06480d50052 0xa5c04e8877004e))) (q (q (w 0x2a400d883500f2 0x400580350022 0x1544ac40238006 0x2c04780230242) (w 0x6c00880350152 0x60c60780208047 0x1a7c50788c70cba 0x226c59481dd0d36)) (q (w 0x149c43b828d0046 0xa5c41a809d004e 0x2a403c81150036 0x2c01a8775103e) (w 0x2e00180110002 0x94070802b0025 0x5240a78a0d0df6 0x28fc507869f0d46))))) (q (q (q (q (w 0x74c09183bb176e 0xc01380110016 0x27c62080368027 0x413e8015108a) (w 0x3145504015800a 0x283435b864f0b82 0x226c4d3869f0d42 0x74c00988a1002a)) (q (w 0x4440f883500f2 0x19d200ac0030016 0x1a7c1d186b71516 0x9c091825d0716) (w 0x6e41b800305f6 0x640e0801303e9 0x4403c800b0776 0x160405388fa8027))) (q (q (w 0x34c00cc00503f2 0x8600b8001113a 0x6c000826b0031 0x2c05f83270042) (w 0x4c0088079002e 0x245a009c08f002a 0xbec008800b0996 0x1e6400981ed0f0a)) (q (w 0x7b2009c0130222 0x2c00980a90092 0x44200ac0070022 0x5e00880130152) (w 0x4c00b801501b5 0xf141a34013800e 0x2200ac013063a 0x5409580eb001e)))) (q (q (q (w 0x1af438b80d504de 0x5a444d8115003a 0x9c008800b03a6 0x27443b85ab00f2) (w 0x441a8013052e 0xf2004c08f0006 0x5240a7825b00b2 0x283c38b8733012a)) (q (w 0x9c08a801d147e 0x149c40f877500f2 0xa5c04e8877051a 0x440ec80010026) (w 0x20d4004800b0996 0x4c000815d0006 0x240ae87968013 0x3b2004c0130002))) (q (q (w 0x6ec0218245008a 0x2400088a1000a 0x4c000815d0026 0x415f83b6800b) (w 0x4400280a90f2e 0x52414940018026 0xcb41f4829d0c42 0x1b5c1a9825b003e)) (q (w 0x1b7c46386830d6e 0x1d2c3a282f505fe 0xf0411583990e7e 0x5ac3bd875b0f06) (w 0x1dc0f6800b03b2 0xa3410383150a4a 0x2a40618001025a 0xc00280130022)))))))) (w 0xd000e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  intro h14 h28 h44 h52 h58 h60 h64 h73 h84 h90 h91 h92 h94 h100 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4072,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2435,Z3299⟩,⟨⟨Z440,Z4149,Z440,Z440⟩,Z1735,Z2623,Z3514⟩,⟨(R u71 Z751 71),Z2031,Z2808,Z3775⟩,⟨Z1038,(R Z2270 u100 100),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3945⟩⟩,⟨⟨⟨Z158,Z4099,Z158,Z158⟩,(R u94 (R u90 Z1544 90) 94),Z2473,Z3321⟩,⟨⟨(R u91 Z529 91),(R Z4165 u60 60),(R u91 Z529 91),(R u91 Z529 91)⟩,(R (R Z1842 u44 44) u52 52),(R u37 Z2703 37),Z3617⟩,⟨Z776,(R u121 Z2102 121),Z2843,Z3823⟩,⟨(R u94 Z1119 94),Z2325,(R u121 Z3142 121),(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4117,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u91 Z1585 91),(R u121 Z2519 121),Z3382⟩,⟨(R Z595 u92 92),(R u37 Z1907 37),Z2762,Z3663⟩,⟨(R u1 Z823 1),(R Z2164 u122 122),Z2888,Z3874⟩,⟨(R u71 Z1171 71),(R u14 Z2348 14),(R u94 Z3199 94),Z4003⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4133,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 Z1635 94),Z2579,Z3437⟩,⟨(R u7 Z710 7),(R u37 (R u7 Z1962 7) 37),Z2788,Z3718⟩,⟨(R Z938 u27 27),Z2205,(R u57 Z2923 57),Z3907⟩,⟨Z1202,Z2388,Z3246,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4076 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1447,(R (R Z2456 u44 44) u64 64),Z3303⟩,⟨⟨(R u14 Z458 14),Z4153,(R u14 Z458 14),(R u14 Z458 14)⟩,(R (R (R Z1761 u66 66) u97 97) u100 100),Z2632,Z3527⟩,⟨(R u14 Z761 14),Z2051,Z2815,Z3782⟩,⟨(R (R Z1072 u69 69) u81 81),Z2276,(R u57 Z3106 57),Z3950⟩⟩,⟨⟨⟨Z163,(R Z4105 u100 100),Z163,Z163⟩,Z1556,Z2482,Z3328⟩,⟨Z546,(R u37 Z1879 37),(R u101 Z2732 101),Z3632⟩,⟨Z791,Z2126,Z2856,Z3827⟩,⟨(R u7 Z1132 7),(R u14 Z2333 14),(R u121 Z3150 121),(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4121,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u91 Z1597 91),Z2560,Z3388⟩,⟨(R u14 Z602 14),(R u37 Z1911 37),Z2767,Z3689⟩,⟨Z865,(R Z2169 u122 122),Z2901,Z3878⟩,⟨Z1182,Z2361,Z3211,Z4009⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4137 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3449⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z1988 71) 101),Z2793,Z3724⟩,⟨Z971,(R Z2221 u123 123),(R u57 Z2927 57),Z3921⟩,⟨Z1224,Z2395,(R Z3259 u123 123),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1472 u30 30),(R (R Z2460 u44 44) u64 64),Z3308⟩,⟨⟨(R u90 Z482 90),Z4157,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1788,(R Z2646 u123 123),Z3589⟩,⟨Z768,(R Z2059 u100 100),Z2830,Z3787⟩,⟨Z1089,(R u101 Z2304 101),(R u57 Z3116 57),Z3954⟩⟩,⟨⟨⟨Z247,(R Z4109 u100 100),Z247,Z247⟩,Z1568,Z2487,Z3337⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1891 101),(R u101 Z2742 101),Z3651⟩,⟨Z803,(R (R Z2141 u44 44) u58 58),Z2875,Z3831⟩,⟨(R u7 Z1143 7),Z2340,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3993 u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4125,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1614,(R Z2566 u58 58),Z3424⟩,⟨(R u14 Z657 14),Z1931,Z2771,Z3696⟩,⟨Z877,Z2189,Z2908,Z3882⟩,⟨Z1191,Z2372,Z3231,Z4013⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4141,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1723,(R Z2593 u122 122),Z3477⟩,⟨(R u7 Z725 7),Z2011,Z2797,Z3756⟩,⟨(R (R Z992 u28 28) u52 52),Z2253,(R u121 Z2940 121),Z3929⟩,⟨(R Z1231 u84 84),Z2414,Z3291,Z4063⟩⟩⟩,⟨⟨⟨⟨Z141,Z4091,Z141,Z141⟩,(R u94 (R u90 Z1531 90) 94),Z2465,Z3314⟩,⟨⟨(R (R Z519 u9 9) u27 27),Z4161,(R (R Z519 u9 9) u27 27),(R (R Z519 u9 9) u27 27)⟩,Z1819,Z2684,Z3613⟩,⟨(R u14 Z772 14),(R u57 Z2076 57),Z2836,Z3801⟩,⟨(R Z1101 u30 30),(R u101 Z2313 101),(R u121 Z3132 121),Z3958⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4113 u100 100),(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z1579 u27 27),(R u57 Z2497 57),Z3359⟩,⟨Z576,(R u101 Z1901 101),Z2755,Z3656⟩,⟨(R Z807 u78 78),Z2145,(R (R Z2884 u52 52) u64 64),Z3861⟩,⟨(R u71 Z1161 71),(R u14 Z2344 14),Z3187,(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4129,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1630 u30 30) u64 64),Z2571,Z3432⟩,⟨(R u14 Z670 14),(R u101 Z1937 101),Z2781,Z3712⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R Z2195 u44 44),(R u57 Z2919 57),Z3886⟩,⟨Z1197,Z2382,(R Z3235 u64 64),Z4050⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z4145,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1728,(R Z2616 u52 52),Z3508⟩,⟨(R u71 Z742 71),Z2025,Z2803,Z3761⟩,⟨(R (R Z996 u28 28) u52 52),Z2261,(R u57 Z3011 57),Z3937⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2427,Z3295,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4073,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2437,Z3300⟩,⟨⟨(R u14 Z451 14),(R Z4150 u60 60),(R u14 Z451 14),(R u14 Z451 14)⟩,Z1737,Z2624,Z3515⟩,⟨Z754,Z2033,Z2810,Z3776⟩,⟨(R Z1044 u5 5),(R Z2271 u100 100),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3946⟩⟩,⟨⟨⟨Z159,Z4101,Z159,Z159⟩,(R u94 (R Z1550 u78 78) 94),Z2474,Z3322⟩,⟨⟨(R u91 (R u73 Z531 73) 91),(R Z4166 u60 60),(R u91 (R u73 Z531 73) 91),(R u91 (R u73 Z531 73) 91)⟩,(R (R Z1843 u44 44) u52 52),(R u37 Z2710 37),Z3618⟩,⟨Z777,(R u121 (R u73 Z2106 73) 121),Z2847,Z3824⟩,⟨(R u94 Z1120 94),Z2329,(R u121 Z3143 121),(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4118,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u91 Z1586 91),(R u121 Z2525 121),Z3384⟩,⟨(R Z596 u92 92),(R u37 Z1908 37),Z2764,Z3665⟩,⟨(R u1 Z828 1),(R Z2166 u122 122),Z2889,Z3875⟩,⟨(R u71 Z1172 71),(R u14 Z2349 14),(R u94 Z3200 94),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4134,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1636 94),Z2580,Z3439⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1971 7) 37),Z2790,Z3719⟩,⟨(R Z943 u27 27),(R Z2217 u123 123),(R u57 Z2924 57),Z3909⟩,⟨Z1212,Z2389,Z3247,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4077,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1469 u30 30),(R Z2457 u44 44),Z3304⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4154,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1765,(R Z2641 u123 123),Z3528⟩,⟨(R u14 Z762 14),Z2053,Z2817,Z3783⟩,⟨(R (R Z1075 u69 69) u81 81),(R u37 Z2278 37),(R u57 Z3110 57),Z3951⟩⟩,⟨⟨⟨Z164,(R Z4106 u100 100),Z164,Z164⟩,Z1557,Z2484,Z3330⟩,⟨Z548,(R u37 Z1880 37),(R u101 Z2734 101),Z3635⟩,⟨Z794,Z2135,Z2858,Z3828⟩,⟨(R u7 Z1135 7),Z2335,Z3158,(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4122,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 Z1598 91),(R (R Z2562 u52 52) u58 58),Z3390⟩,⟨(R u14 Z609 14),(R u37 Z1912 37),Z2768,Z3690⟩,⟨Z868,Z2170,Z2903,Z3879⟩,⟨Z1183,Z2366,Z3227,Z4010⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4138,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3452⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z1997 71) 101),Z2794,Z3733⟩,⟨Z973,(R Z2222 u123 123),(R u57 Z2928 57),Z3923⟩,⟨Z1228,Z2401,(R Z3260 u123 123),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u94 Z1477 94),(R (R Z2461 u44 44) u64 64),Z3309⟩,⟨⟨Z493,Z4158,Z493,Z493⟩,Z1791,Z2674,Z3596⟩,⟨(R u14 Z769 14),Z2064,Z2832,Z3789⟩,⟨Z1092,(R u101 Z2307 101),(R u57 Z3117 57),Z3955⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4110 u100 100),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1569,Z2488,Z3339⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1892 101),Z2748,Z3652⟩,⟨Z804,(R Z2142 u58 58),(R (R Z2880 u52 52) u64 64),Z3832⟩,⟨(R u7 Z1145 7),Z2341,(R (R Z3183 u30 30) u58 58),(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4126 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1627 u28 28) u30 30),(R (R Z2567 u52 52) u58 58),Z3425⟩,⟨(R u14 Z659 14),(R u101 Z1932 101),Z2772,Z3707⟩,⟨Z880,(R Z2191 u44 44),Z2909,Z3883⟩,⟨Z1193,(R Z2377 u78 78),(R Z3232 u64 64),(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z386,Z4142,Z386,Z386⟩,Z1724,Z2594,Z3488⟩,⟨Z728,Z2022,Z2798,Z3758⟩,⟨(R Z993 u52 52),Z2255,(R u121 Z2942 121),Z3931⟩,⟨(R Z1234 u84 84),Z2415,Z3292,Z4064⟩⟩⟩,⟨⟨⟨⟨Z155,Z4093,Z155,Z155⟩,(R u94 (R u90 Z1533 90) 94),Z2466,Z3317⟩,⟨⟨(R u91 (R u73 Z522 73) 91),(R Z4162 u60 60),(R u91 (R u73 Z522 73) 91),(R u91 (R u73 Z522 73) 91)⟩,Z1822,(R (R Z2696 u84 84) u100 100),Z3614⟩,⟨(R u14 Z773 14),(R u121 Z2093 121),Z2837,Z3818⟩,⟨(R Z1102 u30 30),(R u101 Z2316 101),(R u121 Z3136 121),Z3959⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4114,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1580 91),(R u57 Z2499 57),Z3372⟩,⟨Z579,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2757,Z3658⟩,⟨(R Z808 u78 78),Z2154,(R (R Z2885 u52 52) u64 64),Z3866⟩,⟨(R u71 Z1163 71),(R u14 Z2345 14),(R u94 Z3188 94),(R Z3998 u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4130,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1631 u28 28) u64 64),Z2573,Z3433⟩,⟨(R (R u14 Z675 14) u30 30),(R u101 Z1939 101),Z2783,Z3713⟩,⟨Z917,Z2198,(R u57 Z2920 57),Z3895⟩,⟨Z1199,Z2383,(R Z3236 u64 64),Z4051⟩⟩,⟨⟨⟨(R u73 (R u65 Z428 65) 73),Z4146,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1729,(R Z2618 u52 52),Z3509⟩,⟨(R u71 Z745 71),Z2028,Z2804,Z3762⟩,⟨Z1025,Z2262,(R u57 Z3013 57),(R Z3940 u84 84)⟩,⟨(R u91 Z1384 91),Z2430,Z3296,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2439,Z3301⟩,⟨⟨(R u14 Z453 14),Z4151,(R u14 Z453 14),(R u14 Z453 14)⟩,Z1755,Z2627,Z3519⟩,⟨Z758,Z2034,Z2811,Z3778⟩,⟨(R Z1049 u5 5),(R Z2273 u100 100),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3948 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z4103 u100 100),Z160,Z160⟩,Z1553,Z2476,Z3325⟩,⟨⟨(R u91 (R u73 Z535 73) 91),Z4167,(R u91 (R u73 Z535 73) 91),(R u91 (R u73 Z535 73) 91)⟩,(R (R Z1844 u44 44) u52 52),Z2722,Z3619⟩,⟨Z778,(R u121 (R u73 Z2109 73) 121),Z2850,Z3825⟩,⟨(R u94 Z1122 94),Z2330,(R u121 Z3144 121),(R (R Z3987 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4119,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1588,(R (R Z2537 u81 81) u97 97),Z3385⟩,⟨(R Z597 u92 92),(R u37 Z1909 37),Z2765,Z3670⟩,⟨Z833,(R Z2167 u122 122),Z2891,Z3876⟩,⟨(R u71 Z1174 71),Z2356,(R u94 Z3204 94),Z4007⟩⟩,⟨⟨⟨Z360,Z4135,Z360,Z360⟩,(R Z1657 u92 92),Z2583,Z3441⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1973 7) 37),Z2791,Z3721⟩,⟨(R u91 Z961 91),(R Z2219 u123 123),(R u57 Z2925 57),(R Z3915 u100 100)⟩,⟨Z1217,Z2392,Z3252,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4078,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1470 u30 30),(R (R Z2458 u44 44) u64 64),Z3306⟩,⟨⟨(R u73 Z470 73),(R Z4155 u60 60),(R u73 Z470 73),(R u73 Z470 73)⟩,Z1773,(R Z2644 u123 123),Z3531⟩,⟨Z764,Z2057,Z2821,Z3784⟩,⟨Z1076,(R u37 Z2294 37),(R u57 Z3111 57),Z3952⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u84 84) u100 100),(R Z4107 u100 100),(R (R (R (R Z190 u66 66) u67 67) u84 84) u100 100),(R (R (R (R Z190 u66 66) u67 67) u84 84) u100 100)⟩,Z1562,Z2485,Z3333⟩,⟨(R Z567 u28 28),(R u37 (R Z1888 u5 5) 37),(R u101 Z2738 101),Z3644⟩,⟨Z801,(R (R Z2138 u44 44) u58 58),Z2859,Z3829⟩,⟨(R u7 Z1137 7),(R u14 Z2336 14),(R (R Z3179 u58 58) u64 64),(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4123,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1603,(R (R Z2563 u52 52) u58 58),Z3394⟩,⟨(R (R Z625 u5 5) u9 9),(R u37 Z1913 37),Z2769,Z3691⟩,⟨Z871,Z2183,Z2906,Z3880⟩,⟨Z1187,Z2367,Z3229,Z4011⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4139,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3458⟩,⟨(R u7 Z722 7),(R u101 (R u71 Z1999 71) 101),Z2795,Z3735⟩,⟨Z976,Z2250,(R (R u57 Z2929 57) u58 58),Z3925⟩,⟨(R Z1229 u84 84),Z2406,(R Z3262 u123 123),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1499 u89 89),Z2462,Z3310⟩,⟨⟨Z500,(R Z4159 u60 60),Z500,Z500⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z2675,Z3610⟩,⟨(R u14 Z770 14),(R u57 Z2067 57),Z2833,Z3791⟩,⟨(R Z1097 u30 30),(R u101 Z2310 101),(R u57 Z3118 57),Z3956⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R Z4111 u60 60) u100 100),(R u14 Z262 14),(R u14 Z262 14)⟩,(R Z1574 u27 27),(R u57 Z2490 57),Z3351⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1895 101),Z2753,Z3653⟩,⟨(R Z805 u78 78),(R (R Z2143 u44 44) u58 58),(R (R Z2881 u52 52) u64 64),Z3833⟩,⟨(R u7 Z1146 7),(R u14 Z2342 14),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z3995 u84 84)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4127 u60 60),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2568,Z3427⟩,⟨(R u14 Z663 14),(R u101 Z1933 101),Z2773,Z3708⟩,⟨(R Z889 u26 26),(R Z2193 u44 44),Z2910,Z3884⟩,⟨Z1194,(R Z2379 u78 78),(R Z3233 u64 64),Z4015⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4143,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1726,Z2613,Z3501⟩,⟨(R u71 Z736 71),Z2023,Z2799,Z3759⟩,⟨(R (R Z994 u28 28) u52 52),Z2256,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3933 u60 60)⟩,⟨(R u57 Z1253 57),Z2418,Z3293,Z4065⟩⟩⟩,⟨⟨⟨⟨Z156,Z4095,Z156,Z156⟩,(R u94 (R u90 Z1537 90) 94),Z2468,Z3318⟩,⟨⟨(R u91 Z525 91),Z4163,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1831,(R (R Z2697 u84 84) u100 100),Z3615⟩,⟨(R u14 Z774 14),(R u121 Z2096 121),Z2839,Z3820⟩,⟨(R u94 Z1113 94),(R u101 Z2320 101),(R u121 Z3137 121),(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z4115,(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,Z1583,(R u57 Z2503 57),Z3373⟩,⟨Z587,Z1905,Z2758,Z3660⟩,⟨(R Z810 u78 78),Z2156,Z2886,Z3868⟩,⟨(R u71 Z1165 71),Z2346,(R u94 Z3193 94),Z4001⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4131,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2574,Z3434⟩,⟨(R (R u14 Z676 14) u30 30),Z1957,Z2784,Z3715⟩,⟨Z921,Z2200,(R u57 Z2921 57),(R Z3899 u84 84)⟩,⟨Z1200,Z2385,Z3239,(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u73 (R u65 Z431 65) 73),Z4147,(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1732,(R Z2619 u52 52),Z3510⟩,⟨(R u71 Z748 71),Z2029,Z2806,Z3763⟩,⟨Z1028,Z2265,Z3095,Z3941⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2432,Z3297,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),Z4075,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2444,Z3302⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R (R (R Z1760 u66 66) u97 97) u100 100),Z2630,Z3521⟩,⟨(R u14 Z759 14),Z2035,Z2813,Z3780⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2274 u100 100),Z3105,Z3949⟩⟩,⟨⟨⟨Z161,(R Z4104 u100 100),Z161,Z161⟩,Z1555,Z2479,Z3327⟩,⟨(R u91 Z538 91),(R u37 Z1873 37),(R u101 Z2729 101),Z3620⟩,⟨Z790,Z2117,Z2855,Z3826⟩,⟨Z1129,Z2332,(R u121 Z3149 121),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4120,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u91 Z1592 91),Z2541,Z3386⟩,⟨Z599,(R u37 Z1910 37),Z2766,Z3675⟩,⟨Z864,(R Z2168 u122 122),Z2892,Z3877⟩,⟨(R u71 Z1175 71),Z2358,(R Z3205 u122 122),Z4008⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4136,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2586,Z3446⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1974 7) 37),Z2792,Z3722⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z2220 u123 123),(R u57 Z2926 57),Z3918⟩,⟨Z1223,Z2394,(R Z3258 u123 123),Z4058⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4079 u100 100),Z61,Z61⟩,(R Z1471 u30 30),(R Z2459 u64 64),Z3307⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4156,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1787,(R Z2645 u123 123),Z3534⟩,⟨Z765,(R Z2058 u100 100),Z2824,Z3786⟩,⟨Z1088,Z2299,(R u57 Z3112 57),Z3953⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u67 67) u84 84) u100 100),(R Z4108 u100 100),(R (R (R (R Z191 u66 66) u67 67) u84 84) u100 100),(R (R (R (R Z191 u66 66) u67 67) u84 84) u100 100)⟩,Z1563,Z2486,Z3335⟩,⟨(R Z568 u44 44),(R u101 Z1889 101),(R u101 Z2740 101),Z3645⟩,⟨Z802,(R (R Z2140 u44 44) u58 58),Z2862,Z3830⟩,⟨(R u7 Z1139 7),(R u14 Z2339 14),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3992 u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4124,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1606,(R (R Z2565 u52 52) u58 58),Z3397⟩,⟨(R (R Z649 u69 69) u78 78),(R u37 Z1915 37),Z2770,Z3692⟩,⟨Z876,Z2188,Z2907,Z3881⟩,⟨Z1189,Z2369,Z3230,Z4012⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4140,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1712,(R Z2592 u122 122),Z3463⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z2000 71) 101),Z2796,Z3752⟩,⟨(R Z991 u28 28),Z2252,(R u121 Z2939 121),Z3927⟩,⟨(R Z1230 u84 84),Z2411,(R Z3263 u123 123),(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u94 (R u90 Z1527 90) 94),Z2463,Z3313⟩,⟨⟨(R (R Z514 u9 9) u27 27),Z4160,(R (R Z514 u9 9) u27 27),(R (R Z514 u9 9) u27 27)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),Z2678,Z3612⟩,⟨(R u14 Z771 14),(R u57 Z2070 57),Z2834,Z3792⟩,⟨(R Z1098 u30 30),(R u101 Z2311 101),(R u57 Z3124 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z4112 u100 100),(R u14 Z264 14),(R u14 Z264 14)⟩,(R Z1578 u27 27),(R u57 Z2493 57),Z3352⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1896 101),Z2754,Z3654⟩,⟨(R Z806 u78 78),Z2144,(R Z2882 u52 52),Z3854⟩,⟨(R u7 Z1149 7),Z2343,Z3186,(R (R Z3996 u60 60) u84 84)⟩⟩,⟨⟨⟨Z334,Z4128,Z334,Z334⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2570,Z3430⟩,⟨(R u14 Z665 14),(R u101 Z1936 101),Z2780,Z3710⟩,⟨(R u90 Z908 90),(R Z2194 u44 44),Z2911,Z3885⟩,⟨Z1195,(R Z2380 u78 78),(R Z3234 u64 64),Z4016⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),(R Z4144 u60 60),(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1727,(R Z2615 u52 52),Z3505⟩,⟨(R u71 Z739 71),Z2024,Z2802,Z3760⟩,⟨(R (R Z995 u28 28) u52 52),Z2259,(R u57 Z3010 57),Z3935⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2420,Z3294,(R Z4067 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z157,(R Z4097 u60 60),Z157,Z157⟩,(R u94 (R u90 Z1539 90) 94),Z2470,Z3319⟩,⟨⟨Z526,Z4164,Z526,Z526⟩,(R (R Z1839 u44 44) u52 52),Z2700,Z3616⟩,⟨Z775,(R u121 (R u73 Z2100 73) 121),Z2841,Z3821⟩,⟨(R u94 Z1117 94),(R u101 Z2322 101),(R u121 Z3138 121),(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4116,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,(R u91 Z1584 91),(R u121 Z2516 121),Z3375⟩,⟨(R Z593 u92 92),(R u37 Z1906 37),Z2760,Z3661⟩,⟨(R u1 Z814 1),Z2158,Z2887,Z3873⟩,⟨(R u71 Z1167 71),(R u14 Z2347 14),(R u94 Z3194 94),Z4002⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4132,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 Z1634 94),Z2577,Z3436⟩,⟨(R (R u14 Z678 14) u30 30),Z1958,Z2786,Z3716⟩,⟨Z924,Z2203,(R u57 Z2922 57),Z3901⟩,⟨Z1201,Z2386,Z3241,Z4054⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),Z4148,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1734,Z2621,Z3512⟩,⟨(R u71 Z749 71),Z2030,Z2807,Z3764⟩,⟨Z1032,Z2268,(R (R Z3099 u122 122) u123 123),Z3944⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2434,Z3298,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
