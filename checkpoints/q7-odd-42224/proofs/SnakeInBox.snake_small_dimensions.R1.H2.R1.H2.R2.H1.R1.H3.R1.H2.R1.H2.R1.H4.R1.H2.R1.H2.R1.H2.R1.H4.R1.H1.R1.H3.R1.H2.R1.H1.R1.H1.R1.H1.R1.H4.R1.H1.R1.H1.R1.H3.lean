import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2222217 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136349643374616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732491784) (lf 51132995510293) (lf 8389615723)) (node (node (lf 11879456905) (lf 17047142526) (lf 11879456905) (lf 11879456905)) (lf 132503030800529) (lf 53332555767837) (lf 3424537)) (node (node (lf 7969714099905612644488) (lf 136353669906516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 140200686117047) (lf 1892515) (lf 3277139)) (node (lf 88521223381137) (lf 876623) (lf 62129856897071) (lf 3539321))) (node (node (node (lf 1237127) (lf 131951865233436) (lf 1237127) (lf 1237127)) (lf 7181000739) (lf 12618104419007622332438) (lf 69826975227967)) (node (node (lf 46732801122323) (lf 12885549120) (lf 46732801122323) (lf 46732801122323)) (lf 1482900) (lf 123709890928797) (lf 3375401)) (node (node (lf 85837127537679366701088780) (lf 138553901154406) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4362477601) (lf 13208400242012120989734) (lf 3277149)) (node (lf 11476967587) (lf 7315628109) (lf 9372026984762365821102) (lf 3539327))) (node (node (node (lf 110512261243017) (lf 131952670539816) (lf 110512261243017) (lf 110512261243017)) (lf 91277957943850287122169894) (lf 123709622509721) (lf 3227907)) (node (node (lf 116558702772373) (lf 16912449603) (lf 116558702772373) (lf 116558702772373)) (lf 532539) (lf 69825498701855) (lf 3277119)) (node (lf 10805829787) (lf 5704884293) (lf 136904835670185) (lf 3506533)) (node (lf 434213) (lf 1712335) (lf 1085498367919587536) (lf 13422878792))) (node (node (node (lf 1695889) (lf 136351522422836) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 9150593986187708924056) (lf 3178765)) (node (node (lf 1253401) (lf 15033172047) (lf 1253401) (lf 1253401)) (lf 1024053) (lf 53332689952801) (lf 3408201)) (node (lf 35736342732825) (lf 44535120453701) (lf 8389501035) (lf 3441009)) (node (lf 127005875314855) (lf 123709085556937) (lf 8523800679) (lf 17046757502)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 128104984289445) (lf 12544200348022960848916) (lf 8523833403)) (node (node (lf 7674638256168252833928) (lf 12482895930) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080969475564830864) (lf 68725718556749) (lf 3522845)) (node (node (lf 972865490711117960) (lf 126458199326806) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015911309471) (lf 23891640388) (lf 3473749)) (node (lf 123708011454621) (lf 1925325) (lf 69826438291503) (lf 3391869))) (node (node (node (lf 22541666164741) (lf 98967321215016) (lf 22541666164741) (lf 22541666164741)) (lf 129205167022243) (lf 122609976533143) (lf 14093884496544902398014)) (node (node (lf 29138736029701) (lf 123158187999296) (lf 29138736029701) (lf 29138736029701)) (lf 104465886920854) (lf 139103053717709) (lf 3506473)) (node (node (lf 720662262378037388) (lf 139654083887216) (lf 720662262378037388) (lf 720662262378037388)) (lf 12953567392) (lf 128108608413863) (lf 3342687)) (node (lf 1400995) (lf 15906513101) (lf 62129856946225) (lf 10470088732))) (node (node (node (lf 5167620109) (lf 12215287860) (lf 5167620109) (lf 5167620109)) (lf 16040468655) (lf 123709622493385) (lf 3326211)) (node (node (lf 17044108140563) (lf 116561655005256) (lf 17044108140563) (lf 17044108140563)) (lf 3959857181) (lf 123710025195735) (lf 3440961)) (node (lf 10671579287) (lf 13691846853) (lf 1925227) (lf 3424615)) (node (lf 11275640994) (lf 1712209) (lf 1085498367650955440) (lf 14227767303))) (node (node (node (lf 927837191354318982) (lf 12886392896) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362477585) (lf 14967087323) (lf 3244303)) (node (node (lf 10330320810210796666888) (lf 16107044943) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823350956091) (lf 1585320401457250336) (lf 3539273)) (node (lf 53330676293661) (lf 1477220814650114056) (lf 925805) (lf 3539313)) (node (lf 6715398561535624495238) (lf 132505178546321) (lf 25233924214) (lf 12215058456)))) (node (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 990910679573102740) (lf 1711436586065690716)) (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 123709890978005) (lf 3326241)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 140200551833775) (lf 195720318058532) (lf 3408215)) (node (lf 123708011454609) (lf 128657491869900) (lf 132507192090855) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 11274838056) (lf 40134926016521) (lf 40134926016521)) (lf 892977) (lf 118761685827734) (lf 17114710238)) (node (node (lf 46732801187861) (lf 138551351017536) (lf 46732801187861) (lf 46732801187861)) (lf 104465886920854) (lf 8265136760400524181660) (lf 3359023)) (node (lf 990879889489035404) (lf 565315) (lf 132506789404873) (lf 3473761)) (node (lf 2751766563) (lf 15906611405) (lf 13577312605488510795824) (lf 12080701492))) (node (node (node (lf 13691486349) (lf 109963242962996) (lf 13691486349) (lf 13691486349)) (lf 16040452263) (lf 119311307448473) (lf 3482023)) (node (node (lf 10256777031044682629126) (lf 131954818023496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8389091357) (lf 140202699612375) (lf 3547567)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 1941739) (lf 3359083)) (node (lf 56627600613411) (lf 53331750395921) (lf 974899) (lf 15033171975))) (node (node (node (lf 2214731785) (lf 1695926) (lf 2214731785) (lf 2214731785)) (lf 62126769446953) (lf 1810525) (lf 3391763)) (node (node (lf 1261025489527685128) (lf 16912449615) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 69823216705567) (lf 123710025179297) (lf 3260747)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 139104396091627) (lf 3506547)) (node (lf 22542605918217) (lf 5704933395) (lf 3080313) (lf 109961363914776)))) (node (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (lf 1400875) (lf 1761367) (lf 16980476124)) (node (node (lf 29138736029715) (lf 138550948364346) (lf 29138736029715) (lf 29138736029715)) (lf 3557072917) (lf 121510733455517) (lf 3211559)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 9371806279240076607646) (lf 65427854647335) (lf 3539287)) (node (lf 2886000675) (lf 7315529805) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 79791760605864921497911300) (lf 116559507521576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 136903762043093) (lf 140203706269886)) (node (node (lf 117108525703317) (lf 14362001475) (lf 117108525703317) (lf 117108525703317)) (lf 12752216218) (lf 69825498701915) (lf 3473717)) (node (lf 6375612447) (lf 46734412161093) (lf 128108608430249) (lf 3375461)) (node (lf 335909) (lf 663631) (lf 132507192107241) (lf 12483354682))) (node (node (node (lf 647215) (lf 117659824472116) (lf 647215) (lf 647215)) (lf 4362477615) (lf 136904298930329) (lf 3178761)) (node (node (lf 118209782210711) (lf 14227767375) (lf 118209782210711) (lf 118209782210711)) (lf 532509) (lf 9371950412022486253726) (lf 3227975)) (node (lf 35736342749209) (lf 963883583378350214) (lf 1925291) (lf 3309935)) (node (lf 10847144907794593103878) (lf 62128917192721) (lf 1666398940255895602) (lf 16643981319))) (node (node (node (lf 5436088337) (lf 15436529766) (lf 5436088337) (lf 5436088337)) (lf 132503030849705) (lf 68725718605909) (lf 3277079)) (node (node (lf 88520954929289) (lf 117661971955796) (lf 88520954929289) (lf 88520954929289)) (lf 106115691405471) (lf 1013431976714698912) (lf 3178833)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 1957999) (lf 3424633)) (node (lf 1333091880732508196) (lf 1744981) (lf 16712007896) (lf 117657945423896))))) (node (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 1531274456545771588) (lf 8389615675)) (node (node (lf 14026940553) (lf 105565599039546) (lf 14026940553) (lf 14026940553)) (lf 132504104607889) (lf 68725987057741) (lf 3473689)) (node (node (lf 972865490711134356) (lf 138552693194836) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200686117039) (lf 1925283) (lf 3375445)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 69826572574767) (lf 3187075))) (node (node (node (lf 1368199) (lf 136349911810076) (lf 1368199) (lf 1368199)) (lf 7181131819) (lf 12618104422856248573974) (lf 69826438225983)) (node (node (lf 15944596496389) (lf 13893107776) (lf 15944596496389) (lf 15944596496389)) (lf 12148048020) (lf 139103322218701) (lf 3408169)) (node (node (lf 88521223397525) (lf 139653412798566) (lf 88521223397525) (lf 88521223397525)) (lf 1441187619047604256) (lf 16040927463) (lf 3211615)) (node (lf 1351843) (lf 100344827939109294114897932) (lf 9372022478413690945710) (lf 10200743943))) (node (node (node (lf 756688309946753158) (lf 136350717116456) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879702699) (lf 136903762043081) (lf 3252619)) (node (node (lf 116560313385109) (lf 17046683715) (lf 116560313385109) (lf 116560313385109)) (lf 4362559517) (lf 69825364451415) (lf 3350935)) (node (lf 10805829783) (lf 5704818693) (lf 1117024664621465800) (lf 3539301)) (node (lf 303109) (lf 1695943) (lf 1085498367919587504) (lf 1695751))) (node (node (node (lf 1433759) (lf 138550545711156) (lf 1433759) (lf 1433759)) (lf 4362477609) (lf 1794139) (lf 3326221)) (node (node (lf 18143619768341) (lf 15034081376) (lf 18143619768341) (lf 18143619768341)) (lf 8389042205) (lf 53332555735073) (lf 3424585)) (node (lf 53328528777241) (lf 44535120453641) (lf 893035) (lf 3457393)) (node (lf 100617059360931) (lf 132506252353741) (lf 8523800663) (lf 85772107743256)))) (node (node (node (node (lf 2483101701) (lf 12215091228) (lf 2483101701) (lf 2483101701)) (lf 128104447385737) (lf 1531274456545656852) (lf 8255266875)) (node (node (lf 1543675923) (lf 13893058618) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 68725718556701) (lf 3178785)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 140200551866551) (lf 23891640356) (lf 3490133)) (node (lf 106113677861009) (lf 1794255) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 12215189544) (lf 40133852209157) (lf 40133852209157)) (lf 128654538793122) (lf 122060287959238) (lf 14093884496544365527102)) (node (node (lf 46730922074117) (lf 126456722931776) (lf 46730922074117) (lf 46730922074117)) (lf 12752183462) (lf 121510330736797) (lf 3522857)) (node (node (lf 8117288054694580748428) (lf 138555109113976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115624206496) (lf 15503777959) (lf 3375457)) (node (lf 1351717) (lf 14832738501) (lf 62129856716849) (lf 11274616839))) (node (node (node (lf 9887797112474236461060) (lf 102266661453876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11745452199) (lf 136904298930389) (lf 3350935)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 8389091381) (lf 140202833862875) (lf 3473729)) (node (lf 12819095707) (lf 14228750533) (lf 7449976939) (lf 3457383)) (node (lf 12080947362) (lf 53331750395977) (lf 1085497268139327664) (lf 14228185172))) (node (node (node (lf 1187857) (lf 1491011) (lf 1187857) (lf 1187857)) (lf 7583834161) (lf 14832853147) (lf 3260687)) (node (node (lf 10330320810210796666888) (lf 16107823216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823350956079) (lf 1585320401323032608) (lf 3162443)) (node (lf 35736342700049) (lf 1477224663142154248) (lf 8389533805) (lf 3359091)) (node (lf 8486285992611741450374) (lf 132506252353681) (lf 25233924214) (lf 102264782405656)))) (node (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 1044928033423917192) (lf 120960776315028) (lf 16980476124)) (node (node (lf 82814444134824463330082835) (lf 126456320278586) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 139103322218715) (lf 3359011)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 140200551833759) (lf 195720318058532) (lf 3424599)) (node (lf 8264866511433774596240) (lf 1679437) (lf 140203907735787) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 892965) (lf 122060220711062) (lf 17114710206)) (node (node (lf 46732801122309) (lf 139650862661696) (lf 46732801122309) (lf 46732801122309)) (lf 104465886920854) (lf 9298154428528259072156) (lf 3309875)) (node (lf 1302559) (lf 581699) (lf 132506789404841) (lf 3490145)) (node (lf 303139) (lf 14832738445) (lf 13577312605488510795824) (lf 1490951))) (node (node (node (lf 385041) (lf 12080242740) (lf 385041) (lf 385041)) (lf 16040583343) (lf 136903762026649) (lf 3514795)) (node (node (lf 100615985504407) (lf 136352864600136) (lf 100615985504407) (lf 100615985504407)) (lf 532533) (lf 140202699579551) (lf 3178821)) (node (lf 14966841503) (lf 98531217785703672605851654) (lf 15906726059) (lf 3391851)) (node (lf 56628003282983) (lf 62128917192777) (lf 1007699) (lf 15033491552))) (node (node (node (lf 3288473609) (lf 14228570196) (lf 3288473609) (lf 3288473609)) (lf 62125695639569) (lf 53332555817045) (lf 3195157)) (node (node (lf 1261025489527668744) (lf 16913129596) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11732417495893935505438) (lf 1013431976714764496) (lf 3342667)) (node (lf 87045020344130017658339344) (lf 7969930299079227113608) (lf 139104396091597) (lf 3252619)) (node (lf 26940786663433) (lf 6107619411) (lf 16712007896) (lf 10201194520)))) (node (node (node (node (lf 319495) (lf 117658213859356) (lf 319495) (lf 319495)) (lf 3154468899) (lf 52232641372183) (lf 16980476124)) (node (node (lf 46730922074131) (lf 139650460008506) (lf 46730922074131) (lf 46730922074131)) (lf 1387137825643986964) (lf 139103053766813) (lf 3227943)) (node (node (lf 2214830101) (lf 139653010145376) (lf 2214830101) (lf 2214830101)) (lf 1581121) (lf 1612353545167495238) (lf 3359067)) (node (lf 3422871587) (lf 5436448781) (lf 140203773485287) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 117659019165736) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 119311441764505) (lf 3162371)) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (lf 12550750362) (lf 53332690034719) (lf 3506485)) (node (lf 4228112407) (lf 5167980613) (lf 136905372803273) (lf 3391845)) (node (lf 29139809902597) (lf 647239) (lf 132507192074417) (lf 12885426183))) (node (node (node (lf 9961593105864873607174) (lf 123157382692916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7583703087) (lf 136903761928345) (lf 3211529)) (node (node (lf 819742003801809030) (lf 14228774996) (lf 819742003801809030) (lf 819742003801809030)) (lf 1024065) (lf 1843297) (lf 3260743)) (node (lf 53328528793625) (lf 1035941177416278150) (lf 1941613) (lf 3342703)) (node (lf 96218610196643) (lf 101553310987325458780586000) (lf 8523817079) (lf 16644104312))) (node (node (node (lf 5436219409) (lf 16107618416) (lf 5436219409) (lf 5436219409)) (lf 132504104607919) (lf 51133398294557) (lf 3326231)) (node (node (lf 119307817394327) (lf 123159530176596) (lf 119307817394327) (lf 119307817394327)) (lf 140200686117051) (lf 1013431976446263456) (lf 3211601)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 62129856929895) (lf 3449251)) (node (lf 10920688686960707141640) (lf 51132995625029) (lf 16712007896) (lf 123155503644696))))) (node (node (node (node (node (lf 1327238) (lf 139648178307096) (lf 1327238) (lf 1327238)) (lf 92919941079177) (lf 1531274456545771540) (lf 8523833451)) (node (node (lf 11879587985) (lf 12482797626) (lf 11879587985) (lf 11879587985)) (lf 1080969475564880040) (lf 53332555702301) (lf 3490073)) (node (node (lf 972861642219094152) (lf 139652204838996) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200686117023) (lf 15705358498) (lf 3391829)) (node (lf 123705863938201) (lf 1695949) (lf 69826438324327) (lf 3219847))) (node (node (node (lf 1630343) (lf 138548935098396) (lf 1630343) (lf 1630343)) (lf 58827831861283) (lf 122610110881943) (lf 14093884496544902529118)) (node (node (lf 29139004497941) (lf 116561118134336) (lf 29139004497941) (lf 29139004497941)) (lf 12148048020) (lf 123709890863261) (lf 3424553)) (node (node (lf 121506572230805) (lf 136355548954736) (lf 121506572230805) (lf 121506572230805)) (lf 106115624206496) (lf 131407277777095) (lf 3277151)) (node (lf 11476983971) (lf 14027432133) (lf 1974385) (lf 10201653272))) (node (node (node (lf 900812294115631238) (lf 138549740404776) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702695) (lf 119311441666201) (lf 3285391)) (node (node (lf 116560313417877) (lf 13422420040) (lf 116560313417877) (lf 116560313417877)) (lf 8389140539) (lf 69825364418591) (lf 3375425)) (node (lf 12819112095) (lf 97926090784102505085681668) (lf 1117024664621465768) (lf 3359079)) (node (lf 3557072901) (lf 1827023) (lf 8892402629997261095088) (lf 1105999))) (node (node (node (lf 1695903) (lf 139650057355316) (lf 1695903) (lf 1695903)) (lf 3288670225) (lf 6376104027) (lf 3162383)) (node (node (lf 13745439023113) (lf 15435874383) (lf 13745439023113) (lf 13745439023113)) (lf 1024029) (lf 1585320401457348688) (lf 3457353)) (node (lf 35736342732817) (lf 44535120437257) (lf 8389533805) (lf 3482023)) (node (lf 127005875298467) (lf 132506252353737) (lf 7986798679) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 102265050841116) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 121510599237781) (lf 8255135803)) (node (node (lf 5570207763) (lf 116560715481146) (lf 5570207763) (lf 5570207763)) (lf 3557187619) (lf 105181121531399715726917660) (lf 3211553)) (node (node (lf 32437539397651) (lf 136353804124246) (lf 32437539397651) (lf 32437539397651)) (lf 140200551866543) (lf 195720318058532) (lf 3539285)) (node (lf 123705863905425) (lf 1925327) (lf 110621361578709332567638062) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 102265856147496) (lf 22541666230281) (lf 22541666230281)) (lf 401445) (lf 999917878962077846) (lf 14093884494345342271550)) (node (node (lf 46732801155093) (lf 131954281152576) (lf 46732801155093) (lf 46732801155093)) (lf 12752183446) (lf 139103053717661) (lf 3391789)) (node (node (lf 990879889489084564) (lf 139654620758136) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115624206496) (lf 1071984270166769830) (lf 3408225)) (node (lf 2751766563) (lf 15906480325) (lf 1657386792662171728) (lf 11275395112))) (node (node (node (lf 112710479126669) (lf 105565196386356) (lf 112710479126669) (lf 112710479126669)) (lf 16040452267) (lf 123709622493337) (lf 3416479)) (node (node (lf 47830836387863) (lf 123158724870216) (lf 47830836387863) (lf 47830836387863)) (lf 483357) (lf 140202833862871) (lf 3506497)) (node (lf 14966579355) (lf 1630279) (lf 13355992209000642732074) (lf 3506535)) (node (lf 1368103) (lf 62127843418185) (lf 1007735) (lf 14362001415))) (node (node (node (lf 1140957193) (lf 13423263816) (lf 1140957193) (lf 1140957193)) (lf 7583703057) (lf 14967070875) (lf 3293455)) (node (node (lf 1261025489527685140) (lf 16643981391) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 69823350956063) (lf 123710025212121) (lf 3195211)) (node (lf 53328528744465) (lf 1477224663142137864) (lf 1024109) (lf 3391859)) (node (lf 8486322024707295297670) (lf 5839167571) (lf 25233924214) (lf 105563317338136)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10469629980) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044931881915957384) (lf 118761551593620) (lf 2072812)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (lf 11289668610479358230546) (lf 123709890977949) (lf 3457315)) (node (node (lf 119857371906203) (lf 131956428636256) (lf 119857371906203) (lf 119857371906203)) (lf 9371810785588751483038) (lf 1892455) (lf 3473751)) (node (lf 1335331) (lf 5436448837) (lf 140203907735783) (lf 3359103))) (node (node (node (lf 79790579942186610048679940) (lf 11274936360) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11068532859376584917004) (lf 123709622509781) (lf 17114579134)) (node (node (lf 83418980840616371454885892) (lf 1695811) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1531963) (lf 1826911) (lf 3375413)) (node (lf 2214846487) (lf 680003) (lf 136904835915977) (lf 3514795)) (node (lf 3557072931) (lf 15906480269) (lf 1657386792661942320) (lf 1491079))) (node (node (node (lf 647185) (lf 13893009460) (lf 647185) (lf 647185)) (lf 1450033) (lf 136904298930377) (lf 3522821)) (node (node (lf 118208171548823) (lf 138551887888456) (lf 118208171548823) (lf 118208171548823)) (lf 4362510365) (lf 8265145767599913156766) (lf 3227973)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 1958123) (lf 3211631)) (node (lf 10846892702916925472774) (lf 53331750363153) (lf 1007667) (lf 15436144742))) (node (node (node (lf 5435957257) (lf 14362787926) (lf 5435957257) (lf 5435957257)) (lf 62126769446929) (lf 68725987057755) (lf 3211543)) (node (node (lf 84122774184073) (lf 17046683727) (lf 84122774184073) (lf 84122774184073)) (lf 106115691405495) (lf 8302034753247350751392) (lf 3391821)) (node (lf 87046200935750735069642768) (lf 8560226109437932765320) (lf 131957302051020) (lf 3375481)) (node (lf 26940786647049) (lf 5839151123) (lf 2040040) (lf 13892780056)))) (node (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (lf 3959808043) (lf 12618104422856248672326) (lf 2089087)) (node (node (lf 29139004465171) (lf 12885450816) (lf 29139004465171) (lf 29139004465171)) (lf 12148048020) (lf 123709890928845) (lf 3309863)) (node (node (lf 6241394717) (lf 131956831289446) (lf 6241394717) (lf 6241394717)) (lf 4362592305) (lf 1612353545167495206) (lf 3178845)) (node (lf 10699336765825203077155) (lf 6241755205) (lf 140203773452463) (lf 3473791))) (node (node (node (lf 110511187435657) (lf 123156577386536) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 123709622509769) (lf 3187075)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 104466155389082) (lf 69825498701911) (lf 3522869)) (node (lf 6375596055) (lf 5704851525) (lf 136905372803241) (lf 3424613)) (node (lf 3557105701) (lf 778319) (lf 132507057856689) (lf 12886007872))) (node (node (node (lf 1302673) (lf 126455917625396) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 9150593986187843240136) (lf 3293449)) (node (node (lf 963857191877664902) (lf 14362001487) (lf 963857191877664902) (lf 963857191877664902)) (lf 8389140509) (lf 53332690051153) (lf 3342663)) (node (lf 53330676293663) (lf 1035945575865442438) (lf 7584194667) (lf 3375473)) (node (lf 100616656707747) (lf 101553901283135817486237712) (lf 8121147495) (lf 16912449543))) (node (node (node (lf 9731940489) (lf 16644489336) (lf 9731940489) (lf 9731940489)) (lf 106114751733905) (lf 53332555767885) (lf 3375385)) (node (node (lf 119307280507017) (lf 126458065109076) (lf 119307280507017) (lf 119307280507017)) (lf 106115691372719) (lf 1013430876934635680) (lf 3244369)) (node (lf 123705863954585) (lf 647245) (lf 69826572574827) (lf 3473785)) (node (lf 1333088032240467976) (lf 51132995624981) (lf 16712007896) (lf 126454038577176))))) (node (node (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (lf 128104447402121) (lf 1531270608053633044) (lf 8523833435)) (node (node (lf 14027202705) (lf 109963645616186) (lf 14027202705) (lf 14027202705)) (lf 1080961229026295952) (lf 68725987057693) (lf 3522841)) (node (node (lf 972865490711134344) (lf 123159664394326) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015911309487) (lf 7315431461) (lf 3424597)) (node (lf 106113677893777) (lf 1794253) (lf 69826438324271) (lf 3375485))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 119311441649815) (lf 14093884496544902529086)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 105015642742935) (lf 139103322218653) (lf 3457321)) (node (node (lf 121506572181645) (lf 138554572243056) (lf 121506572181645) (lf 121506572181645)) (lf 12953567408) (lf 131407277777063) (lf 3318163)) (node (lf 1368227) (lf 14832771277) (lf 62129856946257) (lf 10469212167))) (node (node (node (lf 1946263557) (lf 139649252048936) (lf 1946263557) (lf 1946263557)) (lf 12819243183) (lf 136903762043033) (lf 3293443)) (node (node (lf 1237015) (lf 13893173320) (lf 1237015) (lf 1237015)) (lf 483381) (lf 105784551419033653416149022) (lf 3408193)) (node (lf 14966595743) (lf 117111747322053) (lf 1080992019110232232) (lf 3408231)) (node (lf 99517145063587) (lf 1958095) (lf 1085498367919390896) (lf 1695879))) (node (node (node (lf 1695919) (lf 12483739706) (lf 1695919) (lf 1695919)) (lf 7583703081) (lf 104576584825608357357961242) (lf 3211535)) (node (node (lf 18143619751945) (lf 15436734566) (lf 18143619751945) (lf 18143619751945)) (lf 1564735) (lf 1585320401457348640) (lf 3490121)) (node (lf 53328528777233) (lf 1477224663142154308) (lf 7584194637) (lf 3506545)) (node (lf 127005875364007) (lf 123709085524113) (lf 2039929) (lf 98966247473176)))) (node (node (node (node (lf 4630618117) (lf 105563585773596) (lf 4630618117) (lf 4630618117)) (lf 1044931881915957412) (lf 120960776315076) (lf 2072701)) (node (node (lf 3422740499) (lf 117660227125306) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 105181121517887267174711324) (lf 3244321)) (node (node (lf 50031738724379) (lf 138552827412566) (lf 50031738724379) (lf 50031738724379)) (lf 140200551866527) (lf 23891312676) (lf 3359063)) (node (lf 123708011454617) (lf 1925339) (lf 110621361574202983892762670) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 105564391079976) (lf 40133852274697) (lf 40133852274697)) (lf 401421) (lf 122060287959190) (lf 115457101795695841518534718)) (node (node (lf 46731190509573) (lf 136352327729216) (lf 46731190509573) (lf 46731190509573)) (lf 12282282134) (lf 139103053652125) (lf 3522861)) (node (node (lf 990879889489084556) (lf 139654889193596) (lf 990879889489084556) (lf 990879889489084556)) (lf 12953452704) (lf 136905372803303) (lf 3440993)) (node (lf 29139809902627) (lf 13758931085) (lf 1657386792662171696) (lf 12080021511))) (node (node (node (lf 13691388045) (lf 12080144436) (lf 13691388045) (lf 13691388045)) (lf 12819226791) (lf 136903762026697) (lf 3449251)) (node (node (lf 10256524826167014998022) (lf 126457259802696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1024059) (lf 140202833862815) (lf 3522881)) (node (lf 12819095703) (lf 56630687899719) (lf 16040960235) (lf 3539303)) (node (lf 25841275035683) (lf 62128917192781) (lf 974931) (lf 14362402902))) (node (node (node (lf 5435957261) (lf 1491023) (lf 5435957261) (lf 5435957261)) (lf 35737416572945) (lf 122060556427418) (lf 3326223)) (node (node (lf 1261021641035644936) (lf 16644694136) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 69823216705583) (lf 123710025212065) (lf 3244363)) (node (lf 53330676293657) (lf 128107668971721) (lf 893005) (lf 3424627)) (node (lf 1384489) (lf 6107603027) (lf 25233924214) (lf 10201096216)))) (node (node (node (node (lf 73735) (lf 13892812828) (lf 73735) (lf 73735)) (lf 1044931881915941000) (lf 120960574849172) (lf 2072796)) (node (node (lf 15944596496403) (lf 136351925076026) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 139103053766869) (lf 3522851)) (node (node (lf 119859250970779) (lf 136354475212896) (lf 119859250970779) (lf 119859250970779)) (lf 9371810785588483047582) (lf 61029808136231) (lf 3490135)) (node (lf 2617548835) (lf 6241787981) (lf 132507192058031) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 13892911144) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 119311441764553) (lf 140203706269886)) (node (node (lf 99516339658901) (lf 14227767363) (lf 99516339658901) (lf 99516339658901)) (lf 12752216234) (lf 53332690034775) (lf 3391797)) (node (lf 4228128799) (lf 1613893) (lf 136904835915945) (lf 3539297)) (node (lf 3557105701) (lf 1695823) (lf 1657386792527724592) (lf 12482723847))) (node (node (node (lf 647199) (lf 116560312827956) (lf 647199) (lf 647199)) (lf 3288719401) (lf 123709622395033) (lf 3547567)) (node (node (lf 118209782161559) (lf 139651399532616) (lf 118209782161559) (lf 118209782161559)) (lf 8389140533) (lf 9371954918371161129118) (lf 3211591)) (node (lf 35736342749213) (lf 127008023060679) (lf 16040943787) (lf 3285391)) (node (lf 10847144907794660253702) (lf 62127843385361) (lf 679987) (lf 16107233392))) (node (node (node (lf 3288604689) (lf 15033876576) (lf 3288604689) (lf 3288604689)) (lf 106114751783081) (lf 53332555816989) (lf 3227927)) (node (node (lf 119307280507029) (lf 17047347326) (lf 119307280507029) (lf 119307280507029)) (lf 106115691405487) (lf 1013431976714764448) (lf 3457357)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 138554371817676) (lf 3408249)) (node (lf 10920688686960707141640) (lf 102157552558725185994768402) (lf 2040024) (lf 116558433779736)))) (node (node (node (node (lf 1122439) (lf 126454307012636) (lf 1122439) (lf 1122439)) (lf 3959775267) (lf 12618104422856248672278) (lf 69827243663455)) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (lf 1482916) (lf 139103322218709) (lf 3326247)) (node (node (lf 6241361941) (lf 136354877866086) (lf 6241361941) (lf 6241361941)) (lf 4362592289) (lf 1612353544697462822) (lf 3195229)) (node (lf 11208532131) (lf 7315497029) (lf 8855513644349823500462) (lf 3506559))) (node (node (node (lf 110512261177481) (lf 126455112319016) (lf 110512261177481) (lf 110512261177481)) (lf 7449600047) (lf 136904298930391) (lf 3195139)) (node (node (lf 98966516727957) (lf 16643981379) (lf 98966516727957) (lf 98966516727957)) (lf 4362559541) (lf 53332690001951) (lf 3211583)) (node (lf 6375858207) (lf 4899512325) (lf 132506789159081) (lf 3457381)) (node (lf 2751766533) (lf 909391) (lf 132506789224625) (lf 1105987))) (node (node (node (lf 1433745) (lf 131953475846196) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 8265118743802991411352) (lf 3326217)) (node (node (lf 963870386419851398) (lf 14362992726) (lf 963870386419851398) (lf 963870386419851398)) (lf 434205) (lf 53332690051105) (lf 3375433)) (node (lf 18143888220177) (lf 1646665) (lf 7584194667) (lf 3408241)) (node (lf 100617059377319) (lf 101553901350691461298487312) (lf 8121147479) (lf 16912539772))) (node (node (node (lf 10805715081) (lf 16912924796) (lf 10805715081) (lf 10805715081)) (lf 132504104607913) (lf 68725987057749) (lf 3408153)) (node (node (lf 720660063086346376) (lf 131955623329876) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115691372703) (lf 1925351) (lf 3342673)) (node (lf 123708011454623) (lf 745551) (lf 69826572574823) (lf 3506553)) (node (lf 1333091880732508168) (lf 46734814781461) (lf 8523849851) (lf 131951596797976))))))
set_option maxRecDepth 524288 in
private def p2222217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ec594c4550bf52c9e2e984048e0b0cf428446b78d6e1c14592c29b0bae1012591c4b508652c8621f85f6963f07340ff49a983ca26a258ec1dd13512c6e1a7851e8e7f1cfc2844b1982c613aa4a2c51b0af2171a3c7c6110e7f1e3c39f46818ef61a02343c29b128a17c232bc6570d0d199e333805a962f0d3c28d4b15817a0a82519c5350be51a9e51986a6962711542fb464d8c9a1b1a588c45b0bed194632886a6961f1dd42f74b0d83c20aaa585c7770e7715a4326c64d0e752c262f48947928e142a583c5df160b0fb4581c5ef13aa1012352c77b0d492c060538adc95ff267c275495b84020c8c4ad86a495fb0f4c0b7836d0646256c3714afb87a613aa53eca7d0c9a1ddc2f785cf0a1e286c20346ef8dde0e0a57cc9e715c52bde35387650d052bd64ff86a295e7035c2184af1867a144a577c1cd03f12bb60b780ec95d702c4574c48115c52b9e2b4850a95cb0cf44f74ae3867a102a570c2e705552b7e22385f695bb058c56dc03301e52b6622c85f695af17744914ad581ae0ab2569c0ad080d2b462ee85ee81f303e41064acf8a7e172a378c1dd055519161c186450de12b360e6851e9597052408b4ac7806617c456380ee959317c40768ac78efe2b1639a86849587256c3404ac187a60daa55fc0d7055d1cee39d850a957b125c20b470f8f2e1c3a55dc2f505712ae62358114956f09f41964ab58cd61d5c3604ab3828e2ac60428068955f09e40344aad8f522aae280800495530c0451b4aa7850609ec0344aa5860618ca551c5710ae60e42550c35708552a7e2ed85ea8dd7021412480688c7b18f43758382953b15fc25e862a95371e1431f4a9984ea2a5e1ec85b6952b0d7429c83589527153c2d08253049a0ada548c07300e20c8a547c14d08da135a546c3ed083d18b61b4807506cd18ae31685cd0c552a2e2e885d50c512a260de8860950f1e34383c77b0e0d2a16088830905712a0e2bf85ac950303041504a7f8c9a29f639d850e94f71bb41c14a79817a292253bc55b0c25264e3de899294eb0b0444c4a738c9a1c1420349df93de277c384430f861a0c3c0344a71899a18d2537c41310ad29b605c8a4894d70c24156464b8c961bca50ec2f7143929a625e862894cf02dc1504a65844e0ada531c1df14c30c1c1544a5f85b6211252ec53b0be5296e253861694b31f2c4c94a5785ce0ab252ac4a7030a0f9422b84fc94a70ca4528c303060a01a2527c215033e085a4d8c9b10e89293617a82ac94970c2c1564a49895a104a523c2d7125529162ee85df107e0d5c41d4a43834e0012520c55b147f11c43094a3d8bbe17b251dc3ad0756184a51cc4590bf928de2ca86328db71d5c36d4a358a02150a519c6510ef928c649f82a2945f0d5c21849d793ae17a2516c9df0ef928ae18082ac945308544d98216944f1e944c9478f8eca1e3a512c44f0bf1288e35e829a94430c043194a1f83ba001250ec2f900d1286e39f87650e1128664308a178fb6264a50ac023000928260ef8a08942707741544a07852e281a508c247141f05140344a0d800a282e0ee82ae94130bf415446898cae1a22503c7c113262142502c5dd13b9251e4a3873a940709dc0344a018ebe27fe3c5873a93cb27944ec41cb842e08540cf81ca93fb071c14f49fb8a2627e639d864d0ebe16da4fbc2fb057127d622d89f38a8217e21d2c37906ee0e941a549f189d6193e327872e93df0fb420349ed92ba0c8a4b5c64f0ef217aa367c96b0d9d1ab63c586ac8faf1f5c00249eb8f7a24fa4f4c7db0009279e275899b93361c124f2c9d50bdd27864f0829a93c71ec400249e18d72277e328873f0a1d2776287897192e21cea4edc471081d2766240840a93af101c4eac94f0eed274e38489d18ca21cfc28849cf88b617f24e6c3e506f1272e3e588db00d127263de8004938f1f0449f473d8ef61cf24e2c7b90009270e22d84451219270613f85c8937f1e5439549bd829a04524ddc3ab069126e621c85f6881b103430b49b7800a26d60d1829e9367067c00249b18f2e1d724d7c5810af626b602d83830cce26ae3c286ec93530aac157814f01b9269e19b8414934b12b430b49a3896a18d24d0c49f0825267e36687338e6a1cca4cec4530bf1266e3c5872c93331e543ae47498ef61d224cbc0bb05412656240816909cd1e563cb8794932724fc14f49918ef61de24c7c7450a3926364b1877488df044c237498b895a186a4c4c1e1055614b427f82530b41261e20f89858f36260e3bd87129303156c30a46bd8cae1af24bfc3010c6925f632986ba92f70ecc028476b8ed617624bcc05b007219943c1865892ef044415c4975817a0a924b9c6dd0cdf016c325866e92e319343bb85ea92df121c273496d82fe0644034496b8bde195c3c0470b812a0a82329c6530e1525a63c5878892cf114c2fb49658e72258e3cb874492c3068c282495f8a7a17d24aec77912b71dec36446438002016c31f87850ccd190600086430c81256628589578d7225563b2873e92a7195c3674951892e12a41c8494f8f161c124a6c0950549252e00083830c821dcc37746498002192c32449498bd61e244a3c78b0eed25163bb89438f161ada4a0c5990c6524fe0e38004927b14cc0f082149277221c4468939867a100a49bc1a1000924d624d84af072124ce1e7848509d524c623b84b709cd) (ReplayFast.packedGroup 6 0xcdc1a6836694d3178c5344c278bc215fc3134c258c8e1b641a94c238a76300a610c1cd03f9307e0de8c1d867a143a60dc6bd183306f414d4c178dc61e6a60ac6830d6616da609c4b9098226b2608c02d02da03ca334c0330401087e10f8668981f0fc42024c0d914e2ff44554c0b857e2262604c43f0be5301e2b48af0980b14d4601c4430be5300649085010edd2bf6019827115f92ffe5b0862897fb110c5504bfb8ffa2fe6280876c97ef0f3c4d64bef8dc61ccc5f74bf58a5e17d25f9c16f17dd2fc60d5829e97df00cc1e98adb06da10042754bed835625325f5c3b50ae92fa6487844311a92d8e5b184e697cf00cc5604be58fd60b343f14be38372142a54ac617113129ee13385b68fc30eec4b983548f9f06e457347c784d616da3e2c2d9058220323dfc52f0be51eb62b485b68f5306e410047a58292037a3cbc8bb11c21f44321478b86160af23c2c28d051e19023c1c30b056d1dee2b288408ee706f440347718fa600123b7c7df00091db63d280048ecb1ed400247638f9600123a9c7cf00091d463d480048e971f8400247358f5a0012393c7c100091c7e1e18a948e371f1c1c847178f8a0012380c02500091bde3df800486bb0f0c1ae435987860d621adc3c306b51b0e3e3800486ab0eec1aa435387760d4a1a8c3bb06a10d56199835486a70ccc1a9435186660d4234fc6c30d3d19ee361867a8cc71b0c331465f8d86197a02dc72700b5000639380008cbb1c9c32e469b8ee61a6a33bc7730ced1b663b986d88deb1e1453d463f8f0a18fa368c7850e3d19ce3c286728cab1e0c32a419d8da2067200ac6d100291aae36886aa8d5f1b4435746958ef61a52371c77b0dc51a4e3c586928ce31e2c338466d8f1619b2049c78b01251b9e39a87168dcb1cd437343a38eca0e8a332c7650cc91ace3b287628d631d943a546978eca1b922a6c7970a99119e3cb846684831e5c12046698f2e19a22ecc7710bb11a563b785d88d271db42ec454d8ea21532338c7530a99119e38d846687ef1c041fb43a38dee0e8a336c6f507450a56359829484831ac4120419d8d2e0672334c6930339199634a819c812719c4049405b8cda016a32ac66500b5191e334805a802b195400a40018c8e00025cbcb77172d2d4e2f28b528b170efc2c54a93878e2a4a4bcc01712f12d7629f8b5c97c3110c51741d9803607620eac01b03a9033e00c80ce83af006c0eb43f7866a0fda2c6c3bf0b190f761dc83dc8b1f0efc2c744c7877a131a1a2c331068900e600b8038806f005c01b4035802e00d21aac01d06a90d4e00e835286a300741a843db87720f6a1efc3b907bd034600c80d097bf0c2c31c46eb878e1baa559c3c51565011600f80448087007c02140dd8042037206fc02101bd036e01080da83d7008c0f5459f878e167a0f4c02303d107b601181ec89af0f1426b45a1878e168226cc3c509b113561e284d48b470f1c2d14b5f849a2d7a5eec12515712a3e1e28a8e95370c04196466b8cd6016a4d5c001153619d209fc6270b5e097c31285af027e09cc3abc75705e51c8e2638383870626ac391463f8c7e00025edc33d06d1252623f894893a327443be46b788fe1ada508c085142125264a4861097b3132c31a4bd78d6a1dae3cb876a8ddb1ef40d180048b170e0c2c586ed0f0a1d525eac7950ee92f4e25a842a97a303641564bcf88d218d25c1c7bd17051d163cb87450a352f3606b842c979701040844bc98a9e18c23c4c7890c212f1e0de87e4978b07940024bc38b2a14b25e0c021177f008c1544b4d815a1ade35b878b0eee17b42e885cf169a0a6a5dec1ab0a152eee17d82b69773131426189ac8d230ffc201464b8706192c348468b8d16016a5dbc05b02e61a2e33287830d152ed62e98938976715e42da4bb1878a0f0427d4baf8afe147255ac63d0da51d5e55a805a8cd71d5c3354bad830e0cba5d5c5db11012ea623582b8974f177c43a4ba59122226c25e888e931f1e5c4c744b3823212ca5d1c02706f127561f689d50bd92e864ac829a87ff0ffc2874b9f87da10125cec3c7078614b25cdc7d5000925ee4bd8b7a973300fc5c982aa972f17242e583b10a9e0e4256bc5db15ad0eae063841e874f0eac1d38370972b08a415d4b9385fe0bf40344b91866e0dc25c7c2fb05722e361958111154d2e2e266842a971302c45834b8784fa280a5c2c2a704192e0e50f82aa97030c44189806896ff035c0834b7d8e1e1dd25bdc03b01112de61898b6896ef0f1c1e085c896eb070428547898f121e2c3bb85f096e70fb42104b71855a2dbe010800496db0f4c2db4b6b8556077c0348b6981a60ab25b3c1e105612d960f082ae96c7031c5b0c4b5085d2d7e2ab822a96bb0a0401f821496b70fcc25b841c96b317fc314463b8f0618ec00046d58ee61b525abc04104291de63bc877b0ec12d56063842093ab27542014b53869e1c4e1b3841d0e1e1b7a327c64f0e252d462b98612969f258c3504b4d92fa10122fec53d0bf92d2e256841696930b5c45946f38de60e0a5a3c1bd04012d160e682b296872bd428546858d0a1cd43bf85ec968310dc2094b3f87aa0daa507c2af055a093c5074b3d8aae171259dc7e114612ce60ef82aa93e30f4c2f889f10ef12cde05680f2966b031c5644b3387da0cf42038b3194361422597c57b12952cb623f84049657)) (q (ReplayFast.packedGroup 6 0x3b46ae80c71262218c62482a292630f3c0de829b190a1e1449886ee93cf249c2a088d507a6279c5f44d6392be14ec6b388448b0324644018d63108a160429d8d67960223522c0c803012a24640b184811ac621146b288f111821f7449384eb07a60f6446a8535088624844878be90bca1c0c38689630cae03b46ae80c7055a0abc0e6824f0a3a07ac2c081950c853596396894f17d1358e48c84811006058c04a8c9b8a7a15044938c9b11a92fa65cf8ae317d1358605c84129abf0d242074d5d8052028c0794d5b8ac62f8a6acc3f307ea252a321c0cd0196190a6abc0bb0549355619e850918c20db26a9c2e7191535462bc851a9a9f178c25e862483ef03c407980c7012a0abc15181cd035607da6a6c40b19060ce44d64d4b8ada2f8a6a4c3e508aa13f26a3c0a702c22b6a6a2c9990b69350e34b8708935f16dc2d783d9079e26ba071c47f07da178c25e8b2d083e038c2734cf98c221e3439e8cf89a832e4c1944d3f90a214d442e436f89f20dbc27b4d3d994a34ee2b68d398be234de3bb8d3593fe2f8a699cbd50c5104d609a813d09cd1f2e3e588db191e21ca698c23d047207e2697c2910d2534b62c986308f4f1e9c40889ac9a57332c2874d298dde1b644d684c506a1349e4ff8d25868606fc2874d2381a203c2690c2c50596213268fc3ef0805161e2c386269a3b09542d74d1b87720ef42724d19866a0cc42014d178df20f6a68ac3b9077e16b25decbbd0549343e6348cb9135932960758ca49a1b0c04538457b8af6146a075c0eb0c2e343c68688b10fbe23cc43f8c8f865e323c1944d1399963352688c3510a3d343e30b8a749a1b34144934d0b805206fc10041978402065c0ff4d09847a07fa683c1d903fd34162f8873b8e761dda681c1d903f1340618082aa99ff159c2ae85070de619241f8809b080d33f6479839099f727fc6734cf997e2142a67bc8db07210996132820099eb31ac2b988ac82bf00b40af80f299e7177c5464cf1805a0802677c0c7055933b625a863099d7025405682a1109533a630d8ce78ab633960de850a99c706c42854ce185ce2d1266fc02d02d603ca615c5b718560f643334cdd85ce1fa414f876d19b7067c1554cd985260fc4349446588ca1014246c39d0919335e15f87e699ab0804073832299a700cc0fe4cd188e6139a667c019002e03c2666c201199706ac1524cc987720efc2da4cc7872e0e542054cc594ee16da661c27113db27b42f84cc18e5e26442f8425f84be08ec11f81f90a0e16ba65fc25f0b6a16dc11e850703f11c961dc83bd09d11c861e7847d09c90e76202839d080d1236322872109191c7623286550cd61c7439284c707da27bc202839d0919119e0cf82ae821f0fbc087847b08ca119a65ec465098d32ee08c8a8099730cd41988406996f09bc0b58322996b056409e80ec88cb0fbc232840499670fbc23984b908cd32c61f683f1195f26ac0684cad826e04e43144cab877e0ef431242f18c1213041784c2b8b6e16bc1e78c2a9953182417785830c4d329e642850f06821bd2075c0eb194b185c4224ca3906e0e423cec79d0d62146a34ac6950f35328619e8a770a113266174862894af0ba461a44e3838a143a075c61710fe240c40188991256295c49382c710c632643ef88f30e1617d42fb853b0a5e23544908bf1067a00cc28787430e82195c372865306da0da4205834f121e10fc48c84e301d6031c156832f191f0bfc5534a5790fe22646478c991206200c64e8a57125e327e1808328993b09541974a578e1617dc2fa860917e2295c48c8455087e23544878033067a0fb42f184070e061c3438487950d561a5c4aa81fb06da2bc40e685a7055630fe173862694af30fc30488f111821f7429a84431242243c2bf85e107da12f452b86250e061ce43cc840719063214349834106860a44149894a99370f4c57c4c99858222c264bc455146530fe46a8033187d32564ff8c1c99270a7c648c19f0edd295e25e85e30e1e1e545468c91018e295a648c609186a29a44908c05121d323e44c8c8d858e218a645c1cd0555322615f88b0990f15fc2f086248b5713a42d5862a990b15742854c8387de11cc2024c818b6a13843154c7f8afa15742d742f185e218a263ec7330d5131ee2f1890c98f314044f44c778d7225546184ab5956a0d1263ac50f0e861d0435e86530536175c5694c7383fa03bc638c1cd18df031c1574c6d92aa3072213c427055d31ae451839098d3006400b80ee81b303642184b6396c603b2633c6c50f2a18aa632c2eb05da191a62ec3dd0c7a1be253fca7f0d452c06053848118ba2c02631c33d187b30f41b44c6193fe1b8262fc7430a1d317633f894f15c5316e355865718a9316630482e914d1315e42a839098ab08040ff81ab039a0a8c1578095018e03ba629c54f0b3d31460e68c4f85560abc0a780dc989b05bc0b0881c989721c41c84bf384e205bc5f983228e7706e439d4c49855a0abc1278c47833e07aa5f7c3d30b6a1da43b087670cae2fba622ca010b5d036606c84d70855310e39987669883029c2408404987f0f4c19e836d187b29fc3704c3b849e07aa61cc60914d130de4ff8c30986b18246134bf38d9a1ccc36486e30d022fca619c3370a1d30c653b850a93f7099c2b483d313f530be239847d0de530b61ea83cb182530ae2be86f49853) (ReplayFast.packedGroup 6 0xe86364872f0ec21e6c191862b14d205740b885830afa181c4d68c2b17ee0e842724ddf8d4a1a040798299040137760ee89c4930f0aac15782e7018e261c3154ddb8caa19840254dd9864635b42d94d4585d6160c1308d450c55266e4cd84029b8f18146e34dd78dba1b643378c650b0618aa6eac33d1119374e1f6841c9ba30d9c28d8dcf92c61b7a6e6c2eb04c20c8a6e5c08f019d37262bf8c270c5618146094dc78c0e26b2511c6e9012a288a5f4c50f004e2fa26e1c785053536fe24b84129b77181c3124d9192c636425fbc3d917ed3646645851c952b1d1439c4951883e174c53441f783ee22544a888831116185430b85710ae60e4424d87c483ef2544441826b1b76221c0fb882d1b822a5444883d312a2220c2d28dbf0fd605bc6e185b50ebe1d9c4ff873309d213ac25a84711b2218745d289b9111a37164c087049b23226c31886350c26153c6c84dc392a2220c54a88911b7e1fac0b781f7105a36ec4438dc111260f4c2bc857f113618c425a84e90e621acc4c085b69b7f07dc4168dc1112617dc6dd8887152a22441e98967088e2234447833d0bca0d3c1f68dbf0e2615e425a86311749370629b85f49b7f369c2da4dbd8c6218cc25a82e709d2267e4cf83229b7707dc4168db98a8217d26dbc3d30b6936d62b485ae83ef07dc4334db3892e185a6d8c5b71a6a1d7a6d7c44f146536b61d886169b571d7c6cbc9ff0e0936164a7840496a712f427241f7930217d44a8888304e22a5444881f70fd617dc4b3845b088e2234443888f07a616dc30b875f08e2365a0fbc951110609c454a889103ee221c29a88931b0a16bc2bc857f113618cc1738b4316a61b1a6c2c75f16a727fc59741f782de09c41e980330b6e1da432b86ab01e635ec0fb829910952d0e0b7832292a317d45a987eb1b0a225430a855b12a2224c29b8535105a221c13381b914a700cc5a1820092a317d45298d850a2a25442a38a03889e17da4a8ca03111e179452986150ab6361444a85f5152a22442a0888707a60d3c6d5889b0c2e125c4a8854f0c6218cc18284d49b5715fc5418da79362146a529ca03152a2d4c2fa8a53105a15046d34da99aea2e7a529ca0316a622343f5888f19d6185c2388a53173d36165018a9516a617d429d8d851b4f117c2fb4d898606167a5a9cb53105a3624529c70912aa294c6d2c9810a1536262fb8453111a116c501888f1b1235d6238861683e31c4438a89ff0d2e1ac4287836903e2147a5a9ca03111e17dc229888d07da116c44385f5152a224429e8537112a224c19e83d30bca0d3c1b38b530dbe12d46ba8ba49b47146c3a687490dce1e6c20e8da18ba6353a597c50b14a706ac0de829f1095280e5018adf0fd5280e2fa8a951122222c3dc8b2f105a14f42a08537112a221c44989b907a6223419e8af9101a367c30a855b0a121cf43b08a831136294c5288a0295f30f4c053816309022be26a0cd9f1a822e4c501c17914060c9a6cfc1871b3b09f41974b2f8bee110c21c8887111a33ac19e8b2f10960a7c30b81ab08e2366e30a855b13a536661b580f109c2108a6cbc94f1b1136561f68405083a2cce4a78710952b17d4590888f152a22342fb8455110e260459988930a6e20b40dc850b0e82185c32984711b112a5624f860f1529364e19e8d8a9b23094c2cf4b3387da2ccc19e84711b1f14246c6ca1b08052cce1a785e507da0cf459985090e721d0438786e5084210741b38369096a0f2407284f308b21faa6c5c0ad165d36261f683f91275361e22585f681d3031c0744c4389020f4c0b48c429b0b18542b8861712a3222c4a84d838dce1d326c0c54f0c2935fe0e389c4988713ac62185b69afb1a5c3984d7b84e219a24ddc9bb082535e651d83489aef0e1c1a44d7592c635466a886309ae7258c28f4d71893e185a162c2d7058a212a6b7c107020a06040624d6d8d661b2a6b5c2cf110535a621c842a9acf093c12886329acb1b5c1a849d3867a274c5714aaf84962aba6b1c1c505352abe0d2822a93bf0a0455746a98be614bc29d835a8b03029c2c089df124e1aa442285410a6e23544908d651a8f0cf42f2834f166627bc381870912c61a5c28d85a706cd32760708a8097d30cdc1b946a993be249c2c080a711e223043ee8d63124214d446a833d165e218c6b386a90e822fa438686571a8e22c40198adb02aa327462a887e97d30cf4053840b183a11ec0df8be89acf029c32989ef1acb2c844874d6383de277c2c085151626151a64dc2d5116131d61a88c418db21bba5f4c50916c706c467f49df8b0214f429d884511aa0cf405389df165f06f463a49df90c62c845f889df121d24c628e851b03a624c22c0c9190902058c0538581193621122c0c9190b022c0446a853b124e14d449081630902029c5978c410e0e1cbc27384b50e1a195c07680c709d603cc38489550e06258c3ef8b630bca10bc4874b638792009c5b1833706e610bc1ae4b638a1e14240f885a70a392cbe47888c10fba173c1f783f107da243c4b9874d0e822cbc2878509037e06c42b3855d12952cbe1a18341165e0d4436b863f0362329a597c51f0a36074459749e785361aec4b9cac50e662d8a498c97306a1160643f89191ac6249c2408163014e038447888c10fba279c42285811aca13ac1e988d50a6a110c4878be90e1a1c2435e865712aa))) (q (q (ReplayFast.packedGroup 6 0x354c54e4ebd864e0ca413b8e2a9d7715fc6d1454d814e2ba2111c2230a993ae601180049bfb37f42fc4eb787aa05c42754eb587aa13a2759c2e70de21db2758c4bd14d2174c20e4eaf855e053c1554ead861618ca755c9fd1735176637385d89d5327f43614ea7865e0c9c1818e2a9d4b094c6c0859e943f287c1574ea38dce1d02750c9fd0edd33b638789630a36108c2bc8cec9b4f369c2d64e9f8c6618c40a984d4937726ec20a40238042008c157478b9cae1e2a74ec1df06220aaa5f6cbed0a1d360e6c184209d370ae472b82ac9d331bc44f14e97936216ba74ace63055d32361678c8c9d270aac50fc023143d3a461568e57157539ce0a180dc973339cc5cc4e7b85ea0ab415581df1cf609f4034814915753a3e2f082eb0b12189a6c2c16909023612594c54116513a364fe87709cd339a41554e8b853e3a260e387529d0f0a7c742c1c70ec93a0e3c68e818e7a144273fc1c70fad399673282aa9cfb071c3b84da184d6229a4c3c3ed0bca12f46d0857f039a261a73dce2b064939e60f08b9a9cef293c4e44da18afe178c28e8da10e92031c3cd82ad05ce2a725cccb99042939d664882aa9ce7007c01182149ce30bd41934e6f838e1dba4a0c303128139b62b2850a9b0b36142734e6b8bc22eba734c1dd0ea5399e25e8481137d39960ee876e9cc707744f14e618a9e168a6d0c4bd0afe14743a687490dce1e6c6d0841e9cbf0d2c1b84e5d8082085a72dc3350662102272cc16f15b5395e0a480dc815302a401580f2934310d44d04e5583ca0aba729c045020d394639e850a9c9f122c5cf4c9b85c6326a6fec1e1084e37f240bc817072139364cd84e49b470d3c2f184bd1b452ac621a849f1abd05060a08ab0954723bc5514e4b8a720d5c29642d191360b444134e49878e0f143184e47964e1842722c301064d390e0de828f01320a6a67fc50719fe0fbc2034e418ba22c2223bc4770972139a71fc3d309c938f613e8277172601a4158c0d3056138ee06b843b08612dd62b48b7499f71ddc67d8618823f046c08f84ea9c7312e42724aa583f21a9c2f749a79866103a369c9ff134e143a31dc63b0da60d122cec59d154938de1ab844515e538d60848143020938ce34d86469c6306f42894e2f895e2d42715c1871c5538b644589349c5705e40344e29886e10aa713c1f70bda225a712c5710c2901ce03980750b6d388e0c1832e9c43288470fc30106520c9c70986ea9b1311a45e78d890c6138460fb85f1112d37fe03a807109d134f622b84491a7937ee21c85f89aff10e42094d499afe0a7a559c27d04ee29441948ab30c6930561a78422972f05b41398c1501e102062b28508808711541f28379008601fc0408d4909f611a45cb49bf8c5226fc27340db8872036a6f5c5610362252a6ccc7991aa327fc2844d43813602ac31f4097812e1902675c5650e0907de0fb886698c3142463083669663286c3824b2f8a6e17e23dcc7470e27253c20146c1867a1c4a327c64f09c912de25f84b713591386358870883ef17d42fb87b912be14ec297882d110e224c6cc888303ee1fac4b3844708b21b04446888f07da0d3c2f281f116e610740638dea83ef17d43dc852f112614ec443895f105a17dc01981f711222c84225888f111a0d3c19e8ceb06d2350c70841f79662212c3dc85f50a5e224c29d888712be20b42fb81f7113213844478439111a0cf4675847f15c61c244aa89a997e2143a270c887069e1794270851f1be21d1a270c1cd18de138249dc4b51aa11ee6598884b0bee07dc44c88951bf620b46ff87b9110e1154227844311222234447847f054202545cf870912aa2cba3dcc8951bf617d41af85471bfe24ec598884b0bee0a8414f809503561ee4446833d15e2286c70847b98f7226e44d489c49c3b0c045108527055524ee2fb81f71132259c22d844708b22234443888f11220fb449d4dfb9662212c2fa8541110e07dc44c85651c3a223438287410ca60cf42fb8dfb1c2138764b389b90f722c744e24e1b889e297270cc56519c9385e2dd8a209c2b03741564e1382860ab2598c1f705c2226249dc33d06be15941fc847f166224ea708c1f7113227bc205888f08fe10fc4484acd92c62b341574e0f84e238360de81f89c170bac704c2ed1359381e1a785e50a3d38162a08a249c07160c2be89ac9c030f4c541496f82c625ba6ffc1f70aca22626eecddd055d37f629b852c9bf735fc4a64df9879626b26fbcd4306d936166c2872c9beb110c4f94df38116033a6f7c34f06d5193e327841c9bab17846f14b178bc615fc58b4d9983ee0b6c44c4959837a2562360c9671ba91386019834f0bca138444b85ef0eea1e043bf870f0cae1b946cc44e183a637bc441803310ce0d3c2f284db083213841b586df0dd21c3c32b842301e22e940aa8c9e89c307dc44c81d31bde00cc1a785e50f6e22241e983d51be603c40ad84e10cde19ac211875b0d821c4438a898305e627fc358879b165e146c5ac854b0b1937ce0fb88990cfe37c64ff8d4a9bdf00cc1a785e50f6e2214444816f01e219f433f8683158a1c3c4b189690d2e1dfc5ad842108460dac2f785d3097e13741e583d5112e146c4d681f70a96184444c4ded866e14226f5ca2b174937a60f282b29bcf360c2114de587a613a206dc4310856054406d4de38afe146a6f0c4ad14ed) (ReplayFast.packedGroup 6 0x23cc23f85f10eee15b472346b79ea2236c10180ad036e1adc4798f61947e2d327a8c3c3078a10ac2198437018e231c019820311d60f041e38f510b8e17bc12a87810d562b1c1008095036e3d6e150885492d30f041018f51062a1fd41c5838d078a0e142f787810eee1af44a7896911e63d6440b861908e2127c46d80a7150221540db8b2492d33d442f7877712d2270447b856d1eb50c56614831511e52dde5bb88de9853080c30a431587160e341c282e5059e205c77581831851080e18a820311de156c73a8f518bb63d2a4e8c33d13a217ba4e0c3c5078e27025d8c5dd161116f60c78bb0862b080c7af855b11d601941c683850aee17d42de853b118e39244388f511ec20c526cbc1a703d50c562fb81ef0786019c03283c5053e0a840e4819f05560abc18a80f7065e1fd406e8155006635a407488db1b2e19fa7b0c6171ec20aea7a8c5e710aa0b1c44b82b705ea3d8a5cec47f0f1f1e3c382460387160e341e28385078e180c2ff8eeb17be23da4e0c3010c6d080e41b88eb07820f1c10188a304fe27042e44b7781ae10ca101c8eb173a3d444e08b7704060a7a4e0c53313812e764758b9d1383239c2ad89c09ec32f7415049c193823aa6754885493830f041e382d31146270429e8f6111dd3d8e16988a2973b14cc5ce4f618bba07045844f5f80ce0e347aec1a904553d6e2ff838b071a0f041e283850c220b942388817031213e27acc189094e13e27abc471095a3c6446d4f558bba3d4e4b88b7488df126c2374f5185a621524fcc3d313f13d3e2bf8f4f1e9a216a7a7c57f1dae3d361358c449e970f1c1e2863111ed3d26169885c9e8f3d1c2d28dad0c2a140c2ba4c458ad231127a3c9fd10c606a415b82d311620bd443f4c45988a2dd26cfcd9f143a3af27a2ceaf1d8601a27a1c847107e2104421857f153e3d063bc85ae971b2e342854f3f816e0a7279ec1bd10b93cee276863095ef00cc0ff8af701dd3ce611e823903f51e4e056847f0c221e4c3c686bd0e0e2c9279bc5e310b13cd6238878e9e672e346724bd392c61e546ea8c87069a2f4a2d0c2490b413cc66c988d699031b243b08c81064526ae4d58df29a2f0cf431e8d169e5f0c2c4244f2d908206f442f4f2b85ae22aa794c85f04e220a2793c83d04e22452792c7e710a219a44144f239252249c790c5ff14d13c7e45488ad113e22cc75d88aa9e3b217c613885c9e370d1c255840e9b5b36b430a403180622cfa6b9c5f11ae61dd2720ce41053533fe0568d6319fe0a6a78cc0ad0809303e04d8c0e8b4f181c25c86250b4e139278bc5f10d4e19a2782c9470be13c06780829e971b15fc62249fb867a27ea532c7b510e22e340c38a65143a3c1278acc750a353c1643382cf1dea21fa532cef510fe3c143da8871171a29947154b8d9dfe2e32770c61710fd04be089812e971b1ed44388ee110ce28745c682b89dc30cbc43887b51dc22a9c194814b025e013c1da8ebf1e270b3c43f4b8d943a2e32532ca650ec93c462b886189e1f3a1c4154f0d8c5208fc312475982da00b4078405b80b61d62785c32f06520a0c5284eff85060cba770cee110923bfc1504e47929e25a47234ee185c23b82784c94f16493bfe77f8f0783521d9277fc1251dea21fc1678efe9e0b0b3c4334f0384fe20aa770cee110fd3c060d187649dff0aec4334efd83421d9277dc11305713be62a982b69def126c30b4ef58c2e3b8630a8e2f093615c462541bb80462aaa0d7c1bb035e19020f4c52d0a0228842ce81e89ceb25c45f14e5b8efe1ccc3ba870f097a10746ff8353006e197c36e468b8d1605d26fece75053d2fb6386874317da101a694c4970c252e5e0168b9688cb32e42324cb1866634a24fdc1b913f531d61998c7499570cd465849d58bbe2752144c5371bf90a16142805f05110e8625e83a0827f32ac09f4d4d9cb6353238ec3bd0e392e5e1ec8b96935f33244d74465877a1192694c3bd1a513ac62f28ee0985b0ef46164e038bc63ac26c4c38f1b112fde1df8e0297730ee45fb44b7877a12da321c0190c8518361de8bb8821f18340874c13877a304a63ac3bd18e918ee198863a9ab30cd46ac4cb1803232c23d3c8150f4d03ae0f780ea941f008c5074b1d80062c72779c3131c25010e29d80428d530094354421f8522087a778c2db1ad532ce3038cb28fc300743f04eef817a1d8a776c0b70ed93bae44583909dd323bc1c8471f804a1c7a1aec02506b90d6e012835a912f07dc44b4ee587de0fc43248ee49dcf06940f54ee58dba1bcc1a8857a9dc70fb41a7833d0a3e138627084069dc30d3c1f6833d0a1e1ce43a0870f0dca194c2108369080e031c0138edf812a0412389c7130dc13b7671a80de9db70f4c1b34ac3958603b2271c33f09c53b6647b83909daf214475d88589dab1b241914ed393fa1d2a214c429084a0dca17bc2f705763b460d0822a81d30a84157809501d13b3e55c861a9d9b31e448f4bd1867a101a5cccb9904fa09dc5e84d7783ba27a263ac4bd097231d25ccc1e10a722e62614c2f5065103661af843901b230a420740d9887203646bb840e9d9711c45714ec9804200942184cff836a33fa763c56916ea28045414e9185ea3a421acc02506b12f465c98bd100d13b1617a82aa9d87077c18382aa9bef37dc2014ec1897a379275fc4af0c31354e4b187950a3a)) (q (ReplayFast.packedGroup 6 0x18240fd88b50f860bc40b1847701da24cc0638bf7187e0ab21dbc8f30786228c14f82a1012a06ac0fd80dd11de25a444585db0be21dd43ca8ca90eee27fc4a787810cae22d43e183b707820f147ac8b1511c6236c1788c110cce320c65341af83f6037447789691116176c2f887750f2a32a43bb894f0f02195c1e188a311e622d43e183b707160e341e083c5070a0b2440b8f5911c60bc44b78471095a3d5c46d83f1169a02b40d78c110c8d25be06e88ef037a2bdc78249698786228c033838d05ea3d7415b48c78ab608d21e3c1bd1c810f0e1e1838d07160e141738a8711ee0ba47758f5f056d0f0e479887112de136c06e88ef03f609c445a83b707160e341e083c5070a0f1c4b48bdf11ee176c1e187f50be2330c3ba87810efa05540ac816b02c21e5435586b3102e129c27a8c2911b62ddc46f843d118e00cc0ff8197179a189c2d785b50c561c8e302860707321c8a5e6c1fb0f860edc5e64c2981ba23bc0fd85f10efa1acc3c086ab0f860edc224861b118e156c01985af03fe065c5e6c57f0b0638cc0ec4b7781ba23bc479887112de0e141c5838d12d20f0c3fa81fb1986058440b84a702d605641e383c517be23dc53b80dd11de21c40fd85f10eee349c3be86b313fe253c3ba870f0bb623cc4b784db04e222d43e183b70b5e338c2c186430cce2a346a1871c87870374477896f03f617c4661877713fe0f0c226844108ae236c46f88c716ee0cf457b850896ef0374477838b071a0e1423884a7160e046c40b43c382aa0374477838b071a0f041e28385078613d446f8471094e127c40b8c2911b50f0e1e183c5179925a644588f310e225bc06e88ef03f607bc1c5838d07820f141c285f119861e040aa86ab057e0b0c42a8817094e13d469e88c714ce1fd407589691af525be06e88ef03f609c41c5838d070a238c2f8878112a6339c4b7832302d2205c5bb888b057e299c42a4b7781ba23bc0fd82710be225bc673899111c622d43e183c3076e0f141e38bdf11ee0e845bb496f87160e341c282e7150e23dc1748eeb196625bc42a4cb3871a0e2c1c282e7150e23dc1748eeb0572042c17682eb01ba07ec47785f10efa1acc3ba88e304e222d43e183b705aa205c4d288db196626046154ce781ba23bc0fd85f10f02254c4718271078a0f1c3fa8b4305ce18e406e88ef03f609c447187f502de17c43c0895316860b9c1c5838d070a23dc1748eeb12de215416a8817055a269406388db18c702b4564496f92de185a614c11b160d2bde0fd855b0aca186c4794a87878a0f1c31c49c199c60762475c3ed097a3612473c1a303911d5e29a8c468d87253c57240dd81ba215414f81a30d85145e19e856508060c56543861081bb3d2c18a88a303f60e2c1c6838501ba0b9c3ab87f50a2e2b7c47188df097a259c58888db118e0fb41e9833d1c9a120440b818306511d5e43885f701ba0b9c18a88a307860f143ab88df1ad2110c46d88c7015a0ab415580c7039a2bdc12a83268eaf037417380e10832019470a40dd87860f1406e842b07860f1406e8d6911b62b7c3fa84431b26231a06ecf4b03f6237c3ab88e3097a03743fa896711b60fb458888c707a60cf4726847108fe185c47940dd90e23d2c0fd88df0eae238c06e88c70066038425e83151146179c47387a10f3e1aac3998b471bca09540aa832e81bb1d5c47180e11e960c5445185e710e2239c3d087990d7a253c4ff80dd11160a2c0fd88b50f860edc2fb844f11b633fc67240dd80ca037452648e791be30e474888968eaf21c418a88a30a2e0e2c1c683c1078a0e14748888b059623cc7ac82c9102d0c567a581fb062a15fc13882d711e61d5c4c085ae8eaf0b5c479875f0c0727fc67386148a3335b42da431585ae23cc473838b071a0e1418a88e305aa296c40b431591e618542ad81bd1ca207ec13887610b6e0f4c46382038a6a17d20fdc3151ed6228c0fd88e304061fd428bc4590b79080e4758315078e0f0410185c10a76231c29788e703f6238c59088df069e14f441b81b90066361c63188da83f723ac18a83c70782080c7b588a30b8214f441b85c7037214bc473853b118e09541e183c51ed21fd4019860311be35a446d833d0a1e1ce43a187410f2a1aac37281fb06d2073428c851710e2270476288f70556222c17386090c4d180e7b487f511d63dac45183c104060f1c18a85c10a76231c29788e70a7a20dc43889c111ee30a425e8871069e179401981b91a96180c39c87430e82368c38787950d561b941678f39084629a401880cd0ead3da618a88eb078e0f0410185c10a5e239c72488f70bc214ec463853d106e259c7b485f69ed70b6c6144f69888e236c46f833d07da12f41a781f108393d9e06384229ecb0d3c5ed4f638ada2ec27a8c4a70c310c5618a8c29985223ca4bac4bd15160a6c200850e92df019c032838d056e0ae41158bdd03420a9218ac2db062925a60d58974862b080c47583c1078e228c18a883704fe171a18ac8ef062a21c235bc1b903f10c56451831512d2238c35b896e8eaf1f0c1db875692df1fd446f896f10aa080c1708e478c2a23ca4b7c9c111ee12f42f8877f0e661ddc4a787750e1e080c1c5838d070a25bc40b8b1511b6038c38588f3147e2c1a4b7c163040625bc2738a3f11e51ade45183150fea25a44718f510d6e215438588db1852) (ReplayFast.packedGroup 6 0x3a6a7b5ce5705713da624d83909ebf23f42f288f89e973d2c43c4f5b914e1794455495792ae369446a4f599036179440f4f57907e179441d4f519226179448343b7893e0eda49ac935121d3d2e2f288749e8b112c43b49358bca2482030c0611269367e0308d9e9e7301847a24b9980c22e625c3c061170d3a9e0308ea69e170184785414180c2050271ec0611c793af60308ebc9a8301846a04ab380c22aca715c0611c55277e03089de991f0184647439180c20e425c9c061172528460308a10970301845c0430f80c20c3a528c06114a12e3e0308b8e96d701845b54a0f80c2283a553c061154d25b6030896c943b018450e498980c22622034c06100d13cae79589208a2f173c2e6847f0a2d3cd6280874a9de30b844974eeb905621ec4398ed1815a33fa73dc2d305c222c2644c5e7112e3bc46444c9b9936209416b880e96932d244974d7981b222024b4c5e7116636b430b861512d231ac2a9878319d30b1c44b4969979e126c1858a23101d239619b8410917b0cdc5a540d981b225a21e1c49709523ba21dbcd79081d03661db85e110f203646e0882a876f03642f083b7107e22f41e18920917b01842f085db05ae0b8c16588ab103e225c0118e7a878717841db85f70bc6242422188cf087e244c21c88fd117a239406c883f0bb6173c2fa838d07860f4c3848707067a1a5c4aa872f06ce14241aa855b0ace157436b8ce90c310ede6e083b69d5314043b14e4985ae243a1dbc3b701b2391e1708844876f37041db4e41857e225a1dbc0d90bee178c41d8443106610e441c85cf076e38e619e870912aa26042844e338ba202b44be85cf1e3135fe041808704291dee2e78839106621143bd8b3196620eda6b6c82f1a7b0afc4164ce78a021d92639c2d5100d30fe16b892098530b5c4224c1b8a6e14d441940d98bb603644f0c5e11d99080e2e8840f13c2104a06cc2030bc6178406c89b9179b30a448444ab85c6203c24c84ab147713fc63549e1812a0cdc4f040d9979a080c06c85cd14752f362f182d3040603645e685e10bb6242443a8ab1006636bc4654bcd8b9a229c51dc1bd19fe159404a850b1e6a35fa06cc2030bc617845e680d90bea14bc4dc890a81b3178c10180d91372361c48349e7893e28ec20740d98406178c2f08bcd187e00cc06c83d313ce26e410185e30bb6038443a890f095a3a4440d8a238592225a4f3c5d113ce10e46bf840f012a0cdc1b68c1b0dd1279e2f18617121d036630e85e305a6080c2f08bcd187e0f4c26d85d110d2229c4588439037a036423884ad101e02940b189e681b3174406c8a231afd30fe6d789b911952f364dc89088407178c2f08bcd040630fa560c4430bed080e5e685e3040623e45608b2111f52b066738bcd040621cc45b88d90bc623e463985e10bb63014464803307a606f4558890318421ba439b874315820db4642835506761b5c30b8ce98dea11c471c4c21837a174435e86ab05362d1c052825510320cbc193818702f20bf44e54ab1837a159428582cb0e86225c3558c211d89080e5e68ce904062ac267fc5d1037a15945d04ab1979a178c5588d9316422332674c0ad0ba2306426d8bcd0b9e1aec35c865312aa3c64238820319d231da673cbcd05a6178c2f088ab114e22946c98c05113d32ce6c9889e98e72f342f185e1187e178c5e68c73121623fc6c98c0511a131ce5fa8bcc958b174414d86bb0d722b143288c7298ef06f42e785d1015a364c14d88d5119a1aec3298b2c92fb25f414d4c3f921223f42fb84431b26233a46fc8df11a130a65fa890a979b176c14b8a890bb624042e785d1015a0a6c35d86531e3211c435c895505c230c44954b9d83ca27a25bbc5010fad2dbe47185f695ef31dc14d4af58ab63d42558c8f91b26232a543caf51af528ee51d8ab092df14043b849698bc2176c76648f785aa208a479c8fb1b262332477c2d51035238e4958919087e243a46fcd9311fd236e16a881e916b27fc6d248a385aa2072445c4ff124121c643f8873095a202a42ac3c5120120de4808823095a24aa1cbc4e7072e13a23fac54b0a151f0e33b80d08b7b240c41284ab093233f228cc4ad092e12a440b45138a0210dc5b78a2e878b0b5c16a892b134a208a1e1c91f121215044dc88cf11fa0ede19e8ad2871b247c29e891c870b36ac2d641fb8a320c8a030c1fb00c2391a0fdc1fb0b4a0e341c28574871700344bc42f78532143a030c06105c23aa2091c565162e259438240dd8aca2e72030c061106d01961a7841c80c321c406e806500c2037455d82cf1115045e1a0850880cf0cdc289406585b6228a030c38b00ca045c030885505c20372030c2f70716019408a83b7056e07ec0f785a500ce01841e182a502460a1c19243c380ce0e3476842f785ee0ede45182db01b90bde17a887081bb037443841af85ee0ae206ec96911160e2c1c68385035e1fd406e881714ce0b1c42a40dd835e1fd406e88ef11e6392447b85db03f625a444585a507160e341c28119076e0b2442a82a1017612c41e0c5750c350ede1e188a301ba23bc1e083c50b7a063c226844109f2236c46f847107da17a43bb894f080a02540588f5a835f037447788f31c9223dc2ed896911160e2c1c6838501c217c43ba87810efe1e5432b8733035e21541508095076e205c0af87c311c6185c24f80c08f87)))) (q (q (q (ReplayFast.packedGroup 6 0x22ac21a842b085e0d341ab80c7113e00cc56385f1012a02943bf880f0dca12844728368947710f455049a1921214043a943c581ba22bc1e28a46926b079462743c581ba210c4578297151217441e28901015a0a6c35c89550b9e1aec3298934826704cc4d08a3b11f61f0441e4a3b934204cc51d88a50f8220ba51dc9a1026602640b78a3b107220ac0568d3d166a292a51dc9a1026628ec2ee87c111f928ee15f8099134204cc3e08873111a17c41858781146e0aac35588ff039a383a4d0c13301ba0a5c2e785d1108622bc48080ad05ae24ac544895785361aec35c865312aa24d678c88bd88e230c2099c0dd02661c6e42185dd095720fc2808734826704cc04c871b0bba177c16988b11156229c43481bd0d0e17c404a877713fe143c28582cb066e159444188ad061612ac2ca82ad0c721094208471b8266037452388ae826704cc169882e891f0c2c69e41338266123c2ee88ab0da30b544d2881e826704cc45482d5134a2072099c09902661b4438d88bc91e722b42b88cf4917b06f434380a5101e228e6f08f048e3705bc38d85950c6212d42f8877f0e661dee6ba84e68e370a5c2f887810eee195c4ff871b1cb20254052877b1e5a208445e850e8ef717c43c086ab053235ea38dc5f10eee27fc16a81bd0d0e143c409809511791b4606e83c5115d04ce06e8133105e210c41e85df148a05bc41d84370862031c38d4133852e1b4421b81330bba1dec79e82030d0e12b4052881e8ef704cc04c86d1086e0d5c517842b018e1344479877b037a080c25688a291e706f410184a914751dee0b7871b959217c404a80a50eee292420a89ff0ee630ca099c6d101ba22bc21b81328da3123c2ef81bd0d0e17c40528777103627fc2568c30891f0374231c2d3115d04ce06e82971512183c1fc80dd05aa20dc101409981b2211c04c84631209026606c80990266235c0198b4901b2037449685df12222eac4d08095037a2b12099c0d901ba24b409988f288c7036406e87c1125904ce06c80dd125a2d242ef8911087a127c3bd409981b2037449685df1222177445980e1123605bc38d893511ae11842f880330f021dfc32b86e50e6639640788095014a02644138b49018e0fe43078b4b066e0db41b483cb069a0d5421986d70dba12d4368867b09ce123c06884630266135a49ac0d901ba24b42ef8911086e23ce48287c1815a1a1e2e881bd0d0d1c6e06c88b3123605bc06e892d0e36235c2f880330f02195c72c8b37012a0294482882714922d2238dc0d901ba24b42ef891115ae0d5c38d84308ef706f4101471b818e0364459891b02de037449685df12222b5c2898c6312090a1e49789051252246c28b88d6849325f446a40dd81b217dc16980dd04923db41438b2111522efc43b42878bee036406e82491eda3d441698f5b126a3d2a124c0dd0bea14dc29a8249164226e4479883c8493036406e85f50a6e14d4124852f05a617dc07082870e36117c3bd88df0f8224d44ab497d9b26240a4abceeb10fd24d61808c9f09e218d23e0c8b11da2229238dc0dd0bea14dc29a852f05a617dc2f38f451b0e22a441e8915119a2ac448c428781c217d416980d901ba14dc29a82490bee18546d686170ab60a1c22f8a5b09263cec722859b19fe1c6c6358e1f10d90a1e2fa85350a6e0b4c6c38c1b1ef5092648d88d71b0e3dc206ec95705a603643e0897d1de224d41248935137217dc2e6895f01ba2efc170887e81bb22b445880dd1149092606c82d31de217dc2fa85e718422efc43f82cb112e0bec31983270b760b4c06c8ef11842179c43f82cb112e0bec1948327010a18cc1248286977f0c0451086351c3e10945df4c2190d232241858783055618cc1268ee6926b0b8449a497d89b630843e089570bee17d47bc84431ebe24d423f854112f92cc646b8541108d1f0606c82d312ae35e463b86150ab6185c6d684db0b9e1f04719895f1e6236242588f57166221ca7abca211a82153c38d4f3196622412719c35f0c2e11c430a85f50a8e3cc42dc81c1144238cc4394d7992d221a263bc2d30bee179c0708439134a3d6c7ac82c9112e3a447a547c181b2185c6d6895709b60b4c2fa8c2118ee257c2a0889f11ae3624258886d0f82350263bc61708e2185416985f70bea3cc44be8443113e21b42a385b9144125f62e785d11ebe3d5c0568405037a25f2610c5f7089e3dea4abc5f50a6a14bc29b84db05a6255c6bc8f810ef6136c01988df18ee240c2b28c209f0335e426d89570bea18542ad8f810a6e173c59888389f0318542ad84db12ae35e416980331b26308645281bd0a161d0c61088729ee33dc44234d798bea0b4c29b84db12ae306c6bc82e11ef93dfe51080231c3d3df63ef88b11c4221fa6bcc5f50a5e14dc16985e701b222cc4978847125235e4558c0331561306e06c8615134a156c60d8cff1c8b0b7c4034cff8ba200cc0de850b0e861af4355829b0402029412a880f1c8a202a60dc2df104d255e2fa85350a5e174460d88d1037a3dec46480ad19fe255c14d4f7b81b2235c169889f01c221b41808c9f064e3bcc0428193134a3de617088d49edb246c491843f1ed93cc62fb80d9108e248c2f289111372110c79889049eef0afc44b830b0a4f0aac29386329eeb04ec0784f739eda248a7b8cd9312093dbe17382a89edb17944884e9b8616) (ReplayFast.packedGroup 6 0x20625f7c83b1072201c5e6c4bd07da2e9a34ac8970c120a2c34a8c5896cf2984542806894c3079c5304ad7838e27a2310c16f013220a442f8f2917e618845f74687920a178c47c44638e96178c3a943c598f624b2143c0991e6e219204cc2870bce0f1445185dd10f202643fe80d715ae28ac14385dd158a0f161e28ce6806b0da43168034878b2f341e282870bbe2fe434383010b3a2f0428b832d08c62b5441d468797f21a1c06b8b6516cd35b63808e3a96cf2f345b3830b078a35b25b3cbf90d0e035c1e28b671bd21cd25d3c0b11b091a1e5e682870bbe229c343830b17170afc4474687850e177c1e28b0d10750f166738bcd17160c045fc83c5050e177c56a82e1121d0f165d38bcd17160a1c1e28f7f037a37ec34388729bf710ec53682df10150f165d38bcd171602643f4830107892e9e5e68b8b050e3dfc5d34c1f857e1faa532c9ff183d1a1e2f886870eee02c44ff880b0a16156c27f8a650c3536de21784b51a1b104c23884e6946f0c2c51b4bd9830204025e6c2870bb63cd25ceca4f13d1118e0f08e3c850f0264143880108c62e74451891f0bc224b443e830115a92e761438c7896972e74157452b81ae10c429582ae8a2f062c0bd8068850f118c5a58ad908c617dc1438b4b088e026428b8f4b0bea0c0401182ad14420aac31a80d701a6094426a8069071e062c2cf8e1706592d2e04c82871a1a1fa428b8527977e17da28bcbd912d90a1e143851712ce173c2fa85370a5e14d42fb84590a4e387443d886d10e620ac19e8e190e82194c201847f10ed149e293828706363df2293c517050e259c2e7860f0bea370429a8e1d10da20ac439833d037a30743a08653080611c4770451781320a1c3f483010a4e17d2143c099050e26e42fb843f088e110c3fd87f70fe2145c401847f12721c244aa8dc1178e307228bc099050e17dc22389b90fee110c3f8833d0b9e37045e38b4b18390a1e04c8c0b12ce36dc2fb845908b6145c28a85f5179a14bc2f182868a2f169428b4de19252178c485451798c6348414385e30a2e23e26dbc0991816259c2fa8dc10a6a36dc2f18de09b6f235c4828db7108d378647c88cb107636de19e81bd0a1e1d043298d75127135e649785e11241145e28b88ca9ac3035c5264d219236178c4834c63925e178c4874c2195be1fa25fcc09917f12f0e0c0806897170b4c610446388c60b4c4344b4b8e82194c6ba8402966b35dc157496993be24f2231c96908c5192e325817492d325a459a8c6316952cd66e08d208a4b10fc2668c090c6214945c5496992d202641698ad90fd925a65e18099052e25a469082d30fda358459a835a9ac3111c5794b3592ce035c2238023055a2cd45c04d2185a63d6a686c7f90bca1ff2680cadf0fd925a65e180990b9a17d429785351a021fb441788a9115a227c4b488b10a2e38642b288a50e7a114c3c68611193611c46b049698c3a25a2680c5f51eee2f0a67fc03d00d118e626a863899eb09c46db49398b9e24e2659c8810bc221e2644c49b1db131de44085e310e9318e2238c4b81ae10c4619c5f90a6e15041ad4bc39786118a618c8ab184314044e44c1b86b62bca563cac71bf5302e40285e30ff12f6656f8a46978717dc5a58447165a178c5d5c2d311652d2e04c82d30fd92d264b68a47088e035c2188a5d06b52cd601e8d6e8a53111c06b85f90a5210c2596c2d3114d2b1e71d85298a522afa523cf730bc2178c484496d900a17843fe45338a662f0a3e0c2970f82348416b88828f83302c45840dd92da036616a82bf1019026604c80d901ba177452387c110f20c043788b9a8f831f04523c0dd0bba291c562c2d311552ac645282d71205291e6738a4701b20c2c555800313922aa615f89c49513229415f888c948f291c6734a65893612bc6254a4797822aaa4b6c8830592203a06ec0d901ba21f416988af0fb638824abc49b095e3ba2472c2cb1125228e45185dd0bbe2422451c90d0bca247a3e0c0d919ce02640f08d008e3712a41c845bd87f214642de45d186e20d1e1a383908407077c03440d981b203744968f3515ad029621b8f1a8133026406e871a81330b840528099040623942ef87c10ba213346b88a7106020c1418188730f6a364c4b6806910da0f9c21e84fa8ba3174445148e581ba24ac472890d14e20c0443e48e581ba179448f887d060228845ec859b1dd2174625186168407029406e80d90b9e1744496892f0bbe06f44888203120a02b44ab4203893e10d410148a38bbe17745d38909060228845ec859b07211f0643f8d0d121d0f1651086350b3613446d68390814b0f143e088a3078a029452388e51031291e04c85dd11fa21cc55488ff0be21ddc4ff81bd1c32142c481855b0c323afc510849b0b3633da052c2e101492916532887a814b0f145228a470d0e02944124a47823206f42ee89210be21a1c3bb809513fe143c19b84ff0b7a105a522c3c50c0717c4301877691cb029434348a381b2241406c83c51de203640de8687014a228c41343c581ba245c1e280ad01ba0a5c2e785d115120a6c35d8653165a3c646ba892a878b037448083c501ba2694247c2df10450f16170892a82670f0c30b4099878a239409980990bbe20ec415882f091e29c2472c3c50266026416988e5114a32cc2ef88a7099a177451d88aa91cb177c45384cd0bba)) (q (ReplayFast.packedGroup 6 0x4d40dd8433088a114447c88fd0bda1dd43ca8c59111a298c53589cb0ec607745098b5d05ce2a7447f44338e421b4421984bd17f23e0a219c6d1096a06ec1ad843316451b4639081bb1f2e217436888fc9f2f1c847cf8bf905a6059a704c2d51f2d059e3d7884f10a621444048859069e05a47c685e91b461dd43bf85850b121c3c3998e0316b6059c1cb8e0897f310ec5fc4f9f8e4204d47cc8b229f3b00ec0c080fe9f3310ec50587629f270b9c56a4bc39c9221624e1c17717851c8609a81bb1f263e64063802101a63e7c48f89c3097a2a3438789830e561e6c62c88970e4201a418382b7044e27a2390c4bd0fb222fc476806b173a249454e8c870e423e725cec0410a7e277c5ce4f9f826a3e4c7cc802101a606ec22280c70a423e7a7d0c1ab04253e7e4848f9b897a36866798c9996fa17b2290c5ed0eea264438789630f2a3b4464c84bd10b22e2c25e83bd06be3b0c034806b1f36242c2bf8da105ce319415586d9039a0d442904da18afe12f46d08c8099331dd43ca870f1f3e01a46798ec31932223a7cfc06b0eea1dfc38787950e662e247688cf311ba3e6c485857f190e1c843158f9d8c0a181c7054f9b808214fc4ef8a4f0ea53e6650f813484072f0410182a89f2f0b4c4044e8f8c4e3a3c2c28c129f2b187c28e4ba7890205a44df85d3174d3e4e7c9813491b7236c42e4f9387f211747c8c0d7143d34ce48f88930c120ba469985ec9933182464c4f8f867a36342874f8d92d61e6a7c3ca671edf0a8405d8df985b2206209ac135037637e27b4c0c707da12f453380e105420a7c04a8d85103e1d447bc819f1edd3c86150829f01ee0bca6fcc2a1053e03dc62448b385b2206a179c2af033e3ae209ac1bb026a37e442688af116620bc45488ab088e116c22988a7113e0bcc4524df99bf23e1a786cdad122a3b9e2b88f689bf304d40dd82d310c2219442e8829088e116c229885910a237ce42b84bd07da0d3c20e885703e30cf40f84c3b855e30ec1564c8985ae235260ac57119112ede411845310312c8e4d2845c8d7f243422988f88cd70adc241c2ab08eb092c77342f3869e3b845328710826b06ec09a866b109a22cc45488b105c617b43ba877f0e1e1e5439988b10bfe22ac3dd889d114203841658b23114e12f47908d4f1e1a2edc2c2848308fe11d437a88a50d7e11441798c15113d2c8e2ff87bb1142038406b843b088a22941ad847f16462ede78684e709ca32b403c8bb69b2f0c7c2734b8986660cd445c84bd083919ae7108135837603846cb884d11421eec45988a9115617b43ba877f0e1e1e543998135101e37cc45384bd17122294228889f069e368c0b38423083a16242e983f514d204ec3358679019d2e262408b889be7203c45485ed0eee253c21d8445114a2bac44f41359b2e22a4459882f109a17b43bf86e50eea1e543878777037622ac3dd889d114203847c688a7097a04d44528451017212b444f834f1b46108c5ad841d006216142c485d3082e29a419b813b1bf20d9a09ac8a9116612f408c882f0bda1dfc399877713fe1e0435e87750e1e33cc0b981349b871824145876a82e722a4239847d0f76227445081b71ab6143c37783430802370a09acb0709ce139409a8df300f219dc34781729f1b20bc426843b088a2294532889e9f170d6c2194d979f0e365c7c4c2d310c9365e6cb80d7018e06ec169885d10b212f42f887750e1e108c679834f10ae1144428407180e21a2a7c3c2d310b5305609d8c149e633d2c7984f85903e0d3c4094f81803200742114f7987760ccc1f684bd0eee253c3ba8795153a29a431586050c0e16247bc8f8097f32fe442b4f8391de21627c0c3bb0efe1ccc3c0895306460e5c7ad825d069e162a7bec82d10763dee62c8bd5153d3de60ae81711ee13dde5c588589ee70b4c4254f719b8e19ac1ce86791be53db616988569ebf0c1c154824b056d3d6e191839709d209bc62e4cff803e33fa7acc2d310b13d5e2b98c569ea31dfc3998d1b05da1dd438784bd160e33cc2738df302e219dc6324d97855e06ec156824f1b2d3d2e15981a5056d3d1616180dd1095036606c88089e77202440c8a6510253cde1698f3585b22022798c2b3056e092c0f54a31804628c21d5c3ab161d3cb624080b1173d0eae45384bd03c20eaa570c50113c50eae387879515c2174c1d582ae9e3712f43878c6f98de33ca75aca1104192b860f08ae114d1059e0b38eb49d7f0d4c36b86dd0db219ec6e58ebf1dd7139c1cb84730de9372e3ca860514d20bb46e5876a8feb0b5440c88271022205440d84bd1dc233cc1a986d70dba1b6433d8ebf09ce0e5c23986f50c0a1dcc3fa8d4e9dc312f46e94c258776309276cc7950e1e0ccc70188b89da3006400e8b730f993afe1f6815d063e37cc5348c83073a391630286ee85bb326c43182dd101138ee3238c6504ba0c8a684c4bd0efe1ccc3c086ab0eea1e543878eb709ca139c1e5832102ba0c7c5348e030c56371c1b18d089c6734f415f8a65110d38861698e1f85b6218a614cc29105138761698e198582212a554caa913c51a4619e89ff129e1a445714e0f82ba139a162c2c50f82218a69ecd3d10512f160118bc49697035c5a5404580ba051402280fe9bf70cf41e98e4c98f71c2c6c24985897a30e44c28a8c978b2f1415745a18a5a13fc2d04bf985aa) (ReplayFast.packedGroup 6 0x78c483417385a60a8442d40cf834e20bc45780cf1486229c0b98095016e02ec40788a509022c120b9c84d0be21e043bb86bd129e27fc0b988a501720b7616f880e819f069c457889d114204d416e88831cd2229c06788a508660a8c0d585eb0da61dda219ce271099033e25e860901c217a43ba87770efe1c3c3ca873305e233cc6a780c70b0a336408180cf02aa3bac33a42dd8542069c457882f026a39a445385f10eee27fc3c086bd0eea1e54387884d097a0b7428a8de30c520b9c33542dd9cd2229c2f487750e1e33cc0638a0e834f069c21980bb01720b7447b886085bb069c21980b901760b7421981a7017602e45218f83097a17c43bf873305a630ea521c0d7055e008c521443388660a847104433834e26942194c3b901205a43bd443385423cda0d3cc3b1cee10cc4808897034e243425e8c590f3e1ccc4ca8823016e35be15f8860834f30ec21980d7034e27a2219ced11e4203842198a671ade399a219cf7d1eee10cc7bd884a9da304d406b843101ae1c040d3c1a7055d30ee73b80950a2a04d40f18c3b121a240425e83ed1606299c6c28822987730ec1698f8710ad30ee09a851503c639dc04a8c3b14ce35bc41d88eb100d35be53385150bd61dd43878ed1116612f45468f691dc130ee09a851503c6038454f87750e1e3b441698859105212f45468ee1018e3de41738f4b13c5078e06b8431004630ec15782ad06b6078c0cf830900d233fc14f8d6e9e4323e47bd888c9cef04d41698e771e420a844304f2185423c82733c82d100e20ec30482e902d2399a790c13510963dec73488589cef0a8443082a110ae39a442c8ad1097a1dd43bf870f0e662a344ca80c710120414081801f02ee04140818f5f00fe01a2734c0d7141f0414081807f141d389e16388829bc7227445085d50ba61814303841d069e06f4672850f0536004c1cf8ab49837146440c4b3b983610c47988025167505ce04a81b702e62c9260ccbff0baa30626e7cbff0baa070414d4cd18ba62ffa5ecc60917fd2cee184830700d233fc5ec4b0385a62182219c5ed0eea1c3c77083bb097a33cc7c0841917121dfc3998777129e1e04355879507da3de417682eb1ea20c7423e8473168e37fc7b88433135929ce5b0899494c712e46684745857e389a22ec3430a1d059e2bf8744826b06ec09a81671236248c539891108ba116c46b834f08a6241453180c701fa2dcc388871513fe1a5c3588b03067a2c6c28781cd1f412c0e29e8929067a3b6a461cdcf06d111760b381bb026a29cc4888923123624b46f1886508ba114448283ed1186025405b882709022c0a461c13502ce378c59d886488bb24b4488891b11ea230c46b845d069e02ec15181ab0bd21dd43bb870f12c627fc5ad8b1b0a36143c285823d067615a42b186f50eaa16326f1c167175529ce06b8a6394161d2a0b3c16714c604d40dd89131bc62df2270c3ed067a138458b474787da2c8c3a3833d14e5378e223890708b623341a7845311f61f4c06380d301fa2dcc38a86b1164639a44ef8de3122939a65278770964714f458b891494c704d45318a31004603dc5064a6382ce04d40dd8a6301ee282c5cd845b164638fe3938ebb187f257c3eb4b23888e1d4a531c16708b6111c09a81bb14c6008406980fd1646229c78f853d13be39da591ca63018e059c229845b088e04d40dd8b2310ba23f4467890907da3cac25e841f0e1e1cac2fa85e7071a185c2388e3e9647298c07e80d30042059c229845b026a30fc73488c91d7623fc29e8b229cd312f4063845b151a1c543588e69055607342fa853d130e147c1a788d09cd3034c01080c7097a2a344c1879b0e2227fc07e845b05ce0a9c54e8e69042a277c76bc2d310bd39a629e8f231b8a234261fc0fd01a6116c22385e70d7e3b5c7348021054e08544ef8c3e9daf232c29e890b07a615fc1c2855b0aca18544874a63826a282c53189c89c933aec47f4bcd9dae217a531c13502ce282c229844714c6278c3a98763179a1d42531c135141606ec5cd8167026a298c0fb8a0b08a6116c22387530ec61c9c670cc59069e1e7c3738ee099133aec3eb4c3f9e9e242a531cf9d14c60ab4184802300d1059e09a8167187e338407b8c889b43277c10b4ce182ce2df409a4c899cfa0a8a61fc1671873216c5fcc2d311512f0e31f869903a9284e3ca8a1296fb282c3b8496b92d61cba5acc8551f360a8c535c1c70ec5215674482a282cf3c840dd816710aa12d425e88a701ae11147c5485582ce22bc0dd88ab10aa031c06b88a714d622942288b7d113d29ae4538da1115d284e3878963083a174c3148ce10a3d21560b38854839701043de8c39153a220c456853f14d6277c0e54855826a1c8650589c882cf1c840b3885510c110ce2c28d4e82cf1c840dd843316b2059c06380d714262f0c42e885110b22df61a785e916fa108a5e1cf2b0bda1dd43878e4908460d3c6444b5988a22ac442b416788661c8409a81bb1f3211740b38a13897a2f0a0b3c2c51426059c61f885c82cf326c0b34a1381723e7453182ad05ce0c2403487df1f1a2d62219c721026a06ec21980c70042035c06980fd1426114447c88fd097a17b43ba870f0f2a107c2e98c8711fe14fc591c9df149e1d8a509c45d134a23bc25e8f8291df236c0b385ed0eea1c3c47784230da30b547c244338e42))) (q (q (ReplayFast.packedGroup 6 0x2cbc62588a7114a22ac477889e827b04d40128177165e008c0e588bb0fa2216c4898c4b120e0eac013803b0082233409e88fb133a14f41038b23122a1d243cd8a571e72224209ec34f01c20fb419e8eb106d206d40e286df0dc21c3c4a78b73083a101c09e808b13550eae09a802502ee2cbc0e58c4b10b6244c1d5899d1c0a14f47a78914875723ec1d589f311990eae5978c4b120e244c2fc8747012a0eac058881c839705dc01282d303961b44013803b008214820e5c99d1c0a072c29e867a8da30b4c0128177004604d462589f310ae216442e88510cf63ac429e8a0d0356034c6d04521826a00943fa817700461b4406380d300d23b0c0fb82e90bfa148448488f91196242c19e83d314ae305c1b646d194161d4c71f8b9a8a4312f462c89850f3e23f437385208d2b14f43684521951a1a521d5c7d31c6a04240c082bf00d23b0c44841cb81ae282c6b641779872009409a81cb075622bc10188b1109a326c45585ff0f7a009409a87f5114e12f40bb877b01a6227c46d88ad0bd22f5464343ab9c42072e01281350a4222bc0e582038fea0eaa0e5c02511563e4445384bd0ef6227c3de85e90eea1c3c3ca8721018e034c20f88db0ba6321c4564177897a1dec44f80410bd6041c3ba818102ee1e5410182e703951dee1a7877a8a4306ec29048db8082236a4abc57f1e99254630b86151df2255a368c9df04291a56211834f1191148601281350da20104290869506ba2544430885d10b2202425e81690bd21dd43bf873309d20f24094837912eb14fc42f49518a42382246dc53f13be28a234ac13501ae2bcc1a682af039a1a544308d7310b922ce4c685e88d2b009429080d7026a0abc0e68af3069a1a5441180d7141635b44808f9316c22e9a34acd7311b5148601286d1004604d43fa8a6d0a42218442c88570bd21dd47318f1a8a43148448f890d12020fb434a8987150a2e74492452186ba2a7c3ba87770e1e1e544ff8521097a3164459888d19e6031c6ee48b380823b0c54280690302041c1d280c70a7e33cc5ba88fe8a43010448488f917163b0c54280690302148408346d1826a0d6c579895111661b447c148b3804a04d41ad8af3004629b4459895190c22174428885911ef0d3c25e877b8ef617a2459c8b3123e234c486890111df070475848b3953e1dd4387879511662e2c25e8c591a66221c1a7843291673b0c5428069007606040848107012a031c00286f105ce22cc25e89509167232c47c833d038229f2368c8f7097a23bc51e80c70eea0ab4387879505ce1b447014521818e14823fac0d715e61c0650587008ef710cc3ba46d391a6240467088968cf72f3442e452b817626ea255c9b51d7110ce3878f6714250bde1ad8f1f058b2bcc45341e396360d3c6f341a789fe315a09dc2d5104104a62bf8d52819f207c4108ebb1025009609a85f7019e00940dd891281b304ec20f4025804a033c6184025804a033c7664025804a033c2554025804a033c09a80d9016e02ec0948a9f0eea1c3c3ca81a70a5622cc5e284bd18b2031c546888c834f207c161889282532a7c3bf87330376207c47e81e3132a12f448440d99c4217ac06c8025019e1dfc39981290172069c404885902d212f43bd41a78172236c16a80b9155904a606c8025019e3d247548f491eb22b8404a80e10eea1ddc4a783ed080a27fc3c086ab0d7a1e540de8a651a4e25d472d831d0401036601280cf026a035c06c80b908621c0428088da81b3035c0128095019e04d454f87750f2a036455481291bd20b9c0d38bd91095069e3c086bd0eea1e5460c41298da6217206ccf6d0eee253c3ba879501ae009404a80cf026a10c43808f4b05ce3d2471b80d910a233445e840d98f021af43ba87951b9d009615080d918520364012883b147a1dfc39984bd026a04a4524880702d23432094c0d9004a20ec7be8829147a1dfc39987750e1e12f44188835019e20fc09a80e110722fbc77083ed151a031c5428a61025220cc1a98cff0dae1b74080867b02aa2682094ca3d0eee27fc4a7833d05ee27ba012c0d910520afc4168829026a009463940d98bda0a8409480d902323d1206cc12901b20b1409487750f2a10cc3fa80cf026a038453681a68feb212c62c8858834f1fd43ba870f17121dfc3998777129e1e5415f8889174a223c5468ee107da069c1af8ebe9343372c775443382520b1409a8a6d025210cc3faca8910ad10ce3ba812901ae1e5409a8433109618241748bfe886704a409a80d7019e10ca369c2bf112510ce15f8893145e069e719877682530a840948a9f02d204d43bf8733034e12f4273899508e20b5453741a78efe1ccc0b482d510b2035c0d38db710ad069e3bf873314e504a62f680cf026a03843ba87770efe1c3c3ca8733025210cc4048c9b103e10640d3880913fe253c79d835f0fe910ce0948e2108321dd43878b89097a3e040678135134a3d247b682d3151a031c3d88b6710a60604080803d00fa214409884711a1104a63bb80cf026a04a440f88091036326c0d38e371e75069e1fc84ff1836104a0b9cae110b904a606781351342009654280d7167610c4530802500d20604080807d02522a3c21740cf819e22a40b982c1112105ce09a80cf1152245c0b98095107a0b4c42d80b70176207447d81a7160e11c424589190c36156c73a41a78a2a) (ReplayFast.packedGroup 6 0x3cc03a8cc706ca0f7401c865f0dfd137e307874682db0704169801f0fda22a445284df0ca220bc0b6895f115905b600f87ed1152137c0568a8b0d6a1aec35c87950ca61ccc4aa88bd02d91d1e7a389c882db320c3dd889d114210142e986290c4e13042c1857d0e8e2ee444f84eb02da3532545c82f003e1fb445484df015a0a6c2ea886915a62a2a591c3430f092a2e5348627184e229c2bc828911551946169801f0fda22a445284df015a19444568d93113e14ec60188a7097a2a2c14d86bb0ca636a2545ca8b15a72c8c3cc465185a6007c3f688a9114a137c056826715a60a6c35a86bb0d721e54329865112aa19a444f88bd0e8d2a263138a890c511d1e2028b9f0ba6229c3148c27088612d43a34ad385a62294133801f0fda22a426f80ad15a62c8e4ff8b2295a7175435187990cd22a2c5348c27113e12d460644df815a1eec44e88af0bda2d343ba87810eee1e5435e8657129e0a6c2ea85d7051a0a3c5458a6915a6130426f8b3701da00346574029805203ca341c6b10d052d661308c80967723bc3fa4ab58c0e143c28585671569250e6d68942825f126c0974943975212c2338c94f1906250c537829b08e211f42ea87850c360adc377855b043215f43384b23917a29ba58dc47d079e13aa582c4050816174c31386290b0615f41a08c1295c32fdc4b58ae1127d2ba62bf8dc90c562b8613084dd1bb116ae6e6832312d613042d54a8989822fda53ace2f0c2e3b9c30a4a739b8e26b45fb867094df250c78448f78cfa1a043ca86c90e5e23da232c5d30c0a1192536c6050de929ae30384b90c510cd619a8331116e2b4c3f74a578c0e12e46cb8628819f033c40d4a4990f221ec43a8ebb10d910c66198df51ad210c40a884d7070e125c6af4a43906e185a516ce8b10b128a63738868943f229c6fa889e9427217c3e3c56907a61f1a507c8591bea2142506c9fd14ce1d420b8c4c11c1d01ee0b8832300f613aa059c0b31ac527e64c9884c93e70b6441149ef877e0ef431549ab8662143a4d0c57f1889267e2b4826b13f2301a4cece871091266e2b88390822b0adc08a82ba932b0b6c495498f85b629d218bc4ff123d0bde02f8316825304a42f5401f803e0bda16ec6170c2a23cc24d82dc931b15fc4c747bd909a1cd63de89b6800726dc0018734930b12040b489bf0ba631ea389c33d0e260d9a4b5cbf71b8e189a49fc62b0c52181c5fb48f78b560c8a0a5c9bf09ce174c4cd401f85b2007a08ac14b022923be2bf8271097a130419181fb0d8a0f4c1ec89631261236e0dd82b71dfa0a7a3fac2710afe319c19147d38c2e36b430a849b0ae233da3a4c535139d0eae71786170c2a126c2b88c56803f007c405801f07551d1e55088aa8e3717b43bb89ff0f02254c3ba879512c6143c19e83410e363a3c390c17104d20c8a38dc6050c3e3c52373c2db10fd1b4e0368dda8da3260458442c58c5218ac2e986050c0e16242bf8f5b02ba0b1233dc4970e35196e138899f1bc905de4a781770541148619e82068757299c0e242f7803e21a2162c1710cde371c61784e5072a100a103c6150c2e156c2388d8d1c61080e03c868a8397185c6d68615093615c465141c585a62122027c1310c360ed402741bb85d2219a09ecad1026b0cf451641298eee27fc695401f8956007c5d58864806f196c01b402589ba0d9a00fc135004a04f401085f7003d00860e28020803f007c45488af004a04d4101801f115e22a40128135115604a4020889f06b623dc1624129826a009400f88ab115e22a445287f506ba229c25e877b113e0bdc4c388ac803f04f401281350252007c0e28aab03750716020852a837704d4012812900820d6c5798027027a06ec48b891311f62334483834f067a17a41b486970ef906ee020803b003e06ec0e2891f0da627a40ee8f38838b12f40e288fd0ef623220e2cb6b05ce07145cd81dd14163ce40638985112507161f684bd0ef61c9c0e58a0b018e2d620ddc753141603d442a4129827a009409a8021037604a20bbc09515c9008605d81050546008449f4129838a04d4012813d0fea0d7417b8129122a245c4898e7d0afe17a43ba877d12c61acc28e81cd041a09546da412982ee12f4094891f11fa081c51e41298756240447f8ad102521dd21d5c4bd130e24942f487750e1e33cc0638a1e85ef14fc1d2417786ba0d7c48688dd0f9a22e448488f902ee21542f4881b012a1dd43bb877f02d212041d2875312c6253c399840b0a7e065420284eb072a0d0c772890a840f1dfc399899505ed072e04a80b71b0a204a0e2c35b026a009457981c5122e244c47d88cd120e0d3c2f487750e1e2dcc0638b7c838b04d4012835b15e6008c09e81cb038a12f410388fd119e24741f6833d07a6393424082f794ce207a103c2071192261c4684207897a3aec3bd89248397072c48f890911fa233c25e833d0bd21dd43bb870f129e33cc4f780c71dbd072e0e284bd0396081c4698813119225ac4ca420785ee02541d580c701a6078c4ef820687570abc50581cd1dc61d8a17bce35020a277c06381e3040f073410681ab1d6229aa0e5c0b71c6a04240828181018e01a47618b590da5071648688f911960cf42f48777129e27fc28781ab02ee206c4a68ae882ef02dc42a413d804a04d40bb813d109a0714597899d1c0a14f417b41c593e6)) (q (ReplayFast.packedGroup 6 0x1ccc3c089531aea0c8c41887ab09ce13ac25a82c104b220b4616846f0a9238bc65142b582d205bc15a873712a6152a0a5c34102950ad66ba82b488030b0444b42b582d2044c15a89530d8a1e54364868113222a7c20088bf02de298c39281350b4a05c4275864d04de161c217464d82d20ad43648991153e05bc27581710226254c36287950d021a9420088bf14c61c9409a85a50b0e33c42174587872a0e64740442f87ba1bec37c86f50caa18142c3440182de007c1af80331cb2118407880c7085e139c1fe840117d910be25a84bd085e24322d5c2630f510ad615a81688a97098c19141358fb21a146674113826a04fc089882910b6007c115885f0a960b9c174884903ee0ab415c8e570832267c507454b827e216c0b48113105204d411585ab08e2216c42f861b0ab619342a545ab90be16ac39b89530a9516ae0b785a789ce2bec2c5c4bd141d152e0b7852d84d60c8a115c3ab1e6904d609f885b02d205bc4308a9f0efe1ccc531877d0d661e044a987750f2a1ddc0898853109e1ebc09a885f1b9a2c6c11582e705d20bb442582b704320024238861b0ab62a64539400985da05bc54f878112a637343bf87330eee253c32b84e709d6303c4f884bd07b2319433b80d101e203b4004897884570c8c13a85aa826b04fc42d816910c22a7c3bf87330eee253c3c08657022605bc2d281351012029c24089d901e600343284135827e216c0b48861153e1dfc3998113105205bc09a885104560b9c174884910960adc15c8a8f09be11c4788814889bf1ec454289df0a7e13ac1e48149047715c459e422b845611c411d88608457216c430884f0f5e139c25a871b10ba13fc70c814988de38bc62b413590c204d454f4113822605a40f7813f10b605bc00f822b1012029c240852d1e52217c26f81a705ce0ba442481f705722a3c475885908862a8415c885d1e622e340a4855b1d9d069e09f81a710b514b605388eb1602216461188508457044c0b481ef027e216c429884f0f5e0eac794885f045611c423e84730a5a0b9c17482ed05d621240fb861b0ab63be415b8219155e0acc0638b97185629cc3af452d90be07bc794816f10a61ebc5a18bf30d8a1b24428870f0f2a1a9459d885d1a7e152c0fc81cd0a5a15e40fd84dd0c55152e1a683571dc22162115c01f027e216c0b4816f03de044c1d584df10be3ca40d382e705d221240fb82b9056e2a3c2b48b8d10ba2ff472b84ff1bd2298411544df90be3ca44288f2518fa2bea0d3c85f03de3ca40b78853109e1ebc5a18bf30d8a1b1c36688510f2a253c3998a6309d6139c1e483cf07b212f44778a8910b2217469f85d308860d5c5c88402822705a409f885b10c2044c2f6877f0e661ddc4a787810cae254c0b788530f5e029c240815f11d603b460781710f8638ea089c13f10b605a443085ed0f02254c0f7816f02263ca419182e7154a322c4244113901207bc26f82e705d2212442582b91c5e19ac08981a689bf1e044a982b584c62d0a0b6c29f0ff63bb453a819f0ffe313c13389fb0ad21fc45c682b482d3007c09f87e702d21ffc0b687fb14ea1f8c1508095090223ac3fc8c231b361fc20b6c01f027e1f9c0b6825f944e1f9211dc5ed186e1dda0b6c01f02da0b9c17487eb056e06a43b6416d84be007c3fd88010bda1ddc4ff8169027e1f9c3d187ef0fe6137c24087e31dda307411d816c89bf17b43bb894f012a320c4ff87810d561dd43ca87a30fde1fcc20584050ba6189c348823b0682142c698854b0b150b1677687e284bf007c09f87e704be0b9c17487eb054a0adc0d0876c84bf007c3fd88010bda1ddc3d187ef0fe632545fd823b8bda1dfc3998777129e1e044a987750f2a1c6c1624169803e04fc3f387fb19ba05a424087e304be26d4776416d8a021ff20b4c13f02da007c3fd87e70f461fbc3f9825f012a08ec3f283a10fc605a44c284b9098212f43fc8df50fe22bec39587370e5a1e544a9894f064637342058275067225aa1d0c9fd1dd908ee12f809502da007c3fd87a30fde1fcc13883a10ff208ec3f88271003e30143fe83fb8ad22e3211dc9d30ace08ea1d0c3ed07421c1c20242b5980a1ff212fc13f003e0a843f3423b8d221b1c396875f0f3201ec0b88a5717ee33d20b6c01f0ff608ec6ba816c84770b9c17487eb0572185430b8dad08d63be41c8416d900217b43bf87330eee253c3c089530eea1e543d187ef00f62c1440085ed0efe1ccc3c0895300f605c43bb89ff129e1dd43ca89910f461fbc1ff8c8508060d0449f84b918262fdc5ac413f9cf604fc0b682d3037a20bc43482e71705056e11d851c827f0b4c16e82d3114a007c0ad84710fda02b409f882f09be220c1458af6827f0b4c452815b02da007c3f680ad1b160fec09f88830c120a2c5eb829a827f007c3f688a91b160d0c239847d08e20b9c05687bb113a228415a861b0ce2156c3af8799027e1ae44aa8b74827f0a6c2ea8785027e15f4377415b85a605b400f88a502b620bc3f68b4d115e02b426f888305160a6c35d8653173e2b8c50f415b914a1fb445480ad14de19fc60887990ebe1cb435187bb113a22846c98d8b113e0d0c1a0825f02b61c3438486bd12aa0a6c64287850a16169c377415b969a22bc05687bb113a22846418b25173e1aec35c88a712aa110c653897302b6199a328c40b09d6) (ReplayFast.packedGroup 6 0x4844ec800f091903260dc831680730c6c30e801f07f204fc19c87e702de214c42787af07a2218c18b855f019220a4115885f0a961b1436486cd0f2a1a043998a631636169c2388a77034e03cc0058039005e162c6ff403995122b8430284c10c7a379432c8038834f0c6c30e801f07f204fc19c87e70156026c0b783d1062e218c2af80c9105208ac42f854b0d9a1ccc2d386cb0d6609ac429884f0f5e11cc1ec85b30afa069a239c31b0c3a007c1fc813f06721f9c055809b02de0f4418b88630abe0324414822b10be152c36286cd0e66169c58d8a630f2a214c42787af151218140d3cc2f03661922064c3390c3a0c6c1fc813f07a2218c00f87e7062e157c2c3880903de05bc429884f0f5e0eac42f8f2916861b1436486cb034e1e5434086b308e211cc23e80290c36156c0d88c7f153230bc57086490136032411a458782323cda2afc1b910920b9c74c88288a9705bc1168322824b04945ca8060891b05bc0048650885f0fe406043d186720e6e3078e2086732fc418bc61d06360fe400382db062e211409f8ea11c3d0c5e30e831b07f2001c09f8e1f05b6007c40182f302de324c150809504c608d406382af10fd0bce1738dfd10fd00a60558028856b0b6c4014269929a03ca12cc33d1d06184210dc1f70227086c15b4007800e044c11dc29f03461dc211acac3064508be31485d30c0a181c10080e702d31234593406f9d5e277c1064007800e05a4089806f00f70b9c17481f7056e086c783406f85b20a84037822100f605c64fe8c3e80f702540b781cb04c60c8c364868101da031c03d406f854202540b7826b06461b2434080ed018e01bc0b883d9043211c430d855b1bb215fc11789fd17362d943b2422f80f620aa037c16f012a1b2434080ed018e1b343998b1b14c6333c362879513de01bc238861b0ab608bc4fe86f71d0e2ba473c82ae845f11c430d855b018e27bc0b7807b10d620ac59d8ae117e621e4066886d17c221d203dc2f3053d01be366873302de01ec03741cb9082072c403422190f63bd4405421b853e008c49b421982de304413786811da9075e57782ae82e309d41ec8aff064504d6138882a80f713040b889bf0e5a253c593406f89d6298c36286c70d921e544a78681199e27bc079840b164e331c198822e8097285c421400780f60ba4173816902de044c09a804b0902001c036c06f112d001e18e85ed0f021abc32b847105d20b9c0b780070542025460880f300da06640eb400782de17b43bf87330e4a1ddc4ff894f0f021abc32b847308fa120423882eb05da0ba4173870b01e6343c00381991ab6075e6a4882c800f001c6ed4199856e186c10c88c6809705a403d82e905ce012c44b82d900df2544411404b82de04d417685ed0f021ddc3bf86570d5e253c3998d19181e1c9453184e709d612f402583d104d201d403780f301e2034433a86f51a8608842b18234809705bc2f6877f0e66139c31184bd09d61c943bb894f181e34643c086570eea258c3be82eb05da319433386770d36034457680f10156350c025826312f20d946168363080608840eb404b82de17b43bf87330e4a0bb417586670eee253c68c87810cae303c27384bd18ca19dc0688aed1a8602ac05380f10caa198433786ff0d36188c27586af0eea258c3be804b07960e6c1cc8979046a0664552404b9a32304c0258221046a157c1ee803306ca0d8c20181d78a36175c0eb8664811f023c3b5407b80f6086c4f9422f86ca2a24217421b82d205bc2f6878112a60c8c3bb89ff029708c4285407b82d201ec0a588ed117e1f64492826b023205bc1918d7502de1b343998b1b14c61b1c4a786ad0d8a1e54135817109d60f644b58a890ba618146078615080a1bcc2ad80ab0cc61924025821b0469052e0b781351aea05bc2f6878112a60c8c3bf87330eee1dd43ca826304d61a4419c407b9aea05a40b78135056a1694089814b0f421e643cf879b12a6253c3998991064601ec392817109ce13ac54f822f04b2195437c865f07b908be45f84b50a95052e0b4816f056a044c18b823b0e6e1cb43978953129e26441918a9f04aa234c29f8721058208bc1188259112e38bc2c3814b096a11bc551864d0c4e15e42e283c9068219b2326c5d30682100a2c3c8bf02de04d42c389bf096a304c2a4846f1dd1161e2e98587080908ee0b785a514c605c4275823b0d8e1b244a7868113222a7c326865f8b0e331a326c8bf13de05bc09a842f00ea03cc2c3c0950b0d08ee0b784eb0792139c25a817114c627bc09a81ef0b4a0c8c03d8255067222fc469842f0a7e0e4c160889708de2a8c774861b04760aec092858795ae0a9219cc07b02de0c8c27384bd09d605c453189ef0bda1e043bb8657129e303c68c842f072a331c20180ab0ba6189c11c864712f219dc691431782d205bc09a85870e6e1cb4397873112a6253c4c88323153e08bc11887210582225c5da89bf062e0f2c19c83a28b0f05a40b7813509ce13ac75b83cb0a22161c363894f08020c5e45f84b508de38bc7748bb51d1e0c5a2c3c16f09ce22fc27584b50646152e1608259112e30b423785491c5e3ba2288c5ed0d221dda15ac16902de0ad442185ed0eea1e043bb877f0f2a254c4ff87330a9635d453188310f5620d42d2817109d601ec2178395073214422a5c16902de0ad442185ed0efe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc243a881a10576045455c8387071e0f0233fc82314ce2c0a232c0431002161c3f2439d8b061a2a0e2c567022d01d6115800105ce0ba416c807510ce032640587e9038a061425380b70c3604c477c8bea80eb01d406482e705a60c761ce8b0d10ba17ac2bf877d0d660ce203ac2d901920ba41158001063a1fac2f5880d0f021ddc3be84a70d5627fc35982e914ce212c4168271168e01d41748a67109609c470687b711120bac632869b08c90c7616c80c90bd61e043bb877d0d5627fc359801705a60c7203ac0751989119653b8f3313810c7618e8cc905ce0adc08987b1101220a4542846500d601a42d9c22713c5119618e82eb18ca1a6c007856919c606e46814017802e006c3d5827103fd0e7614f81ab0ad22c22125c937053d032602182e9112e2c0c17380c9053d08ae021800109b60b6c3ee88c111e224ac493822b0bda1dd43c087770f2a254c32b894f049602b41ce867105aa0f363308629196a197a1cec04312560b9c43f8cef015a17b43c08657063e03b2125c2db10c6092c43f431787de131a125c5b305b6249c115824b008624ac2f687810cae038418b892103c20abc063867f04d60e7420c8c4e873b010c49585ed0f02254c1918159124219c43be86b30efe1b943bb894f0eea1e5447888c10fba000448784650c5218ac49f8dd70ba615e41ce83551c96039c46a83cd06d51196487892111e2230426d84b51476235423286270b5e1c8c2da44658fba160c3f0871d01ce2f6a18bc5b305b6249c115824b008624ac2f6877713fe253c3c086570eea1e544b1800109b615fc199862b1f2a073415780c70cfe119404a8317053919fe0b080a701d9092e021892b0bda1dd4173887f161a24842bf8d9084570b6c34282db10fe16cc16d8927100619fc021892b000209e44878a3d0eea300413c86890f2a189c495890f04960d3c11546898fbe15fc55589208cff200c021892b05ce21fc56a890f147a1df4359867e8d0b0b4c431467f961a248433bc57f067119c60b58275064519b66cc8c268ccb208c53388608cc72f045b546618c0a181c0b4465f8c4e18a42c1871c839f01c40ba81cf0c821a3a0b4c5d302d119362bf851d0c5616d40e98139040516ce16d8845124e010c49585878e7617aa203c071016e3332038c01700e10dbe2b28f4080870b4c2d9836f0002010c6e08a5b05b2207a1b7c65f0c9a000459080430002101c1b78b2910d913862a8850486df101c021836f1d0e1382203c00100862ca42c3885111a209ac2b484068b0f0dbc33084e1869e0fb419e885f0b0e2c5c27080e51b0519861f6833d0cb2192404a87391a550dbe485857f06dd197e00085b31642157c00080430b662ca4516866100020d3c32f81670e723712330cad90fe1197e56c87fe8cb30fb457286490e0519364af80428c930d3c3878b55159916ce2d98e20800f0564003463d93fa1f5a2d9c04305b63a82021c0010086157c02180010b66296c30b86151b5a171624985750aa604522d9ca5b0f89162e124858b0b4f296c16c880a8b1700cc0708b2105420a7c04a8c4f0356073426f81fd12161b0c351458790be216458b834f1185157e30a86171b5a15c4249839087fb124c40b424985b2296c404404380020ff42af80430b0e0b6c2af8803108a0fe4124458780020ff416d855f10062114431804311aa21fc19e80330bce136c5fa89210bee238c1a7836904c6316c374455f95b20002021c4550d52010a23ec47d0d910ff616983fc891b065c68343fd85b600041fe884508e6218c246887e8a97336431f44df867a29fc6bd448d924e09c464b88d500660cf462d8743135111f634086a518a90bce179886288e70b6c40182d305b6218c533843385b22092203cbf117190ff652f83fd05b624821fec02b008f0b6c493402b84e2003a00ac047038600ac00a8c5e87a3128c309436f867215a46d5433984d636d2125c963049610ca199cc2717aa2b4218bc1ab15ce39fa115c6090a2a09e41ae87df11aa226422b80410bd208ac3ba8777124e258c3ca894f0afe2ebc31581cd096a0c5c084818d1e710c5e22b80410fbe0fe404a8b27074a1dbc23881c706de3ad4732427981ae1c0413c42958c2e18542498aa284f31104579417782ee3a2a125c61f0a3505de2f481770eed08ae29f89cc84230ccc28d41a787da01920a4c33d0bd204866a8877682170784597843f189d03264f4803983420ada007c1b907f5002e56b8842800f05ac33340018002187418d83f9027e216c5f8831b0c3a00041fc800705b62462004c19f0ee1000630e831b07f204fc00f831706721f9c01c8861000217b43c089530a95000619c861d06360fe409f80c91052007c3f3803910c217b43be86b30efe1ccc3bb894f0f021a2432b816f10a61ec43d7831703560b9c17482eb05da212c42482b9056e042c0078809150a000407680f3004e002c0d98cab17a2101c42889790a0e01ac54c806910be09e4125853f0421000619c861d06360fe409f831707a2218c06482e705d2212c00f87e70f5e214c01c88610bda1e0432b86890eee253c3bf87330572042c0078809151e05bc5318775109e026c055800908fa0ff40d9864100020a54722876a801320a417382e91096212415b82eb02de214c42787af0012139c275885f09be214461685490291003e0b780a70902) (ReplayFast.packedGroup 6 0x1ac321887482cb0adc41a87ab100e20ac2538efb0c36156c77c826b19462abc1c983b50566031c0ab809501560a9409881ab02aa066436980f082af2b2407785090e0a05ac1c5411380a601d42ed85ed0eee253c3ba87950002136c00b82d902ae27bc08982a113fa02545cd86f70cc20cca089c5e70b4a1874089415785ce04d615b85590352141208ec9fd16e1044e40384a70c36156c1358f4281bb2abc154407580ea005c787407580ea005c0254075802e169430e80430bc2178c06e8075053e06ac0898c05023a14dc0f08b2f084e262208ec83d133e20ca089ceab107d037659080758bea20ec29b8a4680570b9c174821a802f014c307803703de09c401580750bb617b400087750f021ddc3be84db0f2a254c355894f0d66005c66480dd064619c40b081590542025465c86610cbd01d6015803704e2187403a80010bc232cc63b886b0f6621bc43e887702de044c5f98b4310da1b1c36486cb0d9a14d408dc44306ae253c4ff86810d4a1acc39980291636298c63f86f50d32046c2848b630a1d046e19b837706e2009c1e48cbf0919044e01580dd85ce236a03ac02b006e0a5c02985a50c3a01d46598c7710fa302429a858b10d901d606e802b8056176c03a89e08057161c015807518f100ae03a802b123d032672b8de9142a0aca03ac5e70c3a00dc02185e1080209c40f7829f054206ac04a80c900ea2c84602811305ce09c426f88cd02de2d0c11a86c9018e1a940eb40c9948e19ac59082e7122605bc11a80c71891014e02985a50456026470f40538dce169411585db0bc23b3406480531b82297a064c053006e1694115861d00ea301414f81ab09be0b6c46a407581c224d423140538b4a08ac30e82db1af100de30e8037013217842ed805300ea2184424885d0a520a1a03ac053006e176c30e84ab18ee2b7c43e4053806e176c30e896d100201d401b87e901321f9c2ed880100a60ad203cc91f169621f203acdc10fc9014e14f82a10356013c52d816c809f10bc150403780a600dc41582d3133900de01b827100f2014c00084db0b4a01d4021880b10fa21bc3f485eb10ce1dd43c086090f2a254c355862919520afc1918139080e212201bc5a5045601e402980750086000430e831b101621f43d987e90bd6061425380c90eea1e043bb879512a61af435589ff009e00dc424404f816e04b408882f7009d01e603c86c9132217b409a407985aa04d47c680530b4a01d403c832302ca04d402985a500ea0c8c08d811d02ae2674415415782ae169403a800109b62a7c58387770efa253c35981690b06059a0b4c9ef0c56189c2d785b50ba6181430383990812131c198838282cf07bc54f87810d56005c3bb894f160e055c2d2807513de000426d866f0e5232f45938628826b014c06ec04310f901e64ce813480e32864421405382d20b6418e80530d9226443a280430bda1992029c31d02d201c416c85a50456183c00084db00ea119414b82bf0f6e222444b88850bd61dd43bb870f129e27fc029827504c201e4449861f111e192c26284c30cce1c7414c8ca680f3221444b88890c1e059a029c5a500ea0c8c18e8465057e225c2f5877d0d661dd43ca89630e1e221444487b70456000418d80dd094e0a5c0b4807105b2136c03c88930c3e223c32584c50986080c029858302ea16d42d786270d1a0e64536420384060e72325c1e118dd187e06b8a0b1551080e09c861f040616d2232c31d02d201c416c800109b6169403a822b00861ab4430884b1012182425385eb0eea1ddc3ca89ff195218a43138f1d0afa078423282750b522afc2a5c84f0f5e216408b860c88cb0c8c30487af0bd61dd43be87950d6632a41ceccad0406331218ec16905b2010c33f86cf05a60c7203cc9ef0afe309c2da85af042218ac3028607073201e409c864a863b169403a826b064605a403885a50002010c03a82d90cfe0c741848307141a1ec4034806b0f5e136c2f587750efa1c3c3ca86b313de19dc42e81e1055e031c06b885919e613141ce8338814327f43a8407188ca1b3c23280a105b2169403a8071052e0afc69e87b70bd61dd43c087770f2a1af435589ff006d01c605082d902d2169403a86a906461ab469e85a500020b64050884b0c12213c0b486a908ca136c03a85eb0eea1e043bb877d12c61e5435586b313de005c3268ca9195a01c41008197091a1a640df854a8d5b299c3e246a98b4a09c47948a67100d119605082d902d2010c44b882314ce35ba050c5a501410e8616087ea82d30b641d0846482cf2a7c3bb89ff129e1dd43ca857f184e059c31586050c0e05a414c850b183a159c35440a387da1ab200ac0a3002900860208020801f099c00746b98bba39d235ac5651ca1197e2ed865e8d5b173c77246618bfe198200ac33f0029008601083a480df008c03746a9803a32c2101c3b904051a462f0898c82cf17840b34431887210c20f1c5e503c501160a780448d1f26943e9468b8bca3b8a0d3c5e5034d1a2600e8c248d0b02642f543c1875e0d221d0c7e30166073e16987e681670e841504037837a26ac01b40a1808608ac16c84650cfe17ac3bb89ff05a60f0201bc271064627bc00084db037a38345a38a910d0a0a6c05980a1039e32b4303850f194e0cf401b46858baa0a3c6568d25039d0f061e087cf10510f065338113053e)) (q (ReplayFast.packedGroup 6 0x86c01440dd881a0a8203ac07b044e01d4113861d01b9089e03d895f13fa0a841138eef1bf1089e00b80430bc2370448e40a98aa60aea03dc0a90c3a0c6c03d8b21044e20a404c89b9027d089e03d800283f7005c02188410bc22fd441f407b815226e403d829903f600a401b82b30c2e18542b882890086026442d83ab1602202203dc0a913720a640fd807b005200dc11388c9008617845fa88ce844f18542b886170512089c02142898d1e0b6460d4227806616942f082f702de0a24131822685ef2fd448942b390a2232404c8042853300a42af81fb806e02a403d82f7062e26e414c81fb05650c5e18b8439063b3b244db4317853207ec48a88ff02de010c19e85cf05422fb404a865715b507ee019801704e21f2445b88fb168605bc1e98afd0d96256c32d81fb0676141c35984c109722a645fb42f7964202a2159c8df10bd0a66464801711a109d65248876815301ec01480a9006d08ae15f885e844f11f419141b59a42010c47d413b8236010c47f40a984ea08ac054813b0c2a185c2b882d50a3104ee6d686150c2e15c424b8c56815309d4115821b134a02a41138850815302a409d885e815318741438299106a20c4414883b107a12f40b783d311ee37946a280a90e561cdc396870f0f2a254c4ff8a690c560c8c33885d30b52142c20f81b50c850a6630e828704e200cc14c84ad0c36156c15982f702b205ac0b789070fa222ec0de8b470d421a8c352879513fe1d847188c850b5e0cec2c1860d127d0bde01982710646377c36442b390b2216c25e816f0cb50a660198271189a0c8c4ad86c90d9a1a0439980f305322164760885a845709d46b880e1045620ac436887510ee05bc25e865b05130b6411042758c3a0374070861d0456098663b804310e508ae14f80231366313a03dc029006e0ba403d889680eb187418d807501322c8409f407580ea215a06ec28700863db203dc0dd00f60b9c4dc82d310ae005c42f83ab0c2e09244a140dd85ce01ec070861d050e010c16982d91092215c06e8808844f0b5440940dd895a0ae430d82b71cae3be406e421b88960eda014c0291329026e011809a8407215c143804283af031c0e681e2839f0734735402985a600a20b4c3b90776011a014c029137205a20b6cea1108905a616d887f05b6218c01b80e1053e3244627409b963a0012023c4e91afa0daa014c31b005202640218ab0805300a40b685e105b637044904029808e00dc0b685cf02d2215c3d7884f10a6218c428882910b600cc19e847f02de24e46fb870d0e121c1c1e5865712aa1cbc72c8029183a1424531809b1bd505a60b485cf006e0b6c422887f11aa00cc19e826318b62fb20ccc29f0e1206ac6364047808e257c023816d0bc2046c21f85f9165e23f400b838c808f00dc023861d02da2fd45908a4682db010c0b4c2db1205011e0238169002e06e44204169837220e2023c047002e232448188390aca2a1c285411b8c3a1a1c00b8de0806f00dc08d8b02806f046c0b4803705a605b20bacb77123905b630e831b02da007c1cd8d7110c505b630e85e1050e21745638848806f0b4c08d803710ad05a608d81ce82cf09c453b8b8c82cb185c25484971c4a0e4208dc11b132e00dc0abc4ab10e5046e25587e882172c543f14079816e2ab2010c4570a7e008200ec01d0036147a01bc61d0216178401b880100f20f1201bc10b0bc6178400b861d006e046c5fa8b4882371ffc48585291239042e02182db021624aa089c69f0eb5042e02180ab8002014e00b8295124900de3f4887d196631dc43d84470f7d005e01b8165002e02b408982d502ad005e0b280ab002e00dc42788530f5e212c30480530bb617b400087750f021ddc26d879512a632a431486710586055c0858159000e19bc6a187291a5e0fb418b410b806e005c055816500a6176c2f6878112a6000442586090eea1e54313857d0ce218a4654877713fe0ccc42e83230b521c1442884b51476152a029c165002e00dc070861d10c2010c2f085e3050e217442480530216283c144885b07a615e40b7826b03f5014e00b88610086178442e861d050e1ebc429884f02ca00dc2d28f291052014c42d816f0c422d0c69f88510d8e1b24365811b0d99014e00b882910c2010c2f0861d050e014c01b85a51812162c69f41658156005c1748f728157005c029803705b2044c2ed85ed00021dd43c087770efa1e544a989ff0d6605940ab89ef015a026c0558809094e1ebc427867104d629dc19181590672160c32386410366142a0b2c2d3002e0b9c42482b7055606944f14113802e044c04c85e110c221746e080370226026400b805305b220244308a5b10b6178442e861d050e16943108c0510a1044e00b8043160501d602185e11b82217200bc0750226005c16c816505d2352200bc2d9022601d42ed80370bda1e044a98001002e014c30780e107f2201c41684a705d232940aa852c822701d416c811302cb1c2c0abc5db006e17b43bb894f0f02195c6348cb9006e176c2f6878112a619c43ba879513de1ddc4a786570002136c029860f0799044e16c811300a601d42ed80370bda1ddc4ff87810d5e195c00080170b4a187417382ed05d60ae415b8165161a1ed4437880b10d6129c0888a770c363a145498ef9054a2abc04a87650a121c140ab8195044e0d0c43680691c96) (ReplayFast.packedGroup 6 0xe4410f847109ce12d443e87830aae2f7a161c4af043f29dc5f1417185a608d416181710c2a3cd44fe8dc109c105c61618db9046a0b0c52d81710c2e126c52d83ab10b6087c428885f02de0f4c1358dbc82e327f4746829f02e21c9c0d5899e85870b4c50c42359c421b9c1608235112d07fe42387cf1251065e0cb81ff03a6190a159c0a71c9d0a664fe84e10c290a562668a711d4a18c2144c37b0e3e0dca13cc3e9159d06ee0dd84cd1a5a0e44249861684eb0c2c10d424183822bc210ec21d048109862f88860849b15441c8424b807e0dd2124c53b0be908d6011830b04960ada09ac30b0269018e03181ea845f0c2c15542219d1a20f200bc22100023e24110800105ce08bc14f8017055508be110800111010886173821b04420c6c73d420385723bec08882028457185c30a849b1545088611082e70435080e1018638844f1d8419c422185b60bca10fcdad0c2a153c62b421b8c66185c5e78dad0c2a08662a7839084070adc2ab824d1eb907ee2ab824d0b3d06ee2b983d081cf06c40cb8ca701ce06d61f78404835b06b40e8821e835320942528918833713442374177839a1a2a0b3c3bd027504fe5728b33034d01e646e807882770eec6e988dc826b0ab431a84250bed02fe64c8dd2811f0ae403dc63508da26f203cc8b90f9a26b200bc19f0e95000616c80290bb6000400b8079011e01ec410408f80f200a42ed8a5b000101e605f82db11e223043ee816d0052176c2f68777129e1e0435589530eea1e5400084db04c606e4100802d00f23354191866102b208bc3138d310e3901e601482630bb617b43c086ab037208040168aa50eee27fc6ad8d2705da0bac18f8079011e338c0cd856f0d260fbc4d6408f85da0bac3338c650052176c2f687810cae1dd46a1864101da0fc4047411b9cde0a92029c0530a1e37ac28440bf9c420b4c01485db04920002052c55b078d008600f802110321fdc1698a6710ad008608c801f0fee0b547b78856803f008400f40799b8e0d042b78508803f007c2d386e680db222c67e405388f2347a010c05308e600a42ed801f0bda01b4169877713fe029416c80211012129c52a8ca110a1008601485db14ce201c13c807906ba05dc010881280f3299c4038079146102963bb89ff05b202944048a5510a20cf40dc8af50a190296533807b8c2a36b430b857107f901d630a855b176101b600b80531dae005c53382d91041014e00b8473003e157c3ff401f8052176c30e831b003e00043fb4037833e313a015c4e9072e0f72014c029005600dc3ed8617027e0f0a01bc0291202005c492802b052a2784000402b932a00a601580371bea00a201bc02b1b8200a40158e050c3a291c0218b2914b201ea015c02b00da00a40298c23089e144c03a8003105200a401b80e1014a390203ac037036a00a4029806d184600ac22780e100ea046c09d80a5112e1824115827116861b143ca82bf1e39029605f84ad014a186c08ac5510ae902fe09a8505035202fc6df8114826b0e3c2ac8114823700ac0368029089e0c72064c1a3173501d617382e9026a225a036c0290056113c5198053005601b403a882b07f2183c4248879037a0b544388167044101d6036807505a620a203ac0290056386c0368ed7019200a40dd803704e22d0c362879513de1b3439986cb0d661c3c0b780750a2a0d7c63f81fb097a380c5348ed9072e046c1a941fb837600a4029802b019200dc1388b430d8e27fc036844f10b23e0c0de84ad134d06ee03a81b512dd032601b807501c20b9c174889701920ae203ac1b50052014c0158e1b00da01d40dd8829107e255c42041bb87f204ec76b861d050e00a41af803704e22d0c36286c70d921b2c387879513fe1a9435989ef03762a745348b891e7a18146858ab4837727bc45c890910b2309c0de8d0b18fe2ad209dc9151e4e244c42d8f330ab60b544c5881c80eb00dc07082e705d2225c15c8e571e6101b6014802b089e00dc070806d1056339c03a411b8c0e310203ac02b0052386c014802b089e014c53c803701c200a4015844f00da06d4626887700ea21d443d8879097a1fd203ac2e7026a06ea036c29f0bf2313c0318756805700a45608037036a187403a807b04c205bc03680e1053e00ac1508095189e018c10c819f03d62fd408d813b008609c447c87c9116e3bbc5a18235097a206436286cd019a1e543998933127d06d65898028827f140c002405380522b040148a0300a502ae6278063188d014e16d805280c7313c031824f1c2901ee30e831b050e04fc30e820280eb18740da406d83f620e2029c61d1206318c02140298052014c1fc807500da2184307821b0c2d014e03a806d10c20264014861d06362404029813e80db02ac01b802900ea01ec48b816f1086234c019822705820b64173806c80f701d40148295124a005c480807b086a279a10dc2d5106d01ee03a8b0300f602ae03a8a1680f701d4014861d078a01ec1fc860f0156225c1618a42815701d442180ab122e00dc0b788d30066086c113c2630372256a10dc075006e1f6c07082e7057221f472b8f311bd20012055c0290c3a01d41e2807b093e234c421890d052a186c492855b04e23b3458b857f1d2d01ee03a80290156240203ac02900f601d410d8b210c3a10c210dc07b006e086c4af8dc104ea038404d421b80ea))) (q (q (ReplayFast.packedGroup 6 0x134628a8546898f14dc06444c58a6a0322261c531019107ae28a81ea895714542cf41ed8a2a07b2246c595019111f628a896088df13fc064435d8a2a0d72235c5150b45118e28a8544887714542a1435b8a2a0d6a207c93d01910ff629780c8875b0eb41d8840e87a30cf423f8d8e846b0bec319407b85f601ec4fb41b78aca16b2011c0230f690326064885d07a2185c0db891301922174253846e84330ed4194827d1439044e089858e8407010406b84631412145a0dbc0c910ba0f440db87fd0876032442e80990406247c23e8219095e12a440f88fd059217b44498777129e3cb423542198192217416f843b103e126c1fe420388fa08d420c86151b5a08644918235097a080c48e843b08e2259c2fb88fd08b60fb46fd88ce89070cf472642198876080c26d8d8904323a7a23ec0c9158a2172239c7410a1510c63298b26836f10c4490843b019221740db88ab00020b5447e84ad103d06de064885d036e11be16f881e836f10c4490843b08e2080c48e80c910ba1f5425688fd015a0b1c4498d9f107e06dc53786a304560734762887881f7145c07d8a0888d724246b0887888cb2fdc11085ae88c711145bf443b8192217430b83d088670bd415b420381922174101889308660b2440f4433886629d449044338192217410188e4881b109c0c38e2b143a1032213c32908760cba101c42711561f542198463143a103421388ab0faa10cc101846385062eb2101ca1d040510ee1418a1c8867207c064885d084e22ac17189210c2e36b430a8571072211ac55d887884f30fa402f853f0b92398413c443181920b8442e442f8876104a213c0c91e9108d656f8908835f08d460340a985420a7c17c8bdd015206ba206c27b064d047615b811d09051026197832905fe2e1a00fc001003d019e2ad80668193032414f43fd8722140c5cd43d185c224821e3c8b1078e22941e883fd0b9a17ac203cdf10eed0ff623f878887a315b44584231846208cc33443cd8f76228444e8095190627240ca894a878f39ec42681c510d10f16020853904250f0e01288ae875f0ebc1a543b78132370a1dac32f064e062c50e438d871a0e4e4b3839283d314bc2ca81e887270e4c439439d8a76273a1c9c39303163bfa1c9c39304f60bf419343939396034c17f82ac871b259c47f43838f3a18ba1bbce7b1099030e04c85df10b102ae1a78c3c804b22b44af80c30bee227c01280ab054100961c188ab105e21341bb81bd114e00943f6803310d20e2e62881fd9c0e2d3c0fe4025869e06f404c845308b2229445483ed067a07c45328f8f083a1b84012438397ea22b21bbc9b9114a20bc4268d931a010b7604c8a9519c902ae055889f0187092445640ab8186229419e80ab1152025445685f512be07fc1bb850f11621d043298ecb0c2d030e4dc82dd114e21a4456895f105e259c3f680ab115202542fa80bd0a5e313c40788ab039a2b743418e06815702ac39a884d08b2259c1c188a48157030c0558b21114d02ae456841910d22fd44af80ab053d030e6c380c285bb213416e8e7a870722b42fe882f037a364c3f68a3915be14bc4538eb111550dde23f853d0a7607fc44f856d13a50d4e23f856d0c221e3439e8be286431cfc308431f8c021584308431d8daa1bf20acc16f02b10c5e1f485c885ef12f421142598ada0962031c063189d0bce11482b6858700a4482800110090a664b28b16852b0e1c1c78574846f1cf43e7423594362b92115c2670d6d0886312862b046e371a10dc4510825041676e810483ff06e441741c58046001405e81a3054906ee4c78d6b116105c618582f5125e00a44584137826e3dd20b6cded082d016e1df805b0b1905ae24b8ca2802f07842994007800e005c16c880682b30f4c5d98dbc802f056400b80071e6e370414c41339c4a04ca0acc0070435005e4f980078002001c00b82d3134a215a00bc617095a296441c40079c420b6c0b64001800e000400b8f8881cf0b0444d4017802e0fe464e40178002001c00b80e71da6296c423891b02de03ac494827106461b1c4ff81fe81d738bc30b8c150c29039e003800105b624ba003c22b0f8a08ac70e822b0376183c0b8801707f2038452d829502aa05ac0b78321044208d445d88e101d617c423884af09361e043bb877d0722254c355894f13fe1acc2a4800701ce025468940e7880a102c0e283ef1a2e32fa003cc0f0642342c0b787d111c222ec0b58159000e039c3cb42958456005c16181bb04560a54160889485870b04135832312ba384214ac6170c2a15c41608e2c845706ec13a822b052a0584405429582e2005c4f6822d04623c12115c1bb045605bc52d8876846b185c7868614845706ec1158171002e09ac4f6422b9dea21ea10dc2db0865052e116814a837738840dd89b6840725dc03441bb85b61f7a0b8c17104061f120cdcd3f0be905c610182350336185c6d683f904360c340b8822b0c2a185c6d68b2b0b8905c611a819b0436080c30a86171b5a05c41fc80e103760a54258845f08d217cc31885b90a46151a14ac23504360c2c2d341bb861a185c6d681bb045712c41c7846b1eba0aea0ddc1bb0a4a0a52101c2350c2e126c30a8dad0499066e4f9823514b6066c43e84010616080a0cdc401046a066c52d891702de05c4421822b124a005c13883230d9a1ccc36389ff0586) (ReplayFast.packedGroup 6 0x36b424983908cb3127c30b45c98efa1acc68a450180d2158428085c888cb345423246498bca192230fc5e50cb1178e2f0877a85df179417744738aca11ca00dc01b1785131e33b84c6811f0bec04740658bca019217bc5e305ed09062b482408a2b14fc34044fb828a384a26dc18b0c3d010e28a804288c3136c230419389b6064a258c4db0961117e26d845e89af136c26b44d589b61352004c4fb001113d627a800889f313e400444f789ee0022279c4f3001113f627e8008831b06340044191832200220bec17d001105fe0bf8008899313240044495892a0022249c493001112462488008831f063c00444f189e2002221ac435001111062208008887b10f4004445788ae00221f5c3eb00110f9e1f3800887cb0f9400444ef89de0022267c4cf0011132e2658008899b133400443e387c6002224ec49d0011129625280088947128c00443e187c20022250c4a1001106160c28008894f129c00444ed89da0022226c44d0011127e24f800888b31164004443f887e0022225c44b001106260c4800888931124004468b813233ec2f5468784fe0ed216ec2dd0be9115622a800885bb0b7441a813b037a1a1c3f983bb07fa131447488c51b2623646c3800917ce1ba435582670cd11a1e09d83bd07760ee404c85f5098a23144b38adf11b22374327c3ed0d810b7609d85068597231434988d882771a1c47682cb027602644b388d90bee0ef41dd83b9088e116446e800908fe0fb432742cb8fe604ec1dd83b901321a5441a82cb0d162312165c13b0fe60b2c34a883500121a1c47682dd144a1a6446c42dd8d0e23b41df83bb0a7623a42b282dc8d330ef41dd809908fe02b46ca8c0311b91a5604c868711da17d433bc3bf07760ee429e88e9091715946d342cb8fe619dc343813b11da0ef41dd8099087e112c22a88dd11b2231400080ad0d1a22846ca8835091620541658601112d19de34385f711d904ee34388ed0cee236409d88351b7219dc46c8099118a1a4e1df83bb07720cf46e8413b877a0264349813b0e2a1ac433546938d0e23b4560868711da0eec1dc8099118a2b7c34587f28d1b0eec1dc868b80660dac33f86de8cef1a1c47688f1077e0eec1dc80990cee0024225849f0c26156c16e8da7106a17f447446778d161cac4b186768d1723c4392868711da269440a816312ce1fca343c0990d0722cc335468184fe2d5a33fc9630cd519de04c866b87760efc28d458383c2313a281c503000903e628b81df01f228221caca1b010108ce29f8e5c801308cc00482db115100261198009059e2242004c66b10b60a7c0048ec510ed023e4a08583011d0c761ca8345063a0f6a2e6c5cd161116a62d483270316162a00bc0170a6a01041ac45838b3a160a338c1e116ba165429b466b85c208ca18ac29f05f62eec31981a116bd0ace2458315056519963d48df10d4519860f780068c9706e46034639853e0724540819f1372313a2a8c5510c29169e330823b82f6158208bc9ff022d08ce119823b10b508ce31c8232810702647a9407d83ba1bc42d382fd0b2a293c28b807d01062dea301c517020d073e29b81cf055508ce5fc8603107a192c48b823311f602b404c89190bd21e0435e8665014a197a332c603037a20f232fc777147e29ba317c55f0571180e43b85a10c5d050617a82b71576008c7388243028108ce3fd8603107a197c2f9817b043208ca330c597064e0bf428b465f9c46207416483b51121180e32589170c062462119c2c7112108b6119822d0b5d0f160f083c48c9b034c034464b85a6246431c864b123622a47bf88768c9723ec454864b0ff619344668ac1120e0fb443b8ac10bea3a4429d81f7122a196e1db873916e91936056833d0c2e11c471c840a8c97185c2388adf120e0fb40e08b111f1e233231cc919134a18be16f881c8a33110c5e9851887070d3c2f28b731d461c12177c60905de16241c14627805e2cfa310c63d10bd091617a8e71010b0ca41228143010a01a230fc27d16f510265f88bb08047008c204421980460862101c023040503ee01180fa881b008c20644278046109a306c02313850ed601183b48c0f008c34a45478046151a28bc0230a2d14d601185348c03008c6cf4529804614a22f9c023170d17160118ea68b53008c7854141804605022d3c0231c79168e0118ebc8b43008c6a0459f80462aca2cec0231c55166e01189de8b2f008c647459580462e4a2c8c0231421163e0118b80861f008c187458b804629422c1c023171d15f601186ea8ac3008c553455f80462872034c02300d1006600c8cae87d321a41e8ca451015092e29f83e9049500160118004864311fc19e856507a2174c19045158bb600a213cc51504f1047628a811c83f714540fd40c9946e03222acc7490191018e28a8062878b0f1406441e983d203222abc51518a5005e00b80c889c31454270455396ca0322067c515019d152e2d080c88a9314543354547955603222a2ce550191150e49a80c88a7314544514537961a032229ac969019114ce28a8cb28a631454523452f97ea032223ac51508e914b659780c88a532e6406445258b3a0322291c5151b11146660280c88a2736bc06445079b820322282ca2f0191079e0f380c883cb0794064435786ae0322280c597019113fe2cd80c889cf164406444df8a0203220f0c1e10191)) (q (ReplayFast.packedGroup 6 0xaa4480844d13d20654527843b153624b425e82f703c61c4438a89ff0d2e1ac428584e3073e146c2b1858907761684343801b176e225c147809d021a024a0c5c20901a6031407d80fd038e151c2f98a9b0a62116422980c701f206ac0c5871d05530d3c5b98ea31839071e2f98607054e0cb20c5c0c508b203e40d586bf1d120cf442c850f0e82194c57585a11035031638080c503161bea062c20901a617cc1af85470552123c06289e90876293a062c1090b4203e40e389670189123e084820901a617cc54d85fd0a8e03e404a81ef121a002c4968861097a04fc48080b9091d0aa610480d30be60aa415382150cea0d7c2a385f708750aa606985f3064908265048517040a041c59a820908b1081607c820500761654154420980f203e4504851704121c6a38ece491209082654d82090be91c6e50585470e9632243a94717819e209a389c44713d11c360208457020d03e6011827701f11c0601d86fb8b2a198a37bc46909a90e7e1cf839906cd1bd60c6817d00d11bce1858efa80cf019c30946ef894e185a375c44907ca13f21f1c38707c613e40a984d88dd3115c5e546df81c2265c01046d587ca1702369c7750e1e0bda085c10b0fed0f1e1e3880e8d9f09fc19246cd900e2c5441c427784ee145a0b5c6150c2e36b42b8816a8d971fdc0b287fe8d9301042288108838f071c002425f8176097a363c9fd00091b160c7832c8d27008c349817f0be60c9a33ac27f0d260c9a20dcf011091047e1f6834f0e2502d6019827107a61da43b0876712a6195c35586e30e662d0c72c80f11a162f9c2748137023e106c05a46738c1e3bc22c3c5dd0b0d02d604580d10cea19cc05a42f98a2e042215dc2b705760be455c44738d8a235a218c47f015a06f42b2847308621e4a362c92f06be1b1430a86170ab611c45018905158224441f68be30e82194c5cf8f19012a0a8443246c5966217d2361c435082502064ff80808d8315bc2b186c0815f253c4ff840308160fbc1f880af07fe1b060d9848a8d77127c30945c99d3a172475644fb8b2e39c427d856089d7131c2754279850209e235bc7810eee1aac4ff8be90401178e25e85e28d5f2d3c70346ad9506266461a46a18a821a6622a85fa8d2716540c8802280e701cc2f54365953e01ce11b87810eee1d8435589ff00e50c76193832902fe17ca039c5690372099c100850d0b6e01cc006836506391a360bf819100d117362b286b50f1a1734308424585fa0c6c43982450d050bf642b85a50d1a0c9c197838d10e6030617e82a10b3a0302346c5610f9616440a182ad10e51a0e163888c8cdf385c54d466b8a7e1a62333c4cd0c69195616988a4848b22947628245149914061968b690ac10d2e0c4859680af0f94261843d06ae140402b84fd074e0d2a280c19102fe1402264c3571c52130c264464f84ce0f4c33486a50ec21eb2323c283065519161a286438daa05a22d3c64102cd088616487e280ab015411044c780aa31720cbc055032d014e02a8052891701544a5448380aa382a1dfc0551b8d028e02a80a2877b01546e443bb80aa35621dcc0550c850e0602a893086ff01544d6437d80aa329a1b9c0550c890dc602a86f486d7015437942dd80aa19ba165c0550ccd06de02a865482d30154377416780aa191a077c3e309f902fe0c8859480f3169c2cb407787ce0dca02cc6ab0cae00b407780f3018e01dc58f82ae80ab015434188ec80af0d5c21e837080ab05a403c88c500aa236405f88f107760ee402b883500b211fc68d872b0e5e1c3c371816706d62b7c01987f280b301e402c88c482d301e4462816900b317dc21f805911b905a62e78079118a02fc478805511b20ef41dc847f090501e656088dd0bea14ec26288e90bca122a02cc0bf11e2015446c83bb0772193c19e85e518c214bc2b288e880af015446c86930a0d015633588ed0bea015c3f982cb118a015433588ed017e23c41df83bb0772131c41a80330d1a0dac1fe86e311d21d840db4057859619ac47682dd10a602ec22989ba80ab0b2c462866b11da0b74429838106fe0df402c805700aa265c3f986ad0d5e01e421c852d106a00cc16588c50d4219ac47682dd10a6265c3f9838106fe0df402c805700aa0ef458a87a702c605a2357c66b11da0b744298997083221bc2a187168d5b19ac476838106fe0df402c805700aa17944dc807885970b2c335c6a107020dfc1be805900ae0154335809910a621bc0e287a7017e23c42438cc11a3519ae58789630cd51a8634188ed0ba3112c2fb44c987ca1124264835708de1742245c0bf11e20efc1dd83b9091519fe1ab8e288b931554255413b8aae185205fc13b017e151c33f86a10bc223a435488ed0b9217aa354c43f0bed1a8609d86819c4a1a0233fc13b017e23d430a84cd17921a0209dc67f0a8e04ec42989fd0e2d19fe33f86838a8e1774341467f906a02fc1dd88ed0cfe23a456f8ac10fe623145f386e30ec20efc1dc89810b5919fe47680bf184623141dd83b91372236419e898118c10b2e50188ec817f151c46e80bf0cfe1cac1de83b91aea139205fc54711ba17941de83bb059623b432c80bf11b10b2e16588dc8d3f11642fb42cb8a8e17942fb845508960b2a34cc3e50b9519ae33585468cff179433f464f877a0eec1dc864e8d2b09c478b45c993021722340c6170cef) (ReplayFast.packedGroup 6 0x11c42f83d3006603cc3b080cb0dc637bc1b68859067a10e442b40f38066011c42f80b507a60664431898101e6355442b40f3887226042d885791b6609da065c033008e217c05a83d30ec21b8c1b6833d10ae10e406588630c2e125c254827709fe315a065c0b5008e217c1e985250ece1ccc07988090b3a02d464f8848816b011c2f3884d0002198442b85f70896113c05a8850808f17dc023884d019617d44248e17064d032e023884d06022122023c52f01962144023895f1051032e227839d070d011e1ca8859069e049c3f3800110ae2124225804702de00cc1a7884f0f5e032a023c03302de011a065c197019607f461e81d103a606fe19f83b8819700cc0d881bf0772032c0e986ae832f17940788ced0cf9032e0658641032d011e03583d50b1e268c0234197819a059c12e8196872b10e4223838790ae00043f343798ae23d5a093c5f70d3e116c229844710a2215c42c852f07da0cf41a785e5024d0d8660e87410ca615341a2c3ab101105662548b50816b20a4000816f10be3ca405a81588673218c2fb8459087e112c3f3885910ae0fb419e833908e2129c20188090e12029c4c089551a8e143428381b910510ce630b88628613133c2f9430787da0cf41ca840282f701740bd81511ca509662ff847f03720962090c59f0b89047e1a7833d0242047a17fc6a91035028e19e834101450be62e8881885ab0b1c050880885633dfc15885a1104d0ac67bf8ed310ca0504164889a806b1a5c3588034847f0d3c032842307e603341bf4205897236ea0adc23f02b500d610280350cba1a7202dc01d0a3e146c11e8c130b1a016c3aa84bb06e102be2b78563129e0cf468c80ae8497164c1258d2c84db09b454b42af9eaa2122154c6b910510a264d282a9114a055c42b8b750e861aac163888d051220e411581cd1d8a21ca154c68f11fd0a9e04c85ef0eee27fc147c1c11b490a2645281570c021a0c42b41738efa1acc7008172800f001c43e42819906122a13bc6310c660c1426a4219876a09dc10c424f88ae063c08440f3890e2c6201ec0bb007a0be2009c46d029a1352006c34500260034079424b8c66054c26a40539a4a014a040c0810eed05fe194817f064d021604283268287050c034417f82fe15820d1c4370345091e1808e928417073428e81e0841315fc6ea850906c216b2102c51b0a3e08f40ea4203936a00120e3c4490825068e1ab85050856054426b419f8182336a0ccc56516d906360cc854c83172604356417d953605de70b85f4825735d4726412783e2069c25a86310af2374428d84dd0f7104865208c60821b106475d8542820f1e2c52540ff8d1a0cb2003c8431aee001a07dc38f0955001e42180070096218415582f5112e1684164882281ef0b3c44b4007915e03dc003880081ef210c00588af0802002c4578029125a35dc11740e7888239a2062c2a7049e01a467f80c481af177c4ee40d3932e241458888d70bee2b7c48880d3054203dc233874a81a70a8c3a5809501ee0abc0bb854480371b7c06982ad16f20c24073401781f2035c0c6803b00ba038407d802110ca024c42b83ed0832041c42f80170b360fac1ae85e501120ebc1258851069e006c08680ff018e10841c187150ab61ac44a2410d81ee3a5200dc18d00760224084801b024e13f2083c093083203e407d885701ae041c34f88610ad2048451e40d781c203ec06b410780760cdc19e885108ae0f9c14440fd8ad2142c500833881f703ec05c8f3681f703e422680fb007603f403480d302fa040a07ec0fb01f23cdc020844d030a1284081841107820d240958ec3070e2b2a07dc0f9089a04240c28f3681f3024c07e88611d2a034c06380f910ca041c034803b021a03ec0f08535042a152c51e834d0da5043604980f910ca12f407e88610bbe3a5406385e90eea1c3c3ca841f0ba6353c31482e70219041e04980f910ca12f407e88610bbe3a5406980c7020e17a43ba870f0f2a107c62c85d31096353c183810d8a6e178c2bf897510a1041e0498107008221444f185e309bd041e0ef8213042a06ac12a859b048e217c1fd853681f700ec07e88610126177c07d841906ba17a43ba877d12c61acc08388511c0e073410a82811425041e01d845106f2278c0ee8d7e81f3278c0ee80f881fb259c07dce951d320a9c070802110ca03e61178e1c81af0084432858f1d31024e7c88092818b063408340938ea6024c03e88a703ba08bc160888e813b1f1c5008b748127024c42c807d1659024e0498a671035024e03e88a7122203840498859004202ec42a409380fa0b54453407d800a068c07c403985fe0ac200dc97b09f9002e00d800b0072024c03e89671191024e07c820b040a03f42fc407d801601f406b84471412180a03ec00b0072006c46583ed0126214407c81ef0e4e067c378807d1d8a257c1808b31110e196c4684093801600e400d89c701f100e62a3804104061504702845b06ba0e92005c01b11a600e40c1800b01721b22005c1ef01f2002c430801b11a6080c486890107da27a40cf8515124a2dd439c809306020bd449683b7112d024e37889e8807307bc07c800b10c2208c51189e905ea00e407c401b8036035c50482051416145c389810680370d7c07c81ab0a8e07bc10480c701a617cc06280fb01fa062c45f87d9121a14e4005834f10c2)))) (q (q (q (ReplayFast.packedGroup 6 0x17dc2fa86330c6a0ab42dc842502a21bdc309411d86160472092cc1f03da09d440240b3845e3ab40838251034a07aa01bc023100217dc2fa87ff013a1344221844f0fee02cc3f682c31d361fac15f87e7053e00dc03140b38ff208e47bf8987100902760928805004620044af85070b921ffc4028f7f0fda17d42a087f1013a1f9c05987c4813b027411c4125804620044af87ff047217dc2fa85070a8215fc3f883d31d761fe421c87f700d726041c2402384721e8c3f781fd024a1fb40d187f700461ffc11f81410fd609ac13b85e90eea1ddc3ca89ff048e201465482f10a6e0b9c2ca8a6b00d60df41654247824a1fb4123823e84ef04943f6823f0562008c3ff8ad10eea1e5409287ed047e05043f58eb3186909ae0d5829f03821f9a12fc2671b6908fe01181250fda3dfc11f88048047008c10f81fd0da1088645a8776843f06ac5e3829f0fcd008e09287ed03461fdc11c81fd0bce050413f85a10fd61f8c24080231efe0c9c0aa880505ce1654304822100fe26fc3f88461081e12d425e851106b61fe40d58b850859068e0d1861b0ab607f42f5821f1a6e1f920d1c21f0fca06e4092825f0fda08e433d84970c2a156c2b8854f0ffe2884133880507f6068c3fc82619a6e28f212fc21f0fca0fe40fe82390fe21b2c1e985e90efa1acc12ec56914f5088613c86708417082c155421f8442087c3f3422183de097c150421f824a1fb40a087eb0b420882092c125043e1ffc3f381fd1ea5087e10f87eb03da201418586330af203240fe8ad10eea258c28e81cd045d087e66b812585b2289c3f281fd04721f8c2f68777024a27fc17382c10fd60974030821e84bb0bcc3b6423f8fca1ffc11ec00f0a8d08e630b85510ced089e2fa853b183a1fc2023c705008e1ce2112c3010fda0c2c1d041fd8bba2fea0aec237044d04963f187810eee1df44a986b305821fac150894f056a02f43fb809519063bb43d187ef14ea1ffc135832302ba049453b89af09bd07b616d880300420b644d287e283af0b2403241b18b6e08e42d641a99a52315a0cec5dd0a3502d61f280b4833701941304017802e21220cbc57f07a60f641e7870f12c61e5410281970d2218ac31281d30ba618141df851b06e203346b241978afe0f4c1ec84bd09820e02086c4950219062e12288fe825721fc070884513721744487812b006606e40938927071614ba095ca0311a9049e0dc864e824717d42a088d50a7a249c2f3800b1006168441285811206141c2e88ebb125e25fc25a83011456075c1554121949e07b2086c10d094606a2086ccfd094e205a07dc56b0b5d036607f83090c6903462f4877916d9033625f80d881970b6c42640b58dea002200cc0d1003219e40e886db1a210196065885f0a5e019405a85d110ad02d6065885f0bea14f441481b9016a0cf407d87e700ca032c42f85f50a7a20a40198c3d069e1aa442c406580ca21644dc885701f61f9c065885f0bea14f441480b5005e219412c81b906c2218a032c0fb0fce02d4065885f0bea14f44148033005e21942f085e70052213442787af097a0d3c424810d00ca2d6c17b85d707ea031c0668c71149a381c425874f0e9a0bbc372862706d20b74165833f06760dac31f822503620672086c0b50196217c2f3802f10ca00a442688490e2a1ac470381cd021a3abc2b0410d805e21942f38029109a02d407d87e70196217c2fa853d1052212438a86b11c0e0734762884b0c1231c401989830f361c6432b80f102aa0cb41738a6881f7032c42f85f50a7a20a401788650bc202d434f8adf0bee114c6f98858819702d42f3802f10ca00a442680fb021a141c414884f0f5e1a7c19c87e70bfe159401985f7087e112c42c828710ae0c1c159833d019611c4244847910121c44370875f0f3206241b683c907ae13e425a8a8d019a1192086c0fb016a00bc43283390bee10fc22588590246215a07dc10d01f61f9c05a896702410436017886501f61f9c05a83d310c62b7c42c84bd12ce215c19e83ed025503ee0178865016a0f4c2f38029109a0434404819701f620a409388630a0e168c173818a81f702d407d89fb10ad065e07d8857016a179c44b819713f620a20cbc5e7005e2194014884d021a18044044127816a03ec090c32110ad043607d885715f202d207dc849005e21944dc8859016a038408689e281e711fc30840b5909200bc43285f710a2113c42b844310b211542fa8d3f0a76261c42f40478bca0d3c38789631276069a017c02f0fce259c42b804710be17dc34f845b088e214442c8321067a0f4c1f68863023e141c4148d7508061c244aa864a805f17dc05a802f109225fc2788c9e819727fc675402f805e066c0178851088602d402380fb10920c044bf80cb09aa0e3c2558d670555032e0a88a2a805f00bc023885f0196141c1338828819700bc12a80cb10ae10e442c834f0bca03cc3a6851b0af203ee09380b481e721641a780b5008e217c3728be71052212474e897f15363bcc51080fb09a9032e05a804710be03cc3a086530a9a099c4048121105100be05a804710be0f4c0658829005e066443189810b6215e4093ca21109100be283804710be0f4c42787af0eba1d7c3b0870f12c627fc37180f310ae26e442c8def069e1794703802f1db615ec28d823d067612dc11f40f386421c144c088628197) (ReplayFast.packedGroup 6 0x23c012806301a6048e43f80f980c608e2069c23906962092059c90f02462112031c0630166034c2d2808f004a09144af816a81a7018c06940b380c602cc069c95f108902ce4af85a500c602cc06980650396030441540d38b4a023c01281c10492257c4198c1d058e1d040fb8653081a153440340b380c600440f44063802207b42d2808f004a179c03180b31372308c0698813081a225c16385a5011e0094008806508360a7c2cb819f0e4d034e008811905be2a0403240b38492023c059806500c6004446a82df10260a241fc80f88167169404780250bce02cc08c80d3006903a62ad8d348183046400886388167018c00880b30bea17dc29d845e816707bc04783f902560a2470d881280c707bc008835f0166019403180c101d204944d28639101504961af801101f3117c2fb40e9904a17dc58a845e818301940dc85a5011e009401989b905fa307420d87430cae169404780250022165c0aa80c101d2021604282ac80c70464059806503de004431c80f880630d3c01981ef00c6313c0ca81cd1c0e078c3a686e506d200c40df40f98b4a023c01280b300ca21fc0c681650489034e0f784fb053e21fc30b81c903420aea059c5a5011e00940088d93048a26e46c981ef02560a2416f880b058e3a440fb408f85b600bc2f38029125e03ac16c8826808702cc1da82830abd00d61668896802316940088459073a00d42fe85fb07fa010c362838d011e1654436882b0d5205dc43a408f802211641ce8035031e17f42fd80430d8a023c01783eb001213f42348adf09b1023e02e814f1ca5010e0c785610b7e05ec0044035873a00bc2f385a5004a00a4069813511ae019404785f50a7a0ff40be8846802314bc070802f0bce16940218125112e03e41ce8079110214cc436882b0c1217f42298447031621d419e83ed097a0d3c14381a7027e06940088715052200d207cc5e7024a225c021802f0b4a00940148881108e3b4c15f80f8824b010c01785e70b4a0494012802912be211a092c04300f23c0c1da40b3865208ec1da404381660194021808f805e179c2d28393004a00a44b3890480871694092817d026a010c0128adf011d04d60178adf122104961ce802f0b4a235c436804300f20092059c02f0b4a17dc4b380d308b6111c0ab8025016601e443640b38b4a00bc069802502ee023e03c8874805f023c01780b3024a17dc223852f049611f414f408f8b4a023c1698024819319540e240b38bce02cc1328896816709dc4af80c9026a02ca13bc2770b4a023c373802484ef29d40b2808f0b4a00945408f3684cb023c2d282c10049085640180011205049612381250bed05f60de8286824b04942e8802f0b4a023c01285e708b210fc297817d0cc209940598e4082fb14bc2e8808f08b20494017843f0fe21fe43fb817d03d3257c3f2417d87da06f460e82650c921ce2092c1250b4a023c16d8024824b08e434f85a5011e009440180010ba2055a047c21503d20924047827710da0c04092817c84ef023c293886c842b023c5108633060a162c2b0886d0a760c5a0bbc1b9050d023e0bb85f5011e16e4510841a811f179c04788970c2a08545108f12842b18542f3808f112e17d42fb85bb0b5208545df8f12842b18542f3808f112e05f478941e98b7617d20bbc35f042a0d6413b81ef037a07a413c8967048a0a1c0bb8874850f30743a086e50e721c3c19e834f1d620fb40d3845906ce13747c7427984f208540be87e884f30854070817d0636169416f83e8842b26e4122895f0a4e20ac6c98c208243048410a427792be20ac0be882b02ef05dc2d4412592820492125c38f049509d61e182750ce6149c510817d0b3217d428b866e82fb28ac739817c84eb0b8c1f4408d811a0fda135c2251081027e1f8809f0809016e2f2805a84cb21a443980010fd1034e2f3802901a62202051c3430145095e1f6833d08061c0c32487e8848f115452e421d853e08944734175843a249c0ba823f8bba17a43bb89ff053e06ac6d24227805a099210ec5f1044a101c420415b92c634c412b81d302b6087206cc52501b108961128227047e22b2057c6170a4602ba112c895044a0b34410423f828221ea112c2250ffe08fc47f8001115a18f442f8601048d08fe4d28927162a0b8442f4225844a02dc42f82d3047d091e1638894844b089411fc8ad00fa21ea117ced71159089e1698620844b0b4c42f8e7f0539016e1a783ed08fe0cf420187030e121c1c38789630d2e25543c681a70c5a0d9c382831f0732016a10fc20d041e010421d41fd90d2024c41741ed813a200a0f5c997038b055c42b41258a2e0cb206ec2dd0dfd02be30b8dad0961027601187e8806f17a419e877713fe02bc28440238046200401b80dd0a5e1ffc2fa84c50fe2027418d87e5024a1fdc14489b90fc63a4416687ea824b27ec11c40dd8046200401b80dd0a5e1ffa06ec7ed0046200401b809d0fca08e409287e70bea13143f880dd0fc607144fd87f681bb008c4008037024a1f9c2fa84c50fe217dc04e87e5047207ac06e87f683d709c44c08c42834707b43f64037806e008c40085f50a761fc404e821f0472068c4dc87f7044e1d043298a750fc618e457587e68347008c40081a30fda00dc11c85f70bea14ec22f8e91134a2f920d2c5d90839068e01b8023100208e40f68805044a)) (q (ReplayFast.packedGroup 6 0x19fc1ab8505096a031c27480f107922e8a0dfc4cd005d06be79f800a826304c400540dd81ba0f720d3c563044502fe2cb80bf02fd069624d800a833f05d4117410d821a002a0ccc4990015065e6ad848a831b13cc1f0839083130854458418585be049200ac29305220054320417d85be21320bdc01f0292227a0a1c2ab055a079c0a1417783861b02073c0e7114d053e0dc813c827f029c5cf41378ac6142a087c0a7021d04d64178001107104ae24984a318d5049e35b85ee824b0194430412385c22132086c1190219047613182671159044e0658862820f041c457410b85ae0f0c190889e820f0f1c4174103805222ba07cc843002209aa05ec0bd001503de4da81c9053d03ae00880eb05c2249a075c01104d62b7c48583ed0bee116c29088d081b70b7c06cc6ef0015034e0c2800a819f15fc1c240b98172002a031c2d300c502be4d2800a80c70b7c144800a805f00bc423888100c62194163889b02822eaa055c4a10015028637a8109020600ec326402f80c6219416980ab015e00bc497800b014224b2017c063005d02be055800b00c6219477880111252179c03188650512269430b84a7015e27ec05688d716222012060c475055502ce1738548815f2414496806310ca06f430780af100a364c23940af802224a456f8b11122206bc46b40ab80c60b7c43240a181d63414494407b8312002a031c9b50e95016e533800a809f15a40dc87810eee1aac4ff822b1a62356c671811303b1002e02788210ad2002c411805b101217c43bb89ff01422f8c403405b8016208c02780831041013e00588230be21ddc4ff804f05c220240508d4b100d013e412804f1032185430b85710b7900f602f803c80a70794002404f8a8e013c407800107f2202c0298f37023a008441340538f8a203a027c04f00f6014c41280630bfe002c41185dd1292063c167805b101a109c410405b8afe17742f483330efa0b9c3598d1d0649013e02d804f1011023e1168e6c80f7014c2b6882480c7209c7bf880a80b7014c170882480a7014c02d806302820f42031c06310121dcc0058823044217c2031c05b00a6208430b86151b5a15c440b80a91751016e00588230be21ddc4ff880d0c2a156c28582c703560a7c404405380a6201c16a8807101a050440540538016161c41140478f2a258c2ee857f1cd6065c10281d30b6a2a0c13981f30aba159c1de813706fd002e00888210016014c023882700b6018c40c85f509a22b0440d89871015018e008804700b6014c4dc8a030e2d016e029800b002217d402d85f6808f014c00580110bea17dc023805b88aa1342023c047104a17dc029801100b6204c22d844f0fc6206400080af101d016e00885f50016014c1af84d080a7014c40c85f5098a204c00588070022208413381b90ad227ec34f8a530fc5014e00588070022208428988130ba2259c09387e2808f0044410800b100e0b840328047001e209c16d82cf101e0c5440640478016201c008882104ce17d42628813008e1f8c01987a90016201c008882104ce1a8c35289ff0ec2192c0cc82f8808f17dc00888210bce1a7c1908bb68017141c2f3800b101e011c33089670fc5011e005880f008e179c33087e31032014c4fa881280a7004441083d30642209456f811f1035011e005880f0bce198434f87e28017141c00580470d42204c00888210ad2174440c87050e72258c58b82fe808f0044410800b0d42204c16a880d104e0bec06c86670ba2206c40c8569008d002e16a880d1b72002c41282190282141c4c0805300f6209a029c35b0022208440983d3019e15fc06d83851031002e6dc88130022208416a880d0bce159419088191016002c28382f500a6209c0e789b11c01014e00889b9046a07ec083403185c62132017c67310c9004601786a9006200442d2808f004a00bc4dc818b00c602ac059895f04b21f92017c01100621fbc059835f00c616943fc802f00a60fe422f85fb00b60ff2029c0110062018c170806505ca042a017c031002200bc2e887f6805f00c4008895f0fca00bc60587f900c602cc297834f07da1fbc3d1833d03e21fa45b9861f0c92095c04587030e721224029403180c600c4170806480631694047802501a6091458a8063018203dc24385a5011e00940698245137202cc29780ab0022206c25e8da30b1200c44af88068063204440d8031101503de031856d015617fc67c40d380c602ac06085ff016611fc2b6878e8183018c2d2808f004a0b3c0bf81f70abe064421340ab816616940478025002200bc40280c10ba2062c19e85f50a7a0ff442380330d5206e40558910818317d403185a5011e009406089b9031611fc0178011100a02cc29e88471b2601942b681b90e16274a060c02f0b4a023c01280630bce0304122888104ea019458a84fb05a10306017891101660044402806306be0fe423f833d07da117c20185fd0bf61c2442383fd0d2e00cc7b240b38492018c2d2808f004a179c1728813081a03da031c0b300c6091c4368063048e02cc46a802f0022169404780250bce17dc4af843f1d22225c06988130182075a069c189094e3bdc0bf8f1107c60e42059c5f701a602cc4af882a8167034c031843f0b4a023c01280f90165034e06985a5011e0094031844b0316004409181250046200a092c1ef1b26030403240d38b4a) (ReplayFast.packedGroup 6 0x1aac01985aa80730f04098400d8ade0032004c68107f2002422b810d0311002634083f900720e241c784b307ca009c07f810f06ba049c340800881ff0fe41f2868101fe0d7409380099162062400f80d3037e002207fc6810a7e2114008892b0bba03fc45881278d02043605f887e81ff06e41f28681002224ac131812680af10cc44c403987f20f940138681002224ac2ee8471021a00e42f787750eee258c4a780570af206741a6813f021e14fc2dd884510fe06e435b826301fe22c209fc457087a200c09f890e821f0e9c72f405788e202d401c8681002224ac08680270bba17bc3bb894f013e27fc3ba896307ca23043ee85a50b82171c29f8255108a06e435c8d251ab62a942b781d103a6122c31f81b50eaa029c2c68803033a115c1a686b6807304341fc83e5004e1a0405a8471003e22c40ec884503720fe400f88b1002224ac2ee88c10fba1ae44ee85ef0ac615bc1a187750eee253c04f80570b8e09542b08aa510fe07340e8803909f6122c401810f1131015e134887f04a2094c15540278d02004449587dd016a11c41258903052207dc27385db003e22c4086803711aa0f94261805703b2172c487884504aa06e42f78b070f02025405386ab10060804013824e85231a041258903002224ac46087dd016a11c414d85db040e2354148833d0bde1ddc4a789ff0806102c1f783f102ee0ffa14dc6810496240c008892b016a11c410388d5067a2754146890e84971a0424e849100d902d605a838f0762092a149c5cf0132071419e8d8e85232354481833d1aa21ddc2f785cf1b1d0a360df802e84f70b8c092424d889a14aa125c6810aed08ee03d832e82ff091411d806881ff088c19680ff09de08841254045831e05fc197827b008a15820a9c22304b102d61d8824c808b054c05a80b700890a2e44b82c702490a2627483970c0a131a024c56f090a012419d83a280cf125c0338abc842709fc0eec183065d064e240803681eb22b434088b080df27240ee86ed00de227c0208213041a14fc12a88ad03261bc2037c00506be27240ee86ed141603d40378a350425064e05d884d0dda0f1416381c107f6064a040c33d000a22bc04085f0850f11141ae42758bbe229c21e83570511081e26186d48363113408580ab01de1bac1a44199817210ba09dc199082504e60fa8256821702e4055841081db02f415040db83ea092a04dc3ad1abd009632c80c8800b00940648011013621a44b380db0bea26e426885430009036e0128a030191026e01280c912ce26e404d886880d709d414340598c2a22c2012c0250fda2c4402c80250fda01ac4178735109a179c44f810b067a22c410383ed15be229a02cc0590e6a0dda02cc73501b62132012c059004a15944c088b080b31cd4426806b105e06f402c88b10a1602b43a187410d7a194c30b84711649016639a884d00d620bc6c9889f015a06f4012843100b2229c5d0806b105e1cd442681bd004a1754145850b110621a439c851902750166035882f004a1cd442684311b2602b40de8099113a1eec6c583430682256414d8869051a1e1428586fd0e721d0c39e870f0cae01643b083db03620ee40b380ed02722a3209dc1bf023f07d412c406b9b72227c0f7802510d201ac3f681fd027622c434f850707a6047a09dc3210d3d01ae6dc889f0e6a213401280ad00d6229c6a3850680d736e444f802502762e0c17382910a0e17dc2bf843f07a601aa148c33d116215942ff866d186104ee6dc889f004a1aa419088b10bee141c09d8425055a07d414888828277004412c802f046a04ea148c735058e213208acdad022a1852143c1a518d503962b487050e821b9419e834f1a8e0a1c0728368851306fc21542878ad20e0a142c22104ad064e0fa8882823304640c9412d823212c2028c11900a1002e096800a850712940054279892a002a0bcc1790015061e0c3800a8303060400541838306002a13bc4ad001502de05b800a84eb12bc00541118222002a139c61d063109a630e846a84cb187426c402f8c6200ba12cc635005d095e319802e849718dc0174249899e00ba123c30d005d0916182802e84770c0c0174235862200ba116c313005d08ae269802e84530bec0174223860200ba110c599005d07ee2c9802e83ef123401741f5861600ba0f9c01d070107c6154812483d3177428e40578992015a0d3c60b034d079e1988644816b115c05a41e391be09aa0ecc27f0cd504ce008813283170044551412f8316032200fc01f03b10226265802e810b200400887fe80c30214155405d85c20492026c2d302490086641829b0a1e2c8c0b4401785a6387400b82d90015005e0ec8001004200bc00b830d03c5005e0ec8001004200bc797839b10c6076400087e7004200bc0f3805d009a1834097819b0efa1acc18d82b713c608a40308c57011215cc00b819f19fe1f1c428408987361864431401783b20e6c43180010fce183402682b7004200bc4f18229025e315c0f3831b0ae60ea404480170509079e034830f12ed01360ec800103ce013402e811105720084187802e83cf0764000805f004200bc18781e38b660ada026c069009a07640008021005e140c62b86f31091076616981c483af2ec40e7c04f0be100b601681ab054a025472c8cdf01b900b63348201005a03720e5c1ab03ea09a2078c4370986))) (q (q (ReplayFast.packedGroup 6 0x18420d402d824a00240b08ce88017018443e4009805e1964005800905a600b4750886280630b4c43180bd023500be11c800b005e032400082db00d900be064800b001200bc01680931c4200dc01888d50dd20b640694031867a04a2017c02d0d3e24aa016c2db0015009e01888b0801721a40058009005e00b4340849f0d760a5404081bf086a0a34013809a80631cd4018402f807221a400482e511621a0401781bf051a096412981f5045a220c03482c9109a00fc309854f0aae15d40f083a909f227ac03f8591041900fe01c82e5116200bc1468555025500be004800b10d200e406482e511621fb4053802f0c262c742708582805f229c3f68681044a11c40958b9f0e061c3c01f8555005d00fe238807307da02d42ef8569096a09242768cf31ba601a4063834d0aa603946c7889f066e00fc03b403981b200b60058869005a06fc08f81ba805b06ec0fa8f6b01a9009e2a7818c80170024032844d001601bc050805f046a198a005c065001200e4013841900160b7c016884c8017010422680ab01a602e408087a50015009e013803980ca00e416f884d00ca00244f58d5680cb032400480651162036416f89f880cb00241728065113e009409140658ada07bc03281490169020658e89c880e7077c05d4065816a177c0fe402581a602dc3744009804a00244174047905e03dc1698064804b0094004c2d90011009600487350049009e22b88a710d22afc56a822d0189009601888b1109a009405a80b1037a1a143c0865f0d7a0292004c027105e00243f282d3105203b409a40278012020401382631a7601b41698001019202ac023868110c602f4361890f0bbe03c40e388d4808f009c00480811a7601b400080c90112035c0238659124e243c2ef807281af0b4c117819b0ad205740f8804e8113000406480ab0372022405e86c301ae196446a40d784c606e434a80f10bbe242a044c2d3045e1a544284027804e03644584027801202043f6808901ae02ac2b6860f0372009c42680bd0d86098445340d78b4a15b40dc80c90d72035c44f894704ea17a206bc56d0d7206e4019833d13a214342ef82930e861d0461e84890d561b941aa822706da1b6437e83de8113047445681b90d6a1d8407d856d03ad020600480b501b2020410a85d11255020616d80b480db08e4401402797621f040fb813910d1002604080e702de02040698177001206c40644009804e115c1f2800909f9009e34081b911aa053c19e802701ae1a0427b80ef011201b20bbc0d9037205bc04088b1124e15a45d881cf02b9035e22080d7121d05be040869f027b036449540e781b2211205ac005115d020616d816f105e07fc04080c901720b84150884c8073034c01c40818ada034c04080e7113e115c1f284fd04f20a0c05a8c6b03f61ae410340e78ada04f44e88869109a177c05b80e68103034c45680810b9a1ad444f84710ec2115c12e83c909f904f60de813d186105be34f82db115d054e1238284805705bc01585f30492054a0b7c22316721a32096cec3025a061c55b416180f608a4194415182fe095a01cc0ab089a02e401c414d8452095a0a1c5b10af2022a054c6170152185201ec451007904fe0c18329065e09142b041318afe0dbc568412d8c5e0444034406184460182087c18700d1042e0c88d9c821309f40bf41058c2e18546d682950259037e32c869f197503560fa82ac817708d415540a3830201a411a814280a304240e48cff046a336a01bc051006e249a028c093020a22c43b780bb120602dc04a80a300a2243c58385ef08e21ddc4a780d515ca235206ac18f00fa115c38680df02a213da051c093032a23043ee848113ca17bc3ba877712c6253c20280a309bd014608288b11cde02ec3b780b7006e08740858441031e179c020870d09be03542f9821f03b601a41f384db00a20ebc1d9842909e900de0498105116209fc01b410b8176240c46a80930ad20522049c5df012621fa082ce6f020900de73780bb120602dc04a88c10fba08cc46a8037067a11ec53e89d707e205dc0a4410585b206ba006cbb1001a281207fc1f7005d01261e5804881e300cc2f786a70f5103762f58237009e1d8412f408b8446095a015c2230659006600c802b1c4100e601c810a805b112405d80410209006600c802b803e0b6405740198dbe03fc46a80290bb63a842f5877d0d661e04355865712a61dfc3ba8845003e200c00c802d0056243c16c8047817a02ac5a0402d87f20d94014402b8052200c20c88d5108a176c2f587750efe1e044a986570d561df435980190892249c1f2802b005a0c8c0aa8161017a02ac09d84f500160534132402d84c62112015c8450052176c2f582e705d221fc44c826308320ae472b81b90f021aac5a281f880331ccc3ca88c10fba05bc08782eb05da006425e84e9072e00ac016826f01b900ae17682eb00521c3c2ed804704e20f6463f868916b6120a00cc02912c623043ee8019008e151a00cc90f05da05bc01488d511821f742ed892701e200ac66f875904de022c685801880570bb417580290bb606dc0f986f90c4600aa087c16f0052235439988c1196e2d0c66189270262243c21b80f10396043c5028095066e276c4b941318052176c53584bd051229a2087c43701e2105419b8a0481ff00a42ed8ea10bd61e0442286df1006) (ReplayFast.packedGroup 6 0x10402683c903fa28fc5a9402d824a0b7c09282e1001600b401780af025d00be4928133120100b601683f900de001401483c3024a0044075808503c62b04748828a805b00fc005402b81da240a005c92b0022249a004c179021d00162a38005005e001401d80090016218c7b182e5059e06e44258829109208a4096400b9eaa0b84163889905be249c015856100e6044455d4009807617740058005001200b40f7804f0f5e213c3f385870bd6217c0f887750f021ddc2ad856f0ac6258c32b894f068a058c6ae8849011615e40fd851d03a2011c42b81590351011e24080a7013e0a02016c005001600ec02382df105217742f7877512c600b4111808b0af2082a016c005001600ec0168047808e20a41588848808f0704023803100c5011e7aa826b0fca09fc163802b0fd500fe00b8924807700140928ce90452053412c8329064e051c2be402b8452054c1958259028e043a00bc6150c2e06940c5400b800a00bc00580050012005c2ee803b005615a47aa885110c6034416782e504aa212c0c18050805700ac0dc803f1ec6218a01fc2e110fe01e4493402b84d600ac7238828805700ac43182e5042500ee00b85dd0bce002c0028009007e16942b48f55087621442f783d30eea1df42c38bb112c61acc41481ab0b6e09541078217039a00ec703817f00ce216201fc005002e013c42f80651091005e00b81ef024a002c0028009007e011c469856916ea099c1e9873d10fa1d840a1403f802200fa023c925007b01e40374017807a16940058047000a049401e801704320b1c01b40178b4a002c00b405184520c9200bc005002e011e421803f89a217d201ec125000a03e4135802b84fe0b7c0ee400b80e215a400586b900a200ac42282e5007e01c40058569008d00ae01f800900e2002c2b485a5000a00ac01e804680170014588800a807b041401e815080e300fc002807100ee01ec0dc807500fe0b94493407f80860194166886680f70144135800500f220aa03bc03f00e200145888925006b010c01a4071800a2c4409f8175124900fe028803f030a01c42b4807680e3001401f802d05be01e442f406580ca088c28b864716d201a201fc051000a01c42b4803f00ef3d54154403f830600fc588887c80e300140c18071007e21ea038c005030601c4111850080e707045d8856d10fd01c61e8800480a31b1c028406b85ca218a033c00504ae09642bc822b03d217cc0e6821e80a3001403e81ef00a209ac15781ef000a27d403882df002d0146002804100fa09fc29f8121149e088427085c2808f06bc0d58bb0802f060c194810903b9001600280471326011c0be8016809b0dec1438374808f0b6400bc01700a21ef2018cbb10ab63d8200bc04d008e00c400281ef002e00e4135856900ce09dc05e85f10eee27fc0b640678192000404e4017808e002401880af002d0136002804d132601344268051808e0a9c018404f838201d2026c005141a011c0048031000a07bc00b827701720664061804d04d6020c2f5877d0d661f1c10d8850809b011c0188009002e09dc05c86130ae615c420b83490172114409d8346808f0014363804d016900c60028047009e0b6c0188214809f00140238a0d05a6044a023c005037621a40fa8b82803701ac53b40058036001441782d31052000416c86cc800b006c417800500121f940238051009e05ac135404f8fca020c027882880a320bc00b804f04d6185430b8dad0ae2328c16c81a4809f15a42f8877713fe0b6405b8bbc808f006c02388428037001400d8051009e019c00082d9019217c413b877701d2186a033c8ad0c2a185c2ad88f30d7211a407f40618372029c53e834109022c040b185f10f021ddc3bf8657129e27fc399815f190604dc275404f84ce08dc2c385690be21d8402785ae80a3006c05a82d9016a000406482d3004f03b4092401b80360b6400280271a0a067c01cc6171b5a18540d2899a804f001401380390c2e18540d2818b043900e600285a50229009e00d82d90372006c0028009004e005c13b80391dae1a2c30987e706f202e40cc8067018625c201cc0170372020c2b487e71762066406180dc804f013400dc005130230c435c80b480272ec46184005803622c416c801b000a22c4070818905a603b44314005800a004c00d8803132e388200dc2db000b00240028027020d004e0098a5f105d004e514806100a20554064800905b6062401c801b002617c43c0895304c60b64191898f0166028a009c92b0372004410e89fb11aa156407e85790026263a01cc039001101be43e801110f5004e0b880c103ea036c15e8ad5002501460308a5f1452018402885f10f021aac13181b903f2073415581f5131d0146514806101920024037812505b60624495801b002208744fd88d508b60b6405b8051054501be1698061905e02d469d88b08073005c026400984720022016c2df109100ae6c086151b5a15d2004c009005a00ac43f8061005a002417280390be6092412c4061801205fc085802d8012018443f8009005a0184415402d9a7600b2032c221011500e603d832a806f0b7c425402d805a00dc01c403f84460ca201bc5d1005a00dc01cc2e5125500de016803702ae1a7c2fa82e50b0201b201bc02d024a00dc42289030d3e01b42c0897d0d32235201bc27b005b0024016802f852e)) (q (ReplayFast.packedGroup 6 0x15a400588d307a600441338db08023003449583f90096003e0318124801b151c00588d31202000400285690afe1c1439c87430e7a258c35587611baa001c13385b106c61ea2005c00d00160052006c005001a06e4000856904ce2e34766400d8096049416f8011001a003c35080f700b9003e0028029016a004400080170036003c16788971e02014c762401d800200142bf87390eba023a00bc05d00210036008801d002e000400280110ad2017458880f713fa37d40068a590bfe03cc3c3878d0f221c3c383873301c63a2a00bc011002e0076170802680370044025805c802f000400880050bfe15a448080f30f1a1cf46a580068023002c008801588aa17da008c13d0017080c005400d858a0a82005c35f0a8e002609281c10132001400085691d8e15fc28589a107b20f3c39c825b0e1e258c3ca8dd5003a084410283bd00120d4425e8d4f00aa174c06640098dae1b741b882dd0c0a1304643400180020874004400180160b940068001063602fc1f440018022002c002810300020b9400d800a8003005400b80011861005e00280110206002c2b684090011005600b801f002a1f9469d800a802b002c0068009003e00541728044803f002c00a800d04fe0b9411d4017802a004401e8800802b00140d185470016001400881030ada005416d81ff1761005600880050206002c2b6800d0012005400b824d0191005e00285db07f205ea00ac009001600341728024801700240058175001a1a040028019021a03d2005c00d0012002c340892501be0364006c00d001205d400a400d801a0b9400b800d002a002400f802102ae00b42a381b902c600142ed85e90eea1e043bb877f12c6195c35589ff0e66007423b8d5d0a1e0cc4015402d82d62112015cd5b17c6143c2b7816903ce334c56e81d1012d008600f8009001a00ac750800501c227f401084fb059a2712010c27f004100ae0048023800a006439a401f802e007c3fb81651005007e0048017052e07aa00bc017001a120400a80050bb617a43bb894f1a32018400f4017801a0b940f68017001a005400486c70a8e01e402182a1090200142ed85e90eee253c04f877512c6007401889ff10d602544ec8c83068620ac43381ad032d007e05385db0bd21e043bb877f0cae253c39989d90686008a00bc009000a0fe400f80150bb600342408993105e17ac3bb894f13fe00c404f8d251ab60f34150400d8012003400b802b005a0a8400a8009063602f441c876303723d8c167888d07d20794762402d80120a840048017017a2962015c017001a005400dc0090192151c05e8ccb1ec5005e002800d0bfe15b400a85db12910036004800d00560a5c00b400d8a8e00b4006800900362fc4004876f002a00142ed85e90eee27fc00c845d07d223042ed85e90eea258c00e87810d561ddc14f89fd03422114113802f00ad00b6004823f0029006e00a8005003200244588bf1005a032413b8a9f0eee27fc01d801a805b001400c88b1001a00b4618401b88de006c285402d80122fc400a80050bb600b4150402f8f2a18240d682f102b633642d3402d8bd21ddc4a78bb10ade02544e48c83032a17a43bb89ff129e1eec44e813708ba2ec4245855b147e303a006c00d0072200a00ac009002a087200bc0af0389005600a82e50022002400b80ed1201005e00b8005002a17fc1a94017801200440254015802a002400581331976005a010c32f064e02a40a2827300be046200ac009043a00340028029006a0f0a006c05b00130024006802f10be1a04035400d80120b94016802f10be218c2a3800900421f9c424800d130207c2006c005003221342a385db0bd61dfc399816308ee1df43ba884f0f5e050401b8609001a064c02485e3002a16140d340158bd61dd40b48373002a1dac1fb808d01222b22006c0050032213413f8851001a14fc0d58e63041d008e0b18481014e1942006c0050032213443185470bb617ac3bb89ff0f02195c4278bb1026e008c006856f0c850086017800500322134010885e805f0b7c004402180f22122004c02d005e15b469c8021005e032c167884b10be20a40048021109100fe193832f030e1652017c021005d00c62b78116805f217c1a28862804709fc00285db0a8e1a042f4877f0e661ddc4ff877512c62ec460e81370ab615bc4288a3f0a7e172c2e183c90af2139463a819c80430b840028019005a008c01080f5024e036449340218a8e001400c802f07d207040028a050bb617ac3bb89ff19ca1e043558021051e200c11887810d7a390c3bb89ff19ca15bc3ba8963003a1aac0e0814b154a342c0e8863a805f07040028a05066e0b1c0f780190bce00bc0c183e900f2118c44a8d6105ea10cc55d890b064a04442f1824300d2234467f8087009900be00285db0bd61ddc4ff8ce50ab6006402c40238a8e09ac002801900461a0445888450cea0fa2011c02d005e09ac00280190382176c01f83e90042018c4228c8d1132002617a8ec300121b3a010c1c107f22ec42f4856f0ac61dd43c0877712c61af44a789ff003a0cd40118803015a0082011c031004500fe002801900ea22c2017c02d0a8e09ac0028019005e0fa40c18596805f001400c81c1116200bc0648277007729dc5d8402f800a1a0441781c10bb62ec42f4855b0eee1dfc4ff87330a1e307419b889f0a7e) (q (ReplayFast.packedGroup 4 0x2a7c3ba877d0e1e258c3ca86b305e232a413681670d3600440d981c303aa39ac294868910b20ee417b4011800a001c000800f96162a7a006c08310a1002e00380830001002600280190002001c2b4884d0382004a003c005000e08f40004007800e001401480b50002002407b800b0bfe0034283801d0f2a309c173831c8017001c00685d10002001c00480f7001a141c34f806d0d52055c00580e5001e243a005c0070012003400588d5001f037c06c400d801203dc0038507000a002c004800701ee003400089b9140e3aec745400d801203dc0058157140e000400480f7000e0f4c28380010ad2033c002400980ba04940038009001a112c32c80070382002c00280010ad2211446a852d1372142c14c890e801b001c092800b000a0004006884511aa0f4c7638506801b003c004c0010016001c09280090472240c42288d50482141c39c89630019002609280070016001401480b50002002400883d31d8e141c41c824114362baa008c83310da05046744009800e001401480b5000204942b4800907a63b1c28388391056090439e87610b6e095401f400d800a001c0008b1716dd002600580071066002428340078002002c008800704ce0054092800d132e234c40080330cc900561708011801a24ac0088658801f0fe400740118002) (ReplayFast.packedGroup 3 0x7000a176c2f4877713fe151c0028003000e00040a581308007000c00280070bb617a42a3877d0d661ddc4ff877512c6000400285690411000e00680090016000c00080070ad227f40078e87053e06ac009829f035627f400840139762160a008cbb10a521c9a007c07d0ec9002e01180098012002c4318011001e196442b4011800215a400280070bb605cc2f7400f8002001400385690bb60522004c009001b00040dc8005001e001a004c00b1052001400c884d00121a4c42440098002001411e8001000e00340048001000a001c2ed856900161ebc42788291092050403e884b0fce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2222217 : (runProg 6 (evenMask 217) (s2222217,get4 s2222217 0) p2222217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h22 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2222217 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3957,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z996 u28 28) u52 52),Z2135,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z366 71),(R Z4049 u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1227,Z2342,Z3434⟩,⟨⟨Z594,Z4137,Z594,Z594⟩,Z1586,(R u121 (R u113 Z2529 113) 121),Z3703⟩,⟨Z795,(R u37 Z1880 37),Z2813,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3976,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u22 Z1030 22),(R Z2194 u44 44),Z3229⟩,⟨⟨Z450,Z4068,Z450,Z450⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2368,Z3508⟩,⟨⟨Z674,Z4160,Z674,Z674⟩,(R u30 Z1620 30),(R Z2619 u52 52),Z3746⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),Z2856,Z3886⟩⟩,⟨⟨⟨Z187,Z3995,Z187,Z187⟩,Z1151,Z2256,Z3321⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4099,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u30 (R u22 Z1502 22) 30),Z2392,Z3610⟩,⟨(R u71 Z733 71),(R u50 Z1729 50),Z2693,Z3782⟩,⟨(R u50 (R u22 Z882 22) 50),(R u101 (R u71 Z1988 71) 101),(R Z2906 u128 128),Z3916⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4031,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1191,Z2275,Z3372⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,(R u30 (R u22 Z1518 22) 30),Z2444,Z3653⟩,⟨Z770,Z1819,(R u50 Z2758 50),Z3828⟩,⟨Z952,Z2048,(R u57 Z3010 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3962,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1009,(R Z2142 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R Z1234 u86 86),Z2346,Z3458⟩,⟨⟨(R Z598 u92 92),Z4142,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1591,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3712⟩,⟨Z800,(R u101 Z1892 101),Z2824,Z3874⟩⟩,⟨⟨⟨Z155,Z3981,Z155,Z155⟩,Z1067,Z2214,(R Z3234 u64 64)⟩,⟨⟨Z454,Z4072,Z454,Z454⟩,(R (R Z1388 u89 89) u92 92),Z2372,Z3514⟩,⟨⟨(R Z699 u94 94),Z4164,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2630,Z3757⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1934 101),Z2863,Z3898⟩⟩,⟨⟨⟨(R u22 Z267 22),(R Z4017 u27 27),(R u22 Z267 22),(R u22 Z267 22)⟩,(R u71 Z1165 71),Z2260,Z3327⟩,⟨⟨Z494,Z4105,Z494,Z494⟩,(R u30 Z1506 30),Z2409,Z3616⟩,⟨(R u71 Z742 71),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2700,Z3787⟩,⟨(R (R (R Z913 u66 66) u86 86) u114 114),Z2011,(R Z2910 u128 128),Z3921⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4035 u27 27),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u22 Z1196 22),(R u101 Z2304 101),Z3385⟩,⟨⟨(R Z567 u28 28),Z4124,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1557,(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨Z774,(R (R Z1842 u44 44) u52 52),(R u50 (R u22 Z2766 22) 50),Z3832⟩,⟨Z964,Z2056,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z3943 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3966,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,(R Z2165 u105 105),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z402 1),Z4058,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1253 57),Z2356,Z3475⟩,⟨⟨Z628,Z4146,Z628,Z628⟩,Z1597,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3718⟩,⟨Z804,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2833,Z3878⟩⟩,⟨⟨⟨Z160,Z3985,Z160,Z160⟩,(R u30 (R u22 Z1091 22) 30),(R (R Z2220 u105 105) u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,(R (R Z1392 u92 92) u123 123),Z2377,Z3536⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1666 1) 37),Z2679,Z3761⟩,⟨(R u50 Z868 50),(R u101 Z1939 101),(R Z2882 u52 52),Z3904⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4022,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u71 Z1174 71),Z2264,Z3335⟩,⟨⟨(R Z519 u27 27),Z4110,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u30 Z1510 30),Z2420,Z3620⟩,⟨(R u71 Z749 71),Z1787,(R u113 (R u101 Z2732 101) 113),Z3801⟩,⟨Z921,Z2026,(R u57 Z2922 57),Z3925⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4040 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1200,Z2329,Z3403⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4128,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1569,Z2468,Z3666⟩,⟨Z778,Z1865,Z2781,Z3840⟩,⟨Z973,(R u57 Z2074 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3971,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,Z2170,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z443,Z4063,Z443,Z443⟩,(R u30 Z1305 30),Z2362,Z3500⟩,⟨⟨Z652,Z4151,Z652,Z652⟩,Z1605,Z2614,Z3724⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),Z2841,Z3882⟩⟩,⟨⟨⟨Z164,Z3990,Z164,Z164⟩,(R u7 Z1139 7),Z2252,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2385,Z3568⟩,⟨(R u7 Z714 7),Z1723,Z2683,Z3775⟩,⟨(R u50 (R u22 Z877 22) 50),(R u37 (R u7 Z1962 7) 37),Z2886,Z3908⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4026,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u22 Z1184 22),Z2268,Z3351⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,(R u30 (R u22 Z1514 22) 30),Z2434,Z3645⟩,⟨Z764,(R Z1813 u97 97),(R u113 (R u101 Z2745 101) 113),Z3824⟩,⟨(R Z943 u27 27),Z2031,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3933⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4045 u27 27),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1215,Z2335,Z3427⟩,⟨⟨Z577,Z4132,Z577,Z577⟩,Z1582,(R Z2485 u128 128),Z3689⟩,⟨Z787,Z1869,Z2806,Z3860⟩,⟨(R (R Z992 u28 28) u52 52),Z2117,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z997,(R (R Z2138 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z367 71),Z4050,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1228,Z2343,Z3436⟩,⟨⟨(R Z595 u92 92),Z4138,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1588,(R u121 (R u113 Z2532 113) 121),Z3707⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),Z2815,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3977,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u22 Z1032 22),(R Z2195 u44 44),Z3231⟩,⟨⟨Z451,Z4069,Z451,Z451⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2369,Z3509⟩,⟨⟨Z679,Z4161,Z679,Z679⟩,(R (R Z1631 u28 28) u64 64),(R u113 Z2621 113),Z3752⟩,⟨(R u113 (R u65 Z847 65) 113),Z1931,Z2858,Z3895⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3996,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1158 71),Z2257,Z3322⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4101,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u30 Z1503 30),Z2394,Z3613⟩,⟨(R u71 Z736 71),(R u50 Z1732 50),(R Z2694 u114 114),Z3783⟩,⟨(R u50 (R u22 Z883 22) 50),(R u101 (R u71 Z1997 71) 101),(R Z2907 u128 128),Z3918⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4032,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u22 Z1193 22),Z2276,Z3380⟩,⟨⟨Z547,Z4119,Z547,Z547⟩,(R u30 Z1519 30),Z2450,Z3654⟩,⟨Z771,Z1825,(R u50 (R u22 Z2760 22) 50),Z3829⟩,⟨Z954,Z2051,(R u57 Z3011 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3963 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1012,(R (R Z2143 u44 44) u58 58),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z389 1),Z4055,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1242 57),Z2348,Z3469⟩,⟨⟨Z599,Z4143,Z599,Z599⟩,Z1592,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3713⟩,⟨Z801,(R u101 Z1895 101),Z2829,Z3875⟩⟩,⟨⟨⟨Z156,(R Z3982 u27 27),Z156,Z156⟩,(R (R Z1072 u69 69) u86 86),(R (R Z2217 u105 105) u123 123),(R Z3235 u64 64)⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2373,Z3515⟩,⟨⟨Z700,Z4165,Z700,Z700⟩,(R (R Z1656 u94 94) u128 128),(R u113 Z2636 113),Z3758⟩,⟨Z864,(R u101 Z1936 101),Z2869,Z3899⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4018,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1167 71),Z2261,Z3328⟩,⟨⟨Z497,Z4106,Z497,Z497⟩,(R u30 Z1507 30),Z2411,Z3617⟩,⟨(R u71 Z745 71),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u37 Z2703 37),Z3789⟩,⟨(R (R (R Z915 u66 66) u86 86) u114 114),Z2022,(R Z2911 u128 128),Z3922⟩⟩,⟨⟨⟨Z334,(R Z4036 u27 27),Z334,Z334⟩,(R u22 Z1197 22),(R u101 Z2311 101),Z3386⟩,⟨⟨(R Z568 u44 44),Z4125,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1562,(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨Z775,(R (R Z1843 u44 44) u52 52),(R u22 Z2768 22),Z3833⟩,⟨Z966,Z2057,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3968,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1020 u92 92),(R (R Z2166 u105 105) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z410,Z4060,Z410,Z410⟩,(R u57 Z1254 57),Z2358,Z3477⟩,⟨⟨Z635,Z4148,Z635,Z635⟩,Z1598,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3719⟩,⟨Z806,Z1905,Z2834,Z3879⟩⟩,⟨⟨⟨Z161,Z3987,Z161,Z161⟩,(R u30 (R u22 Z1094 22) 30),(R (R Z2222 u105 105) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z460,Z4078,Z460,Z460⟩,(R (R Z1393 u89 89) u123 123),Z2380,Z3560⟩,⟨Z705,(R u37 (R u1 Z1672 1) 37),Z2680,Z3762⟩,⟨(R u50 (R u22 Z871 22) 50),(R u101 Z1940 101),(R Z2883 u64 64),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4023,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1175 71),Z2265,Z3337⟩,⟨⟨Z525,Z4111,Z525,Z525⟩,(R u30 (R u22 Z1511 22) 30),Z2427,Z3632⟩,⟨(R u71 Z751 71),Z1788,(R u101 Z2736 101),Z3803⟩,⟨Z924,Z2028,(R u57 Z2924 57),Z3926⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4041 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1201,Z2330,Z3413⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4129,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1574 u27 27),(R Z2482 u128 128),Z3670⟩,⟨Z779,Z1866,Z2793,Z3854⟩,⟨Z976,(R u57 Z2076 57),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u22 Z1024 22),Z2188,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z444,Z4064,Z444,Z444⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3501⟩,⟨⟨(R u30 Z664 30),Z4152,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1606,(R (R Z2615 u49 49) u52 52),Z3733⟩,⟨(R u1 Z825 1),(R u37 Z1909 37),Z2843,Z3883⟩⟩,⟨⟨⟨Z184,Z3991,Z184,Z184⟩,(R u7 Z1146 7),Z2253,Z3317⟩,⟨⟨Z482,Z4089,Z482,Z482⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2386,Z3569⟩,⟨(R u7 Z722 7),(R u50 Z1724 50),Z2690,Z3776⟩,⟨Z878,(R u37 (R u7 Z1971 7) 37),Z2892,Z3909⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4027,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u22 Z1186 22),Z2269,Z3352⟩,⟨⟨(R Z540 u73 73),Z4115,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u30 (R u22 Z1515 22) 30),Z2435,Z3647⟩,⟨Z765,(R Z1814 u97 97),Z2753,Z3825⟩,⟨Z944,Z2033,(R u57 Z3000 57),Z3934⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4046 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1217,Z2336,Z3430⟩,⟨⟨Z579,Z4133,Z579,Z579⟩,Z1583,(R Z2486 u128 128),Z3690⟩,⟨Z790,Z1870,Z2807,Z3861⟩,⟨(R Z993 u52 52),Z2122,(R (R (R Z3103 u92 92) u123 123) u128 128),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3959,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z999,(R (R Z2140 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z368 71),Z4051,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1230 u86 86),Z2344,Z3437⟩,⟨⟨(R Z596 u92 92),Z4139,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1589,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3708⟩,⟨Z797,(R u101 Z1889 101),Z2817,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3978,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,Z2203,(R Z3232 u64 64)⟩,⟨⟨Z452,Z4070,Z452,Z452⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2370,Z3510⟩,⟨⟨Z685,Z4162,Z685,Z685⟩,(R (R Z1653 u92 92) u94 94),Z2626,Z3754⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),Z2859,Z3896⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3997,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1161 71),Z2258,Z3324⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4103,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u30 Z1504 30),Z2401,Z3614⟩,⟨(R u71 Z739 71),Z1734,(R Z2695 u114 114),Z3784⟩,⟨(R u50 Z884 50),(R u101 (R u71 Z1999 71) 101),Z2908,Z3919⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4033,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u22 Z1194 22),(R u37 Z2278 37),Z3382⟩,⟨⟨Z548,Z4122,Z548,Z548⟩,(R u30 (R u22 Z1520 22) 30),(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨Z772,Z1831,(R u50 Z2764 50),Z3830⟩,⟨Z958,Z2054,(R u57 Z3013 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3964,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1017 u92 92),Z2156,(R u57 Z3124 57)⟩,⟨⟨(R u1 Z396 1),Z4056,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1244 57),Z2353,Z3470⟩,⟨⟨Z605,Z4144,Z605,Z605⟩,Z1594,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3715⟩,⟨Z802,(R u101 Z1896 101),Z2830,Z3876⟩⟩,⟨⟨⟨Z158,Z3983,Z158,Z158⟩,(R u30 (R u22 Z1087 22) 30),(R Z2218 u105 105),(R Z3236 u64 64)⟩,⟨⟨Z456,Z4075,Z456,Z456⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2374,Z3528⟩,⟨⟨(R Z701 u94 94),Z4166,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1657 u92 92) u128 128),(R Z2645 u123 123),Z3759⟩,⟨(R u22 Z865 22),(R u101 Z1937 101),(R (R Z2880 u52 52) u64 64),Z3900⟩⟩,⟨⟨⟨Z288,Z4019,Z288,Z288⟩,(R u71 Z1171 71),Z2262,Z3331⟩,⟨⟨Z500,Z4107,Z500,Z500⟩,(R u30 (R u22 Z1508 22) 30),Z2414,Z3618⟩,⟨(R u71 Z746 71),Z1765,(R Z2722 u49 49),Z3791⟩,⟨Z917,Z2023,(R u57 Z2919 57),Z3923⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4038 u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u22 Z1198 22),(R u101 Z2317 101),Z3388⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4126,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1563,Z2462,Z3663⟩,⟨Z776,(R (R Z1844 u44 44) u52 52),(R u50 (R u22 Z2771 22) 50),Z3835⟩,⟨Z969,(R u57 Z2067 57),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨Z61,Z3969,Z61,Z61⟩,(R Z1021 u92 92),(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z440,Z4061,Z440,Z440⟩,(R Z1256 u27 27),Z2359,Z3483⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4149,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1603,Z2594,Z3721⟩,⟨Z811,(R u37 Z1906 37),Z2837,Z3880⟩⟩,⟨⟨⟨Z162,Z3988,Z162,Z162⟩,(R u22 Z1099 22),Z2250,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z465,Z4082,Z465,Z465⟩,Z1447,Z2382,Z3563⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),Z2681,Z3763⟩,⟨(R u50 Z873 50),(R u101 Z1941 101),(R (R Z2884 u52 52) u64 64),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4024,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,Z2266,Z3338⟩,⟨⟨Z526,Z4112,Z526,Z526⟩,(R u30 Z1512 30),Z2430,Z3635⟩,⟨Z758,Z1791,(R u113 (R u101 Z2738 101) 113),Z3820⟩,⟨(R Z938 u27 27),Z2029,(R u57 Z2925 57),Z3930⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4042 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1202,Z2332,Z3424⟩,⟨⟨Z574,Z4130,Z574,Z574⟩,Z1580,Z2483,Z3672⟩,⟨Z780,Z1867,(R (R Z2802 u86 86) u114 114),Z3858⟩,⟨Z982,(R u57 Z2080 57),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u22 Z1025 22),(R Z2191 u44 44),Z3211⟩,⟨⟨Z446,Z4065,Z446,Z446⟩,(R (R (R Z1335 u89 89) u92 92) u94 94),Z2366,Z3505⟩,⟨⟨(R u30 Z668 30),Z4158,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u30 Z1608 30),(R (R Z2616 u49 49) u52 52),Z3742⟩,⟨(R Z833 u49 49),(R u37 Z1910 37),Z2850,Z3884⟩⟩,⟨⟨⟨Z185,Z3992,Z185,Z185⟩,(R u7 Z1148 7),Z2254,Z3318⟩,⟨⟨Z485,Z4093,Z485,Z485⟩,(R (R Z1499 u89 89) u125 125),Z2388,Z3570⟩,⟨(R u7 Z723 7),(R u50 Z1726 50),Z2691,Z3778⟩,⟨(R u50 Z879 50),(R u37 (R u7 Z1973 7) 37),Z2898,Z3910⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4029,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,Z2270,Z3357⟩,⟨⟨(R Z541 u73 73),Z4116,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u30 Z1516 30),Z2437,Z3651⟩,⟨Z768,(R Z1817 u97 97),(R u50 Z2754 50),Z3826⟩,⟨Z945,Z2034,(R u57 Z3001 57),Z3935⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4047 u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1225,Z2340,Z3432⟩,⟨⟨Z581,Z4135,Z581,Z581⟩,Z1584,(R Z2487 u128 128),Z3691⟩,⟨Z791,(R u37 Z1873 37),Z2808,Z3862⟩,⟨(R (R Z994 u28 28) u52 52),Z2124,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3960,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1006,(R (R Z2141 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z370 71),Z4053,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1231 u86 86),Z2345,Z3439⟩,⟨⟨(R Z597 u92 92),Z4140,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1590,(R u50 Z2560 50),Z3710⟩,⟨Z798,(R u101 Z1891 101),Z2821,Z3873⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,Z1060,Z2205,(R Z3233 u64 64)⟩,⟨⟨Z453,Z4071,Z453,Z453⟩,Z1384,Z2371,Z3512⟩,⟨⟨Z696,Z4163,Z696,Z696⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2627,Z3756⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1933 101),Z2862,Z3897⟩⟩,⟨⟨⟨(R u22 Z264 22),Z3998,(R u22 Z264 22),(R u22 Z264 22)⟩,(R u71 Z1163 71),Z2259,Z3325⟩,⟨⟨Z493,Z4104,Z493,Z493⟩,(R u30 (R u22 Z1505 22) 30),Z2404,Z3615⟩,⟨(R u71 Z740 71),Z1749,(R Z2696 u114 114),Z3786⟩,⟨Z892,(R u101 (R u71 Z2000 71) 101),(R Z2909 u128 128),Z3920⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4034 u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u22 Z1195 22),Z2299,Z3384⟩,⟨⟨Z557,Z4123,Z557,Z557⟩,Z1553,(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨Z773,(R (R Z1839 u44 44) u52 52),(R u50 Z2765 50),Z3831⟩,⟨Z961,Z2055,Z3052,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3965,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1018 u92 92),(R (R Z2164 u105 105) u122 122),Z3158⟩,⟨⟨(R u1 Z401 1),Z4057,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 Z1245 57),Z2354,Z3471⟩,⟨⟨Z609,Z4145,Z609,Z609⟩,Z1595,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3716⟩,⟨Z803,(R u101 Z1901 101),Z2832,Z3877⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,(R u30 (R u22 Z1090 22) 30),(R (R Z2219 u105 105) u123 123),Z3237⟩,⟨⟨Z458,Z4076,Z458,Z458⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2375,Z3534⟩,⟨⟨(R Z702 u94 94),Z4167,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2678,Z3760⟩,⟨Z866,(R u101 Z1938 101),(R (R Z2881 u52 52) u64 64),Z3903⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4020,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,(R u71 Z1172 71),Z2263,Z3333⟩,⟨⟨(R Z514 u27 27),Z4109,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u30 (R u22 Z1509 22) 30),Z2418,Z3619⟩,⟨(R u71 Z748 71),Z1773,(R u101 Z2729 101),Z3792⟩,⟨Z918,Z2025,(R u57 Z2921 57),Z3924⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4039 u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1199,(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4127,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1568,Z2465,Z3665⟩,⟨Z777,Z1861,(R u50 (R u22 Z2772 22) 50),Z3837⟩,⟨Z970,(R u57 Z2070 57),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1022 u92 92),(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z441,Z4062,Z441,Z441⟩,Z1288,Z2361,Z3486⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4150,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1604,Z2613,Z3722⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),Z2839,Z3881⟩⟩,⟨⟨⟨Z163,Z3989,Z163,Z163⟩,(R u7 Z1137 7),Z2251,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z478,Z4085,Z478,Z478⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2383,Z3564⟩,⟨(R u7 Z713 7),Z1712,Z2682,Z3764⟩,⟨(R u22 Z875 22),Z1958,(R (R Z2885 u52 52) u64 64),Z3907⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4025,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u22 Z1183 22),Z2267,Z3339⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,(R u30 Z1513 30),Z2432,Z3644⟩,⟨Z761,Z1799,(R u101 Z2742 101),Z3823⟩,⟨(R Z942 u27 27),Z2030,(R u57 Z2928 57),Z3932⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4043 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1213,Z2333,Z3425⟩,⟨⟨Z576,Z4131,Z576,Z576⟩,Z1581,(R Z2484 u128 128),Z3675⟩,⟨Z785,Z1868,(R (R Z2804 u86 86) u114 114),Z3859⟩,⟨(R Z991 u28 28),Z2086,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3975,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u22 Z1028 22),(R Z2193 u44 44),Z3225⟩,⟨⟨Z447,Z4067,Z447,Z447⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2367,Z3506⟩,⟨⟨(R u30 Z671 30),Z4159,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1609 30),(R (R Z2618 u49 49) u52 52),Z3743⟩,⟨(R u65 Z840 65),(R u37 Z1911 37),Z2855,Z3885⟩⟩,⟨⟨⟨Z186,Z3994,Z186,Z186⟩,(R u7 Z1149 7),Z2255,Z3319⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4097,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u30 Z1501 30),Z2389,Z3608⟩,⟨(R u7 Z725 7),(R u50 Z1728 50),Z2692,Z3780⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1974 7) 37),Z2904,Z3913⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4030,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1189,Z2271,Z3359⟩,⟨⟨(R Z545 u73 73),Z4117,(R Z545 u73 73),(R Z545 u73 73)⟩,(R u30 (R u22 Z1517 22) 30),Z2439,Z3652⟩,⟨Z769,Z1818,(R u22 Z2757 22),Z3827⟩,⟨Z948,Z2035,(R u57 Z3002 57),Z3936⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4048 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1226,Z2341,Z3433⟩,⟨⟨(R Z593 u92 92),Z4136,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1585,(R u121 (R u113 Z2525 113) 121),Z3696⟩,⟨Z794,(R u37 Z1879 37),Z2811,Z3863⟩,⟨(R (R Z995 u28 28) u52 52),Z2126,(R u57 Z3106 57),Z3956⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2222217 ok2222217)
