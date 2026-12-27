import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2202732 : Store4 := (node (node (node (node (node (lf 155653) (lf 140200551866527) (lf 16980598971) (lf 155653)) (node (lf 120957017735308) (lf 712787) (lf 3309873) (lf 120957017735308)) (node (lf 468400752277372936) (lf 53332622835744) (lf 138553766936676) (lf 468400752277372936)) (node (lf 34638307680295) (lf 68726792478765) (lf 34638307680295) (lf 34638307680295))) (node (node (lf 1207006482650996740) (lf 6778626117) (lf 69827176546366) (lf 1207006482650996740)) (node (lf 4362346527) (lf 9076798002144061571270) (lf 3211601) (lf 4362346527)) (node (lf 59927477755949) (lf 468429893160960036) (lf 59927477755949) (lf 59927477755949)) (node (lf 16711622839) (lf 1135037413527748780) (lf 16711622839) (lf 16711622839))) (node (node (lf 14026940557) (lf 1646665) (lf 16711950529) (lf 14026940557)) (node (lf 1859751) (lf 14698569883) (lf 3219847) (lf 1859751)) (node (lf 7449600047) (lf 9076870068535266164902) (lf 7449600047) (lf 7449600047)) (node (lf 68723839311931) (lf 2056439) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 12215107735) (lf 6241755205) (lf 3211535) (lf 12215107735)) (node (lf 15369347237) (lf 69825498701915) (lf 1490998) (lf 15369347237)) (node (lf 35737416572945) (lf 136904835899593) (lf 35737416572945) (lf 35737416572945)) (node (lf 69823216705591) (lf 16577650871) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 4630585349) (lf 35738356260913) (lf 16846250171) (lf 4630585349)) (node (lf 2080595991) (lf 14631485651) (lf 3350935) (lf 2080595991)) (node (lf 128105521160359) (lf 6913040483) (lf 2031736) (lf 128105521160359)) (node (lf 34088551858198) (lf 68726792233005) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 385041) (lf 13691846853) (lf 17114718399) (lf 385041)) (node (lf 6510092321) (lf 9076798002144061472918) (lf 3277149) (lf 6510092321)) (node (lf 3984766962290204688396) (lf 1044961022799544484) (lf 3984766962290204688396) (lf 3984766962290204688396)) (node (lf 1116998273120780456) (lf 69826438291503) (lf 1116998273120780456) (lf 1116998273120780456))) (node (node (lf 7674638256168252833928) (lf 468418346611163144) (lf 139654621561024) (lf 7674638256168252833928)) (node (lf 24741763391493) (lf 68725987057755) (lf 100067101294636) (lf 24741763391493)) (node (lf 12819226795) (lf 57731273498665) (lf 12819226795) (lf 12819226795)) (node (lf 1564735) (lf 2056403) (lf 1564735) (lf 1564735))) (node (node (lf 262166) (lf 15906480325) (lf 3326223) (lf 262166)) (node (lf 56628540153895) (lf 69825364418591) (lf 138550948364346) (lf 56628540153895)) (node (lf 106114751783085) (lf 7449976939) (lf 106114751783085) (lf 106114751783085)) (node (lf 69823216672799) (lf 8523849851) (lf 69823216672799) (lf 69823216672799)))) (node (node (node (lf 2751537157) (lf 35738289143840) (lf 68727664902236) (lf 2751537157)) (node (lf 6375858207) (lf 671812) (lf 3227975) (lf 6375858207)) (node (lf 102816082665643) (lf 1876195) (lf 139654889193596) (lf 102816082665643)) (node (lf 135802505339063) (lf 139104127639725) (lf 135802505339063) (lf 135802505339063))) (node (node (lf 1187857) (lf 56630687899719) (lf 17114833121) (lf 1187857)) (node (lf 15100813471) (lf 136903762043081) (lf 3342687) (lf 15100813471)) (node (lf 1062946280693858444) (lf 495453140528414790) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 4501275802401721630746) (lf 139654017663150) (lf 4501275802401721630746) (lf 4501275802401721630746))) (node (node (lf 1237015) (lf 876635) (lf 3252619) (lf 1237015)) (node (lf 11611218085) (lf 8389369933) (lf 123156845821996) (lf 11611218085)) (node (lf 16040583343) (lf 66527500738601) (lf 16040583343) (lf 16040583343)) (node (lf 69823350956091) (lf 16712130791) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1269787) (lf 8707854109071898083468) (lf 3244315) (lf 1269787)) (node (lf 15503532199) (lf 123710025195735) (lf 1753174) (lf 15503532199)) (node (lf 864788446912512144) (lf 4501501009324950700074) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 106115691405487) (lf 8523833451) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 4899282953) (lf 869299194036617376) (lf 139105000063196) (lf 4899282953)) (node (lf 12819095707) (lf 51682885648454) (lf 3260747) (lf 12819095707)) (node (lf 1417261) (lf 55531981545509) (lf 1417261) (lf 1417261)) (node (lf 1107986675685179542) (lf 139104127393965) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 5435957257) (lf 127008023060679) (lf 17114603713) (lf 5435957257)) (node (lf 1368229) (lf 1794139) (lf 3285391) (lf 1368229)) (node (lf 7449485359) (lf 9076870068535266394310) (lf 7449485359) (lf 7449485359)) (node (lf 137451705688234) (lf 811091) (lf 137451705688234) (lf 137451705688234))) (node (node (lf 3691241495) (lf 1925339) (lf 3211529) (lf 3691241495)) (node (lf 15369347237) (lf 15101305037) (lf 138550008840236) (lf 15369347237)) (node (lf 35737416622121) (lf 128108608659657) (lf 35737416622121) (lf 35737416622121)) (node (lf 69823350956079) (lf 17114783959) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1319067) (lf 1513262256791060496) (lf 3211559) (lf 1319067)) (node (lf 1384489) (lf 53332690051153) (lf 1835104) (lf 1384489)) (node (lf 3959840787) (lf 9224444023324234498218) (lf 3959840787) (lf 3959840787)) (node (lf 105015911309487) (lf 8255135803) (lf 105015911309487) (lf 105015911309487))))) (node (node (node (node (lf 17314234372) (lf 140200551833775) (lf 17114816747) (lf 17314234372)) (node (lf 2214846487) (lf 745555) (lf 3178813) (lf 2214846487)) (node (lf 468400752277356552) (lf 53332488618016) (lf 1884262) (lf 468400752277356552)) (node (lf 30239992635415) (lf 68726792429645) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 11611021453) (lf 5167947781) (lf 69827176415294) (lf 11611021453)) (node (lf 6509830175) (lf 8191327264458147414166) (lf 3244369) (lf 6509830175)) (node (lf 59927477723173) (lf 486445941139210276) (lf 59927477723173) (lf 59927477723173)) (node (lf 12953526441) (lf 1957999) (lf 12953526441) (lf 12953526441))) (node (node (lf 11879456905) (lf 40136939708425) (lf 139654890193120) (lf 11879456905)) (node (lf 1859755) (lf 9224371956933029675162) (lf 1376296) (lf 1859755)) (node (lf 4058562945784431853606) (lf 9076870067985174806694) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 68723570860077) (lf 2023651) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 14362591383) (lf 7315497029) (lf 3244303) (lf 14362591383)) (node (lf 1368103) (lf 53332690034719) (lf 138550679928886) (lf 1368103)) (node (lf 11215841098488869093392) (lf 128108474212521) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69823216705583) (lf 2039929) (lf 69823216705583) (lf 69823216705583)))) (node (node (node (lf 2483134469) (lf 35738356260897) (lf 16846119099) (lf 2483134469)) (node (lf 6375596059) (lf 6241804357) (lf 3178821) (lf 6375596059)) (node (lf 128105521225897) (lf 7181475939) (lf 2064508) (lf 128105521225897)) (node (lf 30239925518358) (lf 13429720636300764741676) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 148437157003280) (lf 15302459589) (lf 17114587327) (lf 148437157003280)) (node (lf 53330676293649) (lf 9076798001593970114710) (lf 3211615) (lf 53330676293649)) (node (lf 130303739076749) (lf 1062975421309026468) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531963) (lf 1648378493627318318) (lf 1531963) (lf 1531963))) (node (node (lf 1812127763) (lf 468418346611146760) (lf 3195139) (lf 1812127763)) (node (lf 55528357437477) (lf 8389369947) (lf 102266124582956) (lf 55528357437477)) (node (lf 16040452267) (lf 66527500754985) (lf 16040452267) (lf 16040452267)) (node (lf 35738356244535) (lf 1859795) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 180232) (lf 13758931085) (lf 3211543) (lf 180232)) (node (lf 56628540203047) (lf 12913153249393756520478) (lf 139650460008506) (lf 56628540203047)) (node (lf 97318390276241) (lf 7315742819) (lf 97318390276241) (lf 97318390276241)) (node (lf 96114251527134608856825886) (lf 8389615723) (lf 96114251527134608856825886) (lf 96114251527134608856825886)))) (node (node (node (lf 4899020805) (lf 35738289045536) (lf 68727664902204) (lf 4899020805)) (node (lf 3468267126628559306774) (lf 6174687300) (lf 3342663) (lf 3468267126628559306774)) (node (lf 12550774955) (lf 1892579) (lf 12550774955) (lf 12550774955)) (node (lf 855785096552431766) (lf 139104127590605) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1140957193) (lf 179226167279687) (lf 17114833089) (lf 1140957193)) (node (lf 12953329809) (lf 136904298930377) (lf 3195235) (lf 12953329809)) (node (lf 1433647) (lf 495453140528414758) (lf 1433647) (lf 1433647)) (node (lf 4501284809600976371738) (lf 1007715) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 2080563219) (lf 181426532859980) (lf 3285391) (lf 2080563219)) (node (lf 1384613) (lf 12839492374438441861196) (lf 125355869110316) (lf 1384613)) (node (lf 1450033) (lf 57731139051561) (lf 1450033) (lf 1450033)) (node (lf 35738356211759) (lf 16712130775) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 1270064574955216914) (lf 1712209) (lf 3277083) (lf 1270064574955216914)) (node (lf 15503646887) (lf 140202833862871) (lf 138552827412566) (lf 15503646887)) (node (lf 864788446778294416) (lf 16040960235) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 106115691405471) (lf 8523833435) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 9740205152083120300036) (lf 1613893) (lf 2089087) (lf 9740205152083120300036)) (node (lf 12819095703) (lf 51682885648406) (lf 3293515) (lf 12819095703)) (node (lf 59926403964965) (lf 59930162274341) (lf 59926403964965) (lf 59926403964965)) (node (lf 1107989974220062870) (lf 1135037413930598572) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 3288604689) (lf 14362935495) (lf 16980582625) (lf 3288604689)) (node (lf 1400997) (lf 6376104027) (lf 3309935) (lf 1400997)) (node (lf 7449468971) (lf 9076870068535266394278) (lf 7449468971) (lf 7449468971)) (node (lf 137451705688218) (lf 811059) (lf 137451705688218) (lf 137451705688218))) (node (node (lf 5838725143) (lf 15705260236) (lf 3178765) (lf 5838725143)) (node (lf 1876133) (lf 16980386013) (lf 139649520484396) (lf 1876133)) (node (lf 35737416605737) (lf 128108608659625) (lf 35737416605737) (lf 35737416605737)) (node (lf 69823350956063) (lf 17114783927) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 1269901) (lf 123709085556881) (lf 3227943) (lf 1269901)) (node (lf 22542605918217) (lf 53332690051105) (lf 138553498501216) (lf 22542605918217)) (node (lf 1515685) (lf 1941613) (lf 1515685) (lf 1515685)) (node (lf 105015911309471) (lf 17114833147) (lf 105015911309471) (lf 105015911309471))))) (node (node (node (node (lf 872488965) (lf 9371810785588483047582) (lf 17114816731) (lf 872488965)) (node (lf 4228128799) (lf 679955) (lf 3211583) (lf 4228128799)) (node (lf 101716705222823) (lf 8302034753247350751392) (lf 138553901154406) (lf 101716705222823)) (node (lf 34638307581975) (lf 68726792429613) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 13758505101) (lf 6778560517) (lf 572024230268092478) (lf 13758505101)) (node (lf 4362346513) (lf 9076798002144061571222) (lf 3342673) (lf 4362346513)) (node (lf 3984766962290204688420) (lf 1062977070778040516) (lf 3984766962290204688420) (lf 3984766962290204688420)) (node (lf 16711688377) (lf 69826438324327) (lf 16711688377) (lf 16711688377))) (node (node (lf 11879587985) (lf 57729796874249) (lf 139654890193088) (lf 11879587985)) (node (lf 124256223805604) (lf 1810525) (lf 138549740404776) (lf 124256223805604)) (node (lf 11879702695) (lf 1908841) (lf 11879702695) (lf 11879702695)) (node (lf 68723839311917) (lf 2023635) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 2214780937) (lf 7315628109) (lf 3260687) (lf 2214780937)) (node (lf 30239724216359) (lf 69825498701911) (lf 139650191573046) (lf 30239724216359)) (node (lf 11215908654132681342992) (lf 1117020816129196200) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69823216705567) (lf 1121531562716496056) (lf 69823216705567) (lf 69823216705567)))) (node (node (node (lf 4630814725) (lf 35738356162593) (lf 2072701) (lf 4630814725)) (node (lf 4228112407) (lf 6174687300) (lf 3260741) (lf 4228112407)) (node (lf 1400875) (lf 1594332549051351139) (lf 2080894) (lf 1400875)) (node (lf 34088551759894) (lf 139104127639781) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 1433745) (lf 15302492357) (lf 9408965512754617893054) (lf 1433745)) (node (lf 10625756967207516225552) (lf 123709622509769) (lf 3277151) (lf 10625756967207516225552)) (node (lf 792728653582860428) (lf 1892455) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 33539064487979) (lf 1648386740300103726) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 3422740499) (lf 7969930299079227113608) (lf 3219847) (lf 3422740499)) (node (lf 55528088969221) (lf 6510321741) (lf 109962706092076) (lf 55528088969221)) (node (lf 12819226791) (lf 57731273269289) (lf 12819226791) (lf 12819226791)) (node (lf 35738356244527) (lf 137455464104146) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 2147663880) (lf 15906611405) (lf 3277079) (lf 2147663880)) (node (lf 1324114369164197927) (lf 12913288357932669026334) (lf 1572928) (lf 1324114369164197927)) (node (lf 106114751766673) (lf 7449960547) (lf 106114751766673) (lf 106114751766673)) (node (lf 96114251522628260181950494) (lf 8389615707) (lf 96114251522628260181950494) (lf 96114251522628260181950494)))) (node (node (node (lf 2751602697) (lf 35738154827808) (lf 68727664771132) (lf 2751602697)) (node (lf 12819112095) (lf 753732) (lf 3195211) (lf 12819112095)) (node (lf 12550791339) (lf 1925347) (lf 12550791339) (lf 12550791339)) (node (lf 1107989974287311014) (lf 139104127590573) (lf 1107989974287311014) (lf 1107989974287311014))) (node (node (lf 2214731785) (lf 179227241021511) (lf 17114800353) (lf 2214731785)) (node (lf 15100813457) (lf 136354006221000) (lf 3309933) (lf 15100813457)) (node (lf 3288719399) (lf 468430992672604198) (lf 3288719399) (lf 3288719399)) (node (lf 105015911211163) (lf 1007699) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 3691175955) (lf 1794253) (lf 3326211) (lf 3691175955)) (node (lf 15369314469) (lf 15101305051) (lf 1409068) (lf 15369314469)) (node (lf 26941189365801) (lf 66527500509225) (lf 26941189365801) (lf 26941189365801)) (node (lf 35738356211743) (lf 16712130743) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 12550660251) (lf 53331750363153) (lf 3178785) (lf 12550660251)) (node (lf 127005875364007) (lf 140202699612375) (lf 139652339056726) (lf 127005875364007)) (node (lf 3959873587) (lf 15906726059) (lf 3959873587) (lf 3959873587)) (node (lf 140200686117051) (lf 8523833403) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 13423149193) (lf 6778593349) (lf 69826438225983) (lf 13423149193)) (node (lf 14966579351) (lf 47834259308566) (lf 3342667) (lf 14966579351)) (node (lf 33538393350181) (lf 486445941139456068) (lf 33538393350181) (lf 33538393350181)) (node (lf 12953526455) (lf 1067481769849749676) (lf 12953526455) (lf 12953526455))) (node (node (lf 5436088337) (lf 15436677319) (lf 16980582593) (lf 5436088337)) (node (lf 1859749) (lf 6241869851) (lf 3252619) (lf 1859749)) (node (lf 4228243495) (lf 8781695141208057757862) (lf 4228243495) (lf 4228243495)) (node (lf 137451504222362) (lf 679987) (lf 137451504222362) (lf 137451504222362))) (node (node (lf 5838921751) (lf 1679437) (lf 3326221) (lf 5838921751)) (node (lf 11611218085) (lf 16980353229) (lf 102266795671606) (lf 11611218085)) (node (lf 26941055115281) (lf 136904835915977) (lf 26941055115281) (lf 26941055115281)) (node (lf 34638576148527) (lf 16577781975) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 1810587) (lf 123709085524113) (lf 3178801) (lf 1810587)) (node (lf 468400752277372964) (lf 53332622934096) (lf 139653010145376) (lf 468400752277372964)) (node (lf 1507492) (lf 68726792478821) (lf 1507492) (lf 1507492)) (node (lf 140200551866551) (lf 16980599019) (lf 140200551866551) (lf 140200551866551))))) (node (node (node (node (lf 2483101701) (lf 1581121) (lf 17114816699) (lf 2483101701)) (node (lf 6375612447) (lf 14698602707) (lf 3277119) (lf 6375612447)) (node (lf 101716168335497) (lf 1859683) (lf 139653412798566) (lf 101716168335497)) (node (lf 34088551858214) (lf 59930162339885) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 13758734477) (lf 11953940561512800755716) (lf 17114783935) (lf 13758734477)) (node (lf 6509830161) (lf 9076770979996205891734) (lf 3178845) (lf 6509830161)) (node (lf 3984712917445207425036) (lf 1062977070778040484) (lf 3984712917445207425036) (lf 3984712917445207425036)) (node (lf 16711622825) (lf 69826438324271) (lf 16711622825) (lf 16711622825))) (node (node (lf 14027202705) (lf 468414498119122952) (lf 139654889996480) (lf 14027202705)) (node (lf 1351717) (lf 6510321755) (lf 139649252048936) (lf 1351717)) (node (lf 12819243183) (lf 57731273498697) (lf 12819243183) (lf 12819243183)) (node (lf 1423205656064114732) (lf 2056419) (lf 1423205656064114732) (lf 1423205656064114732))) (node (node (lf 2147663880) (lf 15906513101) (lf 3293455) (lf 2147663880)) (node (lf 56628003282983) (lf 69825498701855) (lf 1523770) (lf 56628003282983)) (node (lf 97318524526761) (lf 1925227) (lf 97318524526761) (lf 97318524526761)) (node (lf 69823216672815) (lf 2056315) (lf 69823216672815) (lf 69823216672815)))) (node (node (node (lf 1122313) (lf 35738289143856) (lf 68726792364093) (lf 1122313)) (node (lf 6375596055) (lf 753746) (lf 3211591) (lf 6375596055)) (node (lf 32438747504683) (lf 15504023779) (lf 139654620758136) (lf 32438747504683)) (node (lf 105015777091751) (lf 130307900350637) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 11678236816) (lf 1630279) (lf 17114833145) (lf 11678236816)) (node (lf 12953329823) (lf 136904298930391) (lf 3318163) (lf 12953329823)) (node (lf 1062944631225090188) (lf 61029808365639) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 4501284810151336230938) (lf 131407344877742) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 369322658980085779) (lf 8560262142083443753096) (lf 3227907) (lf 369322658980085779)) (node (lf 55528357404677) (lf 8389402717) (lf 117659287601196) (lf 55528357404677)) (node (lf 16040452263) (lf 66527500738633) (lf 16040452263) (lf 16040452263)) (node (lf 35738356244511) (lf 17114800375) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 262152) (lf 15906480269) (lf 3195163) (lf 262152)) (node (lf 12282306727) (lf 12913288357382577635358) (lf 1638472) (lf 12282306727)) (node (lf 864788446912544936) (lf 7449960491) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 106115691405495) (lf 8389615675) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 4899086345) (lf 12953575609) (lf 68726725247036) (lf 4899086345)) (node (lf 10671579287) (lf 1761367) (lf 3244363) (lf 10671579287)) (node (lf 15772115115) (lf 1876069) (lf 15772115115) (lf 15772115115)) (node (lf 1107989974287310998) (lf 130307497500845) (lf 1107989974287310998) (lf 1107989974287310998))) (node (node (lf 3288473609) (lf 179227241136199) (lf 17114800321) (lf 3288473609)) (node (lf 15101075617) (lf 136354476007624) (lf 3211631) (lf 15101075617)) (node (lf 4228259887) (lf 495453140528185382) (lf 4228259887) (lf 4228259887)) (node (lf 104466155389082) (lf 1007667) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 5838659603) (lf 1925325) (lf 3350935) (lf 5838659603)) (node (lf 1417381) (lf 16980353243) (lf 136350985551916) (lf 1417381)) (node (lf 35737416622125) (lf 136904835916005) (lf 35737416622125) (lf 35737416622125)) (node (lf 69823350956087) (lf 17114783975) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 14698373275) (lf 1513254010118275088) (lf 3326241) (lf 14698373275)) (node (lf 1035927981531660455) (lf 1843297) (lf 125359358771296) (lf 1035927981531660455)) (node (lf 3691405331) (lf 16040943787) (lf 3691405331) (lf 3691405331)) (node (lf 140200686117047) (lf 8255266875) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 1155085) (lf 4899512325) (lf 69827176546398) (lf 1155085)) (node (lf 1318945) (lf 119311441748167) (lf 3178833) (lf 1318945)) (node (lf 59926672416805) (lf 486445941139456036) (lf 59926672416805) (lf 59926672416805)) (node (lf 12416639145) (lf 1135037413930401964) (lf 12416639145) (lf 12416639145))) (node (node (lf 5436219409) (lf 15436792007) (lf 16980385985) (lf 5436219409)) (node (lf 1400999) (lf 6376087579) (lf 3187075) (lf 1400999)) (node (lf 7449468967) (lf 9076843046387410583718) (lf 7449468967) (lf 7449468967)) (node (lf 35738222026797) (lf 67076786634802) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 10256777044239291965458) (lf 6241787981) (lf 3162383) (lf 10256777044239291965458)) (node (lf 15369314469) (lf 1826911) (lf 117659958689846) (lf 15369314469)) (node (lf 35737416605713) (lf 128108608430249) (lf 35737416605713) (lf 35737416605713)) (node (lf 34638576148511) (lf 16577781943) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 1319053) (lf 1728595) (lf 3244337) (lf 1319053)) (node (lf 468396903785332744) (lf 53332622934048) (lf 1867876) (lf 468396903785332744)) (node (lf 1499191) (lf 59930565189677) (lf 1499191) (lf 1499191)) (node (lf 140200551866543) (lf 16980599003) (lf 140200551866543) (lf 140200551866543))))))
set_option maxRecDepth 524288 in
private def p2202732 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a422f844b08c6127c256846d03660ef4140828500be072c25741b38b86098413b830105de015c227400187ea079400081d1084610842e785cb0366088c1d483a7065e0bac255846f08ce09841de82850ba10986147826105210cbe1408533051e098414cc45309520b4a111c5cb08be112c25384ad05d60a04299828f04c20b4a0d9c1d10b9e0794054854100de00442594001800216940d9421f88f212ac2ed80ec800300040d9c4ed027710fc27c400183ca0fd42e180010aca01a403780110966087c0f184210b7204ec1d3822303660ef40bc828f08aa16b2111c5c30096017c235846f00e5087e1fa84610bba118c248844b08da170c10f805f05020b9414c83bf083e0cbc11a421f88c20a142e48291077e088418584668003170c0f283f50002078c211842105f60ea41d38295051e0ef414284bf00e611c423984530446113a000c5c303ca0fd423084630922177c1de817502f20a3c1488003059a0bec10f822508ce000420f83a50b7d177e0f283f5089611b4230846f0b86177c140828500e6178402f85e580d6178e00880028bc307842ac84be8bbf170c14783bf059a0bec233836d083d17760bc80028bb70fd40f085790846172c17545b187ba0d642d8448b8142073c108400188be112c245846d044e0004008805f00d517660ac81cd041d175e27685d5886614322e9c4ab05d5174603984be83cb0fd42e381e500d1173e0b080a504251736050808f00d1172e14182bb051d15060e883f5015215042b6856500de084c0088159089611b402f8179050a012c2e483bf061212fa0f2c3f5011e07922e4c45f08c2122c0018285051e0a4413082268b8f0214043842285530aa40564319819a000c14283bf06320a422e2c277060111ee23d80ec8b870a0c163828e83cb079421143fd87fa0e3420c45c181c601440cd43d5879e0f5427245bf846a0a622dec1d903b6118a2a0c3f503a215022ddc0cb063d16e61fa85408b6f0c3c1ab83268b6b06840be45b381c205f20a7c339067e053c1d845b184720c3c2ad8339029e0ec41b980b9064d16be10e83208b5b0b3424e45ab88c6124411a45a981d20d2418483348aeb0d4c2ba45a780e606ca170c2e105ce14c22d2c015014e01ba2d1c06f00d200542be404f850a01540274547850a0a3a260c1a90a7d12fe1fa8421036604ec1b7802b09760eaa25ec05d0ad912e61a985a2896707840ba81fb095f0f0c0c3424d847209321e1c0e50af907760ee83c28937087c14a448986520c9c1348228878705d4072818685870fa42c38211041e105404382bb05d600ec22b84b0854b044c2cd825a8547102c161423d85460a941ee823c868307f40b6c407037105a60b4816d028e00bc03a81b6867b0cf41e1834088ef122423b445d89121172129c4af04a500ae257802a891b12e4246447b897a11ea248c4bd09210c36260830c88cf13042a340038982000a22fc4bf08bd0c36259830c84a7126c129402b88ce00aa22fc45f0055118e231802a83f705d40fd446587ba08e419c429b8502017414d444b88ca00aa001c44b0005168e10e82468b4303a407f459f86a213fa04ac2cf0821011602280948ac7158c040459d822606e22cdc4090371125613e830488eb094c1d58495098212da1e2c3e908210d961a18364855300ac22f84bf08e90a8e15183c50551119625c84648b330a041464597874610822cac4150b270ed4146459185020a722c7c38509fd16361f484148b170344089812c8b13044c062458787d2108a2c2c3d706260f3224ec49d04a509d61bd8418849309d4124458382b608522c0c2cf051d15fe1da828e8afb016402a84508af7038c080457980ba0622230c461005515de0cf8534889b01bc03480150899037e06f81a302f915d610e856a8ae70fec2864497892e094a2b8c2fb00d115be07180fc8adb02a4034456b864215a61dc82908acf086c14a4565803201ba2b1c12f00e204340d840ef81de065224cc0c90205114e1298453093115860138130889b05d402a80590006112c2268461005603940ee81868abf0064035455d80a201a22adc30f07ba08e41ac833e8ab303a40c34487863e0ecc20941ed805607b423284b9090d0d7e1788287054108fe11f835f0475155e1f484128aab0dcc1d88151029606e22a9c037006a084a2a8c2810535153e18483328a9b0edc21141fb83c20622088c111005e07e603a81fb0375044608881f885270a0c16582928a970f840cb454984720aaa2a3c49504a507e60fc81b88a8b06fc274454389f60714268420183fe080401741f1822606f20a3c1f1028d1506172842282cf059c017453f81ae05f229ec0df02f914ee1f48385082514e61f784148a6f0f040dd41f381de06620a3c1f3005d02560a38095005d14d6069817c8a670a04148446f898211ba1b0c36107c914c6015825308c2130424a409b832a066404d80628a5f10041e6452d81d20cca295c0a9042514a603a81ba8a4f0ccc1dd818a88d3124c22bc02b08ae11a2292c21b0521148e05482108a4301740354451800600ac22584c108c1113e0018451089d147e162828e8a3b000c129844f097a125a28dc281051d1156001845708a911f601d81638056058c22f84bf08f902d606e817c816302d4058802e8a3303a419985178776061a28ac05d0539144e14d83bd0311) (ReplayFast.packedGroup 6 0x138420580f707220d141cb83fe88cb0d74277439788ca0a242c2439184260634032810082e304b4062814502e10d7600c8100849f0acc1ae824e871f044c18980f305d7035c062426d84da0202126c2b104990a8e0f8816b0722142a0b5c1130046059a0b4c47b0b79059e06b812e82a3044c011812b82d2044606b812c804f0174175402383e2009c01182a481e303c415140d98b1605ac0b3409981b204bc1c783968047044c0f880270046096c0a38201062a100c2048099022208140a6815102560de21cbc39704b5135e26184ff0692140a205c113029a04b40b4820487ff13fc1a984ee86c7135c21a84da864f07840c341f5872a0ffc20c41f180ee102c0f8416d87960cac19383630451041e0fa816c81ab0c4406a81070189141e08b8402897701dc040446d8846050420f4067814e019a202c02b0975100e20481bc87ab102c03b81ba87430dd42cd405f889611b402f439b8a9a1562151c31301a2162212bc0770545053e1e8814e80b70c5402d4173880610120b7c39b04ae0e82016c16f005a05ca1e9c3ed092d013e0bb804e87230e442a043cf8ace0f3c1ea83d309ea01741e885070ad203a40c5818d03a6075430445fb802a17ea304c06b092217ee00885fa8ad30f3c0d384c687c30f040dc41a7834e14d21adc1ef03290ce61f08062864b0d6c2b4414f861e0ce40a7825706e60c921afc21d06bd181e14483cc8c0b07641d484208c0710040dd4601838a14ea134c50b085e143210cc269045900e601c82188bff13b421e850a8acf025c27644bf85ce108a04bc4370a19018e04b8062871b0e3425f440f859e160410f83b50ace103a0a6c149029a031204ec09d03150c2e1f5837d082502ce1dd831e815f0c2c28e4039816602bc0174035807200d418045fd87d60e04209445181ca114204ec0fb00d5018604e80608a2b0a0428a45fb8ab611822fcc3bd053917de1be851c84630174118859084a7094c03645f58ab6062a033c01500cd0aee15d84748be70f441ab83e48be3058405582148bc307640ed85308bb709fc14745c9838a083a2dfc419078e0c9a2ddc31106520c9c1c98228864b08a4192445b88be116c01045b987e20fcc29845a7877a17722b4c30f067d092e00c824a88d3000c247823286630ccc19880e708d208ca2b1c3b70841023e1bf808e80b7045c062405780b6015c228455b82ee000a296c1d7084512d61c285ba892f0b2c20a447984fe16021b6c36d077d11de140858088ab035c2da435f8ad20c72014c4e70bbe00a41a2835106aa0d2c277850306be13540e184ff07de11521afc4ff0a060c3c27783ef01c20e2c194837b071e0e5c10d809509f214cc278825b055a0f7411c835e88ab104c1bd80db0bc1103e1678414871713fc277850301c21782047c30b0b75020e041808f05fd05e60bc8285077d0dc609f813901f90dae27784f10ab6140a18cc17500b216fa135c2cf0b19094e0c28100843f15fc208411b8a6202840ed821081db05640ec820e805300a427340ad844a03342b540298052177a025c1750ab100a61f7811b005202b420a82cf04ca0b2c076820709f210e4025850c81db0fbc1b4837d09f213fc21c85eb0a1a13840f08420815b00a40e1840f015a03b20f2c48102c906b61c58253096903b6147829505060a14131849d04a612d41c5822508a902b6014840f03860dec1b4836b06fa0a5410d84d509fe17ac07084e106560c3c296850280530fbc2098411059e0b2c16880ed040e13e421c850d08ce125c0f280ad095600a400a806f007604040d684ff0bd6176c27040ed840e13e421c850d03ca0c642b1801500de01ac01d810101da13fc2f584e102ea078402a80e90842087c1b7846f0b4d046e13584ec8097094c25a849708ce12740f280ad00520054037806b0076040408181ad0716046c064845502f2012a0f1c03b00dd06b62dc844f02f20a141df8309043d02b623384ab093a11dc0f28531015a078c034806f0846004417580570a3903b618585b9063a0a2c1df817502f206b4001837108f20e94076431983ca0c642b1c1e3074e108218cc2a908c2118c2b2806f002217241858319063d09ae1f781c10bb2104c20a8265059609ac24585310a4b0584052821484d70dec0e083ef07c60d9c1c0836906fa17c427f850d09aa0384188817d0a4a0cac0d4827f077a0f6c2b183cd04d61016202825a8be3074421045ef8146016403645ed802a01aa2f5c19d0bd3036c0be45db82ea176a2f3c283051d159e1bd840f0ace0caa2f0c30f06b20c9a292c5250655177e00084c28a930f742a44499889e004424c45dd830e0f0c0c445d1814a118a2e0c5c100d916e600880cd02050fe61da83f707f2098424e40018002142a18cc5b9063117062e081008b7f077c0c4404b809606c2029c05300d107de0ce81f7032916e60bc844e8b5b12fc27f456182ba040a2a0c39904b512fe1c9825a8003000427344af83d2079c23044a7833a05f2251c08d00d1124600a80a500dd11ce06b856104b511c62e5828f0533098414c400781fa001c08042e3803203fa0d9c2e305fd000600081b30b4a11aa0d9c1b308d71434229c43109f110fe1ca84fe836706cc051856500d201bc047805300220c0417f82cd065f09dc22784a28367175c05481b302b2073410941b3815201bc00885650ada)) (q (ReplayFast.packedGroup 6 0x56c1a880cb0206005407e80ad03b6076410582e10b7a075c0b4844f00d20c24142804c81bb10841d4813f074e063402e824e816b102416140af852602bc2fb831c811700dc0b1400d801a03b200fc339038a1512006c131001a130c20682f705b6007c0df84e70116054427884e1050214cc0eb829b055e099402e85cd08e201a403583a7074a029412185aa803f135406e80b4801b04c4206831705ee0b6c0c7824108f61004011808b02d61354278837b071a056c14082b900ee0f540de81c9021a084c04f838f003e14cc28d8261024e00341698227091a12a20c7c02702620b6c07c83e30836081c27781f1003211ec2008023011617a40b584d5047606a41c6855502b60f54081818f0322031c2dd831106c9022e16d84010832022c1c642e1876616e411083870639093e23385d3049d0b5e06b84d485870dd40de42bf87120e0424e4027804e1422157c05d055d0ace0e284c8855f17e42bc416983b205a214cc383063907d62bb82ae8217067c2a540dd81ba0ff41ca81f50b7e042c23942658ac615e2045c2f102e1022604580890a9a0622078c15701e1044e1a7811281370f7c04d40f1838a03c2019c3e9053100160198004805303e4014425586920c9a0b6c25502d907d616b81f481db03b428541ad8ab60622076c0ed01f206b40a783e9084204c417b8265041e04e416142658b1a0b2c16883e90b0e1084107821105d204e4078847c835b03b40eb84e1033e099426a81c50a7617a427f40ed81da142a08dc22307e503b608d83e90986053c292858d01da155c16882cb035a0b8421041ad83a2178427383810805046e08d850b062e0fa4261814f082606b41c0836909aa1084132c02303a2139a0d6c3e9082614942c682650596178417581ac8237142c19683e9098613fc1b084d50c0a046c0e084ca834f0b44222411b87d2104c2c6852506160e0c165811a82f7028429e4027834e04c421d8026808702842e840278a16009c2618043029f07140e0840a80870cb4098841b056613840bd8043029e155a0bdc1d709fe155c2c7838306fa1354011817b09cd0ace20d81a1008613fc300839882f705d41f481dd035e10842c382bf08e9053e1bd817b0b6d0116058808080870f442f982b30086053a013c50b0986115428181a109c2009c0e281c109aa0114273402783ae0fa409882f701da084429280a108ae12c424b839b004e04b222ac50b0986115427085e90a0603a41b084d5008a012c27344558986140c285845509aa17a41b0c4d709fe0c2425a42b385660d822a7c0cb0249150616884668a7b0294230450780fa141a26ec0b90329134e271819f0989111e01184c8872714d426241318836081c1c9844680ff038403f8130899b00641aa81028997008c27344c186fa1042222c38308210e4e22284f885bb0b741c943f388460a661da83f107e60a642bf44a5827e129425dc0a5044512960378553044511ee206800088cb0dc411144458892111423281c903ae074427384010372116c2704465834e02a4261815b0425116e05d85b4888b112420581a70356107e20685de8817139c201c02309a90e6622a84d4800b001422d404d809a0efa199c55300dd05c616b817085c30da423a422d88ae0b84252822c827b04f4199439387261062078c5fd01e10e5e01a806c87230044037428385060a14039438f85ae12ea1b9c22105290d5e16e839908310cee001845900350ce626c81c109950c9e074854e864703a402540ab81560b1e0af8212819b033416342eb82b61722172c0b9067d099e01d8266858f089419042c189a6087426642af83ae074426e42a585820a22136c309069212d2133c03f0601066e0cd80bf0371097e17f8167058e119a127c46d08ea107a0a7c357029d08fe1a1823f0675093627f834f09dd08b613b82fc843310c4285409b81e6026a0f8c35509dd0236046806c80c3018415041b7880e16120c9c2d502e30a1c12b416b880210620b3c2ff04be0c020a8c19f0a790536228818a825f065419c8192825b03a40c6412b800612bc2d34113843a0c8a088c2e5053503de0cf80b481e3057c29840d9834a17a204cc17700aa062a025c175064d011e0e5804a80870acc157823a8047011407884c302a213b4022838f09c2035c06c8113004604b4022831301e20544023816b02e2010c06280e302a6099c0f88099043203dc1ff846481ef093412784f1097a13e206cc045071e054407884c081a30e942984045822601141a082a3081a05441cb40458226008c09580470226008c07b8111029a01140b380d101b204bc03a826c82cf03dc261414d8b16130a088c0f70226008c0db807501b2130a07bc11301f2044407b814d0b3a0f1c17541118226008c088414d83e2044c011809902a6072407c84d709da140c27080e90721051621a84f881ef051407b40478226008c0b380470046044c09584ec808f07c412d80230226100c03a80d9062a02642618373008e14242cf80d7025a03140a9856e808f008c08981f104b6100c03a80d90986026410382a50392102418a822d01ae115409680c502e20534270840b01ee054c021804701c616141448391049a0ffa1b9c113040e0a8c206837306820e5e22a844486e7044c01181f104b60c54201807501b2031c06280e3054a04b40a9814d0132130c1b981c90812) (ReplayFast.packedGroup 6 0x2d622381c509c5029627981c5099d028615283cc80fb049403e409f86f6087a03ec50b029e002e005811a803701740028579031a04b40d6823102ea03ac22c84e902f6080400d806c80bf0ab424a404d821e050a005c00b000a148c2294045871a13fa00dc0310035002e005804509f1002e21a80050016017a01ac4d30725002e01a85090016001410880a50142027c10780dd05d6056420183d300520b142cc8415082e098c1f585308017011427c84f101ba013405a800a809b0014203807d0052027c108400b81ba002c273848b0bb20132005c3db05e610b406e82f702fe07e41a084030296056c058802f0062002a05ac1fd040602c401482c50a72139a03ec2d902e500d601a84e102ea00140c48187063208441078055026a02940bd845708de0fe40d7807305060af4147403589ce001401a805f842202a40854045800a148a01ac0050422083c05080a508060f4c02285fd02ae14c2002c005023500ce03485a500bd001605a80f1000a00d4229820b0412033c0df803307b604ca019c0cf039a072409984d501ee130c03e85c1002a00ca067c00d052e15cc0e4813309ce0f6c09f4035824a03c2019c39100ae15b2002c0050356072c019803509c1022e17782610b8901f61aa834b06a210fc1c540358aee177a002c4e7039202d4002800d01e215cc105808a800b00141ec84f0800b139c078843109c203c40e4800d0ae602d410582090066074c0ea81b907aa180c03e81b90c0601d4038804f000a0ddc0a583af0b0a00bc13f803101de1182002c1b9021a0f5421682df05fe0b1420c837b0742096c16e8005006a01ba002c45f000a120c0e3400585be059c00284fe80fb043403a82a300fa134408a811704ea00bc12d803104ba0b7427b800580de01a4002857d019e049a010c1b907aa0a2401040ef800601bc0048290816b02d40778431039204cc27c80a9042a04dc2b6843107b613e40548051032e067c09884c2827f180c0dc82a5018614ba099c453097a1382077c0b5006603bc1ed821909f602a410a8069026e02a40bf8033039201440cb84d3026317c41c880568183030430340ef8066138c02e81d503a603bc17b8551097601a2077c03309c601742b684fa816b13c407880b501de04be054845281df07240e584e101de06ac01985de824b10bc284410b843213ea078c0330a1503b617a8170816b07240198219016a03b428584e70aee13e405481b901e2045c1ea825a81e3130c1ab858309a903be2ae810a81db072401982190a16138427381d303aa180c27c80a9042a003403785c3006e112c22f8461095a127c177816705fe0c0412f82c504ee0d9c03b816b003216b407682cd06e503b6054800d042a01bc2e180370896117c2988163095a127c1bf82ef060209dc122835e816b0fec20384e880ff02142514033823603b401981c9016a04940e681cf009b0fbc0e0804d013e0f6c20a82c5005203bc261404d838208541f781c107b6105420982c505a20dec1e9815301e2135407784c302c200a4026807f09fd03be0cf80ee816b02d4092c03309cd046e006850c81db00cc27381c9016a003428483cf024903762bb84c2816b072c270408b87b6018e2ae819a806700cc0e2800d025e072401981c50b3a135200ec30500920ab400e40338066072400684d5025e1672019c00d0066101c2864033806602a40e4808b07a617f402280ed001a14340dd829700c60374270408b801a143408d808b0066083405480a5013e07240dd80b509be018c06ec3db033502d60e484f900170f640dd807507aa06e408682f3085a052c1bb80bb0186096c017825d05b2009413d8305055a02d41e985fd08ce1274250845d00160dec06e827104f213bc261821b049502d61a284890499022e00680330152022c09781c9016904be20381298046136a05ac59d0169022e01980a9001a046c0e4808b0782101c272850f024b06840ca80b90b69022e0e4808a8043030c1e6400b825204940058020823700cc0e980a5014205ec22b811b07a60afa08dc3d30bfa150420b40ed801a075414d82ed08ce12aa022c2d10089022e0dc808b028a1422045c4e508b6143a022c389082d00ce0458215008a00340af80330356128c0f640dd8b1e0544270403383aa0f4c2fe80330b2a105c13180f08067057c01940b586c61342022c045011704dc10a404d87a60c2c29882d10706105a022c4a303560034022849103da011410a816100d20e442be4045842a022c037403385a214c2006c0ed001a011401981f5041e04c410880a105ee00ec20684e707ea108409c811a808b00cc206800d02620bdc01184d5008a083c10881570076028408d4045880207240eb86030372138405f819f025d00ce20f800d0262008c20084d50986056c16d820f02d607241bd83a107aa06e42d6810d0a9d0036098800d01da139c0df84d507ea07442118421081a0bdc02285cd01ee00cc270404581da103400685de80671294025400d81da1034006813105ee081c16d816b09fe008c26a804d0986011403a80d302fa067c270803303ae14b42e681330b96138420d8205005e0e84018839d0446097406e404585b605ac2008603037a02d40a4839d04de0112099c13304460294163404d804e04c417b835102b6032c0818015009a084c01980a107e61194210404d804e))) (q (q (ReplayFast.packedGroup 6 0x10841df810507560c3425b411581b2142c00284ed021304242ea40d980ee167c07180e900ee0d541b540778a1203b40748077068a069406983e5087a043c06c82b1022a144423b84f4822b142407680d3022203a42848077068a03b40d283e501b20ac427840d98a1203b406c83fe81bf037c286410f8a1210dc076410b85d2108a01ec46d007a1182066c1e9095e11442fa40a386a60874056810b051900d61678547006a0332049c1410279022605181e900b202241738092821b028c0d9410b87720a1414c80ae81f70d54171409d841a159201cc153007101b618483470b5d01ae036806b013a17ec07d81e7031901b6266801902aa0574154806c8213044409d410587e20db201ec03d05fd040e0b280c9000500f601e82fc81f3040405a816480ab06b402a8002819b003c20883b3063a0334110851c813f0a5410d805b013e0caa07bc147037103d61f481870842161c07282ba81e703a4027801b019205540ae857c81e300142eb40df804e13b2019c401081a03b406f85de80270174019801300d503be00a806b00de014401d857b033103b600284ec809f0d3402740eb85ee110a06ec2f7056d035615684f881a7110427c40cf887213e205bc0b709f101fe03f84be808700ec23f804302c9031603a835a81871264080801508c5020e03d808303ed030605f80688163163c0584017802e092205ec22f0102145427840b581fe047408040b18866142a055c0cb022502a60d282d702f9029617385c705fd018603082a681430e8c16f842481370b94281408d8136140a045c5490a05021e2d88502810b03d4281408381e6140a040c2390a0501f6189850280f70f5c281407987ba140a03bc3d10a0501d61ef850280e30d6428140698686140a031c33d0a05017e19f850280b70c3c28140578596179a029c3b7012900de07e803701fd013e00c85a08093029c1cb4041853601742b8403587da0b24208403380b201a403f80870a2500be0568103002a04aa016c00f0a3900361a880cb001900960908123099900860538015060600fc081401f80ba0a0414e829b031615e407480e5012217b42d5401d82ea0c640a6401b869a0d72009c0e9025a09540c581410bf5003e1f584c0801b0e14243400b810a0232004c4050759001600483e3001e081c224800d001e002c00284eb03820072004c00d001e002c00284eb038209a42874005801e0034094800d001e00242bb84c7000a056c00d852b09f90026011800f001a139400284db003613f405480ab0426055c034806f0b86017402c857d0896117c0048013095a127c14a82ef059a171200dc00f001a006c00ec51105ee11aa00dc00d001e002c0e28128801f003c00d817f08a6007c06e401b801e04bc007800b0036001427084530426139c0df8175063206240c38135005a058c1c883c28037003c097800500360374109815b0805006e007812f004600142708213001a003c0058431000a01bc034855300b2017426a84f109f204840ab80ed0b861184225845f095a127c17782ff0602059c12f82c504ee0d9c0b5824506be16b2007c50b00160704007840709cd003e007801b02fe009427d80a9003a131400fc0a9000a084c0ac83910b9e01a402b80a900d21594002821302b20e442e7800d003e014c04185cd059a0cbc180401f8b861594019844b08be0a14256849f011500761ed819f0aba07ca007c00b001e007200dc00b001e007c002802109d2138c0ba802509f602a4109802d005e13141c8801a805f13a40ba8187026a0c6408c80f902c500b605480050665009600782190043002c00ec1c109cd006e00285cf0bb9003e00d80230016150c00783d907b6029425e8020801f003c0058543015201f41f18207004a07f410081a9004200c40be801d017a03ba012c07d07c6081c0dc80bb02fa018c0d4400f8016150c0548005001a14d40cf8021042615b403785c302a600dc02c800f003a09fc1de83cd030e030c09a81b9037a115c100807b00f212c402482730602017417740218566138a00ec00b0a8602a400282130ada01bc2c08291001213640ab857c8037006c011807d07c6081c00e83db035205f405d842707c10076012807d07c6081c00e802103fa06a40be80bb017a02840de401d80fa0f8c10382f301d602c400e81fd040206a402f817d0bd202f41e6827f00160a4416081c50a15007617980eb0162064c0dc81bb022e01d403d802d04b600bc13d801c8037006c011800b07b602d407c800b07b2029402e8005084e14dc0dc807100ea0454157804f005e01ac29980310012090c19d401b8046006c012c2d905aa141c12d401b81aa034c00d82590182016a00dc00b01a601f406a80a50a66008410081ff01620f8c2158429008209f401280f904b60e7c03b8257037a0f2c0b680bf047e053c01a85010a0a089400d4025804a02041528533079a086c188816f04e1010615a80c5060a010404080cf00ee096a06ac2f301aa03ac058805f040214a401740eb83fe06e40a5842c81ab0bcc0c980eb03fe10a410080b1018a096c067c22901a614d408b831500b60de4084832902dd031613d8025010206d40698535019e0c4406a80c5020a0122077c27f079903ae1798193037206ec216814b017e01d41bb80b1005e096c1d7827b004a06dc182829f064a033e0b7822b04e1) (ReplayFast.packedGroup 6 0xcc41b880d0800700ac26180010696001427680070a160f041f384010ae600cc27384ff06460c2405684e102f2067425380c701de0b5c00c844f027601fc2314001800e142c01584c3001a138400784ff0b3e02b400083c707920f041f384010ae6139c0ba84b3009607840fd801501c601542bc8051091e13c411b84b909de02f404580a100d10006003850b0002005c01584c3000e142c00684e1000a13b4000813b001e167c219850d09fe02b40448419058a151c0128051021213c41f1827f076a000c01e82df0116037411e40018056130c003800f09fe002c06584d50056130c011800080170dec01584c3000e142c00684e1001e167c27f800b000a13b400e8113060e13bc00f80bd09e201e410b801a803b00ac26180ad000a13b4190831f043a08841bd84330832005c286813b058a0ef41428089004200bc2ee813701b2023c116401b8a1600ac2618433000206e42aa80c0802f147c20c400f81b6001427680070a160034270800f0066016c1e6813b04fe0c5c148821b06560a3c0228041050e13c2005c5e90015003e03c810909e1002e01584c30b3e13fc003850b001a1384056800500fa14fc0be84d5018e02e405d808f0ad60884007800b002e139c0ee8319089a0aa42e18530802f10040dc400b8056130c2cf800d09c2003c27f8575003e13c403c80ad000a13b40e485dd076e02cc058800a801f00542b0400d800a13b40ce84a7086601d4063850d00fa036c05c808d09ba13fc06281c909ce0fd4005c50d0056130c2ba84ef0102165c03440078056130c00284ed000e13840ce800f001a13542d9859f09fe02b420683e30106143407583e9034e002c02b85470059003600284ed033a00ac261800d0386005c27384ff0b3e07bc06280cb01c6021401c80fc801b00ac2618017001a13fa007c00709c200ac261800f04da005c27f401986e2055407380930099005e00285eb09d9003e26a80d7000a13b400384a709c1002e00284ed0056130c16280b7004600a2003c0050056130c00780e9013a00440038019003604e407b80d900b2002c09640078056130c00880e90696026404e80170a2e063419a805d00b208cc03b848f0272001c00140178056130c00880e9069602740a0801700b2001c2be801503c60402003c0050722001c01d80d8802f03a404c818b0bca0072008c0e90696026404e8017006203fc01b8371002215f4096818b0ab60072018c0e901320324001848f0062145c0c6833500ba08ca018c0e9013203240018141003a062c02c857d02ba030a00ec141090a123c00283bb02ea0cd4119829b083a02440f5401781d2006402780f300360324096815d02aa113c0058462801f0014276802b0986003c28683e9003a02dc00b82c50052008c26a803109de07c401a831700b6012401f804700f213c402e810b00d5012600c80fb020202d408f8412808f00641f4800501c6039401f8421074601a41178247051604142af403f83d2061403540358056130c27f858f015500c616882cb0056130c28683e90482007c278808709fe167c25a808f077603d40f4824e802f007401584c302fe005c277801f017a13c403c80d50bb6018200bc02b0986003c28683c5002e163200ec00f0a1a0fa404a8031003a13ba018c50d022213c416783e9014a0a3c1de8087006100960338451019a063200ec02b0986143413582cf002f028c01284ff09aa038404f400f8056130c00784ef0032005c29084f0802f001427680cf0056130c00784ef003207c403d83e3059e03742f785470146126c27f805b003a08bc12380170436114407d8101018e0cac1bd80530bba062c09b857c803b00ac261847905420f3415382df080e0144024801d09cd003e03d800509da00ac2618241017a007c01f80cf001e0164018805b00e2026c2074031859e151c01584c3000a13fc2cf80ad00c600d4057858f0636008422881150bb9003e16785470056130c0c580e300620dac27f80ad00ce018c007851d021a114201fc4ed0056130c1dd817509ce041c05f836b09fe167c25a8402803f017400f859102ee08d424785e30a4100ae29a81a301d900261a580e900be05d42ac81df0316012c0ee8047013a01bc04c80730a220fbc032802b014e0be420883690012005401f8252814f0b3c181407381d2012c078402b81d2077c0ba830102ce029c015845f08c20024240849f08de09441fb836f04ee01cc00c80f9036101be02f80e902ea062c02e834b00a215640e481dd013a0e8c08182df09e20f6421683c9055608bc19a83b9022e01bc00a80110af9045e17d828e8207017c074809902ea15640ef818b0096077402385d700ca0bfc167850a814f0054133825280cb03a41a580a700ca00ac230810101fe1204081405f81d2012c023805f0a19045607e8037026e036204ec09d01d20d2c02e8526813b03a41a580990a4e0cdc28c834b01d201dc09b8059013a08cc24784930006115c00881e2813b04dc02c80f301ee027406c40f78076159206cc02b03c901de00d800708d1018e1108593034d00c603b859f000a01dc06c80e9068a0454140805b06a20d5407284ed0062160402fc0cf09d900c614080e30a1a0fa408281fb0b221544273822f046a0ba4031805f091e16ac1d183c1006210840c083bf061a0d9c1d8814b01ed04161f481850306)) (q (ReplayFast.packedGroup 2 0x13b4003850b0002000c00584ff001217ac27040098056130c00884d50012132a005c02b09860d2c00280ad0016138400885d70056130c0748099089e16a404e834b0752004c2d1804300ed002e184802b09860d2c00284ed094e10cc063850d063e0c84036837b04c6106409d82c50042170c28d857f00fe) (q (ReplayFast.packedGroup 1 0x3b404b850880070004284850b0006001428680df034a17a428480a907d20b3c2c78410800b00040874003800214240a280010a12034c06f4001800a) (ReplayFast.packedGroup 0 0x8005004e001c2068002800f17fc28440058002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2202732 : (runProg 5 (evenMask 217) (s2202732,get4 s2202732 0) p2202732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h59 h64 h74 h90 h94 h120 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u78 := (R (R (R Z3976 u14 14) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u73 := (R u90 (R u78 (R u74 Z472 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z478 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z483 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z485 74) 78) 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u12 := (R (R (R Z3956 u56 56) u76 76) u120 120)
  have u42 := (R (R (R Z4136 u56 56) u106 106) u120 120)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u89 := (R u121 (R u90 (R u81 Z1270 81) 90) 121)
  have good : Claims4 f s2202732 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1595,(R u121 Z3138 121),(R u1 Z5 1)⟩,⟨(R (R u78 Z702 78) u94 94),(R u57 (R u42 Z2067 42) 57),Z3550,(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4156,(R (R Z995 u28 28) u148 148)⟩,⟨Z1352,Z2762,Z1352,Z1352⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u42 Z1729 42),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z269 u5 5) u14 14)⟩,⟨(R u12 Z764 12),Z2217,Z3690,(R u12 Z764 12)⟩,⟨Z1091,(R (R Z2565 u58 58) u178 178),Z1091,Z1091⟩,⟨(R u90 Z1424 90),(R Z2805 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨(R u71 Z364 71),Z1818,(R u128 Z3309 128),(R u71 Z364 71)⟩,⟨(R u81 (R u65 Z853 65) 81),(R u101 Z2320 101),Z3868,(R u81 (R u65 Z853 65) 81)⟩,⟨(R u7 Z1149 7),Z2645,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1504,(R u121 Z2935 121),Z1504,Z1504⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u76 76),(R u37 Z1910 37),Z3384,(R (R (R Z540 u67 67) u73 73) u76 76)⟩,⟨(R u90 Z908 90),Z2385,(R (R Z4046 u56 56) u120 120),(R u90 Z908 90)⟩,⟨Z1199,Z2687,Z1199,Z1199⟩,⟨Z1566,(R u121 Z3041 121),Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1608,(R u121 Z3149 121),(R u1 Z39 1)⟩,⟨(R u7 Z716 7),(R (R (R Z2112 u73 73) u97 97) u106 106),Z3613,(R u7 Z716 7)⟩,⟨Z1005,(R u57 Z2490 57),(R (R Z4162 u56 56) u120 120),Z1005⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2773,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1760 u66 66) u97 97) u106 106),(R u128 Z3246 128),(R u7 Z305 7)⟩,⟨(R u12 Z777 12),Z2221,Z3746,(R u12 Z777 12)⟩,⟨(R Z1100 u150 150),(R Z2591 u122 122),(R Z1100 u150 150),(R Z1100 u150 150)⟩,⟨(R Z1445 u76 76),Z2824,(R Z1445 u76 76),(R Z1445 u76 76)⟩⟩,⟨⟨Z386,(R (R Z1843 u44 44) u164 164),(R u128 (R Z3315 u120 120) 128),Z386⟩,⟨Z876,Z2332,Z4000,Z876⟩,⟨(R u71 Z1169 71),Z2651,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1553,(R u121 Z2940 121),Z1553,Z1553⟩⟩,⟨⟨(R (R (R (R u12 (R Z569 u10 10) 12) u28 28) u44 44) u140 140),(R u101 Z1937 101),Z3390,(R (R (R (R u12 (R Z569 u10 10) 12) u28 28) u44 44) u140 140)⟩,⟨Z926,Z2401,Z4063,Z926⟩,⟨Z1210,(R u37 Z2703 37),Z1210,Z1210⟩,⟨Z1572,(R u57 Z3106 57),Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u12 Z155 12)⟩,⟨(R u7 Z725 7),(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),Z3645,(R u7 Z725 7)⟩,⟨Z1051,(R u121 (R u81 Z2523 81) 121),Z4167,Z1051⟩,⟨Z1374,Z2788,Z1374,Z1374⟩⟩,⟨⟨Z334,Z1773,(R u128 Z3293 128),Z334⟩,⟨(R u78 Z788 78),Z2257,Z3757,(R u78 Z788 78)⟩,⟨(R Z1128 u94 94),(R (R Z2615 u59 59) u179 179),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1472 u157 157),(R (R Z2856 u103 103) u120 120),(R Z1472 u157 157),(R Z1472 u157 157)⟩⟩,⟨⟨Z493,(R u37 Z1885 37),Z3322,Z493⟩,⟨(R u81 Z891 81),(R u42 Z2346 42),Z4010,(R u81 Z891 81)⟩,⟨(R u71 Z1175 71),Z2662,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1557,(R u121 Z3027 121),Z1557,Z1557⟩⟩,⟨⟨Z599,Z1957,Z3445,Z599⟩,⟨(R u81 Z947 81),Z2409,(R (R Z4143 u56 56) u120 120),(R u81 Z947 81)⟩,⟨(R Z1233 u120 120),(R Z2722 u181 181),(R Z1233 u120 120),(R Z1233 u120 120)⟩,⟨Z1581,(R u57 Z3116 57),Z1581,Z1581⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z1653 u94 94),(R (R Z3209 u94 94) u122 122),(R u12 Z161 12)⟩,⟨(R u71 Z745 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3666,(R u71 Z745 71)⟩,⟨Z1076,Z2551,Z1076,Z1076⟩,⟨(R Z1391 u89 89),Z2799,(R Z1391 u89 89),(R Z1391 u89 89)⟩⟩,⟨⟨(R u7 Z341 7),Z1799,(R u128 Z3300 128),(R u7 Z341 7)⟩,⟨(R u81 (R u65 Z840 65) 81),Z2276,Z3823,(R u81 (R u65 Z840 65) 81)⟩,⟨(R u7 Z1139 7),Z2641,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1495 u89 89) u94 94),(R u57 Z2926 57),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩⟩,⟨⟨(R u12 Z499 12),(R u101 Z1901 101),Z3352,(R u12 Z499 12)⟩,⟨(R u81 Z897 81),(R u78 Z2370 78),Z4015,(R u81 Z897 81)⟩,⟨Z1187,Z2676,Z1187,Z1187⟩,⟨Z1562,(R u121 Z3037 121),Z1562,Z1562⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z2035 u39 39) u56 56),Z3500,(R u78 (R u74 Z679 74) 78)⟩,⟨Z970,Z2437,(R (R Z4149 u56 56) u120 120),Z970⟩,⟨(R u57 Z1254 57),Z2748,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1590,(R u57 Z3124 57),Z1590,Z1590⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1597,(R u121 Z3142 121),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u7 Z710 7),(R u57 (R u42 Z2070 42) 57),Z3598,(R u7 Z710 7)⟩,⟨(R (R Z996 u28 28) u148 148),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4158 u56 56) u120 120),(R (R Z996 u28 28) u148 148)⟩,⟨Z1355,Z2770,Z1355,Z1355⟩⟩,⟨⟨(R u78 Z287 78),(R u42 Z1730 42),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u78 Z287 78)⟩,⟨(R u12 Z765 12),Z2218,Z3691,(R u12 Z765 12)⟩,⟨Z1094,(R (R Z2567 u58 58) u178 178),Z1094,Z1094⟩,⟨(R u90 Z1431 90),Z2806,(R u90 Z1431 90),(R u90 Z1431 90)⟩⟩,⟨⟨(R u71 Z366 71),Z1822,(R u128 (R Z3311 u120 120) 128),(R u71 Z366 71)⟩,⟨(R u81 (R u65 Z856 65) 81),Z2325,(R (R Z3995 u56 56) u120 120),(R u81 (R u65 Z856 65) 81)⟩,⟨(R Z1151 u151 151),Z2646,(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z1509,(R u121 Z2936 121),Z1509,Z1509⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R u37 Z1911 37),Z3385,(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨Z917,Z2386,Z4048,Z917⟩,⟨(R Z1205 u56 56),Z2689,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1568,Z3052,Z1568,Z1568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1609,(R u121 Z3150 121),(R u1 Z41 1)⟩,⟨(R u7 Z720 7),(R u42 Z2122 42),Z3632,(R u7 Z720 7)⟩,⟨Z1014,(R u57 Z2493 57),(R (R Z4163 u56 56) u120 120),Z1014⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2776 u56 56),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1762 u66 66) u97 97) u106 106),(R u128 Z3247 128),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z778,Z2222,Z3752,Z778⟩,⟨Z1121,(R Z2592 u122 122),Z1121,Z1121⟩,⟨Z1447,(R (R Z2829 u39 39) u56 56),Z1447,Z1447⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1844 u44 44) u164 164),Z3319,(R u1 Z398 1)⟩,⟨Z877,(R u42 Z2335 42),Z4001,Z877⟩,⟨(R u71 Z1171 71),Z2656,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1554,(R u121 Z2942 121),Z1554,Z1554⟩⟩,⟨⟨(R (R (R (R u12 (R Z570 u10 10) 12) u28 28) u44 44) u140 140),(R u101 Z1938 101),Z3424,(R (R (R (R u12 (R Z570 u10 10) 12) u28 28) u44 44) u140 140)⟩,⟨Z935,(R Z2404 u39 39),Z4064,Z935⟩,⟨Z1220,(R u37 Z2706 37),Z1220,Z1220⟩,⟨Z1577,(R u57 Z3110 57),Z1577,Z1577⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u12 Z156 12)⟩,⟨(R Z728 u143 143),(R (R (R u42 (R Z2142 u10 10) 42) u58 58) u170 170),Z3651,(R Z728 u143 143)⟩,⟨(R u81 Z1054 81),(R u121 (R u81 Z2529 81) 121),(R u81 Z1054 81),(R u81 Z1054 81)⟩,⟨(R Z1388 u89 89),Z2796,(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u128 Z3294 128),(R u7 Z335 7)⟩,⟨(R u78 Z798 78),Z2266,Z3767,(R u78 Z798 78)⟩,⟨Z1129,(R (R Z2616 u59 59) u179 179),Z1129,Z1129⟩,⟨(R Z1473 u157 157),(R u57 Z2923 57),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R u12 Z494 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3324,(R u12 Z494 12)⟩,⟨(R u90 (R u81 Z892 81) 90),(R Z2353 u14 14),Z4011,(R u90 (R u81 Z892 81) 90)⟩,⟨Z1182,Z2663,Z1182,Z1182⟩,⟨Z1558,(R u121 Z3028 121),Z1558,Z1558⟩⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z2011,Z3446,(R (R Z621 u5 5) u14 14)⟩,⟨(R u81 Z958 81),Z2414,Z4145,(R u81 Z958 81)⟩,⟨(R Z1234 u120 120),(R u101 Z2729 101),(R Z1234 u120 120),(R Z1234 u120 120)⟩,⟨Z1582,(R u57 Z3117 57),Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1712,Z3211,(R Z164 u3 3)⟩,⟨(R u71 Z748 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3668,(R u71 Z748 71)⟩,⟨Z1083,Z2560,Z1083,Z1083⟩,⟨(R Z1393 u89 89),(R Z2801 u120 120),(R Z1393 u89 89),(R Z1393 u89 89)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u128 Z3302 128),(R u7 Z342 7)⟩,⟨(R u81 (R u65 Z843 65) 81),(R u37 Z2278 37),Z3824,(R u81 (R u65 Z843 65) 81)⟩,⟨(R u7 Z1145 7),Z2642,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1496 u89 89) u94 94),(R u57 Z2927 57),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩⟩,⟨⟨(R u12 Z500 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3372,(R u12 Z500 12)⟩,⟨(R u90 (R u81 Z899 81) 90),(R u78 Z2371 78),Z4016,(R u90 (R u81 Z899 81) 90)⟩,⟨Z1193,Z2677,Z1193,Z1193⟩,⟨Z1563,(R u121 Z3038 121),Z1563,Z1563⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z2052,Z3501,(R u78 (R u74 Z683 74) 78)⟩,⟨Z973,Z2439,Z4151,Z973⟩,⟨(R u90 (R u74 Z1328 74) 90),Z2753,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z1591,(R u121 Z3132 121),Z1591,Z1591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1604,(R u121 Z3143 121),(R u1 Z36 1)⟩,⟨(R u7 Z713 7),(R u57 (R u42 Z2074 42) 57),Z3608,(R u7 Z713 7)⟩,⟨Z1001,Z2483,Z4160,Z1001⟩,⟨Z1358,Z2771,Z1358,Z1358⟩⟩,⟨⟨(R u78 Z288 78),(R u42 Z1732 42),(R (R Z3237 u59 59) u191 191),(R u78 Z288 78)⟩,⟨(R u12 Z775 12),Z2219,Z3696,(R u12 Z775 12)⟩,⟨(R Z1098 u150 150),(R Z2588 u122 122),(R Z1098 u150 150),(R Z1098 u150 150)⟩,⟨(R u90 Z1433 90),Z2817,(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨(R u71 Z368 71),Z1837,(R u128 (R Z3312 u120 120) 128),(R u71 Z368 71)⟩,⟨(R (R u81 Z859 81) u89 89),Z2329,Z3997,(R (R u81 Z859 81) u89 89)⟩,⟨(R u71 Z1161 71),Z2647,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1515,(R u121 Z2937 121),Z1515,Z1515⟩⟩,⟨⟨(R u12 Z551 12),(R u37 Z1913 37),Z3386,(R u12 Z551 12)⟩,⟨Z922,Z2388,Z4049,Z922⟩,⟨(R Z1206 u56 56),(R Z2698 u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1569,(R Z3102 u122 122),Z1569,Z1569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1614,Z3158,(R u1 Z45 1)⟩,⟨(R u7 Z722 7),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3637,(R u7 Z722 7)⟩,⟨Z1023,(R (R Z2511 u17 17) u33 33),(R (R Z4164 u56 56) u120 120),Z1023⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2784,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1763 u66 66) u97 97) u106 106),Z3263,(R u71 Z321 71)⟩,⟨(R Z782 u14 14),Z2254,Z3754,(R Z782 u14 14)⟩,⟨(R Z1123 u94 94),Z2594,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1452,(R (R Z2830 u39 39) u56 56),Z1452,Z1452⟩⟩,⟨⟨(R u1 Z401 1),Z1866,Z3320,(R u1 Z401 1)⟩,⟨Z880,(R u42 Z2340 42),Z4005,Z880⟩,⟨(R u71 Z1172 71),Z2657,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1555,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z1555,Z1555⟩⟩,⟨⟨(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140),(R u101 Z1939 101),Z3427,(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z943 u3 3) u17 17),(R Z2406 u39 39),(R (R Z4075 u56 56) u120 120),(R (R Z943 u3 3) u17 17)⟩,⟨Z1222,(R u37 Z2712 37),Z1222,Z1222⟩,⟨Z1579,(R u57 Z3111 57),Z1579,Z1579⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u12 Z158 12)⟩,⟨(R u71 Z739 71),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),Z3663,(R u71 Z739 71)⟩,⟨(R u81 Z1060 81),(R u121 (R u81 Z2532 81) 121),(R u81 Z1060 81),(R u81 Z1060 81)⟩,⟨(R Z1389 u89 89),Z2797,(R Z1389 u89 89),(R Z1389 u89 89)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u128 Z3296 128),(R u7 Z339 7)⟩,⟨(R u78 Z799 78),(R (R Z2273 u76 76) u106 106),Z3816,(R u78 Z799 78)⟩,⟨(R u7 Z1135 7),(R (R Z2618 u59 59) u179 179),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1487,(R u57 Z2924 57),Z1487,Z1487⟩⟩,⟨⟨(R u12 Z496 12),(R u101 Z1891 101),Z3327,(R u12 Z496 12)⟩,⟨(R u81 Z894 81),(R u78 Z2359 78),(R (R Z4013 u56 56) u120 120),(R u81 Z894 81)⟩,⟨Z1183,Z2667,Z1183,Z1183⟩,⟨Z1559,(R u121 Z3029 121),Z1559,Z1559⟩⟩,⟨⟨(R u78 Z628 78),Z2029,Z3469,(R u78 Z628 78)⟩,⟨Z961,Z2420,Z4146,Z961⟩,⟨(R u57 Z1248 57),(R u101 Z2736 101),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1583,(R u57 Z3118 57),Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u42 Z1726 42),Z3231,(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨(R u71 Z749 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3670,(R u71 Z749 71)⟩,⟨Z1087,(R (R Z2562 u58 58) u178 178),Z1087,Z1087⟩,⟨(R u90 Z1421 90),(R Z2802 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u128 Z3303 128),(R u7 Z343 7)⟩,⟨(R u81 (R u65 Z847 65) 81),(R u37 Z2285 37),Z3854,(R u81 (R u65 Z847 65) 81)⟩,⟨(R u7 Z1146 7),Z2643,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1498 u89 89) u94 94),(R u57 Z2928 57),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩⟩,⟨⟨(R u12 Z503 12),Z1905,Z3380,(R u12 Z503 12)⟩,⟨(R u90 Z901 90),(R u78 Z2375 78),Z4034,(R u90 Z901 90)⟩,⟨Z1194,Z2681,Z1194,Z1194⟩,⟨Z1564,(R u121 Z3039 121),Z1564,Z1564⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z2055,Z3545,(R u78 (R u74 Z685 74) 78)⟩,⟨(R (R Z992 u28 28) u148 148),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4152,(R (R Z992 u28 28) u148 148)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2758,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z1592,(R u121 Z3136 121),Z1592,Z1592⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1606,(R u121 Z3144 121),(R u1 Z38 1)⟩,⟨(R u7 Z714 7),(R u121 Z2102 121),Z3610,(R u7 Z714 7)⟩,⟨Z1004,Z2488,Z4161,Z1004⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2772,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u78 Z293 78),(R Z1735 u33 33),(R u128 Z3244 128),(R u78 Z293 78)⟩,⟨(R u12 Z776 12),Z2220,Z3742,(R u12 Z776 12)⟩,⟨(R Z1099 u150 150),(R Z2589 u122 122),(R Z1099 u150 150),(R Z1099 u150 150)⟩,⟨(R u90 Z1435 90),Z2821,(R u90 Z1435 90),(R u90 Z1435 90)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1842 u44 44) u164 164),(R u128 (R Z3314 u120 120) 128),(R u71 Z370 71)⟩,⟨Z864,(R u42 Z2330 42),Z3998,Z864⟩,⟨(R u71 Z1163 71),Z2650,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1525 u14 14) u26 26),(R u121 Z2939 121),(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩⟩,⟨⟨(R (R (R u12 (R Z567 u10 10) 12) u28 28) u140 140),(R u101 Z1934 101),Z3388,(R (R (R u12 (R Z567 u10 10) 12) u28 28) u140 140)⟩,⟨Z924,Z2392,(R (R Z4061 u56 56) u120 120),Z924⟩,⟨Z1209,Z2700,Z1209,Z1209⟩,⟨Z1571,Z3105,Z1571,Z1571⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3178,Z141⟩,⟨(R u7 Z723 7),(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),Z3644,(R u7 Z723 7)⟩,⟨Z1025,(R u121 Z2516 121),Z4166,Z1025⟩,⟨Z1372,Z2786,Z1372,Z1372⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1765,(R u128 Z3291 128),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u78 Z787 78),Z2255,Z3756,(R u78 Z787 78)⟩,⟨(R Z1127 u94 94),Z2606,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1470 u157 157),(R (R Z2855 u103 103) u120 120),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z1870,Z3321,(R (R Z410 u10 10) u137 137)⟩,⟨Z883,(R u42 Z2341 42),Z4009,Z883⟩,⟨(R u71 Z1174 71),Z2661,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1556,(R u121 Z3026 121),Z1556,Z1556⟩⟩,⟨⟨(R (R (R (R u12 (R Z572 u10 10) 12) u28 28) u44 44) u140 140),(R u101 Z1941 101),Z3443,(R (R (R (R u12 (R Z572 u10 10) 12) u28 28) u44 44) u140 140)⟩,⟨(R u81 Z945 81),(R Z2408 u39 39),(R (R Z4110 u56 56) u120 120),(R u81 Z945 81)⟩,⟨(R Z1230 u120 120),(R u37 Z2716 37),(R Z1230 u120 120),(R Z1230 u120 120)⟩,⟨Z1580,(R u57 Z3112 57),Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R u128 Z1639 128),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u12 Z159 12)⟩,⟨(R u71 Z742 71),Z2170,Z3665,(R u71 Z742 71)⟩,⟨(R u81 Z1067 81),Z2541,(R u81 Z1067 81),(R u81 Z1067 81)⟩,⟨(R Z1390 u89 89),Z2798,(R Z1390 u89 89),(R Z1390 u89 89)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u128 Z3297 128),(R u7 Z340 7)⟩,⟨(R u78 Z800 78),(R (R Z2275 u76 76) u106 106),Z3820,(R u78 Z800 78)⟩,⟨(R u7 Z1137 7),(R (R Z2619 u59 59) u179 179),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1494 u89 89) u94 94),(R u57 Z2925 57),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩⟩,⟨⟨(R u12 Z497 12),(R u101 Z1892 101),Z3328,(R u12 Z497 12)⟩,⟨(R u90 (R u81 Z895 81) 90),(R u78 Z2365 78),Z4014,(R u90 (R u81 Z895 81) 90)⟩,⟨Z1184,Z2675,Z1184,Z1184⟩,⟨Z1560,(R u121 Z3036 121),Z1560,Z1560⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z2034 u39 39) u56 56),Z3475,(R u78 Z635 78)⟩,⟨(R Z968 u67 67),Z2435,Z4147,(R Z968 u67 67)⟩,⟨(R u57 Z1251 57),(R u101 Z2742 101),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1586,(R u57 Z3123 57),Z1586,Z1586⟩⟩⟩,⟨⟨⟨Z247,(R u42 Z1727 42),(R (R (R Z3232 u59 59) u64 64) u191 191),Z247⟩,⟨Z758,Z2198,Z3689,Z758⟩,⟨Z1089,(R (R Z2563 u58 58) u178 178),Z1089,Z1089⟩,⟨(R u90 Z1422 90),(R Z2803 u120 120),(R u90 Z1422 90),(R u90 Z1422 90)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u128 Z3306 128),(R u7 Z344 7)⟩,⟨(R u81 (R u65 Z849 65) 81),(R u37 Z2291 37),Z3866,(R u81 (R u65 Z849 65) 81)⟩,⟨(R u7 Z1148 7),Z2644,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1502,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1502,Z1502⟩⟩,⟨⟨(R Z519 u3 3),(R u37 Z1907 37),Z3382,(R Z519 u3 3)⟩,⟨(R u90 Z905 90),Z2382,Z4042,(R u90 Z905 90)⟩,⟨Z1196,Z2683,Z1196,Z1196⟩,⟨Z1565,(R u121 Z3040 121),Z1565,Z1565⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z2064,Z3547,(R u78 (R u74 Z689 74) 78)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4154 u56 56) u120 120),(R (R Z994 u28 28) u148 148)⟩,⟨Z1341,Z2760,Z1341,Z1341⟩,⟨Z1594,(R u121 Z3137 121),Z1594,Z1594⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2202732 ok2202732)
