import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100067101294636) (lf 155653) (lf 155653)) (lf 15369347237) (lf 132505178546321) (lf 3252619)) (node (node (lf 774704907479523460) (lf 15302459464) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040468655) (lf 53332555816989) (lf 3391789)) (node (lf 30238650343447) (lf 16711688345) (lf 130857454854310) (lf 3408225)) (node (lf 12819095707) (lf 44535120437257) (lf 132507192058031) (lf 14228185172))) (node (node (node (lf 1089541) (lf 13087719478) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 119311307415701) (lf 3178765)) (node (node (lf 927837191354318982) (lf 16643981391) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446957) (lf 1826911) (lf 3375425)) (node (lf 18143619751945) (lf 105565935550622) (lf 132506789404901) (lf 3285391)) (node (lf 35736342732817) (lf 876611) (lf 9445818464107210014896) (lf 100065759117336))) (node (node (node (lf 188423) (lf 13893107776) (lf 188423) (lf 188423)) (lf 15637815465) (lf 122060287959190) (lf 3375385)) (node (node (lf 11879587985) (lf 14362329174) (lf 11879587985) (lf 11879587985)) (lf 8855301943827497320616) (lf 53332689952801) (lf 3490121)) (node (lf 1946378259) (lf 811075) (lf 9150634525732254580904) (lf 3506553)) (node (lf 123708011454621) (lf 15906513101) (lf 17249018073) (lf 94568469331996))) (node (node (node (lf 79791760605864921497911300) (lf 15033172035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11068532859376786243596) (lf 136903762026697) (lf 3178789)) (node (lf 46730922074117) (lf 1396146124410372118) (lf 130307766132901) (lf 3424599)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 16175177901) (lf 11274616839)) (node (lf 11476967587) (lf 1958095) (lf 210015244632158) (lf 94569274638376)))) (node (node (node (node (lf 548899) (lf 109962706092076) (lf 548899) (lf 548899)) (lf 30239321546787) (lf 5839167571) (lf 3350935)) (node (node (lf 253969) (lf 13422805064) (lf 253969) (lf 253969)) (lf 16040452263) (lf 53332555702301) (lf 3309873)) (node (lf 84023517438318590189256710) (lf 21072527386) (lf 1908841) (lf 3514795)) (node (lf 14966841503) (lf 12101532530700077023240) (lf 62129856946257) (lf 1867783))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 120960776315028) (lf 3260687)) (node (node (lf 2214731785) (lf 117661971955796) (lf 2214731785) (lf 2214731785)) (lf 62125695639569) (lf 69825498701911) (lf 3506497)) (node (lf 1261025489527668744) (lf 21475369008) (lf 136905372803303) (lf 3441009)) (node (lf 53328528744465) (lf 1679555) (lf 9445818463007429755056) (lf 109961363914776))) (node (node (node (lf 1237127) (lf 15302393920) (lf 1237127) (lf 1237127)) (lf 7181017131) (lf 123709622509781) (lf 3490073)) (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 3691405347) (lf 1585320401457250336) (lf 3244363)) (node (lf 10604470418) (lf 46734412161093) (lf 7449960547) (lf 3416479)) (node (lf 7084274890716363292816) (lf 15906611405) (lf 2105565) (lf 13087506460))) (node (node (node (lf 1155085) (lf 15435874371) (lf 1155085) (lf 1155085)) (lf 8707709976289488486564) (lf 123709622395033) (lf 3260711)) (node (lf 14295408787) (lf 1581239) (lf 129757741613220) (lf 3359067)) (node (lf 1302559) (lf 1630279) (lf 1080994217999302828) (lf 12214255623)) (node (lf 24741763391523) (lf 62128917192781) (lf 17248952545) (lf 13087604776)))) (node (node (node (node (lf 1335429) (lf 123156845821996) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 51132995624981) (lf 3482023)) (node (node (lf 1187975) (lf 14362992726) (lf 1187975) (lf 1187975)) (lf 26941189365801) (lf 15101305045) (lf 3473719)) (node (lf 118209782145171) (lf 1581245) (lf 66527500755017) (lf 3424615)) (node (lf 35736342749213) (lf 8560226109437932765320) (lf 13577312605488510992464) (lf 16107044871))) (node (node (node (lf 10000375941) (lf 126456051843126) (lf 10000375941) (lf 10000375941)) (lf 57727112224777) (lf 1761367) (lf 3408145)) (node (node (lf 5436088337) (lf 131955623329876) (lf 5436088337) (lf 5436088337)) (lf 132503030849705) (lf 69825364418591) (lf 3195205)) (node (lf 10805780629) (lf 12953559217) (lf 128108608430249) (lf 3391859)) (node (lf 87046200935750735069642768) (lf 6241787981) (lf 203416228479026) (lf 117657945423896))) (node (node (node (lf 22541129293829) (lf 12885934144) (lf 22541129293829) (lf 22541129293829)) (lf 11678343330) (lf 123709622509769) (lf 3277083)) (node (node (lf 10403094675) (lf 16644866168) (lf 10403094675) (lf 10403094675)) (lf 1548453) (lf 9445746397716005191840) (lf 3178833)) (node (lf 15944730714125) (lf 117111747322053) (lf 1941613) (lf 3441023)) (node (lf 1335331) (lf 1695823) (lf 1810621) (lf 116558702215196))) (node (node (node (lf 24740957888517) (lf 16643981379) (lf 24740957888517) (lf 24740957888517)) (lf 1433647) (lf 9150593986187843240088) (lf 3408169)) (node (lf 14295441557) (lf 12953510041) (lf 13208364209916567371846) (lf 3162463)) (node (lf 2080595991) (lf 98531217821735768159698950) (lf 62129856929839) (lf 1597447)) (node (lf 11342749859) (lf 53331750363153) (lf 141303956119745) (lf 116559507521576)))) (node (node (node (node (lf 1335443) (lf 136350985551916) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 1531270608053633044) (lf 3383707)) (node (node (lf 1302663) (lf 15435874383) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 14832804045) (lf 3391803)) (node (lf 1253401) (lf 1548461) (lf 66528037642281) (lf 3195245)) (node (lf 53330676293663) (lf 630851) (lf 141303419363565) (lf 1106046))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 10920940888539839889416) (lf 1540278906820018198) (lf 3211543)) (node (node (lf 11879456909) (lf 15302574166) (lf 11879456909) (lf 11879456909)) (lf 132504104607913) (lf 122609909481630) (lf 3375433)) (node (lf 14563877001) (lf 1597507) (lf 136904835899593) (lf 3408249)) (node (lf 123708011454623) (lf 7315628109) (lf 3080313) (lf 131951596797976))) (node (node (node (lf 22541666230281) (lf 14227767363) (lf 22541666230281) (lf 22541666230281)) (lf 11068262641749675245580) (lf 136903762043033) (lf 3178785)) (node (node (lf 15944596496403) (lf 15436071014) (lf 15944596496403) (lf 15944596496403)) (lf 12617810068) (lf 7181492323) (lf 3391829)) (node (lf 10478164982626875818004) (lf 117111478853765) (lf 16175177957) (lf 10200743943)) (node (lf 6644097059) (lf 909391) (lf 210015244632158) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 13893173320) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 6376087579) (lf 3522857)) (node (lf 7822122132367603810436) (lf 2040001) (lf 131407277777095) (lf 3293535)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 69826438324327) (lf 13422878792)) (node (lf 11611218085) (lf 123709085556937) (lf 3187075) (lf 126455112319016))))) (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (lf 15369281669) (lf 8265082710607389065360) (lf 3285391)) (node (node (lf 918820095555379332) (lf 126457259802696) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452199) (lf 51133398294557) (lf 3522861)) (node (lf 47830836387863) (lf 1116998272919339160) (lf 1071984270166769830) (lf 3440993)) (node (lf 14966579355) (lf 57729796874249) (lf 131957436039342) (lf 14362402902))) (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 121510330671253) (lf 3162383)) (node (node (lf 1187857) (lf 16644694136) (lf 1187857) (lf 1187857)) (lf 62125695672337) (lf 53332690034775) (lf 3408193)) (node (lf 1261025489527685140) (lf 105565935485086) (lf 136904835916005) (lf 3309935)) (node (lf 53328528777233) (lf 876635) (lf 8892402629997261095088) (lf 105563317338136))) (node (node (node (lf 319495) (lf 116561118134336) (lf 319495) (lf 319495)) (lf 1400875) (lf 118761685827734) (lf 3408153)) (node (node (lf 14027071633) (lf 15302656096) (lf 14027071633) (lf 14027071633)) (lf 8855301943827497287824) (lf 53332555735073) (lf 3539273)) (node (lf 6107144219) (lf 1614019) (lf 9150666052578913616040) (lf 3539321)) (node (lf 123705863905425) (lf 14832738501) (lf 16712016089) (lf 100066027552796))) (node (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (lf 103915728511141) (lf 119311307448473) (lf 3309861)) (node (lf 46731190509573) (lf 170427993604118) (lf 129757943210180) (lf 3473751)) (node (lf 8117414157133615939724) (lf 7822338331541218279556) (lf 15906676941) (lf 11275395112)) (node (lf 11476983971) (lf 1712209) (lf 17249018097) (lf 100066832859176)))) (node (node (node (node (lf 9518817198302440767492) (lf 13892943916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 6107603027) (lf 3391749)) (node (node (lf 385041) (lf 14227767375) (lf 385041) (lf 385041)) (lf 16040583343) (lf 51132995575837) (lf 3359031)) (node (lf 84023517546408279781031942) (lf 172626681348122) (lf 66528037642343) (lf 3539297)) (node (lf 8191210140627843104918) (lf 12101532530700077006856) (lf 62129856913457) (lf 1867911))) (node (node (node (lf 78582687194285503361908741) (lf 117659958689846) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 57727649128487) (lf 118761551593620) (lf 3293455)) (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (lf 62126769446929) (lf 53332690001951) (lf 3522881)) (node (lf 88520954929301) (lf 21475368992) (lf 132506789404873) (lf 3457393)) (node (lf 53330676293657) (lf 13826097346) (lf 811091) (lf 10201194520))) (node (node (node (lf 1368199) (lf 126456722931776) (lf 1368199) (lf 1368199)) (lf 7181000739) (lf 119311441764553) (lf 3522841)) (node (node (lf 1812127763) (lf 15033417824) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 1585320401323032608) (lf 3260747)) (node (lf 1286173) (lf 46734143692805) (lf 7449960491) (lf 3359103)) (node (lf 8265006124671624773784) (lf 14832738445) (lf 2105533) (lf 109961632350236))) (node (node (node (lf 24740152582149) (lf 15436636262) (lf 24740152582149) (lf 24740152582149)) (lf 8707709976289488486540) (lf 136904298930329) (lf 3309863)) (node (lf 10537345173) (lf 1499305) (lf 1062977070777794724) (lf 3178845)) (node (lf 2214846491) (lf 56630687899719) (lf 1957999) (lf 12214919222)) (node (lf 24741763391493) (lf 53331750395921) (lf 17248952513) (lf 109962437656616)))) (node (node (node (node (lf 1597573) (lf 15302230060) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 51132995510293) (lf 3514795)) (node (node (lf 1302673) (lf 15033172047) (lf 1302673) (lf 1302673)) (lf 35737416622125) (lf 123709890928797) (lf 3506487)) (node (lf 118209782210711) (lf 12953559213) (lf 66527500754985) (lf 3457383)) (node (lf 53328528793629) (lf 8560262138234951729288) (lf 13577312605488510992432) (lf 16107233392))) (node (node (node (lf 11074117765) (lf 131953610063926) (lf 11074117765) (lf 11074117765)) (lf 57727649128457) (lf 52232641372183) (lf 3457297)) (node (node (lf 5436219409) (lf 136353669906516) (lf 5436219409) (lf 5436219409)) (lf 132504104607919) (lf 105784551419033653416149022) (lf 3211591)) (node (lf 14563877013) (lf 17248559281) (lf 136905372803301) (lf 3424627)) (node (lf 87046201075363972919820304) (lf 6241755205) (lf 2039929) (lf 123155503644696))) (node (node (node (lf 22541666164741) (lf 13422362691) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 136904298930391) (lf 3326235)) (node (node (lf 10403111059) (lf 1867902) (lf 10403111059) (lf 10403111059)) (lf 1548437) (lf 9445746397716005126304) (lf 3211601)) (node (lf 51129237069845) (lf 125907840344261) (lf 62129722712109) (lf 3473791)) (node (lf 2617548835) (lf 663631) (lf 17248919773) (lf 117658213859356))) (node (node (node (lf 42334217674757) (lf 16644595832) (lf 42334217674757) (lf 42334217674757)) (lf 3288719399) (lf 9150593986187843141784) (lf 3424553)) (node (lf 10537312389) (lf 16711688375) (lf 13208364209916567371814) (lf 3211615)) (node (lf 6375596059) (lf 127008023060679) (lf 69826572574823) (lf 1105987)) (node (lf 11611185315) (lf 62127843385361) (lf 141303419248833) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 11543756844) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 1531274456545656852) (lf 3178761)) (node (node (lf 1433735) (lf 15436734566) (lf 1433735) (lf 1433735)) (lf 26941055115281) (lf 14832803997) (lf 3440955)) (node (lf 18143619768341) (lf 1548445) (lf 62129453998121) (lf 3211631)) (node (lf 18143888220177) (lf 745549) (lf 141303419314385) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929608) (lf 122610110881991) (lf 3227927)) (node (node (lf 10805715081) (lf 126458199326806) (lf 10805715081) (lf 10805715081)) (lf 132503030800529) (lf 1843297) (lf 3408201)) (node (lf 7969714099905612644488) (lf 565315) (lf 136904835899561) (lf 3424633)) (node (lf 106113677893785) (lf 100344827939109294114897932) (lf 25233924200) (lf 136349643374616))) (node (node (node (lf 40133852274697) (lf 14228676692) (lf 40133852274697) (lf 40133852274697)) (lf 11068532859376786292772) (lf 123709622493385) (lf 3277089)) (node (node (lf 46730922074131) (lf 136355548954736) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 6913024035) (lf 3539285)) (node (lf 10478164982626875768844) (lf 125908377247941) (lf 132507057823949) (lf 10201653272)) (node (lf 6644129827) (lf 1712335) (lf 25636626542) (lf 131951865233436))) (node (node (node (lf 95118293049477) (lf 116561655005256) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 12765570287955625000986) (lf 3195179)) (node (lf 1237015) (lf 1384601) (lf 131407277777063) (lf 3318163)) (node (lf 12819112095) (lf 1646665) (lf 69826438324271) (lf 1695751)) (node (lf 125905692598437) (lf 132505178579145) (lf 3195139) (lf 131952670539816))))) (node (node (node (node (node (lf 286739) (lf 11543273516) (lf 286739) (lf 286739)) (lf 8412490009117514285188) (lf 8855378520966094717072) (lf 3293443)) (node (node (lf 918828891648401540) (lf 131954818023496) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226795) (lf 53332555767885) (lf 3178801)) (node (lf 47832447000599) (lf 21072592938) (lf 127558852591782) (lf 3473761)) (node (lf 12819095703) (lf 12101532530700077023300) (lf 131407076245678) (lf 15033171975))) (node (node (node (lf 4630585349) (lf 12214460470) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 120960776315076) (lf 3211535)) (node (node (lf 1140957193) (lf 1032271) (lf 1140957193) (lf 1140957193)) (lf 35737416572945) (lf 69825498701915) (lf 3440961)) (node (lf 1261021641035644936) (lf 1581121) (lf 128108608659657) (lf 3342703)) (node (lf 53330676293661) (lf 12175328519692063703106) (lf 9445818464107209818288) (lf 10201096216))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 3154485291) (lf 999917878962077846) (lf 3424537)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 8855301943827363070096) (lf 1585320401457348688) (lf 3162443)) (node (lf 10404368998033204142098) (lf 1630403) (lf 7449976939) (lf 3187075)) (node (lf 123708011454617) (lf 15906480325) (lf 140754200363224) (lf 105563585773596))) (node (node (node (lf 110512261243017) (lf 1867843) (lf 110512261243017) (lf 110512261243017)) (lf 103915728511117) (lf 136903762026649) (lf 3211559)) (node (lf 117108257235091) (lf 12282290327) (lf 129757943210148) (lf 3490135)) (node (lf 8117414155484147122316) (lf 8412634141899923931268) (lf 15906676909) (lf 11543085063)) (node (lf 93469629776035) (lf 53331750395977) (lf 17249018081) (lf 105564391079976)))) (node (node (node (node (lf 1106053) (lf 116559775957036) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 5704933395) (lf 3424517)) (node (node (lf 647185) (lf 14228774996) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 12839366271999406604316) (lf 3408183)) (node (lf 118207768879251) (lf 172626681348122) (lf 62129454243913) (lf 3195235)) (node (lf 1318945) (lf 8560262142083443769540) (lf 62129856716849) (lf 15435874311))) (node (node (node (lf 11074084997) (lf 123157516910646) (lf 11074084997) (lf 11074084997)) (lf 57727112241161) (lf 120960574849172) (lf 3326223)) (node (node (lf 5435957257) (lf 15302557780) (lf 5435957257) (lf 5435957257)) (lf 91882494582086001678942224) (lf 69825498701855) (lf 3547567)) (node (lf 10805780631) (lf 175926222913568) (lf 132506789404841) (lf 3482023)) (node (lf 53330676293649) (lf 1679437) (lf 811059) (lf 13892780056))) (node (node (node (lf 1630343) (lf 131954281152576) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 136903762043093) (lf 3195163)) (node (node (lf 82814444134824463330082835) (lf 15436906598) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 417827) (lf 141302345441441) (lf 3342667)) (node (lf 18143888236565) (lf 46734412128261) (lf 7181459499) (lf 3383707)) (node (lf 8265006124671624741008) (lf 15906480269) (lf 1941725) (lf 10469629980))) (node (node (node (lf 24740957921293) (lf 16107044931) (lf 24740957921293) (lf 24740957921293)) (lf 8707709974640019669132) (lf 136903761928345) (lf 3326247)) (node (lf 117108525703317) (lf 1499289) (lf 1892455) (lf 3195229)) (node (lf 2214846487) (lf 98530627489893313900199942) (lf 62129856929895) (lf 12885426183)) (node (lf 10773096719422698307588) (lf 62127843418129) (lf 17248821441) (lf 11274936360)))) (node (node (node (node (lf 1204359) (lf 126455380754476) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 1531274456545771588) (lf 3522821)) (node (node (lf 1433745) (lf 15034081376) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 15101305037) (lf 3522871)) (node (lf 6715326495144419672198) (lf 12953559197) (lf 57731273269289) (lf 3211625)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 13577312605488242360368) (lf 16643981319))) (node (node (node (lf 13221601413) (lf 136351656640566) (lf 13221601413) (lf 13221601413)) (lf 10920688686960707141640) (lf 1540282755446358086) (lf 3490065)) (node (node (lf 82209907429036952849055752) (lf 14228111444) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833321) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 10805780617) (lf 17248559265) (lf 132506789388489) (lf 3252619)) (node (lf 123705863954589) (lf 7315497029) (lf 25233924200) (lf 15302066200))) (node (node (node (lf 40133852209157) (lf 13423370312) (lf 40133852209157) (lf 40133852209157)) (lf 26941055131685) (lf 136903762043081) (lf 3375389)) (node (node (lf 84672462880915) (lf 131956831289446) (lf 84672462880915) (lf 84672462880915)) (lf 1351829) (lf 9445746397715736690848) (lf 3342673)) (node (lf 51129237069837) (lf 112713432342661) (lf 62129722466349) (lf 3506559)) (node (lf 2885984291) (lf 647239) (lf 15906611389) (lf 123155772080156))) (node (node (node (lf 42334217805837) (lf 1597566) (lf 42334217805837) (lf 42334217805837)) (lf 7449485359) (lf 9150593986187708924056) (lf 3457321)) (node (lf 14295474325) (lf 1581225) (lf 13208337187768711561254) (lf 3244383)) (node (lf 6375596055) (lf 7896134315035445444742) (lf 62129856897071) (lf 1597575)) (node (lf 125905692565667) (lf 62128917192721) (lf 1157561459784024256) (lf 123156577386536)))) (node (node (node (node (lf 1597603) (lf 105565330604086) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 121510599237829) (lf 3227913)) (node (node (lf 1433759) (lf 16107044943) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 14832738461) (lf 3522875)) (node (lf 13745439023113) (lf 12684992669) (lf 66527500509225) (lf 3244399)) (node (lf 35736342732825) (lf 876621) (lf 141303419117745) (lf 92369177608216))) (node (node (node (lf 1105927) (lf 109964048269376) (lf 1105927) (lf 1105927)) (lf 10920940892388331913224) (lf 122060287959238) (lf 3277079)) (node (node (lf 11879456905) (lf 131955757547606) (lf 11879456905) (lf 11879456905)) (lf 132504104607889) (lf 53332690051153) (lf 3424585)) (node (lf 1269787) (lf 581699) (lf 128108474212521) (lf 3449251)) (node (lf 123705863938201) (lf 14027432133) (lf 25233924200) (lf 10201579544))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 90673421184014633310388236) (lf 136904298930389) (lf 3391779)) (node (node (lf 15944596496389) (lf 16107159664) (lf 15944596496389) (lf 15944596496389)) (lf 170427993702438) (lf 7181459491) (lf 3359063)) (node (lf 88521223348365) (lf 117111747289221) (lf 132507057823917) (lf 10469212167)) (node (lf 87650737709102135901454371) (lf 1695943) (lf 25636626526) (lf 136349911810076))) (node (node (node (lf 112710479093893) (lf 117661166649416) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 1810525) (lf 3309867)) (node (lf 30238247673875) (lf 2039977) (lf 131407143297191) (lf 3342687)) (node (lf 14966595743) (lf 44535120453701) (lf 69826438291503) (lf 1695879)) (node (lf 15369314469) (lf 132506252353741) (lf 3219847) (lf 136350717116456))))) (node (node (node (node (node (lf 548883) (lf 13087637548) (lf 548883) (lf 548883)) (lf 1368103) (lf 8855446076609906966672) (lf 3326211)) (node (node (lf 139271) (lf 136352864600136) (lf 139271) (lf 139271)) (lf 16040452267) (lf 53332555767837) (lf 3260721)) (node (lf 47832446984211) (lf 21072592922) (lf 130857387475110) (lf 3490145)) (node (lf 14966579351) (lf 12101532526851584983048) (lf 1974385) (lf 15033491552))) (node (node (node (lf 2483200005) (lf 13893025846) (lf 2483200005) (lf 2483200005)) (lf 57727112241189) (lf 990910679573102740) (lf 3244303)) (node (node (lf 5435957261) (lf 1695870) (lf 5435957261) (lf 5435957261)) (lf 62126769446953) (lf 53332690034719) (lf 3473729)) (node (lf 1261025489527685128) (lf 175926222913568) (lf 128108608659625) (lf 3375473)) (node (lf 35736342700049) (lf 1695949) (lf 9445818464106941382832) (lf 13087473688))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 3020251171) (lf 122060220711062) (lf 3473689)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 450611) (lf 1585320401457348640) (lf 3195211)) (node (lf 10604478619) (lf 1613893) (lf 7315742763) (lf 3219847)) (node (lf 123708011454609) (lf 13758931085) (lf 2105581) (lf 10469531676))) (node (node (node (lf 6198790635083801870468) (lf 1867971) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6936768500368374268044) (lf 136904298930377) (lf 3227943)) (node (lf 10537312403) (lf 104465886920854) (lf 127558718357668) (lf 3539287)) (node (lf 8117414157133615890572) (lf 8412670172895966150788) (lf 15906480301) (lf 11543830572)) (node (lf 1351717) (lf 62127843418185) (lf 17249018049) (lf 11274838056)))) (node (node (node (node (lf 1204357) (lf 117659287601196) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 1744981) (lf 3449251)) (node (node (lf 9961593105864873607174) (lf 14362001487) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 12839352759550854397980) (lf 3424567)) (node (lf 118208171548823) (lf 12953559197) (lf 62129454243881) (lf 3359079)) (node (lf 18144022470681) (lf 7969930299079227113608) (lf 62129722499121) (lf 15436144742))) (node (node (node (lf 13221568645) (lf 15302311990) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 990910679573102740) (lf 3375377)) (node (node (lf 3288604689) (lf 126458065109076) (lf 3288604689) (lf 3288604689)) (lf 91882494649641645491191824) (lf 69825364451415) (lf 3178821)) (node (lf 14563877015) (lf 175926222913568) (lf 136904835915977) (lf 3359091)) (node (lf 87045020344130017658339344) (lf 5436448837) (lf 679987) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 136352327729216) (lf 1122313) (lf 1122313)) (lf 11678351531) (lf 119311441764505) (lf 3244315)) (node (node (lf 10134659219) (lf 16107995248) (lf 10134659219) (lf 10134659219)) (lf 417811) (lf 9445746397716005191888) (lf 3440973)) (node (lf 51129505521691) (lf 11953832472922519257092) (lf 13355938164705535475754) (lf 3408255)) (node (lf 8265006124671490523280) (lf 8707854109071898083468) (lf 1941693) (lf 13892812828))) (node (node (node (lf 42334217707533) (lf 16107724912) (lf 42334217707533) (lf 42334217707533)) (lf 8707709976289488437388) (lf 9150593986187843240136) (lf 3375401)) (node (lf 10268876933) (lf 2039991) (lf 61029808365639) (lf 3277149)) (node (lf 6375612447) (lf 98531217785703672605851654) (lf 69826572574827) (lf 12886007872)) (node (lf 1315075282931302404) (lf 62128917192777) (lf 141303956250849) (lf 13892911144)))) (node (node (node (node (lf 1335431) (lf 131952938975276) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 1531274456545771540) (lf 3547567)) (node (node (lf 1695889) (lf 1867983) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 15101304989) (lf 3359035)) (node (lf 7896026205551489900678) (lf 12684992669) (lf 66528037642313) (lf 3391851)) (node (lf 53328528793625) (lf 8560262142083443753096) (lf 13577312604388730732592) (lf 16644104312))) (node (node (node (lf 11074183301) (lf 12214845494) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929636) (lf 1540282755446358038) (lf 3358995)) (node (node (lf 10805715085) (lf 123159664394326) (lf 10805715085) (lf 10805715085)) (lf 132504104607917) (lf 123160269275294) (lf 3342663)) (node (lf 14563942553) (lf 9445602264933595480224) (lf 132506789388457) (lf 3375481)) (node (lf 123705863954585) (lf 5167947789) (lf 25233924200) (lf 126454038577176))) (node (node (node (lf 40134925950981) (lf 1695811) (lf 40134925950981) (lf 40134925950981)) (lf 59926403915789) (lf 119311441666201) (lf 3391773)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 12684927125) (lf 9445746396616225063072) (lf 3375445)) (node (lf 51129237020685) (lf 125908377215173) (lf 1639370194860736556) (lf 3539327)) (node (lf 2886000675) (lf 778319) (lf 140753327849660) (lf 15302098972))) (node (node (node (lf 9887797112474236461060) (lf 13422420040) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468971) (lf 6376104027) (lf 3506473)) (node (lf 14295408773) (lf 1581209) (lf 13208364209916567142438) (lf 3277151)) (node (lf 10805829787) (lf 8486430125394151096454) (lf 69826572574767) (lf 13422362631)) (node (lf 15369281699) (lf 101553901283135817486237712) (lf 3162371) (lf 15302197288)))) (node (node (node (node (lf 873787397950718084) (lf 12214362166) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 121510599237781) (lf 3326217)) (node (node (lf 1695903) (lf 16107823216) (lf 1695903) (lf 1695903)) (lf 35737416605713) (lf 1008927826794610844) (lf 3350935)) (node (lf 18143619768329) (lf 105565935550638) (lf 13282196226605860044872) (lf 3260783)) (node (lf 53328528777241) (lf 745539) (lf 9445818464107210014928) (lf 94568200896536))) (node (node (node (lf 73735) (lf 12885549120) (lf 73735) (lf 73735)) (lf 15637749925) (lf 999917878962077846) (lf 3326231)) (node (node (lf 14026940553) (lf 136353804124246) (lf 14026940553) (lf 14026940553)) (lf 7084346957107568115856) (lf 53332690051105) (lf 3457353)) (node (lf 2080612379) (lf 680003) (lf 136905372803273) (lf 3473785)) (node (lf 123705863938193) (lf 14832771277) (lf 17249018089) (lf 92369446043676))) (node (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (lf 11068532857727317475340) (lf 123709622493337) (lf 3522851)) (node (node (lf 46731190542357) (lf 16644030584) (lf 46731190542357) (lf 46731190542357)) (lf 170427993702422) (lf 13060772241828601151522) (lf 3408215)) (node (lf 103914654638229) (lf 125907840311429) (lf 16175177933) (lf 10470088732)) (node (lf 11208532131) (lf 1827023) (lf 210015244632158) (lf 10470015004))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 53332555817045) (lf 3326251)) (node (lf 47830433718291) (lf 2039961) (lf 130857454854342) (lf 3375457)) (node (lf 10671579287) (lf 57729796874309) (lf 110620845065368920025317422) (lf 14227767303)) (node (lf 11611185285) (lf 132506252353737) (lf 3227907) (lf 11275321384))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ce0c6819d13e61ef2518c1a50d5523e647c82f50ffd23e647c88d28bfb04a409180590bf928be1e083bf0bad259e20485bb12ce105a47cc613111221d445383ab0ac60d4c27184e90a1214e4292853503ce080446f88d911ba206c14e88f9140708dc4c8c9910ce923e610882e9106d184e3098875114e0eac46985631406237c2f385e310a22374517820103fa206c3ff829911f128be2df84e491f3146c0f382ff0f7a017c19488f9047919ce39e86729407184c43a88a70756234c2b18a0310a217ac2f688dd1196145c1f785bd0e7e184433a86bf05ea1ffc51781e70402206c14e823d00be0bdc3de4a2f85ea1ffc274834705ee0e2c02f87bc9407184c2e58875114e0eac4698563145e1ffc0fe84e509d214dc50183c70482237439d826f0c1e206c35288e0945f184c2e58875114e0eac469856313761cec30786a5139a0ca2516c20105b127361478299103608041378649878e13a2309c875114e0eac4698563139a237c309831106360c6442887df0c92206a4c5c299131528ae29084e49317262c4dd464985a2139432487bd033a28ac3ff8a030a6e1cec46e860f05421a941934a2b8a1228a2324c50905f628a43ff4613939a237c43a88a70756234c2b185d713a6239c1e188cb0fbe138c2748509040207f440d87ff0b7a1d04309864914461ef417b885114530a644ee4a2381be28324e6c8d310ea229c1d589cd1445289e49e84ca944b0b1c1088a25139d273629988dd0a46236429d87ff0a120bbc17f82f90b8620dc3de8851058e084402f82a7139a28964a9823a9447158c27284e305a22552510c23d143f0cb447cc8f90ce5287647c86bc94370fbc26546c98d920e9250cc19d0655285e0d582a700be08f409486750e5a191a50ac1ab024505fe069817e942706341954a11854e0ca2507c1ab140d28360cf8a069417119c504c5390b89281e02f8128940b06340ce81a50f7a232c23584d692d325a44694a038a1216ea500c53d09c927fe29384e493fb0d4c27149fb8b720a844ed49f9879a059a4fbc56311a527d615c85a893e711a44d149f18ace175a4f7c56309c91b2e0f5823c8c070e9430186ca93db23644f5c0fb131927a603f826e8bfb0b1c07e8101001617ec2fe8625011e279e10682dc82ff05fc0a449e580be16f44f0812493c716f409189e18e82277e384864893bb16f44edc73b0c1e1a9419449d9864e275e47c8644921b06dc48649d58a360fbc1c449d391de175a4e8c3730a4a14124e7c21105b927364ac88d905ba08443ff853b0b89272e020804305c127260e783c3075510be248845d085d1b763a686dc938f14944b749c58f9e1f241d546c585620282031c06306b20e4a159c2bd056602822fcc5f90d8a0e924e1c573138312a42ef49bf8e8e17ea0e7c5d70abe0eaa0e5c1cb0126073a055c0ab01520cb24dec183096d0e161c380ad070926ee28e85bc937322c42f488aa936f0dcc22349b58d8e0e924cdc0f5133526ce2a6830c936321242ac884c935f1a844d6c6190d2e0c1a4d5c63f074a182630486cc935312a42ee474b8c321d2c2ee49a78a7e17124d2c31b05b1268e1fc84d693430ffc23484d6933f1f744cec0ed1337126c21449998632265e0f982d892d708044b546578e92195a4cac319132715842eb49918b6e263e308873e931b0dcc221498b91f60cba4c4c55909c9261e39c85b8930b007c1a18345072509fe13f817b0141260e2f2884692e325c44b64981899625fe307870292fb23c42eb497b881210624bcc32d12131a94307873b0b711aae19689090d5525de1ab84ea83f707ec4b549758c7219363a3864c8d031d24340497381d203524b8c9670b7525be1ab84e692db121c20d467b8c721d1c33d496b8aca13924b4c35309d1259e36c873890b7216c00f49658a1616da4b1c781111a02824b0c0f1085d257e17f82fb0ff925762368457117d19a6390866892b724d419449598a4617124abc9290dfd25561e185d692a723fc3374951853220224a7c2df02462536345874d0c81252e04783a50c4a1d1c3634949868e10aa4a3c4930851251629985c492870f142eb494188ba24fe2488428927b1aa4383c7090e0d24ee2c985d9127324a4393493787920eaa49ac5db121f243c3a549178d56245c2ee47118e7a1c42499c49108be10a234ac6170d2924c60d2832a925f121c0d284c6925b0354495c13d060d24a63a6874a924f0a9c19649258e7a1cea491c5270a0124860bf80d30229247e25484c6923b0a640ce832e923707dc101801e923312842ec49178c2e1d5a48ac7510d1f1cf434749138ea21cf4370491183560cb2487c74d0d4103960728428921b070c050472f8e5e16c230dc08f00c2188c3a2861a92171adc316c08f0c1218b2484c5bb0c2e1d0a2aec55d04021392483c1ab06550786137826b03c20942482c8ff0e6d1c3e3a6870e92070a64108832705ba240635088ff8e9a1a2a47ec32b11f71cec47cc73d0d4923de0ad815900e2050409f88f58016023c2fd87470c49180600585ff8c0217fa479c6170d5523c624c83aa8db31d2436c48ef892a0eaa476c0d705b123ae00583a50bfe1cd436441bf8c461d1434241b5837e06d405044f3842213cc474c5ad05b9239e24e83aa89130fa424484ca8947120425184c691cb0d5c21248e39032236c470c2a10651) (q (ReplayFast.packedGroup 6 0x1f2400f470990ce007a37dc875003d1be63f4801e8de3201c00f46ed90aa007a34fc771003d0d161a2801e86730ce400f43a98752007a1a1c343003d181e34f86068cdb1a7c33646538d3e194a31fc69f0c7d187e34f861e811f1bec047400b8df6002a374c6fb0df11b96390871e8ccf1cd4333463b8e6a18ea35ac7350d69137e3a384de8d9f1d1c4da45fb8e8e17ea360c7470e311afe3a386ec8d631d1c35846158e8a1852356c7450de1077635681dc80571ab401546798d5a19e2341c6ad0d0516c639e85b08c171cf430546bd8e7a1af2318c7490c61153e3a4854e8c5f1d2431746058e92181234cc7490d31189e38486268cbf1c24372465d8e121b02315c72d0c5518de396872a8c6b1cb438946338e5a1afa23dc74d08f503363a680cc8b631ccc2d846318e6216c22a7c7170a9d137e38684de88f71ba423d43bb8d9e0eea0eec65f03b918be32e81dc819b18dc06640b58c6202d2315c6330169189e31a80b48c4718bc05a408f8c56023a30ac623011d1836313808e80571854015460b8c1a00aa302c60b0055002e302800a8c0f181c0054937940a24da50bc51b142d25060208940874b0f641d2473b8a2e1cea4e4c3431391186e01f861a94db11544c6406388c6018a535c2c705bd08660218218842f010c10b44df8682137a1fbc3d307ed0d3e19d834e8aff0f642bf44b587ae12d2259c3d70965018601f806086e301141b8436f808a0dba1b6c04506d9042e020810a82130104084436386860d8a033c04700cd10161ed840488070f6c201440787b6101a08ac0490229045e02481168443012c11044b787be12da1b2c34306c9160e1f0858289730f7c25c4379868a0de21bac34506e916161f0858486ef0d141bb49bd87be26f2490c049124129a6223889094cf0dcc27f4a658812041421b4a638a8a1762314c629011d298608489bf801626fc31c472f827a058a2fdc5fb00151c6e10882388d8f1464467469d8b22165c2b782a912951a5e356869c8d0f1d3434b427f818209fa068c16301a2059a2ffc74d0e5d0c860a2800b0bfe193a18fc321013a0c7a1d2c3a50afe1b1c3a3871a8cff24a439b465b8d0e1c8432d4609849a0e94304867e94bf128421e4a5d828a00141264a5b87920f2c13543bf877e0f242d24a59896212bc4a54a5594aa023a1bec4c506fa10d252bc56b0a0d295631187450cb1294e1ef83db09a911161b9844494a3081c10889d1102918a63908628948b10cc27a4937948a24da1b3c34306cd293e0868440949b102420b4937926e16a2525c56b0bb529261e183bf071924662b58918947b28f428e85110ff129161a18345071928f63f58513110528161f083db0b4d280628c85b693fb14d427149f781f627ce25084408bef1d142fb800a92ff149427f461d8e6a1872370c105033e10dc263897f0dc127b622984408d9b1b341d249d393b2049a4c0c1cf116925f6225842892d323f42dc473b87de16f44c0873a929f1c0c2654901858e0c9c48088e69283040407e88f49237017c1f7838a91f3128422348f1841613d2473c10505bd06fe0df808e9037067c26546458e7a1912345c8d30c970b5c2e388a710ea073c45a88f107561e641ad84e9085a03a448d46178c2e192a312c2d312811866312808e85af234c4538875039e22d447883ab0ac60d6c4be842d05ae13a2309c347070d183e21281330859073e43a88a70756206c30987df11ce073c307461391f221444b488df05de20dc16382ff0f7a28043ff86131112253c0ce88c108aa0cac35086190d160b7c4e789ec931f1a9434789ce903725a446f8a010ffe23e44288613111221d445383ab0636172c2e883190fbe206c4c788cb034a0bbc4a788371182291c22a88d9139b14bc2e2498f93e6119c2e282ef0a5e292441b496994021ffc47c88510c26222443a88a7075627f40e789cd0636174418c87df10360a6451888cb13e61aaa307c9f70bad073e0e78613111221d445383ab0b8e25a21fcc07f04d9073e50087ff11f22144309888910ea229c1d583f911ce0c6c16a860f051e0a9c14c88dd1036157c1fd81cf0bc601fc46f816503c209ac0bf8283050e0a142d182e70a5620dc46c88ef842228f2307c60f11f20ca44284675931e19d2307c8f910a21a94307873b11de1ef450281ab1196274c4694a41858e0b72477c2ff11dd274e1fc831b0c26222443a88a70756158c1a989d309c6179428485bd11bd28161fc831b10ea229c47388f910a2184c44483ab11a6158c1a985d709c614242df8a4091df237c4fe85bc87f30b4447c88510fbe28043ff8613111229144e688df08aa0fe446582ff0f7a037c1778837058e286435086a50c32183c3458645139e27b450a46118c2219d21fcc8f910a228043ff8613111221d445383ab0bca23bc1fc8a050bae171417785670a5e20dc40d8a4991b2291e163890293fb184c4448875114e0eac28488d30ac627f24e6c8d314021ffc47c88510c26222443a88a7139a0eaa522c8f910a21f7c50087ff0c26222443a88a7075623044a788df11a627362b18353139a138c521c50913b9253e17782ff106e1ef41638105033a037c4a74a418d56237a500c875114e0eac309888911a6158c0fe8a00947f0a843554a3d858e0b7451dc68b0c3228e639b85b8946f24142dd4a358e6e16ea519c27b049d) (ReplayFast.packedGroup 6 0xa643d3875d0f9a1f1c3e582c700be0ca435086a50d5223fc34389290c8a19cc38388e70ec61f4c22987d503561e6409380db01c204040b587710202250430083f10dea132c264847f096905ae1638305060e17741238479064100ae3b9877902d629d453b802b106a29f617c881c93cb007400d87209307179c4c1485f93ca217a53bc7e505f21ff253ac8190cab0be4401416b8f460be43dd402b805629dc42788710f2a22843ee80df02d617b42f588df1192236c243819f053a29e4091812901f604145388a75117e195433786ff0e4e14240ad84c7094210fc1b988d7042215cc11b82570b2529e616386410c8623fc343865705ba1d8c0ad820900da23da0b5c2c711421e5443882d714f221bc535805300b21a34349869913be0c1c182812302d605041238a7b848a23d253cc0fb020a22fc220898d0942235c2ee8915139d29de4f285e70bca20e441f87c5108e037c243819f140a29d429c8848940b21bc5028105108929d60278a7311fe29c45354a738dae1bfc20d84cb068e0f8c1cb4a7180b2014c16388ff0d0e0b743b18a6f84122502502c2c710de04a407d864111fe273c536884a93cb28244dac2f9109121ce2a885d7062221223e4c509047608443e4402b8056213c44387dd01be26d42f685eb119221cc46d49b581be221c02f88a110e20b5c4378105117e037c163805f01f6110425085dd0eae1d3c34a86970c2e1b6416e8763060e04a4104814f033625044a7c34b083500ae015891f85f21f12015c0df10ea00ac485c10512061904092805f10bd240e082874c90eb037c2f385e50bc620f4423884d10e7121c0cf8a0d10c70fbc322894e8057037c2e2885f00be218c0cf818f0336219c26b802b10df0494320874d91fe29aa015c3e30a1200ac02f866f0d7221ac1c4838b067a0f541a58941041a0a4411d402b8082017c16380df11fe1a1c3b189cf10b60e24361867910d61d34038834b03d600aa3a6c2f9107220fc3a6486390be017c2e2850901be04a432086430c8e191447f86870db21844381886310ce121c265841b07e20d2c4358a6b01be121c20d833b09960f4c3a6486b841207a411c486381be017c09486470c821a1c47f850909ae0f8c535805f008204041638763139e218a433c2f9108d218e319838910b60a6c036862a90bf0be441e485b87aa242c1b847798ee61de440088350fc61e843e18299033a0cbc35487070d4a191406f81230252017c411885b10aa17944168837090e247a42dc0fb105621542f2882d090e27cc2634855941220ba41dc9cf0b8a14bc40a47c98a5e14e446647798f9220ec3e087dd0f361efc14c82c706521a8447f88e7139e1f4c3bc87d8907720ec3f087ed0fce1e743fe82c71432037c0ce86a10d461a9434386570c8a048c42d880700e2215242dc06d10ab056c24387f50bca28243fb483b90761e7c3d287590f561eec14c82c706521a8435488ff0d0e24a438389cf0ec61edc3ba878b0f661ee424381a509121ef426584c7060a12b425285db07ea152c4a5483b81be067441d82c714321a8435288ff0c8a239c4e78123101e27ac40a483b833a037c14c832f0d4a191409180fb020a1e4c45f8a47131a235a3c9c19d01be0a6419786a50c8a04a402c805302461aa438386a30db21a8434388ff058e291c3b18793020203f441d87450bca1714297889910d2250241dc0df090e132c20d83d3067625023e4c7c90f821f743cd87bf0f960a64163805f06521a8435288ff0ce6273c3ec878b0fb6146c11e81e70fae208629184e709ca0f141b147c98f921f843f687e70fd61e741638a1901be067435086a50d0e1914091812900aa016c403c74d0fd3091c182474d858e1d344a047c98f4e1e3c3dd47a781be06743ccc32b0d421a9447f86870c8a048c094805300be0164429887710121d8c16389410f27082416e478f8f3e1ea414c82c706521a8435488ff0e0e273c3db87750f66121c3c581a509960fbc3dc478b8bc61e1e29485c48eeb17944ac87b48ee71ebc3f888b310521f4440687730eea1e0644588591432067414c86a10d4a1aa448086870c8a19cc454876308aa114c43d88ab00be283409380dd0efa1dc44a0477d80da0fc4313477994d603ec5364773901a1f443f887af0ee61dd617c88428ee70b1c50c819d05321a8435286a91206240447f86870c8a19cc45788a90ec61dcc43d898d01f629aa3b9c05f0e921dc610481e904691d26445885900be04a4093874901ba25023b1c2c70e9b0914182474980da189c1f183f307e222ac4dc84d68e8f1fb43f388f48e8b2184449878511e90f261e483c508591cf600d87168e6b0d0c2164083806a020a399c01b0e311cc628e89e4803f1e4c00f472d8f0e1cb2395c75b0e551c863cb87208e3f1dac38f47198ede1c6238bc78110b51c4e3c187168e1b1e3c38947098ebe1c3237dc78b0e111be63cc86fa8de31d8c37c46ed8ece1bc234fc7790dd90eae3be83aa807b00f434f4345809a0d1219cc77306710de61ee837886eb0f741ba437787ba0dda1b8c3d506e10dbe1ea836e86db0f541b64371867a0dc21b7c33d06dd0db619e836c87571dd41d5401d803a0eaa009c0130755006e00d83aa803f21bc00f472d90c6007a395c7a7003d1c86439801e8e3f208400f47199076007a38bc85f003d1c4e435801e8e1b))) (q (ReplayFast.packedGroup 6 0x15444958a6b1346032c0b881eb02d5093e127831b058e1d9c2f285e3124e1a8435286a70d5223fc34389290c8a1af438388e7118226bc37288090ee6204440b8a8d8356285a460c8b51182232c46e84550356285c44446e58ec60b1c4e788e714d6272c2ed85dd01fa040437247678bae0b5c3b388ff0d1e1a843a887790bba12843ba855f0782134c4934775803600743764767858e239c4e78a6b13960b7407e8101040e08343b3880d101e20542298811035625d422a89270eea20224bac5290abe141400d801d06891dd635086a50d5224a432286bd0e0e176c50b856b102e14a428047678ef21a8435386871252176c37285dc849f1dd41278049009a1d9c14c82c706521a8447f88e708861e0a3bac14b0f3e0a6416383290d4223fc49489cf0f6e1dd41c7c7b30f7a29ac2ee892b02ea12a425280cb028a25d4084424f871e17942f1824e942f017c28d83ef140e0e2c20984ca849f0c6c16d82c7124e1a8435286a711fe1a1c494864511ce273c12789af1182232c46c81ab06e62a3406b8161124226f421f49af858e273c4738a6b13960b742ed85dd01f603f4080820d0dca203c53688148dcb0f640a5829912560c1409e84790492058c0a280690ca2193437286290de615fc02c81a70c560fd4259424f924e1a8447f831b0ee6093c0e749358a3615442cb49278ef2204440b87718356249a127c2c7063629ac47382dd01f6081c127880f0ee222da127c31b088212844de84b70bba05840b1809d01261d5c06b80e7049e021447983a903ca079c3bc893493470a644958329027a1a8c0b1868100d2098249ac8091022285c40b492b853226bc1944773858e20344558771853206ac19487990d42035c343875f925605821c7c31b0bae0b5c2e2838f0ebd15a60f388ec871f282429f852f0ad20f141e089a3079a059c0b180e702fe05244de844101260de4033838e8ebf0b6c3af88ff0d1e1a843a885dd094213443b8877309521e4e408877985320ca23b9c80f116e0a6448847718bae110421e892106ee058c3c58959079a15a23afc2c711ce273c53582dd01f6081c3af880f06ea22ec14c8507065215ac49a475f8bae110c22083770f1625642b483c1079a135c4de816280570b6c3b9875f00561de43d6832110151d7e3b3875f0eb61dc43c987a68dc3179c4288983090e21d422a86e090c7067c243886314452a3e2eb856713c92a1e4e78953046d29fe163873d950e29aa304c32514fe0c0c30483190b822a4a304c6090b821cf2540c2c7033a286435086a30d4a1aa447f86d90c8a1c1c544473d8e7a0c64547473d858e067450c86a10d461a9435488ff0db21914383831901be281c2eb85671512007400d84670d3d1826129885911161f441638319033a286439e86a10d5217942f188ff0d0e24a438388ab116a22c4244830505ba0c1c2ed82770a9608240a1860894ff0c94540830304a629fc3cd82c706322a4c2f285e30f661ef43dc82a706521a8447f8687125229ac16e8307060a176c2ee820d0412050409f854b049a12a433d81089527175c2b38a91803a2a0e00d872a94ff0b1c5418319151e17942f187d50fbe1f6c0d582a7065a1a8435288ff12521af447389cf14d617743e987d901f61284536843f14fe1f2a547c5d70ace007400d870895070b1c50c86a111fe239c5458a82951b27ac0914a8b833a28643528645058e1a8447f86a90e0e1a8c36c85e51513037c094812300a6016454484870996106c1e9833b150d2a264308893150f242c16e4a8593ee131a541c3190bae159c535801d003603ec389834508852a063d788b30fa20b1c18c8a190d421a9447f89290d7a239c4e788a9115e1e2c458873d0bca22ac45a8a6b0bba03ec2508a6d087e21ec53fc36914ef017c4ea473d8bae159c32ac01d0e7900ae3b9802b0caa1f8c3df87fd100e29d617c87e4900f1e7406f82c7033a286435086a30d4a1aa447f86d90c8a1c1c47381290fe6115422987eb0fea121c2658381083519560158773100e20643cf88010caa29be3e080df0f4e286423384550d4a20444078645020a2852403c02b0ee6201c41a87a10f8629f447bc0df0532067419786a50d521914383812900be208c2338455105a20ac24388f7098d201e0158773100e1e6c3dd888f123f0be43d1488f85320ca43548707111e119c22a87b30f62121c0d284c709521ef2447c2c705320ca435088ff139e1edc34387630d521c1c49487a9111e1ecc229837505ba081c48f81ce8c0b038c038834b00ae07ac302491f9252295c2ed488f8f4a121c0d284cb098e0f941f787bd058e0c142ed84a504920e92403c7730ee2219c42788710f2a22843ee82c701be0c4444785ed1192121c0cf8a790252048c029805912160b743468699100d242e1068a6e911f175c4f2886b8ac62342370c84508121b82433c91f10d6119c22a8867111d1b8625486e090cf102443384870dc223de25481ce90d7037c485888f08a6219c17c819f090e037c3b68839107e20f402f8a0d0c82190c32386450d0e195c36c86110e06056c20d84cb00da0dfc435876311ed223e17c88448ee30a64190887111421f7406f819d06521a8435286450deb04a4538812286430a64190846708aa1bd43ea87d30356240237ac29901be067419786a10d4a19140948123020a21744478a708643) (q (ReplayFast.packedGroup 6 0x29b441e805f0a360fbc01584070c2218dc315823d04ae165a203c3ef0e0a191c3a984cb140e176c23f848501c215bc475439b8d221a4c347863313be1c1c3a88a170bba176c41e84a90ad615cc422884b06e614bc27f40c9858e0e5c14e883f10721db40cb81a90c5a032447389cf14d629fc422885b109603ec08f81eb14da20f428d89d5047a19e436140c9853a20fc41c86910d1e18dc3a885dd0bb6129425484c10ad615cc2b7884510961b342aa85970a12146c533883c809f094c18c80c90bce013c42140c986320be405ac5d70ace21040b8801d0e65013e2f389830bc620e441f8851109a101c02782c7072e20fc41c876d0f8a032447389cf14d6211442580fb14da20f402f83ef00560aa41cd8a0701ae05840b3813d00d20c1c34c80b48737190432386870c560c1c034872e8057017c535810114fe216c070802a81930b1c34686930d1e0e6c34c89df0ea2194418385dd02e611e40644407858e0e5c41f876d033e065c0d48629011e18b4328867d0d6e101c47389cf14d621141b8884b01f603f408f8a6d107a275435c868712520c1c2ee84790289101e346868f0d321d4418383050bba176c23c854b14b9013e43a80df0dc2121c502804f00a6016453f88ff0d1e29cc3a8852f0bb615cc425402b825200ac4ea439b8d261a3c38387510bba176c25684a50ade18a430183f5090a132a1cbc20d0aee0b7448a85da8007000c16d832506050e3e07980e70e410c86229878a845711542e2410787e218aa03cc5db061a09dc2a5808f0e4615fa015c6330c8d000e0158321063a000c3d7822b063a1eb41c785c10bc61ee415387bd0bca1ecc3d587590f4a0c7416d81070d1a23fc34786d90d421d4419685db0bba06b40cc85770ade128425484a5097e18b436687b1073616fc1d6816102c6035c03c841b00ce101c1a38349072e1ea2083c5e30f720a9c3de85e50f661eac3ac87a5058e094c4e78a6b05ba1edc07d820d04121aec3ab87550ea623cc34b865d0cbe18dc19681ad0332023c314862d0c1a19f431e86b70a8e102408384a90c0210d41b7851b07de015c1a5838a8a8f03ec3d8810914da032c3d4830d0a360fbc12685470b2d1aee3de85e50f66177425084a908821ec21c7c1711525000e18e838f000608ae03d80f302cd000e2e085e30bca0c74129822b0d1a1a4434988ff0d1e1a6436c86110c66277c32f86a10ea21aec00188cb0ee22372001c2c702960b6c2ed85dd07b2128400181ab095212b4252832d054a0a5415388bd0f22023c314867d0ca20324186854b049a074400f80e702c20e6e49084408193051406480fd0245000e1ec878510c2231c15385770ae615bc1968195034e185404786290c5a1abc33e86f70d6e000c25986cd0812041421c836f00be146c1a483e70715000e163839b08ee11e4186824d000608240ea823500be04841a7841a8d7722ac3b888b08457260416389cf11ce178c2f28a6b05ba272c07d8101040e083437287490d7606ac19682a5054e08ac114885b113a21b445e88d5121629b4070888502520d2c3238633070d1aee16382dd041a29ac08080fb1396273c4738861112622dc46288c714da0a9c43f832d00be146c0d3811b14fe18a442d834b0dee0e1c35c86bb12521b642ee841b08ee12ca3a4c5e30d421a9435489290c8a1af438385db0bba15ac25087490356110445e88bb142e1404297887c8ecf0fa44a547498bca110445b46e5915622c445488af03560a9c536832d10f61a84352805f12521af42ee89d5094218261b4843e871f175c2b385610aca18240b8838e8c130b1c1ef83db07ba227c26982a7112a06ac19686a111fe29ac47380fb14d10e3e00d801d0df50c8601582db058e0c843d287590f5a0c64304802102e217942f187b30f7a1ee415383290d4223fc343892914d60b7418385dd02ea032c10484a914c10c8601583210bc61794163825305b60e3c30480210dca2a2c3ea87db03560a9c19686a10d4a1aa447f86450d7a1c1c47389cf14d6285c3e987d901f629b43e546e5858e1dfc42c888b0fa222d450c86a111fe1a1c4948a6b14fe0b7418285db01fa022c104854b001619f4126438f911a2a2c3e7432180560b6c19083df07b622343e784d315010c86304831902e3175c2b38012805700ac0b8831b01e6059c01982d882e300ac01082c7071e17942f181710f3e1e943ac87ab0f361ecc3dc8779034a1a84354892b11fe1a1c383814102860b7418284890412093e12488ea82e317940b887c1150220320b8c32102e21f7c54588b482e30b1c2f185e5124e1a8447f89cf11ce24a4343830514d6272c12380fb01fa04041278a8b02e222a453688ae871f0b1c0158021001a0e3c3cf87af0f36223c3bc878f0d4223fc4e789cd0f6d0e3e163838f0f8220340ce8a1914de037c350879911fe20ea190c3210f021f421c7c2d70ef21a84494868711fe0b1c1828a6b1396176c12380fd02020f64127838f06421e021c7c2c70ef21a8447f89cf0d4a19cc14c85c502e214bc3e4886914e105c60ce87790d421a1c3b186a50c8a1aa43d38170849f1f1c0b5417185321f443a4887a805700ac0b883a7012e027c042831b02ce058c073814882e3052c163824f0f3e1e943ac877906361a8447f892902e217941c741718ef21a84494868711fe0b1c0a585d705ae) (ReplayFast.packedGroup 6 0x1aa449486570c8a1c1c4d488bf02b21f7418d85c70c1623443cb83f90a4214d41bb847502250fe627284e303ee0f1c1c7816682b306ac06f848714462854118815902b6132c09f814100ea0fdc085863f0da9078e0d588a30ac2182c0f187dd01be121c50c86a30d52195c36c870702b6106c2658069068e0f8c1e741e38632228c305807f02ce058c16a838f01ce05fc0a483f90302078c1734251906a094446849218942177243ac09d01260b0a145c57300de09ee49c859284a30a9c2c387bb064a22cc12888190ef21a94322827b03ce21d4145831b0fba067406f8a07110e1494490428b8a121eec15386a50d7a19cc3228587114622cc16c80d70b8e073c274860b0e4e0d1c1a988d7110e017c1c3823b024a0da410380fb05ce141c145858290eb22cc3dd827b03ce21d2490c92111ad21d62e384e484f70a9c3bc86a50ce61cbc443827b0a4a21d446b49218e4e237a13dc2a70ef21a94339872f110e228c2e384e306a6182a128c8a3063208042b282d909d2182c01c83c704da09bc13d825105860064049814902c603e237ac0030dea0bbc4144655802619521cdc8410735247e020803f0249044e0898442922715ac27f488f950a048a437c59509821762068c8410aca138c272803b03ea1c6400d807f01a121561b784348f3324a403746f580061e64437888f0dea0bbc41988f706320c6c40087c30532215247bc5d71183157c435486f8f32000c437888f85de29f2437c6f505de21ba43ac727039d21ce0d5819d0fa921be153886f06320c6c40087c310ab23dc0ce80df065e1a943228855140e208a437c5d710d6158c417486b904e0074009801b0e3d1f2615381ab0f920cb23ccc0030bc61e64433c2ef1065218e36c841a8f33179c001879910bf0bbc40e4113822620ee25b843c8f331bd41778798906f14e427247cf8a4613923e4c6a90e0e1a9435e864515190b961b9850505ca110a3ccc2a70bca20b441b81ab065a1a8435286a91252191435e870700de285c41888230f321e9e4d4882a8f3314bc2f183730f0313fc3c085048f1f0dcc4e884ff0f030a242c14775862a059a3b9c5d9122610d23b8c47f0ea7121436647498aa215ac2c9472786521c16487806e8deb0bbc3d046e587e20f941dd46d78ade1b3a319c5c709c501be2b985da805711545044003800600ac427806f0c651aee45185d70abe182a35cc313132518ce45183110c47175c435860b802627920b8c8a302e22a3a039c08f0c5219f4328824d028a0c32037c8b30f76213c2f688c911be17ac46d88a10f2a21c416383110dae0a7403987dd00de154c2aa88d10c1623fc49488e7139e29ac16e85dd117e235c07d82070942274423a84408c17190435c860b00b206a41fa82310c46035c03481668c170b1c1cb88a10f2a21c41dd85dd0eae1a5447389cf14d60b7453f88bf11ae0404103805310b627444ea888687771294256894a846301640d4812880e70b1c06f819f090e18cc53c86f480df0a74163839711421e54438823111fe24a453582dd0bba176c07e8209094a15bc03780d701c2046c08e816714fe181c03483f50d9a18ac2428705099501be53580fd00de29fc0f5807280df0a7402c81a907ea04a4323862b00de01ac475407394d6040453f862d00a61b341f4848500e60d3430583ba84630a74163839711421e54438823101ae036c070816702c201a409e86e50d1a1a6418682470492181c30086ba8dcb29ac53f811b023a0fd431146bb8d221a3c3a885dd094a12b4366860d07d201640d4862a84631c9c320829d058e0e5c45088710dca07ac0f486bb035229fc4a0868f10de1d4411885dd0982165a372c66f058e0e5c46886e50eae1a5447389cf05ba22fc46b820713a2221c397c05f0a3608f2372c7270cde190445088710bba176c254856b0ae622fc46b86e5046e08f42cb820900a6130435d46e58a12146c27f8373110d1b5e42788df0bd6236c2f688c911421e5443882c71032171c39787dd10c6221c3728633890e067c1cb86410dae1bfc3198489098e132c34784a50ea2176c2b784ad07ea252a397c31111460ccc39782d503fe059c03f89e48e5f228c16c89e9003a0e3a372c8ff1252239c4e78a6b0bba22fc46b80fb0dc312844db46bb8252048c02c89408057000c015891e819b103407e80cc8d6f0a6c03682608d27202c40b855f0a8d18ce25d819f1511151e009877484af0aa411e40c980361bea027c40d082d00ae17c804f10a200ac423884304ae0b1c064884d0a8e239c4e788450642212a2a3c8030d1e1d442ee84a109a2219c18d85d7080f156442440c99006210c14e80c911ce273c42284071096114c28d895909ae134443983e30942165c49c85dc8193200c14e86910d1e18dc3a885dd09421344269886708ce0f8c18d883d126a175a015c85104ae200c42180c910820b1c015884d0a8e273c16e884b040e1e2c433831b0bae157c00989748a8f210442186930d1e277c3a885dd0952101c5118a070f8a035c18d81670bae0f342ac82d9003a004c1024407908a217c22a883c805720fc41c876d058e0a741cb802a819321040cf87c50636175c16b80c9109a157c1cdc01d0036004c38c4257858e179c4c185e310861db441c883f10062134428829d072e0324015c39b11ce273c53582dd108a212c07d80fd0412)))) (q (q (ReplayFast.packedGroup 6 0x193436783b30b5e103453043b3882e0ecc20c44df830610244bd8417076611ee30186ef091910ce23b86150c521bac37b84b3081225ec20b83b309190dbe52b81831252297448f89a311fe06ac502812900a629fa0d9c9a30b66161c28c88070ade17d430c862909762852068c5b90e86185c068823106de04962dc87430c2e016409480b1015e0494118808b0e721b640c187371252297448f873f0c6e19e428c85970476165411e85450ae6074c0d985af058e0b3c20c8219005217ec33241b383a6060c49488ff036610cc36085fb005207ac20d83b90aad10ce33286f314fa08620d9c1d3081a03f42ff821909be1992068c1b301a20dbe0ea81dd908e17a442641d58bda17ac46340d18b721ce436c81830e6e24a43a1861714ba247c4d187410e0e1a1c47f83f901a2281c091812900a629fc0ea85db135209dc2bd81dd061a16bc16682cf082e08b6303875283bb0fe40c180cb021618e432686cf028a12144b683af099507560c18929134618642a689291346183435a86290c7a1b74219810b081212a421a85ff0bb213bc1b740d18b721ce436c873712521a1c06885dd0bb612fc13b84170b5e0c12068c5b90e721b641fc81830e6e24a43a1861714ba247c4d186dd0c32183435a80d10b5e0b1c16682cf082e10642fd8485097e0d2c3678a6f0bb215e442a40d18b721cdc49487430c2e29744d1891f0c5218f430c864d0c2a1a140cf87390db20fe40c1868711fe11ec2d58409081a0514539810b0e62049402985fb03aa26dc41e87c5108a0c6c0ee8509045a212431780d1048e200a0eec1d50cf20abc0ee82070416212c4e88848855f091c0eb82af046d26de2f589b694e7268c4fec9cf00f126de53f897f85d220ca23dc3f9030624a44d184170bfe121425f86cf0a9217620d9c5b90e721b640c1873712521d0c30b8a5d123e268c47f8519100e29cc0d989e3140e04a40298a7f08f5153616682cf0bf511ee314863d0c2a1abc28c84330216259c4db897a8867060c4fe41b38b721cdc49487430c2e29744d1891f100e18a431e86f7011e19ac30a86590c32146439c86d9030619e438781b31502102c23d85ad0b5e0b1c16682cf082e10642fd848b00520d2c02986cf14de08e4092856f0432176421984f088f716e439b87390db21d0c30b891f030624a44d185190816212452e868711fe29f42a6897f0bf6014c092810b0812259c2ff848b029e26cc367440b8816050c241847708f525fe2dc87371252268c39c86d9150a1024422810b09661cc42ec883d0ad615cc425837312fd2a160c184170bfe122c26e86ce8a9b060c343840d0282105c2ff830b0906122c2a686ce95032a141638a80950b24a447f8a7d15030ba45344a7d91ce29e62ee8477096529ce2dc87371252201c39c86d903061d0c30b8a5d134629cc0534183867e0cec20c40a78252014c503891f0c2a1abc28c88ff14fe060c4b380a712f529ce2dc87390db20fe43a18617123e1cdc4948a5d1346201c30c864d0a321cfc31b8687033e130c2d7840d14e305141834a638a4a1e3a261c3f91346105c20c8485098612fc19d869d14c61b3a537c91f0c2a18a4357863d069e0004029810b0249136614a832881ff14642dc87390db20fe439b89830e86185c48f87410cba186430689cb0bf61ad402f873107de0e2c1c4840d01fe0d241b884d90bfd29a640e85ed105929860a2807894bb26bc4ea812294af0a940d3832c942f06540ba8122942b1b3c37b84b312ce0ecc4bd4477881611dc20b4a059252268c0d589a9142a281c094832d00a60a54314863d021627f600289ca8d6306a435849e5881611fc252847a83ab0b340ea830a937f102420689bf021527560ba85dc9397185430c86af0bf6103420b8419136f0ecc1a749af82de177226cc4d90d9d268e1ec83d70bb1260e19f83410bfd1ac602c82a907ea189a0c1c123025208c402986190c521ac431e8183021525d625685dc92770a7436b85530aaa1b3a36bc5970b260fa436b48078aee176a0c1c40d082e1064053c485069d000e00187f10ffa0bbc53a87ff0fc6029c163879d030624ec4038a190d4223fc4948a6b11ce177407d89f30fe524ee3df831b0bae1bd42af84790ff5060e0d5819d0fea1efc18d85d70dea28bc1e684d709a6058c229818309711bd63f786f4814f1e743f387610fda179c2f285e30fca1fd43ff87fb0356029c23c415986361fbc0b3899900fe01ec0ac49358ad61402495ca6b129a2852334c5db040e295a053c1ab058e037c2438a190d421a8c35488ff0d0e24a432b870705ba0c142ee85db02b6122426582790a96029c1dd4479858e0cac35088ff0d0e24a453582dd060a0c1c03785dd0bb603f4080827903ae11e40a282170cd2194237ac013003a056600d86f08007000c37a8158924f15cc2ec463f878e0ccc13743f9881611fc20b432f9146158c305415991461eec459815907f2236c35d831106320c6c42788190fba0a640ce80df065e1a943228a07110e173c30588d10c470d4c4fe43f982b2228c3dd88b305ae182c1fc83110636173c42787dd054e1c9c0ce80df1432235c3528645140e221c12888d087f30564451862282b320d40ac82e9109d09461a9852509c5078e28785731275056641a88a30f7622cc12888db0bd2232446f81e310321de435086a30d4a) (q (ReplayFast.packedGroup 6 0x212412b81250c320e6c1d686230d9e055441e85451446176442384a107fa134a0aac5b90e86185c48f87371252268c52e819b0cf2049430c88f31432212439c86d90816060c34186870d9e092412f82af0832106c2d7815506150abe1a382d109d1095e2dc87390db2060c3a18617123e1cdc4948a5d134623fc0f381eb03d213a42728a7f068e14d420c883d137e1cc20cdc059033604a2092c2910bb609e411b41218b721d0c4798a19136103fe2eb80a7814e03262ac8563016b227c00e8013055d029e46788970abe007400980c8811715842774005839e001406f80db01c2035c28c85bd0e6e24a44d188070e8619e434188f311fe08b42eb808b05b2079c05382e909b602d45358a7f023a095a05ac86b13f21f0a053c0b50242016411e40058a3216f439b89291346201c39c86d90e86185c092891f14ba186431686fd01fe14642de87430c2e1cdc4948a5d0e721b6439f8637123e201c4d181250c32060c05384c30b5e0fe40cf864d000a05144d640ff8306268c2ee85db08ee12cc2b7840901fd02d605a8659853a0a9c401447b80fe27a416a8166835f0164042c1a7025100ce001808500661ef40d7847a8b3b1eb454841af8f4617b43d985eb0f7214642da8737125225d447f87590f4a0ba43d082c714d60b7410485dd1352031c2528109035e18e407185fa88f71ef43d185ed0f6617ac3dc85190b6a1ce436c83f90e6e24a439f86370e821c1c0d7896d090e0d1c23d829d0f3e1ed410085718aca13a223dc975100e1eac3ac87a506de0ed42ee85db0ade16241dd83858346132a0d7c7a30bda1ecc2f587b90a3216d439b892912ea201c39f86370e821c1c32e87ab0eb21e942d9879b0bba176c03789a90ade0e141b782a90b1a18541dd8659090a06bc26543858f621edc25083110bda0e140ee816102fe111c220837308e90e162a887b70bda1ecc3d687ab0eb21e9400e83ad0d920eec35a83710f6a07dc2748251068e0e143d4436f8b2e1b5c1fa861880f70ba43d040338f7a0ecc3dc85e90f6616e439b87430e7224a447986d90bba1de43cf89310f360c7401980d702ce01ec03f87ad13322a0a019c5e90f6624c43cd831d0ac20dbc14787ad080e07740198166880f07cc4f4801c86df158418c85e90f661eb419681a5097e1e6c20d834706de1eb40ee82d5003a01fc4f4859d079d0ece28c82a713b90dbe0b3899900670b64019807f1505097623b8417076611ea10cc237004608ea0eec0e701e61caa068c5fb0c0218642b886c8810b000c06880d701be036c0708085039e16e439b874311fe24a447986830cf208b410c81d505b209743bc81dc84bb09742f487db113e205c0b3899900fe07fc157c01b003d097644a87d51022059c4cc807f03fe006c396423390220804461421981ae146410c80590552101a116c54d0ef2155a10cc8070a32268c06b808b04321a1414e8120843317b4174886114fe29a2090c7c510721a1416c876d02ce29fc0f3806900661cbc11b883d024217ec332806f043104860f3825310820744123820b0e32081412e884b0aa2094400d408b8a32035c15382d909be079c090823c810b038406d80df01ae16cc25d81cf0b721cdc3a1874111fe24a433c86170e0e25d41198557045a0abc05180590352049c04584070a3a144c04285eb05d2221446788d510660b1c16e8105040e274445e40858aae1f142fa82d9107a1a14424884b02ce00cc129855904a20212045c08b0aae24a447f80d7053602cc26484cb094a104424286850bd60ba43ed886d1066058416389cf027a176c1b783a48d0b155c3e2884105b2200c0b38033133201fc3994407847a0cce0f382d8855f037c2ab85b90e6e24a44d188ff01c2035c2d984070f8a21042fa82d902ce00cc157851d109220f42ac81f70e32188c00d42af81ae03842dc873711fe24a44d180df0aae101c3e28161027a0b640f387430cf20ccc157862f84ea176a157c8390eda1a1c07080db0c3218542fd8685059a0abc18644078bd60ba44368a7f10650cce06f85570b721cdc49489a30e8619e447f80e101ae16cc3e28839108217d416c816114fe079c40e823d046e017c103883d080e05fc17381810292006c3118848845b16e439b892913461cfc31b87410e0e1d0c33c84bb0b66161c28c85f505d2136c199808700b206a415483f5047a08ec26485950996074c252856f04590cce2ab82e909b624a440389a312ea1a1c47f8a7f0ed21f0c30c81610bf604f4166882f13ca24ec400830b04021594121833304d1136e4c182c7103d0d0623f84c6846716e439b8929134625d43a1861711e61a1c06d80df0b660c940d589a90bba295c26f832d094a0a5430186190c52193431e81450682144c1198079024e0b1c08543419252268c301860d0d6a18a431e808f0e4618642ed870f0d0e038406d830305b6042c093805f04520db426d85fb06820e8427a857e89b7268c166807909b613d2301c041007e049a2abc31106361f12253c4a7098d034600180d1039d0ec61d883af0835153618c831b0f8113be2b288ce89bf146415386aa86df1a1c4d985fe83670f4c1eb84c881ff0ecc3674005800a000416780fe81a316e439b87430e721a1c49488f30c2e1b644d1891f14ba060c06883250bba176c52b8a1908ee06cc1b784330afa15ec26f84b30de6) (ReplayFast.packedGroup 6 0x13c254bc21b0a012a56088844695270fc40d684ca952326f422343c18b42169c1e080c308052a2e3eb80f315152a3e2be85da951b06943cd4a8b8df6039c3eb4a898bc622c2542c5e3118d2a0e2f385e310992a064ba861894fb0a843cf4a718c5219445384367889224fa017c02f06cd29ce2e085d689e30dac25484f10b561dca355c4770b71192622484910d550f361e6864894df120425284c694d314842714a618a4215724dcc1fd0ddd24de06b841a91eb144c2db46e393720d8a348c20d041223d231ac369088516b6082836b0b5a10e42d785ab05c21a4427a45ad8dce1b8c34a863505c216b427a40bd8d0a186205dc4670bde0ffc1c68395005e019c05d80bd126e18fa52ec1ab1352049c30b875694af16bc21c4a2f8bba255c263464d8bde193250ac0fb088109ee13d85da941b036c07085fa928f03d44a34a058ae60a9c4ad49fb88c2269a4fcc5770ade252a4f4c32b13ae049a4f3c1e70e650df6383837d0829279606b842893b70fbc26449c99252292a49cc5df127224ea37bc4430dee1b12310c58d0bb501de30a862100ed10d6204843493830a5c19649bf885610a424c83648ecf0fd43b34437820a239c2d78436937314cc27183bd136f16a42cf82810b0908ae29f822a9367241c4d6c78f0d4126264878910930714140ef8654927b24f4196493b87de146c2ca471188c227320f1c4a903c513c627887110ea2270248ec5230c99246e33c872e911f14e4271488b8e86185c50648598bca193242ac19f02451e3e49489a88eff15644e484e28ea712542eb4733854e1cba391c44d087a110c37bc187096d1bbe29b89888dc318dc35346c5889a10f215dc2bb0d891b5e2f785c50a5214fc1bb46cb93be1c1c44746c182f20452348c6350d211aae212842900720d9206ec05301ba04a2342c2c9059617ea330c6450e05195628284ff05120882326c4530b8918fe2f783ff08ce135a2ffc0df033a281a2fbc31701ce0b622cec2c71352164648a88e68b170b1c4e7891500dd13be0a189e4898719fc2dc437186e20e2223dc0d7145911de33f85dc82db05b40ba84c6883303cc0738716859f0b3c206863088170b1c4f3436f858e040416f41ef847a17dc0f7433f8af6176a185c7d5062e2042151c7d501ce03cc39641db8bfe076c186420b867e0cec20a416387a60f642c84085923e060c4a54003800a000c3ce808502c60a8c3fd85b90e8623cc10542a38a121fdc4b587e113f61f9418885d70ac61bd212fc9db0b71058e28481630fca17b42f587f50ff6145c28585b90fd61fdc3fc873712521ffc3c789a90fe5058e0b185e90fea09660d5896882c71fec3ff85b90e6e1d0c49488f30bb6162c1944085810a1e742de874311e6058c3fd820b84161f940b5c31102d5082e50c87bf063605ae2eb855f0de9058e3ce85bd010a058c3f287ff0e6e24a4403873f0c6e1f9c3b087ed0622175c2a886f5075a28bc2b387e10bba176c250856f09a61fd425283bb12ea0a8c1b741638b7a1d0c47981630bae1bd42b388e10fc1058e18c831b0fc21efc0acc19d147d02163f8879d010a17ac2f487e502c61fd2042c79d0b7a1cdc49486870fce1d843fd80850fca17b43ff87f512ea082c06b80df01b603843df815905d21f840b587e284171f942de87430c2e082c12c81a900b604a212cc3ef0b7a1cdc4948975100e1d0432e88ff0ec2096417487e314d60414037811f10b60e2212cc5bd0e6e24a440387610fda0fbc3a087070fce1cec2648485077615bc2ed420b8fd616f439b892911fe0ba43f18a6b020a01bc2ee80fb0fe61b843fc40858ff61e742de87430d0623cc3b0808501ae037c06d80e10f7e0c6c0ac816705b21f8403481e70542082c3558259034e09141238746810b0c943fd85bd0e721b643a1861711e61cdc49487610fda16cc3ff880704be28642fa85dd097610cc05580848587014c36541e983d2082411b41ef8cc207ba157c1a70c19097e3a186170e6e24a452e420b832a0cb20a4c2c7060d024e06d88ea800b000c00287af012605243d7820b0b7a1d0c479831106320c6c421880d123a1f42105c25f0bad024e04981498a3a144c28c88ad10f622bc458855904a200ca049c1490125058e2de81ab11f905261888319108628a4406409384be00cc04988b1137217ac42185bd03561d0c479877914320cb440687d1051e11ea049c033116a222c42c877f0126203414e8a29108617b445585bd115a1cdc3a18741125219e432e880712ea052427484e303ce080c0fb8237047a1cbc38b805300b221ec062860d0a4a180410588ae82930d1c1a9891b10f5024e0198093108622b4100863f09d1024e2c3832501261f440ce84de812700cc446807f02ce058c07380f302921c5c04e80930586101a12fc8ad0ac600ca116c2e9105100ce4468654800b000c0198005045a147428985190f6a1ea43db87b902aa157c128422d845a16dc3a188f306220c643d182578ef21e7a116c5d702aa158c3da41558f5a004c2ce4005806600140014121853206743554005800a073c2dc874311e6048428e851301fe08b41888a191092212c41e89b104a20e6a090c5b90e8623cc09080df045a03fa092c29b047904862dc87390db2060c3a18617123e1cdc4948a5d134619e447980ff06220c64116840b1432213440181210336))) (q (q (ReplayFast.packedGroup 6 0x16c434d4af786560ca4057829306e12bd61bb844691f324a447c4af38bb62a3c2bc83ba95972b2c2dc4af1863a178c2b085d715df127444d4aed8fba11943e84917922e0ca247cc8f90bb92bae194832b054a0dc2574c5b90e6e24a45718ac2815302a41b84ae7834a25a24fcc9f90b792b2e39b892915952b9656987f295c716e43a188f30ef12b863bc880e95bf156429a84e495bb07dc101871895b707fc3964ad988ae2b5e4d4884495ab06440d0860c95a727e42dc4435895210d2568c92913522172567c51d159b16f447d8930959726a43e94ac992620bca563c29914052b1628e8a28958726a44074ac1893603b40b3807d0c1e0d841e3836484ab0c1412a832880fb004c24e807d02cd2afe1a58414957b0664263493d901615641b1803b1455197e4648487109e069446d82a7127a286a1bec487095226a4204874f0eaa1b6432f837c9577148c3c049ad935a24c24dec11101aa26f454a4ab582221b1406a4ab186c2202a557c49902a92ab62a885650cb2165a554c04507110af615e85a894d312dc2234a53852e0ca2521c0130036007437d4611854e146c3088637046e0974153893a946f12444eec3610849243624e860a84cf0c341218266914f126444d48a3919e145c440416182c205940bc80b70399227e009801b003a1c4a44dc01b0026007439648978a3a22021b0c36106b622561d58891803600741a1488d80360074009870c90f3156c3054857803a1a7a420c51d0a322212413c55f07f6167a3f7c37708791f2624c839a812f025c55647ad812e2aa23bfc09714d11dee04b877e8577025c15d4407812e101a009c0970025006e04b801a803b025c00e427f812e09fa159c09705651b8604b890c8143025c05041b5812e06d2362c9bd088100e621280390851198e24c860a8c9b112c472461b866a00122dfc1710963125430544938a66193221bc8d7117e221c4e888d087c322cc24d87dc87a3115422242f3893612644e24097812e228c44f82f30a16226c1e8889685e7025c45182f30b790f76370832c812f0bf404b42f387ba209c39b88ff058e0b7c07d809705e622444738abc87bf009430d43dd85d6025a1c2c3f507090f6e01d836487a3025c1ee83e10a4e13fa0f6c00b0cc607b204bc0970fdd0bce1ee83df088d025e04b88a3113e14641e882f3104d0f4655a809711460ecc44f43a78a322772179ca371576290204bc2f3012d0b160d5809f854e24f44ed4097914e227c41380970b16226a04bc0970b7e2aba04bc2f910820bbc41388a7113e0a9c04b8895092610dc448409785f221041778827113e0e9c1ed89c510ae1dec1e8809f012e0bfc3d681c9033a294c233845d10f20b1444643db85de0f6c44a84931122227c17c8841054e209c4538437895210dc17f87ac886f244435088ff0dba10da249c89f05f221041ee83df0d8a2234521845508b221e43e487ac87b70f741ef83db1122114c21e43db85fe1eb417c82ef114e209c42083db08ce170c43c8aaf0b5a226a1edc105113e0a9c42b83d107b60f7c26a84cf031a124c196888d0d421a9447f86dd0c8a0b8c4738a65024e083425880bc85e72ac41798840956706340014ab1914e2ac4502889e8dc31b842ca4ab191362abc2918896913f227c44b4a4387ba0f7c21e489f913e290c1f083db014e14cc2f1859e9487228c52180a7113e0f6c1f085a30b3e17ac420828f04bd290e4518ab315620f6c05383e1113e17a42d2828f14852ac64518ab30a1216d439b88ff12522afc413889507ba0f7c45389a911222ac45354abf8a1216d43a188f3112a0bb448387ac957b0bec3d64ab984220b8a559c0a7113e0f6c1f0884115721fbc15c8ab29573228c55a882715722aee103821111360f741f085069573142455bc5b70e6e23fc5204ab585d22102559c5eb0b492ac607d8446955f0f741f084fe920306744804aad893a0072555c46708a60dd2437c9f70bb9160e14085828e531a94394886f06592a263fa82a7118d29a62b3801c8bb31fd43f587f30bb21fe23d3c7a710592966467851b110117663fd84f10ffd013e06d804e898b12942ec8589098929562eb8a1f866a000a33ac5190b7a19d439749f98cfe26a247bc5eb10d623da4e5c1a900b2049a435c49d10d5269e314863d021525364588a89134d0dc652a81b0858b146c153805f065a0b143528211041a082432286bd0252049c0708a0d020a250435983f306e124d6093894d05c50b1650f823a84bb081c49a418383060972066c0db01990b06160809505891a760c189ca82c7058c34e443387ae10ca12ec3d704b903461ec80d0817b00fc05e46e587ae1b9242dc3d913f11d9e1e987668d23010c348477d87ae2962203c317080d0eee1eb83ba800b088c002474783461df236bc7610e8d02ee29f80ba8c47013436b416b8bd605aa066c2cb0199156e2ad8622808b011442d480b8ab229a220cc0f50831077607581dc8d27022c34946b98bd61ae22a3c80b0a8d182e451860a81070f1c0414379809a0de21bbc04d06ed2aa6188877e817b016402980bc8dc7080c37184e29293035c4a44aa786ae10aa42ac10510a92a964eb81228b5b084428a85ac954308745504aa380fe0782550c5270a092a7e24e86f4953b126437a4a9b9252176a1bac04d06e92a6618a850d893a175a278c50d0ae6) (ReplayFast.packedGroup 6 0x1a8447f8a1514d51d2e18d874a8f2707dc10187208e9703ac47c457d90de29aa222c92911fe11120b6c7410cba1ce436c874311e608342be820b02d911660c980190e9511161b9844501f611623a5c5b90e6e23fc355866993ee29aa0b6c3d70e8219743a188f3041a08240b6857d897e12f419682a504522aa20b6c73711fe20843a087070e721b64549816d0c320b7c34285af157d13ce0fb82030e19130639b8929135222ea236c37313d6116633482e283270bb40c987c2883b02b4265419385da064c3f1430b86e61494531898315bd064e17688350b721d0c479882f063603ac5168779100100660c9846508c600643fa88c910fe14740788847119216f43a188f30ef22044461846f0aca080420e84e88033064c227846308ca00643f2884f108a0c2c41e401983261194227801907e32b943fe40198326119422784630032103c1f88459135a2b3c45f4459910e2b4c43e43f195da1efc3e9830b0f95064e17f81928707231c54281a38a661dea0c9c19303461fd21bfc36311850df615281a106590d8e292896a8347211c46485b90e8623cc3bc881111860c640998a2c832700641bf87e510861f140c9845908da21141be883c8327213c2dc873712522b64077c84f05da210c2dc87370f8a121c40e883d0a3a13cc1f881a303261d2c260884905da207442785b90e6e23fc3878929107a14743a584a50e7e18dc39c86d9070617d44268aad0afa0c641008a2d0bae13a407783c306c515f63b688391006196449d85970aaa216a1f8c843107a147427985b90e821c1c39c86d90e6e24a438788ff090e131c265873b07e221341c1884889e7038c1a589708707156425688430ede1db441c883f0706212c4058a2b127a0d1c10181f70752105406285af0d220b721c1c9cf09e61a142be8a8086ff00641bf87f10f7e121c0d2879308b20e0c3f9479395ce1ff21bfc2ff00321f0445987dd090e06941bf88bf070712a4517437f80321f043ee88b30f26115c443865f08ae221c21881a51166121c08c89310d421a8c35286a90ce61c1c49784cb152612b40ef8819063204cc58288d083bf1b6444388b3090e0a6430288d1110e22cc43888a10ab2245c0ef837f070628ac20a81e7081a1a4411a49178ab21e5c3ca8871114204bc46b8a2b127a079c0fb8203075208dc06286908f8300642dc874313e61f02410c04100860b8a3e0c5b90e8623cc3e087790a991f062dc874311e61de43e08133145a1f5a3c9c2ed106a20a43e185b9034a1d04383892f095220ac22b8823105e262c09982ed0cf72c34400440389c60ef4201465583ee2c3a00cc43b003111be1b0842c8877118c09b831b158100d601a8364861714744fc407d8a4601f20b6c7410e0e05b20efca3d11ae1454443416d952605b430c860d158e18ec000810880330bfc099801903bd0976520825d0bb502c6058837084331c3c47f82110a261d2c55c88e91489077e3fa814b108e23242dc874311e6077c4618a2d0f25077e3bc830a825f1c3c47f8211139e1d2c55c84f305920b2c0ba857d021218e431e82190bf5006617f801880fb1954282801103be208200cc46f00fa213c2dc873712522b5c09781370266052c2ab884915ba003c00c843a80fb01f43fe8ad300fa1fdc03e87f30ffa11bc097813702661aac250831b05b2080c0fb895c80fb01f40998ad30a07234418d84a911f106662b582070a0501f6176812f026601f418d88d1106a28b416c8819040607dc14c872106521a8406a8687029304f40a4407d88de0bb4548831b1172245c09781370266046422b88ad05b2225c2de87410e0e1cdc494868711fe1ce403e819904a607cc35584ad15d21a7c06280d5027a0b1c5208a6b08160c342ed82090212152c33d824c95d32ba423e816700fe290a574c6d904162a4c3c486fb01aa04f452182c708160c341d685db0a960eea0ccc1e7112e16f43a1867911e608140e8881305320cb4501823d033206b4021820d0d560f5c25f8619158e015c4404ac78e721b64105873711fe17ec342840d05be031c20b4a91863604cc51682d9040607dc574812f026e04cc2dc874311e60ca414c86ed08772a4421d895d888e0d1400d849d0ac6059c2eb83c7101617d248bc1330b721d0c479882f16060ca2237c46f0952245c35588d6922f0bb4585846f122e2b4c468491788de245c25486ab0ff9245e254813315a60c6c47ccb07122d11be097846f11ae22ec2dc84570e6e0ddc47c446f85da11bc4ae883d08ae21124aec119158e115c4ae882b0fe60cf62dc851306792b1e41187eb110e16e451e833c88df0bb4097813306f611bc1bb8b0b05da04645638b090fed2b1e1768ac706362a44589c2d91623080c0fb86f0961f080c38f4b0d863228b2563c51506362b1a581c29916060c5c4004b0b903a1f94477884e95bb2b7416c4b098a2a2c242de88d096131454417833d8e8619e439b89290e1e23fc10889cf157213cc47484f50596177402083d90afa0cf425681090c7218f434282198c520a9410c4ac7945a0b640f3820303ee2a44390871f0dda08445634a9195220352583c299160b28b440c4b03945a20020fac1f50ae12c063cc873695ff13a400983628f9303c43e4842895fb090c0f24afb895222ea57cc56b0bbd27ce47989308d3726a42ee89f3117d0d0625283408b63)) (q (ReplayFast.packedGroup 6 0xf941fb836d07320e741d784c1082a0fac2ed85a38ea224942dc88d0882b23442dc85130e6e1ce438786d90836105450685ab11e1130614c828f0ab2130429a85a30ad6176c3a787510db224942ea841a8983221c40485b904021ce416c86d9126d0f960d58435065a0a9414a860d0c760f8c254837b00be0f9423a843f09821d5c3a886170d2a249409481270b72038406d810b10e229fa260c8650bb615ac02f81ab086a0a9414a860d0c760f8c2548299051e1b942a488130ac2168c28488d10b721d0c39c86170cf20b3c09481270472042c070890a887f12a40d5832d054a0a6414784350ab21f7c21f88bf10ba203c2dc8af314c213023efc1ab0eae1d4430b8925025217562dc80d7160d10fe25081ab086a176c2b585a30a420ddc21f80fb024e277c3a085b910e22bcc46b44358f2a180c4f085b886171724002411388760c2c3dc8113086a1ecc3a5879b090e17523a5c31b0e5117562f187b30eb21e943a5831b04ae072c3cd80050d421aa40d289ad0baa24a43838a2f0f62176c265822b0ad60f8c3d4859f15260f942948af30f6d1d2e0a487b48e53178c0aa849d0dab157c2eb411388760c2c3dc81130f3a26e43da461186362a344b441138c22088c21d87b30f7616e439b892906161ee436a84870f3607743da87b30ab207dc1818a2b15be26a423a837702261ec236ac5b90e721b643a087070e8623cc39b89290f7202cc32fc7b501ae177420d834703261d643d287ab10161edc5798a8f06920ec41a684cb0d3a06940e881dd0f35184621d87b508761eec2dc874311e6184412bc31904ad18463dd85b90e8623cc16c820104ad13162c587b6876b175432f430b88761ed41da843b061610d617e879c86170ed421d87b3054e088c2c382ef0f42162c3db852315760da419486a10d4e1b7430884350f520c2c3d843b58b0e10ec3d987590f4a17d43dd85b90e6e1d0c49488f30fbe0ed423e848508fe175c0aa867b0ace1d2c3cf43b58f7616e439f86370e821c1c39c86d90e8619e44798737125224943ac87a501661f7c26283f9082e106c20485db00de19ec3d8856b0f6e0ed41a486d50f521e742988a66898b035c3da87bb0b721d04383874311e602cc0c9873f0c6e19e439b8929124a1d643d287ff0a320a9c36a82d90e521314100885b0aaa1e7a3ffc79d03fa0b623efc3190ecf29f419446d58326146415382370e52165c13c856f0c121d9a30fc41b099604a405683b107020fdc030861f0da91f264d8850d073519ee2ed867b0bb91bde1c188c2837f06fc1564689890a0fa4265467b895a216a32fc7cf0f6d188647f892905ba176c2bc82168c1312942ee443b85fe0bec30488511196237c3ff862108761f7c0d288fd01e226ec4448463154e234a21dc0f1093610ec214405d80ba1a42310c9810c130bec00c457d86d6149c46b442b82fa12da0d6c831106620ac2788822818f16e439b892911fe20843a087070e721b643a188f315a602cc0c980c6821304242ed40c785ba031c16f4193895a2af2084c32d099609d40c940b3835a0cb405984ca818f268c063841708561032063c9a3018e0424215c63d0c5209e42ed42198e9a1cda00cc2ff0032046444988610f0a0bb441687f5108e232408788c5118604bc4088233063229842b284e9113617d44aa412f91921fd44848779108d043e28988f50e6e1d0c10c8679025d03be215835706ee1bda00cc0ef021e00643e4410f85fe043a281c6a1067b23fc494857c821f043c0778019067a140a1f5c7670afe0e9439283eb0c590cf608780ef003216e43a188f3133a24c4565410f81de006408780f1153a10a2087c0ef0032043c07886630851043e17680ef00320464304833d0c42197c2db8897119a26341b9810f1075197e3a188f301e22b24214462181e20d842154609933a1f0c41780f1085606941ab8823131619ea281c8bf13521d5c479832b034a267a19ec33d11ea086439b44f58e0a24c222cc85b0bb51036204840d02110c7618e8992888b178c4a243f191e62842165c37500f903be17f80ee8347154c3b341498bc6068a077c01902921f94165814b109e0bb42dc873712521c3c47f881d0bba1284254884507e2212c22280ee87e308442898ab911d203ec30484f48597052400c88490f8a213c2dc87371252177425084a9108a293c075831b15b905b61088a40829305240d2816d03bf25a43fe41938166023c3108689055905b60c988d10292064c45989310d521c1c0b684a9125d05b60c98149003205b4459848712621a8c36c811903be206418c8201145a035c1f8841a83bf1aa438388b3125e12b425081a5090e132c53788bf0d4a19cc35186a110e2228414c82cb11ae1114443865f1526077a165c6a30db21a8447f89cf157216bc165895b082a04242bc83af13550fc61a3857083272b9c0a4416d85da2b9c41a414982921f7456581490fae052408c81930f7e1f743e88431067a1f642dc873711fe0bb418587cb0a3a0fc4256816d14810fc635587dc829305241f8814908b222fc075850288b311643e0c6ab095222e222cc5b90e8623cc39b8929063603ac2ee84a905b208045704149832611640a487f68e9706b414fc29f065905263fe85b90e6e1a1c18d80eb162603ac086814901a911660c9845911a20c6c07580190e96128451688190ef2) (ReplayFast.packedGroup 6 0x2cc003800985de0bf405b81610005001e00380090d421a8c35289290db219144d189750bb6201c02ac56f010900260d5832d13820a3c15382ef05fa000c3b087e30f7e1f843f387ed02ba0b1c495810101fa039c079867b0c521bc43ab865103e61a5c0a28266800f06ac17782fd00aa1a843528687125219144d189750bb6201c30184590ade001c004881f058e01ca02ac1ab065a270415387610fc61f843f387ed0b3a0b1c495810101fa266433d87f301f6252c314860d0eae194430b8697028a04a4186824b0c02008402a86f10fd6035422a86c4816710ec089806b009e11fc242847d0356035c17782fd01660cb435086a51252191430189a90006136c33d80d28167035c17e82ef0822038423f8485090e11f421d8003016602dc0b0c59d01a7072c16c842b0d26175c2f185c1102e22f421e899903fe11041a280d302c102ce14b82a70fda1d843f187e7058e19ec3ab874f0d2a18c453582dd03b22502027c1ab009e064c0df80ab03be02ca0dfc6a50d521914383841d0251064e0d58061010e16cc06f82ef05fa01e402c82a5065a1a8c35286a90db219cc3838a93016e082c0b440798f7e1f843fd85e30ac22a7c2eb406185560fd4513832c809f06ac027804305de1da2027c1ab048e28641968a2f095212b425283d704e201e437f870b0e0223fc49486170db2176c0948123083609d4012833b0c1a187431d804f00c206fc53f80b78d26096a030c33b004a0a9c42d834900c1013e16d804f021501e617e81ab04e2091c1968a2f095a0f5c17780b700f21f8c0df827504e6176c48a8a4080f306ac1238a19065a28bc25484ad094a0f5c25082950c521944349825b058e24ac07d80fd028a064c1418078832705240c984e5117a170c2204079835628bc43280788507014c094864111fe1a1c49489fc816f06ac1968a2f07ae0a9c3f180b712561d5c3a780fd0c2e1b641678129004a106a138c1ab048e28641968a2f095a12941eb80e101b60bbc17e82710dfe1c0447f868712521b642ed8275050618a415386510fc61b5c0a282c71482075c18642718356035c17780db01c2091c196828f143228bc25683d7059e0b64349819304b60e2c0df87bf0fc21bd41388aa287170b1c06d80e1035628bc25684a507ae0a543148651028a01e400483a1041601cc34b86da80f30b1c25683d714fe1a3434786990ea201e457983ad14850b3e265832d145e12b425283d7052e0a9c344858d0b1e18b436b87e7016e1b3426e874f0496153a123ca2f095a0f5c35086a30d4a1aa447f89290db2191438386030126037c070824705fa0a0e177820b0d26096c53f87bf0ff61bd42f1850c84b71f0c419886b0bc6175a123ca2f094a1a24105867a83bf198409441938292080440b409389960d0435086a30d4a24a436c86450125010e020803f008624d20bfc1ab02e312b45174169847a08d41088209141a1c5428f40938c06268c094841b07620cec04940a5841a08d408e82e2812b1a1439e4093870219ec141406b80d605a43ee84870226037c45081ab0126236c04a87570e9e1d5447986170db21c1c19689c10252106c0c980b314360a9c1ef409582d2024c46d806b0fba121c08980df0f2a21c40d580950d4a1aa4322870702520d040c984cb0d12176c056885a812b28643ee409380d605a43ee84870226037c3ca88a10356161c04987570e9e1d5447986170db21c1c19681290836064c26580b3004a0ec41c083f70c3e1b4414a86148127161c03581690fba121c08980df0f2a21c445081ab012a1a8c35286a90db21914383841b02520d040c984cb015a0ec4049409582d201ac3ee8a190225024e1c0828280d7044c04985f504b22284438879511b6025440c82a103560cb435086a30d4a1aa449486810c8a1c1c1a08689014a11f42eb855100d619ea052c1ab0d521c1c34483410d4224a40c984cb07ea116204ac90d02e1024e04a816913722342035c26104b601ac0528249048e024c094416984b2044a04ac113035602540ef41098c5e06fa05bc1930211025608981ab012a1bfc3858703125223cc492832d0b720a640b4843b0bba128425480b682d3044c0d580950e161c0c49285b90dfe24a430b8168812b044c04a86a10d4a24a432289250b7205fc443887911a106ce44385dd095222fc43885db15e615ac0d940b7816e2342141c3f70da61b44367833f0c2905fe0d5816988760dec02f8475024e03ec34d4095822606ac21a814b08760cb41478299052a0a941ce847d090a0e2c04a84a1095202dc0b48751124a16e440c8561080e182c1c7807f02ca0784135817f06060a0c14282e682d312a40d584350b0e176c2b5888102d221c445f8af30367235c2958a6682d321942dc87430c2e1cdc34387390bb606ac0d984ad0c521944306863b0c3212a41a083bb15e61524167814500f20b1c166810b141a048a05bc0b70a6a156c2ae8546816f11d4404887d14c21fba04ac1b30b0e13241fb86d10c2a05a44ba80050ea207344928095016e16e440c856103c10e2e21d8113073a121423e83e50b46177425e88d100be16e428e87430e82185c32e8a0f08260e2a1f2c43b06f611d402f81ab065a15643ef85d70bba10fc002859b0186100a1cec1ab065a0a9414a8341036610d42c38193098e132c30686150c3212a41f186b50da2))))) (q (q (q (ReplayFast.packedGroup 6 0x2401481ab086a079c16c80d7010e010c23f8485120e1a8435289290c8a249450385b910e206cc33d88da8087021c02d89068053002408981e7064a10ec3dd861105b20c9421d80090f7600a43ce85b90e6e24a406b82eb0f42010c2ee84bf12d1010e2dc87390db2105c2d780c680530c9421d811303ce00243dd861105b200a43cd81dd0b721ce436c874311e61cdc49480d70ef217743cf8043097e0cb4147877f080d010e0f3841b068e15c43da40298b721d0438387390db21d0c479873712520694243837d09be197c3dc400985fa05fc0148009063601dc3df40098226079c16c802905fa05fc03b87bf05de1f8c0d580e701e61bc423c87bf0ff6178c004402982fe021408981e705b205fc03b81ab05de0bf408983250876103c06b8043005211f424280050396039c079804f0d421a9447f864514820894094404f810e0c944888779054e034a021c0870ed2207c03082a712221a8402d892908fe121433d40298356010c097802902520cec43186428053021c0d5812f00b604a448886410c8623fc49486d9009e00a420d417f85de0bf408981e7064a10ec207879d0f4205fc12b831b0d42072c16388ff000a273c1da87b482ff0c9421d82ef0f420bf43ce811303ce05fc3cd82d90e521ee4153840f03ba064c196818d012e00120c9c2c7072e162c3db87ab0f4a1d6435086a511fe24a435e8a6b148226a44ba85db0bba03ec1038227044a1ec42b5856f094a29b428383eb03071ea41b4838882ff0c9421d82ef0f420bf43ce87ab0f4a1d640d28487058e24c435086a911fe1a1c49484ef0e0e102c4e7830512ea176c2a583eb099505c64ab89da82d30e3c3ee412f810e08bc02d891082270c942078006808301044d3404f854a0a54027409580be147411e40078226001c044812f05fa0252059c4b30dd219aa04ac7f5033a0bbc41680b310220a64193819d01be1a9432286a30db21a8449488ff0f0a218444981af01ba057404a8101020a1bcc53c40b38fea037c0ce814b063202cc1478a890bc615842eb849f028b296c1e583bf050e0782059c32d0d4a1914503887f02ba02cc08288c7150a08ac45b412f81120bf40038089022610ec0a282ef025d058653688c4825f20b43fa82990faa0c6c0b0818d025d058619686a50c8a19cc0b4805900a605820b4c127046a03ec0828211116e2314536887f0e5e1bda0b0c6a111fe21844498a7e82bb2a9419641458fea1f544088af1118e0bbc4168a89016606343ea812f95de000a059c58b118a0cb435286730e5e0dfc43f4089800e044c46485b90e8623cc044831b015728643ea4089800e232408985b90e8623cc50c8088814b2324049c5b9011b1d0c4798a188113001c46481130b721ce436c8737125223fc3c28089011a20b44b481a7032a024c2ed85dd086609e42bd82dd0b5e060a049c0e101b6046c16f82e30592176c13c8744811b0bac0974089800e2324089843b0b721ce436c87430c2e23cc39b892911fe1e144088089105a0dbc5358a410bb6177413c830303f2022c0d3811b0865022e3c282d901ae04a405584328113001c17587f50faa2324089843b0b721d0c4798079065a0634577800480f323242dc87371252177417587f50e721b643a186170f0a0a9414a807901ae285c219407984660b62003c113000e01e4042c07706361d743e387cd0a9a06ac19586a10d5223fc34389290e0e25d42ed834105de1f0c1638a6b148203f4182830704f2075c12481450c9e194432986010c521dc407081be80f3001c089806b863601ac03bc48701be06ac03b406b835625a43ee4009812e1b5400e400780d6044c00381ab0012037c2438077926201560df805a80130bbc0d5832b0d521c1c1a086a50c8a180c35089290bb625d44d1868711fe015403082c714d62904182830704f2092400480fd028a19443298629037e021c03b8770801306ac19586a10d0e015403082c7060a092447f8a4103ae24a418386a90e0e0d0435286450c0625d44d180e101b60514042864f0012180403bc2fd0fcd018641988c104b501560d5832b0d521c1c1a086a50c8a1a8449485db12ea268c35186d9100e1a242b7806100aa021c23c82fd0fc501860d5832b0d521c1c34482a10d4a191430186a30d021a84070808500c2132c03b858904c1016e3548707035605c4049404f93460254540400983560a6419686a90e0e1a943398645008616cc0048059139608d454980fb020a08440b4885d10a629b4434400982fe06ac02180e105320cb435086a30d4a23fc49486d90ce6268c052861904160252003c06b022610ec027847d090e001c02d800901ae021c17e8078810f06ac11882a513b1016e044808d010e06ac155832d0d421a9449486451352176c03785dd0ade12840428129024608c402d80fb05fa1fac3fc83d10fe50216343847f090a121c07080db08220bbc26d87710d92180432982cd028a076a003c43b022601ac027847f090a121c23e80b3000e021417e81ab0876000c0e580e701e6034c35086a512521914301808b0182073404e8875057e178c4c940d38876072c03c81ab065a0a3c17780b70086022c3ab86170d2a04a41148a408117034c04585d7080e178c00f40d38bb615ac2ee8805102e2b0c57985e3102a08ac29483c0810b10ec089806b009e11f4243848508fe) (q (ReplayFast.packedGroup 6 0x177203bc8710f2e1e54003800b054e046420788bf00ee1f7424b8005031a06d4196821f0d4224a42ed856b11a2141c0e5850080ef002c153819d1432037c0ae86a10d461a9408189290cae1b6432285dd0bb6066c257822710b6106c1db815a807f0bbc153872711ad002e051800b0d4a24942dc8076801700fc17d802f000e12ec00580a303f628e43b087ed017100fe051802f11c21eec3ce879f007e142c3db81bf0f6900fe0d387a1058e00bc3dd80a3000e12ec005879d0b6e1cdc39c87410e7e23fc494865d0c6e2904535880700de081c4ea87b701620aac01f832c817324a40d940b192521eac3ac808f0c5219ac31e806f081a085c0ec8630807f1eac3ac80b1007e16542b585010a0e14c40c140a3854e0e9c051800b005e001c3dd87dd058e06f424b8a110d421a1c18d80eb0ebd028e00581a7000e12ec01788350ed22094041c0870b71002e00589090656294c0518083001628e447f8687125220844d18ad50cce01bc045c2c701162902051c3b30015020e00581a70f4216e43a188f306520a9c17d87e28017002c03bc02f03f5002e01781a7106a0b1c45088710f2a0a9c1cb83290d421a8c35388ff0d0e24a43408a4114d60c1418385db04122754065854b028601dc0718151029a1a44303800b0d9a19f41f6824d0c56155411286b680ef00bc0d38835054e0ca435089290bb60b1c3438307028604f4182854b048623fc53580cb14820e5c2c587bb064a0c7c003814b11a201dc40c831904021594274826d04d202e404140778d4224a42ed856b0bba12844ea80fb0412081c35186d904460b1c45088710f2e1e542c3825300ee0b0421b828d0dc2062c05080a30d221df4113834d083508be4948806844f120c245845883f71ff417d87ba83db268c3ae80c683c3268c3b280c6837f149c0fd41a785da069a0d9c807018f17741958329015e031a0d3c02f034e06fc0d941a7805e1eec2db81a707e21d0a0efc5eb0f5907761ec83ea83b7112c17240b187a602c202ac5e900a902162f4808483a712444534035878e00d20e5c52506e906fe284802f0f761ed42dc874303f623cc3b341b38f7614643ce41a785d61e72054c5dd142e02a20c9cb010b6d04be0d382ab065902a62ed85dd0aee10ca043c7370e8624a447980870bb900fe01f80a881a7034c037402f85fa00ba05dc6e70d2a29aa027c195009d00be003840f025e00bc17f80bb026900be097802f000e103c3fd85e505fe1e740c98467139a00ac17787f90fe61f8c03782c70b21064e2f287fb01121fe439382a10fc2058618c81be825f1fdc017c0070bca04bc5058007025e119c20781610176188c0174161800e17940978467139a233c50288cc825f04bc0038161019317942078135011203244418a05110904d62f281348193179404481b302de064c24b85d70ac6032400d8013003a0a9c393870c837f1594100817315fd06ce18d816f03271f6c50287d882c304bc0038161032617940df81b30f96125c2eb855f039506ce2f281b303a5075e177882283a720240b981cb8036004c42b41bf86360c643e588090367067414c83270d4223fc1778823058e24044e7887d0642220a0c9c0070bca161c0c980a70ea6290a0c9c31b06321f5c409819d0bfe0a644ec4161825e05840c988ce835f05cc5214193854e001c19486a111fe24a453585dd01f6041425089ed117105fe4e28173892a27c20b7c5ff13ae28620b0c2ef105d04be17f812f000e179420787b5026b14cc2ac849305de0b2c37184e480ab0c642b080550bad02260448958825f001c2f2840f05de039c07982ff022501de35089290bb615bc351851b00ee18142aa88ea82271ee426287a081e7247416540e785fe1ed2017c3ff08ce14fc1c68395026a00bc524863e8177119c31180ba81a7245453540c782de0dc2052c195055d025e3e787490a01022e18281d7042d02265558aba810f1364195816f15d5021625886ba80f317444d0407784f61a843538687125218dc18385dd0b2e050c0b983f307ce216a035c06f0cfe259202dc1a1053d007e0fb8203003d015624a8154805307f458840078012001c192843b0f660c6c01487f500b61a9449282fd0b722322003c00900521fd4192840f00aa001c17e88c90b721cdc3a1868711e60bac41682c704a9016e439832a80ab002401487f5064a103c21d87b310c21e1440881f900aa23242dc87370e861ce447f892911e6185c36c808905d602944168a6b14820dbc2ed85dd01fa074c13c81ed0116009c0d3843280ab002401482fd0fe900a600480290632204414c805504be232202ac009064a10ec3d980290632204414c831b0faa21cc19386a10d4a23fc32285ff10fe0bbc4168a6b1202291c07d8161116d013e0d386188053002401488c90b721d0c4798779064a10ec004802911921ecc2dc874311e6088c2078089014a079c3ea82d906060a8c03c809715660cb2014c0090226230c0f382ef105a0e0c2c588c50f9e158c44d402391fe24a412e4009801200a403580230666044a011c02904b2008a021c8f3120d008e02780d7022600240148043035610d443888a10ffa1f741c781d105d620d448386a10d4a0154494864508fe1214091812901fa008c2fd86010cca1b242ed857b058e188202ac1ab00a9013e03b8028808700a4004806b0226) (ReplayFast.packedGroup 6 0x124421282d31285016e43d80051109009e00c802700c21fcc01787f1013e016c05b409f80c200bc3f8809f0fea06ac05c409f88ba28da030c0c300c214cc2f1855902920bbc18c831b0152241c04f86a100be016402988ff15a221dc53f8822815322dc3ea8811105a0a64480409f90e60cac4f486a10d4a1aa434389290c8a1c1c2ed87a7025215ac16381050b3e0c1c45b87d307c6054c26540618186034c04f8061015221f204fc8bd118e1674433406181860dd41778abb013e0182069c11302b9030e061813500b7117402d40c381920dd406982ef03222aec06188231106162c44240c380be060c0d282a7033a030a069c37502a22aec50288ae81731fcc3fa84a90fd60dd43fd85d913b6148c27f86ff12522be2030c1ad1059009e00c808f004e1fac43e80a9110a018443f859d03ad01862f1849100c226544a840a9854e018443f8989135101861778191104624043e54027811e02a401380610fe602de4d987f480c3017c05b85e30b0e052c24d831b0bae0bbc2af8061113602e444f40b780be21cc17788b901a626b44f481051059009e05480270fe61fec3fa84a9135206ac0b840278152023c02f8a59004e052c18d82ef0196079c05b8a21047a06ac33788b7120620b20abc2c711cd02de14c82a7151202dc2ce88bc819703d44d2402780be21cc0c58a21065a274c35086a50d5224a432286730e0e268c09482ef0476009c06581830f4e242c08283f30c4e22dc3e981570995062e1538a89117a26b43ed41838ff622f441987db00be062a054c08f03220bbc0cc805f030602a40d2819d034106963e987c30b5a1f620d0c32b09221174352864513ca04a20ccc7f30f7e1f8c50c81050e9a1a820c8c45d128d060e177805f030622f441987db031704140ce89e88307017c15380c3033a1f5a061c49108ba179419686a10d4a24a432285dd0252128406b84d1099e10bc1de80c3080905ce01788aa8227054401787f11152044c455415d805e21ea0adc5e5063205cc0194151805e22c2089c4a90589027e2ec81130b1606ac57d809e81cf0ddc39140b381ce15f407380b306d6235a09ec035085904be41687f51022008c3508778822721fc45b882d0b5a2312073c10501cd025e153852300be146c399823b03ce081c04b40e791fe1b74073410380be191435e8a0f12920e1a073ca5711cd038e1538a77143a2442069c7c30f961f5402f80b88197217440f80b910c102a622e80a88173041452e40b3820a23fc54d819905c500ee01d834280bb0d84274405780ae0172054c5ef0f0d023e01788ac811711ac21d405b8bde251200cc32500b6022c45987bb01e20bec00c893f0875022e17f87af011e1ecc073808b0f72178c29980b301521712059c74b12621e6a045c2ff0116023c3d980b3155e10a2059c2ff05de0bf43ce858702260a9c2e1844d08c21ec43d483750952244c49c408b85fe023c3d982fd0f3a0bbc07a82d30f3602cc3dc85e301722abc04540b9883e29cc2af8154816706943d082a7065a1a8447f8929015226b453585dd13ee1ec2054c6a1089a1e3c3d8408f85fe11742f284910c4a022e2eb8155078a109200cc45f003101de07b80e90e5501d6288888080b700bc3dd800511b6001c03b8835010a0c6440c805b014a257a02dc02f000e001446d8085058e0c6440c831b0fba22844388795097601d405486a100b60cac1948191052618b404786fd0e4a19ac05987570d2a1a5c04540b38bb617742bf83a30a9615242598305081216c2054c2c711fe1a1c4948a41060a176c13c854b011615fc336872480eb0b1c00287790d421a8c47f86871252195c5358a410ec60c1418385db0bba05d4104854b0282050c2bf83a50e3a1c9424580750c0218b407181a102b50296163898f0ef101de01782ed0f75002e10e82e6800b01dc2dc8005015202943a188f300160ca415080d705b202c60fc81fd1025002e470854c800b02a403b800b0b721d0c4798007000a046420787bf0636125c00180a5031a035c19682d905421f8410087f6815301dc049800a814b002c2dc87430c2e247c00585b90e8623cc097873712521ce436c8617000e12ec05440778b0e00bc00287fd016202cc3ee80770eae23cc47180a50ace182a052c1f906360b6405c838f0b06101a03bc00b00ee00bc00287fd106a001c05880b30fba0c6c27688070bb615ac05288190b7e171c05cc1f906360b641c780b9152d029645087950b0e094c47184790d42029447f86870cce022a059c0b109da028c2188077005e20d400384bb001600141638a190d4223fc343892906de0c1c40385dd028602cc04540b1800a01dc01780b10fba20d446b800b0ffa2284438858700de1d5c4798695025e238c5358a4103f217dc10982151282008439088d103f2159427280b98482101a058c02f11ae002c037890f1431028e03b802f106a002c00287fd0b0e22fc08280a314d623fc35088e3037e2342051c077005e20d400588bf020a034c46b407785de001417587fc807f01bc46b4005800a002c1118119064a00bc1814005854e097c00382ef00160a9c08c840f0f2e00fc03b80a30fba0c6c24b8005031a06d4196821f0d421a9449486450ce6176c2b580b1110e281c2b4872e81630dcc28340a385de00fc03b8007001628640b786a1110e24a41b9845114be))) (q (ReplayFast.packedGroup 6 0x1d0c4798007081e01e2041c093001101e608c8a19065606340018497092a2712030c4970bd20c72021c34b070d00fe0c68a06805f0024002805b005e00fc0218061108216dc39b87430e721a1c47986d906520cac3bc828f0d26205c18c820104d2090c18283090b5e053c0a6841680c300242dc802b00b6010c2f481610ab200fc39b8743125223cc1948779051e176c2b585a507fa151a021c03f04460154004800500b600ac192804310da1e4444e80610a4a235408782ed10650186004800515c625ac40b40438ab217a41ff85350ef616a42cf8adf04c60a0415f81c300f100fe02a8005007e002402d802b0ab217a44dc85b90e6e1d0c49488f30bb60ca42b5828f0b4a0ff437a403f85f61fea017c009000a00ac25d802f007e010c3c8889d1082021c2db4043805e002401584bb008616e439b8743125223cc26c81ed0bd212ec24b831d03c1010e021802e807f00bc0048005005612ec01f8791113a020a01fc02f00aa0024002802b0b721cdc3a1892911e600fa017c009000a00ac25d85b9005e00242dc874311e61cdc4948005005612ec19489a3052601843c880c680c31d0c4798329051e1cdc49489a30656016c01584bb0ab217a44d785db15ee15ac3b085370b41015600287b90012016c01580850f3a01843a188f306520a6402a879e810b016c00289b90f7101862db851d0f52156c0aa405b915a0014467802b00b6204c2f48319035d016e3da804305f61fda021cae3001100be39b8743125223cc017403f86520a641ff84690bd20ca4195828f031a135425085df0ad61a4c2d2402f8bb60ca41958275015e26bc156865b036100b600a800d0e5500ae192843b000e1eba00cc305040e2bf2004c027001200b401580190cc6193200cc02700320024016802b005e23244d988be805f124422d88e4805b002401388b3000a236c43c802b91a2009e17e8009011200bc230802d011e1c8c1b980270fea1fe43fd899b09ea1efa013c009005a0224017872306e61184013802b0c9a03bc16a85d3106d009e00c8089005e0024230802d011e009c3918373007e233c15389110d4223fc49487990bba19a4418403f807e231a013c02f005a002404780890032009c02187f50ff2016c3fd4043805e00b4004804300561724326404380320224004802d011e230c46782a712221a84494806f119900b6044802d0fea1fcc4d98018805b00bc004802d0e2214bc02183570c65010e004802f010a233c0218019054e24443508929135222e2021c089118500b60448009005e021400c811906f200b403087f50fe61fe43fd89c300861d5a030c8c3119e006415389110d4224a44d4806f117500b62308539005900fe462858b105900be1778089001200fc04784550032027c0178061115620a44a682a712221a8447f892908d9023e2f1822a807f0064044803f02e50226004808908ce124401cc039084a0d4444a40898012119c2f28a09011d00b61ab8393071a02fc033802d12dd02162f189fa80c300bc054403f936600bc45440278a5e076a004c009004e0064052803f01660bac41a88d1011207f450c86a1067a0cbc16c842109d100fe01380a5007e232400c81ab001210c444388a10f2a21c43fe80b300c2022450c86a5010a191440c847b140d022620780888167009c01f80071165029600c8027110e00fc4648009086222843ca887106320c6c40c87dd00c224c435088ff125202143fe82eb106a290453585dd0bb6081c07d84a10ad6248c57a408592621a84343892912ea1a9432288ff0d5206ac02f8299140e03743a389d301b229fc020810b048a18e418282cd0bf500fe0048027007e021446d80051166124422489dd00c1028e16687e8807f009c0048061007e0184013831b0fba221c00c800502de236c4dc87fc807f22cc248844913b900260308027117e00fc4648009135a22cc044c7dd07c203d4237403f80c2009c01f808511b6028c4598491011220642b2820105b213a404bc42113b902260138061007e021446d80a311660dd445f888700320a8419486a10d4a19cc04b87dd01ea02940598088814b1ff44f382d8812f009c01f808511b60a8445f8019012e240404487fc807f0064013831b0fba06740308375117e221c19586a11252025c3fe80b3137220d446d8aa1007d025e0138019033a0cac352864500c2221c02f85ff025222cc06b849108dd0226175883480c3009c468405b8e0a241a013c2fd004e016c01787f1089a00644cd82ef0f7e1f8c2818a1880b7009c030805b089a111400c808905de1c8c1bb852312d604bc48386a10d4a1a9c01186730c6e208c04b88328113113451b405b80c2016c2ac814905de0c6416887cf005e20a440680a5115d016e00c802700c2022402d802f116222ac153851b07de038c0d583dd06d215cc55d88ae81131794249808901920bbc054c8af1162162c414406180c21fda04fc02f0fe10186030809f004e023c226878b01cd018601388590a12027c229878b0bc6006403082ef005e056c43d88af1052203402f82991449027e00c8027013e2964054844d133602e443f87cb12621a84177833d104502e6226899b10e6017c05c88c70fb624c44f486a501f618d408140b99186038c1b48722815302a40a840b78c2e281a054c0051159027e01384530bca023c030c3670c92) (q (ReplayFast.packedGroup 6 0x141c034404d8a0201a2025c50500d1012627f8068808f13b42c2401789da0dda00ac52100d1003600b8015001a1c64079802d81ee026c04c8091008e01240598963005a16e43a188f300961d6c22f80f1142604ea025c04b0b721cdc47f804d02ae1e0a016c04d0f06012c00b876f0b721cdc47f82f702ae00b2059c1090f0601362dc8737125201340594109881e005c006801502121c6401780b28213042417b875a8213012c2dc8105043103de04c85b9124a1d4407b8017001a00543968017001a00544d486f8809b1774250804d0092111a07bc0f70f05041e02f871a81ef01340248a68815b04040cb89e2809702b43b5809b0132012c024832305cd03ce00486f88167005c00680150df102b6174876a805f013c0174085831212e2039c44f085101a6034884b01e601cc462808511b201a442588af009e0422042c0851062124416380ad01e21edc2dc873711fe239c45d8449020d02b60428831058e0d9c45d89330f6e28ec473407380d2212c5738069109612ec03988af000e073a039c7d900d2212c24d810b01ed01a608780690bd62352034c10f05ee0be446b80ad118a021441882f50ff201a43db85190b7a1cdc46c822f0e821c1c3a186790c2e24a434388ff113221a43c6836f14d629042ee85db01fa082425285450b12046c265847d0772186c47585f9081e0374375848e80d3021441882f50ff20be446b82f70f6e02b446285190b7a1cdc46c822f0e821c1c3a1867912521a1c47f889910d21e34034836f0bba176c252856f02360774265406988fa021441882f50ff20be446b82f70f6e02b446285190b7a1cdc46c822f0e7e18dc3a087070e8619e449488ff113221a43c6812b00d2067c244848106de177425e816280d3021441882f50ff20be446b810f05ee1edc05688c50a3216f439b88d9045e24a434388ff0e820cd444c878d0fb2186c163836f14d629042ee80b30bb603f410484a500d215bc358807282570a74161859707ea29fa08dca41041229ac07e82c7033e06a453f807302270a74161410f862202b4462808510620be446b82f70f6e2264434878d05ae22342ce810f0bae2a6424c87d9115e00960cf8024821f158c46640ad919a17b418880ad0bae158c44640cd91fe102c306860102820332086c101031e048a056c4951119009624380df0b721cdc3a187390e8224a430b86d90e0e04a4091896d07f2131c04b8381015a040401283af069e1abc35686150bf20cfc25a4097890e206a042c2e91096043402788af012e03a446682eb0ff20bbc46b8085118a12445868429102a116c51e8a28821300bc45740979096025c457804f0219025e175884b05de235c08480f10f6e042c3ec810f119a286435289250b7a142404b410f89e62332084c109021b0bb43db4109909604343a188f314321f6408482eb102a1de43fc410d85de16e446b409792de28f2042c84b11b212ec00388af012e03a408687d9010a26b445d4085937a021455a410d909612ec46c8007115e025c074849b01ef11bc466409785d6212c46c84bb08761edc0d58007115e23343fc82ef11ae13cc04b82d9161a0c6c40a84df0fb20a6446a8a310ab214244bb8a3c812f13cc07b810b0e1a1f64086881503ea108c04b410d8ff20a6426f8a3111aa2b7c51e4109862e042416c410b81ea03ac457804f0f6d04260ff81f30e19041e4ee88cc811f179c047410381da1dd2079c00911b101060228211008103be086844281cf198c35d40e3860e0c1409f814114f5033e09580cf0d8103861ac8351112103261d5801d0026006c1a18424818f175c21683c900260d92061c575041e13da05cc2a9047502a651b8847013e214405489591412212c1bb883d09e202e2054c5c913b9027e541884905de0bf43f282ff0f4602a441e884d0a66027c4258ab1108603cc0618846817f14d43bd40a9909a2074541853f018e11542308467108a210c42380bf0dce185c05480e081870bfc3d182ef103a030c36c809f10962a0c02f884d107e20e407084871446067c06986410c8e212447f8a6114fe200c14d806d020d030e0638a830dbe190c17780bf108a115441e8a2301c102fe061881c813f0bbc40e82c705de027c40e868d139d027e0638a8305de207417f87a3019220f42d6884508a6211c04f8843109a1b64070848701be106c424834702920b4405f40e18f8a155c3e440d381c2253a064ca8309da21341cd89b107f626da063ca830b89030e53284a910a102fe4268849136214cc27540b98e46211202ac0550f5d02ce18780f502cd006616386970d2a006416e40af95ce0022054c0df10a9029600488b5009e1ef204fc465089a1e8c2d6884481270c1413b85da811f179421d4089889a0dd2043c9c703ee080c1a2408588960dda041c5bb120a239a027c04f039d01fe06f848712cd01e624e856700fe059c135816502ee03040e640618a16146428b87f90fd61fdc1b187e0809f01e400485b90e6e23fc027882105d61da2027c0090b721d0c479807901060ca400280070e6e24a4111832b015e065425d808700c20a4c4d187390db21a1c02786bf010a02241cc839f091a082a044c0a3141901864d1854d00c21d9408440618bd201840bf4087815e16e439b89290e721b6447f87910bb609d4042811b05d629ac41940858866177203cc0090b72) (ReplayFast.packedGroup 6 0x210c3e887af0242203201fc64b006e00f42b184e909ca0d4c1e180d70a120d1c16985d700f201dc2db87370e861ce430b86d912f600bc41e884501921e8c01f830a81930bb4099833d103901de01e856309d20f0c01b84e50a120b4c2eb8079079a210c2de874311e61de4406826f051e0ca201ec64b00360074009819909ce14240b940378c960d840fa81a30a1200dc27485630b9a006c00e80130dea10b4064839b05f20bdc03b82e9065e05c438f403786c200dc01e8499085a07dc0748190816b0c442eb403d86c200dc0d184e103ce00f40fa864b0036007437a80c90e32080418882f70a8e055405a85d702ca0be4331416593761cdc0b281fb85d2195205ac5e70bd6182c05a81e3853a19d20d1c36109c6139c2e682d5085900f60fa83610346138c27385630ab2029c2e6803703ee006c37a89dd068a1a7c0ae84610252143c01e41a386c2078c274803703f6082c34f801b0932068a105c1e306c207dc27441fb86c213a401b81f703f500de01b8013093210b20fdc1290a7214d404d836109d2142401e84990322068e074842c807b192c0fa801b0dea02d4305803d067215cc1008547053a16e439b873f125218dc493880712ea164c2ca84a50345078e0fa864b0aa2158c05385650b9a006c00e80130dea151c4ee869f053a026c094844b03c61c4a0fcc39b0036007400980c883eb0d840fa81fd09cd07d61b0864b047e13a42b1801b003a004c06482f50e31071606f888b0b6900064078001041a01045288043101105fe2dd80190e85032e097817e8113071441f8089019507560e085d6838b022417c88a0831702840c5812b0b4d06ee0ea81c503b501061ea8040820f145408341038376040a061c50f018503be22b80ee83db12ec23a41e1897611c20efc4bb096d001e269800683bb133c00341db89ae001a0e1c1c3000d071e0e38006836f06dc00341b98372001a0e2c1c5000d0766224800683af133400341d588d2001a0e6c3ff000d072e1fe80068383125400341bf892e001a0dec5f3000d06d622f8006836717a400341ad8be2001a0d5c453000d069622e8006830b070400341818bda001a0a3c45b000d04a6003845b03590446097804a819b119c00340cb80122292044c8a50986268a043c15b0112171202ec0090d1500ae04380e9154d001e003802b108e0024465402b800e0be44644007800e211c01580cb0fea23bc02e40ab84222ada02ec05d118e001c42388c3002a077a02ec0ab15de032c3fa8129053a04443d9805d1156146400388470faa00ac06f878510c2224c2da87370e86185c33c819b021a07a416180cc8253032c3fa805d115602ac23e8519000e211c188881104660b6406b85b50e721b6420d83470ae2230a088c00705ee211a055c89b0222032c3fa805d000e211c18885d700f30bdc30d405d800e211c18880cb0fea226c0e980ab0a3201e409485c700b904a600388470622226c0e985d70223158c46140ab918e075436a40798196001c42381d31136232c2d98587030a0b54174846f085a20b41a885bd0a86008c39b402b85d220b2003c0cb0fea00ac43f81a50f66013c02f88ab000e035c07a88730252191435280aa800f06943d9804f1156032c3fa802b10fe017c28e800710220c6419285b305b206ac18181e7040207fc4df8473022225cc0d987430cf208e410382e70302006c0a38323050a01e20d9c02b10fe032c4dd87f4834b0c9421d402b864a10ec0d2802b0e8623cc3d980ab03a606be006842c815703d405541ab800e204418c899715b60b62077c12f01dd00ae0d78119035600aa0d7c7b3009e22ac0d5c0cb0b6e1fd428c81aa800f032c3fa88cb000e22ac3bc86a5124a26ec43f85bd076606ae0d588c681970bec065402b8056232a065c8c3035e161c17a88470f66013c45585b303fa06cc0e9864d10fe145c0da8811019621cc51f41b5863215942fa85d6836707f417a88470f6616cc0d9853d08e6013c45581d313b906ce3d9804f1156139c1ad889a8363112c0a441af918e26e446141ad83a600e20d5c7f50a26230c1ab81568353028c071405d80ba230a0c2c9650e6e24a403788ca822b04540c28179066d069e1b48612834b22ac00388ca81c30d4c447407381e201ca006c00d01c100ee006803a8343003415d4199801a0d0a0cac00d1309064600683a8831f003413f418b801a0aca050c00d0141062613e8220830720743e188f7106505fe225843c82e7032438c82e90e3e0bd417b86f10e5605c60b28a348193003419280f30e5610ec1d480c9005e1c5a079c00d075203cc30581710b7103ce2d980f282e3003402787170e8623cc0b8873514320bca0b8c8f3009e106450c8708819312ec22f81d3019105be14e859282cb0b1c1a288ff1252290453589cf11ce081c07d80910e262464223402d85f21c62006c02d05f20032016c02d0f2d01a64ff8068810f021c0344023804601a2005c00b00d1058e55d806880fb01f4034416189da26da0aec78100d1056e388806882af202c034415384a201a20a8c7cf00d1053e3c58068829b298c034414b93a201a20a4c98d00d104fe4ac8068827713f40344135843601a2097c37300d104ae2c08068823713ec034410f89f201a2085c52300d10426296806881ef14c403440b389da150204dc52500d1026629580688123)))) (q (q (ReplayFast.packedGroup 6 0x214003408983a6109a037c1b503a6039202bc0030fad0136085804c80ab016405c40518552014411e403d800622b201bc14102860242017c12b0645009e06681ab06e9005e001805a802b06f40e381b90315001646f800505fe0292002c2f910a1000e00181fd000216cc325802714ea000c0fb8015040200042d9864b004e00140f38017013e0bfc41e85870cb2146c3d1805f005e042c0b184e306d20d1c1c3891b0d8500be00085b30c96009c00181f7002a005c41e809f0a36080432c81e7007a217a00bc2f9000100560008005000614e400a84e3003600ea00ac001000a0382000c003002a07dc00040158406000a000c02f0002001432581f9002e054c41e884f032200dc3f2851d1072031400181e70b761cdc3a188ff125219e4100880300aa1e8c00a884d0cb2280c11e808914d6275402b40158006080440180550f46001432581f902a620f428e85bb0e82197439b892911fe00540ab834700de081c520808985da2072037c83d10720314025804d06d215ac1c382ed103a29ac520805702ea178202ac0050c9607e40a9883d0a3a16ec3a0865d0e8619e400181e700be078c11c884d040e00540ab81a7009500de0fe8002802f00040178003002e07f43f24017800200bc32581f903220004427864b03f2000c0f3820110060eb447a873711fe05b440e82ed0f46005c2ad806e802f23d439b88ff02da20743a186791252005c41e809505220a6c41c876d0bba176c2508579152a1df4422402f8c9600040fc800303ce00dc004809b0112144c100802f101a0a643bc87270d421a9445888ff0ce6156c0b6823d10f620a402f82ed00a9026e0fe802f0fe10226325800103f2000c100864b001200140a98037005e21ec562880c804b022401240978112038a048c08911d5015e044805680f7022405e4077811229c2035c089150101a604486908087022434e403f81121b3a019c0890c1900b604489408053072c0ed401f866216a2000c005000600dc0fe8311005214240168033007e000437a82f70f3a007c3fd85b50e821c1c02083ef012e1efc24e8a1f153101060c081d4803f022400181fd05ee1e743f387610dea142400285eb02d62a64174847d03821efc3f180df12ce0092000c089005a00cc01f80290a12000c10081f70406079c00f88050dda031417b879f00be16d439b87430e8223fc33c865d012a08e41748801058e02ac16f836f11ce005440b82a900021a4200fc02d006600fc32580290a12000c0f3801f05d2010406282f7008601a44c8809480d314243d087b901560052021c08903c616d43d087a50e6e1d0c16388ff125219e450185dd05be08f40ba8056808314240fb820303ce0d1432a80ab140616ec10387371392024200fc5090082264400f40418a12017c11485bb0e6e23fc52082e905ee1e8200fc29b05220a74001801f05ee142403d8003000a07ec188832500360ba441981830bd607140ea401f811214240f382c7015616ec11c80150e6e1d0400f886d11fe197406282f705be1ee4082810112160104021403f806600b40148509000608040fb81fd03ce1e4c3fe881905ee1eec02f82e9106a00fc083823d002a0a7446d403f85ee1eec163866f11fe1a1c16f80fb125a022433b89df0cde1a1c338879510e2035c0b4819b0c0a06a2019c0290a12000c10081fd03ce00cc3fe8819110e026c29a88db053a00f41748834807b0b1c1088a868067000c0fe864b00661fac04d853500d61fea019c5090006192c01980150a6a0ba4055882280670bdc284820103ce00cc442809b015625fa019c0330f52026c2c5807a806714242de873705d2136c019806b013500ce04485bd0e8619e430b873711fe1ddc4048823053a0b0c16382df1482082411e811f023a17f2016c029000607f401b864b0fe222cc016887b013614d4458858b045900b600181fd006e1fc417b87af040220340f381e311620054174882902da254c08340298622000c0fb81fd000a00dc271803b00360bdc1e18a54800b000c32585510ac6156405384e10aca006c00e80130a8e0d140ae8005065e142c014829d051500162b1801b0c96029c01b8033000a004c00e802c8007192c0018009007a0bd4427839b0a7627ba01ec03d000600dc01f831105f20bdc197860b0ffa13a41e185d7066a0c2a01fc0030c960024427839b0fca207404f85630b16054201ec64b0006002417482ef109d000e01b864b007a158c2728509007e0b6458683110636000c377806905f601bc0178055101a1f440ac88b080df01ac4264003807e00f42b184e907860b642e58b0d06be13942848353077a192c01b831b0622000c176806f00ee1fc440688430fa21de414c86a1146224a403cc921000d01de0448311075a00bc2db87e50aae20f43b688391006207439b8739058e05fc34386050322028c1838305018a050c127406f825a04dc037802f0b6e207439b82c702fe1a1c496819080df1fc440688430fa220a43bc82990d4228c419e81b709720772001c31b0622000c0c6806f00ee1fc2037c311005e16dc3f28557107a1e8c3a180df016d00fe01e856309d20f0c01b82d30bae00fc17a82f7143d00fe325803d0ac6139428480790b6e1cdc494803f006e00bc3f286ef00d201bc4264079807a158c01f84e50a1200dc32587f10dde01a40c988b080ef) (q (ReplayFast.packedGroup 6 0x21f2023c057008e175a02fc47d090e175c02bc31500ad01760758056808f127402b40418bae0f0c00d8013003a066201fc51902dd00e628e81c4806f027c0734031836a2582017c887013e2212013c46300c5001600288490622000446781810bae0b5c0178026800b0a6416383290d421a9447f892505ba00142de4029836222e2013c1190a3216ec39b822f00ae1cfc31b874311e624a42a8829d0652009c014402f8302000436388cf0f12219416b8a43075a01042a880cd053a09ec2b78a01058e1cdc3a186870d0601b401b81eb04c100a634581430f1221942cb859307c615bc01483f507d201ac04d803e80531a2c0df8185030201e2013c40f0071005604980768017059c02b400788020af2000c68b0366027c05a814100020054023840f03a6028c2eb81cb00520a3c003818d0182002c01780b300ba009c09689790071009e06085d7039202740bb8031085a03541ae8199004e049407081f1026a0792018c421079e03dc018808080bb0774214817d016d00be02381d3036a03c4214400b8052001c34580b5002a011c0e981b30bae0004005802f026e02c2005c18f034205e4005402f8182005c18d80e1013a0722003c0b50366011c0e980a30396001c250868b013e1aac0a04029800206cc34580b5002a011c05181cb0b52042404f814103a61694095802900fa043c08d85090bae04a400b831b00ba015c042818d005e017c0598089010502ce0bc80cf0202045a02fc2e701f6048441e805f13762784093402f82f600ba042c1b30d1602d400a804703a6175c18d80570002028c0e585a90212017400b809f02821694095802900fa046c28481db000e076404284b9030e0b9c041c121108a20741638082805306d401440478d1602d409881428003027c0008047016a04a40a1868a808f1a2c04f80b5028206cc0fc855f0396058405985b90e6e24a40a28047048216920a2c68b0366157c0e582b1149616920a1c04d109104c604f800081f3144c3fb40b58366050c0988223016a051404f81bf0382074c00e801300360c4400082f701de03e416c41458366005a098c1430622010409841438b0e029a0a0c009109d03d607a805680bb0504188805d0fc905062d980010fed04fe18d80568233033452140b183a6028c214860f077a02c205ec0cd0081022e06b80f5140e067402b404f848602f200bc003027e22b400b8849009e0bdc03e404f800604fc456804f0116290a027c119009d04fe0018027027b1264521413185ea1bd2079c0d90245027e2d9858705f2027c00485e305ad02c609881da80e30074038406f80de02c43fb40718036004c079872a809f013c424403b807601c2045c08b00e100e61298038825b0c74038412584a628ca08fc99900e103de132807081df094c102408184a60202070c253057d03362b38070817709a403840ab8ac201c2054c1f300e102960ff807081430ad4038406580b20492031c0ef025e019407b80ab00c6065204dc4a508ee16d201dc0f10632266401d82d880530284014408f800622e2045c567062617ac15b81450d71021e18c807080df0804038402b91f616e40044027932a01c200ac55f03f100161088509000a009c01586c7112e234c56981cd00de212400a80870382290a043cad3037a0734096809b000e1ed445684a1020a02ec532406f800a009c01588d315a6225c02dc129009b016c456402b81c20012013c0050422081c0018509112e044445c400580de0be40138119042201bc28482070056027c0528009011e022c026804b010e1664002402b804e0464108806f040e161c28d808b02c60da40548009107a052c42281050056210c20480bb087102a64288889014a00ae230802a804f0334013808a811f2374004809e8117234c0048848804f03340378027011608442848163010e17040548009011e1ef2066c06f004e022c10883010f72146c3d485e702b5009e045806f019a002401387b90602027a013c0cd01160844037820705b6146c08f8027027a0c043da413d809a15ac180816306d21ebc3d4814d02661ec2013c1ad06021ed4013813e823f0334004811f00dd033603782ff0f79022e108806f0b0e033404f80090f7a022c0a740cd80de0c0403ec0030f69009e1118027019a069403e87b4826712a42048772825b07340dd4097803a004c00d8344809f013c3da400591be234c04b83610009047e17f87a2820707040df89c4817b0b1c18240a383f20b5a01bc307014600da01cc0bd0072000c4404039807a04a401c803d093603d4001897d0f82234a076c2e9105d00e6037803d017a126c001888108c200e2063cad3115102f601e80c7062a02f2063c37b017a031c08f800306f603b424d813d0205031e2f380c6823f02f40388003023e0bd407a88d10f6a0b643fb81e703c5047e1bd88cf0bd6031e07a849b0006031a085c06905c1041e0cf873a82030764214405b809e016a074c129000604f2072c197094d038e21683c907b60b62070c5b30001032622580c8815703dc05540c9825e052421e818703bd025e08584e280e3000c409406d80e201b4163809681130764221406f8006234201dc1b500de00ec04440bd8006212204bc0a3012d02e600188ce8143070c0db80a0802f013c2078017039d02de0af81c8815704d4088409b828e07340ed40858396) (ReplayFast.packedGroup 5 0xba417a87b5105e1fdc0cf81070d8e0a7406e81e9003603f4079401b833e131c250888109120e1443287890c0217ec359801b01ca128c01988b906da030c065401b894221943c480910aa600fc068856d0956006a011c7430cf2185c467800910920c4400588d108fa121c45682f705d20bd43da882f0fee0a7400f88ed033e281c0918855110203ec45c88ef0361007e004884905ea1fdc17b87b5001623440f382d5012a06bc440401d8362220200dc0cb1171004e02c807b0215004602a82a9041207ba007c6c70fed003603f8024801726d4004c68b001a003c02682f30012002c00885b90e6e1d0c49488f31352241c43e807300f9002e07a813f05e6038c17985d7085203a40eb800a8023013407a813f05e6004c483807d085210b409b80108027002435086a5124a16f44dd850900ea1fdc1758023105d003e006804d0012004c44b85bd0e8623cc30b801b001e24c40e98429036a286403e401b926200041d9888480270024009801b0d4a24940578001114616f2009c087003a000405587f700de0bac0508931105e02ec00986a0803b00244518acd0012228c026803b00fa02342de401b92620ca400082a10171003e078808b00f90036006805b05f601f40158906801b006c03e80090b721d0c479804d064a003c0068499085a286407a401b809a006c0e9800d0061006e026800915a6023c03980c905e603e456640138d0e013a008c0350015003e038839a800f1a2c017800707f6000c5214007800e173c2f5802f0132007c003c02f013217ac0088013001e007400d83fb0abe209c00385d7007a04ac1e1839100ce0bc4110804a803b0044009802f013217ac00d83fb0abe009c2cf4011802200bc2f58099003a0fec2af8007008200f42cf8027071a0e4409c8066804f15ac013802f0bd602fc000809f06d204bc0244013804e00bc2f580bf0132000404f80370072011c00983fb0abe167c2b5804b06d2012602480c7026622e2024c8b3026622fa023c04707f6004a023c099000217ac04f80130abe0d5401e85a90b3e062409d82f103c20e3201cc02f0bd6026400983fb0abe167c01e812b02220ba41104037805e17ac05f86fa804f17ac0178039093200dc04c8001012e006c009801d0096012414482e904422b4c15c87130362009c08a40398b0e03fa017c587014e17ac0178311000604f42eb402f8006290c04f8003005e00e4468403d821227d201cc03d000217ac2af804700be161c2dc87430e721d0430b86d90e0e0bdc03e803901be067c069861e805f17ac2af8047000200f402f809f0b0e00bc2dc87390e821b6417b807d03da037c0cf8a4d0d96))) (q (q (ReplayFast.packedGroup 4 0x23fc00588d10d8e233c0048849062221943c48011023e0b6414e82f703ce08f43da80530026003c4564013801a004a008c007001a006c3fb80250e8619e439b89290d0e23fc00588d10d8e233c0048849062221943c482f70f6a005c37d80c505b2079c07782c706de004434586090029004602c80510021005e004884906220b64010800b11a2002442482f70f6a001c006801b0fee009439c86d90e8619e439b88ff0d8e233c432878903ce029414e800f115a004e179801e801f0a7411b81e908160dbc032867500d2036c02140078012001c424400d80122124007800d0bd6005a006c00910920ba4417878910ca002c46888cf001e006c03080270f6a003445687f7004a1d0c30b819f01ba1d0432e86790e6e23fc477836f081600a406c8013024e004407d8105008a22e453b801c8027047400940298f12219400688ad033e281c4f18855110203ec014400f8016234400786d9130d009600588d10d8e16ea007c0091092003c003c0070016234400d87f7004623bc417402380120ba4424401b80120bd4424400f8036002c468800910920bd400785bc8037002c4688009109221943c48023003622b401387b501be293401280ec804f002417b88488037008c39f86370e821c1c3a186790c2e1cdc38788cf00162344004884905ee) (ReplayFast.packedGroup 2 0x1ce411786170cf21b64086819b022607a4009400780122124076800b11a2001c006801b0fee1b1c4678789004a1d0c39c86170cf21b6400780d700ba03d454587b5115a02b411880110031004e021802d0e6100460e881e701520a7411b82c30cea0834021400f800e006c3fb80250e721b643a186790e6e)) (q (ReplayFast.packedGroup 1 0x1c18880bd14850006011882f000e002c4688005001623440038001119e1a2c14e80270f6a008c41786c710ca1e240e98103115a037c2dc87370e86) (ReplayFast.packedGroup 0 0xc002800100361fda002c0091092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h29 h30 h31 h44 h50 h58 h59 h64 h90 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 Z908 90),Z2056,Z3322⟩,⟨⟨(R Z294 u69 69),(R Z4108 u50 50),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1165 71),Z2333,Z3528⟩,⟨Z499,(R u92 Z1439 92),(R (R Z2642 u113 113) u123 123),Z3759⟩,⟨(R u71 Z745 71),Z1831,Z2839,Z3922⟩⟩,⟨⟨⟨Z35,Z4037,Z35,Z35⟩,Z964,Z2158,Z3372⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4126,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1197,Z2382,Z3614⟩,⟨Z557,(R (R Z1602 u93 93) u127 127),Z2674,Z3823⟩,⟨Z772,(R u37 Z1883 37),Z2907,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4069,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1014 92),(R (R Z2219 u105 105) u123 123),Z3432⟩,⟨⟨(R u71 Z368 71),(R Z4146 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1230,Z2444,Z3658⟩,⟨(R u29 Z605 29),(R u37 (R u1 Z1678 1) 37),Z2697,Z3863⟩,⟨Z800,(R u101 Z1934 101),(R u92 Z3097 92),Z3961⟩⟩,⟨⟨⟨Z164,Z4089,Z164,Z164⟩,(R Z1102 u30 30),Z2263,Z3488⟩,⟨Z455,(R (R Z1365 u28 28) u59 59),Z2580,Z3719⟩,⟨Z701,Z1758,(R u126 Z2794 126),Z3899⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3237 u31 31) u59 59) u61 61),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4005,(R u1 Z17 1),(R u1 Z17 1)⟩,Z919,(R u57 Z2067 57),Z3328⟩,⟨⟨(R u7 Z304 7),(R Z4113 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1174 71),Z2344,Z3550⟩,⟨Z515,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z2647,Z3763⟩,⟨(R u71 Z751 71),(R Z1843 u44 44),Z2862,(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,Z976,(R (R Z2166 u105 105) u122 122),Z3386⟩,⟨⟨(R u7 Z339 7),Z4132,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1201,Z2388,Z3618⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2678,Z3828⟩,⟨Z776,(R u101 Z1890 101),Z2911,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4073 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u29 Z1032 29),Z2250,Z3437⟩,⟨⟨(R u1 Z392 1),Z4150,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1250 57),(R (R Z2460 u44 44) u64 64),Z3665⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1723,(R u37 Z2712 37),Z3875⟩,⟨Z805,(R u101 Z1939 101),(R u126 (R u125 Z3187 125) 126),Z3967⟩⟩,⟨⟨⟨Z247,Z4093,Z247,Z247⟩,Z1124,Z2267,Z3503⟩,⟨(R u90 Z476 90),(R u92 (R u90 Z1421 90) 92),(R (R Z2592 u113 113) u122 122),Z3733⟩,⟨Z705,Z1765,(R Z2802 u117 117),Z3905⟩,⟨Z865,Z2025,(R u126 Z3304 126),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,Z2124,Z3335⟩,⟨⟨(R u71 Z319 71),Z4117,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1183,(R u126 Z2367 126),Z3577⟩,⟨Z535,(R u126 (R u90 Z1539 90) 126),Z2655,Z3787⟩,⟨Z761,Z1867,(R Z2880 u64 64),Z3931⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4045,(R u65 Z66 65),(R u65 Z66 65)⟩,Z986,Z2170,Z3393⟩,⟨⟨(R u7 Z343 7),Z4136,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1215,Z2401,Z3633⟩,⟨(R u92 Z584 92),(R u92 Z1643 92),Z2683,Z3835⟩,⟨Z780,(R u37 Z1907 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3952⟩⟩,⟨⟨⟨Z153,(R Z4078 u127 127),Z153,Z153⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2254,Z3446⟩,⟨⟨(R u65 Z418 65),(R Z4155 u50 50),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 (R u90 Z1325 90) 92),Z2484,Z3689⟩,⟨Z657,Z1749,Z2753,Z3883⟩,⟨Z811,Z1958,(R u126 (R u125 Z3194 125) 126),Z3971⟩⟩,⟨⟨⟨Z264,Z4097,Z264,Z264⟩,Z1129,Z2272,Z3509⟩,⟨(R u90 Z482 90),(R u92 Z1426 92),(R Z2615 u59 59),Z3750⟩,⟨(R u7 Z716 7),Z1791,Z2810,Z3912⟩,⟨(R u90 Z892 90),Z2029,Z3309,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,(R (R Z2141 u44 44) u58 58),Z3341⟩,⟨⟨(R u71 Z327 71),Z4122,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,(R u126 Z2372 126),Z3591⟩,⟨Z546,(R u126 (R u90 Z1544 90) 126),Z2665,Z3811⟩,⟨Z768,(R u37 Z1874 37),Z2887,(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z994 u28 28),(R (R Z2194 u44 44) u59 59),Z3424⟩,⟨⟨(R u71 Z363 71),(R Z4141 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1226,(R (R Z2434 u109 109) u127 127),Z3652⟩,⟨(R u92 Z592 92),Z1659,Z2687,Z3859⟩,⟨Z794,(R u37 Z1913 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3956⟩⟩,⟨⟨⟨Z158,Z4085,Z158,Z158⟩,(R Z1097 u30 30),Z2259,Z3469⟩,⟨⟨Z441,(R Z4161 u127 127),Z441,Z441⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u57 Z2499 57),Z3708⟩,⟨(R Z675 u30 30),Z1753,(R u126 Z2790 126),Z3895⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3975⟩⟩,⟨⟨⟨Z287,Z4104,Z287,Z287⟩,(R u7 Z1148 7),(R u37 Z2291 37),Z3515⟩,⟨Z488,(R u92 (R u90 Z1433 90) 92),Z2626,Z3755⟩,⟨(R u71 Z736 71),Z1817,Z2817,Z3916⟩,⟨(R u90 Z901 90),Z2048,Z3318,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z910 90),Z2059,Z3324⟩,⟨⟨(R Z295 u69 69),Z4109,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1167 71),Z2336,Z3534⟩,⟨Z500,(R u92 Z1445 92),(R Z2643 u113 113),Z3760⟩,⟨(R u71 Z746 71),Z1837,(R (R Z2856 u117 117) u127 127),Z3924⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4038,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,Z2161,Z3382⟩,⟨⟨Z334,Z4127,Z334,Z334⟩,Z1198,Z2383,Z3615⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1603 u93 93) u127 127),Z2675,Z3824⟩,⟨Z773,(R u37 Z1885 37),Z2908,Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4070,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1023,(R (R Z2220 u105 105) u123 123),Z3433⟩,⟨⟨(R u71 Z369 71),(R Z4147 u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1233,Z2450,Z3660⟩,⟨(R u29 Z609 29),(R u101 (R u65 Z1692 65) 101),Z2699,Z3864⟩,⟨Z802,(R u101 Z1936 101),(R u92 Z3098 92),Z3963⟩⟩,⟨⟨⟨Z182,Z4090,Z182,Z182⟩,Z1113,Z2264,Z3495⟩,⟨Z458,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2588 u113 113) u122 122),Z3721⟩,⟨Z702,Z1760,(R u126 Z2796 126),Z3900⟩,⟨(R u65 Z849 65),Z2011,(R u126 Z3301 126),Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u57 Z2070 57),Z3330⟩,⟨⟨(R u7 Z305 7),Z4114,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1175 71),Z2347,Z3572⟩,⟨Z519,(R (R (R u29 Z1472 29) u30 30) u61 61),Z2652,Z3764⟩,⟨Z754,(R Z1844 u44 44),Z2866,(R Z3928 u50 50)⟩⟩,⟨⟨⟨Z61,Z4042,Z61,Z61⟩,Z977,(R (R Z2167 u105 105) u122 122),Z3388⟩,⟨⟨(R u7 Z340 7),Z4133,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1202,Z2389,Z3619⟩,⟨Z573,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2679,Z3829⟩,⟨Z777,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u57 Z2926 57),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u29 Z1041 29),Z2251,Z3439⟩,⟨⟨(R u1 Z398 1),(R Z4152 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1251 57),(R (R Z2461 u44 44) u64 64),Z3666⟩,⟨Z652,Z1727,(R u37 Z2716 37),Z3880⟩,⟨Z807,(R u101 Z1940 101),(R u126 (R u125 Z3188 125) 126),Z3968⟩⟩,⟨⟨⟨Z259,Z4094,Z259,Z259⟩,Z1126,Z2268,Z3505⟩,⟨(R u90 Z478 90),(R u92 (R u90 Z1422 90) 92),(R Z2593 u122 122),Z3742⟩,⟨(R u7 Z707 7),Z1773,Z2806,Z3906⟩,⟨Z876,Z2026,(R u126 Z3305 126),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4011 u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,Z2135,Z3337⟩,⟨⟨(R u71 Z320 71),Z4118,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1184,Z2368,Z3578⟩,⟨Z538,(R u126 Z1541 126),Z2656,Z3789⟩,⟨Z762,Z1868,(R Z2881 u64 64),Z3932⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,Z2188,Z3395⟩,⟨⟨(R u7 Z344 7),Z4137,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1217,Z2404,Z3644⟩,⟨(R u92 Z588 92),(R u92 Z1650 92),Z2684,Z3837⟩,⟨Z782,(R u37 Z1910 37),Z3052,Z3953⟩⟩,⟨⟨⟨Z155,Z4079,Z155,Z155⟩,Z1076,Z2255,Z3449⟩,⟨⟨(R u65 Z424 65),(R (R Z4157 u50 50) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 (R u90 Z1326 90) 92),Z2485,Z3690⟩,⟨Z659,Z1750,Z2757,Z3884⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1962 7) 37),(R u126 Z3198 126),Z3972⟩⟩,⟨⟨⟨Z266,Z4098,Z266,Z266⟩,(R u7 Z1135 7),Z2274,Z3510⟩,⟨(R u90 Z483 90),(R u92 Z1427 92),(R Z2616 u59 59),Z3752⟩,⟨(R u7 Z720 7),Z1799,Z2811,Z3913⟩,⟨(R u90 Z895 90),Z2030,Z3310,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4016 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,(R (R Z2143 u44 44) u58 58),Z3351⟩,⟨⟨(R u71 Z328 71),Z4123,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1194,(R u126 Z2374 126),Z3593⟩,⟨Z547,(R u126 (R u90 Z1545 90) 126),Z2666,Z3820⟩,⟨Z769,(R u37 Z1875 37),Z2902,Z3939⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z995 u28 28),Z2201,Z3425⟩,⟨⟨(R u71 Z365 71),Z4142,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1227,Z2435,Z3653⟩,⟨Z594,(R u37 (R u1 Z1666 1) 37),Z2688,Z3860⟩,⟨Z796,Z1931,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3957⟩⟩,⟨⟨⟨Z159,Z4086,Z159,Z159⟩,(R Z1098 u30 30),Z2260,Z3472⟩,⟨⟨Z444,Z4162,Z444,Z444⟩,Z1341,(R u57 Z2503 57),Z3715⟩,⟨(R Z678 u30 30),Z1755,Z2791,Z3896⟩,⟨(R u1 Z830 1),(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64),Z3976⟩⟩,⟨⟨⟨Z290,Z4105,Z290,Z290⟩,(R u71 Z1158 71),(R Z2299 u61 61),Z3519⟩,⟨Z493,(R u92 (R u90 Z1434 90) 92),Z2627,Z3756⟩,⟨(R u71 Z739 71),Z1818,Z2821,Z3918⟩,⟨Z903,Z2049,Z3319,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,Z913,Z2060,Z3325⟩,⟨⟨(R Z296 u69 69),Z4110,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1169 71),Z2340,Z3545⟩,⟨Z503,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R (R Z2644 u113 113) u123 123),Z3761⟩,⟨(R u71 Z748 71),(R Z1839 u44 44),(R (R Z2858 u117 117) u127 127),Z3925⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4039,(R u1 Z39 1),(R u1 Z39 1)⟩,Z973,(R (R Z2164 u105 105) u122 122),Z3384⟩,⟨⟨(R u7 Z335 7),(R Z4130 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1199,Z2385,Z3616⟩,⟨(R (R Z570 u28 28) u44 44),Z1606,Z2676,Z3825⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),Z2909,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u29 Z1025 29),(R Z2221 u123 123),Z3434⟩,⟨⟨Z387,Z4148,Z387,Z387⟩,Z1234,(R (R Z2456 u44 44) u64 64),Z3661⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3866⟩,⟨Z803,(R u101 Z1937 101),(R (R Z3099 u122 122) u123 123),Z3965⟩⟩,⟨⟨⟨Z187,(R Z4091 u50 50),Z187,Z187⟩,Z1116,Z2265,Z3500⟩,⟨Z470,(R u92 Z1375 92),(R (R Z2589 u113 113) u122 122),Z3722⟩,⟨Z703,Z1761,(R u126 Z2797 126),Z3901⟩,⟨(R (R Z859 u89 89) u113 113),Z2022,(R u126 Z3302 126),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,(R u57 Z2074 57),Z3332⟩,⟨⟨(R u7 Z306 7),Z4115,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1177,(R Z2353 u62 62),Z3574⟩,⟨Z523,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2653,Z3767⟩,⟨Z758,Z1865,Z2869,Z3929⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R (R Z2168 u105 105) u122 122),Z3390⟩,⟨⟨(R u7 Z341 7),(R Z4134 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1205,Z2392,Z3620⟩,⟨(R u92 Z578 92),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2680,Z3830⟩,⟨Z778,Z1905,(R u57 Z2927 57),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1046 u5 5),Z2252,Z3443⟩,⟨⟨Z410,(R Z4153 u50 50),Z410,Z410⟩,(R u57 (R u29 Z1253 29) 57),Z2480,Z3670⟩,⟨Z653,Z1730,(R u37 Z2719 37),Z3881⟩,⟨Z809,(R u101 Z1941 101),(R u126 (R u125 Z3192 125) 126),Z3969⟩⟩,⟨⟨⟨Z261,Z4095,Z261,Z261⟩,Z1127,Z2269,Z3506⟩,⟨Z479,(R u92 (R u90 Z1423 90) 92),Z2594,Z3743⟩,⟨(R u7 Z710 7),Z1787,Z2807,Z3909⟩,⟨(R Z885 u26 26),Z2027,(R u126 Z3306 126),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R (R Z2138 u44 44) u58 58),Z3338⟩,⟨⟨(R u71 Z321 71),Z4119,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1187,(R u126 Z2369 126),Z3579⟩,⟨Z540,(R u126 Z1542 126),Z2657,Z3794⟩,⟨Z764,Z1869,(R Z2884 u64 64),Z3933⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4047,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z991 u28 28),(R (R Z2191 u44 44) u59 59),Z3397⟩,⟨⟨Z360,(R Z4139 u127 127),Z360,Z360⟩,Z1221,Z2408,Z3645⟩,⟨(R u92 Z589 92),(R u92 Z1651 92),Z2685,Z3854⟩,⟨Z788,(R u37 Z1911 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z156,Z4080,Z156,Z156⟩,Z1077,Z2257,Z3451⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4158,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u92 (R u90 Z1328 90) 92),Z2486,Z3696⟩,⟨Z661,Z1751,Z2769,Z3885⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1971 7) 37),(R u126 Z3204 126),Z3973⟩⟩,⟨⟨⟨Z267,(R Z4102 u127 127),Z267,Z267⟩,(R u7 Z1139 7),Z2275,Z3512⟩,⟨(R u90 Z485 90),(R u92 (R u90 Z1431 90) 92),(R Z2618 u59 59),Z3753⟩,⟨(R u7 Z723 7),Z1813,Z2813,Z3914⟩,⟨Z897,Z2031,(R Z3315 u127 127),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4035,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,Z2154,Z3353⟩,⟨⟨(R u71 Z330 71),Z4124,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1195,(R u126 Z2375 126),Z3596⟩,⟨Z548,(R u126 Z1546 126),Z2667,Z3821⟩,⟨Z770,(R u37 Z1876 37),Z2905,Z3940⟩⟩,⟨⟨⟨Z88,Z4067,Z88,Z88⟩,(R Z996 u28 28),(R (R Z2217 u105 105) u123 123),Z3427⟩,⟨⟨(R u71 Z366 71),Z4143,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1228,Z2437,Z3654⟩,⟨Z599,(R u37 (R u1 Z1672 1) 37),Z2689,Z3861⟩,⟨Z797,(R u101 Z1932 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z3959 u127 127)⟩⟩,⟨⟨⟨Z160,Z4087,Z160,Z160⟩,Z1099,Z2261,Z3479⟩,⟨⟨Z451,(R Z4164 u127 127),Z451,Z451⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u57 Z2506 57),Z3716⟩,⟨Z689,Z1756,Z2792,Z3897⟩,⟨Z833,(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64),Z3977⟩⟩,⟨⟨⟨Z291,Z4106,Z291,Z291⟩,(R u71 Z1161 71),Z2329,Z3524⟩,⟨Z496,(R u92 (R u90 Z1435 90) 92),Z2639,Z3757⟩,⟨(R u71 Z740 71),Z1819,Z2824,Z3920⟩,⟨(R u90 Z905 90),Z2051,Z3320,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4004,(R u1 Z16 1),(R u1 Z16 1)⟩,Z917,Z2061,Z3327⟩,⟨⟨(R u7 Z303 7),Z4111,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1171 71),Z2342,Z3548⟩,⟨Z509,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R Z2646 u113 113) u123 123),Z3762⟩,⟨(R u71 Z749 71),(R Z1842 u44 44),Z2859,Z3926⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,(R u1 Z43 1),(R u1 Z43 1)⟩,Z974,(R Z2165 u105 105),Z3385⟩,⟨⟨(R u7 Z338 7),(R Z4131 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1200,Z2386,Z3617⟩,⟨(R (R Z571 u28 28) u44 44),(R (R (R Z1627 u28 28) u30 30) u31 31),Z2677,Z3826⟩,⟨Z775,(R u101 Z1889 101),Z2910,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u29 Z1028 29),(R (R Z2222 u105 105) u123 123),Z3436⟩,⟨⟨(R u1 Z389 1),Z4149,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 (R u29 Z1248 29) 57),(R (R Z2458 u44 44) u64 64),Z3663⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z1712,(R u37 Z2710 37),Z3868⟩,⟨Z804,(R u101 Z1938 101),(R u126 (R u125 Z3186 125) 126),Z3966⟩⟩,⟨⟨⟨Z188,(R Z4092 u50 50),Z188,Z188⟩,Z1123,Z2266,Z3501⟩,⟨(R u90 Z472 90),(R (R Z1393 u89 89) u123 123),(R (R Z2591 u113 113) u122 122),Z3724⟩,⟨Z704,Z1763,(R u126 Z2799 126),Z3902⟩,⟨Z864,Z2023,(R u126 Z3303 126),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4009,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z2117,Z3333⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4116,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R Z2354 u62 62),Z3575⟩,⟨Z526,(R u90 Z1538 90),Z2654,Z3784⟩,⟨Z759,Z1866,Z2875,Z3930⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4044 u50 50),(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R Z2169 u122 122),Z3392⟩,⟨⟨(R u7 Z342 7),Z4135,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1206,Z2394,Z3632⟩,⟨(R u92 Z582 92),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2681,Z3833⟩,⟨Z779,(R u37 Z1906 37),(R u57 Z2928 57),Z3951⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2253,Z3445⟩,⟨⟨(R u65 Z415 65),(R Z4154 u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 (R u29 Z1254 29) 57),Z2482,Z3674⟩,⟨Z656,(R Z1735 u50 50),(R Z2722 u61 61),Z3882⟩,⟨Z810,Z1957,(R u126 (R u125 Z3193 125) 126),Z3970⟩⟩,⟨⟨⟨Z263,Z4096,Z263,Z263⟩,Z1128,Z2270,Z3508⟩,⟨(R u90 Z480 90),(R u92 (R u90 Z1424 90) 92),Z2606,Z3746⟩,⟨(R u7 Z714 7),Z1788,Z2808,Z3910⟩,⟨(R (R Z889 u26 26) u50 50),Z2028,Z3307,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R (R Z2140 u44 44) u58 58),Z3339⟩,⟨⟨(R u71 Z322 71),(R Z4121 u50 50),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1191,(R u126 Z2371 126),Z3589⟩,⟨Z544,(R u90 Z1543 90),Z2664,Z3803⟩,⟨Z765,Z1870,(R Z2885 u64 64),Z3934⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4049 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z992 u28 28),(R (R Z2193 u44 44) u59 59),Z3401⟩,⟨⟨(R u71 Z362 71),Z4140,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1223,(R (R Z2432 u109 109) u127 127),Z3651⟩,⟨(R u92 Z591 92),Z1656,Z2686,Z3858⟩,⟨Z791,(R u37 Z1912 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3955⟩⟩,⟨⟨⟨Z157,Z4082,Z157,Z157⟩,Z1095,Z2258,Z3452⟩,⟨⟨Z440,Z4159,Z440,Z440⟩,(R u90 Z1331 90),Z2487,Z3707⟩,⟨Z670,Z1752,(R (R Z2778 u50 50) u62 62),Z3886⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1973 7) 37),(R u126 (R Z3210 u122 122) 126),(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4103,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1145 7),(R u37 Z2278 37),Z3514⟩,⟨(R u90 Z486 90),(R u92 (R u90 Z1432 90) 92),(R Z2619 u59 59),Z3754⟩,⟨(R u71 Z733 71),Z1814,Z2815,Z3915⟩,⟨(R u90 Z899 90),Z2034,Z3317,(R Z3993 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4036,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,Z2156,Z3359⟩,⟨⟨(R u71 Z331 71),Z4125,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1196,(R Z2377 u109 109),Z3613⟩,⟨Z551,(R (R Z1601 u93 93) u127 127),(R Z2668 u50 50),Z3822⟩,⟨Z771,(R u37 Z1882 37),Z2906,Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4068,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1011 92),(R Z2218 u105 105),Z3430⟩,⟨⟨(R u71 Z367 71),Z4144,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1229,Z2439,Z3656⟩,⟨(R u29 Z602 29),(R u37 (R u1 Z1677 1) 37),Z2690,Z3862⟩,⟨Z799,(R u101 Z1933 101),(R u92 Z3096 92),Z3960⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,(R Z1101 u30 30),Z2262,Z3486⟩,⟨⟨Z453,(R Z4166 u127 127),Z453,Z453⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2511 u50 50),Z3718⟩,⟨Z690,Z1757,(R u126 Z2793 126),Z3898⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z3979 u127 127)⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,(R u71 Z1163 71),Z2330,Z3525⟩,⟨Z497,(R u92 (R u90 Z1436 90) 92),(R (R Z2641 u113 113) u123 123),Z3758⟩,⟨(R u71 Z742 71),Z1830,Z2829,Z3921⟩,⟨(R u90 Z907 90),Z2054,Z3321,(R Z3998 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
