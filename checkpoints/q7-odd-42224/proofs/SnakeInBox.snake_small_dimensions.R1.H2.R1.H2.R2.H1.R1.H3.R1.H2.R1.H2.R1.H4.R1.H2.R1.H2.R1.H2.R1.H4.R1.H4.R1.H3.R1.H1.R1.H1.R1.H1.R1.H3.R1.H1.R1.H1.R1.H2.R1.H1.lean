import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s820101 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12544200349672429731860) (lf 3424597) (lf 141839281831940)) (node (lf 102815008792731) (lf 12986944728738600517712) (lf 125355869110316) (lf 102815008792731)) (node (lf 4228259887) (lf 68726792429645) (lf 4228259887) (lf 4228259887)) (node (lf 55531042054213) (lf 1720442135784439870) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 95118293082253) (lf 5973401685) (lf 3391845) (lf 95118293082253)) (node (lf 14966579355) (lf 15504007331) (lf 1736788) (lf 14966579355)) (node (lf 483379) (lf 1648378493627318318) (lf 483379) (lf 483379)) (node (lf 56630687899719) (lf 3244303) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 10134659219) (lf 6376104027) (lf 3539315) (lf 10134659219)) (node (lf 11476983971) (lf 108203214755541699262988326) (lf 2064508) (lf 11476983971)) (node (lf 104465551376534) (lf 2056371) (lf 104465551376534) (lf 104465551376534)) (node (lf 1794253) (lf 3424553) (lf 1794253) (lf 1794253))) (node (node (lf 117108525670533) (lf 68725718556749) (lf 3506559) (lf 117108525670533)) (node (lf 162734700625928) (lf 15638241481) (lf 162734700625928) (lf 162734700625928)) (node (lf 1564735) (lf 16980599003) (lf 1564735) (lf 1564735)) (node (lf 1513262256791060496) (lf 3522881) (lf 1513262256791060496) (lf 1513262256791060496)))) (node (node (node (lf 10872832132) (lf 118761551708308) (lf 3408215) (lf 10872832132)) (node (lf 1286173) (lf 141302345490641) (lf 1523770) (lf 1286173)) (node (lf 11745452199) (lf 13429788191944845393964) (lf 11745452199) (lf 11745452199)) (node (lf 11953940561512800755716) (lf 3252619) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 1302673) (lf 6510288981) (lf 3539301) (lf 1302673)) (node (lf 6509830175) (lf 59930162520133) (lf 126458199326806) (lf 6509830175)) (node (lf 1466531) (lf 1007735) (lf 1466531) (lf 1466531)) (node (lf 15436792007) (lf 3457297) (lf 15436792007) (lf 15436792007))) (node (node (lf 7748434236364146507923) (lf 104576584825608357357961242) (lf 3219847) (lf 7748434236364146507923)) (node (lf 125905692565637) (lf 1071984270166999238) (lf 125905692565637) (lf 125905692565637)) (node (lf 138001528610971) (lf 974951) (lf 138001528610971) (lf 138001528610971)) (node (lf 1679437) (lf 3375413) (lf 1679437) (lf 1679437))) (node (node (lf 1252047977422446610) (lf 53332690034775) (lf 116558702215196) (lf 1252047977422446610)) (node (lf 102815948431523) (lf 7315742763) (lf 102815948431523) (lf 102815948431523)) (node (lf 516143) (lf 2072701) (lf 516143) (lf 516143)) (node (lf 1728595) (lf 3408201) (lf 1728595) (lf 1728595)))) (node (node (node (lf 13221798021) (lf 103367511432038939215151174) (lf 3359067) (lf 13221798021)) (node (lf 846764701413228684) (lf 1153045214162190496) (lf 125357748158536) (lf 846764701413228684)) (node (lf 16040452263) (lf 139104127590605) (lf 16040452263) (lf 16040452263)) (node (lf 117111478853765) (lf 3350935) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 5436219409) (lf 119311441764553) (lf 3539303) (lf 5436219409)) (node (lf 270353) (lf 130307766132963) (lf 126458870415456) (lf 270353)) (node (lf 20669939732) (lf 1007715) (lf 20669939732) (lf 20669939732)) (node (lf 128107132035271) (lf 3424537) (lf 128107132035271) (lf 128107132035271))) (node (node (lf 237589) (lf 68725987057755) (lf 3441021) (lf 237589)) (node (lf 1324114368627269666) (lf 1071983720075411622) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 9224227824150619963546) (lf 17181769944) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14027432133) (lf 3506485) (lf 14027432133) (lf 14027432133))) (node (node (lf 2214780949) (lf 12913153249393756520478) (lf 126454307012636) (lf 2214780949)) (node (lf 1053944579064422562) (lf 16040943843) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 105015844126878) (lf 1153060609606910140) (lf 105015844126878) (lf 105015844126878)) (node (lf 6107619411) (lf 3195211) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 598025) (lf 972895731106496662) (lf 3408225) (lf 598025)) (node (lf 12819112095) (lf 7181492323) (lf 117661971955796) (lf 12819112095)) (node (lf 401455) (lf 1067481769849749676) (lf 401455) (lf 401455)) (node (lf 954875284611965060) (lf 3547567) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 11879587985) (lf 15101272277) (lf 3285391) (lf 11879587985)) (node (lf 123705863938193) (lf 1062977070778040484) (lf 1867876) (lf 123705863938193)) (node (lf 2523156) (lf 811059) (lf 2523156) (lf 2523156)) (node (lf 8560262138234951729288) (lf 3326235) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 1946329093) (lf 68725987057749) (lf 3359103) (lf 1946329093)) (node (lf 3288653833) (lf 7047258185) (lf 3288653833) (lf 3288653833)) (node (lf 139100906021037) (lf 8389615707) (lf 139100906021037) (lf 139100906021037)) (node (lf 1712209) (lf 3375425) (lf 1712209) (lf 1712209))) (node (node (lf 1261056276323024904) (lf 123160269340830) (lf 109962706092076) (lf 1261056276323024904)) (node (lf 8707709976289488486564) (lf 9224444023324234498218) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 21475344416) (lf 7986733119) (lf 21475344416) (lf 21475344416)) (node (lf 14698602707) (lf 3342667) (lf 14698602707) (lf 14698602707))))) (node (node (node (node (lf 1204357) (lf 12544182333624451366932) (lf 3490133) (lf 1204357)) (node (lf 102814874558611) (lf 12986944728738600517664) (lf 126455380754476) (lf 102814874558611)) (node (lf 7449600047) (lf 68726792429613) (lf 7449600047) (lf 7449600047)) (node (lf 55530236715013) (lf 17249050849) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 95118293049477) (lf 53332287348809) (lf 3424613) (lf 95118293049477)) (node (lf 1318945) (lf 15772442787) (lf 138552693194836) (lf 1318945)) (node (lf 417827) (lf 16040935654) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 3260687) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 10403094675) (lf 6241869907) (lf 3252619) (lf 10403094675)) (node (lf 15235113123) (lf 108203214782563847118569510) (lf 15235113123) (lf 15235113123)) (node (lf 11585104751532957909034) (lf 1859795) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925325) (lf 3457321) (lf 1925325) (lf 1925325))) (node (node (lf 85771907383428) (lf 68725718556701) (lf 3539327) (lf 85771907383428)) (node (lf 32438613270563) (lf 128108541542600) (lf 32438613270563) (lf 32438613270563)) (node (lf 4228341807) (lf 16980598971) (lf 4228341807) (lf 4228341807)) (node (lf 123709085556937) (lf 3547567) (lf 123709085556937) (lf 123709085556937)))) (node (node (node (lf 10000343173) (lf 972894631594852500) (lf 3424599) (lf 10000343173)) (node (lf 88521223397525) (lf 1153045214564909264) (lf 116561655005256) (lf 88521223397525)) (node (lf 12819226795) (lf 139104127639781) (lf 12819226795) (lf 12819226795)) (node (lf 117111747322053) (lf 3285391) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 1433745) (lf 5973385289) (lf 3359079) (lf 1433745)) (node (lf 270365) (lf 1603340847951945826) (lf 1753174) (lf 270365)) (node (lf 1466515) (lf 974947) (lf 1466515) (lf 1466515)) (node (lf 1646665) (lf 3227927) (lf 1646665) (lf 1646665))) (node (node (lf 1220629) (lf 16846151899) (lf 3375485) (lf 1220629)) (node (lf 125355399856260) (lf 1071984270166999206) (lf 125355399856260) (lf 125355399856260)) (node (lf 7010609527555859234970) (lf 974935) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241787981) (lf 3391797) (lf 6241787981) (lf 6241787981))) (node (node (lf 14429642899) (lf 6510338135) (lf 117658213859356) (lf 14429642899)) (node (lf 129204227498147) (lf 16040960235) (lf 129204227498147) (lf 129204227498147)) (node (lf 516127) (lf 208915598884972) (lf 516127) (lf 516127)) (node (lf 5839167571) (lf 3424585) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 73733) (lf 103367511432038939215052822) (lf 3277149) (lf 73733)) (node (lf 846764701413179532) (lf 6913040483) (lf 126457259802696) (lf 846764701413179532)) (node (lf 16040583343) (lf 139104127590573) (lf 16040583343) (lf 16040583343)) (node (lf 125908377247941) (lf 3449251) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 82209907429036952849055752) (lf 14564384981) (lf 3309933) (lf 82209907429036952849055752)) (node (lf 794657) (lf 130307766132933) (lf 1835104) (lf 794657)) (node (lf 2523186) (lf 1007699) (lf 2523186) (lf 2523186)) (node (lf 128107132035269) (lf 3490073) (lf 128107132035269) (lf 128107132035269))) (node (node (lf 172037) (lf 53332555816989) (lf 3473789) (lf 172037)) (node (lf 15503515811) (lf 1908841) (lf 15503515811) (lf 15503515811)) (node (lf 9224218816401005428890) (lf 2056315) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15906513101) (lf 3522869) (lf 15906513101) (lf 15906513101))) (node (node (lf 1261025489326342152) (lf 123710025195735) (lf 1277980) (lf 1261025489326342152)) (node (lf 1417261) (lf 16846282987) (lf 1417261) (lf 1417261)) (node (lf 4228259873) (lf 140754468946108) (lf 4228259873) (lf 4228259873)) (node (lf 14430150867) (lf 3244363) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 110510650499205) (lf 999917878962077846) (lf 3490145) (lf 110510650499205)) (node (lf 14966595743) (lf 15504023779) (lf 123159530176596) (lf 14966595743)) (node (lf 401453) (lf 1957999) (lf 401453) (lf 401453)) (node (lf 1026932878649892996) (lf 3244301) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 14027202705) (lf 14564368585) (lf 3309935) (lf 14027202705)) (node (lf 88521290514576) (lf 1892455) (lf 138553766936676) (lf 88521290514576)) (node (lf 1564839) (lf 679987) (lf 1564839) (lf 1564839)) (node (lf 8560262142083443769480) (lf 3309863) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 5704491029) (lf 53332555767837) (lf 3383707) (lf 5704491029)) (node (lf 162730942447624) (lf 15638257893) (lf 162730942447624) (lf 162730942447624)) (node (lf 139100906021021) (lf 8389615675) (lf 139100906021021) (lf 139100906021021)) (node (lf 53331750395977) (lf 3408193) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 1261056276323008520) (lf 122610177982622) (lf 116559775957036) (lf 1261056276323008520)) (node (lf 8707655931444491223180) (lf 1941613) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 21475229728) (lf 7449862207) (lf 21475229728) (lf 21475229728)) (node (lf 14430134419) (lf 3178833) (lf 14430134419) (lf 14430134419))))) (node (node (node (node (lf 1335429) (lf 117112149942421) (lf 3539285) (lf 1335429)) (node (lf 120409073885339) (lf 12986944728738332016672) (lf 1409068) (lf 120409073885339)) (node (lf 12819243183) (lf 68726792233005) (lf 12819243183) (lf 12819243183)) (node (lf 55531042086981) (lf 17249042656) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 112711552966797) (lf 6510288983) (lf 3457381) (lf 112711552966797)) (node (lf 2214846493) (lf 1053968771944571042) (lf 123159664394326) (lf 2214846493)) (node (lf 417811) (lf 16040935598) (lf 417811) (lf 417811)) (node (lf 14362935495) (lf 3293455) (lf 14362935495) (lf 14362935495))) (node (node (lf 10403111059) (lf 6241869851) (lf 3449251) (lf 10403111059)) (node (lf 8338730055520019054755) (lf 128108608643271) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11585104751532957909018) (lf 1728691) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925339) (lf 3522857) (lf 1925339) (lf 1925339))) (node (node (lf 116558232961156) (lf 105180088500219139439820828) (lf 94568469331996) (lf 116558232961156)) (node (lf 10994736874783114616866) (lf 1925227) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 4228341791) (lf 16846250171) (lf 4228341791) (lf 4228341791)) (node (lf 123709085524113) (lf 3227973) (lf 123709085524113) (lf 123709085524113)))) (node (node (node (lf 13221601413) (lf 117112082825364) (lf 3490135) (lf 13221601413)) (node (lf 103914654638229) (lf 1013431976446263456) (lf 117661166649416) (lf 103914654638229)) (node (lf 16040452267) (lf 130307900350637) (lf 16040452267) (lf 16040452267)) (node (lf 112713432342661) (lf 3293443) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 11678236816) (lf 6510288969) (lf 3424615) (lf 11678236816)) (node (lf 2214830097) (lf 1603338648727339076) (lf 138552827412566) (lf 2214830097)) (node (lf 12550824099) (lf 974931) (lf 12550824099) (lf 12550824099)) (node (lf 99135754527523827993837576) (lf 3277079) (lf 99135754527523827993837576) (lf 99135754527523827993837576))) (node (node (lf 172051) (lf 14967070875) (lf 3391869) (lf 172051)) (node (lf 1368103) (lf 1044962122311188646) (lf 1368103) (lf 1368103)) (node (lf 9224227824150620029098) (lf 7986798679) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315497029) (lf 3424565) (lf 7315497029) (lf 7315497029))) (node (node (lf 14429708439) (lf 6376087639) (lf 123155772080156) (lf 14429708439)) (node (lf 129205167038635) (lf 15906726115) (lf 129205167038635) (lf 129205167038635)) (node (lf 12819325103) (lf 208915598884956) (lf 12819325103) (lf 12819325103)) (node (lf 6107603027) (lf 3490121) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 139273) (lf 999917878962176198) (lf 3318163) (lf 139273)) (node (lf 6375596059) (lf 7181475939) (lf 1638472) (lf 6375596059)) (node (lf 8781505959783715651750) (lf 130307497500845) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117111747289221) (lf 3482023) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 11879456905) (lf 15101272279) (lf 3342701) (lf 11879456905)) (node (lf 6509830161) (lf 130307766132901) (lf 138553498501216) (lf 6509830161)) (node (lf 20669939732) (lf 1007667) (lf 20669939732) (lf 20669939732)) (node (lf 8560262142083443769540) (lf 3522841) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 5704425477) (lf 68725718605909) (lf 3506557) (lf 5704425477)) (node (lf 15503581351) (lf 7047274597) (lf 15503581351) (lf 15503581351)) (node (lf 9224227823600260169882) (lf 1024123) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906480325) (lf 3359035) (lf 15906480325) (lf 15906480325))) (node (node (lf 1261056276323024916) (lf 123710025162911) (lf 138548935098396) (lf 1261056276323024916)) (node (lf 130304007577765) (lf 16040943787) (lf 130304007577765) (lf 130304007577765)) (node (lf 175926021586976) (lf 139105000063164) (lf 175926021586976) (lf 175926021586976)) (node (lf 14698586323) (lf 3260747) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 9664798852) (lf 1777753) (lf 3514795) (lf 9664798852)) (node (lf 10671579287) (lf 15772459235) (lf 125358553464916) (lf 10671579287)) (node (lf 3288702993) (lf 7449960551) (lf 3288702993) (lf 3288702993)) (node (lf 1026937276696404100) (lf 3162383) (lf 1026937276696404100) (lf 1026937276696404100))) (node (node (lf 7674638256168252833928) (lf 15101272265) (lf 3482023) (lf 7674638256168252833928)) (node (lf 11208532131) (lf 108203214782563847118798918) (lf 1884262) (lf 11208532131)) (node (lf 1564823) (lf 13651140118577370775602) (lf 1564823) (lf 1564823)) (node (lf 8560262142083443753096) (lf 3375401) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 5704425477) (lf 68725987057741) (lf 3408255) (lf 5704425477)) (node (lf 162734700625958) (lf 128108608659657) (lf 162734700625958) (lf 162734700625958)) (node (lf 139100905906333) (lf 1007675) (lf 139100905906333) (lf 139100905906333)) (node (lf 53331750363153) (lf 3440961) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 10404224882845128286226) (lf 1843297) (lf 117659287601196) (lf 10404224882845128286226)) (node (lf 8707709976289488486540) (lf 68726792478821) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1613893) (lf 1720442135784570974) (lf 1613893) (lf 1613893)) (node (lf 1744981) (lf 3342673) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 1335443) (lf 118761551708356) (lf 3359063) (lf 1335443)) (node (lf 981871590655615122) (lf 12986944727638820388896) (lf 138550008840236) (lf 981871590655615122)) (node (lf 16040468655) (lf 13429720636300764741676) (lf 16040468655) (lf 16040468655)) (node (lf 55531042021381) (lf 3227907) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 148437157003280) (lf 5973401673) (lf 3506533) (lf 148437157003280)) (node (lf 270367) (lf 1876069) (lf 125358687682646) (lf 270367)) (node (lf 1532083) (lf 16040902830) (lf 1532083) (lf 1532083)) (node (lf 15436677319) (lf 3326223) (lf 15436677319) (lf 15436677319))) (node (node (lf 14161240211) (lf 6376087579) (lf 3187075) (lf 14161240211)) (node (lf 125905692565667) (lf 128108608413863) (lf 125905692565667) (lf 125905692565667)) (node (lf 11585104749883086422042) (lf 137454121795762) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15705260236) (lf 3195179) (lf 15705260236) (lf 15705260236))) (node (node (lf 1237015) (lf 1826911) (lf 109961632350236) (lf 1237015)) (node (lf 102816082665643) (lf 7449976939) (lf 102816082665643) (lf 102816082665643)) (node (lf 516155) (lf 16846119099) (lf 516155) (lf 516155)) (node (lf 114912656949392) (lf 3375433) (lf 114912656949392) (lf 114912656949392)))) (node (node (node (lf 13221666949) (lf 118761551593620) (lf 3539287) (lf 13221666949)) (node (lf 103914386137229) (lf 1153045214564909216) (lf 123158724870216) (lf 103914386137229)) (node (lf 12819226791) (lf 139104127639725) (lf 12819226791) (lf 12819226791)) (node (lf 125908377215173) (lf 3326211) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 3288473609) (lf 123709622509781) (lf 3506535) (lf 3288473609)) (node (lf 6509830173) (lf 1603340847951945796) (lf 125359358771296) (lf 6509830173)) (node (lf 12550824083) (lf 974899) (lf 12550824083) (lf 12550824083)) (node (lf 99135754527527676485877768) (lf 3408153) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 5704425491) (lf 1126021967331868826) (lf 3416479) (lf 5704425491)) (node (lf 6912598055) (lf 1071984270166769830) (lf 6912598055) (lf 6912598055)) (node (lf 9224227824150620029082) (lf 1908953) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315628109) (lf 3473717) (lf 7315628109) (lf 7315628109))) (node (node (lf 117658348609682) (lf 6376054815) (lf 125354795368476) (lf 117658348609682)) (node (lf 1053937981860438178) (lf 15906726059) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12819325087) (lf 140754468946156) (lf 12819325087) (lf 12819325087)) (node (lf 5704933395) (lf 3539273) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 4899086345) (lf 999917878962176150) (lf 3342687) (lf 4899086345)) (node (lf 6375858207) (lf 6778806307) (lf 138551887888456) (lf 6375858207)) (node (lf 1450033) (lf 139104127393965) (lf 1450033) (lf 1450033)) (node (lf 1026937276964864197) (lf 3514795) (lf 1026937276964864197) (lf 1026937276964864197))) (node (node (lf 14026940553) (lf 14564384969) (lf 3211631) (lf 14026940553)) (node (lf 123705863954589) (lf 1062977070778040516) (lf 126459138850916) (lf 123705863954589)) (node (lf 20669939732) (lf 811091) (lf 20669939732) (lf 20669939732)) (node (lf 7969930299079227113608) (lf 3195163) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 696341) (lf 68725718605853) (lf 3539325) (lf 696341)) (node (lf 126455515504802) (lf 7047274569) (lf 126455515504802) (lf 126455515504802)) (node (lf 103916399599773) (lf 8389615723) (lf 103916399599773) (lf 103916399599773)) (node (lf 13758931085) (lf 3350935) (lf 13758931085) (lf 13758931085))) (node (node (lf 1261056275651919880) (lf 123160269373598) (lf 102266124582956) (lf 1261056275651919880)) (node (lf 6936768500368374268044) (lf 15772442795) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 21475344432) (lf 140754468831420) (lf 21475344432) (lf 21475344432)) (node (lf 14295916691) (lf 3293515) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 9887797121271134789636) (lf 53332287348821) (lf 3539297) (lf 9887797121271134789636)) (node (lf 12819095707) (lf 15369789603) (lf 126458065109076) (lf 12819095707)) (node (lf 401425) (lf 7449927727) (lf 401425) (lf 401425)) (node (lf 1630279) (lf 3211535) (lf 1630279) (lf 1630279))) (node (node (lf 3422773267) (lf 1794139) (lf 3359091) (lf 3422773267)) (node (lf 15235063971) (lf 108203214782563847118798886) (lf 138553901154406) (lf 15235063971)) (node (lf 1368215) (lf 2056403) (lf 1368215) (lf 1368215)) (node (lf 181426532859980) (lf 3408169) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 117108525670547) (lf 68725987057693) (lf 3441023) (lf 117108525670547)) (node (lf 162734700544008) (lf 15638257865) (lf 162734700544008) (lf 162734700544008)) (node (lf 103916332482716) (lf 16980599019) (lf 103916332482716) (lf 103916332482716)) (node (lf 1513254010118275088) (lf 3473729) (lf 1513254010118275088) (lf 1513254010118275088))) (node (node (lf 10404368998033204142098) (lf 53332690051153) (lf 123156845821996) (lf 10404368998033204142098)) (node (lf 8707709974640019669132) (lf 68726792478765) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 55530505183301) (lf 1720442135784570942) (lf 55530505183301) (lf 55530505183301)) (node (lf 51132995510293) (lf 3391829) (lf 51132995510293) (lf 51132995510293))))))
set_option maxRecDepth 524288 in
private def p820101 : Prog := (q (q (ReplayFast.packedGroup 6 0x14b60bc852d00f1143603d850d075d15fe0f9804b0411138617e85228403080420c42c389c20b0a2bec1790716145a2bdc25f068115e609480d3028115de14982aa879b138c1e64131826215420ccc2b903320ada0e0c00f0382066a2bac1f3040d0f2e02b83ca833300440cc4477847614da20ac41508ed08061ff8200885f015c280442d857a10bc21683a508be08441998566884f015c2134573874e0f222b8c383088d15be1c183728193031c06480088a0f019c133821687130e240bd44d7815205e221cc23309ad03be08480ee825f04b421c4083825e020c0a740ef818203ba213c42706720cdc28381368adb081c104856b801e066a2b4c12902560022155c2ab0606114e263845306d5159e1a5826b06f9150e201813287730d2c20384e30422150c1be42ab86060aaa0a1c143028a0ba403f83b907f1159603581fb09f913ce11084f28ac7046c273456183de080a06fc38b0ac1034606880de8ac3157c27680a702d605e22afc11902d205da1e3c3c7073d157615080d30595156e03480788ab30c1c0df84328717047c058817a84cb0e2c132455781620e322aac4e3051e154e13383808aa302cc0bc444f82c2113a0b2c0a702ca05e203bc06900ed151e02b84d28a8b1304209c413094114860b3841c884f0ab4214842707a60e5c290450d817204e2209c5450a8e143408d8484879714a41e584128a8f151c2a7c4890a9b015c2a5c4d301720f6c2a4c16702f1151e05585490a8e0dda2a4c547061e0c5c1b98361038d151e0ae84728a1b143424443c387860382286c0570a19151602b8383091212cc0b384d3016613c40bc406d80da08622a1c19f06360b222a0c0b30a01145e0b4816b0719143628684d28a270a4c16a82aa88b30d740b3845884ef019c03b4215816602ac236406d80da09dc10a42b985360b6c15c411185920b34088832489bb0df426e82108a1b02e41ed816702ed116e1ed80b90a4911661a5850c889311641bf4447846a0d42222c41d08870f6c05c81328883015c09a443d85be08dc1a8441d823605da20ac37306ee0d7c1b08411862e071a206c157004203da1fbc33f041107960748437038d00f60f2803c849f0d9c127429d853a0d1a1c3c12f025a0022106c123024a0e1a0b7c16f01fa075c106416f83aa0832040c08102de052a1f6c12d02a50fae0ab851687af044c2a0438f87ae0e3a1dcc3d7077106fe20a81be804f10540134001882a00021d5c44307550f8e2248512873b111c1ce43c587c60f121d4c44507d50e9620e840c874310741f64033887a00ca124c45b04910cf6220833c8493104412441bf87ee06fa019c3a90065009e1d28026873b0e74013438d8742009a000c38d00010e3e1c780008a830bac1924517824e145a073c12701cd05460a8802681f303ac07c43d588b60f5204cc039013114fe1b3814e874f116c1d3443981d2053221bc36502990fc60df832107e2112421b43a3824e0d94076814c86830d541b6421b8346086a0a8c4390745052e0a88341029509361aa824c879b0c6c1bf424d879a09341b6426983e209a4108453d86aa0e021f2c44307c914ee09a843f887e08021fcc3f9037d13de09a83cb00e5113e066814083bb07740d74425826e0cec10043c3889e0f0a1dac4f708490ec622283b087330e641da439f873e009a1f4c0b907d114e619f829103a2081a29bc2df06a10f0601280fe872b0e541e1438981c20e241e0453587120faa1f9c3f3037d05c6015817080eb08a405980748a6708f4298c2e106a1104e115801900f50fd602b82028717104c0df838b07e914be0c58231040d0ece20e83b28a5b0e241d842dd8536068c16e82cc8a570aac198836a89b30cd419784d889cf02cc273836a8a53015c09c440788b6101a0fcc27303f2085222cc45908b60f22293c18b040d149609081328a470d541b5424d888a1142086c2eb064a044c086814c8143028412682768a4304d419d82028a3f0d740a1451d865e0cd41c0451b86620cd415684c9899204ca200c4450801146619a836c8a2f039c0168511810205bc0a740e781ce144228ac18f056d144e1f881be8a2305b40a6450f81d2054a286c26b0701142e0c7820e8a130d0c1044507887e080a282c2ad084a0e541e781388a070a6c15b450182f602ee278813881370a2c148809b017513fe0ea836e89fb068c10c44fb86aa0c0c1b544f986b60db227bc43d08a5026608280990059113e1ca83ce8843113c21044f583ea0822279c1eb04050ede22483b6826304c4278c0b907b50f1e22483c68847111421144d989b205da277c2db06a113b601381bf073e11241f844eb82fa082a274c36306e5139e266817a8837107420d444d85061134227841889cb07cc10c44d986fe136422c442d888a10b2271c45b08b11386216844508bd137e1b1834689bb117c205c4450815136e0fa834689b3116c1ec43d387320f4a26bc1f304290f2e1e5844f075d10fe1cb83d0874f10fc19e4391804e0e441d344d5804200b2201c39308a10e5e1cb840289a7048409a44d1899a05e2267c36d099b0f6c265c44f089910ae22d842a871311141ee438780020e241c344c9879e131e21e842487c30e641f043ff889e0ffa262c001037e0e1c22183f287270e4c1e640b9889e0f2a05bc0b9016e00b2129c25304d20a0a261c18f040d) (q (ReplayFast.packedGroup 6 0x19404c80a301250266280817b07b602e421084cb02660db419c8099055a07fc250409980ae127202ec15701d20084062803502c2070c191803d004a03dc05e811500ba024c05b84a104b212ca02ec005000e019201ac157004203a406281c9007a0094002838701fe055c04c82fb01fa045c25c84a1006a0bf412a83f302ee0f6c05c8133027201741064099813212e2062c157000a0e1c0748021038e07941518365018a03f417c810501020c9a062c005070e055c01080e9007a03fc25c82fb0102026625e80918a36144a045c3cf0726131c228852a8103055c0748081025a0a8406980c501ea00141c3802101fe024425c408181d2055c0128005070e008407f809901460204250808b07961242040c15701d20a84069802101fa0204083409982ae00140108098820f001c16f82cb059a0bac0d18325022601bc2bc4091804a055c074802101fa045c2508107063602441d1816102ee136422141078aba0b7c04540bf879a0f2204cc025000e0194049403d800a0e1c01e830f098100f601e84c08123041c192408b8302125201ec15700770d8c1ba403586aa133c0bb4025825a03a4002838702ae0fb418a802504760f041a1833f029a054c0b08021013e03fc05f80bd006a03f417d803d029200ec045820f02fa02441a881b304f612ac14584b309820d3415784b68123009409683ed01d2055c11d83c1067e05341a18021017e02f418a8153013e00d407e803d00760e140b680b6807b0b7c1eb82ca8077009411d8005070e04b41f6831507820cfc0748157029a054c04f803b012209ec146803d0955024601b83ea807b058426a403b82ae009411d83c1025a03a419f814d0042024418a8153013e00d407e80bf017a0d0c002838702c20fb408681d3038e0bac01d82d107d600f4293403b83620b2c0d4403584760264082802d006a00ec048810d837a06dc16f81a8817f055c012823b07820d0c09680e9067e053409d80c481230814049402582ae00141c380e9025a009411c8091067e053401080ff02a6027c1a18315021a02fa07fc0c7056a03fa086c12d01d205340a9809f04f6043404c8105051a00ec016410d81d204b407e80f7017a043205fc239029209ec24a84ab097a06840b680b7044e0064146809303b2012c0d783e9027100960ab8005070e02fc0f2812f025a0c54074814b008a00941a983ed02de050405e80ff05f612cc27384c082df0fb405f8157025e03a419f8005070e07940128353022e05bc07e804b056a12cc26084b905c610041d740bf82ae008405f8099022e12cc2a0804b01250c560f9823307810b8e19b8494856b0c3418a40bf804204b40748157081a03f407b82b5017a02fc171810d067e0d3c1e0410d868e043416881f3034900860028387004a00840e3836507d510360b083ed01d2055c040816d005a103405e80bf070a0d4411981a5059a149e25584d5898212f4259834d869a0fde135858287db00141c3815706c60c3c1ba4315862a071a1e0c005070e04b40488527038e0a8c1b28346829312e4085c2d5097902460748005070e055c09683c30122031c14f810b040e064c0e3830d07da03fc04f84d481230f0c10380e902ae04b4002819b03aa075c1e080fd017e02640488149068d0f0e0748005070e055c09781e507ee0094025820703aa064c07e81170786143e25c82d909290f0e24a8019078604e20c8c19100c2082a0eec0510156140200bc01703b9130e0bd8179027204cc08f851700b30164106438782ae02141b383870a1d10de11d84c2884b012c1ac41038702040c1be43ff87fe10921f6c36507d90eb61b38085029d0bbe177843682a305441d680688b0715442c183d882ab049c0f984e5087201b4050836709b6055406185048b330f4c213459786aa1384291836d0602094427644dd817e034c2bc82cd00ce068c245822d003201e2200c0b9099604e4099840109b916560bc83d907b6138c05c837f0b270cbc099424f810a093a2b6c343056d0cc60f983308a0b0d0c28241e5825a079207cc30d01f10c3e187841081f3031c07c403d804200f2275c04b09d5070611981f306b201b40e0820681e303c407d419985360b2408881c305d60662282c2070412003c020800889bb138428c44c582fe060c262409d85f60ada022c04501390806057825b040110b618083f88403080414143378166043a04ec09d00dd0cc61178208830308ac16c81808197000c00380ca85eb097c2264047824e0a6c16d82cd02220b24069836505d60bd41a382b9056e0554023801100110a1e0d0834b044609ac2168331066e137212bc1f3045e15b2087c019045a01ea085c10b021e0312080c2570b25025e1048207009605f4282403182020a1c1418031012e0e32204c13306720ab21acc1f3046608221abc35705fe0daa199c0b302f5096612c8229066501ce025807284d30d64134840906d9164e1ac836c8a330db41b581cf04a20fca286c11f016a05ea204c4cb081110fe02880ab0a19109e09c81330803014c106433380ae0ccc22b845107a61004212433380ae14641b68441066610fa0c0c181084d146e211845388a2148a157c2af0a36114a2c8c3db0b1f02e4294458d88ae162e1e985288b13012c09c458782d205ac2764585831e04e4025820e889b11341b6458389c614f22c0c3d30265) (ReplayFast.packedGroup 6 0xc60cd816b02c202cc2a684890452015c02d809d029e0f6c1d78419006205ea04ec25b08e5016e059805702560212027c05b04b6013a042c48500d30d8c0348127025e021404e419b816616440bc4069862e0dd2018c075050600c413583ab009f01a4092804e81db09041c0404f809e066a05ec04f0ac1016e135821f00b500960128157068a0cfc0fa81f70012053405e80ed038d06760ac8363068a07d40fb808701da10441ba4087829a021c0a9419983aa0c62096c29305aa025a057c12d09bd027e057825f0331021e04f8086833707bc29d414786aa051a0ccc4d106810036006819a806b046c01a4197862604d20c3c187055906561ad81548327098c0b78457068105560908154831b12ec0b1846e81af035c0bc40a587a60f84052846a830302ec20e417182c612fa0b7c3d307c2029602c855f014a15f20b6c0c504a613b20b1c0af0af6115c1f08162816b04fc2af835506820dac12e82510ab213b405a80e482c70f4c26140c1824e03020aec0bb02f105562b9852481530d541358341089a09a422a80a9016a106c27681db050104d61b18134829f02e41ff4109823605dc06bc3d907b6138c05c851d0265030606b81410182053206bc141029a042406b414784d602bc17a40e5823605ea056c3d5074e05140a3829502c60f1c07240a5814a02b41c6414b87fa077a09fc16b09ad016602c81328207040c1f8837c827b118c22e83d30842102202dc1eb00b504ee0fa824e8127048422c858108c5008e0118092826f0b6415583030672043a095c11b0a01035629284f10a41012609581fb00d6035402440d38542034a02dc05b040104d60ac837081a7034c16640db82ee113c06d40df83e6037a097c15b029d04a60f9852e823308bc2ba81158326071a089c29f068d043e0458132820b0acc1b740fd831e15b421b40df82ba0dd40078207062e066a06ac0a1042d02f60308195041d02761d181c68017002c107409988b61522032c15b09d1003e103800f0411017e103820909fe15aa01ec24d0265006e04c81a309ca04fc1664011897202f424a4003800601941a58349065e006c0d58019013a07f400884a90962069c11a81f303f21394033806b00be0a9c01e80fd0aea04d427b800f032600241c980b1014e15a414f81c707ba11441a382e506ca157c291834109120e440e78521086a0c1a02fc34b069212a40f9832b021e12da008c06500220b6c08284b280230274001834b01aa08e4082829b0b260e4c1ee84510a460d0417d81cf05720adc0088193095607cc1ac805f001204a42ae80c7068e0bcc24281c706ae08fc06f405f83e601ac02f821708e609cc08081c705ca037a082c09d0472006c0d5850f013a0d2c25c832b020a025a087c2d9012d03560018369013a0d2c03284a504660e141a8409d813a02f400d409d8972035400d800305360b6c250832d065e015c220822b07a20e4c1cb84510406148c0be809c81ab0d2425e401b869212f41a5801b095500b61c982fb08a5006e03284b3092a0b7c22382350aca00b416f801a805b08d40d181f905be0b3c16682f1054200240e3818d03c606d200dc1a30aca034c06a813f0012086c13a8289005a006c0dd400380061302086c1a305ba03de09d804680070d2400184bc807b012c02b80fc8007019425980030696019401e810b0aea0e0c27784b9069202f407b410b869612aa01ec10b094a00f411c823d093212340c084a705b60662085c2350965000e032832d065e05f4001821d021a08d4119810b0935043610e834b065a0cbc25282390932042e1fa840507a61102001c34b0956019400184b303fa0e0c21e84ef032e074427f829106c6028c2a7400380ca000c2598383087a13bc250833104ae003c0ea84ff0a72018c04683768007019425981fb00d608642b282170256000c1c18275088e13bc16382c5033a066c0a08347066207441b1805f02e2026a07bc38306a212f416f8494817b06042504065817a08a4250834904fa02f410e822d00ca02cc195810b041203dc0258493092e152c244812706c60d1c14d84910a1e025a085c34b020b07cc25540f786960d2421b8207041205f4025854b091203dc25584fd034604f40aa40f786560cbc25b8137079e131c08582ac80cb02f4114822d043a02cc13e834b0692019407b825d04a2164c1c983dd08a215241c5855f0aa212240b0816b020a041e27084ec820b12dc253849d0922068c0aa40f786520cbc2a1836c80cb02f4114822d06960d2403284a9093e124c07ac1f3086d019615380bd045208b410e80b306960cbc16d829b026603dc1e8839302360ecc1ee84510a92154429183410912058417d825f05720adc00880f500ca1454102847908ce0f0c07fc05f0011019624c80650aca122a07ac0f506b2122c26e8565001103f62548359093d02f605980bd01ef0cbc221817a81eb126424684a701d308ec28540bd817a02cc197813307a20e4c20d83dd0aa20de4062c28303960a1205ec11f023202cc1a5832f02660f441c983b308360f742a8816b06f2145c1ce828507560fec0ef810f003201342ad409985420d0c118850509f9016602c8138810309b4108405d8992144a01ec23d046a069201ac177099a13ea010c081007a055c074802100ba00d40b0812f06a600141c380ff004a045c0a48005000e))) (q (q (ReplayFast.packedGroup 6 0x13e404a8247009a02ea02ac2270032059c001855f02f205940518055076e01fc29e846308c20f4c1d284d300e2084a03fc22702420d54133826d051a07640d783e707de0f541e9814509a6013403f40ad81a2000411c8127015a0b6c14d80dd034a03dc16640dd83e603a41a340ad8472049c0d384bd092a006416b80e9023a12ac11381a1087e008c08d80dd019e02b208ec1f303f20a7408c410f88921492086c3e107a6157c0bc80ed884e00fa040c3e107a60e2c2138516800300042604079803e08b4059801907a20e4c1d983dd066e01e41c5804d02a1000625c80d101020002045c4fb023a115c2cc838c81030d54040808b01da05cc24740ed8102022c11981f3003212cc00181348117125411982d9021a09f40ae8355000607f409b81150912048403d803d021e0a541548265027a03b2040c23306aa000c0b58169011607040cf811f091e10040b183db003e0e2c040411f82d205ac11981f305b2006425980b3029e0e24228811f0b2d022e0b38489092a0b64086813700a204e404582fd00c104de1aa8137004502160428488804712140118472827f000c1fb4001800212e2081c01f04d60d5400183c90726138c22880e78ace040c173852281c30d540bc80d70b2a0e241ed826f063e047c05c8427071902b61c480e1007e0efc05c842680030d54001800101ce1234247840104d6058c1ed85830716157c09f80ac81cf0d5407384b302e7154420083da81cf006405b843f05b2039c2594101800604042c340e781660e2408f80e68203007c17e808a81cf05a40b58003015b007c040c4030b2d0006000849480c307740b7811f08ae04042c3400181a208e413e8355000607f4086813700320b640b9815d01020aec2428473000204540118489024202640428525014e02c414a8297079202b412282648047055c01080ff067e07dc073800900c2008a040c27d03fa0204255415d815601440ae417380320d5409b823902c2059c24484ab090a089c21f8473004b008401280fe8103089c04084bc82ab0a4c04b414f845a00641d883a9066e13ac0d6414382360e2207fc209001e03fa09ac22d0166160c283852c802f0d2400b83f6816f08b411384a480e70d5405b834102fa115c105839900e504be12081f104210346001804f80261282000c2d9007a013c1a08123024a060c22b800107c20f141dd855f01a1020616c810d003210fc08a809105fa000c0d0808104ca0904108840f08160f841e9845f0716109c28b853c81030b640278003007a0d040918125089613142038080822b0cec087803d05fa090c132410d85b205fc18082ae820f0c0c2b1405986aa000c0b7845708c6148c1b6810106fe073c17383f300b20e4c1ee841d0ab101ee1ae807a81fb0e0c29940e9867e0d941b380e3822a081a06ec003023603741de83bf085602e416083390265036e161837e817b0f240518554810b01ec0f4809680af162407440178446005a016c057005a161203ec2fb00ad005e0b482d703420a1c00b831d04ba021200bc1a1050e01f418e8587002e14d428640bb839e050a05bc2d505260ab41da836c81530b542bb40858446021204ec003032902161a580a8803708c400d407d84a209a203dc00302a901de0ad808480d3056c0344075824e144202ec363025d015e17080fc801b075c0064023816e008a02ac0a700f5004e02a8013070601d4299805500ea004c1c1823d0a6e0da40a4805709120d740b381210a8e12e41e483cf07aa131c28f84bd00ba0a4c1748155030e0ab40f681ef030a0fe40df838f0866038c184405780aa004c02b838300ea08f429b8065097212f4239852901560f3c263851305f604d4095848480eb125402a801307060da40fe854500ca11cc00c822b087d016e225845709c60f8429e838b0abe09bc1c6404f86aa00f41b6833908a2108c15640138026130201fc0a70aad004e009807500ae059c0b4816b00fa12241308255007e0b6c2c5840508ae148c17d850302fa14a427983d1072612ac1d983dd021a0e2c24a8517045600641d580bd00ed00fe25c852907260f74228838b020d004e26084bd00b60a9c03a805504fa059c0b4816b0912049c03e826104aa004c08f81730a2e161c1c883e5063a105c02b835502720f2c1e483d109c60ecc1cb837d04e20884279804f0311004e03e825504c205ac0b4803f085e02c428b858707220a6420b805706aa015413e813907920f441e7839307a6138c1d9839507ba0df413881eb04420cf4106801304ee036a01fc07d04c20c741bd803e80fb0d542c6836c807f05ac0b4816700ae064c1aa85010162161c1cf825503da0edc1b6844b08ae09241e9807d007e110202dc05706aa052425c81390726022c02d83dd08a20bf4180816902d60e2c1b6825509d901ee058839e80ab07f4017404f80aa013a019c37306c61052017c02f0941007e1aa80b3084e04e41cd851700a60e2c08f801507b20f6c1ef84e709c6132c1a0851904ba0d5c173801f06fa09fc019402f805e12ca03ac52900b70d541e4839309c60f74228837f02f2157c1c585230682029c1cf81cf05ce09541f1402f805e0964260404f802601ea017c02f094100c608d80bb02e900be2598057045202cc2a68489033605ac018815902b6163c1ed83af02f601d403d802f0a2e0eac027812b08c9) (ReplayFast.packedGroup 6 0x52425e84b90526003c042400d801a008c0148011016605640ad848500aa11ca014c02309650036260802b001a0004014845707a6015a006c00d0981007e21f816f002a107c1c88285018a052a00bc26b0256039402583d907b602e40998335067614241dc400d8002008c0158017001a006e16f801a801b008c015801703fa003405983550006007c0c684b7006201e42a8403182ce12240ab8481084a04aa00fc35502e605a40b58355080202041ed84570716165a00cc12d08e100361aa84af09620034149809105aa02a40ae830108fe11b408a8157013a122200bc0170166000c00c84a7031a058c049813f0912055c240801f09e2039200cc0b306aa041c04c8489003208941358147089a0974128813f00660aec0184033844a0d54059826b089a094412e8003028e040a018c355020e00cc0ab8031090500ce1aa847100630b54200810107b6143200cc47d02c6055c235401786aa1294257800d007e057423f846d02ae0064244400d82ce005c040848908fe115c0ab852309c20034236402b805e008e000802301fa000411e8023070614dc00180130292128425c84bd0526025c0f4833f00f60dbc24482fb02b6144c239816f0851008e06880030002008c260802908ae03d41e980810956109c02d402980fa148a011c00101a208f426084b906aa003c2448167003304840268525007a0e2c2af816507920e4c1c883d508a2051429184e1048a10b2007c00f02ba00d4011400f8102005c22b80230a461384006c30100c10006006803100520004068823303e6003c02084890032123c090857f026100661ae8019000612cc059822d0a9214b41ec806709c6154c10b400f84660e0c2b8857500a20412006c03100520004006800f0023014c244400f802208cc0238071006500360188001070608d402c841303e60cc412b805f001e081c0e1853903aa00340e88377011a018c04d815f000e032c015803901e101661c1806b0021014619f835f06c2038a018c029000200c4244805100a712cc059809880a3000c027823907060d7404c80bd0a49013e085804e806705742334031806600c424a8363095612cc00c826b00d204240ad8075090a0dd413c813b061d00c61b183830ade05640328473090a02ac02880308067000c009848b005e0e0c01940298002059c244802900a60164020c1f304660d8c09384df0536069c08e804080b3000c02c40538002059c24481610052000c02c8363024e011402e808900a6125202ec38304720dbc1a8831106160ac426d81c680b3004c017838300ca065c234805908f500a624a8029002208cc02e804783e60d8c06f804680bb0d8c11981f300ba01c600c806880d70d8c11981f300ba0d4409381c109be0b140d34069896611cc116843e80bb0e0c02f404782b603fc1ba8575015e0a8c0cc4033893200641138065087e11a2014c16702c200a424a804700ee00cc116805380e211ca019c033044e01c4029404580d20112029c36308ca11b40ce83830472017a019c47d094a05641c18032808f000c0098499044e014a014c0f302c200a408d804503ba119a014c16101e6011c1138045005202cc00c811b087e0e2416c846e805305840798045005212bc16c8019042a050a022c12706c6056c02e8375029a011417780ef028100a60018047044e014c1b1838304720dbc1a8805f05a607d400c814301460a3c148827b03a600a40f3405981560156028812a80a7004c00c843f005e11a41c18064808f129c16c8019023607740a1846b016601941c184a4807f1074222810903020f6c091812504da014c265838f0a460c1417f83f8802f05a40b584fb08ae022c1f083d301da05ea000c4c100aa03440008047002e122403f806b007e069a026c059009901ae0f984e5087201b4035824b001e00242b4811280ff022403f4017802e00fc020c1f3024e069c1ac84e500da01041b3800f068e0a7c0044017802e00fe1c284ee802f02240fe8017007d022605b848f016e0894246404780aa0344000821d0466011c244807f82ce06941aa807f05b60a6c164831b0006043a03fc167007d011e11981a5043a0d540018047007e0b6c14d82c906360dfc0868462807f000c1aa803f027e1544254807987b20f6c27180b909960dfc213831d0a3100fe0018355091e129425881a105ae01e401f831f019e036a01fc0b1014e006401f839d07f6109c1e88393074211440d681af0a4607340f0407985ae00640704047843a08cc0fe8017046606940b08046802f000c03f8355054e022403c80170926020422b84630ace0c7405a84f1003d005e1aa80b304d61134128825d04d6000c1aa8081002e115c23180e680f305a40b5800300f21232044c003091e1294258808100320b5c0d083ef081e10c422b81ad0a460d040e6812f04ca0b9c14c82bc80ff022403f81470af6029422b407f891e01c600c843e80ab034400080ad091201640b3800304720d5402a82db08e603542428071034a07cc1ac80ff0096157405f84d280e30a6c16d823901a6044407f830d03ee032415c4059815601442a540558472059c15381a7097a125406a848500b211cc0268177022e015425581f303f20d6407f8119018e0ad407580f9011e03ea02ac2d703420152026c12102ce000c1aa83d907b60f5427180b90996051429e84d30a46)) (q (ReplayFast.packedGroup 4 0x7cc0008237032204a4006816102ce122409383ad038e0d9404183470546002200ac015001e000400580f5005d005600782150002002c01781f3046e008c00c802f03e6000411b800d002e027c0b081670912049c00a819f0039008e0c684ae803b005c2bd825f0896115c21583e1066605c41a482d505260b0406680d90282019c0394017825a12c200ac12703e610e403680a10a7d003e000800b01a203d400d800101a2002c0f982370292000c00781550971002e005801d096a00040178027097612b4049848904d60894059823b0006003406b816102d605a400a82df002e121c00f802508e9007e05980010356007a00ac4ad0126122413580b301ae058425f82d50526005423a8023012d00560b4816b04d60894059843f03ba05bc00a80d9083e10c415f831d02d90076000800b005e0074013c23b070a14c200ec00b005e000400e838508ed0076005801c80470cfc0fb80c100ea01ba00ec355095612cc25e84b9016604fc112826b012210040b58169089a0c0417e83db04a20e2c276400b89820004027823d005a002c15d8001009e08f4001800f86aa12e4007848902ce0134292838b0abe05941e48393004e138c228843b06fe1384190400b809e000411e81a900460b840c781b9036a00dc005801c80470d54000804f047a) (ReplayFast.packedGroup 3 0x344005800100360344005800101ea002400080030016034411d800d002207cc09384df000a04a401d80ff05da008418c4005824e0d8c00782a5000e0014061806309ea021a007c127038a0bdc043815300860122005c00f00160024259400f8012000c0b0816709120114259816902d612ac239822504d6007a005c0b3095609ac06b40098006003400080d1047a15bc19f835f06c2081c0c581c680070024000800b0006004c251801b097e07cc11b812d01ea12ea004c0010016003c017801b0002002c007802f002a03d4000823703e6002400b855107b602e42c48358802f12c409684ae8013))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok820101 : (runProg 5 (evenMask 217) (s820101,get4 s820101 0) p820101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h18 h27 h30 h56 h58 h60 h63 h64 h92 h110 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u91 := (R (R (R Z4046 u27 27) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u20 := (R (R (R Z3995 u56 56) u84 84) u120 120)
  have u26 := (R (R (R Z4030 u56 56) u90 90) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have good : Claims4 f s820101 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z2140 u58 58),Z3710,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z628,(R Z2456 u64 64),Z4011,Z628⟩,⟨(R u7 Z1137 7),Z2770,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1726,(R (R u63 Z3234 63) u64 64),Z1726,Z1726⟩⟩,⟨⟨Z287,(R u12 Z2227 12),Z3776,Z287⟩,⟨(R u71 Z746 71),(R u121 Z2529 121),(R (R Z4136 u56 56) u120 120),(R u71 Z746 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z2829 u39 39) u56 56),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1773,Z3385,Z1773,Z1773⟩⟩,⟨⟨(R u65 Z415 65),(R u37 Z2278 37),Z3841,(R u65 Z415 65)⟩,⟨(R u65 Z849 65),Z2618,(R (R Z4163 u56 56) u120 120),(R u65 Z849 65)⟩,⟨(R (R u91 Z1393 91) u123 123),(R u121 Z2941 121),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u101 Z1891 101),Z3510,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z484,Z2346,Z3885,Z484⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R u124 Z2687 124),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z1553,(R u121 Z3137 121),Z1553,Z1553⟩,⟨(R (R Z2035 u39 39) u56 56),Z3619,(R (R Z2035 u39 39) u56 56),(R (R Z2035 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z2166 u110 110) u122 122),Z3718,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z652,Z2469,(R (R Z4061 u56 56) u120 120),Z652⟩,⟨(R u71 Z1167 71),(R Z2777 u56 56),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1735 u33 33),Z3322,(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨(R u71 Z320 71),(R u12 Z2236 12),Z3783,(R u71 Z320 71)⟩,⟨(R u32 Z768 32),Z2547,Z4142,(R u32 Z768 32)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u57 Z2919 57),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3395,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z436,Z2299,Z3868,Z436⟩,⟨Z909,(R Z2641 u123 123),Z909,Z909⟩,⟨Z1489,(R u63 (R u57 Z3010 57) 63),Z1489,Z1489⟩,⟨Z1905,Z3563,Z1905,Z1905⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z2383,Z3971,(R (R Z519 u3 3) u27 27)⟩,⟨Z1054,(R u37 Z2710 37),Z1054,Z1054⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3158,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2064,Z3653,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2191,Z3733,(R u65 Z71 65)⟩,⟨(R Z702 u110 110),(R Z2487 u110 110),Z4108,(R Z702 u110 110)⟩,⟨(R u71 Z1174 71),Z2796,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1753,Z3328,Z1753,Z1753⟩⟩,⟨⟨(R u7 Z344 7),Z2251,Z3792,(R u7 Z344 7)⟩,⟨(R u32 (R u12 Z775 12) 32),Z2568,Z4148,(R u32 (R u12 Z775 12) 32)⟩,⟨(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),(R u57 Z2923 57),(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30)⟩,⟨Z1850,Z3434,Z1850,Z1850⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z2332,Z3876,(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z2646 u123 123),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1497,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z1497,Z1497⟩,⟨(R u101 Z1932 101),Z3569,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u12 Z547 12),(R Z2404 u39 39),Z3975,(R u12 Z547 12)⟩,⟨(R Z1075 u69 69),(R u101 Z2738 101),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z3206 u122 122),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u57 Z2076 57),Z3663,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z2220 u123 123),Z3759,(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z739 71),(R u57 Z2499 57),Z4132,(R u71 Z739 71)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R Z2802 u120 120),(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,⟨(R Z1760 u97 97),Z3339,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u71 Z368 71),(R u124 Z2261 124),Z3823,(R u71 Z368 71)⟩,⟨Z799,(R Z2589 u122 122),(R (R Z4154 u56 56) u120 120),Z799⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R u57 Z2927 57),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z1868,Z3449,Z1868,Z1868⟩⟩,⟨⟨(R u26 Z457 26),Z2341,Z3880,(R u26 Z457 26)⟩,⟨(R u20 Z976 20),(R u20 Z2663 20),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1535,(R u57 Z3111 57),Z1535,Z1535⟩,⟨Z2011,Z3614,Z2011,Z2011⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z2433 u103 103) u127 127),Z4005,(R (R u12 Z571 12) u28 28)⟩,⟨Z1124,Z2748,Z1124,Z1124⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u63 Z3230 63),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨(R u121 Z2102 121),Z3670,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2141 u58 58),Z3713,(R u65 Z21 65)⟩,⟨Z631,(R Z2458 u64 64),Z4012,Z631⟩,⟨(R u7 Z1149 7),Z2771,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1728,(R u124 Z3302 124),Z1728,Z1728⟩⟩,⟨⟨Z290,Z2228,Z3778,Z290⟩,⟨Z758,(R u121 Z2532 121),Z4138,Z758⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z2853 u103 103) u120 120) u127 127),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z1799,Z3386,Z1799,Z1799⟩⟩,⟨⟨(R u65 Z418 65),(R u37 Z2281 37),Z3854,(R u65 Z418 65)⟩,⟨(R u65 Z856 65),Z2619,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1469 u30 30),(R u121 Z2942 121),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u101 Z1892 101),Z3512,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z2348,Z3886,(R (R Z487 u76 76) u90 90)⟩,⟨Z1028,(R (R Z2696 u84 84) u120 120),Z1028,Z1028⟩,⟨(R u32 Z1555 32),(R u121 Z3138 121),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2048,Z3620,Z2048,Z2048⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2167 u122 122),Z3719,(R u65 Z63 65)⟩,⟨Z679,(R Z2482 u110 110),Z4105,Z679⟩,⟨(R u71 Z1169 71),Z2784,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1749,Z3324,Z1749,Z1749⟩⟩,⟨⟨(R u71 Z321 71),(R u12 Z2238 12),Z3784,(R u71 Z321 71)⟩,⟨(R u32 (R u12 Z770 12) 32),(R (R Z2563 u18 18) u58 58),(R (R Z4143 u56 56) u120 120),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u57 Z2920 57),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1818,Z3425,Z1818,Z1818⟩⟩,⟨⟨Z440,(R u101 Z2316 101),Z3873,Z440⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2642 u123 123),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1494,(R u63 (R u57 Z3011 57) 63),Z1494,Z1494⟩,⟨(R u37 Z1907 37),Z3564,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u91 Z535 91),(R u63 Z2388 63),Z3972,(R u91 Z535 91)⟩,⟨Z1056,(R u101 Z2729 101),Z1056,Z1056⟩,⟨(R u63 (R u32 Z1563 32) 63),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u57 Z2067 57),Z3654,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z2195,Z3746,(R u20 (R u12 Z155 12) 20)⟩,⟨(R Z704 u110 110),(R u57 Z2490 57),Z4109,(R Z704 u110 110)⟩,⟨(R u71 Z1175 71),Z2797,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1755,Z3333,Z1755,Z1755⟩⟩,⟨⟨Z360,(R u124 Z2252 124),Z3816,Z360⟩,⟨(R u32 (R u12 Z777 12) 32),Z2579,(R (R Z4149 u56 56) u120 120),(R u32 (R u12 Z777 12) 32)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R u57 Z2924 57),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z1856,Z3437,Z1856,Z1856⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z2333,Z3877,(R u26 (R u12 Z454 12) 26)⟩,⟨(R u91 Z958 91),Z2647,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1498,Z3105,Z1498,Z1498⟩,⟨(R u101 Z1934 101),Z3570,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z2409,(R (R Z3976 u56 56) u120 120),(R (R u12 Z567 12) u28 28)⟩,⟨Z1076,(R u101 Z2740 101),Z1076,Z1076⟩,⟨(R u32 Z1614 32),(R (R Z3207 u110 110) u122 122),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2093 121),Z3665,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨Z180,(R Z2221 u123 123),Z3762,Z180⟩,⟨(R u71 Z740 71),(R u121 Z2516 121),Z4133,(R u71 Z740 71)⟩,⟨(R u32 (R u20 Z1193 20) 32),Z2806,(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,⟨(R Z1761 u97 97),Z3375,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u71 Z370 71),(R u124 Z2263 124),Z3824,(R u71 Z370 71)⟩,⟨(R (R Z805 u76 76) u96 96),Z2594,Z4156,(R (R Z805 u76 76) u96 96)⟩,⟨(R u92 (R u91 Z1372 91) 92),(R u57 Z2928 57),(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,⟨Z1869,Z3505,Z1869,Z1869⟩⟩,⟨⟨(R u26 Z459 26),Z2342,Z3881,(R u26 Z459 26)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u28 28),(R u124 Z2675 124),(R (R u20 (R Z991 u18 18) 20) u28 28),(R (R u20 (R Z991 u18 18) 20) u28 28)⟩,⟨Z1536,(R u57 Z3112 57),Z1536,Z1536⟩,⟨Z2022,Z3615,Z2022,Z2022⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z2434 u103 103) u127 127),Z4008,(R (R u12 Z572 12) u28 28)⟩,⟨Z1125,Z2753,Z1125,Z1125⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u63 Z3231 63),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R u121 Z2106 121),Z3689,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2152,Z3715,(R u65 Z22 65)⟩,⟨Z635,(R Z2460 u64 64),(R (R Z4013 u56 56) u120 120),Z635⟩,⟨(R u71 Z1163 71),Z2773,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1729,(R (R (R Z3314 u96 96) u120 120) u127 127),Z1729,Z1729⟩⟩,⟨⟨Z293,(R u12 Z2230 12),Z3780,Z293⟩,⟨(R u32 Z761 32),(R Z2537 u97 97),Z4140,(R u32 Z761 32)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z2856 u103 103) u120 120) u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3388,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z424 65),(R u37 Z2285 37),Z3861,(R u65 Z424 65)⟩,⟨Z859,Z2623,Z859,Z859⟩,⟨(R Z1470 u30 30),(R u121 Z2944 121),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u101 Z1901 101),Z3515,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z2351,Z3961,(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1046 u5 5),Z2700,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u32 Z1556 32),(R u121 Z3149 121),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2055,Z3635,Z2055,Z2055⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2168 u110 110) u122 122),Z3722,(R u65 Z68 65)⟩,⟨Z690,(R Z2483 u110 110),Z4106,Z690⟩,⟨(R u71 Z1171 71),Z2786,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1751,Z3325,Z1751,Z1751⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u12 Z2241 12),Z3787,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u32 Z772 32),(R (R Z2565 u18 18) u58 58),Z4145,(R u32 Z772 32)⟩,⟨(R u121 Z1279 121),(R u57 Z2921 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1842,Z3427,Z1842,Z1842⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R u101 Z2317 101),Z3874,(R u26 (R u12 Z443 12) 26)⟩,⟨Z917,(R Z2644 u123 123),Z917,Z917⟩,⟨Z1495,(R u57 Z3013 57),Z1495,Z1495⟩,⟨(R u37 Z1911 37),Z3566,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u91 Z538 91),(R u63 Z2394 63),Z3973,(R u91 Z538 91)⟩,⟨Z1058,(R u101 Z2732 101),Z1058,Z1058⟩,⟨(R u91 Z1590 91),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2070 57),Z3658,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z2217 u123 123),Z3756,(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z720 7),(R u57 Z2493 57),(R (R Z4110 u56 56) u120 120),(R u7 Z720 7)⟩,⟨Z1177,Z2798,Z1177,Z1177⟩,⟨Z1756,Z3335,Z1756,Z1756⟩⟩,⟨⟨(R u71 Z366 71),(R u124 Z2255 124),Z3817,(R u71 Z366 71)⟩,⟨(R u32 Z778 32),Z2580,Z4151,(R u32 Z778 32)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u57 Z2925 57),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z1865,Z3439,Z1865,Z1865⟩⟩,⟨⟨(R u12 Z455 12),Z2335,Z3878,(R u12 Z455 12)⟩,⟨(R u91 Z961 91),(R u20 Z2651 20),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1499,(R u63 (R u57 Z3106 57) 63),Z1499,Z1499⟩,⟨(R u101 Z1937 101),Z3589,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z2415,Z3978,(R (R u12 Z569 12) u28 28)⟩,⟨Z1115,(R u101 Z2742 101),Z1115,Z1115⟩,⟨(R u32 (R (R Z1627 u28 28) u30 30) 32),(R (R Z3209 u110 110) u122 122),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u32 (R (R Z1627 u28 28) u30 30) 32)⟩,⟨(R u121 Z2096 121),Z3666,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z2223,Z3763,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z742 71),(R u121 Z2519 121),Z4134,(R u71 Z742 71)⟩,⟨(R u32 Z1196 32),(R u63 Z2817 63),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z1762 u97 97),Z3382,(R Z1762 u97 97),(R Z1762 u97 97)⟩⟩,⟨⟨Z386,(R u124 Z2266 124),Z3830,Z386⟩,⟨(R u65 Z840 65),Z2615,(R (R Z4158 u56 56) u120 120),(R u65 Z840 65)⟩,⟨(R u92 (R u91 Z1373 91) 92),(R (R u57 Z2929 57) u58 58),(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨Z1870,Z3508,Z1870,Z1870⟩⟩,⟨⟨(R u26 Z460 26),Z2343,Z3882,(R u26 Z460 26)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z2676,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1546,(R u63 (R u57 Z3118 57) 63),Z1546,Z1546⟩,⟨Z2029,Z3616,Z2029,Z2029⟩⟩,⟨⟨(R Z620 u5 5),Z2435,Z4009,(R Z620 u5 5)⟩,⟨Z1126,Z2758,Z1126,Z1126⟩,⟨Z1712,(R (R u63 Z3232 63) u64 64),Z1712,Z1712⟩,⟨Z2117,Z3696,Z2117,Z2117⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2164 u110 110) u122 122),Z3716,(R u65 Z31 65)⟩,⟨(R Z647 u69 69),(R Z2461 u64 64),Z4015,(R Z647 u69 69)⟩,⟨(R u71 Z1165 71),(R Z2776 u56 56),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1732,Z3321,Z1732,Z1732⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u12 Z2232 12),Z3782,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u32 (R u12 Z764 12) 32),Z2541,Z4141,(R u32 (R u12 Z764 12) 32)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z2857 u103 103) u120 120) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3390,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z431 65),(R u37 Z2291 37),Z3866,(R u65 Z431 65)⟩,⟨Z897,Z2630,Z897,Z897⟩,⟨(R Z1472 u30 30),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3519,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z493,Z2382,Z3968,Z493⟩,⟨Z1051,(R u37 Z2703 37),Z1051,Z1051⟩,⟨(R u63 (R u32 Z1557 32) 63),(R u121 Z3150 121),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2060 u103 103) u120 120),Z3652,(R (R Z2060 u103 103) u120 120),(R (R Z2060 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2169 u110 110) u122 122),Z3724,(R u65 Z70 65)⟩,⟨Z695,(R Z2484 u110 110),Z4107,Z695⟩,⟨(R u71 Z1172 71),Z2788,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1752,Z3327,Z1752,Z1752⟩⟩,⟨⟨(R u7 Z340 7),Z2250,Z3791,(R u7 Z340 7)⟩,⟨(R u32 Z774 32),(R (R Z2567 u18 18) u58 58),Z4147,(R u32 Z774 32)⟩,⟨(R u121 Z1280 121),(R u57 Z2922 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1843,Z3433,Z1843,Z1843⟩⟩,⟨⟨(R u26 Z450 26),(R Z2325 u110 110),Z3875,(R u26 Z450 26)⟩,⟨(R u20 Z924 20),(R Z2645 u123 123),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1496,(R u124 (R u92 Z3098 92) 124),Z1496,Z1496⟩,⟨(R u37 Z1913 37),Z3568,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R u63 Z2401 63),Z3974,(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1072 u69 69),(R u101 Z2736 101),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u91 Z1591 91),(R (R Z3205 u110 110) u122 122),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2074 57),Z3660,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z2219 u123 123),Z3757,(R u20 Z160 20)⟩,⟨(R u7 Z725 7),(R u57 Z2497 57),Z4112,(R u7 Z725 7)⟩,⟨Z1182,Z2799,Z1182,Z1182⟩,⟨(R Z1759 u97 97),Z3337,(R Z1759 u97 97),(R Z1759 u97 97)⟩⟩,⟨⟨(R u71 Z367 71),(R u124 Z2257 124),Z3820,(R u71 Z367 71)⟩,⟨Z788,(R Z2588 u122 122),Z4153,Z788⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R u57 Z2926 57),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z1866,Z3443,Z1866,Z1866⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z2339,Z3879,(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R Z966 u67 67) u84 84),(R u20 Z2657 20),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1534,(R u57 Z3110 57),Z1534,Z1534⟩,⟨(R u101 Z1938 101),Z3613,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z2432 u103 103) u127 127),Z4001,(R (R u12 Z570 12) u28 28)⟩,⟨Z1123,(R u101 Z2745 101),Z1123,Z1123⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z3210 u110 110) u122 122),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩,⟨(R u121 Z2100 121),Z3668,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z2224,Z3764,(R Z272 u5 5)⟩,⟨(R u71 Z745 71),(R u121 Z2523 121),Z4135,(R u71 Z745 71)⟩,⟨(R u32 (R u20 Z1199 20) 32),(R u63 Z2824 63),(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,⟨Z1765,Z3384,Z1765,Z1765⟩⟩,⟨⟨(R u1 Z404 1),Z2276,Z3833,(R u1 Z404 1)⟩,⟨(R u65 Z847 65),Z2616,Z4160,(R u65 Z847 65)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R u121 Z2940 121),(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3509,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z473,Z2345,Z3883,Z473⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R u124 Z2681 124),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R (R Z1547 u90 90) u96 96),(R u121 Z3136 121),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R Z2034 u39 39) u56 56),Z3617,(R (R Z2034 u39 39) u56 56),(R (R Z2034 u39 39) u56 56)⟩⟩,⟨⟨(R Z621 u5 5),Z2437,Z4010,(R Z621 u5 5)⟩,⟨Z1127,Z2762,Z1127,Z1127⟩,⟨Z1724,(R (R u63 Z3233 63) u64 64),Z1724,Z1724⟩,⟨Z2135,Z3708,Z2135,Z2135⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p820101 ok820101)
