import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2443123 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117660629778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 119311441649815) (lf 138555110064352)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465886920854) (lf 9298167940976811278492) (lf 3162443)) (node (lf 720660063086346376) (lf 35738356228145) (lf 16712016103) (lf 12080701492)) (node (lf 15235063971) (lf 1679555) (lf 1076488969238724782) (lf 109962706092076))) (node (node (node (lf 11074084997) (lf 16107724912) (lf 11074084997) (lf 11074084997)) (lf 4228243499) (lf 119311441666201) (lf 3383707)) (node (node (lf 99516071190675) (lf 16107159664) (lf 99516071190675) (lf 99516071190675)) (lf 172627285327898) (lf 1585320401323032608) (lf 3440993)) (node (lf 981886983952621714) (lf 581699) (lf 15906726115) (lf 15436144742)) (node (lf 99517413499043) (lf 14832738501) (lf 1859795) (lf 12080242740))) (node (node (node (lf 40133852274697) (lf 13422805064) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446957) (lf 14967087323) (lf 3391773)) (node (lf 7822230220957885309074) (lf 106115557138605) (lf 1603340847750348836) (lf 3457393)) (node (lf 12819112095) (lf 125908377215173) (lf 62129722662989) (lf 13892780056)) (node (lf 12282355879) (lf 62128917192721) (lf 16980599019) (lf 12214460470))) (node (node (node (lf 95118293049477) (lf 117661971955796) (lf 95118293049477) (lf 95118293049477)) (lf 169328549208084) (lf 68725718556749) (lf 3277119)) (node (lf 1253401) (lf 35738356211759) (lf 1908841) (lf 3441021)) (node (lf 53330676293657) (lf 1646665) (lf 139104396091565) (lf 13087506460)) (node (lf 127554490237064) (lf 1744981) (lf 16980484285) (lf 13893058618)))) (node (node (node (node (lf 1597573) (lf 131954281152576) (lf 1597573) (lf 1597573)) (lf 11068532859376786243596) (lf 999917878962176150) (lf 3187075)) (node (node (lf 10403111059) (lf 15033417824) (lf 10403111059) (lf 10403111059)) (lf 35737953558553) (lf 69825498701911) (lf 3178833)) (node (lf 1269787) (lf 1441187619047669792) (lf 16175145189) (lf 12483354682)) (node (lf 1017906985415508131) (lf 1925315) (lf 13577312605488510992464) (lf 125355869110316))) (node (node (node (lf 13221601413) (lf 16913031292) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 136903762026697) (lf 3195149)) (node (lf 117110136283283) (lf 1126004373065261226) (lf 15504023779) (lf 3539297)) (node (lf 121506572230805) (lf 1859779) (lf 16846282987) (lf 16912539772)) (node (lf 11611185285) (lf 663631) (lf 991319) (lf 123157382692916))) (node (node (node (lf 13490004101) (lf 14362992726) (lf 13490004101) (lf 13490004101)) (lf 12953460911) (lf 14967070875) (lf 3391789)) (node (lf 47832447000599) (lf 139101174472861) (lf 1044961022799544484) (lf 3252619)) (node (lf 12819095703) (lf 125907840311429) (lf 68726792429645) (lf 125354526933016)) (node (lf 127005875364007) (lf 132505178579145) (lf 16846119099) (lf 123157516910646))) (node (node (node (lf 1433745) (lf 131955623329876) (lf 1433745) (lf 1433745)) (lf 103915996881045) (lf 123709890978005) (lf 3473729)) (node (lf 31338296188937) (lf 69823350956063) (lf 62129454243913) (lf 3359103)) (node (lf 106113677910169) (lf 12101424440460528091144) (lf 139104127393965) (lf 123155772080156)) (node (lf 58827026571307) (lf 186922681532436) (lf 69826438225983) (lf 125356808634426)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (lf 130303739076749) (lf 123709622509781) (lf 3260675)) (node (node (lf 29138736029715) (lf 138553766936676) (lf 29138736029715) (lf 29138736029715)) (lf 66524816023605) (lf 123710025195735) (lf 3490133)) (node (lf 10404368998033204142098) (lf 106115691421873) (lf 136905372803273) (lf 13422878792)) (node (lf 55528894275619) (lf 5436448837) (lf 13577312604388730732592) (lf 138550008840236))) (node (node (node (lf 73735) (lf 116561655005256) (lf 73735) (lf 73735)) (lf 12819226791) (lf 136904298930329) (lf 3260687)) (node (lf 117108257235077) (lf 106115557187765) (lf 15504007331) (lf 3457381)) (node (lf 8117414155484147122316) (lf 55531042054213) (lf 1941613) (lf 94568200896536)) (node (lf 15369281669) (lf 1695943) (lf 1040439) (lf 136351522422836))) (node (node (node (lf 7379382255801213173892) (lf 15436734566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16174686381) (lf 1810525) (lf 3391797)) (node (lf 118208171548823) (lf 139100905906333) (lf 7449927751) (lf 3473785)) (node (lf 35736342749209) (lf 8412670172895966150788) (lf 139104396091627) (lf 138548666662936)) (node (lf 15637733541) (lf 8855446076609906966672) (lf 25502392428) (lf 136351656640566))) (node (node (node (lf 5435957261) (lf 123159664394326) (lf 5435957261) (lf 5435957261)) (lf 103366241058964) (lf 123709890928845) (lf 3195205)) (node (lf 10330428900450345598984) (lf 106115691405471) (lf 66528037642313) (lf 3473791)) (node (lf 106113677861009) (lf 119310502125705) (lf 62129856929895) (lf 136349911810076)) (node (lf 102816082665643) (lf 119311307415701) (lf 16980582593) (lf 138550948364346)))) (node (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (lf 8707709974640019669132) (lf 123709622509769) (lf 3449251)) (node (node (lf 29138736029701) (lf 138553901154406) (lf 29138736029701) (lf 29138736029701)) (lf 1531963) (lf 1843297) (lf 3277149)) (node (lf 120409073885339) (lf 12953559217) (lf 9150666052579048063176) (lf 14362001415)) (node (lf 10773348923200854310916) (lf 7315628109) (lf 16175177905) (lf 105565196386356))) (node (node (node (lf 1237127) (lf 126457259802696) (lf 1237127) (lf 1237127)) (lf 35737416622125) (lf 9150593986187843141784) (lf 3473689)) (node (lf 117110136348821) (lf 139100906021045) (lf 59930430971973) (lf 3457387)) (node (lf 6375596055) (lf 97926681079912863791333380) (lf 68726792478821) (lf 105563317338136)) (node (lf 125906229436549) (lf 62128917192781) (lf 2039929) (lf 105565330604086))) (node (node (node (lf 9887797112474236461060) (lf 16912449615) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16174686353) (lf 53332555767885) (lf 3522869)) (node (lf 118209782145171) (lf 35738356244535) (lf 1071984270166999206) (lf 3219847)) (node (lf 53328528777241) (lf 127008023060679) (lf 139104396091621) (lf 100066027552796)) (node (lf 15637717129) (lf 14698602707) (lf 16980599021) (lf 12482797626))) (node (node (node (lf 10805715081) (lf 136353804124246) (lf 10805715081) (lf 10805715081)) (lf 12752183462) (lf 121510330736797) (lf 3408201)) (node (lf 119307280507029) (lf 105015911309471) (lf 136905372803303) (lf 10201653272)) (node (lf 1335331) (lf 8560226109437932765320) (lf 69826572574767) (lf 100067101294636)) (node (lf 129205167022243) (lf 990909030104334484) (lf 16712081633) (lf 109964048269376))))) (node (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 59926403964965) (lf 118211661586583) (lf 138554573062336)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 35737953558581) (lf 1826911) (lf 3195211)) (node (lf 972865490711134356) (lf 35737953509409) (lf 15638257865) (lf 12214255623)) (node (lf 11476983971) (lf 1794253) (lf 1974385) (lf 116559775957036))) (node (node (node (lf 13221568645) (lf 16643981379) (lf 13221568645) (lf 13221568645)) (lf 11879702699) (lf 136903762043033) (lf 3178761)) (node (node (lf 117108257235091) (lf 138555109113976) (lf 117108257235091) (lf 117108257235091)) (lf 105016045559979) (lf 15101321437) (lf 3473761)) (node (lf 1286173) (lf 1614019) (lf 16846266603) (lf 16107233392)) (node (lf 125905692565667) (lf 15906480325) (lf 16779067602) (lf 13893009460))) (node (node (node (lf 9740205138888510980100) (lf 14227767375) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62125695672337) (lf 16846135515) (lf 3440925)) (node (lf 7822230218758660702340) (lf 106115557138589) (lf 13134568226422339960868) (lf 3482023)) (node (lf 10671579287) (lf 125907571875973) (lf 62129722662957) (lf 116558433779736)) (node (lf 15503581351) (lf 101553901283135817486237712) (lf 16980599003) (lf 13893025846))) (node (node (node (lf 112711552966797) (lf 123159530176596) (lf 112711552966797) (lf 112711552966797)) (lf 1387139475112755220) (lf 68725718556701) (lf 3375425)) (node (lf 18143619751945) (lf 35738356211743) (lf 62129454243941) (lf 3473789)) (node (lf 53330676293649) (lf 57729796874309) (lf 139104127590605) (lf 109961632350236)) (node (lf 127555161342088) (lf 51132995510293) (lf 16980353213) (lf 116560715481146)))) (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 130304007577771) (lf 972895731106496662) (lf 3195139)) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (lf 66524816023607) (lf 53332690001951) (lf 3391829)) (node (lf 32437673631771) (lf 1441187619047604256) (lf 136904835899593) (lf 12885426183)) (node (lf 1351717) (lf 1925339) (lf 13577312605488510992432) (lf 126455380754476))) (node (node (node (lf 11074183301) (lf 1032259) (lf 11074183301) (lf 11074183301)) (lf 11745452199) (lf 136903762026649) (lf 3162383)) (node (lf 99516339658901) (lf 1126004373065261210) (lf 15772459235) (lf 3375461)) (node (lf 6936696433977169445004) (lf 1613893) (lf 16040943787) (lf 1032199)) (node (lf 15369347237) (lf 647239) (lf 991287) (lf 125356405981236))) (node (node (node (lf 10268844169) (lf 15034081376) (lf 10268844169) (lf 10268844169)) (lf 16174686383) (lf 14698569883) (lf 3457325)) (node (lf 100615582834835) (lf 103915996946589) (lf 1062975421309026468) (lf 3408249)) (node (lf 14966579351) (lf 125908377182341) (lf 68726792429613) (lf 126454038577176)) (node (lf 8486322024707295297670) (lf 132506252353737) (lf 1135045110511911098) (lf 125356540198966))) (node (node (node (lf 1302663) (lf 136353669906516) (lf 1302663) (lf 1302663)) (lf 12617949348) (lf 139103053766869) (lf 3506497)) (node (lf 10330320810210796666888) (lf 96114251522628260181950494) (lf 66528037642341) (lf 3383707)) (node (lf 106113677893785) (lf 12101532530700077023240) (lf 9298240007368016167116) (lf 125354795368476)) (node (lf 32438613270563) (lf 1531274456545656852) (lf 1720444884026638398) (lf 126456320278586)))) (node (node (node (node (lf 1597603) (lf 14227767363) (lf 1597603) (lf 1597603)) (lf 6936768500368374268044) (lf 119311441764553) (lf 3285391)) (node (node (lf 46730922074131) (lf 15301853284) (lf 46730922074131) (lf 46730922074131)) (lf 66524279119897) (lf 123710025195679) (lf 3539285)) (node (lf 87421711769747) (lf 12953575613) (lf 16712081641) (lf 1695879)) (node (lf 29140078338053) (lf 6241787981) (lf 16175194349) (lf 11543756844))) (node (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (lf 16040452263) (lf 136903761928345) (lf 3326223)) (node (lf 117110136316053) (lf 106115557187757) (lf 15772442787) (lf 3506533)) (node (lf 8117414157133615890572) (lf 55530236715013) (lf 62129722712165) (lf 98966247473176)) (node (lf 99517413499013) (lf 1827023) (lf 843863) (lf 138550545711156))) (node (node (node (lf 24740957921293) (lf 16107823216) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766673) (lf 53332555817045) (lf 3424565)) (node (lf 118209782161559) (lf 9298023808194401697964) (lf 128108608413863) (lf 3506553)) (node (lf 53328528793625) (lf 1630279) (lf 139104127639781) (lf 10201579544)) (node (lf 15637815463) (lf 14430150867) (lf 25502392412) (lf 138550679928886))) (node (node (node (lf 3288473609) (lf 125358687682646) (lf 3288473609) (lf 3288473609)) (lf 103366241058964) (lf 139103322218709) (lf 3227975)) (node (lf 10330428900450345582600) (lf 106115691372719) (lf 136904835916005) (lf 3506559)) (node (lf 123705863905425) (lf 128106595147913) (lf 69826572574827) (lf 138548935098396)) (node (lf 102815948431523) (lf 990910679573217476) (lf 16980517089) (lf 12483280954)))) (node (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 136904298930391) (lf 3482023)) (node (node (lf 46730922074117) (lf 15436071014) (lf 46730922074117) (lf 46730922074117)) (lf 34638576050203) (lf 1585320401457348688) (lf 3342687)) (node (lf 120409073901723) (lf 12953460897) (lf 7315742763) (lf 14362402902)) (node (lf 11611185315) (lf 14027432133) (lf 8892402629997261095088) (lf 12080144436))) (node (node (node (lf 1368199) (lf 131954818023496) (lf 1368199) (lf 1368199)) (lf 62125695688749) (lf 1794139) (lf 3490073)) (node (lf 117110136283269) (lf 103916399599773) (lf 1603340847951945796) (lf 3285391)) (node (lf 6375858207) (lf 117111747322053) (lf 59930565189677) (lf 10201096216)) (node (lf 8412526040113556504708) (lf 62128917192777) (lf 206716307046456) (lf 12214362166))) (node (node (node (lf 9887797121270329483268) (lf 16913129596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 68725987057749) (lf 3211577)) (node (lf 118209782210711) (lf 35738356244527) (lf 1044962122311188646) (lf 3375485)) (node (lf 53330676293661) (lf 7896134315035445444742) (lf 132507057823949) (lf 102265050841116)) (node (lf 96768164659336) (lf 14430134419) (lf 16980599005) (lf 13087752250))) (node (node (node (lf 11879456905) (lf 138552827412566) (lf 11879456905) (lf 11879456905)) (lf 12752183446) (lf 139103053717661) (lf 3424585)) (node (lf 119307280507017) (lf 864796144299262110) (lf 132506789404873) (lf 10470088732)) (node (lf 2885984291) (lf 8560262138234951729288) (lf 132507192090855) (lf 102266124582956)) (node (lf 1053937981860438178) (lf 990910679573102740) (lf 16712081601) (lf 12885549120))))) (node (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 59926672416781) (lf 122609976533143) (lf 136355549806784)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (lf 31339772813337) (lf 53332690034775) (lf 3244363)) (node (lf 972861642219094152) (lf 11806208975238511067168) (lf 136905372803301) (lf 12214919222)) (node (lf 15235080355) (lf 1925325) (lf 62129856913457) (lf 117659287601196))) (node (node (node (lf 10000375941) (lf 16644595832) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 123709622493385) (lf 3211529)) (node (node (lf 99516339626131) (lf 16644030584) (lf 99516339626131) (lf 99516339626131)) (lf 138001528627387) (lf 15101321377) (lf 3490145)) (node (lf 10478164982626875818004) (lf 1630403) (lf 15906726059) (lf 16643981319)) (node (lf 125906229436579) (lf 13758931085) (lf 1040505) (lf 116560312827956))) (node (node (node (lf 9731907717) (lf 14228774996) (lf 9731907717) (lf 9731907717)) (lf 62126769446929) (lf 14832853147) (lf 3522845)) (node (lf 7822230220957885309060) (lf 139101174472885) (lf 1062977070778040516) (lf 3506545)) (node (lf 12819095707) (lf 125908377247941) (lf 68727060930637) (lf 117657945423896)) (node (lf 15503646887) (lf 101553901350691461298487312) (lf 16980598971) (lf 116560447045686))) (node (node (node (lf 9961593105864873607174) (lf 125358553464916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 169328347742228) (lf 105180088500219139439820828) (lf 3408193)) (node (lf 31338296188949) (lf 69823350956087) (lf 66527500755045) (lf 3506557)) (node (lf 88521357631641) (lf 44535120437257) (lf 139104127590573) (lf 116558702215196)) (node (lf 127555161325704) (lf 186923151433796) (lf 1139548160517701820) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 138551351017536) (lf 1335431) (lf 1335431)) (lf 130303739125901) (lf 999917878962077846) (lf 3227907)) (node (node (lf 945840594210685075) (lf 131956697071716) (lf 945840594210685075) (lf 945840594210685075)) (lf 66524279136281) (lf 69825498701855) (lf 3424597)) (node (lf 32437539397651) (lf 11806208975238511067168) (lf 16712016101) (lf 12886007872)) (node (lf 29140078338083) (lf 1053962173398220994) (lf 13577312605488510795824) (lf 131952938975276))) (node (node (node (lf 13221666949) (lf 1597566) (lf 13221666949) (lf 13221666949)) (lf 12819226795) (lf 136904298930377) (lf 3211535)) (node (lf 117108525703317) (lf 1126003273486385306) (lf 15369789603) (lf 3391845)) (node (lf 8117414157133615939732) (lf 46734412161093) (lf 16846250155) (lf 1106046)) (node (lf 12148056197) (lf 778319) (lf 1040487) (lf 126455917625396))) (node (node (node (lf 13490069641) (lf 15302516836) (lf 13490069641) (lf 13490069641)) (lf 12953460909) (lf 16846119067) (lf 3522861)) (node (lf 118207768879251) (lf 139100905971885) (lf 1062977070777794724) (lf 3424633)) (node (lf 14966841503) (lf 7822338331541218279556) (lf 68726792233005) (lf 131951596797976)) (node (lf 11879637157) (lf 123709085524113) (lf 2072701) (lf 126456051843126))) (node (node (node (lf 1433735) (lf 138552693194836) (lf 1433735) (lf 1433735)) (lf 12617949332) (lf 121510733455517) (lf 3522881)) (node (lf 10330428900450345598996) (lf 106115691405495) (lf 62129454227529) (lf 3408255)) (node (lf 106113677893777) (lf 12101532530700077006856) (lf 9298240007368015970476) (lf 126454307012636)) (node (lf 58827831877675) (lf 1531274456545656852) (lf 16980582641) (lf 131953878499386)))) (node (node (node (node (lf 873787397950718084) (lf 14228676692) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707655931444491223180) (lf 136903762043093) (lf 3350935)) (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023577) (lf 123710025162911) (lf 3359063)) (node (lf 102815008792731) (lf 12953575601) (lf 16175145161) (lf 14227767303)) (node (lf 55528894341157) (lf 5436448781) (lf 132507192107185) (lf 100067638165556))) (node (node (node (lf 581639) (lf 123158724870216) (lf 581639) (lf 581639)) (lf 16040583343) (lf 8265118743802991411352) (lf 3408153)) (node (lf 99516339626117) (lf 103916399665325) (lf 8634112179769926238370) (lf 3539301)) (node (lf 2214846487) (lf 55531042086981) (lf 68727060930667) (lf 100065759117336)) (node (lf 125906229502117) (lf 1958095) (lf 843831) (lf 12080627764))) (node (node (node (lf 24740957888517) (lf 16643981391) (lf 24740957888517) (lf 24740957888517)) (lf 12953460881) (lf 68725987057755) (lf 3473717)) (node (lf 100615985488019) (lf 9298023808194401632412) (lf 131407143526599) (lf 3539321)) (node (lf 53330676293663) (lf 56630687899719) (lf 130307900350637) (lf 94568469331996)) (node (lf 15637733513) (lf 14698586323) (lf 208915598770268) (lf 12214845494))) (node (node (node (lf 5435957257) (lf 126458199326806) (lf 5435957257) (lf 5435957257)) (lf 1499191) (lf 123709890928797) (lf 3342663)) (node (lf 88520954929301) (lf 106115691372703) (lf 128108608659657) (lf 3539327)) (node (lf 8265006124671624773776) (lf 128106595131529) (lf 62129856929839) (lf 10470015004)) (node (lf 129204227498147) (lf 990910679573217428) (lf 16980517057) (lf 12885450816)))) (node (node (node (node (lf 4630814725) (lf 15302418532) (lf 4630814725) (lf 4630814725)) (lf 3288719403) (lf 123709622509721) (lf 3514795)) (node (node (lf 46732801155093) (lf 136355548954736) (lf 46732801155093) (lf 46732801155093)) (lf 172627486793770) (lf 1585320401457348640) (lf 3375457)) (node (lf 981871590655615122) (lf 869299194305052832) (lf 1630363545496281130) (lf 15033491552)) (node (lf 12148056227) (lf 14832771277) (lf 2056419) (lf 13087703092))) (node (node (node (lf 1630343) (lf 136352864600136) (lf 1630343) (lf 1630343)) (lf 62126769446959) (lf 6241869851) (lf 3522841)) (node (lf 6641530511650192507012) (lf 139100906021037) (lf 1603340847951945764) (lf 3408241)) (node (lf 10805829787) (lf 125907840344261) (lf 68726792478765) (lf 13087473688)) (node (lf 12282290339) (lf 53331750363153) (lf 16712016089) (lf 13087719478))) (node (node (node (lf 86321394720901) (lf 1032271) (lf 86321394720901) (lf 86321394720901)) (lf 31339638464533) (lf 53332555767837) (lf 3359035)) (node (lf 6715326495144419672198) (lf 35738356244511) (lf 1071984270166769830) (lf 3391869)) (node (lf 35736342700049) (lf 8486430125394151096454) (lf 132507057823917) (lf 105563585773596)) (node (lf 127555161342116) (lf 14698569875) (lf 16980598973) (lf 109963645616186))) (node (node (node (lf 14026940553) (lf 14362329174) (lf 14026940553) (lf 14026940553)) (lf 12282282134) (lf 139103053652125) (lf 3457353)) (node (lf 88520954912905) (lf 864796144030826654) (lf 16175145191) (lf 11543830572)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 132507192058031) (lf 105564659515436)) (node (lf 1053944579064430763) (lf 1761367) (lf 16711950529) (lf 13893107776))))) (node (node (node (node (node (lf 1335429) (lf 126456722931776) (lf 1335429) (lf 1335429)) (lf 11068532859376786292772) (lf 999917878962176198) (lf 3162371)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (lf 66524279136309) (lf 69825498701915) (lf 3260747)) (node (lf 972865490711134344) (lf 1441187619047669808) (lf 132506789388489) (lf 12482723847)) (node (lf 15235113123) (lf 1794243) (lf 62129856716849) (lf 123156845821996))) (node (node (node (lf 11074117765) (lf 16912449603) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 136904298930389) (lf 3178765)) (node (node (lf 117108525670547) (lf 16912466044) (lf 117108525670547) (lf 117108525670547)) (lf 855787295844155546) (lf 8302034753247350751392) (lf 3514795)) (node (lf 10478164982626875768844) (lf 1728707) (lf 16040943843) (lf 16644104312)) (node (lf 12148121765) (lf 15906611405) (lf 991335) (lf 117659824472116))) (node (node (node (lf 10268778629) (lf 14362001487) (lf 10268778629) (lf 10268778629)) (lf 11879702701) (lf 16846151899) (lf 3178789)) (node (lf 1237015) (lf 106115557073053) (lf 1062977070778040484) (lf 3539313)) (node (lf 14966579355) (lf 117111747289221) (lf 68727060930605) (lf 123155503644696)) (node (lf 127005875298467) (lf 123709085556937) (lf 16846250171) (lf 117659958689846))) (node (node (node (lf 1302673) (lf 126458065109076) (lf 1302673) (lf 1302673)) (lf 1387139475112755220) (lf 105181121517887267174711324) (lf 3440961)) (node (lf 31337759285257) (lf 69823350956079) (lf 57731273498697) (lf 3539325)) (node (lf 123705863954589) (lf 12101532530700077023300) (lf 130307497500845) (lf 117658213859356)) (node (lf 1400875) (lf 186923151433748) (lf 8523604031) (lf 123157785346106)))) (node (node (node (node (lf 1335443) (lf 12885934144) (lf 1335443) (lf 1335443)) (lf 130304812916909) (lf 999917328870719638) (lf 3252619)) (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (lf 35737953542169) (lf 105785658223678075989245982) (lf 3473749)) (node (lf 50031738724379) (lf 1441187618644951072) (lf 15638241481) (lf 1597575)) (node (lf 55528357404707) (lf 1679437) (lf 13577312605488242360368) (lf 136350985551916))) (node (node (node (lf 13221798021) (lf 13893173320) (lf 13221798021) (lf 13221798021)) (lf 16040452267) (lf 123709622395033) (lf 3244303)) (node (lf 99516071190661) (lf 1126004372998013082) (lf 15772475619) (lf 3424613)) (node (lf 8117414157133615939724) (lf 55530505183301) (lf 9224444023324234498218) (lf 85772107743256)) (node (lf 15369412773) (lf 1712335) (lf 1040471) (lf 131953475846196))) (node (node (node (lf 13490135177) (lf 15435874383) (lf 13490135177) (lf 13490135177)) (lf 11879686289) (lf 9224371956933029675162) (lf 3375413)) (node (lf 100615985504407) (lf 139100905971869) (lf 1892455) (lf 3449251)) (node (lf 1318945) (lf 8412634141899923931268) (lf 132507057873125) (lf 136349643374616)) (node (lf 11208532105) (lf 132505178546321) (lf 208915598770268) (lf 131953610063926))) (node (node (node (lf 927837191354318982) (lf 14228111444) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148048020) (lf 139103053766813) (lf 3547567)) (node (lf 10330428896601853558792) (lf 106115691405487) (lf 66527500738633) (lf 3441023)) (node (lf 123705863938193) (lf 119310502125765) (lf 1957999) (lf 131951865233436)) (node (lf 58827831894059) (lf 119311307530437) (lf 16980582625) (lf 136351925076026)))) (node (node (node (node (lf 872488965) (lf 14362001475) (lf 872488965) (lf 872488965)) (lf 8707709976289488486540) (lf 119311441764505) (lf 3416479)) (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 11511308769138242404404) (lf 1008928926708908190) (lf 3178845)) (node (lf 102814874558611) (lf 12953575585) (lf 16712016073) (lf 14228185172)) (node (lf 55528357404677) (lf 6241755205) (lf 16175194289) (lf 102266661453876))) (node (node (node (lf 1122439) (lf 125357748158536) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 9150593986187843240088) (lf 3424537)) (node (lf 117108525670533) (lf 103916399665309) (lf 1876069) (lf 3359083)) (node (lf 4228112407) (lf 55531042021381) (lf 62129722712109) (lf 102264782405656)) (node (lf 125905692565637) (lf 1712209) (lf 712759) (lf 102266795671606))) (node (node (node (lf 42334217805837) (lf 16644694136) (lf 42334217805837) (lf 42334217805837)) (lf 16174817457) (lf 68725718605909) (lf 3506485)) (node (lf 118208171532435) (lf 1564735) (lf 1071984270166999238) (lf 3187075)) (node (lf 35736342732825) (lf 98531217821735768159698950) (lf 139104127639725) (lf 98966515908636)) (node (lf 15637815461) (lf 14295916691) (lf 208915598770268) (lf 105565599039546))) (node (node (node (lf 9731940489) (lf 131955757547606) (lf 9731940489) (lf 9731940489)) (lf 104465886920854) (lf 139103053717709) (lf 3375433)) (node (lf 84122774184073) (lf 105015911309487) (lf 15638257893) (lf 10200743943)) (node (lf 8265006124671624741008) (lf 8560262142083443769540) (lf 69826572574823) (lf 98967589650476)) (node (lf 129205167038635) (lf 972894631594852500) (lf 16980385985) (lf 13087801408)))) (node (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 136903762043081) (lf 3547567)) (node (node (lf 46732801187861) (lf 138554572243056) (lf 46732801187861) (lf 46732801187861)) (lf 172627486793754) (lf 1585320401457250336) (lf 3408225)) (node (lf 981886983952629915) (lf 565315) (lf 16040960235) (lf 15301927012)) (node (lf 15369281699) (lf 15906513101) (lf 2056403) (lf 109963242962996))) (node (node (node (lf 1122313) (lf 138551887888456) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 6376087579) (lf 3277083)) (node (lf 7822122132367603810436) (lf 139100906021021) (lf 1603338648727093284) (lf 3441009)) (node (lf 10805829783) (lf 112713432342661) (lf 68727060930661) (lf 109961363914776)) (node (lf 15503515811) (lf 62127843385361) (lf 16712007896) (lf 109963377180726))) (node (node (node (lf 95118293082253) (lf 1695870) (lf 95118293082253) (lf 95118293082253)) (lf 169328549208100) (lf 68725987057693) (lf 3391803)) (node (lf 7895918115861830975622) (lf 69823350956091) (lf 1071983720075411622) (lf 3416479)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 139104396091597) (lf 10469531676)) (node (lf 1044931881714614408) (lf 8043744303020015894674) (lf 16980484317) (lf 12482895930))) (node (node (node (lf 11879587985) (lf 125359358771296) (lf 11879587985) (lf 11879587985)) (lf 104465886920854) (lf 8265136760400524181660) (lf 3490121)) (node (lf 119307280490633) (lf 1581121) (lf 136904835915977) (lf 12080021511)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 1080995317913600174) (lf 13087637548)) (node (lf 1053944579064422562) (lf 1540282755446259734) (lf 16175079617) (lf 116561118134336))))))
set_option maxRecDepth 524288 in
private def p2443123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26842ce82c9024217d445084f1119217dc2dd88890d961b441dd86170c36194433e89e51126131c262818b074a098c047809d026605ac3a949e58b3a0cc41b3835313c92326416885f134214c42b1856911261e4c1988195119212ea090c4e1059216ac3ea8841105a170442f88af0b5221f450c85c50b8616ec36586170d1613dc4498331038a0fa413c827d011e0c5c06c812102590f263da83c90ee9286e069827a9433217c396882d0b86167c143829305221f543a9880f01a6259c13e827b038a0bd403781710096041c20e8421092e0d7420743c98b5221f42d385ab11361f541e482930ea6285e0e28a028793169c44d85a910fa027c416885f1342167413086990ca2195c27086170c3a1b2c34883e707d2117419588890792158c26243c989c2224c4e784eb108222841e4841906b20dda50ac0630262086408481e70541284e2b184c6942306f413c48c585261a6646285ba8d0f093410d46138d320dfc3098686941f167c19d841307e504860a18120941b16ec07686d30c771a9c31d4a0b86861322182c27d04f2031c16b80ed060a183c31b4a09916a07840ee822700f601ba4f6c4a909ee27b2503c9f50362281a502c28b052a2812503c1e1098e13241d18023069928163ea87531407034c13e4a0189520d6427a84da93ff13dc0ee49fd91aa0c1a4cfc99f0ba51a5637586948cc30bb41554631856209aa175c06505d618c435d8660917322e42e849fb836207824fbc59f13ed27e6254834109ea13224fbc3f30b82170c1a2838c93eb06c41a584c893e712441ec840693e3033c03749ef87aa0fca4f6c19f098d27ae29485a293d3092c037454f8a9e12ac26249e786b227960e284da93c712c40df84da93c316943ba49df838a13624eec32b07d11a0619d83f28c131824340837e93b70d7c281835a91c323842e849d98d9e1b824ebc35912f6168426d4147828e112424b416582ca01ba4eac09d04c1274e0e289d18b5a225a4e7c5bb09de169444949cd897e2326464825e939708cc11481e293931b844e3c6cf0d190fae30e869107d5271612689ac938700e406580cf002a01bc0de819b048e076a4dbc1f100de045417c82aa83e307c44db49c1868213124dfc5770b1126f61ac840e937706bc3a449b9895a131a341c68306fd268e16789a2936f0bdc15449b5859e09b24d9c68b05ae185c332830a93631a2c1f449af8b8a18024d6c19b03b526ae0f982ac935311ec1e983f485e3171445342ef85de0bc24d3c24700dd2696052826c934709b413580a5116926862e085c30719267e37486da933b116c250499b85da09ea4ccc5170b7d265e0e0806e932b23bc1f44993833e07824c8c4a90989263e0d089808c831b7c320498d9286099a4c5c4a9099126262ac84c6930f069c4c2c25103c9260e0e281e093030b34135497f84ce246e48d865092fb0284137497b86b2102a30cc6cd0c32199c187491b8c2e246a4bcc54b0ba125de160826a92eb082432585d092e71b0c3714971868213224b7c1bd04f9195632a86b092db0c8c192837a92d7098c46484be85e30bc403749698d621b0c347496783820bcc13f4965844e258e0a0806e92c309240e081e292bf067c264465584ca186c32a46458c3e1912325c6e30d86192a4aec2c51155256e124806e92b31af44abc6df0d5925560cf801492a7067413549518c2e1a7c250494f86fa0dec1cd8350929b0d6426d46498cca1b7c324493b815224ea4a5c2c504d92526050826c928f128448ec91d0d15236646c86ac928b25141268251101125163be82570f19250e45b86648927124c227494191821b2a49fc1ab0eed205640a8014927b1c5c422806e92770f5c04646af8d9e1aba3edc7db0e12005249cc6190d1a0fb249bc25703c524d63cc87b30be21ec2499c433084221e2498c4ad099124be032837f0c5a1b64341492d84f209f40a480de925716841f784c8925311d41fa492788e60fd2492c66b0d4b1a9c3524923885616fa490c49d123f1b7448ec6df0d3d246e332830e92330f4c205491791a61af248ac0a904d9244e2ee826a922306ac487c50d098d243622e815b09391ba637586e8921709ac13680a91169242636786cc920f0f5c2d14905895213dc26c49038286022406e49018912127247fc1a50372005247dc59d0b82170c47d48fd838a09e426d84dd095e08d42bf48fb8bb20e341a284c491f30f542d148f784c2196630f865891eb0f4c20348f38ca223c636f863491df237c32b48ed88c6174a475c46307cd188e03280430c561b5c31148e9817209c233ac05f043518ce33a861580ca185431948e788be1272472c19504bd238e12b81dc91c322ec37048df8c3a1a420ffc21b042e05fc0ff48dd82c2235a46dc8d50611236636f866491af0c242e988d58cca234e36f86dc91a306bc13748cb84fa232c0ed48cf83160772466c1810969232e06588b48c1f1b3c333460d8002183c30648c98caa231e36186b0918b1b2c30b865104c119b630f866c918711ac23b838c91831b7c34548bf80020dfc30686c90d0922f6047826e9177186432948b98dba1b7c36548b78dbe19420b7c1a704d5059e0b7816700dd22d60ce81ad002922ce27e81c503c522c619883e487130e2400a48af88de11f41c648ad86820fca455c26b04da0284057819d002922a614182890e65) (ReplayFast.packedGroup 6 0x217c4d084ef03b20d1444943058b5221f20ecc82d10be26842ce84e109e213bc45088930abe13120ebc3c3023f019434486d70c55027e502880f013e20b42e287f30e5a047c45288ab1346023c3ba85dd0bda17bc13588a11112069c45a845d02b61e4c04183e70482187434981d38cda0c2a08fc82d10be268404f81d71082074c08f889283a7158c0d78a14823f047c502880f03ae210404f872d105a28bc0c58a390ea6186411b85ab0faa07644d1877502ae0c140e989e68c3328e408f8a2f0316186451b89b0947b188432e829c946f075c420809f07c21cb4416827d134609bc0ed8083009202fa30cca390ea6047c517818b140a203c04f882d0e5a16ac3ea81c51346260444d87750f2613940ab8a371142090430c4a39823e28bc0c58a0503ae210404f872d105a013c13780a1015e005451c81db037e06f451dc89b0b6a1f5251cc9b1146b17140de827d04f2033c11382fa945f075c4208a2f09c2279a517c1d7108228bc51a88a0946f075c4208a358a2a279a519c1c504f1279e2d489e710f9186630c85ba945f027c2dd86cb0c2e1ab425e85430f262826166816e940b28143ea85f10b562292502c09f058a09b4416872d04d622d4041827d038a226c2f8895d8b4e22924a3c08304d9075e2ee81d71126027c492c1af04d5244e49284a083af075c27784ed114a17b445048f18bde2222455c5dd04d9075e04f81d70316244a307c3bb02c20db4186860f0cf5075e2ee833111e2185c34f81d7114a027c396882d134622ac2f885ed0bde1dd43a9880f114222240ab845d11970eec25042a1897e0a2e4b483e883b322f404f41d783ae027c416885f0e5a169c2d585a911361f5443e81c504fa09e406c80db1411047e416872d013e047c40782c512ba09b41358753116a0a3404187d504fa07141e4411f813e1cb4416829505161d4c3ea811f04de02bc05085a70b52005444d887d037e281208fc72d105a22ac4d185c50b86167c13488b5019609ec0468145023d075e198809f0e5a20b415088a5128e28bc162880f1466185c3658a3503b2075c0e88a37052a0a2c3a988cb0fa928de27085ba946b0cc4150894704de027a519c09f09c223c4342c18b04dd0dfe342837e9463055c1844a2f928e09b404f4947914a027c396882d128e22d40e8808304fa26c62d587d4928f229404f89470c2e1b2c13584e1013e0b1440785a70b5616a444d87d510fa071450285ba928f023c4d848f18d5a12fa150c09f0bba16f413682a104d51a2e4a388ae85430d8442f872d105a167c45a85010106226c1ae840b14390486478868a813f1ed409088a5013e0a843a9828f14490a8651787b50242229404f82a1105a217c396842306b628c444d85010c3717042ce84d709b617b430d4a31824222945178423143928be3da8121114a027c150885f0e5a20b42df85f1101e0a3c14187530faa140444d835d13ba28762d9887c93bb167c32fc0d308150a862f8880f051e1d4c111c51702cd027e2ec809e829f0cc427684c2813f17143f9882d10be26843da8121114a277440785dd0bda17bc4508889029e210428b809f0c2e199411182a104c2193c310865d042e18741834217846e09043c9861d053a0c240f3815b042e018c3ba461d85ae0b6413d87d4854302743a98167886616fa04fc14f1082176c2e287f3105a217c4d087b50ca2197c12f826103162874047809f0f26059c3ba4223818e1ed409088a513ba203c0a788410a2e17bc44486350b7e10cc3a9809d02cb0584076414f824222942f788890bb617744ee880f0b8a1fcc416885f13421ed40a78893145e217c396818b032a1e4c1508261011e027c04e87750ea6018c10c821b0266088c12781648543194c30781950f26062c32786570c42187432e869105421dd404f890e945f048445285ed11421ed40a7889309da0cc44e64a2d8f26065427084be9457145c4204a2988ba0f9a4eec1210be22292488c33107d1243e22e88af86620fb20a7c90f024222943da825f0ca2185c33289110eea277404785f1101e20b442f89a10b3a143426384c503560e942f68793115e22840a78241061d22be41685c110be22bc2ee813293bb048445287b5121e097c32b861d0d22167428689dd0989289e0b08308922304844528911144b17c440749118f6a243c12f86510c2e199409088a50b3a17b450f88a1048224443c94a238356131a510c0c704f5243e09088a50b3a062c4874a1f8bde0c3c0ad888882d706540b54121824216a443e89e70a060f224f3c59d0b4e16ac44d89e70fa928562ce8a1485430b4403182190436079c11b82a1061e04240a7812e943b062c2ce81951126285628784c6824304841e4c5a7113504861e481210f6923260c582628c3708cc2bf416785a22852090c841105a170442f88af0b5221f450c85b913421cb42d587d50242186c27088c909ee224c19889cd031606543c982d100c613f410d8605048e1a640b3808f0265186e2d4887d105a217c4d0872d0b3a186c27788930ac6131c0e2819f036200544f2c0d904f91b4604e83e88c3720b42e0885f0b5221f450c89a10b3a232430d8893066227340c581950f260b4403181c5043613642cb82470afd186e2d4887d14321674263818b02d7097c32886170d9616ea090c5ab0faa210441685c110be22bc2d4887d1432)) (q (ReplayFast.packedGroup 6 0x28a24b6c4a909e6131a119c4d709b608cc2bf482d895218bc33e85910b1e14c42b784c509ae0cac1a983669053107c412c4ff0b7d1fde00487f68f7b00243de4821890e1234497481f8026004400486c8903b004c00880090d9d206e05a80a50db120662a1814e902b13fc419481186da0f8e1f184a08fef004c00887da8f7b004c00886d88c6717c42f7880287570eac31980348f3b09042c8477f89e612a43b0c4c9098e1cf61d1834c8e47167c1fa471d847a14d4497470f83e629cc00946478b92113a2a4c3a707460fe2249c5a50792071c353411b87aa172408d846909250666303860d0c8e0dfc2a4819885230a444e64701857626da00ac72300291bf638e87608df71ca439e46eb8df21baa36cc7270db11b5e38286d68d9f1c3436746c98e021b22361c71710291b0638d86c28d771c8436046b98df61aea35bc71f0d711a9e39686b68d071bf4353448f8e221a0a1c6c3b1091d0d7e389838c864b00f4192435d87620d7a1adc3b106b50c861d8835c806b0eac1908034871b1c3c1c6401380260e32004c00907190046008838c802b208400a47619036005239ec82900291bae39e80148db3209400a46d78f7a0052367c7f700291b263ce80148d87206400a46c1903e005235dc76100291ae640e80148d6f20b400a46a78efe0052341c81100290e1e1c38014864b0c9400a4327864e00521c0c38100290c8e191801486530ca400a40018d760002339c6c90ce519c636c86828c171b64305466f8db219c2314c6d90c51019636b80648c9b19bc326467b8d9e19ea33fc6a70cfd18ae361862a8cfb1b0c360462f8d8619f228ec6eb0d6e1472315c6b90a39019631580648c2318bc03240018c2200024a7c009140d188e4b6894e892f00c4311448f864a276a1e1c3a907850ce618f833886af0eb424740438062010a01ac03506ad0f161d483c487a30ed45204375806e0dd21a6c3230699014601b8050875f0ebc1e840df8072037a06ec03901b9072e01d81ca87670ecc24b43df864e0f7a1a7c323069d15fe1da857e919b0ca446644b5865212d21afc32506bd0d6e192835a8b030ed42c0435d864a0d720a3c3b3028d240e01c890294ff07140ee4a7d86b2135a4c5c4f7131529ee25484c68c17182c0004a79813a29de22d88ee92cb01140ed465d8dd6197203fc07f12c9269e12789a694eb036413d4a738b8e0aa2538c1f5031129be127806e94db036c13d4a6b81a61032534c5a50e5909de01c803b04ed1b7e02581008d5b1b7c35684c294cf06ac26640d181a212542064a658b4a26c2222c443088a0aaa531c7e70fe612243f24a61835207921a8c32306a1297e2d28792810301340404a5d86b2101a52dc32b099929661da83b109b9295e2d58a570fa9265e13d8279019e265a52bc5a90792285c43e4a55838209e2529c5a511410f262d283c894a30bd4179806e949f00ec01e84dc92b709544ad49d989d612f2366c9d90d9929362a585471119292e2eb8a498dc21a36367868d07c9291e28384c493f701244fd4a45838a09f2329c65313b327642e94a43818e120c2044a41895212ac2c04a3f8362131a109c19b03e6084a51cc1f3031128de02681e28c0f1b5c3038000946b12c42d14a2f881610341ec849692a321f42db87d48dbb254436e48ef84c223bc1f34a2d88f610e61fc83fb07a610e250fc45f0ba5286621685be942b16fc2888602940b14c42eb49f7885216fa4f3c4291331277604a8260939311d421283fa92c709f413d823112c5270e0248840917313ac29f88b90b75268613b81cf04dd25ce22d86511169255635084a092170b0c139437580460dd402848ff81ee12f247dc9690975230e15b826a916b116c1f348ab835e1322133c28f04cd1ac619884ba8d230f9c328c6910d4e1b942e946378baa18864e483e68c3b107c4cc43558a2614341aa88a08c37174430bc9170b210d5629f8892868f06f4496428381ee12ea10bc159094107662e780f792e61ac207ac6a1119502c629f85d0815b1b3c31b40a3905a1cb404f886f0146177448540a38f6a028c45288ab013e21bc416885f13421ed4058833b1082028c45281d90c39028e31e8893013e21bc416885f134202c419d88410bda228427685ef11120eec2f8880f07e20e6c1d2834706561cb4056828f050616fc3a987d50a02028c44d835d002a27740de8a3510fa09f41aa80f501ee0d9c04086791386185c3568a2c815b17b445085ef111217c440785c50fe620b442f89a101620e9404f886f068e023c2ee85d90e5a098432786510c42185c32e86350cca085c3a980ad01461dd400a8a1f046e09043c9819b0435085e0b080ed061e031c10b40b190be1704416809f10de230c396859f07e602c445285bd085210541ad887d0c360a1e2d9889a8163023c04f886f10be170441688c3116a0a1c14987d501621d4a45ac85f0b8220b404f886f1186268434c81d90b522104507887c8c7b176442f85c1105a027c43788c313421cb42cf859d11f60d144fb84cb09c20fe42de802b114a18f43da8955011e028c45a463d815223fa30fc61f0c79268e147880e8c5b18b403248f38caa12f2462c8f301e522d646287529157286418240b18b3e0fcc05883f88c3b023c34c40f9816609b2058c72d105a02c4051801501f225ba30cc0b904d9076604f886f105a) (q (ReplayFast.packedGroup 6 0x1aa4592877b0cda090418643978bde1f9c2f687ed07722c7c2f887d7072e2a9424f87e302c22c1a1cbc5e9163e16f42f687f30fda1c241cb87e3082a10a43ee835b09da13a43f487eb0952204426d43978d3e230458f85ef0bda1fb43f38b21072e1f7404784330e6e26dc04e875b136a1e5a21dc5e9163e16f42f785f10fae17b43f987ed0fce10ec2438a6714421a7c2d788c10fca107c20a87dd0fc613b427484530fd21fac1f284a90fee0cac2624a21893e126c0b084531611010658f87f3008228821f1c245061d01062f48b1f0b7a17bc2f887d70bda1fcc3f687e7077613b427487e90fd612a4020857307c62be43bd82410b5e1f942118b250e6e05845914af98aca2be2591c30d15de16321f1c5310a6e25b40d5877a80831fac3f484a90fce0eec1b087f30e0e1f643ef837f0ce219cc5918a630912108c20a80350e6e1f8c0b08b25008220842bc823d105a199433488b70cfa1634298896d031606bc3cb809d04cd01060b083bb048a010418686670cd602b433d86a501e60f8c1b44b2585ae0b943db81c504fe100426d4b238fd212a438487070fbe2c8c3168163048a127c354866d10220c3426d82d705ca0d6c3db840104fd2c8e1738579047a17ac37a866d060d183e0d787968bd32c7c2de85ef0be21f5c2f687f30fda1f9c2f4860f02c22c1639b842316092c8622c832d154a24741f2460f8c1e299e1dd8a2194421f72307c49f0d4219ec307856f0aee1fac408870909b2137425483530fd228843ee835b06ce105419887e29443107c5824811838a1a8e2d887b68c1f127c35486a30cfa1a8433d861f0d3a1ba42f5858f05ae0b9411b87b7102200fc30787dd08661cdc51080f08c1f0db430787e3082a2c12408c1e3038a2c62307c32b0662183c3f445e9963e16f42f78a63083e10543ee87e30bd20cac19887e910221fac25484c50fee176455848118b5a1fca307c58f0b1209042988a670ef517a62f787e70bda1fb43f98b1f14c6107c3ee84150fc617c43eb84230e6e05842de85e90b5a1f7c3ec87070c1e0eec24684890fd6204433486a30942116441683ab10420d9c33d86bf0b1e162412085310a661dec3f48af9835625b2416c2e7047a0c32408c62f0cfa0d9c2c7823d0755183e1dd848d091215dc2bc85730756208422c832d09422be41b345e98776058412280411022163c2bb85e90fd60c343078669066220b43f448118d8e1afc362861f0cf61a9440880f2963f16fc58ec7f31637140458cc5ad0fd52c5e1e983f2962b122441083ab065e0d9a589c0ab04d92c4623583f4961f145c1904b0d805e0d320e9c1d30d51250e4a182608b17150c2c54b0b91820f9a345c3bb018b025c0ac845d0d150306060800501892c263f18b0788561cda582c5af0fc92c0e3f285010b661faa090c15707ce04840764b01812e0fa24edc45d0776056c4ed4aff858a249257ec3d30b452bee0ac80ec8fb706b40ce87da93b712844ed859095f318bc3514af791fa1eda3fbc7e10aa6158c3fb4af58952136a4c4c5c10b451426284898895e702741428a7695e30c2c2c88aef8cfa19a2576c0970c43118c31088ec93d309042a3830b11aa17424cac28f0612250c4ea422b91ba1df20fdc41511e9007611581fa8033026400c80f30c6a22dc4608263003a1b4200cc0190036265208bc117055507ee0c181fa84b309644f44aeb834e0ad41354ae9805602fa4cac99504c52b9e1f98ae587ea27c6016834e8393294413c827b039227c20fcc1f903112b8e1a084c90b420fda570c2c30eb52b7e2e889170b152b7605686a095b7231c37185d095b3174448b858895af0fb4523832d125d2b5604b83c388c60f0c4764ad38dc2271c22d85af07ce26dc3ba808f15a30b0c13640ef87d204840774acf88ae2b3652485d28e7b25b439e84c89597116c2e786e1138e0f9c2d7809d0f692ace55c8ab295931d544d28682958f1db405a8390958b1d6405a86d6958703641ed897a9583116c1e185ce957f18bc34748dd8596237248fc8ed123e27320afc3c102be26724e6c3bb02b2267249cc45b0776173c1b6867b0dc12376135826d005606844e6467588b623721e1c9390dc10e463b680a50d75094e0b0845b09420f941c883c28273094c33a4135826a04e424e4abd816a02943614abb8962071c26c41b5836a25da309c72b105624ba232c61308c92ae616182c10ea92ade3b480a5016a1bf255ac4610a8a173a559c26d04d606e40da81a50d0602943aa43a987520eb424d4ab187b2168a557c15b061100ce05280b50dd500c6019803101e12ab616282cf0eb92aae2fb8888955322842f98888954f0c9c19485a2954b0ee422c849a872f0f9c1cb83e8954715942f24aa182a204e40764a9f813a2a0a544c33115120992412c42d1049251e13c827d125a0c4c4a34a9d8a16107c2df4a9b828604ba2c3c49f0b0e17aa54cc5330979291e22983e6867b0cf45234a978b5e21e254ac5c10aa61792549c94304bd2a4616f8a30951f0824103805903da18243134a8d936e2202545c40104f920763fe881c9507098416f8a829513195c46f86d0950f0b7c542c26102c22a0e4a18308940f281c205481f8ac6154c3d1881e950309e413e81490106037a520c16102ae1da2514c8c1136d281e06d83b3080d276e35286c4939b029436749b7812e) (ReplayFast.packedGroup 6 0x8ec2fc85ed06c61d74401880f101a200424486ed0bd5239e1b8835a86c714040e2827d0072296406580d9128e09e4041826f034e09b441281e3035e062c0a485bf05ee0ae4037804d06b623f42fc8435161e239c3a9888911261e4c453884102b2117c2a58a6306c6175a473c8e7163716bc43d48e78b5e21cc43887450f0a20cc2a5816108be25e453183638dc21b9435786a509820d8c25046ed8dda1bcc46986a511ce25e42e9845f0f0d239e3a4887f10e6056424488e6904b071413c827d02920964113808304da036428088fd05f60d6c15c88250c052c6645b825e961f144c573c5bf0eea10542d787668ac70f4c208847315cd157e42b85530ac61ef22a8c8570abe15443de4b0d8a060d6426e4b0b845a08c40c44b09834a09aa1eec3dd010a113a583c011001202f229cc5390ba12c162758698960709541248a5100de033c13f4ad781a6105c48c48ff91fe25e255fc0410b4a1fba150c33105412ace239896b87ea0fcc047832b12d506460c8860c8af715ec2578a7c944715ec25784d88abb12a42ae8a228dbb1b742eb4aa58776125a4efc26f003e01424e6c5b10fe525a611b81e285170cc4145493987a610541fa453d8a7a1742490c161061d245e20a85be91d3234c3f2404180821fca46cc8c11169231603480508fd710544f385bf0a020c843f547d984c21f642e948bd831613223f8c1610fdb116c24e411f84a6122c08f47eb87a610540fd89190eb6052c1fa84410765182e05c89288127024c04d860a8fd30b2c47446a392d21ac2020c0410d451f9e21183968fcb116c2e944558ba617441cc845506fd1f8e2e78917137d1f7e27c85be8fbb13cc2df47db851e02540ab88c504cd1f66047845107e918b6316860b0122098230bc6170bad1e5e2a385d68a8b17442a286e687df0fbc2d1471d8e3a17423bdc09d11691cde49085d28e13007c01581e08e0f008c01781e08bd31a4c2a2c65913a9125628681ab03b901063f985af0081114e1dd84e9137d0eae46c830a86cb140426e423b846a0bea020c4950e6e01043f887e504761fb42fd85f90fae1f9c0b083ab0fba151414787970a2616fc20a87e308b6174c37386e10dca187c4e386a509421274241836508a61c1c20783db0bd20f9a383c0c701b203ac2f4c7db1179114e38484530bd10d961b280e707d9151602087f104761fb43f985fb0fae125439b85f90fce05843f28545082a1f8c30dc45b0cea16362e986e50d4a179c24e454584762a943f643ab84761fb43f2841f0a2216fa11dc7e507561f8c11d85450c3a1f722a2c0410fe2125439b8b030fae17f43f387f30b0a1fa42a285bf0b1a13a43f584a9038a183e54584da8b1b01043f885850fd20eec22d87070fb21f7c0a985310a8e1dec0da824d03561e5c26681e5013a0cac01f83ed157e0db20a9c3bb08b6173c37086e30dca271c33e86a50b12057c25085790ae603940a98ad68b0b14fc19884ed1582039c49c4545877601043f884e10a1a14043f487eb0a7e14d62bb8ad887571f943f98415163616fa196cb0b0d3d04e6286824d0356079409c84cd0046014211dc0410fe21f9458187d70bfa1f9c22d87f3092a1cdc38387d90fbe174c37186e50cfa1a940af823b0c3a1f741dd84a109360cb40a984870fd214341d585310a8a14d42a3892f0ef615e40d5858f12da13a43f543ab865a1fa430d858d09d215bc3f584a913bd0cb629f84ed0c3508ee3f28b030fae01043f885fd0fce116c3f985d30dc21abc11b823b0fd22c6402087f10a7e14040e285bf03ba107c0c5814f0fb908ee11b84950e6e1f9458187d700821fc42fe87e708b61fcc2e986e50d4a057c371867d0dc219ec37386590e0e1f643ef850d153a1f741dd89cd0942126c0a98487160a08ec30785ad0ae616141d5892f065a0d9a307c58909d21fac0e289d50c1e077211dc23b15661e5c477c09d11dd2c1602087f10a62151c3bd81ab0b5a25b43f54b03963a2c0c3f087e696072c7424a87370b7e058402087f1083e10543ee87e30776116c4ce8af78d3e1fde46985d28fc3106c2df40f781ee1ac224ac7e10bfa10c42df85170fee12523f0c7e108461f943fbc5af0fe51f863f087090b7e2bdc06985010fee1fb428883210d391fde2df8af70fee01042c186028fef034c3f0869d0fee134c13e4af7960616fa552c5130b7d12563f280d3154a103424a827b04fa08c417d4aa58e1214041904a678a1a16fa531c26f0316076425e49318a0a24c2510c5d105ca236a4dac0b304dd247619584ba9023116c2eb41d583aa041a3fbc4230fc21c242fe8b0f0d391d6e20584070296020c06e469d881a28bc0a68a6c80831fcc0208b188c4f11744db891d093917a61ae841f0641010602085ed0be21f5c31387dd09fe16fc2198737051217a43db8371038a078c13c827d044e052417d462780821fcc2f685f10fae0d841cb85bd08a62c142f4c7e105122bda229c70906b610042118737051229143db443b92da2c34262405980ca189c02c43978a0216fa0aac3bb093d01063f985ed0fda17c43eb85ef0fce2c7c2f4843b072e0104174848d02aa114c533849e88a71a7435486e90cda17ac2c2830c872f17a458f85bd0bde17c43eb85ed0fe61fb43f383b9072e298c211841f082a1cdc3ee87e302c213b427484590fd21fac25084a915f2)))) (q (q (ReplayFast.packedGroup 6 0x8dc2c18ba50a2e16fc216861d13ce2eb45688bb1975e21ba568cbab08b6118c3b48ab715a12eb644d8b818b5e21d2271cb8109c62e5640382410f15138e29f84e316de1acc35788df0dc22e543ff880308b622d40478a62972b14fc12085d70f0e116c3c14b81900a09043c4477b96e6268c06b823717022e545d1877b0b9a160c28b8b428ef72e0411b8b9517461dec2d68bac975f16bc4304bad846e17f42c18baf175a2e944404baf93ce2e944334bad83162ea604e845b0ca518de29f86368ef717f42c189e710de22243bd8ba511351dee22d8ba90ef52eae29f81d916dd2ea60c5868f138e231c3708b6f112606ac3cb879297470a3c5d18ba7944a229a5d1cba316b12e9628b85bf038a078c1b884dd0116251a5d1c51716f617c442d85ad113207145d0c1e3009a2e7e5288278972b2e041478b95173b2e742fd85f1113d2e7640485ed10192e6e5a8880e972b2e041478b95173317e42fe8808972f22542fd8806972b279c1478b6716d2194622d86510ef52e4e40085fb10ed2e463da8b8f8b5e1e9a5c0c7b50b5e18743d34b7393462dcc5c08999083e2d325c0c7b5050a1f5259ac51706f60ddc0268b3496e7268c5c08b730512279c3e24b739702035c0d6819d0a2e268c5b989e7171b1ffc2f8886c96e717345b985f90bfa2d0a5b9c5bf0852107c36187ff10c62dcc59d4b898d9e17ec00a4b8387ea0fcc05483229703145c2df80d7034e268c216841f17022e0c1448b2d0bda1f4a5c1cb750be220042d78a248c6718cc4434b81834e06bc0ce8b8117062e243e4828910060b0c5c5caed0ed12e2656985af17092e1e2db87b8965b0a245964b85901e0a243ea4b838f8e16c443e4b7796ee26da5c0cb370f0e21fc2a5826d011e2adc5bfc4630c6d2cde59b826c95a7116c56985d296fb1f1414287a48ca7194c1324b7b806e00ec0f14b79851e1ffa59dc86f10c21d942448b3a96ef271c37087e48c4f12243134b7590f616dc3e94b7385862692313c1590c4d2dc629f8adb16df14fc5b54b6d8b621cd25b5c4e309792d8e2d78744865b0cb424e48a991521cd25adc7450b5e1d4a06bc0d713471d4c2d7861d0e89214e4d187b481af035c4f385170b7e10b44298b51114217b44378889101e229c1478b3f0f692d462fd88a090a7145c11b81e50b7e10b430e80d713ce01240ee8b0f16b62d8c5b38b5116d22cfc30e8b61007617ec42987af050a1f3c0de81c1166600525b4c8030bf6220a5a8cb5110192d9e3ff8b658bf621a25b1c2890b5e1f1c0e28b5f8b5a21d25adc5ed168b16bc43b40d78a2e160c5a280d716862d6c30e898116be2d862d7880096bf09045aec5af0f092d6e06b8b4516b318745abc5af16712d56147880c9673200414787a681af2d144f38517046e079402485f116a2035c30e85fd04d609bc16082c3062602fc041827b0b622ce42a3877896a716bc3604b518be22d3e30e8b1a81af145c11b81e503ba2c3c5a780d695971e943d487a70f5614fc5654b4f837a06fc5a44b4d8b5e2d2e3e382850f4d2d262d88b4a81af17f42c180490076145c06b832506460e042d783af0d82107c1bb40d79092035c0e1c5b10f29035e5a482850b5e1f1c20f80d703862d2e2d687cc81af0f6c01d81cb00de035c4bd4b498f460a143e1484980760704599861d0b5e2122599ca5116652d1628b823703ca01240ee803b161e217c5a285f1114e2d243da82850faa06f40e08a5116661a9a5a4c9e710de09ac5a3c2c315da1dd25a2c583101e0a3c12087b50f2609ac1668b438b7e10b43014b41859609ca59fc26f166f023c4b947fd8f460a3c3fe4b3196622cdc3dc4b31851e2cc259ec6c9051e1b3a599cb3300dd2cee22f81590e6d2ce63e387c90fa61f1422d8acb15a6173a59bc799050a1ce259ac5fd0bf60eba599c0d504f52cc64548794965b1de412087ce961f145c02681e48c230ae416287ef05be202a06fc14301bd07be1bf81ef0c21249e208892694df071c13e4a5989a60c82473c02306a11f6e26d84dd0b2e2c8a03dc1dd00f607821b1c1c5161e0d8c13c85010b7e239c0e28235149e136c01e87da949f071428084d51646251c2cb81e291cf07142808365149e1f6e1ad843312590d8e58783630a0216fc0e28a59000a002c007827d04f205243ed836509b2239c25481e103c606ec1138a6e8fb7071413c82d704fa032c0a480c700162c3c1b1850114b2022c2fc85fb0bda0964459803f16522cb43a388030f5207740c587da965b2cb43da87990f4e2cc43d94b2f89122cba596cb2d0e8a1d4c39c8751166312240ad8b2f88be1cda596c159012a03ac31a80ad11a6199c0ac8b2b143e2032595c28f06112ca63b38b278b5e1dd2045c279046a09f40458b2313d727ac2bf4b0f838a279428085bf1642071458781e31396165c0e28b258c1e2c8e257857e964307145458364963f12a40d8819f163b0c9426d4b0f8a0216fc0e28a8b128f00dc0e2850114b20d9426d859d096209f413c8aa7029208d4022806e86c714042df81c514b209f413c803902920d8c376840106ca136c11a859d096223f40378aa704b2011445946ed838a09f401c85010b7e24b40b380fb06b6260c26d81ad033a0ca21b1c1c504f20b5c13e8149007214042df8a5901060364065826f128e06bc0d3882503c6239c1b288fd0ade) (q (ReplayFast.packedGroup 6 0x1eca001c00b0006003459e49a3807200ec13e46dd87761b724cec0a504dd1b760ac845f0db922d63e98289101922be0c58b7090931fe414487be8fb7139c19889c70d5e22bc25f808f0d091e8e3fc828f0f3d1c2e0ee802103c51bb6127804514c10abe1eb808307f1024e3d4828f1005014e02989a301260abc2f88852855f024c4d18053055e214c2eac5fd11110abe4f382af1346024c4378651114d0abe04980530f6903ae29582ae8127268c04985d5050a03aa2eac9a300a6024c30e8b4b0b6e1e52049c0531346024c5ac439f85be05841854093873e268c02985f10bf622d43ed80930e1616bc37687a3035622d42fd89e70c3a17523d1c51716f6077458781bd10921b04192838106461e8a376c70b0a2e17c42fd809316f6116c2d785d30dc2271c376809d17520fb40c5832b03ba2c3c0de88490d820c941c087a3883e2cd2376c5170f461e9c2b88a9d037a06ec3648b0f1091024e28b8049012607940f1818b038a1bb422d85d30dc21abc5d487af0f5a2dbc3d547db8be209245a785170b5e16b432887ad0f4e07141ac87da92eb027434848b593ce18745d748258a8e17423bdc1c50c651c6e2d688988e1717c4376cba30f65196e2d78b5e81bf022406f464b96f21e92319c5ad10cd175624c865115961eba2b8cb7b17410e7e28b8a19073d138e3d6828f100d122e0e284d9075f09e413e83ab829208ea1cfc5170b7e107c196c5af10e10a5e3d5828f100907ae5b68752812701240d881e480cb0e7c1d740538c3a014c5ad405982b61174196405380b2096c03285170b72014c1d582750b7e0a5c4f3842d0cb6122c51280930dda229a049c7f50e162eec3ff880308b62cdc4b9808f012e024c137875d031606bc0d382b7100a1df4020853f03d6175432582068917014c30e8b6100a60eac28b85bf085a279c30e85f109160b0c1b184e3175e2c6c5698b5e89c7218c5c586328917145c1d585bf085a016430e826b124a062c0ce84e306c62edc2b8848b11022b4443f448b8b5e116c245887489c716bc27143ab80a60eac5d383ab00a618744f386ed0e332e1c40046ed8bfa21bc4448b47166d18e648a862b833a06b4353457188522cec43145378586269410489530df9138e16189a50412254c3604209816a08221d5c5b101d7187403ac5af0f8d014e02c861d0512014c03a89e701d61f120ebc959097903ae4f380eb0b66219a075c9e7108a1c5c17f85830c3a2e9441286ec80eb279c430405380b21874032805303ae2664216887102c201d41d5887b01d607141b1827905960b5c4f4878481d718744cc842d10e2145c0b08075075621ec22d871b06ba21d4245826f011e236433286350d3e0c2c4ce82d7076e09ec13c80c7010606f407586c1007e00b41bc448b831606bc5d5887287570eac43e407584da09ac015818b033a06bc0d386c110e61e1404189a50a8609ec1b182d700ea21d21d5c2cf06c62d7a14dc2b704d9015e04b8b7e80a70a2417f80590b06019428b805300ae0a6c4cc8b43085a0b3c3e48363072b16b4440429b933210b43e4826b04da062c0ce81ad035e069c55b86fd10fe1e1c09181570106150c1b1827b11020b5c03ac3ab16d5015e4448055885a2662029c2ff00b2160c032851706c205842d78b851686014c135826d033a06b435380a501061dd413d89b3136d014e42e816105720b3c16680410eea0d8c3c9809708ba226c1ca82d705ba0b6c13d80c700a6190c32080ad138e1a7c07583ed0942006c03a405390ba0494093810f0536014c02b80550c26125c2b885370c5618e4075439582c20c2c514866484a7171415c82aa84431d6416780d6841306b413940d78eb22694135826d033a2b1202cc0d700b201c62d78b9a80b3094c45082531782035c03285f90ea622244f3886f167e116c0b0872b10ba062c0d781a711261e4c2a585d70dce1b84372866d0c9a271c352830b0412081c45a89b707ca1fb4250822100e2026c19a848b00b10cde44385ed1105094e2d780d78c3a019428b8745172621dc0eb85f90bda279c438887b10c2058422d80d710e606bc137808f0ba6236437086650c6a271c18583ed05ae0cac13d84cd018e16640758239807e079206bc61d10ee17b443d85f910e2116c43e8b9302c2211c1b080d704de023c2e9873711b21b8424686650c6a1a7c4e3830b09420fb416b82e7066e09ec06380eb00eb01d424b41d78512047e30e87c681af069c0c5836113ce18744388b9310c21e1438c884702c2116c2a589790e6e25d437386e5091a19b4352830b09420b9c038839503ad019628b836101ae268c4f3877b0b7e06bc0d3861d085a138c08f8871172621dc43088730f0a1c6442383030bda08e411f887b10fa25e422d87370dc21b9424689c70d4a019208fc1af023e16bc449411f8a2e16fc21681a713ce0d845b985af17360c0c08f8bc080cb01943448252823f1e4c42e872b10de152c11c823f08b6175c37086e5138e1a9408f87ec978322845dfc5ed114d0d461d18350972b21b42f6886896e716bc44444e38ef62dcc30e80d7034e08dc2c18ba509c62edc5ca85b3100209043c24bbd8f2609045ddca2510192ee63ff82410f052ede2f88bb39636229a271c23716e61dec2c18ba50a2e16fc216861d01ae069c0d7819d13ce062c2718bb311262ed62d788729767) (ReplayFast.packedGroup 6 0xfe42e783d107761b8437289c70d4a126c250848901ca2d2c48b83e716f911b6142870501c222a42f883af0932116c5be87eb16990fe629f87cb0a62151c4b681ab0ef10f4628085ad16850ebe5ac87b2844b22a424081ad075e2db4286822504dd083e107851f0ad90896003801f0e1200b40f284c9044a12a40e543af915212040e683d1170a014c42485810a020fe445a85ef166e0eec1d780c508da2cd21d7c22105120ebc556820881cf0cc41dd84ed0cf6271c1b680e707d10fe628085bf170a1734301841b07f1160635c8b84890307344548b8500a61204247c5b10f7112061e88b8510920a2424785810c062cdc37c8b6d09da282459687790a862bc424082df0dae010438bc2b912a51be613585e112da1ae22c0c8490bde22d42c08b6d0df22cd421387dd0d711be628683e10b321ae62d68b4e8b3312a439e4581851213b429f85d10b5a1b843e686af0a0216fc21386b11669123e14483d1031606740d781a70dae2db4596877909da150c2408b370bde22d44bc8b710dc21f343578501029e16fc2138b3489030a241e88b8509322bc430182df044201044ed82b9122a2cd21e8c7cf051220220e6c0530a2617ec2f685f907a2073445486f910922e1445a8b3708da2cd4247848116d9123e28981af16de2cc445f851300a201a403d81cb095a24c4263855b0699120622d85d30dc2271c458446d922e0fe62d78b3a875f1d64144875c839b000c2fd81cd07a22d5c4294347801e0d1a1c8c1c509ba165c0ee42f98eba0a3c3ab4297838a251c0f041cd80060f442fc85fb0a26014c2df8baf086a2de42f68bb313460d6c28985f90bda160c14b826f04da06bc0d381cd056e0be41c8838307aa11b41a783f887230e442288481091e05841d7873709122d7a1d7c84111261e4c1d7889a891f1fe4402877d075e201a240c83510fe1e1c44083af8a960e762738a6287230e441ce85cb120e2a9a1cec38507120d3c1eb83f88723168425a83f9070a0d3a17cc1c5075e13720e6c9a30a260d8c16a82f907ae0e741c883f9069e0e141d1839b03990e461c88480873b0e2c2e488cd11f10e461c28549073a073646685a3054a09e40e081cd0b02166a17cc32307020e1c193848107f10a5e05480b90d4e1b045c486fd14822cbc35c400387a217b42fd851300a6245c001886f0e2e21143258baf052e1b0c06c877b04f9000e1e885ed0bf6144c0298003114e26cc394885b175e0a5c37d80d904fa071438d42978a260be2001c3d10bf217b42fd851300a6000c429885f0e5a203c5d7829705f306b45c3826b04de094412c80b514da0be416a429791121cb435383db01b209f40e28321174e120c0a387f1011a1a7c04788d88007144c48b83d10bf217b42fd805307220b5c508848f0e82000c13d829701b22cf214bc09308b60b5c13c8a6d038a070412c806f008a1bb40f281b112ea0a5c3bb854b1431123e1c882d7142217e4289805304f6268c13c8a6d01b207145d5848f0b32212c55b86fc8b33268c28988ab08b6268c28981ad170e09bc2cc8259005a174c26686e10fb62132247c9a30a2620bc2478ab784b22e1a1cac5ad10710e461e885f90bf6144c029839101262ebc1ca84630ed22adc137826d035a0adc37e899f87b6036413e827b011a0704207c14505f50e562fc83910a26174c36d86e916f615bc5c583948723116c4cf83d10bf217ec289858300a62dec2b78b8b176e0014005800f07b60364190840f0906051c04685ad011e2e5c271805907212ede2898b7b0ade2e2c2d68baa9157116c19483230ba61b843ed88ab0d6d2eae1e885fb0a26014c5d584e296f70f442fd851300a617ac24185ad16f62e2c271872106422e9c5d5cbab175f06740de89df80f6277a5d5c6bb035a2ea61378aed158d2e9e1ed80d9081d2e1e0d68ba896f716b4289859716f62e1c2718ba7038206f42c085290a4e168c1ed86bb14c22ea6137801f03c92e9e0ee81e304fa00840ce80d90d752e1e2898b8711652e861988a49949225e25c3c1c50b7e09f406c8401128d0f462fc85ed0a26014c39f87530ea21d1c0f58b870dc2271c5d084890e8a245c3a185ad07a21d2c2c98b8a87a3116c1e84ba38b5a1d2a5d0c51303d62e1c36d86e90ea62e842b785af0e8a16b45c5874a974317ac16b85ad14661d2a5c5cb210b7d0ef61de816309410f4628985bf0ea616b41f2874b06560cc4590857d0e920f442624b878bf21d1c3a985ed0ea2174c22d87430a2616fc5b1c41516c52dfe29c845496f306b45b9c0bb04dd2dbe28985bf035e25b425485990b26156c26481e509ae008c1ad841506992cc60f281e1049616644dc81ca917f007c1374333865e0ccc45f46f98e1a1c1414486f893bf277c0f047fd84fa052413c400380061be23a0c7fd0e8122a659888a90e712db640282890f9528664d987a3052e024c271864b0662116c2738a1896b31d4414287d296ab0cc450c4b4f900e0a243e64b478f7e0a143cf4b438f5a0a143e64b0186622c0259fc05710c92cee40082890f8d2cde3e4828910052cd63e282890ffd0f7e1ef85a2961f150c578c16107762bc2569c43d053d2b460ca826484bb0cc44e386af07d209740a74acb87ae09bc530c19d035a0c9a23cc47908da0022514c3f707ea0cac2288a1983b212ea1d0c3f707ea0e841a749b396aa))) (q (ReplayFast.packedGroup 6 0x48604b812082730b1c09c47078a022e2a381c29313b91bfe14789d48df30f4c49341f9896607e2379c2450e390cce1478a84863f0c7c19943ad875a2082236c5a108d9002e0058b328c27217430946ef851e2a7a362c9a312c515c62b8894e8b2b13dc58f4347801a0d1a0d4c24f0351083e2ca820e8d63139c358422581c2089219ec55b0679124e2498a648d732e645b4457b89f615ea356c0b9157900ce05580328cf32aac407465390ae1ef22c2c03b14b10e3601e838c86bb00f41ae4321807a0c822c0c0410fdd090e42f8009048515e616181c28243118c0904573815e12de0d6826e872b0adc0e1432f81922bea176c5470db908e611b82388487217c00980110d4d07d60fa87d50b6e187443e41f5813a038402981f5101e05844ea86570c7603b4063899505ae09ea0fac0e100a617c453c88a683af058459540eb880e10342d0859f07b603744818a7d0466052407541c3934a254c10486a681d321ac1e988788113139c25e4045808a16141498089152d039e0e283ae811301142c2829303860224447828f101603842c189d101cb215c39381c50952166427b858113ca019c26c86d9163e15fc383851f0999022614988550e4a208c147880b01c2194c1b083bb09da0394241848910f2039c26781c504ba1fbc074878f049a0222074c543032a123427683bb01d2075c2c485910af2090c58a88210cf20cbc35640e98a8615cc54c81ed0a3a1aaa044c48910f203841b083bb09da120c07381c513ca12dc24c858304fa02243f780e90db22844258819b138a0b5c1798189007e079c0fa857f09be0d4c17640e9838a215c39381a9173d039e25b88570e4e160c44b83210a320e545d380670f1e09342c381bd01ce1b62072c65309da0eec1b084b70526160c07286f10cfa03a444b85190aee16bc1ca89d30b1e21e43c7823713ca161a074c29309da1bcc33f83bb0d4a0554074836d066221ac1b58353065605643b883610e4e0a3c40584990b0603843008a2d014e198433bc0b70db119860e28a11068e12c417983d313d6137a072c6b90ca613b41dd8361096e0a4c42b8727051e202c24c858301ca1e3c12680890fde16b444b81c505660b5c52885eb0b5e15bc43c89e503521b64258819b138a137c0c4803f06a6079c176c36b147a19da159c5ad1466225a09fc09d1221022612688570e4e0bb4159831d027e26bc33082a903e202240f9806f0db21bb413c81c50a310396072865284bb0bb413c40e58a860654276849904ba055407288f284bb150c0ca84ed06c20a4c07086a90d3e1a8432c895711a6097413284c312f221ac04780950656228c51687708d730a4c4e9827c835306a44b2465385260a3c405883d13a2215c3938a970b33126c12a82490601161e38581dd03361b622c2c0450b4a1ec22c0ca11033e01ec52845718a1e27ea24dc1c50a0615c2240c50f09890ebe27b8af480d70a1401c8713007a01ac517429781b609fa022c5ad0089039e376830080cf25840e0824900ce00840ee404589020ebc073829706c2070c24c85830e42138c14288670936222c28680448937161424ac5f1113112061d781c30b0610ee28081c5171616fc0458a8b09b6251c4e58b22875f0a5c1b081c30b06038432d80c1075d0e562a1839512b226fa1f7c53f15b10ebe28081c5073f13741adc08b0607268c49642f98952135c11983850a3e10ea17bc4a9086a0d6c26b82330a52147c1f784c4818300f41ad406780d201444b040458932038448b82f7007607140e081bd09c60c8442888670be2027444c845b008a0be426484c7065614c45604045922e0c0417c825500ce168402281e5065201e403b80d9174e09ec0a383b306260234220812f01810c065288a6d00dd0bde48b80e105ee138c43385f1013a226422d83010362077418a8278860317c444c82f903c301ec02881e085f3062c32942f7922e0bda073c29706c2070c2c18b8f01ce138427484ed122e1eb43d581c505ef12a45c5894f01162c7c2cc40e78b5a039a0a9c1c105ee09e2073c1530f56070c14b8b8f0dfe1e6c3d083bb0b721eb42808b8b122e15bc3d2858501ce1a8435f86ef0b1e162449a823d0602091418185330a8220842c34153971e143448b87a5052e0eec2dc8153126a1ecc17f816109020ebc2ef85d9103e15941ec87770482276c2c882f90d8e1b1433686a5093e120c2278119073e01021d7c2ff052e0d840e18583075e16b427143af94ce14341d74481838616e428689170f4a054c49a82ff14ce0a5c1b085830a6216b427183af838a2c8425489ed129e022c58e41538dfe1e6c3d0829702a60ebc2d687ac88db0fcc1fa802d01060ca214bc1c301c2014c3d1879f052e0f462f8883e872b06542a18b6a852f038402987110932160c2d78833050a20c404e845b072a14040e285bf1716022c329818b052e0774200831504fd0e5607080530729011612a804503c90a1648b83d3082a14342808321039707ec5038383088224e44f883f2838703840e5805303862d1a0e5c1cb050a0a4c3e841cb8f620a343ca41c38396070a1d7c5310a8e24fc4b641cb81c222a41e885f1075e0d8414287c10e061eec2368b4309d216bc5a5891716fa16140a987cb0a62151c3bc824d0356125426384cd03ca0614011805100d2072a236c46d01c222a42f883af050a) (q (ReplayFast.packedGroup 6 0x16043c5845108ba171415e87ef0eda268c551855700be1c0425a86ed0b460f6c553400380ca0384001841b025e14040e285f9073d000e0eb809d038a140407880650b4a038411c841f0e0e0fe44f28581026a0ccc033858300061ae453b8b9c80cf07143018067164908e604e85af10e225cc43d41d7838a1404078806501c208e41318415083e1c1c4f288690b2e04d40ee870b03ae1b0a131c0e100ca03c411c81c50a0216bc4308871172621dc109828f02c208f61c8818b04f20b5c3a04239838a14042d7858300d621b44308863083e1c1c4f288310ade04d41dd886509da0fba078c0650b5e169407085cd0a0207142f6806b01e22e5443b8337173a0fe40b086ef0b0103c607080650a0207142f6806b0be216bc2d2825b01e2027411e841f0e0e27942b7813507f216041998803100a1fe402284ed06620eec09f86930d1e1964317867d04c60db42c7818b04710cce04e828f05be09841998657106a21fc46f813e87f307144f287070a02054c1bdca4f0c1d08f61a885a50b5e019428085f101c207142f6806b01e2096c21a887110022ce45d281610dde03ac2c0878502a6093c4d187fd00dd03c628081c501c2096c325886110861c5440987ff10c6107c38389e502c220c42b783bb026a219427680f10d521b1c0aa858f0b12121c246823d048a1504299892e826b12a42ca857103c101ae20a8213073d01962d885ad01c2096c03584950f9a1f1403285fd115217bc3e989d511761b842e883f90bf21f3a032c5b100d612543e2809d0f9201944b987d280cb16c403584950f8a1f242d687cd0a0216bc3e387c10b4a038412d85ed0be21f3c45487b902c20064377845108ba16043ac85c5057e179429880650f7e03ac3bc8af90f9613b409a40eb8482246c4ea4065857e0d6407581470a8a0194024837b005a00a4098454589522a54119449580d616b41cb8867116a12542fc88950bde226429f85fd0b5a096c2718544892b16b41cb806b10ce16bc43a80e11102125444a80030bda29e444c449586a216b41cb888104b601140358867013a22d42d788750b7e1874270883906420cc409f869d0d261a3c063861f118e059425d88070a7e125209ac6a3027d00663d089c70d421a4c30f866d04b6011404e8161105a059440b801901e6128409a8245154901ae03585ad0b4a0e5c42485be80d716b42d885af115622fc03585ad0b5e22ac1e988bd06c20e5c19081fb0882128c503406b8b5a16c42d788ab00d622fe46c87cc80d716b42d788ab1272023c12d806b0bfa0e5c45a84e30bde22fc44c48d98a02245a45fc53f11c20982035c5ad0b5e22ac45e836100d522f61cb89e7107122d6533888a91570e5c43a433b91460f8407487d110f2225c41e8413088e11cc19d83f290bf104c456485b8b82170c32942f7895213cc3ee8917042627dc17b803b09b5191e1ec8646904f0d0c4c843c7867e0f1c1bb433b8df200b4561835906761b644f9865309622622223c89710f21f44074886b107a0d6442888f5140e111c2d1481782c21e8434989c70cda1a8440b475f8e6e174c2f388da893b05842d785a515060b7c42b808f0122198c333866b0ebe197405686a5053e00c424e843f0002123431f8110902f12742f3830c893f21ac3b8847b11450e4e24e8393093d1d7e41188170ebe204c41384151351215e16f830881e3187c336827d04f2031c16b80f1061a00fc4b44851896216841ac841312f623d45038039088211b2426c6cb11821b5432c809d0da2098c19588bc9097140427e86049093225c2898894908b1404491482f8d6225642c4452f8a5e0c32410c2bd0bc9006e00d8496903f0b3c58943e382c60f8a3f8c1ad0eb51f8e46987d88f870eec274845b0fc50ed62118a66876315dc120854715bd0d463f887c310be0ec41da85ad10a207141b283508fe316c442f47ef8b8a17923edc3d7064d1d6e05782728e1f0cc429f8a4a8c4702ac485452f95de163a259c2b904d90d462d2885685fb069c13942ef858a09ac574826c83b3076435842bb857209aa153c7db100101961a883770c4601f40324213922e27dc06041f38ffa054c037412f885a106c06041198b621f4a08ac14f09da1abc35f83bb0b11017e08c82bb001a07cc02f82a7042601fc0cd82ef0432045409742a7857607cc02f82fd054d046615d811903e6017c00982fd0eb504be1d3812e845308a42bf4063813a1d3a02fc1190576018c02f870e88f306fc23c42fd822a0bbe00689a704250846447889d0a7e228a02fc1f3001a046415d806300be004c17784b30eb6171c0a2870105fa2c2c11a82110a5d1f6e2d7880e8f7b14fc26147bb812a055c4bf47a3884610cc0604119857604642e489aa8f4302741f340d78246035a22ac53d031a183422a47138a0e1c4a3cdc45b07d91dee2a58b548eb7171c15645258b920464155416d8a4a29ca02ec16d00ba04ca0ebc1d710c91d065498b2a83af17e443184f91576165c2c18b9516ce15f40e38a11116606740cd87fd05ae1e943c1893d12f2012c37387430cda075a116c7fd04f2062411682fa8b972a9c1c483870b951cf628889f68e5326944a982090df511e6258819b147103761fa8479074100161e988f50eb6052c1d0800501b91c760a683b28c8f046432347138b4213122b0c5310ac212f4388c1950f25) (ReplayFast.packedGroup 6 0x107c216830086a30904490433b94521b9c04788f6866f22dc3f143338b6e21da180c8710b6e1f22002c3d3000a102a071c0e306d10b26298854712da06ac3c342618b3a00040d584c70a62159c29185d104861b9c221865913aa0984437808f0e450a5e04f80a30bb61c8c43741f386a207ca132c3510b31098e1a8895a84b30d44581423986a22c1a005c3510015080e1a8830083af0d4434e41c986a207220ccc35104b100261a8800880230d44008401386a2004a0bdc35114a101fe1a8807e82cb0d444cb415586a21b12088c35111f901be1a8806e81df1de42db878481bb116c3874065828e102200cc59513fd000e04e828f02c900062d885a500061f442d68897038a16bc43c80e10002019402e883d13ca017c4478019013a04fc19886930d1e196446389d515a20a3c3c7880b049a161c27084fd042212ea00cc5a5000616c43e885ad112e071400088a301c216bc43c806500ba279402f888f04b621ac074841101ba006440581110dce1b8432c86af04ca2b440c5878f049a161c0ed84e109fa084451484bb003e0cac05e847507e500662d2800300ca21ac2d780e910f2104406e85b10fa216b444b81c50002228c070805d13ca017c44784991046215414782610c9e22ec00c865d0cce1b842c08a910ba6174429c82df07322b4c23240dd811e02544948770803316c42d287d1114616b444b81c50b5e21e432788bb0dd21b842e985d108a214c41f980f10032223c1a7821112f20e6c27e878f08f2094436c859b01b215bc204828109060b5c2f540658b4a000c00088a3110a19441a885a500060004451888501de1604032880b0b5e21e42d887d10b5a225c0e289e501c2096c43580e902221b9c32c817b011e02543b881d70f1e0664022889d09fa288c12b849b00be055406e419984be23940c58199111d075e0e289e5049a161c27e8600833327e402f417b84b6098413280450316227427e88e2822316bc2d280e910d621e42d887d10b5a225c0e289e51146174c2e884510222223c108897909fa095c2c3878e8223217c02f40658b4a000c392882310aa0a3c0b0806505be215c04c80910cc6199432e88b711a60a7414f825f0ba617440bd851b040610f40cc40ef86a216bc2d2800310f216c43e885ad112e07144f2800111462214070825d134609e440581f305ae0a3c53c8a2710d603a433288b711a6097c3ec85d10316104c03d805f09fa084200cc4a9068a168c2e385c90ca500062d28003003200042fb880a8003000400185a50b5a225c2d788790b621f4400c805d107a03840e289e500be223c072c13f0d26196437f405f89ee04d202ec1c50a061064561835913e6136c25784b10ca60f1c36c401986a2000404e85b10b4a000c3e885ad112e07142d7887901c222144f28019113a13f402e858100ca202c12b849b03ba20f409a818b1512223a02ec5a5000616b444b8019113a13f444285b10fa207142d7887900be09f42d0840309b500662d785a5000621e42d887d10b5a225c000888501c2096c2c180450032202c072888f06a202742d885a500061f442d68897038a16bc43c89a304fa1ff42cc80c712b620f4198813f01de1a4c01f86591192076a00cc0030b060bfc30240018b62169400187d10b5a225c0e285af10f221ac0748001082211cc1f980f113ca1b6425885a30b82170c2e28653068a223c2fb848b101608b4270828f03162aca000c5a50b5a16c42d785cd000621ac19d836101d21f4444b887901c2096c442801900be1604000880b02aa2274088809500b905560e289e509fa095c09a81dd0b0e1c2c0dd84b10c1d04462d280030b9a22142d780e900be1604000880b10f216c43e885ad112e006443580e104b6160c02282610cae18ec088815900bb1dc424f82c906a207144f289a304fa09e42008a510cc21b6405b805c8223096c0228897038a03b4063827c80031694001872510460a3c0b082df0002019202fc3510b5e169400188790b621f442d68897038a27942e2825d134607cc13c85a310160b5c25484b1051e058444786d903521e3c0ca8a930611000642b8099012a024433186650cd6197445b86a5053a0a7c12f817b093a181c000843d0d2e18fc2338111091a0e4a00cc0030b4a22142d685b10b5e1734435833b06c203a43e88897038a21e400c85810b5e1694001887910d6017c032880b02aa17d444e41558b4a000c2d7887910d6017c032880b0b621f442d685cd06760d84074889701c2096c2c1804501ca223c27681d702b2098432b863b0d4a03b4521815483af223c43585cd0ee2127c16483f312d603c41a7818b032a0e8c1d286870f1d03c61f9802d07e9019e1a8895b062a0a5a032c28f150d00662e285a3095212bc258801907e60fd401686d9069e03641c184090e3a0a0202fc08f012a26a43b8401988d611dc32940038b62000c02f80190fa5017e2d8800300ca16bc3e384150f8a027420d89730f91006600185b100ca16bc3e3841f0f7e106c3e484150f8a16b43e687c10b4a038412d85f10bda22a43dc87cf02c2006407586ef08a21de42c08af9057a1f2c3f784ed066204fc29888fa800701942d785ad000621d420a841b10ce220404e8973113201942de83510b5a000c03285af10ea106c440841510ce213c2d2825b0be2201c27185ed02c2225437780eb0032))))) (q (q (q (ReplayFast.packedGroup 6 0x203c2d685af100e1f9c400406180c2086410e81d588620e5c069861d0b7e0c8420684a503aa280a10ec431072e077a10cc061000206445ad85010fc104d629f822e80c3000413080610846034c0eb81158b7e01ce28085170641018600082610ea6064428081c50e0e279414083f900820b7c030857d06f50186000819104c20a04280841f07f201040e289e5026a1d2439f89170e861c1c2b783630ea61d1c37b873b0c061d34039818b032a07740f087310452018416885570a560862039c3bb09da0cc408a84bf0a8214cc35586b30d5e1974374867f0d7e0a742f5836d0b1e087403983ac850300041cb819084c3077c28081c516b60e5c3d1825789b6137413e8279019608d452742399406134c32f422f866213b414180b083ff245c56b84d31405077e32d81f483232e8c3a9406b88661e8c17c40038fba10ac17b4001800201ac0018293114905ae53a86d8816f07144f2826500bd000e0358001016e01ac0008003013103ae05888a2813b137c1c684d8800703ac0358001114a229c001886f013a275434c86571176138446f86e10da217441958531097226444494003800201ac45285a910fa071400180e104b610441e9816b1082064427b84a9068a08bc26c85290812124411c835e832316a443e83d3139e0cdc365416b88221cb4281835913ae136c4f984af0962090c238846c827f029c33b413b8aae194a075c00100d62294001813b000201ac45285a910fa000c37c808f01d504ee437809d01d71264554869909d613c444980eb108102de1e488a481332994452409182760baa033c46f08fa194a024c0490b4e16a443a404990f216cc44b40198952168a001c06b000222943968a65079216a40e2887d000609944f28841009221bc04e801900ce228200cc4fd04ae077400c818b112613bc150406789e21a62024c00100d622945328003079207142d4887d0e5a099442089e505fe038402488a700be224c4e784ef11721b540b588a1128a196427e88cf04bd0126000806b114a299400185a910fa0f240e280490b3a170413c827d052e17d417984010afe137a024c0030bea000403588a50b5221f439683c914ca000c132884101c207144f2805f112613bc44488a10776273c36a86cb0da619644ab867f01321c0c3ba847b00ce179429884bb097a0cac0c58a2d03b602dc01f86a706d60d4c3304003800201ac45288890122224c0c8886f000621044e78941027d000e000806b114a0f2440788890122224c0c8886f14f2229c04f81ff114213f453281c50b5221f41ac84db09621684586809d0e5a165c2c98003137a0a04241814d00b208ec1d98775057e11bc2f24003813a031c06c8003154e18d402488b71192077a0ffc09d000201ac58288a483230004444806b114a024444985a910fa0f2453281c503fe22e445084fd03222104428894c83230004048889300d6229442e882b0e56273c277819083ff0004444806b114a03840488893101e16a443e83c914ca071445382610b3a0bc42e085c30bb2176c2ee80a30c0a212c1218a0f087213641d288410656165c2be84ef03fe1c4414842618002222403588a50122224c2d4887d0792299419d8841139e13bc36a86cb0cb2255c04c800100d622941e485a910fa299419d884109de0714302884b0ac2288c2f2847708d6090a04cc00100d6229434c825f012a06543ba82d10f250246000806b114a16a443e83c914ca071427b84a914022104048886f14f2229c31e884d0b7613c445085090b2a0f6c2d14091800201ac45283c9095229940e284f709b2203c0b085a910fa2174415872b07a6168c31e8529114e08bc14082d7046a0c242bf86651286157445b88d3013202443c9845504bd08be000806b114a16a443e83d3079212a453281c5075e13dc4fa85a30c7a229c26c85290802036413083250b2a0624264822f067a17240fe423988e211d4208833d04720fda1afc411067a2c5a1a2c00100d622942d4887d079212a457e40eb8c7a0f2425485a910fa299420c80eb09ea28041ac8ac30466124c2a98826867b0d2c1a2835f0022004c191433b87a621442d14301895a168a142c1c70605064634c86cb013202444698b1903222dfa075c57b09520cf4558824281cb229c449886f11420394444406b800203ac035823d8baa203a072c0dd108101ae000806b0726039400087d515e621ba075c06b00021f542da889b01ca0a3c075800100d60e4c43789d511761b842e885310cae237c28085bf06021b441958991112604fc42040eb81ca0a3c0008a7910de01ac000839280d7039400080e101d62e6c40785830bfa1754035865110dd01ae39689e700d60a140faca1d113503ae0728001051e03ac4378a7913aa222432b88bb0bf2237c37088a10ba214c41aa85470a7e1e4c44981ab14b61b42075c28f000203ac45085130bf2084c48b888910fa05842d9889b038a08f2075c00113ce2104072828f05fe173407085830c0601ac213889b14ce16fc2d984e911260d5443e85d107a60cea072c001072221bc000836904b607d445388410bda17c451288a110a60584075879301ca224c28685650356133419585e90da10e46000839107271f542da85b71136236443e4391800203844f3836909321cb445382850bda21f42d9889b00d70e5c28081c500d50da647888a68603) (ReplayFast.packedGroup 6 0x1ccc019864a82eb00044d1811d02ea09040cf82570f15047640f82b9023a12720bac5ef05fe268c40f84d303a6034c2118a1b0b7e075c206817506e5074e43a887102b62054323403380660d8a0adc45d02b6074a068c0d104af095c1cb44b980021ec43d687e7000511ee44b8a170fa1075623d81d505021f9c11741d586c6077c0ea84b88463163c30140d183be286c0698a03084608c42df82fb0c060504068837386e6041a269cb290eda08e6069842314de16fc08184d30471192e2d285b10b060bfc39a81910e9e091e12386028c8f21e40b388328ac306445ad874f10521cfa151c771103e1ec20cfc2cd0ac226020b1c19f054504f60b1813c857f0a3c3dd4027857e009a1c9c9a3072513c627b84f08c7f13a44174571851e097a097c5f9025d045620a81148473108c11c41f3934607ca123c5f90ae10036006824681af0b0c06b463b851e29e20b8c1710dbd034620e80d0874b0b144a942fd85820bf2014c3a50051123e3c7848f0f6100e601c80db00dd18be4d283028c43055c04b80ec8c3713dc53d460d848227f4412460781c2143409787e111321eb41a381af1751148628681af13bd12d629084b48c0b0cc42fbc4ed097517a62c985e8879f1dcc05283ce8beb055c22c456591aa23b200fc27904fa1ff4041838d03de0aec16782fb017e089c00f81da822706bc137808f04d60bfc151881b0ac9035606a8113011905ae508816a8bd309bc2eec08f0b2d176e05a85ca8b331c240f0458989da16222cbc53f0662174437089c707d1092e125838d03b9164e276818b0b11162e120858a8b1f10c43ee4589866214fc56d87bc89a702bc0508326891f0b344c7848e86b7069c269412f838a0e5c20d812f06b60d922b8c501072e04bc088445788ae174a2b3c02b010602fa2b2c6210ee1093e15c824e8ac325242aec1a7033a06b4341455583160aea2a9c1a513710f3e1e787728aa3206c3b8454585ca1f4a2a0c9a304de06e40d2899f0b9514ce02981cd107514ae20f8a148a37254c5644509856e09ca207c6410c690f3e05a86fa80830104122c5c50572094c12282a8878306b40ce801487271ff40cc81da861b09bc0d6819d071a05ac06c83db13ca0234118840e848b09b4042826b134600ac0bf8aa682ef029405a8014827b09141e08913061904ce047826c826328243c7401b9196006a013c5c5072611bc3234021804e00840988133079e04f40bb4033859e09b41678953006513c6254848a88b3118c46b43b988b20ee425044e38a0229fa26cc3970e95134e0558b408997254c4a4862b0eb61a9a25fc50113c5127e1ea8b1088db127c48b4105816611b408283d706f709bc0d7837a822b04541e9861d03f62464533814b07660e0c23584bd95ca2c5a25cc4230b7e127e2898602893b1e9c4a987f112921b0224dc4ed0a860eec3ce44958f4e18743cf44938ec618743b3449192a625243f886ce891f0e64136439b8482074e0e988ca8687056c22f88d683030d0c266411d823a003c1cd411d8b8a0ae41cd826b030205fc2d182a9055a0f640a2811c891b05fc36b448789fe059a23dc0ab053511e60d281b90db10e6e2e2839b096500a6014834e88ef0b9416f87b686e70dcc190447188da119c082446d809e011c01b80b304de06740d787db07410416059810504de15cc01c819d14c20c8c1fb42a3837a2844256822d05460622233c0a101960412232c513130911560e284f70b2a260a1a6ca3f069a131221ec5b3100110e606981d6881b034c08181d714de028405783248813034c0818a6f0731093e15a87908207034c082810300f20552123c19b03b6091c127806e82eb05040ba82fa87df06740d686fc878f06740d686ce875f06740d686c2875b02bc137439f814202bc367439b814202bc5534399814202bc36c40f5938e03d2114c4db09ba12bc1144257838a1e8c280825685f313cc17c43938aa217921c8c3db01b202340a38ba6871b06740d686d886f709bc0d683a086db16fc27c860286bf058430d406587b60364032808c868b271c1db8954852f0714258819d045907be4a9826d03de09aa017c4b1052d0086010802f06f10a160078284867716bc419432d80060b3c4d2826d016a0cb219bc0a901762a9a196cb530d4d0bde54b88a480072e44000c0030792000c2d280010ea616a443e8a1714c908760e2825883df00ac36c4003800607bc44b85ad114907be00188a5000600043a785b10fa216bc10e41698096041a08cc17102d201ba072c119114d01865a288a08007018400085fd000606440ef82810846034c0eb861d064102de38d88a68007000403085f10bf617f417f8003072e039421184150e9a02dc3a840e596b62ecc0358433085603942d78861172621cc06e8832816f1d243a387431052037439f406b865a2222001c0010bf617f427987dd0006108c54e891703d60be401e80b680071f742798b5b000601aa0d8c1b1033e1b62085c29f053a0434087810b0c1a07ba178c1a9049e26b436c42d188e2194a150c4cb0ace1554329846913dd0a5e0e384da852306f44c940f781ee02c20bac06902e901860308291114a0a4e2d887d085230a0411780010fce07aa140cb4914750986247880e845f254403ac5b100e901860008061114a1d3c2d685af112e087650b887880c3000403087390433)) (q (ReplayFast.packedGroup 6 0x7e601482930052024c0fc80010f62092c43580e105fe096c1ba83d308220c3430580bb01520b540b586d9001b06f43fe82fb118a00321bac91503dd092e0148293005208e40148033113a096c2d6824a856700cc44e8093051e1ec42d682f70497225c52281c509fa0acc06c824a83f300a41498029111e00a411c80291146024c070825b07fa0d3c43580e908220dec57580bb01521e3c36c838d0a9625e40de81f90b321b8411884e10d5e247458b434f82a600cc196c89d13a20ace52281c509fa036401c838d00f5096e0148a96842b00a4072c2d7056500a6014821504b6039417f84f1016d096e58d80e50a1a16fc1fc871a842b00a410a825b05fe11b403a850d05fe11b410980e703bd0ba628685bf035e09bc1f880bb01520ca426442e78ab61312142c0bb01521bf212dc2150052109c533422d85fe089210ac001042a00a404980e105fe143412d87a510c614840d781610c060734142858105be0c2433380ad0b621f1449281bd04de1ab404782d5045a03ca142c0e1039a06bc431816104d60adc3b2845f0ebd096e2d882ff073616b4019850d01c20bfc2df8603086a07341af832c842b00a404980e1042a17e40f9824f806616c43e742158a1a04bc3f081de805300040144187851e0ba4173862c82930a3c0ab8095131a0c22014c25b012603840a487b306ea10540148285072e0c82014c41507a6224417f82d10b7e17e430584e1113e1dcc0ab837b072e01cc05d80a9113207ec37d85770906128c4a9819d142206f458b82d700520d3c2f583a30dea1bc4336867d0616162c11b8791049e061c10a43759636052612d809301c20bfc0a487ab0e3e2ed420a83d308da245c1cb85f909c201cc445888d123207ec14280db09462c5c21c83b1142206f40068aeb05f601a41ba43b187621e2221cc0f11705029e23a892907e603c405383228293096c04981490872038414288d9064110e60a48074881b0adc30c422d807e261a0a4c25b0126052417f85ad05a203840978415064217e42df81fb112a1384251853f162e17441958282830f061c116414984b603042d68b8100060bfc5228a3306c607140a4861906ca0adc11d440981722b2c305437395960dea168c41503960db41904285882a00120e5c41507a6072a12dc2850126038417f85ad0b62096c21a837310ce1f14168824686e716c42d6803306e622643e982d1113d0dce01980e106e6223443f81cd06bd0dce2d882ff06e60e6e112835f0f910dce01985ad01c20cb422d835f159a0cc4299432d91062204168c513038a1c1c30789e50afa293a142c5f905090a8e2a588fe850b16b40c8841b04b716fc1cb8867006621220c8cbb100660182049c191012608e600087b0846311a416841ff8b8a20820eac33d07e5024e049819103aa00042d685b100061eb40ff8794812700040c880930f490886211800283ab0644000873283230754149819103aa0884422828081ef03dc2a2422184b6024c0ea81f38b621f120eac25b012606440ea886b08e2105c17b41d584b6024c0c881d503d710ac23841d584ae18ca0c8c25b01261d0c3a78b630b5a136209ac0bb01521baa068c0af037209ba049c5ad0b62024c09a874e812716c42d785ad0066024c068811f8bda1eba068c0d1134617b408f40938b5a00cc0c887330f5e000c04987ac832316c42d785ad006603444d1811f032217e412b87510e8e158422d87e50d221b8404789c704de22c44dd41918322077c21185bf0bf214441908438823f1d3443b8239112903460f587d1050208bc3e7809388461f7a019c0010b4a047c06880f50066038417f80930f6216b42d785b100061eb43ca812f038a125428087070f5213c44f283bb0ade05843d584ed0a5e08dc12081dd0e161ddc0cd86c8823f034416f8abe81a3169407a80010b5a16c400187b10f2a1eb41fc8396812703d4068803305fe011414780930bde1ec207ac5a501e9047613d826b04da254c13b80d900562a9a07ac11d0526034401985af0b62088408f85ef02ae1efc3e489b708ba03d208ec0d1006603841f082ff023a16b417b8897038a007c259830c82eb0b3c4d281ee823b034401980e10b0616b402085ef023a05d409182cf04da10ec0e9c953158d05d61b18a4111021db4504861d08ba1e2c1cd8838823b077c142832d06c5010616b82df008103de16b82e508ee094c2e282b9057612cc154802b010a1232068c03301c2160c17f80010b5a16c42d280d10f621e543d6812f0c0503462c185a50b620bfc0688281045e1f4428087e10c0503462c185a50b5a0bfc06888a305ee225c0e289e504f21ff41c6811d052e0bec36c8235044e2414586870b111e084441e84e101ed04760e281f300f613dc281888f107a1c3c23187710bba1422068c58305fe091c2c185ad000200cc17f80b703be187441c85e91116181c30140338b5a169401984b9006616942d880d1050208bc3f387d081a3034401985a50b5e16b4000811d05ee225c20482a3091e286c20e893304820b5c442815b1079047601989a301a216942d785ad000204742c082df02e9034601985a50b6216b4068813588f60bda068c0330b4a16b425c80330b62160c17f80d10fa60a04117823110521f2c09a87be833f1abc37080b081a300cc2c182ff03aa0342019c5a50b62000439a81910e9e) (q (ReplayFast.packedGroup 6 0x2274006809301c20b5c16f85810be6094c4428437028e16b42f388970af601643b88067004d016604b80588053007c11c806b001a00a400f8727027e0442014c01f111e08e400f82930052007c3c7806b05fe05aa014c13f003e228c0498029110a0584035800d12f21b9c336837501ca16bc4f4830b10f2227411b8515022a0e341348064827f007c03580a7801a104c17b4029803e00a40c087b08053003400f806b005205e41a084250e4e024c09f81530f1e0a840db81a303161b640a483d7014e1dc20a9c13f003e024c147800d00d600a40bc8341114618340a9889d0dce141c32c84c9031615c209fc00d003e01ac01481790682109409f878f03560a820c0c01f0052003403584250e4e04420bcc4250b4212ac11888ac827f007c035800d00520d0421281530dce19b432c850f02f21dc423a89c9115a04fc2d0895e82f3024c147801f10aa1c944118157012a0c3c133823f030d054e035800d00520d0400f88a3084a174c41285d108a222742988713115904461a0850f035e1324571859d095a0cda014c01f0472007c451888f001a01ac21283e1012604440bc878f00521f4417281a70fd21dc40ab8a21061214c410886630796145412886e90b3615bc0744029803e223c0bc878f022201ac451800d01260bfc0c0858106ea069c165826f0ee202ec0548a910db20a5c014815281d317ac2d685af05ee120c44b80e914b90606035801f02f21e3c15a837482f3007c149801f114625e4373866d0222003403584250e4e024c072830902ae10243b840e5803e0392088c06b003e024c17f82890fa204443c7816b95d6069c13780bb01521b6414b89d082a7227428a82510229044600f872700d60034212840906ea0bfc10082d5003e228c049806b06ea25e437086af0dce19b42a5811105121f440068425081a1dc40ab89e90616227411b8515022a062c1c6826907ae0fdc19584c0822b09bc0ee80bb015206f436c4111803e024c14480e50fa101ae00f88a300d621ac08882928227154c23c81810db1044600f8239003e044a085c01f056501ae00f886b114601ac44285b10fa20d3c00f8093110a116c0b0858c80d7007c0358293001a106400f886b006622741e589d1016f0d6456184fb005e0ddc1be86d9067e239a035c01f05ed01564908649040d014600a81a10f1901062d084b10871007e006861d001a007c4cc85ed0852064200fc01f001a145c4fb800d01260384029861d0081007e00f800d05fe2c6c20f836d016d010600f809317620d7c03540298cca234c2d680b11115007e02a800d805208e40068111005216b42d888970fa207144f281ee801b024c0148041110a0584006811105fe0ae430882cf0ee2014400f810b05fe0a243e8830d02c6064a028c029001a0b3c3b882b90c22024c020888502c2044417f801f00a2042e5578667015a0a4c186808f017602a407686d9018e25ba028c01f001a0ae408880290126038417f82890fa2092c18680bb015209a436c896f037a0a5c06d859905f6146403480510725007e014800d0572044404980e105fe007a020c029001a01042f9889d00660dd4435401f8b5a16c444b87d1038a007c18640418052003408883fd0e4e042c08a886b01d211cc208843900820c0208ac029001a00cc07b410b8052003416787710c220444393888f022a054c23983d30822158c21c83f3071e0cac07b8179005200341678771057216043088093146219a433e866512ae198c32e82cd0f1e20f442a8725104613b42a182410b22130c1df81970215054e0498a310cca2304014888f107a2c044354115801a0ae408883fd00521c9c04980e105fe0a243e882b310d603a41868473082209a421c81bd052e16642f98518822300a454b40f78be62272014c00d01ee054c00180f7001a17bc08a80f7012603840148521007601d4030c34705d100a600685ed00c200340148093067617bc03a80c1141205ac280811082d72ed45ae84ed0a8609042d68af1110103de00680f7001a05ac0d781f90bda0aec12785ad10ce262c4b6877f0bc200b4139416b8052003404982ff03aa07e42f6816b042a093c2d6886703e61404383811109aa122a127c2ff0066093c2d688950e0e28cc1d58a44842b0bfc575871709660854432886310d21e0c2768bb9161d0856019824f02ee16b41b1889483f300342f6819083ab17bc006416b906200cc41d40418b3e17042e181d480530034014804101ee054e2f78114823f09040ca82be81ef00043d28033023d010600180298b9a010407b400d80520a4c01482390052228c0a9825b042a024c17f81af04d609bc0b1881b0ee205ac00685f510d6064e05d80a90db10036014825b05660034435416b835e09bc17f826b02c6206c3b88727012607e42fa886b032605aa0fcc7270566092c4358193854a0cda0b5c1af16e605aa0c6c1af1185061e0c9818d030d054e0148293005207e444288a305fe054c2c082df04b60d3c435800d00020d0c3d8877101720c32006c0290126038417f828f0f620dd4125830d017602a405c86d9001a0b521a7c093056619d2196c0b906e5054e01481f9110a228c10a825b02a60d0c3b8832d10d6103411c432d812618ec1a787b082a7024c0b0828f0566054c3d8886b06ea0ad43c789e90659092e049828f056605ac3d88b7910d5) (ReplayFast.packedGroup 6 0x9c00d833109de16ec56786cd0daa1b2c36984610cda234c33f83090a7205741bf86090ce61a2401a83c506cd02de31a88c1014f025c4754095938e1b84476409382ae006c22c40598f6205d43b84055832a053a020c7290ee500b6136895302ed0076184830702a20072013c01b0ce9007655a84570de5006e00d80210082009c091801d00ba0d8c143401d804e0104010801d114e0b5c1b485ed114200b402a80590fe60b3416c87930faa0d4413d86670123031c056862080b3009c09182d700420f8407080550fe60b643ea827b04d6159c1364055804e006c010801d114e0b5c129824502121f540648092804f008400e88a705fe1dd4013885300630b3c0e1402780421dd400d83fd003a229c04f80310bc2000c3ba82d701c2009c3f982d90faa09ac13680590c5d00c600d83fd0006008400e88a7003601041fe809f0e5a0b5c1f080e1059e179423e809508de1fcc12182d90faa09ac136862f134a00ac04883888037008400d8066804f045c31582ba8037008400e88a7004e178443e809f05ae00c41b485ed1142015408e845d012e0584010801d114e217416b82ff170a1f5416c82e105c627341298109003501560108031003a229c01385e1013e0b5c3ba805504ea09ac136827900b326940be805880ab008400e8369114e17b445085e10a62027c16b82ff170a1f5416c89cd0a4a0aa40b6824303ce15a43c98bbd0aaa0152018c021003a229c01385e110fa027c16b811d0131009e010802700cd00b60108066804f008443e801d114e0b5c02083690bda2284013827b04f2036401685e304d600c4136402d84f60364453809f0bca0b3c3ba8a110c3a18ac353884104de0eec01680c511261434266402780420074020836902c2229c2f688a1013e217416b82ff170a1f5416c82e105c6273412980270212114404a8775012e006a04ac8a705720aa40f3844504a617b4450836905fe045c094847d04e2090c0c5817f03ee1a9c3c98bbd00a201542a1889280830254010804111490256010809880830b5c020409382c2025c310840f010102460c2800f07bd02162d387b0803702043218641015a271c332869f01e60fb41f1801a81031174092406b8b561ec200ec021003a019e00087b480cb16a43d8401d85ae008400e87f305b60b7416c87d500ca0104452406580420f84070827900ce019451981de80cf22240b0845b0ba61cdc37086e5138e1a9425083b700ce25cc1f2808f065609bc51981d1039e0d742df83790869019e444845b10ba1cac2e682ff07fa14ac42083bd0c2a1a6c1ab8a47159e023c19885411125019601087e10bf222840108a2b0a1a17a4449401d803a008442e4059816a2b1413b8aa680a302d40dc8270808328cc1e44031805605f4353401d803a00840ab83950ee9007601082d700a20804018828900ba2bb413b804100b20aac154826d04f202140c1801d071200ac135405d852a0a2411687d08083171c2e480650e5a1f543ba8243014a284405a8380806300c40208051043e00c4231802100ba019c09b812080bb118c04b86e70c8a049c102805680630144018830f0cca234c4128031061e1994474802100ba01aa018c05d00a20a640108241047e087c040806b0fca1b9c372861f0d4a00c404887ec8103014410f823f0482017401082e30102019c2db86e50d4a1b844e386e70c3e016403580310fda185434d83570266291a033c45700ce15342eb408180a2090402e802108b601ae44488a10bf22292033c23f0a7a184a02ec0510042019c10f805c80cf0144010806700bb0c3c33288d300b9019e0288299004208fc2d5805d0dce187c01882eb026e03b4047806585361dd202ec5d10a961dd40c6889280b30adc3ba405180422bac3c940418aca0c3a019c2090ea900be0d9894900a100862d2800d803e0a4c006801f005200840178033068211cc2128179115a0f542af8480805f007c11c801f005200840178771059e0dd2017c02f0067007c019827500420f8400683610b5e16b42234033803e029c010402f803e00a407b800d003e00a4010802f084a11cc04981570246223c39380e100661ec41478095023e2a0c3c78581057a07fc0f885570ad2194c1ea849f023603c405e806f07ba02141e684a5055a08341058080806700340108425005211cc0498157003e0f8439380e500660c2c33185ad0dd203a444b856f0082071402e809c80670904098402f884a11cc2cf868110b5009e2e282b90bc9008600f8293001a007c4358033113a008428380290ab2009c3b885f3000216b417b87b1112e044c1ac80a50721009e006801f10d600cc44e80210a0e00a42ac8093004e221400085ad05ee01643d888970906044c1ac8ba6804f007c4358033113a17cc0144021803e0a4c00f8239004e007c4358033113a00a4006809301c20bfc0328771059e17cc2d682f7112e13ec56183590af600bc033881b00410196013801f10d600cc44e800d0126055c04b806b110a1174032834507cd01ae006801f10d600cc44e8027079601962d682f7016e225a013c01f0472007c4358033113a00a4006809301c20bfc01380650ee20b3c2f984370b5a225c27d83590af600bc033881b0722008613880210db10196085801f001a024c0ab83090cca230403289b71109019620c82f6804f00a400f886b0066)))) (q (q (ReplayFast.packedGroup 6 0x6403041c3948a018204ec09d00c106fe4228060836f0e5c030405f80be01820d5c26500c1068e527806083431c1c03041978b2a01820c8c77f00c1022e0458060831b0d8c0304187846601820c2c82900c1060e1b2806083031f74030417f839201820bec96d00c105e651a806082ef27e40304175940201820b6c1bf00c105ae258806082c30714030415d89e601820adc4fd00c1054e27b806082a3140403041498a0601820a3c4ff00c1050e27a8060827f137c030413d89ba018209dc4db00c104de26b80608267133c4664131895e0182097c4a900c104b62678320825322cc0304127801a1a9a01bca690e5a00343868a690e4e144c01d8037126d04964d18704824304b418e814304c5047e1e9841707e9018603080010f59024e0498916823b118c3bd406180c20a0208dc0bb04e503de22e821681eb271c07b406180c20f2444b406180c209ac08d886701ea201c00b811f0e9503d608d8867113603d4440806104da074c030826b023e048c2f8889905fe2e5c08d886700c209ac136802b0e9602fc041827d03a216fc48f85af1072107c43a411b80c209ac136802b122a0472030c5b900c222042fe811a81eb17f42fc889b100e03d444a406189320184433812105860b14160876d11321e2c22e85fb112a045437089c7024a049c41c891f0e96108c5d641258b7e266445a84e10249049e2198a8d0e9504963bd883880c316e403082c5023501862dc81270eda1c8444c89e7107207ac3a58125082a01844458043112a17ec08d41278586046a092c1eb0e96279c41c85b90e4216fc45a884900860cb43b641218b72046e08d8806823f09b44a4802b023b254c35d411b801a226a08bc53f0bed03361ed80cd0815045622f8796805f1e34160802f04e5044e2d68b9a822302a41bd410b88c6173c372809707d503de3508900816f02dc07b410996ee1d72028c26101d22e6440482190e722e7435c8b9b00a21d745bb87ff02b2117c2f681090e7a1cdc244811280a3014446e80e880a3086439c810b0f720894028410b81d22e6440482190e72042c3be8b9b0d7217b45ce8111081a1cf43ae845f02b2042440289790dca1a94480811385a22002088c0e904321ce4085877d0d722e743ff811516ee03c615b875c80a303a410c873902161df45cd8b9d0d72014440280f10eba0adc08940f192f21b94352827504321ce45bb845f02b21ffc48080051001014640482190e72042c07486b9173a1414028840d0eba234404781110dce245c30f80f080a3086439c810b01d21ae45ce87ff16ee1d7415b8051134a2c243674111817202ec054875d0d9e117c50285528217042c4048b9d02221ae208acb9d10121ae45cc85ed0ffe000422d8b7700e21e643ae880104d609b44d2852b00561fe45d086cf16122012088c1110ffe00045bb87990eba044e13589a5078d044628981108217098440485ed05aa0b4c3be8b9d02161ffc39e810901721fe4402826f0a9625e40c586e10d5e022440384f90223245c153410b901217b416982d50efa2e7435c8b9907c2116c03888010a561fe40858ba11009042e2f685050a8209a405280b50d9e12b43b0410990121414023870d122e0182023c0470ffe02cc08940478222011c406810904c1011e08883b50222143408580c10b9a044421e88070952135c08884a907c212440d7877f0992131c0238349041e0792085c10b0223088c3fc811102270a9c130842302050446402808f01560284057875d0d9e0444401890f138e1b8450f880d144a16b41538261100e071c501411181561d740478805066217bc1e1880c82130424085c50b02cd04262e68b9d0b0604241f080c105f2077a084c5ef153a108c50180d30b7e16140eb40f7812e0cba079c00d10de005c3a940f1865e2002074c0010f310396006878f0be21df205ec0bd04d5036e21589e707410326402880d12f21df2062c1b9034a0c9a05ec9150ab9024e03981fa800b10544cc891714ce01cc00240918ad204ea040c45f0739016e00087ae808714fc36e4035867a0b9a013c0010eed006e06384e51419005e00d802105fe038400b829510a622940e680531142009c5048793048200c43ba88410bde056c44440278042005c14a88a501c2073402e82ff114e091c013889314ce180c20d81f4804f008400b8295114a03840e682ff00a6210445085e910a5005e0108067004200d445380170036009c018877502ae0c241e486670122291201ac02100ce008400b80930eea1734396801b05fe009c0e182cb056e1e4c2d483c910fa0a5c5228a33038a036c06c82fb0c56183401a85cb044e270c0ed40358042005c0498775004e070c2e6882b0e5a217417f83fd0086224c2d3803480870adc0d78163133a176c1374027804226c400b401d8a7e181200bc021003a222401388a1017a229c00b87750062019a00bc16100360c2433586a50772199c05686651182190433180211056217404b845d0102049c48680f3154204f446583ed087e005c02184970c4a18a4337867100b60ce429d81e90aea147205ec2ff0b9a180a00ec021114a007443e80e10b6e1f5409781de803b1264010802711422294415885d0e560da400e841b13321f84533839710820d5444986b11135009e01088a5004217e44448027177d007600d86b50d5e19b4370801c806b) (q (ReplayFast.packedGroup 6 0x36c57f8265058a0e9443782ef04da027c0438083038619e42d181eb026617941c2824480531dd44078099005208f445240298eea1fcc04c80290452228205bc16514aa080a014c0b70f26209437086af0db619742a380050e56169c12981c911260b5c27589d90b52063c43e829f053a12ec0d5810f021a07b40148840816f02f40da82fd10de224c04784630c6d026605b809903b21e4a05bc8a116a2001445285a910fa093c0b0815b13ca18ac4714099800a02ac3a981150a8e1b8436e89c71082026445285a703560c1204cc0ab0ea6279c053886e800b02ac05b886f0faa16dc43e80050131036e16280d1922a254c315811b0d4d032e15c8639057502de0558753002e203c3ea85790eea16ac45285d50be22d4405b88a7123e210205bc0ab0ea6005c40785f10af208f4029861d114e1dd405b887c815702ac52b88a48157032c43780d11126088c42084cb01b602ac3c9835b059a1dd445384630216228423285130b7e03fc137410b81ba14fc08540ab823a02ac407411d81b6132c06580d10446210443788930c460b1416085fb0eea229c3c988a108c6152c06e810b843e042a06dc4cb01960344111884110de224c0d3879301b6203c16282c30bf6229c3ba811d1141036e0d387930157034411180aa81970344059820b136a06b406580db1149032e4da862b016629940ff80cb10fa16cc0e140d1835e03444da886e81a309440d783e104c608bc06886a7095a0a44027876084c714341278152845f08bc1da8098823b13b408e41718142032c0b841d78386032c0eb424587160912113c5a702c104161068219018103e6224823e8157210444982271126210417f88a109da150c055824b09360a0435e877512ae09dc43780f9016610ac2f1826307f502ae420889311420da410f80ab020a21ba055c59301550a06018824a844f089c2f688a70a961744370828110de144c49142818662116c34640ab84ee1dd4055826e84ef09dc450824109da150c4ed8369043e118c08542778662089c2f6845d1492229a133c2c504e5098e19586850985007e2e6863d04ce098c2dc801f035e000449a402980520c7a13ac029151d018e031886a84e3039c0b089e5018107360b081cc84c7098c11c81af04cf000431e8263001a170c2e0859d0b9a24d457f880b103a14345094265858a09aa131c5a50c790986225844d0b45094e0a981af124a07240b0831103b909460d7897c805300a41288854805316e4129885904c2210c014845b15ee0ea2130c26304ca0984423426584a207ec42a42638b5a2172130c5af10b900a61298855043a1fec014885c84b70f4c25e4259835e05da12bc143025e2702129c85d04a600843fd425384a217c442a42518b4a217201ac383006901562a18054849f16b44ae424b8932180a123c4990c01091624c847e8487126421a423f89320eca062c4a7018905ce0b980c4846710740624231885e0312116c4a3018908a62ff80c4844f17e4062421f8862031210ec5fd0189086620d80c48423109c062420f8bde0312106c42d018907ee20a81b683cf0c0c04581828253072c09441d9834e25da05ec201058202f20e3c19d04dd031600087a9018a07ec442417192ce05c408c8165134204020b3c1470b7d042e0ec81b6818b03143a3816700c2042c431842b0209042e062874702ce01840e3800707c2042c43f81a50321042e1068167021603143a38061106a14fc19884ed0506079a0b3c10b018a1d1c0e3800f07de09bc0598863041a02ac3b48463000e083c256850d02ce1d82107c863018a1d1c106887f044614fc0ec883483cf174410641c7818a1d1c0e3897d075a1bf20e3c0c50e8e08340c581af10fe042c0e38061106a06fc2c48862838f06bc43f820d115e042e2dc820f0d7103160628863002e200c10685370ed21ae4085887f0a7e015a085c20d018a218c00b81e70d72200c29b8769035e071c036832b0215031610c80c483cf16b444440c5836e031443f820d082a10a441a80c103ce084414288030d7209bc17e84ed03160a8c3c340c594ce105421480c1043205740978137043a168c1eb80c5125508762dc8529111200f400688028433084410ac5ad047908462dc820f801a2222106c1fb110a0834401800d06d108360fd88850be2221a0ffc417020507ee2d28888824f012c0b28126839707240258164823f10540db8a6700b604b42dc811f10120034450411f83f617f4090814b03960ecc0ff84410166047a090c415122e01cc48c4015815e252400a4037806e0482062c0370189082e01b8aca83a300dc0e84119806e0462104c037066d06ae01b81aa840f00dc2e54205806e0962101c037040507fe01b87ea82ff00dc0bf4199806e06620fcc037064507de01b832883eb00dc1c341f3806e0e220c3c037064d05ee01b838082cb00dc0bd407f806e01fa093c03702c901be01b806e824b00dc131406d825e0574264403d8bf616f40c3403b824e16943534037806e16d40924037806e07cc036803d007605440c1813b0a4e15fa0f9ca690e4d0186243806083e3186c03041ef84ae01820f5c4cf0969039e073806083d3138c03041e7897e01820efc22900c1075e22a806083ab0be403041d3852e01820e8c21d00c101262678048839b241403041c9946601820e3c2c900c1071626781de8033) (ReplayFast.packedGroup 6 0x1d1400087330c3a1cfc06e874907c206bc28685af0e8a18742fd873f04d61d341608319004e07942a387c30322008c0364073808e1ce2035c91500761b3a032c06b0007000c03f87ae8007000c3da807d04322e3a001c7b500061ccc5c7842300c9000e3da85b9001a24d43da80a30eae000c3d280e100e60d842dc800d0f32116c06e87ab0152173c46980030f4a1ed42dc800d0f3201cc1b080e101461d5c06e87ab01521af422985b10f2a017e138816100bd02a629885470272009a051c0030f4a1ed403983bb0b72003422e80f70d3e1fdc49a40038006105403e40918a3e04da046c0e30f3501ce039879f083e000a03cc0170e650196032807880ff16e42fd8799001a1ed203ec7b500f716b40db40798f2a16d40db407393321e7a034c1f90991018e4f08771043a278403187730ee201a43ba85ad0b5e054448b876680d31dac3b280dd164e124a031c5f10ee100c601887d080b3117c10b4037803e0062012c31d013a00dc09280c3004a2a6a026c16102920132019c5ad0391009e52f8026805312b4014402780d2018c0138059049601cc55c851b00d2009c02c8063049601cc55c803280e701ec039805902b201a43c8845f0f1e018c3c9878d0dca1a94465890100f21e0203dc05900d2287c3c840798c3a1e12039c0730e61018e031878e80e701cc03c877d013a16d43bc4079801a1e4a039c78f00e61e240f783b501dd01ce3c7807300c21e02039c78f037e1e0c02c80690f220374031878c80b31e3c10e805880d303943c940638bf601663c9800d0ef900c6127807300aa00c441e405582c2052413c804d85ea05940928a36806301fc051804d006205841b08059111e01540318239039209bc13282f3017602a4540820707a605ac0c481790a5a07f2031c161011a08e202cc1610392054c1388165036201ea02ac07f0e9e21ac051804d0f1e01543d88063011e025c3b880591216164c45140638f620a2c198881907d2062c4e382650dc203aa02ac86b032a018c32a8054809b01340b281c8809b160c0268153049a058403481a904fa09e417b89e50db20bc40cd816b14e201e403b807d0afe04fc2018405080202ac05780910bb2177c130844e815f15ac12383a7018902ae189821a809b09340b0858703c6279413c816505e60134060813b027a04c42bf40a3913a056c0b082390ffa06640ee808d871a279443c85af000902161a380c101ce06ea03fc04900e701cc405406f838204f411a827880cb019402585b303dd0196032804b80de028c0258423011a01ce00688a480df028c1138a028097028c069896f00de012c32f80cd030d012e0518a0302c2169c051806f01a625bc192804b020603f42338a0302c204b44cc823880df028c50181610096040c07e80b700fe02bc01581e500e601bc5354073816e012c0518141015601cc32f83d9047d01ce05b804b00fe028c08180fd005607940578a0302c201be0398084809702dc05180d3020e013c0258a0303820584065806e815702dc05180d30466280c0e08161017a055403780ab019705340968a6a817b012c0b98106816f286c05140ad80021eaa046c0a3013a03a4069896f013a070c13d839f02061084096808d0ae61b3a046c1030466034c1ed808d174e051407c40a3813a2004010887c813b02742d380498146034c4b3804912de0464083810108460e6411c40a381460272024c049039e012c0b2827e8157013c11881068093027402480ab0382046405680a38b66028c04e40ad81a605a405b40ab840a049c0ed4049813a01240b28315009607942de824e8093027450d827b019e03ec09281e50b7a0122051c5ad10f902160008084813b05840e8809d0396076a04ec1d1025205840bf8069014605c40ce81ad14060272051c1611406000a04ec1f303ee15fc04e403981ce075c0e681c30392030402582350071027e1eb81868133026415880f081332b843eb4089815202ec0bd408181ae1d62033c00500cd00c60b0825c8053143c4b8400581561d4c002802905fe005c43780d10062224c46880bb0152058c01d40318062093c05587530052005c437808104de18ac105803113ce044420a81c48103001400d88a714121e4c05587530052005c43780bb015200ec04085ed13ce2844450884105ae13b4120854315e20da2040c24f006302ac3a98029002e21bc002801b114e032c01882ff031a074c0b088a50102028c10440818052001425b80990075006e00280ab0ea600a400b886f01a20bfc00d818b034e06bc31582690f26224c1eb854b013e22944f38841022210540608081081a174437086af011203540e481610476060a040c029013e229400280ab0ea6005c437801b0c560f5c4f38111042221040d78893034e1e4c2a580d104d21dd4040818c813f006c31580050b4e058404cc9e50609006e00280ab0ea600a400b886f01a20bfc13780bb015200ec00d81631125006e002802901561d4c00b886f04de02ec054803b037a02e42e682ff003622940c689e7068e04b4420859907a6105420385131142092c1168b170656067c08b401b800a00a40558753002e21bc13780b90eea023c14a81570132199c51882d70392006c13d4099815a242407685bb018e13940e14029901e15e440780050132229c01482b10c6209b44cd80830c55026640780050156))) (q (ReplayFast.packedGroup 6 0xee0538953114615444a5403780ce169402d8031806200ae2d88066804302743e2401382da064a003c0071015003e0568067001e1694447400f802200ac4488021100a003c053801300961d2410e8005149a223436e89e7106d004e015889100422014053800500222934432805700961d22007c005002200ac4488a4d0122254c3a48037001e1adc13980bb167e004a01bc00501221d24008802b1122293448a826d10ca015c052402b804217c440240178b4a019a007c1ad033a1ada004c0091039001e0748017001e203400380a100a201cc0db899914ce1fe4051880500c6010c10a4017802e001c050841508520304215801d0e31003e51280070142003c533841516c1003e51280070142083c2d78801082a003a00ec00502c2079a00bc0070142105421e400f800e02844cc85af1002024c090814b047e0e0c235825a800f03a40288011007e005c003815d025e003c00e8aad101a151c40886e1138e06bc042401d801e00fc003801700e62ddc40681af0bc207c2007c007007e006c0db4007900a005c0088051001e2ab440680710dc21abc00e8017001e2ab4402801100e21b94352805100e6203401f80990ff200dc0af845b028e1b844e386e70c9a1b6c34a80070a86011c00287f5036e0614400897307ca026c19a85b70f7209bc0e1816100ea031c045813d06a60dc41ff81e3090a08dc0c58274801f201401f800f0ff200ac01bc20d036d00ae0398097007e2ddc22e8159101a289403b81851001001e402803f00e6023c00380af001e1fe40c28167041a20045bb845d02b201dc5dd400f816a01ca003c017011e00fc02383e1001e001c0558aad101a00ac3fc816712e60832015c0510b2e201200bc03f04da005c135895300561b3c04181c2802f09b401f807304d600ac00b8805034a060405786cf0036021c5bb80371019005e136826b0056062c039805d0f72023c01f81b712a602bc01d820d041e005a01dc03f00e601443458b7708ba1fe44068185144a00ec40040b580a20cc43458ad5041e2032057c013014a1b3a01fc03f0c3a10f201fc0af0b5a01443fc84e9002214340d7823d144a0eec406854708b6204430b86e1046e19ec0f28ad9007e13441b540af8b5a1fe40088051100a150c35886b311be24440398097011e014411e80dd101a2ab413640ab824602fa009c0b50025029e1618012814b029400940a384160dea012c15d00490136097804c812b00845c6405d80ba0252050c0210ffd02563dc8225051a202a044c0890a9100d61c280348043008403340918fe20244139819d12921ada048c7f10142254c35b408d895a06944b84085899209bc195808f0f3501fe3e280a70e6901ee000806a80eb0584181406b80061ec2032c0650f29018e05c801280bf15dc31f404b8096019c02f8423013a01d202fc0670b720034023822080b7001400a404b836e00b62d680668053039c06083fd0096017a013c0e702a60584097801913ea00a2009c01313c21dc200dc005041a084408281d48027006c009800500c61dba009c01b043a016c01380130ec9009e2868ae6804b04bc0c0803d012205f2009c775000a1dbc00983e108b62ca42d785d3076a187424986e10dca1cbc1dd867b138e1a9446585ad03aa01b41a9832b0119006e2dc875d001a1dd2009c1af00f900162dc85830002000c002800d0bf60142004c01300110046012801b0b720044079806b00f60214016802680ef03d41f3406b802200942dc80f300361d0c03b807300d61d42008c5b901c200bc008809500e501ae011875280b717c43b9404987a21fe2016c07f005a042440640258146009403f804900d602ec02d8272814717c4012c02f004900ee0ac890115ba0cba012c0a300360044028858304950046012826a80130044004803a815302cc09a4017802e01443fc880d0d9e14fc0a789a50d661d7446f80a680f70094013401b8b72083c00d821d041e01cc406822b0eba2bb403d401b801a006c45340a38b7202560068004810b03cc3ff407b803608742dc800d0ffe084403d407184020322013c16f004d01be100856c80b706cc013402f834e009a016c2cb004d00961608026802b0054529889c802b00542dc8024802b00b43a680010f5e00bc44f82c5074a252400a80aa805f00b43a6822300e201bc016874d05fe016c3b7883b005e02144464071805a1d3417f81b7084601c443b402f8662118c00087af09ce02541f6808f0ef600ba016c06f0b72038400087af005a028c3b7406f96ca02bc3e782ff0152279c060811302a205840c1806f0276022c0d140af96ca02a419940ab8782099a054c61d023d016e02d802d858600b2051c89d0e9a005c5ce8809043a028c4e386e1143d028e3a68017101226dc10e408580e20ed443b40778be201da03fc2cd004d01de3a980210e7101360dc8143141501264c7802680530f4c1eb809f0182065c014404580061ec42d287b4804b2284006805080170ff45ba800b0b660632005c5b30b7201241fe815102c2002c16182c7063207a438581c9009a0212005c16102a216e4024875107fa0bfc03b862f0bf608745ce83150636095412481df114e000c022827f0016084c012886d08a223ba03bc5b9009205440b082791502078c13e831702ca037c03b812a8047008c2fd874c80fb000400140238b5e) (q (ReplayFast.packedGroup 5 0x34009845d002e1d4441f809702b2232c34f88c107da0cac00e803a802f2bb4011401390da20c417687428017002400e800a801f1e8c09b803d070a147c019400b80020544005400d800200242dc8007014e00c2005c03b004a0dbc2df400980fa0006004800b000200240b08029006e00fc540400180120004005c039009e0122000c00d00060284000800a801b003c004400b80f21e62001c003001601f2001c0090006007c013400980ce1694149400380020024001800b8b72001c0a88213003a0092004c00d008a004c0048029009601040a48051009a00bc04f800b0112148c03740098052010c0ad8019006a005c0288047013e0024005826103ea110c157893a80330084015802c801700640054035806a002a01cc03900150146046800a8037006c0054027804e002a012c025001500a6014800a809b0134005404b84ae002a00fc01f001501260eb800a808f153c0054043825e002a020c177001500fe0ba800a807701b4005403791a2002a019c34d001500c6492800a805b1324005402b8372002a010c34b001500760d7800a802f0d040054013801a003e005805500510036032800d001e002c059812f02a627d40d78251038e01a2007c00b04b2002c097815313ea06bc0f0816d015209ba003c00700cd003600580e1025e005c035815313ea06bc0bb826f00260782003c00d000d002e03385a50062002c008807a8017005c0188067001a001c10e803700ce002c007807b00620034003803b0a86008402588250dc61b9433e86a5005600b41dd8453036e054420a8213003a1cd402c8080805b019c2d785ad03f620ca010c00b00f600c4033800d000e00ec01b800f005a13b41dd80dd00561f140108033036e05440e481c302c2090c18a80d9075e0772019c03700ce003c2a18534805b019c018800d000e00ec01587bf006616bc17988330b5a06dc0a881c302c2068420080d9034604ea005c067001a001c018821d0062019c00680070016012c2d8802d036e05442f88415042600743e9400b8062025401f8067006e01ec018800d000e003c1dd8043036e17c4005887b08461d4434580a70081010e00780370a86017c033403f806200ec033800d009100ee01d89e7006100ee0188067001a001c01f802d00c200dc007803b01621b844e380550b6201fa01fc03100ce0034003821d00ce00c401d800d000e012c30e85f110da1d44313887a807700c4033803b001a001c01f802d00aa16c4040403f806e003c035819501622dc4373865900c2014c12f403b80f600ec033800d000e029c4a9803f00ce00342f880068077019c0068007007601ea01fc3cf04d9) (ReplayFast.packedGroup 1 0x670b5a00042dc8007000217c400180010b72001a001c00102a2000c02185bf0016003c005800102a200242df80670036001400180150022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443123 : (runProg 6 (evenMask 217) (s2443123,get4 s2443123 0) p2443123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h30 h44 h58 h59 h64 h84 h89 h92 h122 h127 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2443123 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4071,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,Z2205,(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨Z386,Z4148,Z386,Z386⟩,(R (R Z1393 u89 89) u123 123),Z2379,Z3661⟩,⟨(R Z593 u92 92),Z1611,(R u84 Z2682 84),Z3904⟩,⟨(R u65 Z847 65),(R u101 Z1890 101),(R Z2858 u127 127),Z4005⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1143 7),Z2258,Z3341⟩,⟨⟨Z469,(R Z4164 u127 127),Z469,Z469⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z2461 u44 44) u64 64),Z3760⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1672 1) 37),(R u101 Z2732 101),Z3930⟩,⟨Z895,(R u101 Z1936 101),(R u121 Z2942 121),Z4023⟩⟩,⟨⟨⟨Z159,(R Z4113 u127 127),Z159,Z159⟩,Z1197,(R u101 Z2304 101),Z3452⟩,⟨Z489,Z1537,(R (R Z2566 u49 49) u58 58),Z3829⟩,⟨(R u71 Z739 71),Z1752,Z2765,Z3950⟩,⟨(R u84 Z948 84),Z2031,(R u121 Z3136 121),Z4039⟩⟩,⟨⟨⟨Z290,Z4132,Z290,Z290⟩,(R (R (R Z1311 u25 25) u30 30) u58 58),Z2346,Z3610⟩,⟨Z546,Z1558,Z2647,Z3876⟩,⟨Z777,Z1818,Z2794,Z3967⟩,⟨(R (R u84 Z1020 84) u92 92),Z2117,(R u128 Z3199 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4075,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1102 u30 30),(R Z2219 u123 123),Z3318⟩,⟨⟨(R u65 Z424 65),(R Z4152 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1400,Z2388,Z3689⟩,⟨Z599,(R (R Z1629 u30 30) u64 64),(R u84 Z2686 84),Z3908⟩,⟨(R Z859 u89 89),(R u101 Z1899 101),(R Z2880 u64 64),Z4011⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1165 71),Z2263,Z3373⟩,⟨Z476,(R Z1495 u89 89),(R u121 Z2516 121),Z3764⟩,⟨Z685,(R u101 (R u65 Z1704 65) 101),(R u101 Z2740 101),Z3936⟩,⟨(R u84 Z902 84),(R u37 (R u7 Z1962 7) 37),(R u59 (R u57 Z3002 57) 59),Z4027⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4117,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1213 84),(R u101 Z2317 101),Z3528⟩,⟨Z503,Z1542,(R Z2591 u122 122),Z3854⟩,⟨(R u71 Z748 71),Z1757,Z2770,Z3954⟩,⟨Z961,Z2049,(R u121 Z3150 121),Z4043⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4136,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1331,Z2356,Z3617⟩,⟨Z563,Z1563,Z2653,Z3880⟩,⟨Z790,(R Z1840 u44 44),Z2799,Z3973⟩,⟨Z1027,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3231,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1121,Z2250,Z3323⟩,⟨⟨Z443,Z4156,Z443,Z443⟩,Z1407,Z2409,Z3713⟩,⟨(R Z621 u5 5),Z1634,Z2690,Z3916⟩,⟨Z873,(R u37 Z1906 37),(R Z2885 u64 64),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4105,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),Z2268,Z3386⟩,⟨Z481,Z1527,(R u121 Z2529 121),Z3780⟩,⟨Z703,Z1726,Z2753,Z3941⟩,⟨(R u84 Z906 84),(R u101 (R u71 Z1997 71) 101),(R u59 (R u57 Z3012 57) 59),Z4031⟩⟩,⟨⟨⟨Z189,Z4123,Z189,Z189⟩,(R u84 Z1221 84),Z2329,Z3564⟩,⟨Z526,Z1546,(R u59 Z2611 59),Z3862⟩,⟨Z764,Z1763,Z2781,Z3958⟩,⟨(R u84 Z1000 84),Z2061,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4047⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4140,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1339 u89 89) u122 122),Z2366,Z3633⟩,⟨(R Z571 u44 44),Z1582,Z2664,Z3884⟩,⟨Z801,Z1853,Z2807,Z3977⟩,⟨Z1051,Z2158,(R u128 Z3303 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1127,Z2254,Z3333⟩,⟨⟨Z454,Z4160,Z454,Z454⟩,Z1447,Z2435,Z3746⟩,⟨Z635,(R u128 Z1647 128),Z2694,Z3923⟩,⟨(R Z887 u20 20),(R u37 Z1913 37),(R u128 Z2900 128),Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4109,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1184,Z2274,Z3436⟩,⟨Z485,Z1533,Z2553,Z3806⟩,⟨(R u7 Z723 7),Z1735,Z2758,Z3945⟩,⟨Z910,Z2025,Z3052,Z4035⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4128,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1227 84),Z2340,Z3570⟩,⟨Z535,Z1554,(R Z2642 u123 123),Z3868⟩,⟨Z771,Z1799,Z2790,Z3963⟩,⟨(R u84 Z1012 84),(R u121 Z2102 121),(R u128 Z3186 128),Z4051⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4144,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2373,Z3653⟩,⟨Z576,Z1591,Z2678,Z3896⟩,⟨Z811,Z1867,Z2815,Z4000⟩,⟨Z1067,(R Z2168 u122 122),(R u128 Z3307 128),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4072,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1083,Z2211,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u65 Z415 65),Z4149,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1395,Z2382,Z3663⟩,⟨(R Z595 u92 92),Z1623,(R u84 Z2683 84),Z3905⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),Z2859,Z4008⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4097,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1158 71),Z2259,Z3351⟩,⟨⟨Z470,Z4165,Z470,Z470⟩,Z1475,(R u128 Z2464 128),Z3761⟩,⟨Z652,(R u101 (R u65 Z1692 65) 101),(R u101 Z2734 101),Z3932⟩,⟨Z897,(R u101 Z1937 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4024⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4114,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1198,(R u101 Z2310 101),Z3454⟩,⟨Z490,Z1538,(R Z2567 u58 58),Z3830⟩,⟨(R u71 Z742 71),Z1754,Z2766,Z3951⟩,⟨(R u84 Z950 84),Z2034,(R u121 Z3137 121),Z4040⟩⟩,⟨⟨⟨Z293,Z4133,Z293,Z293⟩,(R (R Z1312 u25 25) u58 58),Z2348,Z3614⟩,⟨Z557,Z1559,Z2648,Z3877⟩,⟨Z778,Z1830,Z2796,Z3968⟩,⟨(R (R u84 Z1021 84) u92 92),Z2135,(R u128 Z3200 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1106,(R Z2220 u123 123),Z3319⟩,⟨⟨(R u65 Z428 65),Z4153,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1401,Z2389,Z3708⟩,⟨Z602,(R (R Z1630 u30 30) u64 64),Z2687,Z3909⟩,⟨Z864,(R u101 Z1901 101),(R Z2881 u64 64),Z4012⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4101 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1167 71),Z2265,Z3382⟩,⟨Z478,(R Z1496 u89 89),(R u121 Z2519 121),Z3775⟩,⟨Z699,Z1712,(R u101 Z2742 101),(R Z3937 u127 127)⟩,⟨(R u84 Z903 84),(R u37 (R u7 Z1971 7) 37),(R u59 (R u57 Z3003 57) 59),Z4028⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4119,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1215 84),(R u101 Z2320 101),Z3531⟩,⟨Z522,Z1543,(R Z2592 u122 122),Z3859⟩,⟨(R u71 Z749 71),Z1758,Z2771,Z3955⟩,⟨Z969,Z2054,(R Z3155 u127 127),Z4044⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4137,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2361,Z3618⟩,⟨(R Z568 u44 44),Z1579,Z2658,Z3881⟩,⟨Z796,(R Z1843 u44 44),Z2800,Z3974⟩,⟨Z1028,(R (R Z2142 u41 41) u58 58),(R (R Z3235 u61 61) u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4085,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1123,Z2251,Z3324⟩,⟨⟨Z444,(R Z4157 u127 127),Z444,Z444⟩,Z1410,Z2412,Z3715⟩,⟨Z626,(R u128 Z1636 128),(R u84 Z2691 84),Z3920⟩,⟨Z881,(R u37 Z1907 37),(R u128 Z2887 128),(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4106,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),Z2269,Z3390⟩,⟨Z482,Z1528,(R u121 Z2532 121),Z3782⟩,⟨Z704,Z1728,Z2754,Z3942⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),(R u59 (R u57 Z3013 57) 59),Z4032⟩⟩,⟨⟨⟨Z261,Z4125,Z261,Z261⟩,Z1222,Z2330,Z3566⟩,⟨Z529,Z1548,Z2630,Z3863⟩,⟨Z765,Z1765,Z2784,(R Z3959 u127 127)⟩,⟨(R u84 Z1003 84),(R u121 Z2093 121),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z4048⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4141,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1340 u92 92) u122 122),Z2367,Z3645⟩,⟨(R Z572 u44 44),Z1584,Z2675,Z3885⟩,⟨Z802,Z1854,Z2808,Z3978⟩,⟨Z1054,(R Z2164 u122 122),(R u128 Z3304 128),(R Z4064 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,Z2255,Z3335⟩,⟨⟨Z455,(R Z4161 u127 127),Z455,Z455⟩,Z1461,(R (R Z2456 u44 44) u64 64),Z3757⟩,⟨Z641,(R u128 Z1652 128),(R u37 Z2710 37),Z3924⟩,⟨(R u84 Z891 84),(R u101 Z1932 101),Z2908,Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4110,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1186,Z2276,Z3437⟩,⟨Z486,Z1534,(R (R Z2562 u49 49) u58 58),Z3823⟩,⟨(R u7 Z725 7),Z1749,Z2760,Z3946⟩,⟨Z915,Z2028,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4036⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4129,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,Z2341,Z3582⟩,⟨Z538,Z1555,(R Z2644 u123 123),Z3873⟩,⟨Z774,Z1813,Z2791,Z3964⟩,⟨(R (R u84 Z1017 84) u92 92),(R u121 Z2106 121),(R u128 Z3187 128),Z4052⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4145,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2374,Z3654⟩,⟨Z581,(R Z1603 u127 127),Z2679,Z3898⟩,⟨(R u1 Z817 1),Z1868,Z2833,Z4001⟩,⟨(R Z1072 u69 69),(R Z2169 u122 122),(R u128 Z3308 128),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4073,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1092,Z2214,(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨(R u65 Z418 65),Z4150,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1397,Z2383,Z3665⟩,⟨(R Z596 u92 92),(R Z1627 u30 30),Z2684,Z3906⟩,⟨(R u65 Z853 65),(R u101 Z1892 101),Z2866,Z4009⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4098,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1161 71),Z2260,Z3352⟩,⟨⟨Z472,(R Z4166 u127 127),Z472,Z472⟩,Z1477,(R u128 Z2471 128),Z3762⟩,⟨(R Z675 u30 30),(R u101 (R u65 Z1698 65) 101),(R u101 Z2736 101),Z3933⟩,⟨Z899,(R u101 Z1938 101),(R u59 (R u57 Z3000 57) 59),Z4025⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4115,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1202,(R u101 Z2311 101),Z3458⟩,⟨Z492,Z1539,(R Z2588 u122 122),Z3831⟩,⟨(R u71 Z745 71),Z1755,Z2767,Z3952⟩,⟨(R u84 Z952 84),Z2035,(R u121 Z3138 121),Z4041⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4134,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2351,Z3615⟩,⟨Z558,Z1560,Z2649,Z3878⟩,⟨Z785,Z1831,Z2797,Z3971⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3209 u122 122),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4077,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1112,(R Z2221 u123 123),Z3321⟩,⟨⟨(R Z436 u89 89),Z4154,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1404,Z2392,Z3710⟩,⟨Z605,(R Z1631 u64 64),(R u84 Z2688 84),Z3910⟩,⟨Z869,(R u101 (R Z1904 u69 69) 101),(R Z2883 u64 64),Z4013⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4102 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1169 71),Z2266,Z3384⟩,⟨Z479,(R Z1498 u89 89),(R u121 Z2523 121),Z3776⟩,⟨Z701,Z1723,(R u101 Z2746 101),(R Z3938 u127 127)⟩,⟨(R u84 Z904 84),(R u37 (R u7 Z1973 7) 37),(R u59 (R u57 Z3010 57) 59),Z4029⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4121,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1219 84),(R u101 Z2322 101),Z3534⟩,⟨Z523,Z1544,(R Z2593 u122 122),Z3860⟩,⟨(R u71 Z751 71),Z1760,Z2773,Z3956⟩,⟨(R u84 Z997 84),Z2055,Z3158,Z4045⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4138,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2362,Z3619⟩,⟨(R Z569 u44 44),Z1580,Z2659,Z3882⟩,⟨Z798,(R Z1844 u44 44),Z2803,Z3975⟩,⟨Z1032,(R (R Z2143 u44 44) u58 58),(R u128 Z3301 128),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1125,Z2252,Z3328⟩,⟨⟨Z452,Z4158,Z452,Z452⟩,Z1413,Z2415,Z3716⟩,⟨Z628,(R u128 Z1641 128),(R u84 Z2692 84),Z3921⟩,⟨Z882,(R u37 Z1909 37),Z2889,Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4107,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1175 71),Z2271,Z3433⟩,⟨Z483,Z1531,Z2537,Z3783⟩,⟨(R u7 Z710 7),Z1729,Z2755,Z3943⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),(R u59 (R u57 Z3014 57) 59),(R Z4033 u127 127)⟩⟩,⟨⟨⟨Z264,Z4126,Z264,Z264⟩,(R u84 Z1225 84),Z2332,Z3568⟩,⟨Z531,Z1550,Z2632,Z3864⟩,⟨Z768,Z1773,Z2786,Z3961⟩,⟨(R u84 Z1006 84),(R u121 Z2096 121),(R (R (R Z3183 u30 30) u58 58) u61 61),(R Z4049 u127 127)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4142,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1341,Z2368,Z3651⟩,⟨Z573,Z1585,Z2676,Z3886⟩,⟨Z808,Z1860,Z2810,(R Z3979 u127 127)⟩,⟨Z1056,(R Z2166 u122 122),(R u128 Z3305 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1132 7),Z2256,Z3337⟩,⟨⟨Z456,Z4162,Z456,Z456⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z2458 u44 44) u64 64),Z3758⟩,⟨(R Z647 u69 69),(R Z1653 u92 92),(R (R Z2722 u49 49) u61 61),Z3926⟩,⟨(R u84 Z892 84),(R u101 Z1933 101),(R u121 Z2939 121),Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4111,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1191,(R u37 Z2285 37),Z3439⟩,⟨Z487,Z1535,(R (R Z2563 u49 49) u58 58),Z3827⟩,⟨(R u71 Z733 71),Z1750,Z2762,Z3947⟩,⟨(R u84 Z945 84),Z2029,(R u128 Z3095 128),Z4037⟩⟩,⟨⟨⟨Z284,(R Z4130 u127 127),Z284,Z284⟩,Z1302,Z2342,Z3589⟩,⟨Z540,Z1556,(R Z2645 u123 123),Z3874⟩,⟨Z775,Z1814,Z2792,Z3965⟩,⟨(R (R u84 Z1018 84) u92 92),(R u121 Z2109 121),(R u128 Z3188 128),Z4053⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4146 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2375,Z3656⟩,⟨Z583,(R Z1604 u127 127),(R u84 Z2680 84),Z3902⟩,⟨(R u65 Z840 65),Z1869,Z2839,Z4002⟩,⟨(R Z1073 u69 69),Z2170,(R u128 Z3309 128),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1098 u30 30),(R Z2217 u123 123),Z3317⟩,⟨⟨(R u65 Z422 65),Z4151,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1398,Z2385,Z3666⟩,⟨(R Z597 u92 92),(R (R Z1628 u30 30) u64 64),Z2685,Z3907⟩,⟨(R u65 Z856 65),(R u101 Z1898 101),Z2869,Z4010⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4099,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1163 71),Z2261,Z3372⟩,⟨⟨Z473,(R Z4167 u127 127),Z473,Z473⟩,(R Z1494 u89 89),Z2483,Z3763⟩,⟨(R Z678 u30 30),(R u101 (R u65 Z1703 65) 101),(R u101 Z2738 101),Z3934⟩,⟨(R u84 Z901 84),(R u101 Z1939 101),(R u59 (R u57 Z3001 57) 59),Z4026⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4116,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1209 84),(R u101 Z2316 101),Z3488⟩,⟨Z493,Z1540,(R Z2589 u122 122),Z3832⟩,⟨(R u71 Z746 71),Z1756,Z2768,Z3953⟩,⟨Z958,Z2048,(R u121 Z3149 121),Z4042⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4135,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1314 u30 30) u58 58),Z2354,Z3616⟩,⟨Z560,Z1562,Z2650,Z3879⟩,⟨Z788,(R Z1839 u44 44),Z2798,Z3972⟩,⟨Z1023,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u59 Z3230 59),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4078 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1117,(R Z2222 u123 123),Z3322⟩,⟨⟨Z440,Z4155,Z440,Z440⟩,Z1406,Z2408,Z3712⟩,⟨Z609,(R (R Z1632 u30 30) u64 64),(R u84 Z2689 84),Z3914⟩,⟨Z871,Z1905,(R Z2884 u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1171 71),Z2267,Z3385⟩,⟨Z480,(R Z1499 u89 89),(R u121 Z2525 121),Z3778⟩,⟨Z702,Z1724,Z2748,Z3939⟩,⟨(R u84 Z905 84),(R u101 (R u71 Z1988 71) 101),(R u59 (R u57 Z3011 57) 59),Z4030⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4122,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1220 84),Z2325,Z3563⟩,⟨Z525,Z1545,Z2594,Z3861⟩,⟨Z758,Z1761,Z2780,Z3957⟩,⟨(R u84 Z999 84),Z2056,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4046⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4139 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2365,Z3620⟩,⟨(R Z570 u44 44),Z1581,Z2661,Z3883⟩,⟨Z799,Z1846,Z2806,Z3976⟩,⟨Z1038,Z2145,(R u128 Z3302 128),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4087,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1126,Z2253,Z3331⟩,⟨⟨Z453,Z4159,Z453,Z453⟩,(R Z1416 u20 20),(R Z2432 u127 127),Z3742⟩,⟨Z631,(R u128 Z1642 128),(R u84 Z2693 84),Z3922⟩,⟨Z883,(R u37 Z1910 37),(R u128 Z2894 128),Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4108,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,Z2272,Z3434⟩,⟨Z484,Z1532,Z2541,Z3801⟩,⟨(R u7 Z722 7),Z1732,Z2757,Z3944⟩,⟨Z909,Z2011,(R u59 (R u57 Z3015 57) 59),Z4034⟩⟩,⟨⟨⟨Z267,Z4127,Z267,Z267⟩,(R u84 Z1226 84),Z2335,Z3569⟩,⟨Z532,Z1553,(R Z2641 u123 123),Z3866⟩,⟨Z770,Z1791,Z2788,Z3962⟩,⟨(R u84 Z1009 84),(R u121 Z2100 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4050⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4143,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1388 u89 89) u92 92),Z2372,Z3652⟩,⟨Z574,Z1590,(R u84 Z2677 84),Z3895⟩,⟨Z809,Z1865,Z2811,Z3999⟩,⟨Z1058,(R Z2167 u122 122),(R u128 Z3306 128),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1137 7),Z2257,Z3339⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z2460 u44 44) u64 64),Z3759⟩,⟨(R Z649 u69 69),(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3928⟩,⟨(R u84 Z894 84),(R u101 Z1934 101),(R u121 Z2940 121),Z4022⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,Z1196,(R u37 Z2291 37),Z3446⟩,⟨Z488,Z1536,(R (R Z2565 u49 49) u58 58),Z3828⟩,⟨(R u71 Z736 71),Z1751,Z2764,Z3948⟩,⟨(R u84 Z947 84),Z2030,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4038⟩⟩,⟨⟨⟨Z287,(R Z4131 u127 127),Z287,Z287⟩,(R (R (R Z1310 u25 25) u30 30) u58 58),Z2345,Z3591⟩,⟨Z541,Z1557,(R Z2646 u123 123),Z3875⟩,⟨Z776,Z1817,Z2793,Z3966⟩,⟨(R u84 Z1019 84),Z2112,(R u128 Z3198 128),Z4054⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4147,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1392 u92 92) u123 123),Z2377,Z3658⟩,⟨Z587,Z1606,Z2681,Z3903⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),(R Z2856 u127 127),Z4004⟩,⟨(R Z1075 u69 69),(R (R Z2192 u41 41) u44 44),(R u128 Z3310 128),Z4070⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443123 ok2443123)
