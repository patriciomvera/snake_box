import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (lf 125905424130181) (lf 1695943) (lf 909419)) (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (lf 1433647) (lf 48934106603545) (lf 2056315)) (node (node (lf 30238247673875) (lf 16107724912) (lf 30238247673875) (lf 30238247673875)) (lf 846776247694688404) (lf 53332690051153) (lf 3383707)) (node (lf 1302559) (lf 1613893) (lf 7047258153) (lf 3178821))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (lf 100617059377319) (lf 8855446076609906966672) (lf 13577312605488242360368)) (node (node (lf 3288473609) (lf 100067638165556) (lf 3288473609) (lf 3288473609)) (lf 401455) (lf 14832853147) (lf 208915598884972)) (node (node (lf 118208171532435) (lf 16644694136) (lf 118208171532435) (lf 118208171532435)) (lf 9076626847213796245654) (lf 1153045214564942032) (lf 3375385)) (node (lf 2214846489) (lf 1630279) (lf 16175145129) (lf 3342673))) (node (node (node (lf 1105927) (lf 1105987) (lf 1105927) (lf 1105927)) (lf 97318121824393) (lf 51133264076821) (lf 811091)) (node (node (lf 10134659219) (lf 12214460470) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 68725987057741) (lf 1153060609606779068)) (node (node (lf 10330573011789929414664) (lf 136354475212896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1116994424494424216) (lf 1876069) (lf 3424553)) (node (lf 2617548835) (lf 876623) (lf 62129722712165) (lf 3277151))) (node (node (node (lf 92919001325701) (lf 16644104312) (lf 92919001325701) (lf 92919001325701)) (lf 3959775267) (lf 52232775720983) (lf 16577650871)) (node (node (lf 46732801155093) (lf 125356808634426) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 1135028616763703500) (lf 141303889133792)) (node (lf 3959676955) (lf 105015844126878) (lf 1062977070778040484) (lf 3424567)) (node (lf 55528894275619) (lf 5436448781) (lf 139104396091627) (lf 3457383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026919682161262724) (lf 62128917192781) (lf 131407344681134)) (node (node (lf 1302673) (lf 102265856147496) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 66526963769429) (lf 8389615675)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 170427993702438) (lf 53332689952801) (lf 3326217)) (node (lf 10805829787) (lf 55531042021381) (lf 66528037642341) (lf 3260743))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (lf 819750800901554310) (lf 5704933395) (lf 141303419347121)) (node (node (lf 82209907429036952849055752) (lf 12080242740) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288670225) (lf 14698569883) (lf 141304224768237)) (node (node (lf 7895918115861830975622) (lf 123159530176596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974297) (lf 1153045214564843680) (lf 3522841)) (node (lf 794657) (lf 13356277897) (lf 7449976939) (lf 3424597))) (node (node (node (lf 581639) (lf 1695879) (lf 581639) (lf 581639)) (lf 97318121808009) (lf 12544200348022960848916) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 6241820749) (lf 210014909087838)) (node (node (lf 101715094462613) (lf 138553766936676) (lf 101715094462613) (lf 101715094462613)) (lf 1414197357163462682) (lf 13134568226422340206628) (lf 3391789)) (node (lf 11476967587) (lf 1679555) (lf 8389501035) (lf 3440993))) (node (node (node (lf 10268844169) (lf 98966247473176) (lf 10268844169) (lf 10268844169)) (lf 129205167022243) (lf 52232641372183) (lf 25233924184)) (node (node (lf 46732801122309) (lf 1695811) (lf 46732801122309) (lf 46732801122309)) (lf 169328347856916) (lf 6510338135) (lf 3219847)) (node (lf 102815008776339) (lf 2621472) (lf 7449944103) (lf 3359035)) (node (lf 29139809902597) (lf 7315496973) (lf 139104396091597) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 12396644407632502292496) (lf 62129856913489)) (node (node (lf 1433735) (lf 13892911144) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 12691900403601495457816) (lf 8255135803)) (node (node (lf 84023517438318590189256710) (lf 14362992726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 135802505339063) (lf 12986944728738600452128) (lf 3260687)) (node (lf 12819095707) (lf 15369609413) (lf 136905372803301) (lf 3244363))) (node (node (node (lf 4630683653) (lf 11274616839) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 14698586323) (lf 9445818464107210014896)) (node (node (lf 11879587985) (lf 123157382692916) (lf 11879587985) (lf 11879587985)) (lf 3288670225) (lf 68725987057755) (lf 139105067180221)) (node (node (lf 13745439023113) (lf 138552693194836) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297241) (lf 7181475939) (lf 3391773)) (node (lf 6509830161) (lf 127557309087940) (lf 16040960235) (lf 3424599))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 120960574963908) (lf 2056419)) (node (node (lf 3556941843) (lf 138550679928886) (lf 3556941843) (lf 3556941843)) (lf 12282405043) (lf 123709890978005) (lf 210014909087838)) (node (lf 101715631349897) (lf 9224218816401005428890) (lf 13134568226422339960868) (lf 3375413)) (node (lf 15235080355) (lf 1925327) (lf 68727060930637) (lf 3375461))) (node (node (node (lf 1140957189) (lf 13087473688) (lf 1140957189) (lf 1140957189)) (lf 3288686629) (lf 12617996332616565440534) (lf 141303956300009)) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (lf 103915996995733) (lf 105784551419033653416149022) (lf 3285391)) (node (lf 2214813717) (lf 565315) (lf 1612349146718289990) (lf 3350935)) (node (lf 6778429477) (lf 14832738501) (lf 1135037413930598604) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 3691372583) (lf 132506252353741) (lf 62129454063665)) (node (node (lf 927837191354318982) (lf 125355600674856) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 8255152219) (lf 16846250171)) (node (node (lf 118207768879251) (lf 15302516836) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 141302345474257) (lf 3211543)) (node (lf 14966841503) (lf 125908377247941) (lf 136904835899561) (lf 3457357))) (node (node (node (lf 13221568645) (lf 12214255623) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929608) (lf 14698569875) (lf 9445818463007429755056)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 8389369947) (lf 141304224522429)) (node (node (lf 48930482233365) (lf 136353804124246) (lf 48930482233365) (lf 48930482233365)) (lf 136901614182553) (lf 15772459235) (lf 3260711)) (node (lf 123156108132504) (lf 127557309087880) (lf 16040943787) (lf 3359067))) (node (node (node (lf 22541666164741) (lf 15301927012) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 120960574849172) (lf 1728691)) (node (node (lf 3556974613) (lf 13893058618) (lf 3556974613) (lf 3556974613)) (lf 12550856883) (lf 139103322218709) (lf 141303956250849)) (node (lf 828746454143238280) (lf 16912982202) (lf 130307766132933) (lf 3506485)) (node (lf 1351717) (lf 1053962173398220994) (lf 7315693645) (lf 3539301))) (node (node (node (lf 630797) (lf 117657945423896) (lf 630797) (lf 630797)) (lf 7315267621) (lf 1108003719927611542) (lf 1153058410315186360)) (node (node (lf 810731505810817156) (lf 15033983072) (lf 810731505810817156) (lf 810731505810817156)) (lf 103915996881045) (lf 1008928926708908190) (lf 3449251)) (node (lf 1279039888104259596) (lf 1614019) (lf 1612349146315407398) (lf 3473729)) (node (lf 125905424130211) (lf 647239) (lf 7584211051) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (lf 125906229436549) (lf 1827023) (lf 7449960495)) (node (node (lf 647215) (lf 138548666662936) (lf 647215) (lf 647215)) (lf 3288719403) (lf 66526963769431) (lf 1024123)) (node (node (lf 47830433718291) (lf 16643981379) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 53332690051105) (lf 3178761)) (node (lf 2214846487) (lf 55531042086981) (lf 8121098345) (lf 3227973))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (lf 100617059360931) (lf 1728595) (lf 13577312604388730732592)) (node (node (lf 5435957257) (lf 102266661453876) (lf 5435957257) (lf 5435957257)) (lf 3288719401) (lf 14967070931) (lf 208915598884956)) (node (node (lf 118209782145171) (lf 16912449615) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651826838) (lf 1013431976714698912) (lf 3408153)) (node (lf 6509830175) (lf 12027664488512300269574) (lf 16712016041) (lf 3277139))) (node (node (node (lf 73735) (lf 1597575) (lf 73735) (lf 73735)) (lf 101716168335497) (lf 12544200349672429731908) (lf 811059)) (node (node (lf 10403094675) (lf 13893025846) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 6510321741) (lf 1139548160517701820)) (node (node (lf 10330573015638421454856) (lf 138553498501216) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1531963) (lf 59930430971941) (lf 3457321)) (node (lf 2885984291) (lf 876635) (lf 68727060930667) (lf 3342687))) (node (node (node (lf 10268778629) (lf 16912449543) (lf 10268778629) (lf 10268778629)) (lf 7181131819) (lf 48934106488855) (lf 2039929)) (node (node (lf 3556941829) (lf 131953878499386) (lf 3556941829) (lf 3556941829)) (lf 1482805) (lf 1826911) (lf 3162371)) (node (lf 3959644179) (lf 105015575691422) (lf 1044961022799544484) (lf 3473719)) (node (lf 3557105701) (lf 6241755205) (lf 139104127639781) (lf 3539303)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 53331750395921) (lf 1974385)) (node (node (lf 1433745) (lf 11274838056) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 53332287332377) (lf 1007723)) (node (node (lf 47832446984211) (lf 14227767375) (lf 47832446984211) (lf 47832446984211)) (lf 170427993702422) (lf 53332555800609) (lf 3162383)) (node (lf 10805829783) (lf 11953868503918561476612) (lf 62129454227497) (lf 3342663))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 5839151123) (lf 132507057660081)) (node (node (lf 10805715081) (lf 13893009460) (lf 10805715081) (lf 10805715081)) (lf 7583703081) (lf 9224371956933029675162) (lf 141304224768221)) (node (node (lf 7896026205551422750854) (lf 125358553464916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297269) (lf 1153045214430625952) (lf 3195163)) (node (lf 2214797329) (lf 14027382921) (lf 7315742763) (lf 3490133))) (node (node (node (lf 1122439) (lf 14227767303) (lf 1122439) (lf 1122439)) (lf 101716168319113) (lf 12544200349672429617172) (lf 2023651)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 8389369941) (lf 25636585582)) (node (node (lf 101715631349911) (lf 136355548954736) (lf 101715631349911) (lf 101715631349911)) (lf 105016045559979) (lf 107598382910851810972958756) (lf 3440941)) (node (lf 12013838499) (lf 1794253) (lf 68727060930661) (lf 3490145))) (node (node (node (lf 11342585993) (lf 100065759117336) (lf 11342585993) (lf 11342585993)) (lf 128654538793122) (lf 12617996333166656897094) (lf 206716307046488)) (node (node (lf 99516071190675) (lf 1597519) (lf 99516071190675) (lf 99516071190675)) (lf 1387137825643986964) (lf 6510338079) (lf 3227907)) (node (lf 120409073868947) (lf 21475229728) (lf 7047012391) (lf 3391803)) (node (lf 55528894308389) (lf 100344827939109294114897932) (lf 139104127590605) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 3154452519) (lf 12396716465226540220432) (lf 62129856913457)) (node (node (lf 1433759) (lf 116559507521576) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 12691900407449987498008) (lf 16980599019)) (node (node (lf 84023517546408279781031942) (lf 15033172047) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107859607) (lf 12986944728738332016672) (lf 3326223)) (node (lf 14966579355) (lf 15369674949) (lf 16175145189) (lf 3260747))) (node (node (node (lf 4630814725) (lf 11275395112) (lf 4630814725) (lf 4630814725)) (lf 10920688686960707141640) (lf 14295916691) (lf 8892402629997261095088)) (node (node (lf 14027071633) (lf 125356405981236) (lf 14027071633) (lf 14027071633)) (lf 7583703081) (lf 6510321755) (lf 139105067049149)) (node (node (lf 48929945346069) (lf 123159664394326) (lf 48929945346069) (lf 48929945346069)) (lf 101716973658265) (lf 6778806307) (lf 3440925)) (node (lf 123705863954585) (lf 114362498449544) (lf 15906726115) (lf 3490135))) (node (node (node (lf 1122313) (lf 15033171975) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 120960574963860) (lf 2056403)) (node (node (lf 5704425491) (lf 12482797626) (lf 5704425491) (lf 5704425491)) (lf 12550840499) (lf 139103322218715) (lf 141304224751857)) (node (lf 6789122479188201341064) (lf 9224227823600260169882) (lf 130307766132963) (lf 3391797)) (node (lf 12013887651) (lf 1794243) (lf 8389533805) (lf 3391845))) (node (node (node (lf 139277) (lf 10201194520) (lf 139277) (lf 139277)) (lf 7315267627) (lf 1108007568553951430) (lf 141303956299961)) (node (node (lf 117108257235077) (lf 14362001475) (lf 117108257235077) (lf 117108257235077)) (lf 103916265447589) (lf 123710025195735) (lf 3326211)) (node (lf 6241345557) (lf 581699) (lf 1612349146718289958) (lf 3375425)) (node (lf 6778298373) (lf 15906480325) (lf 1135039063399366860) (lf 3506545)))) (node (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (lf 88858040197222780681601030) (lf 16175079633) (lf 13577312605488510992464)) (node (node (lf 1187857) (lf 131952670539816) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 6241869851) (lf 16846119099)) (node (node (lf 100615985504407) (lf 16107044943) (lf 100615985504407) (lf 100615985504407)) (lf 7010591510958326464662) (lf 123709890896033) (lf 3227927)) (node (lf 1318945) (lf 125907840311429) (lf 15638241449) (lf 3490125))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 8043744303020015894674) (lf 1007715)) (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (lf 97318457376912) (lf 53332555767885) (lf 139104127525053)) (node (node (lf 10330320810210796666888) (lf 138552827412566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 833265998702641304) (lf 15369789603) (lf 3326247)) (node (lf 123156108132496) (lf 127557309071496) (lf 15772442795) (lf 3178845))) (node (node (node (lf 22541666230281) (lf 16107044871) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 1761367) (lf 1126035161941164210)) (node (node (lf 5704458261) (lf 116560715481146) (lf 5704458261) (lf 5704458261)) (lf 12282388643) (lf 139103322218701) (lf 141304157634800)) (node (lf 828750302635278472) (lf 16912982196) (lf 128108474179749) (lf 3522869)) (node (lf 2751766563) (lf 5436448837) (lf 8389501005) (lf 3359079))) (node (node (node (lf 253969) (lf 123155503644696) (lf 253969) (lf 253969)) (lf 1351106279309082636) (lf 1108007568553853078) (lf 140754200477880)) (node (node (lf 954846693886673028) (lf 15301640259) (lf 954846693886673028) (lf 954846693886673028)) (lf 846777897163571364) (lf 1004422578034032798) (lf 3482023)) (node (lf 1279072873855795220) (lf 1630403) (lf 1908841) (lf 3506497)) (node (lf 125906229436579) (lf 778319) (lf 925807) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (lf 810740302977712260) (lf 1958095) (lf 909359)) (node (node (lf 9961593105864873607174) (lf 98967321215016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 53332287348761) (lf 8389615723)) (node (node (lf 30238650343447) (lf 16644595832) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 53332690018385) (lf 3211529)) (node (lf 6375612447) (lf 46734412128261) (lf 7584161833) (lf 3342661))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (lf 783718705347707014) (lf 5839167571) (lf 141303419347177)) (node (node (lf 3288604689) (lf 12080144436) (lf 3288604689) (lf 3288604689)) (lf 7583703087) (lf 16846151899) (lf 1711436586065690716)) (node (node (lf 118209782210711) (lf 16913129596) (lf 118209782210711) (lf 118209782210711)) (lf 9076653868811560468630) (lf 1153045214564941984) (lf 3424537)) (node (lf 270361) (lf 963883583311200390) (lf 1117024664621449384) (lf 3375445))) (node (node (node (lf 188423) (lf 1695751) (lf 188423) (lf 188423)) (lf 128105521160359) (lf 12544200349672429731860) (lf 679987)) (node (node (lf 14161191059) (lf 116560447045686) (lf 14161191059) (lf 14161191059)) (lf 3557187619) (lf 8389402717) (lf 1153060608667254972)) (node (node (lf 10330573015638421438472) (lf 131956697071716) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 67623924883483) (lf 57731139018789) (lf 3522857)) (node (lf 3422871587) (lf 12175328519692063703106) (lf 68726792478821) (lf 3375457))) (node (node (node (lf 11342520453) (lf 16912539772) (lf 11342520453) (lf 11342520453)) (lf 58827831861283) (lf 52232641470487) (lf 206716307046488)) (node (node (lf 5704425477) (lf 136351925076026) (lf 5704425477) (lf 5704425477)) (lf 1387137825643986964) (lf 53332690034775) (lf 3187075)) (node (lf 6107389979) (lf 21475229728) (lf 1062975421309026468) (lf 3506487)) (node (lf 2751766533) (lf 7315497029) (lf 139104396091621) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 62127843418129) (lf 62129856946281)) (node (node (lf 1695889) (lf 13087604776) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 66526426865689) (lf 1007707)) (node (node (lf 47832447049751) (lf 14228774996) (lf 47832447049751) (lf 47832447049751)) (lf 1396146124410372118) (lf 12986944728738600517712) (lf 3211535)) (node (lf 12819112095) (lf 11953940561512599404548) (lf 66527500738601) (lf 3162443))) (node (node (node (lf 4630618117) (lf 10200743943) (lf 4630618117) (lf 4630618117)) (lf 26940786663461) (lf 102157552558725185994768402) (lf 141303419117745)) (node (node (lf 11879456905) (lf 116560312827956) (lf 11879456905) (lf 11879456905)) (lf 401425) (lf 1810525) (lf 141304224768189)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 1859683) (lf 3244315)) (node (lf 53328528744465) (lf 15637995657) (lf 7449960491) (lf 3539285))) (node (node (node (lf 1237127) (lf 14228185172) (lf 1237127) (lf 1237127)) (lf 101716705222793) (lf 121510330785989) (lf 2023635)) (node (node (lf 29138736029715) (lf 131953610063926) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 8389369933) (lf 25636585566)) (node (node (lf 88520954912905) (lf 138554572243056) (lf 88520954912905) (lf 88520954912905)) (lf 9224227824150620029098) (lf 13134550210374361710628) (lf 3457325)) (node (lf 15235063971) (lf 1925325) (lf 62129722662989) (lf 3514795))) (node (node (node (lf 11342651529) (lf 102264782405656) (lf 11342651529) (lf 11342651529)) (lf 128655344124075) (lf 12617996333166656897046) (lf 206716307046488)) (node (node (lf 117108257235091) (lf 1695939) (lf 117108257235091) (lf 117108257235091)) (lf 1387137825643986964) (lf 6376087639) (lf 3252619)) (node (lf 102265185853586) (lf 21475229728) (lf 7449894951) (lf 3440955)) (node (lf 55528088969221) (lf 14027432133) (lf 1135039063399416036) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 3691323431) (lf 12396716473473078771728) (lf 62129856716849)) (node (node (lf 1695903) (lf 117659019165736) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 1794139) (lf 16980599003)) (node (node (lf 87421443301523) (lf 15034081376) (lf 87421443301523) (lf 87421443301523)) (lf 105015642841255) (lf 12986944727638820388896) (lf 3457297)) (node (lf 12819095703) (lf 14295801989) (lf 132506789388457) (lf 3342667))) (node (node (node (lf 10000343173) (lf 12080021511) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929636) (lf 14698602707) (lf 9445818464107209818288)) (node (node (lf 14027202705) (lf 131953475846196) (lf 14027202705) (lf 14027202705)) (lf 7583703057) (lf 68725718605909) (lf 141304224653533)) (node (node (lf 18143619768329) (lf 125358687682646) (lf 18143619768329) (lf 18143619768329)) (lf 136901614280873) (lf 876643) (lf 3473693)) (node (lf 123705863905425) (lf 1044949476048404616) (lf 15906726059) (lf 3211609))) (node (node (node (lf 13745036271621) (lf 15033491552) (lf 13745036271621) (lf 13745036271621)) (lf 8560118005452542083208) (lf 117112082825364) (lf 1859795)) (node (node (lf 46732801122323) (lf 13087752250) (lf 46732801122323) (lf 46732801122323)) (lf 12148170915) (lf 139103053766869) (lf 141304224751841)) (node (lf 720660063086346376) (lf 139100906021045) (lf 130307497681061) (lf 3424565)) (node (lf 15235113123) (lf 1925315) (lf 68726792429645) (lf 3424613))) (node (node (node (lf 5167521805) (lf 13892780056) (lf 5167521805) (lf 5167521805)) (lf 2885984269) (lf 999917328870719638) (lf 141303956185273)) (node (node (lf 117110136316053) (lf 14362894422) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447573) (lf 123710025195679) (lf 3350935)) (node (lf 2214764557) (lf 680003) (lf 1612345847780524070) (lf 3408193)) (node (lf 55528894275589) (lf 15906611405) (lf 1957999) (lf 3539313)))) (node (node (node (node (lf 873787397950718084) (lf 3539325) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196643) (lf 15101206673) (lf 13577312605488510992432)) (node (node (lf 5435957261) (lf 136350717116456) (lf 5435957261) (lf 5435957261)) (lf 16040583343) (lf 104576584825608357357961242) (lf 2072701)) (node (node (lf 118208171548823) (lf 16107823216) (lf 118208171548823) (lf 118208171548823)) (lf 9076653869361651925158) (lf 141302345474209) (lf 3277079)) (node (lf 2214846489) (lf 125908377182341) (lf 16712081641) (lf 3178833))) (node (node (node (lf 13221666949) (lf 12482723847) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 1744981) (lf 1007699)) (node (node (lf 3422724115) (lf 12214362166) (lf 3422724115) (lf 3422724115)) (lf 131953275027600) (lf 68725987057749) (lf 1153060609606910172)) (node (node (lf 84628054144109948558278664) (lf 125359358771296) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1116994424628740264) (lf 15772442787) (lf 3375401)) (node (lf 123156108083344) (lf 647245) (lf 9224444023324234498218) (lf 3211615))) (node (node (node (lf 9739988966106397196292) (lf 16107233392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3959808043) (lf 52232775721043) (lf 16712130775)) (node (node (lf 29138736029701) (lf 117660227125306) (lf 29138736029701) (lf 29138736029701)) (lf 12282388627) (lf 139103053717709) (lf 141304157634784)) (node (lf 828750302635262088) (lf 105015911309487) (lf 130307497435301) (lf 3359031)) (node (lf 29139809902627) (lf 6241787981) (lf 110016824881924623630630988) (lf 3408231))) (node (node (node (lf 385041) (lf 125354526933016) (lf 385041) (lf 385041)) (lf 1351139265060618276) (lf 53332287348821) (lf 136905708339384)) (node (node (lf 954862087049461892) (lf 15302418532) (lf 954862087049461892) (lf 954862087049461892)) (lf 846777897163571348) (lf 1843297) (lf 3514795)) (node (lf 1279072873855795212) (lf 1728707) (lf 7584161893) (lf 3522881)) (node (lf 99517145063557) (lf 909391) (lf 7584210991) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (lf 1026913085091496068) (lf 1712209) (lf 132507192090799)) (node (node (lf 1187975) (lf 100066832859176) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 66526426882073) (lf 8389615707)) (node (node (lf 47830836387863) (lf 16912449603) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 53332690018337) (lf 3227913)) (node (lf 6375596055) (lf 55530505150469) (lf 8121032745) (lf 3227975))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (lf 819750800968704134) (lf 6107603027) (lf 141303419347153)) (node (node (lf 5436219409) (lf 13087703092) (lf 5436219409) (lf 5436219409)) (lf 401449) (lf 14967070875) (lf 208915598770268)) (node (node (lf 6715326495144419672198) (lf 117661971955796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974313) (lf 9445746397716005126304) (lf 3490073)) (node (lf 270353) (lf 15637995717) (lf 1925227) (lf 3391829))) (node (node (node (lf 319495) (lf 1105999) (lf 319495) (lf 319495)) (lf 101716705222821) (lf 12544182333624451366932) (lf 1666398938913718322)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 68725718556749) (lf 8255299679)) (node (node (lf 88520954929301) (lf 136354743648356) (lf 88520954929301) (lf 88520954929301)) (lf 1414197357163462698) (lf 13134568226422340206660) (lf 3195179)) (node (lf 11208532131) (lf 1695949) (lf 7315742821) (lf 3408225))) (node (node (node (lf 92919001391241) (lf 92369177608216) (lf 92919001391241) (lf 92919001391241)) (lf 10994736881380318601250) (lf 47834326425623) (lf 25233924200)) (node (node (lf 5704687637) (lf 138550948364346) (lf 5704687637) (lf 5704687637)) (lf 169328347856932) (lf 6510338139) (lf 3195139)) (node (lf 10404369013426501148690) (lf 2621488) (lf 1062977070777794724) (lf 3522871)) (node (lf 6778331173) (lf 7315628109) (lf 132507057823949) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 2751782947) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 1302663) (lf 11274936360) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 66526963769369) (lf 1007675)) (node (node (lf 84022336846697872777953286) (lf 14362001487) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 170427993604118) (lf 12986944728738600517664) (lf 3244303)) (node (lf 14966595743) (lf 14295867589) (lf 66528037642281) (lf 3195211))) (node (node (node (lf 2483200005) (lf 10201653272) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 14430150867) (lf 9445818464107210014928)) (node (node (lf 14026940553) (lf 117659824472116) (lf 14026940553) (lf 14026940553)) (lf 925745) (lf 53332555817045) (lf 139105067180253)) (node (node (lf 18143619768341) (lf 136353669906516) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297257) (lf 827491) (lf 3277083)) (node (lf 6509830169) (lf 15637979273) (lf 109412288176133265261609002) (lf 3359063))) (node (node (node (lf 1368199) (lf 14362001415) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 121510330671253) (lf 2023603)) (node (node (lf 46730922074131) (lf 136351656640566) (lf 46730922074131) (lf 46730922074131)) (lf 3959840803) (lf 105181121531399715726983244) (lf 25636487262)) (node (node (lf 101715631349909) (lf 138555109113976) (lf 101715631349909) (lf 101715631349909)) (lf 9224227824150620029082) (lf 13134568224772871192612) (lf 3522861)) (node (lf 11476983971) (lf 1794255) (lf 7584194661) (lf 3539297))) (node (node (node (lf 6198790635083801870468) (lf 10201096216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128655344099490) (lf 12617969311018801217558) (lf 206716307046488)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (lf 169328347742228) (lf 6376054815) (lf 3260675)) (node (lf 119857371898002) (lf 21475229728) (lf 7449665575) (lf 3522875)) (node (lf 3557072901) (lf 14832771277) (lf 1080994218402152652) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 3691307043) (lf 16174948557) (lf 62129722695729)) (node (node (lf 1695919) (lf 123156577386536) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 6376104027) (lf 16980598971)) (node (node (lf 100615582834835) (lf 15301640271) (lf 100615582834835) (lf 100615582834835)) (lf 100617327796375) (lf 141302345490653) (lf 3490065)) (node (lf 14966579351) (lf 15369543813) (lf 16712016101) (lf 3391821))) (node (node (node (lf 11074084997) (lf 12080701492) (lf 11074084997) (lf 11074084997)) (lf 89464347790445215167578120) (lf 14430134419) (lf 9445818464106941382832)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 6241869909) (lf 141304224653501)) (node (node (lf 48929945346057) (lf 131955757547606) (lf 48929945346057) (lf 48929945346057)) (lf 136901614280857) (lf 811043) (lf 3522845)) (node (lf 88521290481808) (lf 127556637982856) (lf 16040943843) (lf 3227993))) (node (node (node (lf 22541129293829) (lf 15301640199) (lf 22541129293829) (lf 22541129293829)) (lf 8560118009301034123400) (lf 990909030104334484) (lf 1859763)) (node (node (lf 1677893637) (lf 12482895930) (lf 1677893637) (lf 1677893637)) (lf 12148170899) (lf 123709890928845) (lf 141304224686305)) (node (lf 828750302635278484) (lf 12685099188) (lf 125909316706469) (lf 3473717)) (node (lf 8338730055520019054755) (lf 1925339) (lf 8389501029) (lf 3457381))) (node (node (node (lf 106501) (lf 116558433779736) (lf 106501) (lf 106501)) (lf 3288637453) (lf 1108007568553951382) (lf 140754200477928)) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (lf 101716973625493) (lf 123710025162911) (lf 3416479)) (node (lf 6241394709) (lf 811075) (lf 1612349146718060582) (lf 3440961)) (node (lf 99517145063587) (lf 663631) (lf 7584211051) (lf 3359091)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (lf 100616656707747) (lf 16174948497) (lf 13577312605488510795824)) (node (node (lf 2214731785) (lf 138549740404776) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 14967087323) (lf 1711436586065690716)) (node (node (lf 118209782161559) (lf 16643981391) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925142) (lf 141302345375905) (lf 3326231)) (node (lf 270367) (lf 8412670172895966150788) (lf 136905372803241) (lf 3211601))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 13221798021) (lf 13221798021)) (lf 101716705222823) (lf 48933972369477) (lf 1007667)) (node (node (lf 3422740499) (lf 13087719478) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 6510321749) (lf 1153060609606910140)) (node (node (lf 10330573015638421454868) (lf 131956428636256) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1116994424628740248) (lf 1053967672365564066) (lf 3408169)) (node (lf 1335331) (lf 745551) (lf 1941613) (lf 3244383))) (node (node (node (lf 9740061023700435124228) (lf 16643981319) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7181033515) (lf 48934106587207) (lf 16712130743)) (node (node (lf 46730922074117) (lf 123157785346106) (lf 46730922074117) (lf 46730922074117)) (lf 12550824099) (lf 1008927827197329612) (lf 141304157569248)) (node (lf 1269787) (lf 105015911309471) (lf 1062977070778040516) (lf 3408183)) (node (lf 3557072931) (lf 7315529805) (lf 132507057873125) (lf 3424615))) (node (node (node (lf 647185) (lf 131951596797976) (lf 647185) (lf 647185)) (lf 1351139265060569100) (lf 66526426882133) (lf 140754200363192)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 53332690051161) (lf 3547567)) (node (lf 1279072873855746060) (lf 1859779) (lf 8121032805) (lf 3547567)) (node (lf 125906229469349) (lf 1712335) (lf 7584210991) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc22546c5d709962a3413f4aa786f20dfc2b14aa585aa0bea551c43108a52a864198891111a2274529867d14aa197454fc3a5153b0ee41db83ed073d2a6e32a86570a76007407580c894572a3c25f848914552a6637c87c894df195429d8a6f08a92a5e2128446951b05fc3a687f10e690d161a280a1013e00940108a8c952b106c31c4a938cce271e4cb836c8efb1df44e3866695230e4c2b34a8f897e12242254a8d86ca09ec3ba8a85902a1d2252cca590ea9299e0778a6a94c30b5c07582fc94b320143a54a2b8a2a28ac3d349bd937a1f4a3fbc6e90e3204423f3c8010ccd0b961b282e50f7725c43ba474781da056239cc6550ac51cae4c288008bbb195c2b04267937a1cc203ec8b714aa24ba002c07d000a1d1c133872a899f22dc1e18946868b03fc105807b00fa015402b8739060e00040018a670222296422d80a1013e026c03f80250046009c0108053003e001c1b287730eea1ddc38086f70df21fdc39887490ea6200c0bf827f05ca12b424d85bf0b560f143c687930dca1bc43dd87e70e5e059c1a183450bba14bc2a585d714c2133c27e8a89150a2204433886910fe220c545c335150f168c369867e950b2a145418a870b42168c4a54a8782b606ec049825704aa2a1c15e4a898afe199a543c15b02b206ec047809514fe229c1ab88b9074a1b1431683b894ff29540fb80eb11e323c400e4a61884a191a2eec5bf14c2177443b887d10ce21a41c9859b14b707fc2b345dd88b6177426285d314b622344488833112e226444d83a50b26297a52dca7f0666296c53fc8a7115620dc45888b514ba29ca52fc41b077117762ee84cf0c1613f453f8a5f150b224c52b888494bf2a0c52f4a7f890619b62c1866c94c316fc256845b099612fc2ee860b1502298443e886710d2220c440887b0b360cd453d4a6194c2227c44b8899110a2274529859714f529865418a7f14c2166c4594a8386720ccc45b4a8188fe19a253fc25704aa056c0ac82bd0122024c04b81bb12a20f0c453835711720e941dc851f0d8929ee36a867e92a322cc47e895094bf29ec2cd8a5e94f729ec12b4a7d8b06199a53dc15b057a024c0dd4a798726157c32a845094ef2134486809894eb106c2954a73883629c61d283b894df03b400e4a6b886603222a5c52f0b9e15f413f8a6b0a9529b613f854f14d71d2c3eac8050fa9235646a883f003929a6398874902fe0f9c13f4a6780fa001438c86e90e8e099c3958a598142027c011802114b229960bf8a6394521cc2530c3c314bf168c4a34a5d9166164c45a4a5b94aa24ac1e1889294b3028404f802500420f9c13f874914531bdc5144a5794a6295607a815894a70cdc199889c8787166c19981ff04a9099e1e1816504cd1cae3c7872b00fe01ec003800302ce098c1e24739800a000c000810f04361c743f48738942b28541b34a518656293e32f867a949b0cd42cc867e949728243e2473d93421cf2524c53b0ac5291e29e865a948b1dcc5124a438cba19ea520c13f0eba20843904a3f810a0f143868a3d901e1e3a503ca070eb928ee1b489a3061528e62c88676946f13642294a3593720dba4d2c9a506cd28ce3bd87cb8f9a1f2a518c55b08a928be19b867c945b143c4098a2b902a1f1a514c77506dd289e2178478944b06941b44a238af627da510c9b70fd9287e3bc8a1d8df61fbc4fb4a1b94121faa50cc2d701de0bf250bca07103d28564f086ca94270db44f0c9e1103d27b63be89ed0d991f7e40287de8ecf1bfc3b34a11855e0daa507c47d141b12fc0d4850e941706a41b54a099042207a503c7010ee60da2502c2fb05fa03bc4b74a038fbe20144124a0185a20c7a4ffc6970cb527f6402880293f726ac3ff49f985ae0b5400e49f78bf618724fac4e90a1d27ce40186f90eee0a9c4f8c1a506dd27be0fd8203003927b637f882a93d720943b0c8050ec127a623689e7904a279640287b093c710c432d49e190421dca3adc6ff0eb5277e217847293bb1d4c391c8150e45276e37e875893b303b4219845293af132c35149d583b209624e9c1b5013127463808423139f1fdc3234703810a017c385880d0e0527363c58713810a1bd438949cb83c60b9a4e4c1f105cd271e37f880a938b06bc1b447ab92f6205a37ec6fd0f5526be2cf89ae93870b0c17449c1835e26ea4dfc9b906d126f640a877493770da435189b98eea26de40a8812936b0cc433d49b393421ffa4d8c32b0cf126be19a8678935b1f444d5c8210fb526a615389a7842a0d944d2c30913471dcc4d0c8210eb9266e244899a933f003400b8206933b167c33c499b8cd626661b48997900626564028776932705fc0bd807702c605844c8c009010a1b9c407870c8ddb0024375c6ed0dd5263e2a4898d8eae262e3f887d693130b0417449878dfe1df24c2c8150f4d260e26984db07b1260600483c50dd61ff43c8497f89b21af24bec5f107ae13824bdc6f90ea925e6350866712ef204c4bac815100125ce4008971902a1d4a4b7c1f703fa00724b6c3350cf90f561ea801c92d708542b989698c860c222fec2190bfa15ca4b3c46d0c8a0c2a4b2c40909861452272c4b309ca143a4b1c483091e21e24b0c927090624a24afc583119925761c9845092b7231c24188c892b315fc2c1894492af252c4aac2af06cd254e17d82fd12a303ac07881f70039) (ReplayFast.packedGroup 6 0x402a8867068a000a24dc00100ae126c442407d803e014c01080270046009404d8057013e028407f815f000201544338003106622343c4888513f2152c44980f514d601f22a5c01f00a600840138023004a026c02b809f014203fc000805510ce16ac00143458b56224a03ec833111a0dbc3ba86f70e921fdc13f88990b7e2a6c4f7856080f7205439840078f760bba001c89d000601ec44e867f0db21b4c44b889f098a2992001c89d1066224444680031126295c442807d0662001a03ec15b043a19fc1db83b90726147c39a4003913a000c03dca5306622214003c753110d000e44e8833112222340ad8003110a2a8433f867d14da0ee428f827a80072acc55a84cb112e29ec44f4001868a015403f807b004a009c0038003000201f43a6857b0b36168c43e854b11011d3602a807d0142027c04d80250046009c01080530e9a220424d886912a228ac43f8a0508360eec1c9887d14521cc43a4817f04fe12b42eb896f0dae220a534c5bf0c6528ae1b787750dee1d243fb827f10fa16fc0ff8a90940b001443d49bd8bca15824b7c5210a56063c0db495180fa01543a688810b5621da3edc3f307e21af23a6c05500fa21d4417887102be03fc04d8053003e126c43489f9066a1f6c5028ad30e991f6e43a882f10e20cd433e8a6d153a07fc3a6c25504b20a343a682bc8f131be4177475385820b9237cca290ea509ee55b83b707720e44210421d94da19f203ec49b068a015403f807b004a009c0038003000201f413d857b043a166c459854b8a5e15343e887d30e021bdc3ed88010aea1994231811107461c743f48788843b09ec2bd807d068a00940138053043a013c1e185a110b221742978acb0fa21c043ed85fb0ae5133e3eb86670df6201a10ec27b0b3616840508025004e008410e88fd0a96240210ec0ff00a60ccc0ad8021004e008c012809f0142028c03e827b0b42166c52a84cf03660564075857b0136007c4fc801d12de1be44a88099043a093c14581d70a5a153451487d292a30f1c1ff8401073e0eca37cc5ab1255133e26786f914562aea37cc54b127d133e538892a84f703fc029801f04f6210c0278051106e0f0c19984ce84f701f4050809f004a009c13d83330df222cc51487d31595200e34185d70d411fde2c485cf06de1d764de8550800b028404f805500f6009401180210006000400246f980fa09ec19988a7003e16ac45683930eba07e400e80ed086611522d5c0a1013e015403d8025004600840018001150509ee07f805302b6007c0298021004e009404d80a101fe0d1403e85ab12a2150455888ab04f606cc04c82b7116a16242e7866704fe2a14400427b8142027c02a807b004a008c0108003000222c4002c36f0eea1ddc37b86f90e9229a4401827b0cd2001424187f6935b2b2c3c98a8892a329545638541153a0e842bf852f159626b42ba45ab80fa057c07f80a30142027c02a809b00f6009401180270042014c00f80030002254445388b30b5622b4541c36f0eea1ddc37b86f90e9229a4401827b15021fdc00249538b062a4a4a8ca5515b625440ff8aa713f20bfc075815b07860a3415e81ff13f22a6c00e89530ac615840e783910c5617942ef83b906b2100404c83d9031a1a6c1a94951923224ac515893d02b605640d9895101320a3412a4a71945624f203ec0a1004a009c0108a7100f929fe34486a294e316842cd85a3155a251a374c4bf02fd01f607f8053003e1ba403e4a6d8cba0e9239acacd15391ba65418843009e014441b83c3099f295454e407d803e014c01080270046026c04f80ff15b22a0c050802500fa133c3748905116e25bc07581588dd329c40ad82bd012606ec374854b11691ba60ac8a7f14f62a3455544cf847a2a0c267815b02b225441e188a711561d3433f867d057a197404983a50376147c1dc407d803e014c01080270046026c04f80ff02be2b6454180a100aa01fc03d8025000e000c0008255051a0af439a854114e2248448288b700fa2a344fc8a55129e0bec1aa88e502ca14bc53685d90b8e0f143c786e90e32044422d8a9e94e3150453888ab0e9929c652a8ac30e9b19fc33e862d0cba0eec1dc837907491cd65388947120a22dc03e8a9b0ac216fc2f2827f129e1d3426586fb0e6a05fa538ca710cfe19f43148add8c961582538c91911fa29c256cca8315b22ac456dc257009e09640ac80eb158e25ba56cca8304b2095c0e3804f03fe229c45588b702b619fc33e865d0cbe0e9411483b901262b5e28f81ba95ab1fc440c4ad392de0be45354ad18726158a567c21f05b60c82566c3b9076e0e3c2104acb8a5e15fc2a64ac9803a2b1e1bc837b076d2b164c6854c95870f1c47683ff08020e7c1da43238c9e0c8a560c21f05b60c6a55fc28f157b063404c4a718cfe19f4316865d14e12aee2a5892c95731bec3ab4ab787fe10041dc4ab5897e2ace0bf87330df21d543d482ed0c8a112239bc6ff0e6d1e4e4ba87d28ebb0e4c53785628e971fb4378c8150fa516ae1c9815914de158c07681f90039126e1a280a1013e015403f807b004a008c01080070006000417787510eaa1c0437c875d0e661d2c0bf827f04f6126c1f385ab078a00143c986e90de21c64397810f1552059a558c25904ae071c10449538666254a557c1f705f52ab62a5894a9557152c4a64aa98592)) (q (ReplayFast.packedGroup 6 0x1ba210c3ff084104a60268128825701340954127809a049a113c04f044d089602782248453013c11449619736258227cc40309f110ee1be843a8a7f0dfc29f44fb880613ea1d2c37b0749182620286088b730a5c2dc41938806064a5e8c5fb0a5e15ca5e7c425021211b2388c71101092a360048a8d0e312dd62658b74979b0b1c16281e90dd928f627883c5878a28f43de46e78dce00225e5c58d0b1e25123b7c77f0edd1da64108768957f02c455f4bc98a76075a5e3c6430a912f16091831e8e03138c3804bc38c860baa4e7c821139d2f0606a89908dd70024375872c977f106c2914bbd94121ffa5ddc4e308e52ee623f848d10f12ede3308125063d2ae655c82e8976b1a8c3d582ee945328a43514bb3823e11d2539c8d914e52ec6036815c975f219c0f5887c975b07ac4a24bab89de13b451f4b7581ce2dd223dc40307fe14a223ac4750c9a11ea5d4c6830d452e9e3728780974b014c0aa47118fd21c425d1c4690ae92e86244848d10f52e7e0ec8252973b0b0457a4b9b891211fc4994b9191be13a446e4b8397062e421cfc379073d26ce4d986688e57109423f872b0cd12e6602981588e870bac3a18234972f046423b4b95884a111202ac31f063a046c02a4b9387422e223aac6830ea92e4631b863907ea16c41ec4b8f8bea1b2a5c6c06d02b52e2e1f883ef07612e261c083b0970f07c40f18898970b0b044e54b8386f20dec1d84b81823e056a5b7cb6f0a9d2dfe20283ff0c6d2df6212846e96f7175c2e9894496f3163c3334b778b26157a5bac75505d12dce341881390261a8a5b8c0ff08ed29ce41f80988eab1d5453986a296df0e041dd4b6d81fe138c23b45b98b7209aa5b5c2010ac12da615c806b04ad2d9e18c825695331a0c36646e3901a1b8c00447838ffa1e0a383c7fd0e0d1cae39584428f63143c54c87b093bb0b0406c89dc96cb11e423d843509f12d8e19a830293b7276c22247a78cd2200440a87a701ce2ae44b94b618d122d7e26286a28f2b1e541e249dd85d2277409d4b5d940e2b525a9c48b01c22d4a5adc67d16b319ec5abc59d0dbd28061958a0096ab2bec0a1473f8a5e1604576873f0a912d4e0a289dd05d12d462178452957b1354255497586420c7c14c8abc9027204c4ba8668969f26643344b4d88aa19641804b4b85fe196422a4b498fae15225a3c5a300da0eda29bc5350a6e26025a2c4bd08892d0e164836513462b525a0c59d0cfd2cfe31e8444967b0b041734b3b820a04044c84ab98c8a11123a1cab90e8528a6514844495ab042418547d795aa1f5a394c5cb0d411c9640287248dff1bfc3944b39855e271a59bc77506d11c363868084966b27740a24b338a5e15c2598c3390cf52cbe3bb876115e92cb62448b2a8df71bec3a14b2b8352271e4e3866e8e8320143a04b2994661452593c6d3135d2c9611d836d132b26543a04b23895a112a590c12306411e463c883c48e471c8c3d3473f8de21cfa58fc11f08f12c76029823a9637122c0d7813e963314bc58bc5cf0a912c5608f831e96271924588c5970ced2c3e3288b0d8b361582585c11f065a0c7a584c0e1088d25ce4b98668960f087c18e4b0587321592581c6530f191c9e3e687269307194429c89830d792c061cb856295ff0c8407f8afd827e2bee1b289950e492be616189ca93a706cc4e94af7823e0c8257ac215061125ce4b982e895e71a844dc836695e31b3410e86a295df152431d86a095db160410a8234942b18fc50a454b8582269224dc49b0d7e0fc42a54aeb835e2ba651a86a095cf25cc1734adb89aa2b6a572c0e105dd1ebe41087ae95c7030c250816e95c325dc3504adf831e02c404c4adb8862115a56cc4f30a412b5e0cd836895a707641734acd88621142565c1f90ac1207e40f88210ea12b0e15b8098957715a43654ab58bbe2ace29c855e955b03cc22a4aab80c60e541db478d871e1142372c6e50f1a0f12553c5fb09d21b3a550c2c305cd2a7e297854895370c2c184810b0432085c4c84a8d901e1b9a541c6830d4129ce402881689371b1436085e10bd2126a0dec5fb0b0a25aa0dcc1b9011206f204fc0a1013e0db20c9c193094e13e2538c42508d929ae347834694cb18fc3664a638c7618fc2a6898d05cd295e45b81eb128d28ae49686d7125128a640b87a9900a1ea2502c18b15ad27e6211847693df18fc35149518726157a3fbc5fb0c351f4e29d85608f1f1e3c1e2475383fe0bfa3a6c9c70cd11d2624486688deb1c7c1e286f50f291cc627486cc8e031c0440f86cc804708841ae831a80430ce42d1867e80030004050809f0046008453181788def167433b45ab8caa114a2a5c69309371a541ec4345890619a210eca09102101f612b81c704b101561108098804f197c33e401f83f20952001c05104390006013802500ae028405180010006007c2bd809f1525007e2bd889d0b3a165c44d88990a5e15343e986f70fda173c311400592e6199a001c01f00a600840138023004a026c02b809f014203fc000805510ce000c24d8833111a01f444d8891068a03d4002889f06de1dd437b873102fe12b42628453112e10bc539400580ae000402a886701ea028404f8025004600841b787750dee1cc43a4817f04fe12b42df84530ca61af436b8005112d0d1600f80530042009c01180250136015c04f80a101fe) (ReplayFast.packedGroup 6 0x97c57f8c611632228445a859d18d3197c33b4c6786de31963b98a091881318e29785810a912f8e20986e50f392c6660a8a5111760a9c0d2836f0ee61dd450486f1163219745f188c698c32bfc12f8c35117629444514c5f884a311a62ec2b313e1316e2f585e3180d316662088ae98af0acc1b34c079156301a62ac1e70a91314e18e8321032a04a606081289897230c00d801100321f8257fc25f182a1b543698c4b15fe2332628c98717dd2bfe49f848b035e22d4168832b0cbe30dc4a2858106d21ddc15381e701b61d0411a820b15fd312e12f8c15186a22ec62588a2989f12fc3e5850e932b265411a4c4d884a122c58d846d0f5e1c82625c6d511be06bc19582b30cbe161461b88e10a5e0dbc3ba81e70de22c5a3a5c74b0c39312609284f908e51fce3e587f2988f122c06d84bf088931161908c4385320892620c68f0e6130fe195867c987b1dcc61dca0918731a3c6094c378b2e19f261ac5fb0d1e1b2c4f08bee98670cac618c2d105f530be3478c2106d930b65048c1298571cc44634c298702153260ac86d183e3052613c6c913ce11aa612c68f18470d9c610c9e118252f060d881dd03d22f0260fc2c317f930564358869182a197c19586790af616742cb887f10fa30761558c1b8a5e173c60cc1e70a921fb637887ed13ed305e195867a982b21ac436868f0da621fc159832b0cbe17ec2c28c13104e1e6430e867d0b2e3052594cb2906d530562e7887c982717ec3654c0f842a16046074c11842a303e297857497d300445f44be780222f9a606c4e709d628fa0d6c05b035a0512154c2a900e609fa605c0190f6d30262148444980f006c00c80110f9930164b88c038eea2892600c9710eea0d9a5ffc9710eea2fba5fecbef0eea2fee4b889ca97f303841744bf785aa1fba5fac409147d2fce23a847700a210d421b801b06f92f7627183a108e9097e5ef88db10da2f7412f4bf1972229925f7c2a706cd2fb650486ca97d7006c00c87e897d3006c00c88d493f3138c4fc480d80362032106c21104192f9e00d80190fc92f963d287c5089614541c08407077508361068b3a953f079c54f4be38d1e1b3427184e90a4a232258cc677162215ec2ce88cb119a079c58c4bdd854e2f8c5ee886c97c70a9c0d2848109160dbc3bb874117b2239447388dd11be197436a8b1111c2079c5764be18d1e1b325efc2a717bb0b24597cb2f06cd2f6e4d08af484bf036c0d282a706de1ddc392813f028a016c02c80430eea2614542877313422f6412f82cb17b5097e46b88d302020a9c06d8b3b0dda1b8c1088781061219142228447099212dc1c6879103ce097c2e3827c97b708341844bd9859206944d44ac7927a163444b4abd911e222c4c84a6d8ca6114a484c8f71226214c4c8430d854a170c51f424384160c3407f81550486055a482c6830ffe202c4008a09130e26dc54c836906ce1a8c0c2849709e202940a9c7130f8504560768117022a054c01180670131240648a848f10e923f63f484870f7123e63f8848f0fd123d64b18933090e21ea478c2c1102a0ba4476c9710ebd23ae29c865a917f0b8416f83d2914f0b1416386ec911b14cc4e748719132172c44d411585c210cc08a81690191213635386a109721334342879082d7128434d816b10870b7c1a848218ca6115240ac2c10615203e160830882d71a6c1e9816b05c20d420b5c16b07a5203600c87fc8e6b09ec39a4805859226a2001c4010005007642e801c8fe321543f847ef90ca1fba3f4c82f0fd11f9643087e48fc320ec3f047cd906e1f323fec84d11e11ee642887b88f6f21643db47b390661eca3fdc69515790f6642483d88ee3211c3b8437b80a20dea3fcc40114d90e9620083a48f4721243d143a387f20dcc1d143d990860f6200dc01b07b1004600883d8803300641ec401d920200723f8c8f900391fbe484801c8fd321c400e47e5920a00723f0c8bf00391f36453801c8f7323d400e47b791fa00723d9c88d00391e8e476801c8ee323ac00e43d387a600721bdc37b00390df61be801c87930f2400e437986f200721bfc37f00391bce3b886f28e771dc439d471f8ee21c7a384c7710e1100263f480088f1f1ff43db471b8ffa1c6a3c3c7fd0f0d1dfe407878e8dcf203c3734085901a02123a2c77f0e891d3e3bf874e8c8f20143234717902a1c5a2d7c8150b5d1c3e40a870e8ed720543b547158f9a1c52385c7cd0e151e6e3e687b287d71fc41f540a98fe202a23ccc7f10fdd1e5e3f887e0893b208424e46478ff6191a38bc7f90c8d16be3f285ae893b1ee424e442d8f4610b21f5c79907d51c563cd83ea8e1f1e5c1f540a98e2a02a2385c7170151021638580848ddf1c3c04240098dde0022379c6f300111cd6563873480ab0cb402a4b8396fe2e0a59dc045167514de1bb853689370de424d4a6f86fe29ba54ecac715391c0e0218702979f12045e7498386fe260a001c37b00052da62d08b6897af197423b4abd88622af25eac57f153d008e16c8022940b02cc5024bd385920c2a1e1c06d0785086e023821a821f0114087442d86ea10b2209c3f708250e361b8838c89e30fec278438b86e20e2a02fc04300bd0176021805c874701241d1441187ee104220ac3f70829044e0228112822301140884b9b8db22d02500c65f14012b7e2018ade94db0dec536406f8096))) (q (q (ReplayFast.packedGroup 6 0x2ba2149c65d13bd073e14981ce9a6f07d41754705835e040437387051a6e0db43bb877b0e4a1f2c0a285130146017a69bc285056a2cea680cad51a022f3a69ac0e711e1073e0e7826a95870ae45614d338db21bda698c36d0f2e1de2697c1eb05821d0a58bc1eb15ca1d5c4c58b169a5b0e8c3c38790939b15cc2b88213139934ae39387cb027e2db428749cd939a0e8a694c18b024d349e20d83ba9a4b00141744577842a2bd42bb87970ec5106626b84190a55035e02c80d70289348e31f86ca9a430b4419483209a3f198408f8a269a3b09a40eb4d1b85b60b741bc4d19820e040c4c84d1783ce0aac2e7873e9a2b0b2c16686e69a27079c39f4d118726158c687c65508a928d651a86a694432a0c510861c9a1b31542eb8d0b9316206435047ab8b9607ac35087ab05cd31562eb8c549a13197433b49b18cbe26c2683c6d914e934162cb867e9a07165c61f4d018f361d9267fc65d186d30fe32f8c3e952f120454b4cfd86560b4417f4cfb85ae0b543f24b9589022e520cec161033a05ea67cc9eb15a933de25e89c099eb28d43514cf380f228fa626c165189933c624484bd102527c640e898713e12bae1538aea99c331bc6704cef89c62a62676c2c316e933ae5de86cc8a670b3c299871699d31a244eb4ce7859204141854ce58f2214cc3764ce389962dca670ccdf192e28fa66fc2a306cd33764008cdb936e275a66cc5a9147d335e2e486a099ab180c3654cd3898e174434f450d87ee0fec2864c9985ae1f821c6c145089601641c64c7398e6326451f4cd1922e23ec42b8a3e813b32fc04e88671922224a57fcaff0d2a17ac3234ccf932e0d9a59cc1a5167117de2fb8570841b0c24106830a999b06ac3774ccb8a760dfa664c05903da08ea663c9970cd13316492801b002200643f74cc389c61b32660c1af13312036486880c997f027465ec587194d2fae34a869310ea00445f54cbb8eb607ac5724cb98bca1af2605cc0b196f17942f58cb5923a006c00880190039302e4a289190bd2006c0088c0a9967106c2934cb18566163c24681a5138d2fae43a86930d2a2faa657c1d9046932b65d08ca50cd132ae0d483689953163c653c667194b31444054ca3846a009411c44af895e143a650c0450086050a64fc3dd07b6112a64ec58f0566271a446c37d06fe196a372c7950dca1bcc3c082cf111a0e32627c3f707f6144a25bc44507c6111a24ec42702ca12dc627849c9937313c2784c9986ea0dc42234c9783420da264ac9130dae246a649c05b03560512648c48d191f19a4646c80b190b261c5124c6f856206ac1b64c4f884e125c2224c4d884e12bc273849c95f32a34089473b8d1e061c3664185830a1b32292c3fd07f61b2212fc37506ee273a0e2c68f09d61b3204ec25f1112224c44f889d038a221c04e82c910ce1a3c51287730eea2684504898517a62b5436680ff112a138c32e852508ee225c2118c468c8f2244637409d90ce222c418888f0daa1b4c44b809d113516b63238824813b1a3c0d7848b0592036c25f8a250ee61dd43bd89a10ed2282403d87cb061229ac36686cb02fe259428a82890b5a02746064417821213a462641c59112197c20b88850656071444d86d30b83167433c41c59112105c442889310ce071420b8a511109071619582d111121b5444b81af09162be40e242819872086e415898714210716444868f0cbe0c14445888f186e22642be8c390bf614bc41188270de21e5c2b885730746082c3c58787063a0c8439d819506c20a0410d81c503821c5c2a485c1084e17343c84af9988213a46278828882f197c449886701c2105c57c86f7113531be008801b00321eca57cc0e1138630ec3a844178daa31bc44b425f84be105c46889311106239c4a7865f15f2253464288b90656322e2ce867c9913285c6204c85929a03846428c8914ea250a644c0e118dd321636c8c6f12852be661a88e68fe71fcc310441784be2be420b4c7f81c230041744c7b8bf61b225c7c5130c2a1b3a2e0c5c10a621522358c5f90b82187220bc8e51242247c42f8881125e240c6428c7b1296321c15381a501b60dbc3b987750eee1dec504807b130a1d043e58c7f0ca21a0434986950d622f9c20b8b77128e079c5c782350476016c109820f0d9a264c27184bf0a4e25025c7c57b171e18ba5bbc39116ed31fe49086bd0bc217a45f38c7f14ea2502643c9210d8a1b042f085e90d2a2f9a642c8e5110224bc63d894b0dae25045f787730eea1ddc3bd8a0900f61c943e58c41091606bc06d84bf163606b40bd817f0a2a05840b180790826044c38f87a09907251c640c58b183931fe06d848b097e311c0bd850f084631f60af84e30955286e50d861c98f730d44724c7980a6051257fc6930bc61b0a57cc25f15fe236c43b88c518f222b457c88db115a0b0c43b8c7b125a31f44958bef03d61eec173480d8022203263ec5e506ae1b1263dc8ad05860acc4e589710eea27c257cc6d50da624a449682b3035e0dbc3ba897115f131e646d887718f229425d3cba7071531e636a86d3125224b460ac1af056630ba57fc25f182a31c457f4c778b3a238a63acc6d138531c61538c7098e70114021814098e303840d28b1898df270c0d78c6d8f760da2624cc4908f131ae3b98a090d9d31863c388a707460bac2b887970ead2c660f1878895ff) (ReplayFast.packedGroup 6 0x34c431087eb0fea26ac4c389cd1a8706c41b64d318566103c2848d3113992fd61598d4310552b4e697882a955b17ec3f187df0ece209460986cf0c7e138c18580ff08e927560798455007205624b3c4d508a51cd62bd83a10ae2165c29788e08ce30e54228456b872a2ab2183c40f17e909ee47188df11b220fc32f865d0ff219c445d88dd17222a9c41588231052209c3b386f10f361e5c0de88890b8221b413d847d11b62d1c0368aab07020e4c1dc873511c202d42be852f13aa153213dc8df11c62a9c415876710521e6c2e0886d104e1e643cb85fb12ce09ec184830708d61904212857111b615f44708393168d0c1e105856b00da0ee412b8407053e188213dc8e30bf6190c1608307114615cc2be88e100da07fc1dc827b016a09622e0c109089f121456a864508d9105e2ad8ad310da1cfc22788e3082e170239fc65d11ba237c32f8b91117604246b544179ab2113c471859f082e342446e44179ab20cbc45d83351146113c471855b11be2b4c436841711b60d5c39f4b25854e2c926bec5910abe0fb46bdc6390c5e0a443044d598ab6237c4448ad310da06bc6ac8d79854e0dba6bbc59d1a1135666ac832b11462224569886d0eea25c40f18d7581b20bba631c1eb18c535ae24289c50ee61ebc5048d6788da357631e87309ab322242ad88df15a621b40d788bb0676356432e88dd042a04241b489a3061d35666ac88e1117619dc10a857b15a621b42ad88df138a1ddc15381e70e8208d26acc44f11c623642c885e50936352e17985610c9619da569c44f11c61674010867f0cee222419b83310c96228c45d82c115ea35ac3af88e112e217945698560889f0abc2274d4186da317e4d18814889f113c444855b11be168c0108d0910da23740d78c18882f038420b4c1986da2784553444f8ab6237c1598c191176113c46d8c5f11460b040d480e706de34fe3dd82e898bf35d4470844f11b60acc2ad88df03520dbc3ba898511be165c6848d5911ba317c4364c478b9e1872227cc191176113c68b88e0889f311c69f8d5d1a820d5c29c85970abe15842278d4a9abb311c69f88d90d7a194434a869317d20e646b34d3f8d7634fc218895c988f306445d8c4711b6357468b88e11a7e1a5426a86c0988f156c46f81a9097e0acc1b78775130a35d447085971a122374212847d188e111443680e71ab2228a6bacc191a2e22ea60cc65f183215ec33b4d61930a11126afc7f51a5f261c5054c199832197c2e78b1111c1306632f86770566165c470852f18311d0e0d7836c8e7f23646ae85e10bd235046af8be88e471a4c35f455b8daa156c3a18d0911ba1cfc46d84d90cfe19dc391864d0cbe1b0451b88bb01960bd445188f105820424174886d0ea20ce44d08af511112c5e37e8764953f1eec5fc473f8e86156c36a867f153e1cfc58b88e08e7f1d0c36a86770cbe22ec33f8d0911ba156c2df873e962f17944718585055e17ec4448367142a0cd419c8775114621b44b88bf8953f1d0c36a86770cbe22ec33f8d0911ba156c2df873f11c2179454f473f9ad621b40848b0511460cd439f8888960b03844784a9f91c60abc2fd8d6106cd1d0e36a8b050b2e2c5c46d88e10ab616fc54f87d90eb634bc451833506561d0c4444d2f83e20b9c5728d2e953f15ec2d18a9f11112c5e2d18b169adb1f643ad89c8962f222436a84d90ab61c8c36088e10b7e0d5c195874391761cfe0f382a70e7d1c8e46c86530d2a1a4c22883f317d1156e36a87430ab6236c26c86bd0c9229b433d82f506ad156e2ad88e10e4635b458b88a3066a0cac44488bb1a2e31da6b9c2c118020b9a58bcb171ae3168c4444b178af62c5c63b4d2f90da0b0419888ba962f14bc1598b1710da0cdc19888a31176039c10a8d2e9adf315c4714d6d8daa2c14391c8e114f61b5468488dd084a19dc324865f0d7a22ec2568d6b10da120408480db034a1114391813e9ad70ce419b8889114635460f58d6c98d3273c3a84b058b46167444488e30cf60acc32f88bb0bf62854597474391b21afc36286950d26136c5f4455b8daa23646a889830ab6236c3a188890b3215840ff83568ab71b5446c898309b21af43298649160a11442ad86768e871b5446c89830e86238c2c8856103b235ac63488a3117635b616082e717b61d426b5c6d51aa20bcc5cd4743856635ac43685850e852cbe1598b2e8e871b5446c89830b2e2c4468285610cbe0cdc0ec88bb11460b0410a80e70e8535ae11586d511b2260c6a8812d0b2e2c4468285610cbe35a6179833a9acf165c2af4d65873a00ec2b34d6398ba358669c861c9abf1a543604d5d8d7e1b143498d409ab71b546844b0591b21a543498d3f160a2fa26a0c8d909aa35026aac5610c9619f22eec33503fe16646aa8b6305fe1adc2ee4d59866e19fa24dc5e50d7e126c328855e87e30fc42b34d57988628022bbc5fb0aed355619a81ff0b320bfc32786789aa70cdc33d4d5191b2354434a86931a7e2fa426d86c49aa31b0435f84d31a7d353e26c86d50d81353632f82d106560bf435c867a9a7f23642f185eb17d12d2e17f8b4b05ae0b5469f4d4b840607ec46a8d498866351e1c984549a8b19642294d43930e0d9a6a0c4dd17d126f62ca89bc9a7f0e741bc4d3d83460da269dc0fd02b125b62d1896c96a706bc5a94d398f321de2574c2af0ba6)) (q (ReplayFast.packedGroup 6 0xce409c88bb004a239c341883d11a6235c1b383690486167c2cc8daf11c623846ca86ca8487066c052829f05821a0c6d986a315060f9c6da875105ce0ba40ec80cb04a2090c3b0882515321b2c0c28497050e33626dac3e70d062684504880f15321b2c0c28289092e33626d9c2c1102220744d0875b101e0b9c10581d904a136c62cc867c9b5f167c2fd88e29b5b193422a4dab8d0e1a8a6d4c6a30d420f9c2588790845b0c2411682e69a870ac46a14da78db2164433f4b2f8a5e34322bbcb2f0bf60acc50a4139827215dc47141398cbe04e437b4b3581b2069459a82ee936b197c4da4da58cbe0cbc4ce4da38196368625684529a170bbc17380dd114d2f1e38686ef0dce229c06682e8949f2f1c17345778272197c33b8a4f065e222401288e7162215dc47046798cbe0cbc2cc867893b712f44ed4bbb8b2219e24edc0e113b6207440b875b0f522ae24edc0e113de1a8c5fc863d13b5298e2568ba8949f04e45274735941226ac01288e70d0617ec3648735177529260f5855114c6342a09cc13911be1b6452488e29b1b1a0c3518a83095a16fc2e58a7911c104e601288e7098a04e22e1c5c31b190c36152830d147e363634286a0979b17fc2fc8a3e93830bbc5e682e8827313f44e0845b1b1a21b409c802511ce2e440d78683145b28b43514ce194122a625a2c75b05cd270601288e71492238c3418d8d10da1b6446f81af11ba04e432f859d187e19f4451832f11122d1446d842f19c2032c22984ad138134ae40e8987138933860d78683168a236c217883d11a6235c69584ad098212c44ae88e103d60bbc4bd8777102e33846c3c5c5150534ae3518d2b10352d1625e80e10d46205c40d87a91a56108c5a24d619ac21f1a524cd8d10da197c6c3867d065e22245248c5c9b3f1a0c54186a319a6170c25a8ce09b3b10bc4ae4d9b8ba61a9a6cac5cb1b2936664db8a829b2b08745414d8d8cbe0cc46ca86d91b1a238a6cbc0b9021d3656198865f0cfa31dc012860b0dbd364646f8025098a239a09cc65f0272364464588e29b2711dc190829903320d82599c57d0bf62cca5e8c57d17a1364609c865f1b1b361c33e4d8b85320d826c3c02511ce165c2d188e1111215de2e585769acf172c4704d5d8b4619f26a0c39308b104e601288e70d06235c469883d065e222419588a3066221b409c86a3098a237c36c88e31a7f0acc52483668273204440e8a09130e1d6c6378cdf1a7e07a409c82e9114e1bbc0c283689a7f0bbc09cc13906d134c641e88d311ae20ac4118987136e31bc35086a30e2612b425883e712ba1e542e288e0976f1f5c3534aad9aba11aa524c773141200944738a418d06304a46ac4c517511f3e2c88a488e0b0d6417d4675937e2a0a30fc3a100a615ec203859711c20ecc30cc3810a8d15de159857b0bf628822adc6c10c4a1b0a20bca4110290bae23c8473032e0304093427b9a7e2712012c27b082e1b4c471855b11be0094175888906720cd4197886d114622ec0d7857711ba2e4424281091b0e144c30c8d408aef105c01286d311c615dc2be88e08aef105c17588890da6238c15784170da6238c2fd827b065e22ec2ad88df067221b40d78335114619cc33a883d11a6235c6a0836d01fe04143b98779134228243cc880f18261b3c10c868b0d1a138c18384770c3e195421b85bf0ac22dac0fc88d485d7009420b86d30b0a238a012c41704f61b4c471855b11be00944518335066e0cac444886d11760acc0d7836d0ee626844d581bc804b105c36988e3176e0094159845b04f6156c46f883d11ae0bac198886d0e861dcc3bc8a090f3217ec60986cf0c4218ec2758d3085d7238c41e88d711760b0417581a3036215dc6b3882508b617ec5568c130c7627322bbc3a10aed0bae16082b3134d009620b827b0da6238c2ad88df107a234c46b888906720cbc43688bb035e0b046c688db091603843e787730eea1ddc4d089ab141225c4392880f102a362c175814501fe0704012847509c61c123e7c1af06da2fd415a87ce9b1b105c13d832f1176156c46f833910da06bc33986d311c610bc6c68a170bf6362c3f187671b1f1b3c5b688149b1b10bc23c8293032e13e409384d50182114a6c5c3a10bf62e3e609863b0ae11f3e41e88d311ae362c3e787f510562e3c27584e71b1a14542fd86cb0c361a2c1f38c0c9b1b1854183868b0d95362e16088d311ae1d6c37f8767101e205410b8b3b01ba0bac0128144976f20fc1d2841711ba156c5c8827b0cea1b4c5db4d678ec21f7c0de47658eca1d843cd88251acd2ede46f88e3055e2edc20383b900a6362c43681af090a0dbc3bb87250e82050c08488bb065e0cac44488a303c608ea6c5c2af06720cdc19888891146363445d4bb7855e362c45d8bb710da0ce419b8889114636361608c019802272a6c5c33110da2ede0d7848506de28cc2894b6588ea11e45b2865903322eda4f4c32101fe27a43674d8981ea114a6c3c7c50f9e28244c386cf0c260db26c2c2b506dd35fe3458d7e9b0710942354bf5854a0db23f9c40f03620ad43f9851284f7105c2ad86d304f619f45fa8d709b0310bc2284d598bf6304c367868b18192fd620b855b0da609ec33e8bf50b2e23825fac4170da6238c2ad827b0cfa2fd42fd8d589aff1a3451f4d5991be1b3c27584e9056615ec41e88d70a5e) (q (ReplayFast.packedGroup 6 0x1b6418688e293cb04e445d89dd089e014c0de8889134227ac14f83670eea25c45a9820b04aa07644f28b3d114527960de8889004a27944734b53827222ec121830f02122374579c65d0cf927ae09c88bb089e014c0de8889004a239c12c82570416203c45189e583fe36324eec139117600944738683089e014c0de888904861a8440889a113ba0a7c12b820b0cea04d418749dd804a239c41fc68315e51cfe14f82568e6b06f4444802511ce1a0c39a8a090d9636bc33f4735902219fc01288e70d0606f44448cd90d411a163428cd6889f090c09c88bb089e20fc46e873511b634fc45182c118fd1cd641f88dd0e7e10f45eb8734907f1cfc01288e7037a22242278243107e120446d85a317ae2e6c1b389e511c520fe09c88bb0486042422781a516a91cfe2278243027222ec46f81af06de1ddc392873f11ba042424281428e7f06f444485a3004a239c09c88bb0486113c0de888911be20fc46d842f035e0dbc3ba89b712e21cfc33e833511460b044ee483f835e0dbc3ba89b7097a2ea2307c57d1acd113e4f5883f037a2224121813911760094473883d11a6235c22788dd1ade228c1608bf90ea225ec504881716a6237c6b888e10b3236e44718da30d06183c3654d71889e23745a988df13d6090c6b788a3027222ec1608bf912f6205c6b88d9f1a11368e15a86a7098e12d41864d9f804a239c36c88e30b962a0a6b8c1bd1ae12d4e4f582431ade228c09c88bb05822d4a6c6c5d711c135be22788dd1a7f19740de896d1111113e09c88bb048604244f5844f160a228a227c2af11c606f444483351736113a4f5c8db13d633be46f8bd7004a239c34181bd111233bc50486cb1b5e19fc36c82af11c533be52282428e6b06f4444802511ce19742178a430cfa1b6466c88e30e6a20445414bd7827222ec46d81bd1112090c01288e7066a228c1608b9111ba10bc06c88f105d203fc3a88bd718bf28246774b9182122cde06c88f093d727ac27e81bd1112090c39f8d5c93d7090c27e8139117606bc59b88dd021212144f5814308461c843d78b9108d92cde21789eb848606f44448335114606bc59b813911760b0401288e712e226dc4eec68308e120fe0de8889048604e445d8105107e237c4ee83351146317c69e49dd93ba237432e81bd1aba222241fc9dd11ba090c0d0865d027222ec121810513d6290c0de8889048604e441f88ba93d704e445d8243020a06f444486d911c627ac19a88a319ef281c40a49eb837a222401288e71b6223842e5867493bb06f44448243027222ec01288e713ba0b04451833519ee121446f8b9b13d6238c698c5d30ce933de09c88bb13ba1914121810513d6050c39087af09de11b24f5c1a10485277609c88bb04862b543b08825004a239c2778a98907f0cd44ee88a288e30ba46d186a285d70e0422842398702014c1db41bd8472090c01288e7107e0bac3fc81bd11b634fc471868319ee1b6433b41bd907e0bac3fc82390cee009447381bd08e22e4436c88e313d627964f2877493d711c411c82eb107e1fe40de8b910cee1b646b749e5936e3632238c13911760094473868313ca090c41f82eb0ff208e433b842f08ee085407f89eb061e238c4d086d90ee6271446f41bd827222ec01288e70d060bac1d082430d9a20ac41487670f3611c446e842f037911c60848ad50c8a11c24f2c13905d6090c1d088bb004a239c2718d31084610bc46e810908e2279434188250d9934c627181bc8af3261c62b41bd827222ec10a8243107e0bac3fc82390cee0e8401288e70d061b3441588270ece1e5c57a830f037a190c08288e30af21b643028d3111bd0bae11c8243025a04e46e088dd0cba19dc6e48d9f085e0a4c0cb82eb0a2e114a6e4c13911760094473875f10462a6427184751b8f03fc6e2c215061d367e4db88db004a239c3418dc111ba08e4121883d11a6235c6e384e30d9a20ac41489870f96371446f8db91b3e238a6e2c1af1b89371e6e088dd11b6009447386830272197411c82430cee22ec23a80ff13d6238c36c8cf799ee237a6e2c48b097a143a6e1cd150e19370609c88bb0486042411c822b025a00944738683089e02b447189eb842a27ac60940ad8db2106c1d883b9007201bc05580ad1a0e14a424f8b82889f00944738683027222ec121810908b6237c5c88731105620a43b3879b089d36fe0d78731028636f637f882a88df19142374dbb8d9a292c2874197885e19741498a2705d6065c229849f09f127ae4f5830e9b731b646844a1b94361b2a6dbc0cf01be1b9a63bc4b5147d08e611c8c768c3f18fc35042398b2e2384297802511ce172c1598139117608542bd861f0c7e2bd43af87630de21bec11c461f804a239c2cb88e10b960acc2bd8d6684731e5c3cc82390aea187c3114d67982617ec50d4243804a239c12188890d06359c2bd859d0b2e238c47082b3182617ec2e58a1a9acf04e445d8243111221b45fd88a3066e28bc32e85771ace2e6c4714bfb842a0b044078bfb0ebd08b616089870eb61d9c1168366848721b42d18db7048628bc32e8d679ace237a6c8c65d1ab9090e6c8802511ce1a0c351886d103a261c1214d919b2236de436802511ce0ce43418b9b11c636d62e98db38d42365610e8c129acf13f401288e7098a2e443418af099b30094473859f0b32359c47142439146) (ReplayFast.packedGroup 6 0x245473ec1af0ce926364c68aa095c32b840de4e7b855e1d2a6b6c2c11ada382a3a5c5cf0e9539e610589a48e97382c2be874a9cef0d9c4dc88029bab0cd455747ed8fda375273ac7bb13111cf639e8aec9ce71d5c4bd898b102e2bba738c8230d9539be40b86430faa1522736c9a1141220545b686cc9cd7199c1608ae69cd3090c3334e678bf637b25d6c89b175a22d2732c9471296172c4a74e6397f62332730c8b50566221272fc897056624fa72ec6830e61396e60988b4985730ac4644e5991662fec4654e579cae16042c289449caf22642be889a9cab21ec729c0d9034a1e22728c6bf07ea1b02727c971136e27bc1744e4d89aa13746254e4b81c6229a724c6551619033e0678c089c8f108c2224e4588ae390e2c98dfc9c8325dc4014e3f93162f5271ec1ef114d210e134884299330b5464c4e3b8a722b42421c699108538e62ef8560972f10dc5cb4e37938a33843b94e358d06361c54186a30baa12c451f4e33832a0c740eb829506c107760f481dd0dd938c62f385df198938be29782150b0215d43f187df0ece2094716ca6515e92c762c0852f03d61bec4c58c630a9a16fc1c0863907760a7c58e4e2b858209ea703c3391c3937f632a855e9a1f343c2af4df192a20e4c6874dd988fa37626bec5e71af9045600981149a5b0dcc6964dc38bee34ca6b5c42f146d32de29e8cb68be712f434186a31022282439845ed8bda0f342f946e586e21b92186c2b5061934662ca8e0680b713a46b540438086016a5e6c3fd17990c1e1fb83069757011468c469187f62eaa24ec691093904561968114981b0fec6064d2d87f634b2371c3710dc532fe1158cbe989319846244abd90622af24bace0112e9009e1978026815b16740564c4d8d2231326e0cdc1156d36be2cd8dfc9b3f166c6f84d1d867236ba58fc661163d32de16f8d1c96ef179c5bb4a7188fe29c25f4c65f1b3d0c8e330832297cf178c65b48e58cba2c423fcc8d917d11e2e4908be68bef01443fc43a580a20e92214c02511c9109e21384290de61e2c3ca83a30bed08d62c282b30469016e02d80591b85379e4c28de69c532a74713c0f103fa0bfa66bc00d0cba197c32680f300c20ce44ea8cd702553896325859715a1388e4768ad49c43193c19a82fe940b01b40ae83b9140a0562503ca07101d387e10383009c3b167c36c867e9c3716fc3534e1989a2135c00d49db8916276a58bcb1715a929262e58a489c2f24bc21789389c2b0b743f24d2d89d2139c6964e138b36157a708c3931567166c5594aff8d8a2bfc3604e0f85b208841ae831c9c1b19642394e0b83e2173c6ea4e0981963582703c25904aa0adc31487d3045137366e68882955b13a455641958642065418e46c98d061b22702c4331c06196417f4e0383ee07f41be4bb788aa114c1c084ad176e151a700c04d009e0c826ffc251006e095a583c2db160d37f60328397076937ee0ef86ec9bf3174c5414df7880e014c1da4df5857e1c5a6f9c6050d9537c60328def840209626b0c1a9097e35826f2c1a91bc9183e34185cb0c1d2abe16a8aae9bdb172c5104deb83b207fc6ea893c9bd3036c6ef4de787022a5a6f2c35518ce00926f1c69705a60d541a74b6383fa2d8a6f0c9430da624fa5afc9b716bd377e2658a289bbb0fcc1cf4ddb92621b4c4964dd9884a13a46ec85fb041627a26ecc5fb1b961f7c4128aa69baf114c22880ef06f13756297857d0a9135866b0850e9ba701f41144dd190221a8a6e7c4bf1b7537364db88029b9714bc2be85729b9337246e58929090a249a6e5c48b090224ca6e4c87710f611f443c4dc1878e0ffc2008d71076136be2d18dab80da09626d1c06b04b1070e0d8834703860a0c4c84d9f8cc213a449c4d8d82ae00d40ad4af189c62bc26b8c039073d26ee2628683035226ea6b7cc6d05dd34fe16d837a99d7039c06c8876964313a40d48683145b1314516432385ba2c8218dc3230635339631e86c8978733ac3344b559242178c2f58be6954b24842f485e117cd12ae0fd8aa4887310e406184aa9693006400880f891af12cc273850e885b1e44216868b139d14c62988ce48dd71bac0b348d39692200a41ec4b91b55187e0f885d70c3e0b9a3c0c45108a60e040658bc30a991b8e37187810715090e4bb8a8283c30094472824311b615fc073852f107a234c46b866710161d6c17781e103ea2d5263fc00505dd1e9e24484bf0f4d090e0f8824296ab199c405898716aa0d9a121cc7f048600942bf88e499df123c3344cd9865a046c0ad4cd782ba062c0ac4c7f8a5e0094472883d11a60b9c17782c5058e038c37187810afe10f401288e50cce2004378854d17af15241f2838a848725c44008242958b114c22880cb07022b141774b558cce1ffc40589ab130e1d6c1b4819f034e2d5437786ed114e27725aac287050a15ca5a9c98706d127ae1ab86c093cb07840fa88a70dce277606882e88e6b0b9c321854c889f106c31b4243804a199c47241bd8b0e199a09cc4070c6d04c610e86ca804b06f44448243027222ec2278025066a228c1608131160a2f5a09ac773138904c6098813518da0ba2012c02511ce1a0c0de88890e6a27742cf859911c6238436f8d951b3d27764ee8735004a239c341844f048620f446988d713ca1dcc4088367138a027c1b486a311be33bc0d083e7096a))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec3e748458c96075a23dc3ff018e101448e86d70c6a0a7c2bd86671016261c1b7819b08f51f3e490857b0cce1f3c40547f9854e2caa3e7c9150d53261c655462586aa0bf21e7c2a715d90d8e49083630d0624742bd83cf1122165448c855b8bae25e21e7c57b0cce1a0c40089b70d4612b448a82a70cce202c4c383ff08060dbc0cd852286c713f434e80c7123a0ffc20286dd0c6a24842bd8097011a0d8c48c859505750d8e720866684873904332423f898a2dca0e9c4d90a41031e0e98921018e08fc48c85bf03ce156a11fc0c70b7e0f3c5f382431249074e06385bf123a0f3c1e881d31232302c11f8e3084870a9c41f423f8b2208ac04b808d05760a9c4748b7e83a7031c2df891d07a20f1c2a085f10da6074c32f8c171156318c62887d883a70a9c0e7cd131185031e448891d018e074c490823f0c4a073c2df83cf07a2090c4928c0b0dae1aa435b83630cd21e8e48084cf80da2ada1b1c7ff1342082c1b18c310ab50d8e1e78097012a0f441e388c306c60c2415f82c9069a1fe2121c6250b7e0f441e3869d0be2090c267476d855a28fa267c92108020ffc55b806d10ea19a4246876c848b13f436e423f923a031c0e98921047e24642ca8b7f04822ada11fc23f0b7e0f441e385410be2133c33988aa847f091411f8b7e8ce707c42ad44cf8bca16845bf829f047a133c339809705a20b5411446738416025c04a82fb05fe0d5446c83610aba230c10f831f01821e8c07b8dc0899f08f414f820b0c9e0bec17f835511b2133c461855d85922692267c661043e24442678e8110e9133e0d284870e99074e06381cf0b7e24741e783d10b3e133c4928c0b0da62dfc11e823f133a193c0e988d9131a22ac4d782fa899f167c2df83ff080a133c19c823f10ea18dc36c8e7e899f0f441e3869d0be2157445581ff099e36c43398d19149919ce32e891103fe167c1ff8405048218dc36c89150be63894486455d87a20f1c34e85f1041616fc54188111342203c46185558cbe36c2267c65f1915031e2df891d07a20f1c06389250be2133c0ec81f903fe08043d188ab0aaa24842ae86d9122a2a0c408881d14121d6c59e88c3065e0c8c72e89108aab07fc455820103f21e8c2aa81d90b2a1f3c40b867313fa091c42247cf8b7e2a0a339c81d102e1d6c4fe8b3d1712230c1918910899f24941e883c70be216542df84cf1242157431486d904a2245419c8e7d10e915762ca8e84899f249426785950b7e10042018243171224442398ab70caa1f3a267c4cf0c52165420083ff1bca2484339855d04a1379626786290c9616542df8243108b10041ff88450abb15741d84b8988020ffc334847f0edb24341c983b0899f16545bf829f0b7e20fa063c91d039e16fc1e783d11816074c46c80c71186133c71189211516263445544cf91860b2429785bf0da61894490868f0afe199c5c488010eee1db46f240c79d0e23642df8097012a3a2461884cf11560b0c1b08e8b06362c1c18e80c70f46263431486251bfd3a2e19782e7124238fe71f8756899f0c9c16882fd155e0bec190803b099d30c60ec81f111560c9c6184e898c9e197c490855b03b207c4455832705f53a1e46c85bf012e025435b898d115626bc4908e2311860c9c1688361063a0c6c33085a116fe3a1c1248ab69d0f095417f806d0251388e2bf88d905921a3c33387ff101620043b489871bcb1bc41a3836704e22f524d7c59f1b4a26bc5bf88c30cba0a7c4888a5910ea381c6f2891494b306945a1498d8a5e07c4711898d0a9128d63ad8aa08a130c84267c0c10f45074e2df8a590d2e142445582d3069a133c49086d303a514262978a350da624842bf8508946b14bc0f88e230a921f643ad8b3d146a230a711c1f10af615fc4908da500423424461887512220b047118b3c94b314bc2df840107fe1adc1aa88ab03e228d44618b3d0eae262c2a78549070215ec1d84a359b4a24842adc57f14b1133e34b852f0afe142445582d3069a156c0ec84ce8ab7025c04a82fb064e0d8a284c1f1099f133c2a441d3812e02546d28362839f24741e7809707a2096c0e78c0b04da09ac0e981c90b7e142444881e70ab628d437888011122025c04683ff080a0aec31b86d3037a248251ac097011a2f5449086d305762dfa2adc89103ce16fc2ad859d1241156e4488bd50de220040de45098d2e16fc04b80950a1215ec2cf89211d0e22ac1aa855b05f60c04571832714693a1e0f88a59899e2f52284c5bf0a1224843698b7f1b4a0a7c4618e87115607c459e8a5904f93a1e1aa8dd48a13005c34b85bf012e02542bf866710021bc45ea81f111560d5417d83270a1228d61b1834e8a130f3c04a816e839f16fc48e809707a20f1c492826b0be207240ea81cf1242142444885951506205c4fe87cf156d211612987cf8cd22b44036890d091a21d2284c68315c1073e1e8809704d6073c0e4825b0b7e02341ff84050f9e16441c085091156211444882bb054e18dc474c6d9122a06a42628a34908b164419a82510c522932284c5910b7e3a1431486d9122a2a0c408881d103228243ad874f11d222444228509118523a615381e304f9211619782508a131a0c6f988e9108a20fc59e86750d962a6415682770c02140c28483eb18193a165bf8e83853e20fa5c4c40107fe1f545c485469d0303ac07887a29cff) (ReplayFast.packedGroup 6 0x3b2607580f1111933c63418e5d19e2249a763c6cb0d9e1a0c274893a9d8b0a7c1b34ec3833e069c3774d9783ba2122087c0e7120102fe6cb810f017e25ca6c1c4e91b050126022804916fa213a424c84905cd3b061538a0a91cf265c65542a38dde0a8c1b641e99276310447340bb9126242c477884b11b60b0c34783691542270c1a4836703d202ea0e1caa113860d9c0f481c2868f2a841a3827106cd2f065e089c28347068c2874ebf8d0633c2633c35508520a9c6334ebd81d603c43f24ebb912a17cc44947bb8f762a82632cc6519553ae645b892f1633109475540e9854e2c6205ec683097a1a8c40e875b1022282417382ef017a0b1407486e70e1a13ac54c41c381aa070a75bc77319553ad615381e30352039c3c44eb383ee07f43f2419385ba10dc091819301913a9655782fd1d4a0bea758c037007e0ed2757c0ef01ee2232756c11f1a3e27541bd4eab81ce358205dc0bb03853aa626e8e9f8022006c74f4ea7895a143a752c03b0fc93a8e034815c9d4304640ac4e9f80321fa26ffc2a506cd0c86196886106420c6c7498dfe9d3b0e5422a4a47948e1e2a74dc4d70f15007e10f801e9d33022c0dd4e9791d60e620e1c1a303853a5603480989d2701846c68159130600ec1274e91865e3642747c5a3004d3a362fa86ce9d1726dc5d44e89835231d2743cc8b0dbd2f166ff8bc50fc9113e2d0844e811b13440464bdd81fe2f72742c5e30ac93a0626e8e729a7f088404c49df85ba34fa046c4d7011a004400c837b13bd39fe56184549cfb004400c801b0f7139ce00c801100361fc21ccc39d0732399e1ec8e4b8032006c1bc4e418a76196a718ce7305cd388e26c8d9c9c33030407c4e15872a11626ffc2db1c2936f658e87569a330134028847897e70134027831a96cb0abc3a1444d8caa11342b2455988b2156435e4b498caa16fc2b0408d811a3862561c08d16912afe0468b648937023424d49d3811a2b0a008c08d002100660468018822b023408a498f811a2fca00dc08d0035260e0468abe80ab023402a4975811a25d2492c08d1305248604689d28133023404c4915931e0b9a0c9c19308ed24462a7838108b124360708b1a91b300d422c48c389aa13743c548ab815e02d412b47558eaa0b9a43ac6930d2a1e2a3b2c75b1395133e2c88db8818f032c07080c688071b646bb43ff9aee25321eec1e301b206bc153878883a7143c1ee8512818f24ec5a88930812b0b64190408d9242236449283ff0806023448a86d5012a074c48640958eca031c2678875012a0cbc19a88c3160a22aa3b2c08d122a346446c8a7b124910062748764811b031c04a808d08020ffc2d184cf10ea06bc24283b9004e014c4618109028636f455344cf812a168c26740c7812a24440638de586723642063c9110cba02542008403018e24446c8809486c70d8c1b640c7865e031a6e0c7ff1ae728245534d558daa19ea68cc5a301292c2e33082d916152dfe0fe8c30960b0424582492192422dfc0468c178cce2e264058891930e255204ac09511212dfe2c1808c95c716243334a318bf61016157840491b323643418db3011926460e08990945f10343114a1f8ba625e250ec5d1123b133435349198d3a0d6246cc5d30119212672582ee8a13333c3374095812a2484654808c87a3108c23640978cbe0cc461b4095811a02545bf88aa812b2e2404682b3012a025c49286d506aa245446c81a9185d025e04685850566305c42480971232174c1e88c5d10ea0f1c48684cb0d4e287440c43c781ea0f1a1e8ca1f01190f1e19b8a2f169628c40e7c1fb040610cc1be41278566247204bc08d0b0a0acc7334095812a2494155808c812b305c1158097012a049c19582d1186612ac17e82030a11025604682b3182e08ac48c85cf039e0f441e3808d0c1617bc04b809506560b4461982fd0076081c0e481c7063a0d8434b835115c61b0a686c42509d23582284c2250a1130c60788302855717ec2c282ab0809305e32f8127824e230a5c4c08d171215dc4614b89971229444554c018e861dcc4d087af0b81031e2398401012a100c0634b89811a2dfe15985fb142a30024cec1e31ca524762fd84058ba628821b1cd390c41049e2bb808c818f11d421b8126811b267448c8363018e24741ff8405011a167c319862f053e1b4c73b8924962b197c6ae408d962a02344924b5f8a5e16046864b15933a24644488ab78b0214bc55b408d86c6031c48e8097011a0ffc20286d3057618d255bc6831a19267604680c7123a0ffc20283630b2218cc04b82bb123a0d8c0638591133a22ac19a81ff1aa9267648e8363080a0ffc06385910c5e1b4c49286d9122a1004201899d121a0a4c48884e9156e357419c8e3710e92ade48e8363080a0ffc06385910c660a7c32f8add118607646b949db8f762cf24cec9db0be621d4488833915e51e8e0ff89bc86c7267443a87a3124a10141ff80c7123a0d8c319829f12422adc576c1a50e992ade20083ff091a24341d88e77072624624cec363133a133c44849af93fa199a4d2c2d106520bfa4cec08d018e24741ff84050c66025c11582ba931b19a45af88009203078c17748e985a20ca417e47a392420d8c3d147cf835e1d323d1c91d080a0ffc063862f0dae18cc48a829f012e023415d81a90f461d3223dc66116290d8e4908363124a)) (q (ReplayFast.packedGroup 6 0x3ac0788d21063e1ff40e881c71d321fe40ad8edb075a0ea454485631255088e48088ac838702ec06580d318ce070c497894f044633c449c422385b2198408f8095063e310c111835f1d2a056c0cd8a29937e23520e1cc670176032c0698a2912c23c6c78c85870386199a514c2d90cc2047c04a831f1886088c1af8e9502b6066c51488931e1e24c2514c4891336227c34184bd1b7627e64fc8a289337161c4cd4c678176032c06987bb18ce24e44978cf189d211f47764c6781a61eec4b08dcf01a61eec4b080bb01963bf468688948f770b64330811f1886025418f8017001e088c0e3835f1d2a34ec0f4c35505f502ee06987bb1d7e02ec0f488b7125e253c1688f0b18cd07a677382d11e16258433487ff141233c40f44ebf85b23c2c78b82d91e16258475f8f1b9216212c47789271e0224c278cc8950be6227a75fc2d91e1619a40e1c1c31d7e24ea78bc92f129e319e2f989388f77034c05d87bb1e2e227445b82d11e160bf449c81a918cd3c5e77382d11e162cb64b08b2d1b9f1fe44494b2d965a222444a868f1b9d2cb62c38b2c9dcf22b4769c4891da91eee16c8625116e0b6431288ad1e16258416c8f0b110a22bc0de81c389d23b9a05dc2e31da602ec48f890310be22744978429178224e4330811f03861eea05dc7a7112602ec0de4f1580c6277a769c2e301a60b647858ed3125e24e42748eb89da70b8c7828ed29e17198408f81591d13055c0558974827310a44978cab0ee628246208f131271034e09c8329113a034c56dc1a9116e032c07440d382722274069811f15b5034e0698139125e22747858adb95b6253c0d488d5103a2e964c38d7895b704e40698329113a05260d48d790ee61dd450489710de2052252bc5931be1052649c84e9125e22dc52b85810292251a52bc93909d224bc45b885f0292251c52b852f18c60bbc173854d01a2038c162870187ca1b8a0a4c39308b22b6c22a8b55089a37f40ec859305ce252c31f8c7a8273034c1948139174a05244808885115a228c2c3868f1e2a22bc6558661085e1dcc38084769203032c4808e8911112e9609c80d306522e9444288ad1146161c78a8f13115d3c562418c41177a19ba789c11f1e152e9609c8ba5023e3c4677e8f10974b04e40698ba511263c2c788c89509063b42785c661144e10bc783c47708a6115424f83a909f2063c0aa40bb90161d6c4c387ff0ed202ea09cc0d306523c1c44288ad027203cc07687cd1e1622e4787c1bd1e1b20044db88d49e1706a47858f05115d3c2e34b82d90cc210bc32d853b0d9222ca783c2d901a63bf4447888b1062224c09c80cb029203cc07687b30352005478288950cc210bc78389ff113e1314727850710020c945448667038e2264784c57b15a13c1e29d8f0391321b264cc8a888273034c77e889303523c1444a8661023e10bc78184770dba227c2718683098a2354408881d102e206c504898713fa1f2c3648c7b06de199c28885f511360a7c2bd81389e070b6434b8f029e0b06a44cc83449e0719840c98a27085e014422984770cb611541c78395093e0dfc29e86469e031a0c2748483068a2dcc3ff880b101213042588a09130e1f2c6f986c91a7a180451f81b106de3bfe0538512920306f4405875b0196240277ecec103792e960de880b0e8a261c2c382a703c635e411d819b17493bee0d480e89d7311f475c40d38652034c244889d1d6a22da283c1a906be0d741b480990ee61dd404d8a0900f625c40bf82e905de00ac31f8a65114e37cc27586ee8387122445b847d1272217c481891f0d1e070c40e882b0d9a141c27f8a7f129d070e16189870eb61dbc0e183688a0f1a3c45b86cd1872138c283894b08ee0c5c32a81d91d9e295a76dc7ff101628244c386cd1d63141c1b440d381a613a4194843d1d7213a477386689783310441589870eb60da466f8d3d17822a82069c329087a034c29bced31271034e1948661023e3ac441a88a51152221445b85870cd21ffc4008809135626143e581a9097e283446b851509c611dc23a84230742111422180d301ca0f6c29b85750ae2083c3008980895f139c2574eb18f4e1eee76d889c863319644ef8b1e862f1eec1b44055823601b419689d304ae096418c83171d62107c02a4e99831a3a641b04ef983ee07f43f84ef7865a008c42a821f15820d7c04c895516d224fa77acef105fd3bce0fb81fd0ff93bc60fb81fd0f713bbe3e588089dd33ba46204ee79dce2022776c4251ac13bae07882fe9dd320a4773c7cb14193b7621e8ed30f4e3b72772c8230a5e1c5a771ccc706cd34fe5f98d3f06353b863658df30c023032363c63b0d8e15ca755c4bf035236ec31e8eaa9ce309cc2a44d8389962ea23d8c1a9097e1ec46c14dcf89d206a46e745038a060da23fcc5870ff114d629a86010e2e39c2634cc6915413b7e49f8e5f18493b762f988b898870b6404a8c43063d3b6e0d484bf01ce2ae43ba8d78957325c44c28ab893970a9c1b387730eea28244b88a6513953b6611f89309daf1b0c36085e50dc13b5647386689da322544448ed118812cb61538b2c9da722bc3d389269da32ef43344be386da074c28982b117c53a560258e949d9f17942c985609d83202c4c38ec09d9b20f43428d790f2a067c0d38712945b06a45164e8b89963a2a765c32905a238041aa869711d2) (q (ReplayFast.packedGroup 6 0xdac22f829f1666252c2d0805484cb15643e84161835213a4297885f1206247c3e881e10d1e0b0c6208dbb1056208c41484c30966261c3ad876f0e2e1f2c1b5834914d610ac289816102e60a0c0538a3f05da1c3413281f50dcd1f4670780990d361f444a5469b8b421a6a56fc06d065a2b3c0ac874701e61f92473c8e71511015602a89fb80fa2b223eec53709d23c142abceb9125d026e05d806d03860cb408f8abf159e056c1d08557174a082c04d88b7115a14bc2bf84890aea27ec332409b81760cb408f806d02b62e94110820b03861504567855703362afc1d080d3019615645ac892f0a5e12fc5e08e99063e2f1432c803b08ee138c56f818f1d56096404c809b0fb92f06196806d023e2b3c2ab892f097e056c0cd80cb05b22c2c4ba898301362f043ee825918d300ec10447dd90be240c2bd85a10aea252c3f187dd13561f7c2fd8987130a1fac41286cb0d9e0dac31e868b0a0a0a942248c0d07ca1fda5e0c4bf01963aac2718477084610dc1be844500761e9412c89ab0af615d25acc52f0afe199c4fd8574838702ec196855903860e94569894716af3c1449a4ad380da0cb42cd801f07720edc1cb8ac91a36045c0ad80b3816625d20e1c06d065a047c0698acf0386251c2ab891591661e9c4954557823e10bc3a38eac83870cb4036811f02b615643dd8e991306155c6cf874703851eee196806d023e056c18f831b0cb20c64110847715be367a2abc59b065a01b408f815b05b21a5c5858975130602cc6cf8259077603f42ab80c50cb51566026804f011e02445f9809506c1084e53685588177084c05d865f06622d6a21dc4cb12ee20745d443ad858631a2109c3ad112e02ec32f83310d3a19ec33e8de10f760ebc21d88df0d1e0acc2bd8853122617ec61c8d671056209c4c387970f320dac31081a7033e0f7c2cb8411127a1e746e5821301091eee1d6889701761a7432f83310cf63784159867d1162165c5e0893c8b5b18fc31d8914875b02ec32f83310b5a30fc33d8b57017616b41d683af8cbe0cc41688e01187e03d46a6862505fe1164229803f08660df40e3831d1d320ebc0ae43ad8176197c19885ad0cf61b4c34e843b004a1a3c1d687bb09d21cc44158829130e1f2c0d4836b141e224c1598dda8f771eec44a43ad987e0cc408f8d9314020eb474c815a8f7724dc61c82b315a510ee168865f06623b2c1aa86970f76005c61981cd039210ea2d6c0bb0cbe0cc44da85ad1d0d284e4a4891710ae23ec63345ad8b5a2d6444280bb0cbe0cc433e89b50da6284c2cb8899112a226c3e8cd730fa2382a5acc0bb0b5a284c5ac865f066219f44da86d30b2e22cc45a85fb1cc222bc2bd8d730fd6311a6cbcc35126d2d6632f83310cfa165c4da86d31b2e13a45ac8bad0352373e1b487730eea28244b88a6505cd2d661598b589b2f26d43698935126e30661598bc18bf61d2a5acc1a91831284e198811f085e3c4c4ea80ed038608da2d6c0bb0cbe0cc42d6867c8d37107c1dc45ad817616b4198865f16b116b605d869b0cbe0cc433d86d31136224c33e8a13112a10942cb88990a5e376415f82d9004a1a3c2d68c389427197c198867b0da6226c33e87bb1b2600941d08c390b2e209c50988988d371a6c05d4ba58636025474c4a138f2e2cca34dca130cbe0cc433d86d30cfa1a745d282d91b2e1a745e08b191bb61a6c4158aa6963313a423e8b1897833ad44934ba58cbe00943478bc1115a22d44578ba5084a208c2cb88b30a5e37d46ec4bc1986a376c49b885b11fe246c5e04d97915a22d44578dd90b2e22ca509c65f066219ec369867d023e1eec0698d93004a032c1d6868f02b6066c63a8e611426396a6c9c65f06622afe08f8abe9a77338c4a14cf181d612a6078837a8877196c1a884a90875319e46a8c5992ee2072003c1e3000e2fba354c6a90b1a3156405866693c327846554ba598b2228a05fc71d017d2cb65d2880a8d371d6c4c3890b109623bc34d40bb8176250465e889695b706f44eec80b12ef261c3ad869b829207466cb82c713b9052666f81399d860da2069c661023e2afc7858f1502b102ee06980bb02920744214813901e608dc6328938827310f409c41d1829202ec06981d1019603d4079823703521a6c2418efd1da11a6e46e8c75115d08de330811f085e0c646c9831e83a3052405d8f131e21052605d814901ea074456d889c83a302ec0698b2d03a21a6c24187f9046d1a6e44a822312ee06f20e8c2d90cc2047c2178095063e310c23b81d106be13e434d865a965b02ec0a480f501da03cc06580d303863c1444a8efb115d070e34b82d90cc2047c21780951c0222340e889fe82930b6405d80d31e160e940e1889d127213a40a4894f0352131459688030d4e251c2df85d314ae252a596c6831022205c40d8a090faa1f2c63d85111296101c48089470a5e160462a49018726164c1d8414981a60b6478581c3113a02ec21e8625029108de44f88311116223c780422391aa24ea0e1c0d305b23c2c77e8f05112902ee0e180bb01a6088c4978429046e24e4274847d1dd108de0e180d30176088c214889d0cc2047c55f890105a23af4690831f041607440e38e990352056c1538053075a0ea41b585630eee251c3a0858103ce08da480c89d183e22da111cb2d0cc2047c55f8ed31126236c347822305a2) (ReplayFast.packedGroup 6 0x10d40c8c19102dd0d8e2fd82b309d213ac1b683630ee6103c20489ab1412273431d8ee093d3015446088bd107227a44688c670be6228446383370e3d27a675a88a1066e27a44cc88cc93d306a446bc2b30bf631ac1b646c78d8e235c31f8af493371b4c51c49998da62d024b5c2cd0221235e2fd858518261b1c501896a8ec7101c5c9422d845a20ac54c46c78ec220943b18797042a16143638c128e3f19745ad46f58da62aaa02bc1a900ae224c4cc889c8887348c184405793d224bc5f7877b0f96109c4cd89e903522fbc3b98a0913421de442f8903123e04b422186dd15ea371427384eb0a0a18fc16686cb1be6044430087190e3a1c7c3ca8d150e2201d415880570151110e4f4899b17de04b43bd87cb125e283427581a9097e145446b8903123e0a9c3ba89850ee6268457a8dc50c8a0b3450a8443022218041ed86f4994724bc45b8c9d81ce2fa673a8368978326ec49849e9933604b47698bc113d12f8e596866693d3242c47781a912c2249c27489e89783116c259499b80aa06a4467899b11892e96156836c96e3193c5b847478d1e10a20f6c1ed0e8d2e8e0fd82030fc92dc615f865916e20c2a259c4b303792d66051851496af193c7064b0789aa3a0256fc2d30d2e3b243124ad386aa237c5f789a393462aa255fc69d127e3784555c591093529c615881a706d9283e19b896893f71a3c6b08025019625a24ccc9990e9127e60738988937f26fc5d449e9993a19a45e1880b10121a2c34689870f962f8a4eac045008e0c3a4b4c2d30c491f761f385508fa326ac4d082150b0e1b746e2896917451eee16989fe895326ac4d0821515ea1b746e2896b05960b340c3860502221c6438e84a90dcd1dbe0528efe8e8f0e242a646dd9342282471644b38b0e12ca2b9c20303f61eca259c80b0e8a1ffc50489ab1342085457a8dc512d625a42ba82cd14ca01141fe860506e613ac08887190e3a3454254c7110562328a069c21506da269c3bb82bf0e8232bc18040bb8cc2047c78584770196391a02ac0bb00aa034c32f896c88bf0b44196806d02c20ae2069c0bb00da015416880bb065a058406982b981ea056417f8e27009a07dc701837908a9034e05d832d00aa058416880d30cc20e94713834b0af616842cd82b90fe224fc49e89411df2087c2fd8961049e19b414f88070f32311a15cc3a5065a0b44713834b0b3616842bd81610572111422f844509d20b441968eb3125e0bfc2128e0888bf19943ff8a0908be2a9c496445f90121f2c213c4e9141d0d2e1968161076e2a7419683c3003e0e5c027837881a702ec196805502c2156406983a515a60d2c213893d127e250477c85830bf6258433287ff100e26ac3cc8dcb0416093c14f8c46884f0ae42138445890611f4497442789d2109c222892f125a3704336444589d20b441968dd91296256433287ff0f5e28245388c410be603fc471894d159e3b2a213c2d1065a251c495894512b210942fd866d13d21ffc10589ab141215cc31d8c7a86972b4c168832d0b4204e454e81fd04b10ae61d2832d02c20b4449c890f109e23cc493893512c214bc2bf8ef50cca032c07887ff100220240d484bf153a1ee44d589850f96112c2d081bf088a14541ed8389084e24da069c32d023e034c55f8acf0951088e10f8b070a7638cc1a581d682c303ac08b815882730cb44e982b9023625d466c405581763a3c02a40b383e20bba02ac055128222c442a80bb065a04e41118161074a01b40e1893d0afe199c4058801130e1d6c37880b284472154196892912c2039c08f806d02b6066c63a88df1616260c1b487750eee25c44fe82ef0cce07642bd82588273250442a885311ee244c05d832d0cd2202c40089870eb61bc409c892902c20e9403681c3127a02ce0598117023612cc705893e816701b419681590e8e032c07987f1138602ca0b0c32d0cc2047c069842f159e03b475641398cd220044c2880b0eb6261c3ff8a0901ce25cc177863f0c8a37cc2238033114e04e2059cef711bd015602a86dd017605844a7868301660e9449c84e9035223542628811103628243e58c7b0a2201b44a584070b420ee2059c683065a198408f806d035223540ad8811103a28244c38a9918261b2c1b584e3129617d414f84770b4218dc32c80b282c3015405d845f074a058476a8483044601b40e18817126a141e4fe8a8882c33b744b081611159117e05d832d0cc2047c0698abf0ab22b3c06583a100da056c0cd8ba50416155c22f8489115a212c477890b12622d642628c75122a236c28387ba8aaf1d1c079837a88bf058445688b9097a1a0c4fc8a2c82c31e9c76c405581760cb402a864d0cc20e940b0845f10c222dc49c8be90aae1f4408b811b0ede12ce03684b28fa301b4196874713aa056c3f28ac1031a06ec34d876f929614de2fd8e7a896716844e98aab13f5117e4738160885706a4176c9990ccd058602a8661074a02ec0b0894712722fa42ab826580da070a0b0c0550cc20e9405d816100da2d5c0e1c3930b360eda0b0c0550cc23c1429b409b8096056202ac0bb038601b404d83a500aa22dc457857f09d2120c0d486650ffe20243e58513080e35cc1dc85a11169015605d832d038601b404d87dd074a156447389390a5e06a456f81170236058413281e10d1e0b0c620882b1046209c4c387170f2e)))) (q (q (ReplayFast.packedGroup 6 0x94c38c80b1022206040dd426180023b5449741c5870617641f540018072274402b812d15560d54769891f1206217c21481a90d1e0b246328cab0ee61de44d08769141231345e9834914d607140b1825d04c2098c08887190e3a1dfc373871100f2102c00082ad01512aae1998ed3173d27464e88aaa994728244528835186318fc7708a6495573b4c45b49d180721e9c55541b18582274473641a389d6068a053c1b106da029c28a4c0986662abc53087fd1de630c25cfcaaf1d7a0c0c17e82d71d652d0619981ff05f52aae0d48ca294af0ff41fd86ce932727e44bd877719551f863ff880b1342261c3ad880f06ce2cf4105829f173d00e602b805500720ce43f088a10c4a00945438c6b11991f8601c8057067201544628d911632231a399c20114ad00e602a88c500ae233c55588a10c4a12240d484bf11761a3c6dd84e9118e13ac01c88cb0e660dac3bb89fd0afe1992399c61115be12fc0d483330912230445e8839053e0a8415782ad119a02143ce8b4119321f8417f81bf0196264c399807b0f521f1c54785150706104a5a0c33300c2168412c4611866603ac08c806d02b100e63128333035222ec3478dbb09d2231c27181ff00720dac3b987770ef628244fe87cb0d96199428a857b0c2223342f289bd15ba195c29d8b971c4e1f8201cc29f055e23342f28595137a2b742b382590a762e5c01c87e095570154555462586660d541698aaf0c4a389c07587e095bf07dc0fe87e095571e9c4674a5783f21f82507c8a703be0b9a02bc05715be283c4588aab128603d444b82a71cee20fc49e85bf0ba6295c49f4adf80ae225c4948aab12862b4e5f78e8b0ee92aae02b8aab112e01544648a0f11622b4c49e83370d3a345c49f8de116812b4e10a8ad3157f15dc55f4a0f80ae225c02a8a0e957b1c6c0884aab80ae04b448988f710a60154464889712821d162c381bd0ffe202c3e887450951283e5fd88c88f0313a472e86dd105620443b384b393de2bd223cc53d05bd0d3632c84330ae60bfa02bc057069a2b7a02bc34d0966015c02a84790f02283c5f78773137624ec27486dc941f01543c0842f0cba372c5f7478191a2228407a81a9098a0a9c1b78775136e1a9c40185bf0ba6232c52b88cc88f30154604834d80aa0d344438057096611e444a8781110a283c63280248f0313a444388311116223c0d48cab140e1dcc3ba877b134228244b887cb102a1cc4367810b021a1a2c3468289167a26240e0802f0dda2af43c884c30816144223ccdd908f222121a6c7810966015c02a834d155600945ef8c65118d2aae50788af15562282507c0f5141d0d365fd8df483230d340c883509beb1e0402a88c7139713a44e547818966015c3c08dd98cba10bc68c80f5066e354c5a884550d720c0c50c82fd007e0b541bc478180ae12cc32e842f00aa1e044508cab1b971dcc5b6c9a10dba2db46e2478180aa015c2598bfb0f0111e632e842f03520da43b98775134225c440a898901fe032c78384789b3f165c4a84781835222f441c83690eea25c446089770fb2197421789cb09c62e5c2b587e10f020b7c60f802485bf0b7c4ff47818a7614f44658e4d03d616043c049e193c239724d7c9bb127512ce4d78d9f0966227444a8d61890613a41a28bc30ffe18fc31e89a10f5e28246b083088967367c4d784b312722aae2748aaa8967367c09684b29b3f26bc02a888700aa231c4678ec1068926be6cf89af15bf26ec44f49af9b3e015c56f8055135e37064dd894e935f04b4259842f11a2228407a8453095a351c5d488cb102e16344d74d9f80ae2b7c6cf889d110a06a46c9cd931e05367e02b8adf00aa367c45b8d93128e06a407a88cf01a716040694d93885e364a069c2a7100a034c1aa84289b3f015402b8adf025a12cc21788a10352364c465858d17c5364e07a8d469ac311ac6a6c56f0d9d12ce25981bd0fa21ffa281c68310163b6c4c38b730a062f0a604cbfb181132be2c68666981320e445e88c118ce234256fc05700aa2b7c443889d058206a41b487750eee25c44fe8b3d05d2199c0ec80cb0af63444544889895bf01545fd88cf107222f44608ada9453202c0de4a03872e159a4e6c9cd002e2b7a363c4011029015e02b80550d8e221c44981a9193a221419b8a03113e1c7c75d4a03866e280c44d8a2909c613a444a865d172e302401282c90d1e33fc44c8c390a5e208c41387170f2e108c59983a108e530261698c0898d730f46554c098c4a273407880150f6528a6501889b0bf6278436749fb897e06a46dd863d13f528365e68d7f0d9527a606a8c0893470b044d089cf101e08646bf46c780ae06a44f486c7134628a449849a3835212fc64e89bf11720cdc50684e9134528360d484bf137e1b743e2842713471c7c49d46c7941a268c63588ad14061b1a635ccab0ee626845ce49a3941a06a464e8c6b0d8f13a427182150d8e22d449b83370cba2e5c657847500a2273401289a3195532be07f8dc513423ada635c1a9193a28343698c6b14071b4c5014c6b89d235dc4574aab8dba1dcc5f74a0d8dba3ada501c337168127a602b8055107222f446088c513d2138c27488c70cba2e5c50188d118ce228419b8b5a9407197441d81a91d6a228419b8d530da6233415989cd185e00924e6c69705a60d5456f82fb039a072432d834d06a2) (ReplayFast.packedGroup 6 0x29407189088217015402b810b06722a1c205833907d909ce61c882b0eb6039c174410b800224a402a88c900ae250437388b10666058c46f86eb00da042c4b086690ffe202c4d0898715520d9c105873e821723240b188df05921bac312893d0d1e116c085852f0afe199c3ff880b10021da44e789870de229ac21f836704e6151a312c06d05920ccc0ff83c30c4a09620b1c33302c51bae2bd85a10cce24fc61d87fe8dcf00044a0805511920b0449480570dce24f407382e912e2200454446e780da232416082e3125225044298913025a166c3f0866908fe039c69a8c9d05d203fc0cd819f0ea225ec0aa89a10eee203c1b3820b053e0a141298ec304021c6c07e80b7022118b616b80eb05fd189614f8e788c2b0abc61245038a723a1215cc5390bc62daa0b1c35505a62abc5308e270fe1042e46486691016261c3ff8a090ed226844298913025a1a3c1648aa917a61b2c39d828906d20d2476181631579011e2188966805714ec56540018002015c015804701ea0ccc15c810b074a124601085a3140911f60ff8b4a87a307f43f742b9866603d415c86110c2a02fa15cc42f08aa0c0c17e8a19155e07f43278d1906f1011e02b804700420004023805700560ce40dd83a50dbe167c33e8cd700da0ee40e1862d156106ee579871d1485011e01580470217370476a8483135d011e0158047117222dc341850308fa19a2015c00100ae015403a802a816b1a3c6558c650ee630b449b402b8056000407a8057066625a40858055016a01b452a815d01fe066c1b48773134228241858bd317e1042e07a842f08aa184405f864f05aa34642b58378817f0ccc03682b8816b0ccc07a88cf0c4a22ec0d4868f016a231c4ad8c2b09d220a46dd806d14aa1e6c25680ff07a2114a05ac333085e01b452a856b0232326415c402b80aa015c000802b114222dc41b81a9016a0da44578777085e27f42b58a8911660e4c4ae8a6f1c26135462d40b59ac222da015c00100ae0154015807586722a1c205833900da168c5a383b9071e02d2015c02b008e02fc48f890310be24e427481a918ca32ac50387730eea2684504807b12e2205439886cf02160434345868d0512373c4c481c101c61b9c376870d0e5a1e440b384c300ea05f205fc047017e00ac02b8483109e23cc0dd4047817e00ac000812d008e240c42f81a91956281c3ba897108b610f459e89890382034407186e70f6a1242023c001005606a46558a070eea1ddc023897113fa2cf44c4866703b2032c2bd86eb1a222a2447d46eb88b6015c0ddc06d037502fe0158001017e3b5449c84e9035232ac50387730f5e28246a68aac817f04b422d842f1daa240c42f81a9140e32ac3b989a1102a1dec3e5877512e22cf44c481c1005e032c06886e708a61c6425681a3022100ae0008055025a233c015895b017d00ae0158ed48be71c3437789e5109100ae65587730eea1ddc504897113fa199c2bd85f301960ba401584ff14c900ae655877512e20ba416382c5035231d4177877713fa01ec3b98a09117a20e43b784e709d605fc0bd802b0dd517ce2178455072617ca3b7cdcf14ca076417480cb1a2217ce54488ca88db07bc0ef86e6817f19a440589871a7a20243e587ff14121ebc46384e9118220e461586cf06ce18f4143876f08da1c4405f4421867219745164001884200045e0447d87d61a8c27f850b142e2a62210c05708420ce423e8001004201b42d186df16c62d5c2f98b97153a22ba5cbc65d12da0d6a5abc5a300da008419c88b9153b25b432785f71c4e0ee454e862703fe2b72555c2e306b528b66a988ab8cfa1c762cf86de8c2b0b4c1ac447d80ae10840008b570c2a11f44c98de515551856000842100ae0ce45b188ab0d0612f40d48a2d0be623542718aab1022207440d865d1412261c3e58db1172e1b2c1b58515053e101c30a871d116a167c19c806d1a3a0eec01f8ab08e3b0ce46ea871d0cfa167c00e4b63800210844c98b5780ae0ce402a88d10be636444634aab867222bc6ea871d14c21ee2455c3391172375438e8a610fdd10860008ed31b810fae408881d1412261c7588a9880730b045ba400180720fac02b800106721084543892d081622ac456835518d60092455c5fb19561dcc4d08a09102a1b3c55380ff09c611d4493442180720fac0008057067230244568a87125a17ec65587731342282440a86cf154e03fc271892708ea102e2d1800287db01b42d18b4707720fb405ac421011602d46e988aa87d7000402b83390072102c1f5847d150e06a464e89d106aa00946c88aaa943717ec15785cf14350fae205803900ae000419c81a9193a2a1c6f283eb13f60d54274802515570a0449b43eb915e0fac45a4a4b8b9e359a205c0390002015c19c840b08fa06a464e89d11baa298438e8d910f7127466c888ae8817000402b833908163754530871d06f627ec27184e90f7219745ab847508e60bec0268e028e3b03c45b1440b8072000402b83390352327454388b51b2222bc1f5caa71496109a130c06102b1000601c8057000224bc13083eb18120d5446d868f19563b6c3b989a11552082c1e18a8912550fae02b8001125e09840368445007223bc42588ad037704b40d48cab140e1dcc3ba8777041626844b889fd102a2cf44c4866701fe02e40ec802f0382032c2bd81550dce)) (q (ReplayFast.packedGroup 6 0x5ea067c0a7019d050e0ff8946813f027c0a140cf88261e7c3ce877f010a1a2c66a405f8146011445880cf00be00b644281af005a22d414b8a3306d100b625f80db035e122c30583690eea1ddc3bd807b130a1c943e5817f005a112a14bc4bf01b606bc24584af084e068c28a84bb13a2103c19785a311420a5c3908c7917c90a5e45488a5106a26845048ca3141a0864184405f819e028c02288b1035e122c45b8cef1016200440486ff0e6e26143e5874d01b612fc547817f055e00b6016805e82270a5c30440cf8146011445880cf054612fc08942a389161b4c06d8d771a1a22ba089c045116222d41158e61035e122c45488a5106a1d0c3bd87cb06c6143a067c0a3008a22c445b874910121f2c400898510161bfc4c387ff135606bc24588a9106a036c25f8c931a1a04fc22580cf0346145415183db0f061e1c38d838d0746044c2c68c1081a703046ab832281470004022886910f6028c43f85dd0da627940698867066a2c9c4fd865d09d221e2069c6d313ca21ec06980cb0da634344c949e59aee3722069c6d310f6034c1aa802518ca264e6bb887881a721ec0d486f510fa2424435866301a517760008881000217723d3c1f703fa1fa20c9c66103251776769887a81470114051800110d217746e4865d12da219c3d3899292cb1db443347a790ce1e9c67f45dd808a028c000887b10d21774433833513f613a44f245dd8bba2594051499390fa162c15985cf0fd92596000804510d225944c98355186a00924b2c00110f620b4437887305ee06a41b189fa8bbb0114051800110f621a42ee896510ce0cd44b4802513d331944f2cd9110f1259643e882d10de27941aa8955004a1dcc3ba877b035231342e7868f14122a143e589650552029a4f2c76d12130b4419582fc8bbb0114051800110d224242ee886692130114051800110f621a434e822b12120d540dc8025013a319435c88e510f12426484899398661db2484c20303f61fa416b82fd0f4f0cac3b6c57710d5028e000887b11022e243a4405f891614540a280a3193e104c02f87098e121e82273c1010de5029e36589090d99011600087a7008a21dc49480a7126112f6342876c814f1a0c48588ef1096271471b87730eea139c5048971136e1b2c5418ba90b520f9c3ca87911a16077c0f786f3114e033413d40458f4e029c022894308db069405ec4cb137d016602c8144814f000443d8883097a2ea440d87cb102e1ea440e898710222824341882d10de21cc54c86cb09d60fac1b389e9014e0a1c05e846d0e19259e4c4807516791e9e3d380010d3a1f7443b89671bb6264c49649af83e22a824c9c929035e036407488931b4a38ac46249678fba24a4000887701b20abc4b34991931223124b3ccab0eea25c417485fb14290d8e2c283628a9318ec346854d0a9217345d3490d8f060e2a3eec7a70002011434e887b0fba378449f81a501c203a4486496192f6256e3bb8954921b225c2cf8da511922c1468489328fbb06941b487730eea28244b88bf906eb18fc60940458fba00040d7848b01c20da413d87730eea1ddc31f864505820b141638a0912e2261439287310d9a2c245728375008a2c6c275803315f112ee25d84090a2924262758bcc8fbb1e9c0008ceb1632264c003887910d63a4443347a78f4e250449784bf0fb922ae3b98a0914c91f7600087a711022504497848b01c22ae43ba89c48f4f00043d3887b12521ed65d08c8e8f4f000439f86691016261c3d389c510ed0dd61ba837111de2c24437476f87c61f72022c04510962434416473f891e2e8443b473d8b2e159c2b0839719951cee69e86850e5b1db41b34075805e205405c80748e3b03c41018302839f0e4c5a681cf08a90e160798a6e846b085411a41bb8e7a2bd203ac36706d2203c05282851321000602b800100ea250c1c281bb11620ccc42a80f51c0a1154036839302ba24f40cd86eb8bae19d2210c823136e36845d441bb870a000403a89430d0601544648057058210844a08339037624cc2328751102211c432688ab1661119634189a1141215b440a8465153111063a8877310222cf41b3827915051086429891308421d443ff88111312199c54180cb0af615fc2df8df11279108634189a11412058c2b68815153237cc333846512090e16000807512861a0c02a88c900ae24a422089410dd622c421089331b06204440e8817134228244c387a915321b2c27684ef1be61804212885311ee244c1b38369014a132c3868a3f0e3203961c280e508911c6668a8a9a8dd7000402a88c900ea250c31289288dcf0a7c68e46258d0600e22b6c2c1134228244e7880f0ada1b2a220c943125234ec036844111620ccc26589bf1752066c40e881702ba261c4fe80eb01e20d9c33387f1053e15ec03e444188fe1a0c429891307da2684504880f0d960a2448281630ccd0fb63a88811131211045d4416393422824085cabb101d01d602a80011192015c03a88b102c6237c164810b066603d4036815d02b2066c07f8a3a80eb042c02a805700ea0fb22f9c77312a910fe1b383691bfe02940cf85f2881717ec4d58a09171d0fb602b810b0002250402a88c907da102c2bf893c881701b40e18583074a24fc217895d0bca384458343ed8582199c73587ff101626844c3875b102a203c1b3836905d202e40e08285033e) (q (ReplayFast.packedGroup 6 0x1cdc36882cf02fe13b4340472d8fb60e7a2dbc6370c72178430440c58112106c36b80c1018a0c7c4ba81991966136c26986b30d76006432d85b70c5d1c8e2d0805e8e2b16844e987150442094238ac5a113a6368c04c46e983fe09d234fc06d071a056408f83a48a4f1af4293869509f51a0603b80791301177664384db09a61e2c55287228ae70e941c642758dae09d228ac06d0b42106c1c686d71a4e0e9414681fd1bba0e7c1e68d7a851b1684036825504b20a3408ec9d3124204740ad450f904e1e6425f44e7855e173c6b383550e8d10762d1896d00da193c2fb8e28857b381c0ff85991b6234742fb806d07860a341dc841d057912fe1578c468643218419084bb82b6088449044af9242056a245c06d0b360d2a225c35503d22984053441385a2198408f8f0b08262b3c678404985a200b41d2806d02c20e344ac844b084a11fc33287ff101620043d78a09130e26140248a570d9637cc3668c130c0213b427788ff06c60bfc06584b70e59112e49a8a1b07b50eae1d28949127615fc23f806d0cca0e343ff8c2d129907961688661023e3c2c2ac831f1a4203c407589cd05321ecc4908361038e056c27b82fb17660eac0f244378dae1a04347842906aa321c35f84d315490a3e36b88610a4214a426d84d312421e2c55286070d2618d4146828f05160c7432585bc88270b44330811f1e162c7c2ac8acf01e203ac1be440f834e2e921edc3a5126e0e362d08a5e82730b44430894b00da168420d816107723acc1d282590cc204e205dc2d11296164c3418811103a205c40d8a09130e1ea43658df30c0229c42658a9909c600b44a5841b123e217c34184fd054e0dac0c28ec30e261e3c3d08415071a116c24980ba871b217c4818939074a1a441d885db00f20e0438a43738baa1a42151cc1319b6208a14bc37306ee15c213ac5e5124a26f20cac559063a06544e98099053a18da121c68305a200b421e82430cc215642d0827510fa07fc17f805f01f6132c578821c84eb168414b857f04e90a5e33082d1032a0c8c4e987a704a109d620d85a10416175c2978a831022205c4d587d50aea2e4c2a342438d060b4443c8bb9084a090c43e81ff05fe032c6ef42438afe090a131c4b50d45079629186b90a51076e759889c835b200c2eb87d717a9029e0ff857280bf00d401e8d26805b00b40ed843d008a22c40d6894306aa237c347800110f6069402f80a7112e23dc4898a250ee61dd43bb89a10ed2282403d89fd0d9a0794464829712822e8433441e581b61a3c1648ce706922b54535816509e2098c13a87bd02fe13243bf41db805a029c44b843d008a22c4000887b035a250c02f81d903b61ed44a041db866a07a417d80250c9e2c9c30a893e814f00b400082a7014e25045d08ee2814f00b4000887b087a011445880a7045606b44a18355004a06e40d280db081e201446441ad805a0004236887a834706ac38640a7800200b40538cad1281029e01680a703ce24f40ed81e5087a011445881d9186623240d18abf1285068e1538001005a21ec47b885312260d9c41f87730eea17242ed89a1141226dc54c8ba9092e37142738794819f07ec3e940a7887a00b4000887b00be250c34181a5054e132c67a402d887a0114000838d014e21a40d7848b005a22dc334880b0e6e1d3413b80db0dd100b6000843d008a029c434802d000210f402280a710d2122c06d80ce814f068c00080a71da62202053c1a3014d033e0d689c5097e033a053c0a706560cd44dd80011106219c43582a306aa2fbc012877305922f6a151c001014e0cd443389bb11060cac1c682a310fe00044b242a38dea0f6a053c0010546009405381a313d2219a053c1a30546009400080a710d60b2415381a9134d029e000886f1376220c41682a3004a1a3c1c681d9087a30cc67e865f17de032c0dc87730eea079c0d484bf197e2824626807b10fa1ae40bf8bbb00e601e4053887e854726ec1c681d9000207a415143db83ce21f20f4c2d303d10e3621e805f13760004151c1a31105028e34186370c7217d42df80a30d95037e4f38a6480b3037c02c421d886e048c23b420d8bea29a2051c21d0d3d017e00080a300be0a8c1c681b9041a0cd41ed82af150e24fa1edc1a506d21dcc5048335151624fc1ed83550825109e0848afc87b706941b48775150a1dcc50483db082730e446f43db8d2e0b4c4b482fb1df207fc061893d06a2173c12d827c852f197c593893f055e30941b280250eea0d543788c3303fe37ac2e7893c841b225c0d2841311920a9c1b281a501b61ddc3928775130a1dcc50489a110a623dc48983db1926035c57e8297041a041408487bd19362992209c0db081f103c1aa88df0d1e069444b82a706ca1dd403d87731412214c47b869d013a1b2c25686b904ce06740bf89b102ca01cc03c859d179a24fa207c32b05a2197c4848c33007603ec00b80c1188a28021edc7730eee1d041ed8137042a08ca1edc9a11b890e361518941014600043da415382a613c21b1c1fd03ee0072151c0a3034706bc24580db097e32ac15180cf8ef61f2c0d7848b0346033a0d6c1af035a0ac457d42a38eee1dec39287cb16b205120d1c4eb034636ec3e38985167d033e2458515095e1dcc3ba877714122614392848b1942295c2258b3f193e0dc406742979a2a0832133c36f04ce) (ReplayFast.packedGroup 6 0x1b542d1802114f61f4e19a8868847b08f4438802d004a273c3e98e071106258458288d0939f17bc45c49a7939e2622438c23d08da21c24b0c32f173521c601680251c0e17bc43486d91b4a1eb22f7c335173510fe3ad82ee84e71a0c2e58a8310222824292881d105a21bc21f423d84e608f44a688b5004a189474788cc847b09cc2f7823d12911e8634187a083472c1449d41a18342068a3d6c62510d517be093853711710a96073843f0f5a20ac609863f0c7a1a2c34682e912f61ddc1b38369056a0a940cf8a3f07061324224443f930e1d6c21f413182622a0a139c2730bde25344a28025066a200c40889a10f5e282434180251b223a3c49b88cd090204241878b7d0ade1b2a2f7c2730bde00923f6cc85105517be2f78949055e27c46fc45ef866a168c6c88c3f024e24ec4688427855e12040d280db084d09ce1398024883b17ec2be84be84e70cd421e841d110621fc43e8127855e183a012c02d024e09cc01280ad037716442f286d51b86106c4fd4025837600b40938273004a22142f786d510e2197c58845ef804a221444d86d510ce26d42f7888687c339d44aa402591361b541f088670fda00944728d03112a221c61c82c919f11fb634b835515fe1afc72884d30bc6191a1f0c337089618540124273837600b4139812d07c222142da80ad113516d65c382af1ca50f86139812d005a02b401681270daa06ec1f08025113609cc61e8a2484e706ec0168867087a269c0dd802d024e219c44c889b0b6a00943f6827311091fb60dd802d024e1b544da888705921a3c19b8a43112a10947728c388b6b226c36a89b5110e16d444285ef8582039c4b082e88b6b1b541f0c69706aa1b0435f8e5109a616d20ddc02d024e1b540dd812d015a0f8458888e51626341432f833b0daa17bc1aa80251b2e06941538b43186a23322f7c6c10d7e394426985e317ce15dc62543e187c231c40dd43e1824e00b40dd812d015a17bc01287ed07c1281632f832b1aa91fb601686d5186a06944028a51119906ee093802d0daa06ec58885971a0a17dc3f6841b015a17944fdc3b90c5e18e4034829105751fb632f825f066e2744384c8a10aee22d20ddc02d087a06ec4d380ac8377049c0168709004a06ec208470993a217ba208c6d510fa25144da857711950f8661a88b483770a9c36a84fd03ce0aa443f89b5119a0b240dd42a983ce0a9c2c585cf17de1dd43bb8779150a1d043cc82a904fe08ec311807707c2017438484108bdf1b5434b89fb0d821afc72884d30fd916d62f785b500191fb62df82a70bde16d400688b3116a079c2c587ec801b0b4c1a88191001a005c0618e1e93f70d5445988b51cc20c8a4f4c2a703ce344c0dd85bf05921afc1aa802493cb1a5c1aa86bf0d8239442f084d31d3d2746073800684bf1db443f4127805a049c12f80ac8fa7100c49d425f84be227c01681270fa62e6c19889cd97f623424d3c403074a27423e9c7d31171097e236825e90e304b4171888706762c1452188948e6f0f346be425f84be21c40938737005a219c3dac6d91369097e4388683005a049c36c843d0b3a106c4d3825f13ca27343da88fa93cb149448b8cbb10552736016841b0b3a1b644e687b583d636f4572425f805a2e6c34189e90f6a210443789e50662204445e82c104bd27a643983310459269e20d859d17361b6458880ad1b86192c1dc8b7702a2341c294849f09c11ed60168b9b05c610f44d3833b13a201444f289cd103a1d6c3da49e58836167436c8a83175216fc25686390c5e341c148892093a3106c2ce8b9b07620ee40a88d711716341a4d3c59d0db2269c416843a9327243c2128992939f39b43a8422d87f608b24e6c8570875269e198867e93270fe41fe83fb184d22465fd88c690e3049c0168ad3110a1f4c0564575890210943418de8815b370c056422f8b0214bc3b9877513561bc42ba822f0a99206e3b38dc68fa70cdc5cd47c7834233323dac1eb0f4b039c177422d845a2302120c37111f6162c5244127824e090444f894d0aee234419583311172220c2fd82b306ce285454f42418d06090444d87a198261e7e448882a8e8f00cc45347378c4a221a396c68319a60d9c6ff83690d46170c15a81a118ed090609382ab10b6246c47f8241066e1c8e236887e824f049c2548721913e1a064a685b78aee2342254c68315a636d444d4405904626dc6fc4075830601d21dac7730eee26844d586dd0e82371460884690951031672b80c48647161460d42cf8af61012139c2c304e5049e093865f186d049e09382a3913e04f644d868310e236ca093c13d024e22e44a685371291049e72b813d024e216c48d88ff048310ec45a413d9a0604f444f889b047b1a0c151413d9cae04f20cac2b3184504f609e894d183a252209ec683024e03165978944816f1b5c2ee80db083622742d086e9086e0b44096843d016e0bfc0ed81fd018a2da40ca83230c9224e41d2872d09020ed402982490c6e18e42db85f50d76024c14e8d3f036e03fc659813d09c61c8450486d0818b088411e85b6816f1ba44a3852f0dae177406d8355085210f420d85a1086e0b4448f885f1206218409682f90e2a024c39180fb016e030406286490cc224e41d284250b6e1cb41da8241063606640c68cb3095a136c26986bb172a006431787a50f5a169c2fa8a09139e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9430589568bff15dc467444392aa1ddc4fe8a7d0885043e087860b0e45110e4aa877512e2043c01288cf13f21a6a108ca09134217fc10884428d37182c012810f119e0a9445b83550aee1a6a40fc3830e551a6e44e88810d3622da087c60b021e25543b98777141227f453e8c3908511f4e15783670eee27f453e44bd854212f2111c1f904450d2e036834a8a6b1a2c29a471993aa1c623d6c9d5153519e62428dbe86e30dc433c422385b6088a1a5c45f06951e6e16d8e328a631b5c4f244138652104a1bbc3770a611e3e0058e928f0f19845e245dd8dae177234dc333173d1556198855480d701ac34d4161865205823a3c3331c4d1cfe2cb8a78843b198410e473389fa1cfa191c4d9160d043e39982a5004a043c19185830f0d0c8e01285831101043e01287470b06227415983670eea25c408788b706aa0c8a3a3c8810b1e219a399c2a50e661d1c0128c170f0f0cb43c78b9f0f0d1e3e1aa8787916e039c1bac9550ee61dd4504897106ea0ba23a3c2a50f0e0094157874706ce1ddc4fe866706470ca453081e9113a2e8c19189468f0f0d543a3c025055e0d9c3bb89fd0cce22744e888b68e67009460b888081ab0354396c2c705d11c8e4af86668dcf013409280988cf321243a382e889271e3c24941a18c7a19e2097c3691bfe06840978d15061519e625b8d7e8aeb123428f413f834a036c09f456d8ffe202c4d089870eb620541b4898900ea2cf2152c2a5129a00944a7892310c615b423f83a38b06199c3ff880b0816261c1d183691bfe1e1c761456d804a253c28fcb890cd10a961528d82896b0a7c0ec832d04b10a963d082a5116a23fc48d885b0d06204440e8a09130e1d6c365836706d20a1c05281850dde2dd471e8848854b1e84152872289531a0c3ff8a090d9620044db880b130e00b427e84a906ce0a1c48242a58d060a944eb44a9975212d4263868308fe19a43ff880b1412261c54c86cb06ce13bc14384bc854b0a9419980250f42252c40e8817130e27f433386690af611fc49b861100da0d8c21dcec504b110163418d9487db066c2038528835706ac6c243e183561d321efc9dd0ccd0cbe481885f123e10ea152c0250db600b4254889f10c6241c491894f129a161415981bd0bf61ffc40588071412261c3cc86210c3a101c1ef8d79033e069c0cd8cdf1afe31ec2718528852f395c518423d912a15dc46342398cc22bda0d1ccdd037903f61238638813f12542784025847a009401680fd099e0e9411c802d047a03f426780250db23694703809f054a0a5c0d1809f005a03f40128e070db2369423682a4852f009404f802d01fa381c36c8da5054a2344012802d01fa1b6411e8da5099e15d446340fd813e009411e8599005a03f436a8d5b0cf2050414b80e1065e2624582897b12b624da197c02d004a08f42cc80fd0daa027c33c8141052e03846ad88cd118e0abc588864b034a394c1b781d90eea379c2b14297887a21fc4358ceb07c1050619c8a7a81fb027c012823d0b3203f407081410cba009c14b894d119a1a0c4d38989084615b43a84297847a00942cc8027013e10140708c051311050607e809f004a050449b8e8f160a23320a0c3ed1d1e2c1420240fd813e0094197809f004a08f407e894d0c4a050207ec02d004a08f404f82e30b322bcc1d2843d0dce0a5c441802100da2d1c1dc83970a3e056c0ae80c101f90a5e341829702c61dcc40883670c2e2a0a373c59915e60e94747886b11a2008403686830772304c28f882b02b605744c380c106ce1ccc37346ff8d06304c40f8988880b1e8446843ed8f4224ea197c339065e0a963d68882852f17ec3418c131056209c50489870eb61d9c3cb83ed06d2262459e881513aa0a5c4c9807482831554466409f804a08f4016809f099e0e940a0823984ea2e6c125838c828300b4012809f0bde22e4703846d10d1027e012823d0b3200b404f86d51ab619e45068871090227ec45a8a171141027e012823d0b32027c32e867d066a273c3e9409f805a009411e8e8f0b320e94202872d09020a944528835115222e445086830212396c4158829130e1bfc3b3879b15aa0c3c5e782cb043213bc04f882b0dfe04242408a4304720502152c2a5004a08f40ff83350b3228ec61b864b1c42158c06583811486304c31f8b17152d290e4118985152d28ee51d88d0880b1f4c52188b9116a1a0c2028e5a948716640ff82bd110621fc51dc683186e304c56e88230b7e36624e7c46d11711cb649d884f126e243c4798683182620ac4118987136e1cb2152c46d129908f6152802d047a1b540128a3b1166273c46585a30042356c43e8b05126928ee016823d13f6009250dc1f10a9d0a96016823d004a0a942cf8d5b087a0e943edc59f0daa1f6a287c6d500410a96016823d0a1e00942f9802d004a273c1528a1b160a28b2152c6d500420a92516c53711990a9643f882d10de21cc1524a1b926e243c42788f30549285e08482af12c3069406d8afc813f36dc0d0809f0e19143e016823d0daa009421e89610a1e167c6ad83a50fb7106c1c68d33076219243ed8d708a1f00b4012850f0be7168c6ad450f804a00b44e78a0d13f622d445085fb0afa143c31f8ad5134217ca287c8b50a1e396a506c8af13f70cd44f8c5a314f5273e747802492c300b411e887100491f4e19c87d290e3) (ReplayFast.packedGroup 6 0x3d41a68453095a366a010ce0508a601b40ae851d004108565cd80f50d06049c609889910b2208c70289b708a612b45bd86a680ab05840ed80550456085402b80f517361a04119cd550c9a28da10ac22b02c2015c5cd816103b603d402a82ab119a08541538bdf06ce238c3b9877705a626843a082ff1b8a076407f8b9904650af62bb82b30c1e232a0edc2e30176058402a800103b6224c6048e07057a24b4495857d024e139c49841db918a00042bb8b9b1259058602a82e3017621dc440816110ce0bf44418a8703b621b44f8887b1b2202d217ec16110ce0bf443f859f1c3a2bcc43d89e110f10bf6433812710fa36c412fc1ff1c49076e0f4896901de1e9a0b0c161110621ac12f86d30cf619fc324859113d221f20b0c16110f621ac12f8c8b0cba21e4262878082c32e6c12f405585c602ec0b082fd00aa24bc22f889c80ab0bf40b082e30176076c02a845f113e28141d740558cbe24c46aa805483b70b4432f8e0105c602ec17e816107b60f1c22f889903b6049c44d43db912600047038555125a049c49542fd82c2220458a886682c30b4417180bb02c20bf41ed892f129e03d417f896908521a3c15380f5000213640238a6d13b22e8c4a38581149610364a586d7154a1af21edc2e30176058417e82d10cbe380400087b51aaa24c44a683c71902252217ec2e30176058443b888105fa220a1e2c0f701de1fa217ec65f05fa322c43f42fd940a21ec168865f1c0216141598c3f078a0bf42cb887c878b10bc0d48c2f10da07a44b4834b93fe1a5c0e68eae85fb17ec43c8d730fd612fa0b0c68305a20b8c05d834b00020bf43da892f01ea0bfc0ec81610c9a11542298381095a0f142c0852f0a9a1f5c351416185a203d417f8b5f128e2e8c08b8e8902c10bf61a582e301760bf4326865f129624bc2c285fb056603d46f68455078b0e4c4a342fd86961a7411582d105c602ec70083c5018a0bf417f81fb04060d646218117111a0de441087fc818b1a0c11582ab01890f1607a82ab12590d2e440865f19160d2a1d1c6d90cf50d2e155887e856b03c410182fe8487163465341a381760a9401681a3197a090c341889f08260e9434f85a100be0d2a121c2d1056a090c44f804906b22d02121c2d1005a043c671824308fe0dd478580eb014e1c1215ac2d1005a043c21e82b50746338c44f84130e8e0e9424543a385a211fc1ba811f0cc211ec2ac835d06be3a542574375912a01b41ed42b58486227c024c4130091090e4eb8ce3102e11fc4fe86670afe2264209893480bb35e411d81a700b9068e05d82a51106068c1218866851f15fc2ad41a38d06068a0edc59d187d04e633083a481cb032432689748177009444088b7021e252c01680bb119e03944a785dd06aa10a45ef8a53004a00b4087894b0bba0d542148861110210f45ef889d0dd21452072c025017622dc0128881119e04e4529891f1206217c34180bd0996275c0cf81a71022207440b89a114121b744c387a915ea37143658df302920b34300871b01ca044209cc683004a247c481886110be2204087894b005a02f426589d7033e069c4088817134228243d486cb0d9a37cc3008ec30e36039449c8139113a18440ed828c82732bd44b58dc481cb1c34212871901ca1a4205dc025116e0dd421480bb004a2204194810f005a04e4347802511020ca4168810f129600b444e8bef0ee6282436684e308360a3a05dc375085200944a7868f110222dc19482d1123e217c01684fd017624e408f847b0cc2104c6908f0b113a0a64065836109ee275c23b881d0846261c6ef8493029102ee012894f06ea10a434788b7004a2204194890310be00b408780bd13ae0ad40d38811102e227450487d50d961b346f986010d2202ec4a3852f0b020e0c2ea854686eb009445b810f129600b41ba894f06aa17721bac025116e0094440802d0d06043c4eb82b5103a314444e42b5865204e210dc93b023e220a087c10f0aea043c06d807106ea009445b4143916e03a444e4137834a2842038c2af021e110c08781a5028600941d1845b119e0f1410d810f034a17ec1d1845b02860094467802d09fa247c481885f18261b3c31f868b0d1a11a41858309020a040409b8217043213c43df87bd0f821bb43bf871100e2103415a81ab0e161dea234c9a1084f1dcc50843c5923e240c157810f01b606942fd802d09fa25841b681050ee61dd4504898518261b3c31e868b0d1a326c25b83c48747009449c8143004a233c213810e82df26845048d2315a9050e0878025074605bc44e81a5055e050c1b689390ee6282419382d10bf630e4367842909c60d5410e8ea48287043c24083a3004a05bc44e82af064e06944b0836d0ee626ac50485fb18721b3c214846903d22ccc0a1416f821e0acc0b78443891a2bb20b7c16f004a17fa0b7c10f19620acc0b78267984a10a20b7c025005a0e8c087869b04ce0d7c64183550d2e16142fd886105a2069422188d70d86138c26d84d3043a1e2c0b78ba310860f54281803d06011a6e0128939021e12042c282b3034a036c1b68afd11ae1dcc234840a84cf0e8c1aa8de302be0e8c34b810f056617ec2c281a50886036c36184ad04cd110e15985bf1ac50e8e30582a4821f110c08789550ee61ddc4d08a0913fa275452b8a810745043e2218b89021d110e2218429187a)) (q (ReplayFast.packedGroup 6 0x27c40a088d10002381c6b6894c8283000470383390cbe35540a0423b93b62552119c2a7047506ee03a802100aa028c05d80010a5e06ec11982731136227c44386d909b20a5c4f584d90db21924349869514da19ec323814f08310a5e26c8697170e25fc59e85bf0bd217843ab8647131610c4175854e84e7000414b86d90b0207ac2978d5111a209cc26c8429158a1a3c21183ac84e7234426c869704e50a5e6a888cc84e725fc56285e90bc210c46254233804201540518537017506ee00089b50daa1b640a0c537129901d60108055014602ec00086830282381c0dd885711f6245c4a2823311961bfc609882b130e1d6c3b38369167a01d440a42338002381c4a285fb059e009a0ddc02100aa028c05d81410002381c0938e8f119a06c40dd8936845b03cc00e4141804201540008141113239644da86d9052e25120a0c02100aa028c05d800102821b644da8ab70427221c0d88895037711942204151907222f4116868304650506341812716be226a05dc8b3000202ec45c850f000202ec45c80010daa26d444288a109b215dc45a8dc31736167453a841b02a20ee205dc0bb1c0e049c45a40bb956e2212051c0550146000401280bb118a084c1398931037616640a041bb912606ec17ec577125909ce012800117f6224c70387a11259084e01280bb118a000449582131262354428788928427009405d88c5004a00045fd8213112502ee01280010cbe0cc46aa8931017624ac33e8da70af628c4496422783d6089a05dc0250662197c0008d55126202ec109ce07024e24b205dc0250662197c0008d5512621a0c5af88928147008405d88ac80ab008402a88670146220c109827310f21664012887705fa21ec183887f0bca266c3258950860f1e7c55342fd8b32009443b86d509b219dc13fc64d12b909ce2cc802510ee197433b8d9d0726137426a86b515663a7a109c0210146220c02a886710d221f40128877042621ec139887909d206a40f88dce821b13a429782c10bf615f4553882b1046209c3ad87670de21e5c40a8b330bfa043423184670fe614d438b87ad0d1a35fc0fa8d3700520c1c2e6876f070e1c3a139ce8f10d610bc32e81970742168c33b86d310fe17ec59987e30fbe1d9c4128d8e842714bc01288771d1e21ac36a84d9042619dc3268649146e114435e80cb070216fc4c487571316286a109c59f04fd028e02a886710d2009443b80a310fa1664013886b036221e4107c46505821a0c3a88811167a11c454181d9169106c632e8683085e0bf473684ad1ba1028e434805510ce009443b820f04e621ac16086830a5e028c43c842f0cba06c410940a390d621a4051846507d61dcc5d4850b06d10bf6341842f16a2032c4d3427390d60b04341802510ee21ec139887f0b3e1b646dc867710f2193423282138ea22044238420f90ce009c2cf812710fd028e434887310de20b443586c71cba043441589870eb61d9c4b3405590d201544418213004a21dc10780a309ba135474f85e30a72367a051c20f0cbe266c43f80a310f6009443b82b30b0a17ec6af82fd0c39083e43e822b175e028c43d865f004a21cc437882d0a5e16044bb87d90fc6318c2a683e5041e21fc1a6c6d30ded083e0d482b317a21e2410780d101c61b8a13fc53710fd028e32f802510ee1b5426c86770af6028c154887f186a21b416c86970d7a154c2f585e313c63a7a051c02510ee1b5426c887d04562ebc2978ac50ca61af42df8c630fb2261c3ad874f05de0a9c13f817506c90156115886910e621bc41680a306760154633887a866f14e4134c5df12a1015601288770cbe0154154887f056609a42c285fb14420bf62df873e85531b6451c4055845621f45d7822700a909a6341887310de20b4119c4ad18b21a8a113c6830b161eac2e5864311a5028e43480a304272fec43540a390d2028c32f86830746065443f40a390f621cc437882d18cd008617180bb0042028c497888101ea0ca41998a53000217fc4a58215129e084c4a3892f01ea233c00085ff129608544a78227095a2fbc3b98775134226dc2594227925e03d443089d908a629b422c85ab17461964218839d07320c041be85df06b209a465b85bd0536089a10ac04709b21b5c5528a6d12fd084e17180bb0042028c4408ab714a5076e2c581e70b9e1d745f740a3866e21dc051888303b6084c43f86d30b221bd42f28d4a83b70cdc0ed887b065621ac19a886710e621bc416887d195616041da4213866e0cac19a896483b70cdc0518883066a219c195886b0daa13640ed82f5146e29b4326867713d2084c43e41db8d821b143298beb07e61142051c337014626ec43d41619056208c4c389b71a8634f466f8e3481470cac19b833510ce1db402ac0ad10fd008617180bb02c20084497886101ea000427e8055129e136402389d908a629b432c8e0505fe22745d189470552103202ac16105c602ec010892f01ea218402a889d08fa000407a8861113a381422984ad0d06251c036815d0d46066c28e851b1022207450489870d960dac2fa829f1a62252c05186350af616fc2978bb680ab058417180bb004224bc07a8861156e251c5a58d49174500860b081db00aa085400080f504662194010889e842b00045cd82151136357407a85f70921085607a8683042a0d346ca82fc869b36c40ff8e2085fb) (ReplayFast.packedGroup 6 0x37e2008ad501be1702202c2d1064e101220bc27b082e14761c388ae84f72284463827b1191146e1c388c8882f042420b450f9142142e51688ca89cf24d422188ae888311044954417834a036420b44b3821223c2252c577118906ee32986930d2a06ea249c93311920a9c52c4491926e319449f4045808a22b218bc8b5127e2eb40d78316891706bc644447d98ca24da237c895110e2894084846d8ee626845e94469804a24a2233c025125909ee27480d9195622ac13d446583d6394a231c0d901d1110e15781f11ca5110629b892c88470a9c4ce44198bce159a208c5db0b921e52206c69911d5101650c8ea486e7200c0f88e77103a0a841b98987192d0fae0f8833887cb342c3e343db8a5e18621e3c46d000507764b881dc876b23240d888b0875f13143534397835e1a0c13989c5118e23cc42787730eea0b041cb8675140e28244db827b005e070436580cd0dda16a46d4432f8d062284457810909d20cbc39843ad8bce157a1d1c0f701de1fc21cfc9bb1161048e32f842f1a32289c1498c490246127c2528d810ce20de468d8e40866304244d087af066104be5b68a4481bb1a0c60986ff105603744c38767025d077668581dd019a270217ec02505fa23121cec02511590e5e4ed89c4870f069406c8be8870b284c49e437390060ab440e86ef0eb6342a1b5ca831cde38c219cc1a501b235ba198c46f15a90cbe20089e70b8108c63388dd6828305042008c0104620c3a190c89704e62252183c8af114222c402dc10900b50bae00182cf834a1baa154c8b5110a167c6dc429781ee03bc00e428983ce2c9213fcc6f19be0dcc54c427389d238da134ca830fae318a11dc92b1126028c49441ed8d06028a0a0c1090cf1028e2eb8aea80ab14e471c402189a23a6a001c0a303b2000c4408021116e015443081ed113a050411bc3930b3608ce56883851a2107b60f188b6829f22dc0a0c1f1128d028e00188810002015443080a309b227640a0814900da1f940f6894b0dae085453a81b3029e084a0f6c021000622dc0f6823b119d07b6001888100aa000405184d913b221840a0832d029201b43f2820f0426252c0f689470b36007a109c5a113a601f2107c1b319b107b600180210a6e22da0a0c0031102015401088b70002028c26c889d02820e4c22c80cb000d05060108003116e01544408001014613640a0894b08361b5c53a85210336138c6e74141800622741598c57130e05020a4c0f31c2905063fa87e30fb222744a3858b0c1617ec2d2852f166618843b1854c82730e7409c40a38042000c45b891f10be240c4a786830146052446740a38006253c02a88810002028c03681410726166c69387a1129505060018881065a01b44a7800100aa21844a38141083616841c68097077600fc0f68237074907b62d0800311020004430815103d905060018141129d07b60018881000201d4093894a81470084001889d129e22dc48f885f1206028a0a4c2c1167a1d543a8897b097213344d08a090eee205c407881515321b2c1b48a830512061c2d4814883a3204440e8a09130e1d6c6f9836910923b0a0a8c32d06be0d744e989210132019c5b3815a8293069c51f4141929639942028a82827303cc22c40a38d0625dc40e882b15061a8c41e86cb07ce16a43c88bff03a1017601f837880ab008400188b711020004497810f1296017402a894f0146076413a81e31139028e0018055129e0174497810f1296008445b888100021b5c2f2892510c21e943a8875914121bf42c9841b0abe18e43178381052217d44908a750a5212b427180e719ca112204bc06d071a0cb414683a480ab000c4408021116e0004497810f1296017403185930c4a233c02a889d065a01b41c6801f0fca045c09c832080eb01b4585857280c7164c03183971a4d017e0cd8d7880bb000c4a3892f021e252c01088b711020004430852f00ba025c4a786d700ea233c03685a10836349c1c081f1167a1d443ab89a1131620542a780ff0b7e18bc6bd83cd0c0e0e7c490805f02a9025e001892f004222dc03a8625119d01d6001894700ba24bc087894b11020004196806d071a0e94330811f064101760018021116e24bc44e81eb0b0214bc02a894f0f4a1d5c37d898b03da318c2a685bf070201d422d8021000622dc4408001125e043c4a5841b0f4a25ec3bb87570df61b5c48f885f1206039c0a4870718c217d431a829f00b901d60018881000224bc087894b08360e941d98053046501560108003116e0cbc497400380aa028c03a8097067216640018264812f015405180750002025c05dc4d90daa09fc58840978042015405180750176050444f8097139905060108055014601d405d81510426000432f8331055219f40a0889a82a3008402a80a300ea02ec00080970556398c2c884cf112209a4107815084d300041558e6304fe0aa20ddc39908a105062bd8a308177000444280bb11721b5426c89b50e120aa43248cb88177000444282ab116a1b642c882a90c96193439b895d09a209a4603407580aa000403a8141129202ec28788988177008402a80a301760504000807512921b544da88cb058215dc5ce84110ebe25c43b581bb08521a3c1a48b9d0ebe25c416081e3135205c417741bb8d2e25fc2f081e318160bbc0658046828301d40108055014602ec00081bb0672))) (q (q (ReplayFast.packedGroup 6 0x231a248c933119224f408483dd11da2052213c5a303a6109a1eec1f1167902d606b80bb06aa10a41ee8a8b01690f76001806b017606941aa84290476035c49988c916862a2c157849084773a3c06b4133891610a206bc0bb000604b409980d70b2e074c33b867f0cbe35a471241d38d6e1ae439f40d780d6000c06b823b060e0f740e9846f912a016c44343dd80d6225c49e8d51119108ee05d806b00060d54214823b091611bc5ef88c68477124c44b40d78176000c32f823b059e035c1ee86770da6074c1ffc8990886226a1eec0d70cbe08ec167859d03a60d6e44c85371135074e1ee800281af04cc32f823b059e000c0d7843d0176221445788b31152229424284e903ce0a9c1b787730eea1ddc3bc877b14121bc439287990f96035c27281d306b619dc36988b50b16173c3588ba70aa10d6e2ce8aa711690b3e05d806b0006225c49e88b103d60d6c33b86d3059d0d6e035889703d6000c2ce82cf9cbe394a11dc0bb00d60d5461f84290b3a185424841ed855e226a099c06b021a01ac234800301760d54214848b004a249a063c025112502ee03580030176168c0f6894301fa06bc01388d100b6271449d87730eea1dec32e842f134225c43e5896d1172205407f898908ee031c09984e31d4d07b605d8b970176168c0f68027000601ac11d825f060e16a4695828992662e44464423b800608ec17582728477000c03582cf127907b605d806b03da08be32e896d021b009402240bb817601ac086822f1286253407e839306b6165c001812d1276016c468865f05122c42117c10d045e0e4c11d835b99fe10bc22a82f506b508ee555822f021a165c05d806b000604b411d83ff060e107c25f8289874a0a2225fc5970dee19fc1798e24883f233402d893687ff165c61f835a85130e4c48083b7083e189c0378d651a1d08ee2cb806b0006225c49988b1187e164446484ad054e0d9c3b98775134226dc4f78ad4845f043403581ed11ca1b7c0128893008a01ac49481ed19fe19742cb800306560bcc4628055138a1dcc5b68655086a2ddc40641ed80d6000c0968dc9004a249c5908928821b02ec0358003021a08ec0f689431292227c4a681af0b3a12fc21785810a5e03a46bc83ff0512032c1d08455070208ba25fc003035e25241d2852f0b020ffe0f58d7905121dd402986f118520eda0f6c06b000608ec1ff81ed0aa510fe562881d14c50ffe341889716be24f20f6ca1303da000a11dc00300d602ec21f823b1172250c1ff8a51094b24ec02d88d0847710fc001806b0d0612940358a51047510fe001806b021a1b7c2ce843f1172250c44f8c3f11a227143b9805b12761974259c42f16d910fe03580030d0610fc252c8b3110a028c458443f80d61b7c2ce8c3f047708ec001806b021a197438f842f05ea114c256843f035e12943758898894b07b44658dcb138910fe341889711922db46e8423b80060c8411d81ed04e709cc49a423b956e24f2086c00300d603f43418025047503f60128930817701ac305810f0dbe02ec2cb88e501fa04340228427872619fc33b83a5076e092c712410d80d6182c36f80bb149a03f605d859700d6182c36f8003025a03f4171867f0cee197c19d40fd80d6182c36f80bb11ca165c00180fd0cfe19dc32f8e2505e60c1a07ec10f115a224c4d884a4817701ac30586df0176168c07e8d09004e1e84491890710c6250c4a4893b021a234207ec0030176168c035860b0dbe342433f8027066a0c1a05dc0bb0aea252460c889e817701ac001860b0dbe06942cc8a5106d21dcc5048a410b6e227a035c003025a00942d586d5084e01ac2cb80bb1a0a24b420d80ad0bca03f413a406b884e16ac36a84bf004a10fc2d18e8f1ab619dc1d2864d09ce136451b80cb000604b403588cd096624da035c41b00d5139e2d18d5b074a1f6c496443f884e16ac36a84bf004a000c171812d015a395c5d6889b125a251426c852f158a194c4bf85bf18c61f6406c843e884f16ac36a80250006139c05d8b1111ca100449385fb02de069421344e78b561b5400184bf0bbe16d42d185f31d1e19dc3268a370196182c171850f0966139a2dac0030b6a12fa2efc4bf004a14dc49545c3919606c45c889348b831a0c2928917104626dc39445ab955612fa2d4ca83175216fc256873e8b4b2eb419c457580060aac2a9c3eb113107762e18c5d107a1dd40ee8790897f000c09685530aea1b5426c85a5097e22d420d80ad1b8601ae035896e897f154c2ba85a5017622cc2fd857d000612fc69c81368b4b15d4001812d13f628141aa85550852185444d8bd9119915d62a9857506b5167e45c8003025a166445a841b0b3a1b645cd80ad1b8636e41dc8e8f115e093445086390c6e16fc2fa8a8302de20422ccc8b9024e22ca2bac5750726166417982f91b5a30da2ccc5971c4a344417a8c3684bf097c4b645918726165c4ae84590caa0be45684575800615ce0d28003025a15542b9894d0dd625122b9c003055e0dbc3b98a090ae60cd47478d911482234449d85fb02dd15ce157836f0ef21e643ba89b71bf2252444f858b0ab717ec25f4553800604b42a98429073a155401286151259154e2a983550739154e001812d034a0d6c012893106d21dcc50485530aab17bc05645538d06304c49645358006009449882cf1255100632f80251189) (ReplayFast.packedGroup 6 0xb641eb85bb03220d440618192818f009c014809d00d619742178d1900de02d40018a51065630cc1688909143203dc063834b08521a3c06b80d3052d035e21781cd0cb61a4c34a86ab1606006a069c2b318421d0a063c003034a24fc72f87f1039a0b7c062cc2f085101ae014809d000604b403580d70676266403780c5074a031c06940d780de00a404e865f069a000c035812d074a031c069835b1109034e72b843d0176034c49b89cb1169034e00182b30e861dcc3ba87770ef2282437887410f322a9c52b88f3115e24d460981eb19921ac42a440bb927e22c429b893c80d701bc0138003025a01ac05d80c588de225a05dc003025a02741d280c7004e01ac03780c50175031e2cb8036818b000c04e8029004e1b4c1a686490d7e1b0472885e109aa0c8c726805b1cf902ee0d283690ee6282452b80bb1266214c47b893f1cbe24f40a088c88177107c553823c815f15dc464409d80de0274057810c813b00a404e80b505fa031a05ac6d31aed02be04e8027000604b46198909007603ec195801701a5027600180c700de009c234810d013a009449388c509d20a9c60040ad838e0892037c029004e000c09680ad0daa02a4063806f11ca0bf4528802508820e72054c4d91a9e194c3498695011b19c4228838f1ccd01be01486d5004a000c09680ad004e031c23382b30bf615dc462840100d62c441ce874b125500a6014806f011a22e40018943035e118c44f406f8052023445c80251262000c44f806f025a100c062894d18322522046c0030052227c037865d011a250c0cc88d1004a271449884b30ee50236014806f004e000c0128931011a15ca014c003005202bc0548553110902be00180af034a00a4037810d1b3a12b44df40a9815e00a403780b5021a10bc4dd80a8816b24f450988b28153214c47b8913116225dc0f585810a5e10fa021ce2f181e138c3f1881b08ed00a603780af033200a4217865d008626ec44b4043800606941b489bb0ee62db44644029800602bc0cc8683004a224c485884b11de24a446281af06d238dc3b987750eee1de427589a1141226dc39286cb0c0a18046e28af502020b2c4f780431b52130427f8501028a1bb46068029056202a2057c06f000604b405780b501760316217859719fe23941c98d9d0676115428b8519043a0eec01a80f88177000c09680ad015e058205ac0af00de0e740128893004a23bc425890b000602d449584cf125a15e41598585026902d6012822704d224b42df841b0b3a1b6458e86390ef23b12057c003025a1554013806f0176023432e80af0169023632e842f1a32165c67f88e51b3a073c28b808d05ee38ea05ac13d085e0af409788cc815f000c09685551a06031409e40a3832a2512037c0d70146250c05a88b9000604b4086806f1292227c0f5893b000613a40d78dce8147000c09680b501ae0434051806f8b2e0e9401bc393076e0ec4057806f006e00d468840a381ae000c19080b501ae028c55b838481471a0c00188b1014622ca06bc003016a04b406b80ad03ba0cec1d287210372165c1c981d31a0907760ee889f000604b406b80ad129a02d445c865f042225242cb839316220e940e942118566119400141dd8cbe035c001812d074a06e42cb83931622074e1db83b1015e01bc28c88d88373000c09680ad016a05862cf8e570546169412082270b820acc42b8579026b17ec40e8a210ba2077206bc0fd004a000c449812d015a0aac23340b5816a035c0cc8003004e04b41d2813500060584252894282c3000c190816104e624f20b0c00303720584084805b10a623dc6e2875f13421d844db8773104a361c13f8a8282c3000c48788f3109e24cc0b081af1c6e271476386750ee618042ea89ab1a5a303a0dcc6830006028c46441998cbe0cac5ad41418b161dcc3bb8779134228240b782110e821e6456a85f919920b2c53282cd0dda13b427786ef0f22173451740d7800604b4013806b0aaa02d41d280d7026b165c1c983b70762012c05781cf01ee01ba06bc721027a1a0c15e8b5f128902d6001812d01fa1a0c05a8025124e224c46281090176372423484e9028102ee001812d0aaa1e8423340b5804e000c04ec12d00d7197c619832b05a2242462981c7044a0cac32f82d118a6024c14c81291401009e001812d00d602ec05a865d013a168c013896d1a12009436986ad0d6e1ae4022873f16a23604217819701960e541d080d7035e04d40cc8c750851066607c801705c2030c060865b08ee14fc1eb85bb09f206641a94135916622d42be840b0269035e34e88b11192378449e83dd0afa102c3a8409d816a02ec035809d004a011406b80bb016a197404e834d0372000c0d78e5703a6118c1ff41d3916622d45b28d390ab506e605a80bb013a009432e806b059e24a406bc1d311c9027605a865d0176000c1aa84290d1e035c11d89c50ee62684504809d085e1b3436584e308ee03fc5e985fb069a233204ec23b00d6000c09680bb03720d5405a869d018e027435c8d7705f908ee06b80bb06aa10a4347806b000604b40dc80b50d3a30fc52886b9013a36041d3829309c627b44e240d780d6000c09680bb03720d5421480b50cba1a7444b80d71a1219f435c82f516a232fa06bc59d1dbd02d605d806b0006035c11d80b5021a0c1c21384910926121420b44938a3a)) (q (ReplayFast.packedGroup 6 0x24e405484ad09b6134c35d878b0142169c1b287730eea282403d86d102f605fc0ce860502ca01cc67940598006005c012892f021e252c2ee83550852027420d84370dae036c0d28947123e04b402c8939015212b426d84d30d761e2c2d380a106ca1dcc3ba8777141201ec4c287250da205fc0ce849d0c0a01cc03c8c7281531b5c290852b12de13cc04580b1154a18d435e86930c11027620d86d7034a138c04e85210eea1aec1b280a1853e0a9c31c85a1113902764c2807b09fa036c48f890309c6148425684db09a62e540ce817b02fe1e2c0b280790b4e28f2037c42500062b943ac86fd16120e24070897b0eee1c9c00b891f034a2cd409f8365020e028407482a10e05016600b810f1296009400184370bba0d5421481a500b2227419380b680b3000c06d81a5084a005c48f885f12060a9c1b287730eea1ddc4c285330e4a111c25b849d027e324c02c810317561b941bb825d0b8e180c2d7406b9c262272012c017129e00944dd8940804f07645a24025802e01ac45b8025004e02744a5894f055e0d9c3ba8779136e1e64037406b802e000c012802700420e4c4a78683123e217c48187a100d6252c408881d0b2628244c3875b0ac61b2c1b4836703b20a1c1f240218caa14e4010895c813b106c2c98901013a0cdc010409d9b3a0e92037c5d30d4e12b44ae865508662e8c5118ad080d700940138393002e253c5d48df9150612b44a585bf008b390c4ae40438726166c0ff85631a22192c32880ba804f005c4a3801705d6253a012c017125e0f1c4a74017800604b400b85a3004e19744b68025085e342402180451b3a351c26e84d50d6a38445614045804e000c0968017004a3a3c02185f3032e0e8432e834d12da0114035806f01b238aa037c003025a005c013865d12da009474780430be60d340cb83a1016a0112035c003025a005c013865d12da009474780430be60d340cb83a10a1601164548835114a22cc45888b5035e17ec2be8b3308161f7c3b987eb104a06ac5fa8d590812173430d4043802e168c01380251a1210bc32e8d5d0006010c1c98d9d08aa032c022806b036201bc715894280df0e4c26884d70a3233141dd8e110b66092c568406b808a005c01380251d1e10bc32e800300863674256896d117201ac1da8e37138a138c3b9877508ee26844db80ff13de0c2a035c017004e19744b688b90d06000c2d18db90fda396a022c027004a10bc021839308aa032c6ce84ad002e3a3c32e896d000623444508e4f1805010e0018045070e005c01380430cba25b41cf88b8808b005c0138e8f000619744b688d11142230441c88bd06e6232a021c0170b46009c012865d1d1e25b40018db9015e010c1c3822b1172049c154404380de2332012c017004e19744b685a3008600946ad80448087005c013865d12da000c021839d004a242c42588ef126214d42678e8f125a03744624043802e08bc013402987d6000a013c09d004e010c03580a90052000c06180c7060e035c28e40c7813a009c021806b015200a413d800281870274013804300d602a401488b1016b009c054851b00050276013804300d602a40148003013a005a035c0430052000c03580b5018e030c069893b1172035e08484850d8d034e069839707f638da069c8af090a0cba063c2891161030e46488d1114223041cb40b58052000c00b8027013b0cd450c896d0c9e0bec77c8adf00b63bc2035c043074a005c2d1806b0726070c1d8809d0c9a38944ae824b0a3219fa04ec3930b4619dc33e851904961ce44ae406b8052010c03583a5002e168c00180af013a02d4061841b0db22e6c1c683b1049a0e3c31c86370b6217c2061c937172222d205ac06b00060fac450409d8086000c014806b015e027403740af9292170c459409d80d6049c6b688b880df234409388ca80d7000c0968017004e0cd46ea85551432097c4b6864f05f607f41b187b7024e1fba021c029004a000c09688c5124e0424021806b08d2372427480de80d700a401288c50006249c084801713e20cd459b839c808700a401288c5124e000c07e804300b611a2021c029004a249c4628017004e000c0968b91073a0cd44b685550c9e119c17d812703fe24aa014ce8f002f000c096802900de0274035865d016a10bc00b81970742010c44b889b015e33fc6a3833b085e346463584290d2e0b4c3dd80bb8a763aba057c1af1136222c418888f1132395c599840b0fbe1dcc3f5882503562fd46ac84090b9a1fda021c06b000604b4037809d002e065c1d08029016a10bc32e80af01760cec67f8042817701ac04e865d085e346401480bb19fe23946ce8d4705ee1ad4077873c8177000c0378029013a01ac05a8017025a065c05783a1085e1974021c0bb128a010c46640bb9cae0acc3a1840b0ee502be057893e802f0274035842f005202d432e806f004e000c05d8897113606bc06380170b2e23946ce81231a8e137426a86b50d5635940618646802f000c0968017050210a2063c65d14a20cac61982d11212286406b80f70f6502ee04e806b085e19740378029000604b405d859711ca36740918d47187e137426a86b50d56359456180c393be23aa05dc00300de00a403580b5013a1974013812d018e02ec00b8429182a0c5a00bc42f05b227fc16c8697018614fc00b800f03aa03e402381908187) (q (ReplayFast.packedGroup 6 0x19143ad87a913fa0bbc22485450ccd0026168832908f5001e17180030afe068c33383291b9a2002001c053002e00244a38393001a233c0018025000e13544618b550a72140c70881a512a2076444e83690b261ddc4a587410469001e02980170012251c1c980251b3a24e402d8941004201644ae8459005210c406588b716aa001c035405b802e0034467805b0005016604e895d0d8610c45aa400980a6005c001800d119e009400484d91282016c21e8e17034a12b402c8cab0ee61dd43bb89a1141201ec378874101162274039817f02fa032c0af845507020e5403b80d9116d01de2978cfb0602076475980c901fe02842a64073802e014c00688cf0006009426c894119561dcc4d08a09123e217c481807300ee01e461883090616086410b8b3a8117079c1e74009802e0034467800300a610f4045894100b6385c22980cb001238ac45b4009804a014c02c801700060034467808b1282016c49c8d81071e21d436185bf070232ac3b9877513422824378852f0a8e00243478abb1551002600b8053087a003446780030116250402d8939004a016465587731342282429787750de201ec4308e17046206fc6c0838f10ea1b0c36086e1154a12542df845301960e040d7891f10be240c2a7854703e6028408081050de60024376872f02ce05ec0bc84c304ee1e54216860114290286185830f0c7e2aea045c02500b2005c2ee894b00df0abc1b387790f32107202cc017005222dc00688cf070e000a014c017001a233c0018053087a00941aa84290d1e0b2401488c309b21acc35d894100b6271449c8e170ee626843b48a0917a629ac36586cd01fe096c2fa84e300b216f2014c017001a233c012835508520b24347800300a610f443080291282016c4e289391c2e1dcc229823113421da450482f905e22f4c5548a6b0d9a03fc105825b09c6075c02cc64b08ed00a60298017001a233c012835508520b243478003087a2184512877313421da45048bd315522b5453586cd01fe082c49c8e1704b6138c6b5823116e211dc17c8844801b005c001812d004a014c0068029128206bc02c88b7011601bc26a88c316aa0364050408b80b2005c001812d004a014c0068029128206bc1c9808b085e367422a88c30d76032c050ce110285022e00b8059116e000c096802500a600340148941035e0e4c49c848509d203640a1859b0116252c2f2856703b20ce2045c0d9035e0e4c5b287770ef61c943e581450a260e946fb4059802e000c096802500a600340148941035e10f41688059080a2274153836f0ef61f2c03784ad09ba230c05488751272385c33088ea80df005c001812d004a014c00680291282367476b89390d2e04ca02cc017004a014c006839300b217942c9856712a20be429c88c31c8900a61c984d91c4600844ae84590cb21934219843116aa15947098ba300760d043f281c718a5003600b8947001a01bc01488b680df022c16880171282000c0d2802500a610f443080a1080a227415381e706de1dd43bd86f10f9601bc25684dd118621d405489391c2e198432d853d1d5e064c22a83950fc902a624289f480df101444e80a900de1b0a054c5bf154a10c422883810b021542050c2d1002e25040128053087a2184001835506d210a43b9868f0916282449c8e170cc21b34271821d08ee04940b687fb0142230c359865b0a7a1f947578e9c814321846c08231071e21d4523408b802e25044a58053000601642028b65113a1de42c587990ab5016600b894b004a0abc00181a506aa0312006c003034a005c4a3802500a604b426c809d001a252c10a86d708361774065897f14ea25bc29080590b7e2a940c7808b086211441c080a1116e053c1778757131614bc2a740a1800604b40948025002e218417a82f906aa1c541b0889d06360a9c0f3820b0b0226541b2400d802e000c4a3800d088622da006c2af0006069400b836d0eea2a140128053013a136413389470b9e0d54202889d03ce076c13e838104b61144218800c813b1364037c6530f1a21d2032c69706aa1b0a029c025002e000c497810f1296014c2f2859300de233c01686d70836249431c8ecf053e07640d283650eea25c45728065116d01be00b892f005a005c4978003034a043c4a580530b2600942f286d70836249431c8ecf053e076403788b70df22b92037c02500a6005c497810f1296164c2f286d7124a157c1c08ecf007e177420d86390c5e0a4414f800301b6069406786e906aa0bcc1b282bb0eea0224058898506c21e1c49c852709022c8a029c017125e014c00b810f1296233c0168025000604b40d280db00ca22dc19f814f05822cf4172875113420c24105841b0dae04b407480a1113a2a945b484d312dd019600181a5002e043c4a5802d0836009436b84370bba0d5421482c9013a340449c805901420d943b98a090da217d431785a1100a227202cc6d7154a1aec56c40538006005c4978059116e00943ee810f12961b5c20d814f15ca25ec3bb875713161d6439380e1128e06941b2806f127219842978053027603fc20d86d701d20284054889d154a17a42f0806509e6263a029c52f00a602a607480a1113a16fc2d08b6e80df000c240806e80b3005c497802d002e24bc00180db034a0094087894b123e217c481812d0dae106c21b85dd06aa10a404e80590902) (ReplayFast.packedGroup 6 0x2824292406380061f8433381630ea227e200fc063003e23444328003054a00a4003805900ea11fc49d8085012e22e2042c06300060a9402c802900da007c46880070b2a349c1c08863120e248c3f0866701ce27e464e87510eb2069c0cf81630dfa18ec31e84490992268a03ac02900060a94003859500da018c4318907124619a42b68ccf11720a7c19981ff04b1007e00f82a480e7039c1b8807280c701640018029054a01ac23f8075000e01b41c6805100c61894042884f012e20d2042c05909fa000c152806b00520214003859500da349c1c8847f1b0602f40cf8811103a066c0d38a09130e022a031c059003e01ac014806d071a0144001847f000e22ec46380631142025e19981ff0519018e3418cec803f00a40038059065a1654031806d071a083c00f805113a62b2412b8117097501d603a80858d061494745882280eb000c02c84fd00520a94003859500ea01ac23f806d1a4e0e440428d83017a067c408881d0336069c4d08a09130e2754045ca9906ce138c1508bbf0e2613843e1809e810b01b41c680510b2a349c1c0800308fe1a0c4638085051a0ccc45084cb1b06039c5ba88170c8a1ea42244085917a20e434181d903fe22840e88d8280eb01d4036815100a20e32014c003005232f443340298052001c087887f00b21b5c2f286e90b2a09d443481d90f4a25ec3bb8367053e2a5203ec683103a20ac541820d0d9501e650786ec80ef0e4420c4029821e21fc00380031106338c2c980590836360c40e89871022282423f868310e620b427e80bd15321b2c1b3840f0336067c27185f5053e0a84006c7130a4618cc3e183f5013e1382003c00710ee0164006892b000623bc425890b005222b40f8808b00a7261c3ad836706d221241508ec2805324ac014806f125a224c199806d071a014428a40398b12305a014c89312621a0c495880310222074504898715321b2c27185f5005239dc1b4841b0b4201b414f819b1a4e18cc5df83f312f900a64988003100620445048a9909c620643cc85d70d06198c36d892d0b122ba415783ed0c4500360018007048624aa003c10f001a251400388cb122e23ec42b887d0006016401488990072252402988b30ada27e4333897b0af61ddc03e4053801a016443e8007119600a444c80391292043c4a288590666145201cc10f128a21640018683017a338c01c819b08fe22cc49a833300da0a340ad81fd03ee04643db4029801a001c465891711f6215c3a28002801b00a403b800d00b201e4029407d88361b5c03e40798dae000c2bf86671016261c1b38369053e066c20d85a100f1014e36b8003111e20c4445841b0afe014a03ec36706d20a7c0cd807994ea134c5c140538006199c3ff880b100228244c386f106ce0da420782a10336067c2948079198500a6003800d021e226c03b80530052043c48d885b11fe000c2bf86670ffe202c2b689a1130e22d41b48333033601b40ad815d01fe03ac5e9836303d2238a03bc053000e00340148059054a000c2bf80030cce20044db8d83113e000c3338801136e360c48387ff1412295c4d089d50de2202c4c3840f0ada0d9c1b488b90542067c03b80798c7635fc1c185d90a8d01de199829f10ca0eac2d0806d051a184403e83d080a7001c006802900b2221c01f88d10142228408788cd066620ec28a403f8042000a014c86b00b2000c544880b007e00a4434403f8006043c43f803f15122004378880b130e1ffc3b4853110da0b24535852f0afe0d9c1388e70807f21cc437882d1106000c2548a88801b090c001400780060164006803f021e2514024889900a6202c3ad89870ffe282448b88fb10ae001c45980e70f4a0ba41b383690c7e1b2c1438e3d1d85001e02c8007001a00fc08789450092226419688590a29014e19688590cd211fc49a8661023e104c1468acf18d21a7a024ccbd000500fe006800700060164544880b0eb6012403c8ca51016261c3ff8a0900a6221441b832d0b4201b404b820f1a4e084c01f820880a71b5c0018a57021e0ca41b38369053e066c0d3819f14ea106c15084ad09a614a45c184e30b421b34418888b03ca0dd440f8d7e8093000c02c800d15121ffc5048a5710022614405875b130e201c024810f00f222d2024c10f09fa2fbc207889b06ce0da420982a1033e043c42d80850f3a000c49b847f065223fc0248415034235fc0ba817703890036003800300b221f400688691512202c014cceb00ed0036087887f0dae000c298886d0d1e15fc33387ff101628244c386cb06ce2fbc2fa829f089e219a003c00700060a9402c800d12921a0c05e8ce313ae066c23f8811103a205c49a8a09130e27f4330811f08361b2c36683670cce17d4271829f0af62efc23b8633086a0fd4270400d800602d402981e101ce0b0c0068c7512e6248c4838863033611fc014821b113e02be1968b8c80a7000c02988b9114602bc67440b5854a02d400688651246241c4318029113e01d42d08150805300a400140b58006014c45c868313ae02be2838816800f001c43e40a98026002c3f440079106001c00688688143000c073809d80ee022e4058a8880f3039c05940778eb602ca039c4470c8a25ca035cce300050166000802d10ed014e19481a2801b1a0c00189d70996039c00640298b1a0f7a010c683051d00365ba881d102e))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc1608d24813702a4094886500a20054005804d0026026c47e847509c6064c3338ce10ffd064e02880150016004c2bd8193006e037204dc0a900a2026c04a88330346199c5bc858d10ba059c42c41a380960134054809b01ea05540cd8095165a20ca04dc0a9009e21044238041106e026c0c981a18ada199a04dc837009e0b04331830500a2012c419833d0136032c692857b0b1e0682054c12910ca014400a800b009a004c3fe847f01522144333847518be1ffa094c199034606ac405875b0362216409481930b1a20ca0d8c4d9009e005400580131a82388c06581b111f904a60d18129035506c607a81b082531ffc504880b0eb6200437881b910a213644038799009e0244047808700a2012c29781c514e6070c2df8547070211441d98129080e1fdc42e41c58ffe282440082c90d1e2f8422e87168387013c4208847008201942b68836837313640278091011e021c028804d08ea35ac6c084e301960e045f0852f14e6151c2df80650363262441b41ab802a002c009800111f1068e048808f010e014402580150016004c333857b015229dc1db839301b9064e2bd805100960edc1c9838d10b2162442e40a98af60144025848910aa0ee420d858310b9025607a83330135013e41d8091012a0d0c027808f06c22fcc32f8861002a004c0058661015219a40de819311f902a641d8091012a0d0c047836117e600544058987034620dc1948a250151068e04a819d8d1e1ffc405875b130e1da41618346809f02541a1883b0122023c0278015001601340098361064a0afc1688837033a065c00a80130016000c2ac80511082211c020804d144e23f4000832d0345067600186690ffe202c3b489870eb629ac1b382711541064e1968832812b20ec048808f010e29cc0c9819d009a0054048808f010e014404a80a900c6289c53b4095809a013c00180951082211c02081aa833b01340278003012a21044238041033a06ae0008d21065a20dc0d1c83313ba20cc028804b0cce2de42bd81a194be21720cec1a10005064e41d865f0cc2064c188819c834300540058013034106763258861002a002c0098199033a068605488fd191d0676430804b002a002c026801302b6026c0cd80cb01ea20dc1b487750eee25c44fe82ef0cce076478480dc833300540058013032f00343fe419390761984428865f032621840cac487191d064e5f9865f10c221044238041105e0ca4196883715b620ca06ac58312f1021606a8084800b00144d74187853a1822066c0d90b8a175406682e905de0b140fa85431302199c25c8e4f100105fe0f18e6a810b01e4042417d80c237ba05bc21f016d05ee06580f305de29bc4bd855f102e386a0bcc3930465047640089b71016261c08e41778b2625420bacad5090e26ca0b6c2d714cd059e20d8900801b018c00641658af62a420b0c7ff0cdd054e646866682a31a0c25686a3190a20720a7c4d11cfd0336066872c828f01b41968661023e347c567855702b10216342808500d61e420a2c59b1405050e2628d9a823b287408e4141828e0304694413f872a0e3c725413b8276199a09ec39312a215942bd81d918fd04ee3c98546826b0f6400d801100320de41be8450826700bc5e3412f85de0b9c0658643122104a626c841b0dae29d4290809f831e027a014c02910ed049e26a8ea8824734bc40540178cc6005a08ec83d06ce0da40cf830c82330b441938752821b3b5400141058b960412083c6510a7209bc1358295069d04162c485ad12f1040e34b86c08203136422840fd891e2b9c33440fb891e08fa074c5d715dd026e026809a81c3080c0fd837c81bf0a9c0f640dd8afe1eda061c8f51272030c44040db838e072c18e40d7830e2052069c1b5000102d605a81ef1a15031e1508366818b123c6608668818712144a040bd96c226e465540bb87320eb205bc1f904a102d645382e9019a01e2050c4ad1b39027e25184fa812f05fc1f486a481172f9c60585e11289021626380738bb61a9a035c68704c5018e648800280a714943418922803f0c9c38a400d800632f40068029021e001c02c801f1136014c471806d0b36043c48d885b09fa000c031847f126e01ac45a81ff07860ccc209820b04b2233414f855c80d71a3c16180e7138631d43a8897b034e067c3b48a090eee0d2453586cd06ce0594141815280c7000c087866900e6202c45a898703fe0ccc21d40538052043c02c8007001a007c44d806d0b3601ac45a810f1236216c014800300b213f4039847f126e014c3338085119a27e469a8c9d0ea225ec0c181a7134228243bb880f06ce0a1438880630ad21f0434684f10d9d02161968b0b023e19842ac835d095d014e48d885b11fe202c2b6898700a6233425a836680e7043c48d885b000619a45a78ee3101620040d3819f05421d6c4c280730ddd01ae199844a803f179436b841b0b2624943178639093615842af85f505220e0400f83570dd20bcc17c883305762484751401f83b20a7c20d86d700061a5c1aa86bd095a1cac00f8885115e20dc03682470239007e07387a50f121d443ac819b14121bf4294844909c63392006c01f001a012444f400d80060a940038593003e0164035847f08361a0c27e8d83017a067c408881d0336069c504898714ae2a64365836717de138c2fa8287053e20c400640758ffe) (ReplayFast.packedGroup 6 0x1b5c00a41c787ea0fc2000c6d70001070e2f18950837312243a48eef0a1905ce00d801900221dc20b3c7ff1412295a0a7c6530d261a5404641098f5e26ac23586410211009e013800280eb06a46274027829e18ec013891b00ea29f2013c1b9004e05cc4474027829e14bc48b86430a5a059c4de8027101506e60a7852f122e014c41289fd14fa06f448d8167111d053e0a789170afe04244d587ff0ccd053e0a7891b0b0604244d587ff14f9053e0b9888f0b2a06e41718873029e00020b3c16710e606e62ca809b03570034485416782ce33bc00a4167825a1654171814f8356053c1c9816709ae36041d241ab80c6242a0a7c39302ce2ad41d2842f029e36720c9c07912a105ce2c381bd02e61ffc4d5810882e7190c0de8765101504261fc83fd0ae10166157892c8003000c00a80c5002a3b5400081091106016400a8963085e05cc1c98d9d08aa049c06585e30a7204f20b9c015024b239c43e41099376005203cc39300f104160b9834881ab0a6c11440cd8b4236aa061c0d90afe199c692880b0c7e1d6c0668978802b000443d80171282005444b802d93e606f200ac017128200b400a80211279005600a88b103fe000443d80631252071c0428657008502a6168832705fd02162c98ad080af166c58040358726367421784ad0016115200ac001010a005446480c3174223d4494842f006a225c0f180570726367422a80cb05de25ec40b80a880af00b444b81e3127a2b1c2eb836a806b23d45d08929006a25ec40b887b005a015c49e8a631b39015e016891311ee214c1b94035885e21ec02b893f006a24f40f88d74806b1684217866105c60e4c6ce845501960ba44e182ef057e237c0ec840d0ace179c739849f043a11dc07c8125006a040c0c9831304a5015e01685d300ae24f41c9845501960ba431f80d48187323c43d40a994c600b204dc39300da066413281f904020e9404d842f01da1152042c0171281015e0f88104809b14ec054401585820c1401682e3122623dc42980c3101e082c00186630212005449e805703b207bc026893f0b2a02141b3829f04a2094c036833e810b00b448988f710a61dd44b889b705d202140658d11125101362e9804d14f9015e01682c101860c2c48988f710a62cf44bd8777102e015a00ac5d7002904a60ec819882132fec44b40c393421dcc01682c10ebe25c417389b701860d9c13c86a6818712b416089c9127a0ba406582e703de00b448988f710a602146a0892880af0d9c1b480c70d0a02940c18713107a1e54208891c805b000c08488970cc6250c094893d00ae00b44948bef0eee27f40d583231b3a030c0e5866e835700b449485e30a7205dc0dc416f86520b4415a41298212225c2c680570cce27cc43d410980020424094893d0c1621ec15781a506de1ddc4fe81c2825321ec0318929128604a40b783231b3905be43d8063125206ac45881ff12860e4c2814129835622c40ff810910f6198c06181290af62ce2094c87b00c624a45688943035622c432586510caa195c29c853b02520c8c1c98456821321ec0d588b103a20c9c46481cf1266198c06181090cd21ffc4d0833102de15bc18741cf835622c449f887b1286074c32881ce83a706ac45881d1064e23244a181d306aa237c16482f310f6018c494842f127e0734512868f127a1dcc2f2859500aa1da4504856706460d245f08c7d0731074e43d81d3034a06ac45880631252075c1d1830103fe1b2449e41d3835622c449f81d31285075e4a181ab116224fc0ea893d039a21ea0e8c93f10f6250c0d588b103a2073449e81d58a761e8a0e8c93f10f6018c4948943035622c41d181d105fe074e32b81cf8f46073a0e8c1ab116221ec0ff81cf927a073651285070eed0236191808c8397161c44b41ab8356225c0f182a7000239520d5c017128206ac4a181c7000221ec06c8c8f11ea027449e85e51b3a384419141c7802e071a097c75b0de204ba0e3c941127e29f44058987055e0dbc00081a510f507160cf836883872b8c49f41b996f224fa0d8cbbd14f906ae0168928834703d45a8417b89ba135465a400b801605ea0bcc00b02f1038600580e0827f002c09f405d80160172021c00b0085007e005801e8333002c11b4197801608c20c9c00b0e2905ae00581ce8267002c702412980163aba081c00b13a5040600588be81bb002c1bc40a980160dfa04dc00b1591026600583d4812b002c1be4091801605aa047c00b0791021e005898280f3002c537405180160262026c80b10021d6c4db8b3d131221340f780d100f1012e02582ad07c1012e161866910161d6c17381df130e25cc64b80c7026500164ac80048083002c02087e907920f4c1ea8001009a065a020c00b07920f4c1ea812d00961fbc00b80410f15012e00580630ffa012c3e6837d02a2375a025c2e300c61ff4096804a809f0d54081404d89fa0c8c09a40418082323a025c00b06f20df407c84548083002c3f4837906fa123447c81010ff9002e0058002802b0b044e481f11c7d002e027800b002a20dc3348841108e01042b64015810e0244047801514ee014441780f5009601340aa80951066002c334880b130e017a028c00b191d005621e8198802710f4006400b809e023c02880150016013400980a901361fc447c848310a211d427c849f16a2367406580f501ba)) (q (ReplayFast.packedGroup 6 0x121c49b808d072610bc6ce8455095a074c3538ac30b7e2aca118c85b11fe028443f80c3128a08fc44d80d9002624b417182ef03b202340e882310caa14e4561824183a6257211fc0a1084621fa11dc1b503660142050c0a1119a08ec11f889b046e28a211fc013125a08f44018944847b051c1d282648477205c4fe8667103a004c4968155046f261c094cbef11350286009892d014220743ad8129170a226a050c013125a08dc4018ba90142251211bc0e7126d02562198395012908b6031800682eb03b411641558af6026c4ac4129858204a2073c2c117fa226c47f885b002a05d443f82370196039c496815502530f741738129128905561608bfd113605d443f875112f626843bb881506d203fc0cd806d02a908de160897311e20ba423087511342282440782358ad21b3a0b9c6ed02e505d6160817483d307840f442318b36344202bc20100ad08a62f286c2843300040fa41d18b362b420e2c5d70d4d05c61648b5c82df07fc02a40339702047c0698974801f07fc199800f00c205f40b78255056e08a2018c03300620bba012c333004904760f88734820b073c35e40278b42009a03ac075019a22b446d82c3023a1dcc3ba87770ed225c44db89fd1386199c2bd857f12560d5c24d89310d12041453f411d80ea236c08e897b12e2205c40086670af615fc495836711b60714066884b11de0d5c24d893114fe20f426681d6823b033445682c3109623bc55089c3005e03441b481710d1e0d243b588231be637ec0b9407591b601d449640cd800603344968583023a08c4498411d823a0d540668059125a309446d411d800603344968583109623bc0e8811d1261074600180cd125a01642c1821900761b0435f85e303a208ce0d48a928463212c477811d823a199a117c4ab14c21c743fe421b888a2caa066c21b019a08642c980cf00060b8c449820b028a01543fe8d7b03c2031443b83330c59089e49886831cd2199c2ed87ff101620045048987136e37cc0dc40cd8432179449880030b7e1a0c5708893019a21dc112c1a50ce903360ff83331d06033210dc017197a24ba0e8c1e503a2203210cc21310ee005c49781cd125508563318733088a00244934213825a001a108c1e703d5083e01d8cb8841b06ac62a420383c20ee20d8c1b1182507ee2438926821307940e88040811f06ac405408d8862078c4ae408387161e0c08740718dda042201dc07100761a5c046808f03f607e4041408d8d261a54020808d00e2076401d86970ca20e6c101855f0af6000c333800d101622b451a88da811f1a4c34a804100e200ec34b8651011e082c00688db054e30945bb892c841706840ff800d1125068600688ac802b00540d040c3802a030a08ec0150239012e00a804a840b005420841d7802a12f20ddc0150e7506e600a8ecc835700544bb4173802a3b0a0b3c015147d058600a877e829700543ca4141802a1c4a087c0150f21042600a86ee81df0054426408f8d261a54020808d00e200ec32880ef001a023c44940ef85c608ac102408f8722384a046c03b0d2a1a4c2a085eb1816043c4064083801a22b446d8c1f112502064cb8b7880eb06c461c40718ca2016c2f583910ac9016e34a8693008100ee02d86930d2a0e643288565007601c400d84dd037500ee34a86930ca600ec00884dd08ad01c634a86530d2619441cc856500ea01c426e808f08ae03bc10240718d2a1a4c03840758b361a4c34a83990ca2016c2af40418032006c008804080e30064020405b8d5e06ea029c14b02820bfa013c1e1076100960ff862c802b06ac00a80271151005602d8025002a161c4474015802a014c49180710fda21ca038c0f5066604cc210405b82ce0096012801580b600540e781aa802b06ac02d801500ea079c0388c95123610bc03fc08d029e178435e407580b601c464a891b03c207aa038c05b002a009c4548071121610bc0e7845301ea21cc3f68a5680b7000c02d807f10121f2c03a407f821200541e083bf077a020c040807f0e922a244858d9d19a1042602d83c1077e0ef4041808100fe12b428681b90f92242c4fe84dd09aa19bc54481730af6334429c81c280b7005401388a907f60fdc244848f121621cc07a8b51035212b42888a3319550056084801500b6243a084c02711520f041df83bd0106020403f8161121604242bd85870b0615fc447891b19a20e4c2f28a5a82130054487848302121f1403a416187f20fec487801509061ec200ac90f03ae000c1fd83f902c2242c031842508fe21cc23587af0ffe19b448d81e10cca32540f5801503ca06cc1064161841e073c64a8583004e058445441d7921e009c45480030422075c64a80710b06242c0b0c161090e21cc07a84531a82082c48b416182120582108c003041f009c45483fb07fa06ac0e786cf1056208c4c386f1029e1af42df820f01ea2894439420f9a82116448b83810a5e15fc2a3410987f60fe4084420d8af6161c2c1857f111e246c045810303c218e2105c659086602fc447858d02cf059c33340bb879602ea104c4fd09bd07d627e86e0802b14a400a41ed8a4600520f5c521002907a62958014836b06d400a41b3836600520f3c4f300290796269801483c7134400a41e1883600520eec4f70029076e27a801483af145c00a41d389ae00520e8c4db0029073e26c80148397) (q (ReplayFast.packedGroup 6 0x21fc0148ae1175216fc25683930089009e44180b710fe00a4001803f10fa03244358393004e10bc330845501ca0f141938223155d039600188830d0600fc43e80b710fe00a41c980271b0212b4351881d130e165455a886901ca179c74f8cab03c503962ca80270ace37f422a8d8103b2032c2568bb4819302dc43f803f10fa165401480030d0620b443780c910d2005416081630ea220445418471072616fc6fe40c98b2a07fc0b78a910bce3a7c2188d4700ce0f12013c3a512c6009a05bc7d3000502ae0e786c28037001445a4019801a24b2008c01b002200641bd406b86ce0ab43428141107a081448e814a806701ac40e898712aa22d400b88b7015601ac40b89fd0cd220d4452807308b600cc434881d130e2fbc4428023874a008a035c835114a005c45b80ab00e6116c03586670cd215ec23f88ad1506175c2e988b3116a0e4c0f083a5076101ae5d4806b099a02da035c4ad00d6126445686a10b7e175c2e988b314ba29e205bc80b130e031c3428835114a0da40cf81a702cd02ae45780ab100226dc5d484ad1506175c4598d9d034102ce40089b71016261c3ff8a090d0639a454c836717520da40c285db092e075a055c017116e0684334803310d2199c2bd857f037a22cc04d888480e7120c1a280ab101620044c389b7018e06ec2608072806704b400b88b7091e121c24688af115a02dc0e78d9d1166032407281cb116a199c3ff89ab016600cc1d08b328167005c45b866101662282072c017116e123c24388af091a22b405b81cf1b3a22cc0648d810702053c35e85bf0a5e04ea069c1e1042201fa019c1cf085e00cc51340c9802e15fc45b40b7802e22dc24688ad090e22bc0648d9d016e22ca064c151117102de00b81cd116d016e02d810480771a5c01d88e08167160c50489a10bf606c431f840b06162f7436740af886610bc09540ad872a03dc22a40ab8d0e12c440940a181ea116204ac0f506662ec2025c33300da012a045c001041d00c61738735149e0b1416380310e0101e60e78197012a1162033c53b03a101860f083a51201015e26a8acc8097166c12c40338ce2386422940238b42008a015c0030236024c19482d1025a00ac18f80330c960bfc17d80f5000e0034477884b1126161c0258355044d012e006806111b500ae1af802b06520b44096804b01e203d4003805705f600343fe889311b614ec030cc35001a24b4767835880af04b407a800705f20034117404b831a046c1948156806702b418d402b8652046c16880eb02ae02240c480e4804701b4101400980460cb4004802b1e160534330803280130024011811f065a0c543c783188057008c08f80ae8013008c330811f065a11ec32c8009063211dc6c681dd036a34fa004c023028e00242a082128013000c0118147065a11ec32b80090632015c48a4023825a008c457802b08be001a015c11901ea01e2011c079004608f449a4023800615fc333819d11ba01e41968023022e03b408a81590156012a011c667033a2374405875b130e01e419680230236019c3dc802b00c205740cd80d31526014414f82211c1e093c02e8dac80cf199c405875b130e1ffc50488f3109e0da40df819b00ce032c17482ef0c7e0b1c0f78df302e5019e1968bb080470cb40458ac106d2066c0ad815700ce032c4e1802311b9022e3dc802b04c101e600689268047008c1af805080970b74011804b00a203241af864d063d012e0b4802300a100d619682db043e07e45e480b70516040c08d831b06be0154136402b81da03cc3dc4005806a25340508013125a012c43f802b000a073c0a485411a82023403c808b019604f2025c02b002624b401a894d0142073c47f885b0096121c49b8d9d000b00144a2402b802624b401a894d0142073c47f885b01fa02cc16080e7070e2ff400a893710fe226c2bd895916a200ac0ba40b3814200d44a688e30d2e004c49681cf05c6233416c80b3126e10bc6c0866108a619c4065811d01f208740f38e97013a251208ec1cf085e114c3308d81023e05d423b847903ce04fa059c8e3119a00d44a680a10d2e004c49680fd039e1b0c05980cb01b2114c22c887f0c9a10cc1c0811d101608dc19681290272088c00e4129928a07c44d6411d802624b401a894d0142073c3338d4112b102ce4668013125a00d44a680a1039e03f408e848710fe0524059880b0cce15ec0c98958823b2334009892d0cd2323c405887f01671d6c11b80b3047a251207ec035129a004c49680a101fa2514046808a81fb16fc33940c3901604bc40040a181fa21fc08e80c31016261c050859b0251047608e80c310160284009892d02f2076473588cd047a08da08ec0c31016261c009892d01fa21fc505815501bd03f666080c38142004c4968035129a199c33483450af6123c49b887f085e36742b5817b00f2070a050c0c3128a202c3ad89c9058e0b1432180b303e22004378801311fe216c07186f30f0a25645eb811c806b00d440588010eb626dc0504035806a030e4ac8666814300d430f8944806b00d416088cd002624b411f889b014208f4062887e806b030c0508013125a03f4173887f12e2200433383450069030e0ec823f11360284009892d01f6066443f40358af600d449b40a1847e226c050887f002624b417188ff10b6030c4a2823112f625c440b88010cd2) (ReplayFast.packedGroup 6 0x9419981d50cae3bac3fe4087804e000c3318343006e24c40418219115a08ac0308bdf118a0ca401582d1054e086c5958927042a362c11c40839262000c3318343006e28ac3cf80030cc60d0c01b8c3914550046046839303c2164c4808ab5002202ec32a824080ff01b40fe87b701d63a8201dc07f007600c46548944807701841538bdf02fe22cc09188e105a601fc1aa803b04561d24337892b0906123c49a887d085e068c07a856b09aa0c04103899f0392064203fc94900c2215c47d80758166199a034c069036a0572037c4d50115017e0f0822b170e1a0c0d5881d1056298c34286a1175220f41f3810f0d9a2124271897b03da1ddc02f40618b0e000a02dc39316ee10c455a8e7c809f12340fd4041932222b2018c1cb00620794001804103c207a40f5819b09c60da417687730af628247468636808301040e5803103ca07a2020c1cb0062079434a86c10162072c01881e5041e010402781b70312063c3fd805a809f00c40e581e50082083c096800701ea2a8a020c087008204b411d828b06ae072c01881e50d2a01841a984a7009d01861078659020219c40034041839600c40f286950082063c027c1eb0c561af2020c0b1036d00c600181cb0062083c2f281cf0212010400681a1109623bc04788930b2a013c15c80b703b2091c0fc824901320a7c15b8e53004e08ec06040418062072c10781cf001a0332018c1cb03c201040e781e900fe07ac018809e808301040e5805b845a0332020c003039601041e685e100b601ba020c003039601042f4806100df015c11688ad000e019e06c809c80c3053c0824057845a24aa023c57f0b0e226201bc075125d00ce01988b88027000c023888906aa227c0098893111600dc030806f0fce26dc02b8143113201542c9806680df15ec033857f1131019e07a806680c3004c449803701ea01842bd857f1132019e6a3806702f101860098893006e03d4023888906aa227c445806101522264333805710010186023888906aa227c00988931116199c4008057113201843e9805480af26dc41e86850de2175c0e280e90d4213340f9863b0106151a01bc04711120d5444f801310ce03ec0a988930af615fc44c8393011a00dc3e983a500aa367455a81d30c8d011e0098893008e01bc05f81cf0186072c10788990afe19ac40086f10396073c0a781050b7e17842f4813507b6015a061c0550b06011c06f8508817f0d0c1ac40a9885e351a037c10d008f004c44980470352123c24188671b262252023c0a9113e004c44981cf017e2254243886701ea350444c806f008d02fe00988930152227c0e7842f0346219c0d2895d1e0502a61a18918808f011c02a40a7814e0bfa01fc75f134226dc3b9803e80cf10cc0704055803a226a027c59500a9010e4cf862c803b013c43f8043003a253403388b506aa032200ec0171296006c027887f06661a7402180bf018e007405485ed018603d400c40c780860b4c027874710fd02fe027887f002e252c0128021128902a600b894b017e005c4a580a91cd102fe2bd80cf12b102a6027887f008616fc03388b505a62dec0128747003a166c0674067802e00144a5404f80ce2514297801712962564027894d11fe018c33388010de226dc0d68b7b03e6151c07786a707c62432033c0a9034a019a054c0170036252a033c1ff002e252c027894d00c624b433a85bf02ca0bb2027c0430d2e005c4a58005116a0d54031892d034a013c0fa80ab01ce02345f3404f8086005c4a58005116a0d5434b804f0d7e05ec2f180e68087010c0d480171296039c00c80171296001445a81ff0086238c03388cd064e02a414b821f0a761e6c330847c80cf1a3c00b894b000a22d41648d61195624dc3b9877713421da450489fd06160c241a486cd0d9603fc0af84e30ad205b4337848f16e202fc43f4043802e252c00288b511c6019c34780c910fe018c0d28a25125a1dcc06389a114120c9c36688cd09c605c40e68937128a2dc402140c7955e286414b80c681930ccc5bf80c880cf005c4a58005116a238c0338333064e21fc4668063125a0d640e780e480cf0064078806710fd03c600b894b000a22d407a813308a6073c1ac40e5802e252c0d281cd128a05c46ce893680cf0d640e781a5002e252c00288b501ca0a5c17c806701cf256417640e5802e252c00288b501a704cc22940c9955e298400e40c786c60c0a061c1ff05a60bfa04dc59b0135023e04781bc8183056c060815c816f07842c98638808f07840e581cf01ea07a40f58047036613ea035c0cd115901264a28949125624d40e58031839e10bc069402995122004378880b0eb615fc0f88030804f000c01480271da901163ff8a090d0637ca014c0030052220c013882d10de19a44058801130e26dc01fc0c706d2067c03540298052053c01481cf007e21f4022887f0006009c28f4045839632e201fc029039e00fc43f81cb020a16fc0228869009e21b43478003004e07840f584e3178501160018027005207c40618668807f0abc01380030b121422013c003007e00a405b887f004e011409385e1039e38440924045800600a402289631b020e4c0924045804e02dc43f80030396083c43e857f03d2066c176403f8092219a013c883004e219c341803f16be21f201fc0031106009c43385870cce20044db8683016e)))) (q (q (ReplayFast.packedGroup 6 0x261c504807b136e00d4342883d02c21ef403e8a9902060604278402b913200ac016887c8057226401d80010d3a00e407a8329005623a40218359007e03d44d283290142017401b80da807f0ca4000835d137601a40284039895a00e40e78949007e2ea440e8817130e27f4333804701ea0ccc0368ad702b900fe43e8039039e05444a44039807e00e443e403f807e2264000833301ea23ec42b8073017a24d447082d305fe07dc03f403f835235e401d877705a227f401c887d01ea0ca47858345126900e607d800080531a740004019866601b422f80950136295407a818b129202bc22a80ad070200644d681d900a5006616b8bf68003000401c8019129222e40018863005100c610680028033000c01c80190062006c60b80030062256200cc041008a0062014c43d0051006600c89351e0a000a00cc0391166116c0d488fb10ae04b4001803f113200244658015140e32ac2b482170ee61dd44d08a0912e2262436780d101c6035c5468018808b239c0014039808a012401c804b008a012401c8001009e000c2bf8a891016261c00182ed138a066c04a8026809f00e400088cb008206a419980f500da25a452a88e101fe11b41b4404b8002000c22f80c5004d00e6001803112b200e4018801d00960d5430a88e080970004027800101ea009c0d2804a809f073c03c8d4503ee0c0201cc003006200e400e4049808a000c027805900620124657805a809300c402480271016261c0d281371af2015202cc045009201060208026809f22640018049004e016402382a7009d016603088070f32226402c8001000600c40a780ab179625142df82b313ed01860248027000633bc44c800300622f2c33340598092009c0018355002606946bc877713fa32bc470868f00b200c405140598006123c023866e8093000c00080f500b201241aa8013035235e43b98777141227f4657803b11c20b441948f0b188224d2024c0590092000407a800311d2221c35488ca80b3012400080f50006073c0508d45070201644748301119607644d640598062000c0098bcb17de1df400140498002016401881cf0346012406f836700061dcc3bb87d113fa226402dcae300a901660018047085501260018cbd112901160018049008a329c44f404f835e123c4e3404b85da000a022c0490002000c02282ec8093000c2bf8948808b066c0d28095110500ee01d88ca807f023c001403d8caa016a007c595001d00061168000806f19346c44005800a000a01ac4cd012d0016647848f00c6000401a8011000a0abc0d28952806b018c01a869d00ce0694647804116a6121c4058a7d009100d603388fb10ae06944a48b53103a2a0c342883d17520f9c0878c6d0169007e0008063004d00666b08111102900360068000800f161c5f140018002000c00380211255001e00c8001000e23bc42580350eea007c6cc4035944a001a00fc5c90bb61a0c3b98775141225c44db8a99016a1a8c24b810e8033000c000868311de212c00c8893037a01844058801008a25e44c389b70d460f9c0dc4019915a000434e80030cc601ac36d859502de07fc1228007003201dc406801f0b7e033c0a2856715ba39243fe8c8f03c2013c0f3898f08e604841d4810304a60354319401f800208940034019915a0464000869d0006198c03586db0b2a05bc0ff8245003e078403b8093011220340ed8019124e198421a86e708ed00660ff80030002001c341845b090e0e943348b731b5e200425689b70d4216fc0678b0f08721ff2003c027006e0004003801900c2224c42588ef0af600f401788c5007e261c196803506ce0da414f819b02fa1ff408b8b8c807f002422d800310160d14011402f805e20ac01f8683021500be4c3875b0ece0d9c1b48989167a205440780a5017200bc0c18285038201c201ec8ad001e22b40ff802500d61ff40678629009500de001800111de212c03a400780021a0c0018a1f00021a0c00386130c2e04c2003c68306ce20fc3b9860d17d900060018931000200c43e9801880030204449803711b624c40208027000e01940018041000e00040408893004e282c3bb89fd0ee628240d4803d115a19a454983450a0a002446282350a9501060628002807b24c400180410002001c02c80c50061000614f8081112624c401b88db0d2e00f402c80310bca1654000808b0c7218c41f7820907ae128404381f9040216e40808082810f1a5c4de86570226020e0c38352807b24c40408893006e236c15788ad03fe0d54169830100d61a5c00c8a2b0bca1e8c0ea85950452071c2b38209007a0244250810680cb0d541698b40808324c40018087008224ac0038589025a006401887330f9d01060438931000601042f28082808324c4043800300ca010401880838b060062020c0030cc622b40408893126200dc46d869711de212c10c86bd095a031401381a914161d343ba877b090625c43e580090a22231402084eb19ee2cf405c80e30222077c546406592620204449803711b6000c1aa8065181212b404180270e6606bc5944087810e08cc00140879262000c01880190cce201c3cc85fb0c41020e0ff80cd02121ad429c8b0c8103020c00c82b3000602041b34083926200c40d4806117c6000a01bc003010603140018663068600dc4988083043222b40fa8027000e021c449820b0f46) (ReplayFast.packedGroup 4 0x7c00d84c501961a740198e4f1002199c2bd800701e603b4000800500720764005401f8006007c00d8483008a011c015803c803f000c3fc801f0006120c01dc027008e2252013c03f000d007e34e8033000619a4663898d1416202c400863f0eb626dc1738279075d001e0018027003e0694003858300530abc5494007800e015200fc01f00820042011c02900750076011801c80030134000404b80de0002008c011000100f601e80008093029c000404781520002022cd470001010e0458000801f003c0004025804a000201fc09b000100ee0bb80008073021400040379a820002005c00b000100d60708000806305ac000402f889a0002016c563000100ae2c98000805314e400040238b2a0002010c5e5000100560ff8000800b0e4c000c00300020084002400985aa0372002c029129200ac459802311aa205c4fe802d002a001400183451196002443e402d9132008c01588b30052284a011c02f005a00ac4598057000a21f40a38023005225243d08944805f22640148949005622cc47d8857000600c402f8bca805b232c00ac029129200ac45988fb10ae000c01780148057000c02b8039005600b443e80f50666034a016c02d032a24d2016c00101f600ac01c8b510196116c00081a51a62251447d81e10b42289434187730eea)) (q (ReplayFast.packedGroup 2 0x2600b80011dfa253a002c0031dfa00142c181a90051001600d800500420024021804b09ba009c01186468013001c01f8884800b001c000803f113d0006001800b1e1e001c00280f5000220c44458073007500060038055004a003c00a801d06660004024800900590016001800500173c3453e40058006) (q (ReplayFast.packedGroup 1 0x243e980010022006a000c0070002001407a8037008a00c435d8433006a00ba004c00701ea00fc00980308003001c00280170002253c0048019113d) (ReplayFast.packedGroup 0 0x68003197a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h51 h58 h59 h63 h64 h100 h108 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,Z906,(R u101 (R u71 Z1997 71) 101),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨(R u7 Z315 7),Z3957,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1129,Z2227,Z3105⟩,⟨⟨Z496,Z4096,Z496,Z496⟩,(R Z1339 u122 122),Z2437,Z3341⟩,⟨Z705,Z1712,(R u51 Z2651 51),Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,Z948,Z2061,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z340 7),Z4017,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u32 (R u22 Z1184 22) 32),(R u101 Z2311 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z532,Z4127,Z532,Z532⟩,Z1391,(R Z2482 u108 108),Z3432⟩,⟨(R u32 Z764 32),Z1765,(R u100 Z2692 100),Z3696⟩⟩,⟨⟨⟨Z88,Z3913,Z88,Z88⟩,Z1002,Z2130,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z415 65),Z4039,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1239 57),Z2343,(R Z3207 u122 122)⟩,⟨⟨(R Z570 u28 28),Z4150,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1446 u96 96),Z2541,Z3510⟩,⟨(R u1 Z814 1),(R u37 Z1880 37),Z2754,Z3754⟩⟩,⟨⟨⟨Z181,Z3934,Z181,Z181⟩,(R u22 Z1028 22),Z2177,(R u121 Z3041 121)⟩,⟨⟨Z456,Z4059,Z456,Z456⟩,(R u121 Z1280 121),(R Z2380 u78 78),(R (R Z3315 u96 96) u127 127)⟩,⟨(R u14 Z602 14),(R (R Z1603 u96 96) u127 127),(R Z2589 u122 122),Z3575⟩,⟨Z873,(R u37 Z1909 37),Z2781,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3863,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z915 u86 86),Z2025,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u71 Z320 71),Z3983,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),Z2235,(R u57 Z3112 57)⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2444,Z3359⟩,⟨(R u71 Z733 71),Z1732,Z2658,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z969 u115 115),(R u57 Z2074 57),Z2900⟩,⟨⟨Z360,Z4023,Z360,Z360⟩,(R u22 Z1194 22),(R u101 Z2320 101),Z3186⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,Z1423,(R Z2486 u108 108),Z3439⟩,⟨(R u32 (R u14 Z774 14) 32),(R u100 Z1848 100),(R u37 Z2703 37),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3920,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1008,(R Z2142 u58 58),(R u121 Z2935 121)⟩,⟨⟨Z436,Z4043,Z436,Z436⟩,(R u57 Z1248 57),(R u14 Z2347 14),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z575,Z4156,Z575,Z575⟩,(R (R Z1470 u30 30) u31 31),(R Z2563 u58 58),Z3528⟩,⟨(R u65 Z843 65),(R u101 Z1890 101),(R u22 Z2762 22),Z3760⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3942,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1067,Z2188,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z460,Z4082,Z460,Z460⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u63 Z2388 63),Z3320⟩,⟨Z637,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R u51 Z2601 51),Z3589⟩,⟨Z878,(R u37 Z1915 37),Z2793,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,(R Z2033 u36 36),Z2865⟩,⟨⟨(R u71 Z328 71),Z3989,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),(R Z2247 u36 36),(R u57 Z3124 57)⟩,⟨⟨Z515,Z4117,Z515,Z515⟩,Z1374,(R Z2459 u64 64),Z3386⟩,⟨(R u71 Z745 71),(R u100 Z1750 100),Z2684,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3899,(R u1 Z44 1),(R u1 Z44 1)⟩,Z976,(R u121 Z2096 121),Z2907⟩,⟨⟨(R u71 Z368 71),Z4027,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u32 Z1199 32),Z2332,Z3193⟩,⟨⟨Z548,Z4138,Z548,Z548⟩,Z1430,(R u57 Z2493 57),Z3452⟩,⟨(R u32 Z778 32),(R (R u100 Z1865 100) u108 108),(R u101 Z2729 101),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3924,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1018,(R (R Z2164 u108 108) u122 122),(R u121 Z2939 121)⟩,⟨⟨(R u14 Z446 14),Z4048,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u121 Z1265 121),Z2356,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨Z589,Z1498,(R Z2567 u58 58),Z3563⟩,⟨(R u65 Z853 65),(R u101 Z1896 101),Z2767,Z3775⟩⟩,⟨⟨⟨(R u14 Z258 14),Z3947,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u22 Z1077 22),(R Z2196 u59 59),Z3083⟩,⟨⟨Z480,Z4086,Z480,Z480⟩,Z1320,Z2404,Z3324⟩,⟨(R u14 Z653 14),(R u37 (R u1 Z1666 1) 37),(R (R u51 Z2615 51) u59 59),Z3613⟩,⟨(R u22 Z882 22),(R u101 Z1936 101),(R Z2804 u86 86),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u51 Z935 51),Z2051,Z2878⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3993,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),(R u37 Z2284 37),(R u121 Z3149 121)⟩,⟨⟨Z523,Z4121,Z523,Z523⟩,Z1384,Z2475,Z3424⟩,⟨(R u71 Z751 71),Z1755,Z2688,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z995 u28 28),(R u121 Z2109 121),Z2911⟩,⟨⟨(R u1 Z389 1),Z4032,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1227,(R u14 Z2339 14),Z3200⟩,⟨⟨Z559,Z4144,Z559,Z559⟩,Z1440,(R u121 Z2519 121),Z3503⟩,⟨(R (R Z807 u78 78) u96 96),(R (R u100 Z1869 100) u108 108),(R u101 Z2742 101),Z3733⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,Z1022,(R (R Z2169 u108 108) u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u14 Z452 14),Z4055,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u121 Z1274 121),Z2367,Z3307⟩,⟨(R Z596 u108 108),(R (R (R Z1550 u78 78) u86 86) u96 96),Z2579,Z3569⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),(R u22 Z2772 22),Z3783⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z3952,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u22 Z1089 22),(R Z2220 u108 108),(R Z3100 u122 122)⟩,⟨⟨(R Z487 u78 78),Z4090,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1331,(R Z2432 u127 127),Z3333⟩,⟨(R (R u14 Z673 14) u30 30),(R u101 (R u65 Z1692 65) 101),(R (R u51 Z2620 51) u59 59),Z3617⟩,⟨Z894,(R u37 (R u7 Z1971 7) 37),(R u63 Z2808 63),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,Z910,(R u101 (R u71 Z1999 71) 101),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z316 7),Z3958,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1132 7),Z2229,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z497,Z4097,Z497,Z497⟩,(R Z1340 u122 122),Z2439,Z3351⟩,⟨(R u7 Z710 7),Z1729,(R u51 Z2652 51),Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,Z2064,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z341 7),Z4018,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u32 Z1187 32),(R u101 Z2313 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z535,Z4128,Z535,Z535⟩,Z1392,(R Z2483 u108 108),Z3433⟩,⟨(R u32 Z768 32),(R Z1787 u36 36),(R u100 Z2693 100),Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3914,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,(R Z2138 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z418 65),Z4040,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1242 57),(R u14 Z2344 14),(R Z3209 u122 122)⟩,⟨⟨(R Z571 u28 28),Z4151,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1447,Z2554,Z3512⟩,⟨(R u1 Z817 1),(R u37 Z1885 37),Z2755,Z3757⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3935,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u22 Z1032 22),Z2179,Z3052⟩,⟨⟨(R u14 Z457 14),Z4061,(R u14 Z457 14),(R u14 Z457 14)⟩,Z1288,Z2382,Z3317⟩,⟨(R u14 Z605 14),(R (R Z1604 u96 96) u127 127),(R Z2591 u122 122),Z3577⟩,⟨(R u22 Z875 22),(R u37 Z1910 37),Z2784,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,Z2026,Z2859⟩,⟨⟨(R u71 Z321 71),Z3985,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),Z2236,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z509,Z4114,Z509,Z509⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2448,Z3382⟩,⟨(R u71 Z736 71),(R Z1734 u36 36),Z2660,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,Z970,(R u57 Z2080 57),Z2901⟩,⟨⟨(R u71 Z365 71),Z4024,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u22 Z1195 22),Z2325,Z3187⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,Z1424,(R Z2487 u108 108),Z3443⟩,⟨(R u32 Z775 32),(R u100 Z1851 100),(R u37 Z2710 37),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3921,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1010,(R Z2143 u58 58),(R u121 Z2936 121)⟩,⟨⟨Z440,Z4044,Z440,Z440⟩,(R u57 Z1250 57),(R u14 Z2348 14),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z578,Z4162,Z578,Z578⟩,Z1475,Z2564,Z3530⟩,⟨(R u65 Z845 65),(R u101 Z1891 101),Z2764,Z3762⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3943,(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R Z1072 u69 69) u86 86),(R Z2191 u59 59),(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,(R (R Z1312 u28 28) u58 58),(R u63 Z2392 63),Z3321⟩,⟨Z644,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u51 Z2604 51),Z3591⟩,⟨Z879,Z1931,Z2796,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u51 Z924 51),(R Z2034 u36 36),Z2866⟩,⟨⟨(R u71 Z330 71),Z3990,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),(R Z2248 u36 36),(R u121 Z3136 121)⟩,⟨⟨Z519,Z4118,Z519,Z519⟩,Z1375,(R Z2460 u64 64),Z3390⟩,⟨(R u71 Z746 71),(R u100 Z1752 100),(R u100 Z2685 100),Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3900,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z991 u28 28),(R u121 Z2100 121),Z2908⟩,⟨⟨(R u71 Z369 71),Z4028,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u32 Z1200 32),(R u14 Z2333 14),Z3194⟩,⟨⟨Z550,Z4140,Z550,Z550⟩,Z1434,(R u57 Z2497 57),Z3454⟩,⟨Z791,(R (R u100 Z1866 100) u108 108),(R u101 Z2732 101),Z3722⟩⟩,⟨⟨⟨Z141,Z3925,Z141,Z141⟩,Z1019,(R (R Z2166 u108 108) u122 122),(R u121 Z2940 121)⟩,⟨⟨(R u14 Z447 14),Z4051,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u121 Z1268 121),Z2358,Z3301⟩,⟨Z593,Z1499,Z2568,Z3564⟩,⟨(R u65 Z854 65),(R u101 Z1898 101),(R u22 Z2768 22),Z3776⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z3949,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u22 Z1080 22),(R Z2217 u108 108),Z3085⟩,⟨⟨Z481,Z4087,Z481,Z481⟩,Z1325,Z2409,Z3327⟩,⟨(R u14 Z659 14),(R u37 (R u1 Z1672 1) 37),(R (R u51 Z2616 51) u59 59),Z3614⟩,⟨(R u22 Z883 22),(R u101 Z1937 101),(R Z2805 u86 86),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,Z938,(R u100 Z2054 100),(R Z2880 u64 64)⟩,⟨⟨Z334,Z3995,Z334,Z334⟩,(R u71 Z1174 71),(R u37 Z2285 37),(R u121 Z3150 121)⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,Z1388,Z2476,Z3425⟩,⟨Z758,Z1757,(R u100 Z2689 100),Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3906,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z996 u28 28),Z2112,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z392 1),Z4034,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1229 u86 86) u96 96),Z2340,Z3204⟩,⟨⟨(R Z567 u28 28),Z4145,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1441 u96 96),(R u121 Z2523 121),Z3506⟩,⟨(R (R Z808 u78 78) u96 96),(R (R u100 Z1870 100) u108 108),(R u101 Z2745 101),Z3742⟩⟩,⟨⟨⟨Z158,Z3931,Z158,Z158⟩,Z1023,Z2170,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u14 Z453 14),Z4056,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u121 Z1276 121),Z2369,(R (R Z3312 u96 96) u127 127)⟩,⟨(R Z597 u108 108),(R (R (R Z1552 u78 78) u86 86) u96 96),Z2583,Z3570⟩,⟨(R u22 Z865 22),(R u37 Z1906 37),(R u22 Z2773 22),Z3784⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3953,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u22 Z1097 22) u30 30),(R Z2221 u108 108),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R Z488 u78 78),Z4091,(R Z488 u78 78),(R Z488 u78 78)⟩,(R Z1336 u122 122),(R Z2434 u127 127),Z3335⟩,⟨(R (R u14 Z675 14) u30 30),(R u101 (R u65 Z1698 65) 101),Z2647,Z3618⟩,⟨Z899,(R u37 (R u7 Z1973 7) 37),(R u63 (R u51 Z2811 51) 63),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z911 u86 86),(R u101 (R u71 Z2000 71) 101),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3981,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),Z2230,(R u57 Z3110 57)⟩,⟨⟨Z499,Z4098,Z499,Z499⟩,Z1341,Z2440,Z3352⟩,⟨(R u7 Z714 7),Z1730,(R u51 Z2654 51),Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z966 u115 115),(R u57 Z2067 57),Z2896⟩,⟨⟨(R u7 Z342 7),Z4020,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u32 Z1191 32),(R u101 Z2316 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z538,Z4129,Z538,Z538⟩,Z1393,(R Z2484 u108 108),Z3434⟩,⟨(R u32 (R u14 Z770 14) 32),(R Z1817 u115 115),(R Z2695 u115 115),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3918,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1005,(R Z2140 u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z422 65),Z4041,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1244 57),(R u14 Z2345 14),(R Z3210 u122 122)⟩,⟨⟨(R Z572 u28 28),Z4154,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1467,Z2557,Z3515⟩,⟨(R u1 Z825 1),(R u37 (R Z1888 u5 5) 37),Z2758,Z3758⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3936,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1041,Z2183,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u14 Z458 14),Z4062,(R u14 Z458 14),(R u14 Z458 14)⟩,(R (R Z1309 u28 28) u30 30),Z2383,Z3318⟩,⟨(R u14 Z609 14),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R Z2592 u122 122),Z3578⟩,⟨(R u22 Z876 22),(R u37 Z1911 37),Z2790,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,Z2027,Z2860⟩,⟨⟨(R u71 Z322 71),Z3986,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1161 71),Z2239,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,(R (R Z1365 u28 28) u59 59),(R Z2456 u64 64),Z3384⟩,⟨(R u71 Z739 71),(R Z1735 u36 36),Z2662,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3895,(R u1 Z42 1),(R u1 Z42 1)⟩,Z971,Z2086,Z2905⟩,⟨⟨(R u71 Z366 71),Z4025,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 (R u22 Z1196 22) 32),Z2329,Z3188⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,Z1428,Z2488,Z3445⟩,⟨Z776,(R u100 Z1854 100),(R u37 Z2716 37),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3922,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1013,Z2148,(R u121 Z2937 121)⟩,⟨⟨Z443,Z4046,Z443,Z443⟩,(R u57 Z1251 57),(R u14 Z2349 14),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z583,Z4163,Z583,Z583⟩,Z1495,(R Z2565 u58 58),Z3531⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),Z2765,Z3763⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3944,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1073 u69 69) u86 86),(R Z2193 u59 59),(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z470,Z4084,Z470,Z470⟩,(R (R Z1313 u30 30) u58 58),(R u63 Z2394 63),Z3322⟩,⟨(R (R Z646 u69 69) u78 78),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u51 Z2607 51),Z3593⟩,⟨Z880,(R u101 Z1932 101),(R Z2801 u86 86),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u51 Z926 51),(R Z2036 u36 36),Z2869⟩,⟨⟨(R u71 Z331 71),Z3991,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1169 71),Z2276,(R u121 Z3137 121)⟩,⟨⟨Z520,Z4119,Z520,Z520⟩,Z1378,(R Z2461 u64 64),Z3395⟩,⟨(R u71 Z748 71),(R u100 Z1753 100),Z2686,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3903,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z992 u28 28),(R u121 Z2102 121),Z2909⟩,⟨⟨(R u71 Z370 71),Z4030,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u32 Z1202 32),Z2335,Z3198⟩,⟨⟨Z551,Z4141,Z551,Z551⟩,Z1435,(R u57 (R u51 Z2499 51) 57),Z3455⟩,⟨Z802,(R u100 Z1867 100),(R u101 Z2736 101),Z3726⟩⟩,⟨⟨⟨Z152,Z3926,Z152,Z152⟩,Z1020,(R (R Z2167 u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨Z450,Z4052,Z450,Z450⟩,(R u121 Z1270 121),Z2361,Z3302⟩,⟨(R Z594 u108 108),Z1533,Z2574,Z3566⟩,⟨(R u65 Z856 65),(R u101 Z1899 101),Z2770,Z3778⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3950,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u22 Z1082 22),(R Z2218 u108 108),Z3096⟩,⟨⟨Z482,Z4088,Z482,Z482⟩,Z1326,Z2412,Z3328⟩,⟨(R u14 Z663 14),(R u37 (R u1 Z1677 1) 37),(R (R u51 Z2618 51) u59 59),Z3615⟩,⟨Z884,(R u101 Z1939 101),Z2806,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3879,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,(R u100 Z2055 100),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z338 7),Z3996,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1175 71),Z2299,Z3158⟩,⟨⟨Z526,Z4125,Z526,Z526⟩,Z1389,Z2477,Z3427⟩,⟨(R u14 Z759 14),Z1758,(R u100 Z2690 100),Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3907,(R u65 Z70 65),(R u65 Z70 65)⟩,Z997,Z2117,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z395 1),Z4036,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1232 u86 86) u96 96),Z2341,(R Z3205 u122 122)⟩,⟨⟨Z568,Z4147,Z568,Z568⟩,(R Z1442 u96 96),(R u121 Z2532 121),Z3508⟩,⟨(R (R Z810 u78 78) u96 96),(R u37 Z1873 37),Z2748,Z3752⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3932,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u22 Z1025 22),Z2171,(R u121 Z3028 121)⟩,⟨⟨Z454,Z4057,Z454,Z454⟩,(R u121 Z1277 121),Z2372,(R (R Z3313 u96 96) u127 127)⟩,⟨(R Z598 u108 108),Z1590,Z2586,Z3572⟩,⟨Z866,(R u37 Z1907 37),Z2774,Z3786⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3954,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R u22 Z1098 22) u30 30),Z2224,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z491 u78 78),Z4092,(R Z491 u78 78),(R Z491 u78 78)⟩,(R Z1337 u122 122),Z2435,Z3337⟩,⟨(R (R u14 Z676 14) u30 30),(R u101 (R u65 Z1703 65) 101),(R u51 Z2648 51),Z3619⟩,⟨Z904,(R u37 (R u7 Z1974 7) 37),(R u51 Z2813 51),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z913 u86 86),Z2011,Z2836⟩,⟨⟨(R u71 Z319 71),Z3982,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),Z2233,(R u57 Z3111 57)⟩,⟨⟨Z500,Z4099,Z500,Z500⟩,Z1355,Z2442,Z3353⟩,⟨(R u7 Z723 7),Z1731,(R u51 Z2656 51),Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z968 u115 115),(R u57 Z2070 57),Z2899⟩,⟨⟨(R u7 Z344 7),Z4021,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u32 (R u22 Z1193 22) 32),(R u101 Z2317 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z540,Z4132,Z540,Z540⟩,Z1422,Z2485,Z3437⟩,⟨(R u32 (R u14 Z772 14) 32),(R u100 Z1847 100),Z2700,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1007,(R Z2141 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z427 65),Z4042,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1245 57),Z2346,(R u63 Z3225 63)⟩,⟨⟨Z573,Z4155,Z573,Z573⟩,(R (R Z1469 u30 30) u31 31),(R Z2562 u58 58),Z3519⟩,⟨(R u65 Z840 65),(R u101 Z1889 101),(R u22 Z2760 22),Z3759⟩⟩,⟨⟨⟨Z184,Z3940,Z184,Z184⟩,(R Z1049 u5 5),Z2185,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u14 Z459 14),Z4063,(R u14 Z459 14),(R u14 Z459 14)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u63 Z2385 63),Z3319⟩,⟨(R Z625 u5 5),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R Z2593 u122 122),Z3579⟩,⟨(R u22 Z877 22),(R u37 Z1913 37),Z2791,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u51 Z921 51),Z2031,Z2863⟩,⟨⟨(R u71 Z327 71),Z3988,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),Z2242,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z514,Z4116,Z514,Z514⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2458 u64 64),Z3385⟩,⟨(R u71 Z740 71),(R u100 Z1749 100),Z2665,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3896,(R u1 Z43 1),(R u1 Z43 1)⟩,Z973,(R u121 Z2093 121),Z2906⟩,⟨⟨(R u71 Z367 71),Z4026,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u32 (R u22 Z1197 22) 32),Z2330,Z3192⟩,⟨⟨Z547,Z4137,Z547,Z547⟩,Z1429,(R u57 (R u51 Z2490 51) 57),Z3446⟩,⟨(R u32 Z777 32),(R u100 Z1860 100),Z2722,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3923,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1017,Z2161,(R u121 Z2938 121)⟩,⟨⟨Z444,Z4047,Z444,Z444⟩,(R u57 Z1253 57),Z2350,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z584,Z4165,Z584,Z584⟩,Z1496,(R Z2566 u58 58),Z3534⟩,⟨(R u65 Z849 65),(R u101 Z1895 101),(R u22 Z2766 22),Z3764⟩⟩,⟨⟨⟨Z188,Z3946,Z188,Z188⟩,(R (R Z1074 u69 69) u86 86),(R Z2194 u59 59),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨Z476,Z4085,Z476,Z476⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u63 Z2401 63),Z3323⟩,⟨(R (R Z647 u69 69) u78 78),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u51 Z2613 51),Z3596⟩,⟨(R u22 Z881 22),(R u101 Z1933 101),(R Z2802 u86 86),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u51 Z932 51),(R u100 Z2049 100),Z2872⟩,⟨⟨(R u71 Z332 71),Z3992,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1171 71),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,Z1381,Z2464,Z3397⟩,⟨(R u71 Z749 71),(R u100 Z1754 100),(R u100 Z2687 100),Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3904,(R u65 Z64 65),(R u65 Z64 65)⟩,Z993,(R u121 Z2106 121),Z2910⟩,⟨⟨Z387,Z4031,Z387,Z387⟩,Z1215,(R u14 Z2336 14),Z3199⟩,⟨⟨Z555,Z4143,Z555,Z555⟩,Z1436,(R u57 (R u51 Z2503 51) 57),Z3458⟩,⟨(R (R Z805 u78 78) u96 96),(R (R u100 Z1868 100) u108 108),(R u101 Z2738 101),Z3727⟩⟩,⟨⟨⟨Z153,Z3927,Z153,Z153⟩,Z1021,(R Z2168 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u14 Z451 14),Z4054,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u121 Z1271 121),Z2366,Z3304⟩,⟨(R Z595 u108 108),(R (R (R Z1547 u78 78) u86 86) u96 96),Z2577,Z3568⟩,⟨Z859,(R u101 Z1901 101),(R u22 Z2771 22),Z3780⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z3951,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u22 Z1088 22),(R Z2219 u108 108),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z486,Z4089,Z486,Z486⟩,Z1328,Z2415,Z3331⟩,⟨(R u14 Z665 14),(R u37 (R u1 Z1678 1) 37),(R (R u51 Z2619 51) u59 59),Z3616⟩,⟨Z892,(R u37 (R u7 Z1962 7) 37),(R u51 Z2807 51),Z3833⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,Z945,(R u100 Z2056 100),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z339 7),Z3997,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,(R u101 Z2304 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z529,Z4126,Z529,Z529⟩,Z1390,Z2481,Z3430⟩,⟨(R u32 (R u14 Z761 14) 32),Z1763,Z2691,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1001,Z2119,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z401 1),Z4037,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1235,(R u14 Z2342 14),(R Z3206 u122 122)⟩,⟨⟨(R Z569 u28 28),Z4149,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1443 u96 96),(R Z2537 u115 115),Z3509⟩,⟨Z811,(R u37 Z1879 37),Z2753,Z3753⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3933,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u22 Z1027 22),Z2172,(R u121 Z3029 121)⟩,⟨⟨Z455,Z4058,Z455,Z455⟩,(R u121 Z1279 121),(R Z2377 u78 78),(R (R Z3314 u96 96) u127 127)⟩,⟨Z599,Z1591,(R Z2588 u122 122),Z3574⟩,⟨(R u22 Z869 22),(R u37 Z1908 37),Z2780,Z3787⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3956,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u22 Z1102 22) u30 30),Z2226,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z493,Z4095,Z493,Z493⟩,(R Z1338 u122 122),Z2436,Z3339⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 (R u65 Z1704 65) 101),(R u51 Z2649 51),Z3620⟩,⟨Z905,(R u101 (R u71 Z1988 71) 101),(R u63 Z2815 63),Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
