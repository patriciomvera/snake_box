import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1724098 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (lf 55528894275619) (lf 55531042054213) (lf 7181459499)) (node (node (lf 9961593105864873607174) (lf 139648178307096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068316684945203691532) (lf 53331750363153) (lf 69827243663455)) (node (node (lf 7822122132367603810436) (lf 105565330604086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846776247694688404) (lf 123709622395033) (lf 3440925)) (node (node (lf 1302559) (lf 819279) (lf 1302559) (lf 1302559)) (lf 12953559221) (lf 70925010313249) (lf 3375433))) (node (node (node (lf 2483101701) (lf 11274616839) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 8486430125394151096454) (lf 1908945)) (node (node (lf 5436219409) (lf 126454307012636) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 14295916691) (lf 70927023611969)) (node (node (lf 118209782210711) (lf 12482895930) (lf 118209782210711) (lf 118209782210711)) (lf 12282290327) (lf 14698569883) (lf 3408169)) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 6778806307) (lf 3391829))) (node (node (node (lf 188423) (lf 647175) (lf 188423) (lf 188423)) (lf 1384489) (lf 110514274869385) (lf 2056371)) (node (node (lf 14161191059) (lf 126455112319016) (lf 14161191059) (lf 14161191059)) (lf 12953460881) (lf 990910679573217428) (lf 3522821)) (node (node (lf 7969714099905612644488) (lf 12885721152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 15101305045) (lf 3391797)) (node (lf 53328528744465) (lf 140200551833759) (lf 108203214782563847118798918) (lf 3342687))) (node (node (node (lf 79791760533807327459983364) (lf 92369177608216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32438747504683) (lf 5436448837) (lf 8523833403)) (node (node (lf 29139004465157) (lf 17046683692) (lf 29139004465157) (lf 29139004465157)) (lf 12282388643) (lf 972895731106496662) (lf 3358995)) (node (node (lf 18143888236557) (lf 17046683715) (lf 18143888236557) (lf 18143888236557)) (lf 35738222026805) (lf 140202833862875) (lf 3244351)) (node (lf 1335331) (lf 12953575613) (lf 57731273498697) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 55531042021381) (lf 69826438324271)) (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 123709085524113) (lf 115457138711704186634747998)) (node (node (lf 1237015) (lf 12214460470) (lf 1237015) (lf 1237015)) (lf 65425170161687) (lf 1794139) (lf 3522847)) (node (node (lf 4228112411) (lf 17046683727) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 12987084341976450695200) (lf 3539273))) (node (node (node (lf 4630814725) (lf 12080021511) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 40136939708425) (lf 974947)) (node (node (lf 10805715081) (lf 100066832859176) (lf 10805715081) (lf 10805715081)) (lf 35737416622125) (lf 1744981) (lf 3227907)) (node (node (lf 18143619768341) (lf 123157785346106) (lf 18143619768341) (lf 18143619768341)) (lf 1581239) (lf 53332555816989) (lf 3522857)) (node (node (lf 35736342749213) (lf 139653412798566) (lf 35736342749213) (lf 35736342749213)) (lf 69823216672799) (lf 15504007331) (lf 3539285))) (node (node (node (lf 1237127) (lf 14228185172) (lf 1237127) (lf 1237127)) (lf 26940786663433) (lf 8560262138234951729288) (lf 137454121795762)) (node (node (lf 15944596496403) (lf 12482723884) (lf 15944596496403) (lf 15944596496403)) (lf 3959857203) (lf 1761367) (lf 3211529)) (node (node (lf 50029725442067) (lf 13423370312) (lf 50029725442067) (lf 50029725442067)) (lf 94905178124558541550665770) (lf 1008927827197329564) (lf 3522869)) (node (lf 87046200935750735069642768) (lf 35738356260913) (lf 108203214782563297027211302) (lf 3490145))) (node (node (node (lf 6198790635083801870468) (lf 102264782405656) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 58827831877675) (lf 5167947789) (lf 2056411)) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 14564384981) (lf 3277079)) (node (node (lf 18143888187405) (lf 116561655005256) (lf 18143888187405) (lf 18143888187405)) (lf 33539064504349) (lf 140202699612319) (lf 3408193)) (node (lf 6644129827) (lf 869299194305052832) (lf 1621353597059760200) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 116561454579844) (lf 17114718439)) (node (node (lf 1695919) (lf 13087506460) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 1728595) (lf 115457138711701987074490430)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (lf 11437512784544503578646) (lf 6107586587) (lf 3424547)) (node (node (lf 6375858207) (lf 14227898452) (lf 6375858207) (lf 6375858207)) (lf 69823350956091) (lf 1013431976714764496) (lf 3260747))) (node (node (node (lf 10000375941) (lf 12482723847) (lf 10000375941) (lf 10000375941)) (lf 88858040197222780681601030) (lf 44535120437257) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 51132995510293) (lf 3293443)) (node (node (lf 1261025489527685140) (lf 12885450816) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953493673) (lf 53332555702301) (lf 3391789)) (node (lf 53330676293663) (lf 140200686117051) (lf 1603338648727339044) (lf 3473751))) (node (node (node (lf 22541666164741) (lf 15033491552) (lf 22541666164741) (lf 22541666164741)) (lf 10920688686960707141640) (lf 630851) (lf 7986798679)) (node (node (lf 46731190509587) (lf 13422362668) (lf 46731190509587) (lf 46731190509587)) (lf 3691405347) (lf 12618104422856248672326) (lf 3195149)) (node (node (lf 102815008792731) (lf 14362001475) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 69825498701911) (lf 3473719)) (node (lf 106113677893777) (lf 70922862583841) (lf 127008828350631) (lf 3375461))) (node (node (node (lf 24740957888517) (lf 109961363914776) (lf 24740957888517) (lf 24740957888517)) (lf 102816082649251) (lf 909391) (lf 16846119099)) (node (node (lf 117108525703317) (lf 13893009460) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136125460) (lf 123709622509721) (lf 3473689)) (node (node (lf 85835946946058649289785356) (lf 126457259802696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221912093) (lf 9371950412022486253726) (lf 3522881)) (node (lf 12013854883) (lf 811075) (lf 15638257865) (lf 3260783)))) (node (node (node (node (lf 873787397950718084) (lf 10200743943) (lf 873787397950718084) (lf 873787397950718084)) (lf 92370051022980) (lf 98531217785703672605851654) (lf 1958121)) (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 6107619411) (lf 140204511707358)) (node (node (lf 47832447049751) (lf 105565599039546) (lf 47832447049751) (lf 47832447049751)) (lf 12282388647) (lf 16846135515) (lf 3227943)) (node (node (lf 14966595743) (lf 14362116182) (lf 14966595743) (lf 14966595743)) (lf 69823350956079) (lf 1013430876934635680) (lf 3244369))) (node (node (node (lf 13221798021) (lf 1105987) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 12101532526851584983048) (lf 679987)) (node (node (lf 82814444134824463330082835) (lf 116559507521576) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702697) (lf 12544200348022960848916) (lf 3449251)) (node (node (lf 10268893333) (lf 13893107776) (lf 10268893333) (lf 10268893333)) (lf 1581225) (lf 123709890978005) (lf 3178801)) (node (lf 35736342732817) (lf 140200551866551) (lf 1892455) (lf 3342685))) (node (node (node (lf 40133852274697) (lf 15436144742) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 1900760)) (node (node (lf 46731190542357) (lf 14362001452) (lf 46731190542357) (lf 46731190542357)) (lf 12550840499) (lf 12618104422856248573974) (lf 3260687)) (node (node (lf 837756402579759250) (lf 819267) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224227824150619963546) (lf 69825364418591) (lf 3391803)) (node (lf 123708011454609) (lf 11806492703664705601584) (lf 1044962122311188646) (lf 3506533))) (node (node (node (lf 9664831620) (lf 117657945423896) (lf 9664831620) (lf 9664831620)) (lf 26941055131661) (lf 1958095) (lf 70927023824959)) (node (node (lf 117108525670533) (lf 12080414772) (lf 117108525670533) (lf 117108525670533)) (lf 12685058227) (lf 15101272277) (lf 3244315)) (node (node (lf 8117288054694580748428) (lf 14362001487) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953559227) (lf 53332690051105) (lf 3342661)) (node (lf 24741763391523) (lf 1859779) (lf 15638012073) (lf 3482023))))) (node (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (lf 29140078370853) (lf 46734143692805) (lf 13355992209000575549482)) (node (node (lf 1187975) (lf 92369446043676) (lf 1187975) (lf 1187975)) (lf 11068316686594672459788) (lf 12396576851988690042896) (lf 69827243663423)) (node (node (lf 7822230220957885309074) (lf 12214362166) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1499191) (lf 15101272217) (lf 3490077)) (node (node (lf 2214846487) (lf 1695844) (lf 2214846487) (lf 2214846487)) (lf 12953559197) (lf 70925010214945) (lf 3408201))) (node (node (node (lf 4630585349) (lf 11275395112) (lf 4630585349) (lf 4630585349)) (lf 56627600613411) (lf 8486466157489704943750) (lf 1908913)) (node (node (lf 82209907429036952849055752) (lf 139648446742556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040583343) (lf 14698602707) (lf 3162371)) (node (node (lf 6715326495144419672198) (lf 13893058618) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 9224371956933029675162) (lf 3424553)) (node (node (lf 14966841503) (lf 139653010145376) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 7181492323) (lf 3424597))) (node (node (node (lf 319495) (lf 1105999) (lf 319495) (lf 319495)) (lf 26940786663461) (lf 119311039013063) (lf 1859795)) (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 864788446912512144) (lf 972894631594852500) (lf 3547567)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 34638576050203) (lf 123709890928797) (lf 3424565)) (node (lf 53330676293657) (lf 7084410014100092207262) (lf 108203214782563847118798886) (lf 3375457))) (node (node (node (lf 79791760605864921497911300) (lf 10200907800) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 58827026571307) (lf 6241787981) (lf 8255266875)) (node (node (lf 46731190509573) (lf 100067638165556) (lf 46731190509573) (lf 46731190509573)) (lf 12282388627) (lf 999917878962077846) (lf 3490067)) (node (node (lf 15944730714125) (lf 17047249022) (lf 15944730714125) (lf 15944730714125)) (lf 35738222026797) (lf 140202833862871) (lf 3277119)) (node (lf 2617548835) (lf 12953575601) (lf 57731273498665) (lf 3506535)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 97926681079912863791333380) (lf 69826438291503)) (node (node (lf 1302663) (lf 102265050841116) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 14027399313) (lf 115457138711704186634747966)) (node (node (lf 17044108140563) (lf 13893025846) (lf 17044108140563) (lf 17044108140563)) (lf 65424633159703) (lf 6376104027) (lf 3178785)) (node (node (lf 6375596059) (lf 17047347326) (lf 6375596059) (lf 6375596059)) (lf 35738356244535) (lf 106390194929471084095471648) (lf 3162443))) (node (node (node (lf 78582687194285503361908741) (lf 12080701492) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239724199971) (lf 44535120453641) (lf 974931)) (node (node (lf 11879456905) (lf 102265856147496) (lf 11879456905) (lf 11879456905)) (lf 35737416622121) (lf 51132995625029) (lf 3252619)) (node (node (lf 13745439023113) (lf 12483067962) (lf 13745439023113) (lf 13745439023113)) (lf 12282306713) (lf 51133398294557) (lf 3195179)) (node (lf 53328528793629) (lf 96114251527134608856825886) (lf 126459072495778) (lf 3359063))) (node (node (node (lf 1368199) (lf 14362001415) (lf 1368199) (lf 1368199)) (lf 57727649128487) (lf 8560262142083443769480) (lf 8523800679)) (node (node (lf 29138736029715) (lf 12885426220) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 52232641470487) (lf 3227913)) (node (node (lf 50031738724379) (lf 647235) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550665754) (lf 1826911) (lf 3359031)) (node (lf 106113677910173) (lf 35738356260897) (lf 128108608643271) (lf 3514795))) (node (node (node (lf 7379454313395251101828) (lf 105563317338136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 58827831861283) (lf 663631) (lf 2056379)) (node (node (lf 117108525670547) (lf 13087703092) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 119311441764505) (lf 3375385)) (node (node (lf 51129505521685) (lf 117661166649416) (lf 51129505521685) (lf 51129505521685)) (lf 33539064438813) (lf 140202699579551) (lf 3440961)) (node (lf 87650737709102135901454371) (lf 565315) (lf 1908967) (lf 3457387)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 55528357404677) (lf 1630279) (lf 17114718383)) (node (node (lf 927837191354318982) (lf 109961632350236) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 5839167571) (lf 115457101795695841518534718)) (node (node (lf 47830836387863) (lf 12214632502) (lf 47830836387863) (lf 47830836387863)) (lf 11437512780695877238806) (lf 8255135771) (lf 3457315)) (node (node (lf 86441664369572614550798358) (lf 126458065109076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211759) (lf 1013431976714764448) (lf 3342667))) (node (node (node (lf 11074117765) (lf 12483354682) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 57729259970569) (lf 1007667)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 1531274456545771588) (lf 3326211)) (node (node (lf 1261021641035644936) (lf 13087801408) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1581237) (lf 51132995575837) (lf 3440941)) (node (lf 18143888220177) (lf 140200686117047) (lf 13134550210374361710628) (lf 3490135))) (node (node (node (lf 40133852209157) (lf 819207) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929636) (lf 876621) (lf 7986798647)) (node (node (lf 46732801122323) (lf 647212) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 12617996332616565440534) (lf 3162383)) (node (node (lf 120407194837147) (lf 14362894422) (lf 120407194837147) (lf 120407194837147)) (lf 7010609527555859234970) (lf 53332690001951) (lf 3506487)) (node (lf 123705863938193) (lf 35738221944865) (lf 131407143297191) (lf 3391845))) (node (node (node (lf 42334217805837) (lf 10201194520) (lf 42334217805837) (lf 42334217805837)) (lf 11678343330) (lf 1712335) (lf 1810621)) (node (node (lf 117108257235077) (lf 116560312827956) (lf 117108257235077) (lf 117108257235077)) (lf 1387137825643986964) (lf 14564384969) (lf 3490073)) (node (node (lf 85837127663781805736280084) (lf 139651399532616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33538661785629) (lf 1843297) (lf 3547567)) (node (lf 15235080355) (lf 1614019) (lf 15638257833) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 10201653272) (lf 1089541) (lf 1089541)) (lf 98967120789636) (lf 98531217821735768159698950) (lf 1958097)) (node (node (lf 3288473609) (lf 117658213859356) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 5839151123) (lf 140204511707326)) (node (node (lf 84023517438318590189256710) (lf 12482797626) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388631) (lf 14832853147) (lf 3309863)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (lf 69823350956063) (lf 1859683) (lf 3260753))) (node (node (node (lf 7231862348606289805445) (lf 1597575) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 12101532530700077023240) (lf 13651140118577370775602)) (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 1531274456545656852) (lf 3457285)) (node (node (lf 10805780631) (lf 116561118134336) (lf 10805780631) (lf 10805780631)) (lf 1581209) (lf 15101305051) (lf 3244337)) (node (lf 53328528777233) (lf 140200551866543) (lf 61029942616103) (lf 3244383))) (node (node (node (lf 40134926016521) (lf 17046683655) (lf 40134926016521) (lf 40134926016521)) (lf 11879653543) (lf 1794255) (lf 2056315)) (node (node (lf 29138736029701) (lf 15033172012) (lf 29138736029701) (lf 29138736029701)) (lf 12148170915) (lf 122610110881991) (lf 3293455)) (node (node (lf 981871590655615122) (lf 1597540) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224218816401005428890) (lf 105784551419033653416149022) (lf 3522875)) (node (lf 7084274890716363292816) (lf 11806492703664705601568) (lf 1071984270166769830) (lf 3539301))) (node (node (node (lf 139271) (lf 123155503644696) (lf 139271) (lf 139271)) (lf 33538393350181) (lf 1712209) (lf 70927023792191)) (node (node (lf 117110136348821) (lf 126455917625396) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995733) (lf 14564368585) (lf 3277083)) (node (node (lf 8117414157133615939732) (lf 14362992726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107381) (lf 53332689952801) (lf 3211591)) (node (lf 29139809902627) (lf 1613893) (lf 15638012073) (lf 3359091))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391493) (lf 55530236715013) (lf 1957999)) (node (node (lf 1302673) (lf 10469343260) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 12396644407632502292496) (lf 69826975096895)) (node (node (lf 7822230218758660702340) (lf 13087719478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 30239992635415) (lf 14564270233) (lf 3522845)) (node (node (lf 4228128799) (lf 15435874383) (lf 4228128799) (lf 4228128799)) (lf 12685058205) (lf 12987084341976450695248) (lf 3457353))) (node (node (node (lf 4630618117) (lf 360455) (lf 4630618117) (lf 4630618117)) (lf 30239724216359) (lf 1646665) (lf 130857454665904)) (node (node (lf 9731940489) (lf 11274649640) (lf 9731940489) (lf 9731940489)) (lf 1450033) (lf 14430134419) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 116560715481146) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499317) (lf 1810525) (lf 3457321)) (node (node (lf 1318945) (lf 15435874404) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 6913024035) (lf 3473749))) (node (node (node (lf 581639) (lf 1695879) (lf 581639) (lf 581639)) (lf 22542605918217) (lf 8560262142083443769540) (lf 1859763)) (node (node (lf 14161240211) (lf 12080021548) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 990909030104334484) (lf 3383707)) (node (node (lf 32437673631771) (lf 139650862661696) (lf 32437673631771) (lf 32437673631771)) (lf 67624193450027) (lf 15101304989) (lf 3473717)) (node (lf 53330676293649) (lf 9371810785588483047582) (lf 108203214755541699262988326) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 98966247473176) (lf 110511187435657) (lf 110511187435657)) (lf 32438613270563) (lf 5436448781) (lf 8255135803)) (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 999917328870719638) (lf 3211543)) (node (node (lf 51129237069845) (lf 13422420040) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026781) (lf 140202833862815) (lf 3350935)) (node (lf 2886000675) (lf 12953559217) (lf 57731273269289) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 97926681115943859833552900) (lf 13503516619794991923246)) (node (node (lf 1433735) (lf 105563585773596) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 15101206673) (lf 115457138711704186634616894)) (node (node (lf 30238247673875) (lf 116560447045686) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579116744491030) (lf 6241869851) (lf 3359011)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (lf 35738356244527) (lf 12987084341976450596896) (lf 3195211))) (node (node (node (lf 10000343173) (lf 12214255623) (lf 10000343173) (lf 10000343173)) (lf 56628540137507) (lf 57729259986953) (lf 974899)) (node (node (lf 11879587985) (lf 105564391079976) (lf 11879587985) (lf 11879587985)) (lf 35737416605737) (lf 51132995624981) (lf 3260675)) (node (node (lf 18143619768329) (lf 126456320278586) (lf 18143619768329) (lf 18143619768329)) (lf 1499305) (lf 53332555767885) (lf 3309867)) (node (lf 35736342749209) (lf 96114251522628260181950494) (lf 57731139264581) (lf 3408215))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (lf 26940786647049) (lf 8560262142083443753096) (lf 8523800663)) (node (node (lf 46730922074131) (lf 548908) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 47834326425623) (lf 3326217)) (node (node (lf 10404368998033204142098) (lf 14227767363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178115550791936065562) (lf 53332690034775) (lf 3408183)) (node (lf 123705863954589) (lf 70922862583869) (lf 131407277777095) (lf 3539297))) (node (node (node (lf 1155085) (lf 10201096216) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 647239) (lf 17114816731)) (node (node (lf 117110136283283) (lf 109963242962996) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 123709622509769) (lf 3408153)) (node (node (lf 51129505521677) (lf 123158724870216) (lf 51129505521677) (lf 51129505521677)) (lf 35738221977645) (lf 8265145767599913156766) (lf 3473729)) (node (lf 11208532131) (lf 581699) (lf 15638257865) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 56630687899719) (lf 140203773452463)) (node (node (lf 1187857) (lf 10469629980) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 6107603027) (lf 140204578824415)) (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (lf 11437512784544503480342) (lf 14967087323) (lf 3522851)) (node (node (lf 10805829787) (lf 139652204838996) (lf 10805829787) (lf 10805829787)) (lf 35738356211743) (lf 1013431976714698912) (lf 3178833))) (node (node (node (lf 13221601413) (lf 12885426183) (lf 13221601413) (lf 13221601413)) (lf 88859811120685952419553286) (lf 12101532530700077023300) (lf 811091)) (node (node (lf 1812111379) (lf 11274936360) (lf 1812111379) (lf 1812111379)) (lf 11215841098488869093392) (lf 1531274456545771540) (lf 3350935)) (node (node (lf 1261025489527685128) (lf 109964048269376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1482921) (lf 12839366271999406604316) (lf 3457325)) (node (lf 35736342732825) (lf 140200686117039) (lf 1603336999258325028) (lf 3539287))) (node (node (node (lf 40134925950981) (lf 1106020) (lf 40134925950981) (lf 40134925950981)) (lf 10920940888539839889416) (lf 876611) (lf 7986667575)) (node (node (lf 15944596496389) (lf 1695788) (lf 15944596496389) (lf 15944596496389)) (lf 3959840803) (lf 12618104422856248672278) (lf 3211535)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029098) (lf 69825498701855) (lf 3522871)) (node (lf 123708011454621) (lf 70922862469153) (lf 1071984270166999238) (lf 3424613))) (node (node (node (lf 9887797112474236461060) (lf 13892780056) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12483674283) (lf 1695943) (lf 16779018428)) (node (node (lf 117110136316053) (lf 117659824472116) (lf 117110136316053) (lf 117110136316053)) (lf 11363464594523139899412) (lf 14564384921) (lf 3522841)) (node (node (lf 85837127663781805736230924) (lf 14227767375) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11658617006051033448476) (lf 53332690051153) (lf 3178821)) (node (lf 15235113123) (lf 1630403) (lf 1908937) (lf 3309935)))) (node (node (node (node (lf 872488965) (lf 10469212167) (lf 872488965) (lf 872488965)) (lf 98967322140804) (lf 127008023060679) (lf 1958065)) (node (node (lf 5435957257) (lf 123155772080156) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 14430150867) (lf 140204511576254)) (node (node (lf 84023517546408279781031942) (lf 13087752250) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819292327) (lf 14967070931) (lf 3326247)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 34638576148527) (lf 6913040483) (lf 3342673))) (node (node (node (lf 1105927) (lf 13422362631) (lf 1105927) (lf 1105927)) (lf 6715398561535624495238) (lf 12101532530700077006856) (lf 2056419)) (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (lf 12953460905) (lf 121510599237781) (lf 3482023)) (node (node (lf 10805780629) (lf 117660629778496) (lf 10805780629) (lf 10805780629)) (lf 1384601) (lf 14832853205) (lf 3309873)) (node (lf 53330676293661) (lf 140200551866527) (lf 57731273252903) (lf 3277151))) (node (node (node (lf 40134926082057) (lf 17046757502) (lf 40134926082057) (lf 40134926082057)) (lf 8560081976655523119240) (lf 1794243) (lf 8523833451)) (node (node (lf 46730922074117) (lf 819244) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 999917878962176198) (lf 3326223)) (node (node (lf 981886983952621714) (lf 15435874371) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227823600260169882) (lf 105785658223678075989245982) (lf 3277117)) (node (lf 8265006124671624773784) (lf 11806492703664705503264) (lf 1071983720075411622) (lf 3359079))) (node (node (node (lf 385055) (lf 10201366552) (lf 385055) (lf 385055)) (lf 11068316686594672508964) (lf 53331750395977) (lf 70927023726655)) (node (node (lf 117110136283269) (lf 139650057355316) (lf 117110136283269) (lf 117110136283269)) (lf 12685058213) (lf 14564368537) (lf 3326235)) (node (node (lf 8117414157133615939724) (lf 15033172047) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12685107357) (lf 70925010329633) (lf 3227975)) (node (lf 55528088969251) (lf 46734412161093) (lf 7449960547) (lf 3391859))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 55528357437477) (lf 55531042086981) (lf 69826438324327)) (node (node (lf 1433745) (lf 98966515908636) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 15101206729) (lf 69826438225983)) (node (node (lf 7822230220957885309060) (lf 109963377180726) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 34638307581975) (lf 8265118743802991411352) (lf 3490079)) (node (node (lf 2080595991) (lf 15436734566) (lf 2080595991) (lf 2080595991)) (lf 864795044787683484) (lf 12986944728738600452128) (lf 3490121))) (node (node (node (lf 2483200005) (lf 1105964) (lf 2483200005) (lf 2483200005)) (lf 56628003282983) (lf 44535120453701) (lf 1007735)) (node (node (lf 11879456909) (lf 98967321215016) (lf 11879456909) (lf 11879456909)) (lf 26941189365801) (lf 8043744303020015894674) (lf 3195139)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 12953510057) (lf 53332555817045) (lf 3506473)) (node (node (lf 18144022470681) (lf 17046683748) (lf 18144022470681) (lf 18144022470681)) (lf 69823216672815) (lf 106993846205060452603936802) (lf 3490133))) (node (node (node (lf 1122439) (lf 14227767303) (lf 1122439) (lf 1122439)) (lf 57727112241189) (lf 8560226109437932765320) (lf 1728691)) (node (node (lf 1220629) (lf 12214255660) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 990910679573102740) (lf 3178761)) (node (node (lf 32437539397651) (lf 13422362691) (lf 32437539397651) (lf 32437539397651)) (lf 94902964506261946789871642) (lf 14832803997) (lf 3506485)) (node (lf 87045020344130017658339344) (lf 1581121) (lf 108203214782563847118569510) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 100065759117336) (lf 110512261177481) (lf 110512261177481)) (lf 58826892337187) (lf 6241755205) (lf 2089211)) (node (node (lf 46732801122309) (lf 105565196386356) (lf 46732801122309) (lf 46732801122309)) (lf 12550824083) (lf 123709622509781) (lf 3227927)) (node (node (lf 51129237069837) (lf 13893173320) (lf 51129237069837) (lf 51129237069837)) (lf 33539064504365) (lf 140202699612375) (lf 3375425)) (node (lf 6644097059) (lf 12953559201) (lf 57731139051561) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 109964384813188) (lf 13503584176538449985582)) (node (node (lf 1695903) (lf 10469531676) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 1008921229322158224) (lf 115457138711704186097745982)) (node (node (lf 47830433718291) (lf 117659958689846) (lf 47830433718291) (lf 47830433718291)) (lf 11437512784544503578662) (lf 6376087579) (lf 3391779)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 12987084341976316379168) (lf 3244363))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 57729796874309) (lf 1007715)) (node (node (lf 14027071633) (lf 11274838056) (lf 14027071633) (lf 14027071633)) (lf 26941055115281) (lf 46734814781461) (lf 3285391)) (node (node (lf 18143619751945) (lf 139650460008506) (lf 18143619751945) (lf 18143619751945)) (lf 1499289) (lf 53332555767837) (lf 3375405)) (node (lf 53328528793625) (lf 106115691405495) (lf 1603338648727339076) (lf 3424599))) (node (node (node (lf 1122313) (lf 15033171975) (lf 1122313) (lf 1122313)) (lf 57727649128457) (lf 647245) (lf 8523800631)) (node (node (lf 29139004465171) (lf 1597484) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 52232641372183) (lf 3178765)) (node (node (lf 10404369013426501148690) (lf 14228676692) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 94905178124557991190806554) (lf 69825498701915) (lf 3424567)) (node (lf 123705863954585) (lf 70922862583857) (lf 131407143526567) (lf 3228003))) (node (node (node (lf 24740957921293) (lf 13087473688) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609451) (lf 778319) (lf 17114816699)) (node (node (lf 86321931657349) (lf 12080242740) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136125476) (lf 15101272279) (lf 3424537)) (node (node (lf 51131384602653) (lf 13422592072) (lf 51131384602653) (lf 51131384602653)) (lf 35738221977629) (lf 9371954918371161129118) (lf 3506497)) (node (lf 11476983971) (lf 680003) (lf 15638257833) (lf 3211631)))) (node (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (lf 98967322140834) (lf 98530627489893313900199942) (lf 1144045712428351662)) (node (node (lf 1140957193) (lf 13892812828) (lf 1140957193) (lf 1140957193)) (lf 12819243183) (lf 5704933395) (lf 140203773386943)) (node (node (lf 47832446984211) (lf 139650191573046) (lf 47832446984211) (lf 47832446984211)) (lf 12819292339) (lf 14832853203) (lf 3211559)) (node (node (lf 12819112095) (lf 123159664394326) (lf 12819112095) (lf 12819112095)) (lf 69823350956087) (lf 1013431976446263456) (lf 3211601))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 13221666949) (lf 13221666949)) (lf 88859811120685952352403462) (lf 12101424440460528091144) (lf 811059)) (node (node (lf 1812127763) (lf 13892911144) (lf 1812127763) (lf 1812127763)) (lf 11215908654132681342992) (lf 1531270608053633044) (lf 3391749)) (node (node (lf 1261025489527668744) (lf 12885549120) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1482905) (lf 12839352759550854397980) (lf 3522861)) (node (lf 53328528777241) (lf 140200686117023) (lf 1603338648727093284) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 15435874311) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 876635) (lf 1908953)) (node (node (lf 29139004497941) (lf 14227767340) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 12618104419007622332438) (lf 3244303)) (node (node (lf 120409073868947) (lf 15033983072) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029082) (lf 69825364451415) (lf 3359035)) (node (lf 123705863905425) (lf 11806208975238779502624) (lf 1071984270166999206) (lf 3457381))) (node (node (node (lf 9887797121270329483268) (lf 116558433779736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538393350187) (lf 1827023) (lf 2089087)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136010772) (lf 123709622493385) (lf 3195163)) (node (node (lf 103914654638229) (lf 14228774996) (lf 103914654638229) (lf 103914654638229)) (lf 106115557187741) (lf 70925010329693) (lf 3227973)) (node (lf 1351717) (lf 1728707) (lf 1908905) (lf 3342703)))) (node (node (node (node (lf 1409359877) (lf 10470088732) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 7896134315035445444742) (lf 16040927441)) (node (node (lf 5436088337) (lf 10469802012) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 14698586323) (lf 140203706269886)) (node (node (lf 118209782145171) (lf 109963645616186) (lf 118209782145171) (lf 118209782145171)) (lf 12819292311) (lf 14967070875) (lf 3375401)) (node (node (lf 12819095703) (lf 15033204832) (lf 12819095703) (lf 12819095703)) (lf 34638576148511) (lf 7181475939) (lf 3375445))) (node (node (node (lf 73735) (lf 13422878792) (lf 73735) (lf 73735)) (lf 8486285992611741450374) (lf 128106595147973) (lf 2056403)) (node (node (lf 12013707411) (lf 11275108392) (lf 12013707411) (lf 12013707411)) (lf 11879653521) (lf 990910679573217476) (lf 3514795)) (node (node (lf 14563877013) (lf 123158187999296) (lf 14563877013) (lf 14563877013)) (lf 864791196094234776) (lf 14832853149) (lf 3375413)) (node (lf 35736342700049) (lf 140200551833775) (lf 56631493189671) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 85772107743256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 14631420098) (lf 8523833435)) (node (node (lf 46732801155093) (lf 15435874348) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 999917878962176150) (lf 3490065)) (node (node (lf 1286173) (lf 15436636262) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 123710025195735) (lf 3211583)) (node (lf 8265006124671490523280) (lf 11806492703664571285536) (lf 1908841) (lf 3408231))) (node (node (node (lf 647215) (lf 126454038577176) (lf 647215) (lf 647215)) (lf 11068316686594672508940) (lf 53331750395921) (lf 70927023595583)) (node (node (lf 6641530511650192507012) (lf 102266795671606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685058197) (lf 15101272265) (lf 3391773)) (node (node (lf 8117414157133615890572) (lf 15034081376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138589) (lf 53332555735073) (lf 3342663)) (node (lf 29140078338083) (lf 55530505183301) (lf 7449960491) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p1724098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc392825296cb18d425785b2968b087c5a24b63892612d25b0c37711112d7e1088203117d2d761f983f508892d6e072885e96b30efc1e0809296af084443e4b5588f211cc3124b538c5612d25a8c49309ad2d3e316862b166d2d363088698969720cc0494b4987721a725a3c1090a96137a351c8070d4600123bbc8030eed2d161c4830e8d97200c3654b438c2217523d7c115036e13542c486b98d721eba5a0c9a90ca6245a59fc99d0caa245a59ecb3111f92cee27784de96731f7438f4b3785e227d425a4b35965e228a599c94516630db44704b2f86e223823c9c79308b12cb64ec83da9657037c5934b298b3a178c5688af70b612c9e09b8b258e820bc2591c2c906c20bc2590c2c7062527064b1898b13812c7e240843a963b0d8c4704b1b8f8e163a58cc49308022c5e25b8a4d0b5d2c562d185a5137d2c4e1c582cf07ae27645844b118c6212d2587c111021a2742586c20b14a92bd62008af496170bcc525c63909691c9652587249613045432a83108deb10542e246ef900a1bba361c6c30de91b5636a8080960f0b2410582ed160b1d0409b4b038be2196235ec6bd0e49289608a81b501b22892580c9d504b11c8e402872295ff03645724afd859e0e2c1148ad7145a095a4eac9d50e452bee1b28afa8f1f1e3c22c4afb836a0f6a4fbc7250ff21bc23d0c9f70f412be62db8af78fa61c8257ac59d0b5d2bce2bc813095e3070c0984aef81ca2bb62978ae695d716cc31a84b695d310045234ae7880212ea572c1b715c7017409b4ae181be12da515c66712c6262c515479186c60f62357c4590d5e1e4256fc225073a0c3a379c7cb0de52b761eb8adb93aa1bba56cc367059227ba4f9c1cf13e5077e2f881de95af194c114830e95ab177c2d785b70b3a084410588df0be62292569c04100860c4a568c5e30452094a567c2290bca0952563c53d158d2b362a084f9098d2b2e06f82f68f57203c3d5421d85be0ebc1ab4217842e002c10e4ac981020eb43b1c6d90fe61d8a563c49f09892b161c086749587158c34c4ac18abe128c26e480d901a203c39f4abf8c7a1a6a55ec66714bd2aee3338698912f225c448845e95730b0415d80928f17122c04946a58d4a1e2c22c4ab785920d841774ab58b3a16c2559c8090d4d077e20e8a590c8617620eec1dd010a077a558c09b01320f72557c49309a91a4606f82f10c7212da347c6910c4e1a3a556c66106912aae31686330d192aa63178633154f16cc552c9cd05dd1e8e40287a29547193c1d083109383270433a4aa186ce229254fc6350b691c0e3c684588d7f1afc3814a9d86da218a52ec36114b92a6e47f8367118d2a661dd83bd01252a5e2b1869c952b0d8c4624a578712295a549c0f11523151c24e84c0951f0df41ab4a8d8aa21a32545c36d11092a261b888c4950f0df433a4a858a0a2a0e2fa865895030db44524a7f8cce19d253ec54714f70e0c33a4501890e14042cc4a7986da0d844644a77876a0edc0494a75867a21c2539c9f5096d29c61b688d094df13cc25b849310f129b64fa82f494d729041ef47d78b661f5c35e874505ed1bfe40586fe94d30f7c533ca4105ed29962c885990332076a531c33510c9298627f865894bf184434d4a5d87160f5a52dc66f06b9296620e84e094af19ac1ab4a55858e0bca529c3b30d3529461f983f50891293e4e685b2949b1f5c3fc87a485730ae40494a4b8d7a1d12382c6c30e091cd63fc87348fa7202c3e94a498822112235cc6b90f8d291e24984b6948b18444404a438a5e12ea3a1c6e50def202437b473190161cc2399c743100a1cca509ca130f4128fe1b78a3f05da29064db8768947f0dbc1eb472b90121caa4f1c9e30dfd253e4a78018947b121c2254a3b909225dc0494a39890e16623eac733100a1f5248ec91d1066006251bc2bd0c4928d61c589da94671a24518ca0d0f8528be1898a2d93ae1c7a0cec19d02b528ae334845e9453150433a4a27855a2342362c4d50f561b143758130944b0c44511c1310e971d2c40786ea9443020422c86d510121e3250fc5eb0cb128762a184c0943713e450b4a198a8e19d250bc541098128563b787c98f961f22509c80b0f89284624e84e093ff27fc40647558d861d52507c52f037a1622506c80f1019282e33586489413066c0618122940f204c3a7c8050e9d28164098a03900a1eba500c49f0c9127fe40787668e931b0c3a449fd893a13724fdc61b0b2927e609987418e8227de40586ec93eb1e9c3a349f383ae024a3fdc7fb0c7527c604080630da6201c36346dd8efe1ad604086b50db927be10182ee93db084417749eb84160bba4f4c4f512d5279e0e183da8f4f1afc3d349e589de12d4249896a93c7202c3b449e1891a16524efc6530b3a081c11485b10b8627763e887dd901e1f724edc653055a08a41eb830f13b31d9c4ebc80f0e952756402876a93a705d40b98071028e05144e8c00501021a9c40486d48d570014354c6ab0d51273e2d889cd8e8a272e3fc87d693930b1c17849c78f520f5c3b8c6c30ee127161d983b9070d270e40587a0938314ec22f49bf800a116435488030f1d26f635c87429377123415f862493731d2c18849b790161d024dac1d3039a024a4d9c91f125624944d8c401096526be32a811509ad26b608c8553072a26ae26a863906211536294854d0b11) (ReplayFast.packedGroup 6 0x18e425a84b70a6614ac205878f040e098c13e4b91836a276c581892c8dc306d406c82ad07be1dac377813700ae014409887670eae275c16787ff120a2e4411081f904ca0c3c31486e0972319642f8898512ba2c3a5c7c0d90a5e163c25d846b07d62c3a5c2cb85110a222c44182ad059e0d8c1c583d90ece275c56b8b8d943e22825c2cb8517170d941b888c8970b2e1445288a7115622d441088af11662184167838b15f603640da87670ed21dac4eb875713861bbc5848131026e22ec084805300b2144c0f082650f662ab416e84a51456138432484210b961962289c10d01b20b3c3598b0f04c20d1c1a485130c62198c25a85330f252e164b18b5d81b206d452dca5b0716232448f82ad00ba0f7c56d813694b70f6c3b387690ed6275c3ab86ef026204dc028805d00ae251c4b288d1123e24141678b0f044207e4132830f146b18a436d496390c621a415682cf07160f643b389d715ae254e50f887e9293249447988771172243444c88d71292254c4afc36b12ea25341c58afb036a0ab43b3876b0ede2c4c4eb87570dde1c8c4c6890509e613bc4b4898f00ba2b9409a80d50146253c58740a380de1204051495b8212087c0ef4957840e09624a4c8d7113222e443b894912a70ccc49d494986d60b3c1c58afb036a0ab43b3876b0ede276c4eb87570dde1c8c4c9890512920174467894f844207e41284949960625a2499c64f061d233e4ba894d00ba04dc09a88cf01aa2c3a482c2cf044a0984475c30f0c4e0d22467c06f014611ec2408599131d22c645a88af13a122464aa897d109e2742437c48d0b312146163880905e221264db874c908b19c4291483f85be0ee452d483b85960b3435548058ce220141ab480f8cde0d52405c8830416227a404c2c70621201e163830e900b055c22e4803802a1fe2400c3f309891ffe1678a348ffb19545c2401990a200623f9c81b0fe51fc641787f08fdb20dc3f647eb90561faa3fcc849129d1fa642687e88fc321643f047cf903e1f3a3e5c8550f951efe42e87be8f67208c3d9479b904e1e6a3b2c83f0ec9117e422845e87eb01341fa442388ea108a20fc475083d108623a8420883711b420d441988da106220bc46d082d106e1f6841a88330fb420c441787da105a22fc83b08bd005e00b845e801b003422f4015802a117a00cc95700311fce43780188fe3241400c47ed926600623f5c8eb00311fa64a980188fc3257c00c47cf912200623e5c95b00311efe4b180188f6722c400c479b919e00623b2c9490031117622e801887eb0fd400c43f787ee00621f9c3f300310fe61fc80188d671d94359471d8eca1c7237ec7650df91b363b286cc81031efc04040058f7e0012356c7f30d591e1e3f987f08f0b1fcc3cd45a79006169a38cc8030e311b9e40186e68efb200c3be470390121c0a353c8090d4d1b4640486d08d83201c3604773900e1fb20f5c77303d5064e3b9819280571dcc01547298ee61ca239bc7730e6d1b8640286e08e13202c38446db90161b6a358c80b0d611d6640587588daf1f2c36b46d38f961b4a051c7cb01451c563e587b28e271f2c3c347078ff21c1a36fc7f90dbd1ade3fc86b68e231fe43f0470f8ff21e12301c80f0c051b8e40786e28173203c05c463b8ffe18ea386c8010c751c263fe863a8c071fa430147078fd6180a2d3c7cf0b4d07ae38a81ea8dc71c340f546e18e2207aa36fc71303d51b6e38781ea83271c240c946d78e0e064a05cc6e101711b4e37180b881471b7c05140818db60202360c6d301011aee36b808080571b0401546b78d7600aa358c6b70055001635880048d5b1ab400246b38d6600124e9c36b13a52c565aa8b5c961f01045874a6f8a0a29ba4d6c6551359279627f89e488b311c422c4a5187e22c5251ac363146929265288a4893bf178c4ef49f1807e27c20efc4f303bd2a8e1678aa2846f010c11b4231808608c2119c043046508d602182348b4f0fc42d3460f88e2183a241c46b0905102e1f5840a8c1b11c4306455d88de15722adc46f0ab510361f5840c80c700fc0314061807e018202fc03f00bd106e022841a8833011420c4417808a105a242c46b09090476020811c8237010408d406b808e01aa034c04700d1123e239848e824b012409241238092048a11fc04b047d08f6025823c8adf11dc2b744a787ee129a207c3f3081d16ae1fc85aa8ae311dc2b8456d88ee15b2211c3f50845107e1fa841e8c2f11e430b442187ea108214ec29d04e528260248a08971316742e14b878ac6164a5c2c493022a135236cc6d901012ace0028ab30dc92e0e08a89268d4f1a9c0024b81880210e25bfc22904a92df608484e096f718142e1475b8ee61d6a5bcc73f0eaf203c3ab47fb901e1fea5bbc0d313a11e360a686a9800a1aa437c445988b218343c688090fdd146628c85150d39292e52582f09697248c5a54b6b90c2082c43e415186ee05445b542bb96ca12ca0a8c66f07620ddc15d8ab902a20d4c1ab82e504e51c2e385808096eb161421384d0838f02040e3870b8da6201c38549b9901e26e255fc47708e6165a3b1c21f061d0eae1d5876301011b663f986d886b3184455f8b4286a70d64320835296e7082c46e4b71858e2b5a5b7c5190a360d5a5b6c929125e15444934b5d96ba117a208c3f308212dae1d883e896d317b4308862496cf)) (q (ReplayFast.packedGroup 6 0x19d43348b5292932f144a48862978b0f1c1818bc5179b0e1419f482787160d8c48282cf15ae193c3308aa30d161a340868111104d2f161c586750c7a196c3348a2b178a275c3b387911797005400b879a978b193c1c582cf15ae2a8c187810d0222087c1128bc511be2f1e2f585d9002a005c1fa4bc58f221d9c3ab8a0d0d16209c3464bc390c621a44a4c865059e0e2c1c28948977f05343a1811a929319d432d887d040e25224adcb09061e0c444ad8926904f19840af8363104e2ab42878269029a1bec3c3860c92930ab41b1882707b2050c3b4817d0e6201b41414827855a0d8c1ec834b0eb21da23c8c2ad0f21207e1818949045623ac4138833103e206c1c587bb0dc22d725dec3a10c9e0b3c5518bbb8f5e0c3a5dbc017002a1fca5a9c017002a247252cc41d026e04c40278109089229641fd8491096d253e06c81370262014402b894f0a5e163c25d846b07d61ebc5a9830e929f25544be89a30f5e24ca401c017100508ae4a4822b129e229c45588a911062f0c5cbc86101b20b3c1c581b515f61d9c3b4876b0ede275c4e186ef0f922c2409b88bb09e613bc45988bd0a5e163c21884ba929f08ac4a4894f118a218c4638bbf169b221406c88c911d60e2c5ae8afb09fe13cc3b588db11b21bbc08a8af0929f08ac4a4894f11c6219c47f8889178e0dae1b580d9055a06d41ef87690ed6270c377813700ba241c27f84f31222243c2978b62929f08ac4a4894f10d2219442f8bbb0d630e2c167836b055a0f643b389d715ae21fc3b787c90d6213fc279887b10f214bc0de85890a9615445a646b187160b3c1b582ad07b21d9c4eb8ad70eae24143b787c90ed21cc45068873103221b44388b9710f613bc43c865506220c3c08c811704421ac43558bb70d751ac607180710806015410286b0976f01bc141820710f92eb650686610d1618142ee859b0ff52e5e43f838b06d621b429781bd0b1e162423e854b172e2d364408a2b16992e5e167864f0cc22ab4345854f04d211624a7c9490f7610ba3d7c225175910be5d18bb717460b3c5d2842f09fe13cc4a78bbd022a124c32a80d9172e14bc0db87af0262152c2a886eb1456275c33a8b0907020e2434e88fc977b0454249865501b220d44988937127e14bc0db87af0262152c2a88bb3145625145cfc3890d3910be06c842f178a2e7c08a82cf175204cc51586eb0cea275c3d5838116121ff45de88fc978b0454167893500ba2ea40998a2b128a1bac4eb87ab17832c243fe8bbd8712152c34e442f929e13bc5cb8a35173e06dc29780d9026e1bac37686f10dde275c3ab86ff13861af43e38175097616242c7806f07d611bc19988ed105210ba51ac1b70a5e036441a8931126e24d402e8ae50dd61bb437886ef13ae1d5c37f89c30d7a1f1c0ba84bb0b1e01bc217c42f1736274c1ce8904929f24f419988f48f770ab447587bb09fe13cc4a7888b113a226c0e18b12929f0ab406c81b507be1d9c3b4876b0ede1d5c4e186ef0f9204dc098805100ae0454493895112f2265c167838b0a262ebc11081f904ca28d23ddc2ad11d62d74445881d112a223c44982cf071601741ec87670ed61dbc4eb8757141a1bbc39187c91612241444d84ef113a070c52d8135019a03740888bb9129e15760888b0f0d5612043dd858f0b1a149c2ae4bb9859e193c3308aad06961a34132850f0f1908ae4a4822b177a2f045e28bb91793238c5e3c33312012e565418b94978b229c5e1c33311592f064628bbf8666232a5dccbb917692ef64328bbb866621aa5dccba3176f0dac5d24bb595062e9a5d9c2cf0dd61bb44eb87570dfe0c3c4828175044201bc4e94bb18742193c0278bb113ae2ebc5514bb18f3e1f0c25d858f07f611ec2264baf80ae014416789d70eae0c3c4828bad84422c3a5d5c20715692e162ef825704522e125d4c1330e962a8a5d3cba303162e96443833311192e8e48c8ba1866623925cec7530e2a135a0c5c0d9031604545ce86eb02662e7e02e8b94973b045416789d70f562c2455187fd071228ac2a5869d11fa0ccc4a24b1b8dde2c6a0c5c659031606dc5cc8b9683172e5402e86590bbe036409b86eb0dda1bc437789d70eae1bfc4e186bd0f8e2e645cb852f0b1e162457384bb02e612040c583eb0806051c0a58b9b0a262a8c2ae87bb10a61aaa289c0d90a5e12ec1f5858f08d601045c7839d0a252e6e11081f904a92e663108598972f23dc199893e972b24d419988ec8dbb11b436e841a84572524475822b118e22a44338889055a2e4e0da83df0ed61bbc06c813700ba2a0c483422b91d608aa5c5c6590be2237a5c2c5df0be2096410389a491d72e2c4428363111508ae5c2822b110a222c44182ad059e0e2c1ec876713ae2b5c58188a0845710945c988a5115622d441088af10c20b3c1c58afb01b206d43b387690ed6275c3ab86ff13861f4c3778131026e04445ca8b970a2627c4132822b11d52e5e01080230cb2177c57588be972b01bc0ba852f147222f25c9c96304c62324167838b15f61d9c4eb8ad71723287c46f426381b206d415683df0ed61bbc098813700ae0144391826307160e4c183891b12422c3c0fc86590bbe094a131c0d9036a0ab41ef876b0dde04c409b805700a200fc3b489c30e621b8413182d11721098e490891b021a0ab406c8425161e1aac35187751722) (ReplayFast.packedGroup 6 0x267452f899a8a2728ac4d1869b133e181430889df13410d0e10182cf103e1d1c3e487a70d7e1bcc39f875701be06dc2978b2b026205cc25a805100ae0c1c28983430c6a1b8a176c3831456228c34d889f02ce18144ef416d8926045425a816d026102e624b810d017106ae47088850d3a152c3fe88d9152e236c0bdc1b70a5e16220b0c2cf16ba05ec515867502c2265446b820305da1d3456b895f13250586515867507060d7c16780df103e1cfc3a3874513ae1d5c37987a70e6a2c2456b8579040624140b381ab172a0584313863110a2201c25b822107d62e945d6c2af174f01bc1414ba5822204345d2807111222c3c277897882c31cd41a58349028a051c1328161055e09e45d2cba509de13fc4a88979109625ac35d805d0d561ade20186b6974b22444cb80510d6e100c279896c972b19645cc8a59943e26824a7cb9911210586141806f00e205820d5c81f0e8e1f243d380df036e14bc5958589096a00fc23783ef0355059e451895f114105860b08167028a051c571889113ca1ef65cc86588af32c2447088d9110a15e446d878789de2e1a2bccad711be2c2446c8aff036e234427985f114b105ee167864f0cc215e446b820305da1d34376881116122b5c55188070d1a1a2c4c689930212087c2a5860503be25a40bd86750706226406b8ae5131e13bc2c9417b8c7a05ea176c8d706ce25dc17589b70eb20bb401880d7113115e6330864f059e037c5c5873f0e8e275c3ab8a0d0de61e9c3e48b0915ae2a8c403868d0d16042410f878711b2237c0ef8a1f11a213bc57188db0af22b9c46e47878c9e201c1128aa3022204341678ad71612198433b8367155a0d2c134860d0f0e143c3de86fb0ab6253c0a64b8591aa2e124a7c573036e253a5c5c0df15b22dcc1794b85801a2f2a5c0c0150f952d761758a3586060cfa217c4970969062e51a83a1145619d41af818b06660e0c479842f1189062e515867506be24ec46588e7070a062c5d24a35946a0ccc47988c516ba28ac33a835f070610be443818b885e2a0c0c54b5d866623144798b5d11ee2d341af8383110e10bc2cc848703152d763278333118a23cc47788e910522d341af8383110e10bc5d380d9036e14bc2fa8bb3176204da5a6c8f10cea19a4522c017002a00343f54a359276232c4738a35145619d41af8385085e2ed251aca35127e24ec1678661148a2c2456b893d0f76250a522c64f11961d343a787d310261a342a5859309fe24d44a082070802179c2db4a3591ce232c49d8a45145619d41af8385174a10bc5418a34948b232c473893b148a24e4167864f0cc22d3456b830f1286087c50f842f070a19d431e8669001a2f1a5a6c64f11ce24e449d87530e9e1bcc409868d0aa22d3457f8ae3111a031c1c286750c8219a41808017001a08625a6c93d172a296e2798934948b24e40db888d070a19d433489d3802e005400687ec92c71ca43c44949940e1a2a0bec86b0666218c0be838907422204515869b0c0a184443f89df10f905f6432886306ce0b3c43b89ef0e7e1d5c4eb887510e62064436881b15ae241443f803110be03940be81ab0a5e25220d5c7470d7e1cfc3ab817302ea05140a5806f00e61ad44e9879304ca198c1a4417d90c60d9c16789ef0e7e275c5068ad710fe05f440d81ab129321ec50f85eb09de13fc43c841f0caa124c403821f175a29142ed41ab8e7e275c1678ad710fe1d5c4318905141a21cc40c81bb03561b643748949110228ac4afc61107c21a6a4a4c2cf0c9e1984551868d069615440a3811a82fb19d431e865b1456193c34588070c0a087c0bdc5eb0bad00c61c186750cb619a41a5814302f605f40188015020900ce01982c71292249443480df14f2232440f82ad04061cfc4db8a690f561da40e183d912520e241cb892f14561a7454b854b0ffa249a4a4c2c706c20e2c4678949103e27bc46b494987161cfc4db89d70ed22c2456b879107b6236446f81c30f76236a467c36110c61e44413c769136e27ba40fc0df05e11eee2778a1e8dc317c4358c4f30cb1157631e869884c71984345834f051e17fc04087f50c1905fe38786f082bb179c5c04005800a1cb4136403382ba098c0bf803311c905fe5e1855d118a00ce1c280f702fe00cc18086410ce915761e38303179a0e2c3c88767141a1d5c4eb8675104e28aa131c8eb0aba222c464892510d206d43dd80d904c6296a2aec8eb02ba006c2ae886310ee217c35889628abb0e2c16788eb0aba221446b81b515f62d3406c876714b6275c56b8b8a8abb15743dd895f113115764a4838b059e1e443b389d715ae23ac32c8b990aba17c44c986e1114115761c587910ece1d5c47589d7059e2b5c2ae8627069209945ae8b8c8abb207c0e1838b0f221d9c3ab88eb13ae24141678b090ede1f243b586ef15a60c3c1888221021a2d744678895111e1574449494987161e443b38a0d0eae275c16788eb0c9e19845568aa315a61a2c132810d022211c44a48b850f76257a5c2c38b059e1e443b389d715ae1dac39182ad11d619645ae85f1170a25745d74b5d836a0e2c3c887670eae23ac4eb89050ed61bbc3b78b5d119d25264478bb8919f0ab444c88cf12d1207e475898f16ba22720aec81f12920224047845b11e201e41c2817f02fa03a40ae494992922f144724b6d92b62db45554bc5870a))) (q (q (ReplayFast.packedGroup 6 0x125429584b4854f080c565874513961cd43a387a70de6037c41a8931126e24644a081610cb22f7c27f84f3127e24f40c5849317722b8425a8409080e149c35282a70b5a16c42cf85a10f1e1e4c35586b5021e06bc09845ad854e062c1648203049e092c2d68b07026606bc08786bb0d56099436f46a5850609f403a82690d4a1b3a5fac7a7139605825f3c9a117ce266a54dc21f02120c8a369cbe906ce2a6c19489188217037c164826504c209a43c787930d561ad424b814702161b4a5f4c8cb0652231a5efc9350652241a4e9c93913a51ef606f87bd14f22dcc56587470e8a1e9c4e58bdf055a23742fa816111a12f7e53c80df16e62b2c4db87690e8a1af42ef8bdf04b2094c1ec81c3035a06fc0da805d07120a445f4839117e317d448f4be996e62b2c3a286bd0bbe096402e8a2b0bea2dcc56587450e6a1af43a387a712e62fc454b8be897e72b2c3a08ae297cb2c8c1c88be48f7b037c3de82b3055a0aac53c88c916e6237446688d3104a0b2459187470e8a196437987a71396058446884ff09e6236c46c81c316562bc4028824f0226043c36a86a70b4216c25f3c49317711ef606f8bdf038606b40df81b50f7a24ac494820b0cb229e427f8acb123e1d1402e85e714bf1af412c47bd81be2c8c1b087470e8a26dc3d386bd0e6a1da41ec838907220e345158b730cb21ef427f84f3109e25f446d89970daa0a0c2498be68f7b2fc43de8b7317d2017452f825896e7080c5b94a5f8bca179c4d28a5f134d2fc646d899f12da080c02e85e704b12fbe3a387a715c12fb6020803f02652f7e5358bde97d71c9412c4be9907a25ac4b288d10daa124c101828317cf1b44570802508d201d2535cb2306c229aa5f2ca4107b5048609084e097c71df441d841705e617045f0c7110e892f7e53c88c917af080c534476d87320e6c35d436b8066233c1b588e511c61db45e6c32911cd1db65a6835f179a23d4249876d0bbe17d42f588ed11f223ec02e84010b3a194420a84390f021e243c187ab0fba1dc44e187d309ae171425b85b30252090c1ef476d91ea2d341af88f111de23a4415865911f2231415682070eda109427f88f703860f7c3b387690ede283439887d30f922f4447e8a2b04fa2914134850917ae18445d288fa97af1a6434d854b16b216242c680950a5a120c35287948edb23d424988e9105223b4283805d0bce10042b982590e421c9c35e89c30fa61c4c3b684b7096616cc21e83df019a037423185a1013e1214359879c979b2d341af8bd70bbe17d447688f900ba2f325ebcb4d06be196427988ed00ba23e42f38bcd918a0ab41038b0117992f2606c852f17ae2bfa1b5c36b064a2f225eec4390b661f4c3c1436b919e0c941b54bdb8fb616ca5ecc36317092f5e37689c315cd2e4e491894e86d723fc5ea835f070a231c44482ad06d62e4a5eac67517a719a45e34bd18cc20e444af4a4591e229125e7c2070b612f361ef83d903860e241c888f711fa28ac54b4bcb838606d444e4bc79216005c00680150fe12f162498af109aa2f0e3d586ea9777270c25d4121824215bc26e4bb981b214bc25a4bb580ba24d25d9c66112bd2ec64cc820711b10c862ec832109c12ebe4af890e96770fec2d948cf90d2219c59d887d16d62e5455b87451396233c43f8ba58bc62ad2467c2c9119e0e241c888811456297a5d1c0d301ce26fa5cac32910d52dde20085b296bb149c296879296a707140fd820916ed2cee4338af3864a2192546c20710c5257e3268a8c873b045432a82cf0e7e1d1c4eb87ab0de62c2418984d702660e7c1ce822900ba015c4adc6bb0efa1062482c6530452178c311417b822a124c39f87470f561bcc3d3817a8d6f08a4311c59d0b8906ce1458b0e82f71ff457984b482c3179c2008aea806700cc0b08919124a21a45d188c9058e037c10182f30e7e1d1c3a289d70f561bcc35f87a70f921af439a81b30712188c4978a2b0d3a19d42a583830ffa222c493878702f624a2311c8c9124220c432783a9074e188c1af838311161adc4828928929f00345a949058c4e249c3dec4ef0f791ade0c581b70a5e1b64098858902e61bec086854f029d188e1c4867507d218f415286b70626087c114892d0c4618742eb46b7822a0c1c493825104a601742ef86b1123d15e62f885d68367232410182c701be0bcc3a287350e8e1c4c379873f141a275c490891b1612249c0d9892f145619d41af838311162eb43c38929036e14bc5958131169e01445dd41b395ae24b458489271192248448d864f06220c3c4ad8109043e0894110891f00ba2b8c2bc86750706222c0d98b0f00e21ada2bcc63d0c7e196c346868b0a9618142728b3b0bae104c49485df0af610ea289c84905e50d0e04086d90e5a1bec13682ed829a0d3a0d5c54f0aaa28820c5c057038204da0bec1370262015c5874161806605f40c5816107120e8451581ab132a235c34d86050c2226444ef899283570e84515867506be0e741cf838905d60b3c06f881f0e7e1d1c3a289d70f561bcc3d387c90e6a28d41c181ab04060bb41a18627145619d417685790a25189e32a811502da0c4c0998249050515e6515867506be1cd45d689d7059e15e432982290626189c13285a50dc5189e35e89050cb2189c2ef805104a9241627789511749189e086894f0cb115e65158b9509de) (ReplayFast.packedGroup 6 0x32560e18b2a992713a44fe42a1853e0a8434d42998802179c5738a4d0b6d07be14c81ee9923036c64281370dda26dc4e182f300522b82647c21505e532160108023190932365848c5d0ff907be0f7827285730afc15c4c8b8cb217ac2fa842093cf1a844f34c8986de0e5c4284c87858e0e5c1884691936e270c34845ad841616b431b8635190b29cc17946d1822a04c203bc17302ea062403b86d10da916b610585ac889b121c2264c838e221d42640c4bf18ff130401b840e83e307c411e4c7d80a2035409b4c7b8226043c4e84c7985a20b4c3534c77840e2ca263ac6530bca31d431b863515ae31742684c758ca608a42e287e50fc61d5438a8ad70c721342639c56313f931c632982290b861814610830e98df1bbc3e34c6d8c0a1702635c9ef04061d1435e8ace98d312ec3de83fd1441081602e85e50ca608a45678b9b0626095c10282af161d319e2ec85d5054208f2632c4ef0cb1318e25b87a10265318624384ff0b31317e06c81b515c5317638a8752946728cc2c245fd8bfa1fea0d3c145034e05ca5d9c3a1059e2ecc5038b0898b70e2434f4c59892e12da62bc59f179d060e0c1818f0b113156149828b04a5314e145845898a3167c2d742ed8bfe0bb256fc2cf15bd0e7e1678111073d313e31a85c4989b1e3c2d086aa98970aac1cc83d898931cac36a4c478fa6270c204820d15d5311608e813498870b3c56b4c418e7a0ada304c6090d1530fe15981bf07bd0dfe0d7811102690d3e1bf888483d31fec0f4834e987b0b743f84c3b87de0fac2594c3995a620b260dc5a1183530de5f688cf14412ad63b88ab507b530d6251864883f307e411082528f5f0c3c3d78310986706fc35d4a9b953604d2618c051041a09623c9c6310cc61994559879295372a6c12b439f873e0c421b5c97706d530be33a8bb78cd221d40068bb6985b19a44a74c2b8cd2274a614c6691703260c00b800d1701309e60488c4984b19a45224c238592207a610c3890d35307e1d483a70da9307610188c8983707f42d84c19855a232260bc057037e04da5dbc8750cd22eda60ac1f704a5304e3b88c0910c530461b28c0f837a0f6a285c50b096a303655986ae9817094c010825698130e443c84c0780da0b3c4814c058a4e1622601c041007e04d2600c38117ff0e144464bfd8906163a5fdc46308c212ea5fcc38511091e662c684830f322e5e2d8877708152e3e1fb83f90c912e1e235846f0b192ace25a8467096d1abe35787b70a692a8656b8262919f0fbc1f584b68a17125428584b48eeb037c59146d38926125c344cab302390bf636086d50eea1a9c24b84b5096e119c205422b88e211bc344406d87de0fc43fd40338cc2155436940318066208c45588611172233c45482cf00620e2c5c788c3145619d41af8aa105d60e141158883172e06d406c8afb0ece1da43b582fd05fe275c37f89c30dde2c2409b88bb009e00ec2978b87117900ee0ba84bb00da0fec01d4b8f91520e2c16788610c9e19845508bf9172e2bec3b3876913ae28344e18aa316121a3408488bb0a962e3a5fcc883070a19d45bcc66914d722dc5354aa1878e0cfa018c8ab1172233c45482cf10c222b419988a70062037c4618a2b0cea0d7c1c182f111061cfc3a389d70f561bcc3d387c9178222ec3c388bd036e14bc5dc8b2b0262163c25d858909220424218854b09be13cc45940318cc20e8432788b9059e218445380df0062220c1b482f110a21cfc3a38109022a275c3ab8a0d0f4e22ec1878aad0d1a1a2c14981e50a962a845bc8b8f89be164c2488bb911792de608a88bb01be0bc43a387c90f4e13bc2798b27117a22cc0298059171d2a860db8bf90b2622f2018c8611172229c06f88b715420bc45bc803097f30e843278369036e214445e811509de22ea5fbcaa30e962bc25fac0df17cb0d845f248cf9156233c19288a697bf12dc25d8493117613bc29788bc9717272c2d74ab586c62292467c8b910c2037c19488ad16461d144e588cf11662ad450f86591182177c57a88be956b22e443080df119e22cc59187470f4e2ad445e84ef1176124c25b8401117d2ad643088b901be2c8c4db876906c222dc2b981c30a0e2f941ed88c314560e2434e856714d7003400b80150f65233e06f8b23136e1da43a387a70de60d8416488b5084a17d432c84f309fe22ec45e849303862bc425b8a6b16560f6c089802301360e344f848038706220a3dec4950a4e12d2369c3a50d19042e2038a20806700cc085890d064a1b4c194893a8da7249447982c910ee0d844c886d304161b7e52082ee8da725dc46b82ad0f220f7c1c48391038628ac4ca898f0d3a15841b5c00d10050d361c88afa854f0e1433a410b8066233c1b587bd02160a9c5b985df01be0d342fa85eb123e24ac49684010b3a16b62d987db0fb21d243d382f30c722b821a6c5f505922e2c3a3874513961e9c06f834d02c20ca4489434d8bbe25bc2f58ab512e10a9e06f891911962b6410185f50e8e1d1449a8bf51281042e06f8be90da6080c565873f0e8e1d143ab87a70e6a272c1538329120620b448488ff12262f540b0838317be22242d68bad00e61b7c2d885b70c5e167c2d084070f1e102416486ab0216051c1a646df8bc6093c48a8a1f09fe2c1c0db891080e7080c56587450e6a1d1c5d6828304fa01cc038810a8b5b)) (q (ReplayFast.packedGroup 6 0x7b449489b310d2070c4188921115605f4181832511ca332c5b68833123e17d43588659124e13ec49280df1256082c4648acb055a1d1c3a289bd0de61cd43b58af1182e09f41eb8113051a2b22419cb6d145624bc0be832511ca22ac4198425183224b45d2861918592e966658107123207b449489b310d2070c32c8ba509d2249460e8bf2974b17944938651082a30b43028ba512561f442ce87dd0b8130b66658107123207b449489b310d2070c34d8389174a1f6c4648771055a0f5a60cc5eb143e184434d8699063a176c26d841e96db05f419288e5115630b44968b6d12552fce06f8bf296db287c083891903da24a43508ccb136621a40e1820b1832247c27d892501be2db45344c198416041c48c81ed12521a8466589b310d2070c02e85e718322c02616c17d064a239461688aa998317d43584cad81ae2b92616c107123207b449486a1199626cc43481c316da0f7c3b487d3174b24ac5bdc20b17492db60838c191231246e35089e70ece1eac50681f989aa18c44af417d915624ac47f8107123205f42f58cc1125905f6491817d185a0d7c0838919124619d44a7853f11d505f649588ff020e24640f68929136621a40e18923129e232433482ad040e2ca4496817d125e184434d86990712068c2a5856707ae0f0c49387670542195408a87ab0bb6104c26c417d92520e5c4f387670ed21dac4eb8a0d0fa61bbc39182ad040e2ca449689290386246c49086770d42193c0be85e7123e1ac45b6417d840e094c0fc8c310b620964112817d0c6e04ac18849b393662a1448f49b383da24a4418891b124210945bd892d143e13d427e833d066e0cbc49389251156239447f849319960b1c32a892b0bce10044f5820b15521cfc3a387450ff61e9c4e585a10b3e26cc0b08ba38a4e14b45d14b7b99a2249464f835f020e246419e8337065e22ac47288ff0bca194c114892b0b3a32b44f58389072e1cfc4978a2b0fba2dec34d4cd1925616742f08401067a0cdc19788ab11ca23fc665820b149e27aa5f8c5e10b3a2fc2667c2c701be05ec40f4ccd882a1702665c10714f2246250aca1507b933262a586989987102c65fc6b30ef132f60de80e507be32ee52082f093d70b1c4f54cb189f62c0a5d5c9c309690e060e183dc820f0e040838927067621a45d585df0bee17d42f588ab1256247c496805d082a327c492849308020ca421c88ff0f021eac4d74c9f9246327c65f4381867621a45d581ed12520d7c1c0838311ca222c46480d70bee17d44558b5f123e0bdc3a08ae497e31eb43d887d30e1e1c442d98439048a17125d0c6190d312a463028698820f041c19d8868820f2eac5488cb08207040c004810695232a4419488fe95232e845f880c701ae037c445892509d22a425f8cbab17e207b44948bab0bd624b42ef891b124232ec16382290ca60174661873f0e8e1d144eb86f30d7a2b5c0c58acf04ae07ec1048289161d2eae19988e50cb20cec19c8869115632f449384f309d2247c5d58924997b0ce4455833b10d2196419988e5065223fc49181151992249427d891f00ba332c65e80d711160e0c65f4ccb82661bb44db8cba999307b406f892902f632ea663c20b0b653316274865899870c4c3a58132997b13f42a3886901ae222a65cc493096a189e26889c30f5917c606f817b161907b649581ed0666239419c88ab197a2324101838311160d7c65c8925067621a419488ff19861d144e587350e8e1e9c379873f13ae0b1c06f85f118ca189c4934cc381be32ee586892a997332e427c865903da150433a83e71731286e424831283db286c0f6892517df13e432c41ed9436196428184ff10d2247c0f688ff065a0c9445588e5175724ac2d6c5e7080216b20f6ca1b175624b432c84ff123e140c4348c65124e124c48c83030caa04544958bef080232ec497839703da23944048ae10f4e1d4a0f6cc651066196427f841f123e140c434892709260cd4455805d18c6031c06c888b0a8a19d431e86410bb2319c0f683009977248c3338cba9757286c6328927198613fc48f892b0bc22eaa65dccbb0ce9330e50d8658998332d44644cb781be214265ac2ad18ed2eae2ce84931756100429285af149b29342594bab882a1944249859d08022c642d787d10fb21eac38984d709a210d421c854b08f604ac2c8850310d1286e65e835f143624944958919119217c43ed87491756239419a8325115623fc10382ad165217ac4964bab84220bbc5658cb48be323242ef8cb70802247c2fd85f111562eac4964cbd997a248c65fcc2d0ce932de46485df196d32f64918cbb8a76253a65bc5b715aa081c47283351155286e2a08cb90cea248c65b82ff143532e64918c2c996f150432b83871732248c0bb8a1b9436127c4a745ad81be16b265ac869058e0cbc47f4cb3833215c2658c5f7115532be3d08130995b0cf419b88ab11ca082c11482c7061e21241774cab8ff61cfa5f7c40109262fbc44580d9036a291c3d486c318be04c44558115065a23fa5f7c35f070a2394464821117dd26ce24984a913652fbe5f78aca993f248c64f4ca98cce1922653c1b7026131d620a8c7493b32b5c4ec83dc994b1c543f14ca38ed60f5a650c5e700ba27de12c89f70269327e29e894e98db31b434c4c9d93aa095a580cb0107bd326e1ca8c9983620f6a64bc9f505e1) (q (ReplayFast.packedGroup 6 0x17126d3c52f01ca124c59b4da58cb217dc19f484582aa2112285c8cf0a15246e326891a9b3701646cd46d387de1b4a05cc0cd0171055e0078156942f127450b4b938cde19b45c94da3809601342ed4c6988ea11e42ed42fd919e0bf225cc4b918d101ce1b980728a1711bc2854c4f8caa313a6b4cc011ad1348e5c38d2299b3179466c491b8aa2246a65ec36f197931ae1638c6a82db03640b64cf3807e33ca6b9c3eb1ae535be3268d6e935719544d54d038086340a0bec65502f9343e3298d0e98f7010463d4c898c9e32220d5c46f035520c6328883099af0dbc66b46d380821b4a6d0c2410061028e0dd80a2916320844584cf18bea33c2645c04d191502e616980b882af19c40ab4af58bc22bd25e8c6a117a11b7602286dc869f0d3c46242dd85b20b72367c04d0d9d108e0268422884301342104d85931600346c24d9f8f422ee2679c05700a233ca289c2c701be144c1894d9d96121d543864c85803e32124b1c9630875366e24081c1087605fe0bf81349b3336244b94d9790922c226cac745139620126c9c36107162142592cb2519f3045465347258e4a2b42627c31319f21d4426b8711189d2cb659688069b230dec33a4d89845236226c7c05b00aa27426c6c5b1042223826c5c405042a16ca6c4c5e519f5361e59281309b0b262c00b80150f7d360e3b583dc900b16742f085b085371544646415782ae0b9c0098009100a0a6c1ad48318f561f7441884d6883f013420f4d8181b22bb26bfc59b043e17626bec2a91a89188e2f086229af712040e2858e9af312042c646f58bc2167437a4d77890210f26bac631146135ce1ff8405137d35c62ce85e10802339c6b285b29adf15446a3863109a1123e31280af091d185e30b86249adb27742e04d6b8cde0ee434d4d6986be239c17a8d678422232a6b2c7150fb133263028cc89ac7194c20a8115193e17026b0cc4d0ff5357e5a18611083e357626d869883471a6c34c81a30ad9356e20784c28c0709ac301419b8186066a6acc64b0732182c3454bab837a14bc5d54d57837a217a6aac66b05b20dec1ab4d538a4a14bc15388889aa3149433a4d4f8f2a120a076c4c1097e03b41f9429b853609ca1dac3b50c261a6a6a6c64f183e1b542aa868c97572eac2c44b5b86be0e0c5ad82f49a9711e423b86989a9334f422244b987de0fac25c4d478d42257a6a2c6d90df628840a686630695350e0e18ae28337066c0924d4181b6014c09b4a1789ce285a69fc5610cda1a7269ec02f082134ee2d6899e9a73039406b88769a6f284c2c24d35893a139c6164c358cda30d2278c45f002a005c1fb83f50fd2158c27284dd09e2048a697c0171a5d34ce00a800d01fd34c6101886311be234446c822919f534be00a800d08be0ba45c74a3989ee28e2680cd01062516be25b86350b5d34b6294854f0b1131362cf8c4c9a57199c68a8abd15720ed43c54d298c2a0ed434d4d2787f616d23ebc4c1097e031c1fd87d69a4b28ac33a4d238512163c2c480a103221aea690c7190d75347e0b881750a1a053a68ec28b050e170a68dc401096d346606782f083a3082c2db41cb83a2072a495c2111255072e0e580929a2f29e4472478b96d21e2c68ac6110d32068c34d4d13989e1342688c1530a45343e56b82290c6e170a686c2c705dd342e24e84e90981342606d80cb0d4d341e4ff89e69a0b105426c4d03844a08844e84d01848a04ca67fc1a1024533f61fd84be99f7194c08a841519f2135c31c86350626320c2e24cf98ca61ed43d887550e220c4c31b85c499ef17ac67644a58ac61374271863f094a048c0cf869c85bb0b6c16e891c99eb124c4d74cf398f21b52678c4ff090e1114225802f00d202a40558c610b2e145458a4cef8386257c09a86c3102d33b630883591686176c2d4829f047933ae31c84d694631a34518858899d312742748c93142230740d084c10a2a15ba673c653022a10545a84ce581f62872671c0cd01ba1a9a670cc790625337e2b184ef09c5337616387710e921d5466e83d89293193c2ec85d5043e18144a48806898f03c42634cdd861e090c1774cdb8fbe270c2594cd98ca608a456784290b891ae635c858498db152c6364cd781ae06d4582cb0505ed335627d8a8296372c6c09b4cd394e60bda668c3db15b604d2665c5f30bb52eae5d587c496eb1f245ba84b28d731ae42684cbb936e0bda530c5f514c1327e65284d8985b15046404a239446202260ec4e109ba068405d8122983332ec4f341f98ea61d3c38a881303f11b3e21184f3084101d636086cf00e9284e50984b2936719744d94ba58926134221ac4350b821f743c04b6d893a12fa4d9c65f1441247e26888318c6a17020f6c53d098105f608a8b090c721352083c9b310d2041c48c81ed125205f42fb8335065a239447f8ccb058e20c45158659072e279c3b3876913ae26dc584881f124e13a4492483182fa0cb447f833511ca0b1c66585f7136621a441889270d62196448f84e9124a207c3a387450f4e272c464892b129f0844419c401153e2b82418c17d065a23fc19a88e5058e332c2fb8107123207b449489b310d2070c4918655022a333c49288c9193e0e1c2a3892b0422253c177849f0e7e1d1c4eb86f310120c4c098813507120e5c10f80c7009e24bc26084c50d3613ec207861d007209720bec1071232) (ReplayFast.packedGroup 6 0x60c6a7858c83d718b402880db026e1d04179400185660aac15681c30d4218a4000845706de0d841e484530aaa07ac230846301be032c46e85b50fb61f643e4826e88c718a431682f30e8a272c2da88dc83d71a840e182ad05560acc000845706be0d841e484530aaa041c31681eb05e61d1c3e4858f0a4a23c20f5c107089e193432780cb11e214942c787cd0d86300c35d80810daa1b9c396811d03d6092409a445388a6192c31681830f861f343e28a0d0e921b0c3e9868f05e6300c30680cb0fde1cac0f5824b11aa237222bc1c30d4218b41778747137a1f243b589e70d0a060e2c484630b19000615982ab03861a84326864f0c5a00041778747137a1bcc3e4876b18062e1c4f3839b0d0a1db4360858d0dce1e542418ae300ba032c622400185660aac15681c30d421934327864b0c5618a4316835f06de0d841e4893305e61cfc3a38745141a1bcc3d387c91396300c6a18131026e2e1c127800108ae060c57085370aaa2e5c35d45378c521e620c1c7730aaa060c2c6853709061e143db4773970e1b6436087b70f2a14dc5fe4001970e1dcc2aa81ab0d760004373811c8ee7163434784830c1a1dcc3ca4933820e037c491c8f111ae242e2a3853d112d23c6335867484df2e1c3618c030c9a193c35d86d90d82020436a86e70f6e1e54396811d026a017412481eb0906163c2c6854f0a6d07ae314862d08a2114c353826f03d5235631485b090eb0e4443a48b788022b8243ac36107b507e62a881f88fab0ff425946cb8d661dfa2f7c115196d16ee20a84d08997371417b44799a4208da23bc4930aa22eaa23ac3810ece275c3d5817c88e704cc3a08b0c88b7042426c4069805e01a212fc20305ed08f61b78c0e82db15446a38aab0c5e0bcc25885b280c3018436586ba82b70ab456840c384520c32047c2cf1b9102264c1816d04be235404485df0bd617d44b38977131608f4192808e81231f4c57a408f930e081c12088f116f61f6c3b887490e522b64083808f07120ebc49c82ad06da0f6412c83d70d4201740d2897f10ea140c55f408f85be19ac22d8091011e0d541ae837d02b6030c009823f064509de1b38df0847b17ac48585f512ce261c46a8277047a0ccc156893884ef235410388f116f60b1c5948df104ee37ea161cdab16f508f64858c7711a9022646a820704820244044847308f2189415282c30652242c11e8b29130d08f623a809108f2175463485a90479096e105825482db22dc0b685f704b62d52198c2c7072e24ca0b6c8d50bde261c12f845b170205b4198832d121624e4491838b059e0d8c4bb898b0cc21f54329859d08ea11dc1088d0d0e7e1d144eb8a0d0ff6272c4038311092216c42dd81090d261394265897a92ef199c6a547d5866a23c21e2c1b516250cc62f7898708e611e451b85df12460f1419888f0878b1674164821106ce09d655285b082db05b41e288f1066219ac1e288f105b209d41aa43c588e611e41e289390bee28da1e2c59d042219ac1e285b10fb61d241b68d0d065a242a1e2c21108e611e42ef85e1146e259c49c8deb065a0cf4358836d121621d44bd82c71a1a0e5c6cb416d8b3a11d422d847306be0dec1be88f1112e0844196890b1a1a1d1c3a286f30f4e1cd44e585b50b6220141fd85df12ce2d5419e86b1088a13ec152887512f625dc0b6828284eb02440478deb065a19dc1e2425f88b6024412f8b85170209d40f78df9116e081c3ea8c69130e37d43ed87291bfa2d54152832915a2242a6fec091011211cc23c82c30c4937d645b809101122dec4788b5506660b0a3eac8b70cd617ac4c385f512ce1f5433a8dfb16f62bd46fa88f112ee24e41928cb51b8d37ee10387db0e5237ec49c832912162b3c02e833b10e937ee3948737040e0ab4568827d12160db419288f08fab0d7c1bc837b127223c45bd87d51bed17be2f78c689bf317dc2398479146e24e45aa832d054a242c19a88f104220db4686873304f937de156820304f937d65bd833311e137ce1058b7b139a2ada6f8c20b154a2dea6f7c53f002d37b62a286749bd711e423b8699131537a627f84ef083d379e0c681309bcb264406f887c9bc729044e44de1945a2b4218ac9a5041623ea186c3150c5a0c326efc5ad120d37763a081309bb7193447a4dd98c6e18a41874be38c96167412c8c3100ae2f8c3b64dd7896e27d458646c79876034c35346a38d461b1a6eac66b1431374e4808dd1858e2c225d7cbaf122136ae1638dab15ad373e06b81b514d1373627a8505083d372e02d8b1e9a1336ec0998d090da937261d08932900722f429788029b8f14f45e34dc581c220ea6e1c74105ed370606f84b4988f0374623442f819a10ba407c3b1101d36fe2a28d248247048c2704dbd8cde0ed2107c20f10752f566da8bd4987b0b6c61e4dbb8382015c09a47f581021fd26dcc5ad122536de19d8cf09617270c58546718ce205541ab4db58a7e2f1a6d9c6d90dd20472694c9a7072e244a0fdc20903f61aaa385c5db0baa18f42d48a531a5208f20e4c70b0391328e3918ca29b630e241c58b930d3936be5558ad692af179c4ab4d5b826a1d2c18a49fd893a27f460e81a11ab600240914dad84161674163865304520c4c3a687510fa61af43888cd999b216ca6d4c5e31b5136ae3aa87da990f193c6434da98b3a194c1148b0d17c2))))) (q (q (q (ReplayFast.packedGroup 6 0x24343298992998b196413a81230c5618b466288b9103e1d1c3d388bf116e17d44594c45988a16b4697431f8ac61374271863f063e2a5a662c6590bd607ac091862d17fa207c3a289cb0cce177c31484330c321a645cb85670b622e025fec275024618b44c88df1132510ce3148d2f041616c213ac127086609d419683391202194c32a893d09d22ff213ac433024618a43168d7d09d213ec6628da51b92179c13a4d7d8866287c6be88ad11820ca46fcc653115135f650f84331bd6127432c85df03d6048c09386290c5a35f46fa820b05de1d144e585b307f6130c60e85f5084135f66f586671af937d64d28653122537ae6f583291bdf31a46904deb927a19444a14dd5926a25c41948653120d37264a083291b55371649f83291221369645688bb065219544544cc5926a0ca46dc4c4592e219444b546cb8cda29aa219c3c703d6048c09382eb0c5218b4662832d188a15cc0e18da50cae13a427d8c69083e199c69083590c22345434c8ccb0ada08ec29e83c30cea0df4365877301ae0bc45938745139636ac10885b51b7210cc2d84db9920e19544b54dab922619544cc4cc5878e07ac091812705d60cfc662865709d213ec20f8cff1a5e363469d86290c5a09d610582749b1b353c45985e11181353e2f385e312e133160f583c7024e0bac19f86670cb2353c66a8a1f198a108434d8699063e0efc5088d330a82158433a86210b32117c4bb89c49a9f07ac1e3812705d60cfc3338573143e353c6beca8308423314508831f0d35353e3338cd5198a1a6c34c83c10ada352e29e849f190134ee4608651117534ce4d08651132d34be4cc8651134934ae24f8a6a98d3194c6344d21922a19544cd4cff86b2184418e85da998b186432c4c45988a19642f985fb084231dc329865517f931de4888915094a31a6328890e988b13a427c8c0f932e19544884bfd8cb217cc2fd8421133627f624e89fd09c12e5e5af8b7311492d5667f84dc83d700040f589a3172e2d544614b97865a245c3298655135226742f98c6496ab00040f589a311c2048c31689ef0e8a272c5cb8995134e00045aa4b978c5213e432c85df179e269a0f5c00111c226244b0885b024618ac3168a2b03d60cb419c8917128a194c32a81c3135226742f986e10cb225cc274899501be207c59b8c950e7e1d1c4de85250a5a14bc29380590eae1bcc3b58675114624e45acc37d0612044408681071afa0f5a0f5c001145623844c48961024618ac31688c3040627bc3a387450de61e9c39a8b59132a037c59b8ab30f7a2ee40c58525114619d41c1837d128a041c15681c303d61a925acc62d0246000447088c313de1d144e58629134e33544b985e71b192d562d68a6112e502260448dee969f022469944f1811213c255fc0891a5d1e2e044878a839702240e54ab9811234aa15cc08905710036044800c802b022400a40178112005a54cc08916b129de0448a9894b3022453b4151811205424f9c089157126d604489f2812702240494977811226d2091c123067225dc333835f0cea2964552c8cb06e62234540c53f13a529661af867506da0dbc4428a378a7e2e12365c8c70caa236220dc6cb0835262e48086531285261e4808655127925de091833900022cca3b9c8890caa226a091c08906be00041758977145619d4091810706ce0da4442853f1a5d048e1af8001024e0bac4bb833f145619d43b983b10112146400b81228ee70004515835f0cea149446188e104060dcc4518dd50ee62652091c015001a117c1fb83f901121a7428c8bc7001a194c32a87e107ea1fa4633856b0cae048a4bdc08916de0054006845f171d25de000832912ee25ea4c1c6751bda25fe29d889692f70d7c4a286670cea274c28c853f077222341b4810692ef0d7c000836d06c2041c33588e10cea0ee44b3c519170924e606f8af0926727d445b48d586fa37523ccc4bf006e1302000c64f11aa1e64326890f09d224342798907000222a4315862d0672240448988b70f521d2440f836d118d235619688d492471e9c45b48d58f320004326862b0c5a22ec27484f3117222cc19488ad117e22dc3d487491502207a3ccc64f0f32192c23147998c96000450f8785865a23023b9c62d01be1e643158dc088c7287c48a40018f0a0004326864f0c96235423185eb0ee5118e231893c8ee733143b948d5922a0ca44a14845894621123c2c0010c9a192c3c28943127a24ec50f84f3126a1fbe2d689408f0b192c327864d0f091e664fa82f28f0b1e1419489148f0b1e1419489071b7224323c2c6e10ee70ca4487474388121a9229bc0b7029a1d0c08e40018a6e192c3b989a50c9619343b98785000226844cd8c650bbe18a4316820b139e0bca3c2c0c701be09ba3b9c001143e1dcc395c4ef0e551dce326899709f213fc396c98d12d616b44cc468595ee16ca29bc5370002193434289970e5713a4279898f0dbf34ec4b646858a4a18ac31684f909de15144c6889b01be0dbc59b45378a6e14942a085450c96287c4c988a101be0dbc5a745378002192c52c4453943e264a137c99b1a16264a000cb7303861a840f5800104de037c06b845306c2041c1b6835f1245118e2748a1e88af24342a3888888a718b436f83de84df070c0f580010d4218b41798747137a1bcc3e4876b1806350c0c58b8707ba0e641cd86850d82) (ReplayFast.packedGroup 6 0x159c2d48a6e9a5f00543f9498b8dc2248e000833d0e57219c32a887883d7029c6d58ddf1bfe262c70081eb0e56108449184f50cb2177c6fa820b0c560fec2008d2f093a284409c84c28e571cac48341eb814e38040f544f1801a13c2700cdab014e377c6ff84f5143d262e0538dab1bfe377c27a8a8283d736ac6ff8ddf09ea262c1af866706da07ac32c4dff9bde38046ef8dff1bde373467b4e01883e33da6ffcb031bdd37f64548655117537ee3d3835f1aa212ca6efc2eb067d2a9e333869a898f151c26340a7865a029a54ec21110c529be00a800d0fe50efe3148b8b0e89029e6d580a7077e13bc645831e8e8729041eb43bf80021d0c6d580a70bd6298420f8cfe814f000405383bf000218b4197886110fe2a746f8887c8f170e24302854b0d3d1d0e19788790ca221fa053c001077e17ac05380010c5a1ac432c832f09d2218443e8b6b153a21c443b82ef139a36e2053c5eb014d18ae314862d154d029e00080a7077f0cbc43540a7814e36aa032c0650125029e00082eb0c5618b43338659065e21cc436887b10f22a743088abd19fe34546d1869907720efc20f80930ada041c3c584fb012a02b405385090a2a147c152887710fa2dac33a838710c6369c17781790e8e1d1406387a70e6a29bc55987429b5736ac6ef49b18c5626c26efcddf16832d04325864f122937e64a2864f120137ae29f8d849bbf17ac0008dd5167e13d432c4b3f967e193c326890e9bab220432788669b570cb46d54dc98be617ec2104db98c52179c5bb4dab800218a4316832f10c222044358dab0c9a21e43708871153a287c274887710fa2dac20085e7154d048e091864b0c9a266a6d5c8810c9621fa5eac88907062f526d2c36d11b5350e1b688de9a770d8448e4d3392760d844924537830e14da690c567157d086e10d825c9a130ee416f8322998b14fc33a44ed89da165a63bcd3f18d3003400a80170fd1311600a800d002e0062607c45f002a005c1f94bfd802a005c00687e09587184456140bb8cce158c24e84e70a82285c26f87990cea164c05d817701fd271633789c496b3005c3b249c585be1922455c3611155248e6fc88c0919f184c04947738ee625ca401c9730bf6230a3b9c8c30dbf269c2d68994861728ac50c43098dbe263a13ac98f0a8a2262127c66703d719d430c8b850a2a1a62091c9a90ca22672000c62d0246093c40f87470f4e000419681eb024e18ac13a83090616195c2f98df5084222dc63b872b8ca625c2185c001065a09d4184862d0246093c40f87470f4e18ac1858c6512da1b7e45b899e861718ac6dc88b71b550c262fd89230cb109d6000832d024607ac19c862d049e207c31587470f4e2ee406f8b370a4a09d41848935116e2502184c001065a048c0f583390c5a093c40f862b0e8e1e9c5dc80df166e149413a87bd1566233c3798bed1272070c64a862d103e26f43b587470f4e1cfc3ab862b0cce19d418488b700b2260448988dd16b2227a184c62d120e259444988d102220c24086837d07ae041c15482b11a8909d62fd86b10cb231a43b98d210cce19d41be8611157a34546d182b907862da414f84431995093e13a8001065a34bc4868655131a07ac33386110d32159c1b541678422235a000c27503d6048c09382eb0c5618b46628657049e0cfc1e380011b4a22e463280df166e14944018a7e8003049c175824f067e331432b81eb024618ac316830b01be207c59b87470a4a1e9c0b38bb900021cac2dc86530d62377c6fa41678616049c175824f067e0f1c66286571246059c63286de82cf36e42d68dc880030c2c06f862d0246207c3a387a70c562cdc292812705d6093c19f81eb00022ee433386750706059a395c72b0ee50c2e1278cc50cae09d4091890d12ea211c4a689910caa082c4f5898d0e8e1d1463286b10de61af44c7896900ba179c1bf8255044a0c2c1108d08924713cc27f8c0e8e57199c53d424f998a195c13a81230c5618b4395824f117234ec45f881f0d621d1c49188b2849f1cac1948cc50cae09d4127893b1bd6250435885ad1ba9093e3958cc517fa093c27784ff1889093e5fe824f1a661b7a127c62b17fa18b4091881f0e8e1e9c57083fb137a1dac3a289cb0de6037c32b81eb038632546a1824f12e210ce6f8896e849f013c36784f3088e10cc12783d70cce0e2430d869a8e570ca4662865704ea07ac091862b0c5a1cac45688b9117e207c3a389bd0f4e1dac45b88b309fe22f40e18cff0c222af422183890c4a0a941eb472b8652331432b81eb024618ac3168dfd01be207c59b87470e8a149437987a70e6a233c5708ab30e5624dc4a085ad0416102449a84f309fe24f449f8da70f7a062c44686670cea0df446581071bf61a92395ccc50cae07ac3958de919fd1cae315862d1bfa037c0918cc5166e149440f87450e8e1bcc60b87a715c22acc46787350cae07ac1758dff133e25f410584090cce19d43958abd0c22345434c83b911b627142b68107055a057c28486a49bff18b440f89bd0ed6070c67f86111bfe110c20f84db157537fe3088625054a0f5c1c48abc9bfb048c31682751322082c17789bd0ed60ca449d8cc50cae07ac093866719fe184455e804d1bd21a641c483bf131e136c0e1850707ae0a943c54d3389e613fc6994dfb99fe184415284430c4935f630885d69a5f)) (q (ReplayFast.packedGroup 6 0xe5c27a8505066e265c4b688f711b60ab41b682031a1a1cfc3a289bd13ae1af43b58809100e0f5c08c82250392016c4ab899e856f19d42928a4d03a1099e1678661011e35fc38441c785b2282a0c7c7dd13ae0e5c1148ad71b5e030c68782d105a6063c305811b0dca1ba460586a682db057c197812709ea14146e683370cae05b449b8931106a240445688e7127624f449a82c70aa2124c4a483a9074e250410585e717461eb439087c5155e377c08b830704a6095402d80550856071c60f86b50d8216342c386a70e7219e433e8b5d0b420adc31d82670e0d252649d84930aa224d44568901106a24c449b89491286250410585e708022e8c3a68811100e087c2ec85db0b3618f430285b30d261f646fd8aa8929310545b88c5d1bbd05b6350816d115222e445d88a7072e124c40a89d506fa041c5cb86611956166c4a449d59152229c1e9863d0cb6252240ac8b311761a8446084151bbe280c4098bd112be041c32d837d07a7334c33a416d8d4205b448688f3131a0e5c2a88e1511ad05b60b683d3072e382c60a43d38d420f4c2a88e23102a23b470a88d0902b16e4350881506be27544748e1319ba1ed24eac35f18ce27541be8107118a20944698b5298cf23e44c0885316a60df408348158d42389c2f388149717179c5d1874d1022201c720868e902b205431e865b18ce25240448b4c902b100424985510cea149440a84b312be1e943178b8a9c4f154435088f911ba38561b68e149c47238c416890312122d4c0838e0b86fa19ac6dacdb50ce90f4e35088f512f2212c4a8896b1332179c5d187691c1505b60b683971c8a243a0b6c6a11c4615447228e2711da25c44b78b711b5e08a46c6820b0e9e1c7c39f87c30fa2094c40989eb02da0f4c2c44e278aa21a8463a885712ba261447d89a51b1a2e8c3b48e269c8b245448384151bbe2fc44894e2391ea266c4878979109625444b582c715ae1794711874c9c870c3c18881171a0539063028e3f843e176a4eac5e708021a84156820707b21d9c3b48a0d0fa60aec62b85b30a5a149c31789d49c7b01541248c79061d38ee20485b2835717fc0d54e3991ba10044684e37844a11626d7c9d7141a36ba60ac397072223fa605c6d90566302a4ecc22907ba27643b582c50e4630541804e358bea112a718c5f91c612e3e00b8b8e99570b246554c9f89221342052c6f5082a327a03cc0a500f138ce1ed87670ed228344db8aab05dd38c6245844a9c5f14f44e94e2d893e274a290c521094d34663b887491a312e9e398836f055a080c70a8ba70ed938ae1b6820314ce381a714c6050d1d389e47d8e0711bd38964728bd111e937fe20088f89a330dbc6fa80e381c60b3468c4df5989637d41ed8dff07bd15360c1854d1441331e2ce85e3198d3266485889896a71a841b08bd1102e1dc43a48875189632645a98ab69c472e8c4cc4c058a9e3012701c36d1c0527fe4ff88748e2f23d41b7889a84631a9c38b82309ab310044a0480187ee2002303c6a10d16356430381aa8d0318bc34085c29c432bd444f4e1f855a235a655ccab156d3876335837d0cea14fc6224bf188022fc270dca2b06fa38666f586749c2f13f444c4a4b936e270c5254e15855a0f643b38769141a26dc55589ee9c270fb41f789510aa21342708c8a1082a224a707c041008a1362032c04700c9382e47a8e0711b137de1b68df69af335e47058e0d918a0dc44434e0b9c0e38261b788849c0f0db415683d89c0b0ab446d4e03855a0f7a6bcc3d907b60ab40de8884989314bc0728b6284db312413641bb837635e2700c20b128137fe159876c9beb06a40dc86ba81c707ec0714c99873632626efc5511749256e236895a9bb728343d583ed1ade25426e3c041008a2d4442544cb855a2312071c4cb05dd034629789c315da0aec06880e303fa1aaa6dcc6bb0eda0aac1ee4a8b86de2a2a6d5c8d917a2232269dc15517092e8e20087d31386082c5d14b5396a62c8a697cd3b0fd52e8e2d982bb02c2167c2d08ba2857710043e989c305762b9a68bc1b10b11334e29f8a6a952b345c1b08a94915722ac4534c1186de03944cf8b75841610046694a698d4222ec45c88831483154469749d58d16116462589d518a927fe5208ab6902b124c408881513861c545ba4481982227fc5e840e1837a0dbc35082ad04060f7c53487670ed21dbc0708a0d136e1f244f7858d155620ec240876c9a5f124c4c54bd7855a2f5a5d5c203156e29046044b5b86de0bda537c9730c9a25aa4e7c0011bb623f24d8c2ad11bd029e053869c931703945d5472b9b8e1f5a316c00d002e34ba315c567188918a6105899088f3010c23c45cd89162da21dfc56b0d3d029e2b580928003029c19d8001077e0ca44c543bf8676000419c8b6b10c21cac43e8a6f0cce1b8443885e7077e173443b84011b7218ac3ec835f1361173632b800110fa0ce443088710bce199c194886716d618a44fe8a7d0b9a217c55383b1020e0da44e789ea877f179c33380010c5a19642748877080236e41df87d916b626c63d386750a4a26c2395c00106521caa537c00114dd357e4d1864d132d29be19d83291ba9248e34c84db0ba913ae33685670d3107ae2758a92814f029c00081eb12460cf44c5c8670ca621fa491c1eb014e36ac19e898b124600042f986670cb218446d186991abe) (ReplayFast.packedGroup 6 0xb44220810706c20b1c1cb86a10392337440b8daa8883235416386a1072e072444288d9037a0dbc2a88a0285a3066419782d1182a382c444890f0aa21a840de836f08821da44db8909120620b40718ba7118d110670188c685a3243c2a882d083330cdc02f816d15261274350832f0332238c1cb8d790ece334c4eb8daf168e030a0ccc32f02da017c2318a930d462e34035c397093a1a840de836f07b61d9c3b489d7136e321c4e48109018e138426f8d0b098614542b7808503320504017844100d51a8e1cb86a116e2275c3b38d7888c72a4c444836f093a244c231820b0b3a178c39544818d42120222cc60d08b21fdc23f86b48c77130424f8b8485a70b4c681442b855a1ffc4ec837b020d017e02f832f120210ac1d08919127622b40b6866b066e239c163863b127a287c4a186a30cea232c4a089d31be214fc1b9888c8d470d7c1be8da7111918ee02f893b08560cbc480833711ce22b40b682c7106a24c449b8a1f0cb2250c2ef85f5128224d4210820b0b3a36b42008ba3021216cc3ef84e11396285424886830c7510ae02f893b115a0cbc0b68a1f1286240441a8931126e0cdc32c88e70bbe17d45b88941085624d2340c37d0cd62a0433a457f83f22022215cba30e99017e19786a1085622a445c839700be06f45c5870680bf10ac441832f02da017c383854b0aa222ec454839711720b1c50f86591182177c2fa88bf116610842ce840109c6137408484910c7e20241e9874d06be1c245cb8aa880bf10ac383842b110605b402f8331943e230202fc42b065e22a40b6812711720e5c34081c5036216e416382eb104222bc45a86a10cb2177c2fa88bf116610842ce8401102a302c50985250a5a15fc41383310e7e1e043e88d0d05e210f46c5820101a61a8c02f4331858e275c3fd8331045e26ca509ca130f3e12ca605c4910c6213843468109102e1d544044a13838a06c41cb86a113ae2834198868d045e18c44d9847d1a6d1a0632c82eb0d4217d445f88b308021a04292882714072e5c719482786be23c44554681946216243188a12885705b42158c0b0d02209c19b88f2904f1a841cb88270ed226dc1b786e593d62642068c1bd07ba280c15586bb0daa1b7406846818d4206f41cb8b8b0a5e32f40938a1f066e23ec11485510aaa152c1cb882911d223d432c85df0bea23e46eb86e519061a0265ec3970d4232f441387671b5e114a4c5c401131635d42594cbd997a14bc1cb81bd0d42287c19b88fb1b5e1f0c2c44cbd872e06f435082c706de32f471982431659302e215832f121a0cbc38b81bd0d420dbc0728bd7118d10ae2158c0b1bbe0cdc4434ddf872e1a8416381c91109375e47488290b72152c1cb86a111da108427184dd02121244061874d0ea61d3c4e187c9102612cc6bd83fd0c0d343e330808f140e1a3260fc0e70812375a215cc0b072e1a840b6842b1a1e041c3308ddf102e1a345e8898d066e23cc5418a1f1326307c4c84ddf859e0e5c3aa8ad708a5343e2158c5d86fa19ac33a853f06d510ae60586a102da10ac62e8107059e0e5c68789d70ece30246bfc3371189343e56b8d0e98bb10ac5c8c37d0cd63172215c42b181605b43508397058e072446e8b9104160b1c1148b710bc616743a68751136e1f4c3888b0d0d022d943844d6f943e108260fc2c70a9616e41148b7108421d343a884dd0e2212442f1859d0d021c22215cc0b072e1a840b68c1f020e0b3c330868d102e1d5456b842b1a1f0cdc669ca1f11f5319e1c288c4983f302c1be866b183e317619b8c538cea14fc5224c1f8d420e5c70a866b06fa304651b867498170cbc444832f066e238c3508e0b020e2eac46342d18d420b425c4c497166d28561148b888e7b020439e82b4941f15446058a0f142903462f380d108021d343c18e3d0871283e155852f072e06f45078a310f861f14318865d0cbe28346d789c30d1e12cc2038458981715445074b8b86de03944eecde307b51b962ce85e30452132456b80c305a6042408d84e30dca104c63c85c513ba08361068e3a94d302742c7416d89fa05b24d5c53d18891ce611486f4884f15440dd8a0d0f56275c4d5895f15561a3c39c8119061e0a4c29889b282db05b4213893f131e227427a8505132e124c5348b53866e23da534c96d117a30444c74a03856606e41ee442782da0cbc213888d09ea24f45018a4d866e239a501c93b115a240462480e50f521d244eacb0d1281262e3cf87a30f8e1ce650689d70d1a36bc555868f0b0a197432f830f08fa38da213c16d084e13d45348707866e229a213c16d065e141427a86a10e0e109c1cb890d121e1544249898b0e2f0cdc47144278e7206f43508717129a25d44c689690aa226442f388270ece1da43b789d70f5628343e987c9135a351c6b78aab03761634721862f084e08342d94827837a387c1ee47178d42209c3b4876f136e1f245078551066e1c5c47a894981ca2722413c6a1066e35e239cc1bd0d42240c486890f120e14bc2a884930b1228c43e187cd0f8a197432f87ab141a1dc44e18ddf0d1e0f74259841507fa314a383cdcd0a0a13d44448e17066e224c44f83971136154463a88a1111e225440e86a1110e17ac5c5416d89fa05b2305ca81054d10ae1b08cdc85a3385446341c986da209c703416d82be0cbc093816d12fa213c48888bd127e))) (q (q (ReplayFast.packedGroup 6 0xe4416488750ece1da43ab8a0d136e2ab4345828f0bfe2534423899116462adc1008215019608440024309931e317444c836f01ae1a840e1899111ae08445eb82f7117226f4196876b121a0e5c4f341ff822a15fa0b6c02f02da0c2443d835f01be213c4aa897d11b6153444e8bcb03fe0e5c1cc8911065a22f41018bd717e60bdc33c896d0e7e1d1c2fa86b10de61e9c4cb8c7d0262305c2498b63148e31ec087876d156614ac16587770817358420541ff81be276445e85f7065a24441638cb70bde27244cb873f137a1ac44eb876b061e0f5c154896d01be27243a289cb0e8e1bcc163895512fa2c9c6a08059161e07fc0f3899f14af10042da49d9855a080c53383d68d13125424b814c861300bc0b688db10f615345e5830907120e5c1c88911020e0b7c3358589948219d2184cda501be267c10882f7137a1dac3a289cb0e8e1e9c1eb82ad061222f22a6c15f1c3a24a41c882c90cc221ec6d280df133e084417b874513961d1c3d3873f0eae0d2c55682610b12153445e4589933e0844184c5f7065a24442f789970d6225b41848401153d15366d280df04220bdc4de876b0e8e1e9c379884f12fa0ab42d68c1707ae25b40d685f50d6a1ac43dc899709262d8c107cab30a1a14d20bcc81f041e2b2a0b6c02f0d4205e406f81c317ea041c3448397073615341af837d0b121da437687c507be27645788137170e026c3b686e702da22244428bd7065a220a2c4c0df136e292c565852f110a084444f454d8d120e6c1cb81790d42070c5fa81070cd6037c017854d1aa2292c3b486ed0f8a0f7c4ec8af114e616220b6c16d0a5e295a5a3c66b1b6a19ac16f8d3b151d29065b785488d1305e4017868906be1532344c1c301be1a841ed8c190ece1da43b586330c720b1c16582cd141a26dc4e186ef1a8e1a345708acb14062764578855500521a222a6c36f06da22142a681788e13101c25d454d86da1a840e18bf5020e19ac6084179805e29040bc839710ce0e4408386a10a9a0df438488628a9b0e5c43386a110c61534384c85f1a7206f45eb8b7c8a9b0e445a3810682f3290401788630a9a217c384837d02f11c260178a4110c615345a9817990d21a845d58861103221b4439832d10fa219c108817905a21c222a6c6a11a721534715886716fb0cb44304b53805e29043508b4710be34e4297823d14961da25a3c66b166719d4585c53f0c592aa64db8b0a95271d9c5068aaa8d931a9c364806294e7348c2a886e714af0474526c2cd0b1529061b6802f10c5280e1f783eb129a2b84436446788ce16da4ecc041108e24e440c402f805e276419b88fc93df295c0aac1551b092766197802f13b20cf427e8b33122e230c50f865919aa26a421085df12e6269c6d689eb02121cfc50887dd0e7226724ecc02f065e268c4f789d9067a280a1ecc0d3192e0f62509ca4f1a19280e4618917128a23844d382c700be1d1435e8203055a2b4450f89a893b3251419e89d8828317cc2d4814093b3245c27a850514060e5447088c3132a26742498973122e0b1c4c4896110b60ab402f87470f4e269c60f84010bce0f644ec4a039186245c4ca899d131225844708493058e0ab402f81c90e7e26f44eb87ab0ed626b41eb8581038a2cdc0738e4293df00bc59949d984162e8c390825904a6275602d8d0293a3378456b426793ae099a4d9c2ef104f359c4a041ed893e07b240acc7f16d906ee35083970afe04642a881ba901b127c5e3475b829a1a3e37e8b5c8a9b06f45c541bb837a06ea017c33d005d06ee11e8b2d0ece1dbc50687c91a8e1a3c0dd865d05261532395c1e304651c261b08661058e0e5c4eb8757141a321c1a580330d1a02dc2878bbe82f31cfc3b389c91936034c0bc44cd81ce102453984cc8d47155468b465f81ce102426689f50975162e0698b888adf07141ee80a10b1d13360738c8e88c72314035888687b3034c62c42d1956e20345e8423988e211bc347417986da1cfc3b389c91a1a0f6407381ff05620aa44e8416d8d4229020a0c2390bb101ae0de837107b500be0178b53065e00bc488893f117a0e5c0b68a1f13420b1c5b8874d136e236c02fc36d13dd00be0178a4d02da287c017832f120205b402f806b02820b44163893d115a250c1148463018e25045868da90e7e275c0bc84cd0625118e01788ad065e24044a1822902da017c035814105a20b1c49e84c307f6250410585e30b3a16cc3e889d70fba05e418984cd0d6d0b464568901143e250c5b8874d136e1f4c16880c713a90b46261894107f6331a0ccc5e5082a344a0bcc5e30b3a1f743fd8683142905060178e2d00bd01e650f894280d7017c01788ad065e24040b6849d066e239c32c85df0bea17ac49a8421128625045be8dac805f0cbc0cc88a900be05b403588bb0e0e15444548397104222bc45a86a1005e220c0de836f047a2cb43b387690ede275c50689b70f92321c4af868f022e046432e865f052634344e481e3004e1aac458878f0a6211fc2c5402f91520b1c17583970d4203c4263854711aa041c455866117a2205c3b887550eb621d4643834b034a04240a1814102f200bc03c406b95260cdc441806b114d06660cc816d065e0b4423181070d420cdc71288170ee2309a231c6a1066e23d44718551072e2e446bc87671b5e334a220c66b06fa314a168c19900be) (ReplayFast.packedGroup 6 0xaac36c86fb069a153c46382cf17ee04340a6826300a204dc37589d70eae28345504003820e1a840e181ab069a198451885550a9e11bc06e80cd066a0d0c3e189d70eae2834001868a8687070c350858f064a033406e8107035619845188263914a233435081c307ba231c1a685550a9e11bc1558db90db21b5437d814d0efa0b3c2a8855508de1984350875b1a061aac3a687510e9e1d64388881304c6181c2d2847d082e17142f188dc8357198451885550a9e11bc3b3876b0ede275c3ab8a0d0dde1f243458c030c12036406e80cd066a000e1928661118e0b3c04782930daa1d6c0018455068502860e186a1095e17a41ba88250356028404d8b1a88a331bc09b43758d4215543518a310f8a270c58841ab895e17a41a0832503861a8419a81ab0f861f343e289d7141a1b0c4e18137119a12ec58880230d160a2c3bb41ab866a070c3508b870b1e18244f388a505561ad436c86d50f3a1d741ba88dd1792120c2288bfb08c211943cf87a90356275c3ad46098b1e30143b387690ed628344e186ef0c1117a60e18325066a231c32e80430bd20acc4524043808200fc0218d5a8cbb070c35085550d46044451887c30c6626e22f4c3350682070c350865d0f86283411c85e88cbb0cd41a081c30d422e1c2f4c8a5066a0c9406e80d905561b6436a875d06ea0f6c3b389d7119a1d6a257c1c30d420f743b387690ed61dbc3b889d7141a270c3e986ef0e461f246018c050d46163c3818d7b08fe027409b8135064a23344638335114a0c1606680dd04720964128822904420c1467186ab0fce1e3c2f4865d0b3e1c3425785b48e07163c6028c0304721c0c304477784721dda304cc03047204dc25d8bfb07d61822381c0dd064a0cd446687030eef1b543adc8c70d9a2292381c8c7114a04ae112825102560c32366cc790f5d01d600e807487bf0dc41ef89e302e5182621886088d1f19a45c2468187e20fac2da89588577179c15d460989061e5c3ca87030d8219743044463855a255a03bc0d1000a23dc03b88a708c600941cb8477865a238a012c35f0d4211dc443852f01b2070c1ed87690ed61dbc37f89c30dde1f24012447786be229c0af837d18ce041c33081c30d4223bc474882907b60cb43b3876f11c6275c3ab8a0d0f920b3c1cf8aa3011e04343458e25180a0d2c55682931982053413488ed0df61bf45ae8d7b0db1118e0028077114e23dc06880638d420a6419688f9110e238c06c8477072e23d466088ed1b021ea43b88462804b290c0ba802500c519e601180628b1714fc422407781a2001447b858b06be070c35088ef105219e444380d90a5e01dc62f88ed198211dc47a407781b21bb437786ff13861dac0ba84bb07be0f6c6258c3f004a11a415680768cf31a841be8c67020e0ab41c887910ece1dac50687231c4a3304476805d12ae23e22c5c0d1000a23dc2c5888701b223e423b8bc911ea3304476458b800a0a666128c5281a300bc002886501a20cd443040d190f610ac42f852f01a2031c297887d08ee21e4660829910e115fe335810688ef1a8423b442b870a15fa068c87b0d4203441c2837b03ba19cc6d040d1874621ec350886d064a219c43e857f10be06f4215887f143e17ac06886b1141e21e2068c87b037a1a8440c886d10e621c428385e70576262c26487690aaa0342215c57f10be06f443e832510ce0e8c35085e30856218a2bfcbb71665102e192886687470e241c888690cd60dec6aa86750a3618b20d5c05100550016002882703550c2614885c2835706ac0178005127e21ac49d80df074622b414d832d159624043a38ccf07421e9c49e891919820c24292852f074b12d444643a3800a06ac017893f127621ac06f8835126224dc33c888d0afe246433082c907420e8c1d282f30e7e1d1c37987a70f92062c3de86b50d761de43ce86e70536162c292852d0d0216045718131026e24d40288cc1127a124c523810f08151a06435818b1b4206945718935090633042c685511279162e06f858b16c6047449e813319822ed233cc0df0a5e2aa43768ae5126a0a6c6608acb127a1d1c3d38b628aff001434041ab800a209c0d540638976163c09b809d17f610c424180630d9a1e720d5c005127600bc435893f01be24c449b81ab05362b2c39f87470eae283437987a70f7a15fc29285810a5e15dc098888d096a246433082c9155a0d2c34985ff030e02dc3ad457f805e21ac14d8acb0e8e1e9c06f84bb16c624f46608d5912690a6e615835f154a19d20d5c005005e21ac49f893b01be24c449b829b15961cfc3a38757141a1e9c3de81ab115a17dc1968901058e32dc6678111021a24f42bf85250a5e223425a89190cc20d2c556868b029a17fc347457f8d620c2649a8ae7128106ae37980df106a24c40c583090a4a14bc296888d096a246433082c9155a1a34345828f035512d63358a868613037c3d384b516c618e4184893c8a9b1bdc36a4309928237c42d689430dc224d214dc005005e21ac49f893b01be0c2445685f7065a250448082c70536295449e87470e8a1ac43d389cb106624d2184c35f000a00bc435893f1276037c4a085ad126a17d4358893d0aa20c24179873f0e8e28343d3895f16c6196c6a8430985922aac48c88110cd63544554416d80a204da002c02f02da21dc4c781c30d420c240838d330cc2)) (q (ReplayFast.packedGroup 6 0x156a0c7c3970ece1dac4eb87dd1b5e1c8c06186b7099e063a015c0710426014c0158bda825b1e944e58af4825717e451e411d892616ea031c59d0bc62f3a012c02d006e1132011c511092e053a001c023000622f433b83c70952001419a88f68007000c01188db040e267a011c3c70cee00bc254800500462194001812b023a229c0128062823b0f1c33b802f0952001400180230256219409688870356047463341ab804619dc1e384a9000a00bc4328003025604b40b6c299110d04b6350815f01b214bc6bc828b06e904ae1cb88e302560cb4453412b918a047610388f8805304343c64023866a1184011802906f60e140838239110500a6011833508c2000c0fb8029020e08e408e83010c820f4a08ec023066a118401481070472220c07480f70f660f4c03dc669002d00a62308455066a008c33583d302562292011c46100f611840e1832508aa000c0fb86a1025a041c330823900520c041628343008605b401187670ed61dbc4eb8757141a1bbc3e48aa315be023c56b822b0d160344602810d0442091409b8c07023a163c25685fd0355047635684590df60bb2011c4610386115419a8325025a041c11c80030686010c35083810f22093412182b3119a023c6878d5b03be1d4c08686f301a2008c131858e8053118409681070472070c192833508aa000c35083c70cee00bc25480c7068600a4292852d1b4204743b3876b13ae1bbc0478245026d0476350828b0f220472096c46108aa000c0fb82d90cd60c04063812d1aa200a60e1804308a200a409b83eb17761bb2096c4610d42115400181f705b20c04063828b064a04b41ba852f068504b635089e7070209ec46340298d420a2c0e1845106ea04dc1c086eb0dda275c50689c3025a00a425d4461878e19dc017833510c21184001445588aa000a230ca8d10f911561cb8677066a0c9445488c7040e34a2228c6a1051609341ba8380800719dc1e384a900050f7e0208db2860b281455541df83861a843e187cd13ae28343b886c307020344096416d873e281c019412d8d420acc155830481a303740b640778dfe1bb2001c0d100ee000c09681df066a22f406c81b5064a244446d8371055a0f5c3b586ef15c625b466086d1132d04b6001807703be0cd409641df872e04be1928910825b000c45e8077113a25544be80d111b60ab419289111c3a24a44cf8363059e27444d085eb143e077c0df81ad025e0f7c096805d154625b43a686b10eb2270c4cb8aad09263234134850a87bf213c4aa897d175204544cb84f312da179c4ab871f07be275c56f86d483bf0f5c589876b132e1bbc39184f303be01744b643df8e3e1c844eb8c470d99077e09a825904a2042408a821f0452265c4d081df12da179c4cf412f81ba033409781291a060c34516825087bb3034588400380ee0344001807b86f6041c03d82398a5e03641c881c30d4208e457d407b870a2074447889517f20dec08383910cc20d7c0e186a107b61d9c3b789d70eae28343e480330d1630141928889059e2a8c047810d155a0d2c14981e504d2053437c86fb0dfa1aac36c8b5d01ba01ea095c52f01b2070c35083dc800703440e186a100ee000c0958389072e0e440838d55028610bc06c852f06e20f7c0b982ad0e021bfc37787a30f8a04dc33c84ba885f0c941a1412b83861a8409580d90a5e0f76035823980f60dd2095c3dd020e0c940e186a106c60f6c3b787c9180a1dac3778c030cc21d9c506868b006608e43ab89d706860b3c551808f155a0d2c1498269025604340a686fb0dfa1b6403d828b085e2d72095c1c30d420d8c1ed87670eae0d0c1678aad04d2275c04781e50cc228341a5876f0f9230143b586ef180600cc11c80dd019a05340d586f902561aac217c335115d0d0e5e9834286eb1dbc3e481c30d420dd430443dd8cd6070c3508325066a10bc22883d3055a0a2c1ee876b0ede1bbc3e481310222354430444518cd60d0a217c335064a19ac1a183d31aa204aa182c2390f5e1b343198d4c8257070c35082ad07ba1dbc3e48c050ed61c8c37787690fa61d9c5068771008604ac02b8dbb04a2163c6bd8109022a087c114847f060a25444a381df12b90f4e1e98882825719740e1804301ba1a8415683dd0ece1da43b589d7141a270c391823902561b5461d86cc868736d4444400380ee000c1cb82d5864a231a145c1c303160acc0f4c6ef1b0506ae3ab85270a5a14bc06e80cd095a0c946038b5d0f1e1aac37e82d5029a07a208ec8a50cc20d040e186a107ba0a9419288c70086047440b86c30eaa04dc124808e823b1a8434586050d1a23346d5860711be33042f5848e814312ac2da4003800a034403b80030047149434786748007070c35080a1020e1984518854f0006008c03d8ab108a215ba03dc76b0ede1bbc3e48a69026d008e35081c300f60c9419a88a500ae0acc1ee87670ed21dac3b78771141a1f4c37787230f9204d42c78d7b08fe231c46683048007209405081070d42070c0d583dd0cc228c42a8855508de000c1a187c30f9a1f144eb8a0d0d86270c3458137026212ec145802307d61aec373811d0e7a2ef4463411d860610bc08e4343866a070c350858f0142000c08381ab07ba1984518855508de0c941a188a90e7a0a2c143868b140e023a1a1c6a1038606ac3308a310aaa11bc35081c307ba) (q (ReplayFast.packedGroup 6 0xb5606f890f15d21ea43a48acb0422231a0dcc003012217dc632832d0356109420f833d08a212a416a887f06020e5c1638493046e039442f8375020e218c3308211037232ac39f859b13ae1d8c2ec4237939227d45744213800602442fb8c65065a0cf405a8451095216e42118213025608dc438412b8bee04aa109c59d0bc2100417680df0d221d343d68dc7092e0e5c1638ce7196e284c18783d912f2254410a8201045e1aac587821300b22c9a24bc5e10b3a2c6448742ed880217842ce8867153a284a0d5c00301220cf41768451046e13fc581899b03562452176c87f05da21c216ac86705aa2452180c99b10f20b562f985030cb109ae1ba889a816b000c048826b06020cf42fb832d18ca0cd443288e91052238c47a8397022a124c23f888705320dd41af81070cc20b3c55182d5191a1d342d085570ab21d644e1834b15d202d406e878c88ff06d406c8caf15d10c0619a88ed11f60bb627f8b0284d7000c04884a90b7209ac2fb8c6508460bb419a88ed025713fc2438d4902550bb600180910bee319419682ed11c623d408a8ce70f6a1eb43aa89c315462ba408380d907010bb619a809085ab0b3c6ce428b870a37b2135c09104a30cf45314237920e25ac0d5c3970bdd0516163881e8123051400188bf0356049c04888a701be08dc3a387450f4e272c13d88b308022ba445d8c650bbe16ba11bc451172e2b2a048c1ab024e051445f8003095209ec08088b3020e09444418237064a287c45488c11b1a0d94452859d01b206d41c88401005602443b4874d07ae0e7c0478aa305620aa4116810d116108de0a2800304a2220c0d5812704f622cc45f84ef046e22ea128c38516f237b211bc401036a03645ef87a90d8604c408a8219864a22a20d5c145000621840d584510e0d06ae0a2800310c20cbc4548503117e12a450f8c8b11820a2c2ce88b31b1a100419b88a7172e284a0d4c12704f50516001814509fe12a4645828a8297167411b414584a208640d482d5020e0514468800308a225bc1058acb0e7e1d5c330839105920d241a58749107a259406f85730952276413081ad037e1ad436c87c10f721bec3448cab0b3a25c44ad8a1f035613bc39641458006086422881a904a225bc1058acb0e7e1d5c16a81070cc20e44164834906961d1c3d386f3107a251c4b280df036a051c0a58145147e0aac15986d505da287c4f28c7d0a661a9c1358c3685db37cc4b842d584a2000c0d48375112606d44688251000606a410c896f0416114456587450d7a1d1c379873f0f5620f406f84a9055a27645eb8399073619fc33e82d50b72287c2778c170e5a256c5d242d58732082c41e894712ca037c4b88d8d186209641298be300ae088c2498c7b09a909460d480030432114406f805d0b5a12a416a810705922c9c0d28127036a227c2a2803107aa19841c88c230e7e1d5c1a4834b0e8a1af40df81ad1302214c5cb88dd05da0944130826504d2177c2f282130db2319438c85a70df61cb411b86891b390b561ba889f172e335a10cc1a9024e000c254821911da0404083839105aa0d8c46842d58952049c080810706020b544498ded0cd210ba16ac8d1024e040408382d508c30c94483442f802a00345ac42d5836a0ab43ff83c505a90c061c2889311a206d415683d70ece275c1928907059e0f1456b82d592d61eec4b842198006086447c88c50802179c02e8460848710042f38375110e036462f86ed13861f4c2d74219824e12a4080810704320d8c1af88eb0d1e37b210cc4a9024e040408383910432090c16a8c2904cd090e167839100ba179c2008243085e0c0423f8dec860322142f3805d060110be2f3805d070a2fe4180c2ad08aa255c450871f143e275c2778b091135086610c832512250b561c2889f11ba06d462f82ad15b9086616a8219085d0b561c28219064a222210cc4010bce036462f86ed13861f4c575820705a90406335837b05b20dd433a853b002a003400b821902020c02247c669112d11fe3348b8508c30ab41038af912ad090e1cb81b501b2317c37586ed0dde275c4e187d30ed6023c0b0824307ad0d3662f8adb06990fae1c48c150cd6355433a851b178d08e61ba8e0c8353000c0d4845107d6140c1978a1f0472241c4b78971072e11665b8884913d508e62288459134a24542f38401047227aa22cc45108b20e5c5b8874d136e2e5c68644598bca1144489820b080216742d987db0e920bdc55b80e5020e0dd444443eb835221c400184a910fa2dac2f38401037208e63a289cb03a106e622882f7156e34e41f58106835306a40018503143e06e419b88fa837306e411c896f074732d4468423984720cdc47c42678cea14ec5c042398bca100422a8d7e83730cbc38b41a98006219422c88690856217c4318371055a0e8c438887310da21f42f384010472219c103845510fe287c2f58de909de21e424982cf04ce0f5c0dc81a90b6e1f443ed89d70e6e390c038828284cf1d9c133876888b319ac1bd86750a7618b222ac59d055a081c3428ad088a30d842bf835f06de260a1f5c37510bd0e0644383758a8a12d2176c05d15962fcc3a283d514bd0a2e24384ff0bea111469e844a84f713fc6458cf084c736244894239864a0cbc4324213835a30ca0d5c7b50f52124c2688ab30aae06aa0efc34903ca08ca0d5c53516c6) (ReplayFast.packedGroup 6 0x10c445988ed055a2dcc0f7858f1125116e36681c3095510c609383890d0e19dc4e780030d6e07bc22d81c30aa2109c2558b5f0a0222fc45a888301ae335c0c1c2f700a61d1c3a286f30f92272c09881830b1a34b408783f1086216d2280c05d055a335c58085e7113d12ae45388f90bce0174198445b824e0e2434381ef0d9a116c4cf88bd0bce01745e5833083df0b7c335837d09560d540cd81ef0645116e3438677139e000c35b86c705be13e42a083750cb2177c22d889f1106017419881a51731116e5af81b501ae169c17b88bf0e7e116c28046cd914e23e447b85e700ba0cc41ba81b5110d1b1e0018677078e22e4479884712ea253402e8209000a0dd444c46b7931a22ec47a8bb1055a163c46a889a8d0f0e5c192837b07d50e6e2728a090a450cc6103833087330e641cd8389082a01742f3845b0dd61c7c3c0843908760ffc24282b3037e2a6a242c6c10f2a121222dc389082a16743d587dd095a170410f868708b60c8a356c1b501ae2f92149c11513ae1eac149445380020012104c1b501ae335c59381370412114a32ec8f3139e000a0ffc00103fd18ce0da80d706de27722cfc59d0c1914060dd878488a71bbc41d876b1be9109e6018bc31c1d0f760da80d714ce0f6a0f4c1e902690cc61568b00852733ac58440ed8f3203b2136c8891126227402e80b6849723d447188f7072e045448d41bb89f2287a090c4e913f90386274849d1926048428a8814816f0e5c08a865c80db0c945a087bb167d01ae070806d00d601c619e88be80d701b403580e10cee0f1c0718071143e2692038c06b01c206ec149806d000219dc1e3802f065e244c694845101c62dc43a689b716e62e0417b80c703d901b6070833d00d603840dd82930cee0f1c0718427065e0cc41e380010cee00bc07184510416000433b83c7005e01c40838c150cc20b2455b873f137a275c3ab876b18720d2c1a48a1f122a150418083dd016e061c0368d4f049614040d28a5c80db08841058ab70e7e275c0008adf143e26144de876b0e8a1af4164806d0c1a167c1368a5d04b2069409c8c6112e109b615682b304d904e602a89d480e3082c0008677078e00bc2548267143e26144ae89150ab604e41cb82c713d622844cd873f0e8a275c39a88df07ba2eb41568119050601c4319442780d603840dd8293000219dc1e3802f01c61674197842711521144229460d8bde12443eb44538a822e5c686874514d6272c24f8cfd0b69109e1e3859d000219dc01780e30416178c22984510bc6082c2ce8459084d114e1cb8451084f150440687d6852723e419e8677078e038c1498cd288170d7c5a64293865e229c4718cb5118904e650b8139142106ee03580e10376000400183c70cee038c197890d005e2644228840b072e000400189eb0e7e275c5b88452837701ac14988f281c713d428189cf005d038603580e110c2038c0b4c5f70cb1038e070886110ca21f440c886d10e60004001887709f221ec274887909f621c4196886702d2038c42f416980020dbc0dd40e38002000c2ad8869153a0b42070c86501c2287c43e816910f61a84000800310ee21cc436881910fe038c2a3885f1a321f6c5bd40e38002000c43b80e306be30ba0b4c001000621dc228895301c721f41208b6b10e621b440c8b7b1be61f6c43487710e921cdc46a82f710be218c07182ad175a0a0c3b6816907ad03864328001000621dc27c84e909f621ec43c88710d4203845e88c13102d03862a8887310da206443488d510be0384431418f81d603e43f9406b85d60a4c19b8877066e183443d86a1064a219c1cb833510c219dc6ea887310da206443e842b10be01ac2138a1f10fe178c0c7406b8856217c0358862884f1dbc3e4876710e621b440c84e909f621e421388708c1b0cdc19a8861064a219c27c88630cb221f465a85eb10fd102e19e88b88527000c327829310ca0cbc4714293866e102a0efc2cf13ae1d5c506808f155a1a2c14985ff03be183438e87f68d47061c05b83de8d2307d42d54521834a3682062c0c50a4119f60068b8e83bf0b3c33081df011d19e61be88848cbb1a84677402b81aa00aa326c0e70d8d01d601f80748ab3194c2ac46418cce29f2213c64d084d18ce32a8e428c13179c5d146078caa3672015c405005517f61b689d8833319440cc45ef800232aa2f4c001165916be1be8b4680eb025c03a43f187e231322d3c36d17ad029632880a48b1f0dbc6e7457f8002288a2b7c00110a10f6616683d88ab7235462e4481872212022acc5e31429155632a87388a9f19542f743c586ca0f1229ac20b165114ce0008d928a2717946d645118002144a285c001196d0476328811c899f01144ad44af80ce38c2256c6510de912ae3358a8e892f0ce46db43dd80022022180c001100d0bb62a089aa84cf37a4645421385ae30f20dcc37b118906ae16682f08257050c1ab40b5836a036409840918c620f72001c091000619dc25480b50356269419e85f7065a21f463289131a5226642118115025625bc67387b50eaa202455188f9020e19ac1bd8266835702d400180910cee17cc19a8c6511f20cf4196899908a221f44898d290bdd02d60018091016a11442fb832d18ca084c0d584250802107c0dc80df0d221d3416a8397058e272411b830f0e8a266c10f89cb0bb2166c2da821111b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263c2ad88d71932070c1b88330837301741bd864f025e070c19288c70b1a0dc41a1406d816e13bc50f806d0486000c69a806b030608e40dc8107132223cc6f98992848700043258cd2837301741ba81b9048600040018991113206d419888d6848723e412188f2847323b44b48001000501b605b8c650bbe13bc50f806b024e19dc0368d35064a000c4b481011326243446b805d020e0ab457e41b988a208e2091c203160902de0c1806b0cee06e40838661016e273c0018123116623b44b7896b12d20d8410582d112da13e42a081bb12e236342cf41238cee02dc4e780030372048c45d88b91156109c45e8d0717a1048e05b805d024609d435088f7133e3814290427584ea070c47b8bab11b509d613688750ece1da450689b7072226645e8899e84db23141b184aa83cb19dc00288f28247017433b80b7139e000c33081b90246079427c8541037609b413a81a5036a0f542cc859308f6152c2058521134a120444f85e5082a03e421d840f0f0212fc3d58c9e8a43082c2f38beb0721102e47c8cd3118a179c20a896312ad09d63308677139e000c0f284f90376017413a83610592102c24080c7164d120627c81ed1701102e1b0854100ba082c2f383310c1a167446f42758a820f1c47c840b169a0cc4633838683cb01741e388f3132226344ba894d1a660b2410585e707221cfc3a387450eae1bcc35e834904b2095414282b307aa07946a08c7b0269048e2b9805d0cee02dc4e780030cc206e409184f90a8209d40d285930a961a3440b87710e92302446288dd0723082c55b42758a820e4443a840b07b509b64cc88f51336082c2f383610b3d048e09388f313221ab410582750a4227fa05bc123016e22cc4b5826d12da1a845d9846084db289c19281e9120e0f1444940b78246163c05b88bb117a070c3508bd1156a205a05bc66100ba02dc5e5826d0d42267c44e83650662236a05bc15f070a286419286690686311405b8c6884db01743308bcb064a15c413683650902334408a89108ae3226c1b285708b1f048c2b9832503d206ec363805d094206d41b285710b1a36244d88b128b1b244c19888c68ae3266419888d88943226c4448d8911410e4627c876b0dde04dc0638acd03da0a2e006840e83d313e4145863f19c9048e0938677072207a428381230d4211de6af8003131d048e33b8a1f0246000c4c6898f17660c9448643918cee29bc001896883d319dc03680031172264402e88d706c60cc40da81e911310cc61568ca312ad07a6145866906d506e61c884a903d20cc42ad81b9116623b44b7896d1126082c350847683730e440f483310952156c5e581b90d4222f447b899f113a369402e820b07bb035c58241b9872207a419884a90ab62f2c0dc83dd11761b1c441823d8aa20dbc06b823d152630621eec4a90ab619ac1ee867516e611dc48543dd80ba0d7c1ed8b730ed60f74391889f08c619e20dcc66b037219d429e8a4488ef0dbc1ee41b986be12ac0dc4331824e13e42a08375185a128424f845f169e003400b880083d30e44254866b06f628a419283310ab619d45e5853d05da00540068a6b002e31a45c286a10eca017408a82ad03d10cc648988a9120e24442f3805d03861a841a188c706e20cc21c8c6770722273c00188b911e6163c4b44391824e19dc1928b3f000622e44c6890d12d236244c983910a0e287a1c8c1270201060e03583910306041a104c42119d1060e1cb812704120cd40c181ef08b713a419684319ade27f20f7c4770002000c1f5418384120e5c0c1832d120d060e1cb8209066a19dc4e7800303061a841f58501065a24420c1c209066a0e5c1c4812708ee060c218858c83070e241cb81270306057c1be81ef0685060e1cb8209066a116c23b850117960cb44638913121220b44878911042222242a880d703062c12280c4f902d1116e33b8335139e000c1cb83eb865a2432104c1270cee0f1c104868707d623b4000800308b625a21f5c12704121a1c33b83c707d61a8433d83cd079e116c00188f3132222e44c7820b0bce01741ba82590d6e22621f5c12704121a1c1cb83890cee0f1c1f5845b89d212746168659067e0b7c0708a0b0b9610821f5c677078e0e641f5800108a200121f5c35f11c60b7c14c8b4d047229021ccc677078e0e64000800500060dd46328991117222642ef805d036a0cc446b439988b62312104c1270cee0f1c1f582090d4219ec001839912d225b446a84f90a8219646408621093e29942c880850ae10e661f582090d0e19ec1e886a1072e0e242808399114a16bc02e888501ae2dcc582458f9322082c2c7439987d60824350867b0d0e140400183cf07a219fc1cb8b5f0b1e2354363805d160a035c44482df07311b1e45e842789f215046958c80873301743638427160a035c44f8895113a0e640dd88a08d8f01744cc889b12ae1ade06b8cbb0e41163e33b83c71172001402e837519ae2262280c003072e238c45388f911de20a447a88f311ee0b7c1cc81bb11f50fae1cb838906be0fac09384310a0216362d78e088a03049c462843186da0dc447181ef110d0fae1cb832507d508261cb83890d0e10c446888c50b5e2294442805d19ae082c429895913020822218c6870cd60e5c21889131152241c47182110bce01741988cd703862224488837d1bd910c63438389024e) (ReplayFast.packedGroup 6 0x41c1c585ca870324a41c5891086cb00a451585e885c7006c1af80291456314a170c01b071200a4515835f0be507e61b2838b1111006e2c781f9005228ac24983890d3a152c22088f70386006c44380d9157a0b8447d81090ca21b12170c01b0b1e07e425484c90702238c1968389005228ac34e83c7157a08fc16f8387148a145433a401b8b1e07e41c088e3065a229c1c4802914561a742a5801b118a2af447d8651155e1eb447c87d300c5006e2c781f909520e04471832d005228ac08488a707121a7455388e911de20ac26488c5157a184c14c82ad11f608fc1be82c505c20b8c47287eb071a006c5228569012623e404a859d0bc6081c63d822304ca094c36d87208883163c0fc8389088108fe34e823f0645110669f8a448703163c0fc8389071623941c088f7022a19540148a2b0d3a152c5e280d90882221a1c0c115005228ac34e854b0ffa1ed436180b5070117ce33a851908c917a6153853f08c916260fa8272894f0dec2c440778386036405a80770b5d119622f85e883f30c940fc423f854208fc0f9c01303e6192428e84a683f311941c484c90be600a40fc860d179600a4515849307122af434e854b155e1b143da80d90d861d544448895111e228409a8393072a0cd4441822919e60c4a306ca2b07120e1455e8a7f0d3614fc3028b81170a00345e38015002e0cd43f089df0f6507e61c484c90be600a451584930d3a120c2a581f9036a036436245f3957a37ba0fcc8890716041c1bd81f889070e146df4465805228ac26483890082063408a8909069a2af434e89151bde152c2cf89111aa6172c44480d90386124c1c48bb919721ea43d184150d861c143e3818b0b5e05d42c3814308ca120c6aa8795020e0e3436045cb870a36d22cfcd3f178d163e2c7838b0b3e23d4192890e8b3f163c2e58389005228ac2cf45cb87120e2c2e545e9802a19f22c6ca970b19172e192802914561a742e1c567178d162e2b3858a8b5f14bc0b9458f8712199c2c781070d3a159c522869d0ace0b641bd8675002e25ea2cfc69d0ace29122c7c8f5124e0dec16c8a7f16de31a22c6c62b0d3915c63388d848a1f061456444af840637dc3998aca895711bc19843ed80020fb43138a02894b13246e38bc317d906460c8845a818b20fc06289c4830b06146f34481952e31da23bc5eb168511d6427897d0d6a1dfc0a287470de61cfc3ee82c701be00045938131060e043423086350b4a324444844618b92170c216841688b706140c686c48893037c0a28427822a3772205c8f507ab1cb445d43998f422d8a1cbc4ef09490d3619a88a8866311b45d28978860b1a7434d8565119d0b462508892833b147c0ce4275866a22ea136c8a3113a2284561889a84970fc42d9424391ca2b2c49588c883f319ac33a837512fd077e1b688d6835303945ad415b801e001c3f940e1861e0c44117822d161d02de103815a8067026c2fe82a913e100a60148cd501c200cc01484f3066a17ec1e380b718ca09d2019c1a9006501ae1768674806719dc1218b3f000601ac486898d072e04540ef81f90d4215440194243865a03820ffccb511b5038607081a999aa00a2070c029198201ac07081a90cee07e40ff86a1064a2cfc001898d121a15441cb8e1f08e908e63cc8c0f097d08662fd86b082e3053c0b841ff8cee0f1c4e780050cee19720fcc67708ed038607088b883cb013c3e98b3b0891077e01484ff035217ec32c41b9890e12bc53241a9805206a40354183866a09ea0b3c05d066104be02c8c7a80db124c4998774806707e4584830502f900a6035812700da059c22d812f02ce01b4120818300d608640f28107065a00a435088f71b4a0b2411e40298cc219dc4e7823903fe0d8416481b902be08f40e189e70ece1dac4eb8757141a376c3778c3906962ebc019868d1a82143c2f481df154608b4014423d932e267c4888b0911b61d3410889b71a1907fe47a88f71766238a0f2c4a9065a156c12581b983721a844cb891103ca22720dcc23d048604540ff81b91139092e4438a890495090e47a8633113508f6471890f122208f44444239920e23b44b581ff12d908660b3850100d907be2f9865883cb04540dc416780da0f1c097816703de193c00181e5041317dc6324167825e01b40c18166837306d406b857e82cf0f1c33b89cf00060794479806b131a26440dc889906ea041c16483eb16121d344db8167156d06e606b83eb022a3222097c33500d9038600181b90002229a05bc243000501b605b806b024e19dc1e3806d025e0824453800101c20012104c06d00d602dc09381b9117213a450f8421064a27f20dcc0030c9e0862097c12f114e00040018d35117104be69a8325117222a4327800280db02dc03581270cee0f1c036812f037203862748a1f067e108407041b9825e01b405b818300d60f1c11c820903861a840dc810704da09d6479800103c909b65fa826c837308e410486a103720d7c1cc4209933e263c2d688f6837319ac33a82750006000447c88f705322f24443412f80da02dc03581270cee04bc2748a1f064a0822097c06d030601ac16881b9020e0d34350898f0006193c097434d85a201741a68991131e070c46b833186c60cc21a6c003069a193c1928343070a2222168c9690006193c23041b98cd60dec33a82750372000a13ac05d1322)) (q (ReplayFast.packedGroup 6 0x29ac0068b81002a005c5c28cb50fc20fd467b409d8052120c19283351106099c0938397013909b62b98a2b1c4209b2092c73f0e8e1eac38987a702490b462b4869c851b17ac67f427f89de0c7a0f9c1d315310686243856309d9066e50f85eb0c22176c2eb84db0ab906461338cf70bee184423b8da306b2332c4dd863d047629dc68a83c282ff13fc32c85fb067d05e647d854f122905560a28143858e1cfc59389d7025f016402980e08257045458489ad061a36ec1694129993a0f5a092c1a50926194420a811d09ae10ec2a5812908f62d8c2928594813b09040938267030633dc1684077943e17ac3088d5d19d901d656b8c83120901ce0bf843880630cd413a88bd04ce0e5a00dc0310052006c597801b005200c459e801b0052228c018835f00e6068445182d713dd01ce018835f033500c6018815f078e01d403b807306820e1a039c0290036049401881b500ea23f4224891701b2124c26489cf0322238404e83cf075a04940da84490052006c4b0898910b612bc039828d0a5629340bc409d836a169c1d64077803600a403a88fd00620364092849314560e2433a85251b822cdc3d482c505921c14497812b02a901d6014801b145601dc4d1809d00e901de00d802900ea00c4092802900360e246aa83250286245c08a807680eb24bc1c58325122d00c600d80291146049424984c9145625844c4885b047e23f44e780df03220e3c1be8673125e23841c6877505921d1c3a286f30f4e1cd45708ab300620f441e78b27192204c403a810f04fe07cc132812e806300a400d892f0eea26f43b5838b122e12a409383cb034a00c21e5c0291c060eb619688c2871f28ac70c426b85922cda11fcdeb054d068658e892e8337006c0148389122e0e2c49782d90ae105560da80d902e5049600d8029133a0494254815511fa0cb4660877280e7037c014801b12c2262442d820300e612bc5658cd7051a1d1c02b86f30a1d05561928124812f0364361813701b206d43618705016a05cc0ba80970d450496014801b122e0e2c497899d14560e24254812502aa23f459880290036245c254838914560e2c497899d024a055447e81450e8e1d143d389cb198225cc470894f134d055616c8d5502aa129a092c0290036245c1c5892f078e28ac09383751146027447e82c706de207c3a289cb18ca13bc19f81ef048226a44018af5134d02761bd89c080370e2401484a9024e006c00080df14562a9c34e86050a9602742648493094a116c1f6812503862f14087819b018a0cb40838361071a1dd4164873f0e8e1d1459b8c91164e1eac3d387350a4a14b429384d10662291c33a842903e6068402b88a483431ad463d8a21099e1e4c2d286028337027400d8029071228ac34e854b0002037c0928bc5021e04540e181270952124c1f6845b094a24240d0835f0336041c1c6877505921cfc3a38745166e324459387ab0f4e1cd429684d1148e10a40f988c6834319d428c8bc68337027400d8029071228ac34e854b0002037c0928bc5022a382c4448c490f521d2456588c70422244a092c09d0926132401483891456006c06f84a9024e08fc0d283cb07a209ac062810705922cdc2928031865a00c2062c69d154e03140cd81a1107e0494009829c84d700a400d8a2b013a08fc1e581f9036a0e241758911111234fc1ba8abe847f049c254801b013a00a41c48a2b0d3a152c24983ed01be000422d84a509921b14084810f04d603140838361071a1dd4164873f0e8e1d1459b8c91164e1eac3d387350a4a13441988a47156619d421481f311b634fc5c241f386c20bac1e3838702be01d40f9827f050609941088cc283e7026c15689f0818b1a7455382df1a120cb40f9823f053a173c062426b813a006c06f8493000200a41c48a2b0d3a152c36281150b3e24420bcc0df075a2b243b0875f00de05e437b87470d7e347a04ec389013a070c1358c77132d09ae0e18474813b006c23081070eea1d1439a87470f921bcc164838f071a0d84135830300520e24515869d0a96120464a8939013a14bc296854d11b225e4196807511762d7c15682828a9b0e2408382c906c2159c5c0800d002a005c55e832d0fc237c43d9409d949a161c235809d07bd12060148a2b08ea12044cb4475805228ac2c6446184d600a4515801b01be0e2425482df0be60d7c1be848108c2265c44d832d0a5e292c376893902122af411f4461871209ac0148a2b0d3a159c16f846484d700a41c48a2b003609ac1af836d12ce19d2135c01b05d600a41c48a2b0d3a09ac083838b1a42243a135c029071228ac34e826b08c2170c487426b836a070c1358bcb132e162c622426b952e09aa230c01b072a0e4c0148a2b0712120406f82c7164e00040a2873f13ae2b4c3a387c90f4e1afc1a083890d3a152c2308979132e11d41be889b0a5e2ee42d785870a9a008a23ac6750a3231a2230c389154e2af40a2874701be0b1c59380010e7e275c56987c90f4e1afc1a0854b0c0a159c660846106fa11d444b852f177216bc2c3802308d6153604e854c88eb037c1638b27134225b402c847488c3330433a8017001a00542928b8115ce1d92220c52514fd0b8e2de85b085c31dfc23041f9828a1cfc3d589d7058e2f0200dc1f90036383417181f980360b8416c82d7088207e4083444185c20b5c16c80291456) (ReplayFast.packedGroup 6 0x12a42fb86590a0e1094120803301b206d400d801d120620b448788e31222244c6d38c4905960b343d487710e921b0c1eb8acb026e026c10a86c8803b036400d80890a5e007402180d9036a006c4bc8951033e23d200ec0d90036022400e8043873233e200ec01b036a010c06c897911ea292c0a282c70a161da43a68747164e0c3c08883d70d7e1e9c116822f013605d400e82fc8113022447b412980da00cc094899b02862452094c335006200cc0da801b02aa04a448788a9118e124c156812d938e2ee2094c14304ea236465a899880db04b46608031006601b44b8890712de0e8c459406d80da23044d28bc9134101b60da801b02aa01b4094891280db03640364129917e237402e85e504520ab409441559222267c0ff88bc825b330401884c9006603640da801b025a00040aa896d128e25944b8890712de14bc0cfc2c714962c9c32f87690e9a0f5c04d80e082ab03640aa89a51342245457689f50289055600080d9036a006c0aa852f14961da43ef86ed07ae02d409b8d4100b2067c48489130b3a2bb42f080979a3a025c3d4419f81b214bc525874d028a0b1c1808747166e08b411787a707de2c3c6c0898082ab00044aa897d02aa2442096ccc1066a00c401980d911da23ec47b88f900db04b45764031806201b4133828c80db0684264819f006200a401984a9024e0cb45308a2b018a041c0368971116625bc6f988ec80db03640368c5f0dda26dc4e1877515d223e2036c8a700da22fa0d0c19f006212a4196826714c209fc205419f864a00c20a1c0291456036408a8655016a073437681a1020d00c60148a2b00660f1c0c88a61033e00c40da801b028607cc471890705aa244a0f9c01b022a153c476847f11f1050e6f780d9121e25e44a888f512d6266c0a1894880630f1c0c880291456067c6f78a610ae603642548127066a04040838031039a0d344838c5f0dda270c5748912839b006c1678a248063049c018801b121e266c4b582cf18be1d2c56b41bf81262a6430a869a835b2a6418241a193860dec6a88b62833f2a5c2b18abb05462b0c048831f078606840cf842109ca191c25184648123158c54b84c9077a13c429d84a30a460d4433a40778822002c2d5403380ee00cc0e680911796006c06f832d110617f44424091805228ac019820f039a01dc08381bf065a049c25487750e8e1e9c501873f0f5600042558dc7137a1dac37987570592037c00d8091038624e464a87bd07ae026c0d68493021e044c5598d4505520aac45241ad91b217f445d4091824e12a43ba87470f4e280c379873f0eae037c00d88db117a305c2fe81ad012106fe3ba87470f4e1bcc39f875705920c0c06f801b0952049c26481f317da280c2928b37162212541a58537127204c44be88db035a06fc048420f86fa0ee416f85f283e712d408387750e8e1e9c379873f0eae0b24264830301be006c660832d03a6070c49c87bd0a6e0d2c3188ae11c7217f445f88b71165074e4cf896d0b5a22f2062c3b9018907360e6803300ee0cb45308883112616b444f4091859202441a4834b04c21b6437d87b70d12083c59b41cd80520dd401980770036073439f87470e8a1e9c4e58a2b03e60dd408382c90f561d5c2b980df00020cb40e98b9709262d8c3408ab30956090a0f9c54504fe2a5c3c3804d03e5090e04887fb06920d2c300850d0d5d024633186650121074e2a2884d18d231dc54c856103a627820e6c2eb0eea090a044c54f132d00ce03b800105d6006c01483c7024e00cc447889511120b1c0a2854f0e7e1d1444d89d713960b4c1808893043e09b40cd889d114204bc64a403380ee006c019853f039a0f1c09382eb05a614fc29280df178e2e040a28089001a00543a387650f4e2b9a019c3c7003600a4515807706ca037c00084a9024e12d4083810b0eea1cfc3a389bd13ae1d5c3d586f30f4e1dac61c839b0956280c11e81c3192a24e43de83d701360eb4249854f148e044c64288c71226100401943ad8036243c46c8999022204341548d450a5a1c221cdc077005228ac1e382eb02a50d96175809c82a712d455f84eb0946159c29186130d3a054c1e141cd978e153c634409d86ea027455f81cd0ac20d9469f4197952e158c3c3819706cb2aec15183c282170b1c16488fe813b15141ba8abf0ac227ec55d40958d360c742bc4077821601dc04e88f70386221c462829906fa239419688a700360ab41eb876b0dde03443b487d30e621d9c3d588e911de20ac0148a2b11f2059c103806311da09f447d8cc104ca098455e8611051a23d454c86990826124c04a854b18f6134a169c219067d042e03b8887013a23dc14c88c506fa239433988e3059e00a40e18a2b0036049c47c8a4506ca184430c86590d9e0b4c47a8b091626275c15482b10ece042c1ed436589d61a6447a854b1919042e28488e3059e23a441488ef024e23ec367859d05a623d42498b09191a181c3a685770aa6198c4e1810b09650b4e25185670735027603b88870a8a20ac52285611576184c30d89770b2901de04e82d3064a22245e58029145612a419a888306ca0dec5fc888b055a1ffc58988a100ee226a1b2c335110619d444f8549110a145465a86990c22228216bc53f17010b4e16982d706c90b4e0148a2b05a50e3e32a8292863f065c1e142d3870a36d453f83350a7e))) (q (q (ReplayFast.packedGroup 6 0x25ac00082c701ae067c39f8747164e1f74379805300b204c404e811112a225e4425838907260c1c5538abd161e1ad4302899b0b420b8205dc0d7058e2c92044c01b011217dc05d4191836a006c479898d058e035c08a8d8681c3049c10c80e109d204be32c8dc90241038600d821906e206d43338975129a25a4479806d00020b1c06b89931322067c108859d0bc20382080c01b113222144448cd5066a05a4068888709d2000444d8115113e067c39f89d70f5637441c48db1157a152c70884d881c31cfc3a3802b164e284c4eb87dd0de6016421480e102620c1c31140bb81ae27243a386f3036a006c09386d1078e02ec0c8807d02d102ee05d8cd514c2263a05dc4210176263c090899681772fbc1cb898c80fb263c274899680731a6c097869c8013006c0048667041e06840838a95065a22e445382c9117e2e5c17787451396002e66a88b3100a230404b841f051900260af801b0cce068400488d7118e229441288cd118a151c46a8a79058e041c1c588dd02fe236408a8dd10a661d343a980c701b6032c4db87590fa61bcc68682010d561cec00588db03862c4c5c2813501360ad4284807d050a1e341a3400b97de2b341fd8ad48013006c33381a10cee057c1e3800b00122434454845711c62354083891302fe084455b874513963354483841f100a245455e86111a2a0f0c14f8cca80170d7c1b6830b11e5002600d866703420f1c09381ad11aa041c0058009067d00ce4eb8dd080130e2c16780390386199c2a3817f11aa0f1c2fb8cd5157e127c080809d022a374458980330ea60a9406386f3158e04d4207804f0011027620f899912d608440cf873f0e8a275c4e58301100a087c4cd8611199500e62a3817f0cce0f1c04e823c8017006c33381a10a8e2354167838b078e229c05d88f7038605fc47a811516122c4c3a982a50de604c409a85f719aa031c0278abf158e127c207810100130024005803905d2097465482a10b560f0c55e417f89d2127410c8c808177049c27c817f017607bc64088ed11ea37bc47d8491022a2c2420a8b9c835b006c33381a112ea25344798001058e06b40e181e71322067c39f8747137a275c379876b1ba20f5c4c682b1198201b44b489931a8203820f3c38b039b317408341ad8036199c1e3809d131d06861538547066a22e20cfc2111a1905e647a88ed11f610541c74155842220120a1c4e718e504de1c48db10d3604be2a586051ac504b646b850111b504ae4868501122104a621389c8811323cc28088f6803700a4044801b167a022400d8029166a00a40448a2b047d04062b48d1081a302d470488c4816b0dc41b68886812314b429384b10495022600d80b501222a2c0444091816a23ac00d4089816a006c70680b5005228ac00d835f0cea12a409382d90be60eec04481830a92145c28d80d1038d022600d835f005228ac16c85f3016a19d42548127012202242a485070a2a2e8432c4089824e12a4044810081230ee41dd82d90cea02442a4851b186a03462c4835a816b00a4515801b06be19d429f80b5005228ac00d835f0cea14fc0688bd9020d03460148a2b00360d7c33a853f148a0b642324089803602241b7836d110a00a4515801b06be19d429f80b586da2e12044c08900360cd4706408980360d7c19a8298806704542bf401d8946159c26f401b803a00a400d80891346070c05a88c301a20c9401940d191fa037c2fe88e0816b0cb40194089803a00a4019832511fa12a41968a610ee500ce014801d12c2262442d801b122e00cc47e8001028a0b1c285854f0e7e1d144de8111133a275c4e5876b0602087c04489a3038632541eb804f01360a94124828719821aec46189730e3217dc097825d046607dc0f38a57134d022600e80290036245c01988fd0a9e26742548cc118ca17dc3b940338052007448b89611312006c01989a303860cd446188e1055a0f5c3b3876b13ae1eac377872301a204ac4ce8cc112e601744ab89a6806700a400e891714c225cc19a88c30066267408a89a708fe120c4514033805229844b984ef18ca287c2ef89a71352100422a88e0806321bc0d6401d8062049c254801d01120cb4181803301b206d400d80290a5e04a40008a4b149a1da43d686ed07ae12ac05a8137013628ac062810704d61dd4249874711761afc15581a707bd04a600e8089064a00cc19681b5003623d44538493099604b2018c031003a0c94196803301b206d400d88f7117a17f446d4089803a022404bc28d143e066c30884db063a1a7a044c01d060600c401980d9036a006c1968cc1011204a4297809707ae1da43b58a4b0dde23b462f88a6812f14bc66080d9012e270c52584bb1bfe23b204bccc1099203640da86ed016a04dc04d809711da22cc4b2824d05562b2c35187470d7e16ba04bc6ed0fbe14bc66084c901b206d462f88b5114e230400088bf0b3a2bb46c680968253074c47b4089864a007601880290066057c25483c7024e00740448129145617ac50f8611157a34542838da30d320cfc2b682b90a2a173433a8a77070d04a60188089003a00a425483c7024e287c30883350a0e33dc2218b6914562af468a8699052e15b41e185151b21022600e8029145601b62f58a1f0c2213ac491864508c9007600d83c7024e01b46f781290112007419f408982f2266a00ec1270062) (ReplayFast.packedGroup 6 0x239c19b886b066a22b402e85e7008624fc480802d018e24dc49880a5127610045e4888d01d21fb40f0844115ce1e9407e870f128610e42f5841319d903f6114859d0f3e1ea43d287dd0d861ca44e58559031604cc12b820d036502a64808043084a031c16380fd024a250c210859d0bc202a408f893d067a048449d84010536359c0ff411f8bc217dc0008415023e04ac09f886a823f031c39f811e825704543d5838f10621e2c26c40a980022404021893f018e251409581f519d221ac14d893d1392105408a873f0f5602a2092c0c7008603f4480893f084a00b419e886b024a07d414d8a1f139213a43a3893d083e1bcc67c8141025a2232092c043018e03f42128611024a107c27589d2824b18442fb8901018e0d646658389043e0c043a689b7023f0a6c4e440fd920224fc21288ad01ee250c2f5807919da107c07e8dcd143d03f60fb80a5127501e6175812b067d010e063894100860cdc19e850311ce22b4197890100f203de586874513961af42f3820b0b3a36a456784290b65010e07b8267008624ec4a08401018e03f449e84ef064a319450f8c1d0bbe250c248859d162d03f6021893b1282031c19280f281ef239c14d8043127621ac4a088e70b5a22b40638209127a08dc1968900808721ac4a08573005a031c41a893709f206ec13389430b3a17840218325065a239c456820b053603dc49e849d14221f5c08f854301fd03de20a805d041600042f0859d160a0bdc39f87470e8a1f7437987130d7a170409984390876044c1ff809f18aa1212021c4f904ce10944808121127a05a40dc40378bca017417b812517e500b6021893f006e00b4063894101ee239c14d80fd12020b1c0c1893b03e6287c4a1859d043608cc49a84010bc207fa119c5f50899086e6b388e683ff293c17a41f389fe13bc49a82371279060e27c854113a6127c3cc40fd85360cbc1968a6110d622b449a820b0b5a0bdc49d87450376272c5bd894281ef2504021893f01fa24ec1928337030624d413380c701e624f42778ac113a503ce19b886b12021004249811518c60174077c3351159010e063894101de0cdc07e80f710d624ec446852f064a24040798043127903ce19b886b19820cd449a8bc9115903be4a080c711ce07fc07980ef027e24ec44681f3042b0cbc48041ff91ce0a6c00089410ae6031c43581ff02be03e449d800503ea274c29f88cb14fe12d410882f70e7e1eac10081ad051a184404b84130d3224f42a58ba48403239c14d890102a607e449e413f827e19620ffc88d11ce0a6c063886b020606dc0c9890103fe1d044e441ff920221ac063888d020633e4052893c83270cb466a88ad126a082c0c941f790d6240445686590be216b452d893c83eb114c4a241f38bee17d44568935161a27d4576412b866e04aa0dcc8ad10d609ec50f89351b12250a056c48b0c4902a62a884d8804b121c012854101fe28e453281b9002602b405489bb0ba6086a044c32d011107be164821106ce0bba0f3c561157506d629e862c835b24644a1894111ce0b246b4874513962dec0d0c32d115900160008a2b0cce00120c9c05d1609064606c8cf8830300a44ca801b110105e606f80d71276151c446417189fa13a44358d8912790596274841e82c713a45b6413789ce2db2097cc2b0ce904b607587ec825700bc00088e6821f25044658207115904061c58c4281c3082c12c40d588e21fd430740d1802607d40ce835c81771ed43f2891e811313a410c812e80e737744e44053880a014c039400b884606e2004c0bb011200240688883114a0dc419288a701ae2e5c17b87451396229c45f8b970015034619680888177006c04488b906060faa044c0090112220c452837101a202ea064c66706f60b6433a853d08c902ee45488bb022a37f433381b5003622e466a88b3083e33dc460841501761bac3b387c3026204d406380d50192016407084f9117a195c45f8d8d0b3a33ec09b822f045a0f5c45882a50aa6358c26c86050f6a18940c9847b02ca161a070ccd5116622ec333865903da177c45f86c719f616742b9822f045a22c40c085530ada2a446b140d1803622e409380a4817704543d5838f09b2152c6d840a599aa027627484308113002400d8101066a022406888c511ae231c096816909d202ec46c4089866a06d4333801b06e202244868903105a242409588e302d233542b9800101ae13a4483890f1226084417b8cd70e7e1d1c3a289bd00a601643ee86f30d7e272c3b58131021e044c04e838907ae0aa463d86d501020b2c2d086f70e36201448a82350c22345437186990ada099413c850902e102765538abd0c0a24542ce85e1199902261b880e1032202241b885f70cb213ec20f81b50cee199c04e8655022a02ec41488ef11d223b447c81790dd61cbc3b387c30fa233e409a80c701aa03240278059014a0f5c15282a902c623ec30885db0c4a1a6410f8a4508f6152c1868509158e161c3a983fb0a62059438a86d709b228842168c5082c7032406a81150caa16742f0841519f6087c116825d0d661aac0fb87f70d76154c26c8d630f6a183c0c985ff02c60a02052c8e911de20a41c48393072a36c455e86d50a9623ec353822d014905e64768115083e275c3d581a102f20c343088e3e834319541c48db1157a152c68288fa813b0dc40da88f51332)) (q (ReplayFast.packedGroup 6 0x239c19b832510d6240408f8935006e24ec04e893d130e03f46c48945128606ec49f810f115a24044a089371262232c0978551022a179c02e81b7194204d415786eb0de2275c3d586bd02fa135412a83a90c6a126c0158d02806f250401688e7066e21ac03988ad064a047c49a805d120200dc49f814b021e17ac03c8942806f250401688e7064a01cc456833710d6047c49a805d120200dc4a1810f00f3167420085e70d0a2b3a01bc02d11ce0c9403988ad066e21ac08f8935128217ac632893d01e60364097402d928201cc456812d065e21ac016893b0b5a01e449a8a61127d00b603988ad1c0204ac48c82c905360bbc3a289cb0d7a04b4197886b005a335449a805d0bce095410f81530cae13a401b841f128617642cd86430b660fec71784c482a7335449a8073115a3804095891905920a6c1778a1f1b2a250a095c29b00e622b43358e011282274c096832f05be21ac095874513962dec4a18a1f027e054c49a85e7030616c449d859b1401054e53084fb03e904fe3088d6a825b0a6c1758073115a240419f813f0cb204b4071413f8bbe17ac2fa8941128624d410589eb0b3a1cfc3a287dd0d7a272c66c412d80e622b432b8dcd006e05c2039c335067a17dc19688e710d619644808073126a330453084fb127a24fc096893a80e70cf4435832d1202054c49e81150bee196419a88e7053604fc4a281ad127613e449f894100e6035c446855b1232232c0d9c1ef10922a8a0d6c93d10d6037c0d64153867a17dc32c832d120221ac19a88e709d213bc49d893f03ea037c002829b028a1d1c3d3894115ce36042928153111906b611b89408343035c67c41938bca12b459c825481fb24d448088ad127a107c6c480fc827f109449e841f03260cb414688ad12862504105813e8327000448082c703261cfc4d94193822a199c4eb87ab16120e2434e8abd0a9634144a14183880216dc2f381a082f3136c20f417199da250a08fc901048217d432c803709e613ec27f8943127a261c49d893f023e1ed43618191025a04bc473412d8536333a03cc171126a17d432c807909e626dc09641718fde0c94473412d824e15cc2548325025a239a0a5c33710d601e41208835126e250408781418bce311c3e989c305760584066809080f315cc01b8943048219643d686ed0282052c6fc8079023e239c49e84f3126a2bfc097414b806e250c3d681411202090432c861119ee104c67a893d09b61a6433689d2828312a42b9832511ce07d43088d6b12320a6c61187470f4e199c254832511ce07d430880df0002049c32c88371a2a1a640df854b012e24f4283849309a2291c2e6848b08260fec0558446823f240408a8b510ffa104c2a88ced128900de32c803711ce0c94480833710d6047c49a8d89127a13bc49f8171127604bc5e48940825f22346008a81025d047e01b88e7064a240419b886b0cb213ec27f84f3127624fc49e8c2b020a182c44641058926367c0c840379c0216e432c8105126a0a6c08f81410a0613e4435893b01be00da0a0c6590b72041449a829b023e0bac41a893f0282038c33b8215082a17940008229058e313c17781190e7e1d1c3a287dd0e261af42e285c71b9631542d180d4828316e40828935053621ac4a0813f9b2a04ae17782f70592035c0bc83a51231047e49e84e909ea24ec3f7886a820b196427d850509fe13cc14d893b10d6037c49e893f03ea0bac6678acb12021d1c3d38b631892149400280c5035a29fa060c4150bca08a4163800105de1cfc3a289d70fba1af456b83130b8a2b3c1d483a7022e16946c740bf8d061fea05ec0010b3a178c6b68b7a815302ac043848b0c2d01ce039856f036e0e84446855b1231010e1d0856e805b010c49a85f50cb2010c49a85f5005a13ec28284ff09e624ec435893d0152239c08281030026030405f80bd023e152c095879f0f521eac3a487fd120204b60fa886b12760a6c00280c518462462095c8e703ea24ec00084931b8214940028ca9096a232c10089410b56246467f81ef0826049639f87ab1749047e0fa893b0926047c6e08525000a148c4e9411f8f3e1ea44eb8749023e246414d8c22823f19bc34e83890772374a054c941008624d4279893d0a0a21ac1928901022a261c27d893b092613fc49f80c7126e24c4054879f0f52275c3d587dd0d861ff44d781330aa2154c4a28335115a03bc20980fd99ee250a077c22901861564189829519e502a62498bb916c61494600812e8087250402180a9064a0cbc435893b11ce16b40d0404381521094063832f065a21ac456805d008613a424e8a1f064a108447384e10536082c08480e993f20bda021c0a9065e21ac19688ad00ba179c021893f060600b40638835126e24c449e80e911ce0a6c105819305ee06bc0db81c10e8e1d1444686f30d7a272c075813301c209543f6828703c21aec63d87190296362a074c3250153031c05488e701d224f4079893b01de0cdc43589011b12250c50f84bd05fe04ba074c0a911ce0cdc4358043127e109419a88ad013a24ec5e48bff023e251405488e7066a22b4264833710d62404021893f005a031c5e4888d01d21fb407e8ae70a4a04ba07ec1e1080201742f3893712621e7c3d487a501fa2834361870f12862b8c0c5837f087a10e42f585a90b0615ec20986dd0baa0e9c714411f8152) (q (ReplayFast.packedGroup 6 0x80655c803083ef1b8401841f5943e00c20f9cb69006107b611d803083d7107401841e98b5200c20f3c5ed006107062ee80308367176c01841ad8bb200c20d5c611006106962e88030833b16e42d541998b72108a0cbc5b9084105862f580308193004400780070ff2006c41b8339066603220adc3b10cde1a6a0a3c011000e003c19c81470fda00a442e4149884a00cc181804d0022056c0908d891099051e0088007001e090419c87ed00120cf440d4139809a011c71a41378022003c00387ed006636242aa881b0fca0cdc3a4882b08a227aa095c04d0092337a074c2c706de039459b40cf80ba2dfa019c82f06520044003800f0fda00a40088007001e1efc0038011001e1fb44178033000e0044007832510560b241a08d2f009a0cb41468823006237c442a40c9904620ac2d6885480970e241a54033905e02340458083169601240258d0910ba0044007800705be0c8c1d780290fd900c60198943067600c202ac66f0d361a7402a829d06aa0d4c173819c80ab004c172819d06ad00ce0198029135100ce0188055134221645fe853b0ac2079c309861b136a1652018c87f00aa268406488fb0066250c00d81ab005211444c98241135228ac00584f90a820cfc4b880cf0062031c0f68bfc806321fc02e80551342032447d8859160a069401840cf81920c52019c055134204e44c9854102560ca448a84f910fe032447d86590672177c46080cf0992045409b897100ba00cc4d486411142035c69880e8806701544d08139132613e419c88c110fe0ca42a08659019e132448a80a7125a04ac064803311f504de09c80551342264c194854109f2196406784c906722304053892d0256245443f80c911f6002c019c3a100662692067c0551342264c27c899b04de04dc24e80ce827301544d08139067209ea09cc87f12e2032447d8339118216b44d24099813210ea095c35f035a19d2067cc1d087e1082053c66b06f219d202ac0c911f6269405388c10416033c49682c9025622841b482ef0e8e1bcc02a8943027225c419d8cc1065221fc4cd81a1122904e606488fb134a029c460820b019e24b4164812b11420da417787470de601544a18cad067621fa095c05512860e0c0d681470ce9033e0e0805512860de4450812b10fe033c02a89430cd619d45fe853d0a36264c10e8915198206ca067c971025621fc0db80ce8257015419d8942819f032447d89a5014e230410581a306e6237a053c0550672250a048ca59014d01564d28197005226a40b089930332230466a8971012222840de80c911f626144ae8d8d0416068c43f832f122a34343a289bd0d7a1dac02a80cf11be0ab4070825307ae0e5409c4055819223ec0cb8029135205844c981991182082c04888a1037a33544b881a310fe0cbc48a8d8d130a257442b88df041634344de876b0e8a272c39a86bd0e8e1afc0de82ad0256315c070825307ae016c02a8291072a340c5108529029205ca0d1c05d07b9058600d887f02c20cbc48a4161934a032447d8091114203940cb82c71392369c3a3899b0f4e33045778970812305840d18993003621fc06488fb038224b416481970cb20cbc19e84f50a0a2454460899b12e22694200839107b21d1c3a287a71396124c4b888c1019223ec4c28857134a0c542008d8d046e133404841618192068c4c981c1125a065c47d898510ae177c2fb85f5134a23044b8840104160f6455b87470e8a1e9c4e5816101ce2d94048c0910965068e2b98029135207a427e80f10cb2199c0f681eb0c32068a0f4c0291352066446088df055a032447d8cd512e20704496887f021e26920ccc241067a06620e0c1470969065e0648d4311f503261998943019207044c940c98666250c01489a9019207cc1998943005226a44968325122a199c46f833710fe066415681f5134215040f4819711420f144cd41f591be0ccc4a18029135207cc19b8199055a21fc4968363064a24540e18b13014a266a0f9c9930666250c0e0c01b066e21fa0a3c53f17f902e64eb8adf0d761aac0a380b8837f1064267877b044a33820dcc0fb01f906ce2b9899b17ce1e840c841ad8cd22ff20d5c029001226a20ccc00910fd06160db83dc83071b7411483de82fb032c0d540378002128c26e8ac10ace00ba01ac0350821008608a80df058e00043cf87a913ae1eac3a486c31ba20c4c5a882f3026604c40c282911a02008404c89f10102105438d803682ef000416486610ff505c63e9806311ad054e2f586110e1501d620a807482971d443a987110e2a066209ec10b05dd00ce22c89eb133600cc39f412f88b221f2096c1151435002e2a084f7004a002c0f6402588be005c006801507e60fdc25f400b818e13dc51585410cea121c1af8591093e158425f89a711c20fec0058917004a23f410882c705ea1d144e585b70bbe1962012c54114560bfc33a400b864a13dc2a08a2b090e16442af86750b3204b4005813d04f5002e27b85410bf20c9c1958025001504b60bb8a1d03da191c232412b850611a42db40898036049c0048995133a0224461411f86ce0b246f8410f80ba1482079c029018e035c0798cb101fa226c08a810f06f222140d98106821f123c485867481fb0e0c2a38a190c7e19a414584c481e7250444f8073870630a450c4037848a1caa016c415189d00ae03988ad005a) (ReplayFast.packedGroup 6 0x2f3c57b80e083f30844094819f018e1d1456389cb1a4d04b600081ad1402087c162831913da04b448b41d389d207d20e5c001005e00ac0c080290395047e66a897280a700ac01489a7005600a40018001005e06044408cd512e6047c02981cb86be0dbc18588a280a700a404484150bc2070c4b0885b131200040e5811519f604a40298d9b045e08b406586ab0d760e5447082930e7e067a0e5c02911860cb448b411f805600a4000802f0302220466a89730416017466b88a300522354470811f020d063611d822480fb27ac3a286bd0e7e275c105859d0292178c03e8a128293167410585e501ff10045094007876a001a064c66d01fd01560f58c1c809336f402a80c9009104e60d5869a8007000c47b8139066e21ea09cc18d127e00a400188f711b6267c00d898f02920dec1928107031a24fc014800311ee0cdc43d81c71796268c0df88bd12220e043ff81670271071e1c2830a837f0904004418d80060ccc47b415183561a620a4c9a3135629fa07fc04d05a200f2079c2ed047102de1bc82ed11e101f62048060800b013434e400391b601f44c780f3003621ec1e38005133e000c19e88bc800708441b680010006268c05b819f01fe244205bc01b10f6000400189a30e8a0cbc35e8241003621ec48880b70255051e2828242825707d46e6820881ff06a455b889d041e041a079c93f067601f44c7887b01e604ac10c80fe825733040e940ff81fe25b2079c07d01e6268c43d8a2b131e213c4be89971b8a037c0fc802106be11045b140f3933e236c10880f28247149405340f3931e24fc19d887b01fe25b406f899f0002213c4aa8dc5067203cc16388bd0e7e275c3d58cc1132e124c08a8b09099a14442398b51075208a402b81be81ff24fc212833903a501f607f899f00fa22f40148339127d01f6014893f05da029c08388db06ce0b246f88029127e0bb446d80a7020e12a419d887b005207bc39f89d703ea01f46e28115154503fe4d180ff10f6048c08388db025624fc00482ad19aa25b4087899e827308744b6413787c21a72095c36702560f84164899f13da1cfc3ee8329122204dc19c88bc826f2a9c3028559043504ae1768a7e8247268c46a812307620de402a4123927e268c07f887b0012235444e80d719aa236c4b6899f055a007402e85e70e8a1af407040ff867613f419e832f127e22f448882c711b60ab4101836d03ea267c39289ec81e724fc19983391b8a23dc58688bc813710543288b511aca2bd202cc059163d018611482c700020c4c5b8818d15a2096c144809b00c10246114859d058e000406f851114aa36a45b3811502221cfc3a284170fba1af43bf8d1d04b6015c35a4007800e0242076c00701d9032600381ca8127001c100408d800e1172045c0071531020e0038a76809b001c52c4049800e0542023c00713e500f60038092803b0dcc12f401981ae329a008c00700361fe409383f707f20fcc01487bf001200443f5801d007a1fc44e2891d1a5e00641768547038603fc26184fb0eca017458387ca807b004401487bf0012090409383c71469004600380290f7e00241fc83f71952006c3fc812707ea071c19282dd04260064008890b0fd20f14156879a802313a4008403386f623c200cc0070cce0fdc1fc8019158a1fb400d87f9100232a417d8a7e8033001c1fb83f908ba1fac6548a7f05d20d7c19487ed003600243fc801d004a13ec27c8765003201740e181230f35007600380c701ae242c400401196aa1382007c0070cc20e8416783f707f20fd44eb8a0d011e2a8c56b8b09043e04240e087e909ca18142a58692800f051c0078007002200740198cd50ec900ce008800f000e007401e87e90f6600cc181804d084a011c3df82090f96103c0a48555067613f419b87e50fda131c3f587490f9e0dbc4f540478022003c00380290fda011c19d87f2808f0044007800700521fb400e803d0fd21ecc019805d1b12045442a83330fd603cc239403d809a01242748a10803b01340238011000e003c09587f3003a1d942828136803b020c046808b1476003c003801102561fcc19b87eb00660cec00080c9005e1ecc181804d003a1fa401e8208803b004400780070fd60004064802f009213d400e845e807b1f2c0088007001e032400c80331072210c01e86090fbe1552095c011001e001c09587e9010602340458a3b00361fb43d9804d008e0ccc3f587cb0b5a1d9427981378bea2922095c011001e001c041808d011628ec00d87ed0192006401987b306661fac2f887ca81930044003800f025613e427f85030eca03243f9412b828e00cc181808d0116020c0268011000e003c3d9812b06761fcc24b87650f9604dc3f4812114760ccc2d687ea826f0044003800f0256013424b876506761fcc3d980331b1206ec064412b800e004400787b302561d9424381388257004400780070fda00a43df812b0fd207d409b87ca827f16e434840a98b7202a2018c13f006103ce079803082a7054c018424d9afa00c203bc5b900ed066e0cd8030812b02540184097812e00c2036c06d0061092e2dc84a0849311dc0184245864200c20ddc1bb0061090e5818030847f16e46c6423d8b9a00c211dccff006108d62bc8030846716e4367422599da00c210eccb10061086e55e8030842b332c018420d9a2a00c2104ccf70061))))) (q (q (q (ReplayFast.packedGroup 6 0x33040498329131a243408a82c704520c4c3a689b70dc90a6e1af88d700920d9c4924293866623cc19c88b90652243419d8877132201742f28229058e167412d871f13ae1f743338c70851b177c2fb81610bea22e44b481971322167419d83290666195c43b890d11e601741148d89058e144c12d898d02121c7c27089d70fba18fc638428b8346226209bc66706d608ac0e9813714fd077e0ef893a821f050c0b7841e80fb080c093807d132a060436f80df128a25cc66085f5133a0ca432c8917028605ec52a407d840612a466a89a712e6017403e82ad021e24bc2ad8cd7114501f6515894500fa29f41b988a280fb33544b9805d1456080c4a2807d14fa05ac0c288a280fb251419481f518d6245a005c00b00f9018600580608123002c04840b9801602e2060c00b01810a1600584788043002c01040ef801603ba0a0c00b02810a0e00589be8503002c351427f80160fc213dc00b1ae509e600583aa84eb002c25c4271801631ea102c00b040909be005879284db002c352426780161ad212fc00b0db1089600586d48103002c040421980160e72100c00b0d75076e0058bbc83b3002c528419580162b220acca2d019d04b61f3822e81f7023c1898b8310d103d644c881f10bd03b62b38878815f218c00d88ca80e708040ec8002802719b424f8219048a03b426080730a46004c16d80f501f60bfc0ca815903b600f4138880e80e709140578230801704b4039800b11de0ccc19b8325126e21cc00d80a512e904b6039800b11de0c94484897900e6194411289810b3a04b43f18715001623bc237846d09b2045419b8872844b01cc00588ef1302178c19a88b483f3186c34c407383f201cc477825f131201b619a866700da0584192841f0449097e03988ef00520ccc49b41f984be24dc03981e711de0cdc32c887309f607e212fc073066623ba077c65301dd02462f18090801f193c007418388da060a067c5e5019d02ee32880ba80930ec4024419f8ca216ea065c36d033d01fe065807e84bb15cc2a442578ae6141a0eec57303b9091e2b9856c8007165c00142458b26000a118c591000508be2cc800283af075c00141d983b2000a0e7c1cf000508ae29d8002843314e40014213891a000a100c4890005078e243800283ab159400141d38ac2000a0e5c563000506ee2a2800282fb140c001416f89de000a0b5c4f9000503ce0ea8002819713dc001407f8c7e19a4079407380160584005807f10e6032c49b801b12ea00a44c4807305d60cfc02a823a81b706ec00140cb80e622d403f8873065205ac4b280cb12ea16b44c040cb8652032c4bc800b03a5032e03f887300e622d40b5896500ba2424163894b089e2104237846d08d6000408a84d90f6a1ec436187550e1e04cc18984370876037c06580db0442179c65f840c82d7242403f887300e622d4005846f08da000410e897501be07dc4bc8ba50f6a1d245868980828713fc001407f867624dc0148989065e01cc005812a80e70cf44398241067224dc0148009131100be4f58be10ab1002e005897500e622d419e8873003600ba039c00108de01cc19887b10e221eb44e187b50e9225e4249807f126e0cec4398dc10a4a029c4908ad911a501fe238801b10e626041978559121101ce660846d08d600044b285e500e60cec43980df00ba10ec3c087890fba1d24096863705e6080c469407392ca1794238846d000224dc00d8873065e242416382290b8e1f943a4805f11a5002e039800b131228ac03f814312f212742748cd5032e25942708c930212159c4c0851312120c6c2324143828633544b2414388de11c423680010bca050c05d88730e920cec1978937121231d41e689eb130101fe4c488b5067a21cc004802f867224da005c00b0cee01fc017414388de11b4235805d0bca10ec3c087ab0fba134431a812c80ff0ce445a898108e211b405e400b88de11c40008541001600a449b80a706522484484866107421a4c40b875516e201fa005c4f908de11b44c4800b17de065c2ef8981185a050c2ce849112f204b465284d080e711c42368073000613e44c080bd02d222d203fc339116901ce000857302d61f0c3e687ab0fba28343a486c300e6080403f867702dd01fe4a5807f108211bc238846d000226240e58a7f09fa13ec274835f10e625944bc817d1a82134426c86390c6a0454177812d0b92091c0f18230840305ac3e686c30f861f743d580010a4a151c44a82011312072c27e84fb09d221cc4b28979195a06840048909065224da0e5c6590bbe072a100c57308de11c4236846b000219dc519802f0c5e18c409684d10bbe25e435883290676065c6744073800201ca0b5c46f08d616145c38525040205ac1648107096a029c44a81bd126d08065c380010e7e1f74039c0730397080409640738bbe01cc32c416f805e08ac05381ca80e713f427d887312ca06dc0e185e1112a01cc49b416b88de11ac2c28b8713021494109889502de05ac1784213896a24840f788d2840316744c041f9803625d20f5c37313d9072e330892082cb235c66a88d0825b11b423885c080ab08740b2865880a713a424f8d0b16da1e6420781e703d6091402a402f8396014c0158029000200bc0c080031102070c10e8a2b12e6074c4ce841f02c2269c4708d85025a166c0fc8917065a230c02e85e7055a) (ReplayFast.packedGroup 6 0x2862012c54700d619a40b58024804f152c0cf401f803e009c12a409b822a038a03fc22901c5014e10c812700a602bc0b2807f118a086402988cb02c622940148127015e235c02e8b9719ae22140e8830a80ab058402a818c80ff014c465802911c201fc03683250432014c4658163114a01fc4688127015e235c4638d89014a236203fc21900a6049c057842502c9014e14683c717d20ce403f88850432237402988a5013623642f888d70d1e29f204dc8a50606237410c8127198223442d6809d11ad01fe10c88dd00a6035c19c88a5161a1d1c3798cad0342234466088d880a7026c0b588d700a601fc0e088a50432090c46888dd0b5a0a3619988c4813707d403fc053078e2fa403f816b11ae050c468816f11b2086408a809b11b901fe0298329118e19642ef88dd00a60ce44528229043201fc468819719f60a3203fc0530672229419988c5041608640938825084a024446b807f03a201aa149c021116d0a3646c8053084a237410c812706520ccc09088c50b5a235a127c16b0cb1014e46580290432049c05788d702d6058c4528a2b05da01ac02988c505fe18ea10cc219053e0a3210cc863053e238410c88d909ea19641278863066e231419e8053114908664318337118a0a4c463833d114a0a8c465821911ae0a7c470849301d222140298a3714fd0a8e19d8862853f0a7c431428d8432235c515828d10c60cf445285250a5e19d4442805318cd0a765f8811d0a961a6430284350b8215d466d428d90c60a34431829d053f00a419d88ca853b218c0be81f50432235c19e88a511c2196446e824f066e17d41af88c502922342146c32f118d086643182190bea13f46a58b84843313f432c41d180a6229443181630672232a0e0c339067a232c4318163805206fc470405391ba19cc1af8b73053e070414e87450d7a272c02983c706f2232419d886301ae07440b083fb0e8a272c3a387a70de62374412865917d20a8c2d88635051a086446b816311b10a8e2f388d1198233540a188d90322235a0e8c863078e1d144e5882503a216d42f38be90c6a23440fb821911b1014e5b988dd119600a44708053028e23442f381d11c72235c27e81f483830a7c5b988dd0ce619e444288c90706232c014839111c21d1435e89cb00a6051c46885e703a20fec71c88d709fa131a029c8dd10c602bc46b821d11a2179c02e85b1170a09542cd8053043e070214fc8dd06be2dec3ed8749053a19e444288c9070637cc465429d91ba27ac4638b7305ee035c149c32f10c50a3671c8bb90487050c12142838cda091a0ffc367042207fa134c661000207bc39f8747141a1bcc34586930afa04d20f3cc4901ca29b20e0c24d0356079c20f81c0840b16742f08b7683b714144f441cf8a2a091a0e6c1d7039e00f20dac49b022e13520bfc37910ee06d447840e180b60acc070417182d610940b886210cb105c60b582ed190208bc118849f093a32ca0acc4070505038e0008b2080fb01f40ac88c280fb37ac70d892f14560a9c47e88e1134e01f433a88810706038c4a28df303e905664708e1b1bd628ac15388fd134e0844497836702b229ec4a241599bd628ac15388fd125e0b240ac899502fe0cb419e899d122e04f4440838b1b2d056600d833d110104e60f18b14826f04044248ab681e7072c0b784dc81df14fc15340bf84d20352049c337012502a61298b390959024e00c893b11ae0cd445c887701262644054896900ba118c0b887208153006449d83351172264443b80930bc6235c1568207129a33042fa898d064a1964486814315a204540e1871f13ee275c3d587dd135a03ba049c019127600a44ca83351172235c0b081f5064a06344868413021e024c660898d01520e241c581390cde2492054c1c3055a0e3c3b383d706be0dc41b58a7f0a7e2262049c019127600a403689948033024c4ca813700020cec194833910ee243445c82c703b608a400c873f0e8a275c35e8b7106260e9c08a898d11ae25341028cc112d1006619c88b9065224340ed8229026e0b1c19d8877000203cc05480bf09e6263408a83130ea61bcc00c88990c520bbc46b8367039902fe19c88b9026e25a431480f303b604dc194890d067222e419d88770126265406781590e4e0e843798925195a0a32054c1db026e0ca448682c7067222e419d88770002024c4ca89910b3a082c5418969032e362406781590a26263438f81090fba13842ac8491017d01a60f18445089602a403440f383b60ce445c8329121a0cec43b8137132227ac586835f01ae226407982c307120fa4152853483b7235c194890d0126265414983a1067222e419d8877026e076c4b481f7131a37443a6829b936e2b620edc137067222e41018329121a024c4ca833b10ee253402e899103de179c39f874513ae1af44e58957055e076c20285b685270ce445c8329121a0cec43b8137124a0a4c2ad88d7172e22641b98d39036e04a40d1898d03ee25a2149c925026e0ca419c833b10ee07d448688b9028605bc4b4898d00ba264408a847301ae0a362ad889884b70b1c0008a2f04b505660ac8b7084ef0b2413b88d68127024c09bc33311e5024e14d83391172024c1d9890d026e18140d5802f132104de049804d05820a34312848b067604dc32c825709d60daa049c667067222e409c829312d20a6c19d88770002)) (q (ReplayFast.packedGroup 6 0x19a4662412581fa1cfa062c85f022a226a00fc2290ab2082c3f287490eaa1ca400f8b0c80c3024c479401f803e0182040c0811881025e10f81b280630ca4062832d10c221ac014888114560c9402a809702c208ec018815110ca21dc43c841310d2152c000887d024a0e42062c0c5172903b61c18b32818b2bcc43e802914562204196886116d6067c1dc8d6b0d3a18140628cd510e202f4316841501d903160148a2b1102083c42f8877018a06a4660874502ca21c20cfc87d065a21846f9886882c72d5c02940c38b3a030a097c9cd03dd04b60b18881005221ac0cf81af10ca06d41af838306f2217c434812d06520ce44338861074206e409781f48373219c438816f02d621e443b8d39046e21f2096c1e3028604b20dac19f185d06be5db8ac482c7067c333887d0c5a074c0a8859d035e06d4118814302c605ac438887910ee1784061caf501861f420dac62d03a6199c0fc41af8cce186431681d30d310646333819102a1067e115862c833708440294195859207fa0c8c1d30c59063e0d584eb0c59060e5858a7e82db029c0b68373121505b6053853d095205fc48581b701ae04a4634415d934e00a44a0414786e6369a002c66d03a60012019c24d041206ac6608a830c7a051c121869b0d32110c10681cf0c4a0f8c14b833f00660f0a0a0c2090336107a09ac01b10f9044e21281db09f6041643c801b131903760d080d71b85036612d81e50e99033616483691b4d027e0048860813306ec44b4079813e0262039c82900b223f401488e700e623e403c81f506720ca4453833b11c6219402e813501b223d40b78bc9110e0334088810d01ba04140b68140820b100432785e70e9a1e0c0478adf02ba35dc0c140dd80b223f401488e700f20ce4453813500e623e419d886503ea036447a816f1792037444340cd80b223f401488e700f20ce4453813500e623e419d886503ea036447a816f1792221c19488e311d220a406680dd820e0ddc14c40cd80ba2a8c5d4874d0ea2037406681410e1e07f420d815c81b301cc47c81350802016447e802911ce0ce4453833b10ca01742f3832911c620a408a849318c6037406680d9110e04143fe85570226063c0b6c20702d9044e03c81f500b223f401488e7067601cc21281350952132412b886511f20ce4453805d0652238c08a84010926318c06c88870226041a0c7c493022a198416783a11546181c3a6827f13861f4c23384b2820b016447e802911ce0ca4471833b10ca0454082813580e6016447e802911ce01e419c88a70676219402e832911c6193c0fa88f9105223cc0b584e911ea154408a8053031e04d40db8025110d063e10385e70dd61bb437887ab0fa61af40da84d5173618d424c8c5704f616ca0b6c34f053105964e5820480f3016447e802911ce01e419d886482c705bc32c4079824e016447e802911ce0ca447188f900e610940b288f5013a0ce447988a700ba058c03c416580b223f401488e70652238c0398d890672229a082c7b5020a1d5455188e4822706ec0534105820a1eb44e1805911fa00a44738073014e06ec44388f901b22ba2082c05911fa00a447385510ffa1ed41bc86c3032205b2039c07311da13ec47984f311ea124c0a1805911fa154408288650052239c0b288e30ffa1eb44e18bb90225059602c88fd00522f32082c8ed0a0a01ca07ec65313ae1f742e385c50c0a30846ec40c38ca210543d587dd18da047205fc69f05061a6a02cc059017e219202cc0c311ce016400440c38672229c19d886500b323e402c80c311e605ac66a8d4b1489030e47c80590036239c194805311c6081c061807303ea017403c40c38482050c0b7810f11da23d46c4815280b30164476807309f613cc47988f50036239c19488e3020a044a05fc0bf067a229a05fc66711f2090406180fd0a0a13f427a8dcd11da23cc47a80bf02c2063205fc4930802179c2ce84150ca20a7202cc829017e229c02e805911e6006c4738053040e05043c1815d0826054c10287d90f4e3604089c88707060a6205fc339037e239a02cc05911ce29141208055084a352c27488f51b120ca44714059848201542ce842500ba179c33b8829038629146a5853d09d22d3447a835f00a636243288415055a118c103871f0e421c9c39189f703261f7439887130ed6044c11385c104fa01641eb80bf032903f60be80c3865e030c07e88fd0cb2186455340c391f219640938251114e238c0618163840e014a061c0730712177c19d88e7024e094445381f502c623d40618ad1055a014a061c425032e1c7c39089d70fa6030c1028109142223ca0b1c22900a60ab410380a881fb00a419d88e681f3184c31282970d3501ce54188ec800b01cc00240f193be014a075c1ef00a5031e0d881c5044901ee14a830880c70ca4454402580f60094007854700a600ac0538339065229f4083810b0c7e19a41b38063015e13ec11c40af886622ca031c21d01fa03e407580630ec901ee015838306660a62007c00f004b006449d400f801e0e0c015400f884a02bc007854703722d32007c0af084a03f405780250a8e3494053810714fa19a400b800e80c701ec53e400f8592014c1b380eb01f203c4063818f0f9608444f683390e7e1d1c3a28a6b001e1bcc35e89cb00c601742f38ae3031609544ab8c1b035e0a1c14240af9856) (q (ReplayFast.packedGroup 6 0x4e2fa8cd5000600140158a830a0a004c09a866700a6004400f81f30466167422383fb006a02c40ee816501de0df402c8107042204bc2da401f800a00ac0018a8309e6141400885f5010a014c3338cd5026a004c04382a5057e187404f80bf0d320e240e7851f0a3a19d41af801f031a00bc0f481a504e600cc41f83250062041c02c81c30e860e42017c667195208d404a81f0803f14141198cb5088e06bc03b83171951004e54185f5015607cc312860509e614140428cd5000600140158135003e1a5412386970a3e1474009802f064a01646f9810705be271409f835c805f001407881ae803f3354002802b0026007c0d78cb500a5007e19280591be6041c3378b4880270214043806500ce027a003c5e3003d000e00380050056004c02c80490482000c19f802f0772041c03a85df00e221f44b7805d00a601e610182ad04b20a6c390407180260014024824100060cfc038802f0772041c02c8df3005501d632c8013000a01241208003067e01c401783b9020e0164015816b1be604d2038c049048205840fa810f031900be3338003000a00bc015406b90e2006c4b4402f8d3a074c008400d81a20672001c04900260164002802b065e05f40fa806b00060034333820b0bca163434d869d0c0a074c0388bc718d208a401783c90151003600186670d3a074c5c040038cce05f40068002802f116400ac36d00a500360e986990c260734115824480070e240be81f5065e01240098059000a00ac001821301062f1c5c08017001a00546978458800701ac0be81f5065e01240098059000607341dd8abe80070e2400181cb170201c65e382c700ea31a2035c17d03ea0cbc093804900260164002802b107a241c4b7820b0bc604dc00f81070c0a19bc34c869b03a60e24041845903ae084c1b78099045d0126002802b0012012453a88b2809301ac002802b00120124038833d02fa1964365808100f21a6400186130399020630f869900f3074c535407190ee21840b5816880d70014015800903ea05f40c84049800a00ac0048197009201ac19e817d117603cc0e5863f0d32138c32c861f0276000a035c87910c205bc0b44049895200140248071026901362fb88be8093199c2f080c2808f206419e8820807308a40928d0c80270cdc002802b0cce04b400d809302d601ac00982f908c900163338004800f050c541400581020ccc02c8cd500320cec03c800505820134023869d0652075400382bd00a606ac302803907ca012404d81391151026e0838367013622ec66788608137041c1b3809b0369020600282c1076a032401c842e800b00e404080ad19aa00641998059000a0cec040803906520ce4454882110c2078c45d8ccf00420d7c62483d2810302046608081066601640028cd500320cec03c81ab0c0a00e4075813999aa00641998059065217d4487814100a6054c10180490686042c0f340058bea050c002813882a719641c1837902862224066810682830d7c1a1813386e6014a075c1c10137178c0488819003d020603c81ab00720ca44838229048218140e081410ab225ac3f2875506760ccc438809b00b101e634d804d076e011c040803900f202b619c88b280f300e4529869b009a0edc0238081120e090403c8141037102062fa80ac80f31a6c0ad810707120edc023833300b2294c01c890716e21d344db80eb0381016e4cc826310f900e60e8803903820ce419d8329007210941f1804700a6016c45f8b5f0375016e0a981ab077e107a01cc42502f2107c01c824102a6179c10583c70cee0cec03c82c70452144c020813310f2155403a80a9032604643f2828900b61d2413c81ef010104ce0bc8039084a107c120815300f203dc19d83290b5a035c00c8641033d01e619d8329084a05e420f80390482054c487886700f2035c5ea4079882a082c2ce85e700ba2f742028193044e088c481819506be0bdc58287470de61c4c099807904e106561a1805300920dcc0858df082f30ce4194833b014a00640bc88a90b5a219a0bcc3290676029400c8401067210940a083e3008e014c1f2856b00921a7c08381ab0b3a08fc0bc80df032900e619c8063084a107c0a988bb00720cec4304039884a08fc2ce84150002045401c83891ba21d443a987110e2a170426c86050a961b2c34c4039884a08fc2ce86670071063e249829282830cec0a0818f198221c20c7c141066601640e08303014a00640c7817990c203dc072866701da217a0a0c33300b2070418180a50032037c0a085ad02f2014c10881da82f306ac2758a6a82830c0c052801901be078c58680910e7e054c0d581f70282275c10f81f5060205e462d41e3998222ca048c0df1b520114105809083b708144e68a54838307040e8c33300b1070619c88bf03820cec43e821b00a62d7c1948913045206ec4b78cd5198200644cc81150a2106ee48981bb058e21f40678721136e0bca0e0c1c1067222fa0e0c04d067609040e081ab037213ac5c041c18766244c12083b1020e0b3c1c48ad70e9a26dc19980590376014c5af836705ed06ee12083031bca21f4052899900aa362466a896e8373054c11e841e836b2664667887c8023005c00841af9202243400d8866826b04d44c84011802a0034008419f9126092c42f401180221fca009c1d3002504d609a894081c71cfc4eb80e282cb) (ReplayFast.packedGroup 6 0x540018013004e004411f80070012049c105800b002e100410287db0e920e4417781a9020e18e415b837d065e222200bc0090026005a005c20b0016011401c4017865e241a008c00903ea37340048161067a0632001c003004e22fa001c00900060b1c19789128007005c00d80050056000c0038017002625bc029836d055a017c4de876b002214943a386bf0e7e1f741a08853000206f4072817307ae05d40168189071201bc31a802304361bec2f2807b04bd004633784b5113e2e040de8da707ae00444cc402d802e001c00180050056014c1b68b370a4a14bc25a889e8037227c16b84b4802f001c001801312de214c002802b020e0b241b08027117e005c331805300be0ab43a38745137a1e9c39a876b1bee0994130834503920f5c0d881c50b02031c3268274802f041c0018009002e13d44cc8007000a00ac01388bf019a124c6e683610592004c4b789590002006c1358b230a5a149c39f87470e8a014c3fd87130f4e1cd45af82ad0b3612dc1248403082a17946e5826c803700140158027117e001c004801709ea266424980031b9a041c164801312de256442980e501ce034c5c0850900a62d7c02f85ef0e7e1d1c2cd87ab0f4e006c124811d0aee1f540ec401b8cce0d8416481c90712006c10d4027867a002200dc41509260b2400081d90b4a11f41fe852d0d561ae425986f90a96154c3cf814d0d3a1d5c0254017820e0014015800902d20cbc0fa88bf12262dcc09b40078012004c00180050056006c27e832f066e19640fa80590bbe065c0008007009a244c4b78853058e009c08383610716040400b87510e221c3c3a68759045219dc20a802d0062372c2e385c5023200ba013c01b001213f40fa8659000e0134197891304520cdc02c82c7002625bc00081970bbe0014337802715ae00c400bc017133100c63a88711082a052c66485c6804f006c00484fd03ea1964003804d065e244c114833700b20b1c4ac8853002625bc0cb85df0006001401583891b620e4c1ca869b0a96181400b8999082a00b405d80fd022e1d2439487811b9608040fd8d0d0792094a00bc4fd006e2e02003c00900360cdc02c84fd03ea0cbc19e8127002600140158017107a241c53888b3000e1164302838907162e4c34d40178036002427e81f5066e01640098197065e00140138017121e00dc5e3401780120cdc02c8031041613f40fa86590bbe049c002802b0a2603dc09b80410166041c337801707120e4c1ca869b02361814374855904be1f9439480e08063004c00484fd03ea065c19b8059067a001445d803714d5009e00d8009066e016427e81f5065e00cc018820b082a20146f880bd0fa218e408586050f5619bc01386988067002419b805909fa07d4197833d000a00ac454805316be3654065403180120cdc02c8005002a00aa00dc009067a006a017c65b0b460d2414780d48037001403088b903be00244c8801b0256007e030890d058e37c200dc32f001100462b38b9e801b241c4b7896b022a08a407189ea8013004c002802b003e041c029801b005e00cc1bd8059000200446a584e90012107c438803110ce21f416380cb04221cfc3a289d7139620140d5816104362d140d94009800a00ac00f8107003600bc00980111a9613a424f803306f601641af80530cce000c0e181bf00aa2d7c004803507720b7c4e2800d0d3900d60cf81a3120e0b1c0574011800a00440154033800a00ac00f8107003600bc53f853d0021006e1be855b0036060a017c02f000a04d42ce802b002601ac2f08053000600cc19a8093064a027c2008455035d00ce02c80b5042200cc004803110ee03fc433403384820cfc01881c300360a2a00fc0050056007c1968031003600cc01788b90036018413b81348067007c192801f065a00140158031013e0164002802b00aa004c1b082c900a602bc2f2805d00f1007e1a0866700260014015801f014a107c0198059006a06ac0b0821b041a01540d981ed078500d61b08035071600f4004887110fa014c0978154807b116402d896e806b219c4898df3001100ce33b801f014a004c001800500560cd4029806d038e027c156819f037a1ffc48388671226240c48785e500ba081c2318ca102ce02a4393838d04461bcc0518c7d04e1007e0018005005606bc1c582cf005e007c19a805301260d8c00d809f085600d200fc02f000a00ac0d7838b00b20d8400f88770012116409a402f8cce004c0018005005607d40a882570ace004200fc059000a06bc015801300d6014c09a82110bc210042ce8a12802700140158cd50bea004c2458a8500660d043338cc10cb200bc08284430712022c0d78655059e011c02c833f06c206fc43b849300a6058c09a861b003e04f434c803d0e7e1d142a582a113ae1eac4e584d1042a0c3c2df82e2808f00cc66a8a85000a004c245802b0cce00bc04581af059e000c00883890bea1964221833500a6024c077809f04120d8c00d80359aae276a019ca850026122c002802b020e2e4c041802f8d361a7400886130ad200f2009c053002617d433380f9007a19642828005005633040898cd5003f199c1068651000a00ac09a80110b3a14242b4869d07120f041de81af020e32d41678009013e011c436887704a2124c10880cb099a17bc39f87450cc6275c4e58311060216d408b822d02b1)))) (q (q (ReplayFast.packedGroup 5 0xda4611826b1656292c39f87470c6218d401f805100ae1bb435f813102e6069c00780530eae2d7c13283490dc608841488280801f0fbc05c86d2800f0ce4003801900260014194809d1176218400688b311520ccc039800f036e035c0998128801f0f1c0078882800f0ccc0398339117e0014430801311660ca445482c70002037c00387470e8a1d243d389cb15ce346c318863500a62d7c008400786720014430833300e6037c19488a9058e001a009c33300e60ce419488a9000a21841e3800d002612a466088bb00a62d7c012888306e60372009c339066601cc19488a9000a003400c8cc110c2037c16388bb02f6001e00382f2801b014c0028003001a00ac014818102e2047a006c017003600342fa801319820662006c01b066601cc1948015000a065c006801f004625bc483896b0122048400c4023803e003419980730652005400280231226243c04e85ad0031008e00f800d0036005c199807316be000400a800500060b1c11480cf0e3e1c844eb89b700460f544ce80b701f5008e1998073058e065c1948015000a048400c80df05e5007e006801b002e0ccc0398b5f0652005400288bf115222cc45d809d0032037c0ed400d8036005c199807316be0ca41e380150006007c00688bf115222cc6b88115003200941768883014e0dcc06b8043020d00360028329003613241998073078e0054011800d12de241c1b98091004a067a011c4c9066601cc1948015000a016c6c485ad003205ac6a58bc6803f245c6cc88c280370ccc03980010652005c00a800301b6006406f824303ea05bc1ea801f094a006a00fc33300e6036c1218015002e107c1ea801f06be0d9c1b9810711e208ac04c401f81b600641998073002a005c5af8acb0e8e1e9c39f89d70486037c0b0832909262d8c29280a7020e05dc2cd81ad043e023c031891316ea241a00dc917134e25cc0c7899c802f001400185f7067200ac1278180802700140018012802b00140964013828601a2008c0a10e19002e1c181651701002610181b706e6068a002c33d150a0cec002400796be2292002c009000a000c015815d005225cc46185e700fa228c0058995080214bc0038003005201f4451820b01d2005431a8a12801700a4001897309fa0cdc0fa8073032e144c00a810913d6284439f899d0fba1552004c005000605f419d802b02ba00a4461833700e607d40158003005225cc181801502e2052400f4007866e01ca002c003067600ac1978029122d000e0048003066e0162001c007002600140158003004e00442ce823f002a002c4598401002e066c5094017804e002c004832f1151002e002802b0cce) (ReplayFast.packedGroup 4 0x1fc0cc85e301b1002e003833300e60ca400680050032003c5ea800b10be227c2d685f10122224c0fb889a8017006400a833300e6037c0088329001e2f54000800b094a124c01081231b81002e009801500220ddc194833300e6001c00c800f17aa002c0b2809118d207dc217401380320ccc0398015000e16b40054011820e004c0088015800a2edc0764011820e004c002800d06520ccc03980070032003c5ea80110002037c00a81450e7e1d1c4eb87570de61e9c61c8adf073e062c3de8a03044a099c37b826f002e0e84551834b021a053200bc00300f900561998073002a041a009c003000a0034194833300e6001c00c800f00222f5445186610742004c00ac36700a5004e42f80df103a000407a856f0e7e1d1c086811113ae1d5c37987a715be0d2c0c587bd029a1bdc1124011858e042c5b08342801f0ccc03980051a720064006852f000e0ca40078867058e014c0a3801d10f21d1c66087a710e22b9c43e400f866601cc0028d39003200340088107019a003a008c00d036e0064002833302be040c0398d390a5e001c19c834100a60de4478821716be0dcc00e8aa9030a29343a3825d0dda00fc02780510d7e1e9c2848157026200ec0b98a03011a061c0a781e10d51003e00681b70a5e001c199807300020ce419481070216)) (q (ReplayFast.packedGroup 3 0x1e000802b000600a403e40018016000425483c700490006005800f19aa00141948007066601cc006800110ce002448340018016001419480a5000e0ccc039800d000221f44b780098012014a000c33300e60b1c20f800b0952001c000800d000a000c105801111022064436887910e21544029817f06e607ac08380c10e7e19841d089d702c2283434983010c0a025a008c0d7161a1d1c37981a115ca25aa007c00b000a0ca40528007066601cc19c800d0006217c44488a3113e202c062800f033e224c20f816100ba179c12d821f03661814029816d020e0e84134400f866601cc00580070bea13ec10e859d0452) (q (ReplayFast.packedGroup 2 0x1c451800511020024461832d122e0cd403980d706de00340e18129011100260018001005600a400388a3001a001444081c3001201cc1b7800b12e6068c105815c801700140008003005633540c04009800600040158029001a001444081c30302014c19282ad122e3354052815d12e6267410381151941) (ReplayFast.packedGroup 0 0xc000802b0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724098 : (runProg 6 (evenMask 217) (s1724098,get4 s1724098 0) p1724098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h44 h58 h60 h92 h118 h120 h122 h123 h124 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724098 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,Z873,Z1726,(R u37 Z2719 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3959,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1101 u54 54),Z2029,Z3225⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,(R Z1339 u122 122),Z2267,Z3454⟩,⟨⟨Z705,(R Z4120 u114 114),Z705,Z705⟩,(R u126 Z1539 126),Z2451,Z3652⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3899,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,Z1814,(R u120 (R u118 Z2897 118) 120)⟩,⟨⟨(R u7 Z344 7),Z3975,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),(R u121 Z2100 121),Z3274⟩,⟨⟨Z538,Z4054,Z538,Z538⟩,(R u92 Z1375 92),(R u101 Z2320 101),Z3509⟩,⟨⟨(R u71 Z749 71),Z4148,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1566,(R u57 Z2497 57),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3917,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,Z1848,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z422 65),Z3994,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u120 Z1228 120),(R Z2166 u122 122),Z3338⟩,⟨⟨Z594,(R Z4073 u114 114),Z594,Z594⟩,Z1447,(R u126 Z2367 126),Z3564⟩,⟨Z776,Z1598,Z2615,Z3757⟩⟩,⟨⟨⟨Z163,Z3940,Z163,Z163⟩,Z1025,(R u37 Z1906 37),(R u57 Z3118 57)⟩,⟨⟨Z457,(R Z4016 u86 86),Z457,Z457⟩,(R u121 Z1276 121),(R Z2220 u123 123),Z3401⟩,⟨⟨Z654,Z4101,Z654,Z654⟩,Z1501,Z2411,Z3609⟩,⟨Z811,(R u92 Z1633 92),Z2650,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,Z1732,Z2821⟩,⟨⟨(R u71 Z322 71),Z3963,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),Z2055,Z3232⟩,⟨⟨Z493,Z4039,Z493,Z493⟩,Z1360,Z2276,Z3467⟩,⟨⟨(R u7 Z719 7),Z4130,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1553,(R Z2458 u44 44),Z3660⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3903,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,Z1822,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z365 71),Z3982,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1184,Z2117,Z3321⟩,⟨⟨Z547,Z4058,Z547,Z547⟩,(R u124 (R u92 Z1427 92) 124),Z2333,Z3515⟩,⟨⟨Z761,Z4161,Z761,Z761⟩,Z1572,(R u121 Z2529 121),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3922,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z976,Z1868,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z441,(R Z4001 u86 86),Z441,Z441⟩,(R u57 Z1242 57),Z2170,Z3352⟩,⟨⟨Z606,Z4080,Z606,Z606⟩,Z1469,(R Z2377 u102 102),Z3570⟩,⟨Z780,Z1608,Z2620,Z3762⟩⟩,⟨⟨⟨Z188,Z3944,Z188,Z188⟩,Z1032,(R u37 Z1912 37),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z472,Z4020,Z472,Z472⟩,Z1282,(R u124 Z2252 124),Z3427⟩,⟨⟨Z663,Z4105,Z663,Z663⟩,Z1506,Z2424,Z3615⟩,⟨(R u1 Z830 1),(R Z1656 u128 128),(R (R Z2668 u56 56) u60 60),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,(R (R Z1763 u102 102) u114 114),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z332 71),Z3967,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),Z2064,Z3236⟩,⟨⟨Z499,Z4043,Z499,Z499⟩,(R Z1364 u28 28),(R u37 Z2294 37),Z3481⟩,⟨⟨(R u7 Z725 7),(R Z4134 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1557,(R Z2482 u128 128),Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3907,(R u65 Z66 65),(R u65 Z66 65)⟩,Z938,Z1831,(R u57 Z2924 57)⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,Z1196,Z2135,Z3325⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4065,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u92 Z1431 92),Z2344,Z3528⟩,⟨Z768,Z1583,(R (R Z2563 u54 54) u58 58),Z3721⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,(R Z991 u28 28),(R u37 Z1874 37),(R u57 Z3013 57)⟩,⟨⟨Z447,(R Z4005 u86 86),Z447,Z447⟩,(R u57 Z1250 57),(R Z2191 u44 44),Z3373⟩,⟨⟨Z628,Z4087,Z628,Z628⟩,Z1476,Z2388,Z3577⟩,⟨Z798,Z1616,Z2636,Z3775⟩⟩,⟨⟨⟨Z264,Z3948,Z264,Z264⟩,Z1060,(R u37 (R u7 Z1974 7) 37),(R u121 Z3150 121)⟩,⟨⟨Z479,Z4024,Z479,Z479⟩,(R (R Z1311 u28 28) u58 58),Z2256,Z3436⟩,⟨⟨Z673,Z4109,Z673,Z673⟩,Z1514,Z2434,Z3619⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1678 1) 37),(R u124 Z2681 124),Z3822⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z913 u86 86) u114 114),Z1788,(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨(R u7 Z339 7),Z3971,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),(R u57 Z2076 57),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,(R u92 Z1369 92),(R u101 Z2310 101),Z3501⟩,⟨⟨(R u71 Z740 71),(R Z4141 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1562,(R Z2487 u128 128),Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3913,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R Z1842 u44 44),(R u57 Z2928 57)⟩,⟨⟨Z410,Z3990,Z410,Z410⟩,(R u120 Z1215 120),(R Z2142 u58 58),Z3333⟩,⟨⟨(R u92 Z575 92),Z4069,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u124 (R u92 Z1438 92) 124),Z2356,Z3545⟩,⟨Z772,Z1592,Z2594,Z3749⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,(R Z996 u28 28),(R u37 (R Z1888 u5 5) 37),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z453,(R Z4009 u86 86),Z453,Z453⟩,(R u121 Z1268 121),(R Z2195 u44 44),Z3386⟩,⟨⟨(R Z646 u69 69),(R Z4091 u114 114),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1497,Z2401,Z3591⟩,⟨Z804,(R Z1628 u28 28),(R Z2644 u123 123),Z3782⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z3952,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z1079,(R u101 (R u71 Z2000 71) 101),Z3215⟩,⟨⟨Z484,(R Z4028 u114 114),Z484,Z484⟩,(R u92 Z1315 92),(R u124 Z2261 124),Z3445⟩,⟨⟨Z700,Z4116,Z700,Z700⟩,(R u126 Z1530 126),Z2439,Z3641⟩,⟨Z865,(R u101 (R u65 Z1704 65) 101),(R u120 Z2692 120),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,Z875,Z1727,(R Z2722 u54 54)⟩,⟨⟨(R u71 Z319 71),Z3960,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1102 u54 54),(R Z2034 u56 56),Z3226⟩,⟨⟨Z489,Z4036,Z489,Z489⟩,Z1341,(R u124 Z2268 124),Z3456⟩,⟨⟨(R u7 Z710 7),(R Z4121 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u126 Z1542 126),Z2455,Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,Z1817,(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨Z360,Z3979,Z360,Z360⟩,(R u71 Z1175 71),(R u121 Z2102 121),Z3317⟩,⟨⟨Z540,Z4055,Z540,Z540⟩,(R Z1393 u123 123),Z2325,Z3510⟩,⟨⟨(R u71 Z751 71),Z4152,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1568,(R u57 Z2499 57),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z971,Z1849,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z424 65),Z3998,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1229 u86 86),(R Z2167 u122 122),Z3339⟩,⟨⟨Z599,Z4074,Z599,Z599⟩,Z1461,Z2368,Z3566⟩,⟨Z777,Z1600,Z2616,Z3758⟩⟩,⟨⟨⟨Z164,(R Z3941 u86 86),Z164,Z164⟩,Z1027,(R u37 Z1907 37),(R u57 Z3123 57)⟩,⟨⟨Z458,Z4017,Z458,Z458⟩,(R u121 Z1277 121),(R Z2221 u123 123),Z3408⟩,⟨⟨Z657,Z4102,Z657,Z657⟩,Z1502,Z2414,Z3610⟩,⟨(R u1 Z814 1),(R u92 Z1637 92),Z2651,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,Z879,Z1735,Z2824⟩,⟨⟨(R u71 Z327 71),Z3964,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R u120 Z2056 120),Z3233⟩,⟨⟨Z494,Z4040,Z494,Z494⟩,Z1361,(R u37 Z2278 37),Z3469⟩,⟨⟨(R u7 Z720 7),Z4131,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1554,Z2459,Z3661⟩⟩,⟨⟨⟨Z61,Z3904,Z61,Z61⟩,Z928,Z1825,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z366 71),Z3983,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1187,Z2122,Z3322⟩,⟨⟨Z548,(R Z4059 u114 114),Z548,Z548⟩,(R u92 Z1428 92),Z2336,Z3519⟩,⟨Z762,Z1577,(R (R Z2537 u114 114) u117 117),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3923,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z977,Z1869,(R u57 Z3010 57)⟩,⟨⟨Z443,(R Z4002 u86 86),Z443,Z443⟩,(R u57 Z1244 57),Z2183,Z3353⟩,⟨⟨Z609,Z4081,Z609,Z609⟩,Z1470,Z2382,Z3572⟩,⟨Z787,Z1609,Z2623,Z3763⟩⟩,⟨⟨⟨Z190,Z3945,Z190,Z190⟩,Z1041,(R u37 (R u7 Z1962 7) 37),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z473,Z4021,Z473,Z473⟩,Z1288,Z2253,Z3432⟩,⟨⟨Z665,Z4106,Z665,Z665⟩,Z1508,Z2427,Z3616⟩,⟨Z833,(R u37 (R u1 Z1666 1) 37),(R u124 (R u120 Z2678 120) 124),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,Z1765,(R u120 Z2841 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3968,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),(R u57 Z2067 57),Z3237⟩,⟨⟨Z500,(R Z4044 u114 114),Z500,Z500⟩,(R Z1365 u28 28),(R u37 Z2296 37),Z3483⟩,⟨⟨Z728,Z4135,Z728,Z728⟩,Z1558,(R Z2484 u128 128),Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3908,(R u65 Z67 65),(R u65 Z67 65)⟩,Z940,Z1834,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z389 1),Z3987,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1199,(R (R Z2138 u44 44) u58 58),Z3327⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4066,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u124 (R u92 Z1433 92) 124),Z2347,Z3530⟩,⟨Z769,Z1586,(R Z2565 u58 58),Z3722⟩⟩,⟨⟨⟨Z156,(R Z3927 u114 114),Z156,Z156⟩,(R Z992 u28 28),(R u37 Z1876 37),(R u57 Z3014 57)⟩,⟨⟨Z450,(R Z4006 u86 86),Z450,Z450⟩,(R u57 Z1251 57),(R Z2192 u44 44),Z3382⟩,⟨⟨Z629,Z4088,Z629,Z629⟩,Z1494,Z2389,Z3578⟩,⟨Z799,Z1620,Z2639,Z3776⟩⟩,⟨⟨⟨Z267,Z3949,Z267,Z267⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),(R u101 (R u71 Z1988 71) 101),(R u126 (R u118 Z3204 118) 126)⟩,⟨⟨Z481,Z4025,Z481,Z481⟩,(R (R Z1312 u28 28) u58 58),(R u124 Z2257 124),Z3437⟩,⟨⟨Z675,Z4113,Z675,Z675⟩,Z1517,Z2435,Z3620⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1692 65) 101),(R u124 Z2682 124),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,(R (R Z915 u86 86) u114 114),Z1791,(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨(R u7 Z340 7),Z3972,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),(R u57 Z2080 57),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z515,Z4051,Z515,Z515⟩,(R u92 Z1370 92),(R u101 Z2311 101),Z3505⟩,⟨⟨(R u71 Z742 71),Z4142,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1563,Z2488,Z3692⟩⟩,⟨⟨⟨Z87,Z3914,Z87,Z87⟩,Z950,(R Z1843 u44 44),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z415 65),Z3991,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 Z1217 120),(R (R Z2143 u44 44) u58 58),Z3334⟩,⟨⟨(R u92 Z578 92),Z4070,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u124 (R u92 Z1439 92) 124),(R u126 Z2358 126),Z3547⟩,⟨Z773,Z1594,Z2601,Z3753⟩⟩,⟨⟨⟨Z160,Z3937,Z160,Z160⟩,(R u92 Z1001 92),(R u101 Z1895 101),Z3105⟩,⟨⟨Z454,(R Z4010 u86 86),Z454,Z454⟩,(R u121 Z1270 121),Z2201,Z3388⟩,⟨⟨(R Z647 u69 69),(R Z4092 u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1498,Z2404,Z3596⟩,⟨Z805,(R Z1629 u28 28),(R Z2645 u123 123),Z3783⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3953,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1087,Z2011,Z3218⟩,⟨⟨Z485,Z4029,Z485,Z485⟩,Z1320,(R u124 Z2263 124),Z3446⟩,⟨⟨Z701,Z4117,Z701,Z701⟩,(R u126 Z1533 126),Z2444,Z3644⟩,⟨Z866,Z1712,(R u124 Z2693 124),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z876,Z1728,Z2806⟩,⟨⟨(R u71 Z320 71),(R Z3961 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),(R Z2035 u56 56),Z3230⟩,⟨⟨Z490,Z4037,Z490,Z490⟩,Z1355,(R u124 Z2269 124),Z3458⟩,⟨⟨(R u7 Z713 7),Z4122,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u126 Z1545 126),(R Z2456 u44 44),Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3901 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,Z922,Z1818,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z361 71),(R Z3980 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1182,(R u121 Z2106 121),Z3318⟩,⟨⟨Z541,Z4056,Z541,Z541⟩,(R u124 (R u92 Z1424 92) 124),Z2329,Z3512⟩,⟨⟨Z758,(R Z4153 u114 114),Z758,Z758⟩,Z1569,(R u57 Z2503 57),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3920,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z973,Z1865,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z431 65),(R Z3999 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1235,(R Z2168 u122 122),Z3341⟩,⟨⟨Z602,Z4078,Z602,Z602⟩,Z1462,(R u126 Z2371 126),Z3568⟩,⟨Z778,Z1604,Z2618,Z3759⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,Z1028,(R u37 Z1909 37),(R u57 Z3124 57)⟩,⟨⟨Z459,Z4018,Z459,Z459⟩,(R u121 Z1279 121),(R Z2222 u123 123),Z3424⟩,⟨⟨Z659,Z4103,Z659,Z659⟩,Z1503,Z2418,Z3613⟩,⟨(R u1 Z823 1),(R u92 Z1643 92),Z2657,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,Z1737,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z328 71),Z3965,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1143 7),(R u120 Z2057 120),Z3234⟩,⟨⟨Z496,Z4041,Z496,Z496⟩,(R Z1362 u28 28),(R u37 Z2285 37),Z3477⟩,⟨⟨(R u7 Z722 7),Z4132,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1555,(R Z2460 u44 44),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,Z1828,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z368 71),Z3984,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1193,Z2124,Z3323⟩,⟨⟨Z551,Z4060,Z551,Z551⟩,(R u124 (R u92 Z1429 92) 124),Z2340,Z3524⟩,⟨Z764,Z1579,Z2544,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3924,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z982,Z1870,(R u57 Z3011 57)⟩,⟨⟨Z444,(R Z4003 u86 86),Z444,Z444⟩,(R u57 Z1245 57),Z2185,Z3359⟩,⟨⟨(R Z621 u5 5),Z4085,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1472,Z2383,Z3574⟩,⟨Z788,Z1610,Z2626,Z3764⟩⟩,⟨⟨⟨Z247,Z3946,Z247,Z247⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R u121 Z3143 121)⟩,⟨⟨Z476,Z4022,Z476,Z476⟩,(R Z1309 u28 28),Z2254,Z3433⟩,⟨⟨Z667,Z4107,Z667,Z667⟩,Z1511,Z2430,Z3617⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1672 1) 37),(R u120 Z2679 120),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,Z1773,Z2850⟩,⟨⟨Z334,Z3969,Z334,Z334⟩,(R u7 Z1149 7),(R u57 Z2070 57),Z3251⟩,⟨⟨Z503,Z4045,Z503,Z503⟩,(R Z1366 u28 28),(R u101 Z2304 101),Z3486⟩,⟨⟨(R u71 Z733 71),Z4139,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1559,(R Z2485 u128 128),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,Z942,(R Z1839 u44 44),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z392 1),Z3988,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1205 u56 56),(R (R Z2140 u44 44) u58 58),Z3328⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4067,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u124 (R u92 Z1435 92) 124),(R Z2353 u62 62),Z3531⟩,⟨Z770,Z1588,(R (R Z2566 u54 54) u58 58),Z3724⟩⟩,⟨⟨⟨Z157,(R Z3928 u114 114),Z157,Z157⟩,(R Z994 u28 28),(R u37 Z1883 37),(R u57 Z3015 57)⟩,⟨⟨Z451,(R Z4007 u86 86),Z451,Z451⟩,(R u57 Z1253 57),(R Z2193 u44 44),Z3384⟩,⟨⟨Z635,Z4089,Z635,Z635⟩,Z1495,Z2392,Z3579⟩,⟨Z800,Z1626,(R Z2641 u123 123),Z3778⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3950,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R u101 (R u71 Z1997 71) 101),(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩,⟨⟨Z482,Z4026,Z482,Z482⟩,(R Z1313 u58 58),(R u124 Z2259 124),Z3439⟩,⟨⟨Z678,Z4114,Z678,Z678⟩,(R Z1525 u62 62),Z2437,Z3632⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1698 65) 101),(R u124 (R u120 Z2690 120) 124),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3897,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z916 u86 86) u114 114),Z1799,(R u120 (R u118 Z2889 118) 120)⟩,⟨⟨(R u7 Z341 7),Z3973,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),(R u121 Z2093 121),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z519,Z4052,Z519,Z519⟩,(R u92 Z1372 92),(R u101 Z2313 101),Z3506⟩,⟨⟨(R u71 Z746 71),Z4146,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1564,(R u57 Z2490 57),Z3696⟩⟩,⟨⟨⟨Z88,Z3915,Z88,Z88⟩,Z964,(R Z1844 u44 44),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z418 65),Z3992,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u120 Z1226 120),Z2156,Z3335⟩,⟨⟨(R u92 Z584 92),Z4071,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u124 (R u92 Z1440 92) 124),(R u126 Z2361 126),Z3550⟩,⟨Z774,Z1595,Z2604,Z3754⟩⟩,⟨⟨⟨Z161,Z3938,Z161,Z161⟩,Z1019,(R u101 Z1898 101),(R u57 Z3116 57)⟩,⟨⟨Z455,(R (R Z4011 u86 86) u114 114),Z455,Z455⟩,(R u121 Z1271 121),(R Z2217 u123 123),Z3390⟩,⟨⟨(R Z651 u69 69),Z4093,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1499,Z2408,Z3602⟩,⟨Z807,(R Z1631 u28 28),(R Z2646 u123 123),Z3784⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3954 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1098 u54 54),Z2022,Z3220⟩,⟨⟨Z486,Z4033,Z486,Z486⟩,(R u92 Z1325 92),(R u124 Z2265 124),Z3449⟩,⟨⟨Z702,Z4118,Z702,Z702⟩,(R u126 Z1536 126),Z2445,Z3645⟩,⟨Z868,Z1723,(R u37 Z2712 37),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,Z877,Z1729,Z2817⟩,⟨⟨(R u71 Z321 71),Z3962,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),(R u120 Z2054 120),Z3231⟩,⟨⟨Z492,Z4038,Z492,Z492⟩,Z1358,Z2271,Z3465⟩,⟨⟨(R u7 Z716 7),Z4123,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1547 u86 86),(R Z2457 u44 44),Z3658⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3902 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,Z1819,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z363 71),Z3981,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1183,Z2112,Z3319⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R u92 Z1425 92),Z2330,Z3514⟩,⟨⟨Z759,(R Z4157 u114 114),Z759,Z759⟩,Z1571,Z2511,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3921,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z974,Z1867,(R u121 Z2944 121)⟩,⟨⟨Z440,(R Z4000 u86 86),Z440,Z440⟩,(R u57 Z1239 57),(R Z2169 u122 122),Z3351⟩,⟨⟨Z605,Z4079,Z605,Z605⟩,Z1468,(R u126 Z2374 126),Z3569⟩,⟨Z779,Z1606,Z2619,Z3760⟩⟩,⟨⟨⟨Z186,Z3943,Z186,Z186⟩,Z1030,(R u37 Z1910 37),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z460,Z4019,Z460,Z460⟩,(R u121 Z1280 121),Z2250,Z3425⟩,⟨⟨Z661,Z4104,Z661,Z661⟩,Z1505,Z2420,Z3614⟩,⟨(R u1 Z827 1),(R u92 Z1644 92),Z2663,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,(R (R Z1761 u102 102) u114 114),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z331 71),Z3966,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),(R Z2059 u102 102),Z3235⟩,⟨⟨Z497,Z4042,Z497,Z497⟩,(R Z1363 u28 28),(R u37 Z2291 37),Z3479⟩,⟨⟨(R u7 Z723 7),Z4133,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1556,(R Z2461 u44 44),Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3906,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,Z1830,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z369 71),Z3985,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1194,Z2126,Z3324⟩,⟨⟨Z557,Z4064,Z557,Z557⟩,(R u124 (R u92 Z1430 92) 124),Z2342,Z3527⟩,⟨Z765,Z1580,(R (R Z2562 u54 54) u58 58),Z3719⟩⟩,⟨⟨⟨Z141,Z3925,Z141,Z141⟩,Z989,(R u37 Z1873 37),(R u57 Z3012 57)⟩,⟨⟨Z446,(R Z4004 u86 86),Z446,Z446⟩,(R u57 Z1248 57),Z2188,Z3372⟩,⟨⟨(R Z625 u5 5),Z4086,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1473,Z2385,Z3575⟩,⟨Z791,Z1615,Z2633,Z3769⟩⟩,⟨⟨⟨Z261,Z3947,Z261,Z261⟩,(R Z1047 u5 5),(R u37 (R u7 Z1973 7) 37),(R u121 Z3144 121)⟩,⟨⟨Z477,Z4023,Z477,Z477⟩,(R (R Z1310 u28 28) u58 58),(R u124 Z2255 124),Z3434⟩,⟨⟨Z668,(R Z4108 u114 114),Z668,Z668⟩,Z1512,Z2432,Z3618⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),(R u120 Z2680 120),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z912 u86 86) u114 114),Z1787,(R Z2858 u117 117)⟩,⟨⟨(R u7 Z335 7),Z3970,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1163 71),(R u57 Z2074 57),Z3257⟩,⟨⟨Z509,Z4049,Z509,Z509⟩,(R u92 Z1368 92),(R u101 Z2307 101),Z3500⟩,⟨⟨(R u71 Z739 71),Z4140,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1560,(R Z2486 u128 128),Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,Z943,(R Z1840 u44 44),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z398 1),Z3989,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1206 u56 56),(R (R Z2141 u44 44) u58 58),Z3330⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4068,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u124 (R u92 Z1436 92) 124),(R Z2354 u62 62),Z3534⟩,⟨Z771,Z1589,(R (R Z2567 u54 54) u58 58),Z3746⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,(R Z995 u28 28),(R u37 Z1885 37),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z452,(R Z4008 u86 86),Z452,Z452⟩,(R u121 Z1265 121),(R Z2194 u44 44),Z3385⟩,⟨⟨Z644,Z4090,Z644,Z644⟩,Z1496,Z2394,Z3589⟩,⟨Z802,(R Z1627 u28 28),(R Z2642 u123 123),Z3780⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3951,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1078,(R u101 (R u71 Z1999 71) 101),Z3211⟩,⟨⟨Z483,Z4027,Z483,Z483⟩,(R (R Z1314 u28 28) u58 58),Z2260,Z3443⟩,⟨⟨Z690,Z4115,Z690,Z690⟩,Z1529,Z2438,Z3635⟩,⟨Z864,(R u101 (R u65 Z1703 65) 101),(R u124 (R u120 Z2691 120) 124),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3898,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,Z1813,(R u120 Z2891 120)⟩,⟨⟨(R u7 Z343 7),(R Z3974 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R u121 Z2096 121),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z535,Z4053,Z535,Z535⟩,(R u92 Z1373 92),(R u101 Z2317 101),Z3508⟩,⟨⟨(R u71 Z748 71),(R Z4147 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1565,(R u57 Z2493 57),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3916,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z966,Z1847,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z421 65),(R Z3993 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u120 Z1227 120),(R Z2164 u122 122),Z3337⟩,⟨⟨(R u92 Z588 92),Z4072,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 Z1441 92),(R u126 Z2365 126),Z3563⟩,⟨Z775,Z1597,Z2610,Z3756⟩⟩,⟨⟨⟨Z162,Z3939,Z162,Z162⟩,Z1023,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u57 Z3117 57)⟩,⟨⟨Z456,(R Z4012 u86 86),Z456,Z456⟩,(R u121 Z1274 121),(R Z2219 u123 123),Z3397⟩,⟨⟨Z652,Z4094,Z652,Z652⟩,Z1500,Z2409,Z3608⟩,⟨Z810,(R Z1632 u28 28),Z2647,Z3786⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3955,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1100 u54 54),Z2026,Z3221⟩,⟨⟨Z487,Z4034,Z487,Z487⟩,(R u92 Z1326 92),(R u124 Z2266 124),Z3452⟩,⟨⟨Z704,Z4119,Z704,Z704⟩,Z1538,Z2450,Z3651⟩,⟨Z869,Z1724,(R u37 Z2716 37),Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724098 ok1724098)
